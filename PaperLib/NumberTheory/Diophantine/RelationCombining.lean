module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Squarefree
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic

/-!
# Besicovitch Root Independence and Diophantine Relation Combining

Besicovitch's `ℚ`-linear independence theorem for square roots of squarefree positive integers and
the Matiyasevich--Robinson polynomial relation-combining construction over `ℤ`, compressing `k`
square conditions, `r` non-negativity bounds, and a divisibility or non-vanishing constraint into a
single polynomial equation with one shared existential integer parameter.

## Main declarations

- `RelationCombining.exists_squarefree_mul_sq`, `RelationCombining.squarefree_mul_sq_unique`,
  `RelationCombining.quadExtSubfield`, `RelationCombining.sqrtSubfield`,
  `RelationCombining.sqrt_mem_sqrtSubfield_iff`.
- `RelationCombining.sum_rat_mul_sqrt_squarefree_eq_zero`,
  `RelationCombining.linearIndependent_sqrt_squarefree`,
  `RelationCombining.sqrt_nat_mem_rat_iff_isSquare`.
- `RelationCombining.sepBase`, `RelationCombining.cpxSqrtInt`,
  `RelationCombining.sum_mul_pow_ne_zero_of_abs_lt`,
  `RelationCombining.signed_cpxSqrt_sum_mem_rat_iff`.
- `RelationCombining.sqElimPoly`, `RelationCombining.sqElimPoly_monic`,
  `RelationCombining.sqElimPoly_natDegree`, `RelationCombining.sqElimPoly_map`,
  `RelationCombining.aeval_sqElimPoly_eq_prod`.
- `RelationCombining.homogEval`, `RelationCombining.combinePoly`,
  `RelationCombining.exists_eval_combinePoly_eq_zero_iff`,
  `RelationCombining.eval_combinePoly_zero_modulus`, `RelationCombining.coprimeLinearProd`,
  `RelationCombining.exists_eval_combinePoly_coprimeLinear_iff`,
  `RelationCombining.substCombinePoly`.
- `RelationCombining.isNonneg_iff_exists_three_sq_isSquare`,
  `RelationCombining.lt_iff_exists_three_sq_isSquare`,
  `RelationCombining.exists_eval_combinePoly_squares_nonneg_iff`,
  `RelationCombining.exists_eval_combinePoly_squares_nonneg_nonzero_iff`,
  `RelationCombining.zero_modulus_sharpness_counterexample`,
  `RelationCombining.unweighted_sqElimPoly_sharpness_counterexample`.

## References

- A. S. Besicovitch (1940), *On the linear independence of fractional powers of integers*,
  J. London Math. Soc. **15**, 3--6.
- Yu. V. Matiyasevich and J. Robinson (1975), *Reduction of an arbitrary Diophantine equation to
  one in 13 unknowns*, Acta Arith. **27**, 521--553.
-/

public section

namespace RelationCombining

/-! ### 1. Squarefree Decomposition and Quadratic Subfield Towers -/

/-- Every positive natural number `n ≥ 1` factors as `n = d * u ^ 2` with `Squarefree d`,
`1 ≤ d`, and `1 ≤ u ≤ n`. -/
public theorem exists_squarefree_mul_sq {n : ℕ} (hn : 1 ≤ n) : ∃ d u : ℕ, Squarefree d ∧ 1 ≤ d ∧ 1
    ≤ u ∧ u ≤ n ∧ n = d * u ^ 2 := by
  obtain ⟨d, u, hd_pos, hu_pos, hdu, hsq⟩ :=
    Nat.sq_mul_squarefree_of_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hu_sq : u ≤ u ^ 2 := by nlinarith
  have heq : n = d * u ^ 2 := by linarith
  exact ⟨d, u, hsq, hd_pos, hu_pos,
    le_trans hu_sq (heq.symm ▸ Nat.le_mul_of_pos_left (u ^ 2) hd_pos), heq⟩

private lemma rat_sq_eq_nat_of_squarefree {m : ℕ} (hm : Squarefree m) {r : ℚ} (hr : r ^ 2 = (m :
    ℚ)) : m = 1 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact False.elim (hm.ne_zero (Nat.cast_eq_zero.mp (by linarith : (m : ℚ) = 0)))
  · have hq : r ^ 2 * ((m : ℤ) : ℚ) = (m : ℚ) ^ 2 * ((1 : ℤ) : ℚ) := by
      push_cast
      rw [hr]
      ring
    exact Int.ofNat.inj
      (Rat.sq_mul_squarefree_unique (Int.squarefree_natCast.mpr hm) squarefree_one r (m : ℚ) hr0 hq)

/-- Uniqueness of the squarefree-times-square factorization `d₁ * u₁ ^ 2 = d₂ * u₂ ^ 2` for
positive `u₁, u₂`. -/
public theorem squarefree_mul_sq_unique {d₁ d₂ u₁ u₂ : ℕ} (hd₁ : Squarefree d₁) (hd₂ : Squarefree
    d₂) (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂) (h : d₁ * u₁ ^ 2 = d₂ * u₂ ^ 2) : d₁ = d₂ ∧ u₁ = u₂ := by
  have hq : ((u₁ : ℚ) ^ 2) * ((d₁ : ℤ) : ℚ) = ((u₂ : ℚ) ^ 2) * ((d₂ : ℤ) : ℚ) := by
    exact_mod_cast (by linarith : u₁ ^ 2 * d₁ = u₂ ^ 2 * d₂)
  have hd_eq : d₁ = d₂ := Int.ofNat.inj (Rat.sq_mul_squarefree_unique
    (Int.squarefree_natCast.mpr hd₁) (Int.squarefree_natCast.mpr hd₂) (u₁ : ℚ) (u₂ : ℚ)
    (by positivity) hq)
  subst hd_eq
  have hsq_eq : u₁ ^ 2 = u₂ ^ 2 := Nat.mul_left_cancel (Nat.pos_of_ne_zero hd₁.ne_zero) h
  exact ⟨rfl, by nlinarith⟩

private lemma quadExt_inv_mem (K : Subfield ℝ) {r : ℝ} (hr : r ^ 2 ∈ K) {a b : ℝ} (ha : a ∈ K)
    (hb : b ∈ K) : ∃ c ∈ K, ∃ d ∈ K, (a + b * r)⁻¹ = c + d * r := by
  by_cases hrK : r ∈ K
  · exact ⟨(a + b * r)⁻¹, K.inv_mem (K.add_mem ha (K.mul_mem hb hrK)), 0, K.zero_mem, by ring⟩
  · by_cases hx : a + b * r = 0
    · exact ⟨0, K.zero_mem, 0, K.zero_mem, by simp [hx]⟩
    · have hconj : a - b * r ≠ 0 := fun hsub ↦ by
        rcases eq_or_ne b 0 with rfl | hb0
        · exact hx (by linarith [hsub])
        · have hr_eq : r = a * b⁻¹ := by
            rw [sub_eq_zero.mp hsub]
            field_simp [hb0]
          exact hrK (hr_eq ▸ K.mul_mem ha (K.inv_mem hb))
      let den : ℝ := a ^ 2 - b ^ 2 * r ^ 2
      have hden_ne : den ≠ 0 :=
        (show den = (a + b * r) * (a - b * r) by ring) ▸ mul_ne_zero hx hconj
      have hden_mem : den ∈ K := K.sub_mem (K.pow_mem ha 2) (K.mul_mem (K.pow_mem hb 2) hr)
      refine ⟨a * den⁻¹, K.mul_mem ha (K.inv_mem hden_mem), -(b * den⁻¹),
        K.neg_mem (K.mul_mem hb (K.inv_mem hden_mem)), inv_eq_of_mul_eq_one_right ?_⟩
      rw [show (a + b * r) * (a * den⁻¹ + -(b * den⁻¹) * r) = den * den⁻¹ by ring,
        mul_inv_cancel₀ hden_ne]

/-- Quadratic extension `K(r)` inside `ℝ` of a subfield `K : Subfield ℝ` by `r : ℝ` with
`r ^ 2 ∈ K`, consisting of all real numbers `a + b * r` with `a, b ∈ K`. -/
public noncomputable def quadExtSubfield (K : Subfield ℝ) (r : ℝ) (hr : r ^ 2 ∈ K) : Subfield ℝ
    where
  carrier := {x : ℝ | ∃ a ∈ K, ∃ b ∈ K, x = a + b * r}
  mul_mem' := by
    rintro x y ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    exact ⟨a₁ * a₂ + b₁ * b₂ * r ^ 2,
      K.add_mem (K.mul_mem ha₁ ha₂) (K.mul_mem (K.mul_mem hb₁ hb₂) hr),
      a₁ * b₂ + a₂ * b₁, K.add_mem (K.mul_mem ha₁ hb₂) (K.mul_mem ha₂ hb₁), by ring⟩
  one_mem' := ⟨1, K.one_mem, 0, K.zero_mem, by ring⟩
  add_mem' := by
    rintro x y ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    exact ⟨a₁ + a₂, K.add_mem ha₁ ha₂, b₁ + b₂, K.add_mem hb₁ hb₂, by ring⟩
  zero_mem' := ⟨0, K.zero_mem, 0, K.zero_mem, by ring⟩
  neg_mem' := by
    rintro x ⟨a, ha, b, hb, rfl⟩
    exact ⟨-a, K.neg_mem ha, -b, K.neg_mem hb, by ring⟩
  inv_mem' := by
    rintro x ⟨a, ha, b, hb, rfl⟩
    exact quadExt_inv_mem K hr ha hb

/-- Membership in `quadExtSubfield K r hr` is given by `K`-linear combinations of `1` and `r`. -/
@[scoped simp]
public theorem mem_quadExtSubfield_iff {K : Subfield ℝ} {r : ℝ} (hr : r ^ 2 ∈ K) {x : ℝ} : x ∈
    quadExtSubfield K r hr ↔ ∃ a ∈ K, ∃ b ∈ K, x = a + b * r := by rfl

/-- Every subfield `K` is contained in its quadratic extension `quadExtSubfield K r hr`. -/
public theorem le_quadExtSubfield (K : Subfield ℝ) {r : ℝ} (hr : r ^ 2 ∈ K) : K ≤ quadExtSubfield K
    r hr := fun x hx ↦ ⟨x, hx, 0, K.zero_mem, by ring⟩

/-- The adjoined generator `r` belongs to `quadExtSubfield K r hr`. -/
public theorem mem_quadExtSubfield_self (K : Subfield ℝ) {r : ℝ} (hr : r ^ 2 ∈ K) : r ∈
    quadExtSubfield K r hr := ⟨0, K.zero_mem, 1, K.one_mem, by ring⟩

/-- If `r ∉ K` and `a + b * r = 0` with `a, b ∈ K`, then `a = 0` and `b = 0`. -/
public theorem eq_zero_and_eq_zero_of_add_mul_eq_zero {K : Subfield ℝ} {r : ℝ} (hr_not : r ∉ K)
    {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) (hab : a + b * r = 0) : a = 0 ∧ b = 0 := by
  rcases eq_or_ne b 0 with rfl | hb0
  · exact ⟨by linarith [hab], rfl⟩
  · have hr_eq : r = -a * b⁻¹ := by
      rw [show -a = b * r by linarith]
      field_simp [hb0]
    exact False.elim (hr_not (hr_eq ▸ K.mul_mem (K.neg_mem ha) (K.inv_mem hb)))

/-- Subfield of `ℝ` generated over `ℚ` by `{√p : p ∈ ps}` for a finite list `ps : List ℕ`. -/
public noncomputable def sqrtSubfield : List ℕ → Subfield ℝ
  | [] => (Rat.castHom ℝ).fieldRange
  | p :: ps => quadExtSubfield (sqrtSubfield ps) (Real.sqrt (p : ℝ)) (by
        rw [Real.sq_sqrt (Nat.cast_nonneg p)]
        exact natCast_mem (sqrtSubfield ps) p)

/-- At the empty list, `sqrtSubfield []` is the rational subfield `ℚ ↪ ℝ`. -/
@[scoped simp] public theorem mem_sqrtSubfield_nil_iff {x : ℝ} : x ∈ sqrtSubfield [] ↔ ∃ q : ℚ, (q
    : ℝ) = x := by rfl

/-- At `p :: ps`, `sqrtSubfield (p :: ps)` consists of `a + b * √p` for `a, b ∈ sqrtSubfield ps`. -/
@[scoped simp] public theorem mem_sqrtSubfield_cons_iff {p : ℕ} {ps : List ℕ} {x : ℝ} : x ∈
    sqrtSubfield (p :: ps) ↔ ∃ a ∈ sqrtSubfield ps, ∃ b ∈ sqrtSubfield ps, x = a + b * Real.sqrt (p
    : ℝ) := by rfl

/-- Every rational cast `(q : ℝ)` belongs to `sqrtSubfield ps` for any `ps : List ℕ`. -/
public theorem ratCast_mem_sqrtSubfield (ps : List ℕ) (q : ℚ) : (q : ℝ) ∈ sqrtSubfield ps := by
  induction ps with
  | nil => exact ⟨q, rfl⟩
  | cons p qs ih => exact le_quadExtSubfield (sqrtSubfield qs) _ ih

/-- Every generator `√p` with `p ∈ ps` belongs to `sqrtSubfield ps`. -/
public theorem sqrt_mem_sqrtSubfield_of_mem {p : ℕ} {ps : List ℕ} (hp : p ∈ ps) : Real.sqrt (p : ℝ)
    ∈ sqrtSubfield ps := by
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact mem_quadExtSubfield_self (sqrtSubfield qs) _
    · exact le_quadExtSubfield (sqrtSubfield qs) _ (ih hmem)

private lemma eq_self_of_mem_sqrtSubfield {p : ℕ} {qs : List ℕ} (hp : p ∈ qs) : sqrtSubfield (p ::
    qs) = sqrtSubfield qs := by
  refine le_antisymm (fun x hx ↦ ?_) (le_quadExtSubfield (sqrtSubfield qs) _)
  rcases mem_sqrtSubfield_cons_iff.mp hx with ⟨a, ha, b, hb, rfl⟩
  exact (sqrtSubfield qs).add_mem ha
    ((sqrtSubfield qs).mul_mem hb (sqrt_mem_sqrtSubfield_of_mem hp))

/-! ### 2. Besicovitch Squarefree Root Linear Independence over `ℚ` -/

/-- **Besicovitch Subfield Classification**: for any list of primes `ps` and any squarefree
natural number `m`, `√m ∈ sqrtSubfield ps` if and only if every prime factor of `m` lies in `ps`. -/
public theorem sqrt_mem_sqrtSubfield_iff {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) {m : ℕ} (hm :
    Squarefree m) : Real.sqrt (m : ℝ) ∈ sqrtSubfield ps ↔ ∀ q : ℕ, q.Prime → q ∣ m → q ∈ ps := by
  induction ps generalizing m with
  | nil =>
    refine ⟨fun hmem q hq hqm ↦ ?_, fun hall ↦ ?_⟩
    · rcases mem_sqrtSubfield_nil_iff.mp hmem with ⟨r, hr⟩
      have hr_sq : r ^ 2 = (m : ℚ) := Rat.cast_injective (α := ℝ) (by
        push_cast
        rw [hr, Real.sq_sqrt (Nat.cast_nonneg m)])
      rw [rat_sq_eq_nat_of_squarefree hm hr_sq] at hqm
      exact absurd (Nat.dvd_one.mp hqm) hq.ne_one
    · by_cases hm1 : m = 1
      · rw [hm1, Nat.cast_one, Real.sqrt_one]
        exact ⟨1, Rat.cast_one⟩
      · exact False.elim (List.not_mem_nil
          (hall m.minFac (Nat.minFac_prime hm1) (Nat.minFac_dvd m)))
  | cons p qs ih =>
    have hp : p.Prime := hps p List.mem_cons_self
    have hqs : ∀ q ∈ qs, q.Prime := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    by_cases hp_in : p ∈ qs
    · rw [eq_self_of_mem_sqrtSubfield hp_in, ih hqs hm]
      refine ⟨fun h q hq hqm ↦ List.mem_cons_of_mem p (h q hq hqm), fun h q hq hqm ↦ ?_⟩
      rcases List.mem_cons.mp (h q hq hqm) with rfl | hmem
      · exact hp_in
      · exact hmem
    · have hnot_p : Real.sqrt (p : ℝ) ∉ sqrtSubfield qs := fun hp_mem ↦
        hp_in ((ih hqs hp.squarefree).mp hp_mem p hp (dvd_refl p))
      constructor
      · intro hmem
        rcases mem_sqrtSubfield_cons_iff.mp hmem with ⟨a, ha, b, hb, hab⟩
        have hlin : ((a ^ 2 + b ^ 2 * (p : ℝ)) - (m : ℝ)) + (2 * a * b) * Real.sqrt (p : ℝ) = 0 :=
            by
          have hsq : (a + b * Real.sqrt (p : ℝ)) ^ 2 = (m : ℝ) :=
            hab ▸ Real.sq_sqrt (Nat.cast_nonneg m)
          rw [add_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)] at hsq
          linarith
        have hc1_mem : (a ^ 2 + b ^ 2 * (p : ℝ)) - (m : ℝ) ∈ sqrtSubfield qs :=
          (sqrtSubfield qs).sub_mem ((sqrtSubfield qs).add_mem ((sqrtSubfield qs).pow_mem ha 2)
              ((sqrtSubfield qs).mul_mem ((sqrtSubfield qs).pow_mem hb 2)
                (natCast_mem (sqrtSubfield qs) p)))
            (natCast_mem (sqrtSubfield qs) m)
        have hc2_mem : 2 * a * b ∈ sqrtSubfield qs := (sqrtSubfield qs).mul_mem
            ((sqrtSubfield qs).mul_mem (natCast_mem (sqrtSubfield qs) 2) ha) hb
        have hab0 := (eq_zero_and_eq_zero_of_add_mul_eq_zero hnot_p hc1_mem hc2_mem hlin).2
        have ha_or_hb : a = 0 ∨ b = 0 := by
          rcases mul_eq_zero.mp hab0 with h2a | hb0
          · exact Or.inl ((mul_eq_zero.mp h2a).resolve_left (by norm_num))
          · exact Or.inr hb0
        rcases ha_or_hb with rfl | rfl
        · rw [zero_add] at hab
          by_cases hpm : p ∣ m
          · rcases hpm with ⟨m', rfl⟩
            have hm' : Squarefree m' := (Nat.squarefree_mul_iff.mp hm).2.2
            have hp_ne : Real.sqrt (p : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hp.pos)
            have hsqrt_mul : Real.sqrt ((p * m' : ℕ) : ℝ) = Real.sqrt (p : ℝ) * Real.sqrt (m' : ℝ)
                := by
              push_cast
              exact Real.sqrt_mul (Nat.cast_nonneg p) (m' : ℝ)
            have hm'_eq : Real.sqrt (m' : ℝ) = b :=
              mul_left_cancel₀ hp_ne (by linarith [hab, hsqrt_mul])
            have hm'_mem : Real.sqrt (m' : ℝ) ∈ sqrtSubfield qs := by rwa [hm'_eq]
            intro q hq hq_dvd
            rcases hq.dvd_mul.mp hq_dvd with hqp | hqm'
            · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp) ▸ List.mem_cons_self
            · exact List.mem_cons_of_mem p ((ih hqs hm').mp hm'_mem q hq hqm')
          · exfalso
            have hpm_sq : Squarefree (p * m) :=
              Nat.squarefree_mul_iff.mpr ⟨hp.coprime_iff_not_dvd.mpr hpm, hp.squarefree, hm⟩
            have hsqrt_pm : Real.sqrt ((p * m : ℕ) : ℝ) = b * (p : ℝ) := by
              push_cast
              rw [Real.sqrt_mul (Nat.cast_nonneg p), hab, mul_left_comm, ← sq,
                Real.sq_sqrt (Nat.cast_nonneg p)]
            have hpm_mem : Real.sqrt ((p * m : ℕ) : ℝ) ∈ sqrtSubfield qs :=
              hsqrt_pm ▸ (sqrtSubfield qs).mul_mem hb (natCast_mem (sqrtSubfield qs) p)
            exact hp_in ((ih hqs hpm_sq).mp hpm_mem p hp (dvd_mul_right p m))
        · rw [zero_mul, add_zero] at hab
          exact fun q hq hqm ↦ List.mem_cons_of_mem p ((ih hqs hm).mp (hab ▸ ha) q hq hqm)
      · intro hall
        by_cases hpm : p ∣ m
        · rcases hpm with ⟨m', rfl⟩
          rcases Nat.squarefree_mul_iff.mp hm with ⟨hcop, -, hm'⟩
          have hm'_qs : ∀ q : ℕ, q.Prime → q ∣ m' → q ∈ qs := fun q hq hqm' ↦ by
            rcases List.mem_cons.mp (hall q hq (dvd_mul_of_dvd_right hqm' p)) with rfl | hq_in
            · exact absurd hqm' (hp.coprime_iff_not_dvd.mp hcop)
            · exact hq_in
          refine mem_sqrtSubfield_cons_iff.mpr ⟨0, (sqrtSubfield qs).zero_mem,
            Real.sqrt (m' : ℝ), (ih hqs hm').mpr hm'_qs, ?_⟩
          push_cast
          rw [zero_add, Real.sqrt_mul (Nat.cast_nonneg p) (m' : ℝ), mul_comm]
        · refine le_quadExtSubfield (sqrtSubfield qs) _ ((ih hqs hm).mpr fun q hq hqm ↦ ?_)
          rcases List.mem_cons.mp (hall q hq hqm) with rfl | hq_in
          · exact absurd hqm hpm
          · exact hq_in

/-- If `p` is prime and `p ∉ ps` for a list of primes `ps`, then `√p ∉ sqrtSubfield ps`. -/
public theorem sqrt_prime_notMem_sqrtSubfield {p : ℕ} (hp : p.Prime) {ps : List ℕ} (hps : ∀ q ∈ ps,
    q.Prime) (hp_not : p ∉ ps) : Real.sqrt (p : ℝ) ∉ sqrtSubfield ps :=
  fun hmem ↦ hp_not ((sqrt_mem_sqrtSubfield_iff hps hp.squarefree).mp hmem p hp (dvd_refl p))

private lemma sum_rat_mul_sqrt_eq_zero_of_subset {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) : ∀ {s :
    Finset ℕ}, (∀ d ∈ s, Squarefree d) → (∀ d ∈ s, ∀ q : ℕ, q.Prime → q ∣ d → q ∈ ps) → ∀ c : ℕ →
    ℚ, (∑ d ∈ s, (c d : ℝ) * Real.sqrt (d : ℝ) = 0) → ∀ d ∈ s, c d = 0 := by
  induction ps with
  | nil =>
    intro s hs hsub c hsum d hd
    have hall_one : ∀ x ∈ s, x = 1 := fun x hx ↦ by
      by_contra hx1
      exact List.not_mem_nil (hsub x hx x.minFac (Nat.minFac_prime hx1) (Nat.minFac_dvd x))
    have hs_eq : s = {1} := Finset.ext fun x ↦ by
      simp only [Finset.mem_singleton]
      exact ⟨hall_one x, fun hx ↦ hx ▸ (hall_one d hd ▸ hd)⟩
    rw [hall_one d hd]
    rw [hs_eq, Finset.sum_singleton, Nat.cast_one, Real.sqrt_one, mul_one] at hsum
    exact Rat.cast_injective (α := ℝ) (by simpa using hsum)
  | cons p qs ih =>
    intro s hs hsub c hsum
    have hp : p.Prime := hps p List.mem_cons_self
    have hqs : ∀ q ∈ qs, q.Prime := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    by_cases hp_in : p ∈ qs
    · refine ih hqs hs (fun d hd q hq hqd ↦ ?_) c hsum
      rcases List.mem_cons.mp (hsub d hd q hq hqd) with rfl | hmem
      · exact hp_in
      · exact hmem
    · let s₀ : Finset ℕ := s.filter (fun d ↦ ¬ p ∣ d)
      let s₁ : Finset ℕ := s.filter (fun d ↦ p ∣ d)
      have hsplit : (∑ d ∈ s₀, (c d : ℝ) * Real.sqrt (d : ℝ)) + (∑ d ∈ s₁, (c d : ℝ) * Real.sqrt (d
          : ℝ)) = 0 := by
        rw [add_comm, Finset.sum_filter_add_sum_filter_not s (fun d ↦ p ∣ d)]
        exact hsum
      have hs₀_sub : ∀ d ∈ s₀, ∀ q : ℕ, q.Prime → q ∣ d → q ∈ qs := fun d hd q hq hqd ↦ by
        rcases List.mem_cons.mp (hsub d (Finset.mem_filter.mp hd).1 q hq hqd) with rfl | hmem
        · exact absurd hqd (Finset.mem_filter.mp hd).2
        · exact hmem
      have hs₁_div : ∀ d ∈ s₁, Squarefree (d / p) ∧ (∀ q : ℕ, q.Prime → q ∣ d / p → q ∈ qs) ∧ p *
          (d / p) = d := fun d hd ↦ by
        rcases Finset.mem_filter.mp hd with ⟨hds, hpd⟩
        have hmul : p * (d / p) = d := Nat.mul_div_cancel' hpd
        rcases Nat.squarefree_mul_iff.mp (hmul.symm ▸ hs d hds) with ⟨hcop, -, hsq_q⟩
        refine ⟨hsq_q, fun q hq hq_div ↦ ?_, hmul⟩
        rcases List.mem_cons.mp (hsub d hds q hq (hmul ▸ dvd_mul_of_dvd_right hq_div p)) with
          rfl | hmem
        · exact absurd hq_div (hp.coprime_iff_not_dvd.mp hcop)
        · exact hmem
      let B : ℝ := ∑ d ∈ s₁, (c d : ℝ) * Real.sqrt ((d / p : ℕ) : ℝ)
      have hs₁_eq : ∑ d ∈ s₁, (c d : ℝ) * Real.sqrt (d : ℝ) = B * Real.sqrt (p : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [show Real.sqrt (d : ℝ) = Real.sqrt (p : ℝ) * Real.sqrt ((d / p : ℕ) : ℝ) by
          conv_lhs => rw [← (hs₁_div d hd).2.2, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p)]]
        ring
      have hA_mem : ∑ d ∈ s₀, (c d : ℝ) * Real.sqrt (d : ℝ) ∈ sqrtSubfield qs :=
        (sqrtSubfield qs).sum_mem fun d hd ↦
          (sqrtSubfield qs).mul_mem (ratCast_mem_sqrtSubfield qs (c d))
            ((sqrt_mem_sqrtSubfield_iff hqs (hs d (Finset.mem_filter.mp hd).1)).mpr (hs₀_sub d hd))
      have hB_mem : B ∈ sqrtSubfield qs := (sqrtSubfield qs).sum_mem fun d hd ↦
          (sqrtSubfield qs).mul_mem (ratCast_mem_sqrtSubfield qs (c d))
            ((sqrt_mem_sqrtSubfield_iff hqs (hs₁_div d hd).1).mpr (hs₁_div d hd).2.1)
      rw [hs₁_eq] at hsplit
      obtain ⟨hA0, hB0⟩ := eq_zero_and_eq_zero_of_add_mul_eq_zero
        (sqrt_prime_notMem_sqrtSubfield hp hqs hp_in) hA_mem hB_mem hsplit
      have hc₀ := ih hqs (fun d hd ↦ hs d (Finset.mem_filter.mp hd).1) hs₀_sub c hA0
      let s' : Finset ℕ := s₁.image (fun x ↦ x / p)
      have hinj : Set.InjOn (fun x ↦ x / p) (s₁ : Set ℕ) := fun d₁ hd₁ d₂ hd₂ hdiv ↦ by
        rw [← (hs₁_div d₁ hd₁).2.2, show d₁ / p = d₂ / p from hdiv, (hs₁_div d₂ hd₂).2.2]
      have hB_img : ∑ m ∈ s', (c (p * m) : ℝ) * Real.sqrt (m : ℝ) = 0 :=
        (Finset.sum_image hinj).trans
          ((Finset.sum_congr rfl fun d hd ↦ by rw [(hs₁_div d hd).2.2]).trans hB0)
      have hc₁_img := ih hqs
        (fun m hm ↦ Exists.elim (Finset.mem_image.mp hm) fun d hd ↦ hd.2 ▸ (hs₁_div d hd.1).1)
        (fun m hm ↦ Exists.elim (Finset.mem_image.mp hm) fun d hd ↦ hd.2 ▸ (hs₁_div d hd.1).2.1)
        (fun m ↦ c (p * m)) hB_img
      intro d hd
      by_cases hpd : p ∣ d
      · have hd₁ : d ∈ s₁ := Finset.mem_filter.mpr ⟨hd, hpd⟩
        have hc_eq := hc₁_img (d / p) (Finset.mem_image_of_mem (fun x ↦ x / p) hd₁)
        rwa [(hs₁_div d hd₁).2.2] at hc_eq
      · exact hc₀ d (Finset.mem_filter.mpr ⟨hd, hpd⟩)

/-- **Besicovitch's Theorem (1940)** for squarefree square roots: any vanishing `ℚ`-linear
combination `∑ d ∈ s, c d * √d = 0` over a finite set `s` of squarefree integers has `c d = 0`
for all `d ∈ s`. -/
public theorem sum_rat_mul_sqrt_squarefree_eq_zero {s : Finset ℕ} (hs : ∀ d ∈ s, Squarefree d) {c :
    ℕ → ℚ} (hsum : ∑ d ∈ s, (c d : ℝ) * Real.sqrt (d : ℝ) = 0) : ∀ d ∈ s, c d = 0 := by
  let ps : List ℕ := (s.biUnion Nat.primeFactors).toList
  have hps : ∀ p ∈ ps, p.Prime := fun p hp ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_toList.mp hp) with ⟨d, -, hp_fac⟩
    exact Nat.prime_of_mem_primeFactors hp_fac
  exact sum_rat_mul_sqrt_eq_zero_of_subset hps hs (fun d hd q hq hqd ↦
    Finset.mem_toList.mpr (Finset.mem_biUnion.mpr
      ⟨d, hd, Nat.mem_primeFactors.mpr ⟨hq, hqd, (hs d hd).ne_zero⟩⟩)) c hsum

/-- Global `ℚ`-linear independence of the family `d ↦ √d` indexed by `{d : ℕ // Squarefree d}`. -/
public theorem linearIndependent_sqrt_squarefree : LinearIndependent ℚ (fun d : {d : ℕ //
    Squarefree d} ↦ Real.sqrt (d.val : ℝ)) := by
  rw [linearIndependent_iff']
  intro s g hg d hd
  let s_nat : Finset ℕ := s.image Subtype.val
  let c : ℕ → ℚ := fun n ↦ if hn : Squarefree n then g ⟨n, hn⟩ else 0
  have hs_nat : ∀ n ∈ s_nat, Squarefree n := fun n hn ↦ by
    rcases Finset.mem_image.mp hn with ⟨x, -, rfl⟩
    exact x.property
  have hsum : ∑ n ∈ s_nat, (c n : ℝ) * Real.sqrt (n : ℝ) = 0 := by
    rw [Finset.sum_image (fun x _ y _ hxy ↦ Subtype.ext hxy)]
    exact (Finset.sum_congr rfl fun x _ ↦ by simp only [c, x.property, ↓reduceDIte,
      Rat.smul_def]).trans hg
  simpa [c, d.property] using
    sum_rat_mul_sqrt_squarefree_eq_zero hs_nat hsum d.val (Finset.mem_image_of_mem _ hd)

/-- For any natural number `n`, `√n` lies in the image of `ℚ → ℝ` if and only if `IsSquare n`. -/
public theorem sqrt_nat_mem_rat_iff_isSquare (n : ℕ) : Real.sqrt (n : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)
    ↔ IsSquare n := by
  constructor
  · rintro ⟨q, hq⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨0, by ring⟩
    · obtain ⟨d, u, hd, -, -, -, rfl⟩ := exists_squarefree_mul_sq (Nat.one_le_iff_ne_zero.mpr hn0)
      have hu_r : (u : ℝ) ≠ 0 := fun hu0 ↦ hn0 (by simp [Nat.cast_eq_zero.mp hu0])
      have hsqrt_eq : Real.sqrt ((d * u ^ 2 : ℕ) : ℝ) = (u : ℝ) * Real.sqrt (d : ℝ) := by
        push_cast
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (Nat.cast_nonneg u), mul_comm]
      have hd_mem : Real.sqrt (d : ℝ) ∈ sqrtSubfield [] := by
        refine mem_sqrtSubfield_nil_iff.mpr ⟨q / (u : ℚ), ?_⟩
        push_cast
        field_simp [hu_r]
        linarith [hq, hsqrt_eq]
      have hd1 : d = 1 := by
        by_contra hd1
        exact List.not_mem_nil ((sqrt_mem_sqrtSubfield_iff (by simp) hd).mp hd_mem
          d.minFac (Nat.minFac_prime hd1) (Nat.minFac_dvd d))
      rw [hd1, one_mul]
      exact ⟨u, by ring⟩
  · rintro ⟨u, rfl⟩
    refine ⟨(u : ℚ), ?_⟩
    push_cast
    rw [← sq, Real.sqrt_sq (Nat.cast_nonneg u)]

/-! ### 3. Base-`H` Separation Weights and Complex Integer Square Roots -/

/-- Radix separation base `sepBase B = 1 + ∑ i, (B i) ^ 2` for `B : Fin k → ℤ`. -/
public def sepBase {k : ℕ} (B : Fin k → ℤ) : ℤ := 1 + ∑ i : Fin k, (B i) ^ 2

/-- At `k = 0`, the separation base equals `1`. -/
@[scoped simp] public theorem sepBase_zero (B : Fin 0 → ℤ) : sepBase B = 1 := by simp [sepBase]

/-- The separation base `sepBase B` is always at least `1`. -/
public theorem one_le_sepBase {k : ℕ} (B : Fin k → ℤ) : 1 ≤ sepBase B := by
  unfold sepBase
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (B i)]

/-- Whenever at least one coordinate `B i` is nonzero, `2 ≤ sepBase B`. -/
public theorem two_le_sepBase_of_ne_zero {k : ℕ} {B : Fin k → ℤ} {i : Fin k} (hi : B i ≠ 0) : 2 ≤
    sepBase B := by
  unfold sepBase
  have hbi_pos : 1 ≤ (B i) ^ 2 := by nlinarith [Int.one_le_abs hi, sq_abs (B i)]
  linarith [Finset.single_le_sum (fun j _ ↦ sq_nonneg (B j)) (Finset.mem_univ i)]

/-- Every input coordinate satisfies the strict bound `|B i| < sepBase B`. -/
public theorem abs_lt_sepBase {k : ℕ} (B : Fin k → ℤ) (i : Fin k) : |B i| < sepBase B := by
  unfold sepBase
  have habs_sq : |B i| ≤ (B i) ^ 2 := by
    by_cases h0 : B i = 0
    · simp [h0]
    · nlinarith [Int.one_le_abs h0, sq_abs (B i)]
  linarith [Finset.single_le_sum (fun j _ ↦ sq_nonneg (B j)) (Finset.mem_univ i)]

/-- **Base-`H` Digit Non-Vanishing**: bounded nonzero digits yield a nonzero base-`H` sum. -/
public theorem sum_mul_pow_ne_zero_of_abs_lt {k : ℕ} {H : ℤ} (hH : 2 ≤ H) {I : Finset (Fin k)}
    (hI : I.Nonempty) {u : Fin k → ℤ} (hu : ∀ i ∈ I, 1 ≤ |u i| ∧ |u i| < H) :
    ∑ i ∈ I, u i * H ^ (i.val + 1) ≠ 0 := by
  intro hsum
  let m : Fin k := I.min' hI
  have hm_mem : m ∈ I := Finset.min'_mem I hI
  have hsplit : u m * H ^ (m.val + 1) + ∑ i ∈ I.erase m, u i * H ^ (i.val + 1) = 0 :=
    (Finset.add_sum_erase I (fun i ↦ u i * H ^ (i.val + 1)) hm_mem).trans hsum
  let q : ℤ := ∑ i ∈ I.erase m, u i * H ^ (i.val - m.val - 1)
  have herase : ∑ i ∈ I.erase m, u i * H ^ (i.val + 1) = H ^ (m.val + 1) * (H * q) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : m.val < i.val := Nat.lt_of_le_of_ne (Finset.min'_le I i (Finset.mem_erase.mp hi).2)
      (fun hv ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hv.symm))
    rw [show i.val + 1 = (m.val + 1) + 1 + (i.val - m.val - 1) by omega, pow_add, pow_add, pow_one]
    ring
  rw [herase] at hsplit
  have hum_eq : u m = H * (-q) := by
    have hfac : H ^ (m.val + 1) * (u m + H * q) = 0 := by linarith
    have h0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero (m.val + 1) (by omega))
    linarith
  have hq_ne : -q ≠ 0 := fun hq0 ↦ by
    rw [hq0, mul_zero] at hum_eq
    have h1 := (hu m hm_mem).1
    rw [hum_eq, abs_zero] at h1
    omega
  have hH_le : H ≤ |u m| := by
    rw [hum_eq, abs_mul, abs_of_nonneg (by omega : 0 ≤ H)]
    nlinarith [Int.one_le_abs hq_ne]
  exact absurd hH_le (not_le_of_gt (hu m hm_mem).2)

/-- Principal complex square root of `b : ℤ` (`√b` for `0 ≤ b`, `i * √(-b)` for `b < 0`). -/
public noncomputable def cpxSqrtInt (b : ℤ) : ℂ :=
  if 0 ≤ b then (Real.sqrt (b : ℝ) : ℂ) else Complex.I * (Real.sqrt (-b : ℝ) : ℂ)

/-- At `0`, `cpxSqrtInt 0 = 0`. -/
@[scoped simp] public theorem cpxSqrtInt_zero : cpxSqrtInt 0 = 0 := by simp [cpxSqrtInt]

/-- At `1`, `cpxSqrtInt 1 = 1`. -/
@[scoped simp] public theorem cpxSqrtInt_one : cpxSqrtInt 1 = 1 := by simp [cpxSqrtInt]

/-- For `0 ≤ b`, `cpxSqrtInt b` is the real cast `√b`. -/
public theorem cpxSqrtInt_of_nonneg {b : ℤ} (hb : 0 ≤ b) : cpxSqrtInt b = (Real.sqrt (b : ℝ) : ℂ)
    := by simp [cpxSqrtInt, hb]

/-- For `b < 0`, `cpxSqrtInt b = i * √(-b)`. -/
public theorem cpxSqrtInt_of_neg {b : ℤ} (hb : b < 0) : cpxSqrtInt b = Complex.I * (Real.sqrt (-b :
    ℝ) : ℂ) := by simp [cpxSqrtInt, not_le_of_gt hb]

/-- Squaring `cpxSqrtInt b` recovers `(b : ℂ)` for every integer `b : ℤ`. -/
@[scoped simp] public theorem sq_cpxSqrtInt (b : ℤ) : (cpxSqrtInt b) ^ 2 = (b : ℂ) := by
  by_cases hb : 0 ≤ b
  · rw [cpxSqrtInt_of_nonneg hb]
    norm_cast
    exact Real.sq_sqrt (by exact_mod_cast hb)
  · have hb_neg : b < 0 := lt_of_not_ge hb
    rw [cpxSqrtInt_of_neg hb_neg, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (by linarith [show (b : ℝ) < 0 by exact_mod_cast hb_neg])]
    push_cast
    ring

private lemma intCast_mul_cpxSqrtInt_im_of_nonneg (a : ℤ) {b : ℤ} (hb : 0 ≤ b) : ((a : ℂ) *
    cpxSqrtInt b).im = 0 := by
  rw [cpxSqrtInt_of_nonneg hb, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_im]

private lemma intCast_mul_cpxSqrtInt_im_of_neg (a : ℤ) {b : ℤ} (hb : b < 0) : ((a : ℂ) * cpxSqrtInt
    b).im = (a : ℝ) * Real.sqrt ((b.natAbs : ℕ) : ℝ) := by
  have hz : -b = (b.natAbs : ℤ) := by omega
  have hna : -(b : ℝ) = ((b.natAbs : ℕ) : ℝ) := by
    rw [← Int.cast_neg, hz, Int.cast_natCast]
  rw [cpxSqrtInt_of_neg hb, hna, ← mul_assoc, mul_comm (a : ℂ) Complex.I, mul_assoc,
    ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.I_mul_im, Complex.ofReal_re]

private lemma intCast_mul_cpxSqrtInt_re_of_nonneg (a : ℤ) {b : ℤ} (hb : 0 ≤ b) : ((a : ℂ) *
    cpxSqrtInt b).re = (a : ℝ) * Real.sqrt (b : ℝ) := by
  rw [cpxSqrtInt_of_nonneg hb, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_re]

private noncomputable def natSqfreeCore (n : ℕ) : ℕ :=
  if hn : 1 ≤ n then (exists_squarefree_mul_sq hn).choose else 1

private noncomputable def natSqFactor (n : ℕ) : ℕ :=
  if hn : 1 ≤ n then (exists_squarefree_mul_sq hn).choose_spec.choose else 0

private lemma natSqfreeCore_decomp {n : ℕ} (hn : 1 ≤ n) : Squarefree (natSqfreeCore n) ∧ 1 ≤
    natSqfreeCore n ∧ 1 ≤ natSqFactor n ∧ natSqFactor n ≤ n ∧ n = natSqfreeCore n * (natSqFactor n)
    ^ 2 := by
  simp only [natSqfreeCore, natSqFactor, hn, ↓reduceDIte]
  exact (exists_squarefree_mul_sq hn).choose_spec.choose_spec

private lemma sqrt_eq_natSqFactor_mul {n : ℕ} (hn : 1 ≤ n) : Real.sqrt (n : ℝ) = (natSqFactor n :
    ℝ) * Real.sqrt (natSqfreeCore n : ℝ) := by
  obtain ⟨-, -, -, -, hdecomp⟩ := natSqfreeCore_decomp hn
  conv_lhs => rw [hdecomp]
  push_cast
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), mul_comm]

private lemma not_mem_of_sum_weighted_sqrt_eq_rat {k : ℕ} {B : Fin k → ℤ} {ε : Fin k → ℤ} (hε : ∀
    i, ε i = 1 ∨ ε i = -1) {I : Finset (Fin k)} {q₀ : ℚ} (hI_ne : ∀ i ∈ I, B i ≠ 0) (hd1 : q₀ = 0 ∨
    ∀ i ∈ I, natSqfreeCore (B i).natAbs ≠ 1) (hsum : ∑ i ∈ I, ((ε i * (natSqFactor (B i).natAbs :
    ℤ) * (sepBase B) ^ (i.val + 1) : ℤ) : ℝ) * Real.sqrt (natSqfreeCore (B i).natAbs : ℝ) =
      (q₀ : ℝ))
    : ∀ i₀, i₀ ∉ I := by
  intro i₀ hi₀
  have hH2 : 2 ≤ sepBase B := two_le_sepBase_of_ne_zero (hI_ne i₀ hi₀)
  let d_fn : Fin k → ℕ := fun i ↦ natSqfreeCore (B i).natAbs
  let S : Finset ℕ := insert 1 (I.image d_fn)
  have hS_sq : ∀ m ∈ S, Squarefree m := fun m hm ↦ by
    rcases Finset.mem_insert.mp hm with rfl | hmem
    · exact squarefree_one
    · rcases Finset.mem_image.mp hmem with ⟨i, hi, rfl⟩
      exact (natSqfreeCore_decomp
        (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (hI_ne i hi)))).1
  let fib (m : ℕ) : ℚ := ∑ i ∈ I.filter (fun i ↦ d_fn i = m),
    ((ε i * (natSqFactor (B i).natAbs : ℤ) * (sepBase B) ^ (i.val + 1) : ℤ) : ℚ)
  let coeff (m : ℕ) : ℚ := (if m = 1 then -q₀ else 0) + fib m
  have hfib_sum : ∑ m ∈ S, (fib m : ℝ) * Real.sqrt (m : ℝ) = (q₀ : ℝ) := by
    have himg : ∑ m ∈ I.image d_fn, (fib m : ℝ) * Real.sqrt (m : ℝ) = (q₀ : ℝ) := by
      rw [← hsum, ← Finset.sum_fiberwise_of_maps_to (fun i hi ↦ Finset.mem_image_of_mem d_fn hi)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [fib, Rat.cast_sum, Rat.cast_intCast, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [← (Finset.mem_filter.mp hi).2]
    by_cases h1 : 1 ∈ I.image d_fn
    · dsimp only [S]
      rwa [Finset.insert_eq_of_mem h1]
    · rw [Finset.sum_insert h1, himg]
      have hf1 : fib 1 = 0 := Finset.sum_eq_zero fun i hi ↦
        False.elim (h1 ((Finset.mem_filter.mp hi).2 ▸
          Finset.mem_image_of_mem d_fn (Finset.mem_filter.mp hi).1))
      simp [hf1]
  have htot : ∑ m ∈ S, (coeff m : ℝ) * Real.sqrt (m : ℝ) = 0 := by
    have h1_part : ∑ m ∈ S, ((if m = 1 then -q₀ else 0 : ℚ) : ℝ) * Real.sqrt (m : ℝ) = -(q₀ : ℝ) :=
        by
      rw [← Finset.add_sum_erase S _ (Finset.mem_insert_self 1 _),
        Finset.sum_eq_zero fun m hm ↦ by simp [(Finset.mem_erase.mp hm).1]]
      simp
    have hadd : ∑ m ∈ S, (coeff m : ℝ) * Real.sqrt (m : ℝ) = (∑ m ∈ S, ((if m = 1 then -q₀ else 0
        : ℚ) : ℝ) * Real.sqrt (m : ℝ)) + ∑ m ∈ S, (fib m : ℝ) * Real.sqrt (m : ℝ) := by
      simp only [coeff, Rat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith [hadd, h1_part, hfib_sum]
  have hc0 := sum_rat_mul_sqrt_squarefree_eq_zero hS_sq htot (d_fn i₀)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem d_fn hi₀))
  have hfib0 : fib (d_fn i₀) = 0 := by
    have hlead0 : (if d_fn i₀ = 1 then -q₀ else 0) = 0 := by
      rcases hd1 with rfl | hne1
      · simp
      · have hne : d_fn i₀ ≠ 1 := hne1 i₀ hi₀
        simp [hne]
    simpa [coeff, hlead0] using hc0
  let J : Finset (Fin k) := I.filter (fun i ↦ d_fn i = d_fn i₀)
  have hJ_sum : ∑ i ∈ J, (ε i * (natSqFactor (B i).natAbs : ℤ)) * (sepBase B) ^ (i.val + 1) = 0 :=
    Int.cast_eq_zero.mp (by simpa [fib, J, mul_assoc] using hfib0 :
      ((∑ i ∈ J, (ε i * (natSqFactor (B i).natAbs : ℤ)) * (sepBase B) ^ (i.val + 1) : ℤ) : ℚ) = 0)
  refine sum_mul_pow_ne_zero_of_abs_lt (I := J)
    (u := fun i ↦ ε i * (natSqFactor (B i).natAbs : ℤ)) hH2
    ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, rfl⟩⟩ (fun i hi ↦ ?_) hJ_sum
  obtain ⟨-, -, hu1, hu_le, -⟩ := natSqfreeCore_decomp
    (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (hI_ne i (Finset.mem_filter.mp hi).1)))
  have hε1 : |ε i| = 1 := by
    rcases hε i with h1 | hm1
    · simp [h1]
    · simp [hm1]
  rw [abs_mul, hε1, one_mul, Nat.abs_cast]
  have hle_abs : ((natSqFactor (B i).natAbs : ℕ) : ℤ) ≤ |B i| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hu_le
  exact ⟨by exact_mod_cast hu1, lt_of_le_of_lt hle_abs (abs_lt_sepBase B i)⟩

/-- **Base-`H` Signed Complex Square-Root Rationality Criterion**: for any `B : Fin k → ℤ` and
any sign vector `ε : Fin k → ℤ` with `ε i ∈ {1, -1}`, the weighted sum
`∑ i, ε i * (sepBase B) ^ (i + 1) * cpxSqrtInt (B i)` belongs to `ℚ ↪ ℂ` if and only if every
`B i` is a square in `ℤ`. -/
public theorem signed_cpxSqrt_sum_mem_rat_iff {k : ℕ} (B : Fin k → ℤ) {ε : Fin k → ℤ} (hε : ∀ i :
    Fin k, ε i = 1 ∨
      ε i = -1) : (∑ i : Fin k, (ε i : ℂ) * (sepBase B : ℂ) ^ (i.val + 1) * cpxSqrtInt
    (B i)) ∈ Set.range ((↑) : ℚ → ℂ) ↔ ∀ i : Fin k, IsSquare (B i) := by
  constructor
  · rintro ⟨q, hq⟩
    have hcoef_c : ∀ i : Fin k, (ε i : ℂ) * (sepBase B : ℂ) ^ (i.val + 1) = ((ε i * (sepBase B) ^
        (i.val + 1) : ℤ) : ℂ) := by
      intro i
      push_cast
      rfl
    have hall_nonneg : ∀ i : Fin k, 0 ≤ B i := fun i₀ ↦ by
      by_contra hi₀_neg
      push Not at hi₀_neg
      let I_neg : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ B i < 0)
      have him0 : (∑ i : Fin k, (ε i : ℂ) * (sepBase B : ℂ) ^ (i.val + 1) * cpxSqrtInt (B i)).im = 0
          := by
        rw [← hq, Complex.ratCast_im]
      rw [Complex.im_sum,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ B i < 0)] at him0
      have hpos0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ B i < 0), ((ε i : ℂ) * (sepBase B :
          ℂ) ^ (i.val + 1) * cpxSqrtInt (B i)).im = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hcoef_c i]
          exact intCast_mul_cpxSqrtInt_im_of_nonneg _ (le_of_not_gt (Finset.mem_filter.mp hi).2)
      rw [hpos0, add_zero] at him0
      have him_neg : ∑ i ∈ I_neg, ((ε i * (natSqFactor (B i).natAbs : ℤ) * (sepBase B) ^ (i.val + 1)
          : ℤ) : ℝ) * Real.sqrt (natSqfreeCore (B i).natAbs : ℝ) = ((0 : ℚ) : ℝ) := by
        rw [Rat.cast_zero, ← him0]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hbi : B i < 0 := (Finset.mem_filter.mp hi).2
        rw [hcoef_c i, intCast_mul_cpxSqrtInt_im_of_neg _ hbi, sqrt_eq_natSqFactor_mul
          (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (ne_of_lt hbi)))]
        push_cast
        ring
      exact not_mem_of_sum_weighted_sqrt_eq_rat hε
        (fun i hi ↦ ne_of_lt (Finset.mem_filter.mp hi).2) (Or.inl rfl) him_neg i₀
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_neg⟩)
    intro i₀
    by_contra hi₀_nsq
    let I_nsq : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ ¬ IsSquare (B i))
    have hre_q : (∑ i : Fin k, (ε i : ℂ) * (sepBase B : ℂ) ^ (i.val + 1) * cpxSqrtInt (B i)).re = (q
        : ℝ) := by
      rw [← hq, Complex.ratCast_re]
    rw [Complex.re_sum] at hre_q
    have hre_split : (∑ i ∈ I_nsq, (ε i : ℝ) * (sepBase B : ℝ) ^ (i.val +
      1) * Real.sqrt (B i : ℝ)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ ¬ IsSquare (B i)), (ε i : ℝ) * (sepBase B : ℝ)
        ^ (i.val + 1) * Real.sqrt (B i : ℝ)) = (q : ℝ) := by
      rw [Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ ¬ IsSquare (B i)),
        ← hre_q]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoef_c i, intCast_mul_cpxSqrtInt_re_of_nonneg _ (hall_nonneg i)]
      push_cast
      rfl
    have hsq_mem : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ ¬ IsSquare (B i)), (ε i : ℝ) *
        (sepBase B : ℝ) ^ (i.val + 1) * Real.sqrt (B i : ℝ) ∈ sqrtSubfield [] := by
      refine (sqrtSubfield []).sum_mem fun i hi ↦ ?_
      rcases not_not.mp (Finset.mem_filter.mp hi).2 with ⟨r_i, hri⟩
      rw [hri, Int.cast_mul, ← sq, Real.sqrt_sq_eq_abs, ← Int.cast_abs]
      exact (sqrtSubfield []).mul_mem
        ((sqrtSubfield []).mul_mem (intCast_mem (sqrtSubfield []) (ε i))
          ((sqrtSubfield []).pow_mem (intCast_mem (sqrtSubfield []) (sepBase B)) (i.val + 1)))
        (intCast_mem (sqrtSubfield []) |r_i|)
    rcases mem_sqrtSubfield_nil_iff.mp hsq_mem with ⟨q_sq, hq_sq⟩
    have hI_ne : ∀ i ∈ I_nsq, B i ≠ 0 :=
      fun i hi h0 ↦ (Finset.mem_filter.mp hi).2 (h0 ▸ ⟨0, by ring⟩)
    have hd_ne_1 : ∀ i ∈ I_nsq, natSqfreeCore (B i).natAbs ≠ 1 := fun i hi hd1 ↦ by
      obtain ⟨-, -, -, -, hdec⟩ := natSqfreeCore_decomp
        (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (hI_ne i hi)))
      refine (Finset.mem_filter.mp hi).2 ⟨natSqFactor (B i).natAbs, ?_⟩
      have habs : B i = ((B i).natAbs : ℤ) := (Int.natAbs_of_nonneg (hall_nonneg i)).symm
      conv_lhs => rw [habs, hdec, hd1, one_mul]
      push_cast
      ring
    have hsum_nsq : ∑ i ∈ I_nsq, ((ε i * (natSqFactor (B i).natAbs : ℤ) * (sepBase B) ^ (i.val +
      1) :
        ℤ) : ℝ) * Real.sqrt (natSqfreeCore (B i).natAbs : ℝ) = ((q - q_sq : ℚ) : ℝ) := by
      have hcongr : ∑ i ∈ I_nsq, ((ε i * (natSqFactor (B i).natAbs : ℤ) * (sepBase B) ^ (i.val +
        1) :
          ℤ) : ℝ) * Real.sqrt (natSqfreeCore (B i).natAbs : ℝ) = ∑ i ∈ I_nsq, (ε i : ℝ) * (sepBase
          B : ℝ) ^ (i.val + 1) * Real.sqrt (B i : ℝ) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hbi_r : (B i : ℝ) = ((B i).natAbs : ℝ) :=
          congrArg (Int.cast (R := ℝ)) (Int.natAbs_of_nonneg (hall_nonneg i)).symm
        rw [hbi_r, sqrt_eq_natSqFactor_mul
          (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (hI_ne i hi)))]
        push_cast
        ring
      rw [hcongr, Rat.cast_sub]
      linarith [hre_split, hq_sq]
    exact not_mem_of_sum_weighted_sqrt_eq_rat hε hI_ne (Or.inr hd_ne_1) hsum_nsq i₀
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_nsq⟩)
  · intro hall
    choose r hr using hall
    refine ⟨∑ i : Fin k, ((ε i * (sepBase B) ^ (i.val + 1) * |r i| : ℤ) : ℚ), ?_⟩
    simp only [Rat.cast_sum, Rat.cast_intCast]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsqrt_ri : Real.sqrt (B i : ℝ) = ((|r i| : ℤ) : ℝ) := by
      rw [hr i, Int.cast_mul, ← sq, Real.sqrt_sq_eq_abs, ← Int.cast_abs]
    rw [cpxSqrtInt_of_nonneg (hr i ▸ mul_self_nonneg (r i)), hsqrt_ri]
    simp only [Complex.ofReal_intCast, Int.cast_mul, Int.cast_pow]

/-! ### 4. Inductive Monic Square-Elimination Polynomial -/

private noncomputable def parityShift {R : Type*} [CommRing R] (oddPart : Bool) (p : Polynomial R)
    (d : R) : Polynomial R :=
  p.sum fun m a ↦ ∑ j ∈ Finset.range (m + 1), if decide (Even j) = !oddPart then
      Polynomial.C (a * (m.choose j : R) * d ^ (j / 2)) * Polynomial.X ^ (m - j)
    else 0

private noncomputable def quadNormPoly {R : Type*} [CommRing R] (p : Polynomial R) (d : R) :
    Polynomial R :=
  (parityShift false p d) ^ 2 - Polynomial.C d * (parityShift true p d) ^ 2

private lemma parityShift_eq_sum_range {R : Type*} [CommRing R] (oddPart : Bool) (p : Polynomial R)
    (d : R) {N : ℕ} (hN : p.natDegree ≤ N) : parityShift oddPart p d = ∑ m ∈ Finset.range (N + 1),
    ∑ j ∈ Finset.range (m + 1), if decide (Even j) = !oddPart then Polynomial.C (p.coeff m *
    (m.choose j : R) * d ^ (j / 2)) * Polynomial.X ^ (m - j) else 0 := by
  refine Polynomial.sum_eq_of_subset _ (fun m ↦ Finset.sum_eq_zero fun j _ ↦ ?_) (fun m hm ↦
    Finset.mem_range.mpr
      (Nat.lt_succ_of_le (le_trans (Polynomial.le_natDegree_of_mem_supp m hm) hN)))
  split_ifs
  · simp
  · simp

private lemma parityShift_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (oddPart :
    Bool) (p : Polynomial R) (d : R) : (parityShift oddPart p d).map f = parityShift oddPart (p.map
    f) (f d) := by
  rw [parityShift_eq_sum_range oddPart p d le_rfl,
    parityShift_eq_sum_range oddPart (p.map f) (f d) Polynomial.natDegree_map_le]
  simp only [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · simp [Polynomial.coeff_map, map_mul, map_pow, map_natCast]
  · simp

private lemma quadNormPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p :
    Polynomial R) (d : R) : (quadNormPoly p d).map f = quadNormPoly (p.map f) (f d) := by
  simp only [quadNormPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_C, parityShift_map]

private lemma eval₂_parityShift {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (oddPart :
    Bool) (p : Polynomial R) (d : R) (x : S) : Polynomial.eval₂ f x (parityShift oddPart p d) = ∑ m
    ∈ Finset.range (p.natDegree + 1), ∑ j ∈ Finset.range (m + 1), if decide (Even j) = !oddPart
    then f (p.coeff m) * (m.choose j : S) * (f d) ^ (j / 2) * x ^ (m - j) else 0 := by
  rw [parityShift_eq_sum_range oddPart p d le_rfl]
  let ev : Polynomial R →+* S := Polynomial.eval₂RingHom f x
  change ev _ = _
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · simp [ev, Polynomial.eval₂_C, map_mul, map_pow, map_natCast]
  · simp [ev]

private lemma eval₂_shift_decomp {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p :
    Polynomial R) (d : R) (x γ : S) (hγ : γ ^ 2 = f d) : Polynomial.eval₂ f (x + γ) p =
    Polynomial.eval₂ f x (parityShift false p d) + γ * Polynomial.eval₂ f x (parityShift true p d)
    := by
  rw [Polynomial.eval₂_eq_sum, eval₂_parityShift, eval₂_parityShift,
    Polynomial.sum_eq_of_subset _ (fun _ ↦ by rw [map_zero, zero_mul]) (fun m hm ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp m hm))),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, add_comm x γ, add_pow γ x m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : Even j
  · have hj_eq : j = 2 * (j / 2) := Exists.elim hj fun t ht ↦ by omega
    have hpow : γ ^ j = (f d) ^ (j / 2) := by conv_lhs => rw [hj_eq, pow_mul, hγ]
    simp [hj, hpow]
    ring
  · have hj_eq : j = 2 * (j / 2) + 1 := Exists.elim (Nat.not_even_iff_odd.mp hj) fun t ht ↦ by omega
    have hpow : γ ^ j = γ * (f d) ^ (j / 2) := by
      conv_lhs => rw [hj_eq, pow_succ, pow_mul, hγ]
      ring
    simp [hj, hpow]
    ring

private lemma eval₂_quadNormPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : Polynomial R) (d : R) (x γ : S) (hγ : γ ^ 2 = f d) :
    Polynomial.eval₂ f x (quadNormPoly p d) =
      Polynomial.eval₂ f (x + γ) p * Polynomial.eval₂ f (x - γ) p := by
  have h1 := eval₂_shift_decomp f p d x γ hγ
  have h2 := sub_eq_add_neg x γ ▸ eval₂_shift_decomp f p d x (-γ) (by rwa [neg_sq])
  unfold quadNormPoly
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  rw [h1, h2, ← hγ]
  ring

private lemma quadNormPoly_monic_and_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    {p : Polynomial R} (hp : p.Monic) {n : ℕ} (hn_deg : p.natDegree = n) (hn_pos : 1 ≤ n) (d : R) :
    (quadNormPoly p d).Monic ∧ (quadNormPoly p d).natDegree = 2 * n := by
  let term (m j : ℕ) : Polynomial R := if decide (Even j) = !false then
      Polynomial.C (p.coeff m * (m.choose j : R) * d ^ (j / 2)) * Polynomial.X ^ (m - j) else 0
  have hev_sub : (parityShift false p d - Polynomial.X ^ n).degree < (n : WithBot ℕ) := by
    have hexp : parityShift false p d = (∑ m ∈ Finset.range n, ∑ j ∈ Finset.range (m + 1), term m
        j) + (term n 0 + ∑ j ∈ (Finset.range (n + 1)).erase 0, term n j) := by
      rw [parityShift_eq_sum_range false p d (le_of_eq hn_deg), Finset.sum_range_succ,
        ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ n))]
    have htop : term n 0 = Polynomial.X ^ n := by
      simp [term, (hn_deg ▸ Polynomial.coeff_natDegree).trans hp.leadingCoeff]
    rw [show parityShift false p d - Polynomial.X ^ n = (∑ m ∈ Finset.range n,
        ∑ j ∈ Finset.range (m + 1), term m j) + ∑ j ∈ (Finset.range (n + 1)).erase 0, term n j by
      rw [hexp, htop]
      ring]
    have hlt_n : ((n - 1 : ℕ) : WithBot ℕ) < (n : WithBot ℕ) := Nat.cast_lt.mpr (by omega)
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) (lt_of_le_of_lt ?_ hlt_n)
      refine Finset.sup_le fun m hm ↦
        le_trans (Polynomial.degree_sum_le _ _) (Finset.sup_le fun j _ ↦ ?_)
      dsimp only [term]
      split_ifs
      · have hm_lt : m < n := Finset.mem_range.mp hm
        exact le_trans (Polynomial.degree_C_mul_X_pow_le _ _) (Nat.cast_le.mpr (by omega))
      · simp
    · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) (lt_of_le_of_lt ?_ hlt_n)
      refine Finset.sup_le fun j hj ↦ ?_
      dsimp only [term]
      split_ifs
      · have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        exact le_trans (Polynomial.degree_C_mul_X_pow_le _ _) (Nat.cast_le.mpr (by omega))
      · simp
  have hev_eq : parityShift false p d = Polynomial.X ^ n + (parityShift false p d - Polynomial.X ^
      n) := by ring
  have hev_monic : (parityShift false p d).Monic := hev_eq ▸ Polynomial.monic_X_pow_add hev_sub
  have hev_deg : (parityShift false p d).natDegree = n := by
    rw [hev_eq]
    exact Polynomial.natDegree_eq_of_degree_eq_some
      ((Polynomial.degree_add_eq_left_of_degree_lt
          ((Polynomial.degree_X_pow (R := R) n).symm ▸ hev_sub)).trans
        (Polynomial.degree_X_pow (R := R) n))
  have hev_sq_monic : ((parityShift false p d) ^ 2).Monic := hev_monic.pow 2
  have hev_sq_wb : ((parityShift false p d) ^ 2).degree = ((2 * n : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hev_sq_monic.ne_zero, hev_monic.natDegree_pow 2, hev_deg]
  have hod_deg_le : (parityShift true p d).degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
    rw [parityShift_eq_sum_range true p d (le_of_eq hn_deg)]
    refine le_trans (Polynomial.degree_sum_le _ _) (Finset.sup_le fun m hm ↦ ?_)
    refine le_trans (Polynomial.degree_sum_le _ _) (Finset.sup_le fun j hj ↦ ?_)
    split_ifs with hodd
    · have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hj0 : j ≠ 0 := fun h0 ↦ by simp [h0] at hodd
      exact le_trans (Polynomial.degree_C_mul_X_pow_le _ _) (Nat.cast_le.mpr (by omega))
    · simp
  have hsub_lt : (Polynomial.C d * (parityShift true p d) ^ 2).degree < ((parityShift false p d) ^
      2).degree := by
    rw [hev_sq_wb]
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _)
      (lt_of_le_of_lt (add_le_add Polynomial.degree_C_le (Polynomial.degree_pow_le _ 2)) ?_)
    have hbound : (0 : WithBot ℕ) + 2 • (parityShift true p d).degree ≤ ((2 * (n - 1) : ℕ) :
        WithBot ℕ) := by
      rw [zero_add]
      exact le_trans (nsmul_le_nsmul_right hod_deg_le 2) (by norm_cast)
    exact lt_of_le_of_lt hbound (Nat.cast_lt.mpr (by omega))
  refine ⟨hev_sq_monic.sub_of_left hsub_lt, Polynomial.natDegree_eq_of_degree_eq_some ?_⟩
  unfold quadNormPoly
  exact (Polynomial.degree_sub_eq_left_of_degree_lt hsub_lt).trans hev_sq_wb

/-- Universal degree-`2 ^ k` square-elimination polynomial over any commutative ring `R`, such
that when `(γ i) ^ 2 = c i`, evaluating `sqElimPoly k c` at `X` equals
`∏ ε : Fin k → Bool, (X - ∑ i, (±1) * γ i)`. -/
public noncomputable def sqElimPoly {R : Type*} [CommRing R] : (k : ℕ) → (Fin k → R) → Polynomial R
  | 0, _ => Polynomial.X
  | k + 1, c => quadNormPoly (sqElimPoly k (c ∘ Fin.castSucc)) (c (Fin.last k))

/-- At `k = 0`, `sqElimPoly 0 c = X`. -/
@[scoped simp] public theorem sqElimPoly_zero {R : Type*} [CommRing R] (c : Fin 0 → R) : sqElimPoly
    0 c = Polynomial.X := by rfl

/-- `sqElimPoly k c` commutes with every ring homomorphism `f : R →+* S`. -/
public theorem sqElimPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) (c :
    Fin k → R) : (sqElimPoly k c).map f = sqElimPoly k (f ∘ c) := by
  induction k with
  | zero => simp [sqElimPoly]
  | succ k ih =>
    simp only [sqElimPoly]
    rw [quadNormPoly_map, ih (c ∘ Fin.castSucc)]
    rfl

private lemma sqElimPoly_monic_and_natDegree_nontrivial {R : Type*} [CommRing R] [Nontrivial R] (k
    : ℕ) (c : Fin k → R) : (sqElimPoly k c).Monic ∧ (sqElimPoly k c).natDegree = 2 ^ k := by
  induction k with
  | zero => exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
  | succ k ih =>
    obtain ⟨hm, hd⟩ := ih (c ∘ Fin.castSucc)
    obtain ⟨hm', hd'⟩ := quadNormPoly_monic_and_natDegree hm hd
      (Nat.one_le_pow k 2 (by decide)) (c (Fin.last k))
    refine ⟨hm', ?_⟩
    change (quadNormPoly _ _).natDegree = 2 ^ (k + 1)
    rw [hd', pow_succ']

/-- Over any commutative ring `R`, `sqElimPoly k c` is monic. -/
public theorem sqElimPoly_monic {R : Type*} [CommRing R] (k : ℕ) (c : Fin k → R) : (sqElimPoly k
    c).Monic := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · exact (sqElimPoly_monic_and_natDegree_nontrivial k c).1

/-- Over any nontrivial commutative ring `R`, `(sqElimPoly k c).natDegree = 2 ^ k`. -/
public theorem sqElimPoly_natDegree {R : Type*} [CommRing R] [Nontrivial R] (k : ℕ) (c : Fin k → R)
    : (sqElimPoly k c).natDegree = 2 ^ k :=
  (sqElimPoly_monic_and_natDegree_nontrivial k c).2

/-- Over any nontrivial commutative ring `R`, `(sqElimPoly k c).degree = 2 ^ k`. -/
public theorem sqElimPoly_degree {R : Type*} [CommRing R] [Nontrivial R] (k : ℕ) (c : Fin k → R) :
    (sqElimPoly k c).degree = ((2 ^ k : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (sqElimPoly_monic k c).ne_zero, sqElimPoly_natDegree k c]

/-- Over any commutative ring `R`, `(sqElimPoly k c).natDegree ≤ 2 ^ k`. -/
public theorem sqElimPoly_natDegree_le {R : Type*} [CommRing R] (k : ℕ) (c : Fin k → R) :
    (sqElimPoly k c).natDegree ≤ 2 ^ k := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · rw [Subsingleton.elim (sqElimPoly k c) 0, Polynomial.natDegree_zero]
    exact Nat.zero_le (2 ^ k)
  · exact le_of_eq (sqElimPoly_natDegree k c)

/-- **Signed-Root Product Identity (`eval₂` form)**: whenever `(γ i) ^ 2 = f (c i)` for all
`i : Fin k`, evaluating `sqElimPoly k c` via `f : R →+* S` at `x : S` yields the `2 ^ k`-fold
product over all sign vectors `ε : Fin k → Bool`. -/
public theorem eval₂_sqElimPoly_eq_prod {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {k :
    ℕ} (c : Fin k → R) (x : S) {γ : Fin k → S} (hγ : ∀ i : Fin k, (γ i) ^ 2 = f (c i)) :
    Polynomial.eval₂ f x (sqElimPoly k c) = ∏ ε : Fin k → Bool, (x - ∑ i : Fin k, (if ε i then (1 :
    S) else -1) * γ i) := by
  induction k generalizing x with
  | zero => simp [sqElimPoly]
  | succ k ih =>
    simp only [sqElimPoly]
    rw [eval₂_quadNormPoly f _ (c (Fin.last k)) x (γ (Fin.last k)) (hγ (Fin.last k)),
      ih (c ∘ Fin.castSucc) (x + γ (Fin.last k)) (fun i ↦ hγ i.castSucc),
      ih (c ∘ Fin.castSucc) (x - γ (Fin.last k)) (fun i ↦ hγ i.castSucc)]
    let e : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun ε ↦ (Fin.init ε, ε (Fin.last k))
        left_inv := fun p ↦ Prod.ext (by simp) (by simp)
        right_inv := fun ε ↦ Fin.snoc_init_self ε }
    rw [← Fintype.prod_equiv e (fun p : (Fin k → Bool) × Bool ↦
        x - ∑ i : Fin (k + 1), (if e p i then (1 : S) else -1) * γ i)
      (fun ε ↦ x - ∑ i : Fin (k + 1), (if ε i then (1 : S) else -1) * γ i)
      (fun _ ↦ rfl), Fintype.prod_prod_type]
    have hprod_bool : ∀ ε₀ : Fin k → Bool, (∏ b : Bool, (x - ∑ i : Fin (k + 1), (if e (ε₀, b) i
        then (1 : S) else -1) * γ i)) = ((x + γ (Fin.last k)) - ∑ i : Fin k, (if ε₀ i then (1 : S)
        else -1) * γ i.castSucc) * ((x - γ (Fin.last k)) - ∑ i : Fin k, (if ε₀ i then (1 : S) else
        -1) * γ i.castSucc) := by
      intro ε₀
      rw [Fintype.prod_bool]
      have htrue : x - ∑ i : Fin (k + 1), (if e (ε₀, true) i then (1 : S) else -1) * γ i = (x - γ
          (Fin.last k)) - ∑ i : Fin k, (if ε₀ i then (1 : S) else -1) * γ i.castSucc := by
        rw [Fin.sum_univ_castSucc]
        simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte, one_mul]
        ring
      have hfalse : x - ∑ i : Fin (k + 1), (if e (ε₀, false) i then (1 : S) else -1) * γ i = (x + γ
          (Fin.last k)) - ∑ i : Fin k, (if ε₀ i then (1 : S) else -1) * γ i.castSucc := by
        rw [Fin.sum_univ_castSucc]
        simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true,
          ↓reduceIte]
        ring
      rw [htrue, hfalse, mul_comm]
    simp_rw [hprod_bool, Finset.prod_mul_distrib]

/-- **Signed-Root Product Identity (`aeval` form)**: algebraic evaluation of `sqElimPoly k c`
over any `R`-algebra `S` factors into linear signed-root factors whenever `(γ i) ^ 2 = c i`. -/
public theorem aeval_sqElimPoly_eq_prod {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {k :
    ℕ} (c : Fin k → R) (x : S) {γ : Fin k → S} (hγ : ∀ i : Fin k, (γ i) ^ 2 = algebraMap R S (c i))
    : Polynomial.aeval x (sqElimPoly k c) = ∏ ε : Fin k → Bool, (x - ∑ i : Fin k, (if ε i then (1 :
    S) else -1) * γ i) :=
  eval₂_sqElimPoly_eq_prod (algebraMap R S) c x hγ

/-- Explicit formula for `sqElimPoly 1 c = X ^ 2 - C (c 0)`. -/
public theorem sqElimPoly_one {R : Type*} [CommRing R] (c : Fin 1 → R) : sqElimPoly 1 c =
    Polynomial.X ^ 2 - Polynomial.C (c 0) := by
  simp only [sqElimPoly, quadNormPoly]
  have hev : parityShift false (Polynomial.X : Polynomial R) (c (Fin.last 0)) = Polynomial.X := by
    rw [parityShift_eq_sum_range false Polynomial.X _ Polynomial.natDegree_X_le]
    simp [Finset.sum_range_succ]
  have hod : parityShift true (Polynomial.X : Polynomial R) (c (Fin.last 0)) = 1 := by
    rw [parityShift_eq_sum_range true Polynomial.X _ Polynomial.natDegree_X_le]
    simp [Finset.sum_range_succ]
  rw [hev, hod, Fin.last_zero]
  ring

/-- Explicit biquadratic formula for `sqElimPoly 2 c`. -/
public theorem sqElimPoly_two {R : Type*} [CommRing R] (c : Fin 2 → R) : sqElimPoly 2 c =
    Polynomial.X ^ 4 - Polynomial.C (2 * (c 0 + c 1)) * Polynomial.X ^ 2 + Polynomial.C ((c 0 - c
    1) ^ 2) := by
  change quadNormPoly (sqElimPoly 1 (c ∘ Fin.castSucc)) (c (Fin.last 1)) = _
  rw [sqElimPoly_one (c ∘ Fin.castSucc), show (c ∘ Fin.castSucc) 0 = c 0 from rfl,
    show c (Fin.last 1) = c 1 from rfl]
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C (c 0)).natDegree ≤ 2 :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (Polynomial.natDegree_X_pow_le 2) (Polynomial.natDegree_C (c 0) ▸ Nat.zero_le 2))
  have hev : parityShift false (Polynomial.X ^ 2 - Polynomial.C (c 0)) (c 1) = Polynomial.X ^ 2 +
      Polynomial.C (c 1 - c 0) := by
    rw [parityShift_eq_sum_range false _ _ hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Finset.sum_range_succ, Even.zero, even_two, Nat.not_even_one,
      decide_true, decide_false, Bool.not_false, ↓reduceIte, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one, mul_one, pow_zero, tsub_zero, tsub_self]
    norm_num
    ring
  have hod : parityShift true (Polynomial.X ^ 2 - Polynomial.C (c 0)) (c 1) = Polynomial.C 2 *
      Polynomial.X := by
    rw [parityShift_eq_sum_range true _ _ hdeg, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Finset.sum_range_succ, Even.zero, even_two, Nat.not_even_one,
      decide_true, decide_false, Bool.not_true, ↓reduceIte, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, Nat.choose_one_right, Nat.cast_two]
    norm_num
  unfold quadNormPoly
  rw [hev, hod]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
  ring

/-! ### 5. Homogenized Relation-Combining Polynomial and Coprime Nonzero Multiplier -/

/-- Degree-`D` homogenization `∑ j ≤ D, P.coeff j * x ^ j * s ^ (D - j)` of `P : Polynomial R`. -/
public noncomputable def homogEval {R : Type*} [CommRing R] (D : ℕ) (P : Polynomial R) (s x : R) :
    R := ∑ j ∈ Finset.range (D + 1), P.coeff j * x ^ j * s ^ (D - j)

/-- `homogEval` commutes with every ring homomorphism `φ : R →+* S`. -/
public theorem map_homogEval {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (D : ℕ)
    (P : Polynomial R) (s x : R) : φ (homogEval D P s x) = homogEval D (P.map φ) (φ s) (φ x) := by
  simp only [homogEval, map_sum, map_mul, map_pow, Polynomial.coeff_map]

/-- At zero scale `s = 0`, `homogEval D P 0 x = P.coeff D * x ^ D`. -/
@[scoped simp] public theorem homogEval_zero_scale {R : Type*} [CommRing R] (D : ℕ)
    (P : Polynomial R) (x : R) : homogEval D P 0 x = P.coeff D * x ^ D := by
  unfold homogEval
  rw [Finset.sum_range_succ, tsub_self, pow_zero, mul_one,
    Finset.sum_eq_zero fun j hj ↦ by
      rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hj)), mul_zero],
    zero_add]

private lemma homogEval_mul_scale {R : Type*} [CommRing R] {D : ℕ} (P : Polynomial R)
    (hdeg : P.natDegree ≤ D) (s w : R) : homogEval D P s (w * s) = s ^ D * P.eval w := by
  unfold homogEval
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [show P.coeff j * (w * s) ^ j * s ^ (D - j) = P.coeff j * w ^ j * (s ^ j * s ^ (D - j)) by
      ring, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  ring

private lemma homogEval_field_div {K : Type*} [Field K] {D : ℕ} (P : Polynomial K)
    (hdeg : P.natDegree ≤ D) {s : K} (hs : s ≠ 0) (x : K) :
    homogEval D P s x = s ^ D * P.eval (x / s) := by
  conv_lhs => rw [← div_mul_cancel₀ x hs]
  exact homogEval_mul_scale P hdeg s (x / s)

/-- Multivariate polynomial representing `1 + ∑ i, X_i ^ 2` in `MvPolynomial (Fin k ⊕ Fin 3) ℤ`. -/
public noncomputable def sepBasePoly (k : ℕ) : MvPolynomial (Fin k ⊕ Fin 3) ℤ :=
  1 + ∑ i : Fin k, (MvPolynomial.X (Sum.inl i)) ^ 2

/-- Weighted square-input polynomial `(sepBasePoly k) ^ (2 * (i + 1)) * X_i`. -/
public noncomputable def weightedInputPoly (k : ℕ) (i : Fin k) : MvPolynomial (Fin k ⊕ Fin 3) ℤ :=
  (sepBasePoly k) ^ (2 * (i.val + 1)) * MvPolynomial.X (Sum.inl i)

/-- **Matiyasevich--Robinson Relation-Combining Polynomial**: multivariate integer polynomial in
variables `Sum.inl i` (`B i`), `Sum.inr 0` (`S`), `Sum.inr 1` (`T`), and `Sum.inr 2` (`M`),
homogenizing `sqElimPoly k (weightedInputPoly k)` at degree `2 ^ k` on `(S, T - M * S)`. -/
public noncomputable def combinePoly (k : ℕ) : MvPolynomial (Fin k ⊕ Fin 3) ℤ :=
  homogEval (2 ^ k) (sqElimPoly k (weightedInputPoly k)) (MvPolynomial.X (Sum.inr 0))
    (MvPolynomial.X (Sum.inr 1) - MvPolynomial.X (Sum.inr 2) * MvPolynomial.X (Sum.inr 0))

/-- Evaluating `sepBasePoly k` at `(B, S, T, M)` yields `sepBase B`. -/
@[scoped simp] public theorem eval_sepBasePoly {k : ℕ} (B : Fin k → ℤ) (S T M : ℤ) :
    MvPolynomial.eval (Sum.elim B ![S, T, M]) (sepBasePoly k) = sepBase B := by
  simp [sepBasePoly, sepBase, map_sum]

/-- Evaluating `weightedInputPoly k i` at `(B, S, T, M)` gives
`(sepBase B) ^ (2 * (i + 1)) * B i`. -/
@[scoped simp]
public theorem eval_weightedInputPoly {k : ℕ} (B : Fin k → ℤ) (S T M : ℤ) (i : Fin k) :
    MvPolynomial.eval (Sum.elim B ![S, T, M]) (weightedInputPoly k i) = (sepBase B) ^ (2 * (i.val +
    1)) * B i := by
  simp [weightedInputPoly]

/-- Evaluating `combinePoly k` at `(B, S, T, M)` equals `homogEval (2 ^ k)` of the specialized
integer square-elimination polynomial at scale `S` and shifted argument `T - M * S`. -/
public theorem eval_combinePoly_eq_homogEval {k : ℕ} (B : Fin k → ℤ) (S T M : ℤ) :
    MvPolynomial.eval (Sum.elim B ![S, T, M]) (combinePoly k) = homogEval (2 ^ k) (sqElimPoly k
    (fun i : Fin k ↦ (sepBase B) ^ (2 * (i.val + 1)) * B i)) S (T - M * S) := by
  unfold combinePoly
  rw [map_homogEval (MvPolynomial.eval (Sum.elim B ![S, T, M])), sqElimPoly_map,
    show (MvPolynomial.eval (Sum.elim B ![S, T, M]) ∘ weightedInputPoly k) =
      fun i : Fin k ↦ (sepBase B) ^ (2 * (i.val + 1)) * B i from
      funext fun i ↦ eval_weightedInputPoly B S T M i]
  simp

/-- **Zero-Modulus Evaluation**: when `S = 0`, `combinePoly k` evaluates to `T ^ (2 ^ k)`
independently of `B` and `M`. -/
public theorem eval_combinePoly_zero_modulus {k : ℕ} (B : Fin k → ℤ) (T M : ℤ) : MvPolynomial.eval
    (Sum.elim B ![0, T, M]) (combinePoly k) = T ^ (2 ^ k) := by
  rw [eval_combinePoly_eq_homogEval]
  simp only [mul_zero, sub_zero, homogEval_zero_scale]
  let c_Z : Fin k → ℤ := fun i ↦ (sepBase B) ^ (2 * (i.val + 1)) * B i
  have hcoeff : (sqElimPoly k c_Z).coeff (2 ^ k) = 1 :=
    sqElimPoly_natDegree k c_Z ▸ (sqElimPoly_monic k c_Z).leadingCoeff
  rw [hcoeff, one_mul]

/-- Unconditional sufficiency: whenever every `B i` is a square in `ℤ` and `S ∣ T` (even if
`S = 0`), there exists `M : ℤ` at which `combinePoly k` vanishes. -/
public theorem exists_eval_combinePoly_eq_zero_of_isSquare_of_dvd {k : ℕ} {B : Fin k → ℤ} {S T : ℤ}
    (hB : ∀ i : Fin k, IsSquare (B i)) (hST : S ∣ T) : ∃ M : ℤ, MvPolynomial.eval (Sum.elim B ![S,
    T, M]) (combinePoly k) = 0 := by
  choose u hu using hB
  rcases hST with ⟨q, hq⟩
  let γ_Z : Fin k → ℤ := fun i ↦ (sepBase B) ^ (i.val + 1) * u i
  let w : ℤ := ∑ i : Fin k, γ_Z i
  let c_Z : Fin k → ℤ := fun i ↦ (sepBase B) ^ (2 * (i.val + 1)) * B i
  refine ⟨q - w, ?_⟩
  have hshift : T - (q - w) * S = w * S := by
    rw [hq]
    ring
  rw [eval_combinePoly_eq_homogEval, hshift, homogEval_mul_scale _ (sqElimPoly_natDegree_le k c_Z)]
  have hγ_sq : ∀ i : Fin k, (γ_Z i) ^ 2 = c_Z i := fun i ↦ by
    simp only [γ_Z, c_Z, hu i]
    rw [mul_pow, ← pow_mul, Nat.mul_comm (i.val + 1) 2, sq]
  change S ^ (2 ^ k) * Polynomial.eval₂ (RingHom.id ℤ) w (sqElimPoly k c_Z) = 0
  rw [eval₂_sqElimPoly_eq_prod (RingHom.id ℤ) c_Z w hγ_sq]
  have hprod0 : (∏ ε : Fin k → Bool, (w - ∑ i : Fin k, (if ε i then (1 : ℤ) else -1) * γ_Z i)) = 0
      := by
    refine Finset.prod_eq_zero (Finset.mem_univ (fun _ ↦ true)) ?_
    simp [w]
  rw [hprod0, mul_zero]

/-- **Matiyasevich--Robinson Relation-Combining Theorem (`S ≠ 0`)**: for any `k` integers
`B : Fin k → ℤ` and integers `S, T : ℤ` with `S ≠ 0`, there exists `M : ℤ` such that
`combinePoly k` vanishes at `(B, S, T, M)` if and only if every `B i` is a square in `ℤ` and
`S ∣ T`. -/
public theorem exists_eval_combinePoly_eq_zero_iff {k : ℕ} (B : Fin k → ℤ) {S T : ℤ} (hS : S ≠ 0) :
    (∃ M : ℤ, MvPolynomial.eval (Sum.elim B ![S, T, M]) (combinePoly k) = 0) ↔ (∀ i : Fin k,
    IsSquare (B i)) ∧ S ∣ T := by
  refine ⟨?_, fun ⟨hB, hST⟩ ↦ exists_eval_combinePoly_eq_zero_of_isSquare_of_dvd hB hST⟩
  rintro ⟨M, hM⟩
  rw [eval_combinePoly_eq_homogEval] at hM
  let c_Z : Fin k → ℤ := fun i ↦ (sepBase B) ^ (2 * (i.val + 1)) * B i
  let P_Z : Polynomial ℤ := sqElimPoly k c_Z
  have hS_Q : (S : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hS
  let r_Q : ℚ := ((T - M * S : ℤ) : ℚ) / (S : ℚ)
  have hr_root : Polynomial.aeval r_Q P_Z = 0 := by
    have hmap_Q := congrArg (Int.castRingHom ℚ) hM
    rw [map_zero, map_homogEval] at hmap_Q
    have hdiv := homogEval_field_div (P_Z.map (Int.castRingHom ℚ))
      (le_trans Polynomial.natDegree_map_le (sqElimPoly_natDegree_le k c_Z)) hS_Q
      ((T - M * S : ℤ) : ℚ)
    have heval0 : (P_Z.map (Int.castRingHom ℚ)).eval r_Q = 0 :=
      (mul_eq_zero.mp (hdiv.symm.trans hmap_Q)).resolve_left (pow_ne_zero (2 ^ k) hS_Q)
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  obtain ⟨m, hm_eq, -⟩ := exists_integer_of_is_root_of_monic (sqElimPoly_monic k c_Z) hr_root
  have hST : S ∣ T := by
    have hmul := (div_eq_iff hS_Q).mp (by simpa [r_Q] using hm_eq :
      ((T - M * S : ℤ) : ℚ) / (S : ℚ) = (m : ℚ))
    have hmz : T - M * S = m * S := Int.cast_injective (by simpa using hmul :
      ((T - M * S : ℤ) : ℚ) = ((m * S : ℤ) : ℚ))
    exact ⟨M + m, by linarith⟩
  have hr_C : Polynomial.eval₂ (Int.castRingHom ℂ) (r_Q : ℂ) P_Z = 0 := by
    have hcast_C := congrArg (Rat.castHom ℂ) hr_root
    rw [map_zero, Polynomial.aeval_def,
      Polynomial.hom_eval₂ P_Z (algebraMap ℤ ℚ) (Rat.castHom ℂ) r_Q] at hcast_C
    have hhom : (Rat.castHom ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ := by
      ext n
      simp
    rwa [hhom] at hcast_C
  let γ_C : Fin k → ℂ := fun i ↦ (sepBase B : ℂ) ^ (i.val + 1) * cpxSqrtInt (B i)
  have hγ_C : ∀ i : Fin k, (γ_C i) ^ 2 = Int.castRingHom ℂ (c_Z i) := fun i ↦ by
    simp only [γ_C, c_Z, mul_pow, sq_cpxSqrtInt, map_mul, map_pow, eq_intCast]
    rw [← pow_mul, Nat.mul_comm (i.val + 1) 2]
  rw [eval₂_sqElimPoly_eq_prod (Int.castRingHom ℂ) c_Z (r_Q : ℂ) hγ_C] at hr_C
  obtain ⟨ε, -, hε0⟩ := Finset.prod_eq_zero_iff.mp hr_C
  have hsum_rat : (∑ i : Fin k, ((if ε i then (1 : ℤ) else -1 : ℤ) : ℂ) * (sepBase B : ℂ) ^ (i.val +
      1) * cpxSqrtInt (B i)) ∈ Set.range ((↑) : ℚ → ℂ) := by
    refine ⟨r_Q, (sub_eq_zero.mp hε0).trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
    cases ε i
    · simp [γ_C]
    · simp [γ_C]
  have hsigns : ∀ i : Fin k, (if ε i then (1 : ℤ) else -1) = 1 ∨ (if ε i then (1 : ℤ) else -1) = -1
      := fun i ↦ by
    cases ε i
    · simp
    · simp
  exact ⟨(signed_cpxSqrt_sum_mem_rat_iff B hsigns).mp hsum_rat, hST⟩

/-- Product `(2 * R + 1) * (3 * R + 1)` of coprime-slope linear forms. -/
public def coprimeLinearProd (R : ℤ) : ℤ := (2 * R + 1) * (3 * R + 1)

/-- For every integer `R`, `coprimeLinearProd R ≠ 0`. -/
public theorem coprimeLinearProd_ne_zero (R : ℤ) : coprimeLinearProd R ≠ 0 := by
  unfold coprimeLinearProd
  intro h0
  rcases mul_eq_zero.mp h0 with h2 | h3
  · omega
  · omega

private lemma bezout_crt_linear_dvd {k m n u v x y w : ℤ} (hku : k * u + m * v = 1) (hcrt : m * x +
    n * y = 1) : m ∣ k * (n * y * (-u) + m * x * w) + 1 :=
  ⟨n * y * v + x * (1 + k * w), by linear_combination -(n * y) * hku - hcrt⟩

private lemma nat_coprime_bezout {a b : ℕ} (h : a.Coprime b) :
    (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
  have hg := (Nat.gcd_eq_gcd_ab a b).symm
  rwa [h.gcd_eq_one, Nat.cast_one] at hg

/-- `S` is nonzero iff `S ∣ (2 * R + 1) * (3 * R + 1)` for some integer `R : ℤ`. -/
public theorem exists_dvd_coprimeLinearProd_iff (S : ℤ) :
    (∃ R : ℤ, S ∣ coprimeLinearProd R) ↔ S ≠ 0 := by
  refine ⟨fun ⟨R, hS_dvd⟩ h0 ↦ coprimeLinearProd_ne_zero R (zero_dvd_iff.mp (h0 ▸ hS_dvd)),
    fun hS ↦ ?_⟩
  let m : ℕ := S.natAbs
  have hm0 : m ≠ 0 := Int.natAbs_ne_zero.mpr hS
  let p2 : ℕ := 2 ^ m.factorization 2
  let d : ℕ := m / 2 ^ m.factorization 2
  have hp2d : p2 * d = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hd_cop : Nat.Coprime 2 d := Nat.coprime_ordCompl Nat.prime_two hm0
  have hbez_d : (2 : ℤ) * Nat.gcdA 2 d + (d : ℤ) * Nat.gcdB 2 d = 1 := nat_coprime_bezout hd_cop
  have hbez_p2 : (3 : ℤ) * Nat.gcdA 3 p2 + (p2 : ℤ) * Nat.gcdB 3 p2 = 1 :=
    nat_coprime_bezout (Nat.Coprime.pow_right (m.factorization 2) (by decide))
  have hbez_crt : (p2 : ℤ) * Nat.gcdA p2 d + (d : ℤ) * Nat.gcdB p2 d = 1 :=
    nat_coprime_bezout (Nat.Coprime.pow_left (m.factorization 2) hd_cop)
  let R_sol : ℤ :=
    (d : ℤ) * Nat.gcdB p2 d * (-Nat.gcdA 3 p2) + (p2 : ℤ) * Nat.gcdA p2 d * (-Nat.gcdA 2 d)
  have hdvd_p2 : (p2 : ℤ) ∣ 3 * R_sol + 1 := bezout_crt_linear_dvd hbez_p2 hbez_crt
  have hbez_crt_symm : (d : ℤ) * Nat.gcdB p2 d + (p2 : ℤ) * Nat.gcdA p2 d = 1 := by
    linarith [hbez_crt]
  have hR_comm : R_sol = (p2 : ℤ) * Nat.gcdA p2 d * (-Nat.gcdA 2 d) +
      (d : ℤ) * Nat.gcdB p2 d * (-Nat.gcdA 3 p2) := by
    dsimp [R_sol]
    ring
  have hdvd_d : (d : ℤ) ∣ 2 * R_sol + 1 := hR_comm ▸ bezout_crt_linear_dvd hbez_d hbez_crt_symm
  have hm_eq : (m : ℤ) = (d : ℤ) * (p2 : ℤ) := by
    exact_mod_cast hp2d.symm.trans (Nat.mul_comm p2 d)
  refine ⟨R_sol, Int.natAbs_dvd.mp ?_⟩
  rw [hm_eq, coprimeLinearProd]
  exact mul_dvd_mul hdvd_d hdvd_p2

/-- **Unconditional Nonzero-Modulus Relation-Combining Theorem**: for any `B : Fin k → ℤ` and any
`S : ℤ`, `combinePoly k` vanishes at `(B, S, (2 * R + 1) * (3 * R + 1), M)` for some `R, M : ℤ`
iff every `B i` is a square in `ℤ` and `S ≠ 0`. -/
public theorem exists_eval_combinePoly_coprimeLinear_iff {k : ℕ} (B : Fin k → ℤ) (S : ℤ) :
    (∃ R M : ℤ, MvPolynomial.eval
      (Sum.elim B ![S, (2 * R + 1) * (3 * R + 1), M]) (combinePoly k) = 0) ↔
      (∀ i : Fin k, IsSquare (B i)) ∧ S ≠ 0 := by
  by_cases hS : S = 0
  · subst hS
    refine ⟨fun ⟨R, M, hzero⟩ ↦ ?_, fun ⟨_, hne⟩ ↦ absurd rfl hne⟩
    rw [eval_combinePoly_zero_modulus] at hzero
    exact False.elim (coprimeLinearProd_ne_zero R (eq_zero_of_pow_eq_zero hzero))
  · refine ⟨fun ⟨R, M, hzero⟩ ↦ ⟨((exists_eval_combinePoly_eq_zero_iff B hS).mp ⟨M, hzero⟩).1, hS⟩,
      fun ⟨hB, _⟩ ↦ ?_⟩
    obtain ⟨R, hR_dvd⟩ := (exists_dvd_coprimeLinearProd_iff S).mpr hS
    obtain ⟨M, hM⟩ := (exists_eval_combinePoly_eq_zero_iff B hS).mpr ⟨hB, hR_dvd⟩
    exact ⟨R, M, hM⟩

/-- Substitution of `σ`-variate integer polynomials `(B, S, T, M)` into `combinePoly k`. -/
public noncomputable def substCombinePoly {σ : Type*} {k : ℕ} (B : Fin k → MvPolynomial σ ℤ) (S T M
    : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  MvPolynomial.aeval (Sum.elim B ![S, T, M]) (combinePoly k)

/-- Evaluating `substCombinePoly B S T M` at `x : σ → ℤ` evaluates `combinePoly k` at the
evaluated polynomial tuple. -/
@[scoped simp] public theorem eval_substCombinePoly {σ : Type*} {k : ℕ} (B : Fin k → MvPolynomial σ
    ℤ) (S T M : MvPolynomial σ ℤ) (x : σ → ℤ) : MvPolynomial.eval x (substCombinePoly B S T M) =
    MvPolynomial.eval (Sum.elim (fun i ↦ MvPolynomial.eval x (B i)) ![MvPolynomial.eval x S,
    MvPolynomial.eval x T, MvPolynomial.eval x M]) (combinePoly k) := by
  unfold substCombinePoly
  change MvPolynomial.aeval x _ = MvPolynomial.aeval _ (combinePoly k)
  rw [MvPolynomial.comp_aeval_apply]
  refine congrArg (fun g ↦ MvPolynomial.aeval g (combinePoly k)) (funext fun idx ↦ ?_)
  rcases idx with i | j
  · rfl
  · fin_cases j
    · rfl
    · rfl
    · rfl

/-- Multivariate substitution equivalence at `x : σ → ℤ` when `MvPolynomial.eval x S ≠ 0`. -/
public theorem exists_eval_substCombinePoly_eq_zero_iff {σ : Type*} {k : ℕ} (B : Fin k →
    MvPolynomial σ ℤ) (S T : MvPolynomial σ ℤ) (x : σ → ℤ) (hS : MvPolynomial.eval x S ≠ 0) : (∃ m
    : ℤ, MvPolynomial.eval x (substCombinePoly B S T (MvPolynomial.C m)) = 0) ↔ (∀ i : Fin k,
    IsSquare (MvPolynomial.eval x (B i))) ∧ MvPolynomial.eval x S ∣ MvPolynomial.eval x T := by
  have hcongr : ∀ m : ℤ, MvPolynomial.eval x (substCombinePoly B S T (MvPolynomial.C m)) =
      MvPolynomial.eval (Sum.elim (fun i ↦ MvPolynomial.eval x (B i)) ![MvPolynomial.eval x S,
      MvPolynomial.eval x T, m]) (combinePoly k) := fun m ↦ by
    rw [eval_substCombinePoly, MvPolynomial.eval_C]
  simp_rw [hcongr]
  exact exists_eval_combinePoly_eq_zero_iff (fun i ↦ MvPolynomial.eval x (B i)) hS

/-! ### 6. Lagrange Inequality Combiner, Ground Evaluations, and Sharpness -/

/-- **Lagrange Three-Square + `IsSquare` Reduction**: `0 ≤ g` in `ℤ` if and only if
`g - u₁ ^ 2 - u₂ ^ 2 - u₃ ^ 2` is a square in `ℤ` for some `u₁, u₂, u₃ : ℤ`. -/
public theorem isNonneg_iff_exists_three_sq_isSquare (g : ℤ) : 0 ≤ g ↔ ∃ u₁ u₂ u₃ : ℤ, IsSquare (g
    - u₁ ^ 2 - u₂ ^ 2 - u₃ ^ 2) := by
  constructor
  · intro hg
    obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares g.natAbs
    refine ⟨(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ), ?_⟩
    have hsum_z : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = g := by
      rw [← Int.natAbs_of_nonneg hg]
      exact_mod_cast habcd
    linarith
  · rintro ⟨u₁, u₂, u₃, u₄, hu₄⟩
    nlinarith [sq_nonneg u₁, sq_nonneg u₂, sq_nonneg u₃, mul_self_nonneg u₄, hu₄]

/-- Strict integer inequality `a < b` reduced to `IsSquare` with three auxiliary variables. -/
public theorem lt_iff_exists_three_sq_isSquare (a b : ℤ) : a < b ↔ ∃ u₁ u₂ u₃ : ℤ, IsSquare (b - a
    - 1 - u₁ ^ 2 - u₂ ^ 2 - u₃ ^ 2) := by
  rw [show (a < b) ↔ 0 ≤ b - a - 1 by omega, isNonneg_iff_exists_three_sq_isSquare]

/-- **Simultaneous `k`-Square + `r`-Inequality + Divisibility Combiner**: for `S ≠ 0`, `k` square
conditions `IsSquare (B i)`, `r` non-negativity bounds `0 ≤ G j`, and `S ∣ T` combine into one
equation `combinePoly (k + r) = 0` using `3 * r` auxiliary variables `U` and `1` shared `M`. -/
public theorem exists_eval_combinePoly_squares_nonneg_iff {k r : ℕ} (B : Fin k → ℤ) (G : Fin r → ℤ)
    {S T : ℤ} (hS : S ≠ 0) : (∃ (U : Fin r → Fin 3 → ℤ) (M : ℤ), MvPolynomial.eval (Sum.elim
    (Fin.append B (fun j ↦ G j - (U j 0) ^ 2 - (U j 1) ^ 2 - (U j 2) ^ 2)) ![S, T, M]) (combinePoly
    (k + r)) = 0) ↔ (∀ i : Fin k, IsSquare (B i)) ∧ (∀ j : Fin r, 0 ≤ G j) ∧ S ∣ T := by
  constructor
  · rintro ⟨U, M, hzero⟩
    obtain ⟨hall_sq, hST⟩ := (exists_eval_combinePoly_eq_zero_iff _ hS).mp ⟨M, hzero⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, hST⟩
    · have hi := hall_sq (Fin.castAdd r i)
      rwa [Fin.append_left] at hi
    · have hj := hall_sq (Fin.natAdd k j)
      rw [Fin.append_right] at hj
      exact (isNonneg_iff_exists_three_sq_isSquare (G j)).mpr ⟨U j 0, U j 1, U j 2, hj⟩
  · rintro ⟨hB, hG, hST⟩
    have hG_ex : ∀ j : Fin r, ∃ u : Fin 3 → ℤ, IsSquare (G j - (u 0) ^ 2 - (u 1) ^ 2 - (u 2) ^ 2)
        := fun j ↦ by
      obtain ⟨u₁, u₂, u₃, hu⟩ := (isNonneg_iff_exists_three_sq_isSquare (G j)).mp (hG j)
      exact ⟨![u₁, u₂, u₃], hu⟩
    choose U hU using hG_ex
    have hall : ∀ idx : Fin (k + r), IsSquare (Fin.append B (fun j ↦ G j - (U j 0) ^ 2 - (U j 1) ^
        2 - (U j 2) ^ 2) idx) := by
      intro idx
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · rw [Fin.append_left]
        exact hB i
      · rw [Fin.append_right]
        exact hU j
    obtain ⟨M, hM⟩ := (exists_eval_combinePoly_eq_zero_iff _ hS).mpr ⟨hall, hST⟩
    exact ⟨U, M, hM⟩

/-- **Unconditional `k`-Square + `r`-Inequality + Nonzero Combiner**: without any side hypothesis
on `S`, `k` square conditions, `r` non-negativity bounds, and `S ≠ 0` combine into a single
equation `combinePoly (k + r) = 0`. -/
public theorem exists_eval_combinePoly_squares_nonneg_nonzero_iff {k r : ℕ} (B : Fin k → ℤ) (G :
    Fin r → ℤ) (S : ℤ) : (∃ (U : Fin r → Fin 3 → ℤ) (R M : ℤ), MvPolynomial.eval (Sum.elim
    (Fin.append B (fun j ↦ G j - (U j 0) ^ 2 - (U j 1) ^ 2 - (U j 2) ^ 2)) ![S, (2 * R + 1) * (3 *
    R + 1), M]) (combinePoly (k + r)) = 0) ↔ (∀ i : Fin k, IsSquare (B i)) ∧ (∀ j : Fin r, 0 ≤ G j)
    ∧ S ≠ 0 := by
  constructor
  · rintro ⟨U, R, M, hzero⟩
    have hS : S ≠ 0 := ((exists_eval_combinePoly_coprimeLinear_iff _ S).mp ⟨R, M, hzero⟩).2
    obtain ⟨hB, hG, -⟩ := (exists_eval_combinePoly_squares_nonneg_iff B G hS).mp ⟨U, M, hzero⟩
    exact ⟨hB, hG, hS⟩
  · rintro ⟨hB, hG, hS⟩
    obtain ⟨R, hR⟩ := (exists_dvd_coprimeLinearProd_iff S).mpr hS
    obtain ⟨U, M, hM⟩ := (exists_eval_combinePoly_squares_nonneg_iff B G hS).mpr ⟨hB, hG, hR⟩
    exact ⟨U, R, M, hM⟩

/-- Ground evaluation at `k = 0`: `combinePoly 0` evaluates directly to `T - M * S`. -/
@[scoped simp] public theorem eval_combinePoly_zero (B : Fin 0 → ℤ) (S T M : ℤ) : MvPolynomial.eval
    (Sum.elim B ![S, T, M]) (combinePoly 0) = T - M * S := by
  rw [eval_combinePoly_eq_homogEval]
  simp [homogEval, Finset.sum_range_succ]

/-- Ground evaluation at `k = 1`: `combinePoly 1` evaluates to
`(T - M * S) ^ 2 - (1 + (B 0) ^ 2) ^ 2 * B 0 * S ^ 2`. -/
public theorem eval_combinePoly_one (B : Fin 1 → ℤ) (S T M : ℤ) : MvPolynomial.eval (Sum.elim B
    ![S, T, M]) (combinePoly 1) = (T - M * S) ^ 2 - (1 + (B 0) ^ 2) ^ 2 * B 0 * S ^ 2 := by
  rw [eval_combinePoly_eq_homogEval, sqElimPoly_one]
  unfold homogEval
  change ∑ j ∈ Finset.range 3, _ = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
    Fin.val_zero, sepBase, Fin.sum_univ_one]
  norm_num
  ring

private lemma not_isSquare_two : ¬ IsSquare (2 : ℤ) := by
  rintro ⟨u, hu⟩
  have hle : u ≤ 1 := by nlinarith
  have hge : -1 ≤ u := by nlinarith
  interval_cases u
  · omega
  · omega
  · omega

/-- Concrete two-square ground witness (`k = 2`, `B = ![4, 9]`, `S = 5`, `T = 15`) admitting an
explicit integer root `M` of `combinePoly 2`. -/
public theorem exists_eval_combinePoly_two_example : ∃ M : ℤ, MvPolynomial.eval (Sum.elim (![4, 9]
    : Fin 2 → ℤ) ![5, 15, M]) (combinePoly 2) = 0 := by
  refine (exists_eval_combinePoly_eq_zero_iff (![4, 9] : Fin 2 → ℤ)
    (by decide : (5 : ℤ) ≠ 0)).mpr ⟨fun i ↦ ?_, ⟨3, by decide⟩⟩
  fin_cases i
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩

/-- Concrete two-input non-square refutation (`k = 2`, `B = ![2, 9]`, `S = 5`, `T = 15`) where
`combinePoly 2` is nonzero for every integer `M`. -/
public theorem eval_combinePoly_two_nonsquare_ne_zero (M : ℤ) : MvPolynomial.eval (Sum.elim (![2,
    9] : Fin 2 → ℤ) ![5, 15, M]) (combinePoly 2) ≠ 0 :=
  fun h0 ↦ not_isSquare_two (((exists_eval_combinePoly_eq_zero_iff (![2, 9] : Fin 2 → ℤ)
    (by decide : (5 : ℤ) ≠ 0)).mp ⟨M, h0⟩).1 0)

/-- **Sharpness of `S ≠ 0` **: at `S = 0` and `T = 0`, `combinePoly 1` vanishes for the
non-square input `B = ![2]`, proving that `S ≠ 0` cannot be omitted in
`exists_eval_combinePoly_eq_zero_iff`. -/
public theorem zero_modulus_sharpness_counterexample : MvPolynomial.eval (Sum.elim (![2] : Fin 1 →
    ℤ) ![0, 0, 0]) (combinePoly 1) = 0 ∧ ¬ IsSquare ((![2] : Fin 1 → ℤ) 0) := by
  refine ⟨?_, not_isSquare_two⟩
  rw [eval_combinePoly_zero_modulus]
  decide

/-- **Sharpness of `sepBase` Exponential Separation**: without separation weights, the unweighted
two-input polynomial `sqElimPoly 2 ![2, 2]` vanishes at the integer `0` (via `√2 - √2 = 0`) even
though `2` is not a square in `ℤ`. -/
public theorem unweighted_sqElimPoly_sharpness_counterexample : (sqElimPoly 2 (![2, 2] : Fin 2 →
    ℤ)).eval 0 = 0 ∧ ¬ IsSquare (2 : ℤ) := by
  refine ⟨?_, not_isSquare_two⟩
  rw [sqElimPoly_two]
  simp

end RelationCombining
