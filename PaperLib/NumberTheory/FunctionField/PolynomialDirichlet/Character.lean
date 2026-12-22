module

public import PaperLib.NumberTheory.FunctionField.PolyArith
public import PaperLib.NumberTheory.FunctionField.PolyDirichletChar
public import Mathlib.NumberTheory.MulChar.Duality

import PaperLib.NumberTheory.MulChar.Orthogonality
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative

/-!
# Polynomial Dirichlet Characters, Parity at Infinity, and Odd Primitive Density

Complex Dirichlet characters modulo univariate polynomials $Q \in F[X]$ over a field $F$,
building on the canonical definitions in `PaperLib.NumberTheory.FunctionField.PolyDirichletChar`:

1. **Quotient finiteness, coprime units, unit lifting, and totient bounds**: coprimality criterion
   for units in $F[X] \mathbin{/} (Q)$, finiteness via
   `Polynomial.finite_quotient_span_of_ne_zero`, `Fintype.card` bounds for `Polynomial.polyTotient`,
   squarefree bound $(q - 1)^{\deg Q} \le \phi(Q)$, and surjectivity of
   $(F[X] \mathbin{/} (Q))^\times \to^\ast (F[X] \mathbin{/} (D))^\times$.
2. **Polynomial evaluation, row orthogonality, parity, and divisor induction**:
   `PaperLib.MulChar.polyEval` (factored onto `Polynomial.dirichletEval`), row orthogonality,
   `PaperLib.MulChar.IsEvenAtInfty` (factored onto `Polynomial.IsTrivialOnConstants`) /
   `PaperLib.MulChar.IsOddAtInfty`, `PaperLib.MulChar.inducePolyChar` (factored onto
   `Polynomial.changeDirichletLevel`) with injectivity for $Q \neq 0$, and
   `PaperLib.MulChar.IsPrimitivePolyChar` (bridged to
   `Polynomial.IsPrimitiveDirichletChar`).
3. **Character finsets, column orthogonality, and odd primitive density**:
   `PaperLib.Polynomial.dirichletChars`, column orthogonality, even-character count,
   `PaperLib.Polynomial.oddPrimitiveChars`, squarefree density bounds, nonemptiness, and sharpness
   witnesses.

## Main declarations

- `PaperLib.Polynomial.isUnit_quotient_span_mk_iff`, `PaperLib.Polynomial.finite_quotient_span`,
  `PaperLib.Polynomial.natCard_quotient_span_eq_card_pow`, `PaperLib.Polynomial.polyTotient_pos`,
  `PaperLib.Polynomial.polyTotient_le_card_pow`,
  `PaperLib.Polynomial.polyTotient_irreducible_eq_card_pow_sub_one`,
  `PaperLib.Polynomial.card_sub_one_pow_le_polyTotient`,
  `PaperLib.Polynomial.unitsMap_quotient_factor_surjective`.
- `PaperLib.MulChar.polyEval`, `PaperLib.MulChar.polyEval_eq_dirichletEval`,
  `PaperLib.MulChar.polyEval_modByMonic`, `PaperLib.MulChar.polyEval_eq_zero_iff`,
  `PaperLib.MulChar.norm_polyEval_of_isCoprime`, `PaperLib.MulChar.star_polyEval`,
  `PaperLib.MulChar.one_polyEval`, `PaperLib.MulChar.finsum_quotient_span_apply`,
  `PaperLib.MulChar.sum_quotient_span_apply`, `PaperLib.MulChar.sum_degreeLTEquiv_polyEval`,
  `PaperLib.MulChar.IsEvenAtInfty`, `PaperLib.MulChar.isEvenAtInfty_iff_isTrivialOnConstants`,
  `PaperLib.MulChar.IsOddAtInfty`, `PaperLib.MulChar.isOddAtInfty_iff_not_isTrivialOnConstants`,
  `PaperLib.MulChar.sum_units_polyEval_C_eq_zero`, `PaperLib.MulChar.inducePolyChar`,
  `PaperLib.MulChar.inducePolyChar_eq_changeDirichletLevel`,
  `PaperLib.MulChar.inducePolyChar_injective`, `PaperLib.MulChar.IsPrimitivePolyChar`,
  `PaperLib.MulChar.isPrimitivePolyChar_iff_isPrimitiveDirichletChar`,
  `PaperLib.MulChar.isPrimitivePolyChar_iff_ne_one_of_irreducible`.
- `PaperLib.Polynomial.dirichletChars`, `PaperLib.Polynomial.mem_dirichletChars`,
  `PaperLib.Polynomial.card_dirichletChars`,
  `PaperLib.Polynomial.sum_dirichletChars_polyEval_mul_conj`,
  `PaperLib.Polynomial.oddPrimitiveChars`,
  `PaperLib.Polynomial.card_mul_card_filter_isEvenAtInfty`,
  `PaperLib.Polynomial.one_notMem_oddPrimitiveChars`,
  `PaperLib.Polynomial.card_sub_one_mul_polyTotient_sub_card_oddPrimitiveChars_le`,
  `PaperLib.Polynomial.oddPrimitiveChars_nonempty`, `PaperLib.Polynomial.oddPrimitiveChars_one`,
  `PaperLib.Polynomial.one_sub_div_le_card_oddPrimitiveChars_div_polyTotient`,
  `PaperLib.Polynomial.oddPrimitiveChars_zmod_two`,
  `PaperLib.Polynomial.card_oddPrimitiveChars_X`,
  `PaperLib.Polynomial.card_oddPrimitiveChars_X_zmod_five`.

## References

* Ofir Gorodetsky, *Magic squares, the symmetric group and M\"obius randomness*,
  arXiv:2102.11966 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace PaperLib.Polynomial
open _root_.Polynomial

/-! ### 1. Quotient finiteness, coprime units, unit lifting, and finite-field totient bounds -/

/-- The class $f \bmod (Q)$ in $R[X] \mathbin{/} (Q)$ is a unit iff $\mathrm{IsCoprime}(f, Q)$. -/
theorem isUnit_quotient_span_mk_iff {R : Type*} [CommRing R] {Q f : R[X]} :
    IsUnit (Ideal.Quotient.mk (Ideal.span {Q}) f) ↔ IsCoprime f Q := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
  · obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R[X] ⧸ Ideal.span {Q})ˣ).val
    have hmem : g * f - 1 ∈ Ideal.span {Q} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hg, ← hu, Units.inv_mul,
        sub_self]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨g, -c, by rw [show g * f + -c * Q = (g * f - 1) - Q * c + 1 by ring, hc]; ring⟩
  · refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {Q}) a, ?_⟩
    have hz : Ideal.Quotient.mk (Ideal.span {Q}) (b * Q) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨b, mul_comm _ _⟩)
    rw [← map_mul, mul_comm, ← add_zero (Ideal.Quotient.mk _ (a * f)), ← hz, ← map_add, hab,
      map_one]

/-- For finite $F$ and $Q \neq 0$, $F[X] \mathbin{/} (Q)$ is finite via
`Polynomial.finite_quotient_span_of_ne_zero`. -/
theorem finite_quotient_span {F : Type*} [Field F] [Finite F] {Q : F[X]} (hQ : Q ≠ 0) :
    Finite (F[X] ⧸ Ideal.span {Q}) :=
  _root_.Polynomial.finite_quotient_span_of_ne_zero hQ

/-- Over a finite field $F$, $(F[X] \mathbin{/} (Q))^\times$ is finite for every $Q \in F[X]$. -/
instance instFiniteUnitsQuotientSpan {F : Type*} [Field F] [Finite F] (Q : F[X]) :
    Finite (F[X] ⧸ Ideal.span {Q})ˣ := by
  by_cases hQ : Q = 0
  · subst hQ
    let e₁ : (F[X] ⧸ Ideal.span {(0 : F[X])})ˣ ≃* F[X]ˣ :=
      Units.mapEquiv ((Ideal.quotEquivOfEq (Ideal.span_singleton_eq_bot.mpr rfl)).trans
        (RingEquiv.quotientBot F[X])).toMulEquiv
    refine Finite.of_injective (fun u ↦ Units.mk0 ((e₁ u).val.coeff 0) fun hc0 ↦ ?_)
      fun u₁ u₂ h ↦ ?_
    · have hdeg := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit (e₁ u).isUnit)
      rw [hc0, map_zero] at hdeg; exact (e₁ u).ne_zero hdeg
    · apply e₁.injective; apply Units.ext
      have hd₁ := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit (e₁ u₁).isUnit)
      have hd₂ := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit (e₁ u₂).isUnit)
      have hval : ((e₁ u₁).val).coeff 0 = ((e₁ u₂).val).coeff 0 := congrArg Units.val h
      rw [hd₁, hd₂, hval]
  · let _ := finite_quotient_span hQ; infer_instance

@[simp, grind =] theorem polyTotient_pos_iff {F : Type*} [Field F] [Finite F] {Q : F[X]} :
    0 < polyTotient Q ↔ Q ≠ 0 := by
  by_cases hQ : Q = 0 <;> simp [hQ, polyTotient_of_ne_zero, Nat.card_pos]

/-- Over a finite field $F$, every nonzero polynomial $Q \in F[X]$ satisfies $0 < \phi(Q)$. -/
theorem polyTotient_pos {F : Type*} [Field F] [Finite F] {Q : F[X]} (hQ : Q ≠ 0) :
    0 < polyTotient Q := polyTotient_pos_iff.mpr hQ

/-- For finite $F$ and $Q \neq 0$, $F[X] \mathbin{/} (Q)$ has cardinality $|F|^{\deg Q}$. -/
theorem natCard_quotient_span_eq_card_pow {F : Type*} [Field F] [Fintype F] {Q : F[X]}
    (hQ : Q ≠ 0) : Nat.card (F[X] ⧸ Ideal.span {Q}) = Fintype.card F ^ Q.natDegree := by
  rw [natCard_quotient_span_eq_polyNorm hQ, polyNorm_of_ne_zero hQ, Nat.card_eq_fintype_card]

/-- Over a finite field $F$, every nonzero $Q \in F[X]$ satisfies $\phi(Q) \le |F|^{\deg Q}$. -/
theorem polyTotient_le_card_pow {F : Type*} [Field F] [Fintype F] {Q : F[X]} (hQ : Q ≠ 0) :
    polyTotient Q ≤ Fintype.card F ^ Q.natDegree := by
  simpa [polyNorm_of_ne_zero hQ, Nat.card_eq_fintype_card] using polyTotient_le_polyNorm Q

/-- For finite $F$, every irreducible $P \in F[X]$ satisfies $\phi(P) = |F|^{\deg P} - 1$. -/
theorem polyTotient_irreducible_eq_card_pow_sub_one {F : Type*} [Field F] [Fintype F] {P : F[X]}
    (hP : Irreducible P) : polyTotient P = Fintype.card F ^ P.natDegree - 1 := by
  rw [polyTotient_irreducible hP, polyNorm_of_ne_zero hP.ne_zero, Nat.card_eq_fintype_card]

private theorem sub_one_pow_le_pow_sub_one {q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m) :
    (q - 1) ^ m ≤ q ^ m - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => simp
  | succ k ih =>
    calc (q - 1) ^ (k + 1 + 1) = (q - 1) ^ (k + 1) * (q - 1) := pow_succ _ _
      _ ≤ (q ^ (k + 1) - 1) * q := Nat.mul_le_mul (ih (Nat.succ_pos k)) (Nat.sub_le q 1)
      _ = q ^ (k + 1 + 1) - q := by rw [Nat.sub_mul, one_mul, ← pow_succ]
      _ ≤ q ^ (k + 1 + 1) - 1 := Nat.sub_le_sub_left hq _

/-- For finite $F$, every squarefree $Q \in F[X]$ satisfies $(|F| - 1)^{\deg Q} \le \phi(Q)$. -/
theorem card_sub_one_pow_le_polyTotient {F : Type*} [Field F] [Fintype F] {Q : F[X]}
    (hsq : Squarefree Q) : (Fintype.card F - 1) ^ Q.natDegree ≤ polyTotient Q := by
  refine UniqueFactorizationMonoid.induction_on_coprime
    (P := fun f ↦ Squarefree f → (Fintype.card F - 1) ^ f.natDegree ≤ polyTotient f) Q
    (fun h0 ↦ (not_squarefree_zero h0).elim) ?_ ?_ ?_ hsq
  · intro u hu _
    rw [natDegree_eq_zero_of_isUnit hu, pow_zero,
      polyTotient_associated (associated_one_iff_isUnit.mpr hu), polyTotient_one]
  · intro P k hPp hsqP
    rcases k with _ | _ | k
    · simp
    · rw [pow_one, polyTotient_irreducible_eq_card_pow_sub_one hPp.irreducible]
      exact sub_one_pow_le_pow_sub_one Fintype.card_pos hPp.irreducible.natDegree_pos
    · exact (hPp.not_isUnit (hsqP P ⟨P ^ k, by ring⟩)).elim
  · intro a b hrel ha hb hsqab
    rw [natDegree_mul (Squarefree.of_mul_left hsqab).ne_zero
      (Squarefree.of_mul_right hsqab).ne_zero, pow_add,
      polyTotient_mul_of_isCoprime (isRelPrime_iff_isCoprime.mp hrel)]
    exact Nat.mul_le_mul (ha (Squarefree.of_mul_left hsqab)) (hb (Squarefree.of_mul_right hsqab))

private theorem prime_dvd_finset_prod_iff {R : Type*} [CommSemiring R] {p : R} (hp : Prime p)
    {s : Finset R} : p ∣ ∏ q ∈ s, q ↔ ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨fun h ↦ (hp.not_isUnit (isUnit_of_dvd_one h)).elim, fun ⟨_, hm, _⟩ ↦ by simp at hm⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    exact ⟨fun h ↦ h.elim (fun hpa ↦ ⟨a, Finset.mem_insert_self a s, hpa⟩)
      (fun ⟨q, hqs, hpq⟩ ↦ ⟨q, Finset.mem_insert_of_mem hqs, hpq⟩),
      fun ⟨q, hq, hpq⟩ ↦ (Finset.mem_insert.mp hq).elim (fun hqa ↦ Or.inl (hqa ▸ hpq))
        (fun hqs ↦ Or.inr ⟨q, hqs, hpq⟩)⟩

/-- **Surjectivity of unit reduction**: for $Q \neq 0$ and $D \mid Q$,
$(F[X] \mathbin{/} (Q))^\times \to^\ast (F[X] \mathbin{/} (D))^\times$ is surjective. -/
theorem unitsMap_quotient_factor_surjective {F : Type*} [Field F] {D Q : F[X]}
    (hQ : Q ≠ 0) (hDQ : D ∣ Q) :
    Function.Surjective
      (Units.map (Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr hDQ)).toMonoidHom) := by
  classical
  intro u
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (u : F[X] ⧸ Ideal.span {D})
  have hxD : IsCoprime x D := isUnit_quotient_span_mk_iff.mp (hx ▸ u.isUnit)
  let ps : Finset F[X] :=
    (UniqueFactorizationMonoid.normalizedFactors Q).toFinset.filter fun P ↦ ¬ P ∣ x
  let k : F[X] := ∏ P ∈ ps, P
  have hyQ : IsCoprime (x + k * D) Q := by
    rw [← isRelPrime_iff_isCoprime]; intro d hdy hdQ; by_contra hd_nu
    obtain ⟨P, hP_irr, hPd⟩ :=
      WfDvdMonoid.exists_irreducible_factor hd_nu (ne_zero_of_dvd_ne_zero hQ hdQ)
    obtain ⟨P₀, hP₀_mem, hP₀_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hQ hP_irr (hPd.trans hdQ)
    have hP₀_irr : Irreducible P₀ :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hP₀_mem
    have hP₀y : P₀ ∣ x + k * D := hP₀_assoc.symm.dvd.trans (hPd.trans hdy)
    by_cases hP₀x : P₀ ∣ x
    · have hP₀_kD : P₀ ∣ k * D := by simpa using dvd_sub hP₀y hP₀x
      rcases hP₀_irr.prime.dvd_or_dvd hP₀_kD with hP₀k | hP₀D
      · obtain ⟨q, hq_ps, c, rfl⟩ := (prime_dvd_finset_prod_iff hP₀_irr.prime).mp hP₀k
        obtain ⟨hq_mem, hq_nx⟩ := Finset.mem_filter.mp hq_ps
        have hq_irr : Irreducible (P₀ * c) :=
          UniqueFactorizationMonoid.irreducible_of_normalized_factor _
            (Multiset.mem_toFinset.mp hq_mem)
        have hc : IsUnit c := (hq_irr.isUnit_or_isUnit rfl).resolve_left hP₀_irr.not_isUnit
        exact hq_nx ((Associated.symm ⟨hc.unit, rfl⟩).dvd.trans hP₀x)
      · exact hP₀_irr.not_isUnit (hxD.isUnit_of_dvd' hP₀x hP₀D)
    · have hP₀_ps : P₀ ∈ ps := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hP₀_mem, hP₀x⟩
      have hP₀_kD : P₀ ∣ k * D := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hP₀_ps) D
      exact hP₀x (by simpa using dvd_sub hP₀y hP₀_kD)
  refine ⟨(isUnit_quotient_span_mk_iff.mpr hyQ).unit, Units.ext ?_⟩
  change Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hDQ)
      (Ideal.Quotient.mk (Ideal.span {Q}) (x + k * D)) = u
  rw [Ideal.Quotient.factor_mk, map_add, map_mul, hx,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton D)),
    mul_zero, add_zero]

end PaperLib.Polynomial

namespace PaperLib.MulChar
open _root_.MulChar

/-! ### 2. Polynomial evaluation, row orthogonality, parity at infinity, and divisor induction -/

section PolyEval
variable {F : Type*} [Field F] {Q : F[X]}

/-- Evaluation $\chi(f) := \chi(f \bmod Q) \in \mathbb{C}$ of a polynomial Dirichlet character
$\chi \in \mathrm{MulChar}(F[X] \mathbin{/} (Q), \mathbb{C})$ at $f \in F[X]$. -/
noncomputable def polyEval (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (f : F[X]) : ℂ :=
  _root_.Polynomial.dirichletEval χ f

/-- Canonical equivalence between `PaperLib.MulChar.polyEval` and
`Polynomial.dirichletEval`. -/
theorem polyEval_eq_dirichletEval (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (f : F[X]) :
    polyEval χ f = _root_.Polynomial.dirichletEval χ f := by rfl

/-- Unfolded quotient definition of `PaperLib.MulChar.polyEval`. -/
theorem polyEval_def (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (f : F[X]) :
    polyEval χ f = χ (Ideal.Quotient.mk (Ideal.span {Q}) f) := by rfl

/-- Evaluation of $\chi$ at $1 \in F[X]$ equals $1$. -/
@[simp, grind =] theorem polyEval_one (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) :
    polyEval χ 1 = 1 := _root_.Polynomial.dirichletEval_one χ

/-- Multiplicativity $\chi(f g) = \chi(f)\,\chi(g)$ of `PaperLib.MulChar.polyEval`. -/
@[simp, grind =] theorem polyEval_mul (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (f g : F[X]) :
    polyEval χ (f * g) = polyEval χ f * polyEval χ g :=
  _root_.Polynomial.dirichletEval_mul χ f g

/-- Power compatibility $\chi(f^n) = \chi(f)^n$ of `PaperLib.MulChar.polyEval`. -/
@[simp, grind =] theorem polyEval_pow (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (f : F[X]) (n : ℕ) :
    polyEval χ (f ^ n) = polyEval χ f ^ n :=
  _root_.Polynomial.dirichletEval_pow χ f n

@[simp, grind =] theorem mul_polyEval (χ ψ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (f : F[X]) :
    polyEval (χ * ψ) f = polyEval χ f * polyEval ψ f := by
  rw [polyEval_def, polyEval_def, polyEval_def, MulChar.mul_apply]

/-- At any constant $C(c)$, `PaperLib.MulChar.polyEval` agrees with
$\chi(\mathrm{algebraMap}(c))$. -/
theorem polyEval_C (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (c : F) :
    polyEval χ (Polynomial.C c) = χ (algebraMap F (F[X] ⧸ Ideal.span {Q}) c) := by
  rw [polyEval_def, IsScalarTower.algebraMap_apply F F[X], Polynomial.algebraMap_eq,
    Ideal.Quotient.algebraMap_eq]

/-- Congruence invariance of `PaperLib.MulChar.polyEval`: if $Q \mid (f - g)$, then
$\chi(f) = \chi(g)$. -/
theorem polyEval_congr_of_dvd_sub (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) {f g : F[X]}
    (h : Q ∣ f - g) : polyEval χ f = polyEval χ g := by
  rw [polyEval_def, polyEval_def, Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h)]

/-- `PaperLib.MulChar.polyEval` is invariant under Euclidean remainder `f %ₘ Q`. -/
@[simp, grind =] theorem polyEval_modByMonic (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (f : F[X]) :
    polyEval χ (f %ₘ Q) = polyEval χ f := by
  refine polyEval_congr_of_dvd_sub χ ⟨-(f /ₘ Q), ?_⟩
  have hdiv := Polynomial.modByMonic_add_div f Q
  calc f %ₘ Q - f = (f %ₘ Q + Q * (f /ₘ Q)) - f - Q * (f /ₘ Q) := by ring
    _ = Q * -(f /ₘ Q) := by rw [hdiv]; ring

/-- If $f$ is not coprime to $Q$, then $\chi(f) = 0$. -/
theorem polyEval_eq_zero_of_not_isCoprime (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) {f : F[X]}
    (hf : ¬ IsCoprime f Q) : polyEval χ f = 0 :=
  (_root_.Polynomial.dirichletEval_eq_zero_iff χ f).mpr hf

/-- $\chi(f) = 0$ if and only if $\neg\,\mathrm{IsCoprime}(f, Q)$. -/
@[simp, grind =] theorem polyEval_eq_zero_iff (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) {f : F[X]} :
    polyEval χ f = 0 ↔ ¬ IsCoprime f Q :=
  _root_.Polynomial.dirichletEval_eq_zero_iff χ f

/-- Principal character modulo $Q$: evaluates to $1$ on coprime inputs and $0$ otherwise. -/
theorem one_polyEval (f : F[X]) [Decidable (IsCoprime f Q)] :
    polyEval (1 : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) f = if IsCoprime f Q then 1 else 0 := by
  by_cases hf : IsCoprime f Q
  · rw [ite_eq_left hf, polyEval_def,
      MulChar.one_apply (PaperLib.Polynomial.isUnit_quotient_span_mk_iff.mpr hf)]
  · rw [ite_eq_right hf, polyEval_eq_zero_of_not_isCoprime _ hf]

/-- Over a finite field $F$, $\|\chi(f)\| = 1$ whenever $\mathrm{IsCoprime}(f, Q)$. -/
theorem norm_polyEval_of_isCoprime [Finite F] (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) {f : F[X]}
    (hf : IsCoprime f Q) : ‖polyEval χ f‖ = 1 := by
  obtain ⟨u, hu⟩ := PaperLib.Polynomial.isUnit_quotient_span_mk_iff.mpr hf
  rw [polyEval_def, ← hu]; exact norm_apply_unit χ u

/-- Over a finite field $F$, complex conjugation of $\chi(f)$ equals $\chi^{-1}(f)$. -/
@[simp, grind =] theorem star_polyEval [Finite F] (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ)
    (f : F[X]) : starRingEnd ℂ (polyEval χ f) = polyEval χ⁻¹ f :=
  star_apply_complex χ (Ideal.Quotient.mk (Ideal.span {Q}) f)
end PolyEval

section RowOrthogonality
variable {F : Type*} [Field F]

/-- Complete residue-system row sum (`Finset.univ` form) for $Q \neq 0$. -/
theorem sum_quotient_span_apply {Q : F[X]} [Fintype (F[X] ⧸ Ideal.span {Q})] (hQ : Q ≠ 0)
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) [Decidable (χ = 1)] :
    ∑ x : F[X] ⧸ Ideal.span {Q}, χ x = if χ = 1 then (Polynomial.polyTotient Q : ℂ) else 0 := by
  classical
  by_cases hχ : χ = 1
  · rw [ite_eq_left hχ, hχ, MulChar.sum_one_eq_card_units, ← Nat.card_eq_fintype_card,
      Polynomial.polyTotient_of_ne_zero hQ]
  · rw [ite_eq_right hχ, χ.sum_eq_zero_of_ne_one hχ]

/-- Complete residue-system row sum (`finsum` form) over a finite field $F$ for $Q \neq 0$. -/
theorem finsum_quotient_span_apply [Finite F] {Q : F[X]} (hQ : Q ≠ 0)
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) [Decidable (χ = 1)] :
    ∑ᶠ x : F[X] ⧸ Ideal.span {Q}, χ x = if χ = 1 then (Polynomial.polyTotient Q : ℂ) else 0 := by
  let _ := PaperLib.Polynomial.finite_quotient_span hQ
  let _ : Fintype (F[X] ⧸ Ideal.span {Q}) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, sum_quotient_span_apply hQ χ]

/-- Remainder-polynomial row sum for monic $Q \in F[X]$ over polynomials of degree $< \deg Q$. -/
theorem sum_degreeLTEquiv_polyEval [Fintype F] {Q : F[X]} (hQ : Q.Monic)
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) [Decidable (χ = 1)] :
    ∑ v : Fin Q.natDegree → F,
        polyEval χ (((Polynomial.degreeLTEquiv F Q.natDegree).symm v :
          Polynomial.degreeLT F Q.natDegree) : F[X]) =
      if χ = 1 then (Polynomial.polyTotient Q : ℂ) else 0 := by
  let _ := PaperLib.Polynomial.finite_quotient_span hQ.ne_zero
  let _ : Fintype (F[X] ⧸ Ideal.span {Q}) := Fintype.ofFinite _
  rw [← sum_quotient_span_apply hQ.ne_zero χ]
  have hbij : Function.Bijective (fun v : Fin Q.natDegree → F ↦
      Ideal.Quotient.mk (Ideal.span {Q})
        (((Polynomial.degreeLTEquiv F Q.natDegree).symm v :
          Polynomial.degreeLT F Q.natDegree) : F[X])) := by
    refine ⟨fun v₁ v₂ heq ↦ ?_, fun x ↦ ?_⟩
    · rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at heq
      apply (Polynomial.degreeLTEquiv F Q.natDegree).symm.injective; ext1; by_contra hne
      have hd₁ := Polynomial.mem_degreeLT.mp
          ((Polynomial.degreeLTEquiv F Q.natDegree).symm v₁).property
      have hd₂ := Polynomial.mem_degreeLT.mp
          ((Polynomial.degreeLTEquiv F Q.natDegree).symm v₂).property
      have hlt : ((((Polynomial.degreeLTEquiv F Q.natDegree).symm v₁ :
          Polynomial.degreeLT F Q.natDegree) : F[X]) -
          (((Polynomial.degreeLTEquiv F Q.natDegree).symm v₂ :
          Polynomial.degreeLT F Q.natDegree) : F[X])).degree < Q.degree := by
        rw [Polynomial.degree_eq_natDegree hQ.ne_zero]
        exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hd₁ hd₂)
      exact not_lt_of_ge (Polynomial.degree_le_of_dvd heq (sub_ne_zero.mpr hne)) hlt
    · obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hrem : g %ₘ Q ∈ Polynomial.degreeLT F Q.natDegree := by
        rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hQ.ne_zero]
        exact Polynomial.degree_modByMonic_lt g hQ
      refine ⟨Polynomial.degreeLTEquiv F Q.natDegree ⟨g %ₘ Q, hrem⟩, ?_⟩
      dsimp only; rw [LinearEquiv.symm_apply_apply]
      refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨-(g /ₘ Q), ?_⟩)
      have hdiv := Polynomial.modByMonic_add_div g Q
      calc g %ₘ Q - g = (g %ₘ Q + Q * (g /ₘ Q)) - g - Q * (g /ₘ Q) := by ring
        _ = Q * -(g /ₘ Q) := by rw [hdiv]; ring
  exact Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl
end RowOrthogonality

section ParityAndInduction
variable {F : Type*} [Field F]

/-- A polynomial Dirichlet character $\chi$ modulo $Q \in F[X]$ is *even at infinity*
(unramified at $\infty$) if $\chi(c) = 1$ for every nonzero constant $c \in F^\times$. -/
def IsEvenAtInfty {Q : F[X]} (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) : Prop :=
  _root_.Polynomial.IsTrivialOnConstants χ

/-- Canonical equivalence between `PaperLib.MulChar.IsEvenAtInfty` and
`Polynomial.IsTrivialOnConstants`. -/
theorem isEvenAtInfty_iff_isTrivialOnConstants {Q : F[X]}
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) :
    IsEvenAtInfty χ ↔ _root_.Polynomial.IsTrivialOnConstants χ := Iff.rfl

/-- Definitional unfolding of `PaperLib.MulChar.IsEvenAtInfty`. -/
theorem isEvenAtInfty_def {Q : F[X]} (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) :
    IsEvenAtInfty χ = (∀ c : Fˣ, polyEval χ (Polynomial.C (c : F)) = 1) :=
  propext (_root_.Polynomial.isTrivialOnConstants_def χ)

@[grind =] theorem isEvenAtInfty_iff {Q : F[X]} {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} :
    IsEvenAtInfty χ ↔ ∀ c : Fˣ, polyEval χ (Polynomial.C (c : F)) = 1 :=
  _root_.Polynomial.isTrivialOnConstants_def χ

private theorem isCoprime_C_unit (c : Fˣ) (Q : F[X]) : IsCoprime (Polynomial.C (c : F)) Q :=
  ⟨Polynomial.C (↑c⁻¹ : F), 0, by simp [← map_mul]⟩

/-- A polynomial Dirichlet character $\chi$ modulo $Q \in F[X]$ is *odd at infinity*
(tamely ramified at $\infty$) if it is not even at infinity. -/
def IsOddAtInfty {Q : F[X]} (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) : Prop := ¬ IsEvenAtInfty χ

/-- Canonical equivalence between `PaperLib.MulChar.IsOddAtInfty` and
`¬ Polynomial.IsTrivialOnConstants`. -/
theorem isOddAtInfty_iff_not_isTrivialOnConstants {Q : F[X]}
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) :
    IsOddAtInfty χ ↔ ¬ _root_.Polynomial.IsTrivialOnConstants χ := Iff.rfl

/-- Definitional unfolding of `PaperLib.MulChar.IsOddAtInfty`. -/
theorem isOddAtInfty_def {Q : F[X]} (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) :
    IsOddAtInfty χ = ¬ IsEvenAtInfty χ := by rfl

@[grind =] theorem isOddAtInfty_iff {Q : F[X]} {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} :
    IsOddAtInfty χ ↔ ∃ c : Fˣ, polyEval χ (Polynomial.C (c : F)) ≠ 1 := by
  simp [isOddAtInfty_def, isEvenAtInfty_iff]

/-- The principal Dirichlet character modulo $Q$ is never odd at infinity. -/
theorem not_isOddAtInfty_one {Q : F[X]} :
    ¬ IsOddAtInfty (1 : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) := by
  rw [isOddAtInfty_def, not_not, isEvenAtInfty_iff]
  intro c
  rw [polyEval_def, MulChar.one_apply
    (PaperLib.Polynomial.isUnit_quotient_span_mk_iff.mpr (isCoprime_C_unit c Q))]

/-- For finite $F^\times$, if $\chi$ is odd at infinity, $\sum_{c \in F^\times} \chi(c) = 0$. -/
theorem sum_units_polyEval_C_eq_zero [Fintype Fˣ] {Q : F[X]}
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : IsOddAtInfty χ) :
    ∑ c : Fˣ, polyEval χ (Polynomial.C (c : F)) = 0 := by
  classical
  obtain ⟨c₀, hc₀⟩ := isOddAtInfty_iff.mp hχ
  refine eq_zero_of_mul_eq_self_left hc₀ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft c₀) _ _ fun c ↦ ?_
  change _ = polyEval χ (Polynomial.C ↑(c₀ * c))
  rw [Units.val_mul, map_mul, polyEval_mul]

/-- Induction $\mathrm{ind}_D^Q(\psi) \in \mathrm{MulChar}(F[X] \mathbin{/} (Q), \mathbb{C})$ of a
Dirichlet character $\psi$ modulo $D$ along a divisor $D \mid Q$. -/
noncomputable def inducePolyChar {D Q : F[X]} (hDQ : D ∣ Q)
    (ψ : MulChar (F[X] ⧸ Ideal.span {D}) ℂ) : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ :=
  _root_.Polynomial.changeDirichletLevel hDQ ψ

/-- Canonical equality between `PaperLib.MulChar.inducePolyChar` and
`Polynomial.changeDirichletLevel`. -/
theorem inducePolyChar_eq_changeDirichletLevel {D Q : F[X]} (hDQ : D ∣ Q)
    (ψ : MulChar (F[X] ⧸ Ideal.span {D}) ℂ) :
    inducePolyChar hDQ ψ = _root_.Polynomial.changeDirichletLevel hDQ ψ := by rfl

/-- Definitional unfolding of `PaperLib.MulChar.inducePolyChar`. -/
theorem inducePolyChar_def {D Q : F[X]} (hDQ : D ∣ Q) (ψ : MulChar (F[X] ⧸ Ideal.span {D}) ℂ) :
    inducePolyChar hDQ ψ = MulChar.ofUnitHom (ψ.toUnitHom.comp (Units.map
      (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hDQ)).toMonoidHom)) := by
  rfl

/-- Unit-homomorphism characterization of `PaperLib.MulChar.inducePolyChar`. -/
@[grind =] theorem toUnitHom_inducePolyChar {D Q : F[X]} (hDQ : D ∣ Q)
    (ψ : MulChar (F[X] ⧸ Ideal.span {D}) ℂ) :
    (inducePolyChar hDQ ψ).toUnitHom = ψ.toUnitHom.comp (Units.map
      (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr hDQ)).toMonoidHom) := by
  simp [inducePolyChar_def]

@[simp, grind =] theorem one_inducePolyChar {D Q : F[X]} (hDQ : D ∣ Q) :
    inducePolyChar hDQ (1 : MulChar (F[X] ⧸ Ideal.span {D}) ℂ) = 1 :=
  map_one (_root_.Polynomial.changeDirichletLevel hDQ)

@[simp, grind =] theorem mul_inducePolyChar {D Q : F[X]} (hDQ : D ∣ Q)
    (ψ₁ ψ₂ : MulChar (F[X] ⧸ Ideal.span {D}) ℂ) :
    inducePolyChar hDQ (ψ₁ * ψ₂) = inducePolyChar hDQ ψ₁ * inducePolyChar hDQ ψ₂ :=
  map_mul (_root_.Polynomial.changeDirichletLevel hDQ) ψ₁ ψ₂

@[simp, grind =] theorem inducePolyChar_refl {D : F[X]} (ψ : MulChar (F[X] ⧸ Ideal.span {D}) ℂ) :
    inducePolyChar (dvd_refl D) ψ = ψ := by
  apply equivToUnitHom.injective
  rw [← toUnitHom_eq, ← toUnitHom_eq, toUnitHom_inducePolyChar]; ext u; rw [MonoidHom.comp_apply]
  have hu : Units.map (Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr (dvd_refl D))).toMonoidHom u = u := by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (u : F[X] ⧸ Ideal.span {D})
    apply Units.ext
    change Ideal.Quotient.factor _ (u : F[X] ⧸ Ideal.span {D}) = (u : F[X] ⧸ Ideal.span {D})
    rw [← hf, Ideal.Quotient.factor_mk]
  rw [hu]

/-- Transitivity of character induction along $D_1 \mid D_2 \mid Q$. -/
theorem inducePolyChar_trans {D₁ D₂ Q : F[X]} (h₁ : D₁ ∣ D₂) (h₂ : D₂ ∣ Q)
    (ψ : MulChar (F[X] ⧸ Ideal.span {D₁}) ℂ) :
    inducePolyChar h₂ (inducePolyChar h₁ ψ) = inducePolyChar (dvd_trans h₁ h₂) ψ :=
  (_root_.Polynomial.changeDirichletLevel_trans h₁ h₂ ψ).symm

/-- On any polynomial $f$ coprime to $Q$, $(\mathrm{ind}_D^Q \psi)(f) = \psi(f)$. -/
theorem inducePolyChar_polyEval_of_isCoprime {D Q : F[X]} (hDQ : D ∣ Q)
    (ψ : MulChar (F[X] ⧸ Ideal.span {D}) ℂ) {f : F[X]} (hf : IsCoprime f Q) :
    polyEval (inducePolyChar hDQ ψ) f = polyEval ψ f :=
  _root_.Polynomial.changeDirichletLevel_eval_of_isCoprime hDQ ψ hf

/-- Full polynomial evaluation formula for `PaperLib.MulChar.inducePolyChar`. -/
theorem inducePolyChar_polyEval {D Q : F[X]} (hDQ : D ∣ Q)
    (ψ : MulChar (F[X] ⧸ Ideal.span {D}) ℂ) (f : F[X]) [Decidable (IsCoprime f Q)] :
    polyEval (inducePolyChar hDQ ψ) f = if IsCoprime f Q then polyEval ψ f else 0 := by
  by_cases hf : IsCoprime f Q
  · rw [ite_eq_left hf, inducePolyChar_polyEval_of_isCoprime hDQ ψ hf]
  · rw [ite_eq_right hf, polyEval_eq_zero_of_not_isCoprime _ hf]

/-- Induction along $D \mid Q$ preserves evenness at infinity in both directions. -/
@[grind =] theorem isEvenAtInfty_inducePolyChar_iff {D Q : F[X]} (hDQ : D ∣ Q)
    (ψ : MulChar (F[X] ⧸ Ideal.span {D}) ℂ) :
    IsEvenAtInfty (inducePolyChar hDQ ψ) ↔ IsEvenAtInfty ψ := by
  rw [isEvenAtInfty_iff, isEvenAtInfty_iff]
  exact forall_congr' fun c ↦ by
    rw [inducePolyChar_polyEval_of_isCoprime hDQ ψ (isCoprime_C_unit c Q)]

/-- Induction along $D \mid Q$ preserves oddness at infinity in both directions. -/
@[grind =] theorem isOddAtInfty_inducePolyChar_iff {D Q : F[X]} (hDQ : D ∣ Q)
    (ψ : MulChar (F[X] ⧸ Ideal.span {D}) ℂ) :
    IsOddAtInfty (inducePolyChar hDQ ψ) ↔ IsOddAtInfty ψ :=
  not_congr (isEvenAtInfty_inducePolyChar_iff hDQ ψ)

/-- For $Q \neq 0$ and $D \mid Q$, character induction $\mathrm{ind}_D^Q$ is injective. -/
theorem inducePolyChar_injective {D Q : F[X]} (hQ : Q ≠ 0) (hDQ : D ∣ Q) :
    Function.Injective (inducePolyChar hDQ :
      MulChar (F[X] ⧸ Ideal.span {D}) ℂ → MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) := by
  intro ψ₁ ψ₂ h
  apply equivToUnitHom.injective; rw [← toUnitHom_eq, ← toUnitHom_eq]; ext u
  obtain ⟨v, rfl⟩ := PaperLib.Polynomial.unitsMap_quotient_factor_surjective hQ hDQ u
  have hto := congrArg toUnitHom h
  rw [toUnitHom_inducePolyChar, toUnitHom_inducePolyChar] at hto
  exact congrArg Units.val (DFunLike.congr_fun hto v)

/-- A polynomial Dirichlet character $\chi$ modulo $Q \in F[X]$ is *primitive* if it is not induced
from any proper monic divisor $D \mid Q$ ($\deg D < \deg Q$). -/
def IsPrimitivePolyChar {Q : F[X]} (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) : Prop :=
  ¬ ∃ (D : F[X]) (hDQ : D ∣ Q), D.Monic ∧ D.natDegree < Q.natDegree ∧
    ∃ ψ : MulChar (F[X] ⧸ Ideal.span {D}) ℂ, inducePolyChar hDQ ψ = χ

/-- Definitional unfolding of `PaperLib.MulChar.IsPrimitivePolyChar`. -/
theorem isPrimitivePolyChar_def {Q : F[X]} (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) :
    IsPrimitivePolyChar χ =
      ¬ ∃ (D : F[X]) (hDQ : D ∣ Q), D.Monic ∧ D.natDegree < Q.natDegree ∧
        ∃ ψ : MulChar (F[X] ⧸ Ideal.span {D}) ℂ, inducePolyChar hDQ ψ = χ := by rfl

/-- Universal-quantifier characterization of `PaperLib.MulChar.IsPrimitivePolyChar`. -/
theorem isPrimitivePolyChar_iff {Q : F[X]} {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} :
    IsPrimitivePolyChar χ ↔
      ∀ (D : F[X]) (hDQ : D ∣ Q), D.Monic → D.natDegree < Q.natDegree →
        ∀ ψ : MulChar (F[X] ⧸ Ideal.span {D}) ℂ, inducePolyChar hDQ ψ ≠ χ :=
  ⟨fun h D hDQ hDm hDlt ψ hψ ↦ h ⟨D, hDQ, hDm, hDlt, ψ, hψ⟩,
    fun h ⟨D, hDQ, hDm, hDlt, ψ, hψ⟩ ↦ h D hDQ hDm hDlt ψ hψ⟩

/-- For any nonzero modulus $Q \neq 0$, `PaperLib.MulChar.IsPrimitivePolyChar` agrees with
`Polynomial.IsPrimitiveDirichletChar`. -/
theorem isPrimitivePolyChar_iff_isPrimitiveDirichletChar {Q : F[X]} (hQ : Q ≠ 0)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} :
    IsPrimitivePolyChar χ ↔ _root_.Polynomial.IsPrimitiveDirichletChar χ := by
  constructor
  · intro hprim
    rw [_root_.Polynomial.isPrimitiveDirichletChar_iff]
    intro G hfac
    obtain ⟨hGQ, ψ, hψ⟩ := (_root_.Polynomial.factorsThrough_iff χ G).mp hfac
    have hG0 : G ≠ 0 := ne_zero_of_dvd_ne_zero hQ hGQ
    let G₀ : F[X] := Polynomial.C G.leadingCoeff⁻¹ * G
    have hG₀m : G₀.Monic := by
      dsimp only [G₀]; rw [mul_comm]
      exact Polynomial.monic_mul_leadingCoeff_inv hG0
    have hG₀G : G₀ ∣ G := ⟨Polynomial.C G.leadingCoeff, by
      dsimp only [G₀]
      calc G = Polynomial.C (G.leadingCoeff⁻¹ * G.leadingCoeff) * G := by
            rw [inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hG0), Polynomial.C_1, one_mul]
        _ = (Polynomial.C G.leadingCoeff⁻¹ * G) * Polynomial.C G.leadingCoeff := by
            rw [Polynomial.C.map_mul]; ring⟩
    have hGG₀ : G ∣ G₀ := ⟨Polynomial.C G.leadingCoeff⁻¹, by dsimp only [G₀]; ring⟩
    have hG₀Q : G₀ ∣ Q := dvd_trans hG₀G hGQ
    have hnotlt : ¬ G₀.natDegree < Q.natDegree := fun hlt ↦
      isPrimitivePolyChar_iff.mp hprim G₀ hG₀Q hG₀m hlt
        (_root_.Polynomial.changeDirichletLevel hGG₀ ψ) (by
          rw [inducePolyChar_eq_changeDirichletLevel,
            ← _root_.Polynomial.changeDirichletLevel_trans hGG₀ hG₀Q ψ, hψ])
    have hdegG₀ : G₀.natDegree = G.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hG0))
    obtain ⟨E, hQE⟩ := hGQ
    have hE0 : E ≠ 0 := right_ne_zero_of_mul (hQE ▸ hQ)
    have hdegQ : Q.natDegree = G.natDegree + E.natDegree := by
      rw [hQE, Polynomial.natDegree_mul hG0 hE0]
    have hdegE : E.natDegree = 0 := by omega
    obtain ⟨uE, huE⟩ := Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_iff_natDegree_eq hE0).mpr hdegE)
    exact ⟨(uE⁻¹ : F[X]ˣ), by rw [hQE, ← huE, mul_assoc, Units.mul_inv, mul_one]⟩
  · intro hprim
    refine isPrimitivePolyChar_iff.mpr fun D hDQ hDm hDlt ψ hψ ↦ ?_
    have hQD : Q ∣ D := (_root_.Polynomial.isPrimitiveDirichletChar_iff χ).mp hprim D
      ((_root_.Polynomial.factorsThrough_iff χ D).mpr ⟨hDQ, ψ, hψ.symm⟩)
    have hle := Polynomial.natDegree_le_of_dvd hQD hDm.ne_zero
    omega

/-- Modulo an irreducible $P \in F[X]$, $\chi$ is primitive if and only if $\chi \neq 1$. -/
theorem isPrimitivePolyChar_iff_ne_one_of_irreducible {P : F[X]} (hPi : Irreducible P)
    {χ : MulChar (F[X] ⧸ Ideal.span {P}) ℂ} : IsPrimitivePolyChar χ ↔ χ ≠ 1 := by
  refine ⟨fun hprim h1 ↦ hprim ⟨1, one_dvd P, Polynomial.monic_one,
    by rw [Polynomial.natDegree_one]; exact hPi.natDegree_pos,
    1, by rw [h1, one_inducePolyChar]⟩,
    fun hne ↦ isPrimitivePolyChar_iff.mpr fun D hDP hDm hDlt ψ hψ ↦ hne ?_⟩
  obtain ⟨E, hPE⟩ := hDP
  rcases hPi.isUnit_or_isUnit hPE with huD | huE
  · have hc := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit huD)
    have hlc : D.leadingCoeff = 1 := hDm
    rw [hc, Polynomial.leadingCoeff_C] at hlc
    have hD1 : D = 1 := by rw [hc, hlc, map_one]
    subst hD1
    have htop : Ideal.span {(1 : F[X])} = ⊤ := Ideal.span_singleton_one
    have : Subsingleton (F[X] ⧸ Ideal.span {(1 : F[X])}) :=
      htop ▸ Submodule.Quotient.subsingleton_iff.mpr rfl
    have hψ1 : ψ = 1 := by
      ext u; rw [Subsingleton.elim u 1, Units.val_one, MulChar.map_one,
        MulChar.map_one]
    rw [← hψ, hψ1, one_inducePolyChar]
  · have hdeg : P.natDegree = D.natDegree := by
      rw [hPE, Polynomial.natDegree_mul hDm.ne_zero huE.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit huE, add_zero]
    omega
end ParityAndInduction
end PaperLib.MulChar

namespace PaperLib.Polynomial
open _root_.Polynomial

/-! ### 3. Character finsets, column orthogonality, and odd primitive character density -/

section DirichletAndOddPrimitiveBasic
variable {F : Type*} [Field F] [Finite F]

/-- The finite set $\mathcal{X}(Q)$ of complex Dirichlet characters modulo $Q \in F[X]$
(the full character group when $Q \neq 0$ and $\emptyset$ when $Q = 0$). -/
noncomputable def dirichletChars (Q : F[X]) : Finset (MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) := by
  classical
  let ft : Fintype (MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) := Fintype.ofFinite _
  exact if Q ≠ 0 then @Finset.univ _ ft else ∅

/-- Definitional unfolding of `PaperLib.Polynomial.dirichletChars`. -/
theorem dirichletChars_def (Q : F[X]) [Decidable (Q ≠ 0)] :
    dirichletChars Q =
      if Q ≠ 0 then @Finset.univ (MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (Fintype.ofFinite _)
      else ∅ := by unfold dirichletChars; split_ifs <;> rfl

@[simp, grind =] theorem dirichletChars_zero : dirichletChars (0 : F[X]) = ∅ := by
  classical simp [dirichletChars_def]

@[simp] theorem mem_dirichletChars {Q : F[X]} (hQ : Q ≠ 0)
    (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) : χ ∈ dirichletChars Q := by
  classical
  rw [dirichletChars_def, ite_eq_left hQ]
  exact @Finset.mem_univ (MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) (Fintype.ofFinite _) χ

/-- For $Q \neq 0$, there are $\phi(Q)$ complex Dirichlet characters modulo $Q$. -/
@[simp, grind =] theorem card_dirichletChars {Q : F[X]} (hQ : Q ≠ 0) :
    (dirichletChars Q).card = polyTotient Q := by
  classical
  let _ : NeZero (Monoid.exponent (F[X] ⧸ Ideal.span {Q})ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (F[X] ⧸ Ideal.span {Q})ˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  let ft : Fintype (MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) := Fintype.ofFinite _
  rw [dirichletChars_def, ite_eq_left hQ, @Finset.card_univ _ ft, ← @Nat.card_eq_fintype_card _ ft,
    MulChar.natCard_eq_natCard_units, polyTotient_of_ne_zero hQ]

/-- **Column orthogonality** for polynomial Dirichlet characters modulo $Q \neq 0$:
$\sum_{\chi \in \mathcal{X}(Q)} \chi(f)\,\overline{\chi(g)}$ equals $\phi(Q)$ when
$\mathrm{IsCoprime}(f, Q)$, $\mathrm{IsCoprime}(g, Q)$, and $Q \mid (f - g)$, and $0$ otherwise. -/
theorem sum_dirichletChars_polyEval_mul_conj {Q : F[X]} (hQ : Q ≠ 0) (f g : F[X])
    [Decidable (IsCoprime f Q ∧ IsCoprime g Q ∧ Q ∣ (f - g))] :
    ∑ χ ∈ dirichletChars Q,
        PaperLib.MulChar.polyEval χ f * starRingEnd ℂ (PaperLib.MulChar.polyEval χ g) =
      if IsCoprime f Q ∧ IsCoprime g Q ∧ Q ∣ (f - g) then (polyTotient Q : ℂ) else 0 := by
  classical
  let _ : NeZero (Monoid.exponent (F[X] ⧸ Ideal.span {Q})ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (F[X] ⧸ Ideal.span {Q})ˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  let ft : Fintype (MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) := Fintype.ofFinite _
  simp_rw [PaperLib.MulChar.star_polyEval, PaperLib.MulChar.polyEval_def]
  rw [dirichletChars_def, ite_eq_left hQ, ← @finsum_eq_sum_of_fintype _ _ _ ft,
    MulChar.finsum_mul_inv_apply]
  have hcond : (IsUnit (Ideal.Quotient.mk (Ideal.span {Q}) g) ∧
      Ideal.Quotient.mk (Ideal.span {Q}) f = Ideal.Quotient.mk (Ideal.span {Q}) g) ↔
      (IsCoprime f Q ∧ IsCoprime g Q ∧ Q ∣ (f - g)) := by
    rw [isUnit_quotient_span_mk_iff, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    refine ⟨fun ⟨hg, hfg⟩ ↦ ⟨?_, hg, hfg⟩, fun ⟨_, hg, hfg⟩ ↦ ⟨hg, hfg⟩⟩
    rw [← isUnit_quotient_span_mk_iff, Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hfg)]
    exact isUnit_quotient_span_mk_iff.mpr hg
  by_cases hc : IsCoprime f Q ∧ IsCoprime g Q ∧ Q ∣ (f - g)
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc, polyTotient_of_ne_zero hQ]
  · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc]

/-- The finite subset $\mathcal{X}_{\mathrm{odd}}^{\mathrm{prim}}(Q) \subseteq \mathcal{X}(Q)$ of
Dirichlet characters modulo $Q \in F[X]$ that are both odd at infinity and primitive modulo $Q$. -/
noncomputable def oddPrimitiveChars (Q : F[X]) : Finset (MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) := by
  classical
  exact (dirichletChars Q).filter fun χ ↦
    PaperLib.MulChar.IsOddAtInfty χ ∧ PaperLib.MulChar.IsPrimitivePolyChar χ

/-- Definitional unfolding of `PaperLib.Polynomial.oddPrimitiveChars`. -/
theorem oddPrimitiveChars_def (Q : F[X])
    [DecidablePred fun χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ ↦
      PaperLib.MulChar.IsOddAtInfty χ ∧ PaperLib.MulChar.IsPrimitivePolyChar χ] :
    oddPrimitiveChars Q =
      (dirichletChars Q).filter fun χ ↦
        PaperLib.MulChar.IsOddAtInfty χ ∧ PaperLib.MulChar.IsPrimitivePolyChar χ := by
  unfold oddPrimitiveChars; ext χ; simp only [Finset.mem_filter]

@[simp, grind =] theorem mem_oddPrimitiveChars {Q : F[X]} (hQ : Q ≠ 0)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} :
    χ ∈ oddPrimitiveChars Q ↔
      PaperLib.MulChar.IsOddAtInfty χ ∧ PaperLib.MulChar.IsPrimitivePolyChar χ := by
  classical rw [oddPrimitiveChars_def, Finset.mem_filter, and_iff_right (mem_dirichletChars hQ χ)]

@[simp] theorem one_notMem_oddPrimitiveChars (Q : F[X]) :
    (1 : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) ∉ oddPrimitiveChars Q := by
  classical
  rw [oddPrimitiveChars_def, Finset.mem_filter]
  exact fun h ↦ PaperLib.MulChar.not_isOddAtInfty_one h.2.1

/-- For every $Q \in F[X]$, $\#\mathcal{X}_{\mathrm{odd}}^{\mathrm{prim}}(Q) \le \phi(Q)$. -/
theorem card_oddPrimitiveChars_le_polyTotient (Q : F[X]) :
    (oddPrimitiveChars Q).card ≤ polyTotient Q := by
  classical
  by_cases hQ : Q = 0
  · subst hQ; simp [oddPrimitiveChars_def]
  · rw [oddPrimitiveChars_def]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_dirichletChars hQ)

/-- **Real density upper bound**: for $Q \neq 0$,
$\frac{\#\mathcal{X}_{\mathrm{odd}}^{\mathrm{prim}}(Q)}{\phi(Q)} \le 1$. -/
theorem card_oddPrimitiveChars_div_polyTotient_le_one {Q : F[X]} (hQ : Q ≠ 0) :
    ((oddPrimitiveChars Q).card : ℝ) / (polyTotient Q : ℝ) ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr (polyTotient_pos hQ))).mpr
    (Nat.cast_le.mpr (card_oddPrimitiveChars_le_polyTotient Q))

/-- **Degree-bound sharpness witness**: at $Q = 1$ ($\deg Q = 0$), `oddPrimitiveChars 1 = ∅`. -/
@[simp, grind =] theorem oddPrimitiveChars_one : oddPrimitiveChars (1 : F[X]) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro χ hχ
  obtain ⟨hodd, _⟩ := (mem_oddPrimitiveChars one_ne_zero).mp hχ
  obtain ⟨c, hc⟩ := PaperLib.MulChar.isOddAtInfty_iff.mp hodd
  have htop : Ideal.span {(1 : F[X])} = ⊤ := Ideal.span_singleton_one
  have : Subsingleton (F[X] ⧸ Ideal.span {(1 : F[X])}) :=
    htop ▸ Submodule.Quotient.subsingleton_iff.mpr rfl
  rw [PaperLib.MulChar.polyEval_def,
    Subsingleton.elim (Ideal.Quotient.mk (Ideal.span {(1 : F[X])}) (C (c : F))) 1,
    MulChar.map_one] at hc
  exact hc rfl
end DirichletAndOddPrimitiveBasic

private noncomputable def constUnitsHom {F : Type*} [Field F] (Q : F[X]) :
    Fˣ →* (F[X] ⧸ Ideal.span {Q})ˣ :=
  Units.map (algebraMap F (F[X] ⧸ Ideal.span {Q})).toMonoidHom

private theorem constUnitsHom_injective {F : Type*} [Field F] {Q : F[X]} (hd : 1 ≤ Q.natDegree) :
    Function.Injective (constUnitsHom Q) := by
  intro c₁ c₂ h
  have hmk : Ideal.Quotient.mk (Ideal.span {Q}) (C (c₁ : F)) =
      Ideal.Quotient.mk (Ideal.span {Q}) (C (c₂ : F)) := congrArg Units.val h
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, ← map_sub] at hmk
  apply Units.ext; by_contra hne
  have hdeg := natDegree_le_of_dvd hmk (C_ne_zero.mpr (sub_ne_zero.mpr hne))
  rw [natDegree_C] at hdeg; omega

private theorem card_normalizedFactors_toFinset_le_natDegree {F : Type*} [Field F] [DecidableEq F]
    {Q : F[X]} (hQ : Q.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors Q).toFinset.card ≤ Q.natDegree := by
  have hprod : (UniqueFactorizationMonoid.normalizedFactors Q).prod = Q := by
    have h := leadingCoeff_mul_prod_normalizedFactors Q
    rwa [hQ.leadingCoeff, C_1, one_mul] at h
  have hdeg_sum : ((UniqueFactorizationMonoid.normalizedFactors Q).map natDegree).sum =
      Q.natDegree := by
    conv_rhs => rw [← hprod]
    exact (Polynomial.natDegree_multiset_prod_of_monic _ fun P hP ↦
      ((Polynomial.mem_normalizedFactors_iff hQ.ne_zero).mp hP).2.1).symm
  have hpos : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors Q, 1 ≤ P.natDegree := fun P hP ↦
    ((Polynomial.mem_normalizedFactors_iff hQ.ne_zero).mp hP).1.natDegree_pos
  calc (UniqueFactorizationMonoid.normalizedFactors Q).toFinset.card
      ≤ Multiset.card (UniqueFactorizationMonoid.normalizedFactors Q) := Multiset.toFinset_card_le _
    _ = ((UniqueFactorizationMonoid.normalizedFactors Q).map fun _ ↦ (1 : ℕ)).sum := by simp
    _ ≤ ((UniqueFactorizationMonoid.normalizedFactors Q).map natDegree).sum :=
        Multiset.sum_map_le_sum_map _ _ hpos
    _ = Q.natDegree := hdeg_sum

section EvenAndOddPrimitiveDensity
variable {F : Type*} [Field F] [Fintype F]

/-- **Exact count of even characters** modulo $Q$ of positive degree $\deg Q \ge 1$:
$(|F| - 1) \cdot \#\{\chi \in \mathcal{X}(Q) : \chi \text{ even at } \infty\} = \phi(Q)$. -/
theorem card_mul_card_filter_isEvenAtInfty {Q : F[X]}
    (hd : 1 ≤ Q.natDegree) :
    let _ := Classical.propDecidable
    (Fintype.card F - 1) * ((dirichletChars Q).filter PaperLib.MulChar.IsEvenAtInfty).card =
      polyTotient Q := by
  dsimp only; classical
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hd
  let _ : NeZero (Monoid.exponent (F[X] ⧸ Ideal.span {Q})ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (F[X] ⧸ Ideal.span {Q})ˣ) :=
    MulChar.hasEnoughRootsOfUnity_complex _
  let H : Subgroup (F[X] ⧸ Ideal.span {Q})ˣ := (constUnitsHom Q).range
  have hfeq : (dirichletChars Q).filter PaperLib.MulChar.IsEvenAtInfty =
      MulChar.annihilatorFinset ℂ H := by
    ext χ
    rw [Finset.mem_filter, and_iff_right (mem_dirichletChars hQ0 χ),
      PaperLib.MulChar.isEvenAtInfty_iff, MulChar.mem_annihilatorFinset]
    simp only [H, MonoidHom.mem_range, forall_exists_index, forall_apply_eq_imp_iff]; rfl
  have hcardH : Nat.card H = Fintype.card F - 1 := by
    rw [← Fintype.card_units, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.ofInjective _ (constUnitsHom_injective hd))).symm
  rw [hfeq, MulChar.card_annihilatorFinset, ← hcardH, Subgroup.card_mul_index,
    polyTotient_of_ne_zero hQ0]

private theorem card_sub_one_mul_card_imprimitive_le {Q : F[X]}
    [DecidablePred fun χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ ↦
      ¬ PaperLib.MulChar.IsPrimitivePolyChar χ]
    (hQ : Q.Monic) (hsq : Squarefree Q) :
    (Fintype.card F - 1) *
      ((dirichletChars Q).filter fun χ ↦ ¬ PaperLib.MulChar.IsPrimitivePolyChar χ).card ≤
      Q.natDegree * polyTotient Q := by
  let _ : DecidableEq F := Classical.decEq F
  let S : Finset F[X] := (UniqueFactorizationMonoid.normalizedFactors Q).toFinset
  have hS_prop : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P ∣ Q := fun P hP ↦ by
    have hm := (Polynomial.mem_normalizedFactors_iff hQ.ne_zero).mp (Multiset.mem_toFinset.mp hP)
    exact ⟨hm.2.1, hm.1, UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
      (Multiset.mem_toFinset.mp hP)⟩
  have hquot_dvd : ∀ p : S, Q /ₘ p.val ∣ Q := fun p ↦ by
    obtain ⟨hPm, _, hPQ⟩ := hS_prop p.val p.property
    have hdiv := modByMonic_add_div Q p.val
    rw [(modByMonic_eq_zero_iff_dvd hPm).mpr hPQ, zero_add, mul_comm] at hdiv
    exact ⟨p.val, hdiv.symm⟩
  let _ : DecidableEq (MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) := Classical.decEq _
  have hsub : ((dirichletChars Q).filter fun χ ↦ ¬ PaperLib.MulChar.IsPrimitivePolyChar χ) ⊆
      S.attach.biUnion fun p ↦
        (dirichletChars (Q /ₘ p.val)).image (PaperLib.MulChar.inducePolyChar (hquot_dvd p)) := by
    intro χ hχ
    obtain ⟨_, hnotprim⟩ := Finset.mem_filter.mp hχ
    rw [PaperLib.MulChar.isPrimitivePolyChar_def, not_not] at hnotprim
    obtain ⟨D, ⟨E, hQE⟩, hDm, hDlt, ψ, rfl⟩ := hnotprim
    have hE0 : E ≠ 0 := right_ne_zero_of_mul (hQE ▸ hQ.ne_zero)
    have hEnu : ¬ IsUnit E := fun hu ↦ by
      have hd := natDegree_mul hDm.ne_zero hE0
      have := natDegree_eq_zero_of_isUnit hu; rw [← hQE] at hd; omega
    obtain ⟨P₀, hP₀_irr, hP₀E⟩ := WfDvdMonoid.exists_irreducible_factor hEnu hE0
    obtain ⟨P, hP_mem, hP_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hQ.ne_zero hP₀_irr
        (hP₀E.trans ⟨D, by rw [hQE, mul_comm]⟩)
    have hPS : P ∈ S := Multiset.mem_toFinset.mpr hP_mem
    obtain ⟨hPm, _, _⟩ := hS_prop P hPS
    obtain ⟨E', hEE'⟩ := hP_assoc.symm.dvd.trans hP₀E
    have hQ_eq : Q = P * (D * E') := by rw [hQE, hEE']; ring
    have hdiv_eq : Q /ₘ P = D * E' := by rw [hQ_eq, mul_divByMonic_cancel_left _ hPm]
    have hDR : D ∣ Q /ₘ P := ⟨E', hdiv_eq⟩
    have hR0 : Q /ₘ P ≠ 0 := fun h0 ↦ hQ.ne_zero (by rw [hQ_eq, ← hdiv_eq, h0, mul_zero])
    exact Finset.mem_biUnion.mpr ⟨⟨P, hPS⟩, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨PaperLib.MulChar.inducePolyChar hDR ψ, mem_dirichletChars hR0 _,
        PaperLib.MulChar.inducePolyChar_trans hDR (hquot_dvd ⟨P, hPS⟩) ψ⟩⟩
  have hcard_le :
      ((dirichletChars Q).filter fun χ ↦ ¬ PaperLib.MulChar.IsPrimitivePolyChar χ).card ≤
        ∑ p ∈ S.attach, polyTotient (Q /ₘ p.val) :=
    (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans_eq <|
        Finset.sum_congr rfl fun p _ ↦ card_dirichletChars fun h0 ↦ by
          obtain ⟨c, hc⟩ := hquot_dvd p; rw [h0, zero_mul] at hc; exact hQ.ne_zero hc
  calc (Fintype.card F - 1) *
        ((dirichletChars Q).filter fun χ ↦ ¬ PaperLib.MulChar.IsPrimitivePolyChar χ).card
      ≤ ∑ p ∈ S.attach, (Fintype.card F - 1) * polyTotient (Q /ₘ p.val) := by
        rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hcard_le
    _ ≤ ∑ _p ∈ S.attach, polyTotient Q := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        obtain ⟨hPm, hPi, hPQ⟩ := hS_prop p.val p.property
        have hmul : p.val * (Q /ₘ p.val) = Q := by
          have hdiv := modByMonic_add_div Q p.val
          rwa [(modByMonic_eq_zero_iff_dvd hPm).mpr hPQ, zero_add] at hdiv
        have hndvd : ¬ p.val ∣ (Q /ₘ p.val) := fun ⟨g, hg⟩ ↦
          hPi.not_isUnit (hsq p.val ⟨g, by rw [← hmul, hg]; ring⟩)
        have hcop : IsCoprime p.val (Q /ₘ p.val) := by
          rw [← isRelPrime_iff_isCoprime]; intro d ⟨c, hc⟩ hdR
          exact (hPi.isUnit_or_isUnit hc).resolve_right fun ⟨u, hu⟩ ↦
            hndvd (dvd_trans ⟨↑u⁻¹, by rw [hc, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩ hdR)
        have hP_ge : Fintype.card F - 1 ≤ polyTotient p.val := by
          rw [polyTotient_irreducible_eq_card_pow_sub_one hPi]
          exact Nat.sub_le_sub_right
            (by simpa using Nat.pow_le_pow_right Fintype.card_pos hPi.natDegree_pos) 1
        calc (Fintype.card F - 1) * polyTotient (Q /ₘ p.val)
            ≤ polyTotient p.val * polyTotient (Q /ₘ p.val) := Nat.mul_le_mul_right _ hP_ge
          _ = polyTotient Q := by rw [← polyTotient_mul_of_isCoprime hcop, hmul]
    _ = S.card * polyTotient Q := by simp [Finset.card_attach]
    _ ≤ Q.natDegree * polyTotient Q :=
        Nat.mul_le_mul_right _ (card_normalizedFactors_toFinset_le_natDegree hQ)

/-- **Quantitative odd primitive character bound** for monic squarefree $Q \in F[X]$ of degree
$d = \deg Q \ge 1$ ($q = |F|$):
$(q - 1)(\phi(Q) - \#\mathcal{X}_{\mathrm{odd}}^{\mathrm{prim}}(Q)) \le (d + 1)\phi(Q)$. -/
theorem card_sub_one_mul_polyTotient_sub_card_oddPrimitiveChars_le {Q : F[X]}
    (hQ : Q.Monic) (hsq : Squarefree Q) (hd : 1 ≤ Q.natDegree) :
    (Fintype.card F - 1) * (polyTotient Q - (oddPrimitiveChars Q).card) ≤
      (Q.natDegree + 1) * polyTotient Q := by
  classical
  have hsub_dir : oddPrimitiveChars Q ⊆ dirichletChars Q := by
    rw [oddPrimitiveChars_def]; exact Finset.filter_subset _ _
  have hunion : dirichletChars Q \ oddPrimitiveChars Q ⊆
      (dirichletChars Q).filter PaperLib.MulChar.IsEvenAtInfty ∪
        (dirichletChars Q).filter (fun χ ↦ ¬ PaperLib.MulChar.IsPrimitivePolyChar χ) :=
    fun χ hχ ↦ by
      rw [Finset.mem_sdiff, mem_oddPrimitiveChars hQ.ne_zero, not_and_or,
        PaperLib.MulChar.isOddAtInfty_def, not_not] at hχ
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      exact hχ.2.imp (fun he ↦ ⟨hχ.1, he⟩) (fun hi ↦ ⟨hχ.1, hi⟩)
  have hdiff_le : polyTotient Q - (oddPrimitiveChars Q).card ≤
      ((dirichletChars Q).filter PaperLib.MulChar.IsEvenAtInfty).card +
        ((dirichletChars Q).filter (fun χ ↦ ¬ PaperLib.MulChar.IsPrimitivePolyChar χ)).card := by
    rw [← card_dirichletChars hQ.ne_zero, ← Finset.card_sdiff_of_subset hsub_dir]
    exact (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
  calc (Fintype.card F - 1) * (polyTotient Q - (oddPrimitiveChars Q).card)
      ≤ (Fintype.card F - 1) * ((dirichletChars Q).filter PaperLib.MulChar.IsEvenAtInfty).card +
          (Fintype.card F - 1) *
            ((dirichletChars Q).filter (fun χ ↦ ¬ PaperLib.MulChar.IsPrimitivePolyChar χ)).card :=
        by rw [← mul_add]; exact Nat.mul_le_mul_left _ hdiff_le
    _ = polyTotient Q + (Fintype.card F - 1) *
          ((dirichletChars Q).filter (fun χ ↦ ¬ PaperLib.MulChar.IsPrimitivePolyChar χ)).card := by
        rw [card_mul_card_filter_isEvenAtInfty hd]
    _ ≤ polyTotient Q + Q.natDegree * polyTotient Q :=
        Nat.add_le_add_left (card_sub_one_mul_card_imprimitive_le hQ hsq) _
    _ = (Q.natDegree + 1) * polyTotient Q := by ring

/-- **Existence of odd primitive Dirichlet characters**: for monic squarefree $Q \in F[X]$ of
degree $d = \deg Q \ge 1$ with $|F| \ge d + 3$, `PaperLib.Polynomial.oddPrimitiveChars Q` is
nonempty. -/
theorem oddPrimitiveChars_nonempty {Q : F[X]}
    (hQ : Q.Monic) (hsq : Squarefree Q) (hd : 1 ≤ Q.natDegree)
    (hq : Q.natDegree + 3 ≤ Fintype.card F) : (oddPrimitiveChars Q).Nonempty := by
  rw [← Finset.card_pos]; by_contra h0
  have hbound := card_sub_one_mul_polyTotient_sub_card_oddPrimitiveChars_le hQ hsq hd
  rw [Nat.eq_zero_of_not_pos h0, Nat.sub_zero] at hbound
  have := Nat.le_of_mul_le_mul_right hbound (polyTotient_pos hQ.ne_zero); omega

/-- **Real density lower bound** for odd primitive Dirichlet characters modulo monic squarefree
$Q \in F[X]$ of degree $d = \deg Q \ge 1$:
$1 - \frac{d + 1}{|F| - 1} \le \frac{\#\mathcal{X}_{\mathrm{odd}}^{\mathrm{prim}}(Q)}{\phi(Q)}$. -/
theorem one_sub_div_le_card_oddPrimitiveChars_div_polyTotient {Q : F[X]}
    (hQ : Q.Monic) (hsq : Squarefree Q) (hd : 1 ≤ Q.natDegree) :
    1 - ((Q.natDegree + 1 : ℝ) / (Fintype.card F - 1 : ℝ)) ≤
      ((oddPrimitiveChars Q).card : ℝ) / (polyTotient Q : ℝ) := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card F : ℝ) := Nat.ofNat_le_cast.mpr hq2; linarith
  have htot_pos : (0 : ℝ) < (polyTotient Q : ℝ) := Nat.cast_pos.mpr (polyTotient_pos hQ.ne_zero)
  have hcast : (((Fintype.card F - 1) * (polyTotient Q - (oddPrimitiveChars Q).card) : ℕ) : ℝ) ≤
      (((Q.natDegree + 1) * polyTotient Q : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_sub_one_mul_polyTotient_sub_card_oddPrimitiveChars_le hQ hsq hd)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
    Nat.cast_sub (card_oddPrimitiveChars_le_polyTotient Q), Nat.cast_add, Nat.cast_one] at hcast
  rw [sub_le_iff_le_add, div_add_div _ _ htot_pos.ne' hq1_pos.ne',
    one_le_div (mul_pos htot_pos hq1_pos)]; linarith

/-- Over any finite field $F$, $\#\mathcal{X}_{\mathrm{odd}}^{\mathrm{prim}}(X) = |F| - 2$. -/
theorem card_oddPrimitiveChars_X :
    (oddPrimitiveChars (X : F[X])).card = Fintype.card F - 2 := by
  classical
  have hX0 : (X : F[X]) ≠ 0 := X_ne_zero
  have heq : oddPrimitiveChars (X : F[X]) = (dirichletChars (X : F[X])).erase 1 := by
    ext χ
    rw [mem_oddPrimitiveChars hX0, Finset.mem_erase, and_iff_left (mem_dirichletChars hX0 χ),
      PaperLib.MulChar.isPrimitivePolyChar_iff_ne_one_of_irreducible irreducible_X]
    refine ⟨fun h ↦ h.2, fun hne ↦ ⟨?_, hne⟩⟩
    rw [PaperLib.MulChar.isOddAtInfty_def]; intro heven; apply hne; ext u
    rw [PaperLib.MulChar.isEvenAtInfty_iff] at heven
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (u : F[X] ⧸ Ideal.span {(X : F[X])})
    have hrem : Ideal.Quotient.mk (Ideal.span {(X : F[X])}) f =
        Ideal.Quotient.mk (Ideal.span {(X : F[X])}) (C (f.eval 0)) := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, show (X : F[X]) = X - C 0 by simp,
        dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
    have hf0 : f.eval 0 ≠ 0 := fun hz ↦ by
      have _ : Nontrivial (F[X] ⧸ Ideal.span {(X : F[X])}) :=
        Ideal.Quotient.nontrivial_iff.mpr (by
          rw [ne_eq, Ideal.span_singleton_eq_top]; exact irreducible_X.not_isUnit)
      have hnu : ¬ IsUnit (Ideal.Quotient.mk (Ideal.span {(X : F[X])}) f) := by
        rw [hrem, hz, map_zero]; exact not_isUnit_zero
      exact hnu (hf ▸ u.isUnit)
    rw [← hf, hrem, MulChar.one_apply (hrem ▸ hf ▸ u.isUnit)]
    exact heven (Units.mk0 (f.eval 0) hf0)
  rw [heq, Finset.card_erase_of_mem (mem_dirichletChars hX0 1), card_dirichletChars hX0,
    polyTotient_irreducible_eq_card_pow_sub_one irreducible_X, natDegree_X, pow_one]; omega
end EvenAndOddPrimitiveDensity

/-! ### 4. Finite-field sharpness witnesses over $\mathbb{F}_2$ and $\mathbb{F}_5$ -/

section Witnesses
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Field-size sharpness witness**: over $\mathbb{F}_2 = \mathrm{ZMod}\,2$, every character is
even at infinity, so `PaperLib.Polynomial.oddPrimitiveChars Q = ∅` for all
$Q \in (\mathrm{ZMod}\,2)[X]$. -/
@[simp, grind =] theorem oddPrimitiveChars_zmod_two (Q : (ZMod 2)[X]) :
    oddPrimitiveChars Q = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]; intro χ hχ
  rw [oddPrimitiveChars_def, Finset.mem_filter] at hχ
  obtain ⟨c, hc⟩ := PaperLib.MulChar.isOddAtInfty_iff.mp hχ.2.1
  rw [Subsingleton.elim c 1, Units.val_one, map_one, PaperLib.MulChar.polyEval_one] at hc
  exact hc rfl

/-- Concrete non-vacuity witness over $\mathbb{F}_5 = \mathrm{ZMod}\,5$ ($\deg X + 3 = 4 \le 5$):
there are exactly $3$ odd primitive Dirichlet characters modulo $X \in (\mathrm{ZMod}\,5)[X]$. -/
theorem card_oddPrimitiveChars_X_zmod_five :
    (oddPrimitiveChars (X : (ZMod 5)[X])).card = 3 := by
  rw [card_oddPrimitiveChars_X, ZMod.card]
end Witnesses

end PaperLib.Polynomial
