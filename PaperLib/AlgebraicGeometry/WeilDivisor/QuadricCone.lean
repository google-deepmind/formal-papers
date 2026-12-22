module

public import PaperLib.AlgebraicGeometry.WeilDivisor.RegularPicard

import PaperLib.AlgebraicGeometry.Picard.Affine
import PaperLib.RingTheory.UniqueFactorizationDomain.Nagata
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# The Normal Affine Quadric Cone and Its Non-Cartier Ruling Divisor

Over any field `K` (`char(K) ≠ 2`), the affine quadric cone coordinate ring
`R_cone(K) = K[X₀, X₁, X₂] / (X₀ X₁ - X₂²)` embeds into `K[U, V]` as the `{±1}`-invariant subring
`K[U², V², U V]`, making `X_cone(K) = Spec(R_cone(K))` a two-dimensional normal Noetherian integral
scheme. Inverting `x₀` yields an explicit `K`-algebra isomorphism with `(K[T; T⁻¹])[X]` (which is
factorial), while the ruling prime `p_rul = (x₀, x₂)` is the unique height-one prime containing
`x₀`, satisfies `div(x₀) = 2 [p_rul]`, fails to be locally principal at the vertex `(x₀, x₁, x₂)`,
and generates `Cl(X_cone(K)) ≃+ ZMod 2`.

## Main declarations

- `TauCeti.AlgebraicGeometry.quadricConePoly`, `TauCeti.AlgebraicGeometry.QuadricConeRing`,
  `TauCeti.AlgebraicGeometry.quadricConeScheme`, `TauCeti.AlgebraicGeometry.rulingPrimeIdeal`,
  `TauCeti.AlgebraicGeometry.quadricConeAug`, `TauCeti.AlgebraicGeometry.vertexPrimeIdeal`,
  `TauCeti.AlgebraicGeometry.rulingCodimOnePoint`
- `TauCeti.AlgebraicGeometry.quadricConeToPoly`,
  `TauCeti.AlgebraicGeometry.quadricConeToBivar`,
  `TauCeti.AlgebraicGeometry.quadricConeAwayAlgEquivLaurentPoly`,
  `TauCeti.AlgebraicGeometry.ringKrullDim_quadricConeRing`,
  `TauCeti.AlgebraicGeometry.height_rulingPrimeIdeal`,
  `TauCeti.AlgebraicGeometry.principalDivisor_quadricConeX0`
- `TauCeti.AlgebraicGeometry.not_isPrincipal_rulingPrimeIdeal`,
  `TauCeti.AlgebraicGeometry.not_isLocallyPrincipal_rulingDivisor`,
  `TauCeti.AlgebraicGeometry.locallyPrincipalSubgroup_quadricCone_lt_top`,
  `TauCeti.AlgebraicGeometry.quadricConeClassGroupEquivZModTwo`,
  `TauCeti.AlgebraicGeometry.exists_quadricCone_rat_witness`
-/

public section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace MvPolynomial
open scoped nonZeroDivisors Polynomial LaurentPolynomial

universe u

namespace TauCeti.AlgebraicGeometry

section QuadricCone
section Definitions
variable (K : Type u) [Field K]

/-- The defining polynomial `X₀ X₁ - X₂² ∈ K[X₀, X₁, X₂]` of the affine quadric cone. -/
@[expose] noncomputable def quadricConePoly : MvPolynomial (Fin 3) K := X 0 * X 1 - X 2 ^ 2

/-- Definitional unfolding of `quadricConePoly`. -/
theorem quadricConePoly_def :
    quadricConePoly K = (X 0 * X 1 - X 2 ^ 2 : MvPolynomial (Fin 3) K) := rfl

/-- Coordinate ring `R_cone(K) = K[X₀, X₁, X₂] / (X₀ X₁ - X₂²)` of the affine quadric cone. -/
abbrev QuadricConeRing : Type u := MvPolynomial (Fin 3) K ⧸ Ideal.span {quadricConePoly K}

/-- The affine quadric cone scheme `X_cone(K) = Spec(R_cone(K))`. -/
noncomputable abbrev quadricConeScheme : Scheme.{u} := Spec (.of (QuadricConeRing K))

/-- Coordinate residue class `x₀ ∈ R_cone(K)`. -/
@[expose] noncomputable def quadricConeX0 : QuadricConeRing K :=
  Ideal.Quotient.mk (Ideal.span {quadricConePoly K}) (X 0)

/-- Coordinate residue class `x₁ ∈ R_cone(K)`. -/
@[expose] noncomputable def quadricConeX1 : QuadricConeRing K :=
  Ideal.Quotient.mk (Ideal.span {quadricConePoly K}) (X 1)

/-- Coordinate residue class `x₂ ∈ R_cone(K)`. -/
@[expose] noncomputable def quadricConeX2 : QuadricConeRing K :=
  Ideal.Quotient.mk (Ideal.span {quadricConePoly K}) (X 2)

/-- Definitional unfolding of `quadricConeX0`. -/
theorem quadricConeX0_def :
    quadricConeX0 K = Ideal.Quotient.mk (Ideal.span {quadricConePoly K}) (X 0) := rfl

/-- Definitional unfolding of `quadricConeX1`. -/
theorem quadricConeX1_def :
    quadricConeX1 K = Ideal.Quotient.mk (Ideal.span {quadricConePoly K}) (X 1) := rfl

/-- Definitional unfolding of `quadricConeX2`. -/
theorem quadricConeX2_def :
    quadricConeX2 K = Ideal.Quotient.mk (Ideal.span {quadricConePoly K}) (X 2) := rfl

/-- Defining relation `x₀ x₁ = x₂²` in `QuadricConeRing K`. -/
theorem quadricCone_rel : quadricConeX0 K * quadricConeX1 K = quadricConeX2 K ^ 2 := by
  rw [quadricConeX0, quadricConeX1, quadricConeX2, ← map_mul, ← map_pow, Ideal.Quotient.eq]
  exact Ideal.mem_span_singleton_self (quadricConePoly K)

/-- The ruling prime ideal `p_rul = (x₀, x₂) ⊂ R_cone(K)`. -/
@[expose] noncomputable def rulingPrimeIdeal : Ideal (QuadricConeRing K) :=
  Ideal.span {quadricConeX0 K, quadricConeX2 K}

/-- Definitional unfolding of `rulingPrimeIdeal`. -/
theorem rulingPrimeIdeal_def :
    rulingPrimeIdeal K = Ideal.span {quadricConeX0 K, quadricConeX2 K} := rfl

/-- Surjective `K`-algebra homomorphism `R_cone(K) ↠ K[X]` sending `(x₀, x₁, x₂) ↦ (0, X, 0)`. -/
@[expose] noncomputable def quadricConeToPoly : QuadricConeRing K →ₐ[K] K[X] :=
  Ideal.Quotient.liftₐ (Ideal.span {quadricConePoly K})
    (aeval (fun i : Fin 3 ↦ match i with | 0 => 0 | 1 => Polynomial.X | 2 => 0)) fun f hf ↦ by
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf; simp [quadricConePoly]

/-- Definitional unfolding of `quadricConeToPoly`. -/
theorem quadricConeToPoly_def :
    quadricConeToPoly K = Ideal.Quotient.liftₐ (Ideal.span {quadricConePoly K})
      (aeval (fun i : Fin 3 ↦ match i with | 0 => 0 | 1 => Polynomial.X | 2 => 0))
      (fun f hf ↦ by obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf; simp [quadricConePoly]) :=
  rfl

/-- Evaluation of `quadricConeToPoly K` on a quotient residue class. -/
@[simp, grind =] lemma quadricConeToPoly_mk (f : MvPolynomial (Fin 3) K) :
    quadricConeToPoly K (Ideal.Quotient.mk (Ideal.span {quadricConePoly K}) f) =
      aeval (fun i : Fin 3 ↦ match i with | 0 => 0 | 1 => Polynomial.X | 2 => 0) f := rfl

/-- `quadricConeToPoly K` annihilates `quadricConeX0 K`. -/
@[simp, grind =] lemma quadricConeToPoly_X0 : quadricConeToPoly K (quadricConeX0 K) = 0 := by
  simp [quadricConeX0]

/-- `quadricConeToPoly K` maps `quadricConeX1 K` to `Polynomial.X`. -/
@[simp, grind =] lemma quadricConeToPoly_X1 :
    quadricConeToPoly K (quadricConeX1 K) = Polynomial.X := by simp [quadricConeX1]

/-- `quadricConeToPoly K` annihilates `quadricConeX2 K`. -/
@[simp, grind =] lemma quadricConeToPoly_X2 : quadricConeToPoly K (quadricConeX2 K) = 0 := by
  simp [quadricConeX2]

/-- `quadricConeToPoly K` is surjective. -/
theorem quadricConeToPoly_surjective : Function.Surjective (quadricConeToPoly K) := fun p ↦
  ⟨Polynomial.aeval (quadricConeX1 K) p, AlgHom.congr_fun (Polynomial.algHom_ext (by simp) :
    (quadricConeToPoly K).comp (Polynomial.aeval (quadricConeX1 K)) = AlgHom.id K K[X]) p⟩

/-- The kernel of `quadricConeToPoly K` is `rulingPrimeIdeal K = (x₀, x₂)`. -/
theorem ker_quadricConeToPoly_eq_rulingPrimeIdeal :
    RingHom.ker (quadricConeToPoly K).toRingHom = rulingPrimeIdeal K := by
  refine le_antisymm (fun r hr ↦ ?_) ?_
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    let π := Ideal.Quotient.mk (Ideal.span {quadricConePoly K})
    let proj1 : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
      aeval (fun i : Fin 3 ↦ match i with | 0 => 0 | 1 => X 1 | 2 => 0)
    have hdiff : ∀ g : MvPolynomial (Fin 3) K, π g - π (proj1 g) ∈ rulingPrimeIdeal K := fun g ↦ by
      induction g using MvPolynomial.induction_on with
      | C c => simp [proj1]
      | add p q hp hq =>
        exact (show π (p + q) - π (proj1 (p + q)) = (π p - π (proj1 p)) + (π q - π (proj1 q)) by
          simp only [map_add]; ring) ▸ (rulingPrimeIdeal K).add_mem hp hq
      | mul_X p i hp =>
        fin_cases i
        · change π (p * X 0) - π (proj1 (p * X 0)) ∈ _
          rw [show proj1 (p * X 0) = 0 by simp [proj1], map_zero, sub_zero, map_mul]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
        · change π (p * X 1) - π (proj1 (p * X 1)) ∈ _
          rw [show proj1 (p * X 1) = proj1 p * X 1 by simp [proj1], map_mul, map_mul, ← sub_mul]
          exact Ideal.mul_mem_right _ _ hp
        · change π (p * X 2) - π (proj1 (p * X 2)) ∈ _
          rw [show proj1 (p * X 2) = 0 by simp [proj1], map_zero, sub_zero, map_mul]
          exact Ideal.mul_mem_left _ _
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have halg : (Ideal.Quotient.mkₐ K (Ideal.span {quadricConePoly K})).comp proj1 =
        (Polynomial.aeval (quadricConeX1 K)).comp
          (aeval (fun i : Fin 3 ↦ match i with | 0 => 0 | 1 => Polynomial.X | 2 => 0)) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [proj1, quadricConeX1]
    have hr' : quadricConeToPoly K (π f) = 0 := hr
    have hproj_eq : π (proj1 f) = Polynomial.aeval (quadricConeX1 K) (quadricConeToPoly K (π f)) :=
      AlgHom.congr_fun halg f
    have h0 : π (proj1 f) = 0 := by rw [hproj_eq, hr', map_zero]
    simpa [h0] using hdiff f
  · rw [rulingPrimeIdeal, Ideal.span_le]; rintro _ (rfl | rfl) <;> simp [RingHom.mem_ker]

/-- `rulingPrimeIdeal K = (x₀, x₂)` is a prime ideal of `QuadricConeRing K`. -/
instance instIsPrimeRulingPrimeIdeal : (rulingPrimeIdeal K).IsPrime := by
  rw [← ker_quadricConeToPoly_eq_rulingPrimeIdeal]; exact RingHom.ker_isPrime _

private noncomputable def bivarTarget (i : Fin 3) : MvPolynomial (Fin 2) K :=
  match i with | 0 => X 0 ^ 2 | 1 => X 1 ^ 2 | 2 => X 0 * X 1

/-- `K`-algebra embedding `R_cone(K) ↪ K[U, V]` sending `(x₀, x₁, x₂) ↦ (U², V², U V)`. -/
noncomputable def quadricConeToBivar : QuadricConeRing K →ₐ[K] MvPolynomial (Fin 2) K :=
  Ideal.Quotient.liftₐ (Ideal.span {quadricConePoly K}) (aeval (bivarTarget K)) fun f hf ↦ by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
    have hp : aeval (bivarTarget K) (quadricConePoly K) = 0 := by
      simp only [quadricConePoly, map_sub, map_mul, map_pow, aeval_X, bivarTarget, mul_pow]
      exact sub_self _
    rw [map_mul, hp, zero_mul]

/-- Definitional unfolding of `quadricConeToBivar`. -/
theorem quadricConeToBivar_def :
    quadricConeToBivar K = Ideal.Quotient.liftₐ (Ideal.span {quadricConePoly K})
      (aeval (fun i : Fin 3 ↦ match i with | 0 => X 0 ^ 2 | 1 => X 1 ^ 2 | 2 => X 0 * X 1))
      (fun f hf ↦ by
        obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
        simp [quadricConePoly, mul_pow]) := by rfl

/-- Evaluation of `quadricConeToBivar K` on a quotient residue class. -/
@[simp, grind =] lemma quadricConeToBivar_mk (f : MvPolynomial (Fin 3) K) :
    quadricConeToBivar K (Ideal.Quotient.mk (Ideal.span {quadricConePoly K}) f) =
      aeval (fun i : Fin 3 ↦ match i with | 0 => X 0 ^ 2 | 1 => X 1 ^ 2 | 2 => X 0 * X 1) f := by
  change aeval (bivarTarget K) f = _; rfl

/-- `quadricConeToBivar K` maps `quadricConeX0 K` to `X 0 ^ 2`. -/
@[simp, grind =] lemma quadricConeToBivar_X0 : quadricConeToBivar K (quadricConeX0 K) = X 0 ^ 2 :=
  by simp [quadricConeX0]

/-- `quadricConeToBivar K` maps `quadricConeX1 K` to `X 1 ^ 2`. -/
@[simp, grind =] lemma quadricConeToBivar_X1 : quadricConeToBivar K (quadricConeX1 K) = X 1 ^ 2 :=
  by simp [quadricConeX1]

/-- `quadricConeToBivar K` maps `quadricConeX2 K` to `X 0 * X 1`. -/
@[simp, grind =] lemma quadricConeToBivar_X2 :
    quadricConeToBivar K (quadricConeX2 K) = X 0 * X 1 := by simp [quadricConeX2]

private lemma monomial_fin2_eq (d : Fin 2 →₀ ℕ) (c : K) :
    monomial d c = C c * X 0 ^ d 0 * X 1 ^ d 1 := by
  have hs : d.support ⊆ ({0, 1} : Finset (Fin 2)) := fun i _ ↦ by fin_cases i <;> simp
  rw [monomial_eq, Finsupp.prod, Finset.prod_subset hs (fun i _ hi ↦ by
    simp [Finsupp.notMem_support_iff.mp hi]), Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
    mul_assoc]

private lemma exists_mod_quadricConePoly (f : MvPolynomial (Fin 3) K) :
    ∃ a b : MvPolynomial (Fin 2) K,
      Ideal.Quotient.mk (Ideal.span {quadricConePoly K}) f =
        Ideal.Quotient.mk (Ideal.span {quadricConePoly K})
          (aeval (fun i : Fin 2 ↦ X i.castSucc) a + X 2 * aeval (fun i : Fin 2 ↦ X i.castSucc) b) :=
  by
  let π := Ideal.Quotient.mk (Ideal.span {quadricConePoly K})
  let j : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 3) K := aeval fun i ↦ X i.castSucc
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨(C c : MvPolynomial (Fin 2) K), 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨ap, bp, hp'⟩ := hp; obtain ⟨aq, bq, hq'⟩ := hq
    refine ⟨ap + aq, bp + bq, ?_⟩
    change π (p + q) = π (j (ap + aq) + X 2 * j (bp + bq))
    rw [map_add, hp', hq', ← map_add]; exact congrArg π (by simp only [map_add]; ring)
  | mul_X p i hp =>
    obtain ⟨a, b, hp'⟩ := hp
    have hmul : π (p * X i) = π ((j a + X 2 * j b) * X i) := by rw [map_mul, hp', ← map_mul]
    have hj0 : j (X 0) = X 0 := by simp [j]
    have hj1 : j (X 1) = X 1 := by simp [j]
    fin_cases i
    · refine ⟨a * X 0, b * X 0, hmul.trans (congrArg π ?_)⟩
      change (j a + X 2 * j b) * X 0 = j (a * X 0) + X 2 * j (b * X 0)
      rw [map_mul, map_mul, hj0]; ring
    · refine ⟨a * X 1, b * X 1, hmul.trans (congrArg π ?_)⟩
      change (j a + X 2 * j b) * X 1 = j (a * X 1) + X 2 * j (b * X 1)
      rw [map_mul, map_mul, hj1]; ring
    · refine ⟨b * X 0 * X 1, a, hmul.trans ?_⟩
      have hrel : π (X 2 ^ 2) = π (X 0 * X 1) :=
        (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).symm
      calc π ((j a + X 2 * j b) * X 2)
        _ = π (X 2 * j a) + π (X 2 ^ 2) * π (j b) := by
            rw [← map_mul, ← map_add]; exact congrArg π (by ring)
        _ = π (j (b * X 0 * X 1) + X 2 * j a) := by
            rw [hrel, ← map_mul, ← map_add]
            exact congrArg π (by simp only [map_mul, hj0, hj1]; ring)

/-- `quadricConeToBivar K` is injective over every field `K`. -/
theorem quadricConeToBivar_injective : Function.Injective (quadricConeToBivar K) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, b, hfab⟩ := exists_mod_quadricConePoly K f
  rw [hfab] at hx; rw [hfab]
  let liftEven : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval fun i : Fin 2 ↦ X i ^ 2
  let j : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 3) K := aeval fun i ↦ X i.castSucc
  have hcomp_even : (aeval (bivarTarget K)).comp j = liftEven := by
    apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [j, liftEven, bivarTarget]
  have himg : liftEven a + X 0 * X 1 * liftEven b = 0 := by
    have hx' : aeval (bivarTarget K) (j a + X 2 * j b) = 0 := hx
    have ha' : aeval (bivarTarget K) (j a) = liftEven a := AlgHom.congr_fun hcomp_even a
    have hb' : aeval (bivarTarget K) (j b) = liftEven b := AlgHom.congr_fun hcomp_even b
    rw [map_add, map_mul, ha', hb'] at hx'; simpa [bivarTarget] using hx'
  have hlift_mon : ∀ (m : Fin 2 →₀ ℕ) (c : K), liftEven (monomial m c) =
      monomial (Finsupp.equivFunOnFinite.symm ![2 * m 0, 2 * m 1]) c := fun m c ↦ by
    rw [monomial_fin2_eq, monomial_fin2_eq, map_mul, map_mul,
      show liftEven (C c) = C c from aeval_C _ c]
    simp [liftEven, ← pow_mul]
  have hparity_even : ∀ (p : MvPolynomial (Fin 2) K) (d : Fin 2 →₀ ℕ),
      (liftEven p).coeff d ≠ 0 → Even (d 0) := fun p ↦ by
    induction p using MvPolynomial.induction_on' with
    | monomial m c =>
      intro d hd; rw [hlift_mon, coeff_monomial] at hd; split_ifs at hd with hdm
      · subst hdm; exact ⟨m 0, by simp [two_mul]⟩
      · exact (hd rfl).elim
    | add p q hp hq =>
      intro d hd; rw [map_add, AddMonoidAlgebra.coeff_add, add_apply] at hd
      by_cases hdp : (liftEven p).coeff d = 0
      · rw [hdp, zero_add] at hd; exact hq d hd
      · exact hp d hdp
  have hcd_all : ∀ (p : MvPolynomial (Fin 2) K) (m : Fin 2 →₀ ℕ),
      (liftEven p).coeff (Finsupp.equivFunOnFinite.symm ![2 * m 0, 2 * m 1]) = p.coeff m :=
    fun p m ↦ by
      let d : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2 * m 0, 2 * m 1]
      change (liftEven p).coeff d = p.coeff m
      induction p using MvPolynomial.induction_on' with
      | monomial n c =>
        rw [hlift_mon, coeff_monomial, coeff_monomial]
        have heq_iff : d = Finsupp.equivFunOnFinite.symm ![2 * n 0, 2 * n 1] ↔ m = n := by
          simp only [d, EmbeddingLike.apply_eq_iff_eq]
          refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
          ext i; fin_cases i
          · simpa using congrFun h 0
          · simpa using congrFun h 1
        exact if_congr heq_iff rfl rfl
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, AddMonoidAlgebra.coeff_add, add_apply,
          AddMonoidAlgebra.coeff_add, add_apply, hp₁, hp₂]
  have hlift_inj : Function.Injective liftEven :=
    (injective_iff_map_eq_zero liftEven).mpr fun p hp ↦ by
      ext m; rw [AddMonoidAlgebra.coeff_zero, zero_apply, ← hcd_all p m,
        hp, AddMonoidAlgebra.coeff_zero, zero_apply]
  have ha0 : liftEven a = 0 := by
    ext d; rw [AddMonoidAlgebra.coeff_zero, zero_apply]; by_contra hne
    obtain ⟨k, hk⟩ := hparity_even a d hne
    have hsum0 := congrArg (fun g : MvPolynomial (Fin 2) K ↦ g.coeff d) himg
    rw [AddMonoidAlgebra.coeff_add, add_apply,
      AddMonoidAlgebra.coeff_zero, zero_apply] at hsum0
    have hodd : (X 0 * X 1 * liftEven b).coeff d = 0 := by
      rw [show X 0 * X 1 * liftEven b = liftEven b * X 1 * X 0 by ring, coeff_mul_X', coeff_mul_X']
      split_ifs with h0
      · by_contra hb_ne
        obtain ⟨l, hl⟩ := hparity_even b _ hb_ne
        have hd0 : ((d - Finsupp.single 0 1 - Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0) = d 0 - 1 := by
          simp
        have hpos : 1 ≤ d 0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h0)
        rw [hd0] at hl; omega
      · rfl
      · rfl
    rw [hodd, add_zero] at hsum0; exact hne hsum0
  have ha_eq : a = 0 := hlift_inj (ha0.trans (map_zero _).symm)
  rw [ha0, zero_add] at himg
  have hb_eq : b = 0 := hlift_inj (((mul_eq_zero.mp himg).resolve_left
    (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))).trans (map_zero _).symm)
  rw [ha_eq, hb_eq]; simp

/-- `QuadricConeRing K` is an integral domain. -/
instance instIsDomainQuadricConeRing : IsDomain (QuadricConeRing K) := by
  have : Nontrivial (QuadricConeRing K) := (quadricConeToBivar K).toRingHom.domain_nontrivial
  exact (quadricConeToBivar_injective K).isDomain (quadricConeToBivar K).toRingHom

/-- `QuadricConeRing K` is a Noetherian ring. -/
instance instIsNoetherianRingQuadricConeRing : IsNoetherianRing (QuadricConeRing K) := inferInstance

/-- `quadricConeScheme K` is an integral scheme. -/
instance instIsIntegralQuadricConeScheme : IsIntegral (quadricConeScheme K) := inferInstance

/-- `quadricConeScheme K` is a Noetherian scheme. -/
instance instIsNoetherianQuadricConeScheme : AlgebraicGeometry.IsNoetherian (quadricConeScheme K) :=
  inferInstance

/-- `quadricConeX0 K` is nonzero in `QuadricConeRing K`. -/
theorem quadricConeX0_ne_zero : quadricConeX0 K ≠ 0 := fun h0 ↦
  pow_ne_zero 2 (X_ne_zero (0 : Fin 2) : (X 0 : MvPolynomial (Fin 2) K) ≠ 0)
    (by simpa using congrArg (quadricConeToBivar K) h0)

/-- `quadricConeX1 K` does not belong to `rulingPrimeIdeal K`. -/
theorem quadricConeX1_notMem_rulingPrimeIdeal : quadricConeX1 K ∉ rulingPrimeIdeal K := by
  rw [← ker_quadricConeToPoly_eq_rulingPrimeIdeal, RingHom.mem_ker]
  change quadricConeToPoly K (quadricConeX1 K) ≠ 0
  rw [quadricConeToPoly_X1]; exact Polynomial.X_ne_zero

/-- `QuadricConeRing K` has Krull dimension `2`. -/
theorem ringKrullDim_quadricConeRing : ringKrullDim (QuadricConeRing K) = 2 := by
  let _ : Algebra (QuadricConeRing K) (MvPolynomial (Fin 2) K) :=
    (quadricConeToBivar K).toRingHom.toAlgebra
  have halg : ∀ r : QuadricConeRing K,
      algebraMap (QuadricConeRing K) (MvPolynomial (Fin 2) K) r = quadricConeToBivar K r :=
    fun _ ↦ rfl
  have : FaithfulSMul (QuadricConeRing K) (MvPolynomial (Fin 2) K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (quadricConeToBivar_injective K)
  have : Algebra.IsIntegral (QuadricConeRing K) (MvPolynomial (Fin 2) K) := ⟨fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C c =>
      exact (show C c = algebraMap (QuadricConeRing K) (MvPolynomial (Fin 2) K)
        (algebraMap K (QuadricConeRing K) c) by rw [halg, AlgHom.commutes]; rfl) ▸
        isIntegral_algebraMap
    | add p q hp hq => exact hp.add hq
    | mul_X p i hp =>
      refine hp.mul ?_; fin_cases i
      · exact ⟨Polynomial.X ^ 2 - Polynomial.C (quadricConeX0 K),
          Polynomial.monic_X_pow_sub_C _ two_ne_zero,
          by simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, halg]⟩
      · exact ⟨Polynomial.X ^ 2 - Polynomial.C (quadricConeX1 K),
          Polynomial.monic_X_pow_sub_C _ two_ne_zero,
          by simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, halg]⟩⟩
  rw [← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
      (R := QuadricConeRing K) (S := MvPolynomial (Fin 2) K),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]; simp

private noncomputable def laurentTarget (i : Fin 3) : Polynomial (LaurentPolynomial K) :=
  match i with
  | 0 => Polynomial.C (LaurentPolynomial.T 1)
  | 1 => Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.X ^ 2
  | 2 => Polynomial.X

private noncomputable def quadricConeToLaurentPoly :
    QuadricConeRing K →ₐ[K] Polynomial (LaurentPolynomial K) :=
  Ideal.Quotient.liftₐ (Ideal.span {quadricConePoly K}) (aeval (laurentTarget K)) fun f hf ↦ by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
    have hp : aeval (laurentTarget K) (quadricConePoly K) = 0 := by
      simp only [quadricConePoly, map_sub, map_mul, map_pow, aeval_X, laurentTarget]
      rw [← mul_assoc, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel,
        LaurentPolynomial.T_zero, map_one, one_mul, sub_self]
    rw [map_mul, hp, zero_mul]

private noncomputable def zpowUnitHom {A : Type u} [CommRing A] (u : Aˣ) :
    Multiplicative ℤ →* A where
  toFun m := ((u ^ Multiplicative.toAdd m : Aˣ) : A)
  map_one' := by simp
  map_mul' m n := by
    change ((u ^ (Multiplicative.toAdd m + Multiplicative.toAdd n) : Aˣ) : A) = _
    rw [zpow_add, Units.val_mul]

private lemma quadricConeToLaurentPoly_injective :
    Function.Injective (quadricConeToLaurentPoly K) := by
  let B := Localization.Away (X 0 : MvPolynomial (Fin 2) K)
  let u0 : Bˣ := (IsLocalization.Away.algebraMap_isUnit (X 0 : MvPolynomial (Fin 2) K)).unit
  let φL : LaurentPolynomial K →ₐ[K] B :=
    AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId K B) (zpowUnitHom (u0 ^ 2))
      fun _ _ ↦ Commute.all _ _
  let ψ : Polynomial (LaurentPolynomial K) →ₐ[K] B :=
    { toRingHom := Polynomial.eval₂RingHom φL.toRingHom
        (algebraMap (MvPolynomial (Fin 2) K) B (X 0 * X 1))
      commutes' := fun c ↦ by
        change Polynomial.eval₂ φL.toRingHom _ (Polynomial.C (LaurentPolynomial.C c)) = _
        rw [Polynomial.eval₂_C, ← LaurentPolynomial.single_eq_C]
        exact (AddMonoidAlgebra.liftNC_single _ _ 0 c).trans (mul_one _) }
  have hcomp : ψ.comp (quadricConeToLaurentPoly K) =
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) B).comp (quadricConeToBivar K) := by
    have halg : (ψ.comp (quadricConeToLaurentPoly K)).comp
        (Ideal.Quotient.mkₐ K (Ideal.span {quadricConePoly K})) =
      ((IsScalarTower.toAlgHom K (MvPolynomial (Fin 2) K) B).comp (quadricConeToBivar K)).comp
        (Ideal.Quotient.mkₐ K (Ideal.span {quadricConePoly K})) := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i
      · change ψ (aeval (laurentTarget K) (X 0)) =
          algebraMap _ B (quadricConeToBivar K (quadricConeX0 K))
        rw [quadricConeToBivar_X0]; simp only [aeval_X, laurentTarget]
        change Polynomial.eval₂ φL.toRingHom _ (Polynomial.C (AddMonoidAlgebra.single 1 1)) = _
        rw [Polynomial.eval₂_C]
        change AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single 1 1) = _
        rw [AddMonoidAlgebra.liftNC_single]; simp [zpowUnitHom, u0, map_pow]
      · change ψ (aeval (laurentTarget K) (X 1)) =
          algebraMap _ B (quadricConeToBivar K (quadricConeX1 K))
        rw [quadricConeToBivar_X1]; simp only [aeval_X, laurentTarget, map_mul, map_pow]
        have hX : ψ Polynomial.X = algebraMap (MvPolynomial (Fin 2) K) B (X 0 * X 1) :=
          Polynomial.eval₂_X _ _
        have hTm1 : ψ (Polynomial.C (LaurentPolynomial.T (-1))) = (((u0 ^ 2)⁻¹ : Bˣ) : B) := by
          change Polynomial.eval₂ φL.toRingHom _ (Polynomial.C (AddMonoidAlgebra.single (-1) 1)) = _
          rw [Polynomial.eval₂_C]
          change AddMonoidAlgebra.liftNC _ _ (AddMonoidAlgebra.single (-1) 1) = _
          rw [AddMonoidAlgebra.liftNC_single]; simp [zpowUnitHom]
        rw [hX, hTm1]; apply (u0 ^ 2).isUnit.mul_left_cancel
        have hu0_sq : ((u0 ^ 2 : Bˣ) : B) = algebraMap (MvPolynomial (Fin 2) K) B (X 0 ^ 2) := by
          simp [u0, map_pow]
        rw [← mul_assoc, Units.mul_inv, one_mul, hu0_sq, ← map_pow, ← map_pow, ← map_mul]
        congr 1; ring
      · change ψ (aeval (laurentTarget K) (X 2)) =
          algebraMap _ B (quadricConeToBivar K (quadricConeX2 K))
        rw [quadricConeToBivar_X2]; simp only [aeval_X, laurentTarget]; exact Polynomial.eval₂_X _ _
    ext r; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r; exact AlgHom.congr_fun halg f
  exact Function.Injective.of_comp (f := ψ) <| by
    change Function.Injective (ψ.comp (quadricConeToLaurentPoly K))
    rw [hcomp]
    exact (IsLocalization.injective B
      (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero 0))).comp
      (quadricConeToBivar_injective K)

private lemma isLocalization_away_quadricConeToLaurentPoly :
    let _ : Algebra (QuadricConeRing K) (Polynomial (LaurentPolynomial K)) :=
      (quadricConeToLaurentPoly K).toRingHom.toAlgebra
    IsLocalization.Away (quadricConeX0 K) (Polynomial (LaurentPolynomial K)) := by
  let _ : Algebra (QuadricConeRing K) (Polynomial (LaurentPolynomial K)) :=
    (quadricConeToLaurentPoly K).toRingHom.toAlgebra
  have halg : ∀ r : QuadricConeRing K,
      algebraMap (QuadricConeRing K) (Polynomial (LaurentPolynomial K)) r =
        quadricConeToLaurentPoly K r := fun _ ↦ rfl
  have hX0 : quadricConeToLaurentPoly K (quadricConeX0 K) = Polynomial.C (LaurentPolynomial.T 1) :=
    by change aeval (laurentTarget K) (X 0) = _; simp [laurentTarget]
  have hX2 : quadricConeToLaurentPoly K (quadricConeX2 K) = Polynomial.X :=
    by change aeval (laurentTarget K) (X 2) = _; simp [laurentTarget]
  refine IsLocalization.Away.mk _ ?_ (fun p ↦ ?_) fun a b hab ↦ ?_
  · rw [halg, hX0]; exact (LaurentPolynomial.isUnit_T 1).map Polynomial.C
  · induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨n, a, ha⟩ := hp; obtain ⟨m, b, hb⟩ := hq
      refine ⟨n + m, a * quadricConeX0 K ^ m + b * quadricConeX0 K ^ n, ?_⟩
      simp only [halg, map_add, map_mul, map_pow] at ha hb ⊢; rw [pow_add]
      linear_combination ha * quadricConeToLaurentPoly K (quadricConeX0 K) ^ m +
        hb * quadricConeToLaurentPoly K (quadricConeX0 K) ^ n
    | monomial k f =>
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨0, 0, by simp [halg]⟩
      | add f₁ f₂ hf₁ hf₂ =>
        obtain ⟨n, a, ha⟩ := hf₁; obtain ⟨m, b, hb⟩ := hf₂
        refine ⟨n + m, a * quadricConeX0 K ^ m + b * quadricConeX0 K ^ n, ?_⟩
        rw [map_add]; simp only [halg, map_add, map_mul, map_pow] at ha hb ⊢; rw [pow_add]
        linear_combination ha * quadricConeToLaurentPoly K (quadricConeX0 K) ^ m +
          hb * quadricConeToLaurentPoly K (quadricConeX0 K) ^ n
      | single d c =>
        let n : ℕ := (-d).toNat; let m : ℕ := (d + n).toNat
        have hdn : d + (n : ℤ) = (m : ℤ) := by omega
        refine ⟨n, algebraMap K _ c * quadricConeX0 K ^ m * quadricConeX2 K ^ k, ?_⟩
        rw [← Polynomial.C_mul_X_pow_eq_monomial,
          show AddMonoidAlgebra.single d c = LaurentPolynomial.C c * LaurentPolynomial.T d from
            LaurentPolynomial.single_eq_C_mul_T c d]
        simp only [halg, map_mul, map_pow, hX0, hX2, AlgHom.commutes,
          ← Polynomial.C_pow, LaurentPolynomial.T_pow, mul_one]
        have hT : (Polynomial.C (LaurentPolynomial.T d : LaurentPolynomial K)) *
            Polynomial.C (LaurentPolynomial.T (n : ℤ)) =
              Polynomial.C (LaurentPolynomial.T (m : ℤ)) := by
          rw [← map_mul, ← LaurentPolynomial.T_add, hdn]
        change Polynomial.C (LaurentPolynomial.C c) * Polynomial.C (LaurentPolynomial.T d) *
            Polynomial.X ^ k * Polynomial.C (LaurentPolynomial.T (n : ℤ)) =
          Polynomial.C (LaurentPolynomial.C c) * Polynomial.C (LaurentPolynomial.T (m : ℤ)) *
            Polynomial.X ^ k
        linear_combination Polynomial.C (LaurentPolynomial.C c) * Polynomial.X ^ k * hT
  · rw [halg, halg] at hab; exact ⟨0, by simp [quadricConeToLaurentPoly_injective K hab]⟩

/-- Explicit `K`-algebra isomorphism `Localization.Away (quadricConeX0 K) ≃ₐ[K] (K[T; T⁻¹])[X]`. -/
noncomputable def quadricConeAwayAlgEquivLaurentPoly :
    Localization.Away (quadricConeX0 K) ≃ₐ[K] Polynomial (LaurentPolynomial K) := by
  let _ : Algebra (QuadricConeRing K) (Polynomial (LaurentPolynomial K)) :=
    (quadricConeToLaurentPoly K).toRingHom.toAlgebra
  have : IsLocalization.Away (quadricConeX0 K) (Polynomial (LaurentPolynomial K)) :=
    isLocalization_away_quadricConeToLaurentPoly K
  have : IsScalarTower K (QuadricConeRing K) (Polynomial (LaurentPolynomial K)) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((quadricConeToLaurentPoly K).commutes c).symm
  exact (IsLocalization.algEquiv (Submonoid.powers (quadricConeX0 K))
    (Localization.Away (quadricConeX0 K)) (Polynomial (LaurentPolynomial K))).restrictScalars K

private lemma quadricConeAwayAlgEquivLaurentPoly_algebraMap (r : QuadricConeRing K) :
    quadricConeAwayAlgEquivLaurentPoly K
      (algebraMap (QuadricConeRing K) (Localization.Away (quadricConeX0 K)) r) =
      quadricConeToLaurentPoly K r := by
  let _ : Algebra (QuadricConeRing K) (Polynomial (LaurentPolynomial K)) :=
    (quadricConeToLaurentPoly K).toRingHom.toAlgebra
  have : IsLocalization.Away (quadricConeX0 K) (Polynomial (LaurentPolynomial K)) :=
    isLocalization_away_quadricConeToLaurentPoly K
  have : IsScalarTower K (QuadricConeRing K) (Polynomial (LaurentPolynomial K)) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((quadricConeToLaurentPoly K).commutes c).symm
  change (IsLocalization.algEquiv (Submonoid.powers (quadricConeX0 K))
      (Localization.Away (quadricConeX0 K)) (Polynomial (LaurentPolynomial K))).restrictScalars K
      (algebraMap (QuadricConeRing K) (Localization.Away (quadricConeX0 K)) r) = _
  rw [AlgEquiv.restrictScalars_apply, AlgEquiv.commutes]
  rfl

/-- `quadricConeAwayAlgEquivLaurentPoly K` maps the image of `x₀` to `C (T 1)`. -/
@[simp, grind =] lemma quadricConeAwayAlgEquivLaurentPoly_algebraMap_X0 :
    quadricConeAwayAlgEquivLaurentPoly K
      (algebraMap (QuadricConeRing K) (Localization.Away (quadricConeX0 K)) (quadricConeX0 K)) =
      Polynomial.C (LaurentPolynomial.T 1) := by
  rw [quadricConeAwayAlgEquivLaurentPoly_algebraMap]
  change aeval (laurentTarget K) (X 0) = _
  simp [laurentTarget]

/-- `quadricConeAwayAlgEquivLaurentPoly K` maps the image of `x₂` to `X`. -/
@[simp, grind =] lemma quadricConeAwayAlgEquivLaurentPoly_algebraMap_X2 :
    quadricConeAwayAlgEquivLaurentPoly K
      (algebraMap (QuadricConeRing K) (Localization.Away (quadricConeX0 K)) (quadricConeX2 K)) =
      Polynomial.X := by
  rw [quadricConeAwayAlgEquivLaurentPoly_algebraMap]
  change aeval (laurentTarget K) (X 2) = _
  simp [laurentTarget]

/-- `Localization.Away (quadricConeX0 K)` is a unique factorization domain. -/
instance instUniqueFactorizationMonoidAwayQuadricConeX0 :
    UniqueFactorizationMonoid (Localization.Away (quadricConeX0 K)) :=
  have hL : UniqueFactorizationMonoid (LaurentPolynomial K) :=
    PaperLib.LaurentPolynomial.uniqueFactorizationMonoid_iff.mpr inferInstance
  (quadricConeAwayAlgEquivLaurentPoly K).symm.toMulEquiv.uniqueFactorizationMonoid
    (@Polynomial.uniqueFactorizationMonoid _ _ hL)

/-- Augmentation `K`-algebra homomorphism `R_cone(K) → K` at the vertex `(0, 0, 0)`. -/
@[expose] noncomputable def quadricConeAug : QuadricConeRing K →ₐ[K] K :=
  Ideal.Quotient.liftₐ (Ideal.span {quadricConePoly K}) (aeval 0) fun f hf ↦ by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul, show aeval (0 : Fin 3 → K) (quadricConePoly K) = 0 by simp [quadricConePoly],
      zero_mul]

/-- Definitional unfolding of `quadricConeAug`. -/
theorem quadricConeAug_def :
    quadricConeAug K = Ideal.Quotient.liftₐ (Ideal.span {quadricConePoly K}) (aeval 0)
      (fun f hf ↦ by
        obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
        simp [quadricConePoly]) := rfl

/-- Evaluation of `quadricConeAug K` on a quotient residue class. -/
@[simp, grind =] lemma quadricConeAug_mk (f : MvPolynomial (Fin 3) K) :
    quadricConeAug K (Ideal.Quotient.mk (Ideal.span {quadricConePoly K}) f) = aeval 0 f := rfl

/-- `quadricConeAug K` annihilates `quadricConeX0 K`. -/
@[simp, grind =] lemma quadricConeAug_X0 : quadricConeAug K (quadricConeX0 K) = 0 := by
  simp [quadricConeX0]

/-- `quadricConeAug K` annihilates `quadricConeX1 K`. -/
@[simp, grind =] lemma quadricConeAug_X1 : quadricConeAug K (quadricConeX1 K) = 0 := by
  simp [quadricConeX1]

/-- `quadricConeAug K` annihilates `quadricConeX2 K`. -/
@[simp, grind =] lemma quadricConeAug_X2 : quadricConeAug K (quadricConeX2 K) = 0 := by
  simp [quadricConeX2]

/-- The vertex maximal ideal `m₀ = (x₀, x₁, x₂)` of `QuadricConeRing K`. -/
@[expose] noncomputable def vertexPrimeIdeal : Ideal (QuadricConeRing K) :=
  RingHom.ker (quadricConeAug K).toRingHom

/-- Definitional unfolding of `vertexPrimeIdeal`. -/
theorem vertexPrimeIdeal_def :
    vertexPrimeIdeal K = RingHom.ker (quadricConeAug K).toRingHom := rfl

/-- Membership in `vertexPrimeIdeal K` is characterized by vanishing under `quadricConeAug K`. -/
@[simp, grind =] lemma mem_vertexPrimeIdeal_iff (r : QuadricConeRing K) :
    r ∈ vertexPrimeIdeal K ↔ quadricConeAug K r = 0 := Iff.rfl

/-- `vertexPrimeIdeal K` is prime. -/
instance instIsPrimeVertexPrimeIdeal : (vertexPrimeIdeal K).IsPrime :=
  RingHom.ker_isPrime (quadricConeAug K).toRingHom

/-- `rulingPrimeIdeal K` has height `1` in `QuadricConeRing K`. -/
theorem height_rulingPrimeIdeal : (rulingPrimeIdeal K).height = 1 := by
  have hne_bot : rulingPrimeIdeal K ≠ ⊥ := fun hbot ↦
    quadricConeX0_ne_zero K (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_insert _ _)))
  have hpos : 1 ≤ (rulingPrimeIdeal K).height :=
    Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hne_bot)
  have hlt : rulingPrimeIdeal K < vertexPrimeIdeal K := lt_of_le_of_ne
    (Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;>
      simp [vertexPrimeIdeal, RingHom.mem_ker, quadricConeX0, quadricConeX2]))
    fun heq ↦ quadricConeX1_notMem_rulingPrimeIdeal K
      (heq ▸ by simp [vertexPrimeIdeal, RingHom.mem_ker, quadricConeX1])
  have hle2 : (rulingPrimeIdeal K).height + 1 ≤ 2 := by
    have h2 : ((vertexPrimeIdeal K).height : WithBot ℕ∞) ≤ ringKrullDim (QuadricConeRing K) :=
      Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top inferInstance)
    rw [ringKrullDim_quadricConeRing K] at h2
    exact (Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans (WithBot.coe_le_coe.mp h2)
  cases hh : (rulingPrimeIdeal K).height with
  | top => rw [hh] at hle2; exact absurd hle2 (by decide)
  | coe n => rw [hh] at hpos hle2; norm_cast at hpos hle2 ⊢; omega

/-- The ruling line as a codimension-one point of `quadricConeScheme K`. -/
@[expose] noncomputable def rulingCodimOnePoint : CodimensionOnePoint (quadricConeScheme K) :=
  (Spec.codimensionOneEquivHeightOne (QuadricConeRing K)).symm
    ⟨⟨rulingPrimeIdeal K, inferInstance⟩, height_rulingPrimeIdeal K⟩

/-- Definitional unfolding of `rulingCodimOnePoint`. -/
theorem rulingCodimOnePoint_def :
    rulingCodimOnePoint K =
      (Spec.codimensionOneEquivHeightOne (QuadricConeRing K)).symm
        ⟨⟨rulingPrimeIdeal K, inferInstance⟩, height_rulingPrimeIdeal K⟩ := rfl

/-- The underlying prime ideal of `rulingCodimOnePoint K` is `rulingPrimeIdeal K`. -/
@[simp, grind =] lemma asIdeal_rulingCodimOnePoint :
    ((rulingCodimOnePoint K).val : PrimeSpectrum (QuadricConeRing K)).asIdeal =
      rulingPrimeIdeal K := rfl

/-- `rulingPrimeIdeal K` is the unique height-one prime ideal containing `quadricConeX0 K`. -/
theorem eq_rulingPrimeIdeal_of_height_eq_one_of_mem {p : Ideal (QuadricConeRing K)}
    [p.IsPrime] (hp : p.height = 1) (hx0 : quadricConeX0 K ∈ p) : p = rulingPrimeIdeal K := by
  have hx2 : quadricConeX2 K ∈ p := ‹p.IsPrime›.mem_of_pow_mem 2 <| by
    rw [← quadricCone_rel K]; exact Ideal.mul_mem_right _ p hx0
  have hle : rulingPrimeIdeal K ≤ p := by
    rw [rulingPrimeIdeal, Ideal.span_le]; rintro _ (rfl | rfl) <;> assumption
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hgt := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [height_rulingPrimeIdeal K, hp] at hgt; norm_num at hgt
  · exact heq.symm

/-- `rulingCodimOnePoint K` is the unique codimension-one point outside `D(quadricConeX0 K)`. -/
theorem notMem_basicOpen_quadricConeX0_iff (z : CodimensionOnePoint (quadricConeScheme K)) :
    (z : quadricConeScheme K) ∉
        (PrimeSpectrum.basicOpen (quadricConeX0 K) : (quadricConeScheme K).Opens) ↔
      z = rulingCodimOnePoint K := by
  change ¬ ((quadricConeX0 K) ∉ (z.val : PrimeSpectrum (QuadricConeRing K)).asIdeal) ↔ _
  rw [not_not]
  refine ⟨fun hx0 ↦ ?_, fun h ↦ h ▸ Ideal.subset_span (Set.mem_insert _ _)⟩
  have : (z.val : PrimeSpectrum (QuadricConeRing K)).asIdeal.IsPrime :=
    (z.val : PrimeSpectrum (QuadricConeRing K)).isPrime
  exact Subtype.ext (PrimeSpectrum.ext (eq_rulingPrimeIdeal_of_height_eq_one_of_mem K
    ((idealHeight_eq_coheight (.of (QuadricConeRing K)) z.val).trans z.property) hx0))

/-- The rational unit in `K(X_cone(K))ˣ` represented by `x₀`. -/
@[expose] noncomputable def quadricConeX0Unit : Additive (quadricConeScheme K).functionFieldˣ :=
  Additive.ofMul (Units.mk0 (Spec.toFunctionField (QuadricConeRing K) (quadricConeX0 K))
    ((map_ne_zero_iff _ Spec.toFunctionField_injective).mpr (quadricConeX0_ne_zero K)))

/-- Definitional unfolding of `quadricConeX0Unit`. -/
theorem quadricConeX0Unit_def :
    quadricConeX0Unit K =
      Additive.ofMul (Units.mk0 (Spec.toFunctionField (QuadricConeRing K) (quadricConeX0 K))
        ((map_ne_zero_iff _ Spec.toFunctionField_injective).mpr (quadricConeX0_ne_zero K))) :=
  rfl

/-- **Principal divisor of `x₀` on the quadric cone:** `div(x₀) = 2 [p_rul]`. -/
theorem principalDivisor_quadricConeX0 :
    (WeilDivisor.OrderSystem.ofScheme (quadricConeScheme K)).principalDivisor
        (quadricConeX0Unit K) =
      (2 : ℤ) • WeilDivisor.ofPoint (rulingCodimOnePoint K) := by
  ext z
  rw [WeilDivisor.OrderSystem.coeff_principalDivisor, WeilDivisor.OrderSystem.ofScheme_ord,
    SchemeWeilDivisor.orderAt_apply, WeilDivisor.coeff_zsmul]
  change (quadricConeScheme K).ord (Spec.toFunctionField (QuadricConeRing K) (quadricConeX0 K))
    z.val = 2 * WeilDivisor.coeff (WeilDivisor.ofPoint (rulingCodimOnePoint K)) z
  by_cases hzy : z = rulingCodimOnePoint K
  · rw [hzy, WeilDivisor.coeff_ofPoint_self, mul_one, ← hzy]
    have hz_ideal : (z.val : PrimeSpectrum (QuadricConeRing K)).asIdeal = rulingPrimeIdeal K := by
      rw [hzy]; rfl
    have : (z.val : PrimeSpectrum (QuadricConeRing K)).asIdeal.IsPrime :=
      (z.val : PrimeSpectrum (QuadricConeRing K)).isPrime
    let S := (quadricConeScheme K).presheaf.stalk z.val
    let _ : Algebra (QuadricConeRing K) S :=
      StructureSheaf.stalkAlgebra (QuadricConeRing K) (z.val : PrimeSpectrum (QuadricConeRing K))
    have : IsLocalization.AtPrime S (z.val : PrimeSpectrum (QuadricConeRing K)).asIdeal :=
      StructureSheaf.IsLocalization.to_stalk (QuadricConeRing K)
        (z.val : PrimeSpectrum (QuadricConeRing K))
    have hx1_ne : quadricConeX1 K ≠ 0 :=
      fun h0 ↦ quadricConeX1_notMem_rulingPrimeIdeal K (h0 ▸ (rulingPrimeIdeal K).zero_mem)
    have hx2_ne : quadricConeX2 K ≠ 0 := fun h0 ↦
      mul_ne_zero (quadricConeX0_ne_zero K) hx1_ne
        ((quadricCone_rel K).trans (by rw [h0, zero_pow two_ne_zero]))
    have hfx0 := (map_ne_zero_iff _ Spec.toFunctionField_injective).mpr (quadricConeX0_ne_zero K)
    have hfx1 := (map_ne_zero_iff _ Spec.toFunctionField_injective).mpr hx1_ne
    have hfx2 := (map_ne_zero_iff _ Spec.toFunctionField_injective).mpr hx2_ne
    have hord_rel :
        (quadricConeScheme K).ord (Spec.toFunctionField _ (quadricConeX0 K)) z.val +
          (quadricConeScheme K).ord (Spec.toFunctionField _ (quadricConeX1 K)) z.val =
          2 * (quadricConeScheme K).ord (Spec.toFunctionField _ (quadricConeX2 K)) z.val := by
      have h1 := (quadricConeScheme K).ord_mul (x := z.val) hfx0 hfx1
      have h2 := (quadricConeScheme K).ord_mul (x := z.val) hfx2 hfx2
      rw [← map_mul, quadricCone_rel K, sq, map_mul, h2] at h1; linarith
    have hord_x1 : (quadricConeScheme K).ord (Spec.toFunctionField _ (quadricConeX1 K)) z.val = 0 :=
      (Spec.ord_toFunctionField_eq_zero_iff z hx1_ne).mpr
        (hz_ideal ▸ quadricConeX1_notMem_rulingPrimeIdeal K)
    have hord_x2 : (quadricConeScheme K).ord (Spec.toFunctionField _ (quadricConeX2 K)) z.val = 1 :=
      by
      rw [Spec.toFunctionField_eq_algebraMap_stalk]
      apply Scheme.ord_algebraMap_stalk_eq_one z.property specializes_rfl
      rw [TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, Ideal.comap_id,
        ← IsLocalization.AtPrime.map_eq_maximalIdeal (z.val : PrimeSpectrum _).asIdeal S]
      change Ideal.map (algebraMap (QuadricConeRing K) S) (z.val : PrimeSpectrum _).asIdeal =
        Ideal.span ({algebraMap (QuadricConeRing K) S (quadricConeX2 K)})
      rw [hz_ideal]; refine le_antisymm ?_ ?_
      · rw [rulingPrimeIdeal, Ideal.map_span, Ideal.span_le]; rintro _ ⟨w, rfl | rfl, rfl⟩
        · have hx1_c : quadricConeX1 K ∈ (z.val : PrimeSpectrum _).asIdeal.primeCompl := by
            change quadricConeX1 K ∉ (z.val : PrimeSpectrum _).asIdeal
            rw [hz_ideal]; exact quadricConeX1_notMem_rulingPrimeIdeal K
          obtain ⟨u, hu⟩ := IsLocalization.map_units S ⟨quadricConeX1 K, hx1_c⟩
          refine Ideal.mem_span_singleton.mpr
            ⟨algebraMap (QuadricConeRing K) S (quadricConeX2 K) * ↑u⁻¹,
              u.isUnit.mul_right_cancel ?_⟩
          rw [hu, ← map_mul, quadricCone_rel K, sq, map_mul, ← hu, mul_assoc, mul_assoc,
            Units.inv_mul, mul_one]
        · exact Ideal.mem_span_singleton_self _
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.mem_map_of_mem _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    linarith
  · rw [WeilDivisor.coeff_ofPoint_of_ne hzy, mul_zero,
      Spec.ord_toFunctionField_eq_zero_iff z (quadricConeX0_ne_zero K)]
    intro hx0
    have : (z.val : PrimeSpectrum (QuadricConeRing K)).asIdeal.IsPrime :=
      (z.val : PrimeSpectrum (QuadricConeRing K)).isPrime
    exact hzy (Subtype.ext (PrimeSpectrum.ext (eq_rulingPrimeIdeal_of_height_eq_one_of_mem K
      ((idealHeight_eq_coheight (.of (QuadricConeRing K)) z.val).trans z.property) hx0)))

private def jetTarget (i : Fin 3) : TrivSqZeroExt K (K × K) :=
  match i with | 0 => TrivSqZeroExt.inr (1, 0) | 1 => 0 | 2 => TrivSqZeroExt.inr (0, 1)

private noncomputable def quadricConeJet : QuadricConeRing K →ₐ[K] TrivSqZeroExt K (K × K) :=
  Ideal.Quotient.liftₐ (Ideal.span {quadricConePoly K}) (aeval (jetTarget K)) fun f hf ↦ by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf; simp [quadricConePoly, jetTarget, sq]

private lemma fst_quadricConeJet (r : QuadricConeRing K) :
    (quadricConeJet K r).fst = quadricConeAug K r := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
  exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [jetTarget] :
    (TrivSqZeroExt.fstHom K K (K × K)).comp (aeval (jetTarget K)) = aeval 0) f

/-- `(x₀, x₂)` remains non-principal in any localization at `vertexPrimeIdeal K`. -/
theorem not_isPrincipal_atPrime_vertex {S : Type u} [CommRing S] [Algebra (QuadricConeRing K) S]
    [IsLocalization.AtPrime S (vertexPrimeIdeal K)] :
    ¬ ((rulingPrimeIdeal K).map (algebraMap (QuadricConeRing K) S)).IsPrincipal := by
  rintro ⟨g, hg⟩
  have hg' : (rulingPrimeIdeal K).map (algebraMap (QuadricConeRing K) S) = Ideal.span {g} := hg
  have hunit : ∀ y : (vertexPrimeIdeal K).primeCompl, IsUnit ((quadricConeJet K).toRingHom y) :=
    fun y ↦ TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
      ((fst_quadricConeJet K y).symm ▸ Ne.isUnit (mt RingHom.mem_ker.mpr y.property))
  let ψ : S →+* TrivSqZeroExt K (K × K) :=
    IsLocalization.lift (M := (vertexPrimeIdeal K).primeCompl) hunit
  have hg_fst : (ψ g).fst = 0 := by
    refine Submodule.span_induction (p := fun x _ ↦ (ψ x).fst = 0) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by simp [hx, hy]) (fun a x _ hx ↦ by simp [hx])
      (hg' ▸ Ideal.mem_span_singleton_self g)
    rintro _ ⟨r, hr, rfl⟩; rw [IsLocalization.lift_eq hunit r]
    change (quadricConeJet K r).fst = 0; rw [fst_quadricConeJet]
    exact RingHom.mem_ker.mp (Ideal.span_le.mpr
      (by rintro _ (rfl | rfl) <;> simp [RingHom.mem_ker, quadricConeAug,
        quadricConeX0, quadricConeX2]) hr)
  obtain ⟨q0, hq0⟩ := Ideal.mem_span_singleton.mp (hg' ▸ Ideal.mem_map_of_mem _
    (Ideal.subset_span (Set.mem_insert _ _)) : algebraMap _ S (quadricConeX0 K) ∈ Ideal.span {g})
  obtain ⟨q2, hq2⟩ := Ideal.mem_span_singleton.mp (hg' ▸ Ideal.mem_map_of_mem _
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) :
      algebraMap _ S (quadricConeX2 K) ∈ Ideal.span {g})
  have hs0 := congrArg TrivSqZeroExt.snd (congrArg ψ hq0)
  have hs2 := congrArg TrivSqZeroExt.snd (congrArg ψ hq2)
  rw [IsLocalization.lift_eq hunit, map_mul, TrivSqZeroExt.snd_mul, hg_fst, zero_smul, zero_add]
    at hs0 hs2
  change (aeval (jetTarget K) (X 0)).snd = _ at hs0
  change (aeval (jetTarget K) (X 2)).snd = _ at hs2
  simp only [aeval_X, jetTarget, TrivSqZeroExt.snd_inr] at hs0 hs2
  have hc0 : (ψ q0).fst ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : K) ≠ 0) (by simpa [h0] using congrArg Prod.fst hs0)
  have hg2 : (ψ g).snd.2 = 0 := by
    have h := (congrArg Prod.snd hs0).symm
    rw [Prod.smul_snd, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h
    exact (mul_eq_zero.mp h).resolve_right hc0
  exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [Prod.smul_snd, hg2] using congrArg Prod.snd hs2)

/-- The ruling prime ideal `(x₀, x₂)` is not principal in `QuadricConeRing K`. -/
theorem not_isPrincipal_rulingPrimeIdeal : ¬ (rulingPrimeIdeal K).IsPrincipal := by
  rintro ⟨g, hg⟩
  have hspan : rulingPrimeIdeal K = Ideal.span {g} := hg
  exact not_isPrincipal_atPrime_vertex K (S := Localization.AtPrime (vertexPrimeIdeal K))
    (by rw [hspan, Ideal.map_span, Set.image_singleton]; exact ⟨⟨_, rfl⟩⟩)

/-- `QuadricConeRing K` is not a unique factorization domain. -/
theorem not_uniqueFactorizationMonoid_quadricConeRing :
    ¬ UniqueFactorizationMonoid (QuadricConeRing K) := fun hufd ↦
  not_isPrincipal_rulingPrimeIdeal K (@UniqueFactorizationMonoid.isPrincipal_of_height_eq_one _ _ _
    hufd (rulingPrimeIdeal K) inferInstance (height_rulingPrimeIdeal K))

/-- Twice the ruling divisor class `[p_rul]` vanishes in `Cl(X_cone(K))`. -/
theorem two_nsmul_divisorClass_rulingCodimOnePoint :
    2 • (WeilDivisor.OrderSystem.ofScheme (quadricConeScheme K)).divisorClass
      (WeilDivisor.ofPoint (rulingCodimOnePoint K)) = 0 := by
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ, Nat.cast_ofNat, ← principalDivisor_quadricConeX0 K,
    WeilDivisor.OrderSystem.divisorClass_principalDivisor]

private noncomputable def negInvolutionBivar :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom (aeval fun i : Fin 2 ↦ -X i) (aeval fun i : Fin 2 ↦ -X i)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)

private lemma coeff_negInvolutionBivar (f : MvPolynomial (Fin 2) K) (d : Fin 2 →₀ ℕ) :
    (negInvolutionBivar K f).coeff d = (-1 : K) ^ (d 0 + d 1) * f.coeff d := by
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    have hm : negInvolutionBivar K (monomial m c) = monomial m ((-1 : K) ^ (m 0 + m 1) * c) := by
      change aeval (fun i : Fin 2 ↦ -X i) (monomial m c) = _
      rw [monomial_fin2_eq, monomial_fin2_eq, map_mul, map_mul, aeval_C]
      simp only [map_pow, aeval_X]
      rw [show (-X 0 : MvPolynomial (Fin 2) K) = C (-1) * X 0 by simp,
        show (-X 1 : MvPolynomial (Fin 2) K) = C (-1) * X 1 by simp,
        mul_pow, mul_pow, pow_add, C_mul, C_mul, ← C_pow, ← C_pow]
      rw [show algebraMap K (MvPolynomial (Fin 2) K) c = C c from rfl]; ring
    rw [hm, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · rw [mul_zero]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, add_apply,
      AddMonoidAlgebra.coeff_add, add_apply, hp, hq, mul_add]

private lemma nonempty_basicOpen_quadricConeX0 :
    Nonempty (PrimeSpectrum.basicOpen (quadricConeX0 K) : (quadricConeScheme K).Opens) :=
  ⟨⟨⟨⊥, _root_.Ideal.isPrime_bot⟩, by
    change quadricConeX0 K ∉ (⊥ : _root_.Ideal (QuadricConeRing K))
    simp [quadricConeX0_ne_zero K]⟩⟩

private lemma subsingleton_classGroup_basicOpen_quadricConeX0 :
    let U : (quadricConeScheme K).Opens := PrimeSpectrum.basicOpen (quadricConeX0 K)
    have : Nonempty U := nonempty_basicOpen_quadricConeX0 K
    Subsingleton ((WeilDivisor.OrderSystem.ofScheme U.toScheme).ClassGroup) := by
  let U : (quadricConeScheme K).Opens := PrimeSpectrum.basicOpen (quadricConeX0 K)
  have : Nonempty U := nonempty_basicOpen_quadricConeX0 K
  let A := Localization.Away (quadricConeX0 K)
  have : IsDomain A := IsLocalization.isDomain_of_le_nonZeroDivisors A
    (powers_le_nonZeroDivisors_of_noZeroDivisors (quadricConeX0_ne_zero K))
  let eIso : U.toScheme ≅ Spec (.of A) := basicOpenIsoSpecAway (R := .of (QuadricConeRing K))
    (quadricConeX0 K)
  have : ∀ u : U.toScheme, UniqueFactorizationMonoid (U.toScheme.presheaf.stalk u) := fun u ↦ by
    let q : Spec (.of A) := eIso.hom u
    have : (q : PrimeSpectrum A).asIdeal.IsPrime := (q : PrimeSpectrum A).isPrime
    let _ : Algebra A ((Spec (.of A)).presheaf.stalk q) := StructureSheaf.stalkAlgebra A q
    have : IsLocalization.AtPrime ((Spec (.of A)).presheaf.stalk q) (q : PrimeSpectrum A).asIdeal :=
      StructureSheaf.IsLocalization.to_stalk A q
    exact ((asIso (eIso.hom.stalkMap u)).commRingCatIsoToRingEquiv).toMulEquiv
      |>.uniqueFactorizationMonoid
        (UniqueFactorizationMonoid.of_isLocalization (q : PrimeSpectrum A).asIdeal.primeCompl _)
  have : Subsingleton (LineBundleClass (Spec (.of A))) := inferInstance
  have : Subsingleton (LineBundleClass U.toScheme) := ⟨fun L₁ L₂ ↦ by
    have heq : LineBundleClass.pullback eIso.inv L₁ = LineBundleClass.pullback eIso.inv L₂ :=
      Subsingleton.elim _ _
    calc L₁ = LineBundleClass.pullback eIso.hom (LineBundleClass.pullback eIso.inv L₁) := by
            rw [LineBundleClass.pullback_comp, eIso.hom_inv_id, LineBundleClass.pullback_id]
      _ = L₂ := by
            rw [heq, LineBundleClass.pullback_comp, eIso.hom_inv_id, LineBundleClass.pullback_id]⟩
  exact (Scheme.CartierDivisor.weilClassGroupEquivLineBundleClass U.toScheme).toEquiv.subsingleton

private noncomputable def zmodTwoToQuadricConeClassGroup :
    ZMod 2 →+ (WeilDivisor.OrderSystem.ofScheme (quadricConeScheme K)).ClassGroup :=
  let c := (WeilDivisor.OrderSystem.ofScheme (quadricConeScheme K)).divisorClass
    (WeilDivisor.ofPoint (rulingCodimOnePoint K))
  ZMod.lift 2 ⟨zmultiplesHom _ c, by
    change (2 : ℤ) • c = 0
    exact (Nat.cast_smul_eq_nsmul ℤ 2 c).trans (two_nsmul_divisorClass_rulingCodimOnePoint K)⟩

private lemma zmodTwoToQuadricConeClassGroup_coe (k : ℤ) :
    zmodTwoToQuadricConeClassGroup K (k : ZMod 2) =
      k • (WeilDivisor.OrderSystem.ofScheme (quadricConeScheme K)).divisorClass
        (WeilDivisor.ofPoint (rulingCodimOnePoint K)) :=
  ZMod.lift_coe 2 _ k

end Definitions

section CharNeTwo
variable (K : Type u) [Field K] [NeZero (2 : K)]

private lemma mem_range_quadricConeToBivar_iff (f : MvPolynomial (Fin 2) K) :
    f ∈ (quadricConeToBivar K).range ↔ negInvolutionBivar K f = f := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨r, rfl⟩; obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    change negInvolutionBivar K (aeval (bivarTarget K) p) = aeval (bivarTarget K) p
    exact AlgHom.congr_fun (by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [negInvolutionBivar, bivarTarget]
      : (negInvolutionBivar K).toAlgHom.comp (aeval (bivarTarget K)) = aeval (bivarTarget K)) p
  · rw [f.as_sum]; refine Subalgebra.sum_mem _ fun d hd ↦ ?_
    have hc := congrArg (fun g : MvPolynomial (Fin 2) K ↦ g.coeff d) hf
    rw [coeff_negInvolutionBivar] at hc
    have hne : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    obtain ⟨k, hk⟩ : Even (d 0 + d 1) := by
      by_contra hodd
      rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow, neg_one_mul] at hc
      exact hne ((mul_eq_zero.mp (by linear_combination -hc : (2 : K) * f.coeff d = 0)).resolve_left
        (NeZero.ne (2 : K)))
    rw [monomial_fin2_eq]
    have hC : quadricConeToBivar K (algebraMap K _ (f.coeff d)) = C (f.coeff d) :=
      (quadricConeToBivar K).commutes (f.coeff d)
    by_cases h0 : Even (d 0)
    · obtain ⟨a, ha⟩ := h0
      refine ⟨algebraMap K _ (f.coeff d) * quadricConeX0 K ^ a * quadricConeX1 K ^ (k - a), ?_⟩
      change quadricConeToBivar K _ = _
      rw [map_mul, map_mul, map_pow, map_pow, hC, quadricConeToBivar_X0, quadricConeToBivar_X1,
        ← pow_mul, ← pow_mul, show 2 * a = d 0 by omega, show 2 * (k - a) = d 1 by omega]
    · obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp h0
      refine ⟨algebraMap K _ (f.coeff d) * quadricConeX0 K ^ a *
        quadricConeX1 K ^ (k - a - 1) * quadricConeX2 K, ?_⟩
      change quadricConeToBivar K _ = _
      rw [map_mul, map_mul, map_mul, map_pow, map_pow, hC, quadricConeToBivar_X0,
        quadricConeToBivar_X1, quadricConeToBivar_X2, ← pow_mul, ← pow_mul]
      calc (C (f.coeff d) : MvPolynomial (Fin 2) K) * X 0 ^ (2 * a) *
            X 1 ^ (2 * (k - a - 1)) * (X 0 * X 1)
        _ = (C (f.coeff d) : MvPolynomial (Fin 2) K) * (X 0 ^ (2 * a) * X 0) *
              (X 1 ^ (2 * (k - a - 1)) * X 1) := by ring
        _ = C (f.coeff d) * X 0 ^ d 0 * X 1 ^ d 1 := by
              rw [← pow_succ, ← pow_succ, ha, show 2 * (k - a - 1) + 1 = d 1 by omega]

/-- Over a field `K` with `char(K) ≠ 2`, `QuadricConeRing K` is integrally closed. -/
instance instIsIntegrallyClosedQuadricConeRing : IsIntegrallyClosed (QuadricConeRing K) := by
  let _ : Algebra (QuadricConeRing K) (MvPolynomial (Fin 2) K) :=
    (quadricConeToBivar K).toRingHom.toAlgebra
  refine isIntegrallyClosedIn_iff.mpr
    ⟨IsFractionRing.injective (QuadricConeRing K) (FractionRing (QuadricConeRing K)), ?_⟩
  intro x hx
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hmk_eq⟩ := IsLocalization.mk'_surjective (QuadricConeRing K)⁰ x
  dsimp only at hmk_eq; rw [← hmk_eq] at hx ⊢
  have hinj := quadricConeToBivar_injective K
  have hqb0 : quadricConeToBivar K b ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hb)
  let L := FractionRing (MvPolynomial (Fin 2) K)
  have hsubM : (QuadricConeRing K)⁰ ≤
      (MvPolynomial (Fin 2) K)⁰.comap (quadricConeToBivar K).toRingHom := fun s hs ↦
    mem_nonZeroDivisors_iff_ne_zero.mpr
      ((map_ne_zero_iff _ hinj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hs))
  let jFrac : FractionRing (QuadricConeRing K) →+* L :=
    IsLocalization.map L (quadricConeToBivar K).toRingHom hsubM
  have hj_eq : ∀ r : QuadricConeRing K,
      jFrac (algebraMap (QuadricConeRing K) (FractionRing (QuadricConeRing K)) r) =
        algebraMap (MvPolynomial (Fin 2) K) L (quadricConeToBivar K r) :=
    fun r ↦ IsLocalization.map_eq hsubM r
  have hj_int : IsIntegral (MvPolynomial (Fin 2) K)
      (jFrac (IsLocalization.mk' (FractionRing (QuadricConeRing K)) a ⟨b, hb⟩)) := by
    obtain ⟨P, hPm, hP⟩ := hx
    refine ⟨P.map (algebraMap (QuadricConeRing K) (MvPolynomial (Fin 2) K)), hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map, show (algebraMap (MvPolynomial (Fin 2) K) L).comp
      (algebraMap (QuadricConeRing K) (MvPolynomial (Fin 2) K)) =
        jFrac.comp (algebraMap (QuadricConeRing K) (FractionRing (QuadricConeRing K))) from
          RingHom.ext fun r ↦ (hj_eq r).symm, ← Polynomial.hom_eval₂, hP, map_zero]
  obtain ⟨f, hf⟩ := (IsIntegralClosure.isIntegral_iff (A := MvPolynomial (Fin 2) K)).mp hj_int
  have hfb : f * quadricConeToBivar K b = quadricConeToBivar K a :=
    IsFractionRing.injective (MvPolynomial (Fin 2) K) L <| by
      rw [map_mul, hf, ← hj_eq b, ← hj_eq a, ← map_mul,
        IsLocalization.mk'_spec (FractionRing (QuadricConeRing K)) a ⟨b, hb⟩]
  have hf_inv : negInvolutionBivar K f = f := mul_right_cancel₀ hqb0 <| by
    have hinv_b : negInvolutionBivar K (quadricConeToBivar K b) = quadricConeToBivar K b :=
      (mem_range_quadricConeToBivar_iff K _).mp ⟨b, rfl⟩
    have hinv_a : negInvolutionBivar K (quadricConeToBivar K a) = quadricConeToBivar K a :=
      (mem_range_quadricConeToBivar_iff K _).mp ⟨a, rfl⟩
    calc negInvolutionBivar K f * quadricConeToBivar K b
      _ = negInvolutionBivar K f * negInvolutionBivar K (quadricConeToBivar K b) := by rw [hinv_b]
      _ = negInvolutionBivar K (f * quadricConeToBivar K b) := (map_mul _ _ _).symm
      _ = f * quadricConeToBivar K b := by rw [hfb, hinv_a, ← hfb]
  obtain ⟨r, hr⟩ := (mem_range_quadricConeToBivar_iff K f).mpr hf_inv
  have hr' : quadricConeToBivar K r = f := hr
  exact ⟨r, IsLocalization.eq_mk'_iff_mul_eq.mpr
    (by rw [← map_mul]; exact congrArg _ (hinj (by rw [map_mul, hr', hfb])))⟩

/-- Over a field `K` (`char(K) ≠ 2`), `quadricConeScheme K` is a normal scheme. -/
instance instIsNormalSchemeQuadricConeScheme : IsNormalScheme (quadricConeScheme K) := inferInstance

/-- The prime Weil divisor `[p_rul]` on `quadricConeScheme K` is not locally principal. -/
theorem not_isLocallyPrincipal_rulingDivisor :
    ¬ SchemeWeilDivisor.IsLocallyPrincipal (WeilDivisor.ofPoint (rulingCodimOnePoint K)) :=
  fun hloc ↦ not_isPrincipal_atPrime_vertex K
    (Spec.isPrincipal_map_localization_of_isLocallyPrincipal_ofPoint
      (rulingCodimOnePoint K) ⟨vertexPrimeIdeal K, inferInstance⟩ hloc)

/-- On the normal affine quadric cone (`char(K) ≠ 2`), `locallyPrincipalSubgroup < ⊤`. -/
theorem locallyPrincipalSubgroup_quadricCone_lt_top :
    SchemeWeilDivisor.locallyPrincipalSubgroup (quadricConeScheme K) < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ not_isLocallyPrincipal_rulingDivisor K
    (SchemeWeilDivisor.mem_locallyPrincipalSubgroup.mp (htop.symm ▸ AddSubgroup.mem_top _))

/-- The ruling divisor class `[p_rul]` in `Cl(X_cone(K))` is nonzero. -/
theorem divisorClass_rulingCodimOnePoint_ne_zero :
    (WeilDivisor.OrderSystem.ofScheme (quadricConeScheme K)).divisorClass
      (WeilDivisor.ofPoint (rulingCodimOnePoint K)) ≠ 0 := fun h0 ↦
  not_isPrincipal_rulingPrimeIdeal K
    ((Spec.isPrincipal_asIdeal_iff_divisorClass_ofPoint_eq_zero (rulingCodimOnePoint K)).mpr h0)

/-- **Class group of the normal affine quadric cone (`char(K) ≠ 2`):** canonical group isomorphism
`Cl(X_cone(K)) ≃+ ZMod 2` sending `[p_rul]` to `1 : ZMod 2`. -/
noncomputable def quadricConeClassGroupEquivZModTwo :
    (WeilDivisor.OrderSystem.ofScheme (quadricConeScheme K)).ClassGroup ≃+ ZMod 2 := by
  let c := (WeilDivisor.OrderSystem.ofScheme (quadricConeScheme K)).divisorClass
    (WeilDivisor.ofPoint (rulingCodimOnePoint K))
  have hφ1 : zmodTwoToQuadricConeClassGroup K 1 = c := by
    simpa [c] using zmodTwoToQuadricConeClassGroup_coe K 1
  have hinj : Function.Injective (zmodTwoToQuadricConeClassGroup K) := by
    rw [injective_iff_map_eq_zero]; intro a ha; fin_cases a
    · rfl
    · exact (divisorClass_rulingCodimOnePoint_ne_zero K (hφ1.symm.trans ha)).elim
  have hsurj : Function.Surjective (zmodTwoToQuadricConeClassGroup K) := by
    let U : (quadricConeScheme K).Opens := PrimeSpectrum.basicOpen (quadricConeX0 K)
    have : Nonempty U := nonempty_basicOpen_quadricConeX0 K
    have : Subsingleton ((WeilDivisor.OrderSystem.ofScheme U.toScheme).ClassGroup) :=
      subsingleton_classGroup_basicOpen_quadricConeX0 K
    intro x
    have hker : x ∈ (SchemeWeilDivisor.restrictClassGroup U).ker :=
      AddMonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
    rw [SchemeWeilDivisor.ker_restrictClassGroup_eq_closure] at hker
    have hset : ((WeilDivisor.OrderSystem.ofScheme (quadricConeScheme K)).divisorClass ∘
        WeilDivisor.ofPoint) '' {z : CodimensionOnePoint (quadricConeScheme K) |
          (z : quadricConeScheme K) ∉ U} = {c} := by
      ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, Set.mem_singleton_iff]
      exact ⟨fun ⟨z, hz, hw⟩ ↦ ((notMem_basicOpen_quadricConeX0_iff K z).mp hz ▸ hw).symm,
        fun hw ↦ ⟨rulingCodimOnePoint K,
          (notMem_basicOpen_quadricConeX0_iff K _).mpr rfl, hw.symm⟩⟩
    rw [hset, ← AddSubgroup.zmultiples_eq_closure, AddSubgroup.mem_zmultiples_iff] at hker
    obtain ⟨k, rfl⟩ := hker; exact ⟨(k : ZMod 2), zmodTwoToQuadricConeClassGroup_coe K k⟩
  exact (AddEquiv.ofBijective (zmodTwoToQuadricConeClassGroup K) ⟨hinj, hsurj⟩).symm

/-- The inverse of `quadricConeClassGroupEquivZModTwo K` maps `1 : ZMod 2` to the class of the
ruling prime divisor. -/
@[simp, grind =] lemma quadricConeClassGroupEquivZModTwo_symm_one :
    (quadricConeClassGroupEquivZModTwo K).symm (1 : ZMod 2) =
      (WeilDivisor.OrderSystem.ofScheme (quadricConeScheme K)).divisorClass
        (WeilDivisor.ofPoint (rulingCodimOnePoint K)) := by
  change zmodTwoToQuadricConeClassGroup K 1 = _
  simpa using zmodTwoToQuadricConeClassGroup_coe K 1

/-- `quadricConeClassGroupEquivZModTwo K` maps the class of the ruling prime divisor to
`1 : ZMod 2`. -/
@[simp, grind =] lemma quadricConeClassGroupEquivZModTwo_ruling :
    quadricConeClassGroupEquivZModTwo K
      ((WeilDivisor.OrderSystem.ofScheme (quadricConeScheme K)).divisorClass
        (WeilDivisor.ofPoint (rulingCodimOnePoint K))) = (1 : ZMod 2) :=
  (quadricConeClassGroupEquivZModTwo K).symm.injective <| by
    rw [AddEquiv.symm_apply_apply, quadricConeClassGroupEquivZModTwo_symm_one]

/-- The Weil divisor class group `Cl(X_cone(K))` (`char(K) ≠ 2`) is nontrivial. -/
instance instNontrivialQuadricConeClassGroup :
    Nontrivial ((WeilDivisor.OrderSystem.ofScheme (quadricConeScheme K)).ClassGroup) :=
  (quadricConeClassGroupEquivZModTwo K).toEquiv.nontrivial

/-- Concrete non-vacuity witness over `ℚ`: `QuadricConeRing ℚ` is a nontrivial normal Noetherian
integral domain that is not factorial and has nontrivial `Cl(Spec R_cone(ℚ))` while
`locallyPrincipalSubgroup (quadricConeScheme ℚ) < ⊤`. -/
theorem exists_quadricCone_rat_witness :
    Nontrivial (QuadricConeRing ℚ) ∧ IsDomain (QuadricConeRing ℚ) ∧
      IsIntegrallyClosed (QuadricConeRing ℚ) ∧ ¬ UniqueFactorizationMonoid (QuadricConeRing ℚ) ∧
      Nontrivial ((WeilDivisor.OrderSystem.ofScheme (quadricConeScheme ℚ)).ClassGroup) ∧
      SchemeWeilDivisor.locallyPrincipalSubgroup (quadricConeScheme ℚ) < ⊤ :=
  ⟨inferInstance, inferInstance, inferInstance,
    not_uniqueFactorizationMonoid_quadricConeRing ℚ, inferInstance,
    locallyPrincipalSubgroup_quadricCone_lt_top ℚ⟩

end CharNeTwo
end QuadricCone

end TauCeti.AlgebraicGeometry
