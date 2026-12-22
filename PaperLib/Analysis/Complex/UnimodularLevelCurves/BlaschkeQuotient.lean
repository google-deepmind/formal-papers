module

public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import TauCeti.FieldTheory.RatFunc.Mobius

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Rational Composition, Finite Blaschke Quotients, and Rational Schwarz Functions

This module develops the algebraic degree and composition API for rational functions over an
arbitrary field, characterizes complex rational functions sending infinitely many points of the
unit circle to the unit circle as quotients of finite Blaschke products, and proves the
Davis–Pollak Möbius classification of rational Schwarz functions.

## Main declarations

* `RatFunc.ratDegree`, `RatFunc.ratDegree_def`, `RatFunc.ratDegree_C`, `RatFunc.ratDegree_X`,
  `RatFunc.ratDegree_eq_zero_iff`, `RatFunc.ratDegree_mobiusOf`: algebraic degree
  `max r.num.natDegree r.denom.natDegree` of a rational function over any field.
* `RatFunc.ratComp`, `RatFunc.ratComp_def`, `RatFunc.ratComp_C`, `RatFunc.ratComp_X`,
  `RatFunc.ratComp_X_right`, `RatFunc.ratComp_assoc`, `RatFunc.ratDegree_ratComp_eq_mul`,
  `RatFunc.ratDegree_eq_one_of_ratComp_eq_X`: rational substitution `r ∘ q`, its associativity,
  and multiplicativity of degree.
* `Complex.evalRatFunc_ratComp_eventuallyEq_cofinite`, `Complex.evalRatFunc_ratComp_eventuallyEq`,
  `Complex.conjRatFunc`: complex evaluation of rational compositions and coefficient conjugation.
* `Complex.IsQuotientOfFiniteBlaschkeProducts`, `Complex.IsBlaschkeQuotientRatFunc`,
  `Complex.norm_evalRatFunc_eq_one_of_isBlaschkeQuotientRatFunc`,
  `Complex.isBlaschkeQuotientRatFunc_of_infinite_unitCircle`,
  `Complex.isBlaschkeQuotientRatFunc_comp`,
  `Complex.isBlaschkeQuotientRatFunc_comp_of_unitCircle_mobius`: characterization and closure
  properties of quotients of finite Blaschke products.
* `Complex.exists_mobius_mapsTo_unitCircle_of_rational_schwarz`: a rational function agreeing with
  complex conjugation on an infinite planar set is an involutive Möbius transformation whose
  invariant locus is carried into the unit circle by a Möbius map.

## References

* Tuen-Wai Ng, Xiao Yao, *Rationality of meromorphic functions between real algebraic sets in
  the plane*, arXiv:2204.06753 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Polynomial Set
open scoped ComplexConjugate IntermediateField

namespace RatFunc

section DegreeAndComposition

variable {K : Type*} [Field K]

/-- The algebraic degree of a rational function `r : RatFunc K`, defined as the maximum of the
degrees of its reduced numerator and denominator. -/
noncomputable def ratDegree (r : RatFunc K) : ℕ :=
  max r.num.natDegree r.denom.natDegree

/-- Definitional unfolding of `RatFunc.ratDegree`. -/
theorem ratDegree_def (r : RatFunc K) :
    ratDegree r = max r.num.natDegree r.denom.natDegree := rfl

/-- Every constant rational function has degree `0`. -/
@[simp, grind =]
theorem ratDegree_C (c : K) : ratDegree (RatFunc.C c) = 0 := by simp [ratDegree]

/-- The indeterminate `RatFunc.X` has degree `1`. -/
@[simp, grind =]
theorem ratDegree_X : ratDegree (RatFunc.X : RatFunc K) = 1 := by simp [ratDegree]

/-- A rational function has degree `0` if and only if it is constant. -/
theorem ratDegree_eq_zero_iff (r : RatFunc K) :
    ratDegree r = 0 ↔ ∃ c : K, r = RatFunc.C c := by
  rw [ratDegree_def, Nat.max_eq_zero_iff, ← RatFunc.eq_C_iff]

/-- For any non-constant rational function `r`, its algebraic degree equals the field extension
degree `[K(X) : K(r)]`. -/
theorem ratDegree_eq_finrank {r : RatFunc K} (hr : ratDegree r ≠ 0) :
    ratDegree r = Module.finrank K⟮r⟯ (RatFunc K) := by
  have hnc : ¬ ∃ c : K, r = RatFunc.C c := mt (ratDegree_eq_zero_iff r).mpr hr
  symm
  rw [← (IntermediateField.adjoinXEquiv K⟮r⟯).toLinearEquiv.finrank_eq,
    IntermediateField.adjoin.finrank (r.isAlgebraic_adjoin_simple_X hnc).isIntegral,
    ← minpoly.eq_of_irreducible (r.irreducible_minpolyX hnc) r.minpolyX_aeval_X, mul_comm,
    Polynomial.natDegree_C_mul <| inv_ne_zero <| Polynomial.leadingCoeff_ne_zero.mpr fun H ↦
      hnc (r.minpolyX_eq_zero_iff.mp H), r.natDegree_minpolyX, ratDegree_def]

/-- Every invertible Möbius transformation `(a X + b) / (c X + d)` has degree `1`. -/
theorem ratDegree_mobiusOf {a b c d : K} (hdet : a * d - b * c ≠ 0) :
    ratDegree (TauCeti.RatFunc.mobiusOf a b c d) = 1 := by
  rw [ratDegree_def, ← RatFunc.finrank_eq_max_natDegree]
  exact IntermediateField.finrank_eq_one_iff_eq_top.mpr
    (TauCeti.RatFunc.adjoin_mobiusOf_eq_top hdet)

/-- Substitution (composition) of rational functions `r ∘ q := r.num(q) / r.denom(q)`. -/
noncomputable def ratComp (r q : RatFunc K) : RatFunc K :=
  Polynomial.aeval q r.num / Polynomial.aeval q r.denom

/-- Definitional unfolding of `RatFunc.ratComp`. -/
theorem ratComp_def (r q : RatFunc K) :
    ratComp r q = Polynomial.aeval q r.num / Polynomial.aeval q r.denom := rfl

/-- Composing a constant rational function on the left with any rational function returns that
constant. -/
@[simp, grind =]
theorem ratComp_C (c : K) (q : RatFunc K) : ratComp (RatFunc.C c) q = RatFunc.C c := by
  simp [ratComp]

/-- Composing `RatFunc.X` on the left with `q` returns `q`. -/
@[simp, grind =]
theorem ratComp_X (q : RatFunc K) : ratComp RatFunc.X q = q := by simp [ratComp]

/-- Composing any rational function `r` on the right with `RatFunc.X` returns `r`. -/
@[simp, grind =]
theorem ratComp_X_right (r : RatFunc K) : ratComp r RatFunc.X = r := by
  rw [ratComp_def, RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap,
    RatFunc.num_div_denom]

private lemma ratComp_C_right_aux (r : RatFunc K) (c : K) :
    ratComp r (RatFunc.C c) = RatFunc.C (r.num.eval c / r.denom.eval c) := by
  simp only [ratComp_def, ← RatFunc.algebraMap_eq_C, Polynomial.aeval_algebraMap_apply,
    Polynomial.coe_aeval_eq_eval, map_div₀]

/-- Evaluating a rational function at a non-pole constant `c` (`r.denom.eval c ≠ 0`) produces the
constant rational function `RatFunc.C (r.num.eval c / r.denom.eval c)`. -/
theorem ratComp_C_right {r : RatFunc K} {c : K} (hc : r.denom.eval c ≠ 0) :
    ratComp r (RatFunc.C c) = RatFunc.C (r.num.eval c / r.denom.eval c) := by
  simp only [ratComp_def, ← RatFunc.algebraMap_eq_C, Polynomial.aeval_algebraMap_apply,
    Polynomial.coe_aeval_eq_eval]
  rw [div_eq_iff ((map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).mpr hc),
    ← map_mul, div_mul_cancel₀ _ hc]

/-- When `q` is non-constant (`ratDegree q ≠ 0`), left composition `r ↦ ratComp r q` agrees with
the canonical `K`-algebra embedding `RatFunc K ≃ₐ[K] K⟮q⟯`. -/
theorem ratComp_eq_algEquivOfTranscendental (r : RatFunc K) {q : RatFunc K}
    (hq : ratDegree q ≠ 0) :
    ratComp r q =
      (algEquivOfTranscendental q
        (q.transcendental_of_ne_C (mt (ratDegree_eq_zero_iff q).mpr hq)) r : RatFunc K) := by
  rw [ratComp_def, algEquivOfTranscendental_apply]

/-- The `K`-algebra endomorphism `r ↦ ratComp r q` for a non-constant `q : RatFunc K`. -/
private noncomputable def ratCompAlgHom {q : RatFunc K} (hq : ratDegree q ≠ 0) :
    RatFunc K →ₐ[K] RatFunc K :=
  (IntermediateField.val K⟮q⟯).comp
    (algEquivOfTranscendental q
      (q.transcendental_of_ne_C (mt (ratDegree_eq_zero_iff q).mpr hq))).toAlgHom

private lemma ratCompAlgHom_apply {q : RatFunc K} (hq : ratDegree q ≠ 0) (r : RatFunc K) :
    ratCompAlgHom hq r = ratComp r q :=
  (ratComp_eq_algEquivOfTranscendental r hq).symm

/-- Rational substitution on the right by a non-constant `q` preserves addition. -/
theorem ratComp_add (r₁ r₂ : RatFunc K) {q : RatFunc K} (hq : ratDegree q ≠ 0) :
    ratComp (r₁ + r₂) q = ratComp r₁ q + ratComp r₂ q := by
  simp only [← ratCompAlgHom_apply hq, map_add]

/-- Rational substitution on the right by a non-constant `q` preserves subtraction. -/
theorem ratComp_sub (r₁ r₂ : RatFunc K) {q : RatFunc K} (hq : ratDegree q ≠ 0) :
    ratComp (r₁ - r₂) q = ratComp r₁ q - ratComp r₂ q := by
  simp only [← ratCompAlgHom_apply hq, map_sub]

/-- Rational substitution on the right by a non-constant `q` preserves multiplication. -/
theorem ratComp_mul (r₁ r₂ : RatFunc K) {q : RatFunc K} (hq : ratDegree q ≠ 0) :
    ratComp (r₁ * r₂) q = ratComp r₁ q * ratComp r₂ q := by
  simp only [← ratCompAlgHom_apply hq, map_mul]

/-- Rational substitution on the right by a non-constant `q` preserves inversion. -/
theorem ratComp_inv (r : RatFunc K) {q : RatFunc K} (hq : ratDegree q ≠ 0) :
    ratComp r⁻¹ q = (ratComp r q)⁻¹ := by
  simp only [← ratCompAlgHom_apply hq, map_inv₀]

/-- Rational substitution on the right by a non-constant `q` preserves division. -/
theorem ratComp_div (r₁ r₂ : RatFunc K) {q : RatFunc K} (hq : ratDegree q ≠ 0) :
    ratComp (r₁ / r₂) q = ratComp r₁ q / ratComp r₂ q := by
  simp only [← ratCompAlgHom_apply hq, map_div₀]

/-- Rational substitution by an invertible Möbius transformation agrees with
`RatFunc.mobiusAutOf`. -/
theorem ratComp_mobiusOf_eq_mobiusAutOf (r : RatFunc K) {a b c d : K}
    (hdet : a * d - b * c ≠ 0) :
    ratComp r (TauCeti.RatFunc.mobiusOf a b c d) = TauCeti.RatFunc.mobiusAutOf hdet r := by
  have hdeg : ratDegree (TauCeti.RatFunc.mobiusOf a b c d) ≠ 0 := by
    rw [ratDegree_mobiusOf hdet]; exact one_ne_zero
  have hhom : ratCompAlgHom hdeg = (TauCeti.RatFunc.mobiusAutOf hdet).toAlgHom :=
    TauCeti.RatFunc.algHom_ext
      (by rw [AlgEquiv.coe_toAlgHom, TauCeti.RatFunc.mobiusAutOf_X, ratCompAlgHom_apply,
        ratComp_X])
  simpa [ratCompAlgHom_apply] using congrFun (congrArg DFunLike.coe hhom) r

/-- Composing a Möbius transformation with its formal inverse yields `RatFunc.X`. -/
theorem ratComp_mobiusOf_inv_left {a b c d : K} (hdet : a * d - b * c ≠ 0) :
    ratComp (TauCeti.RatFunc.mobiusOf d (-b) (-c) a)
      (TauCeti.RatFunc.mobiusOf a b c d) = RatFunc.X := by
  rw [ratComp_mobiusOf_eq_mobiusAutOf _ hdet, TauCeti.RatFunc.mobiusAutOf_mobiusOf]
  have hdet' : (d * a + -b * c) * (-c * b + a * d) -
      (d * b + -b * d) * (-c * a + a * c) ≠ 0 := by
    have h : (d * a + -b * c) * (-c * b + a * d) -
        (d * b + -b * d) * (-c * a + a * c) = (a * d - b * c) * (a * d - b * c) := by ring
    rw [h]
    exact mul_ne_zero hdet hdet
  exact (TauCeti.RatFunc.mobiusOf_eq_X_iff hdet').mpr ⟨by ring, by ring, by ring⟩

/-- Composing a Möbius transformation on the right with its formal inverse yields `RatFunc.X`. -/
theorem ratComp_mobiusOf_inv_right {a b c d : K} (hdet : a * d - b * c ≠ 0) :
    ratComp (TauCeti.RatFunc.mobiusOf a b c d)
      (TauCeti.RatFunc.mobiusOf d (-b) (-c) a) = RatFunc.X := by
  have hdet' : d * a - (-b) * (-c) ≠ 0 := by
    have h : d * a - (-b) * (-c) = a * d - b * c := by ring
    rwa [h]
  simpa using ratComp_mobiusOf_inv_left hdet'

private lemma ratDegree_ratComp_ne_zero {r q : RatFunc K} (hr : ratDegree r ≠ 0)
    (hq : ratDegree q ≠ 0) : ratDegree (ratComp r q) ≠ 0 := by
  intro h0
  obtain ⟨c, hc⟩ := (ratDegree_eq_zero_iff _).mp h0
  have hinj : Function.Injective (ratCompAlgHom hq) := (ratCompAlgHom hq).injective
  have hC : ratCompAlgHom hq (RatFunc.C c) = RatFunc.C c := by
    rw [ratCompAlgHom_apply, ratComp_C]
  exact hr ((ratDegree_eq_zero_iff r).mpr ⟨c, hinj (by rw [ratCompAlgHom_apply, hc, hC])⟩)

/-- Associativity of rational composition when the innermost rational function `q` is
non-constant. -/
theorem ratComp_assoc (r₁ r₂ : RatFunc K) {q : RatFunc K} (hq : ratDegree q ≠ 0) :
    ratComp (ratComp r₁ r₂) q = ratComp r₁ (ratComp r₂ q) := by
  by_cases hr₂ : ratDegree r₂ = 0
  · obtain ⟨c, rfl⟩ := (ratDegree_eq_zero_iff r₂).mp hr₂
    rw [ratComp_C, ratComp_C_right_aux, ratComp_C]
  · have hcomp_deg : ratDegree (ratComp r₂ q) ≠ 0 := ratDegree_ratComp_ne_zero hr₂ hq
    have hhom : (ratCompAlgHom hq).comp (ratCompAlgHom hr₂) = ratCompAlgHom hcomp_deg :=
      TauCeti.RatFunc.algHom_ext (by simp [ratCompAlgHom_apply])
    simpa [ratCompAlgHom_apply] using congrFun (congrArg DFunLike.coe hhom) r₁

/-- Multiplicativity of algebraic degree under rational composition with a non-constant inner
function `q`. -/
theorem ratDegree_ratComp_eq_mul (r : RatFunc K) {q : RatFunc K} (hq : ratDegree q ≠ 0) :
    ratDegree (ratComp r q) = ratDegree r * ratDegree q := by
  by_cases hr : ratDegree r = 0
  · obtain ⟨c, rfl⟩ := (ratDegree_eq_zero_iff r).mp hr
    simp
  · let e : RatFunc K ≃ₐ[K] K⟮q⟯ :=
      algEquivOfTranscendental q (q.transcendental_of_ne_C (mt (ratDegree_eq_zero_iff q).mpr hq))
    have he_apply : ∀ u : RatFunc K, (e u : RatFunc K) = ratComp u q :=
      fun u ↦ (ratComp_eq_algEquivOfTranscendental u hq).symm
    have hmem : ratComp r q ∈ K⟮q⟯ := he_apply r ▸ (e r).property
    have hle : K⟮ratComp r q⟯ ≤ K⟮q⟯ := IntermediateField.adjoin_simple_le_iff.mpr hmem
    let _ : Algebra K⟮ratComp r q⟯ K⟮q⟯ := (IntermediateField.inclusion hle).toAlgebra
    have htower : IsScalarTower K⟮ratComp r q⟯ K⟮q⟯ (RatFunc K) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hfin_top :
        Module.finrank K⟮ratComp r q⟯ K⟮q⟯ * Module.finrank K⟮q⟯ (RatFunc K) =
          Module.finrank K⟮ratComp r q⟯ (RatFunc K) :=
      Module.finrank_mul_finrank K⟮ratComp r q⟯ K⟮q⟯ (RatFunc K)
    have hmap_eq : IntermediateField.map (ratCompAlgHom hq) K⟮r⟯ = K⟮ratComp r q⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton, ratCompAlgHom_apply]
    let φ : K⟮r⟯ ≃ₐ[K] K⟮ratComp r q⟯ :=
      (IntermediateField.equivMap (K⟮r⟯) (ratCompAlgHom hq)).trans
        (IntermediateField.equivOfEq hmap_eq)
    have hφ_apply : ∀ c : K⟮r⟯, (φ c : RatFunc K) = (e (c : RatFunc K) : RatFunc K) := fun c ↦ by
      simp [φ, he_apply, ratCompAlgHom_apply]
    have hsmul : ∀ (c : K⟮r⟯) (x : RatFunc K), e (c • x) = φ c • e x := fun c x ↦ by
      apply Subtype.ext
      change (e ((c : RatFunc K) * x) : RatFunc K) = (φ c : RatFunc K) * (e x : RatFunc K)
      rw [map_mul, Subsemiring.coe_mul, hφ_apply]
    let _ : FiniteDimensional K⟮r⟯ (RatFunc K) :=
      FiniteDimensional.of_finrank_pos (by rw [← ratDegree_eq_finrank hr]; omega)
    let b := Module.finBasis K⟮r⟯ (RatFunc K)
    have hli : LinearIndependent K⟮ratComp r q⟯ (fun i ↦ e (b i)) := by
      refine linearIndependent_iff'.mpr fun s g hsum i hi ↦ ?_
      have hsum' : ∑ j ∈ s, φ.symm (g j) • b j = 0 := e.injective <| by
        rw [map_zero, map_sum]
        simpa [hsmul] using hsum
      exact φ.symm.injective (by
        rw [map_zero]
        exact linearIndependent_iff'.mp b.linearIndependent s (fun j ↦ φ.symm (g j)) hsum' i hi)
    have hsp : ⊤ ≤ Submodule.span K⟮ratComp r q⟯ (Set.range fun i ↦ e (b i)) := fun y _ ↦ by
      have hy : y = ∑ i, φ (b.repr (e.symm y) i) • e (b i) := by
        have hmap := congrArg e (b.sum_repr (e.symm y))
        rw [e.apply_symm_apply, map_sum] at hmap
        simpa [hsmul] using hmap.symm
      rw [hy]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hrel : Module.finrank K⟮r⟯ (RatFunc K) = Module.finrank K⟮ratComp r q⟯ K⟮q⟯ := by
      rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_fin]
    have hcomp_ne : ratDegree (ratComp r q) ≠ 0 := ratDegree_ratComp_ne_zero hr hq
    rw [ratDegree_eq_finrank hcomp_ne, ratDegree_eq_finrank hr, ratDegree_eq_finrank hq,
      ← hfin_top, hrel]

/-- If `ratComp r q = RatFunc.X`, then both `r` and `q` have degree `1`. -/
theorem ratDegree_eq_one_of_ratComp_eq_X {r q : RatFunc K} (h : ratComp r q = RatFunc.X) :
    ratDegree r = 1 ∧ ratDegree q = 1 := by
  have hq : ratDegree q ≠ 0 := by
    intro h0
    obtain ⟨c, rfl⟩ := (ratDegree_eq_zero_iff q).mp h0
    rw [ratComp_C_right_aux] at h
    have hdeg := congrArg ratDegree h
    rw [ratDegree_C, ratDegree_X] at hdeg
    exact zero_ne_one hdeg
  have hmul : ratDegree r * ratDegree q = 1 := by
    rw [← ratDegree_ratComp_eq_mul r hq, h, ratDegree_X]
  exact mul_eq_one.mp hmul

end DegreeAndComposition

end RatFunc

namespace Complex

/-! ### Complex evaluation of rational compositions and conjugation -/

section EvaluationAndConjugation

private lemma codiscrete_le_cofinite : Filter.codiscrete ℂ ≤ (Filter.cofinite : Filter ℂ) := by
  intro s hs
  rw [mem_codiscrete_iff_forall_mem_nhdsNE]
  intro z
  have hopen : IsOpen (sᶜ \ {z})ᶜ := (hs.subset Set.sdiff_subset).isClosed.isOpen_compl
  exact mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds fun h ↦ h.2 rfl))
    fun w ⟨hwne, hwc⟩ ↦ by_contra fun hws ↦ hwc ⟨hws, hwne⟩

private lemma finite_poly_roots_complex {p : ℂ[X]} (hp : p ≠ 0) :
    {z : ℂ | p.eval z = 0}.Finite :=
  p.roots.toFinset.finite_toSet.subset fun _ hz ↦ by
    simpa [Polynomial.mem_roots hp] using hz

private lemma poly_eval_ne_zero_cofinite {p : ℂ[X]} (hp : p ≠ 0) :
    ∀ᶠ z : ℂ in Filter.cofinite, p.eval z ≠ 0 :=
  (finite_poly_roots_complex hp).subset fun _ h ↦ not_not.mp h

/-- Any fraction presentation `r = p / q` with `q ≠ 0` agrees with `ValueDistribution.evalRatFunc r`
outside a finite subset of `ℂ`. -/
theorem evalRatFunc_eq_div_eventuallyEq_cofinite {r : RatFunc ℂ} {p q : ℂ[X]} (hq : q ≠ 0)
    (hr : r = algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) :
    ValueDistribution.evalRatFunc r =ᶠ[Filter.cofinite] fun z ↦ p.eval z / q.eval z := by
  have hmul : r.num * q = p * r.denom := RatFunc.algebraMap_injective ℂ <| by
    simpa [map_mul] using (div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r))
      (RatFunc.algebraMap_ne_zero hq)).mp (by rw [RatFunc.num_div_denom, hr])
  filter_upwards [poly_eval_ne_zero_cofinite (RatFunc.denom_ne_zero r),
    poly_eval_ne_zero_cofinite hq] with z hdz hqz
  rw [ValueDistribution.evalRatFunc_def, div_eq_div_iff hdz hqz]
  simpa [Polynomial.eval_mul] using congrArg (Polynomial.eval z) hmul

/-- Two complex rational functions whose evaluations agree on an infinite set are equal. -/
theorem eq_of_infinite_evalRatFunc_eq {r₁ r₂ : RatFunc ℂ}
    (hinf : {z : ℂ | ValueDistribution.evalRatFunc r₁ z =
      ValueDistribution.evalRatFunc r₂ z}.Infinite) :
    r₁ = r₂ := by
  set p : ℂ[X] := r₁.num * r₂.denom - r₂.num * r₁.denom
  have hp0 : p = 0 := by
    by_contra hp
    have hbad : ({z : ℂ | r₁.denom.eval z = 0} ∪ {z : ℂ | r₂.denom.eval z = 0} ∪
        {z : ℂ | p.eval z = 0}).Finite :=
      ((finite_poly_roots_complex (RatFunc.denom_ne_zero r₁)).union
        (finite_poly_roots_complex (RatFunc.denom_ne_zero r₂))).union
        (finite_poly_roots_complex hp)
    obtain ⟨z, hz_eq, hz_not⟩ := (hinf.sdiff hbad).nonempty
    change ValueDistribution.evalRatFunc r₁ z = ValueDistribution.evalRatFunc r₂ z at hz_eq
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hz_not
    rw [ValueDistribution.evalRatFunc_def, ValueDistribution.evalRatFunc_def,
      div_eq_div_iff hz_not.1.1 hz_not.1.2] at hz_eq
    exact hz_not.2 (by simp [p, hz_eq])
  rw [← RatFunc.num_div_denom r₁, ← RatFunc.num_div_denom r₂,
    div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r₁))
      (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r₂))]
  simpa [map_mul] using congrArg (algebraMap ℂ[X] (RatFunc ℂ)) (sub_eq_zero.mp hp0)

/-- Addition compatibility of `ValueDistribution.evalRatFunc` on `Filter.cofinite`. -/
theorem evalRatFunc_add_eventuallyEq_cofinite (r₁ r₂ : RatFunc ℂ) :
    ValueDistribution.evalRatFunc (r₁ + r₂) =ᶠ[Filter.cofinite]
      fun z ↦ ValueDistribution.evalRatFunc r₁ z + ValueDistribution.evalRatFunc r₂ z := by
  have hfrac : r₁ + r₂ = algebraMap ℂ[X] (RatFunc ℂ) (r₁.num * r₂.denom + r₂.num * r₁.denom) /
      algebraMap ℂ[X] (RatFunc ℂ) (r₁.denom * r₂.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom r₁, ← RatFunc.num_div_denom r₂]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r₁))
      (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r₂)), map_add, map_mul, map_mul, map_mul]
    ring
  filter_upwards [evalRatFunc_eq_div_eventuallyEq_cofinite
      (mul_ne_zero (RatFunc.denom_ne_zero r₁) (RatFunc.denom_ne_zero r₂)) hfrac,
    poly_eval_ne_zero_cofinite (RatFunc.denom_ne_zero r₁),
    poly_eval_ne_zero_cofinite (RatFunc.denom_ne_zero r₂)] with z hz hd1 hd2
  rw [hz, ValueDistribution.evalRatFunc_def, ValueDistribution.evalRatFunc_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul]; field_simp [hd1, hd2]

/-- Multiplication compatibility of `ValueDistribution.evalRatFunc` on `Filter.cofinite`. -/
theorem evalRatFunc_mul_eventuallyEq_cofinite (r₁ r₂ : RatFunc ℂ) :
    ValueDistribution.evalRatFunc (r₁ * r₂) =ᶠ[Filter.cofinite]
      fun z ↦ ValueDistribution.evalRatFunc r₁ z * ValueDistribution.evalRatFunc r₂ z := by
  have hfrac : r₁ * r₂ = algebraMap ℂ[X] (RatFunc ℂ) (r₁.num * r₂.num) /
      algebraMap ℂ[X] (RatFunc ℂ) (r₁.denom * r₂.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom r₁, ← RatFunc.num_div_denom r₂]
    rw [div_mul_div_comm, map_mul, map_mul]
  filter_upwards [evalRatFunc_eq_div_eventuallyEq_cofinite
      (mul_ne_zero (RatFunc.denom_ne_zero r₁) (RatFunc.denom_ne_zero r₂)) hfrac] with z hz
  rw [hz, ValueDistribution.evalRatFunc_def, ValueDistribution.evalRatFunc_def,
    Polynomial.eval_mul, Polynomial.eval_mul, div_mul_div_comm]

/-- Inversion compatibility of `ValueDistribution.evalRatFunc` on `Filter.cofinite`. -/
theorem evalRatFunc_inv_eventuallyEq_cofinite (r : RatFunc ℂ) :
    ValueDistribution.evalRatFunc r⁻¹ =ᶠ[Filter.cofinite]
      fun z ↦ (ValueDistribution.evalRatFunc r z)⁻¹ := by
  by_cases hr : r = 0
  · subst hr; filter_upwards with z; simp
  · have hfrac : r⁻¹ = algebraMap ℂ[X] (RatFunc ℂ) r.denom / algebraMap ℂ[X] (RatFunc ℂ) r.num := by
      conv_lhs => rw [← RatFunc.num_div_denom r]
      rw [inv_div]
    filter_upwards [evalRatFunc_eq_div_eventuallyEq_cofinite (RatFunc.num_ne_zero hr) hfrac]
      with z hz
    rw [hz, ValueDistribution.evalRatFunc_def, inv_div]

/-- Division compatibility of `ValueDistribution.evalRatFunc` on `Filter.cofinite`. -/
theorem evalRatFunc_div_eventuallyEq_cofinite (r₁ r₂ : RatFunc ℂ) :
    ValueDistribution.evalRatFunc (r₁ / r₂) =ᶠ[Filter.cofinite]
      fun z ↦ ValueDistribution.evalRatFunc r₁ z / ValueDistribution.evalRatFunc r₂ z := by
  rw [div_eq_mul_inv]
  filter_upwards [evalRatFunc_mul_eventuallyEq_cofinite r₁ r₂⁻¹,
    evalRatFunc_inv_eventuallyEq_cofinite r₂] with z h1 h2
  rw [h1, h2, div_eq_mul_inv]

/-- Evaluating `Polynomial.aeval q p` agrees with `p.eval (evalRatFunc q z)` outside a finite
set. -/
theorem evalRatFunc_aeval_eventuallyEq_cofinite (p : ℂ[X]) (q : RatFunc ℂ) :
    ValueDistribution.evalRatFunc (Polynomial.aeval q p) =ᶠ[Filter.cofinite]
      fun z ↦ p.eval (ValueDistribution.evalRatFunc q z) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add]
    filter_upwards [evalRatFunc_add_eventuallyEq_cofinite (Polynomial.aeval q p₁)
      (Polynomial.aeval q p₂), ih₁, ih₂] with z hadd h1 h2
    rw [hadd, h1, h2, Polynomial.eval_add]
  | monomial n c =>
    induction n with
    | zero => filter_upwards with z; simp [RatFunc.algebraMap_eq_C]
    | succ k ihk =>
      have hm : Polynomial.monomial (k + 1) c = Polynomial.monomial k c * Polynomial.X := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          pow_succ, mul_assoc]
      rw [hm, map_mul, Polynomial.aeval_X]
      filter_upwards [evalRatFunc_mul_eventuallyEq_cofinite
        (Polynomial.aeval q (Polynomial.monomial k c)) q, ihk] with z hmul hk
      rw [hmul, hk, Polynomial.eval_mul, Polynomial.eval_X]

/-- Complex evaluation of a rational composition agrees with functional composition outside a finite
subset of `ℂ`. -/
theorem evalRatFunc_ratComp_eventuallyEq_cofinite (r q : RatFunc ℂ) :
    ValueDistribution.evalRatFunc (RatFunc.ratComp r q) =ᶠ[Filter.cofinite]
      fun z ↦ ValueDistribution.evalRatFunc r (ValueDistribution.evalRatFunc q z) := by
  rw [RatFunc.ratComp_def]
  filter_upwards [evalRatFunc_div_eventuallyEq_cofinite (Polynomial.aeval q r.num)
      (Polynomial.aeval q r.denom),
    evalRatFunc_aeval_eventuallyEq_cofinite r.num q,
    evalRatFunc_aeval_eventuallyEq_cofinite r.denom q] with z hdiv hnum hden
  rw [hdiv, hnum, hden, ← ValueDistribution.evalRatFunc_def]

/-- Complex evaluation of a rational composition agrees with functional composition on a codiscrete
subset of `ℂ`. -/
theorem evalRatFunc_ratComp_eventuallyEq (r q : RatFunc ℂ) :
    ValueDistribution.evalRatFunc (RatFunc.ratComp r q) =ᶠ[Filter.codiscrete ℂ]
      fun z ↦ ValueDistribution.evalRatFunc r (ValueDistribution.evalRatFunc q z) :=
  (evalRatFunc_ratComp_eventuallyEq_cofinite r q).filter_mono codiscrete_le_cofinite

/-- Explicit denominator nonvanishing and evaluation formula for an invertible Möbius
transformation `(a X + b) / (c X + d)`. -/
theorem evalRatFunc_mobiusOf {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) (z : ℂ) :
    ((TauCeti.RatFunc.mobiusOf a b c d).denom.eval z ≠ 0 ↔ c * z + d ≠ 0) ∧
      (c * z + d ≠ 0 →
        ValueDistribution.evalRatFunc (TauCeti.RatFunc.mobiusOf a b c d) z =
          (a * z + b) / (c * z + d)) := by
  set p : ℂ[X] := Polynomial.C a * Polynomial.X + Polynomial.C b
  set q : ℂ[X] := Polynomial.C c * Polynomial.X + Polynomial.C d
  have hq0 : q ≠ 0 := fun h0 ↦ hdet (by
    have hc : c = 0 := by simpa [q] using congrArg (fun f : ℂ[X] ↦ f.coeff 1) h0
    have hd : d = 0 := by simpa [q] using congrArg (fun f : ℂ[X] ↦ f.coeff 0) h0
    simp [hc, hd])
  have hcop : IsCoprime p q := by
    refine ⟨Polynomial.C (-c / (a * d - b * c)), Polynomial.C (a / (a * d - b * c)), ?_⟩
    have hcalc : Polynomial.C (-c / (a * d - b * c)) * p + Polynomial.C (a / (a * d - b * c)) * q =
        Polynomial.C ((-c / (a * d - b * c)) * a + (a / (a * d - b * c)) * c) * Polynomial.X +
          Polynomial.C ((-c / (a * d - b * c)) * b + (a / (a * d - b * c)) * d) := by
      simp only [p, q, map_add, map_mul]; ring
    have hX : (-c / (a * d - b * c)) * a + (a / (a * d - b * c)) * c = 0 := by ring
    have h1 : (-c / (a * d - b * c)) * b + (a / (a * d - b * c)) * d = 1 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_one_iff_eq hdet]; ring
    rw [hcalc, hX, h1, map_zero, zero_mul, zero_add, map_one]
  have hmob : TauCeti.RatFunc.mobiusOf a b c d =
      algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q := by
    simp [TauCeti.RatFunc.mobiusOf_def, p, q]
  have hmul : (TauCeti.RatFunc.mobiusOf a b c d).num * q =
      p * (TauCeti.RatFunc.mobiusOf a b c d).denom :=
    RatFunc.algebraMap_injective ℂ <| by
      simpa [map_mul] using (div_eq_div_iff
        (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
        (RatFunc.algebraMap_ne_zero hq0)).mp (by rw [RatFunc.num_div_denom, hmob])
  obtain ⟨u, hu⟩ : Associated (TauCeti.RatFunc.mobiusOf a b c d).denom q :=
    associated_of_dvd_dvd
      ((RatFunc.isCoprime_num_denom _).symm.dvd_of_dvd_mul_left ⟨p, by rw [hmul]; ring⟩)
      (hcop.symm.dvd_of_dvd_mul_left
        ⟨(TauCeti.RatFunc.mobiusOf a b c d).num, by rw [← hmul]; ring⟩)
  obtain ⟨k, hk, hku⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hqeq : q = (TauCeti.RatFunc.mobiusOf a b c d).denom * Polynomial.C k := by rw [hku, hu]
  have hqeval : q.eval z = c * z + d := by simp [q]
  have hpeval : p.eval z = a * z + b := by simp [p]
  refine ⟨by rw [← hqeval, hqeq, Polynomial.eval_mul, Polynomial.eval_C, mul_ne_zero_iff,
      and_iff_left hk.ne_zero], fun hczd ↦ ?_⟩
  have hden_ne : (TauCeti.RatFunc.mobiusOf a b c d).denom.eval z ≠ 0 := fun h0 ↦
    hczd (by rw [← hqeval, hqeq, Polynomial.eval_mul, h0, zero_mul])
  rw [ValueDistribution.evalRatFunc_def, div_eq_div_iff hden_ne hczd, ← hpeval, ← hqeval]
  simpa [Polynomial.eval_mul] using congrArg (Polynomial.eval z) hmul

/-- Coefficient-wise complex conjugation on `RatFunc ℂ`. -/
noncomputable def conjRatFunc (h : RatFunc ℂ) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) (h.num.map (starRingEnd ℂ)) /
    algebraMap ℂ[X] (RatFunc ℂ) (h.denom.map (starRingEnd ℂ))

/-- Definitional unfolding of `Complex.conjRatFunc`. -/
theorem conjRatFunc_def (h : RatFunc ℂ) :
    conjRatFunc h =
      algebraMap ℂ[X] (RatFunc ℂ) (h.num.map (starRingEnd ℂ)) /
        algebraMap ℂ[X] (RatFunc ℂ) (h.denom.map (starRingEnd ℂ)) := rfl

private lemma conjRatFunc_num_denom (h : RatFunc ℂ) :
    (conjRatFunc h).num = h.num.map (starRingEnd ℂ) ∧
      (conjRatFunc h).denom = h.denom.map (starRingEnd ℂ) := by
  have hmon : (h.denom.map (starRingEnd ℂ)).Monic := (RatFunc.monic_denom h).map (starRingEnd ℂ)
  have hcop : IsCoprime (h.num.map (starRingEnd ℂ)) (h.denom.map (starRingEnd ℂ)) :=
    (RatFunc.isCoprime_num_denom h).map (Polynomial.mapRingHom (starRingEnd ℂ))
  have hmul : (conjRatFunc h).num * (h.denom.map (starRingEnd ℂ)) =
      (h.num.map (starRingEnd ℂ)) * (conjRatFunc h).denom :=
    RatFunc.algebraMap_injective ℂ <| by
      simpa [map_mul] using (div_eq_div_iff
        (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (conjRatFunc h)))
        (RatFunc.algebraMap_ne_zero hmon.ne_zero)).mp
        (by rw [RatFunc.num_div_denom, conjRatFunc_def])
  have hden : (conjRatFunc h).denom = h.denom.map (starRingEnd ℂ) :=
    Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom (conjRatFunc h)) hmon <|
      associated_of_dvd_dvd
        ((RatFunc.isCoprime_num_denom (conjRatFunc h)).symm.dvd_of_dvd_mul_left
          ⟨h.num.map (starRingEnd ℂ), by rw [hmul]; ring⟩)
        (hcop.symm.dvd_of_dvd_mul_left ⟨(conjRatFunc h).num, by rw [← hmul]; ring⟩)
  exact ⟨mul_right_cancel₀ hmon.ne_zero (hden ▸ hmul), hden⟩

/-- `conjRatFunc` acts on constants by complex conjugation. -/
@[simp, grind =]
theorem conjRatFunc_C (c : ℂ) : conjRatFunc (RatFunc.C c) = RatFunc.C (conj c) := by
  simp [conjRatFunc]

/-- `conjRatFunc` fixes the indeterminate `RatFunc.X`. -/
@[simp, grind =]
theorem conjRatFunc_X : conjRatFunc RatFunc.X = RatFunc.X := by simp [conjRatFunc]

/-- `conjRatFunc` is an involution on `RatFunc ℂ`. -/
@[simp, grind =]
theorem conjRatFunc_conjRatFunc (h : RatFunc ℂ) : conjRatFunc (conjRatFunc h) = h := by
  rw [conjRatFunc_def, (conjRatFunc_num_denom h).1, (conjRatFunc_num_denom h).2,
    Polynomial.map_map, Polynomial.map_map]
  have hid : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by ext z; simp
  rw [hid, Polynomial.map_id, Polynomial.map_id, RatFunc.num_div_denom]

/-- Pointwise evaluation formula `evalRatFunc (conjRatFunc h) z = conj (evalRatFunc h (conj z))`. -/
@[simp, grind =]
theorem evalRatFunc_conjRatFunc (h : RatFunc ℂ) (z : ℂ) :
    ValueDistribution.evalRatFunc (conjRatFunc h) z =
      conj (ValueDistribution.evalRatFunc h (conj z)) := by
  rw [ValueDistribution.evalRatFunc_def, ValueDistribution.evalRatFunc_def,
    (conjRatFunc_num_denom h).1, (conjRatFunc_num_denom h).2, map_div₀]
  have hev : ∀ f : ℂ[X], (f.map (starRingEnd ℂ)).eval z = conj (f.eval (conj z)) := fun f ↦ by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum,
      Polynomial.sum_def, Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hev, hev]

/-- Coefficient conjugation preserves `RatFunc.ratDegree`. -/
@[simp, grind =]
theorem ratDegree_conjRatFunc (h : RatFunc ℂ) :
    RatFunc.ratDegree (conjRatFunc h) = RatFunc.ratDegree h := by
  rw [RatFunc.ratDegree_def, RatFunc.ratDegree_def, (conjRatFunc_num_denom h).1,
    (conjRatFunc_num_denom h).2,
    Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective,
    Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective]

/-- Coefficient conjugation on a Möbius transformation conjugates its four coefficients. -/
theorem conjRatFunc_mobiusOf {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    conjRatFunc (TauCeti.RatFunc.mobiusOf a b c d) =
      TauCeti.RatFunc.mobiusOf (conj a) (conj b) (conj c) (conj d) := by
  set p : ℂ[X] := Polynomial.C a * Polynomial.X + Polynomial.C b
  set q : ℂ[X] := Polynomial.C c * Polynomial.X + Polynomial.C d
  have hq0 : q ≠ 0 := fun h0 ↦ hdet (by
    have hc : c = 0 := by simpa [q] using congrArg (fun f : ℂ[X] ↦ f.coeff 1) h0
    have hd : d = 0 := by simpa [q] using congrArg (fun f : ℂ[X] ↦ f.coeff 0) h0
    simp [hc, hd])
  have hmul : (TauCeti.RatFunc.mobiusOf a b c d).num * q =
      p * (TauCeti.RatFunc.mobiusOf a b c d).denom :=
    RatFunc.algebraMap_injective ℂ <| by
      simpa [map_mul, TauCeti.RatFunc.mobiusOf_def, p, q] using (div_eq_div_iff
        (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (TauCeti.RatFunc.mobiusOf a b c d)))
        (RatFunc.algebraMap_ne_zero hq0)).mp (by simp [TauCeti.RatFunc.mobiusOf_def, q])
  have hmul' := congrArg (Polynomial.map (starRingEnd ℂ)) hmul
  simp only [Polynomial.map_mul] at hmul'
  have hq0' : q.map (starRingEnd ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).mpr hq0
  have hden0' : (TauCeti.RatFunc.mobiusOf a b c d).denom.map (starRingEnd ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (starRingEnd ℂ).injective).mpr (RatFunc.denom_ne_zero _)
  have hrhs : TauCeti.RatFunc.mobiusOf (conj a) (conj b) (conj c) (conj d) =
      algebraMap ℂ[X] (RatFunc ℂ) (p.map (starRingEnd ℂ)) /
        algebraMap ℂ[X] (RatFunc ℂ) (q.map (starRingEnd ℂ)) := by
    simp [TauCeti.RatFunc.mobiusOf_def, p, q]
  rw [conjRatFunc_def, hrhs, div_eq_div_iff (RatFunc.algebraMap_ne_zero hden0')
    (RatFunc.algebraMap_ne_zero hq0')]
  simpa [map_mul] using congrArg (algebraMap ℂ[X] (RatFunc ℂ)) hmul'

end EvaluationAndConjugation

/-! ### Quotients of finite Blaschke products and unit-circle characterization -/

section BlaschkeQuotients

/-- A complex function `f : ℂ → ℂ` is a quotient of finite Blaschke products if it agrees on a
codiscrete subset of `ℂ` with `blaschkeProduct u A / blaschkeProduct 1 B` for a unimodular phase
`u ∈ S¹` and unit-disc zero multisets `A, B`. -/
def IsQuotientOfFiniteBlaschkeProducts (f : ℂ → ℂ) : Prop :=
  ∃ (u : Circle) (A B : Multiset ℂ),
    IsUnitDiscBlaschkeZeros A ∧ IsUnitDiscBlaschkeZeros B ∧
      f =ᶠ[Filter.codiscrete ℂ] fun z ↦ blaschkeProduct u A z / blaschkeProduct 1 B z

/-- Definitional unfolding of `Complex.IsQuotientOfFiniteBlaschkeProducts`. -/
theorem isQuotientOfFiniteBlaschkeProducts_def (f : ℂ → ℂ) :
    IsQuotientOfFiniteBlaschkeProducts f =
      (∃ (u : Circle) (A B : Multiset ℂ),
        IsUnitDiscBlaschkeZeros A ∧ IsUnitDiscBlaschkeZeros B ∧
          f =ᶠ[Filter.codiscrete ℂ] fun z ↦ blaschkeProduct u A z / blaschkeProduct 1 B z) :=
  rfl

/-- Characterization of `Complex.IsQuotientOfFiniteBlaschkeProducts`. -/
@[simp, grind =]
theorem isQuotientOfFiniteBlaschkeProducts_iff {f : ℂ → ℂ} :
    IsQuotientOfFiniteBlaschkeProducts f ↔
      ∃ (u : Circle) (A B : Multiset ℂ),
        IsUnitDiscBlaschkeZeros A ∧ IsUnitDiscBlaschkeZeros B ∧
          f =ᶠ[Filter.codiscrete ℂ] fun z ↦ blaschkeProduct u A z / blaschkeProduct 1 B z :=
  Iff.rfl

/-- A rational function `r : RatFunc ℂ` is a Blaschke quotient if its complex evaluation is a
quotient of finite Blaschke products. -/
def IsBlaschkeQuotientRatFunc (r : RatFunc ℂ) : Prop :=
  IsQuotientOfFiniteBlaschkeProducts (ValueDistribution.evalRatFunc r)

/-- Definitional unfolding of `Complex.IsBlaschkeQuotientRatFunc`. -/
theorem isBlaschkeQuotientRatFunc_def (r : RatFunc ℂ) :
    IsBlaschkeQuotientRatFunc r =
      IsQuotientOfFiniteBlaschkeProducts (ValueDistribution.evalRatFunc r) :=
  rfl

/-- Characterization of `Complex.IsBlaschkeQuotientRatFunc`. -/
@[simp, grind =]
theorem isBlaschkeQuotientRatFunc_iff {r : RatFunc ℂ} :
    IsBlaschkeQuotientRatFunc r ↔
      IsQuotientOfFiniteBlaschkeProducts (ValueDistribution.evalRatFunc r) :=
  Iff.rfl

private lemma blaschkeProduct_ne_zero_cofinite (u : Circle) (A : Multiset ℂ) :
    ∀ᶠ z : ℂ in Filter.cofinite, blaschkeProduct u A z ≠ 0 := by
  induction A using Multiset.induction_on with
  | empty =>
    filter_upwards with z
    simp [blaschkeProduct_zero]
  | cons a s ih =>
    have h1 : ∀ᶠ z : ℂ in Filter.cofinite, z - a ≠ 0 := by
      simpa using poly_eval_ne_zero_cofinite (Polynomial.X_sub_C_ne_zero a)
    have h2 : ∀ᶠ z : ℂ in Filter.cofinite, 1 - conj a * z ≠ 0 := by
      have hp : (1 - Polynomial.C (conj a) * Polynomial.X : ℂ[X]) ≠ 0 := by
        intro h0; have := congrArg (fun f : ℂ[X] ↦ f.coeff 0) h0; simp at this
      simpa using poly_eval_ne_zero_cofinite hp
    filter_upwards [h1, h2, ih] with z hz1 hz2 hzs
    rw [blaschkeProduct_cons, blaschkeFactor_def]
    exact mul_ne_zero (div_ne_zero hz1 hz2) hzs

/-- Every unimodular constant function is a quotient of finite Blaschke products. -/
theorem isQuotientOfFiniteBlaschkeProducts_const (u : Circle) :
    IsQuotientOfFiniteBlaschkeProducts (fun _ : ℂ ↦ (u : ℂ)) :=
  ⟨u, 0, 0, isUnitDiscBlaschkeZeros_zero, isUnitDiscBlaschkeZeros_zero,
    EventuallyEq.of_eq (by ext z; simp)⟩

/-- Every finite Blaschke product with unit-disc zeros is a quotient of finite Blaschke products. -/
theorem isQuotientOfFiniteBlaschkeProducts_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    IsQuotientOfFiniteBlaschkeProducts (blaschkeProduct u A) :=
  ⟨u, A, 0, hA, isUnitDiscBlaschkeZeros_zero, EventuallyEq.of_eq (by ext z; simp)⟩

/-- Quotients of finite Blaschke products are closed under pointwise inversion. -/
theorem isQuotientOfFiniteBlaschkeProducts_inv {f : ℂ → ℂ}
    (hf : IsQuotientOfFiniteBlaschkeProducts f) :
    IsQuotientOfFiniteBlaschkeProducts (fun z ↦ (f z)⁻¹) := by
  obtain ⟨u, A, B, hA, hB, heq⟩ := hf
  refine ⟨u⁻¹, B, A, hB, hA, ?_⟩
  filter_upwards [heq, (blaschkeProduct_ne_zero_cofinite 1 A).filter_mono codiscrete_le_cofinite,
    (blaschkeProduct_ne_zero_cofinite 1 B).filter_mono codiscrete_le_cofinite] with z hz _ _
  rw [hz, inv_div, blaschkeProduct_def u, blaschkeProduct_def 1, blaschkeProduct_def u⁻¹,
    blaschkeProduct_def 1]
  simp only [Circle.coe_one, one_mul, Circle.coe_inv]
  field_simp [Circle.coe_ne_zero u]

/-- Quotients of finite Blaschke products are closed under pointwise multiplication. -/
theorem isQuotientOfFiniteBlaschkeProducts_mul {f g : ℂ → ℂ}
    (hf : IsQuotientOfFiniteBlaschkeProducts f) (hg : IsQuotientOfFiniteBlaschkeProducts g) :
    IsQuotientOfFiniteBlaschkeProducts (fun z ↦ f z * g z) := by
  obtain ⟨u₁, A₁, B₁, hA₁, hB₁, hf_eq⟩ := hf
  obtain ⟨u₂, A₂, B₂, hA₂, hB₂, hg_eq⟩ := hg
  refine ⟨u₁ * u₂, A₁ + A₂, B₁ + B₂, isUnitDiscBlaschkeZeros_add.mpr ⟨hA₁, hA₂⟩,
    isUnitDiscBlaschkeZeros_add.mpr ⟨hB₁, hB₂⟩, ?_⟩
  filter_upwards [hf_eq, hg_eq] with z h1 h2
  rw [h1, h2, div_mul_div_comm, blaschkeProduct_mul_blaschkeProduct,
    blaschkeProduct_mul_blaschkeProduct, mul_one]

/-- Quotients of finite Blaschke products are closed under pointwise division. -/
theorem isQuotientOfFiniteBlaschkeProducts_div {f g : ℂ → ℂ}
    (hf : IsQuotientOfFiniteBlaschkeProducts f) (hg : IsQuotientOfFiniteBlaschkeProducts g) :
    IsQuotientOfFiniteBlaschkeProducts (fun z ↦ f z / g z) := by
  simpa only [div_eq_mul_inv] using
    isQuotientOfFiniteBlaschkeProducts_mul hf (isQuotientOfFiniteBlaschkeProducts_inv hg)

private noncomputable def polyLinearProd (A : Multiset ℂ) : ℂ[X] :=
  (A.map fun a ↦ Polynomial.X - Polynomial.C a).prod

private noncomputable def polyReflProd (A : Multiset ℂ) : ℂ[X] :=
  (A.map fun a ↦ 1 - Polynomial.C (conj a) * Polynomial.X).prod

private lemma eval_polyLinearProd (A : Multiset ℂ) (z : ℂ) :
    (polyLinearProd A).eval z = (A.map fun a ↦ z - a).prod := by
  simp [polyLinearProd, Polynomial.eval_multiset_prod, Multiset.map_map]

private lemma eval_polyReflProd (A : Multiset ℂ) (z : ℂ) :
    (polyReflProd A).eval z = (A.map fun a ↦ 1 - conj a * z).prod := by
  simp [polyReflProd, Polynomial.eval_multiset_prod, Multiset.map_map]

private lemma eval_polyLinearProd_div_polyReflProd (u : Circle) (A : Multiset ℂ) (z : ℂ) :
    (u : ℂ) * (polyLinearProd A).eval z / (polyReflProd A).eval z = blaschkeProduct u A z := by
  induction A using Multiset.induction_on with
  | empty => simp [polyLinearProd, polyReflProd]
  | cons a s ih =>
    rw [blaschkeProduct_cons, ← ih, blaschkeFactor_def]
    simp only [polyLinearProd, polyReflProd, Multiset.map_cons, Multiset.prod_cons,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one]
    rw [← div_mul_div_comm]; ring

private lemma polyLinearProd_ne_zero (A : Multiset ℂ) : polyLinearProd A ≠ 0 :=
  Multiset.prod_ne_zero fun h ↦ by
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp h
    exact Polynomial.X_sub_C_ne_zero a ha

private lemma polyReflProd_ne_zero (A : Multiset ℂ) : polyReflProd A ≠ 0 :=
  Multiset.prod_ne_zero fun h ↦ by
    obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp h
    have := congrArg (fun f : ℂ[X] ↦ f.coeff 0) ha
    simp at this

private lemma eval_polyLinearProd_ne_zero_of_norm_eq_one {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : ‖z‖ = 1) :
    (polyLinearProd A).eval z ≠ 0 := by
  rw [eval_polyLinearProd]
  intro h0
  obtain ⟨a, ha, hza⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
  have : ‖z‖ = ‖a‖ := congrArg norm (sub_eq_zero.mp hza)
  linarith [hA a ha]

private lemma eval_polyReflProd_ne_zero_of_norm_eq_one {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : ‖z‖ = 1) :
    (polyReflProd A).eval z ≠ 0 := by
  rw [eval_polyReflProd]
  intro h0
  obtain ⟨a, ha, hza⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
  exact one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA ha
    (mem_closedBall_zero_iff.mpr hz.le) hza

private lemma blaschkeQuotient_eq_poly_div (u : Circle) (A B : Multiset ℂ) :
    ∀ᶠ z : ℂ in Filter.cofinite,
      blaschkeProduct u A z / blaschkeProduct 1 B z =
        (Polynomial.C (u : ℂ) * polyLinearProd A * polyReflProd B).eval z /
          (polyLinearProd B * polyReflProd A).eval z := by
  filter_upwards [poly_eval_ne_zero_cofinite (polyReflProd_ne_zero A),
    poly_eval_ne_zero_cofinite (polyReflProd_ne_zero B)] with z hA hB
  rw [← eval_polyLinearProd_div_polyReflProd u A z, ← eval_polyLinearProd_div_polyReflProd 1 B z]
  simp only [Circle.coe_one, one_mul, Polynomial.eval_mul, Polynomial.eval_C]
  field_simp [hA, hB]

/-- Every Blaschke quotient `r : RatFunc ℂ` has no poles on the unit circle and maps every point
of the unit circle to the unit circle. -/
theorem norm_evalRatFunc_eq_one_of_isBlaschkeQuotientRatFunc {r : RatFunc ℂ}
    (hr : IsBlaschkeQuotientRatFunc r) {z : ℂ} (hz : ‖z‖ = 1) :
    r.denom.eval z ≠ 0 ∧ ‖ValueDistribution.evalRatFunc r z‖ = 1 := by
  obtain ⟨u, A, B, hA, hB, heq⟩ := hr
  set P : ℂ[X] := Polynomial.C (u : ℂ) * polyLinearProd A * polyReflProd B
  set Q : ℂ[X] := polyLinearProd B * polyReflProd A
  have hQ0 : Q ≠ 0 := mul_ne_zero (polyLinearProd_ne_zero B) (polyReflProd_ne_zero A)
  set r₀ : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q
  have hr_eq : r = r₀ := ValueDistribution.evalRatFunc_injective_codiscrete <| by
    filter_upwards [heq, (blaschkeQuotient_eq_poly_div u A B).filter_mono codiscrete_le_cofinite,
      (evalRatFunc_eq_div_eventuallyEq_cofinite hQ0 (r := r₀) rfl).filter_mono
        codiscrete_le_cofinite] with w h1 h2 h3
    rw [h1, h2, h3]
  have hmul : r.num * Q = P * r.denom := RatFunc.algebraMap_injective ℂ <| by
    simpa [map_mul] using (div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r))
      (RatFunc.algebraMap_ne_zero hQ0)).mp (by rw [RatFunc.num_div_denom, hr_eq])
  have hdvd : r.denom ∣ Q :=
    (RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_left ⟨P, by rw [hmul]; ring⟩
  have hRA : (polyReflProd A).eval z ≠ 0 := eval_polyReflProd_ne_zero_of_norm_eq_one hA hz
  have hRB : (polyReflProd B).eval z ≠ 0 := eval_polyReflProd_ne_zero_of_norm_eq_one hB hz
  have hQeval : Q.eval z ≠ 0 := by
    rw [Polynomial.eval_mul]
    exact mul_ne_zero (eval_polyLinearProd_ne_zero_of_norm_eq_one hB hz) hRA
  have hden_ne : r.denom.eval z ≠ 0 := fun h0 ↦ hQeval (by
    obtain ⟨k, hk⟩ := hdvd; rw [hk, Polynomial.eval_mul, h0, zero_mul])
  have hval : ValueDistribution.evalRatFunc r z =
      blaschkeProduct u A z / blaschkeProduct 1 B z := by
    have hPQ : ValueDistribution.evalRatFunc r z = P.eval z / Q.eval z := by
      rw [ValueDistribution.evalRatFunc_def, div_eq_div_iff hden_ne hQeval]
      simpa [Polynomial.eval_mul] using congrArg (Polynomial.eval z) hmul
    rw [hPQ, ← eval_polyLinearProd_div_polyReflProd u A z,
      ← eval_polyLinearProd_div_polyReflProd 1 B z]
    simp only [P, Q, Circle.coe_one, one_mul, Polynomial.eval_mul, Polynomial.eval_C]
    field_simp [hRA, hRB]
  refine ⟨hden_ne, ?_⟩
  rw [hval, norm_div, norm_blaschkeProduct_eq_one u hA (mem_sphere_zero_iff_norm.mpr hz),
    norm_blaschkeProduct_eq_one 1 hB (mem_sphere_zero_iff_norm.mpr hz), div_one]

/-- Every unimodular constant rational function is a Blaschke quotient. -/
theorem isBlaschkeQuotientRatFunc_C {c : ℂ} (hc : ‖c‖ = 1) :
    IsBlaschkeQuotientRatFunc (RatFunc.C c) := by
  let u : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩
  refine ⟨u, 0, 0, isUnitDiscBlaschkeZeros_zero, isUnitDiscBlaschkeZeros_zero,
    EventuallyEq.of_eq (funext fun z ↦ by
      rw [ValueDistribution.evalRatFunc_C, blaschkeProduct_zero, blaschkeProduct_zero,
        Circle.coe_one, div_one])⟩

/-- The indeterminate `RatFunc.X` is a Blaschke quotient. -/
theorem isBlaschkeQuotientRatFunc_X : IsBlaschkeQuotientRatFunc RatFunc.X :=
  ⟨1, {0}, 0, isUnitDiscBlaschkeZeros_singleton.mpr (by norm_num), isUnitDiscBlaschkeZeros_zero,
    EventuallyEq.of_eq (by ext z; simp [blaschkeProduct_singleton])⟩

/-- Blaschke quotient rational functions are closed under inversion. -/
theorem isBlaschkeQuotientRatFunc_inv {r : RatFunc ℂ} (hr : IsBlaschkeQuotientRatFunc r) :
    IsBlaschkeQuotientRatFunc r⁻¹ := by
  obtain ⟨u, A, B, hA, hB, heq⟩ := isQuotientOfFiniteBlaschkeProducts_inv hr
  exact ⟨u, A, B, hA, hB, (ValueDistribution.evalRatFunc_inv_eventuallyEq r).trans heq⟩

/-- Blaschke quotient rational functions are closed under multiplication. -/
theorem isBlaschkeQuotientRatFunc_mul {r₁ r₂ : RatFunc ℂ}
    (h₁ : IsBlaschkeQuotientRatFunc r₁) (h₂ : IsBlaschkeQuotientRatFunc r₂) :
    IsBlaschkeQuotientRatFunc (r₁ * r₂) := by
  obtain ⟨u, A, B, hA, hB, heq⟩ := isQuotientOfFiniteBlaschkeProducts_mul h₁ h₂
  exact ⟨u, A, B, hA, hB, (ValueDistribution.evalRatFunc_mul_eventuallyEq r₁ r₂).trans heq⟩

/-- Blaschke quotient rational functions are closed under division. -/
theorem isBlaschkeQuotientRatFunc_div {r₁ r₂ : RatFunc ℂ}
    (h₁ : IsBlaschkeQuotientRatFunc r₁) (h₂ : IsBlaschkeQuotientRatFunc r₂) :
    IsBlaschkeQuotientRatFunc (r₁ / r₂) := by
  rw [div_eq_mul_inv]
  exact isBlaschkeQuotientRatFunc_mul h₁ (isBlaschkeQuotientRatFunc_inv h₂)

private noncomputable def conjRecip (N : ℕ) (f : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (N + 1), Polynomial.monomial (N - i) (conj (f.coeff i))

private lemma eval_conjRecip {N : ℕ} {f : ℂ[X]} (hf : f.natDegree ≤ N) {z : ℂ} (hz : z ≠ 0) :
    (conjRecip N f).eval z = z ^ N * conj (f.eval (conj z)⁻¹) := by
  have hsum : (conjRecip N f).eval z =
      ∑ i ∈ Finset.range (N + 1), (Polynomial.monomial (N - i) (conj (f.coeff i))).eval z :=
    map_sum (Polynomial.evalRingHom z) _ _
  rw [hsum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp only [Polynomial.eval_monomial, map_mul, map_pow, map_inv₀, starRingEnd_self_apply, inv_pow]
  rw [mul_left_comm, ← mul_assoc, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero i hz)]
  have : z ^ (N - i) * z ^ i = z ^ N := by rw [← pow_add, Nat.sub_add_cancel hiN]
  linear_combination conj (f.coeff i) * this

private lemma poly_eq_C_leadingCoeff_mul_polyLinearProd (f : ℂ[X]) :
    f = Polynomial.C f.leadingCoeff * polyLinearProd f.roots :=
  (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.splits f).natDegree_eq_card_roots.symm).symm

private lemma conjRecip_eq_prod {N : ℕ} {f : ℂ[X]} (hf : f.natDegree ≤ N) :
    conjRecip N f =
      Polynomial.X ^ (N - f.natDegree) * Polynomial.C (conj f.leadingCoeff) *
        polyReflProd f.roots := by
  have hdiff_eval : ∀ z : ℂ, z ≠ 0 →
      (conjRecip N f).eval z =
        (Polynomial.X ^ (N - f.natDegree) * Polynomial.C (conj f.leadingCoeff) *
          polyReflProd f.roots).eval z := fun z hz ↦ by
    rw [eval_conjRecip hf hz]
    have hf_eval : f.eval (conj z)⁻¹ =
        f.leadingCoeff * (f.roots.map fun a ↦ (conj z)⁻¹ - a).prod := by
      conv_lhs => rw [poly_eq_C_leadingCoeff_mul_polyLinearProd f]
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_polyLinearProd]
    rw [hf_eval, map_mul, map_multiset_prod, Multiset.map_map, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      eval_polyReflProd]
    have hprod : ∀ s : Multiset ℂ,
        z ^ s.card * (s.map ((starRingEnd ℂ) ∘ fun a ↦ (conj z)⁻¹ - a)).prod =
          (s.map fun a ↦ 1 - conj a * z).prod := fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        have hstep : z * ((starRingEnd ℂ) ((conj z)⁻¹ - a)) = 1 - conj a * z := by
          simp only [map_sub, map_inv₀, starRingEnd_self_apply]; field_simp [hz]
        rw [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons,
          Multiset.map_cons, Multiset.prod_cons, ← ih, ← hstep, Function.comp_apply]; ring
    have hcard : f.roots.card = f.natDegree := (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
    have hpow : z ^ N = z ^ (N - f.natDegree) * z ^ f.natDegree := by
      rw [← pow_add, Nat.sub_add_cancel hf]
    rw [hpow, ← hcard, ← hprod f.roots]; ring
  by_contra hne
  have hsub := sub_ne_zero.mpr hne
  obtain ⟨z, hz0, hzr⟩ := ((Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).sdiff
    (finite_poly_roots_complex hsub)).nonempty
  exact hzr (by simpa [sub_eq_zero] using hdiff_eval z hz0.2)

private lemma conjRecip_ne_zero {N : ℕ} {f : ℂ[X]} (hf0 : f ≠ 0) (hf : f.natDegree ≤ N) :
    conjRecip N f ≠ 0 := by
  rw [conjRecip_eq_prod hf]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
    (Polynomial.C_ne_zero.mpr ((map_ne_zero (starRingEnd ℂ)).mpr
      (Polynomial.leadingCoeff_ne_zero.mpr hf0)))) (polyReflProd_ne_zero f.roots)

private lemma rootMultiplicity_conjRecip {N : ℕ} {f : ℂ[X]} (hf0 : f ≠ 0) (hf : f.natDegree ≤ N)
    {γ : ℂ} (hγ : γ ≠ 0) :
    (conjRecip N f).rootMultiplicity γ = f.roots.count (conj γ)⁻¹ := by
  classical
  rw [conjRecip_eq_prod hf]
  have h1 : Polynomial.X ^ (N - f.natDegree) * Polynomial.C (conj f.leadingCoeff) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Polynomial.C_ne_zero.mpr ((map_ne_zero (starRingEnd ℂ)).mpr
        (Polynomial.leadingCoeff_ne_zero.mpr hf0)))
  have hrm1 : (Polynomial.X ^ (N - f.natDegree) *
      Polynomial.C (conj f.leadingCoeff)).rootMultiplicity γ = 0 :=
    Polynomial.rootMultiplicity_eq_zero
      (by simp [Polynomial.IsRoot, hγ, Polynomial.leadingCoeff_ne_zero.mpr hf0])
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero h1 (polyReflProd_ne_zero f.roots)),
    hrm1, zero_add]
  clear h1 hrm1 hf hf0
  induction f.roots using Multiset.induction_on with
  | empty => simp [polyReflProd]
  | cons a s ih =>
    have hfac : (1 - Polynomial.C (conj a) * Polynomial.X : ℂ[X]) ≠ 0 := by
      intro h0; have := congrArg (fun g : ℂ[X] ↦ g.coeff 0) h0; simp at this
    rw [polyReflProd, Multiset.map_cons, Multiset.prod_cons, ← polyReflProd,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hfac (polyReflProd_ne_zero s)),
      ih, Multiset.count_cons, add_comm]
    congr 1
    by_cases ha : a = 0
    · subst ha
      have hne : (conj γ)⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hγ)
      simp [hne]
    · have hca : conj a ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr ha
      have hlin : (1 - Polynomial.C (conj a) * Polynomial.X : ℂ[X]) =
          Polynomial.C (-conj a) * (Polynomial.X - Polynomial.C (conj a)⁻¹) := by
        simp only [mul_sub, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ hca, map_neg, map_one]
        ring
      rw [hlin, Polynomial.rootMultiplicity_mul (mul_ne_zero
        (Polynomial.C_ne_zero.mpr (neg_ne_zero.mpr hca)) (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.rootMultiplicity_C, zero_add, Polynomial.rootMultiplicity_X_sub_C]
      have heq_iff : γ = (conj a)⁻¹ ↔ (conj γ)⁻¹ = a :=
        ⟨fun h ↦ by rw [h]; simp, fun h ↦ by rw [← h]; simp⟩
      by_cases h1 : γ = (conj a)⁻¹
      · simp [h1]
      · simp [h1, mt heq_iff.mpr h1]

private lemma count_map_invConj (M : Multiset ℂ) (γ : ℂ) :
    (M.map fun x ↦ (conj x)⁻¹).count γ = M.count (conj γ)⁻¹ := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]
    have hiff : γ = (conj a)⁻¹ ↔ (conj γ)⁻¹ = a :=
      ⟨fun h ↦ by rw [h]; simp, fun h ↦ by rw [← h]; simp⟩
    simp [hiff]

private lemma prod_refl_of_inv_conj_roots (M : Multiset ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧
      polyLinearProd ((M.filter (· ≠ 0)).map fun b ↦ (conj b)⁻¹) =
        Polynomial.C c * polyReflProd M := by
  classical
  induction M using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp [polyLinearProd, polyReflProd]⟩
  | cons b s ih =>
    obtain ⟨c, hc0, hcs⟩ := ih
    by_cases hb : b = 0
    · subst hb
      refine ⟨c, hc0, ?_⟩
      rw [Multiset.filter_cons_of_neg (p := fun x : ℂ ↦ x ≠ 0) s (by simp), polyReflProd,
        Multiset.map_cons, Multiset.prod_cons, ← polyReflProd]
      simpa using hcs
    · have hcb : conj b ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hb
      refine ⟨(-conj b)⁻¹ * c, mul_ne_zero (inv_ne_zero (neg_ne_zero.mpr hcb)) hc0, ?_⟩
      rw [Multiset.filter_cons_of_pos (p := fun x : ℂ ↦ x ≠ 0) s hb, Multiset.map_cons]
      have hstep : Polynomial.X - Polynomial.C (conj b)⁻¹ =
          Polynomial.C (-conj b)⁻¹ * (1 - Polynomial.C (conj b) * Polynomial.X) := by
        simp only [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, inv_neg, neg_mul,
          inv_mul_cancel₀ hcb, map_neg, map_one, one_mul]
        ring
      rw [polyLinearProd, Multiset.map_cons, Multiset.prod_cons, ← polyLinearProd,
        polyReflProd, Multiset.map_cons, Multiset.prod_cons, ← polyReflProd,
        hstep, hcs, map_mul]
      ring

private lemma split_roots_off_unitCircle (M : Multiset ℂ) (hno : ∀ α : ℂ, ‖α‖ = 1 → α ∉ M) :
    M = M.filter (fun α ↦ ‖α‖ < 1) + M.filter (fun α ↦ 1 < ‖α‖) := by
  classical
  ext α
  rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter]
  rcases lt_trichotomy ‖α‖ 1 with hlt | heq | hgt
  · simp [hlt, hlt.not_gt]
  · simp [heq, Multiset.count_eq_zero.mpr (hno α heq)]
  · simp [hgt, hgt.not_gt]

private lemma filter_gt_one_eq_map_invConj (M₁ M₂ : Multiset ℂ)
    (hcnt : ∀ γ : ℂ, γ ≠ 0 → M₁.count γ = M₂.count (conj γ)⁻¹) :
    M₁.filter (fun α ↦ 1 < ‖α‖) =
      ((M₂.filter (fun β ↦ ‖β‖ < 1)).filter (· ≠ 0)).map fun x ↦ (conj x)⁻¹ := by
  classical
  ext γ
  rw [count_map_invConj, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
  by_cases hγ : 1 < ‖γ‖
  · have hγ0 : γ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hinv0 : (conj γ)⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hγ0)
    have hinv_lt : ‖(conj γ)⁻¹‖ < 1 := by
      rw [norm_inv, Complex.norm_conj]; exact inv_lt_one_of_one_lt₀ hγ
    rw [ite_eq_left hγ, ite_eq_left hinv0, ite_eq_left hinv_lt]
    exact hcnt γ hγ0
  · rw [ite_eq_right hγ]
    by_cases hγ0 : γ = 0
    · subst hγ0; simp
    · have hinv_ge : ¬ ‖(conj γ)⁻¹‖ < 1 := by
        rw [norm_inv, Complex.norm_conj, not_lt]
        exact (one_le_inv₀ (norm_pos_iff.mpr hγ0)).mpr (not_lt.mp hγ)
      rw [ite_eq_right hinv_ge, ite_self]

private lemma poly_factor_of_unitCircle_split (f : ℂ[X]) (A B : Multiset ℂ)
    (hsplit : f.roots = A + ((B.filter (· ≠ 0)).map fun x ↦ (conj x)⁻¹)) :
    ∃ c : ℂ, c ≠ 0 ∧ f = Polynomial.C (f.leadingCoeff * c) * polyLinearProd A * polyReflProd B := by
  obtain ⟨c, hc0, hc⟩ := prod_refl_of_inv_conj_roots B
  refine ⟨c, hc0, ?_⟩
  have h1 := poly_eq_C_leadingCoeff_mul_polyLinearProd f
  rw [hsplit, polyLinearProd, Multiset.map_add, Multiset.prod_add, ← polyLinearProd,
    ← polyLinearProd, hc] at h1
  conv_lhs => rw [h1]
  rw [map_mul]; ring

private lemma poly_conjRecip_eq_of_infinite_unitCircle {r : RatFunc ℂ}
    (hinf : {z : ℂ | ‖z‖ = 1 ∧ ‖ValueDistribution.evalRatFunc r z‖ = 1}.Infinite) :
    r.num * conjRecip (max r.num.natDegree r.denom.natDegree) r.num =
      r.denom * conjRecip (max r.num.natDegree r.denom.natDegree) r.denom := by
  set N : ℕ := max r.num.natDegree r.denom.natDegree
  by_contra hne
  have hsub : r.num * conjRecip N r.num - r.denom * conjRecip N r.denom ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨z, ⟨hz1, hrz1⟩, hz_ne⟩ := (hinf.sdiff (finite_poly_roots_complex hsub)).nonempty
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz1 ▸ one_ne_zero)
  have hqez : r.denom.eval z ≠ 0 := fun h0 ↦ by
    rw [ValueDistribution.evalRatFunc_def] at hrz1; simp [h0] at hrz1
  have hpeq : ‖r.num.eval z‖ = ‖r.denom.eval z‖ :=
    (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hqez)).mp (by
      rwa [ValueDistribution.evalRatFunc_def, norm_div] at hrz1)
  have hmul_conj : r.num.eval z * conj (r.num.eval z) = r.denom.eval z * conj (r.denom.eval z) := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      hpeq]
  have hinvz : (conj z)⁻¹ = z :=
    inv_eq_of_mul_eq_one_right (by rw [Complex.conj_mul', hz1]; norm_num)
  have hpN : r.num.natDegree ≤ N := le_max_left _ _
  have hqN : r.denom.natDegree ≤ N := le_max_right _ _
  apply hz_ne
  simp only [Set.mem_ofPred_eq, Polynomial.eval_sub, Polynomial.eval_mul,
    eval_conjRecip hpN hz0, eval_conjRecip hqN hz0, hinvz, sub_eq_zero]
  linear_combination z ^ N * hmul_conj

/-- **Fundamental characterization of Blaschke quotients**: if a complex rational function `r`
satisfies `‖evalRatFunc r z‖ = 1` at infinitely many points `z` on the unit circle, then `r` is a
quotient of finite Blaschke products. -/
theorem isBlaschkeQuotientRatFunc_of_infinite_unitCircle {r : RatFunc ℂ}
    (hinf : {z : ℂ | ‖z‖ = 1 ∧ ‖ValueDistribution.evalRatFunc r z‖ = 1}.Infinite) :
    IsBlaschkeQuotientRatFunc r := by
  classical
  set p : ℂ[X] := r.num; set q : ℂ[X] := r.denom; set N : ℕ := max p.natDegree q.natDegree
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero r
  have hp0 : p ≠ 0 := fun h0 ↦ by
    obtain ⟨z, _, hz1⟩ := hinf.nonempty
    rw [ValueDistribution.evalRatFunc_def] at hz1; simp [p, h0] at hz1
  have hcop : IsCoprime p q := RatFunc.isCoprime_num_denom r
  have hpN : p.natDegree ≤ N := le_max_left _ _
  have hqN : q.natDegree ≤ N := le_max_right _ _
  have hpoly_eq : p * conjRecip N p = q * conjRecip N q :=
    poly_conjRecip_eq_of_infinite_unitCircle hinf
  have hp_dvd : p ∣ conjRecip N q := hcop.dvd_of_dvd_mul_left ⟨conjRecip N p, by rw [hpoly_eq]⟩
  have hq_dvd : q ∣ conjRecip N p := hcop.symm.dvd_of_dvd_mul_left ⟨conjRecip N q, by rw [hpoly_eq]⟩
  have hcount_eq : ∀ γ : ℂ, γ ≠ 0 → p.roots.count γ = q.roots.count (conj γ)⁻¹ := fun γ hγ ↦ by
    have hγ' : (conj γ)⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hγ)
    refine le_antisymm ?_ ?_
    · rw [Polynomial.count_roots, ← rootMultiplicity_conjRecip hq0 hqN hγ]
      exact Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd (conjRecip_ne_zero hq0 hqN)
        hp_dvd γ
    · rw [Polynomial.count_roots]
      have h := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd (conjRecip_ne_zero hp0 hpN)
        hq_dvd (conj γ)⁻¹
      rwa [rootMultiplicity_conjRecip hp0 hpN hγ', map_inv₀, starRingEnd_self_apply, inv_inv] at h
  have hno_unit : ∀ α : ℂ, ‖α‖ = 1 → α ∉ p.roots ∧ α ∉ q.roots := fun α hα ↦ by
    have hinvα : (conj α)⁻¹ = α :=
      inv_eq_of_mul_eq_one_right (by rw [Complex.conj_mul', hα]; norm_num)
    have heq : p.roots.count α = q.roots.count α := by
      simpa [hinvα] using hcount_eq α (norm_ne_zero_iff.mp (hα ▸ one_ne_zero))
    have hnot_both : ¬ (α ∈ p.roots ∧ α ∈ q.roots) := by
      rintro ⟨hpα, hqα⟩
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (hcop.isUnit_of_dvd'
        (Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hp0).mp hpα))
        (Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hq0).mp hqα)))
      simp at hdeg
    exact ⟨fun hpα ↦ hnot_both ⟨hpα, Multiset.count_pos.mp (heq ▸ Multiset.count_pos.mpr hpα)⟩,
      fun hqα ↦ hnot_both ⟨Multiset.count_pos.mp (heq.symm ▸ Multiset.count_pos.mpr hqα), hqα⟩⟩
  set A : Multiset ℂ := p.roots.filter (fun α ↦ ‖α‖ < 1)
  set B : Multiset ℂ := q.roots.filter (fun β ↦ ‖β‖ < 1)
  have hA_zeros : IsUnitDiscBlaschkeZeros A := fun a ha ↦ (Multiset.mem_filter.mp ha).2
  have hB_zeros : IsUnitDiscBlaschkeZeros B := fun b hb ↦ (Multiset.mem_filter.mp hb).2
  have hp_split : p.roots = A + ((B.filter (· ≠ 0)).map fun x ↦ (conj x)⁻¹) :=
    (split_roots_off_unitCircle p.roots fun α hα ↦ (hno_unit α hα).1).trans
      (congrArg (A + ·) (filter_gt_one_eq_map_invConj p.roots q.roots hcount_eq))
  have hq_split : q.roots = B + ((A.filter (· ≠ 0)).map fun x ↦ (conj x)⁻¹) :=
    (split_roots_off_unitCircle q.roots fun β hβ ↦ (hno_unit β hβ).2).trans
      (congrArg (B + ·) (filter_gt_one_eq_map_invConj q.roots p.roots fun γ hγ ↦ by
        have hγ' : (conj γ)⁻¹ ≠ 0 := inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hγ)
        simpa using (hcount_eq (conj γ)⁻¹ hγ').symm))
  obtain ⟨c₁, _, hp_fac⟩ := poly_factor_of_unitCircle_split p A B hp_split
  obtain ⟨c₂, hc₂0, hq_fac⟩ := poly_factor_of_unitCircle_split q B A hq_split
  set c : ℂ := (p.leadingCoeff * c₁) / (q.leadingCoeff * c₂)
  have hqc₂_ne : q.leadingCoeff * c₂ ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0) hc₂0
  have heval_eq : ∀ z : ℂ, (polyReflProd A).eval z ≠ 0 → (polyReflProd B).eval z ≠ 0 →
      ValueDistribution.evalRatFunc r z = c * (blaschkeProduct 1 A z / blaschkeProduct 1 B z) := by
    intro z hRA hRB
    rw [ValueDistribution.evalRatFunc_def, ← eval_polyLinearProd_div_polyReflProd 1 A z,
      ← eval_polyLinearProd_div_polyReflProd 1 B z]
    change p.eval z / q.eval z = _
    rw [hp_fac, hq_fac]
    simp only [c, Circle.coe_one, one_mul, Polynomial.eval_mul, Polynomial.eval_C]
    field_simp [hqc₂_ne, hRA, hRB]
  obtain ⟨z₀, hz₀_norm, hrz₀_norm⟩ := hinf.nonempty
  have hc_norm : ‖c‖ = 1 := by
    rw [heval_eq z₀ (eval_polyReflProd_ne_zero_of_norm_eq_one hA_zeros hz₀_norm)
        (eval_polyReflProd_ne_zero_of_norm_eq_one hB_zeros hz₀_norm), norm_mul,
      norm_div (blaschkeProduct 1 A z₀),
      norm_blaschkeProduct_eq_one 1 hA_zeros (mem_sphere_zero_iff_norm.mpr hz₀_norm),
      norm_blaschkeProduct_eq_one 1 hB_zeros (mem_sphere_zero_iff_norm.mpr hz₀_norm),
      div_one, mul_one] at hrz₀_norm
    exact hrz₀_norm
  let u : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc_norm⟩
  refine ⟨u, A, B, hA_zeros, hB_zeros, Filter.EventuallyEq.filter_mono ?_ codiscrete_le_cofinite⟩
  filter_upwards [poly_eval_ne_zero_cofinite (polyReflProd_ne_zero A),
    poly_eval_ne_zero_cofinite (polyReflProd_ne_zero B)] with z hRA hRB
  rw [heval_eq z hRA hRB, blaschkeProduct_def u, blaschkeProduct_def 1]
  simp only [u, Circle.coe_one, one_mul, mul_div_assoc]

private lemma infinite_unitCircle : (Metric.sphere (0 : ℂ) 1).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ((n : ℂ) - Complex.I) / ((n : ℂ) + Complex.I)) ?_ ?_
  · intro m n h
    have hm : (m : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this
    have hn : (n : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this
    rw [div_eq_div_iff hm hn] at h
    have hdiff : (2 * Complex.I) * ((m : ℂ) - (n : ℂ)) = 0 := by linear_combination h
    exact Nat.cast_injective (sub_eq_zero.mp
      ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)))
  · intro n
    have hn : (n : ℂ) - Complex.I ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this
    have hconj : conj ((n : ℂ) - Complex.I) = (n : ℂ) + Complex.I := by simp [sub_eq_add_neg]
    rw [mem_sphere_zero_iff_norm, norm_div, ← hconj, Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr hn)]

/-- Blaschke quotient rational functions are closed under rational composition. -/
theorem isBlaschkeQuotientRatFunc_comp {b q : RatFunc ℂ}
    (hb : IsBlaschkeQuotientRatFunc b) (hq : IsBlaschkeQuotientRatFunc q) :
    IsBlaschkeQuotientRatFunc (RatFunc.ratComp b q) := by
  refine isBlaschkeQuotientRatFunc_of_infinite_unitCircle ?_
  have hbad : {z : ℂ | ValueDistribution.evalRatFunc (RatFunc.ratComp b q) z ≠
      ValueDistribution.evalRatFunc b (ValueDistribution.evalRatFunc q z)}.Finite :=
    evalRatFunc_ratComp_eventuallyEq_cofinite b q
  refine (infinite_unitCircle.sdiff hbad).mono fun z hz ↦ ?_
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz.1
  have heq : ValueDistribution.evalRatFunc (RatFunc.ratComp b q) z =
      ValueDistribution.evalRatFunc b (ValueDistribution.evalRatFunc q z) := not_not.mp hz.2
  refine ⟨hz1, ?_⟩
  rw [heq]
  exact (norm_evalRatFunc_eq_one_of_isBlaschkeQuotientRatFunc hb
    (norm_evalRatFunc_eq_one_of_isBlaschkeQuotientRatFunc hq hz1).2).2

/-- Composing a Blaschke quotient on the right with a Möbius transformation preserving infinitely
many points of the unit circle yields a Blaschke quotient. -/
theorem isBlaschkeQuotientRatFunc_comp_of_unitCircle_mobius {b q : RatFunc ℂ}
    (hb : IsBlaschkeQuotientRatFunc b)
    (hq : {z : ℂ | ‖z‖ = 1 ∧ ‖ValueDistribution.evalRatFunc q z‖ = 1}.Infinite) :
    IsBlaschkeQuotientRatFunc (RatFunc.ratComp b q) :=
  isBlaschkeQuotientRatFunc_comp hb (isBlaschkeQuotientRatFunc_of_infinite_unitCircle hq)

private lemma isQuotientOfFiniteBlaschkeProducts_comp_degOne {f : ℂ → ℂ} {u : Circle}
    {A B : Multiset ℂ} (hA : IsUnitDiscBlaschkeZeros A) (hB : IsUnitDiscBlaschkeZeros B)
    (hf : f =ᶠ[Filter.cofinite] fun z ↦ blaschkeProduct u A z / blaschkeProduct 1 B z)
    (q : RatFunc ℂ) (hq_bl : IsBlaschkeQuotientRatFunc q)
    (hq_deg : RatFunc.ratDegree q ≠ 0) (g : ℂ → ℂ)
    (hg : g =ᶠ[Filter.cofinite] ValueDistribution.evalRatFunc q) :
    IsQuotientOfFiniteBlaschkeProducts (f ∘ g) := by
  set P : ℂ[X] := Polynomial.C (u : ℂ) * polyLinearProd A * polyReflProd B
  set Q : ℂ[X] := polyLinearProd B * polyReflProd A
  have hQ0 : Q ≠ 0 := mul_ne_zero (polyLinearProd_ne_zero B) (polyReflProd_ne_zero A)
  set r : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q
  have hr_ev : ValueDistribution.evalRatFunc r =ᶠ[Filter.cofinite] f := by
    filter_upwards [evalRatFunc_eq_div_eventuallyEq_cofinite hQ0 (r := r) rfl,
      blaschkeQuotient_eq_poly_div u A B, hf] with z h1 h2 h3
    rw [h1, ← h2, h3]
  have hr_bl : IsBlaschkeQuotientRatFunc r :=
    ⟨u, A, B, hA, hB, (hr_ev.trans hf).filter_mono codiscrete_le_cofinite⟩
  obtain ⟨u', A', B', hA', hB', hcomp_eq⟩ := isBlaschkeQuotientRatFunc_comp hr_bl hq_bl
  refine ⟨u', A', B', hA', hB', ?_⟩
  have hfib : ∀ w : ℂ, {z : ℂ | ValueDistribution.evalRatFunc q z = w}.Finite := fun w ↦ by
    have hpoly : q.num - Polynomial.C w * q.denom ≠ 0 := fun h0 ↦ hq_deg <|
      (RatFunc.ratDegree_eq_zero_iff q).mpr ⟨w, by
        rw [← RatFunc.num_div_denom q, sub_eq_zero.mp h0, map_mul, RatFunc.algebraMap_C,
          mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero q))]⟩
    refine ((finite_poly_roots_complex (RatFunc.denom_ne_zero q)).union
      (finite_poly_roots_complex hpoly)).subset fun z hz ↦ ?_
    by_cases hd : q.denom.eval z = 0
    · exact Or.inl hd
    · right
      change (q.num - Polynomial.C w * q.denom).eval z = 0
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, sub_eq_zero]
      exact (div_eq_iff hd).mp (ValueDistribution.evalRatFunc_def q z ▸ hz)
  have hbad_f : {w : ℂ | ValueDistribution.evalRatFunc r w ≠ f w}.Finite := hr_ev
  have hpre_cof : ∀ᶠ z : ℂ in Filter.cofinite,
      ValueDistribution.evalRatFunc r (ValueDistribution.evalRatFunc q z) =
        f (ValueDistribution.evalRatFunc q z) :=
    (hbad_f.biUnion fun w _ ↦ hfib w).subset fun z hz ↦ Set.mem_biUnion hz rfl
  have hfg : f ∘ g =ᶠ[Filter.cofinite] ValueDistribution.evalRatFunc (RatFunc.ratComp r q) := by
    filter_upwards [hg, hpre_cof, evalRatFunc_ratComp_eventuallyEq_cofinite r q] with z hz1 hz2 hz3
    rw [Function.comp_apply, hz1, ← hz2, ← hz3]
  exact (hfg.filter_mono codiscrete_le_cofinite).trans hcomp_eq

private lemma degOneBlaschke_ratFunc (v : Circle) {c : ℂ} (hc : ‖c‖ < 1) :
    ∃ q : RatFunc ℂ, IsBlaschkeQuotientRatFunc q ∧ RatFunc.ratDegree q ≠ 0 ∧
      blaschkeProduct v {c} =ᶠ[Filter.cofinite] ValueDistribution.evalRatFunc q := by
  have hdet : (v : ℂ) * 1 - (-(v : ℂ) * c) * (-conj c) ≠ 0 := by
    have h1 : (v : ℂ) * 1 - (-(v : ℂ) * c) * (-conj c) = (v : ℂ) * (1 - c * conj c) := by ring
    rw [h1, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    refine mul_ne_zero (Circle.coe_ne_zero v) (sub_ne_zero.mpr fun h0 ↦ ?_)
    have hnorm : (‖c‖ ^ 2 : ℝ) = 1 := Complex.ofReal_injective h0.symm
    nlinarith [norm_nonneg c]
  set q : RatFunc ℂ := TauCeti.RatFunc.mobiusOf (v : ℂ) (-(v : ℂ) * c) (-conj c) 1
  have hq_ev : blaschkeProduct v {c} =ᶠ[Filter.cofinite] ValueDistribution.evalRatFunc q := by
    have hp : (Polynomial.C (-conj c) * Polynomial.X + Polynomial.C 1 : ℂ[X]) ≠ 0 := fun h0 ↦ by
      have := congrArg (fun p : ℂ[X] ↦ p.coeff 0) h0; simp at this
    filter_upwards [poly_eval_ne_zero_cofinite hp] with z hz
    rw [(evalRatFunc_mobiusOf hdet z).2 (by simpa using hz), blaschkeProduct_singleton,
      blaschkeFactor_def]
    ring
  refine ⟨q, ⟨v, {c}, 0, isUnitDiscBlaschkeZeros_singleton.mpr hc, isUnitDiscBlaschkeZeros_zero,
      (hq_ev.symm.trans (EventuallyEq.of_eq (by
        ext z; simp [blaschkeProduct_zero]))).filter_mono codiscrete_le_cofinite⟩,
    by rw [RatFunc.ratDegree_mobiusOf hdet]; exact one_ne_zero, hq_ev⟩

/-- Composing a cofinite quotient of finite Blaschke products on the right with a degree-one finite
Blaschke product yields a quotient of finite Blaschke products. -/
theorem isQuotientOfFiniteBlaschkeProducts_comp_blaschkeProduct_singleton {f : ℂ → ℂ}
    {u v : Circle} {A B : Multiset ℂ} (hA : IsUnitDiscBlaschkeZeros A)
    (hB : IsUnitDiscBlaschkeZeros B)
    (hf : f =ᶠ[Filter.cofinite] fun z ↦ blaschkeProduct u A z / blaschkeProduct 1 B z)
    {c : ℂ} (hc : ‖c‖ < 1) :
    IsQuotientOfFiniteBlaschkeProducts (f ∘ blaschkeProduct v {c}) := by
  obtain ⟨q, hq_bl, hq_deg, hq_ev⟩ := degOneBlaschke_ratFunc v hc
  exact isQuotientOfFiniteBlaschkeProducts_comp_degOne hA hB hf q hq_bl hq_deg _ hq_ev

/-- Composing a cofinite quotient of finite Blaschke products on the right with the reciprocal of a
degree-one finite Blaschke product yields a quotient of finite Blaschke products. -/
theorem isQuotientOfFiniteBlaschkeProducts_comp_inv_blaschkeProduct_singleton {f : ℂ → ℂ}
    {u v : Circle} {A B : Multiset ℂ} (hA : IsUnitDiscBlaschkeZeros A)
    (hB : IsUnitDiscBlaschkeZeros B)
    (hf : f =ᶠ[Filter.cofinite] fun z ↦ blaschkeProduct u A z / blaschkeProduct 1 B z)
    {c : ℂ} (hc : ‖c‖ < 1) :
    IsQuotientOfFiniteBlaschkeProducts (f ∘ fun z ↦ (blaschkeProduct v {c} z)⁻¹) := by
  obtain ⟨q, hq_bl, hq_deg, hq_ev⟩ := degOneBlaschke_ratFunc v hc
  have hinv_deg : RatFunc.ratDegree q⁻¹ ≠ 0 := fun h0 ↦ by
    obtain ⟨w, hw⟩ := (RatFunc.ratDegree_eq_zero_iff q⁻¹).mp h0
    have hqC : q = RatFunc.C w⁻¹ := by
      have := congrArg Inv.inv hw
      rw [inv_inv, ← RatFunc.algebraMap_eq_C, ← map_inv₀, RatFunc.algebraMap_eq_C] at this
      exact this
    exact hq_deg ((RatFunc.ratDegree_eq_zero_iff q).mpr ⟨w⁻¹, hqC⟩)
  have hinv_ev : (fun z ↦ (blaschkeProduct v {c} z)⁻¹) =ᶠ[Filter.cofinite]
      ValueDistribution.evalRatFunc q⁻¹ := by
    filter_upwards [hq_ev, evalRatFunc_inv_eventuallyEq_cofinite q] with z h1 h2
    rw [h1, ← h2]
  exact isQuotientOfFiniteBlaschkeProducts_comp_degOne hA hB hf q⁻¹
    (isBlaschkeQuotientRatFunc_inv hq_bl) hinv_deg _ hinv_ev

end BlaschkeQuotients

/-! ### Rational Schwarz function / Davis–Pollak Möbius classification -/

section RationalSchwarz

private lemma mobiusOf_injOn {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) {S : Set ℂ}
    (hden : ∀ z ∈ S, (TauCeti.RatFunc.mobiusOf a b c d).denom.eval z ≠ 0) :
    Set.InjOn (ValueDistribution.evalRatFunc (TauCeti.RatFunc.mobiusOf a b c d)) S := by
  intro z₁ hz₁ z₂ hz₂ hfeq
  have hd₁ : c * z₁ + d ≠ 0 := (evalRatFunc_mobiusOf hdet z₁).1.mp (hden z₁ hz₁)
  have hd₂ : c * z₂ + d ≠ 0 := (evalRatFunc_mobiusOf hdet z₂).1.mp (hden z₂ hz₂)
  rw [(evalRatFunc_mobiusOf hdet z₁).2 hd₁, (evalRatFunc_mobiusOf hdet z₂).2 hd₂,
    div_eq_div_iff hd₁ hd₂] at hfeq
  have hdiff : (a * d - b * c) * (z₁ - z₂) = 0 := by linear_combination hfeq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hdet)

private lemma exists_mobius_mapsTo_unitCircle_line {a b d : ℂ} {Γ : Set ℂ} (hΓ : Γ.Nonempty)
    (hdet : a * d - b * 0 ≠ 0) (hdiag : conj a * a = conj d * d)
    (hΓ_eq : ∀ z ∈ Γ, (a * z + b) / d = conj z) :
    ∃ a' b' c' d' : ℂ, a' * d' - b' * c' ≠ 0 ∧
      ∀ z ∈ Γ, (TauCeti.RatFunc.mobiusOf a' b' c' d').denom.eval z ≠ 0 ∧
        ValueDistribution.evalRatFunc (TauCeti.RatFunc.mobiusOf a' b' c' d') z ∈
          Metric.sphere (0 : ℂ) 1 := by
  have hd0 : d ≠ 0 := fun h0 ↦ hdet (by simp [h0])
  set α : ℂ := a / d; set β : ℂ := b / d
  have hα_mul : conj α * α = 1 := by
    simp only [α, map_div₀]
    rw [div_mul_div_comm, hdiag, div_self (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hd0) hd0)]
  have hα_norm : ‖α‖ = 1 := by
    have h1 : (‖α‖ : ℂ) ^ 2 = 1 := by rw [← Complex.conj_mul']; exact hα_mul
    have hsq : ‖α‖ ^ 2 = 1 := Complex.ofReal_injective (by push_cast; exact h1)
    nlinarith [norm_nonneg α]
  have hdeg_sq : (Polynomial.X ^ 2 - Polynomial.C α : ℂ[X]).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2) α]; decide
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C α) hdeg_sq
  have hω_sq : ω ^ 2 = α := sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hω)
  have hω_norm : ‖ω‖ = 1 := by
    have hsq : ‖ω‖ ^ 2 = 1 := by rw [← norm_pow, hω_sq, hα_norm]
    nlinarith [norm_nonneg ω]
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (hω_norm ▸ one_ne_zero)
  have hω_conj : conj ω = ω⁻¹ := (inv_eq_of_mul_eq_one_right (by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm, one_pow, Complex.ofReal_one])).symm
  obtain ⟨z₀, hz₀Γ⟩ := hΓ
  have hz_line : ∀ z ∈ Γ, α * z + β = conj z := fun z hz ↦ by
    simp only [α, β]; rw [← hΓ_eq z hz]; field_simp [hd0]
  have hreal : ∀ z ∈ Γ, conj (ω * (z - z₀)) = ω * (z - z₀) := fun z hz ↦ by
    have hdiff : α * (z - z₀) = conj (z - z₀) := by
      rw [map_sub, ← hz_line z hz, ← hz_line z₀ hz₀Γ]; ring
    rw [map_mul, hω_conj, ← hdiff, ← hω_sq]; field_simp [hω0]
  have hdet' : ω * (-(ω * z₀) + Complex.I) - (-(ω * z₀) - Complex.I) * ω ≠ 0 := by
    have hcalc : ω * (-(ω * z₀) + Complex.I) - (-(ω * z₀) - Complex.I) * ω =
        2 * Complex.I * ω := by ring
    rw [hcalc]; exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hω0
  refine ⟨ω, -(ω * z₀) - Complex.I, ω, -(ω * z₀) + Complex.I, hdet', fun z hz ↦ ?_⟩
  set t : ℂ := ω * (z - z₀)
  have ht_conj : conj t = t := hreal z hz
  have ht_im : t.im = 0 := Complex.conj_eq_iff_im.mp ht_conj
  have hden_eq : ω * z + (-(ω * z₀) + Complex.I) = t + Complex.I := by simp only [t]; ring
  have hnum_eq : ω * z + (-(ω * z₀) - Complex.I) = t - Complex.I := by simp only [t]; ring
  have hden_ne : ω * z + (-(ω * z₀) + Complex.I) ≠ 0 := by
    rw [hden_eq]; intro h0; have := congrArg Complex.im h0; simp [ht_im] at this
  have hnum_ne : t - Complex.I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0; simp [ht_im] at this
  have hct : conj (t - Complex.I) = t + Complex.I := by
    rw [map_sub, ht_conj, Complex.conj_I, sub_neg_eq_add]
  refine ⟨(evalRatFunc_mobiusOf hdet' z).1.mpr hden_ne, ?_⟩
  rw [(evalRatFunc_mobiusOf hdet' z).2 hden_ne, hnum_eq, hden_eq, mem_sphere_zero_iff_norm,
    norm_div, ← hct, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hnum_ne)]

private lemma exists_mobius_mapsTo_unitCircle_circle {a b c d : ℂ} {Γ : Set ℂ} (hΓ : Γ.Nonempty)
    (hc0 : c ≠ 0) (hdet : a * d - b * c ≠ 0) (h10 : conj c * a + conj d * c = 0)
    (hΓ_eq : ∀ z ∈ Γ, c * z + d ≠ 0 ∧ (a * z + b) / (c * z + d) = conj z) :
    ∃ a' b' c' d' : ℂ, a' * d' - b' * c' ≠ 0 ∧
      ∀ z ∈ Γ, (TauCeti.RatFunc.mobiusOf a' b' c' d').denom.eval z ≠ 0 ∧
        ValueDistribution.evalRatFunc (TauCeti.RatFunc.mobiusOf a' b' c' d') z ∈
          Metric.sphere (0 : ℂ) 1 := by
  set z₀ : ℂ := -(d / c)
  have ha_eq : a = c * conj z₀ := by
    have hcc : conj c ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hc0
    have h1 : conj c * a = -(conj d * c) := eq_neg_of_add_eq_zero_left h10
    simp only [z₀, map_neg, map_div₀]
    apply mul_left_cancel₀ hcc; rw [h1]; field_simp [hcc]
  have hd_eq : d = -(c * z₀) := by simp only [z₀]; field_simp [hc0]
  have hcirc : ∀ z ∈ Γ, (z - z₀) * conj (z - z₀) = -(a * d - b * c) / c ^ 2 := fun z hz ↦ by
    have hcross : a * z + b = conj z * (c * z + d) := (div_eq_iff (hΓ_eq z hz).1).mp (hΓ_eq z hz).2
    have hdet_eq : -(a * d - b * c) = c * (b + c * z₀ * conj z₀) := by rw [ha_eq, hd_eq]; ring
    have hsub : c * ((z - z₀) * conj (z - z₀)) = b + c * z₀ * conj z₀ := by
      rw [ha_eq, hd_eq] at hcross; simp only [map_sub]; linear_combination -hcross
    rw [hdet_eq, eq_div_iff (pow_ne_zero 2 hc0)]; linear_combination c * hsub
  obtain ⟨z₁, hz₁Γ⟩ := hΓ
  set r : ℝ := ‖z₁ - z₀‖
  have hr_sq : (r : ℂ) ^ 2 = -(a * d - b * c) / c ^ 2 := by
    have h1 := hcirc z₁ hz₁Γ; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    simpa [r] using h1
  have hr_pos : 0 < r := lt_of_le_of_ne (norm_nonneg _) <| Ne.symm fun h0 ↦ by
    rw [h0, Complex.ofReal_zero, zero_pow two_ne_zero] at hr_sq
    exact div_ne_zero (neg_ne_zero.mpr hdet) (pow_ne_zero 2 hc0) hr_sq.symm
  have hnorm_eq : ∀ z ∈ Γ, ‖z - z₀‖ = r := fun z hz ↦ by
    have h1 := hcirc z hz; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hr_sq] at h1
    have hsq : ‖z - z₀‖ ^ 2 = r ^ 2 := Complex.ofReal_injective (by simpa using h1)
    nlinarith [norm_nonneg (z - z₀), hr_pos]
  have hdet' : ((r : ℂ))⁻¹ * 1 - (-(z₀ / (r : ℂ))) * 0 ≠ 0 := by
    simp [hr_pos.ne']
  refine ⟨((r : ℂ))⁻¹, -(z₀ / (r : ℂ)), 0, 1, hdet', fun z hz ↦ ?_⟩
  have hden_ne : (0 : ℂ) * z + 1 ≠ 0 := by simp
  refine ⟨(evalRatFunc_mobiusOf hdet' z).1.mpr hden_ne, ?_⟩
  rw [(evalRatFunc_mobiusOf hdet' z).2 hden_ne, mem_sphere_zero_iff_norm]
  have hval : (((r : ℂ))⁻¹ * z + -(z₀ / (r : ℂ))) / ((0 : ℂ) * z + 1) = (z - z₀) / (r : ℂ) := by
    simp only [zero_mul, zero_add, div_one]; ring
  rw [hval, norm_div, hnorm_eq z hz, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
    div_self hr_pos.ne']

/-- **Rational Schwarz function / Davis–Pollak Möbius classification**: if a rational function
`h : RatFunc ℂ` agrees with complex conjugation on an infinite set `Γ ⊆ ℂ` avoiding its poles,
then:
1. `h` is an invertible Möbius transformation satisfying `ratComp (conjRatFunc h) h = RatFunc.X`,
2. there exists an invertible Möbius transformation `m` mapping `Γ` into the unit circle
   `Metric.sphere (0 : ℂ) 1` without poles on `Γ` and with infinite image on `Metric.sphere 0 1`. -/
theorem exists_mobius_mapsTo_unitCircle_of_rational_schwarz {h : RatFunc ℂ} {Γ : Set ℂ}
    (hΓ : Γ.Infinite)
    (hS : ∀ z ∈ Γ, h.denom.eval z ≠ 0 ∧ ValueDistribution.evalRatFunc h z = conj z) :
    (∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧ h = TauCeti.RatFunc.mobiusOf a b c d) ∧
      RatFunc.ratComp (conjRatFunc h) h = RatFunc.X ∧
      ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
        (∀ z ∈ Γ, (TauCeti.RatFunc.mobiusOf a b c d).denom.eval z ≠ 0 ∧
          ValueDistribution.evalRatFunc (TauCeti.RatFunc.mobiusOf a b c d) z ∈
            Metric.sphere (0 : ℂ) 1) ∧
        {w : ℂ | w ∈ Metric.sphere (0 : ℂ) 1 ∧
          ∃ z ∈ Γ, (TauCeti.RatFunc.mobiusOf a b c d).denom.eval z ≠ 0 ∧
            ValueDistribution.evalRatFunc (TauCeti.RatFunc.mobiusOf a b c d) z = w}.Infinite := by
  have hinv : RatFunc.ratComp (conjRatFunc h) h = RatFunc.X := by
    refine eq_of_infinite_evalRatFunc_eq <|
      (hΓ.sdiff (evalRatFunc_ratComp_eventuallyEq_cofinite (conjRatFunc h) h)).mono fun z hz ↦ ?_
    change ValueDistribution.evalRatFunc (RatFunc.ratComp (conjRatFunc h) h) z =
      ValueDistribution.evalRatFunc RatFunc.X z
    rw [not_not.mp hz.2]
    dsimp only
    rw [(hS z hz.1).2, evalRatFunc_conjRatFunc, starRingEnd_self_apply,
      (hS z hz.1).2, starRingEnd_self_apply, ValueDistribution.evalRatFunc_X]
  have hh_deg1 : RatFunc.ratDegree h = 1 := (RatFunc.ratDegree_eq_one_of_ratComp_eq_X hinv).2
  have htop : IntermediateField.adjoin ℂ ({h} : Set (RatFunc ℂ)) = ⊤ :=
    IntermediateField.finrank_eq_one_iff_eq_top.mp
      (by rw [← RatFunc.ratDegree_eq_finrank (by omega), hh_deg1])
  obtain ⟨a, b, c, d, hdet, hmob_eq⟩ := TauCeti.RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top htop
  have hh : h = TauCeti.RatFunc.mobiusOf a b c d := hmob_eq.symm
  refine ⟨⟨a, b, c, d, hdet, hh⟩, hinv, ?_⟩
  have hcomp_X : TauCeti.RatFunc.mobiusOf (conj a * a + conj b * c) (conj a * b + conj b * d)
      (conj c * a + conj d * c) (conj c * b + conj d * d) = RatFunc.X := by
    rw [← TauCeti.RatFunc.mobiusAutOf_mobiusOf hdet,
      ← RatFunc.ratComp_mobiusOf_eq_mobiusAutOf _ hdet,
      ← conjRatFunc_mobiusOf hdet, ← hh, hinv]
  have hdet_sq : (conj a * a + conj b * c) * (conj c * b + conj d * d) -
      (conj a * b + conj b * d) * (conj c * a + conj d * c) ≠ 0 := by
    have hfac : (conj a * a + conj b * c) * (conj c * b + conj d * d) -
        (conj a * b + conj b * d) * (conj c * a + conj d * c) =
        conj (a * d - b * c) * (a * d - b * c) := by simp only [map_sub, map_mul]; ring
    rw [hfac]; exact mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hdet) hdet
  obtain ⟨_, h10, hdiag⟩ := (TauCeti.RatFunc.mobiusOf_eq_X_iff hdet_sq).mp hcomp_X
  have hΓ_eq : ∀ z ∈ Γ, c * z + d ≠ 0 ∧ (a * z + b) / (c * z + d) = conj z := fun z hz ↦ by
    have h1 := hh ▸ hS z hz
    have hczd : c * z + d ≠ 0 := (evalRatFunc_mobiusOf hdet z).1.mp h1.1
    exact ⟨hczd, (evalRatFunc_mobiusOf hdet z).2 hczd ▸ h1.2⟩
  have hmaps : ∃ a' b' c' d' : ℂ, a' * d' - b' * c' ≠ 0 ∧
      ∀ z ∈ Γ, (TauCeti.RatFunc.mobiusOf a' b' c' d').denom.eval z ≠ 0 ∧
        ValueDistribution.evalRatFunc (TauCeti.RatFunc.mobiusOf a' b' c' d') z ∈
          Metric.sphere (0 : ℂ) 1 := by
    by_cases hc0 : c = 0
    · subst hc0
      exact exists_mobius_mapsTo_unitCircle_line hΓ.nonempty hdet (by simpa using hdiag)
        fun z hz ↦ by simpa using (hΓ_eq z hz).2
    · exact exists_mobius_mapsTo_unitCircle_circle hΓ.nonempty hc0 hdet h10 hΓ_eq
  obtain ⟨a', b', c', d', hdet', hall⟩ := hmaps
  refine ⟨a', b', c', d', hdet', hall,
    (hΓ.image (mobiusOf_injOn hdet' fun z hz ↦ (hall z hz).1)).mono ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(hall z hz).2, z, hz, (hall z hz).1, rfl⟩

end RationalSchwarz

end Complex
