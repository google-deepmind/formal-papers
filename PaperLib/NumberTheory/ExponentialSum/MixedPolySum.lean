module

public import PaperLib.NumberTheory.ExponentialSum.KummerCount
public import PaperLib.NumberTheory.ExponentialSum.KummerCover
public import PaperLib.NumberTheory.ExponentialSum.MixedLSeries

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ArtinSchreierEuler
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveRiemannHypothesis
import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound
import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierField
import PaperLib.NumberTheory.ExponentialSum.MixedSumCore
import PaperLib.NumberTheory.ExponentialSum.MonicEuler
import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
import PaperLib.NumberTheory.FunctionField.ZetaSeries
import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.RingTheory.Valuation.Discrete.PowerSubSelf

/-!
# Weil Exponential Sum Bounds for Polynomials with Multiplicative-Additive Twists

For an arbitrary finite field $F$ (`[Field F] [Fintype F]`), this module proves Weil's
square-root cancellation bound for mixed multiplicative-additive univariate polynomial character
sums:
for every $\chi : F^\times \to \mathbb{C}^\times$ (extended by $\chi(0) = 0$), every nontrivial
$\psi \in \widehat{F}$, and every $g \in F[X]$ with $1 \le \deg g$ and
$\mathrm{char}(F) \nmid \deg g$,
$$
  \left\| \sum_{x \in F^\times} \chi(x)\,\psi(g(x)) \right\| \le (\deg g)\sqrt{|F|}.
$$
The proof passes to the Kummer cover $K = F(X)[Y]/(Y^d - X)$ ($d = \mathrm{ord}(\chi)$),
relates the Artin--Schreier $L$-series over $K$ and $F(X)$ to the polynomialized mixed
$L$-series `ExponentialSum.polyMixedLSeries`, cancels the finite bad Euler factors over
$S_{\mathrm{bad}}$, and applies the curve Riemann Hypothesis via
`Polynomial.norm_coeff_one_le_of_roots_bound`.

## Main declarations

- `ExponentialSum.polyBadPlaces`, `ExponentialSum.norm_residue_X_adicOfIrreducible`,
  `ExponentialSum.kummer_poly_good_finite_place_trace_sum`,
  `ExponentialSum.good_finite_place_poly_trace_sum_ratFunc`,
  `ExponentialSum.kummer_poly_ramificationIdx_not_dvd_char`: Kummer-cover local place-trace
  factorization and ramification bounds away from `{P_∞, P_X}`.
- `ExponentialSum.norm_sum_mulChar_mul_addChar_poly_le`: mixed multiplicative-additive
  polynomial Weil bound over an arbitrary finite field $F$.
- `ExponentialSum.nonvacuity_poly_sum_galoisField_eight`,
  `ExponentialSum.nonvacuity_mixed_poly_sum_zmod_five`: concrete non-vacuity witnesses over
  $\mathbb{F}_8$ and $\mathbb{F}_5$.
- `ExponentialSum.counterexample_char_dvd_deg_zmod_two`,
  `ExponentialSum.counterexample_trivial_addChar_zmod_five`: sharpness counterexamples showing
  necessity of $\mathrm{char}(F) \nmid \deg g$ and $\psi \ne 1$.

## References

* Francisco-Javier Soto, Ana I. Gómez, Domingo Gómez-Pérez, *Generating gaussian pseudorandom
  noise with binary sequences*, arXiv:2404.02251 (2024) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Finset TauCeti
open scoped BigOperators IntermediateField PowerSeries

namespace ExponentialSum

/-- Finite set of bad places of $F(X)$ excluded from the Kummer--Artin--Schreier polynomial
trace comparison, consisting of $P_\infty$ and $P_X$. -/
@[expose] def polyBadPlaces (F : Type*) [Field F] : Set (Place F (RatFunc F)) :=
  {P | P = Place.infty F ∨ P = Place.adicOfIrreducible (irreducible_X (R := F))}

/-- Defining equation for `polyBadPlaces`. -/
theorem polyBadPlaces_def (F : Type*) [Field F] :
    polyBadPlaces F =
      {P | P = Place.infty F ∨ P = Place.adicOfIrreducible (irreducible_X (R := F))} :=
  rfl

/-- Membership characterization for `polyBadPlaces`. -/
@[simp]
theorem mem_polyBadPlaces {F : Type*} [Field F] (P : Place F (RatFunc F)) :
    P ∈ polyBadPlaces F ↔
      P = Place.infty F ∨ P = Place.adicOfIrreducible (irreducible_X (R := F)) :=
  Iff.rfl

section KummerMixedPolyBound

variable {F : Type*} [Field F]

private lemma norm_traceAddChar_eq_one' (p : ℕ) [Fact p.Prime] [CharP F p] [Finite F] (x : F) :
    ‖(FiniteField.traceAddChar p F x : ℂ)‖ = 1 :=
  norm_addChar_eq_one (FiniteField.traceAddChar p F) x

private lemma ratFuncKummerElement_one_zero :
    ratFuncKummerElement F 1 0 = (RatFunc.X : RatFunc F) := by
  rw [ratFuncKummerElement_def]; simp

/-- Residue-field norm of $X$ at the finite place $P_q$ ($q \in F[X]$ monic irreducible):
$\mathrm{N}_{F_{P_q}/F}(X(P_q)) = (-1)^{\deg q} q(0)$. -/
theorem norm_residue_X_adicOfIrreducible {q : F[X]} (hqm : q.Monic) (hqi : Irreducible q)
    (hmem : (RatFunc.X : RatFunc F) ∈ (Place.adicOfIrreducible hqi).integers) :
    Algebra.norm F (IsLocalRing.residue (Place.adicOfIrreducible hqi).integers ⟨_, hmem⟩) =
      (-1 : F) ^ q.natDegree * q.coeff 0 := by
  revert hmem; rw [Place.adicOfIrreducible_def hqi]; intro hmem
  set P := Place.ofPrime F (RatFunc F) (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi)
  rw [show IsLocalRing.residue P.integers ⟨_, hmem⟩ = algebraMap F[X] P.ResidueField X by
      rw [Place.algebraMap_residueField]; congr 1,
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk F
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm,
    Algebra.norm_eq_of_algEquiv]
  change Algebra.norm F (AdjoinRoot.mk q X) = (-1 : F) ^ q.natDegree * q.coeff 0
  have _ : Fact (Irreducible q) := ⟨hqi⟩
  have hfr : Module.finrank F (AdjoinRoot q) = q.natDegree := by
    rw [(AdjoinRoot.powerBasis hqi.ne_zero).finrank, AdjoinRoot.powerBasis_dim hqi.ne_zero]
  rw [show AdjoinRoot.mk q X =
        algebraMap F (AdjoinRoot q) (-1) * (AdjoinRoot.of q 0 - AdjoinRoot.root q) by
      rw [AdjoinRoot.mk_X, map_zero, zero_sub, map_neg, map_one]; ring,
    map_mul, Algebra.norm_algebraMap, hfr, AdjoinRoot.norm_algebraMap_sub_root hqm 0,
    coeff_zero_eq_eval_zero]

variable [Fintype F]

/-- Degree-$n$ Artin--Schreier trace sum over places $Q$ of the cyclic Kummer extension
$K = F(X)[Y]/(Y^d - X)$ ($d = \mathrm{ord}(\eta)$) away from `polyBadPlaces F`, decomposed
into `monicTraceSum (polyMixedWeight (η ^ j) χ g) n` for $0 \le j < d$. -/
theorem kummer_poly_good_finite_place_trace_sum
    (η : MulChar F ℂ)
    [Fact (Irreducible (X ^ orderOf η - C (ratFuncKummerElement F 1 0) : (RatFunc F)[X]))]
    (χ : AddChar F ℂ) {g : F[X]} (hg0 : g.coeff 0 = 0) {n : ℕ} (hn : 0 < n) :
    let d := orderOf η
    let uK := ratFuncKummerElement F 1 0
    let K := AdjoinRoot (X ^ d - C uK : (RatFunc F)[X])
    let _ : FiniteDimensional (RatFunc F) K :=
      (AdjoinRoot.powerBasis (monic_X_pow_sub_C uK (orderOf_mulChar_pos η).ne').ne_zero).finite
    let hK : IsFunctionField F K := (IsFunctionField.ratFunc F).finite_extension
    let fF : RatFunc F := algebraMap F[X] (RatFunc F) g
    let _ := Classical.decPred (fun Q : Place F K ↦ Q.restrict F (RatFunc F) ∉ polyBadPlaces F)
    (∑ Q ∈ (Place.finite_setOf_degree_le hK n).toFinset.filter
        (fun Q ↦ Q.restrict F (RatFunc F) ∉ polyBadPlaces F),
      if Q.degree ∣ n then
        (Q.degree : ℂ) * (χ (((n / Q.degree : ℕ) : F) *
          placeFieldTraceEval Q (algebraMap (RatFunc F) K fF)) : ℂ) else 0) =
    monicTraceSum (polyMixedWeight 1 χ g) n +
      ∑ j ∈ Ico 1 d, monicTraceSum (polyMixedWeight (η ^ j) χ g) n := by
  intro d uK K hfinK hK fF hdec
  classical
  have hd_pos := orderOf_mulChar_pos η
  have hd_dvd := orderOf_mulChar_dvd_card_sub_one η
  have hmonK : (X ^ d - C uK : (RatFunc F)[X]).Monic := monic_X_pow_sub_C uK hd_pos.ne'
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  set y : K := AdjoinRoot.root (X ^ d - C uK : (RatFunc F)[X])
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have hmin : minpoly (RatFunc F) y = X ^ d - C uK :=
    (minpoly.eq_of_irreducible_of_monic Fact.out
      (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _) hmonK).symm
  let _ : DecidablePred (fun Q : Place F K ↦ Q.restrict F (RatFunc F) ∉ polyBadPlaces F) := hdec
  set T_K := (Place.finite_setOf_degree_le hK n).toFinset.filter
    (fun Q ↦ Q.restrict F (RatFunc F) ∉ polyBadPlaces F)
  let toPoly : Place F K → F[X] := fun Q ↦
    match (Place.ratFuncEquivMonicIrreducible F).symm (Q.restrict F (RatFunc F)) with
    | none => 0 | some q => q.val
  have htoPoly : ∀ Q : Place F K, Q.restrict F (RatFunc F) ∉ polyBadPlaces F →
      ∃ (q : F[X]) (_ : q.Monic) (hqi : Irreducible q),
        toPoly Q = q ∧ Q.restrict F (RatFunc F) = Place.adicOfIrreducible hqi := fun Q hQ ↦ by
    have hne : Q.restrict F (RatFunc F) ≠ Place.infty F := fun h ↦ hQ (Or.inl h)
    rcases hopt : (Place.ratFuncEquivMonicIrreducible F).symm (Q.restrict F (RatFunc F))
      with _ | ⟨q, hqm, hqi⟩
    · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at this
      exact absurd this hne
    · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at this
      exact ⟨q, hqm, hqi, by simp [toPoly, hopt], this⟩
  have hfibre : ∀ q ∈ monicIrredsLe F n,
      (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = q),
        if Q.degree ∣ n then
          (Q.degree : ℂ) * (χ (((n / Q.degree : ℕ) : F) *
            placeFieldTraceEval Q (algebraMap (RatFunc F) K fF)) : ℂ) else 0) =
      (if q.natDegree ∣ n then (q.natDegree : ℂ) * (polyMixedWeight 1 χ g q) ^ (n / q.natDegree)
        else 0) +
      ∑ j ∈ Ico 1 d,
        if q.natDegree ∣ n then
          (q.natDegree : ℂ) *
            (polyMixedWeight (η ^ j) χ g q) ^ (n / q.natDegree) else 0 := by
    intro q hq
    obtain ⟨hqm, hqi, _⟩ := mem_monicIrredsLe.mp hq
    set P := Place.adicOfIrreducible hqi
    have hP_deg : P.degree = q.natDegree := Place.degree_adicOfIrreducible hqi
    have hq_pos : 0 < q.natDegree :=
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
    by_cases hq0 : q.coeff 0 = 0
    · have hPbad : P ∈ polyBadPlaces F := by
        refine Or.inr ?_
        have hXdvd : (X : F[X]) ∣ q := by
          simpa only [map_zero, sub_zero] using
            dvd_iff_isRoot.mpr (show q.IsRoot 0 by rwa [IsRoot, ← coeff_zero_eq_eval_zero])
        have hqX : q = X := eq_of_monic_of_associated hqm monic_X
          ((irreducible_X.associated_of_dvd hqi hXdvd).symm)
        subst hqX; rfl
      have hfil_empty : T_K.filter (fun Q ↦ toPoly Q = q) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro Q hQ
        obtain ⟨hQT, hto⟩ := mem_filter.mp hQ
        have hQgood : Q.restrict F (RatFunc F) ∉ polyBadPlaces F := (mem_filter.mp hQT).2
        obtain ⟨q', _, _, hto', hQr⟩ := htoPoly Q hQgood
        have : q' = q := hto'.symm.trans hto
        subst this
        exact hQgood (hQr ▸ hPbad)
      have hzero : ∀ ξ : MulChar F ℂ, polyMixedWeight ξ χ g q = 0 := fun ξ ↦ by
        rw [polyMixedWeight_def, ite_eq_left hq0]
      rw [hfil_empty, sum_empty]
      by_cases hqn : q.natDegree ∣ n
      · have hpos : 0 < n / q.natDegree := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
        simp [hqn, hzero, zero_pow hpos.ne']
      · simp [hqn]
    · have hPgood : P ∉ polyBadPlaces F := by
        rintro (hinf | h0)
        · exact Place.adicOfIrreducible_ne_infty hqi hinf
        · have hass := (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hqi irreducible_X).mp h0
          have hqX : q = X := eq_of_monic_of_associated hqm monic_X hass
          exact hq0 (by simp [hqX])
      set fib := (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
      have hsub_fib : T_K.filter (fun Q ↦ toPoly Q = q) ⊆ fib := fun Q hQ ↦ by
        obtain ⟨hQT, hto⟩ := mem_filter.mp hQ
        have hQgood : Q.restrict F (RatFunc F) ∉ polyBadPlaces F := (mem_filter.mp hQT).2
        obtain ⟨q', _, _, hto', hQr⟩ := htoPoly Q hQgood
        have : q' = q := hto'.symm.trans hto
        subst this
        exact (Set.Finite.mem_toFinset _).mpr hQr
      rw [show (∑ Q ∈ T_K.filter (fun Q ↦ toPoly Q = q),
            if Q.degree ∣ n then (Q.degree : ℂ) * (χ (((n / Q.degree : ℕ) : F) *
              placeFieldTraceEval Q (algebraMap (RatFunc F) K fF)) : ℂ) else 0) =
          ∑ Q ∈ fib, if Q.degree ∣ n then (Q.degree : ℂ) * (χ (((n / Q.degree : ℕ) : F) *
            placeFieldTraceEval Q (algebraMap (RatFunc F) K fF)) : ℂ) else 0 by
        refine sum_subset hsub_fib fun Q hQ hnot ↦ ?_
        by_cases hdvd : Q.degree ∣ n
        · exfalso; apply hnot
          have hQr : Q.restrict F (RatFunc F) = P := (Set.Finite.mem_toFinset _).mp hQ
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
            (Nat.le_of_dvd hn hdvd), hQr ▸ hPgood⟩, ?_⟩
          simp only [toPoly, hQr]
          rw [show P = Place.adicOfIrreducible hqi from rfl,
            Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible F ⟨q, hqm, hqi⟩]
        · simp [hdvd]]
      by_cases hqn : q.natDegree ∣ n
      · simp only [hqn, ↓reduceIte]
        set k := n / q.natDegree
        have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
        have hk_mul : q.natDegree * k = n := Nat.mul_div_cancel' hqn
        have hP_tr : placeFieldTraceEval P fF =
            ∑ i ∈ range (g.natDegree + 1), g.coeff i * polyTracePowerSum q i :=
          placeFieldTraceEval_adicOfIrreducible_poly hqm hqi hg0
        have htriv_q : polyMixedWeight 1 χ g q =
            (χ (∑ i ∈ range (g.natDegree + 1), g.coeff i * polyTracePowerSum q i) : ℂ) := by
          have h1 : (-1 : F) ^ q.natDegree * q.coeff 0 ≠ 0 :=
            mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hq0
          rw [polyMixedWeight_def, ite_eq_right hq0, MulChar.one_apply (isUnit_iff_ne_zero.mpr h1),
            one_mul]
        have hterm : ∀ Q ∈ fib,
            (if Q.degree ∣ n then (Q.degree : ℂ) * (χ (((n / Q.degree : ℕ) : F) *
                placeFieldTraceEval Q (algebraMap (RatFunc F) K fF)) : ℂ) else 0) =
            (q.natDegree : ℂ) * (polyMixedWeight 1 χ g q) ^ k *
              (if Place.relativeDegree F (RatFunc F) Q ∣ k then
                (Place.relativeDegree F (RatFunc F) Q : ℂ) else 0) := by
          intro Q hQ
          have hQr : Q.restrict F (RatFunc F) = P := (Set.Finite.mem_toFinset _).mp hQ
          have hQdeg : Q.degree = q.natDegree * Place.relativeDegree F (RatFunc F) Q := by
            rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q, hQr, hP_deg]
          have hdvd_iff : Q.degree ∣ n ↔ Place.relativeDegree F (RatFunc F) Q ∣ k := by
            rw [hQdeg, ← hk_mul, mul_dvd_mul_iff_left hq_pos.ne']
          by_cases hdiv : Place.relativeDegree F (RatFunc F) Q ∣ k
          · simp only [hdvd_iff.mpr hdiv, hdiv, ↓reduceIte]
            have htr := placeFieldTraceEval_algebraMap_restrict hF Q fF
            rw [hQr] at htr
            have hdiv_mul : (n / Q.degree) * Place.relativeDegree F (RatFunc F) Q = k := by
              obtain ⟨t, ht⟩ := hdiv
              have hQpos := hQdeg ▸ mul_pos hq_pos (Place.one_le_relativeDegree F (RatFunc F) Q)
              rw [show n = Q.degree * t by rw [hQdeg, ← hk_mul, ht]; ring,
                Nat.mul_div_cancel_left t hQpos, ht, mul_comm]
            rw [htr, hP_tr, ← mul_assoc, ← Nat.cast_mul, hdiv_mul, hQdeg, Nat.cast_mul, htriv_q,
              ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]; ring
          · simp [hdiv, mt hdvd_iff.mp hdiv]
        rw [sum_congr rfl hterm, ← mul_sum]
        have hu_mem : uK ∈ P.integers := by
          rw [show uK = (RatFunc.X : RatFunc F) from ratFuncKummerElement_one_zero]
          exact algebraMap_mem_integers_adicOfIrreducible hqi X
        set c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨uK, hu_mem⟩
        have hc₀_norm : Algebra.norm F c₀ = (-1 : F) ^ q.natDegree * q.coeff 0 := by
          have hu_sub : (⟨uK, hu_mem⟩ : P.integers) =
              ⟨RatFunc.X, algebraMap_mem_integers_adicOfIrreducible hqi X⟩ :=
            Subtype.ext ratFuncKummerElement_one_zero
          simp only [c₀, hu_sub]
          exact norm_residue_X_adicOfIrreducible hqm hqi _
        have _ := P.finiteDimensional_residueField hF
        have _ : Finite P.ResidueField := Module.finite_of_finite F
        have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
          have hn0 := congrArg (Algebra.norm F) h0
          rw [Algebra.norm_zero, hc₀_norm] at hn0
          exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hq0 hn0
        set φ : P.integers[X] := X ^ d - C ⟨uK, hu_mem⟩
        have hφ_min : φ.map (algebraMap P.integers (RatFunc F)) = minpoly (RatFunc F) y := by
          rw [hmin]; simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]; rfl
        have hdL : (d : P.ResidueField) ≠ 0 := by
          rw [← map_natCast (algebraMap F P.ResidueField)]
          exact (_root_.map_ne_zero _).mpr (natCast_ne_zero_of_dvd_card_sub_one hd_dvd)
        have hsep := separable_X_pow_sub_C c₀ hdL hc₀_ne
        have hmonP : (X ^ d - C c₀ : P.ResidueField[X]).Monic := monic_X_pow_sub_C c₀ hd_pos.ne'
        let _ : DecidableEq P.ResidueField := Classical.decEq _
        set Sfac := (UniqueFactorizationMonoid.normalizedFactors
          (X ^ d - C c₀ : P.ResidueField[X])).toFinset
        have hprod_fac : ∏ γ : Sfac, (γ : P.ResidueField[X]) =
            φ.map (IsLocalRing.residue P.integers) := by
          rw [show φ.map (IsLocalRing.residue P.integers) = X ^ d - C c₀ by simp [φ, c₀],
            show (∏ γ : Sfac, (γ : P.ResidueField[X])) = ∏ γ ∈ Sfac, γ from
              prod_coe_sort Sfac (fun γ ↦ γ),
            prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
              ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hmonP.ne_zero).mp
                hsep.squarefree),
            Multiset.map_id', UniqueFactorizationMonoid.prod_normalizedFactors_eq hmonP.ne_zero,
            hmonP.normalize_eq_self]
        obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := F) (k' := F)
          hF P hgen hφ_min (ι := Sfac) (γ := Subtype.val)
          (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
            (Multiset.mem_toFinset.mp i.property)).2.1)
          (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
            (Multiset.mem_toFinset.mp i.property)).1)
          Subtype.val_injective hprod_fac
        have hsum_fib : (∑ Q ∈ fib, if Place.relativeDegree F (RatFunc F) Q ∣ k then
            (Place.relativeDegree F (RatFunc F) Q : ℂ) else 0) =
            ∑ γ ∈ Sfac, if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0 :=
          (Finset.sum_bij (fun γ hγ ↦ (e ⟨γ, hγ⟩).val)
            (fun γ hγ ↦ (Set.Finite.mem_toFinset _).mpr (e ⟨γ, hγ⟩).property)
            (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
            (fun Q hQ ↦ ⟨(e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).val,
              (e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).property, by simp⟩)
            fun γ hγ ↦ by rw [he ⟨γ, hγ⟩]).symm
        rw [hsum_fib, sum_natDegree_factors_X_pow_sub_C η hc₀_ne hk_pos, mul_add, mul_one, mul_sum]
        congr 1
        refine sum_congr rfl fun j hj ↦ ?_
        have hη_match : (η ^ j) (Algebra.norm F c₀) * polyMixedWeight 1 χ g q =
            polyMixedWeight (η ^ j) χ g q := by
          rw [hc₀_norm, htriv_q, polyMixedWeight_def, ite_eq_right hq0]
        rw [← hη_match, mul_pow]; ring
      · simp only [hqn, ↓reduceIte, sum_const_zero, add_zero]
        refine sum_eq_zero fun Q hQ ↦ ?_
        have hnd : ¬ Q.degree ∣ n := fun hdvd ↦ hqn <| by
          rw [Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q,
            (Set.Finite.mem_toFinset _).mp hQ, hP_deg] at hdvd
          exact dvd_trans (dvd_mul_right _ _) hdvd
        simp [hnd]
  rw [← sum_fiberwise_of_maps_to (t := monicIrredsLe F n) (g := toPoly) (fun Q hQ ↦ by
      obtain ⟨hQdeg, hQnot⟩ := mem_filter.mp hQ
      obtain ⟨q, hqm, hqi, hto, hQr⟩ := htoPoly Q hQnot
      rw [hto, mem_monicIrredsLe]
      have hle : q.natDegree ≤ Q.degree := by
        rw [← Place.degree_adicOfIrreducible hqi, ← hQr,
          Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q]
        exact Nat.le_mul_of_pos_right _ (Place.one_le_relativeDegree F (RatFunc F) Q)
      exact ⟨hqm, hqi, hle.trans ((Set.Finite.mem_toFinset _).mp hQdeg)⟩),
    sum_congr rfl hfibre, sum_add_distrib, sum_comm]
  simp only [monicTraceSum_def]

/-- Degree-$n$ Artin--Schreier trace sum over finite places of $F(X)$ away from `polyBadPlaces F`,
equaling `monicTraceSum (polyMixedWeight 1 χ g) n`. -/
theorem good_finite_place_poly_trace_sum_ratFunc (χ : AddChar F ℂ)
    {g : F[X]} (hg0 : g.coeff 0 = 0) {n : ℕ} (hn : 0 < n) :
    let hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
    let fF : RatFunc F := algebraMap F[X] (RatFunc F) g
    let _ := Classical.decPred (fun P : Place F (RatFunc F) ↦ P ∉ polyBadPlaces F)
    (∑ P ∈ (Place.finite_setOf_degree_le hF n).toFinset.filter (· ∉ polyBadPlaces F),
      if P.degree ∣ n then
        (P.degree : ℂ) * (χ (((n / P.degree : ℕ) : F) * placeFieldTraceEval P fF) : ℂ)
      else 0) =
      monicTraceSum (polyMixedWeight 1 χ g) n := by
  intro hF fF hdec
  classical
  let _ := hdec
  set T_F := (Place.finite_setOf_degree_le hF n).toFinset.filter (· ∉ polyBadPlaces F)
  let toPoly : Place F (RatFunc F) → F[X] := fun P ↦
    match (Place.ratFuncEquivMonicIrreducible F).symm P with
    | none => 0 | some q => q.val
  have htoPoly : ∀ P : Place F (RatFunc F), P ∉ polyBadPlaces F →
      ∃ (q : F[X]) (_ : q.Monic) (hqi : Irreducible q),
        toPoly P = q ∧ P = Place.adicOfIrreducible hqi := fun P hP ↦ by
    have hne : P ≠ Place.infty F := fun h ↦ hP (Or.inl h)
    rcases hopt : (Place.ratFuncEquivMonicIrreducible F).symm P with _ | ⟨q, hqm, hqi⟩
    · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at this
      exact absurd this hne
    · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
      rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at this
      exact ⟨q, hqm, hqi, by simp [toPoly, hopt], this⟩
  rw [monicTraceSum_def, ← sum_fiberwise_of_maps_to (t := monicIrredsLe F n) (g := toPoly)
    fun P hP ↦ by
      obtain ⟨hPdeg, hPnot⟩ := mem_filter.mp hP
      obtain ⟨q, hqm, hqi, hto, hPeq⟩ := htoPoly P hPnot
      rw [hto, mem_monicIrredsLe]
      exact ⟨hqm, hqi, by
        rw [← Place.degree_adicOfIrreducible hqi, ← hPeq]
        exact (Set.Finite.mem_toFinset _).mp hPdeg⟩]
  refine sum_congr rfl fun q hq ↦ ?_
  obtain ⟨hqm, hqi, hqle⟩ := mem_monicIrredsLe.mp hq
  set P := Place.adicOfIrreducible hqi
  have hP_deg : P.degree = q.natDegree := Place.degree_adicOfIrreducible hqi
  have hq_pos : 0 < q.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
  by_cases hq0 : q.coeff 0 = 0
  · have hPbad : P ∈ polyBadPlaces F := by
      refine Or.inr ?_
      have hXdvd : (X : F[X]) ∣ q := by
        simpa only [map_zero, sub_zero] using
          dvd_iff_isRoot.mpr (show q.IsRoot 0 by rwa [IsRoot, ← coeff_zero_eq_eval_zero])
      have hqX : q = X := eq_of_monic_of_associated hqm monic_X
        ((irreducible_X.associated_of_dvd hqi hXdvd).symm)
      subst hqX; rfl
    have hempty : T_F.filter (fun P' ↦ toPoly P' = q) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro P' hP'
      obtain ⟨hP'T, hto⟩ := mem_filter.mp hP'
      have hP'not : P' ∉ polyBadPlaces F := (mem_filter.mp hP'T).2
      obtain ⟨q', _, _, hto', hP'eq⟩ := htoPoly P' hP'not
      have : q' = q := hto'.symm.trans hto
      subst this
      exact hP'not (hP'eq ▸ hPbad)
    have hw0 : polyMixedWeight 1 χ g q = 0 := by rw [polyMixedWeight_def, ite_eq_left hq0]
    rw [hempty, sum_empty]
    by_cases hqn : q.natDegree ∣ n
    · simp [hqn, hw0, zero_pow (Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos).ne']
    · simp [hqn]
  · have hPgood : P ∉ polyBadPlaces F := by
      rintro (hinf | h0)
      · exact Place.adicOfIrreducible_ne_infty hqi hinf
      · have hass := (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hqi irreducible_X).mp h0
        exact hq0 (by simp [eq_of_monic_of_associated hqm monic_X hass])
    have hsing : T_F.filter (fun P' ↦ toPoly P' = q) = {P} := by
      ext P'
      simp only [mem_filter, mem_singleton, T_F, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨⟨_, hP'good⟩, hto⟩
        obtain ⟨q', _, _, hto', hP'eq⟩ := htoPoly P' hP'good
        have : q' = q := hto'.symm.trans hto
        subst this
        exact hP'eq
      · rintro rfl
        refine ⟨⟨by change P.degree ≤ n; rw [hP_deg]; exact hqle, hPgood⟩, ?_⟩
        simp only [toPoly, show P = Place.adicOfIrreducible hqi from rfl,
          Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible F ⟨q, hqm, hqi⟩]
    rw [hsing, sum_singleton, hP_deg]
    by_cases hqn : q.natDegree ∣ n
    · simp only [hqn, ↓reduceIte]
      have htr := placeFieldTraceEval_adicOfIrreducible_poly hqm hqi hg0
      have htriv : polyMixedWeight 1 χ g q =
          (χ (∑ i ∈ range (g.natDegree + 1), g.coeff i * polyTracePowerSum q i) : ℂ) := by
        have h1 : (-1 : F) ^ q.natDegree * q.coeff 0 ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hq0
        rw [polyMixedWeight_def, ite_eq_right hq0, MulChar.one_apply (isUnit_iff_ne_zero.mpr h1),
          one_mul]
      rw [htr, htriv, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    · simp [hqn]

/-- Ramification index bound in the cyclic Kummer extension $K = F(X)[Y]/(Y^d - X)$
($d \mid |F| - 1$): every place $Q$ of $K$ has ramification index over $F(X)$ dividing $d$, and
hence prime to $\mathrm{char}(F)$. -/
theorem kummer_poly_ramificationIdx_not_dvd_char {d : ℕ}
    (hd_pos : 0 < d) (hd : d ∣ Fintype.card F - 1)
    [Fact (Irreducible (X ^ d - C (ratFuncKummerElement F 1 0) : (RatFunc F)[X]))]
    (Q : Place F (AdjoinRoot (X ^ d - C (ratFuncKummerElement F 1 0) : (RatFunc F)[X]))) :
    Q.ramificationIdx (RatFunc F) ∣ d ∧ ¬ ringChar F ∣ Q.ramificationIdx (RatFunc F) := by
  set u := ratFuncKummerElement F 1 0
  let K := AdjoinRoot (X ^ d - C u : (RatFunc F)[X])
  set y : K := AdjoinRoot.root (X ^ d - C u : (RatFunc F)[X])
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  have hmon : (X ^ d - C u : (RatFunc F)[X]).Monic := monic_X_pow_sub_C u hd_pos.ne'
  have hy_pow : y ^ d = algebraMap (RatFunc F) K u := by
    have h0 := AdjoinRoot.eval₂_root (X ^ d - C u : (RatFunc F)[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0
    exact sub_eq_zero.mp h0
  have hgen : (RatFunc F)⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmon.ne_zero).finite
  have hfin : Module.finrank (RatFunc F) K = d := by
    rw [(AdjoinRoot.powerBasis hmon.ne_zero).finrank, AdjoinRoot.powerBasis_dim hmon.ne_zero,
      natDegree_X_pow_sub_C]
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_dvd_card_sub_one (F := F) hd_pos hd
  have hζ_rf : IsPrimitiveRoot (algebraMap F (RatFunc F) ζ) d :=
    hζ.map_of_injective (algebraMap F (RatFunc F)).injective
  have _ : IsGalois (RatFunc F) K := isGalois_of_pow_eq_of_adjoin_eq_top hζ_rf hy_pow hgen
  have hfund := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank
    (k := F) (F := RatFunc F) Q
  have hedvd : Q.ramificationIdx (RatFunc F) ∣ d := by
    have h1 : Q.ramificationIdx (RatFunc F) ∣ Module.finrank (RatFunc F) K := by
      rw [← hfund]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rwa [hfin] at h1
  refine ⟨hedvd, fun hpe ↦ ?_⟩
  exact natCast_ne_zero_of_dvd_card_sub_one hd ((ringChar.spec F d).mpr (hpe.trans hedvd))

private lemma norm_le_sqrt_of_eval_zetaPoly {K : Type*} [Field K] [Algebra F K]
    (hK : IsFunctionField F K) (hex : IsIntegrallyClosedIn F K) {ω : ℂ}
    (h0 : ((zetaPolynomial F K).map (Int.castRingHom ℂ)).eval ω⁻¹ = 0) :
    ‖ω‖ ≤ Real.sqrt (Fintype.card F) := by
  have haev : aeval ω⁻¹ (zetaPolynomial F K) = 0 := by
    rw [aeval_def, ← eval_map]; exact h0
  have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hK hex haev
  rw [norm_inv, inv_inj, Nat.card_eq_fintype_card] at hnorm
  exact hnorm.le

private lemma norm_le_sqrt_of_eval_one_sub_C_mul_X_pow {d : ℕ} (hd : 0 < d) {ζ ω : ℂ}
    (hζ : ‖ζ‖ = 1) (h0 : (1 - C ζ * (X : ℂ[X]) ^ d).eval ω⁻¹ = 0) :
    ‖ω‖ ≤ Real.sqrt (Fintype.card F) := by
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero] at h0
  have h1 : ‖ω⁻¹‖ ^ d = 1 := by
    have hn := congrArg norm h0.symm
    rwa [norm_mul, hζ, one_mul, norm_pow, norm_one] at hn
  have hnorm_inv : ‖ω⁻¹‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ (norm_nonneg _) hlt hd.ne').ne h1
    · exact (one_lt_pow₀ hgt hd.ne').ne' h1
  rw [norm_inv, inv_eq_one] at hnorm_inv
  exact hnorm_inv ▸ Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))

private lemma prod_twistedEulerFactor_eq_seqZeta {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (ζ : ι → ℂ) (hpos : ∀ i ∈ S, 0 < deg i) :
    (∏ i ∈ S, twistedEulerFactor (deg i) (ζ i)) =
      PowerSeries.seqZeta (fun n ↦ ∑ i ∈ S, if deg i ∣ n then (deg i : ℂ) * (ζ i) ^ (n / deg i)
        else 0) := by
  rw [PowerSeries.seqZeta_sum]
  exact prod_congr rfl fun i hi ↦ twistedEulerFactor_eq_seqZeta (hpos i hi) (ζ i)

private lemma prod_twistedEulerFactor_mul_one_sub {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (ζ : ι → ℂ) (hpos : ∀ i ∈ S, 0 < deg i) :
    (∏ i ∈ S, twistedEulerFactor (deg i) (ζ i)) *
      (∏ i ∈ S, (1 - PowerSeries.C (ζ i) * PowerSeries.X ^ deg i)) = 1 := by
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i hi ↦ twistedEulerFactor_mul_one_sub (hpos i hi) (ζ i)

private lemma mul_cancel_euler {M : Type*} [CommMonoid M] {LK LF EF BF EK BK PM : M}
    (hF : EF * BF = 1) (hK : EK * BK = 1) (hrel : LK * EF = LF * EK * PM) :
    LK * BK = LF * BF * PM := by
  calc LK * BK = (LK * EF) * BF * BK := by rw [mul_assoc LK EF BF, hF, mul_one]
    _ = LF * (EK * BK) * BF * PM := by rw [hrel]; ac_rfl
    _ = LF * BF * PM := by rw [hK, mul_one]

private lemma exists_poly_artinSchreierFieldLSeries (p : ℕ) [Fact p.Prime] [CharP F p]
    {K : Type*} [Field K] [Algebra F K]
    (hK : IsFunctionField F K) (hexK : IsIntegrallyClosedIn F K)
    (S : Finset (Place F K)) (m : Place F K → ℕ) (hS : S.Nonempty)
    {f : K} (hord : ∀ Q ∈ S, Q.ord f = -(m Q : ℤ))
    (hprime : ∀ Q ∈ S, ¬ p ∣ m Q) (hreg : ∀ Q : Place F K, Q ∉ S → f ∈ Q.integers) :
    ∃ P : ℂ[X], ((P : ℂ[X]) : PowerSeries ℂ) = artinSchreierFieldLSeries p S f 1 ∧
      ∀ ω : ℂ, P.eval ω⁻¹ = 0 → ‖ω‖ ≤ Real.sqrt (Fintype.card F) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨Q₀, hQ₀⟩ := hS
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have hm0 : 0 < m Q₀ := Nat.pos_of_ne_zero fun h0 ↦ hprime Q₀ hQ₀ (h0 ▸ dvd_zero p)
  have hord₀_neg : Q₀.ord f < 0 := by rw [hord Q₀ hQ₀]; omega
  have hord₀_ndvd : ¬ (p : ℤ) ∣ Q₀.ord f := by
    rw [hord Q₀ hQ₀, dvd_neg]; exact_mod_cast hprime Q₀ hQ₀
  have _ : Fact (Irreducible (X ^ p - X - C f : K[X])) :=
    ⟨ArtinSchreier.irreducible_X_pow_sub_X_sub_C p <|
      ne_pow_sub_self_of_exists_reduced_artinSchreier_pole (v := Q₀.valuation) p
        ⟨0, by simpa only [zero_pow hp.ne_zero, sub_self, sub_zero, Place.ord_valuation]
            using hord₀_neg,
          by simpa only [zero_pow hp.ne_zero, sub_self, sub_zero, Place.ord_valuation]
            using hord₀_ndvd⟩⟩
  let E := AdjoinRoot (X ^ p - X - C f : K[X])
  set z : E := AdjoinRoot.root (X ^ p - X - C f : K[X])
  have hz : z ^ p - z = algebraMap K E f := ArtinSchreier.root_pow_sub_root_of_dvd dvd_rfl
  have hgenE : K⟮z⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  let _ := ArtinSchreier.isSplittingField hz hgenE
  have _ : FiniteDimensional K E := IsSplittingField.finiteDimensional E (X ^ p - X - C f)
  have hE : IsFunctionField F E := hK.finite_extension
  have hexE : IsIntegrallyClosedIn F E :=
    isIntegrallyClosedIn_of_exists_reduced_artinSchreier_pole hK hexK p hgenE hz Q₀
      ⟨0, by simpa only [zero_pow hp.ne_zero, sub_self, sub_zero] using hord₀_neg,
        by simpa only [zero_pow hp.ne_zero, sub_self, sub_zero] using hord₀_ndvd⟩
  set M_int : ℤ := 2 * (genus F K : ℤ) - 2 + ∑ Q ∈ S, ((m Q : ℤ) + 1) * (Q.degree : ℤ)
  have hM_nn : 0 ≤ M_int := by
    have ht := single_le_sum (f := fun Q ↦ ((m Q : ℤ) + 1) * (Q.degree : ℤ))
      (fun Q _ ↦ mul_nonneg (by positivity) (Nat.cast_nonneg _)) hQ₀
    have h2 : (2 : ℤ) ≤ ((m Q₀ : ℤ) + 1) * (Q₀.degree : ℤ) := by
      nlinarith [Q₀.one_le_degree_of_isFunctionField hK]
    omega
  set M : ℕ := M_int.toNat
  let PK : ZMod p → ℂ[X] := fun a ↦
    ∑ i ∈ range (M + 1), monomial i (PowerSeries.coeff i (artinSchreierFieldLSeries p S f a))
  have hPK_coe : ∀ a : ZMod p, a ≠ 0 →
      ((PK a : ℂ[X]) : PowerSeries ℂ) = artinSchreierFieldLSeries p S f a := fun a ha ↦ by
    ext n; rw [coeff_coe]
    simp only [PK, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq, mem_range, Nat.lt_succ_iff]
    split_ifs with hle
    · rfl
    · exact (coeff_artinSchreierFieldLSeries_eq_zero_of_gt p hK hexK S m ⟨Q₀, hQ₀⟩
        hord hprime hreg ha (by omega)).symm
  have hPK1_dvd : PK 1 ∣ (zetaPolynomial F E).map (Int.castRingHom ℂ) := by
    have hpoly : (zetaPolynomial F E).map (Int.castRingHom ℂ) =
        (zetaPolynomial F K).map (Int.castRingHom ℂ) * ∏ a ∈ univ.erase (0 : ZMod p), PK a :=
      coe_injective ℂ <| by
        rw [zetaPolynomial_artinSchreierField_eq_prod p hK hexK hgenE hz S m ⟨Q₀, hQ₀⟩
          hord hprime hreg]
        change _ = coeToPowerSeries.ringHom _
        rw [map_mul, map_prod]
        exact congrArg _ (prod_congr rfl fun a ha ↦ (hPK_coe a (mem_erase.mp ha).1).symm)
    rw [hpoly]
    exact (dvd_prod_of_mem PK (mem_erase.mpr ⟨one_ne_zero, mem_univ 1⟩)).mul_left _
  refine ⟨PK 1, hPK_coe 1 one_ne_zero, fun ω hω ↦ ?_⟩
  obtain ⟨R, hR⟩ := hPK1_dvd
  refine norm_le_sqrt_of_eval_zetaPoly hE hexE ?_
  rw [hR, eval_mul, hω, zero_mul]

private lemma artinSchreierFieldTraceSum_eq_bad_add_good (p : ℕ) [Fact p.Prime]
    {F₀ K : Type*} [Field F₀] [Finite F₀] [CharP F₀ p]
    [Field K] [Algebra F₀ K] [DecidableEq (Place F₀ K)]
    (hK : IsFunctionField F₀ K) {Sf Sbad : Finset (Place F₀ K)} (hsub : Sf ⊆ Sbad)
    (f : K) {n : ℕ} (hn : 0 < n) :
    artinSchreierFieldTraceSum p Sf f 1 n =
      (∑ Q ∈ Sbad \ Sf,
        if Q.degree ∣ n then
          (Q.degree : ℂ) *
            (FiniteField.traceAddChar p F₀ (placeFieldTraceEval Q f) : ℂ) ^ (n / Q.degree)
        else 0) +
      ∑ Q ∈ (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ Sbad),
        if Q.degree ∣ n then
          (Q.degree : ℂ) *
            (FiniteField.traceAddChar p F₀ (placeFieldTraceEval Q f) : ℂ) ^ (n / Q.degree)
        else 0 := by
  have h_one_val : (1 : ZMod p).val = 1 := by
    have _ : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩; exact ZMod.val_one p
  let Sdeg := (Place.finite_setOf_degree_le hK n).toFinset
  have hsupp : (Function.support fun Q : Place F₀ K ↦
      if Q ∉ Sf ∧ Q.degree ∣ n then
        (Q.degree : ℂ) * (FiniteField.traceAddChar p F₀ (placeFieldTraceEval Q f)) ^
          ((1 : ZMod p).val * (n / Q.degree)) else 0) ⊆
      (Sdeg : Set (Place F₀ K)) := fun Q hQ ↦ by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
    exact mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hQ.1.2))
  rw [artinSchreierFieldTraceSum_def, finsum_eq_sum_of_support_subset _ hsupp]
  set ζ : Place F₀ K → ℂ := fun Q ↦ (FiniteField.traceAddChar p F₀ (placeFieldTraceEval Q f) : ℂ)
  have hsimp : (∑ Q ∈ Sdeg,
      if Q ∉ Sf ∧ Q.degree ∣ n then
        (Q.degree : ℂ) * (FiniteField.traceAddChar p F₀ (placeFieldTraceEval Q f)) ^
          ((1 : ZMod p).val * (n / Q.degree)) else 0) =
      ∑ Q ∈ Sdeg.filter (· ∉ Sf),
        if Q.degree ∣ n then (Q.degree : ℂ) * (ζ Q) ^ (n / Q.degree) else 0 := by
    rw [← sum_filter_add_sum_filter_not Sdeg (· ∉ Sf)]
    have hz : (∑ Q ∈ Sdeg.filter (fun Q ↦ ¬ Q ∉ Sf),
        if Q ∉ Sf ∧ Q.degree ∣ n then
          (Q.degree : ℂ) * (FiniteField.traceAddChar p F₀ (placeFieldTraceEval Q f)) ^
            ((1 : ZMod p).val * (n / Q.degree)) else 0) = 0 :=
      sum_eq_zero fun Q hQ ↦ by simp [(mem_filter.mp hQ).2]
    rw [hz, add_zero]
    exact sum_congr rfl fun Q hQ ↦ by
      simp only [(mem_filter.mp hQ).2, not_false_eq_true, true_and, h_one_val, one_mul, ζ]
  rw [hsimp, ← sum_filter_add_sum_filter_not _ (· ∈ Sbad)]
  congr 1
  · refine sum_subset (fun Q hQ ↦ by
      obtain ⟨hQ1, hQ2⟩ := mem_filter.mp hQ
      exact mem_sdiff.mpr ⟨hQ2, (mem_filter.mp hQ1).2⟩) fun Q hQ hnot ↦ ?_
    by_cases hdvd : Q.degree ∣ n
    · exfalso; apply hnot
      obtain ⟨hQ1, hQ2⟩ := mem_sdiff.mp hQ
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hdvd), hQ2⟩, hQ1⟩
    · simp [hdvd]
  · refine sum_congr (by ext Q; simp only [mem_filter]; exact
      ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun hSf ↦ h2 (hsub hSf)⟩, h2⟩⟩)
      fun _ _ ↦ rfl

private lemma norm_sum_mulChar_mul_addChar_poly_le_zero_const [DecidableEq F]
    {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {g : F[X]} (hg0 : g.coeff 0 = 0)
    (hg_deg : 1 ≤ g.natDegree) (hg_char : ¬ ringChar F ∣ g.natDegree) :
    ‖∑ x ∈ univ.erase (0 : F), χ x * (ψ (g.eval x) : ℂ)‖ ≤
      (g.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP F p := ringChar.charP F
  obtain ⟨c, rfl, hc_iff⟩ := exists_mulShift_traceAddChar_eq p ψ
  have hc : c ≠ 0 := hc_iff.mpr hψ
  have hd_ge2 : 2 ≤ orderOf χ := by
    have := orderOf_mulChar_pos χ
    have : orderOf χ ≠ 1 := fun h1 ↦ hχ (orderOf_eq_one_iff.mp h1)
    omega
  set d := orderOf χ
  have hd_pos : 0 < d := by omega
  have hd_dvd := orderOf_mulChar_dvd_card_sub_one χ
  have hgcd : Nat.gcd d (Nat.gcd 1 0) = 1 := by simp
  set uK := ratFuncKummerElement F 1 0
  have _ : Fact (Irreducible (X ^ d - C uK : (RatFunc F)[X])) :=
    ⟨irreducible_X_pow_sub_C_ratFuncKummer hd_pos hd_dvd hgcd⟩
  let K := AdjoinRoot (X ^ d - C uK : (RatFunc F)[X])
  have hmonK : (X ^ d - C uK : (RatFunc F)[X]).Monic := monic_X_pow_sub_C uK hd_pos.ne'
  have _ : FiniteDimensional (RatFunc F) K := (AdjoinRoot.powerBasis hmonK.ne_zero).finite
  have hF : IsFunctionField F (RatFunc F) := IsFunctionField.ratFunc F
  have hK : IsFunctionField F K := hF.finite_extension
  have hexK : IsIntegrallyClosedIn F K :=
    isIntegrallyClosedIn_adjoinRoot_ratFuncKummer hd_pos hd_dvd hgcd
  set fF : RatFunc F := algebraMap F[X] (RatFunc F) (C c * g)
  set fK : K := algebraMap (RatFunc F) K fF
  set Pinf : Place F (RatFunc F) := Place.infty F
  set P0 : Place F (RatFunc F) := Place.adicOfIrreducible (irreducible_X (R := F))
  set SfF : Finset (Place F (RatFunc F)) := {Pinf}
  have hCg_deg : (C c * g).natDegree = g.natDegree :=
    natDegree_C_mul hc
  have hord_SfF : ∀ P ∈ SfF, P.ord fF = -(g.natDegree : ℤ) := fun P hP ↦ by
    rw [mem_singleton.mp hP, Place.ord_infty, RatFunc.intDegree_polynomial, hCg_deg]
  have hreg_SfF : ∀ P : Place F (RatFunc F), P ∉ SfF → fF ∈ P.integers := fun P hP ↦ by
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hqi, rfl⟩
    · exact absurd (mem_singleton_self _) hP
    · exact algebraMap_mem_integers_adicOfIrreducible hqi (C c * g)
  set SfK : Finset (Place F K) :=
    SfF.biUnion fun P ↦
      (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
  have hmem_SfK : ∀ Q : Place F K, Q ∈ SfK ↔ Q.restrict F (RatFunc F) ∈ SfF := fun Q ↦ by
    simp only [SfK, mem_biUnion, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨P, hP, hQr⟩ ↦ hQr ▸ hP, fun h ↦ ⟨Q.restrict F (RatFunc F), h, rfl⟩⟩
  obtain ⟨Q₀, hQ₀⟩ : SfK.Nonempty := by
    obtain ⟨Qinf, hQinf⟩ := Place.restrict_surjective_of_finiteDimensional (k' := F) (F' := K)
      hF hK Pinf
    dsimp only at hQinf
    exact ⟨Qinf, (hmem_SfK Qinf).mpr (by rw [hQinf]; exact mem_singleton_self _)⟩
  set mK : Place F K → ℕ := fun Q ↦ Q.ramificationIdx (RatFunc F) * g.natDegree
  have hord_SfK : ∀ Q ∈ SfK, Q.ord fK = -(mK Q : ℤ) := fun Q hQ ↦ by
    rw [Place.ord_algebraMap_restrict F (RatFunc F) Q fF,
      hord_SfF _ ((hmem_SfK Q).mp hQ), Nat.cast_mul]; ring
  have hprime_SfK : ∀ Q ∈ SfK, ¬ p ∣ mK Q := fun Q _ hdiv ↦ by
    rcases hp.dvd_mul.mp hdiv with hram | hdeg
    · exact (kummer_poly_ramificationIdx_not_dvd_char hd_pos hd_dvd Q).2 hram
    · exact hg_char hdeg
  have hreg_SfK : ∀ Q : Place F K, Q ∉ SfK → fK ∈ Q.integers := fun Q hQ ↦ by
    rw [← Place.mem_integers_restrict_iff F (RatFunc F) Q fF]
    exact hreg_SfF _ (mt (hmem_SfK Q).mpr hQ)
  obtain ⟨PK1, hPK1_coe, hPK1_root⟩ :=
    exists_poly_artinSchreierFieldLSeries p hK hexK SfK mK ⟨Q₀, hQ₀⟩ hord_SfK hprime_SfK hreg_SfK
  obtain ⟨PF, hPF_coe, _⟩ :=
    exists_poly_artinSchreierFieldLSeries p hF isIntegrallyClosedIn_ratFunc SfF
      (fun _ ↦ g.natDegree) ⟨Pinf, mem_singleton_self _⟩ hord_SfF (fun _ _ ↦ hg_char) hreg_SfF
  set S_badF : Finset (Place F (RatFunc F)) := {Pinf, P0}
  have hmem_SbadF : ∀ P : Place F (RatFunc F), P ∈ S_badF ↔ P ∈ polyBadPlaces F := fun P ↦ by
    simp only [S_badF, mem_insert, mem_singleton, polyBadPlaces, Set.mem_ofPred_eq]; rfl
  set S_badK : Finset (Place F K) :=
    S_badF.biUnion fun P ↦
      (Place.finite_setOf_restrict_eq F (RatFunc F) (k' := F) (F' := K) P).toFinset
  have hmem_SbadK : ∀ Q : Place F K, Q ∈ S_badK ↔ Q.restrict F (RatFunc F) ∈ polyBadPlaces F :=
    fun Q ↦ by
      simp only [S_badK, mem_biUnion, Set.Finite.mem_toFinset, hmem_SbadF]
      exact ⟨fun ⟨P, hP, hQr⟩ ↦ hQr ▸ hP, fun h ↦ ⟨Q.restrict F (RatFunc F), h, rfl⟩⟩
  set R_F : Finset (Place F (RatFunc F)) := S_badF \ SfF
  set R_K : Finset (Place F K) := S_badK \ SfK
  have hSfF_sub : SfF ⊆ S_badF := fun P hP ↦ by
    rw [mem_singleton.mp hP]; exact mem_insert_self _ _
  have hSfK_sub : SfK ⊆ S_badK := fun Q hQ ↦
    (hmem_SbadK Q).mpr (by
      have hmem := (hmem_SfK Q).mp hQ
      rw [mem_singleton.mp hmem]; exact Or.inl rfl)
  have hRF_pos : ∀ P ∈ R_F, 0 < P.degree := fun P _ ↦ P.one_le_degree_of_isFunctionField hF
  have hRK_pos : ∀ Q ∈ R_K, 0 < Q.degree := fun Q _ ↦ Q.one_le_degree_of_isFunctionField hK
  set ζF : Place F (RatFunc F) → ℂ := fun P ↦
    (FiniteField.traceAddChar p F (placeFieldTraceEval P fF) : ℂ)
  set ζK : Place F K → ℂ := fun Q ↦
    (FiniteField.traceAddChar p F (placeFieldTraceEval Q fK) : ℂ)
  have hfF_scale : fF = algebraMap F (RatFunc F) c * algebraMap F[X] (RatFunc F) g := by
    simp [fF, map_mul, RatFunc.algebraMap_C]
  have hfK_scale : fK = algebraMap F K c *
      algebraMap (RatFunc F) K (algebraMap F[X] (RatFunc F) g) := by
    change algebraMap (RatFunc F) K fF = _
    rw [hfF_scale, map_mul, ← IsScalarTower.algebraMap_apply F (RatFunc F) K]
  have htrace_rel : ∀ n : ℕ, 0 < n →
      artinSchreierFieldTraceSum p SfK fK 1 n +
        (∑ P ∈ R_F, if P.degree ∣ n then (P.degree : ℂ) * (ζF P) ^ (n / P.degree) else 0) =
      artinSchreierFieldTraceSum p SfF fF 1 n +
        (∑ Q ∈ R_K, if Q.degree ∣ n then (Q.degree : ℂ) * (ζK Q) ^ (n / Q.degree) else 0) +
        ∑ j ∈ Ico 1 d, monicTraceSum
          (polyMixedWeight (χ ^ j) ((FiniteField.traceAddChar p F).mulShift c) g) n := by
    intro n hn
    have hK_split : artinSchreierFieldTraceSum p SfK fK 1 n =
        (∑ Q ∈ R_K, if Q.degree ∣ n then (Q.degree : ℂ) * (ζK Q) ^ (n / Q.degree) else 0) +
        (monicTraceSum (polyMixedWeight 1 ((FiniteField.traceAddChar p F).mulShift c) g) n +
          ∑ j ∈ Ico 1 d, monicTraceSum
            (polyMixedWeight (χ ^ j) ((FiniteField.traceAddChar p F).mulShift c) g) n) := by
      rw [artinSchreierFieldTraceSum_eq_bad_add_good p hK hSfK_sub fK hn]
      congr 1
      refine Eq.trans ?_ (kummer_poly_good_finite_place_trace_sum χ
        ((FiniteField.traceAddChar p F).mulShift c) hg0 hn)
      refine sum_bij (fun Q _ ↦ Q) (fun Q hQ ↦ ?_) (fun _ _ _ _ h ↦ h) (fun Q hQ ↦ ⟨Q, ?_, rfl⟩)
        (fun Q _ ↦ ?_)
      · obtain ⟨h1, h2⟩ := mem_filter.mp hQ
        exact (@mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨h1, (hmem_SbadK Q).not.mp h2⟩
      · obtain ⟨h1, h2⟩ := (@mem_filter _ _ (Classical.decPred _) _ _).mp hQ
        exact mem_filter.mpr ⟨h1, (hmem_SbadK Q).not.mpr h2⟩
      · split_ifs with hdvd
        · congr 1
          rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, hfK_scale,
            placeFieldTraceEval_smul Q c, AddChar.mulShift_apply]
          congr 1; ring
        · rfl
    have hF_split : artinSchreierFieldTraceSum p SfF fF 1 n =
        (∑ P ∈ R_F, if P.degree ∣ n then (P.degree : ℂ) * (ζF P) ^ (n / P.degree) else 0) +
        monicTraceSum (polyMixedWeight 1 ((FiniteField.traceAddChar p F).mulShift c) g) n := by
      rw [artinSchreierFieldTraceSum_eq_bad_add_good p hF hSfF_sub fF hn]
      congr 1
      refine Eq.trans ?_ (good_finite_place_poly_trace_sum_ratFunc
        ((FiniteField.traceAddChar p F).mulShift c) hg0 hn)
      refine sum_bij (fun P _ ↦ P) (fun P hP ↦ ?_) (fun _ _ _ _ h ↦ h) (fun P hP ↦ ⟨P, ?_, rfl⟩)
        (fun P _ ↦ ?_)
      · obtain ⟨h1, h2⟩ := mem_filter.mp hP
        exact (@mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨h1, (hmem_SbadF P).not.mp h2⟩
      · obtain ⟨h1, h2⟩ := (@mem_filter _ _ (Classical.decPred _) _ _).mp hP
        exact mem_filter.mpr ⟨h1, (hmem_SbadF P).not.mpr h2⟩
      · split_ifs with hdvd
        · congr 1
          rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, hfF_scale,
            placeFieldTraceEval_smul P c, AddChar.mulShift_apply]
          congr 1; ring
        · rfl
    rw [hK_split, hF_split]; ring
  have hL_rel :
      artinSchreierFieldLSeries p SfK fK 1 * (∏ P ∈ R_F, twistedEulerFactor P.degree (ζF P)) =
        artinSchreierFieldLSeries p SfF fF 1 * (∏ Q ∈ R_K, twistedEulerFactor Q.degree (ζK Q)) *
          ∏ j ∈ Ico 1 d, polyMixedLSeries (χ ^ j)
            ((FiniteField.traceAddChar p F).mulShift c) g := by
    rw [artinSchreierFieldLSeries_def, artinSchreierFieldLSeries_def,
      prod_twistedEulerFactor_eq_seqZeta R_F Place.degree ζF hRF_pos,
      prod_twistedEulerFactor_eq_seqZeta R_K Place.degree ζK hRK_pos]
    simp_rw [polyMixedLSeries_eq_seqZeta]
    rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply,
      ← PowerSeries.seqZeta_add_apply]
    refine PowerSeries.seqZeta_congr fun n hn ↦ ?_
    exact htrace_rel n (Nat.pos_of_ne_zero hn)
  have hcoe_L : ∀ j ∈ Ico 1 d,
      ((polyMixedLPoly (χ ^ j) ((FiniteField.traceAddChar p F).mulShift c)
          g g.natDegree : ℂ[X]) : PowerSeries ℂ) =
        polyMixedLSeries (χ ^ j) ((FiniteField.traceAddChar p F).mulShift c) g := fun j hj ↦ by
    have hpow_ne : χ ^ j ≠ 1 := fun h1 ↦ by
      have hdvd_j : d ∣ j := orderOf_dvd_of_pow_eq_one h1
      have hpos_j : 0 < j := (mem_Ico.mp hj).1
      have hlt_j : j < d := (mem_Ico.mp hj).2
      have hle : d ≤ j := Nat.le_of_dvd hpos_j hdvd_j
      omega
    exact coe_polyMixedLPoly_eq hpow_ne _ g
  have hpoly_ps :
      ((PK1 * ∏ Q ∈ R_K, (1 - C (ζK Q) * (X : ℂ[X]) ^ Q.degree) : ℂ[X]) : PowerSeries ℂ) =
      ((PF * (∏ P ∈ R_F, (1 - C (ζF P) * (X : ℂ[X]) ^ P.degree)) *
          ∏ j ∈ Ico 1 d, polyMixedLPoly (χ ^ j)
            ((FiniteField.traceAddChar p F).mulShift c) g g.natDegree : ℂ[X]) : PowerSeries ℂ) := by
    change coeToPowerSeries.ringHom _ = coeToPowerSeries.ringHom _
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, coeToPowerSeries.ringHom_apply,
      coe_C, coe_X]
    rw [hPK1_coe, hPF_coe, prod_congr rfl hcoe_L]
    exact mul_cancel_euler
      (prod_twistedEulerFactor_mul_one_sub R_F Place.degree ζF hRF_pos)
      (prod_twistedEulerFactor_mul_one_sub R_K Place.degree ζK hRK_pos) hL_rel
  set P := polyMixedLPoly χ ((FiniteField.traceAddChar p F).mulShift c) g g.natDegree
  have hP_dvd : P ∣ PK1 * ∏ Q ∈ R_K, (1 - C (ζK Q) * (X : ℂ[X]) ^ Q.degree) := by
    rw [coe_injective ℂ hpoly_ps]
    have hdvd := dvd_prod_of_mem
      (fun j ↦ polyMixedLPoly (χ ^ j) ((FiniteField.traceAddChar p F).mulShift c) g g.natDegree)
      (mem_Ico.mpr ⟨le_rfl, hd_ge2⟩)
    rw [pow_one] at hdvd; exact hdvd.mul_left _
  have hP_c1 : P.coeff 1 = ∑ x ∈ univ.erase (0 : F),
      χ x * (((FiniteField.traceAddChar p F).mulShift c (g.eval x)) : ℂ) := by
    rw [coeff_polyMixedLPoly, ite_eq_left hg_deg, coeff_one_polyMixedLSeries χ _ hg0]
  rw [← hP_c1]
  refine norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg _)
    (coeff_zero_polyMixedLPoly _ _ _ _)
    (natDegree_polyMixedLPoly_le _ _ _ _) fun ω _ hω_eval ↦ ?_
  obtain ⟨R, hR⟩ := hP_dvd
  have hev : (PK1 * ∏ Q ∈ R_K, (1 - C (ζK Q) * (X : ℂ[X]) ^ Q.degree)).eval ω⁻¹ = 0 := by
    rw [hR, eval_mul, hω_eval, zero_mul]
  rcases mul_eq_zero.mp (by rwa [eval_mul] at hev) with hPK0 | hbad0
  · exact hPK1_root ω hPK0
  · rw [eval_prod, prod_eq_zero_iff] at hbad0; obtain ⟨Q, hQ, hQ0⟩ := hbad0
    exact norm_le_sqrt_of_eval_one_sub_C_mul_X_pow (hRK_pos Q hQ)
      (norm_traceAddChar_eq_one' p _) hQ0

end KummerMixedPolyBound

/-- **Mixed multiplicative-additive polynomial Weil bound over an arbitrary finite field**:
for any finite field $F$, multiplicative character $\chi : F^\times \to \mathbb{C}^\times$
(extended by $\chi(0) = 0$), nontrivial additive character $\psi : F \to \mathbb{C}^\times$, and
polynomial $g \in F[X]$ with $1 \le \deg g$ and $\mathrm{char}(F) \nmid \deg g$,
$$\left\|\sum_{x \in F^\times} \chi(x)\,\psi(g(x))\right\| \le (\deg g)\sqrt{|F|}.$$ -/
theorem norm_sum_mulChar_mul_addChar_poly_le {F : Type*} [Field F] [Fintype F]
    (χ : MulChar F ℂ) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {g : F[X]}
    (hg_deg : 1 ≤ g.natDegree) (hg_char : ¬ ringChar F ∣ g.natDegree) :
    ‖∑ x ∈ let _ := Classical.decEq F; univ.erase (0 : F), χ x * (ψ (g.eval x) : ℂ)‖ ≤
      (g.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  by_cases hχ : χ = 1
  · subst hχ
    have hsplit : (∑ x ∈ univ.erase (0 : F), (1 : MulChar F ℂ) x * (ψ (g.eval x) : ℂ)) =
        (∑ x : F, (ψ (g.eval x) : ℂ)) - (ψ (g.eval 0) : ℂ) := by
      have h1 : ∀ x ∈ univ.erase (0 : F),
          (1 : MulChar F ℂ) x * (ψ (g.eval x) : ℂ) = (ψ (g.eval x) : ℂ) := fun x hx ↦ by
        rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (mem_erase.mp hx).1), one_mul]
      rw [sum_congr rfl h1, ← add_sum_erase univ (fun x : F ↦ (ψ (g.eval x) : ℂ)) (mem_univ 0)]
      ring
    have hbound := norm_sum_addChar_poly_le hψ hg_deg hg_char
    have hsqrt_ge1 : 1 ≤ Real.sqrt (Fintype.card F) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := F))
    calc ‖∑ x ∈ univ.erase (0 : F), (1 : MulChar F ℂ) x * (ψ (g.eval x) : ℂ)‖
        = ‖(∑ x : F, (ψ (g.eval x) : ℂ)) - (ψ (g.eval 0) : ℂ)‖ := by rw [hsplit]
      _ ≤ ‖∑ x : F, (ψ (g.eval x) : ℂ)‖ + ‖(ψ (g.eval 0) : ℂ)‖ := norm_sub_le _ _
      _ ≤ ((g.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) + 1 := by
          rw [norm_addChar_eq_one ψ (g.eval 0)]; exact add_le_add hbound le_rfl
      _ ≤ ((g.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) +
          1 * Real.sqrt (Fintype.card F) := by linarith
      _ = (g.natDegree : ℝ) * Real.sqrt (Fintype.card F) := by
          rw [← add_mul, ← Nat.cast_add_one, Nat.sub_add_cancel hg_deg]
  · set g₀ : F[X] := g - C (g.coeff 0)
    have hg₀_coeff0 : g₀.coeff 0 = 0 := by simp [g₀]
    have hg₀_deg : g₀.natDegree = g.natDegree := by
      refine natDegree_sub_eq_left_of_natDegree_lt ?_
      rw [natDegree_C]; omega
    have hsum_eq : (∑ x ∈ univ.erase (0 : F), χ x * (ψ (g.eval x) : ℂ)) =
        (ψ (g.coeff 0) : ℂ) * ∑ x ∈ univ.erase (0 : F), χ x * (ψ (g₀.eval x) : ℂ) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      have heval : g.eval x = g.coeff 0 + g₀.eval x := by simp [g₀]
      rw [heval, AddChar.map_add_eq_mul]; ring
    rw [hsum_eq, norm_mul, norm_addChar_eq_one ψ (g.coeff 0), one_mul]
    have hres := norm_sum_mulChar_mul_addChar_poly_le_zero_const hχ hψ hg₀_coeff0
      (hg₀_deg.symm ▸ hg_deg) (hg₀_deg.symm ▸ hg_char)
    rwa [hg₀_deg] at hres

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for `norm_sum_addChar_poly_le` over $\mathbb{F}_8 = \mathrm{GF}(2^3)$
with $g(X) = X^3 + X$ ($\deg g = 3$, $2 \nmid 3$). -/
theorem nonvacuity_poly_sum_galoisField_eight :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite _
    let ψ := FiniteField.traceAddChar 2 (GaloisField 2 3)
    let g : (GaloisField 2 3)[X] := X ^ 3 + X
    ψ ≠ 1 ∧ 1 ≤ g.natDegree ∧ ¬ ringChar (GaloisField 2 3) ∣ g.natDegree ∧
      ‖∑ x : GaloisField 2 3, (ψ (g.eval x) : ℂ)‖ ≤
        ((g.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card (GaloisField 2 3)) := by
  intro hF2 hFin ψ g
  have hψ : ψ ≠ 1 := FiniteField.traceAddChar_ne_one 2 (GaloisField 2 3)
  have hdeg : g.natDegree = 3 := by
    have h1 : (X : (GaloisField 2 3)[X]).natDegree < (X ^ 3 : (GaloisField 2 3)[X]).natDegree := by
      simp
    rw [show g = X ^ 3 + X from rfl, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hrc : ringChar (GaloisField 2 3) = 2 := ringChar.eq (GaloisField 2 3) 2
  have hnd : ¬ ringChar (GaloisField 2 3) ∣ g.natDegree := by rw [hrc, hdeg]; decide
  exact ⟨hψ, by omega, hnd, norm_sum_addChar_poly_le hψ (by omega) hnd⟩

/-- Non-vacuity witness for `norm_sum_mulChar_mul_addChar_poly_le` over $\mathbb{F}_5$
using the quadratic character, `ZMod.stdAddChar`, and $g(X) = X^3 + X$. -/
theorem nonvacuity_mixed_poly_sum_zmod_five :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let χ0 : ZMod 5 → ℤ := fun x ↦ if x = 0 then 0 else if x = 1 ∨ x = 4 then 1 else -1
    let χ : MulChar (ZMod 5) ℂ :=
      { toFun := fun x ↦ (χ0 x : ℂ)
        map_one' := by exact_mod_cast (by decide : χ0 1 = 1)
        map_mul' := fun a b ↦ by
          have h : χ0 (a * b) = χ0 a * χ0 b := by revert a b; decide
          rw [h, Int.cast_mul]
        map_nonunit' := fun a ha ↦ by
          have ha0 : a = 0 := not_not.mp (mt isUnit_iff_ne_zero.mpr ha)
          simp [χ0, ha0] }
    let ψ : AddChar (ZMod 5) ℂ := ZMod.stdAddChar
    let g : (ZMod 5)[X] := X ^ 3 + X
    χ ≠ 1 ∧ ψ ≠ 1 ∧ 1 ≤ g.natDegree ∧ ¬ ringChar (ZMod 5) ∣ g.natDegree ∧
      ‖∑ x ∈ univ.erase (0 : ZMod 5), χ x * (ψ (g.eval x) : ℂ)‖ ≤
        (g.natDegree : ℝ) * Real.sqrt (Fintype.card (ZMod 5)) := by
  intro hF5 χ0 χ ψ g
  have hχ : χ ≠ 1 := fun h1 ↦ by
    have h2 := congrArg (fun c : MulChar (ZMod 5) ℂ ↦ c (2 : ZMod 5)) h1
    have hc2 : χ (2 : ZMod 5) = -1 := by
      have : χ0 2 = -1 := by decide
      change (χ0 2 : ℂ) = -1
      rw [this]; norm_num
    have h12 : (1 : MulChar (ZMod 5) ℂ) (2 : ZMod 5) = 1 :=
      MulChar.one_apply (isUnit_iff_ne_zero.mpr (by decide))
    rw [hc2, h12] at h2
    norm_num at h2
  have hψ : ψ ≠ 1 := fun h1 ↦
    (ZMod.isPrimitive_stdAddChar 5) (a := (1 : ZMod 5)) one_ne_zero
      (by ext x; simp [ψ, h1])
  have hdeg : g.natDegree = 3 := by
    have h1 : (X : (ZMod 5)[X]).natDegree < (X ^ 3 : (ZMod 5)[X]).natDegree := by simp
    rw [show g = X ^ 3 + X from rfl, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hrc : ringChar (ZMod 5) = 5 := ringChar.eq (ZMod 5) 5
  have hnd : ¬ ringChar (ZMod 5) ∣ g.natDegree := by rw [hrc, hdeg]; decide
  refine ⟨hχ, hψ, by omega, hnd, ?_⟩
  convert norm_sum_mulChar_mul_addChar_poly_le χ hψ (by omega) hnd

/-- Sharpness counterexample: dropping `¬ ringChar F ∣ g.natDegree` invalidates
`norm_sum_addChar_poly_le` over $\mathbb{F}_2$ for $g(X) = X^2 + X$ ($2 \mid \deg g$). -/
theorem counterexample_char_dvd_deg_zmod_two :
    let ψ : AddChar (ZMod 2) ℂ := ZMod.stdAddChar
    let g : (ZMod 2)[X] := X ^ 2 + X
    ψ ≠ 1 ∧ 1 ≤ g.natDegree ∧ ringChar (ZMod 2) ∣ g.natDegree ∧
      ((g.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card (ZMod 2)) <
        ‖∑ x : ZMod 2, (ψ (g.eval x) : ℂ)‖ := by
  intro ψ g
  have hψ : ψ ≠ 1 := fun h1 ↦
    (ZMod.isPrimitive_stdAddChar 2) (a := (1 : ZMod 2)) one_ne_zero
      (by ext x; simp [ψ, h1])
  have hdeg : g.natDegree = 2 := by
    have h1 : (X : (ZMod 2)[X]).natDegree < (X ^ 2 : (ZMod 2)[X]).natDegree := by simp
    rw [show g = X ^ 2 + X from rfl, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hrc : ringChar (ZMod 2) = 2 := ringChar.eq (ZMod 2) 2
  have hdvd : ringChar (ZMod 2) ∣ g.natDegree := by rw [hrc, hdeg]
  have hsum : (∑ x : ZMod 2, (ψ (g.eval x) : ℂ)) = 2 := by
    have h0 : g.eval 0 = 0 := by simp [g]
    have h1 : g.eval 1 = 0 := by
      have : (1 : ZMod 2) + 1 = 0 := rfl
      simpa [g] using this
    rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, sum_pair (by decide),
      h0, h1, AddChar.map_zero_eq_one]
    norm_num
  refine ⟨hψ, by omega, hdvd, ?_⟩
  rw [hdeg, hsum, ZMod.card, Complex.norm_ofNat]
  have hlt : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  simp [hlt]

/-- Sharpness counterexample: dropping `ψ ≠ 1` invalidates
`norm_sum_mulChar_mul_addChar_poly_le` over $\mathbb{F}_5$ with $\chi = 1$, $\psi = 1$, and
$g(X) = X$. -/
theorem counterexample_trivial_addChar_zmod_five :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let χ : MulChar (ZMod 5) ℂ := 1
    let ψ : AddChar (ZMod 5) ℂ := 1
    let g : (ZMod 5)[X] := X
    1 ≤ g.natDegree ∧ ¬ ringChar (ZMod 5) ∣ g.natDegree ∧
      (g.natDegree : ℝ) * Real.sqrt (Fintype.card (ZMod 5)) <
        ‖∑ x ∈ univ.erase (0 : ZMod 5), χ x * (ψ (g.eval x) : ℂ)‖ := by
  intro hF5 χ ψ g
  have hdeg : g.natDegree = 1 := natDegree_X
  have hrc : ringChar (ZMod 5) = 5 := ringChar.eq (ZMod 5) 5
  have hnd : ¬ ringChar (ZMod 5) ∣ g.natDegree := by rw [hrc, hdeg]; decide
  have hsum : (∑ x ∈ univ.erase (0 : ZMod 5), χ x * (ψ (g.eval x) : ℂ)) = 4 := by
    have h1 : ∀ x ∈ univ.erase (0 : ZMod 5), χ x * (ψ (g.eval x) : ℂ) = 1 := fun x hx ↦ by
      simp only [χ, ψ, one_apply, mul_one]
      exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (mem_erase.mp hx).1)
    rw [sum_congr rfl h1, sum_const, card_erase_of_mem (mem_univ 0), card_univ, ZMod.card]
    norm_num
  refine ⟨by omega, hnd, ?_⟩
  rw [hdeg, hsum, ZMod.card, Nat.cast_one, one_mul]
  have hnorm4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [hnorm4]
  have hlt : Real.sqrt 5 < 4 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  simp [hlt]

end Witnesses

end ExponentialSum
