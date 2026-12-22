module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveRiemannHypothesis
public import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
public import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Genus
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProgressionFourier
import TauCeti.FieldTheory.FunctionField.Different.ArtinSchreier.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence

/-!
# Artin–Schreier Splitting, $L$-Series Factorization, and Euler Product over Finite Fields

For an algebraic function field $K / k$ over an arbitrary finite field $k$ of prime characteristic
$p$ with exact constant field $k$ (`TauCeti.IsIntegrallyClosedIn k K`) and a function $x \in K$
whose poles form a nonempty finite set $S$ of orders $m_P$ prime to $p$, this module develops:

1. **Place-trace evaluation and transitivity**: `ExponentialSum.placeFieldTraceEval` sends a place
   $P$ and $x \in K$ to $\mathrm{Tr}_{F_P / k}(x(P)) \in k$ (or $0$ if $x \notin \mathcal{O}_P$),
   satisfies $k$-scaling (`ExponentialSum.placeFieldTraceEval_smul`), and obeys the tower law
   `ExponentialSum.placeFieldTraceEval_algebraMap_restrict` along finite extensions $K / F$ over
   $k$.
2. **Splitting of unramified places and zeta-polynomial factorization**: in the Artin–Schreier
   cover $E = K(y)$ ($y^p - y = x$), places $P \in S$ are totally ramified, while $P \notin S$
   splits completely iff $\mathrm{Tr}_{k / \mathbb{F}_p}(\mathrm{Tr}_{F_P / k}(x(P))) = 0$ and is
   inert of relative degree $p$ otherwise. Consequently,
   $$
     L_{E/k}(T) = L_{K/k}(T) \prod_{a \in \mathbb{F}_p^\times} L(K, \psi_a, T)
   $$
   in $\mathbb{C}\llbracket T \rrbracket$
   (`ExponentialSum.zetaPolynomial_artinSchreierField_eq_prod`).
3. **Euler product coefficient expansion**:
   $$
     [T^n] L(K, \psi_a, T) = \sum_{\substack{D \ge 0,\; \deg D = n \\ \mathrm{supp}\, D \cap S =
       \emptyset}} \psi_0(\mathrm{Tr}(x(D)))^{a}
   $$
   (`ExponentialSum.coeff_artinSchreierFieldLSeries`).

## Main declarations

- `ExponentialSum.placeFieldTraceEval`, `ExponentialSum.placeFieldTraceEval_def`,
  `ExponentialSum.placeFieldTraceEval_of_mem_integers`,
  `ExponentialSum.placeFieldTraceEval_of_not_mem_integers`,
  `ExponentialSum.placeFieldTraceEval_zero`,
  `ExponentialSum.placeFieldTraceEval_eq_of_degree_eq_one`,
  `ExponentialSum.placeFieldTraceEval_smul`,
  `ExponentialSum.placeFieldTraceEval_algebraMap_restrict`
- `ExponentialSum.traceAddChar_pow_val_mul`, `ExponentialSum.artinSchreierFieldTraceSum`,
  `ExponentialSum.artinSchreierFieldTraceSum_def`,
  `ExponentialSum.artinSchreierFieldTraceSum_eq_finsum_stdAddChar`,
  `ExponentialSum.artinSchreierFieldLSeries`, `ExponentialSum.artinSchreierFieldLSeries_def`,
  `ExponentialSum.constantCoeff_artinSchreierFieldLSeries`,
  `ExponentialSum.zetaPolynomial_artinSchreierField_eq_prod`
- `ExponentialSum.divFieldTraceEval`, `ExponentialSum.divFieldTraceEval_def`,
  `ExponentialSum.divFieldTraceEval_zero`, `ExponentialSum.divFieldTraceEval_add`,
  `ExponentialSum.divFieldTraceEval_zsmul_ofPoint`, `ExponentialSum.effFieldDivsDisjoint`,
  `ExponentialSum.mem_effFieldDivsDisjoint`, `ExponentialSum.finite_effFieldDivsDisjoint`,
  `ExponentialSum.coeff_artinSchreierFieldLSeries`
-/

@[expose] public section

open Polynomial TauCeti AlgebraicGeometry.WeilDivisor
open scoped BigOperators IntermediateField PowerSeries

namespace ExponentialSum

/-! ### 1. Place-trace evaluation over an arbitrary constant field and transitivity -/

section PlaceFieldTraceEval

/-- The $k$-trace of the value of $x \in K$ at a place $P$ of $K / k$ (returning $0$ if
$x \notin \mathcal{O}_P$). At a rational place $P$ ($\deg P = 1$) with $x \in \mathcal{O}_P$, this
equals the residue value $x(P) \in k$. -/
noncomputable def placeFieldTraceEval {k K : Type*} [Field k] [Field K] [Algebra k K]
    (P : Place k K) (x : K) : k :=
  let _ := Classical.propDecidable
  if hx : x ∈ P.integers then
    Algebra.trace k P.ResidueField (IsLocalRing.residue P.integers ⟨x, hx⟩)
  else 0

/-- Definitional unfolding of `ExponentialSum.placeFieldTraceEval`. -/
lemma placeFieldTraceEval_def {k K : Type*} [Field k] [Field K] [Algebra k K]
    (P : Place k K) (x : K) [Decidable (x ∈ P.integers)] :
    placeFieldTraceEval P x =
      if hx : x ∈ P.integers then
        Algebra.trace k P.ResidueField (IsLocalRing.residue P.integers ⟨x, hx⟩)
      else 0 := by
  unfold placeFieldTraceEval; split_ifs <;> rfl

/-- Evaluation of `placeFieldTraceEval` when `x ∈ P.integers`. -/
lemma placeFieldTraceEval_of_mem_integers {k K : Type*} [Field k] [Field K] [Algebra k K]
    {P : Place k K} {x : K} (hx : x ∈ P.integers) :
    placeFieldTraceEval P x =
      Algebra.trace k P.ResidueField (IsLocalRing.residue P.integers ⟨x, hx⟩) := by
  simp only [placeFieldTraceEval, hx, ↓reduceDIte]

/-- `placeFieldTraceEval P x` vanishes when `x ∉ P.integers`. -/
lemma placeFieldTraceEval_of_not_mem_integers {k K : Type*} [Field k] [Field K] [Algebra k K]
    {P : Place k K} {x : K} (hx : x ∉ P.integers) :
    placeFieldTraceEval P x = 0 := by
  simp only [placeFieldTraceEval, hx, ↓reduceDIte]

/-- `placeFieldTraceEval P 0 = 0`. -/
@[simp, grind =]
lemma placeFieldTraceEval_zero {k K : Type*} [Field k] [Field K] [Algebra k K]
    (P : Place k K) :
    placeFieldTraceEval P (0 : K) = 0 := by
  rw [placeFieldTraceEval_of_mem_integers P.integers.zero_mem]
  change Algebra.trace k P.ResidueField (IsLocalRing.residue P.integers 0) = 0
  rw [map_zero, map_zero]

/-- At a degree-one place `P`, `placeFieldTraceEval P x` recovers the scalar residue `c : k`. -/
lemma placeFieldTraceEval_eq_of_degree_eq_one {k K : Type*} [Field k] [Field K] [Algebra k K]
    {P : Place k K} (hP : P.degree = 1) {x : K} (hx : x ∈ P.integers) (c : k)
    (hc : IsLocalRing.residue P.integers ⟨x, hx⟩ = algebraMap k P.ResidueField c) :
    placeFieldTraceEval P x = c := by
  rw [placeFieldTraceEval_of_mem_integers hx, hc, Algebra.trace_algebraMap,
    show Module.finrank k P.ResidueField = 1 by rw [← P.degree_eq_finrank]; exact hP, one_smul]

/-- Scaling a function by a constant `c : k` scales `placeFieldTraceEval P` by `c`. -/
theorem placeFieldTraceEval_smul {k K : Type*} [Field k] [Field K] [Algebra k K]
    (P : Place k K) (c : k) (x : K) :
    placeFieldTraceEval P (algebraMap k K c * x) = c * placeFieldTraceEval P x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hiff : algebraMap k K c * x ∈ P.integers ↔ x ∈ P.integers :=
      ⟨fun h ↦ by
        have hmul : algebraMap k K c⁻¹ * (algebraMap k K c * x) = x := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
        exact hmul ▸ mul_mem (P.algebraMap_mem_integers c⁻¹) h,
       fun h ↦ mul_mem (P.algebraMap_mem_integers c) h⟩
    by_cases hx : x ∈ P.integers
    · have hcx : algebraMap k K c * x ∈ P.integers := hiff.mpr hx
      rw [placeFieldTraceEval_of_mem_integers hcx, placeFieldTraceEval_of_mem_integers hx,
        show (⟨algebraMap k K c * x, hcx⟩ : P.integers) =
          algebraMap k P.integers c * ⟨x, hx⟩ from Subtype.ext rfl,
        map_mul, ← IsLocalRing.ResidueField.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
        ← Algebra.smul_def, map_smul, smul_eq_mul]
    · rw [placeFieldTraceEval_of_not_mem_integers (mt hiff.mp hx),
        placeFieldTraceEval_of_not_mem_integers hx, mul_zero]

/-- **Transitivity of `placeFieldTraceEval` under finite extensions**: for a finite extension
`K / F` of function fields over `k` and a place `Q` of `K / k` lying over `P = Q.restrict k F`,
`placeFieldTraceEval Q (algebraMap F K x) = f(Q | P) * placeFieldTraceEval (Q.restrict k F) x`. -/
theorem placeFieldTraceEval_algebraMap_restrict
    {k F K : Type*} [Field k] [Field F] [Field K]
    [Algebra k F] [Algebra k K] [Algebra F K] [IsScalarTower k F K]
    [Algebra.IsIntegral F K] [FiniteDimensional F K]
    (hF : IsFunctionField k F) (Q : Place k K) (x : F) :
    placeFieldTraceEval Q (algebraMap F K x) =
      (Place.relativeDegree k F Q : k) * placeFieldTraceEval (Q.restrict k F) x := by
  set P : Place k F := Q.restrict k F
  have hiff := Place.mem_integers_restrict_iff k F Q x
  by_cases hx : x ∈ P.integers
  · have hx' : algebraMap F K x ∈ Q.integers := hiff.mp hx
    rw [placeFieldTraceEval_of_mem_integers hx', placeFieldTraceEval_of_mem_integers hx]
    have _ : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
    have _ : FiniteDimensional P.ResidueField Q.ResidueField :=
      Place.finiteDimensional_residueField_restrict k F Q
    have _ : IsScalarTower k P.ResidueField Q.ResidueField :=
      IsScalarTower.of_algebraMap_eq fun c ↦ by
        rw [IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
          IsScalarTower.algebraMap_apply k Q.integers Q.ResidueField,
          IsScalarTower.algebraMap_apply k P.integers Q.integers,
          ← IsScalarTower.algebraMap_apply P.integers Q.integers Q.ResidueField,
          IsScalarTower.algebraMap_apply P.integers P.ResidueField Q.ResidueField]
    have hsub : (⟨algebraMap F K x, hx'⟩ : Q.integers) =
        algebraMap P.integers Q.integers ⟨x, hx⟩ :=
      Subtype.ext (Place.coe_algebraMap_integers k F Q ⟨x, hx⟩).symm
    have hres : IsLocalRing.residue Q.integers ⟨algebraMap F K x, hx'⟩ =
        algebraMap P.ResidueField Q.ResidueField (IsLocalRing.residue P.integers ⟨x, hx⟩) := by
      rw [hsub]
      exact (IsLocalRing.ResidueField.algebraMap_residue (R := P.integers) (S := Q.integers)
        ⟨x, hx⟩).symm
    rw [hres, ← Algebra.trace_trace (R := k) (S := P.ResidueField) (T := Q.ResidueField),
      Algebra.trace_algebraMap, map_nsmul, ← Place.relativeDegree_def, nsmul_eq_mul]
  · rw [placeFieldTraceEval_of_not_mem_integers (mt hiff.mpr hx),
      placeFieldTraceEval_of_not_mem_integers hx, mul_zero]

end PlaceFieldTraceEval

/-! ### 2. Additive Hilbert 90 and Artin–Schreier trace-sum bridge over `k` -/

section AdditiveHilbert90

private lemma algebra_zmod_eq {p : ℕ} {R : Type*} [CommSemiring R]
    (h₁ h₂ : Algebra (ZMod p) R) : h₁ = h₂ :=
  Algebra.algebra_ext h₁ h₂ fun r ↦
    DFunLike.congr_fun
      (Subsingleton.elim (@algebraMap (ZMod p) R _ _ h₁) (@algebraMap (ZMod p) R _ _ h₂)) r

/-- Power-character identity relating `(FiniteField.traceAddChar p k y) ^ (a.val * d)` to
`ZMod.stdAddChar (a * d * Tr_{k/𝔽_p}(y))` for any `[Algebra (ZMod p) k]` instance. -/
theorem traceAddChar_pow_val_mul (p : ℕ) [Fact p.Prime] {k : Type*} [Field k] [CharP k p]
    [Algebra (ZMod p) k] (a : ZMod p) (d : ℕ) (y : k) :
    (FiniteField.traceAddChar p k y) ^ (a.val * d) =
      ZMod.stdAddChar (a * (d : ZMod p) * Algebra.trace (ZMod p) k y) := by
  rw [FiniteField.traceAddChar_apply, ← AddChar.map_nsmul_eq_pow]
  have halg : ZMod.algebra k p = ‹Algebra (ZMod p) k› := algebra_zmod_eq _ _
  congr 1; rw [nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val, halg]

/-- **Additive Hilbert 90 over $\mathbb{F}_p$**: for a finite extension $L / \mathbb{F}_p$ and
$c \in L$, there exists $\alpha \in L$ with $\alpha^p - \alpha = c$ iff
$\mathrm{Tr}_{L/\mathbb{F}_p}(c) = 0$. -/
private lemma exists_pow_sub_self_eq_iff_trace_eq_zero {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] [Algebra (ZMod p) L] [FiniteDimensional (ZMod p) L] (c : L) :
    (∃ α : L, α ^ p - α = c) ↔ Algebra.trace (ZMod p) L c = 0 := by
  classical
  have _ : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  have _ : Finite L := Module.finite_of_finite (ZMod p)
  have _ : Algebra.IsSeparable (ZMod p) L := inferInstance
  let frobHom : L →ₐ[ZMod p] L :=
    { toFun := fun u ↦ u ^ p, map_one' := one_pow p, map_mul' := fun u v ↦ mul_pow u v p,
      map_zero' := zero_pow (Fact.out : p.Prime).ne_zero,
      map_add' := fun u v ↦ add_pow_char u v p,
      commutes' := fun a ↦ by rw [← map_pow, ZMod.pow_card a] }
  let frobEquiv : L ≃ₐ[ZMod p] L :=
    AlgEquiv.ofBijective frobHom (Finite.injective_iff_bijective.mp frobHom.injective)
  let T : L →ₗ[ZMod p] L := frobHom.toLinearMap - LinearMap.id
  have htrace_frob : ∀ u : L, Algebra.trace (ZMod p) L (u ^ p) = Algebra.trace (ZMod p) L u := by
    intro u
    change Algebra.trace (ZMod p) L (frobEquiv u) = Algebra.trace (ZMod p) L u
    rw [Algebra.trace_apply, Algebra.trace_apply,
      show Algebra.lmul (ZMod p) L (frobEquiv u) =
        frobEquiv.toLinearEquiv.conj (Algebra.lmul (ZMod p) L u) from by
        ext v; change frobEquiv u * v = frobEquiv (u * frobEquiv.symm v)
        rw [map_mul, AlgEquiv.apply_symm_apply], LinearMap.trace_conj']
  have hle : LinearMap.range T ≤ LinearMap.ker (Algebra.trace (ZMod p) L) := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, show T u = u ^ p - u from rfl, map_sub, htrace_frob, sub_self]
  have hkerT : LinearMap.ker T = LinearMap.range (Algebra.linearMap (ZMod p) L) := by
    ext u
    have hcast : ∀ a : ZMod p, (ZMod.castHom (dvd_refl p) L) a = algebraMap (ZMod p) L a :=
      fun a ↦ DFunLike.congr_fun (Subsingleton.elim _ _) a
    rw [LinearMap.mem_ker, show T u = u ^ p - u from rfl, sub_eq_zero, LinearMap.mem_range,
      ← Subfield.mem_bot_iff_pow_eq_self L p, ← ZMod.fieldRange_castHom_eq_bot p]
    simp only [RingHom.mem_fieldRange, Algebra.linearMap_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, (hcast a).symm.trans ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, (hcast a).trans ha⟩⟩
  have hfin_kerT : Module.finrank (ZMod p) (LinearMap.ker T) = 1 := by
    rw [hkerT, LinearMap.finrank_range_of_inj (algebraMap (ZMod p) L).injective,
      Module.finrank_self]
  have hrange_tr : LinearMap.range (Algebra.trace (ZMod p) L) = ⊤ := by
    rw [eq_top_iff]
    obtain ⟨w, hw⟩ : ∃ w : L, Algebra.trace (ZMod p) L w ≠ 0 := by
      by_contra h; push Not at h; exact Algebra.trace_ne_zero (ZMod p) L (LinearMap.ext h)
    exact fun a _ ↦ ⟨(a * (Algebra.trace (ZMod p) L w)⁻¹) • w, by
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw, mul_one]⟩
  have hfin_range_tr :
      Module.finrank (ZMod p) (LinearMap.range (Algebra.trace (ZMod p) L)) = 1 := by
    rw [hrange_tr, finrank_top, Module.finrank_self]
  have hrnT := LinearMap.finrank_range_add_finrank_ker T
  have hrnTr := LinearMap.finrank_range_add_finrank_ker (Algebra.trace (ZMod p) L)
  have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  rw [← LinearMap.mem_ker, ← heq, LinearMap.mem_range]; rfl

private lemma prod_X_sub_algebraMap_zmod_eq {p : ℕ} [Fact p.Prime]
    {L : Type*} [Field L] [Algebra (ZMod p) L] :
    (∏ t : ZMod p, (X - C (algebraMap (ZMod p) L t))) = (X ^ p - X : L[X]) := by
  have hbase : (∏ t : ZMod p, (X - C t : (ZMod p)[X])) = X ^ p - X := by
    have hmonic : (X ^ p - X : (ZMod p)[X]).Monic :=
      monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (Fact.out : p.Prime).one_lt)
    have hroots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
      have h := FiniteField.roots_X_pow_card_sub_X (ZMod p); rwa [ZMod.card p] at h
    have hcard : (X ^ p - X : (ZMod p)[X]).roots.card = (X ^ p - X : (ZMod p)[X]).natDegree := by
      rw [hroots, ← Finset.card_def, Finset.card_univ, ZMod.card,
        natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]
    simpa [hroots] using Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  simpa [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C] using congrArg (Polynomial.map (algebraMap (ZMod p) L)) hbase

end AdditiveHilbert90

/-! ### 3. Splitting of places and zeta-polynomial factorization over an arbitrary finite field -/

section ArtinSchreierSplitting

/-- Place-degree weighted character trace sum $S_n(K, \psi_a)$ over an arbitrary finite field $k$
of characteristic $p$ via `FiniteField.traceAddChar p k`. -/
noncomputable def artinSchreierFieldTraceSum (p : ℕ) [NeZero p] {k K : Type*}
    [Field k] [CharP k p] [Field K] [Algebra k K]
    (S : Finset (Place k K)) (x : K) (a : ZMod p) (n : ℕ) : ℂ :=
  let _ := Classical.propDecidable
  ∑ᶠ P : Place k K,
    if P ∉ S ∧ P.degree ∣ n then
      (P.degree : ℂ) *
        (FiniteField.traceAddChar p k (placeFieldTraceEval P x)) ^ (a.val * (n / P.degree))
    else 0

/-- Definitional unfolding of `ExponentialSum.artinSchreierFieldTraceSum`. -/
lemma artinSchreierFieldTraceSum_def (p : ℕ) [NeZero p] {k K : Type*}
    [Field k] [CharP k p] [Field K] [Algebra k K]
    (S : Finset (Place k K)) (x : K) (a : ZMod p) (n : ℕ)
    [∀ P, Decidable (P ∉ S ∧ P.degree ∣ n)] :
    artinSchreierFieldTraceSum p S x a n =
      ∑ᶠ P : Place k K,
        if P ∉ S ∧ P.degree ∣ n then
          (P.degree : ℂ) *
            (FiniteField.traceAddChar p k (placeFieldTraceEval P x)) ^ (a.val * (n / P.degree))
        else 0 := by
  unfold artinSchreierFieldTraceSum; exact finsum_congr fun P ↦ by split_ifs <;> rfl

/-- Equivalent expression of `artinSchreierFieldTraceSum` in terms of `ZMod.stdAddChar` and
`Algebra.trace (ZMod p) k`. -/
theorem artinSchreierFieldTraceSum_eq_finsum_stdAddChar (p : ℕ) [Fact p.Prime] {k K : Type*}
    [Field k] [CharP k p] [Algebra (ZMod p) k] [Field K] [Algebra k K]
    (S : Finset (Place k K)) (x : K) (a : ZMod p) (n : ℕ)
    [∀ P, Decidable (P ∉ S ∧ P.degree ∣ n)] :
    artinSchreierFieldTraceSum p S x a n =
      ∑ᶠ P : Place k K,
        if P ∉ S ∧ P.degree ∣ n then
          (P.degree : ℂ) *
            (ZMod.stdAddChar (a * ((n / P.degree : ℕ) : ZMod p) *
              Algebra.trace (ZMod p) k (placeFieldTraceEval P x)) : ℂ)
        else 0 := by
  rw [artinSchreierFieldTraceSum_def]
  exact finsum_congr fun P ↦ by
    split_ifs
    · rw [traceAddChar_pow_val_mul p a (n / P.degree)]
    · rfl

/-- The Artin–Schreier $L$-series $L(K, \psi_a, T) \in \mathbb{C}\llbracket T \rrbracket$ over an
arbitrary finite field $k$ of characteristic $p$. -/
noncomputable def artinSchreierFieldLSeries (p : ℕ) [NeZero p] {k K : Type*}
    [Field k] [CharP k p] [Field K] [Algebra k K]
    (S : Finset (Place k K)) (x : K) (a : ZMod p) : PowerSeries ℂ :=
  PowerSeries.seqZeta (artinSchreierFieldTraceSum p S x a)

/-- Definitional unfolding of `ExponentialSum.artinSchreierFieldLSeries`. -/
lemma artinSchreierFieldLSeries_def (p : ℕ) [NeZero p] {k K : Type*}
    [Field k] [CharP k p] [Field K] [Algebra k K]
    (S : Finset (Place k K)) (x : K) (a : ZMod p) :
    artinSchreierFieldLSeries p S x a =
      PowerSeries.seqZeta (artinSchreierFieldTraceSum p S x a) := rfl

/-- The constant coefficient of `artinSchreierFieldLSeries` is `1`. -/
@[simp, grind =]
lemma constantCoeff_artinSchreierFieldLSeries (p : ℕ) [NeZero p] {k K : Type*}
    [Field k] [CharP k p] [Field K] [Algebra k K]
    (S : Finset (Place k K)) (x : K) (a : ZMod p) :
    PowerSeries.constantCoeff (artinSchreierFieldLSeries p S x a) = 1 :=
  PowerSeries.constantCoeff_seqZeta _

/-- Fibre contribution of a single place `P` of `K / k` to `placeDegreeDivSum k E n`. -/
private lemma sum_fibre_artinSchreierField (p : ℕ) [Fact p.Prime] {k K E : Type*}
    [Field k] [Finite k] [CharP k p] [Field K] [Field E]
    [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    [Algebra.IsIntegral K E] [DecidableEq (Place k K)]
    (hK : IsFunctionField k K)
    {x : K} {y : E} (hgen : K⟮y⟯ = ⊤) (hy : y ^ p - y = algebraMap K E x)
    (S : Finset (Place k K)) (m : Place k K → ℕ)
    (hS : S.Nonempty) (hord : ∀ P ∈ S, P.ord x = -(m P : ℤ))
    (hprime : ∀ P ∈ S, ¬ p ∣ m P) (hreg : ∀ P : Place k K, P ∉ S → x ∈ P.integers)
    (P : Place k K) {n : ℕ} (hn : 0 < n) :
    (∑ᶠ Q : Place k E, if Q.restrict k K = P ∧ Q.degree ∣ n then (Q.degree : ℂ) else 0) =
    (if P.degree ∣ n then (P.degree : ℂ) else 0) +
      ∑ a ∈ Finset.univ.erase (0 : ZMod p),
        if P ∉ S ∧ P.degree ∣ n then
          (P.degree : ℂ) *
            (FiniteField.traceAddChar p k (placeFieldTraceEval P x)) ^ (a.val * (n / P.degree))
        else 0 := by
  classical
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have _ : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  let _ := ArtinSchreier.isSplittingField hy hgen
  have _ : FiniteDimensional K E :=
    Polynomial.IsSplittingField.finiteDimensional E (X ^ p - X - C x)
  have hE : IsFunctionField k E := hK.finite_extension
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨P₀, hP₀⟩ := hS
  have hm₀_pos : 0 < m P₀ := Nat.pos_of_ne_zero fun h0 ↦ hprime P₀ hP₀ (h0 ▸ dvd_zero p)
  have hx_ne : ∀ w : K, w ^ p - w ≠ x :=
    ne_pow_sub_self_of_exists_reduced_artinSchreier_pole (v := P₀.valuation) p
      ⟨0, by simp only [zero_pow hp0, sub_self, sub_zero, Place.ord_valuation, hord P₀ hP₀]; omega,
        by simp only [zero_pow hp0, sub_self, sub_zero, Place.ord_valuation, hord P₀ hP₀, dvd_neg]
           exact_mod_cast hprime P₀ hP₀⟩
  have hmin : minpoly K y = X ^ p - X - C x := by
    have hmonic : (X ^ p - X - C x : K[X]).Monic := by
      have h : (X + C x : K[X]).degree < ↑p := by
        rw [degree_X_add_C]; exact_mod_cast (Fact.out : p.Prime).one_lt
      convert monic_X_pow_sub h using 1; ring
    exact (minpoly.eq_of_irreducible_of_monic
      (ArtinSchreier.irreducible_X_pow_sub_X_sub_C p hx_ne) (by simp [hy]) hmonic).symm
  by_cases hPS : P ∈ S
  · rw [Finset.sum_eq_zero (fun a _ ↦ by simp [hPS]), add_zero]
    obtain ⟨Q₀, hQ₀⟩ := Place.restrict_surjective_of_finiteDimensional (k' := k) hK hE P
    dsimp only at hQ₀
    have hmP_pos : 0 < m P := Nat.pos_of_ne_zero fun h0 ↦ hprime P hPS (h0 ▸ dvd_zero p)
    have htot : Place.IsTotallyRamified K Q₀ :=
      Place.isTotallyRamified_of_exists_reduced_artinSchreier_pole k K p hgen hy
        ⟨0, by rw [zero_pow hp0, sub_self, sub_zero, hQ₀, hord P hPS]; omega,
          by rw [zero_pow hp0, sub_self, sub_zero, hQ₀, hord P hPS, dvd_neg]
             exact_mod_cast hprime P hPS⟩
    have hdegQ₀ : Q₀.degree = P.degree := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree k K Q₀, hQ₀,
        Place.relativeDegree_eq_one_of_isTotallyRamified k K htot, mul_one]
    rw [finsum_eq_single _ Q₀ (fun Q hQne ↦ by
      simp [show ¬ (Q.restrict k K = P ∧ Q.degree ∣ n) from fun h ↦
        hQne (Place.eq_of_isTotallyRamified k K htot (h.1.trans hQ₀.symm))])]
    simp [hQ₀, hdegQ₀]
  · have hxint : x ∈ P.integers := hreg P hPS
    set xP : P.ResidueField := IsLocalRing.residue P.integers ⟨x, hxint⟩
    have _ : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hK
    have _ : CharP P.ResidueField p :=
      charP_of_injective_algebraMap (algebraMap k P.ResidueField).injective p
    let _ : Algebra (ZMod p) k := ZMod.algebra k p
    let _ : Algebra (ZMod p) P.ResidueField := ZMod.algebra P.ResidueField p
    have _ : IsScalarTower (ZMod p) k P.ResidueField :=
      IsScalarTower.of_algebraMap_eq fun r ↦
        DFunLike.congr_fun (Subsingleton.elim (algebraMap (ZMod p) P.ResidueField)
          ((algebraMap k P.ResidueField).comp (algebraMap (ZMod p) k))) r
    have _ : FiniteDimensional (ZMod p) k := Module.Finite.of_finite
    have _ : FiniteDimensional (ZMod p) P.ResidueField := Module.Finite.trans k P.ResidueField
    set trP : ZMod p := Algebra.trace (ZMod p) k (placeFieldTraceEval P x)
    have htrP_eq : trP = Algebra.trace (ZMod p) P.ResidueField xP := by
      simp only [trP, placeFieldTraceEval_of_mem_integers hxint]
      exact Algebra.trace_trace (R := ZMod p) (S := k) (T := P.ResidueField) xP
    have hrhs : (if P.degree ∣ n then (P.degree : ℂ) else 0) +
        ∑ a ∈ Finset.univ.erase (0 : ZMod p),
          (if P ∉ S ∧ P.degree ∣ n then
            (P.degree : ℂ) *
              (FiniteField.traceAddChar p k (placeFieldTraceEval P x)) ^ (a.val * (n / P.degree))
          else 0) =
        if P.degree ∣ n then
          if ((n / P.degree : ℕ) : ZMod p) * trP = 0 then (p : ℂ) * (P.degree : ℂ) else 0
        else 0 := by
      by_cases hdvd : P.degree ∣ n
      · simp only [hdvd, hPS, not_false_eq_true, and_self, ↓reduceIte]
        have hadd0 : (P.degree : ℂ) + ∑ a ∈ Finset.univ.erase (0 : ZMod p),
            (P.degree : ℂ) *
              (FiniteField.traceAddChar p k (placeFieldTraceEval P x)) ^ (a.val * (n / P.degree)) =
            (P.degree : ℂ) * ∑ a : ZMod p,
              (ZMod.stdAddChar (a * (((n / P.degree : ℕ) : ZMod p) * trP)) : ℂ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), mul_add,
            Finset.mul_sum]
          simp only [zero_mul, AddChar.map_zero_eq_one, mul_one]
          exact congrArg _ (Finset.sum_congr rfl fun a _ ↦ by
            rw [traceAddChar_pow_val_mul p a (n / P.degree), mul_assoc])
        rw [hadd0, ZMod.sum_stdAddChar_mul_right]; split_ifs <;> ring
      · simp [hdvd]
    rw [hrhs]
    let φ : P.integers[X] := X ^ p - X - C ⟨x, hxint⟩
    have hφ_min : φ.map (algebraMap P.integers K) = minpoly K y := by
      rw [hmin]
      simp [φ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have hφ_res : φ.map (IsLocalRing.residue P.integers) = X ^ p - X - C xP := by
      simp [φ, xP, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    by_cases htr0 : trP = 0
    · obtain ⟨α, hα⟩ := (exists_pow_sub_self_eq_iff_trace_eq_zero xP).mpr (htrP_eq ▸ htr0)
      let γ : ZMod p → P.ResidueField[X] :=
        fun t ↦ X - C (α + algebraMap (ZMod p) P.ResidueField t)
      have hprod : ∏ t : ZMod p, γ t = φ.map (IsLocalRing.residue P.integers) := by
        rw [hφ_res]
        have hcomp := congrArg (fun q : P.ResidueField[X] ↦ q.comp (X - C α))
          (prod_X_sub_algebraMap_zmod_eq (p := p) (L := P.ResidueField))
        rw [Polynomial.prod_comp] at hcomp
        have hlhs : (∏ t : ZMod p, (X - C (algebraMap (ZMod p) P.ResidueField t)).comp
            (X - C α)) = ∏ t : ZMod p, γ t :=
          Finset.prod_congr rfl fun t _ ↦ by simp only [γ, sub_comp, X_comp, C_comp, map_add]; ring
        have hrhs' : (X ^ p - X : P.ResidueField[X]).comp (X - C α) = X ^ p - X - C xP := by
          simp only [sub_comp, pow_comp, X_comp]; rw [sub_pow_char, ← C_pow, ← hα, map_sub]; ring
        rw [← hlhs, hcomp, hrhs']
      obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue
        (k' := k) (F' := E) hK P hgen hφ_min (fun _ ↦ monic_X_sub_C _)
        (fun _ ↦ irreducible_X_sub_C _) (fun t₁ t₂ h ↦ by
          have hc := congrArg (fun q : P.ResidueField[X] ↦ q.coeff 0) h
          simp only [Polynomial.coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_inj,
            add_right_inj] at hc
          exact (algebraMap (ZMod p) P.ResidueField).injective hc) hprod
      have hsupp : (Function.support fun Q : Place k E ↦
          if Q.restrict k K = P ∧ Q.degree ∣ n then (Q.degree : ℂ) else 0) ⊆
          (Finset.univ.image (fun t : ZMod p ↦ (e t).val) : Set (Place k E)) := by
        intro Q hQ
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨e.symm ⟨Q, hQ.1.1⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩
      rw [finsum_eq_sum_of_support_subset _ hsupp,
        Finset.sum_image (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))]
      simp only [htr0, mul_zero, ↓reduceIte]
      have hsum_eq : ∑ t : ZMod p,
          (if (e t).val.restrict k K = P ∧
              (e t).val.degree ∣ n then ((e t).val.degree : ℂ) else 0) =
          ∑ _t : ZMod p, if P.degree ∣ n then (P.degree : ℂ) else 0 :=
        Finset.sum_congr rfl fun t _ ↦ by
          rw [Place.degree_eq_degree_restrict_mul_relativeDegree k K (e t).val,
              (e t).property, he t,
            natDegree_X_sub_C, mul_one]; simp
      rw [hsum_eq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; split_ifs <;> ring
    · have hirr_res : Irreducible (X ^ p - X - C xP : P.ResidueField[X]) :=
        ArtinSchreier.irreducible_X_pow_sub_X_sub_C p fun w hw ↦
          (htrP_eq ▸ htr0) ((exists_pow_sub_self_eq_iff_trace_eq_zero xP).mp ⟨w, hw⟩)
      have hmonic_res : (X ^ p - X - C xP : P.ResidueField[X]).Monic := by
        have h : (X + C xP : P.ResidueField[X]).degree < ↑p := by
          rw [degree_X_add_C]; exact_mod_cast (Fact.out : p.Prime).one_lt
        convert monic_X_pow_sub h using 1; ring
      obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue
        (k' := k) (F' := E) hK P hgen hφ_min (ι := Unit) (γ := fun _ ↦ X ^ p - X - C xP)
        (fun _ ↦ hmonic_res) (fun _ ↦ hirr_res) (fun _ _ _ ↦ rfl) (by simp [hφ_res])
      set Q₀ : Place k E := (e ()).val
      have hQ₀_res : Q₀.restrict k K = P := (e ()).property
      have hdegQ₀ : Q₀.degree = P.degree * p := by
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree k K Q₀, hQ₀_res, he (),
          natDegree_sub_C, natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]
      rw [finsum_eq_single _ Q₀ (fun Q hQne ↦ by
        simp [show ¬ (Q.restrict k K = P ∧ Q.degree ∣ n) from fun h ↦ hQne <| by
          have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨Q, h.1⟩)
          have h2 : e.symm ⟨Q, h.1⟩ = () := rfl
          rw [h2] at h1; exact h1.symm])]
      simp only [hQ₀_res, true_and, hdegQ₀]
      by_cases hdvd : P.degree ∣ n
      · simp only [hdvd, ↓reduceIte]
        have hiff : P.degree * p ∣ n ↔ ((n / P.degree : ℕ) : ZMod p) * trP = 0 := by
          rw [mul_eq_zero, or_iff_left htr0, ZMod.natCast_eq_zero_iff]
          obtain ⟨q, rfl⟩ := hdvd
          have hPpos : 0 < P.degree := P.one_le_degree_of_isFunctionField hK
          rw [Nat.mul_div_cancel_left q hPpos]
          exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, mul_left_cancel₀ hPpos.ne' (by linarith)⟩,
            fun ⟨r, hr⟩ ↦ ⟨r, by rw [hr]; ring⟩⟩
        by_cases hpd : P.degree * p ∣ n
        · simp only [hpd, hiff.mp hpd, ↓reduceIte]; push_cast; ring
        · simp only [hpd, mt hiff.mpr hpd, ↓reduceIte]
      · simp [hdvd, show ¬ P.degree * p ∣ n from fun h ↦ hdvd ((dvd_mul_right P.degree p).trans h)]

private lemma placeDegreeDivSum_artinSchreierField (p : ℕ) [Fact p.Prime] {k K E : Type*}
    [Field k] [Finite k] [CharP k p] [Field K] [Field E]
    [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    (hK : IsFunctionField k K)
    {x : K} {y : E} (hgen : K⟮y⟯ = ⊤) (hy : y ^ p - y = algebraMap K E x)
    (S : Finset (Place k K)) (m : Place k K → ℕ)
    (hS : S.Nonempty) (hord : ∀ P ∈ S, P.ord x = -(m P : ℤ))
    (hprime : ∀ P ∈ S, ¬ p ∣ m P) (hreg : ∀ P : Place k K, P ∉ S → x ∈ P.integers)
    {n : ℕ} (hn : 0 < n) :
    (placeDegreeDivSum k E n : ℂ) =
      (placeDegreeDivSum k K n : ℂ) +
        ∑ a ∈ Finset.univ.erase (0 : ZMod p), artinSchreierFieldTraceSum p S x a n := by
  classical
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let _ := ArtinSchreier.isSplittingField hy hgen
  have _ : FiniteDimensional K E :=
    Polynomial.IsSplittingField.finiteDimensional E (X ^ p - X - C x)
  have _ : Algebra.IsIntegral K E := Algebra.IsIntegral.of_finite K E
  have hE : IsFunctionField k E := hK.finite_extension
  set T_K : Finset (Place k K) := (Place.finite_setOf_degree_le hK n).toFinset
  set T_E : Finset (Place k E) := (Place.finite_setOf_degree_le hE n).toFinset
  have hE_sum : (placeDegreeDivSum k E n : ℂ) =
      ∑ P ∈ T_K, ∑ᶠ Q : Place k E,
        if Q.restrict k K = P ∧ Q.degree ∣ n then (Q.degree : ℂ) else 0 := by
    have hmap_in : ∀ Q ∈ T_E, Q.restrict k K ∈ T_K := fun Q hQ ↦ by
      rw [Set.Finite.mem_toFinset] at hQ ⊢
      exact (Place.degree_restrict_le k K Q).trans hQ
    rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ (s := T_E) fun Q hQ ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
      exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hQ.1)),
      Nat.cast_sum, ← Finset.sum_fiberwise_of_maps_to hmap_in]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [finsum_eq_sum_of_support_subset _ (s := T_E.filter fun Q ↦ Q.restrict k K = P) fun Q hQ ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hQ.1.2), hQ.1.1⟩)]
    exact Finset.sum_congr rfl fun Q hQ ↦ by simp [(Finset.mem_filter.mp hQ).2]
  rw [hE_sum, Finset.sum_congr rfl fun P _ ↦
      sum_fibre_artinSchreierField p hK hgen hy S m hS hord hprime hreg P hn,
    Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ (s := T_K) fun P hP ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
      exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hP.1)),
      Nat.cast_sum]
    exact Finset.sum_congr rfl fun P _ ↦ by split_ifs <;> simp
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [artinSchreierFieldTraceSum_def, finsum_eq_sum_of_support_subset _ (s := T_K) fun P hP ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
      exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hP.1.2))]

private lemma map_ratCast_seqZeta (c : ℕ → ℚ) :
    PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c) =
      PowerSeries.seqZeta (fun n ↦ (c n : ℂ)) := by
  have hc1 : PowerSeries.constantCoeff
      (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_seqZeta, map_one]
  refine (PowerSeries.logOf_inj hc1 (PowerSeries.constantCoeff_seqZeta _)).mp ?_
  rw [PowerSeries.logOf_seqZeta, PowerSeries.logOf_eq_mk_iff hc1]
  have hode := congrArg (PowerSeries.map (Rat.castHom ℂ)) (PowerSeries.mk_succ_mul_seqZeta c)
  rw [map_mul, show PowerSeries.map (Rat.castHom ℂ) (d⁄dX (PowerSeries.seqZeta c)) =
      d⁄dX (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c)) from by
        ext n; simp [PowerSeries.coeff_derivative],
    show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk fun n ↦ c (n + 1)) =
      PowerSeries.mk fun n ↦ (c (n + 1) : ℂ) from by ext n; simp] at hode
  exact hode

private lemma coe_map_zetaPolynomial_eq {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hD₁ : ∃ D : Divisor k F, Divisor.degree D = 1) :
    (((TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card k : ℂ) * PowerSeries.X) *
        PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries k F) := by
  have h1 : (((TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) (TauCeti.clearedZetaSeries k F) := by
    rw [← TauCeti.coe_zetaPolynomial hF hD₁]; ext n; simp
  rw [h1, TauCeti.clearedZetaSeries_def]
  simp only [map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast]

/-- **Factorization of the zeta polynomial** in an Artin–Schreier cover $E = K(y)$ ($y^p - y = x$)
over an arbitrary finite field $k$ of characteristic $p$:
$$
  L_{E/k}(T) = L_{K/k}(T) \prod_{a \in \mathbb{F}_p^\times} L(K, \psi_a, T)
$$
in $\mathbb{C}\llbracket T \rrbracket$. -/
theorem zetaPolynomial_artinSchreierField_eq_prod (p : ℕ) [Fact p.Prime]
    {k K E : Type*} [Field k] [Finite k] [CharP k p] [Field K] [Field E]
    [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
    (hK : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K)
    {x : K} {y : E} (hgen : K⟮y⟯ = ⊤) (hy : y ^ p - y = algebraMap K E x)
    (S : Finset (Place k K)) (m : Place k K → ℕ)
    (hS : S.Nonempty) (hord : ∀ P ∈ S, P.ord x = -(m P : ℤ))
    (hprime : ∀ P ∈ S, ¬ p ∣ m P) (hreg : ∀ P : Place k K, P ∉ S → x ∈ P.integers) :
    (((TauCeti.zetaPolynomial k E).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (((TauCeti.zetaPolynomial k K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) *
        ∏ a ∈ Finset.univ.erase (0 : ZMod p), artinSchreierFieldLSeries p S x a := by
  classical
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  let _ := ArtinSchreier.isSplittingField hy hgen
  have _ : FiniteDimensional K E :=
    Polynomial.IsSplittingField.finiteDimensional E (X ^ p - X - C x)
  have hE : IsFunctionField k E := hK.finite_extension
  obtain ⟨P₀, hP₀⟩ := hS
  have hm₀_pos : 0 < m P₀ := Nat.pos_of_ne_zero fun h0 ↦ hprime P₀ hP₀ (h0 ▸ dvd_zero p)
  have hexE : IsIntegrallyClosedIn k E :=
    isIntegrallyClosedIn_of_exists_reduced_artinSchreier_pole hK hex p hgen hy P₀
      ⟨0, by rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero, hord P₀ hP₀]; omega,
        by rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero, hord P₀ hP₀, dvd_neg]
           exact_mod_cast hprime P₀ hP₀⟩
  have hmap_comp : ∀ (f : PowerSeries ℤ),
      PowerSeries.map (Int.castRingHom ℂ) f =
        PowerSeries.map (Rat.castHom ℂ) (PowerSeries.map (Int.castRingHom ℚ) f) := fun f ↦ by
    ext n; simp
  have hZ_E : PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries k E) =
      PowerSeries.seqZeta (fun n ↦ (placeDegreeDivSum k E n : ℂ)) := by
    rw [hmap_comp, map_zetaSeries_eq_seqZeta hE, map_ratCast_seqZeta]
    exact PowerSeries.seqZeta_congr fun _ _ ↦ by simp
  have hZ_K : PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries k K) =
      PowerSeries.seqZeta (fun n ↦ (placeDegreeDivSum k K n : ℂ)) := by
    rw [hmap_comp, map_zetaSeries_eq_seqZeta hK, map_ratCast_seqZeta]
    exact PowerSeries.seqZeta_congr fun _ _ ↦ by simp
  have hZ_prod : PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries k E) =
      PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries k K) *
        ∏ a ∈ Finset.univ.erase (0 : ZMod p), artinSchreierFieldLSeries p S x a := by
    rw [hZ_E, hZ_K]
    simp_rw [artinSchreierFieldLSeries_def]
    rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply]
    exact PowerSeries.seqZeta_congr fun n hn ↦
      placeDegreeDivSum_artinSchreierField p hK hgen hy S m ⟨P₀, hP₀⟩ hord hprime hreg
        (Nat.pos_of_ne_zero hn)
  rw [coe_map_zetaPolynomial_eq hE (exists_divisor_degree_eq_one hE hexE),
    coe_map_zetaPolynomial_eq hK (exists_divisor_degree_eq_one hK hex), hZ_prod]; ring

end ArtinSchreierSplitting

/-! ### 4. Euler product expansion of `artinSchreierFieldLSeries` -/

section LSeriesEuler

private noncomputable def twistedEulerFactor (d : ℕ) (ζ : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ if d ∣ n then ζ ^ (n / d) else 0

private lemma coeff_twistedEulerFactor (d : ℕ) (ζ : ℂ) (n : ℕ) :
    PowerSeries.coeff n (twistedEulerFactor d ζ) = if d ∣ n then ζ ^ (n / d) else 0 :=
  PowerSeries.coeff_mk n _

private lemma twistedEulerFactor_mul_one_sub {d : ℕ} (hd : 0 < d) (ζ : ℂ) :
    twistedEulerFactor d ζ * (1 - PowerSeries.C ζ * PowerSeries.X ^ d) = 1 := by
  rw [mul_sub, mul_one, mul_left_comm, mul_comm (twistedEulerFactor d ζ) (PowerSeries.X ^ d)]
  ext n
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one,
    coeff_twistedEulerFactor]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Nat.not_le.mpr hd]
  · simp only [hn0, ↓reduceIte]
    by_cases hdn : d ≤ n
    · simp only [hdn, ↓reduceIte, coeff_twistedEulerFactor]
      have hdvd : d ∣ n ↔ d ∣ n - d := by
        conv_lhs => rw [(Nat.sub_add_cancel hdn).symm]
        exact Nat.dvd_add_self_right
      by_cases h : d ∣ n - d
      · simp only [hdvd.mpr h, h, ↓reduceIte]
        obtain ⟨q, hq⟩ := h
        have hn : n = d * (q + 1) := by rw [mul_add, mul_one, ← hq, Nat.sub_add_cancel hdn]
        rw [hq, hn, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd, pow_succ, mul_comm,
          sub_self]
      · simp [mt hdvd.mp h, h]
    · simp [hdn, show ¬ d ∣ n from fun h ↦ hdn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)]

private lemma twistedEulerFactor_eq_seqZeta {d : ℕ} (hd : 0 < d) (ζ : ℂ) :
    twistedEulerFactor d ζ =
      PowerSeries.seqZeta (fun n ↦ if d ∣ n then (d : ℂ) * ζ ^ (n / d) else 0) := by
  have heul := twistedEulerFactor_mul_one_sub hd ζ
  have hc1 : PowerSeries.constantCoeff (twistedEulerFactor d ζ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_twistedEulerFactor]; simp [dvd_zero]
  rw [← PowerSeries.logOf_inj hc1 (PowerSeries.constantCoeff_seqZeta _),
    PowerSeries.logOf_seqZeta, PowerSeries.logOf_eq_mk_iff hc1]
  have hu : IsUnit (1 - PowerSeries.C ζ * (PowerSeries.X : PowerSeries ℂ) ^ d) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hd.ne'])
  apply hu.mul_right_cancel
  rw [mul_assoc, heul, mul_one]
  have hleib := congrArg (d⁄dX) heul
  rw [Derivation.leibniz, PowerSeries.derivative_one] at hleib
  simp only [smul_eq_mul, map_sub, PowerSeries.derivative_one, zero_sub, mul_neg] at hleib
  rw [show d⁄dX (twistedEulerFactor d ζ) * (1 - PowerSeries.C ζ * PowerSeries.X ^ d) =
      twistedEulerFactor d ζ * d⁄dX (PowerSeries.C ζ * PowerSeries.X ^ d) by
        linear_combination hleib]
  ext n
  rw [Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
    PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one,
    show twistedEulerFactor d ζ * (PowerSeries.C ζ * ((d : PowerSeries ℂ) *
        (PowerSeries.X : PowerSeries ℂ) ^ (d - 1))) =
      PowerSeries.C ((d : ℂ) * ζ) * (PowerSeries.X ^ (d - 1) * twistedEulerFactor d ζ) by
        rw [map_mul, map_natCast]; ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  by_cases hnd1 : d - 1 ≤ n
  · have hdvd : d ∣ n + 1 ↔ d ∣ n - (d - 1) := by
      conv_lhs => rw [show n + 1 = (n - (d - 1)) + d by omega]
      exact Nat.dvd_add_self_right
    simp only [hnd1, ↓reduceIte, coeff_twistedEulerFactor]
    by_cases h : d ∣ n - (d - 1)
    · simp only [hdvd.mpr h, h, ↓reduceIte]
      obtain ⟨q, hq⟩ := h
      have hn : n + 1 = d * (q + 1) := by rw [mul_add, mul_one, ← hq]; omega
      rw [hq, hn, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd, pow_succ]; ring
    · simp [mt hdvd.mp h, h]
  · simp [hnd1, show ¬ d ∣ n + 1 from fun h ↦ by have := Nat.le_of_dvd (Nat.succ_pos n) h; omega]

/-- $k$-trace evaluation of a divisor $D$ against $x \in K$:
$\sum_{P \in \mathrm{supp}(D)} D(P) \cdot \mathrm{Tr}_{F_P/k}(x(P)) \in k$. -/
noncomputable def divFieldTraceEval {k K : Type*} [Field k] [Field K] [Algebra k K]
    (x : K) (D : Divisor k K) : k :=
  D.sum fun P c ↦ (c : k) * placeFieldTraceEval P x

/-- Definitional unfolding of `ExponentialSum.divFieldTraceEval`. -/
lemma divFieldTraceEval_def {k K : Type*} [Field k] [Field K] [Algebra k K]
    (x : K) (D : Divisor k K) :
    divFieldTraceEval x D = D.sum (fun P c ↦ (c : k) * placeFieldTraceEval P x) := rfl

/-- `divFieldTraceEval x 0 = 0`. -/
@[simp, grind =]
lemma divFieldTraceEval_zero {k K : Type*} [Field k] [Field K] [Algebra k K] (x : K) :
    divFieldTraceEval x (0 : Divisor k K) = 0 :=
  Finsupp.sum_zero_index

/-- `divFieldTraceEval x` is additive in the divisor `D`. -/
@[simp, grind =]
lemma divFieldTraceEval_add {k K : Type*} [Field k] [Field K] [Algebra k K]
    (x : K) (D₁ D₂ : Divisor k K) :
    divFieldTraceEval x (D₁ + D₂) = divFieldTraceEval x D₁ + divFieldTraceEval x D₂ := by
  unfold divFieldTraceEval
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

/-- Evaluation of `divFieldTraceEval` on a single-point divisor `c • ofPoint P`. -/
lemma divFieldTraceEval_zsmul_ofPoint {k K : Type*} [Field k] [Field K] [Algebra k K]
    (x : K) (c : ℤ) (P : Place k K) :
    divFieldTraceEval x (c • ofPoint P) = (c : k) * placeFieldTraceEval P x := by
  rw [divFieldTraceEval_def, ← single_eq_zsmul_ofPoint, Finsupp.sum_single_index (by simp)]

private def effFieldDivOn {k K : Type*} [Field k] [Field K] [Algebra k K]
    (T : Finset (Place k K)) (n : ℕ) : Set (Divisor k K) :=
  {D | 0 ≤ D ∧ Divisor.degree D = (n : ℤ) ∧ ∀ P, coeff D P ≠ 0 → P ∈ T}

private lemma finite_effFieldDivOn {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (T : Finset (Place k K)) (n : ℕ) :
    (effFieldDivOn T n).Finite :=
  (Divisor.finite_effectiveDivisorsOfDegree hK n).subset fun _ hD ↦ ⟨hD.1, hD.2.1⟩

private lemma coeff_prod_twistedEulerFactor (p : ℕ) [NeZero p]
    {k K : Type*} [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (x : K) (a : ZMod p) (T : Finset (Place k K)) :
    ∀ n : ℕ,
      PowerSeries.coeff n
        (∏ P ∈ T, twistedEulerFactor P.degree
          ((FiniteField.traceAddChar p k (placeFieldTraceEval P x)) ^ a.val)) =
      ∑ D ∈ (finite_effFieldDivOn hK T n).toFinset,
        (FiniteField.traceAddChar p k (divFieldTraceEval x D)) ^ a.val := by
  classical
  induction T using Finset.induction with
  | empty =>
    intro n
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    rcases eq_or_ne n 0 with rfl | hn0
    · have hset : (finite_effFieldDivOn hK ∅ 0).toFinset = {0} := by
        ext D; simp only [Set.Finite.mem_toFinset, effFieldDivOn, Finset.notMem_empty, imp_false,
          not_not, Finset.mem_singleton]
        refine ⟨fun ⟨_, _, h0⟩ ↦ Finsupp.ext h0, ?_⟩
        rintro rfl; exact ⟨le_rfl, Divisor.degree_zero, fun _ ↦ rfl⟩
      simp [hset, divFieldTraceEval_zero]
    · have hset : (finite_effFieldDivOn hK ∅ n).toFinset = ∅ := by
        ext D; simp only [Set.Finite.mem_toFinset, effFieldDivOn, Finset.notMem_empty, imp_false,
          not_not, iff_false]
        rintro ⟨_, hdeg, h0⟩
        have hD0 : D = 0 := Finsupp.ext h0
        rw [hD0, Divisor.degree_zero] at hdeg
        exact hn0 (by exact_mod_cast hdeg.symm)
      simp [hn0, hset]
  | insert P₀ T hP₀ ih =>
    intro n
    rw [Finset.prod_insert hP₀, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r l ↦
        PowerSeries.coeff r (twistedEulerFactor P₀.degree
          ((FiniteField.traceAddChar p k (placeFieldTraceEval P₀ x)) ^ a.val)) *
        PowerSeries.coeff l (∏ P ∈ T, twistedEulerFactor P.degree
          ((FiniteField.traceAddChar p k (placeFieldTraceEval P x)) ^ a.val)))]
    simp_rw [coeff_twistedEulerFactor, ih]
    rw [show ∑ r ∈ Finset.range (n + 1),
          (if P₀.degree ∣ r then
            ((FiniteField.traceAddChar p k (placeFieldTraceEval P₀ x)) ^ a.val) ^ (r / P₀.degree)
          else 0) * ∑ D ∈ (finite_effFieldDivOn hK T (n - r)).toFinset,
            (FiniteField.traceAddChar p k (divFieldTraceEval x D)) ^ a.val =
        ∑ r ∈ (Finset.range (n + 1)).filter (fun r ↦ P₀.degree ∣ r),
          ∑ D ∈ (finite_effFieldDivOn hK T (n - r)).toFinset,
            ((FiniteField.traceAddChar p k (placeFieldTraceEval P₀ x)) ^ a.val) ^ (r / P₀.degree) *
              (FiniteField.traceAddChar p k (divFieldTraceEval x D)) ^ a.val by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun r _ ↦ by
        split_ifs <;> [exact Finset.mul_sum ..; simp], Finset.sum_sigma']
    have hP₀_pos : 0 < P₀.degree := P₀.one_le_degree_of_isFunctionField hK
    refine Finset.sum_nbij'
      (fun ⟨r, D'⟩ ↦ D' + ((r / P₀.degree : ℕ) : ℤ) • ofPoint P₀)
      (fun D ↦ ⟨(coeff D P₀).toNat * P₀.degree, D - (coeff D P₀) • ofPoint P₀⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨r, D'⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
        Set.Finite.mem_toFinset, effFieldDivOn] at h ⊢
      obtain ⟨⟨hr_lt, hr_dvd⟩, hD'0, hD'deg, hD'supp⟩ := h
      have hD'0' := le_iff.mp hD'0
      refine ⟨le_iff.mpr fun Q ↦ ?_, ?_, fun Q hQ ↦ ?_⟩
      · rw [coeff_zero, coeff_add, coeff_zsmul]
        by_cases hQ0 : Q = P₀
        · subst hQ0
          rw [coeff_ofPoint_self, mul_one]; exact add_nonneg (hD'0' Q) (Nat.cast_nonneg _)
        · rw [coeff_ofPoint_of_ne hQ0, mul_zero, add_zero]; exact hD'0' Q
      · rw [map_add, Divisor.degree_zsmul, Divisor.degree_ofPoint, hD'deg,
          Int.natCast_sub (Nat.lt_succ_iff.mp hr_lt)]
        have : ((r / P₀.degree : ℕ) : ℤ) * (P₀.degree : ℤ) = (r : ℤ) := by
          exact_mod_cast Nat.div_mul_cancel hr_dvd
        linarith
      · by_cases hQ0 : Q = P₀
        · exact hQ0 ▸ Finset.mem_insert_self P₀ T
        · rw [coeff_add, coeff_zsmul, coeff_ofPoint_of_ne hQ0, mul_zero, add_zero] at hQ
          exact Finset.mem_insert_of_mem (hD'supp Q hQ)
    · intro D hD
      simp only [Set.Finite.mem_toFinset, effFieldDivOn, Finset.mem_sigma, Finset.mem_filter,
        Finset.mem_range] at hD ⊢
      obtain ⟨hD0, hDdeg, hDsupp⟩ := hD
      have hD0' := le_iff.mp hD0
      set c := (coeff D P₀).toNat
      have hc_eq : (c : ℤ) = coeff D P₀ := Int.toNat_of_nonneg (hD0' P₀)
      have hle : c * P₀.degree ≤ n := by
        by_cases hDP₀ : coeff D P₀ = 0
        · simp [c, hDP₀]
        · have hterm : coeff D P₀ * (P₀.degree : ℤ) ≤ Divisor.degree D := by
            rw [Divisor.degree_apply, Finsupp.sum]
            exact Finset.single_le_sum (f := fun Q ↦ coeff D Q * (Q.degree : ℤ))
              (fun Q _ ↦ mul_nonneg (hD0' Q) (Nat.cast_nonneg _)) (mem_support_iff.mpr hDP₀)
          rw [hDdeg, ← hc_eq] at hterm; exact_mod_cast hterm
      refine ⟨⟨Nat.lt_succ_of_le hle, dvd_mul_left P₀.degree c⟩, le_iff.mpr fun Q ↦ ?_,
        by rw [map_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint, hDdeg, Int.natCast_sub hle,
          Nat.cast_mul, hc_eq], fun Q hQ ↦ ?_⟩
      · rw [coeff_zero, coeff_sub, coeff_zsmul]
        by_cases hQ0 : Q = P₀
        · subst hQ0; rw [coeff_ofPoint_self, mul_one, sub_self]
        · rw [coeff_ofPoint_of_ne hQ0, mul_zero, sub_zero]; exact hD0' Q
      · rw [coeff_sub, coeff_zsmul] at hQ
        by_cases hQ0 : Q = P₀
        · subst hQ0; rw [coeff_ofPoint_self, mul_one, sub_self] at hQ; exact (hQ rfl).elim
        · rw [coeff_ofPoint_of_ne hQ0, mul_zero, sub_zero] at hQ
          exact Finset.mem_of_mem_insert_of_ne (hDsupp Q hQ) hQ0
    · rintro ⟨r, D'⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Set.Finite.mem_toFinset, effFieldDivOn] at h
      have hD'P₀ : coeff D' P₀ = 0 := by by_contra hne; exact hP₀ (h.2.2.2 P₀ hne)
      have hval : coeff (D' + ((r / P₀.degree : ℕ) : ℤ) • ofPoint P₀) P₀ =
          ((r / P₀.degree : ℕ) : ℤ) := by
        rw [coeff_add, coeff_zsmul, hD'P₀, coeff_ofPoint_self, zero_add, mul_one]
      exact Sigma.ext (by dsimp only; rw [hval, Int.toNat_natCast, Nat.div_mul_cancel h.1.2])
        (by dsimp only; rw [hval, add_sub_cancel_right])
    · intro D hD
      simp only [Set.Finite.mem_toFinset, effFieldDivOn] at hD
      dsimp only
      rw [Nat.mul_div_cancel _ hP₀_pos, Int.toNat_of_nonneg (le_iff.mp hD.1 P₀), sub_add_cancel]
    · rintro ⟨r, D'⟩ _
      dsimp only
      rw [divFieldTraceEval_add, divFieldTraceEval_zsmul_ofPoint, AddChar.map_add_eq_mul,
        mul_pow, mul_comm]
      congr 1
      rw [Int.cast_natCast, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, ← pow_mul, ← pow_mul,
        mul_comm]

/-- Effective divisors of degree `n` on `K / k` disjoint from `S`. -/
def effFieldDivsDisjoint {k K : Type*} [Field k] [Field K] [Algebra k K]
    (S : Finset (Place k K)) (n : ℕ) : Set (Divisor k K) :=
  {D | 0 ≤ D ∧ Divisor.degree D = (n : ℤ) ∧ ∀ P ∈ S, coeff D P = 0}

/-- Membership characterization for `ExponentialSum.effFieldDivsDisjoint`. -/
@[simp, grind =]
lemma mem_effFieldDivsDisjoint {k K : Type*} [Field k] [Field K] [Algebra k K]
    {S : Finset (Place k K)} {n : ℕ} {D : Divisor k K} :
    D ∈ effFieldDivsDisjoint S n ↔
      0 ≤ D ∧ Divisor.degree D = (n : ℤ) ∧ ∀ P ∈ S, coeff D P = 0 := Iff.rfl

/-- Over a finite field `k`, `effFieldDivsDisjoint S n` is finite. -/
lemma finite_effFieldDivsDisjoint {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (S : Finset (Place k K)) (n : ℕ) :
    (effFieldDivsDisjoint S n).Finite :=
  (Divisor.finite_effectiveDivisorsOfDegree hK n).subset fun _ hD ↦ ⟨hD.1, hD.2.1⟩

/-- **Euler product coefficient expansion**: the `n`-th coefficient of
`artinSchreierFieldLSeries p S x a` is the character sum over effective divisors of degree `n`
disjoint from `S`. -/
theorem coeff_artinSchreierFieldLSeries (p : ℕ) [NeZero p]
    {k K : Type*} [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (S : Finset (Place k K)) (x : K)
    (a : ZMod p) (n : ℕ) :
    PowerSeries.coeff n (artinSchreierFieldLSeries p S x a) =
      ∑ D ∈ (finite_effFieldDivsDisjoint hK S n).toFinset,
        (FiniteField.traceAddChar p k (divFieldTraceEval x D)) ^ a.val := by
  classical
  set T : Finset (Place k K) := ((Place.finite_setOf_degree_le hK n).toFinset).filter (· ∉ S)
  have hprod_seq : (∏ P ∈ T, twistedEulerFactor P.degree
        ((FiniteField.traceAddChar p k (placeFieldTraceEval P x)) ^ a.val)) =
      PowerSeries.seqZeta (fun r ↦ ∑ P ∈ T,
        if P.degree ∣ r then
          (P.degree : ℂ) *
            (FiniteField.traceAddChar p k (placeFieldTraceEval P x)) ^ (a.val * (r / P.degree))
        else 0) := by
    rw [PowerSeries.seqZeta_sum]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [twistedEulerFactor_eq_seqZeta (P.one_le_degree_of_isFunctionField hK)]
    exact PowerSeries.seqZeta_congr fun r _ ↦ by split_ifs <;> [rw [← pow_mul]; rfl]
  have hcoeff_eq : PowerSeries.coeff n (artinSchreierFieldLSeries p S x a) =
      PowerSeries.coeff n (∏ P ∈ T, twistedEulerFactor P.degree
        ((FiniteField.traceAddChar p k (placeFieldTraceEval P x)) ^ a.val)) := by
    rw [artinSchreierFieldLSeries_def, hprod_seq]
    refine coeff_seqZeta_eq_of_eq_le (N := n) (fun r hr1 hrn ↦ ?_) le_rfl
    rw [artinSchreierFieldTraceSum_def, finsum_eq_sum_of_support_subset _ (s := T) fun P hP ↦ by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr ((Nat.le_of_dvd (by omega) hP.1.2).trans hrn), hP.1.1⟩)]
    exact Finset.sum_congr rfl fun P hP ↦ by simp [(Finset.mem_filter.mp hP).2]
  rw [hcoeff_eq, coeff_prod_twistedEulerFactor p hK x a T n]
  congr 1; ext D
  simp only [Set.Finite.mem_toFinset, effFieldDivOn, mem_effFieldDivsDisjoint]
  refine ⟨fun ⟨hD0, hDdeg, hsupp⟩ ↦ ⟨hD0, hDdeg, fun P hPS ↦ by
      by_contra hne; exact (Finset.mem_filter.mp (hsupp P hne)).2 hPS⟩,
    fun ⟨hD0, hDdeg, hdisj⟩ ↦ ⟨hD0, hDdeg, fun P hDP ↦ by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨?_, fun hPS ↦ hDP (hdisj P hPS)⟩
      have hD0' : ∀ Q, 0 ≤ coeff D Q := le_iff.mp hD0
      have hDP_pos : 1 ≤ coeff D P := by have := hD0' P; omega
      have hle : coeff D P * (P.degree : ℤ) ≤ Divisor.degree D := by
        rw [Divisor.degree_apply, Finsupp.sum]
        exact Finset.single_le_sum (f := fun Q ↦ coeff D Q * (Q.degree : ℤ))
          (fun Q _ ↦ mul_nonneg (hD0' Q) (Nat.cast_nonneg _)) (mem_support_iff.mpr hDP)
      rw [hDdeg] at hle
      exact_mod_cast (by nlinarith [P.one_le_degree_of_isFunctionField hK] : (P.degree : ℤ) ≤ n)⟩⟩

end LSeriesEuler

end ExponentialSum
