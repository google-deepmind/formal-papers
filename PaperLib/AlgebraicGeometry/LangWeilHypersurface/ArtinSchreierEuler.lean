module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.CurveRiemannHypothesis
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProgressionFourier
public import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Genus
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer

import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.FunctionField.Different.ArtinSchreier.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence

/-!
# Artin–Schreier Splitting, $L$-Series Factorization, and Euler Product

For an algebraic function field $K / \mathbb{F}_p$ with exact constant field $\mathbb{F}_p$
(`IsIntegrallyClosedIn (ZMod p) K`) and a function $x \in K$ whose poles form a nonempty finite
set $S$ of orders $m_P$ prime to $p$, this module proves:

1. **Additive Hilbert 90 and splitting of unramified places**: in the Artin–Schreier cover
   $E = K(y)$ ($y^p - y = x$), places $P \in S$ are totally ramified, while a place $P \notin S$
   splits completely iff $\mathrm{Tr}_{F_P/\mathbb{F}_p}(x(P)) = 0$ and is inert of relative
   degree $p$ otherwise.
2. **Factorization of the $L$-polynomial**:
   $L_{E/\mathbb{F}_p}(T) = L_{K/\mathbb{F}_p}(T) \prod_{a \in \mathbb{F}_p^\times}
   L(K, \psi_a, T)$ in $\mathbb{C}\llbracket T \rrbracket$.
3. **Euler product coefficient expansion**:
   $[T^n] L(K, \psi_a, T) = \sum_{D \ge 0,\; \deg D = n,\; \mathrm{supp}\, D \cap S =
   \emptyset} e_p(a \cdot \mathrm{Tr}(x(D)))$.
-/

@[expose] public section

open Polynomial
open scoped BigOperators IntermediateField PowerSeries

namespace TauCeti

/-! ### 1. Residue-field trace evaluation and additive Hilbert 90 -/

section AdditiveHilbert90

variable {p : ℕ} [Fact p.Prime]

/-- The $\mathbb{F}_p$-trace of the value of $x \in K$ at a place $P$ (returning $0$ if $x$ has a
pole at $P$). At a rational place $P$ with $x \in \mathcal{O}_P$, this equals the value $x(P) \in
\mathbb{F}_p$. -/
noncomputable def placeTraceEval {K : Type*} [Field K] [Algebra (ZMod p) K]
    (P : Place (ZMod p) K) (x : K) : ZMod p :=
  let _ := Classical.propDecidable
  if hx : x ∈ P.integers then
    Algebra.trace (ZMod p) P.ResidueField (IsLocalRing.residue P.integers ⟨x, hx⟩)
  else 0

lemma placeTraceEval_of_mem_integers {K : Type*} [Field K] [Algebra (ZMod p) K]
    {P : Place (ZMod p) K} {x : K} (hx : x ∈ P.integers) :
    placeTraceEval P x =
      Algebra.trace (ZMod p) P.ResidueField (IsLocalRing.residue P.integers ⟨x, hx⟩) := by
  simp only [placeTraceEval, hx, ↓reduceDIte]

@[simp]
lemma placeTraceEval_zero {K : Type*} [Field K] [Algebra (ZMod p) K]
    (P : Place (ZMod p) K) :
    placeTraceEval P (0 : K) = 0 := by
  rw [placeTraceEval_of_mem_integers P.integers.zero_mem]
  change Algebra.trace (ZMod p) P.ResidueField (IsLocalRing.residue P.integers 0) = 0
  rw [map_zero, map_zero]

lemma placeTraceEval_eq_of_degree_eq_one {K : Type*} [Field K] [Algebra (ZMod p) K]
    {P : Place (ZMod p) K} (hP : P.degree = 1) {x : K} (hx : x ∈ P.integers)
    (c : ZMod p)
    (hc : IsLocalRing.residue P.integers ⟨x, hx⟩ = algebraMap (ZMod p) P.ResidueField c) :
    placeTraceEval P x = c := by
  rw [placeTraceEval_of_mem_integers hx, hc, Algebra.trace_algebraMap]
  have hfr : Module.finrank (ZMod p) P.ResidueField = 1 := by
    rw [← P.degree_eq_finrank]; exact hP
  rw [hfr, one_smul]

/-- **Additive Hilbert 90 over $\mathbb{F}_p$**: for a finite extension $L / \mathbb{F}_p$ and
$c \in L$, there exists $\alpha \in L$ with $\alpha^p - \alpha = c$ if and only if
$\mathrm{Tr}_{L/\mathbb{F}_p}(c) = 0$. -/
private lemma exists_pow_sub_self_eq_iff_trace_eq_zero
    {L : Type*} [Field L] [Algebra (ZMod p) L] [FiniteDimensional (ZMod p) L] (c : L) :
    (∃ α : L, α ^ p - α = c) ↔ Algebra.trace (ZMod p) L c = 0 := by
  classical
  have _ : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  have _ : Finite L := Module.finite_of_finite (ZMod p)
  have _ : Algebra.IsSeparable (ZMod p) L := inferInstance
  -- The Frobenius `u ↦ u ^ p` is a `ZMod p`-algebra automorphism of `L`.
  let frobHom : L →ₐ[ZMod p] L :=
    { toFun := fun u ↦ u ^ p
      map_one' := one_pow p
      map_mul' := fun u v ↦ mul_pow u v p
      map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
      map_add' := fun u v ↦ add_pow_char u v p
      commutes' := fun a ↦ by
        rw [← map_pow, ZMod.pow_card a] }
  have hfrob_bij : Function.Bijective frobHom :=
    Finite.injective_iff_bijective.mp frobHom.injective
  let frobEquiv : L ≃ₐ[ZMod p] L := AlgEquiv.ofBijective frobHom hfrob_bij
  -- `T u = u ^ p - u` is a `ZMod p`-linear endomorphism of `L`.
  let T : L →ₗ[ZMod p] L := frobHom.toLinearMap - LinearMap.id
  have hT_apply : ∀ u : L, T u = u ^ p - u := fun _ ↦ rfl
  -- Trace is invariant under Frobenius, so `range T ≤ ker trace`.
  have htrace_frob : ∀ u : L, Algebra.trace (ZMod p) L (u ^ p) = Algebra.trace (ZMod p) L u := by
    intro u
    change Algebra.trace (ZMod p) L (frobEquiv u) = Algebra.trace (ZMod p) L u
    rw [Algebra.trace_apply, Algebra.trace_apply]
    have hconj : Algebra.lmul (ZMod p) L (frobEquiv u) =
        frobEquiv.toLinearEquiv.conj (Algebra.lmul (ZMod p) L u) := by
      ext v
      change frobEquiv u * v = frobEquiv (u * frobEquiv.symm v)
      rw [map_mul, AlgEquiv.apply_symm_apply]
    rw [hconj, LinearMap.trace_conj']
  have hle : LinearMap.range T ≤ LinearMap.ker (Algebra.trace (ZMod p) L) := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, hT_apply, map_sub, htrace_frob, sub_self]
  -- `ker T` is the 1-dimensional subspace `range (Algebra.linearMap (ZMod p) L)`.
  have hcast_eq : ∀ a : ZMod p, (ZMod.castHom (dvd_refl p) L) a = algebraMap (ZMod p) L a := by
    intro a
    exact DFunLike.congr_fun
      (Subsingleton.elim (ZMod.castHom (dvd_refl p) L) (algebraMap (ZMod p) L)) a
  have hkerT : LinearMap.ker T = LinearMap.range (Algebra.linearMap (ZMod p) L) := by
    ext u
    rw [LinearMap.mem_ker, hT_apply, sub_eq_zero, LinearMap.mem_range]
    rw [← Subfield.mem_bot_iff_pow_eq_self L p, ← ZMod.fieldRange_castHom_eq_bot p]
    simp only [RingHom.mem_fieldRange, Algebra.linearMap_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, (hcast_eq a).symm.trans ha⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, (hcast_eq a).trans ha⟩⟩
  have hfin_kerT : Module.finrank (ZMod p) (LinearMap.ker T) = 1 := by
    rw [hkerT, LinearMap.finrank_range_of_inj (algebraMap (ZMod p) L).injective,
      Module.finrank_self]
  -- `trace ≠ 0`, so `range trace = ⊤` has finrank 1.
  have htr_ne : Algebra.trace (ZMod p) L ≠ 0 := Algebra.trace_ne_zero (ZMod p) L
  have hrange_tr : LinearMap.range (Algebra.trace (ZMod p) L) = ⊤ := by
    rw [eq_top_iff]
    obtain ⟨w, hw⟩ : ∃ w : L, Algebra.trace (ZMod p) L w ≠ 0 := by
      by_contra h; push Not at h; exact htr_ne (LinearMap.ext h)
    intro a _
    refine ⟨(a * (Algebra.trace (ZMod p) L w)⁻¹) • w, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw, mul_one]
  have hfin_range_tr :
      Module.finrank (ZMod p) (LinearMap.range (Algebra.trace (ZMod p) L)) = 1 := by
    rw [hrange_tr, finrank_top, Module.finrank_self]
  -- Rank-nullity forces `range T = ker trace`.
  have hrnT := LinearMap.finrank_range_add_finrank_ker T
  have hrnTr := LinearMap.finrank_range_add_finrank_ker (Algebra.trace (ZMod p) L)
  have hfin_eq : Module.finrank (ZMod p) (LinearMap.range T) =
      Module.finrank (ZMod p) (LinearMap.ker (Algebra.trace (ZMod p) L)) := by omega
  have heq : LinearMap.range T = LinearMap.ker (Algebra.trace (ZMod p) L) :=
    Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  rw [← LinearMap.mem_ker, ← heq, LinearMap.mem_range]
  rfl

/-- Over any field `L` of characteristic `p`, `∏ t : ZMod p, (X - C (algebraMap t)) = X ^ p - X`. -/
private lemma prod_X_sub_algebraMap_zmod_eq
    {L : Type*} [Field L] [Algebra (ZMod p) L] :
    (∏ t : ZMod p, (X - C (algebraMap (ZMod p) L t))) = (X ^ p - X : L[X]) := by
  have hbase : (∏ t : ZMod p, (X - C t : (ZMod p)[X])) = X ^ p - X := by
    have hmonic : (X ^ p - X : (ZMod p)[X]).Monic :=
      monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (Fact.out : p.Prime).one_lt)
    have hroots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
      have h := FiniteField.roots_X_pow_card_sub_X (ZMod p)
      rwa [ZMod.card p] at h
    have hcard : (X ^ p - X : (ZMod p)[X]).roots.card = (X ^ p - X : (ZMod p)[X]).natDegree := by
      rw [hroots, ← Finset.card_def, Finset.card_univ, ZMod.card,
        natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]
    simpa [hroots] using Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  have hmap := congrArg (Polynomial.map (algebraMap (ZMod p) L)) hbase
  simpa [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C] using hmap

end AdditiveHilbert90

/-! ### 2. Splitting of places and trace-sum identity in an Artin–Schreier cover -/

section ArtinSchreierSplitting

variable {p : ℕ} [Fact p.Prime]

/-- Place-degree divisor sum in an Artin–Schreier extension $E = K(y)$ ($y^p - y = x$) splits into
the base curve sum plus the sum of the $p - 1$ nontrivial additive-character trace sums. -/
noncomputable def artinSchreierTraceSum {K : Type*} [Field K] [Algebra (ZMod p) K]
    (S : Finset (Place (ZMod p) K)) (x : K) (a : ZMod p) (n : ℕ) : ℂ :=
  let _ := Classical.propDecidable
  ∑ᶠ P : Place (ZMod p) K,
    if P ∉ S ∧ P.degree ∣ n then
      (P.degree : ℂ) *
        (ZMod.stdAddChar (a * ((n / P.degree : ℕ) : ZMod p) * placeTraceEval P x) : ℂ)
    else 0

lemma artinSchreierTraceSum_def {K : Type*} [Field K] [Algebra (ZMod p) K]
    (S : Finset (Place (ZMod p) K)) (x : K) (a : ZMod p) (n : ℕ)
    [∀ P, Decidable (P ∉ S ∧ P.degree ∣ n)] :
    artinSchreierTraceSum S x a n =
      ∑ᶠ P : Place (ZMod p) K,
        if P ∉ S ∧ P.degree ∣ n then
          (P.degree : ℂ) *
            (ZMod.stdAddChar (a * ((n / P.degree : ℕ) : ZMod p) * placeTraceEval P x) : ℂ)
        else 0 := by
  unfold artinSchreierTraceSum; exact finsum_congr fun P ↦ by split_ifs <;> rfl

/-- The Artin–Schreier $L$-series $L(K, \psi_a, T) \in \mathbb{C}\llbracket T \rrbracket$. -/
noncomputable def artinSchreierLSeries {K : Type*} [Field K] [Algebra (ZMod p) K]
    (S : Finset (Place (ZMod p) K)) (x : K) (a : ZMod p) : PowerSeries ℂ :=
  PowerSeries.seqZeta (artinSchreierTraceSum S x a)

lemma artinSchreierLSeries_def {K : Type*} [Field K] [Algebra (ZMod p) K]
    (S : Finset (Place (ZMod p) K)) (x : K) (a : ZMod p) :
    artinSchreierLSeries S x a = PowerSeries.seqZeta (artinSchreierTraceSum S x a) := rfl

@[simp]
lemma constantCoeff_artinSchreierLSeries {K : Type*} [Field K] [Algebra (ZMod p) K]
    (S : Finset (Place (ZMod p) K)) (x : K) (a : ZMod p) :
    PowerSeries.constantCoeff (artinSchreierLSeries S x a) = 1 :=
  PowerSeries.constantCoeff_seqZeta _

/-- Fibre contribution of a single place `P` of `K` to `placeDegreeDivSum (ZMod p) E n`. -/
private lemma sum_fibre_artinSchreier {K E : Type*} [Field K] [Field E]
    [Algebra (ZMod p) K] [Algebra (ZMod p) E] [Algebra K E] [IsScalarTower (ZMod p) K E]
    [Algebra.IsIntegral K E] [DecidableEq (Place (ZMod p) K)]
    (hK : IsFunctionField (ZMod p) K)
    {x : K} {y : E} (hgen : K⟮y⟯ = ⊤) (hy : y ^ p - y = algebraMap K E x)
    (S : Finset (Place (ZMod p) K)) (m : Place (ZMod p) K → ℕ)
    (hS : S.Nonempty)
    (hord : ∀ P ∈ S, P.ord x = -(m P : ℤ))
    (hprime : ∀ P ∈ S, ¬ p ∣ m P)
    (hreg : ∀ P : Place (ZMod p) K, P ∉ S → x ∈ P.integers)
    (P : Place (ZMod p) K) {n : ℕ} (hn : 0 < n) :
    (∑ᶠ Q : Place (ZMod p) E, if Q.restrict (ZMod p) K = P ∧ Q.degree ∣ n then (Q.degree : ℂ)
      else 0) =
    (if P.degree ∣ n then (P.degree : ℂ) else 0) +
      ∑ a ∈ Finset.univ.erase (0 : ZMod p),
        if P ∉ S ∧ P.degree ∣ n then
          (P.degree : ℂ) *
            (ZMod.stdAddChar (a * ((n / P.degree : ℕ) : ZMod p) * placeTraceEval P x) : ℂ)
        else 0 := by
  classical
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have _ : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  let _ := ArtinSchreier.isSplittingField hy hgen
  have _ : FiniteDimensional K E :=
    Polynomial.IsSplittingField.finiteDimensional E (X ^ p - X - C x)
  have hE : IsFunctionField (ZMod p) E := hK.finite_extension
  -- Show `x` is not of the form `w ^ p - w` in `K`.
  obtain ⟨P₀, hP₀⟩ := hS
  have hm₀_pos : 0 < m P₀ := Nat.pos_of_ne_zero fun h0 ↦ hprime P₀ hP₀ (h0 ▸ dvd_zero p)
  have hord₀_neg : P₀.ord x < 0 := by rw [hord P₀ hP₀]; omega
  have hord₀_ndvd : ¬ (p : ℤ) ∣ P₀.ord x := by
    rw [hord P₀ hP₀, dvd_neg]; exact_mod_cast hprime P₀ hP₀
  have hx_ne : ∀ w : K, w ^ p - w ≠ x :=
    ne_pow_sub_self_of_exists_reduced_artinSchreier_pole (v := P₀.valuation) p
      ⟨0, by simpa only [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero,
        Place.ord_valuation] using hord₀_neg,
        by simpa only [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero,
          Place.ord_valuation] using hord₀_ndvd⟩
  have hmin : minpoly K y = X ^ p - X - C x := by
    have hirr : Irreducible (X ^ p - X - C x : K[X]) :=
      ArtinSchreier.irreducible_X_pow_sub_X_sub_C p hx_ne
    have hmonic : (X ^ p - X - C x : K[X]).Monic := by
      have h : (X + C x : K[X]).degree < ↑p := by
        rw [degree_X_add_C]; exact_mod_cast (Fact.out : p.Prime).one_lt
      convert monic_X_pow_sub h using 1; ring
    have hroot : Polynomial.aeval y (X ^ p - X - C x) = 0 := by simp [hy]
    exact (minpoly.eq_of_irreducible_of_monic hirr hroot hmonic).symm
  -- Split into ramified (`P ∈ S`) and unramified (`P ∉ S`) cases.
  by_cases hPS : P ∈ S
  · -- Case 1: `P ∈ S` is totally ramified, so there is a unique `Q` over `P` with `deg Q = deg P`.
    have htr_zero : ∀ a ∈ Finset.univ.erase (0 : ZMod p),
        (if P ∉ S ∧ P.degree ∣ n then
          (P.degree : ℂ) *
            (ZMod.stdAddChar (a * ((n / P.degree : ℕ) : ZMod p) * placeTraceEval P x) : ℂ)
        else 0) = 0 := fun a _ ↦ by simp [hPS]
    rw [Finset.sum_eq_zero htr_zero, add_zero]
    obtain ⟨Q₀, hQ₀⟩ := Place.restrict_surjective_of_finiteDimensional (k' := ZMod p) hK hE P
    dsimp only at hQ₀
    have hmP_pos : 0 < m P := Nat.pos_of_ne_zero fun h0 ↦ hprime P hPS (h0 ▸ dvd_zero p)
    have hpoleQ : ∃ w : K, (Q₀.restrict (ZMod p) K).ord (x - (w ^ p - w)) < 0 ∧
        ¬ (p : ℤ) ∣ (Q₀.restrict (ZMod p) K).ord (x - (w ^ p - w)) := by
      refine ⟨0, ?_, ?_⟩
      · rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero, hQ₀, hord P hPS]; omega
      · rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero, hQ₀, hord P hPS, dvd_neg]
        exact_mod_cast hprime P hPS
    have htot : Place.IsTotallyRamified K Q₀ :=
      Place.isTotallyRamified_of_exists_reduced_artinSchreier_pole (ZMod p) K p hgen hy hpoleQ
    have hdegQ₀ : Q₀.degree = P.degree := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) K Q₀, hQ₀,
        Place.relativeDegree_eq_one_of_isTotallyRamified (ZMod p) K htot, mul_one]
    have huniq : ∀ Q : Place (ZMod p) E, Q.restrict (ZMod p) K = P → Q = Q₀ := fun Q hQ ↦
      Place.eq_of_isTotallyRamified (ZMod p) K htot (hQ.trans hQ₀.symm)
    rw [finsum_eq_single _ Q₀ (fun Q hQne ↦ by
      simp [show ¬ (Q.restrict (ZMod p) K = P ∧ Q.degree ∣ n) from fun h ↦ hQne (huniq Q h.1)])]
    simp [hQ₀, hdegQ₀]
  · -- Case 2: `P ∉ S`, so `x ∈ P.integers`.
    have hxint : x ∈ P.integers := hreg P hPS
    set xP : P.ResidueField := IsLocalRing.residue P.integers ⟨x, hxint⟩
    have _ : FiniteDimensional (ZMod p) P.ResidueField := P.finiteDimensional_residueField hK
    have _ : CharP P.ResidueField p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) P.ResidueField).injective p
    -- Compute the RHS character sum using `ZMod.sum_stdAddChar_mul`.
    have hrhs : (if P.degree ∣ n then (P.degree : ℂ) else 0) +
        ∑ a ∈ Finset.univ.erase (0 : ZMod p),
          (if P ∉ S ∧ P.degree ∣ n then
            (P.degree : ℂ) *
              (ZMod.stdAddChar (a * ((n / P.degree : ℕ) : ZMod p) * placeTraceEval P x) : ℂ)
          else 0) =
        if P.degree ∣ n then
          if ((n / P.degree : ℕ) : ZMod p) * placeTraceEval P x = 0 then
            (p : ℂ) * (P.degree : ℂ)
          else 0
        else 0 := by
      by_cases hdvd : P.degree ∣ n
      · simp only [hdvd, hPS, not_false_eq_true, and_self, ↓reduceIte]
        have hadd0 : (P.degree : ℂ) + ∑ a ∈ Finset.univ.erase (0 : ZMod p),
            (P.degree : ℂ) *
              (ZMod.stdAddChar (a * ((n / P.degree : ℕ) : ZMod p) * placeTraceEval P x) : ℂ) =
            (P.degree : ℂ) * ∑ a : ZMod p,
              (ZMod.stdAddChar (a * (((n / P.degree : ℕ) : ZMod p) * placeTraceEval P x)) : ℂ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), mul_add,
            Finset.mul_sum]
          simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, mul_assoc]
        rw [hadd0, ZMod.sum_stdAddChar_mul_right]
        split_ifs <;> ring
      · simp [hdvd]
    rw [hrhs]
    -- Construct the integral polynomial `φ = X ^ p - X - C ⟨x, hxint⟩` in `P.integers[X]`.
    let φ : P.integers[X] := X ^ p - X - C ⟨x, hxint⟩
    have hφ_min : φ.map (algebraMap P.integers K) = minpoly K y := by
      rw [hmin]
      simp [φ, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have hφ_res : φ.map (IsLocalRing.residue P.integers) = X ^ p - X - C xP := by
      simp [φ, xP, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    -- Case split on whether `placeTraceEval P x = 0`.
    by_cases htr0 : placeTraceEval P x = 0
    · -- Subcase 2a: `Tr(x_P) = 0`, so `φ` splits into `p` distinct linear factors over `F_P`.
      have htr0' : Algebra.trace (ZMod p) P.ResidueField xP = 0 := by
        rwa [placeTraceEval_of_mem_integers hxint] at htr0
      obtain ⟨α, hα⟩ := (exists_pow_sub_self_eq_iff_trace_eq_zero xP).mpr htr0'
      let γ : ZMod p → P.ResidueField[X] :=
        fun t ↦ X - C (α + algebraMap (ZMod p) P.ResidueField t)
      have hprod : ∏ t : ZMod p, γ t = φ.map (IsLocalRing.residue P.integers) := by
        rw [hφ_res]
        have hcomp := congrArg (fun q : P.ResidueField[X] ↦ q.comp (X - C α))
          (prod_X_sub_algebraMap_zmod_eq (p := p) (L := P.ResidueField))
        rw [Polynomial.prod_comp] at hcomp
        have hlhs : (∏ t : ZMod p, (X - C (algebraMap (ZMod p) P.ResidueField t)).comp
            (X - C α)) = ∏ t : ZMod p, γ t := by
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          simp only [γ, sub_comp, X_comp, C_comp, map_add]
          ring
        have hrhs' : (X ^ p - X : P.ResidueField[X]).comp (X - C α) = X ^ p - X - C xP := by
          simp only [sub_comp, pow_comp, X_comp]
          rw [sub_pow_char, ← C_pow, ← hα, map_sub]
          ring
        rw [← hlhs, hcomp, hrhs']
      obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue
        (k' := ZMod p) (F' := E) hK P hgen hφ_min
        (fun t ↦ monic_X_sub_C _) (fun t ↦ irreducible_X_sub_C _)
        (fun t₁ t₂ h ↦ by
          have hc := congrArg (fun q : P.ResidueField[X] ↦ q.coeff 0) h
          simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_inj,
            add_right_inj] at hc
          exact (algebraMap (ZMod p) P.ResidueField).injective hc)
        hprod
      have hdeg_e : ∀ t : ZMod p, (e t).val.degree = P.degree := fun t ↦ by
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) K (e t).val,
          (e t).property, he t, natDegree_X_sub_C, mul_one]
      have hsupp : (Function.support fun Q : Place (ZMod p) E ↦
          if Q.restrict (ZMod p) K = P ∧ Q.degree ∣ n then (Q.degree : ℂ) else 0) ⊆
          (Finset.univ.image (fun t : ZMod p ↦ (e t).val) : Set (Place (ZMod p) E)) := by
        intro Q hQ
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨e.symm ⟨Q, hQ.1.1⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩
      rw [finsum_eq_sum_of_support_subset _ hsupp,
        Finset.sum_image (fun t₁ _ t₂ _ h ↦ e.injective (Subtype.ext h))]
      simp only [htr0, mul_zero, ↓reduceIte]
      have hsum_eq : ∑ t : ZMod p,
          (if (e t).val.restrict (ZMod p) K = P ∧ (e t).val.degree ∣ n then ((e t).val.degree : ℂ)
            else 0) =
          ∑ _t : ZMod p, if P.degree ∣ n then (P.degree : ℂ) else 0 :=
        Finset.sum_congr rfl fun t _ ↦ by rw [(e t).property, hdeg_e t]; simp
      rw [hsum_eq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      split_ifs <;> ring
    · -- Subcase 2b: `Tr(x_P) ≠ 0`, so `φ` is irreducible over `F_P` (single inert place).
      have htr_ne : Algebra.trace (ZMod p) P.ResidueField xP ≠ 0 := by
        rwa [placeTraceEval_of_mem_integers hxint] at htr0
      have hno_root : ∀ w : P.ResidueField, w ^ p - w ≠ xP := fun w hw ↦
        htr_ne ((exists_pow_sub_self_eq_iff_trace_eq_zero xP).mp ⟨w, hw⟩)
      have hirr_res : Irreducible (X ^ p - X - C xP : P.ResidueField[X]) :=
        ArtinSchreier.irreducible_X_pow_sub_X_sub_C p hno_root
      have hmonic_res : (X ^ p - X - C xP : P.ResidueField[X]).Monic := by
        have h : (X + C xP : P.ResidueField[X]).degree < ↑p := by
          rw [degree_X_add_C]; exact_mod_cast (Fact.out : p.Prime).one_lt
        convert monic_X_pow_sub h using 1; ring
      have hdeg_res : (X ^ p - X - C xP : P.ResidueField[X]).natDegree = p := by
        rw [natDegree_sub_C, natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]
      obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue
        (k' := ZMod p) (F' := E) hK P hgen hφ_min
        (ι := Unit) (γ := fun _ ↦ X ^ p - X - C xP)
        (fun _ ↦ hmonic_res) (fun _ ↦ hirr_res)
        (fun _ _ _ ↦ rfl) (by simp [hφ_res])
      set Q₀ : Place (ZMod p) E := (e ()).val
      have hQ₀_res : Q₀.restrict (ZMod p) K = P := (e ()).property
      have hdegQ₀ : Q₀.degree = P.degree * p := by
        rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) K Q₀, hQ₀_res, he (),
          hdeg_res]
      have huniq : ∀ Q : Place (ZMod p) E, Q.restrict (ZMod p) K = P → Q = Q₀ := fun Q hQ ↦ by
        have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨Q, hQ⟩)
        have h2 : e.symm ⟨Q, hQ⟩ = () := rfl
        rw [h2] at h1
        exact h1.symm
      rw [finsum_eq_single _ Q₀ (fun Q hQne ↦ by
        simp [show ¬ (Q.restrict (ZMod p) K = P ∧ Q.degree ∣ n) from fun h ↦ hQne (huniq Q h.1)])]
      simp only [hQ₀_res, true_and, hdegQ₀]
      by_cases hdvd : P.degree ∣ n
      · simp only [hdvd, ↓reduceIte]
        have hiff : P.degree * p ∣ n ↔ ((n / P.degree : ℕ) : ZMod p) * placeTraceEval P x = 0 := by
          rw [mul_eq_zero, or_iff_left htr0, ZMod.natCast_eq_zero_iff]
          obtain ⟨q, rfl⟩ := hdvd
          have hPpos : 0 < P.degree := P.one_le_degree_of_isFunctionField hK
          rw [Nat.mul_div_cancel_left q hPpos]
          exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, mul_left_cancel₀ hPpos.ne' (by linarith)⟩,
            fun ⟨r, hr⟩ ↦ ⟨r, by rw [hr]; ring⟩⟩
        by_cases hpd : P.degree * p ∣ n
        · simp only [hpd, hiff.mp hpd, ↓reduceIte]; push_cast; ring
        · simp only [hpd, mt hiff.mpr hpd, ↓reduceIte]
      · have hnpd : ¬ P.degree * p ∣ n := fun h ↦ hdvd ((dvd_mul_right P.degree p).trans h)
        simp [hdvd, hnpd]

/-- Summing `sum_fibre_artinSchreier` over all places of `K` yields the global trace-sum identity
$N_n(E/\mathbb{F}_p) = N_n(K/\mathbb{F}_p) + \sum_{a \ne 0} S_n(K, \psi_a)$ for every $n \ge 1$. -/
private lemma placeDegreeDivSum_artinSchreier {K E : Type*} [Field K] [Field E]
    [Algebra (ZMod p) K] [Algebra (ZMod p) E] [Algebra K E] [IsScalarTower (ZMod p) K E]
    (hK : IsFunctionField (ZMod p) K)
    {x : K} {y : E} (hgen : K⟮y⟯ = ⊤) (hy : y ^ p - y = algebraMap K E x)
    (S : Finset (Place (ZMod p) K)) (m : Place (ZMod p) K → ℕ)
    (hS : S.Nonempty)
    (hord : ∀ P ∈ S, P.ord x = -(m P : ℤ))
    (hprime : ∀ P ∈ S, ¬ p ∣ m P)
    (hreg : ∀ P : Place (ZMod p) K, P ∉ S → x ∈ P.integers)
    {n : ℕ} (hn : 0 < n) :
    (placeDegreeDivSum (ZMod p) E n : ℂ) =
      (placeDegreeDivSum (ZMod p) K n : ℂ) +
        ∑ a ∈ Finset.univ.erase (0 : ZMod p), artinSchreierTraceSum S x a n := by
  classical
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  let _ := ArtinSchreier.isSplittingField hy hgen
  have _ : FiniteDimensional K E :=
    Polynomial.IsSplittingField.finiteDimensional E (X ^ p - X - C x)
  have _ : Algebra.IsIntegral K E := Algebra.IsIntegral.of_finite K E
  have hE : IsFunctionField (ZMod p) E := hK.finite_extension
  set T_K : Finset (Place (ZMod p) K) := (Place.finite_setOf_degree_le hK n).toFinset
  set T_E : Finset (Place (ZMod p) E) := (Place.finite_setOf_degree_le hE n).toFinset
  -- Rewrite `placeDegreeDivSum E n` as a finite sum over `T_E`, then group by `Q.restrict`.
  have hE_sum : (placeDegreeDivSum (ZMod p) E n : ℂ) =
      ∑ P ∈ T_K, ∑ᶠ Q : Place (ZMod p) E,
        if Q.restrict (ZMod p) K = P ∧ Q.degree ∣ n then (Q.degree : ℂ) else 0 := by
    have hsuppE : (Function.support fun Q : Place (ZMod p) E ↦
        if Q.degree ∣ n then Q.degree else 0) ⊆ (T_E : Set (Place (ZMod p) E)) := by
      intro Q hQ
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact Nat.le_of_dvd hn hQ.1
    rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsuppE, Nat.cast_sum]
    have hmap_in : ∀ Q ∈ T_E, Q.restrict (ZMod p) K ∈ T_K := fun Q hQ ↦ by
      rw [Set.Finite.mem_toFinset] at hQ ⊢
      exact (Place.degree_restrict_le (ZMod p) K Q).trans hQ
    rw [← Finset.sum_fiberwise_of_maps_to hmap_in]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hsuppQ : (Function.support fun Q : Place (ZMod p) E ↦
        if Q.restrict (ZMod p) K = P ∧ Q.degree ∣ n then (Q.degree : ℂ) else 0) ⊆
        ((T_E.filter fun Q ↦ Q.restrict (ZMod p) K = P) : Set (Place (ZMod p) E)) := by
      intro Q hQ
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨Nat.le_of_dvd hn hQ.1.2, hQ.1.1⟩
    rw [finsum_eq_sum_of_support_subset _ hsuppQ]
    refine Finset.sum_congr rfl fun Q hQ ↦ ?_
    have hQr := (Finset.mem_filter.mp hQ).2
    simp [hQr]
  rw [hE_sum]
  have hpoint : ∀ P ∈ T_K,
      (∑ᶠ Q : Place (ZMod p) E,
        if Q.restrict (ZMod p) K = P ∧ Q.degree ∣ n then (Q.degree : ℂ) else 0) =
      (if P.degree ∣ n then (P.degree : ℂ) else 0) +
        ∑ a ∈ Finset.univ.erase (0 : ZMod p),
          if P ∉ S ∧ P.degree ∣ n then
            (P.degree : ℂ) *
              (ZMod.stdAddChar (a * ((n / P.degree : ℕ) : ZMod p) * placeTraceEval P x) : ℂ)
          else 0 := fun P _ ↦
    sum_fibre_artinSchreier hK hgen hy S m hS hord hprime hreg P hn
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  · have hsuppK : (Function.support fun P : Place (ZMod p) K ↦
        if P.degree ∣ n then P.degree else 0) ⊆ (T_K : Set (Place (ZMod p) K)) := by
      intro P hP
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact Nat.le_of_dvd hn hP.1
    rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsuppK, Nat.cast_sum]
    exact Finset.sum_congr rfl fun P _ ↦ by split_ifs <;> simp
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsuppA : (Function.support fun P : Place (ZMod p) K ↦
        if P ∉ S ∧ P.degree ∣ n then
          (P.degree : ℂ) *
            (ZMod.stdAddChar (a * ((n / P.degree : ℕ) : ZMod p) * placeTraceEval P x) : ℂ)
        else 0) ⊆ (T_K : Set (Place (ZMod p) K)) := by
      intro P hP
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact Nat.le_of_dvd hn hP.1.2
    rw [artinSchreierTraceSum_def, finsum_eq_sum_of_support_subset _ hsuppA]

/-- Helper: mapping a `ℚ`-coefficient `PowerSeries.seqZeta` into `ℂ` commutes with `seqZeta`. -/
private lemma map_ratCast_seqZeta (c : ℕ → ℚ) :
    PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c) =
      PowerSeries.seqZeta (fun n ↦ (c n : ℂ)) := by
  have hc1 : PowerSeries.constantCoeff
      (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_seqZeta, map_one]
  have hlog : PowerSeries.logOf (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c)) =
      PowerSeries.logOf (PowerSeries.seqZeta (fun n ↦ (c n : ℂ))) := by
    rw [PowerSeries.logOf_seqZeta, PowerSeries.logOf_eq_mk_iff hc1]
    have hode := congrArg (PowerSeries.map (Rat.castHom ℂ)) (PowerSeries.mk_succ_mul_seqZeta c)
    rw [map_mul] at hode
    have hderiv : PowerSeries.map (Rat.castHom ℂ) (d⁄dX (PowerSeries.seqZeta c)) =
        d⁄dX (PowerSeries.map (Rat.castHom ℂ) (PowerSeries.seqZeta c)) := by
      ext k; simp [PowerSeries.coeff_derivative]
    have hmk : PowerSeries.map (Rat.castHom ℂ) (PowerSeries.mk fun n ↦ c (n + 1)) =
        PowerSeries.mk fun n ↦ (c (n + 1) : ℂ) := by
      ext k; simp
    rw [hderiv, hmk] at hode
    exact hode
  exact (PowerSeries.logOf_inj hc1 (PowerSeries.constantCoeff_seqZeta _)).mp hlog

/-- Helper: coercion of the complexified zeta polynomial to `ℂ⟦X⟧` equals the cleared zeta
series. -/
private lemma coe_map_zetaPolynomial_eq {F : Type*} [Field F] [Algebra (ZMod p) F]
    (hF : IsFunctionField (ZMod p) F)
    (hD₁ : ∃ D : Divisor (ZMod p) F, Divisor.degree D = 1) :
    (((TauCeti.zetaPolynomial (ZMod p) F).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card (ZMod p) : ℂ) * PowerSeries.X) *
        PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries (ZMod p) F) := by
  have h1 : (((TauCeti.zetaPolynomial (ZMod p) F).map (Int.castRingHom ℂ) : ℂ[X]) :
      PowerSeries ℂ) =
      PowerSeries.map (Int.castRingHom ℂ) (TauCeti.clearedZetaSeries (ZMod p) F) := by
    rw [← TauCeti.coe_zetaPolynomial hF hD₁]
    ext k; simp
  rw [h1, TauCeti.clearedZetaSeries_def]
  simp only [map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast]

/-- **Factorization of the cleared zeta series** in an Artin–Schreier cover $E / K$ over
$\mathbb{F}_p$:
$$
  L_{E/\mathbb{F}_p}(T) = L_{K/\mathbb{F}_p}(T) \prod_{a \in \mathbb{F}_p^\times}
    L(K, \psi_a, T)
$$
in $\mathbb{C}\llbracket T \rrbracket$. -/
lemma zetaPolynomial_artinSchreier_eq_prod {K E : Type*} [Field K] [Field E]
    [Algebra (ZMod p) K] [Algebra (ZMod p) E] [Algebra K E] [IsScalarTower (ZMod p) K E]
    (hK : IsFunctionField (ZMod p) K) (hex : IsIntegrallyClosedIn (ZMod p) K)
    {x : K} {y : E} (hgen : K⟮y⟯ = ⊤) (hy : y ^ p - y = algebraMap K E x)
    (S : Finset (Place (ZMod p) K)) (m : Place (ZMod p) K → ℕ)
    (hS : S.Nonempty)
    (hord : ∀ P ∈ S, P.ord x = -(m P : ℤ))
    (hprime : ∀ P ∈ S, ¬ p ∣ m P)
    (hreg : ∀ P : Place (ZMod p) K, P ∉ S → x ∈ P.integers) :
    (((TauCeti.zetaPolynomial (ZMod p) E).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (((TauCeti.zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) *
        ∏ a ∈ Finset.univ.erase (0 : ZMod p), artinSchreierLSeries S x a := by
  classical
  have _ : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  let _ := ArtinSchreier.isSplittingField hy hgen
  have _ : FiniteDimensional K E :=
    Polynomial.IsSplittingField.finiteDimensional E (X ^ p - X - C x)
  have hE : IsFunctionField (ZMod p) E := hK.finite_extension
  have ⟨P₀, hP₀⟩ := hS
  have hm₀_pos : 0 < m P₀ := Nat.pos_of_ne_zero fun h0 ↦ hprime P₀ hP₀ (h0 ▸ dvd_zero p)
  have hexE : IsIntegrallyClosedIn (ZMod p) E :=
    isIntegrallyClosedIn_of_exists_reduced_artinSchreier_pole hK hex p hgen hy P₀
      ⟨0, by rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero, hord P₀ hP₀]; omega,
        by rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_self, sub_zero, hord P₀ hP₀, dvd_neg]
           exact_mod_cast hprime P₀ hP₀⟩
  have hmap_comp : ∀ (f : PowerSeries ℤ),
      PowerSeries.map (Int.castRingHom ℂ) f =
        PowerSeries.map (Rat.castHom ℂ) (PowerSeries.map (Int.castRingHom ℚ) f) := fun f ↦ by
    ext k; simp
  have hZ_E : PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries (ZMod p) E) =
      PowerSeries.seqZeta (fun n ↦ (placeDegreeDivSum (ZMod p) E n : ℂ)) := by
    rw [hmap_comp, map_zetaSeries_eq_seqZeta hE, map_ratCast_seqZeta]
    exact PowerSeries.seqZeta_congr fun n _ ↦ by simp
  have hZ_K : PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries (ZMod p) K) =
      PowerSeries.seqZeta (fun n ↦ (placeDegreeDivSum (ZMod p) K n : ℂ)) := by
    rw [hmap_comp, map_zetaSeries_eq_seqZeta hK, map_ratCast_seqZeta]
    exact PowerSeries.seqZeta_congr fun n _ ↦ by simp
  have hZ_prod : PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries (ZMod p) E) =
      PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries (ZMod p) K) *
        ∏ a ∈ Finset.univ.erase (0 : ZMod p), artinSchreierLSeries S x a := by
    rw [hZ_E, hZ_K]
    simp_rw [artinSchreierLSeries]
    rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply]
    exact PowerSeries.seqZeta_congr fun n hn ↦
      placeDegreeDivSum_artinSchreier hK hgen hy S m hS hord hprime hreg (Nat.pos_of_ne_zero hn)
  have hD₁K := exists_divisor_degree_eq_one hK hex
  have hD₁E := exists_divisor_degree_eq_one hE hexE
  rw [coe_map_zetaPolynomial_eq hE hD₁E, coe_map_zetaPolynomial_eq hK hD₁K, hZ_prod]
  ring

end ArtinSchreierSplitting

/-! ### 3. Euler product expansion of `artinSchreierLSeries` -/

section LSeriesEuler

variable {p : ℕ} [Fact p.Prime]

/-- Twisted local Euler factor `∑_{m ≥ 0} ζ^m X^{m d}` in `ℂ⟦X⟧`. -/
private noncomputable def twistedEulerFactor (d : ℕ) (ζ : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ if d ∣ k then ζ ^ (k / d) else 0

private lemma coeff_twistedEulerFactor (d : ℕ) (ζ : ℂ) (k : ℕ) :
    PowerSeries.coeff k (twistedEulerFactor d ζ) = if d ∣ k then ζ ^ (k / d) else 0 :=
  PowerSeries.coeff_mk k _

private lemma constantCoeff_twistedEulerFactor (d : ℕ) (ζ : ℂ) :
    PowerSeries.constantCoeff (twistedEulerFactor d ζ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_twistedEulerFactor]
  simp [dvd_zero]

private lemma twistedEulerFactor_mul_one_sub {d : ℕ} (hd : 0 < d) (ζ : ℂ) :
    twistedEulerFactor d ζ * (1 - PowerSeries.C ζ * PowerSeries.X ^ d) = 1 := by
  rw [mul_sub, mul_one, mul_left_comm, mul_comm (twistedEulerFactor d ζ) (PowerSeries.X ^ d)]
  ext k
  rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one,
    coeff_twistedEulerFactor]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [Nat.not_le.mpr hd]
  · simp only [hk0, ↓reduceIte]
    by_cases hdk : d ≤ k
    · simp only [hdk, ↓reduceIte, coeff_twistedEulerFactor]
      have hdvd : d ∣ k ↔ d ∣ k - d := by
        conv_lhs => rw [(Nat.sub_add_cancel hdk).symm]
        exact Nat.dvd_add_self_right
      by_cases h : d ∣ k - d
      · simp only [hdvd.mpr h, h, ↓reduceIte]
        have hdiv : k / d = (k - d) / d + 1 := by
          obtain ⟨q, hq⟩ := h
          have hk : k = d * (q + 1) := by rw [mul_add, mul_one, ← hq, Nat.sub_add_cancel hdk]
          rw [hq, hk, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]
        rw [hdiv, pow_succ, mul_comm, sub_self]
      · simp only [mt hdvd.mp h, h, ↓reduceIte, mul_zero, sub_zero]
    · have hnd : ¬ d ∣ k := fun h ↦ hdk (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h)
      simp [hdk, hnd]

private lemma twistedEulerFactor_eq_seqZeta {d : ℕ} (hd : 0 < d) (ζ : ℂ) :
    twistedEulerFactor d ζ =
      PowerSeries.seqZeta (fun n ↦ if d ∣ n then (d : ℂ) * ζ ^ (n / d) else 0) := by
  have heul := twistedEulerFactor_mul_one_sub hd ζ
  have hc1 := constantCoeff_twistedEulerFactor d ζ
  rw [← PowerSeries.logOf_inj hc1 (PowerSeries.constantCoeff_seqZeta _),
    PowerSeries.logOf_seqZeta, PowerSeries.logOf_eq_mk_iff hc1]
  have hu : IsUnit (1 - PowerSeries.C ζ * (PowerSeries.X : PowerSeries ℂ) ^ d) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hd.ne'])
  apply hu.mul_right_cancel
  rw [mul_assoc, heul, mul_one]
  have hleib := congrArg (d⁄dX) heul
  rw [Derivation.leibniz, PowerSeries.derivative_one] at hleib
  simp only [smul_eq_mul, map_sub, PowerSeries.derivative_one, zero_sub, mul_neg] at hleib
  have hderiv : d⁄dX (twistedEulerFactor d ζ) *
      (1 - PowerSeries.C ζ * (PowerSeries.X : PowerSeries ℂ) ^ d) =
      twistedEulerFactor d ζ * d⁄dX (PowerSeries.C ζ * (PowerSeries.X : PowerSeries ℂ) ^ d) := by
    linear_combination hleib
  rw [hderiv]
  ext k
  have hrhs : PowerSeries.coeff k
      (twistedEulerFactor d ζ *
        d⁄dX (PowerSeries.C ζ * (PowerSeries.X : PowerSeries ℂ) ^ d)) =
      (d : ℂ) * ζ * (if d - 1 ≤ k then
        PowerSeries.coeff (k - (d - 1)) (twistedEulerFactor d ζ) else 0) := by
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul, mul_zero,
      add_zero, PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one]
    have hmul : twistedEulerFactor d ζ *
        (PowerSeries.C ζ * ((d : PowerSeries ℂ) * (PowerSeries.X : PowerSeries ℂ) ^ (d - 1))) =
        PowerSeries.C ((d : ℂ) * ζ) *
          ((PowerSeries.X : PowerSeries ℂ) ^ (d - 1) * twistedEulerFactor d ζ) := by
      rw [map_mul, map_natCast]; ring
    rw [hmul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  rw [hrhs, PowerSeries.coeff_mk]
  by_cases hkd1 : d - 1 ≤ k
  · have hdvd : d ∣ k + 1 ↔ d ∣ k - (d - 1) := by
      have hk : k + 1 = (k - (d - 1)) + d := by omega
      conv_lhs => rw [hk]
      exact Nat.dvd_add_self_right
    simp only [hkd1, ↓reduceIte, coeff_twistedEulerFactor]
    by_cases h : d ∣ k - (d - 1)
    · simp only [hdvd.mpr h, h, ↓reduceIte]
      have hdiv : (k + 1) / d = (k - (d - 1)) / d + 1 := by
        obtain ⟨q, hq⟩ := h
        have hk : k + 1 = d * (q + 1) := by rw [mul_add, mul_one, ← hq]; omega
        rw [hq, hk, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]
      rw [hdiv, pow_succ]; ring
    · simp only [mt hdvd.mp h, h, ↓reduceIte, mul_zero]
  · have hnd : ¬ d ∣ k + 1 := fun h ↦ by
      have := Nat.le_of_dvd (Nat.succ_pos k) h; omega
    simp only [hnd, hkd1, ↓reduceIte, mul_zero]

/-- Trace evaluation of a divisor $D$ against $x \in K$:
$\sum_{P \in \mathrm{supp}(D)} D(P) \cdot \mathrm{Tr}_{F_P/\mathbb{F}_p}(x(P)) \in
\mathbb{F}_p$. -/
noncomputable def divTraceEval {K : Type*} [Field K] [Algebra (ZMod p) K]
    (x : K) (D : Divisor (ZMod p) K) : ZMod p :=
  D.sum fun P c ↦ (c : ZMod p) * placeTraceEval P x

lemma divTraceEval_def {K : Type*} [Field K] [Algebra (ZMod p) K]
    (x : K) (D : Divisor (ZMod p) K) :
    divTraceEval x D = D.sum (fun P c ↦ (c : ZMod p) * placeTraceEval P x) := rfl

@[simp]
lemma divTraceEval_zero {K : Type*} [Field K] [Algebra (ZMod p) K] (x : K) :
    divTraceEval x (0 : Divisor (ZMod p) K) = 0 :=
  Finsupp.sum_zero_index

@[simp]
lemma divTraceEval_add {K : Type*} [Field K] [Algebra (ZMod p) K]
    (x : K) (D₁ D₂ : Divisor (ZMod p) K) :
    divTraceEval x (D₁ + D₂) = divTraceEval x D₁ + divTraceEval x D₂ := by
  unfold divTraceEval
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

private lemma divTraceEval_zsmul_ofPoint {K : Type*} [Field K] [Algebra (ZMod p) K]
    (x : K) (c : ℤ) (P : Place (ZMod p) K) :
    divTraceEval x (c • AlgebraicGeometry.WeilDivisor.ofPoint P) =
      (c : ZMod p) * placeTraceEval P x := by
  rw [divTraceEval_def, ← AlgebraicGeometry.WeilDivisor.single_eq_zsmul_ofPoint,
    Finsupp.sum_single_index (by simp)]

/-- Effective divisors of degree `n` supported on a finite set `T` of places. -/
private def effDivOn {K : Type*} [Field K] [Algebra (ZMod p) K]
    (T : Finset (Place (ZMod p) K)) (n : ℕ) : Set (Divisor (ZMod p) K) :=
  {D | 0 ≤ D ∧ Divisor.degree D = (n : ℤ) ∧
    ∀ P, AlgebraicGeometry.WeilDivisor.coeff D P ≠ 0 → P ∈ T}

private lemma finite_effDivOn {K : Type*} [Field K] [Algebra (ZMod p) K]
    (hK : IsFunctionField (ZMod p) K) (T : Finset (Place (ZMod p) K)) (n : ℕ) :
    (effDivOn T n).Finite :=
  (Divisor.finite_effectiveDivisorsOfDegree hK n).subset fun _ hD ↦ ⟨hD.1, hD.2.1⟩

/-- Expansion of the finite twisted Euler product over `T` as a sum over effective divisors
supported on `T`. -/
private lemma coeff_prod_twistedEulerFactor {K : Type*} [Field K] [Algebra (ZMod p) K]
    (hK : IsFunctionField (ZMod p) K) (x : K) (a : ZMod p)
    (T : Finset (Place (ZMod p) K)) :
    ∀ n : ℕ,
      PowerSeries.coeff n
        (∏ P ∈ T, twistedEulerFactor P.degree
          (ZMod.stdAddChar (a * placeTraceEval P x) : ℂ)) =
      ∑ D ∈ (finite_effDivOn hK T n).toFinset,
        (ZMod.stdAddChar (a * divTraceEval x D) : ℂ) := by
  classical
  induction T using Finset.induction with
  | empty =>
    intro n
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [↓reduceIte]
      have hset : (finite_effDivOn hK ∅ 0).toFinset = {0} := by
        ext D
        simp only [Set.Finite.mem_toFinset, effDivOn, Finset.notMem_empty, imp_false,
          not_not, Finset.mem_singleton]
        refine ⟨fun ⟨_, _, h0⟩ ↦ Finsupp.ext h0, ?_⟩
        rintro rfl
        exact ⟨le_rfl, Divisor.degree_zero, fun _ ↦ rfl⟩
      rw [hset, Finset.sum_singleton]
      simp [divTraceEval]
    · simp only [hn0, ↓reduceIte]
      have hset : (finite_effDivOn hK ∅ n).toFinset = ∅ := by
        ext D
        simp only [Set.Finite.mem_toFinset, effDivOn, Finset.notMem_empty, imp_false,
          not_not, Finset.notMem_empty, iff_false]
        rintro ⟨_, hdeg, h0⟩
        have hD0 : D = 0 := Finsupp.ext h0
        rw [hD0, Divisor.degree_zero] at hdeg
        exact hn0 (by exact_mod_cast hdeg.symm)
      rw [hset, Finset.sum_empty]
  | insert P₀ T hP₀ ih =>
    intro n
    rw [Finset.prod_insert hP₀, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l ↦
        PowerSeries.coeff k (twistedEulerFactor P₀.degree
          (ZMod.stdAddChar (a * placeTraceEval P₀ x) : ℂ)) *
        PowerSeries.coeff l (∏ P ∈ T, twistedEulerFactor P.degree
          (ZMod.stdAddChar (a * placeTraceEval P x) : ℂ)))]
    simp_rw [coeff_twistedEulerFactor, ih]
    -- Restrict to `k` divisible by `P₀.degree`.
    have hfilt : ∑ k ∈ Finset.range (n + 1),
        (if P₀.degree ∣ k then
          (ZMod.stdAddChar (a * placeTraceEval P₀ x) : ℂ) ^ (k / P₀.degree) else 0) *
        ∑ D ∈ (finite_effDivOn hK T (n - k)).toFinset,
          (ZMod.stdAddChar (a * divTraceEval x D) : ℂ) =
        ∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ P₀.degree ∣ k),
          ∑ D ∈ (finite_effDivOn hK T (n - k)).toFinset,
            (ZMod.stdAddChar (a * placeTraceEval P₀ x) : ℂ) ^ (k / P₀.degree) *
              (ZMod.stdAddChar (a * divTraceEval x D) : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hd
      · rw [Finset.mul_sum]
      · simp
    rw [hfilt, Finset.sum_sigma']
    -- Bijection between `(k, D')` with `P₀.degree ∣ k` and `effDivOn (insert P₀ T) n`.
    have hP₀_pos : 0 < P₀.degree := P₀.one_le_degree_of_isFunctionField hK
    refine Finset.sum_nbij'
      (fun ⟨k, D'⟩ ↦ D' + ((k / P₀.degree : ℕ) : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P₀)
      (fun D ↦ ⟨(AlgebraicGeometry.WeilDivisor.coeff D P₀).toNat * P₀.degree,
        D - (AlgebraicGeometry.WeilDivisor.coeff D P₀) • AlgebraicGeometry.WeilDivisor.ofPoint P₀⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, D'⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
        Set.Finite.mem_toFinset, effDivOn] at h ⊢
      obtain ⟨⟨hk_lt, hk_dvd⟩, hD'0, hD'deg, hD'supp⟩ := h
      have hD'0' : ∀ Q, 0 ≤ AlgebraicGeometry.WeilDivisor.coeff D' Q :=
        AlgebraicGeometry.WeilDivisor.le_iff.mp hD'0
      refine ⟨AlgebraicGeometry.WeilDivisor.le_iff.mpr fun Q ↦ ?_, ?_, fun Q hQ ↦ ?_⟩
      · rw [AlgebraicGeometry.WeilDivisor.coeff_zero, AlgebraicGeometry.WeilDivisor.coeff_add,
          AlgebraicGeometry.WeilDivisor.coeff_zsmul]
        by_cases hQ0 : Q = P₀
        · subst hQ0
          rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one]
          exact add_nonneg (hD'0' Q) (Nat.cast_nonneg _)
        · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQ0, mul_zero, add_zero]
          exact hD'0' Q
      · rw [map_add, Divisor.degree_zsmul, Divisor.degree_ofPoint, hD'deg,
          Int.natCast_sub (Nat.lt_succ_iff.mp hk_lt)]
        have hkmul : ((k / P₀.degree : ℕ) : ℤ) * (P₀.degree : ℤ) = (k : ℤ) := by
          exact_mod_cast Nat.div_mul_cancel hk_dvd
        linarith
      · by_cases hQ0 : Q = P₀
        · exact hQ0 ▸ Finset.mem_insert_self P₀ T
        · rw [AlgebraicGeometry.WeilDivisor.coeff_add, AlgebraicGeometry.WeilDivisor.coeff_zsmul,
            AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQ0, mul_zero, add_zero] at hQ
          exact Finset.mem_insert_of_mem (hD'supp Q hQ)
    · intro D hD
      simp only [Set.Finite.mem_toFinset, effDivOn, Finset.mem_sigma, Finset.mem_filter,
        Finset.mem_range] at hD ⊢
      obtain ⟨hD0, hDdeg, hDsupp⟩ := hD
      have hD0' : ∀ Q, 0 ≤ AlgebraicGeometry.WeilDivisor.coeff D Q :=
        AlgebraicGeometry.WeilDivisor.le_iff.mp hD0
      have hc0 : 0 ≤ AlgebraicGeometry.WeilDivisor.coeff D P₀ := hD0' P₀
      set c := (AlgebraicGeometry.WeilDivisor.coeff D P₀).toNat
      have hc_eq : (c : ℤ) = AlgebraicGeometry.WeilDivisor.coeff D P₀ := Int.toNat_of_nonneg hc0
      have hle : c * P₀.degree ≤ n := by
        by_cases hDP₀ : AlgebraicGeometry.WeilDivisor.coeff D P₀ = 0
        · simp [c, hDP₀]
        · have hterm : AlgebraicGeometry.WeilDivisor.coeff D P₀ * (P₀.degree : ℤ) ≤
              Divisor.degree D := by
            rw [Divisor.degree_apply, Finsupp.sum]
            exact Finset.single_le_sum
              (f := fun Q ↦ AlgebraicGeometry.WeilDivisor.coeff D Q * (Q.degree : ℤ))
              (fun Q _ ↦ mul_nonneg (hD0' Q) (Nat.cast_nonneg _))
              (AlgebraicGeometry.WeilDivisor.mem_support_iff.mpr hDP₀)
          rw [hDdeg, ← hc_eq] at hterm
          exact_mod_cast hterm
      refine ⟨⟨Nat.lt_succ_of_le hle, dvd_mul_left P₀.degree c⟩,
        AlgebraicGeometry.WeilDivisor.le_iff.mpr fun Q ↦ ?_, ?_, fun Q hQ ↦ ?_⟩
      · rw [AlgebraicGeometry.WeilDivisor.coeff_zero, AlgebraicGeometry.WeilDivisor.coeff_sub,
          AlgebraicGeometry.WeilDivisor.coeff_zsmul]
        by_cases hQ0 : Q = P₀
        · subst hQ0
          rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one, sub_self]
        · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQ0, mul_zero, sub_zero]
          exact hD0' Q
      · rw [map_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint, hDdeg, Int.natCast_sub hle,
          Nat.cast_mul, hc_eq]
      · rw [AlgebraicGeometry.WeilDivisor.coeff_sub, AlgebraicGeometry.WeilDivisor.coeff_zsmul]
          at hQ
        by_cases hQ0 : Q = P₀
        · subst hQ0
          rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one, sub_self] at hQ
          exact (hQ rfl).elim
        · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQ0, mul_zero, sub_zero] at hQ
          exact Finset.mem_of_mem_insert_of_ne (hDsupp Q hQ) hQ0
    · rintro ⟨k, D'⟩ h
      simp only [Finset.mem_sigma, Finset.mem_filter, Set.Finite.mem_toFinset, effDivOn] at h
      have hD'P₀ : AlgebraicGeometry.WeilDivisor.coeff D' P₀ = 0 := by
        by_contra hne; exact hP₀ (h.2.2.2 P₀ hne)
      have hval : AlgebraicGeometry.WeilDivisor.coeff
          (D' + ((k / P₀.degree : ℕ) : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P₀) P₀ =
          ((k / P₀.degree : ℕ) : ℤ) := by
        rw [AlgebraicGeometry.WeilDivisor.coeff_add, AlgebraicGeometry.WeilDivisor.coeff_zsmul,
          hD'P₀, AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, zero_add, mul_one]
      refine Sigma.ext ?_ ?_
      · dsimp only
        rw [hval, Int.toNat_natCast, Nat.div_mul_cancel h.1.2]
      · dsimp only
        rw [hval, add_sub_cancel_right]
    · intro D hD
      simp only [Set.Finite.mem_toFinset, effDivOn] at hD
      have hc0 : 0 ≤ AlgebraicGeometry.WeilDivisor.coeff D P₀ :=
        AlgebraicGeometry.WeilDivisor.le_iff.mp hD.1 P₀
      dsimp only
      rw [Nat.mul_div_cancel _ hP₀_pos, Int.toNat_of_nonneg hc0, sub_add_cancel]
    · rintro ⟨k, D'⟩ _
      dsimp only
      rw [divTraceEval_add, divTraceEval_zsmul_ofPoint, mul_add, AddChar.map_add_eq_mul,
        mul_comm]
      congr 1
      rw [← AddChar.map_nsmul_eq_pow]
      congr 1
      rw [nsmul_eq_mul, Int.cast_natCast]
      ring

/-- Effective divisors of degree `n` disjoint from `S`. -/
def effDivsDisjoint {K : Type*} [Field K] [Algebra (ZMod p) K]
    (S : Finset (Place (ZMod p) K)) (n : ℕ) : Set (Divisor (ZMod p) K) :=
  {D | 0 ≤ D ∧ Divisor.degree D = (n : ℤ) ∧
    ∀ P ∈ S, AlgebraicGeometry.WeilDivisor.coeff D P = 0}

@[simp]
lemma mem_effDivsDisjoint {K : Type*} [Field K] [Algebra (ZMod p) K]
    {S : Finset (Place (ZMod p) K)} {n : ℕ} {D : Divisor (ZMod p) K} :
    D ∈ effDivsDisjoint S n ↔
      0 ≤ D ∧ Divisor.degree D = (n : ℤ) ∧
        ∀ P ∈ S, AlgebraicGeometry.WeilDivisor.coeff D P = 0 := Iff.rfl

lemma finite_effDivsDisjoint {K : Type*} [Field K] [Algebra (ZMod p) K]
    (hK : IsFunctionField (ZMod p) K) (S : Finset (Place (ZMod p) K)) (n : ℕ) :
    (effDivsDisjoint S n).Finite :=
  (Divisor.finite_effectiveDivisorsOfDegree hK n).subset fun _ hD ↦ ⟨hD.1, hD.2.1⟩

/-- The `n`-th coefficient of `artinSchreierLSeries S x a` is the character sum over effective
divisors of degree `n` disjoint from `S`. -/
lemma coeff_artinSchreierLSeries {K : Type*} [Field K] [Algebra (ZMod p) K]
    (hK : IsFunctionField (ZMod p) K) (S : Finset (Place (ZMod p) K)) (x : K)
    (a : ZMod p) (n : ℕ) :
    PowerSeries.coeff n (artinSchreierLSeries S x a) =
      ∑ D ∈ (finite_effDivsDisjoint hK S n).toFinset,
        (ZMod.stdAddChar (a * divTraceEval x D) : ℂ) := by
  classical
  set T : Finset (Place (ZMod p) K) :=
    ((Place.finite_setOf_degree_le hK n).toFinset).filter (· ∉ S)
  have hprod_seq : (∏ P ∈ T, twistedEulerFactor P.degree
        (ZMod.stdAddChar (a * placeTraceEval P x) : ℂ)) =
      PowerSeries.seqZeta (fun k ↦ ∑ P ∈ T,
        if P.degree ∣ k then
          (P.degree : ℂ) *
            (ZMod.stdAddChar (a * ((k / P.degree : ℕ) : ZMod p) * placeTraceEval P x) : ℂ)
        else 0) := by
    rw [PowerSeries.seqZeta_sum]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [twistedEulerFactor_eq_seqZeta (P.one_le_degree_of_isFunctionField hK)]
    refine PowerSeries.seqZeta_congr fun k _ ↦ ?_
    split_ifs with hd
    · congr 1
      rw [← AddChar.map_nsmul_eq_pow]
      congr 1
      rw [nsmul_eq_mul]; ring
    · rfl
  have hcoeff_eq : PowerSeries.coeff n (artinSchreierLSeries S x a) =
      PowerSeries.coeff n (∏ P ∈ T, twistedEulerFactor P.degree
        (ZMod.stdAddChar (a * placeTraceEval P x) : ℂ)) := by
    rw [artinSchreierLSeries, hprod_seq]
    refine coeff_seqZeta_eq_of_eq_le (N := n) (fun k hk1 hkn ↦ ?_) le_rfl
    have hsupp : (Function.support fun P : Place (ZMod p) K ↦
        if P ∉ S ∧ P.degree ∣ k then
          (P.degree : ℂ) *
            (ZMod.stdAddChar (a * ((k / P.degree : ℕ) : ZMod p) * placeTraceEval P x) : ℂ)
        else 0) ⊆ (T : Set (Place (ZMod p) K)) := by
      intro P hP
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨(Nat.le_of_dvd (by omega) hP.1.2).trans hkn, hP.1.1⟩
    rw [artinSchreierTraceSum_def, finsum_eq_sum_of_support_subset _ hsupp]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hPS : P ∉ S := (Finset.mem_filter.mp hP).2
    simp [hPS]
  rw [hcoeff_eq, coeff_prod_twistedEulerFactor hK x a T n]
  congr 1
  ext D
  simp only [Set.Finite.mem_toFinset, effDivOn, mem_effDivsDisjoint]
  refine ⟨fun ⟨hD0, hDdeg, hsupp⟩ ↦ ⟨hD0, hDdeg, fun P hPS ↦ ?_⟩,
    fun ⟨hD0, hDdeg, hdisj⟩ ↦ ⟨hD0, hDdeg, fun P hDP ↦ ?_⟩⟩
  · by_contra hne
    exact (Finset.mem_filter.mp (hsupp P hne)).2 hPS
  · rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    refine ⟨?_, fun hPS ↦ hDP (hdisj P hPS)⟩
    have hD0' : ∀ Q, 0 ≤ AlgebraicGeometry.WeilDivisor.coeff D Q :=
      AlgebraicGeometry.WeilDivisor.le_iff.mp hD0
    have hDP_pos : 1 ≤ AlgebraicGeometry.WeilDivisor.coeff D P := by have := hD0' P; omega
    have hle : AlgebraicGeometry.WeilDivisor.coeff D P * (P.degree : ℤ) ≤ Divisor.degree D := by
      rw [Divisor.degree_apply, Finsupp.sum]
      exact Finset.single_le_sum
        (f := fun Q ↦ AlgebraicGeometry.WeilDivisor.coeff D Q * (Q.degree : ℤ))
        (fun Q _ ↦ mul_nonneg (hD0' Q) (Nat.cast_nonneg _))
        (AlgebraicGeometry.WeilDivisor.mem_support_iff.mpr hDP)
    rw [hDdeg] at hle
    exact_mod_cast (by nlinarith [P.one_le_degree_of_isFunctionField hK] : (P.degree : ℤ) ≤ n)

end LSeriesEuler

end TauCeti
