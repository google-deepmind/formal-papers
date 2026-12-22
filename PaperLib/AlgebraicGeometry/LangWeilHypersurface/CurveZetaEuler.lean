module

public import PaperLib.NumberTheory.ArithmeticGeometry.HasseWeilZeta
public import PaperLib.NumberTheory.FunctionField.ZetaSeries
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
public import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree

/-!
# Euler Product, Constant Extensions, and F. K. Schmidt's Theorem for Function Fields

For an algebraic function field `F / k` over a finite constant field `k` ($q = |k|$) with exact
constants (`IsIntegrallyClosedIn k F`), this module establishes:

* Construction of the finite constant extension $F_n = F \cdot k_n$ of any positive degree $n$,
  inside `AlgebraicClosure F`, with exact constant field $k_n$ ($|k_n| = q^n$) and preserved genus.
* Place-degree counting in $F_n$: the number of rational places of $F_n / k_n$ equals
  $N_n(F / k) = \sum_{\deg P \mid n} \deg P$, and if $\delta \mid \deg P$, then every place of
  $F_\delta / k_\delta$ over $P$ has degree $\deg P / \delta$.
* Formal Euler product in $\mathbb{Q}\llbracket T \rrbracket$:
  $\mathrm{map}_{\mathbb{Z}\to\mathbb{Q}}(Z_{F/k}(T)) = \mathrm{seqZeta}(n \mapsto N_n(F/k))$.
* **F. K. Schmidt's Theorem** (`exists_divisor_degree_eq_one`): every algebraic function field
  over a finite exact constant field admits a divisor of degree $1$.
* **Weil trace formula**: factoring $L_{F/k}(T) = \prod_{\alpha \in \mathcal{R}} (1 - \alpha T)$
  over $\mathbb{C}$ gives $N_n(F/k) = q^n + 1 - \sum_{\alpha \in \mathcal{R}} \alpha^n$ for every
  $n \ge 1$.
-/

@[expose] public section

open Polynomial
open scoped BigOperators IntermediateField PowerSeries

namespace TauCeti

/-! ### 1. Finite-field splitting and constant extensions -/

section FiniteFieldConstExt

private lemma X_pow_sub_X_separable_and_natDegree
    {k : Type*} [Field k] [Finite k] {L : Type*} [Field L] [Algebra k L]
    {n : ℕ} (hn : 0 < n) :
    let f : Polynomial L := X ^ (Nat.card k ^ n) - X
    f.Separable ∧ f.natDegree = Nat.card k ^ n ∧ f ≠ 0 := by
  classical
  set q := Nat.card k
  have hq : 1 < q := Finite.one_lt_card
  have hqn : 1 < q ^ n := one_lt_pow₀ hq hn.ne'
  have _ : Fintype k := Fintype.ofFinite k
  obtain ⟨m, -, hcard⟩ := FiniteField.card k (ringChar k)
  have hchar_dvd : ringChar k ∣ q ^ n := by
    have hq_eq : q = Fintype.card k := Nat.card_eq_fintype_card
    exact dvd_pow (hq_eq.symm ▸ hcard.symm ▸ dvd_pow_self _ m.ne_zero) hn.ne'
  have hqn_zero : ((q ^ n : ℕ) : L) = 0 := by
    rw [← map_natCast (algebraMap k L),
      (CharP.cast_eq_zero_iff k (ringChar k) _).mpr hchar_dvd, map_zero]
  set f : Polynomial L := X ^ (q ^ n) - X
  have hsep : f.Separable := by
    rw [Polynomial.Separable]
    have hd : f.derivative = -1 := by
      simp only [f, derivative_sub, derivative_X_pow, derivative_X, hqn_zero, C_0, zero_mul,
        zero_sub]
    rw [hd]
    exact isCoprime_one_right.neg_right
  have hdeg : f.natDegree = q ^ n := by
    have hlt : (X : Polynomial L).natDegree < (X ^ (q ^ n) : Polynomial L).natDegree := by
      rw [natDegree_X, natDegree_X_pow]; exact hqn
    rw [show f = X ^ (q ^ n) - X from rfl, natDegree_sub_eq_left_of_natDegree_lt hlt,
      natDegree_X_pow]
  have hne : f ≠ 0 := by
    intro h0; have := congrArg natDegree h0; rw [hdeg, natDegree_zero] at this; omega
  exact ⟨hsep, hdeg, hne⟩

/-- For any `n ≥ 1` and splitting field `K / k` of `X ^ (|k| ^ n) - X` over a finite field `k`,
we have `|K| = |k| ^ n`, `[K : k] = n`, and `∀ c : K, c ^ (|k| ^ n) = c`. -/
lemma natCard_eq_pow_of_isSplittingField_X_pow_sub_X
    {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    {n : ℕ} (hn : 0 < n)
    (hsplit : Polynomial.IsSplittingField k K (X ^ (Nat.card k ^ n) - X)) :
    Nat.card K = Nat.card k ^ n ∧ Module.finrank k K = n ∧
      (∀ c : K, c ^ (Nat.card k ^ n) = c) := by
  classical
  set q := Nat.card k
  have hq : 1 < q := Finite.one_lt_card
  set f : Polynomial k := X ^ (q ^ n) - X
  obtain ⟨hsep, hf_deg, hfne⟩ := X_pow_sub_X_separable_and_natDegree (k := k) (L := k) hn
  have hp_prime : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  have _ : CharP K (ringChar k) := charP_of_injective_algebraMap (algebraMap k K).injective _
  have hadd_pow (a b : K) : (a + b) ^ (q ^ n) = a ^ (q ^ n) + b ^ (q ^ n) := by
    have _ : Fintype k := Fintype.ofFinite k
    obtain ⟨m, -, hcard⟩ := FiniteField.card k (ringChar k)
    have hqn_p : q ^ n = ringChar k ^ ((m : ℕ) * n) := by
      rw [show q = Fintype.card k from Nat.card_eq_fintype_card, hcard, ← pow_mul]
    rw [hqn_p]
    have _ : ExpChar K (ringChar k) := ExpChar.prime hp_prime
    exact add_pow_expChar_pow a b (ringChar k) ((m : ℕ) * n)
  have hroot_iff (x : K) : x ∈ f.rootSet K ↔ x ^ (q ^ n) = x := by
    rw [Polynomial.mem_rootSet]
    have hfne' : f ≠ 0 := hfne
    simp only [hfne', ne_eq, not_false_eq_true, true_and, f, map_sub, map_pow, aeval_X, sub_eq_zero]
  let S : Subalgebra k K :=
    { carrier := {x : K | x ^ (q ^ n) = x}
      mul_mem' := fun {a b} ha hb ↦ by
        change (a * b) ^ (q ^ n) = a * b; rw [mul_pow, ha, hb]
      one_mem' := one_pow _
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b) ^ (q ^ n) = a + b; rw [hadd_pow, ha, hb]
      zero_mem' := zero_pow (by positivity)
      algebraMap_mem' := fun c ↦ by
        change (algebraMap k K c) ^ (q ^ n) = algebraMap k K c
        rw [← map_pow]
        congr 1
        have _ : Fintype k := Fintype.ofFinite k
        have h1 : c ^ q = c := by
          rw [show q = Fintype.card k from Nat.card_eq_fintype_card]
          exact FiniteField.pow_card c
        have hpow_c : ∀ m : ℕ, c ^ (q ^ m) = c := fun m ↦ by
          induction m with
          | zero => simp
          | succ r ih => rw [pow_succ, pow_mul, ih, h1]
        exact hpow_c n }
  have hStop : S = ⊤ := by
    rw [eq_top_iff]
    calc (⊤ : Subalgebra k K) = Algebra.adjoin k (f.rootSet K) :=
          hsplit.adjoin_rootSet.symm
      _ ≤ S := Algebra.adjoin_le fun x hx ↦ (hroot_iff x).mp hx
  have hall : ∀ c : K, c ^ (q ^ n) = c := fun c ↦ by
    change c ∈ S; rw [hStop]; exact Algebra.mem_top
  have hrootSet_univ : f.rootSet K = Set.univ := by ext x; simp [hroot_iff, hall x]
  have hcard_roots : (f.rootSet K).ncard = q ^ n := by
    have hcard_fin : (f.map (algebraMap k K)).roots.toFinset.card = q ^ n := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep.map),
        ← Polynomial.Splits.natDegree_eq_card_roots hsplit.splits,
        Polynomial.natDegree_map_eq_of_injective (algebraMap k K).injective, hf_deg]
    rw [Polynomial.rootSet_def, Set.ncard_coe_finset, hcard_fin]
  have _ : FiniteDimensional k K := Polynomial.IsSplittingField.finiteDimensional K f
  have _ : Finite K := Module.finite_of_finite k
  have hcard_K : Nat.card K = q ^ n := by
    have h1 : (Set.univ : Set K).ncard = Nat.card K := Set.ncard_univ K
    rw [← hrootSet_univ] at h1
    exact h1.symm.trans hcard_roots
  have hfinrank : Module.finrank k K = n := by
    have _ : Fintype k := Fintype.ofFinite k
    have _ : Fintype K := Fintype.ofFinite K
    have hpow := Module.card_eq_pow_finrank (K := k) (V := K)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_K] at hpow
    exact (Nat.pow_right_injective hq hpow).symm
  exact ⟨hcard_K, hfinrank, hall⟩

/-- If `L / k` is a finite extension of finite fields with `[L : k] ∣ n` and `K / k` is a
splitting field of `X ^ (|k| ^ n) - X`, then `L` admits a `k`-algebra embedding into `K`. -/
lemma exists_algHom_of_finrank_dvd
    {k L K : Type*} [Field k] [Finite k] [Field L] [Algebra k L] [FiniteDimensional k L]
    [Field K] [Algebra k K] {n : ℕ} (hn : 0 < n)
    (hsplit : Polynomial.IsSplittingField k K (X ^ (Nat.card k ^ n) - X))
    (hdvd : Module.finrank k L ∣ n) :
    Nonempty (L →ₐ[k] K) := by
  classical
  have _ : Finite L := Module.finite_of_finite k
  have _ : Fintype L := Fintype.ofFinite L
  have _ : Fintype k := Fintype.ofFinite k
  have _ : Algebra.IsSeparable k L := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k L
  have hα_int : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  set q := Nat.card k
  set d := Module.finrank k L
  have hcardL : Nat.card L = q ^ d := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k) (V := L),
      show q = Fintype.card k from Nat.card_eq_fintype_card]
  have hα_pow_d : α ^ (q ^ d) = α := by
    rw [← hcardL, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card α
  obtain ⟨m, hm⟩ := hdvd
  have hα_pow_n : α ^ (q ^ n) = α := by
    rw [hm, pow_mul]
    have hpow : ∀ r : ℕ, α ^ ((q ^ d) ^ r) = α := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ, pow_mul, ih, hα_pow_d]
    exact hpow m
  have hmin_dvd : minpoly k α ∣ X ^ (q ^ n) - X :=
    minpoly.dvd k α (by simp [hα_pow_n])
  obtain ⟨-, -, hfne⟩ := X_pow_sub_X_separable_and_natDegree (k := k) (L := k) hn
  have hmin_splits : ((minpoly k α).map (algebraMap k K)).Splits :=
    hsplit.splits.of_dvd (Polynomial.map_ne_zero hfne)
      (Polynomial.map_dvd (algebraMap k K) hmin_dvd)
  have hdeg_pos : 0 < ((minpoly k α).map (algebraMap k K)).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap k K).injective]
    exact minpoly.natDegree_pos hα_int
  have hdeg_ne : ((minpoly k α).map (algebraMap k K)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero (minpoly.ne_zero hα_int))]
    exact_mod_cast hdeg_pos.ne'
  obtain ⟨β, hβ⟩ := hmin_splits.exists_eval_eq_zero hdeg_ne
  have hβ_aeval : aeval β (minpoly k α) = 0 := by rwa [aeval_def, ← Polynomial.eval_map]
  let e : L ≃ₐ[k] k⟮α⟯ :=
    IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hα.symm)
  let ψ : L →ₐ[k] K :=
    (AdjoinRoot.liftAlgHom (minpoly k α) (Algebra.ofId k K) β hβ_aeval).comp
      ((IntermediateField.adjoinRootEquivAdjoin k hα_int).symm.toAlgHom.comp e.toAlgHom)
  exact ⟨ψ⟩

/-- Existence of a finite constant field extension `F_n = F · k_n` of degree `n ≥ 1` over a
finite exact constant field `k`, realized inside `AlgebraicClosure F`. -/
theorem exists_constantExtension_of_pos {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {n : ℕ} (hn : 0 < n) :
    ∃ (F' : IntermediateField F (AlgebraicClosure F)) (k' : IntermediateField k F'),
      FiniteDimensional k k' ∧ Normal k k' ∧
        Polynomial.IsSplittingField k k' (X ^ (Nat.card k ^ n) - X) ∧
        constantCompositum F k' F' = ⊤ ∧
        Nat.card k' = Nat.card k ^ n ∧ Module.finrank k k' = n ∧
        IsIntegrallyClosedIn k' F' ∧ IsFunctionField k' F' ∧ genus k' F' = genus k F := by
  obtain ⟨F', k', hfd, hnorm, -, hsplit, hcomp⟩ :=
    exists_finiteDimensional_normal_splits_constantCompositum_eq_top (k := k) F
      (X ^ (Nat.card k ^ n) - X)
  have _ : FiniteDimensional k k' := hfd
  have _ : Normal k k' := hnorm
  have _ : Algebra.IsSeparable k k' := inferInstance
  obtain ⟨hcard, hrank, -⟩ := natCard_eq_pow_of_isSplittingField_X_pow_sub_X hn hsplit
  exact ⟨F', k', hfd, hnorm, hsplit, hcomp, hcard, hrank,
    IsIntegrallyClosedIn.of_constantCompositum_eq_top (k := k) (F := F) hex hcomp,
    hF.of_constantCompositum_eq_top hcomp,
    genus_eq_genus_of_constantCompositum_eq_top hF hex hcomp⟩

end FiniteFieldConstExt

/-! ### 2. Rational place counts and splitting in finite constant extensions -/

section PlaceCounts
variable (k F : Type*) [Field k] [Field F] [Algebra k F]
/-- The number $N_1(F / k)$ of places of degree $1$ of $F / k$. -/
noncomputable def rationalPlaceCount : ℕ := Nat.card {P : Place k F | P.degree = 1}

lemma rationalPlaceCount_def :
    rationalPlaceCount k F = Nat.card {P : Place k F | P.degree = 1} := rfl

/-- The degree-divisor sum $N_n(F / k) = \sum_{\deg P \mid n} \deg P$. -/
noncomputable def placeDegreeDivSum (n : ℕ) : ℕ :=
  ∑ᶠ P : Place k F, if P.degree ∣ n then P.degree else 0

lemma placeDegreeDivSum_def (n : ℕ) :
    placeDegreeDivSum k F n = ∑ᶠ P : Place k F, if P.degree ∣ n then P.degree else 0 := rfl
end PlaceCounts

section PlaceCountProps

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The set of places of degree $1$ is finite over a finite constant field. -/
theorem finite_setOf_degree_eq_one (hF : IsFunctionField k F) [Finite k] :
    {P : Place k F | P.degree = 1}.Finite :=
  (Place.finite_setOf_degree_le hF 1).subset fun _ hP ↦ le_of_eq hP

/-- For $n \ge 1$, the support of `fun P ↦ if P.degree ∣ n then P.degree else 0` is finite. -/
theorem finite_support_placeDegreeDivSum (hF : IsFunctionField k F) [Finite k]
    {n : ℕ} (hn : 0 < n) :
    (Function.support fun P : Place k F ↦ if P.degree ∣ n then P.degree else 0).Finite := by
  refine (Place.finite_setOf_degree_le hF n).subset fun P hP ↦ ?_
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
  exact Nat.le_of_dvd hn hP.1

/-- Every effective divisor of degree $1$ is `ofPoint P` for a unique place `P` of degree $1$. -/
theorem effectiveDivisorCount_one_eq_rationalPlaceCount (hF : IsFunctionField k F) :
    Divisor.effectiveDivisorCount k F 1 = rationalPlaceCount k F := by
  classical
  rw [Divisor.effectiveDivisorCount_def, rationalPlaceCount]
  refine Nat.card_congr ?_
  have hexists_unique : ∀ D : Divisor k F, 0 ≤ D → Divisor.degree D = 1 →
      ∃! P : Place k F, P.degree = 1 ∧ D = AlgebraicGeometry.WeilDivisor.ofPoint P := by
    intro D hD0 hDdeg
    have hD0' : ∀ Q, 0 ≤ AlgebraicGeometry.WeilDivisor.coeff D Q :=
      AlgebraicGeometry.WeilDivisor.le_iff.mp hD0
    have hsupp : ∃ P : Place k F, AlgebraicGeometry.WeilDivisor.coeff D P ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : D = 0 := AlgebraicGeometry.WeilDivisor.ext h
      rw [h0, Divisor.degree_zero] at hDdeg
      omega
    obtain ⟨P₀, hP₀⟩ := hsupp
    have hP₀_pos : 1 ≤ AlgebraicGeometry.WeilDivisor.coeff D P₀ := by have := hD0' P₀; omega
    have hP₀_deg : 1 ≤ P₀.degree := P₀.one_le_degree_of_isFunctionField hF
    have hmem : P₀ ∈ D.support := AlgebraicGeometry.WeilDivisor.mem_support_iff.mpr hP₀
    have hsum : ∑ Q ∈ D.support, AlgebraicGeometry.WeilDivisor.coeff D Q * (Q.degree : ℤ) = 1 := by
      simpa [Divisor.degree_apply, Finsupp.sum, AlgebraicGeometry.WeilDivisor.coeff] using hDdeg
    have hsplit : AlgebraicGeometry.WeilDivisor.coeff D P₀ * (P₀.degree : ℤ) +
        ∑ Q ∈ D.support.erase P₀, AlgebraicGeometry.WeilDivisor.coeff D Q * (Q.degree : ℤ) = 1 := by
      rw [Finset.add_sum_erase D.support
        (fun Q ↦ AlgebraicGeometry.WeilDivisor.coeff D Q * (Q.degree : ℤ)) hmem, hsum]
    have hrest_nonneg : 0 ≤ ∑ Q ∈ D.support.erase P₀,
        AlgebraicGeometry.WeilDivisor.coeff D Q * (Q.degree : ℤ) :=
      Finset.sum_nonneg fun Q _ ↦ mul_nonneg (hD0' Q) (Nat.cast_nonneg _)
    have hDP₀ : AlgebraicGeometry.WeilDivisor.coeff D P₀ = 1 := by nlinarith
    have hdeg1 : P₀.degree = 1 := by nlinarith
    have hrest0 : ∑ Q ∈ D.support.erase P₀,
        AlgebraicGeometry.WeilDivisor.coeff D Q * (Q.degree : ℤ) = 0 := by nlinarith
    have hDeq : D = AlgebraicGeometry.WeilDivisor.ofPoint P₀ := by
      refine AlgebraicGeometry.WeilDivisor.ext fun Q ↦ ?_
      by_cases hQ : Q = P₀
      · subst hQ; rw [hDP₀, AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self]
      · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQ]
        by_contra hDQ
        have hQmem : Q ∈ D.support.erase P₀ :=
          Finset.mem_erase.mpr ⟨hQ, AlgebraicGeometry.WeilDivisor.mem_support_iff.mpr hDQ⟩
        have hle := Finset.single_le_sum
          (f := fun R ↦ AlgebraicGeometry.WeilDivisor.coeff D R * (R.degree : ℤ))
          (fun R _ ↦ mul_nonneg (hD0' R) (Nat.cast_nonneg _)) hQmem
        have hQpos : 1 ≤ AlgebraicGeometry.WeilDivisor.coeff D Q := by have := hD0' Q; omega
        have hQdeg : 1 ≤ Q.degree := Q.one_le_degree_of_isFunctionField hF
        nlinarith
    refine ⟨P₀, ⟨hdeg1, hDeq⟩, fun P ⟨_, hPeq⟩ ↦ ?_⟩
    by_contra hne
    have h := congrArg (fun E : Divisor k F ↦ AlgebraicGeometry.WeilDivisor.coeff E P)
      (hDeq.symm.trans hPeq)
    rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hne,
      AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self] at h
    exact zero_ne_one h
  let φ : {P : Place k F | P.degree = 1} → Divisor.effectiveDivisorsOfDegree k F 1 :=
    fun P ↦ ⟨AlgebraicGeometry.WeilDivisor.ofPoint P.val,
      ⟨AlgebraicGeometry.WeilDivisor.ofPoint_nonneg P.val, by
        rw [Divisor.degree_ofPoint, P.property, Nat.cast_one]⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun ⟨P₁, _⟩ ⟨P₂, _⟩ h ↦ ?_, fun ⟨D, hD0, hDdeg⟩ ↦ ?_⟩
    · apply Subtype.ext
      by_contra hne
      have h1 := congrArg (fun E : Divisor.effectiveDivisorsOfDegree k F 1 ↦
        AlgebraicGeometry.WeilDivisor.coeff E.val P₁) h
      simp only [φ, AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self,
        AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hne] at h1
      exact one_ne_zero h1
    · obtain ⟨P, ⟨hPdeg, hDeq⟩, -⟩ := hexists_unique D hD0 hDdeg
      exact ⟨⟨P, hPdeg⟩, Subtype.ext hDeq.symm⟩
  exact (Equiv.ofBijective φ hbij).symm

/-- In a degree-$n$ constant extension `F' = F · k'` over finite `k`, a place `P'` of `F' / k'`
has degree `1` iff `(P'.restrict k F).degree ∣ n`. -/
theorem degree_eq_one_iff_restrict_degree_dvd
    {k' F' : Type*} [Field k'] [Field F'] [Finite k]
    [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional k k'] [Normal k k']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {n : ℕ} (hn : 0 < n)
    (hsplit : Polynomial.IsSplittingField k k' (X ^ (Nat.card k ^ n) - X))
    (hcomp : constantCompositum F k' F' = ⊤) (P' : Place k' F') :
    let _ := isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
    P'.degree = 1 ↔ (P'.restrict k F).degree ∣ n := by
  let _ := isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  let _ := finiteDimensional_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  have _ : Algebra.IsSeparable k k' := inferInstance
  obtain ⟨-, hrank, -⟩ := natCard_eq_pow_of_isSplittingField_X_pow_sub_X hn hsplit
  constructor
  · intro h1
    have hdeg := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict k F P'
    rw [hrank, h1, mul_one] at hdeg
    exact ⟨Place.relativeDegree k F P', by linarith⟩
  · intro hdvd
    have _ : FiniteDimensional k (P'.restrict k F).ResidueField :=
      (P'.restrict k F).finiteDimensional_residueField hF
    obtain ⟨φ⟩ := exists_algHom_of_finrank_dvd hn hsplit (by
      rwa [Place.degree_eq_finrank] at hdvd)
    exact Place.degree_eq_one_of_constantCompositum_eq_top hF hex hcomp P' φ

/-- The rational place count of a degree-$n$ constant extension `F' = F · k'` equals
`placeDegreeDivSum k F n`. -/
theorem rationalPlaceCount_constantExtension
    {k' F' : Type*} [Field k'] [Field F'] [Finite k]
    [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional k k'] [Normal k k']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {n : ℕ} (hn : 0 < n)
    (hsplit : Polynomial.IsSplittingField k k' (X ^ (Nat.card k ^ n) - X))
    (hcomp : constantCompositum F k' F' = ⊤) :
    rationalPlaceCount k' F' = placeDegreeDivSum k F n := by
  classical
  let _ := isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  let _ := finiteDimensional_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  have _ : Algebra.IsSeparable k k' := inferInstance
  have _ : Finite k' := Module.finite_of_finite k
  have hF' : IsFunctionField k' F' := hF.of_constantCompositum_eq_top hcomp
  have hfin1 : {P' : Place k' F' | P'.degree = 1}.Finite := finite_setOf_degree_eq_one hF'
  have hfinS : {P : Place k F | P.degree ∣ n}.Finite :=
    (Place.finite_setOf_degree_le hF n).subset fun P hP ↦ Nat.le_of_dvd hn hP
  have hsupp_sub :
      (Function.support fun P : Place k F ↦ if P.degree ∣ n then P.degree else 0) ⊆
      hfinS.toFinset := by
    intro P hP
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
    exact hfinS.mem_toFinset.mpr hP.1
  rw [placeDegreeDivSum, finsum_eq_sum_of_support_subset _ hsupp_sub]
  have hsum_eq : ∑ P ∈ hfinS.toFinset, (if P.degree ∣ n then P.degree else 0) =
      ∑ P ∈ hfinS.toFinset, P.degree :=
    Finset.sum_congr rfl fun P hP ↦ by
      have hPd : P.degree ∣ n := hfinS.mem_toFinset.mp hP
      simp [hPd]
  rw [hsum_eq, rationalPlaceCount, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin1]
  let g : Place k' F' → Place k F := fun P' ↦ P'.restrict k F
  have hmaps : ∀ P' ∈ hfin1.toFinset, g P' ∈ hfinS.toFinset := fun P' hP' ↦ by
    rw [Set.Finite.mem_toFinset] at hP' ⊢
    exact (degree_eq_one_iff_restrict_degree_dvd hF hex hn hsplit hcomp P').mp hP'
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hPdvd : P.degree ∣ n := hfinS.mem_toFinset.mp hP
  have _ : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
  obtain ⟨φ⟩ := exists_algHom_of_finrank_dvd hn hsplit
    (by rwa [Place.degree_eq_finrank] at hPdvd)
  have hfib_eq : {P' ∈ hfin1.toFinset | g P' = P} =
      (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P).toFinset := by
    ext P'
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, g]
    exact ⟨fun h ↦ h.2, fun h ↦
      ⟨(degree_eq_one_iff_restrict_degree_dvd hF hex hn hsplit hcomp P').mpr
        (h ▸ hPdvd), h⟩⟩
  rw [hfib_eq, ← Set.ncard_eq_toFinset_card _
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P)]
  exact Place.ncard_setOf_restrict_eq_eq_degree_of_constantCompositum_eq_top hF hex hcomp P φ

/-- In a degree-`δ` constant extension `F' = F · k'` over finite `k`, if `δ ∣ P.degree`, then
every place `P'` over `P` has `δ * P'.degree = P.degree`, and there are `δ` places over `P`. -/
theorem mul_degree_eq_of_dvd_degree_restrict
    {k' F' : Type*} [Field k'] [Field F'] [Finite k]
    [Algebra k k'] [Algebra k F'] [Algebra k' F'] [Algebra F F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    [FiniteDimensional k k'] [Normal k k']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {δ : ℕ} (hδ : 0 < δ)
    (hsplit : Polynomial.IsSplittingField k k' (X ^ (Nat.card k ^ δ) - X))
    (hcomp : constantCompositum F k' F' = ⊤) {P : Place k F} (hdvd : δ ∣ P.degree) :
    let _ := isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
    (∀ P' : Place k' F', P'.restrict k F = P → δ * P'.degree = P.degree) ∧
      {P' : Place k' F' | P'.restrict k F = P}.ncard = δ := by
  classical
  let _ := isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  let _ := finiteDimensional_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  have _ : Algebra.IsSeparable k k' := inferInstance
  have _ : Finite k' := Module.finite_of_finite k
  obtain ⟨-, hrank, hk'_pow⟩ := natCard_eq_pow_of_isSplittingField_X_pow_sub_X hδ hsplit
  have hdeg_each : ∀ P' : Place k' F', P'.restrict k F = P → δ * P'.degree = P.degree := by
    intro P' hP'
    have _ : FiniteDimensional k P.ResidueField := P.finiteDimensional_residueField hF
    have _ : Finite P.ResidueField := Module.finite_of_finite k
    have _ : Fintype P.ResidueField := Fintype.ofFinite P.ResidueField
    have _ : Fintype k := Fintype.ofFinite k
    set q := Nat.card k
    have hq : 1 < q := Finite.one_lt_card
    have hPpos : 0 < P.degree := P.one_le_degree_of_isFunctionField hF
    have hcard_resP : Fintype.card P.ResidueField = q ^ P.degree := by
      rw [Module.card_eq_pow_finrank (K := k) (V := P.ResidueField),
        show q = Fintype.card k from Nat.card_eq_fintype_card, ← Place.degree_eq_finrank]
    set fδ : Polynomial P.ResidueField := X ^ (q ^ δ) - X
    set fP : Polynomial P.ResidueField := X ^ (q ^ P.degree) - X
    obtain ⟨hfδ_sep, hfδ_deg, hfδ_ne⟩ :=
      X_pow_sub_X_separable_and_natDegree (k := k) (L := P.ResidueField) hδ
    obtain ⟨-, hfP_deg, hfP_ne⟩ :=
      X_pow_sub_X_separable_and_natDegree (k := k) (L := P.ResidueField) hPpos
    have hfδ_dvd : fδ ∣ fP := by
      obtain ⟨m, hm⟩ := hdvd
      have hdiv_exp : (q ^ δ - 1) ∣ (q ^ P.degree - 1) := by
        rw [hm, pow_mul]; exact Nat.sub_one_dvd_pow_sub_one (q ^ δ) m
      obtain ⟨r, hr⟩ := hdiv_exp
      have hqδ : 1 ≤ q ^ δ := Nat.one_le_pow δ q (by omega)
      have hqP : 1 ≤ q ^ P.degree := Nat.one_le_pow P.degree q (by omega)
      have h1 : fδ = X * (X ^ (q ^ δ - 1) - 1) := by
        rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hqδ]
      have h2 : fP = X * (X ^ (q ^ P.degree - 1) - 1) := by
        rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hqP]
      rw [h1, h2]
      refine mul_dvd_mul_left X ?_
      rw [hr, pow_mul]
      simpa using sub_dvd_pow_sub_pow (X ^ (q ^ δ - 1) : Polynomial P.ResidueField) 1 r
    have hfP_splits : fP.Splits := by
      rw [Polynomial.splits_iff_card_roots]
      have hroots_eq : fP.roots = Finset.univ.val := by
        rw [show fP = X ^ Fintype.card P.ResidueField - X from by rw [hcard_resP]]
        exact FiniteField.roots_X_pow_card_sub_X P.ResidueField
      rw [hroots_eq, Finset.card_val, Finset.card_univ, hcard_resP, hfP_deg]
    have hfδ_splits : fδ.Splits := hfP_splits.of_dvd hfP_ne hfδ_dvd
    subst hP'
    let ι : (P'.restrict k F).ResidueField →+* P'.ResidueField :=
      algebraMap (P'.restrict k F).ResidueField P'.ResidueField
    have hroots_P_card : fδ.roots.toFinset.card = q ^ δ := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hfδ_sep),
        ← Polynomial.Splits.natDegree_eq_card_roots hfδ_splits, hfδ_deg]
    set fδ' : Polynomial P'.ResidueField := X ^ (q ^ δ) - X
    have hfδ'_map : fδ' = fδ.map ι := by simp [fδ, fδ']
    have hfδ'_ne : fδ' ≠ 0 := hfδ'_map ▸ Polynomial.map_ne_zero hfδ_ne
    have himage_sub : fδ.roots.toFinset.image ι ⊆ fδ'.roots.toFinset := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfδ'_ne, Polynomial.IsRoot.def]
      have hroot := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
      simp only [fδ, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero] at hroot
      simp only [fδ', eval_sub, eval_pow, eval_X, ← map_pow, hroot, sub_self]
    have hroots_eq : fδ.roots.toFinset.image ι = fδ'.roots.toFinset := by
      refine Finset.eq_of_subset_of_card_le himage_sub ?_
      rw [Finset.card_image_of_injective _ ι.injective, hroots_P_card]
      calc fδ'.roots.toFinset.card ≤ fδ'.roots.card := Multiset.toFinset_card_le _
        _ ≤ fδ'.natDegree := Polynomial.card_roots' _
        _ = q ^ δ := by
          rw [hfδ'_map, Polynomial.natDegree_map_eq_of_injective ι.injective, hfδ_deg]
    have hk'_in_range : ∀ c : k', algebraMap k' P'.ResidueField c ∈ Set.range ι := fun c ↦ by
      have hmem : algebraMap k' P'.ResidueField c ∈ fδ'.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hfδ'_ne, Polynomial.IsRoot.def]
        simp only [fδ', eval_sub, eval_pow, eval_X, ← map_pow, hk'_pow c, sub_self]
      rw [← hroots_eq, Finset.mem_image] at hmem
      obtain ⟨x, -, hx⟩ := hmem
      exact ⟨x, hx⟩
    have hsurj : Function.Surjective ι := fun y ↦ by
      have hy : y ∈ Submodule.span (P'.restrict k F).ResidueField
          (Set.range (algebraMap k' P'.ResidueField)) := by
        rw [Place.span_range_algebraMap_residueField_eq_top_of_constantCompositum_eq_top
          hF hex hcomp P']
        exact Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem z hz => obtain ⟨c, rfl⟩ := hz; exact hk'_in_range c
      | zero => exact ⟨0, map_zero _⟩
      | add _ _ _ _ hx₁ hx₂ =>
        obtain ⟨a₁, rfl⟩ := hx₁; obtain ⟨a₂, rfl⟩ := hx₂
        exact ⟨a₁ + a₂, map_add _ a₁ a₂⟩
      | smul r _ _ hx =>
        obtain ⟨a, rfl⟩ := hx; exact ⟨r * a, by rw [map_mul, Algebra.smul_def]⟩
    have hrel : Place.relativeDegree k F P' = 1 := by
      rw [Place.relativeDegree_def]
      let e : (P'.restrict k F).ResidueField ≃ₗ[(P'.restrict k F).ResidueField]
          P'.ResidueField :=
        LinearEquiv.ofBijective (Algebra.linearMap _ _) ⟨ι.injective, hsurj⟩
      rw [← e.finrank_eq, Module.finrank_self]
    have hdeg := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict k F P'
    rw [hrank, hrel, one_mul] at hdeg
    exact hdeg
  refine ⟨hdeg_each, ?_⟩
  have hfin := Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P
  have hsum := Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top hF hex hcomp P
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hsum
  have hmul : δ * P.degree = δ * ∑ P' ∈ hfin.toFinset, P'.degree :=
    congrArg (δ * ·) hsum.symm
  rw [Finset.mul_sum, Finset.sum_congr rfl fun P' hP' ↦ hdeg_each P' (hfin.mem_toFinset.mp hP'),
    Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin] at hmul
  exact Nat.mul_right_cancel (P.one_le_degree_of_isFunctionField hF) hmul.symm

end PlaceCountProps

/-! ### 3. Formal Euler product for `TauCeti.zetaSeries` -/

section EulerProduct

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private def effDivSupportedOn (S : Finset (Place k F)) (m : ℕ) : Set (Divisor k F) :=
  {D : Divisor k F | 0 ≤ D ∧ Divisor.degree D = (m : ℤ) ∧
    ∀ P, AlgebraicGeometry.WeilDivisor.coeff D P ≠ 0 → P ∈ S}

private lemma finite_effDivSupportedOn (hF : IsFunctionField k F) [Finite k]
    (S : Finset (Place k F)) (m : ℕ) : (effDivSupportedOn S m).Finite :=
  (Divisor.finite_effectiveDivisorsOfDegree hF m).subset fun _ hD ↦ ⟨hD.1, hD.2.1⟩

private lemma coeff_prod_eulerFactor_eq_card_effDivSupportedOn
    (hF : IsFunctionField k F) [Finite k] (S : Finset (Place k F)) (m : ℕ) :
    PowerSeries.coeff m (∏ P ∈ S, PowerSeries.eulerFactor ℚ P.degree) =
      (Nat.card ↥(effDivSupportedOn S m) : ℚ) := by
  classical
  induction S using Finset.induction generalizing m with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    by_cases hm : m = 0
    · subst hm
      have hset : effDivSupportedOn (k := k) (F := F) ∅ 0 = {0} := by
        ext D
        simp only [effDivSupportedOn, Set.mem_ofPred_eq, Finset.notMem_empty, imp_false, not_not,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h0⟩ ↦ AlgebraicGeometry.WeilDivisor.ext h0, by rintro rfl; simp⟩
      simp [hset]
    · have hset : effDivSupportedOn (k := k) (F := F) ∅ m = ∅ := by
        ext D
        simp only [effDivSupportedOn, Set.mem_ofPred_eq, Finset.notMem_empty, imp_false, not_not,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro _ hdeg h0
        have hD0 : D = 0 := AlgebraicGeometry.WeilDivisor.ext h0
        rw [hD0, Divisor.degree_zero] at hdeg
        exact hm (by omega)
      simp [hm, hset]
  | insert P₀ S hP₀ ih =>
    rw [Finset.prod_insert hP₀, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ PowerSeries.coeff a (PowerSeries.eulerFactor ℚ P₀.degree) *
          PowerSeries.coeff b (∏ P ∈ S, PowerSeries.eulerFactor ℚ P.degree))]
    simp_rw [PowerSeries.coeff_eulerFactor, ih, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, ← Nat.cast_sum]
    congr 1
    let T := (Finset.range (m + 1)).filter (fun a ↦ P₀.degree ∣ a)
    have _ : Finite ↥(effDivSupportedOn (insert P₀ S) m) :=
      (finite_effDivSupportedOn hF (insert P₀ S) m).to_subtype
    have _ (a : T) : Finite ↥(effDivSupportedOn S (m - a.val)) :=
      (finite_effDivSupportedOn hF S (m - a.val)).to_subtype
    let _ := Fintype.ofFinite ↥(effDivSupportedOn (insert P₀ S) m)
    let _ (a : T) := Fintype.ofFinite ↥(effDivSupportedOn S (m - a.val))
    rw [← Finset.sum_coe_sort T (fun a ↦ Nat.card ↥(effDivSupportedOn S (m - a)))]
    simp_rw [← Fintype.card_eq_nat_card, ← Fintype.card_sigma]
    symm
    refine Fintype.card_congr
      { toFun := fun D ↦
          let c : ℕ := (AlgebraicGeometry.WeilDivisor.coeff D.val P₀).toNat
          have hD0' : ∀ Q, 0 ≤ AlgebraicGeometry.WeilDivisor.coeff D.val Q :=
            AlgebraicGeometry.WeilDivisor.le_iff.mp D.property.1
          have hc_eq : (c : ℤ) = AlgebraicGeometry.WeilDivisor.coeff D.val P₀ :=
            Int.toNat_of_nonneg (hD0' P₀)
          have ha_le : c * P₀.degree ≤ m := by
            by_cases hc0 : AlgebraicGeometry.WeilDivisor.coeff D.val P₀ = 0
            · have : c = 0 := by omega
              simp [this]
            · have hle : AlgebraicGeometry.WeilDivisor.coeff D.val P₀ * (P₀.degree : ℤ) ≤
                  Divisor.degree D.val := by
                rw [Divisor.degree_apply, Finsupp.sum]
                exact Finset.single_le_sum
                  (f := fun Q ↦ AlgebraicGeometry.WeilDivisor.coeff D.val Q * (Q.degree : ℤ))
                  (fun Q _ ↦ mul_nonneg (hD0' Q) (Nat.cast_nonneg _))
                  (AlgebraicGeometry.WeilDivisor.mem_support_iff.mpr hc0)
              rw [D.property.2.1, ← hc_eq] at hle
              exact_mod_cast hle
          ⟨⟨c * P₀.degree, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le), dvd_mul_left _ _⟩⟩,
            ⟨D.val - (c : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P₀,
              ⟨AlgebraicGeometry.WeilDivisor.le_iff.mpr fun Q ↦ by
                rw [AlgebraicGeometry.WeilDivisor.coeff_zero,
                  AlgebraicGeometry.WeilDivisor.coeff_sub,
                  AlgebraicGeometry.WeilDivisor.coeff_zsmul]
                by_cases hQ : Q = P₀
                · subst hQ
                  rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one, hc_eq, sub_self]
                · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, sub_zero]
                  exact hD0' Q,
              by
                rw [map_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint, D.property.2.1,
                  Int.natCast_sub ha_le, Nat.cast_mul],
              fun Q hQ ↦ by
                rw [AlgebraicGeometry.WeilDivisor.coeff_sub,
                  AlgebraicGeometry.WeilDivisor.coeff_zsmul] at hQ
                by_cases hQP : Q = P₀
                · subst hQP
                  rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one, hc_eq, sub_self]
                    at hQ
                  exact (hQ rfl).elim
                · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQP, mul_zero, sub_zero]
                    at hQ
                  exact Finset.mem_of_mem_insert_of_ne (D.property.2.2 Q hQ) hQP⟩⟩⟩
        invFun := fun ⟨⟨a, ha⟩, ⟨D', hD'0, hD'deg, hD'supp⟩⟩ ↦
          let ha_le : a ≤ m :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
          let ha_dvd : P₀.degree ∣ a := (Finset.mem_filter.mp ha).2
          let c : ℕ := a / P₀.degree
          have hD'0' : ∀ Q, 0 ≤ AlgebraicGeometry.WeilDivisor.coeff D' Q :=
            AlgebraicGeometry.WeilDivisor.le_iff.mp hD'0
          ⟨D' + (c : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P₀,
            ⟨AlgebraicGeometry.WeilDivisor.le_iff.mpr fun Q ↦ by
              rw [AlgebraicGeometry.WeilDivisor.coeff_zero,
                AlgebraicGeometry.WeilDivisor.coeff_add,
                AlgebraicGeometry.WeilDivisor.coeff_zsmul]
              have h1 := hD'0' Q
              by_cases hQ : Q = P₀
              · subst hQ
                rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, mul_one]
                exact add_nonneg h1 (Nat.cast_nonneg c)
              · rw [AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, add_zero]
                exact h1,
            by
              rw [map_add, Divisor.degree_zsmul, Divisor.degree_ofPoint, hD'deg,
                Int.natCast_sub ha_le]
              have hcmul : (c : ℤ) * (P₀.degree : ℤ) = (a : ℤ) := by
                exact_mod_cast Nat.div_mul_cancel ha_dvd
              linarith,
            fun Q hQ ↦ by
              by_cases hQ0 : Q = P₀
              · exact hQ0 ▸ Finset.mem_insert_self P₀ S
              · rw [AlgebraicGeometry.WeilDivisor.coeff_add,
                  AlgebraicGeometry.WeilDivisor.coeff_zsmul,
                  AlgebraicGeometry.WeilDivisor.coeff_ofPoint_of_ne hQ0, mul_zero, add_zero] at hQ
                exact Finset.mem_insert_of_mem (hD'supp Q hQ)⟩⟩
        left_inv := fun ⟨D, hD0, _, _⟩ ↦ by
          apply Subtype.ext
          dsimp only
          rw [Nat.mul_div_cancel _ (P₀.one_le_degree_of_isFunctionField hF), sub_add_cancel]
        right_inv := fun ⟨⟨a, ha⟩, ⟨D', hD'0, hD'deg, hD'supp⟩⟩ ↦ by
          have ha_dvd : P₀.degree ∣ a := (Finset.mem_filter.mp ha).2
          have hD'P₀ : AlgebraicGeometry.WeilDivisor.coeff D' P₀ = 0 := by
            by_contra hne; exact hP₀ (hD'supp P₀ hne)
          have hval : AlgebraicGeometry.WeilDivisor.coeff
              (D' + ((a / P₀.degree : ℕ) : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P₀) P₀ =
              ((a / P₀.degree : ℕ) : ℤ) := by
            rw [AlgebraicGeometry.WeilDivisor.coeff_add, AlgebraicGeometry.WeilDivisor.coeff_zsmul,
              hD'P₀, AlgebraicGeometry.WeilDivisor.coeff_ofPoint_self, zero_add, mul_one]
          have ha_eq : (AlgebraicGeometry.WeilDivisor.coeff
              (D' + ((a / P₀.degree : ℕ) : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint P₀) P₀).toNat
              * P₀.degree = a := by
            rw [hval, Int.toNat_natCast, Nat.div_mul_cancel ha_dvd]
          refine Sigma.ext (Subtype.ext ha_eq) ?_
          refine (Subtype.heq_iff_coe_eq fun _ ↦ by dsimp only; rw [ha_eq]).mpr ?_
          dsimp only
          rw [hval, Int.toNat_natCast, add_sub_cancel_right] }

/-- If two sequences `c₁, c₂ : ℕ → A` in a commutative `ℚ`-algebra agree on `1 ≤ n ≤ N`, then
`PowerSeries.seqZeta c₁` and `PowerSeries.seqZeta c₂` agree on `coeff m` for all `m ≤ N`. -/
lemma coeff_seqZeta_eq_of_eq_le {A : Type*} [CommRing A] [Algebra ℚ A]
    {c₁ c₂ : ℕ → A} {N : ℕ} (h : ∀ n, 1 ≤ n → n ≤ N → c₁ n = c₂ n)
    {m : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m (PowerSeries.seqZeta c₁) =
      PowerSeries.coeff m (PowerSeries.seqZeta c₂) := by
  have hmul : PowerSeries.seqZeta c₁ =
      PowerSeries.seqZeta (fun n ↦ c₁ n - c₂ n) * PowerSeries.seqZeta c₂ := by
    rw [← PowerSeries.seqZeta_add_apply]
    exact PowerSeries.seqZeta_congr fun n _ ↦ by ring
  have hd_zero : ∀ k ≤ N,
      PowerSeries.coeff k (PowerSeries.seqZeta (fun n ↦ c₁ n - c₂ n)) =
        if k = 0 then 1 else 0 := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k _ =>
      rcases k with _ | r
      · simp [PowerSeries.coeff_zero_eq_constantCoeff]
      · simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hode := congrArg (PowerSeries.coeff r)
          (PowerSeries.mk_succ_mul_seqZeta (fun n ↦ c₁ n - c₂ n))
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
            PowerSeries.coeff a (PowerSeries.mk fun n ↦ c₁ (n + 1) - c₂ (n + 1)) *
              PowerSeries.coeff b (PowerSeries.seqZeta (fun n ↦ c₁ n - c₂ n)))] at hode
        have hsum0 : ∑ i ∈ Finset.range (r + 1),
            PowerSeries.coeff i (PowerSeries.mk fun n ↦ c₁ (n + 1) - c₂ (n + 1)) *
              PowerSeries.coeff (r - i) (PowerSeries.seqZeta (fun n ↦ c₁ n - c₂ n)) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [PowerSeries.coeff_mk, h (i + 1) (by omega) (by have := Finset.mem_range.mp hi; omega),
            sub_self, zero_mul]
        rw [hsum0] at hode
        have hne : ((r : ℚ) + 1) ≠ 0 := by positivity
        have hsmul : ((r : ℚ) + 1) •
            PowerSeries.coeff (r + 1) (PowerSeries.seqZeta (fun n ↦ c₁ n - c₂ n)) = 0 := by
          rw [Algebra.smul_def, map_add, map_natCast, map_one, mul_comm]; exact hode.symm
        have hinv := congrArg (((r : ℚ) + 1)⁻¹ • ·) hsmul
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hinv
  rw [hmul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
    PowerSeries.coeff a (PowerSeries.seqZeta (fun n ↦ c₁ n - c₂ n)) *
      PowerSeries.coeff b (PowerSeries.seqZeta c₂))]
  rw [Finset.sum_eq_single 0]
  · simp [hd_zero 0 (Nat.zero_le N)]
  · intro i hi hi0
    rw [hd_zero i (by have := Finset.mem_range.mp hi; omega),
      ite_eq_right_iff.mpr (fun h ↦ (hi0 h).elim), zero_mul]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos m))

/-- **Euler product identity in $\mathbb{Q}\llbracket T \rrbracket$**: for any algebraic function
field `F / k` over a finite constant field `k`,
$\mathrm{map}_{\mathbb{Z}\to\mathbb{Q}}(Z_{F/k}(T)) = \mathrm{seqZeta}(n \mapsto N_n(F/k))$. -/
theorem map_zetaSeries_eq_seqZeta (hF : IsFunctionField k F) [Finite k] :
    PowerSeries.map (Int.castRingHom ℚ) (TauCeti.zetaSeries k F) =
      PowerSeries.seqZeta (fun n ↦ (placeDegreeDivSum k F n : ℚ)) := by
  classical
  ext m
  rw [PowerSeries.coeff_map, TauCeti.coeff_zetaSeries]
  set S : Finset (Place k F) := (Place.finite_setOf_degree_le hF m).toFinset
  have h1 : PowerSeries.coeff m (∏ P ∈ S, PowerSeries.eulerFactor ℚ P.degree) =
      (Divisor.effectiveDivisorCount k F m : ℚ) := by
    rw [coeff_prod_eulerFactor_eq_card_effDivSupportedOn hF S m, Divisor.effectiveDivisorCount_def]
    congr 1
    have hset_eq : effDivSupportedOn S m = Divisor.effectiveDivisorsOfDegree k F m := by
      ext D
      simp only [effDivSupportedOn, Divisor.mem_effectiveDivisorsOfDegree_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨hD0, hDdeg⟩ ↦ ⟨hD0, hDdeg, fun P hDP ↦ ?_⟩⟩
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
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
      exact_mod_cast (by nlinarith [P.one_le_degree_of_isFunctionField hF] : (P.degree : ℤ) ≤ m)
    rw [hset_eq]
  have h2 : (∏ P ∈ S, PowerSeries.eulerFactor ℚ P.degree) =
      PowerSeries.seqZeta (fun n ↦ ∑ P ∈ S with P.degree ∣ n, (P.degree : ℚ)) :=
    PowerSeries.prod_eulerFactor_eq_seqZeta S Place.degree fun P _ ↦
      P.one_le_degree_of_isFunctionField hF
  have h3 : PowerSeries.coeff m (PowerSeries.seqZeta
        (fun n ↦ ∑ P ∈ S with P.degree ∣ n, (P.degree : ℚ))) =
      PowerSeries.coeff m (PowerSeries.seqZeta (fun n ↦ (placeDegreeDivSum k F n : ℚ))) := by
    refine coeff_seqZeta_eq_of_eq_le (N := m) (fun n hn1 hnm ↦ ?_) le_rfl
    rw [placeDegreeDivSum, finsum_eq_sum_of_support_subset _ (s := S)]
    · rw [Nat.cast_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun P _ ↦ by split_ifs <;> simp
    · intro P hP
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hP
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact (Nat.le_of_dvd (by omega) hP.1).trans hnm
  simp only [eq_intCast, Int.cast_natCast]
  rw [← h1, h2, h3]

end EulerProduct

/-! ### 4. F. K. Schmidt's Theorem (`exists_divisor_degree_eq_one`) -/

section FKSchmidt

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private lemma logOf_pow {A : Type*} [CommRing A] [Algebra ℚ A]
    {f : A⟦X⟧} (hf : PowerSeries.constantCoeff f = 1) (n : ℕ) :
    PowerSeries.logOf (f ^ n) = (n : ℚ) • PowerSeries.logOf f := by
  induction n with
  | zero => simp [PowerSeries.logOf_one]
  | succ m ih =>
    rw [pow_succ, PowerSeries.logOf_mul (by simp [hf]) hf, ih, Nat.cast_succ, add_smul, one_smul]

private noncomputable def expandSeries {R : Type*} [CommRing R] (δ : ℕ) (W : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if δ ∣ n then PowerSeries.coeff (n / δ) W else 0

private lemma coeff_expandSeries {R : Type*} [CommRing R] (δ : ℕ) (W : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (expandSeries δ W) =
      if δ ∣ n then PowerSeries.coeff (n / δ) W else 0 :=
  PowerSeries.coeff_mk n _

private lemma expandSeries_mul {R : Type*} [CommRing R] {δ : ℕ} (hδ : 0 < δ)
    (W₁ W₂ : R⟦X⟧) :
    expandSeries δ (W₁ * W₂) = expandSeries δ W₁ * expandSeries δ W₂ := by
  ext n
  rw [coeff_expandSeries]
  conv_rhs =>
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (expandSeries δ W₁) *
        PowerSeries.coeff b (expandSeries δ W₂))]
  simp_rw [coeff_expandSeries]
  by_cases hn : δ ∣ n
  · simp only [hn, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left m hδ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        PowerSeries.coeff a W₁ * PowerSeries.coeff b W₂)]
    have hfilt : ∑ i ∈ Finset.range (δ * m + 1),
        (if δ ∣ i then PowerSeries.coeff (i / δ) W₁ else 0) *
          (if δ ∣ δ * m - i then PowerSeries.coeff ((δ * m - i) / δ) W₂ else 0) =
        ∑ i ∈ (Finset.range (δ * m + 1)).filter (fun i ↦ δ ∣ i),
          PowerSeries.coeff (i / δ) W₁ * PowerSeries.coeff ((δ * m - i) / δ) W₂ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hdi : δ ∣ i
      · simp [hdi, Nat.dvd_sub (dvd_mul_right δ m) hdi]
      · simp [hdi]
    rw [hfilt]
    refine Finset.sum_nbij' (fun j ↦ δ * j) (fun i ↦ i / δ) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range]
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact ⟨Nat.lt_succ_of_le (Nat.mul_le_mul_left δ hjm), dvd_mul_right δ j⟩
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_range]
      have : i / δ ≤ m := Nat.div_le_of_le_mul (by omega)
      omega
    · intro j _; exact Nat.mul_div_cancel_left j hδ
    · intro i hi; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2
    · intro j _
      rw [Nat.mul_div_cancel_left j hδ, ← Nat.mul_sub_left_distrib,
        Nat.mul_div_cancel_left (m - j) hδ]
  · simp only [hn, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    by_cases hdi : δ ∣ i
    · have hnd : ¬ δ ∣ n - i := fun hsub ↦
        hn (by rw [← Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
               exact dvd_add hdi hsub)
      simp [hnd]
    · simp [hdi]

private lemma expandSeries_one {R : Type*} [CommRing R] {δ : ℕ} (hδ : 0 < δ) :
    expandSeries δ (1 : R⟦X⟧) = 1 := by
  ext n
  rw [coeff_expandSeries, PowerSeries.coeff_one]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · simp only [hn0, ↓reduceIte, PowerSeries.coeff_one]
    split_ifs with hd hdiv
    · exfalso; obtain ⟨m, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left m hδ] at hdiv; simp [hdiv] at hn0
    · rfl
    · rfl

private lemma expandSeries_pow {R : Type*} [CommRing R] {δ : ℕ} (hδ : 0 < δ)
    (W : R⟦X⟧) (m : ℕ) :
    expandSeries δ (W ^ m) = expandSeries δ W ^ m := by
  induction m with
  | zero => simp [expandSeries_one hδ]
  | succ r ih => rw [pow_succ, expandSeries_mul hδ, ih, pow_succ]

private lemma expandSeries_inj {R : Type*} [CommRing R] {δ : ℕ} (hδ : 0 < δ)
    {W₁ W₂ : R⟦X⟧} (h : expandSeries δ W₁ = expandSeries δ W₂) : W₁ = W₂ := by
  ext m
  have hm := congrArg (PowerSeries.coeff (δ * m)) h
  simp only [coeff_expandSeries, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m hδ] at hm
  exact hm

private lemma expandSeries_seqZeta {A : Type*} [CommRing A] [Algebra ℚ A]
    {δ : ℕ} (hδ : 0 < δ) (c : ℕ → A) :
    expandSeries δ (PowerSeries.seqZeta c) =
      PowerSeries.seqZeta (fun n ↦ if δ ∣ n then (δ : A) * c (n / δ) else 0) := by
  set g := PowerSeries.seqZeta c
  have hcg : PowerSeries.constantCoeff g = 1 := PowerSeries.constantCoeff_seqZeta c
  have hce : PowerSeries.constantCoeff (expandSeries δ g) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expandSeries]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hcg]
  set c' : ℕ → A := fun n ↦ if δ ∣ n then (δ : A) * c (n / δ) else 0
  rw [← PowerSeries.logOf_inj hce (PowerSeries.constantCoeff_seqZeta c'),
    PowerSeries.logOf_seqZeta, PowerSeries.logOf_eq_mk_iff hce]
  ext k
  rw [PowerSeries.coeff_derivative, coeff_expandSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      PowerSeries.coeff a (PowerSeries.mk fun n ↦ c' (n + 1)) *
        PowerSeries.coeff b (expandSeries δ g))]
  simp_rw [PowerSeries.coeff_mk, coeff_expandSeries]
  by_cases hk : δ ∣ k + 1
  · simp only [hk, ↓reduceIte]
    obtain ⟨m1, hm1⟩ := hk
    have hm1_ne : m1 ≠ 0 := by rintro rfl; simp at hm1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm1_ne
    rw [Nat.succ_eq_add_one] at hm1
    rw [hm1, Nat.mul_div_cancel_left _ hδ]
    have hode := congrArg (PowerSeries.coeff m) (PowerSeries.mk_succ_mul_seqZeta c)
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        PowerSeries.coeff a (PowerSeries.mk fun n ↦ c (n + 1)) * PowerSeries.coeff b g)] at hode
    simp_rw [PowerSeries.coeff_mk] at hode
    have hrhs : PowerSeries.coeff (m + 1) g * ((k : A) + 1) =
        (δ : A) * (PowerSeries.coeff (m + 1) g * ((m : A) + 1)) := by
      have hcast : ((k : A) + 1) = (δ : A) * ((m : A) + 1) := by
        simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → A) hm1
      rw [hcast]; ring
    rw [hrhs, ← hode, Finset.mul_sum]
    have hfilt : ∑ i ∈ Finset.range (k + 1),
        c' (i + 1) * (if δ ∣ k - i then PowerSeries.coeff ((k - i) / δ) g else 0) =
        ∑ i ∈ (Finset.range (k + 1)).filter (fun i ↦ δ ∣ i + 1),
          (δ : A) * c ((i + 1) / δ) * PowerSeries.coeff ((k - i) / δ) g := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hdi : δ ∣ i + 1
      · have hsub : δ ∣ k - i := by
          have heq : (k + 1) - (i + 1) = k - i := by omega
          rw [← heq]; exact Nat.dvd_sub (hm1 ▸ dvd_mul_right δ (m + 1)) hdi
        simp [c', hdi, hsub]
      · simp [c', hdi]
    rw [hfilt]
    refine Finset.sum_nbij' (fun i ↦ (i + 1) / δ - 1) (fun a ↦ δ * (a + 1) - 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_range]
      obtain ⟨r, hr⟩ := hi.2
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr
      rw [hr, Nat.mul_div_cancel_left r hδ]
      have : δ * r ≤ δ * (m + 1) := by omega
      have : r ≤ m + 1 := Nat.le_of_mul_le_mul_left this hδ
      omega
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range]
      have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have h1 : 1 ≤ δ * (a + 1) := Nat.mul_pos hδ (Nat.succ_pos a)
      have h2 : δ * (a + 1) ≤ δ * (m + 1) := Nat.mul_le_mul_left δ (by omega)
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel h1]; exact dvd_mul_right δ (a + 1)
    · intro i hi
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).2
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr
      rw [hr, Nat.mul_div_cancel_left r hδ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)]
      omega
    · intro a _
      have h1 : 1 ≤ δ * (a + 1) := Nat.mul_pos hδ (Nat.succ_pos a)
      rw [Nat.sub_add_cancel h1, Nat.mul_div_cancel_left (a + 1) hδ]; omega
    · intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).2
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr
      have hr_le : r ≤ m + 1 := Nat.le_of_mul_le_mul_left (by omega : δ * r ≤ δ * (m + 1)) hδ
      have hki : k - i = δ * (m + 1 - r) := by
        have : (k + 1) - (i + 1) = k - i := by omega
        rw [← this, hm1, hr, ← Nat.mul_sub_left_distrib]
      rw [hr, Nat.mul_div_cancel_left r hδ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0), hki,
        Nat.mul_div_cancel_left _ hδ, show m - (r - 1) = m + 1 - r by omega, mul_assoc]
  · simp only [hk, ↓reduceIte, zero_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hdi : δ ∣ i + 1
    · have hnd : ¬ δ ∣ k - i := fun hsub ↦
        hk ((by omega : (i + 1) + (k - i) = k + 1) ▸ dvd_add hdi hsub)
      simp [hnd]
    · simp [c', hdi]

/-- **F. K. Schmidt's Theorem**: every algebraic function field `F / k` over a finite exact
constant field `k` has a divisor of degree $1$. -/
theorem exists_divisor_degree_eq_one (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    [Finite k] :
    ∃ D₁ : Divisor k F, Divisor.degree D₁ = 1 := by
  classical
  have hexists_pos : ∃ d : ℕ, 0 < d ∧ ∃ D : Divisor k F, Divisor.degree D = (d : ℤ) := by
    obtain ⟨x, hx⟩ := hF.exists_transcendental
    have hP : ∃ P : Place k F, P.ord x ≠ 0 := by
      have hdeg := Divisor.degree_poles hF (Units.mk0 x hx.ne_zero) hx
      have _ := hF.finiteDimensional_adjoin hx
      have hfin_pos : 0 < Module.finrank k⟮x⟯ F := Module.finrank_pos
      by_contra hall
      push Not at hall
      have hp0 : Divisor.poles hF (Units.mk0 x hx.ne_zero) = 0 := by
        ext P; rw [Divisor.coeff_poles, Units.val_mk0, hall P]; simp
      rw [hp0, Divisor.degree_zero] at hdeg
      have : (Module.finrank k⟮x⟯ F : ℤ) = 0 := hdeg.symm
      exact hfin_pos.ne' (by exact_mod_cast this)
    obtain ⟨P, -⟩ := hP
    exact ⟨P.degree, P.one_le_degree_of_isFunctionField hF,
      AlgebraicGeometry.WeilDivisor.ofPoint P, Divisor.degree_ofPoint P⟩
  set δ : ℕ := Nat.find hexists_pos
  have hδ_spec : 0 < δ ∧ ∃ D : Divisor k F, Divisor.degree D = (δ : ℤ) :=
    Nat.find_spec hexists_pos
  have hδ_pos : 0 < δ := hδ_spec.1
  obtain ⟨Dδ, hDδ⟩ := hδ_spec.2
  have hδ_dvd_deg : ∀ D : Divisor k F, (δ : ℤ) ∣ Divisor.degree D := fun D ↦ by
    set r : ℤ := Divisor.degree D % (δ : ℤ)
    set q : ℤ := Divisor.degree D / (δ : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hr_lt : r < (δ : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hD'_deg : Divisor.degree (D - q • Dδ) = r := by
      rw [map_sub, Divisor.degree_zsmul, hDδ]
      have := Int.emod_add_mul_ediv (Divisor.degree D) (δ : ℤ)
      linarith
    have hr_zero : r = 0 := by
      by_contra hrne
      exact Nat.find_min hexists_pos (m := r.toNat) (by omega)
        ⟨by omega, D - q • Dδ, by rw [hD'_deg, Int.toNat_of_nonneg hr0]⟩
    exact Int.dvd_of_emod_eq_zero hr_zero
  have hδ_dvd_place : ∀ P : Place k F, δ ∣ P.degree := fun P ↦ by
    have h := hδ_dvd_deg (AlgebraicGeometry.WeilDivisor.ofPoint P)
    rw [Divisor.degree_ofPoint] at h
    exact_mod_cast h
  by_cases hδ1 : δ = 1
  · exact ⟨Dδ, by rw [hDδ, hδ1]; norm_num⟩
  have hδ2 : 2 ≤ δ := by omega
  obtain ⟨F', k', hfd, hnorm, hsplit, hcomp, hcard_k', hrank_k', hex', hF', _⟩ :=
    exists_constantExtension_of_pos hF hex hδ_pos
  have _ : FiniteDimensional k k' := hfd
  have _ : Normal k k' := hnorm
  have _ : Algebra.IsSeparable k k' := inferInstance
  have _ : Finite k' := Module.finite_of_finite k
  let _ := isAlgebraic_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  let _ := finiteDimensional_of_constantCompositum_eq_top (k := k) (k' := k') hcomp
  have hD₁' : ∃ D₁' : Divisor k' F', Divisor.degree D₁' = 1 := by
    have hlift : ∀ P : Place k F, ∃ P' : Place k' F', P'.restrict k F = P ∧
        δ * P'.degree = P.degree := fun P ↦ by
      obtain ⟨P', hP'⟩ := Place.restrict_surjective (k := k) (F := F) hF' P
      exact ⟨P', hP', (mul_degree_eq_of_dvd_degree_restrict hF hex hδ_pos hsplit hcomp
        (hδ_dvd_place P)).1 P' hP'⟩
    choose liftP _ hliftP_deg using hlift
    let D₁' : Divisor k' F' :=
      ∑ P ∈ Dδ.support, Dδ P • AlgebraicGeometry.WeilDivisor.ofPoint (liftP P)
    refine ⟨D₁', ?_⟩
    have hmul : (δ : ℤ) * Divisor.degree D₁' = Divisor.degree Dδ := by
      rw [map_sum, Finset.mul_sum, Divisor.degree_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [Divisor.degree_zsmul, Divisor.degree_ofPoint]
      have hcast : (δ : ℤ) * ((liftP P).degree : ℤ) = (P.degree : ℤ) := by
        exact_mod_cast hliftP_deg P
      calc (δ : ℤ) * (Dδ P * ((liftP P).degree : ℤ))
          = Dδ P * ((δ : ℤ) * ((liftP P).degree : ℤ)) := by ring
        _ = Dδ P * (P.degree : ℤ) := by rw [hcast]
    rw [hDδ] at hmul
    have : (δ : ℤ) ≠ 0 := by omega
    nlinarith
  have hN_zero : ∀ n : ℕ, ¬ δ ∣ n → placeDegreeDivSum k F n = 0 := fun n hnd ↦ by
    rw [placeDegreeDivSum]
    refine finsum_eq_zero_of_forall_eq_zero fun P ↦ ?_
    have hPnd : ¬ P.degree ∣ n := fun h ↦ hnd ((hδ_dvd_place P).trans h)
    simp [hPnd]
  have hN_eq : ∀ m : ℕ, 0 < m →
      placeDegreeDivSum k' F' m = placeDegreeDivSum k F (δ * m) := by
    intro m hm
    have hfin' := finite_support_placeDegreeDivSum hF' hm
    have hfin := finite_support_placeDegreeDivSum hF (Nat.mul_pos hδ_pos hm)
    set S' : Finset (Place k' F') := hfin'.toFinset
    set S : Finset (Place k F) := hfin.toFinset
    rw [placeDegreeDivSum, placeDegreeDivSum,
      finsum_eq_sum_of_support_subset _ (s := S') (fun x hx ↦ hfin'.mem_toFinset.mpr hx),
      finsum_eq_sum_of_support_subset _ (s := S) (fun x hx ↦ hfin.mem_toFinset.mpr hx)]
    have hmaps : ∀ P' ∈ S', P'.restrict k F ∈ S := fun P' hP' ↦ by
      have hmem := hfin'.mem_toFinset.mp hP'
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hmem
      rw [Set.Finite.mem_toFinset, Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp]
      have hmul := (mul_degree_eq_of_dvd_degree_restrict hF hex hδ_pos hsplit hcomp
        (hδ_dvd_place (P'.restrict k F))).1 P' rfl
      have hpos : 0 < (P'.restrict k F).degree :=
        (P'.restrict k F).one_le_degree_of_isFunctionField hF
      exact ⟨hmul ▸ Nat.mul_dvd_mul_left δ hmem.1, hpos.ne'⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hPdvd : P.degree ∣ δ * m := by
      have hmem := hfin.mem_toFinset.mp hP
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hmem
      exact hmem.1
    simp only [hPdvd, ↓reduceIte]
    have hfib_props := mul_degree_eq_of_dvd_degree_restrict hF hex hδ_pos hsplit hcomp
      (hδ_dvd_place P)
    have hfib_fin := Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P
    have hfib_eq : {P' ∈ S' | P'.restrict k F = P} = hfib_fin.toFinset := by
      ext P'
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp, S']
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      have hmul := hfib_props.1 P' h
      have hP'dvd : P'.degree ∣ m := (Nat.mul_dvd_mul_iff_left hδ_pos).mp (hmul.symm ▸ hPdvd)
      have hpos' : 0 < P'.degree := P'.one_le_degree_of_isFunctionField hF'
      exact ⟨hP'dvd, hpos'.ne'⟩
    rw [hfib_eq]
    have hsum_deg : ∑ P' ∈ hfib_fin.toFinset, (if P'.degree ∣ m then P'.degree else 0) =
        ∑ P' ∈ hfib_fin.toFinset, P'.degree :=
      Finset.sum_congr rfl fun P' hP' ↦ by
        have hmul := hfib_props.1 P' (hfib_fin.mem_toFinset.mp hP')
        have hP'dvd : P'.degree ∣ m := (Nat.mul_dvd_mul_iff_left hδ_pos).mp (hmul.symm ▸ hPdvd)
        simp [hP'dvd]
    rw [hsum_deg, ← finsum_mem_eq_finite_toFinset_sum _ hfib_fin]
    exact Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top hF hex hcomp P
  let W : PowerSeries ℤ :=
    PowerSeries.mk fun m ↦ (Divisor.effectiveDivisorCount k F (δ * m) : ℤ)
  have hZ_eq_expand : TauCeti.zetaSeries k F = expandSeries δ W := by
    ext n
    rw [TauCeti.coeff_zetaSeries, coeff_expandSeries]
    by_cases hdn : δ ∣ n
    · simp only [hdn, ↓reduceIte, PowerSeries.coeff_mk, W, Nat.mul_div_cancel' hdn]
    · simp only [hdn, ↓reduceIte]
      have hempty : Divisor.effectiveDivisorsOfDegree k F n = ∅ := by
        ext D
        simp only [Divisor.mem_effectiveDivisorsOfDegree_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro _ hdeg
        have hd := hδ_dvd_deg D; rw [hdeg] at hd; exact hdn (by exact_mod_cast hd)
      rw [Divisor.effectiveDivisorCount_def, hempty]; simp
  have hW_pow : W ^ δ = TauCeti.zetaSeries k' F' := by
    have hrat : PowerSeries.map (Int.castRingHom ℚ) (W ^ δ) =
        PowerSeries.map (Int.castRingHom ℚ) (TauCeti.zetaSeries k' F') := by
      apply expandSeries_inj hδ_pos
      rw [map_pow, expandSeries_pow hδ_pos]
      have hmap_expand (S : PowerSeries ℤ) :
          expandSeries δ (PowerSeries.map (Int.castRingHom ℚ) S) =
            PowerSeries.map (Int.castRingHom ℚ) (expandSeries δ S) := by
        ext n
        rw [coeff_expandSeries, PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_expandSeries]
        split_ifs <;> simp
      rw [hmap_expand W, ← hZ_eq_expand, map_zetaSeries_eq_seqZeta hF,
        map_zetaSeries_eq_seqZeta hF', expandSeries_seqZeta hδ_pos]
      have hpow_seq : PowerSeries.seqZeta (fun n ↦ (placeDegreeDivSum k F n : ℚ)) ^ δ =
          PowerSeries.seqZeta (fun n ↦ (δ : ℚ) * (placeDegreeDivSum k F n : ℚ)) := by
        rw [← PowerSeries.logOf_inj (by simp) (PowerSeries.constantCoeff_seqZeta _),
          logOf_pow (PowerSeries.constantCoeff_seqZeta _) δ,
          PowerSeries.logOf_seqZeta, PowerSeries.logOf_seqZeta]
        ext n; simp only [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul]; ring
      rw [hpow_seq]
      refine PowerSeries.seqZeta_congr fun n hn0 ↦ ?_
      by_cases hdn : δ ∣ n
      · simp only [hdn, ↓reduceIte]
        have hdiv_pos : 0 < n / δ := by
          obtain ⟨m, rfl⟩ := hdn
          rw [Nat.mul_div_cancel_left m hδ_pos]
          by_contra h0; simp [show m = 0 by omega] at hn0
        rw [hN_eq (n / δ) hdiv_pos, Nat.mul_div_cancel' hdn]
      · simp only [hdn, ↓reduceIte, hN_zero n hdn, Nat.cast_zero, mul_zero]
    ext m
    have hm := congrArg (PowerSeries.coeff m) hrat
    simp only [PowerSeries.coeff_map, eq_intCast] at hm
    exact_mod_cast hm
  set q : ℕ := Nat.card k
  have hq : 1 < q := Finite.one_lt_card
  have hq1_ne : (q : ℤ) - 1 ≠ 0 := by omega
  have hhigh_W : ∀ m : ℕ, 2 * (genus k F : ℤ) - 1 ≤ ((δ * m : ℕ) : ℤ) →
      ((q : ℤ) - 1) * (Divisor.effectiveDivisorCount k F (δ * m) : ℤ) =
        (Divisor.classNumber hF : ℤ) * ((q : ℤ) ^ (δ * m + 1 - genus k F) - 1) := by
    intro m hm
    have hcard_cls : Nat.card {c : (Place.orderSystem hF).ClassGroup //
        Divisor.degreeClass hF c = ((δ * m : ℕ) : ℤ)} = Divisor.classNumber hF := by
      rw [Divisor.classNumber_def]
      symm
      refine Nat.card_congr
        { toFun := fun c₀ ↦
            ⟨c₀.val + (m : ℤ) • (Place.orderSystem hF).divisorClass Dδ, by
              rw [map_add, AddMonoidHom.mem_ker.mp c₀.property, zero_add, map_zsmul,
                Divisor.degreeClass_divisorClass, hDδ, smul_eq_mul, Nat.cast_mul, mul_comm]⟩
          invFun := fun c ↦
            ⟨c.val - (m : ℤ) • (Place.orderSystem hF).divisorClass Dδ, by
              rw [AddMonoidHom.mem_ker, map_sub, c.property, map_zsmul,
                Divisor.degreeClass_divisorClass, hDδ, smul_eq_mul, Nat.cast_mul, mul_comm,
                sub_self]⟩
          left_inv := fun c₀ ↦ Subtype.ext (add_sub_cancel_right _ _)
          right_inv := fun c ↦ Subtype.ext (sub_add_cancel _ _) }
    have hnat : (q - 1) * Divisor.effectiveDivisorCount k F (δ * m) =
        Divisor.classNumber hF * (q ^ (δ * m + 1 - genus k F) - 1) := by
      have _ := Divisor.finite_degreeClass_eq hF ((δ * m : ℕ) : ℤ)
      let _ := Fintype.ofFinite {c : (Place.orderSystem hF).ClassGroup //
        Divisor.degreeClass hF c = ((δ * m : ℕ) : ℤ)}
      rw [Divisor.card_sub_one_mul_effectiveDivisorCount_eq_finsum hF hex (δ * m),
        finsum_eq_sum_of_fintype]
      have hdim (c : {c : (Place.orderSystem hF).ClassGroup //
          Divisor.degreeClass hF c = ((δ * m : ℕ) : ℤ)}) :
          Divisor.classDim hF c.val = δ * m + 1 - genus k F := by
        obtain ⟨D, hD⟩ := (Place.orderSystem hF).divisorClass_surjective c.val
        have hdegD : Divisor.degree D = ((δ * m : ℕ) : ℤ) := by
          rw [← Divisor.degreeClass_divisorClass hF D, hD, c.property]
        have hRR := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
          hF hex (hdegD.symm ▸ hm)
        rw [← hD, Divisor.classDim_divisorClass]; omega
      simp_rw [hdim, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, hcard_cls,
        smul_eq_mul]
      rfl
    have hint := congrArg (Nat.cast : ℕ → ℤ) hnat
    rwa [Nat.cast_mul, Nat.cast_mul, Int.natCast_sub hq.le,
      Int.natCast_sub (Nat.one_le_pow _ _ hq.le), Nat.cast_pow, Nat.cast_one] at hint
  set S_W : PowerSeries ℤ := (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X) * W
  set P_ser : PowerSeries ℤ := (1 - PowerSeries.X) * S_W
  have hSW_succ (m : ℕ) : PowerSeries.coeff (m + 1) S_W =
      (Divisor.effectiveDivisorCount k F (δ * (m + 1)) : ℤ) -
        (q : ℤ) ^ δ * (Divisor.effectiveDivisorCount k F (δ * m) : ℤ) := by
    simp only [S_W, sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, W, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  have hSW_const : ∀ m : ℕ, 2 * genus k F ≤ m →
      ((q : ℤ) - 1) * PowerSeries.coeff (m + 1) S_W =
        (Divisor.classNumber hF : ℤ) * ((q : ℤ) ^ δ - 1) := by
    intro m hm
    have hm_le : m ≤ δ * m := Nat.le_mul_of_pos_left m hδ_pos
    have h1 := hhigh_W m (by omega)
    have h2 := hhigh_W (m + 1) (by
      have : δ * m ≤ δ * (m + 1) := Nat.mul_le_mul_left δ (Nat.le_succ m); omega)
    have hexp : δ * (m + 1) + 1 - genus k F = δ + (δ * m + 1 - genus k F) := by
      have hge : genus k F ≤ δ * m + 1 := by omega
      have hmul_eq : δ * (m + 1) = δ * m + δ := Nat.mul_succ δ m
      omega
    rw [hexp, pow_add] at h2
    rw [hSW_succ m]
    linear_combination h2 - (q : ℤ) ^ δ * h1
  have hP_zero : ∀ m : ℕ, 2 * genus k F + 2 ≤ m → PowerSeries.coeff m P_ser = 0 := by
    intro m hm; obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    have hPcoeff : PowerSeries.coeff (r + 2) P_ser =
        PowerSeries.coeff (r + 2) S_W - PowerSeries.coeff (r + 1) S_W := by
      simp only [P_ser, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
    rw [hPcoeff]; refine mul_left_cancel₀ hq1_ne ?_
    rw [mul_zero, mul_sub, hSW_const (r + 1) (by omega), hSW_const r (by omega), sub_self]
  let M : ℕ := 2 * genus k F + 1
  let P_poly : ℤ[X] :=
    ∑ i ∈ Finset.range (M + 1), Polynomial.monomial i (PowerSeries.coeff i P_ser)
  have hP_coe : (P_poly : PowerSeries ℤ) = P_ser := by
    ext m; rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq,
      Finset.mem_range, Nat.lt_succ_iff]
    split_ifs with hm <;> [rfl; exact (hP_zero m (by omega)).symm]
  have hP_eval_one : P_poly.eval 1 = PowerSeries.coeff M S_W := by
    have htel : ∀ N : ℕ, ∑ i ∈ Finset.range (N + 1), PowerSeries.coeff i P_ser =
        PowerSeries.coeff N S_W := fun N ↦ by
      induction N with
      | zero =>
        rw [Finset.range_one, Finset.sum_singleton]
        simp only [P_ser, sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [P_ser, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]; ring
    rw [Polynomial.eval_finsetSum]; simp only [Polynomial.eval_monomial, one_pow, mul_one]
    exact htel M
  have hP_eval_ne_zero : P_poly.eval 1 ≠ 0 := by
    intro h0
    have hmul := hSW_const (2 * genus k F) le_rfl
    rw [show 2 * genus k F + 1 = M from rfl, ← hP_eval_one, h0, mul_zero] at hmul
    have hcls_pos : 0 < Divisor.classNumber hF := by
      rw [Divisor.classNumber_def]; have _ := Divisor.finite_ker_degreeClass hF; exact Nat.card_pos
    have hqδ_gt : (1 : ℤ) < (q : ℤ) ^ δ := by exact_mod_cast one_lt_pow₀ hq hδ_pos.ne'
    have hpos : 0 < (Divisor.classNumber hF : ℤ) * ((q : ℤ) ^ δ - 1) := by nlinarith
    linarith
  let ι : ℤ[X] →+* PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom
  let Q_poly : ℤ[X] := (1 - X) * (1 - C ((q : ℤ) ^ δ) * X)
  have hQ_coe : ι Q_poly =
      (1 - PowerSeries.X) * (1 - PowerSeries.C ((q : ℤ) ^ δ) * PowerSeries.X) := by
    simp only [ι, Q_poly, map_mul, map_sub, map_one, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X, Polynomial.coe_C]
  have hP_ser_eq : P_ser = ι Q_poly * W := by
    rw [hQ_coe]; dsimp only [P_ser, S_W]; ring
  have hcleared' : TauCeti.clearedZetaSeries k' F' = ι Q_poly * TauCeti.zetaSeries k' F' := by
    rw [TauCeti.clearedZetaSeries_def, hQ_coe, hcard_k']
    push_cast; rfl
  have hpoly_eq_ps : ι (P_poly ^ δ) = ι (Q_poly ^ (δ - 1) * TauCeti.zetaPolynomial k' F') := by
    have hpow_Q : ι Q_poly ^ (δ - 1) * ι Q_poly = ι Q_poly ^ δ := by
      rw [← pow_succ, Nat.sub_add_cancel hδ_pos]
    calc ι (P_poly ^ δ) = ι P_poly ^ δ := map_pow ι P_poly δ
      _ = (ι Q_poly * W) ^ δ := by
          rw [show ι P_poly = (P_poly : PowerSeries ℤ) from rfl, hP_coe, hP_ser_eq]
      _ = ι Q_poly ^ δ * TauCeti.zetaSeries k' F' := by rw [mul_pow, hW_pow]
      _ = ι Q_poly ^ (δ - 1) * (ι Q_poly * TauCeti.zetaSeries k' F') := by rw [← hpow_Q, mul_assoc]
      _ = ι Q_poly ^ (δ - 1) * ι (TauCeti.zetaPolynomial k' F') := by
          rw [← hcleared', ← TauCeti.coe_zetaPolynomial hF' hD₁']; rfl
      _ = ι (Q_poly ^ (δ - 1) * TauCeti.zetaPolynomial k' F') := by
          rw [← map_pow, ← map_mul]
  have hpoly_eq : P_poly ^ δ = Q_poly ^ (δ - 1) * TauCeti.zetaPolynomial k' F' :=
    Polynomial.coe_injective ℤ hpoly_eq_ps
  have heval := congrArg (Polynomial.eval 1) hpoly_eq
  rw [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_pow] at heval
  have hQ1 : Q_poly.eval 1 = 0 := by simp [Q_poly]
  rw [hQ1, zero_pow (by omega : δ - 1 ≠ 0), zero_mul] at heval
  exact (hP_eval_ne_zero (eq_zero_of_pow_eq_zero heval)).elim

end FKSchmidt

/-! ### 5. Reciprocal roots of $L_{F/k}$ and Weil trace formula -/

section WeilTraceFormula

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private lemma seqZeta_powerSum_mul_prod_one_sub (R : Multiset ℂ) :
    PowerSeries.seqZeta (fun m ↦ (R.map (· ^ m)).sum) *
      (((R.map fun α ↦ 1 - C α * X).prod : ℂ[X]) : PowerSeries ℂ) = 1 := by
  induction R using Multiset.induction with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.prod_zero, Polynomial.coe_one,
      mul_one]
    rw [← PowerSeries.logOf_inj (PowerSeries.constantCoeff_seqZeta _) (by simp),
      PowerSeries.logOf_seqZeta, PowerSeries.logOf_one]
    ext n; simp
  | cons α S ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Polynomial.coe_mul,
      Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]
    rw [PowerSeries.seqZeta_add_apply]
    calc PowerSeries.seqZeta (fun m ↦ α ^ m) *
            PowerSeries.seqZeta (fun m ↦ (S.map (· ^ m)).sum) *
            ((1 - PowerSeries.C α * PowerSeries.X) *
              (((S.map fun β ↦ 1 - C β * X).prod : ℂ[X]) : PowerSeries ℂ))
        = (PowerSeries.seqZeta (fun m ↦ α ^ m) * (1 - PowerSeries.C α * PowerSeries.X)) *
            (PowerSeries.seqZeta (fun m ↦ (S.map (· ^ m)).sum) *
              (((S.map fun β ↦ 1 - C β * X).prod : ℂ[X]) : PowerSeries ℂ)) := by ring
      _ = 1 * 1 := by rw [PowerSeries.seqZeta_geom_mul_one_sub α, ih]
      _ = 1 := one_mul 1

/-- Every polynomial `P : ℂ[X]` with `P.coeff 0 = 1` factors as `∏ α ∈ R, (1 - C α * X)`
where `R : Multiset ℂ` has `R.card = P.natDegree` and every `α ∈ R` is nonzero. -/
theorem exists_multiset_one_sub_mul_X_eq {P : ℂ[X]} (hP0 : P.coeff 0 = 1) :
    ∃ R : Multiset ℂ, R.card = P.natDegree ∧ (∀ α ∈ R, α ≠ 0) ∧
      P = (R.map fun α ↦ 1 - C α * X).prod := by
  classical
  have hPne : P ≠ 0 := by intro h0; rw [h0, coeff_zero] at hP0; exact zero_ne_one hP0
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm
  have hprod : P = C P.leadingCoeff * (P.roots.map fun r ↦ X - C r).prod :=
    hsplit.eq_prod_roots
  have hroots_ne : ∀ r ∈ P.roots, r ≠ 0 := fun r hr h0 ↦ by
    subst h0
    have hev := (Polynomial.mem_roots hPne).mp hr
    rw [Polynomial.IsRoot.def, ← coeff_zero_eq_eval_zero, hP0] at hev
    exact one_ne_zero hev
  let R : Multiset ℂ := P.roots.map Inv.inv
  refine ⟨R, by simp [R, hcard], fun α hα ↦ ?_, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hα
    exact inv_ne_zero (hroots_ne r hr)
  · have hfactor : (P.roots.map fun r ↦ X - C r).prod =
        C ((P.roots.map fun r ↦ -r).prod) * (R.map fun α ↦ 1 - C α * X).prod := by
      have hsub : ∀ r ∈ P.roots, X - C r = C (-r) * (1 - C r⁻¹ * X) := fun r hr ↦ by
        have hr0 := hroots_ne r hr
        have h1 : C (-r) * C r⁻¹ = (-1 : ℂ[X]) := by
          rw [← map_mul, neg_mul, mul_inv_cancel₀ hr0, map_neg, map_one]
        calc X - C r = C (-r) - (-1) * X := by rw [map_neg]; ring
          _ = C (-r) * 1 - (C (-r) * C r⁻¹) * X := by rw [mul_one, h1]
          _ = C (-r) * (1 - C r⁻¹ * X) := by ring
      have hmap : P.roots.map (fun r ↦ X - C r) =
          P.roots.map (fun r ↦ C (-r) * (1 - C r⁻¹ * X)) :=
        Multiset.map_congr rfl hsub
      have hCprod : (P.roots.map fun r ↦ C (-r)).prod = C (P.roots.map fun r ↦ -r).prod := by
        rw [map_multiset_prod, Multiset.map_map]; rfl
      rw [hmap, Multiset.prod_map_mul, hCprod, Multiset.map_map]
      rfl
    rw [hprod, hfactor, ← mul_assoc, ← map_mul]
    set c : ℂ := P.leadingCoeff * (P.roots.map fun r ↦ -r).prod
    have hP_eq : P = C c * (R.map fun α ↦ 1 - C α * X).prod := by
      rw [hprod, hfactor, ← mul_assoc, ← map_mul]
    have hc1 : c = 1 := by
      have h0 := congrArg (Polynomial.eval 0) hP_eq
      rw [← coeff_zero_eq_eval_zero, hP0, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_multiset_prod] at h0
      have h1 : ((R.map fun α ↦ 1 - C α * X).map (Polynomial.eval 0)).prod = 1 := by
        rw [Multiset.map_map]
        have hrep : R.map ((Polynomial.eval 0) ∘ fun α ↦ 1 - C α * X) =
            Multiset.replicate R.card (1 : ℂ) := by
          rw [← Multiset.map_const']
          exact Multiset.map_congr rfl fun α _ ↦ by simp
        rw [hrep, Multiset.prod_replicate, one_pow]
      rw [h1, mul_one] at h0
      exact h0.symm
    rw [hc1, map_one, one_mul]

/-- **Weil trace formula for function fields**: for any algebraic function field `F / k` over a
finite exact constant field `k` ($q = |k|$), the complex $L$-polynomial factors as
$L_{F/k}(T) = \prod_{\alpha \in \mathcal{R}} (1 - \alpha T)$ with $|\mathcal{R}| = 2g$, every
$\alpha \in \mathcal{R}$ nonzero, and for every $n \ge 1$,
$$N_n(F/k) = q^n + 1 - \sum_{\alpha \in \mathcal{R}} \alpha^n.$$ -/
theorem exists_reciprocalRoots_and_trace_formula
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) [Finite k] :
    ∃ R : Multiset ℂ, R.card = 2 * genus k F ∧ (∀ α ∈ R, α ≠ 0) ∧
      (TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ) =
        (R.map fun α ↦ 1 - C α * X).prod ∧
      ∀ n : ℕ, 0 < n →
        (placeDegreeDivSum k F n : ℂ) = (Nat.card k : ℂ) ^ n + 1 - (R.map (· ^ n)).sum := by
  have hD₁ := exists_divisor_degree_eq_one hF hex
  set Lℂ : ℂ[X] := (TauCeti.zetaPolynomial k F).map (Int.castRingHom ℂ)
  have hL0 : Lℂ.coeff 0 = 1 := by
    rw [Polynomial.coeff_map, TauCeti.coeff_zero_zetaPolynomial hF]; simp
  obtain ⟨R, hRcard, hRne, hRprod⟩ := exists_multiset_one_sub_mul_X_eq hL0
  have hLdeg : Lℂ.natDegree = 2 * genus k F := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      TauCeti.natDegree_zetaPolynomial hF hD₁]
  refine ⟨R, hRcard.trans hLdeg, hRne, hRprod, fun n hn ↦ ?_⟩
  set q : ℂ := (Nat.card k : ℂ)
  set cN : ℕ → ℂ := fun m ↦ (placeDegreeDivSum k F m : ℂ)
  set cRHS : ℕ → ℂ := fun m ↦ q ^ m + 1 - (R.map (· ^ m)).sum
  have hZ_C : PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries k F) =
      PowerSeries.seqZeta cN := by
    have hmap_comp : PowerSeries.map (Int.castRingHom ℂ) (TauCeti.zetaSeries k F) =
        PowerSeries.map (Rat.castHom ℂ)
          (PowerSeries.map (Int.castRingHom ℚ) (TauCeti.zetaSeries k F)) := by
      ext m; simp
    rw [hmap_comp, map_zetaSeries_eq_seqZeta hF]
    have h1 : PowerSeries.constantCoeff
        (PowerSeries.map (Rat.castHom ℂ)
          (PowerSeries.seqZeta fun m ↦ (placeDegreeDivSum k F m : ℚ))) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_seqZeta, map_one]
    rw [← PowerSeries.logOf_inj h1 (PowerSeries.constantCoeff_seqZeta cN),
      PowerSeries.logOf_seqZeta, PowerSeries.logOf_eq_mk_iff h1]
    have hode := congrArg (PowerSeries.map (Rat.castHom ℂ))
      (PowerSeries.mk_succ_mul_seqZeta (fun m ↦ (placeDegreeDivSum k F m : ℚ)))
    have hmap_deriv (S : PowerSeries ℚ) :
        PowerSeries.map (Rat.castHom ℂ) (PowerSeries.derivative S) =
          PowerSeries.derivative (PowerSeries.map (Rat.castHom ℂ) S) := by
      ext m; simp [PowerSeries.coeff_derivative]
    rw [map_mul, hmap_deriv] at hode
    convert hode using 2
    ext m; simp [cN]
  have hR_ps : PowerSeries.seqZeta (fun m ↦ (R.map (· ^ m)).sum) * (Lℂ : PowerSeries ℂ) = 1 := by
    rw [hRprod]; exact seqZeta_powerSum_mul_prod_one_sub R
  have hcleared_C : (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) *
      PowerSeries.seqZeta cN = (Lℂ : PowerSeries ℂ) := by
    rw [← hZ_C]
    have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) (TauCeti.coe_zetaPolynomial hF hD₁)
    rw [TauCeti.clearedZetaSeries_def] at h
    rw [map_mul, map_mul, map_sub, map_sub, map_one, map_mul, PowerSeries.map_X,
      PowerSeries.map_C] at h
    have hCeq : Int.castRingHom ℂ (Nat.card k : ℤ) = q := by simp [q]
    rw [hCeq] at h
    have hcoe_map : PowerSeries.map (Int.castRingHom ℂ)
        ((TauCeti.zetaPolynomial k F : ℤ[X]) : PowerSeries ℤ) = (Lℂ : PowerSeries ℂ) := by
      ext m; simp [Lℂ]
    rw [hcoe_map] at h
    exact h.symm
  have hRHS_cleared : (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) *
      PowerSeries.seqZeta cRHS = (Lℂ : PowerSeries ℂ) := by
    have hsplit_seq :
        PowerSeries.seqZeta cRHS * PowerSeries.seqZeta (fun m ↦ (R.map (· ^ m)).sum) =
          PowerSeries.seqZeta (fun m ↦ q ^ m) * PowerSeries.seqZeta (fun m ↦ (1 : ℂ) ^ m) := by
      rw [← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply]
      refine PowerSeries.seqZeta_congr fun m _ ↦ ?_
      simp only [cRHS, one_pow]; ring
    have hu : IsUnit (PowerSeries.seqZeta (fun m ↦ (R.map (· ^ m)).sum)) :=
      PowerSeries.isUnit_seqZeta _
    apply hu.mul_right_cancel
    calc (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) *
            PowerSeries.seqZeta cRHS * PowerSeries.seqZeta (fun m ↦ (R.map (· ^ m)).sum)
        = (PowerSeries.seqZeta (fun m ↦ (1 : ℂ) ^ m) *
            (1 - PowerSeries.C (1 : ℂ) * PowerSeries.X)) *
            (PowerSeries.seqZeta (fun m ↦ q ^ m) * (1 - PowerSeries.C q * PowerSeries.X)) := by
          rw [mul_assoc, hsplit_seq, map_one, one_mul]; ring
      _ = 1 := by
          rw [PowerSeries.seqZeta_geom_mul_one_sub (1 : ℂ),
            PowerSeries.seqZeta_geom_mul_one_sub q, one_mul]
      _ = (Lℂ : PowerSeries ℂ) * PowerSeries.seqZeta (fun m ↦ (R.map (· ^ m)).sum) := by
          rw [mul_comm, hR_ps]
  have hu1 : IsUnit ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hseq_eq : PowerSeries.seqZeta cN = PowerSeries.seqZeta cRHS :=
    hu1.mul_left_cancel (hcleared_C.trans hRHS_cleared.symm)
  have hld := congrArg (fun S ↦ PowerSeries.coeff (n - 1) (PowerSeries.logDeriv S)) hseq_eq
  rw [PowerSeries.logDeriv_seqZeta, PowerSeries.logDeriv_seqZeta, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, Nat.sub_add_cancel hn] at hld
  exact hld

end WeilTraceFormula
end TauCeti
