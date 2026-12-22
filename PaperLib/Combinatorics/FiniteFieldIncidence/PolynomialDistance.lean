module

public import PaperLib.Combinatorics.FiniteFieldIncidence.GeneralizedDistance
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Additive.FiniteFieldDistance.Basic
import PaperLib.FieldTheory.Finite.QuadraticInvolution
import PaperLib.NumberTheory.ExponentialSum.ArtinSchreierBound
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Vinh's Generalized Polynomial Distance-Set Theorem over Finite Fields

This module establishes L. A. Vinh's generalized polynomial distance-set lower bound over finite
fields for arbitrary degree `2 ≤ s` coprime to the field characteristic (`(s : F) ≠ 0`), together
with the Bombieri–Weil binomial character-sum estimate on rational function fields that drives the
Fourier–Plancherel `L²` multiplicity bound, the degree-one hyperplane counterexample showing
sharpness of `2 ≤ s`, and a concrete finite-field witness at `s = 3` over `ZMod 5`, all under
standard Lean axioms.

## Main declarations

- **Univariate binomial character-sum bound**:
  - `FiniteFieldIncidence.norm_sum_addChar_binomial_le`: for `2 ≤ s` with `(s : F) ≠ 0`, nonzero
    leading coefficient `c ≠ 0`, linear coefficient `b : F`, and nontrivial additive character
    `ψ ≠ 1`, `‖∑ u : F, ψ (c * u ^ s + b * u)‖ ≤ (s - 1) * √|F|`.
- **Weighted degree-`s` `L²` multiplicity and distance-set bounds**:
  - `FiniteFieldIncidence.sum_genDistMul_sq_le`: Fourier–Plancherel `L²` multiplicity bound
    `∑ t, genDistMul(t)^2 ≤ |X|^2 |Y|^2 / |F| + (s - 1)^(2 d) |F|^d |X| |Y|`.
  - `FiniteFieldIncidence.vinh_card_genDistSet_ge`: Vinh's generalized polynomial distance-set
    bound `(C / (C + (s - 1)^(2 d))) |F| ≤ |genDistSet a s X Y|` whenever
    `C |F|^(d + 1) ≤ |X| |Y|`.
- **Sharpness at `s = 1` and concrete cubic witness**:
  - `FiniteFieldIncidence.exists_deg_one_genDistSet_singleton_counterexample`: zero-sum hyperplane
    `H ⊆ Fin 3 → F` of size `|F|^2` whose unweighted degree-`1` distance set is `{0}`.
  - `FiniteFieldIncidence.witness_zmod5_cubic_genDistSet`: concrete proper subset of
    `Fin 2 → ZMod 5` witnessing Vinh's cubic bound (`s = 3`, `d = 2`).

## References

* Clément Francois, Hossein Nassajian Mojarrad, Duc Hiep Pham, Chun-Yen Shen, *On the
  two-parameter Erdős-Falconer distance problem over finite fields*, arXiv:2101.10959 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace FiniteFieldIncidence

/-! ### 1. Bombieri–Weil binomial character-sum bound on `RatFunc F` -/

section BinomialCharacterSum

private noncomputable def binomialRatFunc {F : Type*} [Field F] (s : ℕ) (c b : F) : RatFunc F :=
  algebraMap F (RatFunc F) c * (RatFunc.X : RatFunc F) ^ s +
    algebraMap F (RatFunc F) b * (RatFunc.X : RatFunc F)

private lemma ord_infty_const_mul_X_pow {F : Type*} [Field F] {a : F} (ha : a ≠ 0) (k : ℕ) :
    (TauCeti.Place.infty F).ord (algebraMap F (RatFunc F) a * (RatFunc.X : RatFunc F) ^ k) =
      -(k : ℤ) := by
  rw [(TauCeti.Place.infty F).ord_mul ((map_ne_zero _).mpr ha) (pow_ne_zero k RatFunc.X_ne_zero),
    TauCeti.Place.ord_algebraMap, zero_add, (TauCeti.Place.infty F).ord_pow,
    TauCeti.Place.ord_infty, RatFunc.intDegree_X]
  ring

private lemma ord_infty_binomialRatFunc {F : Type*} [Field F] {s : ℕ} (hs : 2 ≤ s)
    {c : F} (hc : c ≠ 0) (b : F) :
    (TauCeti.Place.infty F).ord (binomialRatFunc s c b) = -(s : ℤ) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [binomialRatFunc, map_zero, zero_mul, add_zero]
    exact ord_infty_const_mul_X_pow hc s
  · have ht₁ : algebraMap F (RatFunc F) c * (RatFunc.X : RatFunc F) ^ s ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).mpr hc) (pow_ne_zero s RatFunc.X_ne_zero)
    have ht₂ : algebraMap F (RatFunc F) b * (RatFunc.X : RatFunc F) ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).mpr hb) RatFunc.X_ne_zero
    have ho₁ := ord_infty_const_mul_X_pow hc s
    have ho₂ : (TauCeti.Place.infty F).ord
        (algebraMap F (RatFunc F) b * (RatFunc.X : RatFunc F)) = -1 := by
      simpa using ord_infty_const_mul_X_pow hb 1
    rw [binomialRatFunc, (TauCeti.Place.infty F).ord_add_eq_min_of_ord_ne ht₁ ht₂
      (by rw [ho₁, ho₂]; omega), ho₁, ho₂]
    omega

private lemma binomialRatFunc_mem_integers_of_ne_infty {F : Type*} [Field F] (s : ℕ) (c b : F)
    {P : TauCeti.Place F (RatFunc F)} (hP : P ≠ TauCeti.Place.infty F) :
    binomialRatFunc s c b ∈ P.integers := by
  have hX : (RatFunc.X : RatFunc F) ∈ P.integers := by
    by_contra hnot
    exact hP (TauCeti.Place.X_notMem_integers_iff_eq_infty.mp hnot)
  exact add_mem (mul_mem (P.algebraMap_mem_integers c) (pow_mem hX s))
    (mul_mem (P.algebraMap_mem_integers b) hX)

private lemma residue_binomialRatFunc_adicOfIrreducible {F : Type*} [Field F]
    (s : ℕ) (c b u : F)
    (hmem : binomialRatFunc s c b ∈
      (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C u)).integers) :
    IsLocalRing.residue
        (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C u)).integers
        ⟨binomialRatFunc s c b, hmem⟩ =
      algebraMap F
        (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C u)).ResidueField
        (c * u ^ s + b * u) := by
  set P := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C u)
  let xInt : P.integers := ⟨RatFunc.X, TauCeti.Place.X_mem_integers_adicOfIrreducible _⟩
  have hsub : (⟨binomialRatFunc s c b, hmem⟩ : P.integers) =
      algebraMap F P.integers c * xInt ^ s + algebraMap F P.integers b * xInt := by
    apply Subtype.ext
    simp [binomialRatFunc, xInt, TauCeti.Place.coe_algebraMap_constants]
  have hresConst (a : F) : IsLocalRing.residue P.integers (algebraMap F P.integers a) =
      algebraMap F P.ResidueField a := by
    rw [IsScalarTower.algebraMap_apply F P.integers P.ResidueField a,
      IsLocalRing.ResidueField.algebraMap_eq]
  rw [hsub, map_add, map_mul, map_pow, map_mul, hresConst c, hresConst b,
    TauCeti.Place.residue_X_adicOfIrreducible_X_sub_C u]
  simp only [map_add, map_mul, map_pow]; rfl

private lemma placeFieldTraceEval_binomialRatFunc {F : Type*} [Field F] (s : ℕ) (c b u : F) :
    ExponentialSum.placeFieldTraceEval
        (TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C u))
        (binomialRatFunc s c b) = c * u ^ s + b * u := by
  have hmem := binomialRatFunc_mem_integers_of_ne_infty s c b
    (TauCeti.Place.adicOfIrreducible_ne_infty (Polynomial.irreducible_X_sub_C u))
  exact ExponentialSum.placeFieldTraceEval_eq_of_degree_eq_one
    (TauCeti.Place.degree_adicOfIrreducible_X_sub_C u) hmem (c * u ^ s + b * u)
    (residue_binomialRatFunc_adicOfIrreducible s c b u hmem)

/-- **Univariate binomial additive character-sum bound**: over a finite field `F`, for any degree
`2 ≤ s` with `(s : F) ≠ 0`, any nonzero leading coefficient `c ≠ 0`, any linear coefficient
`b : F`, and any nontrivial additive character `ψ : AddChar F ℂ` (`ψ ≠ 1`),
`‖∑ u : F, ψ (c * u ^ s + b * u)‖ ≤ (s - 1) * √|F|`. -/
theorem norm_sum_addChar_binomial_le
    {F : Type*} [Field F] [Fintype F] {s : ℕ} (hs : 2 ≤ s) (hs_char : (s : F) ≠ 0)
    {c : F} (hc : c ≠ 0) (b : F) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ‖∑ u : F, ψ (c * u ^ s + b * u)‖ ≤ ((s - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  set p := ringChar F
  have hchar : CharP F p := ringChar.of_eq rfl
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hndvd : ¬ p ∣ s := (CharP.cast_eq_zero_iff F p s).not.mp hs_char
  let Pinf : TauCeti.Place F (RatFunc F) := TauCeti.Place.infty F
  let S : Finset (TauCeti.Place F (RatFunc F)) := {Pinf}
  let m : TauCeti.Place F (RatFunc F) → ℕ := fun _ ↦ s
  set x : RatFunc F := binomialRatFunc s c b
  have hK : TauCeti.IsFunctionField F (RatFunc F) := TauCeti.IsFunctionField.ratFunc F
  have hbw := ExponentialSum.norm_sum_addChar_placeFieldTraceEval_le p hK
    TauCeti.isIntegrallyClosedIn_ratFunc S m ⟨Pinf, Finset.mem_singleton_self _⟩ (x := x)
    (fun P hP ↦ Finset.mem_singleton.mp hP ▸ ord_infty_binomialRatFunc hs hc b) (fun _ _ ↦ hndvd)
    (fun P hP ↦ binomialRatFunc_mem_integers_of_ne_infty s c b
      (fun h ↦ hP (Finset.mem_singleton.mpr h))) hψ
  let U : Finset (TauCeti.Place F (RatFunc F)) :=
    (TauCeti.finite_setOf_degree_eq_one hK).toFinset.filter (· ∉ S)
  have hU_eq : U = Finset.univ.image
      (fun u : F ↦ TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C u)) := by
    ext P
    simp only [U, S, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hdeg, hne⟩ ↦ ?_, fun ⟨u, hEq⟩ ↦ hEq ▸
      ⟨TauCeti.Place.degree_adicOfIrreducible_X_sub_C u,
        TauCeti.Place.adicOfIrreducible_ne_infty _⟩⟩
    rcases TauCeti.Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdeg with rfl | ⟨u, rfl⟩
    · exact (hne rfl).elim
    · exact ⟨u, rfl⟩
  have hsum_eq : ∑ P ∈ U, (ψ (ExponentialSum.placeFieldTraceEval P x) : ℂ) =
      ∑ u : F, ψ (c * u ^ s + b * u) := by
    rw [hU_eq, Finset.sum_image
      (fun u₁ _ u₂ _ hEq ↦ TauCeti.Place.adicOfIrreducible_X_sub_C_injective hEq)]
    exact Finset.sum_congr rfl fun u _ ↦
      congrArg (fun z ↦ (ψ z : ℂ)) (placeFieldTraceEval_binomialRatFunc s c b u)
  change ‖∑ P ∈ U, (ψ (ExponentialSum.placeFieldTraceEval P x) : ℂ)‖ ≤ _ at hbw
  rw [hsum_eq, TauCeti.genus_ratFunc, Finset.sum_singleton, TauCeti.Place.degree_infty,
    Nat.card_eq_fintype_card] at hbw
  dsimp only [m] at hbw
  have hcoef : ((2 * ((0 : ℕ) : ℤ) - 2 + ((s : ℤ) + 1) * ((1 : ℕ) : ℤ) : ℤ) : ℝ) =
      ((s - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show (2 * ((0 : ℕ) : ℤ) - 2 + ((s : ℤ) + 1) * ((1 : ℕ) : ℤ) : ℤ) =
      ((s - 1 : ℕ) : ℤ) by omega)
  rwa [hcoef] at hbw

end BinomialCharacterSum

/-! ### 2. Fourier–Plancherel `L²` multiplicity bound and Vinh's distance-set theorem -/

section VinhFourierBound

private lemma addChar_ne_one_of_isPrimitive {F : Type*} [Field F] {e : AddChar F ℂ}
    (he : e.IsPrimitive) : e ≠ 1 := by
  have h1 := he one_ne_zero
  have hshift : e.mulShift 1 = e := by ext x; rw [AddChar.mulShift_apply, one_mul]
  rwa [hshift] at h1

private lemma addChar_sum_eq_prod {F : Type*} [AddCommMonoid F] {ι : Type*}
    (e : AddChar F ℂ) (s : Finset ι) (g : ι → F) :
    e (∑ i ∈ s, g i) = ∏ i ∈ s, e (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, e.map_add_eq_mul, ih, Finset.prod_insert ha]

private lemma genDistMul_eq_card_filter {F : Type*} [Ring F] [DecidableEq F] {d : ℕ}
    (a : Fin d → F) (s : ℕ) (X Y : Finset (Fin d → F)) (t : F) :
    genDistMul a s X Y t = ((X ×ˢ Y).filter fun p ↦ genDist a s p.1 p.2 = t).card := by
  rw [genDistMul_def]; congr!

private lemma sum_genDistMul_sq_eq_exp_sum {F : Type*} [Field F] [Fintype F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) {d s : ℕ} (a : Fin d → F)
    (X Y : Finset (Fin d → F)) :
    (∑ t : F, (genDistMul a s X Y t : ℝ) ^ 2) =
      (Fintype.card F : ℝ)⁻¹ *
        ∑ ξ : F, ‖∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a s x y)‖ ^ 2 := by
  classical
  set P := X ×ˢ Y
  set f : (Fin d → F) × (Fin d → F) → F := fun p ↦ genDist a s p.1 p.2
  set S : F → ℂ := fun ξ ↦ ∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a s x y)
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS_prod (ξ : F) : S ξ = ∑ p ∈ P, e (ξ * f p) := by simp only [S, P, f, Finset.sum_product]
  have hS_star (ξ : F) : star (S ξ) = ∑ p ∈ P, e (-(ξ * f p)) := by
    rw [hS_prod, star_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [RCLike.star_def, ← AddChar.map_neg_eq_conj]
  have hcount : (∑ t : F, (genDistMul a s X Y t : ℂ) ^ 2) =
      ∑ p₁ ∈ P, ∑ p₂ ∈ P, (if f p₁ = f p₂ then (1 : ℂ) else 0) := by
    have hmul (t : F) : (genDistMul a s X Y t : ℂ) =
        ∑ p ∈ P, (if f p = t then (1 : ℂ) else 0) := by
      rw [genDistMul_eq_card_filter, Finset.card_filter, Nat.cast_sum]; simp [P, f]
    simp_rw [hmul, sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    by_cases hfp : f p₁ = f p₂
    · simp [hfp]
    · have hzero (t : F) :
          (if f p₁ = t then (1 : ℂ) else 0) * (if f p₂ = t then 1 else 0) = 0 := by
        by_cases ht : f p₁ = t
        · subst ht; simp [Ne.symm hfp]
        · simp [ht]
      simp [hfp, hzero]
  have horth (p₁ p₂ : (Fin d → F) × (Fin d → F)) :
      (if f p₁ = f p₂ then (1 : ℂ) else 0) =
        (Fintype.card F : ℂ)⁻¹ * ∑ ξ : F, e (ξ * (f p₁ - f p₂)) := by
    rw [AddChar.sum_mulShift (f p₁ - f p₂) he]
    by_cases h : f p₁ = f p₂
    · simp [h, hq]
    · simp [h, sub_ne_zero.mpr h]
  have hcomplex : (∑ t : F, (genDistMul a s X Y t : ℂ) ^ 2) =
      (Fintype.card F : ℂ)⁻¹ * ∑ ξ : F, (‖S ξ‖ : ℂ) ^ 2 := by
    rw [hcount]
    simp_rw [horth, ← Finset.mul_sum]
    congr 1
    have hsplit (p₁ p₂ : (Fin d → F) × (Fin d → F)) (ξ : F) :
        e (ξ * (f p₁ - f p₂)) = e (ξ * f p₁) * e (-(ξ * f p₂)) := by
      rw [← e.map_add_eq_mul]; congr 1; ring
    simp_rw [hsplit]
    calc ∑ p₁ ∈ P, ∑ p₂ ∈ P, ∑ ξ : F, e (ξ * f p₁) * e (-(ξ * f p₂))
        = ∑ p₁ ∈ P, ∑ ξ : F, ∑ p₂ ∈ P, e (ξ * f p₁) * e (-(ξ * f p₂)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ ξ : F, ∑ p₁ ∈ P, ∑ p₂ ∈ P, e (ξ * f p₁) * e (-(ξ * f p₂)) := Finset.sum_comm
      _ = ∑ ξ : F, S ξ * star (S ξ) :=
          Finset.sum_congr rfl fun ξ _ ↦ by rw [hS_star, hS_prod, Finset.sum_mul_sum]
      _ = ∑ ξ : F, (‖S ξ‖ : ℂ) ^ 2 :=
          Finset.sum_congr rfl fun ξ _ ↦ by rw [RCLike.star_def, RCLike.mul_conj]; simp
  exact Complex.ofReal_injective (by push_cast; exact hcomplex)

private lemma norm_vecFourier_genDistKernel_sq_le {F : Type*} [Field F] [Fintype F]
    {d s : ℕ} (hs : 2 ≤ s) (hs_char : (s : F) ≠ 0) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {a : Fin d → F} (ha : ∀ i, a i ≠ 0) {ξ : F} (hξ : ξ ≠ 0) (m : Fin d → F) :
    ‖PaperLib.FiniteFieldDistance.vecFourier e
        (fun z : Fin d → F ↦ e (ξ * ∑ i, a i * z i ^ s)) m‖ ^ 2 ≤
      ((s - 1 : ℕ) : ℝ) ^ (2 * d) * ((Fintype.card F : ℝ) ^ d)⁻¹ := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have he1 : e ≠ 1 := addChar_ne_one_of_isPrimitive he
  have hfac : (∑ z : Fin d → F, e (ξ * ∑ i, a i * z i ^ s) * e (-(z ⬝ᵥ m))) =
      ∏ i : Fin d, ∑ u : F, e ((ξ * a i) * u ^ s + (-m i) * u) := by
    have hterm (z : Fin d → F) : e (ξ * ∑ i, a i * z i ^ s) * e (-(z ⬝ᵥ m)) =
        ∏ i : Fin d, e ((ξ * a i) * z i ^ s + (-m i) * z i) := by
      rw [← e.map_add_eq_mul, ← addChar_sum_eq_prod]
      congr 1
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hterm]
    exact (Fintype.prod_sum fun (i : Fin d) (u : F) ↦
      e ((ξ * a i) * u ^ s + (-m i) * u)).symm
  have h1d (i : Fin d) :
      ‖∑ u : F, e ((ξ * a i) * u ^ s + (-m i) * u)‖ ^ 2 ≤ ((s - 1 : ℕ) : ℝ) ^ 2 * q := by
    have hb := norm_sum_addChar_binomial_le hs hs_char (mul_ne_zero hξ (ha i)) (-m i) he1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  rw [PaperLib.FiniteFieldDistance.vecFourier_def, hfac, norm_mul, mul_pow, norm_inv, norm_pow,
    Complex.norm_natCast, norm_prod, ← Finset.prod_pow]
  have hprod : (∏ i : Fin d, ‖∑ u : F, e ((ξ * a i) * u ^ s + (-m i) * u)‖ ^ 2) ≤
      ((s - 1 : ℕ) : ℝ) ^ (2 * d) * q ^ d := by
    calc (∏ i : Fin d, ‖∑ u : F, e ((ξ * a i) * u ^ s + (-m i) * u)‖ ^ 2)
        ≤ ∏ _i : Fin d, (((s - 1 : ℕ) : ℝ) ^ 2 * q) := by gcongr with i; exact h1d i
      _ = (((s - 1 : ℕ) : ℝ) ^ 2 * q) ^ d := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ((s - 1 : ℕ) : ℝ) ^ (2 * d) * q ^ d := by rw [mul_pow, ← pow_mul]
  calc (q ^ d)⁻¹ ^ 2 * ∏ i : Fin d, ‖∑ u : F, e ((ξ * a i) * u ^ s + (-m i) * u)‖ ^ 2
      ≤ (q ^ d)⁻¹ ^ 2 * (((s - 1 : ℕ) : ℝ) ^ (2 * d) * q ^ d) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = ((s - 1 : ℕ) : ℝ) ^ (2 * d) * (q ^ d)⁻¹ := by field_simp [hq_pos.ne']

private lemma norm_expSum_genDist_sq_le {F : Type*} [Field F] [Fintype F]
    {d s : ℕ} (hs : 2 ≤ s) (hs_char : (s : F) ≠ 0) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {a : Fin d → F} (ha : ∀ i, a i ≠ 0) {ξ : F} (hξ : ξ ≠ 0)
    (X Y : Finset (Fin d → F)) :
    ‖∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a s x y)‖ ^ 2 ≤
      ((s - 1 : ℕ) : ℝ) ^ (2 * d) * (Fintype.card F : ℝ) ^ d * (X.card : ℝ) * (Y.card : ℝ) := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqC : (Fintype.card F : ℂ) ^ d ≠ 0 :=
    pow_ne_zero d (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  set K : (Fin d → F) → ℂ := fun z ↦ e (ξ * ∑ i, a i * z i ^ s)
  set indX := PaperLib.FiniteFieldDistance.finsetIndicator X
  set indY := PaperLib.FiniteFieldDistance.finsetIndicator Y
  have hfourier : (∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a s x y)) = (Fintype.card F : ℂ) ^ (2 * d) *
      ∑ m : Fin d → F, PaperLib.FiniteFieldDistance.vecFourier e indX (-m) *
        PaperLib.FiniteFieldDistance.vecFourier e indY m *
        PaperLib.FiniteFieldDistance.vecFourier e K m := by
    have hind : (∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a s x y)) =
        ∑ x : Fin d → F, ∑ y : Fin d → F, indX x * (indY y * K (x - y)) := by
      have hy (x : Fin d → F) : ∑ y : Fin d → F, indY y * K (x - y) = ∑ y ∈ Y, K (x - y) := by
        simp [indY, PaperLib.FiniteFieldDistance.finsetIndicator_apply]
      have hx : ∑ x : Fin d → F, indX x * ∑ y ∈ Y, K (x - y) = ∑ x ∈ X, ∑ y ∈ Y, K (x - y) := by
        simp [indX, PaperLib.FiniteFieldDistance.finsetIndicator_apply]
      simp_rw [← Finset.mul_sum, hy, hx, K, genDist_apply, Pi.sub_apply]
    rw [hind]
    have hinv (x y : Fin d → F) : K (x - y) = ∑ m : Fin d → F,
        e (-(x ⬝ᵥ (-m))) * e (-(y ⬝ᵥ m)) * PaperLib.FiniteFieldDistance.vecFourier e K m := by
      rw [← PaperLib.FiniteFieldDistance.vecFourier_inversion he K (x - y)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← e.map_add_eq_mul]; congr 1
      rw [dotProduct_neg, neg_neg, dotProduct_sub, dotProduct_comm m x, dotProduct_comm m y,
        sub_eq_add_neg]
    have hswap : (∑ x : Fin d → F, ∑ y : Fin d → F, indX x * (indY y * K (x - y))) =
        ∑ m : Fin d → F, (∑ x : Fin d → F, indX x * e (-(x ⬝ᵥ (-m)))) *
          (∑ y : Fin d → F, indY y * e (-(y ⬝ᵥ m))) *
          PaperLib.FiniteFieldDistance.vecFourier e K m := by
      calc (∑ x : Fin d → F, ∑ y : Fin d → F, indX x * (indY y * K (x - y)))
          = ∑ x : Fin d → F, ∑ m : Fin d → F, ∑ y : Fin d → F, indX x * (indY y *
              (e (-(x ⬝ᵥ (-m))) * e (-(y ⬝ᵥ m)) *
                PaperLib.FiniteFieldDistance.vecFourier e K m)) := by
            simp_rw [hinv, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m : Fin d → F, ∑ x : Fin d → F, ∑ y : Fin d → F, indX x * (indY y *
              (e (-(x ⬝ᵥ (-m))) * e (-(y ⬝ᵥ m)) *
                PaperLib.FiniteFieldDistance.vecFourier e K m)) :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun m _ ↦ by
            rw [Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hX_sum : ∑ x : Fin d → F, indX x * e (-(x ⬝ᵥ (-m))) =
        (Fintype.card F : ℂ) ^ d * PaperLib.FiniteFieldDistance.vecFourier e indX (-m) := by
      rw [PaperLib.FiniteFieldDistance.vecFourier_def, ← mul_assoc, mul_inv_cancel₀ hqC, one_mul]
    have hY_sum : ∑ y : Fin d → F, indY y * e (-(y ⬝ᵥ m)) =
        (Fintype.card F : ℂ) ^ d * PaperLib.FiniteFieldDistance.vecFourier e indY m := by
      rw [PaperLib.FiniteFieldDistance.vecFourier_def, ← mul_assoc, mul_inv_cancel₀ hqC, one_mul]
    rw [hX_sum, hY_sum, two_mul, pow_add]; ring
  have hnorm_le : ‖∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a s x y)‖ ≤ q ^ (2 * d) *
      ∑ m : Fin d → F, ‖PaperLib.FiniteFieldDistance.vecFourier e indX (-m)‖ *
        (‖PaperLib.FiniteFieldDistance.vecFourier e indY m‖ *
          ‖PaperLib.FiniteFieldDistance.vecFourier e K m‖) := by
    rw [hfourier, norm_mul, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
    exact Finset.sum_le_sum fun m _ ↦ by rw [norm_mul, norm_mul, mul_assoc]
  have hsq_le : ‖∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a s x y)‖ ^ 2 ≤ (q ^ (2 * d)) ^ 2 *
      ((∑ m : Fin d → F, ‖PaperLib.FiniteFieldDistance.vecFourier e indX (-m)‖ ^ 2) *
        ∑ m : Fin d → F, (‖PaperLib.FiniteFieldDistance.vecFourier e indY m‖ *
          ‖PaperLib.FiniteFieldDistance.vecFourier e K m‖) ^ 2) := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [mul_pow] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun m ↦ ‖PaperLib.FiniteFieldDistance.vecFourier e indX (-m)‖)
      (fun m ↦ ‖PaperLib.FiniteFieldDistance.vecFourier e indY m‖ *
        ‖PaperLib.FiniteFieldDistance.vecFourier e K m‖)
  have hX_par : ∑ m : Fin d → F, ‖PaperLib.FiniteFieldDistance.vecFourier e indX (-m)‖ ^ 2 =
      (X.card : ℝ) / q ^ d :=
    (Fintype.sum_equiv (Equiv.neg (Fin d → F)) _ _ fun _ ↦ rfl).trans
      (PaperLib.FiniteFieldDistance.sum_norm_vecFourier_finsetIndicator_sq he X)
  have hY_par : ∑ m : Fin d → F, (‖PaperLib.FiniteFieldDistance.vecFourier e indY m‖ *
        ‖PaperLib.FiniteFieldDistance.vecFourier e K m‖) ^ 2 ≤
      ((Y.card : ℝ) / q ^ d) * (((s - 1 : ℕ) : ℝ) ^ (2 * d) * (q ^ d)⁻¹) := by
    calc ∑ m : Fin d → F, (‖PaperLib.FiniteFieldDistance.vecFourier e indY m‖ *
            ‖PaperLib.FiniteFieldDistance.vecFourier e K m‖) ^ 2
        ≤ ∑ m : Fin d → F, ‖PaperLib.FiniteFieldDistance.vecFourier e indY m‖ ^ 2 *
            (((s - 1 : ℕ) : ℝ) ^ (2 * d) * (q ^ d)⁻¹) := Finset.sum_le_sum fun m _ ↦ by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left
            (norm_vecFourier_genDistKernel_sq_le hs hs_char he ha hξ m) (sq_nonneg _)
      _ = ((Y.card : ℝ) / q ^ d) * (((s - 1 : ℕ) : ℝ) ^ (2 * d) * (q ^ d)⁻¹) := by
          rw [← Finset.sum_mul,
            PaperLib.FiniteFieldDistance.sum_norm_vecFourier_finsetIndicator_sq he Y]
  refine hsq_le.trans ?_
  rw [hX_par]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY_par (by positivity))
    (by positivity)).trans_eq ?_
  rw [← pow_mul, show 2 * d * 2 = 3 * d + d by omega, pow_add,
    show q ^ (3 * d) = q ^ d * q ^ d * q ^ d by rw [← pow_add, ← pow_add]; ring_nf]
  field_simp [hq_pos.ne']

/-- **Weighted degree-`s` `L²` distance-multiplicity bound**: over a finite field `F`, for any
degree `2 ≤ s` with `(s : F) ≠ 0`, any dimension `d`, any nonvanishing coordinate weights
`∀ i, a i ≠ 0`, and all point sets `X, Y : Finset (Fin d → F)`,
`∑ t : F, genDistMul(t)^2 ≤ |X|^2 |Y|^2 / |F| + (s - 1)^(2 d) |F|^d |X| |Y|`. -/
theorem sum_genDistMul_sq_le
    {F : Type*} [Field F] [Fintype F] {d s : ℕ} (hs : 2 ≤ s) (hs_char : (s : F) ≠ 0)
    {a : Fin d → F} (ha : ∀ i, a i ≠ 0) (X Y : Finset (Fin d → F)) :
    (∑ t : F, (genDistMul a s X Y t : ℝ) ^ 2) ≤
      (X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2 / (Fintype.card F : ℝ) +
        ((s - 1 : ℕ) : ℝ) ^ (2 * d) * (Fintype.card F : ℝ) ^ d *
          (X.card : ℝ) * (Y.card : ℝ) := by
  classical
  let e := AddChar.FiniteField.stdAddChar F
  have he : e.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  set E : ℝ := ((s - 1 : ℕ) : ℝ) ^ (2 * d) * q ^ d * (X.card : ℝ) * (Y.card : ℝ)
  rw [sum_genDistMul_sq_eq_exp_sum he a X Y,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), mul_add]
  have hzero : q⁻¹ * ‖∑ x ∈ X, ∑ y ∈ Y, e (0 * genDist a s x y)‖ ^ 2 =
      (X.card : ℝ) ^ 2 * (Y.card : ℝ) ^ 2 / q := by
    simp only [zero_mul, e.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one,
      norm_mul, Complex.norm_natCast]; ring
  rw [hzero]
  refine add_le_add_right ?_ _
  have hsum_erase : ∑ ξ ∈ Finset.univ.erase (0 : F),
      ‖∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a s x y)‖ ^ 2 ≤ q * E := by
    calc ∑ ξ ∈ Finset.univ.erase (0 : F), ‖∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a s x y)‖ ^ 2
        ≤ ∑ _ξ ∈ Finset.univ.erase (0 : F), E := Finset.sum_le_sum fun ξ hξ ↦
          norm_expSum_genDist_sq_le hs hs_char he ha (Finset.mem_erase.mp hξ).1 X Y
      _ = ((Finset.univ.erase (0 : F)).card : ℝ) * E := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q * E := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)
  calc q⁻¹ * ∑ ξ ∈ Finset.univ.erase (0 : F), ‖∑ x ∈ X, ∑ y ∈ Y, e (ξ * genDist a s x y)‖ ^ 2
      ≤ q⁻¹ * (q * E) := mul_le_mul_of_nonneg_left hsum_erase (by positivity)
    _ = E := by rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]

/-- **Vinh's generalized polynomial distance-set theorem**: over a finite field `F`, for any
degree `2 ≤ s` with `(s : F) ≠ 0`, any dimension `d`, and any nonvanishing coordinate weights
`∀ i, a i ≠ 0`, if `X, Y : Finset (Fin d → F)` satisfy `C * |F|^(d + 1) ≤ |X| * |Y|` with
`0 < C`, then `(C / (C + (s - 1)^(2 d))) * |F| ≤ |genDistSet a s X Y|`. -/
theorem vinh_card_genDistSet_ge
    {F : Type*} [Field F] [Fintype F] {d s : ℕ} (hs : 2 ≤ s) (hs_char : (s : F) ≠ 0)
    {a : Fin d → F} (ha : ∀ i, a i ≠ 0) {X Y : Finset (Fin d → F)} {C : ℝ} (hC : 0 < C)
    (hXY : C * (Fintype.card F : ℝ) ^ (d + 1) ≤ (X.card : ℝ) * (Y.card : ℝ)) :
    (C / (C + ((s - 1 : ℕ) : ℝ) ^ (2 * d))) * (Fintype.card F : ℝ) ≤
      ((genDistSet a s X Y).card : ℝ) :=
  card_genDistSet_ge_of_sum_genDistMul_sq_le (by positivity) hC
    (sum_genDistMul_sq_le hs hs_char ha X Y) hXY

end VinhFourierBound

/-! ### 3. Sharpness of `2 ≤ s` (`s = 1` hyperplane counterexample) and `ZMod 5` cubic witness -/

section SharpnessAndWitness

/-- **Degree-one hyperplane counterexample (`s = 1`, sharpness of `2 ≤ s`)**: over every finite
field `F`, the zero-sum hyperplane `H = {x : Fin 3 → F | ∑ i, x i = 0}` has cardinality
`|F|^2` (so `|H| * |H| = 1 * |F|^(3 + 1)`), while its unweighted degree-`1` distance set
`genDistSet 1 1 H H` collapses to the singleton `{0}` of cardinality `1`. -/
theorem exists_deg_one_genDistSet_singleton_counterexample
    {F : Type*} [Field F] [Fintype F] :
    ∃ H : Finset (Fin 3 → F),
      (∀ x : Fin 3 → F, x ∈ H ↔ ∑ i : Fin 3, x i = 0) ∧
        H.card = Fintype.card F ^ 2 ∧
        (H.card : ℝ) * (H.card : ℝ) = 1 * (Fintype.card F : ℝ) ^ (3 + 1) ∧
        genDistSet (fun _ ↦ (1 : F)) 1 H H = {0} ∧
        (genDistSet (fun _ ↦ (1 : F)) 1 H H).card = 1 := by
  classical
  let Φ : (Fin 2 → F) → (Fin 3 → F) := fun w ↦ Fin.cons (-∑ j : Fin 2, w j) w
  have hΦ_inj : Function.Injective Φ := fun w₁ w₂ h ↦ by simpa [Φ] using congrArg Fin.tail h
  have hsum_Φ (w : Fin 2 → F) : ∑ i : Fin 3, Φ w i = 0 := by simp [Φ, Fin.sum_univ_succ]
  let H : Finset (Fin 3 → F) := Finset.univ.image Φ
  have hmem_H (x : Fin 3 → F) : x ∈ H ↔ ∑ i : Fin 3, x i = 0 := by
    simp only [H, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨by rintro ⟨w, rfl⟩; exact hsum_Φ w, fun hx ↦ ⟨Fin.tail x, ?_⟩⟩
    have hx0 : x 0 = -∑ j : Fin 2, Fin.tail x j := by
      rw [Fin.sum_univ_succ] at hx
      exact eq_neg_of_add_eq_zero_left hx
    dsimp only [Φ]
    rw [← hx0, Fin.cons_self_tail]
  have hcard : H.card = Fintype.card F ^ 2 := by
    rw [Finset.card_image_of_injective _ hΦ_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hset : genDistSet (fun _ ↦ (1 : F)) 1 H H = {0} := by
    ext t
    rw [mem_genDistSet_iff, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      rw [hmem_H] at hx hy
      simp [genDist_apply, Finset.sum_sub_distrib, hx, hy]
    · rintro rfl
      have h0 : (0 : Fin 3 → F) ∈ H := (hmem_H 0).mpr (by simp)
      exact ⟨0, h0, 0, h0, genDist_self _ le_rfl 0⟩
  refine ⟨H, hmem_H, hcard, ?_, hset, by rw [hset, Finset.card_singleton]⟩
  rw [hcard]; push_cast; ring

/-- **Concrete cubic generalized-distance witness over `ZMod 5` (`s = 3`, `d = 2`)**: there exists
a proper subset `X ⊂ Fin 2 → ZMod 5` of cardinality `24` satisfying Vinh's density condition at
`C = 23 / 5`, yielding `(115 / 103 : ℝ) ≤ |genDistSet 1 3 X X|` via `vinh_card_genDistSet_ge` and
realizing all `5` elements of `ZMod 5` as unweighted cubic distances. -/
theorem witness_zmod5_cubic_genDistSet :
    ∃ X : Finset (Fin 2 → ZMod 5),
      X.card = 24 ∧
        (23 / 5 : ℝ) * (Fintype.card (ZMod 5) : ℝ) ^ (2 + 1) ≤ (X.card : ℝ) * (X.card : ℝ) ∧
        (115 / 103 : ℝ) ≤ ((genDistSet (fun _ ↦ (1 : ZMod 5)) 3 X X).card : ℝ) ∧
        (genDistSet (fun _ ↦ (1 : ZMod 5)) 3 X X).card = 5 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let X : Finset (Fin 2 → ZMod 5) := Finset.univ.erase 0
  have hcard : X.card = 24 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]; norm_num
  have hXY : (23 / 5 : ℝ) * (Fintype.card (ZMod 5) : ℝ) ^ (2 + 1) ≤
      (X.card : ℝ) * (X.card : ℝ) := by rw [hcard, ZMod.card]; norm_num
  have hvinh := vinh_card_genDistSet_ge (F := ZMod 5) (d := 2) (s := 3)
    (by decide) (by decide) (a := fun _ ↦ (1 : ZMod 5)) (fun _ ↦ one_ne_zero)
    (X := X) (Y := X) (C := (23 / 5 : ℝ)) (by norm_num) hXY
  have hvinh' : (115 / 103 : ℝ) ≤ ((genDistSet (fun _ ↦ (1 : ZMod 5)) 3 X X).card : ℝ) := by
    rw [ZMod.card] at hvinh; linarith [hvinh]
  have hfull : genDistSet (fun _ ↦ (1 : ZMod 5)) 3 X X = Finset.univ := by
    ext t
    simp only [Finset.mem_univ, iff_true, mem_genDistSet_iff]
    have hpow9 : ∀ z : ZMod 5, (z ^ 3) ^ 3 = z := by decide
    refine ⟨![t ^ 3, 1], Finset.mem_erase.mpr
        ⟨fun h0 ↦ one_ne_zero (congrFun h0 1), Finset.mem_univ _⟩,
      ![0, 1], Finset.mem_erase.mpr ⟨fun h0 ↦ one_ne_zero (congrFun h0 1), Finset.mem_univ _⟩, ?_⟩
    simp [genDist_apply, Fin.sum_univ_two, hpow9 t]
  exact ⟨X, hcard, hXY, hvinh', by rw [hfull, Finset.card_univ, ZMod.card]⟩

end SharpnessAndWitness

end FiniteFieldIncidence
