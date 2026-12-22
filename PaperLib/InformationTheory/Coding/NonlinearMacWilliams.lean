module

public import PaperLib.Combinatorics.Krawtchouk.Orthogonality
public import PaperLib.InformationTheory.Coding.KrawtchoukPositivity
public import PaperLib.InformationTheory.Coding.SpherePacking

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Nonlinear MacWilliams Transforms, External Distance, and Delsarte–MacWilliams Uniqueness

Boolean group-ring duality $\mathfrak{R}_\iota = R[X_i : i \in \iota] / (X_i^2 - 1)$ for
possibly nonlinear binary codes `C : Set (ι → ZMod 2)`, MacWilliams weight and distance
transforms, external distance, Delsarte–MacWilliams uniqueness, and the covering-radius bound.

## Main declarations

* Boolean group-ring quotient and Fourier characters (`InformationTheory`):
  `boolPolyIdeal`, `BoolPolyRing`, `boolMonomial`, `boolMonomial_zero`, `boolMonomial_add`,
  `prod_one_add_X_eq_sum_boolMonomial`, `boolChar`, `boolChar_boolMonomial`,
  `sum_boolChar_boolMonomial`, `boolChar_sum_univ`, `boolPolyRingEquivAddMonoidAlgebra`,
  `boolCoeff`, `eq_sum_boolCoeff_smul_boolMonomial`, `boolCoeff_boolMonomial`, `codeGenFun`,
  `elemSymmBoolPoly`, `boolChar_elemSymmBoolPoly`, `boolCoeff_codeGenFun_mul_elemSymmBoolPoly`,
  `boolChar_translate`
* Nonlinear MacWilliams weight and distance transforms (`InformationTheory`):
  `weightTransform`, `ratCast_boolChar_codeGenFun`, `weightTransform_zero`,
  `weightTransform_eq_sum_krawtchouk`, `weightTransformPoly`, `weightTransformPolynomial`,
  `weightTransformPoly_eq`, `weightEnumerator_eq_weightTransformPoly`,
  `weightTransformPolynomial_eq`, `weightPolynomial_eq_weightTransformPolynomial`, `distDistrib`,
  `distDistrib_eq_avg_translate`, `IsDistanceInvariant`,
  `distDistrib_eq_weightDistribution_of_isDistanceInvariant`, `distTransform`, `externalDist`,
  `distTransform_nonneg`, `distTransform_zero`, `distTransform_eq_sum_krawtchouk`,
  `distEnumerator`, `distTransformPoly`, `distTransformPoly_eq`,
  `distEnumerator_eq_distTransformPoly`, `distTransform_eq_zero_iff`,
  `weightTransform_eq_zero_of_distTransform_eq_zero`, `distTransform_translate`,
  `externalDist_translate`
* Delsarte–MacWilliams uniqueness and witnesses (`InformationTheory`):
  `eq_zero_of_dualTransform_eq_zero`, `eq_weightDistribution_of_eq_lt_externalDist`,
  `eq_weightDistribution_translate_of_eq_lt_externalDist`,
  `translate_weightDistribution_eq_of_eq_lt_externalDist`,
  `isDistanceInvariant_of_hammingMinDist_ge_externalDist`, `coveringRadius_le_externalDist`,
  `witness_oddWeightCode_fin_three`, `witness_nonDistInvCode_fin_three`,
  `witness_singleParityCheckCode_externalDist_fin_three`

## References

* Avital Boruchovsky, Tuvi Etzion, Ron M. Roth, *On Nearly Perfect Covering Codes*,
  arXiv:2405.00258 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace InformationTheory
open Finset TauCeti

/-! ### 1. Boolean Group-Ring Quotient $\mathfrak{R}_\iota$ -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
private lemma zmod2_neg_eq {ι : Type*} (x : ι → ZMod 2) : -x = x :=
  funext fun i ↦ by rcases zmod2_cases (x i) with h | h <;> simp [h]
private lemma zmod2_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 :=
  funext fun i ↦ by rcases zmod2_cases (x i) with h | h <;> simp [h]; rfl
private lemma zmod2_add_eq_zero_iff {ι : Type*} (x y : ι → ZMod 2) : x + y = 0 ↔ x = y :=
  ⟨fun h ↦ by simpa [zmod2_neg_eq] using add_eq_zero_iff_eq_neg.mp h,
    by rintro rfl; exact zmod2_add_self x⟩
private lemma zmod2_add_eq_iff {ι : Type*} (a b c : ι → ZMod 2) : a + b = c ↔ b = a + c :=
  ⟨fun h ↦ by rw [← h, ← add_assoc, zmod2_add_self, zero_add],
    fun h ↦ by rw [h, ← add_assoc, zmod2_add_self, zero_add]⟩
private lemma hammingNorm_add_eq_hammingDist {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingNorm (x + y) = hammingDist x y := by rw [hammingDist_eq_hammingNorm, zmod2_neg_eq]
private noncomputable def zmodTwoFunEquivFinset (ι : Type*) [Fintype ι] :
    (ι → ZMod 2) ≃ Finset ι := by
  classical
  exact { toFun := fun u ↦ Finset.univ.filter fun i ↦ u i = 1
          invFun := fun s i ↦ if i ∈ s then 1 else 0
          left_inv := fun u ↦ funext fun i ↦ by rcases zmod2_cases (u i) with h | h <;> simp [h]
          right_inv := fun s ↦ Finset.ext fun i ↦ by by_cases hi : i ∈ s <;> simp [hi] }
private theorem zmodTwoFunEquivFinset_card {ι : Type*} [Fintype ι] (u : ι → ZMod 2) :
    (zmodTwoFunEquivFinset ι u).card = hammingNorm u := by
  classical
  have h1 : ∀ a : ZMod 2, a = 1 ↔ a ≠ 0 := by decide
  change (Finset.univ.filter fun i ↦ u i = 1).card = (Finset.univ.filter fun i ↦ u i ≠ 0).card
  simp_rw [h1]
private theorem sum_powerset_eq_sum_zmod2 {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid A] (F : Finset ι → A) :
    (∑ s ∈ (Finset.univ : Finset ι).powerset, F s) =
      ∑ u : ι → ZMod 2, F (zmodTwoFunEquivFinset ι u) := by
  symm; exact Finset.sum_bij (fun u _ ↦ zmodTwoFunEquivFinset ι u)
    (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
    (fun _ _ _ _ h ↦ (zmodTwoFunEquivFinset ι).injective h)
    (fun s _ ↦ ⟨(zmodTwoFunEquivFinset ι).symm s, Finset.mem_univ _,
      (zmodTwoFunEquivFinset ι).apply_symm_apply s⟩) (fun _ _ ↦ rfl)
private theorem prod_zmodTwoFunEquivFinset {ι M : Type*} [Fintype ι] [CommMonoid M]
    (f : ι → M) (u : ι → ZMod 2) :
    ∏ i ∈ zmodTwoFunEquivFinset ι u, f i = ∏ i : ι, f i ^ (u i).val := by
  classical
  change ∏ i ∈ Finset.univ.filter (fun i ↦ u i = 1), f i = _
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset ι) (fun i ↦ u i = 1)
    (fun i ↦ f i ^ (u i).val)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i ↦ u i = 1), f i ^ (u i).val =
      ∏ i ∈ Finset.univ.filter (fun i ↦ u i = 1), f i :=
    Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, ZMod.val_one, pow_one]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬ u i = 1), f i ^ (u i).val = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      rw [(by decide : ∀ a : ZMod 2, a ≠ 1 → a = 0) (u i) (Finset.mem_filter.mp hi).2,
        ZMod.val_zero, pow_zero]
  rw [h1, h2, mul_one]

section BoolPolyRingDefs
variable (ι R : Type*) [CommRing R]
/-- The ideal in `MvPolynomial ι R` generated by `X i ^ 2 - 1` for all `i : ι`. -/
noncomputable def boolPolyIdeal : Ideal (MvPolynomial ι R) :=
  Ideal.span (Set.range fun i : ι ↦ MvPolynomial.X i ^ 2 - 1)
/-- Definitional expansion of `InformationTheory.boolPolyIdeal`. -/
theorem boolPolyIdeal_def :
    boolPolyIdeal ι R = Ideal.span (Set.range fun i : ι ↦ MvPolynomial.X i ^ 2 - 1) := rfl
/-- The Boolean group-ring quotient `MvPolynomial ι R ⧸ boolPolyIdeal ι R`. -/
abbrev BoolPolyRing := MvPolynomial ι R ⧸ boolPolyIdeal ι R
@[simp, grind =] theorem mk_X_sq (i : ι) :
    Ideal.Quotient.mk (boolPolyIdeal ι R) (MvPolynomial.X i) ^ 2 = 1 := by
  have h0 : Ideal.Quotient.mk (boolPolyIdeal ι R) (MvPolynomial.X i ^ 2 - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
  rw [map_sub, map_pow, map_one, sub_eq_zero] at h0; exact h0
private theorem mk_X_pow_val_add (i : ι) (a b : ZMod 2) :
    Ideal.Quotient.mk (boolPolyIdeal ι R) (MvPolynomial.X i) ^ (a + b).val =
      Ideal.Quotient.mk (boolPolyIdeal ι R) (MvPolynomial.X i) ^ a.val *
        Ideal.Quotient.mk (boolPolyIdeal ι R) (MvPolynomial.X i) ^ b.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl]; simp [ZMod.val_one, ← pow_two]
end BoolPolyRingDefs
section BoolMonomial
variable {ι R : Type*} [CommRing R] [Fintype ι]
/-- Binary group-basis monomial $\prod_{i \in \iota} \overline{X}_i^{u_i}$ in `BoolPolyRing ι R`. -/
noncomputable def boolMonomial (u : ι → ZMod 2) : BoolPolyRing ι R :=
  ∏ i : ι, Ideal.Quotient.mk (boolPolyIdeal ι R) (MvPolynomial.X i) ^ (u i).val
/-- Definitional expansion of `InformationTheory.boolMonomial`. -/
theorem boolMonomial_def (u : ι → ZMod 2) : (boolMonomial u : BoolPolyRing ι R) =
    ∏ i : ι, Ideal.Quotient.mk (boolPolyIdeal ι R) (MvPolynomial.X i) ^ (u i).val := rfl
@[simp, grind =] theorem boolMonomial_zero :
    (boolMonomial (0 : ι → ZMod 2) : BoolPolyRing ι R) = 1 := by simp [boolMonomial_def]
/-- Monomial multiplication in `BoolPolyRing ι R` corresponds to vector addition. -/
theorem boolMonomial_add (u v : ι → ZMod 2) :
    (boolMonomial (u + v) : BoolPolyRing ι R) = boolMonomial u * boolMonomial v := by
  simp only [boolMonomial_def, Pi.add_apply, mk_X_pow_val_add, Finset.prod_mul_distrib]
@[simp, grind =] theorem boolMonomial_mul_boolMonomial (u v : ι → ZMod 2) :
    (boolMonomial u : BoolPolyRing ι R) * boolMonomial v = boolMonomial (u + v) :=
  (boolMonomial_add u v).symm
/-- Expansion of $\prod_{i \in \iota} (1 + \overline{X}_i)$ as the sum of Boolean monomials. -/
theorem prod_one_add_X_eq_sum_boolMonomial [DecidableEq ι] :
    (∏ i : ι, (1 + Ideal.Quotient.mk (boolPolyIdeal ι R) (MvPolynomial.X i))) =
      ∑ u : ι → ZMod 2, boolMonomial u := by
  rw [Finset.prod_one_add, sum_powerset_eq_sum_zmod2]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [boolMonomial_def, prod_zmodTwoFunEquivFinset]
end BoolMonomial

section BoolChar
variable {ι R : Type*} [CommRing R]

/-- Fourier character `BoolPolyRing ι R →ₐ[R] R` sending $\overline{X}_i$ to $1$ or $-1$. -/
noncomputable def boolChar (u : ι → ZMod 2) : BoolPolyRing ι R →ₐ[R] R :=
  Ideal.Quotient.liftₐ (boolPolyIdeal ι R)
    (MvPolynomial.aeval fun i ↦ if u i = 0 then (1 : R) else -1) (by
      have hle : boolPolyIdeal ι R ≤ RingHom.ker
          ((MvPolynomial.aeval (R := R) fun i ↦ if u i = 0 then (1 : R) else -1)).toRingHom := by
        rw [boolPolyIdeal_def, Ideal.span_le]; rintro _ ⟨i, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_sub, map_pow, map_one, MvPolynomial.aeval_X]; split_ifs <;> ring
      exact fun a ha ↦ RingHom.mem_ker.mp (hle ha))
@[simp, grind =] theorem boolChar_mk (u : ι → ZMod 2) (p : MvPolynomial ι R) :
    boolChar u (Ideal.Quotient.mk (boolPolyIdeal ι R) p) =
      MvPolynomial.aeval (fun i ↦ if u i = 0 then (1 : R) else -1) p := rfl
private theorem neg_one_pow_zmodTwo_val_add (a b : ZMod 2) :
    (-1 : R) ^ (a + b).val = (-1 : R) ^ a.val * (-1 : R) ^ b.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl, ZMod.val_one]; norm_num
/-- Character evaluation on a Boolean monomial: `boolChar u (boolMonomial v) =
(-1)^(u ⬝ᵥ v).val`. -/
@[simp, grind =] theorem boolChar_boolMonomial [Fintype ι] (u v : ι → ZMod 2) :
    boolChar (R := R) u (boolMonomial v) = (-1 : R) ^ (dotProduct u v).val := by
  classical
  rw [boolMonomial_def, map_prod]
  have hterm : ∀ i : ι,
      boolChar (R := R) u (Ideal.Quotient.mk (boolPolyIdeal ι R) (MvPolynomial.X i) ^ (v i).val) =
        (-1 : R) ^ (u i * v i).val := fun i ↦ by
    rw [map_pow, boolChar_mk, MvPolynomial.aeval_X]
    rcases zmod2_cases (u i) with hu | hu <;> rcases zmod2_cases (v i) with hv | hv <;>
      simp [hu, hv]
  simp_rw [hterm]
  have hgen : ∀ s : Finset ι,
      ∏ i ∈ s, (-1 : R) ^ (u i * v i).val = (-1 : R) ^ (∑ i ∈ s, u i * v i).val := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, ih, neg_one_pow_zmodTwo_val_add]
  exact hgen Finset.univ
/-- Indicator form of character evaluation on a Boolean monomial. -/
theorem boolChar_boolMonomial_eq_ite [Fintype ι] (u v : ι → ZMod 2) :
    boolChar (R := R) u (boolMonomial v) = if dotProduct u v = 0 then (1 : R) else -1 := by
  rw [boolChar_boolMonomial]
  rcases zmod2_cases (dotProduct u v) with h | h <;> simp [h, ZMod.val_one]
/-- Symmetry of `boolChar` on Boolean monomials. -/
theorem boolChar_boolMonomial_comm [Fintype ι] (u v : ι → ZMod 2) :
    boolChar (R := R) u (boolMonomial v) = boolChar (R := R) v (boolMonomial u) := by
  rw [boolChar_boolMonomial, boolChar_boolMonomial, dotProduct_comm]
theorem boolChar_boolMonomial_sq [Fintype ι] (u v : ι → ZMod 2) :
    (boolChar (R := R) u (boolMonomial v)) ^ 2 = 1 := by
  rw [boolChar_boolMonomial, ← pow_mul, mul_comm, pow_mul]; norm_num
/-- Evaluating `boolChar u` on $\sum_v \mathrm{boolMonomial}\,v$ vanishes for $u \ne 0$. -/
theorem boolChar_sum_univ [Fintype ι] [DecidableEq ι] (u : ι → ZMod 2) :
    boolChar (R := R) u (∑ v : ι → ZMod 2, boolMonomial v) =
      if u = 0 then (2 : R) ^ Fintype.card ι else 0 := by
  rw [← prod_one_add_X_eq_sum_boolMonomial, map_prod]
  have hfac : ∀ i : ι,
      boolChar (R := R) u (1 + Ideal.Quotient.mk (boolPolyIdeal ι R) (MvPolynomial.X i)) =
        if u i = 0 then (2 : R) else 0 := fun i ↦ by
    rw [map_add, map_one, boolChar_mk, MvPolynomial.aeval_X]
    rcases zmod2_cases (u i) with h | h <;> simp [h]; norm_num
  simp_rw [hfac]
  by_cases hu : u = 0
  · subst hu; simp [Finset.prod_const]
  · obtain ⟨i₀, hi₀⟩ : ∃ i : ι, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
    simp only [hu, ↓reduceIte]; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
/-- Character orthogonality on `ι → ZMod 2`. -/
theorem sum_boolChar_boolMonomial [Fintype ι] [DecidableEq ι] (v : ι → ZMod 2) :
    (∑ u : ι → ZMod 2, boolChar (R := R) u (boolMonomial v)) =
      if v = 0 then (2 : R) ^ Fintype.card ι else 0 := by
  simp_rw [boolChar_boolMonomial_comm (R := R) _ v, ← map_sum]; exact boolChar_sum_univ v
end BoolChar

section BoolPolyRingEquiv
variable {ι R : Type*} [CommRing R] [Fintype ι]

/-- Canonical $R$-algebra isomorphism `BoolPolyRing ι R ≃ₐ[R] AddMonoidAlgebra R (ι → ZMod 2)`. -/
noncomputable def boolPolyRingEquivAddMonoidAlgebra :
    BoolPolyRing ι R ≃ₐ[R] AddMonoidAlgebra R (ι → ZMod 2) := by
  classical
  let e : ι → ι → ZMod 2 := fun i j ↦ if j = i then 1 else 0
  let φ₀ : MvPolynomial ι R →ₐ[R] AddMonoidAlgebra R (ι → ZMod 2) :=
    MvPolynomial.aeval fun i ↦ AddMonoidAlgebra.single (e i) (1 : R)
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp (ZMod.val_lt a)) with h0 | h1
    · left; simpa using congrArg (Nat.cast : ℕ → ZMod 2) h0
    · right; simpa using congrArg (Nat.cast : ℕ → ZMod 2) h1
  let φ : BoolPolyRing ι R →ₐ[R] AddMonoidAlgebra R (ι → ZMod 2) :=
    Ideal.Quotient.liftₐ (boolPolyIdeal ι R) φ₀ (by
      have hle : boolPolyIdeal ι R ≤ RingHom.ker φ₀.toRingHom := by
        rw [boolPolyIdeal_def, Ideal.span_le]; rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_sub, map_pow, map_one]; dsimp [φ₀]
        rw [MvPolynomial.aeval_X, sq, AddMonoidAlgebra.single_mul_single, one_mul,
          show e i + e i = 0 from funext fun j ↦ by
            by_cases hj : j = i
            · simp [e, hj]; rfl
            · simp [e, hj],
          ← AddMonoidAlgebra.one_def, sub_self]
      exact fun a ha ↦ RingHom.mem_ker.mp (hle ha))
  let monHom : Multiplicative (ι → ZMod 2) →* BoolPolyRing ι R :=
    { toFun := fun u ↦ boolMonomial u.toAdd, map_one' := boolMonomial_zero,
      map_mul' := fun u v ↦ boolMonomial_add u.toAdd v.toAdd }
  let ψ := AddMonoidAlgebra.lift R (BoolPolyRing ι R) (ι → ZMod 2) monHom
  have hφ_bm : ∀ u : ι → ZMod 2, φ (boolMonomial u) = AddMonoidAlgebra.single u (1 : R) := by
    intro u; rw [boolMonomial_def, map_prod]
    simp_rw [map_pow, show ∀ i : ι,
        φ (Ideal.Quotient.mk (boolPolyIdeal ι R) (MvPolynomial.X i)) ^ (u i).val =
          AddMonoidAlgebra.single ((u i).val • e i) (1 : R) from fun i ↦ by
      change (φ₀ (MvPolynomial.X i)) ^ (u i).val = _; simp only [φ₀, MvPolynomial.aeval_X]
      rcases hz (u i) with hu | hu <;> simp [hu, AddMonoidAlgebra.one_def]]
    have hprod : ∀ s : Finset ι,
        (∏ i ∈ s, AddMonoidAlgebra.single ((u i).val • e i) (1 : R)) =
          AddMonoidAlgebra.single (∑ i ∈ s, (u i).val • e i) (1 : R) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [AddMonoidAlgebra.one_def]
      | @insert i s his ih =>
        rw [Finset.prod_insert his, Finset.sum_insert his, ih,
          AddMonoidAlgebra.single_mul_single, one_mul]
    rw [hprod Finset.univ]; congr 1; ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hij ↦ by simp [e, hij.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp only [Pi.smul_apply, e, ↓reduceIte]; rcases hz (u j) with hu | hu <;> simp [hu]
  exact AlgEquiv.ofAlgHom φ ψ
    (AddMonoidAlgebra.algHom_ext (fun u ↦ by
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply]
      rw [show ψ (AddMonoidAlgebra.single u 1) = boolMonomial u by simp [ψ, monHom], hφ_bm])
      (by ext))
    (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ by
      simp only [AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply]
      rw [show φ (Ideal.Quotient.mk (boolPolyIdeal ι R) (MvPolynomial.X i)) =
          AddMonoidAlgebra.single (e i) 1 from by change φ₀ (MvPolynomial.X i) = _; simp [φ₀],
        show ψ (AddMonoidAlgebra.single (e i) 1) = boolMonomial (e i) from by simp [ψ, monHom],
        boolMonomial_def, Finset.prod_eq_single i (fun j _ hji ↦ by simp [e, hji])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp [e, ZMod.val_one]))
@[simp] theorem boolPolyRingEquivAddMonoidAlgebra_boolMonomial (u : ι → ZMod 2) :
    boolPolyRingEquivAddMonoidAlgebra (boolMonomial u : BoolPolyRing ι R) =
      AddMonoidAlgebra.single u (1 : R) := by
  classical
  have hinv : (boolPolyRingEquivAddMonoidAlgebra (ι := ι) (R := R)).symm
      (AddMonoidAlgebra.single u (1 : R)) = boolMonomial u := by
    change AddMonoidAlgebra.lift R (BoolPolyRing ι R) (ι → ZMod 2) _
      (AddMonoidAlgebra.single u (1 : R)) = boolMonomial u; simp
  rw [← hinv, AlgEquiv.apply_symm_apply]
@[simp] theorem boolPolyRingEquivAddMonoidAlgebra_symm_single (u : ι → ZMod 2) (r : R) :
    (boolPolyRingEquivAddMonoidAlgebra (ι := ι) (R := R)).symm
      (AddMonoidAlgebra.single u r) = r • boolMonomial u := by
  rw [AlgEquiv.symm_apply_eq, map_smul, boolPolyRingEquivAddMonoidAlgebra_boolMonomial,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
/-- Coefficient of `boolMonomial v` in `G : BoolPolyRing ι R`. -/
noncomputable def boolCoeff (G : BoolPolyRing ι R) (v : ι → ZMod 2) : R :=
  (boolPolyRingEquivAddMonoidAlgebra G).coeff v
/-- Definitional expansion of `InformationTheory.boolCoeff`. -/
theorem boolCoeff_def (G : BoolPolyRing ι R) (v : ι → ZMod 2) :
    boolCoeff G v = (boolPolyRingEquivAddMonoidAlgebra G).coeff v := rfl
@[simp, grind =] theorem boolCoeff_zero (v : ι → ZMod 2) :
    boolCoeff (0 : BoolPolyRing ι R) v = 0 := by simp [boolCoeff_def]
@[simp, grind =] theorem boolCoeff_add (G H : BoolPolyRing ι R) (v : ι → ZMod 2) :
    boolCoeff (G + H) v = boolCoeff G v + boolCoeff H v := by simp [boolCoeff_def]
@[simp, grind =] theorem boolCoeff_smul (r : R) (G : BoolPolyRing ι R) (v : ι → ZMod 2) :
    boolCoeff (r • G) v = r * boolCoeff G v := by simp [boolCoeff_def]
@[simp] theorem boolCoeff_sum {κ : Type*} (s : Finset κ) (f : κ → BoolPolyRing ι R)
    (v : ι → ZMod 2) : boolCoeff (∑ x ∈ s, f x) v = ∑ x ∈ s, boolCoeff (f x) v := by
  simp [boolCoeff_def, AddMonoidAlgebra.coeff_sum]
/-- Self-coefficient of `boolMonomial u` is `1`. -/
theorem boolCoeff_boolMonomial_self (u : ι → ZMod 2) :
    boolCoeff (boolMonomial u : BoolPolyRing ι R) u = 1 := by simp [boolCoeff_def]
/-- Off-diagonal coefficient of `boolMonomial u` at `v ≠ u` is `0`. -/
theorem boolCoeff_boolMonomial_of_ne {u v : ι → ZMod 2} (huv : u ≠ v) :
    boolCoeff (boolMonomial u : BoolPolyRing ι R) v = 0 := by
  classical simp [boolCoeff_def, AddMonoidAlgebra.coeff_single, huv]
/-- Coefficient extraction on `boolMonomial u`. -/
@[simp, grind =] theorem boolCoeff_boolMonomial [DecidableEq (ι → ZMod 2)] (u v : ι → ZMod 2) :
    boolCoeff (boolMonomial u : BoolPolyRing ι R) v = if u = v then 1 else 0 := by
  by_cases huv : u = v <;> simp [huv, boolCoeff_boolMonomial_self, boolCoeff_boolMonomial_of_ne]
/-- Canonical basis expansion of any element of `BoolPolyRing ι R`. -/
theorem eq_sum_boolCoeff_smul_boolMonomial [DecidableEq ι] (G : BoolPolyRing ι R) :
    G = ∑ v : ι → ZMod 2, boolCoeff G v • boolMonomial v := by
  apply boolPolyRingEquivAddMonoidAlgebra.injective; rw [map_sum]
  simp_rw [map_smul, boolPolyRingEquivAddMonoidAlgebra_boolMonomial,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, boolCoeff_def]
  ext w; simp [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single]
/-- Fourier inversion identity in `BoolPolyRing ι R`. -/
theorem two_pow_mul_boolCoeff [DecidableEq ι] (G : BoolPolyRing ι R) (v : ι → ZMod 2) :
    (2 : R) ^ Fintype.card ι * boolCoeff G v =
      ∑ u : ι → ZMod 2, boolChar (R := R) u (boolMonomial v) * boolChar (R := R) u G := by
  have hG := eq_sum_boolCoeff_smul_boolMonomial G
  have hexp (u : ι → ZMod 2) : boolChar (R := R) u G =
      ∑ w : ι → ZMod 2, boolCoeff G w * boolChar (R := R) u (boolMonomial w) := by
    nth_rw 1 [hG]; simp [smul_eq_mul]
  simp_rw [hexp, Finset.mul_sum]; rw [Finset.sum_comm]
  have hterm : ∀ w : ι → ZMod 2,
      (∑ u : ι → ZMod 2, boolChar (R := R) u (boolMonomial v) *
          (boolCoeff G w * boolChar (R := R) u (boolMonomial w))) =
        boolCoeff G w * (if v + w = 0 then (2 : R) ^ Fintype.card ι else 0) := fun w ↦ by
    simp_rw [show ∀ u : ι → ZMod 2, boolChar (R := R) u (boolMonomial v) *
        (boolCoeff G w * boolChar (R := R) u (boolMonomial w)) =
        boolCoeff G w * boolChar (R := R) u (boolMonomial (v + w)) from fun u ↦ by
      rw [← mul_left_comm, ← map_mul, boolMonomial_mul_boolMonomial],
      ← Finset.mul_sum, sum_boolChar_boolMonomial]
  simp_rw [hterm, zmod2_add_eq_zero_iff]
  rw [Finset.sum_eq_single v (fun w _ hwv ↦ by simp [hwv.symm])
    (fun hv ↦ absurd (Finset.mem_univ v) hv)]; simp [mul_comm]
end BoolPolyRingEquiv
section ElemSymmBoolPoly
variable (ι R : Type*) [CommRing R] [Fintype ι]
/-- Elementary symmetric Boolean polynomial $E_i = \sum_{\mathrm{wt}(w) = i} X^w$. -/
noncomputable def elemSymmBoolPoly (i : ℕ) : BoolPolyRing ι R :=
  ∑ w ∈ hammingSphere (0 : ι → ZMod 2) i, boolMonomial w
/-- Definitional expansion of `InformationTheory.elemSymmBoolPoly`. -/
theorem elemSymmBoolPoly_def (i : ℕ) :
    elemSymmBoolPoly ι R i = ∑ w ∈ hammingSphere (0 : ι → ZMod 2) i, boolMonomial w := rfl
@[simp] theorem elemSymmBoolPoly_zero : elemSymmBoolPoly ι R 0 = 1 := by simp [elemSymmBoolPoly_def]
end ElemSymmBoolPoly
section CodeGenFunAndElemSymm
variable {ι R : Type*} [CommRing R] [Fintype ι]
/-- The group-ring generating element $\sum_{c \in C} X^c \in \mathfrak{R}_\iota$ of `C`. -/
noncomputable def codeGenFun (C : Set (ι → ZMod 2)) : BoolPolyRing ι R :=
  ∑ c ∈ (Set.toFinite C).toFinset, boolMonomial c
/-- Definitional expansion of `InformationTheory.codeGenFun`. -/
theorem codeGenFun_def (C : Set (ι → ZMod 2)) :
    (codeGenFun C : BoolPolyRing ι R) = ∑ c ∈ (Set.toFinite C).toFinset, boolMonomial c := rfl
@[simp] theorem codeGenFun_empty :
    (codeGenFun (∅ : Set (ι → ZMod 2)) : BoolPolyRing ι R) = 0 := by simp [codeGenFun_def]
/-- Translation of a code multiplies its Boolean generating element by `boolMonomial e`. -/
theorem codeGenFun_translate (e : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    (codeGenFun ((e + ·) '' C) : BoolPolyRing ι R) = boolMonomial e * codeGenFun C := by
  classical rw [codeGenFun_def, codeGenFun_def, Finset.mul_sum]
  have himg : (Set.toFinite ((e + ·) '' C)).toFinset =
      ((Set.toFinite C).toFinset).image (e + ·) := by ext x; simp
  rw [himg, Finset.sum_image (f := fun x ↦ (boolMonomial x : BoolPolyRing ι R)) (g := (e + ·))
    (fun _ _ _ _ h ↦ add_left_cancel h)]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [boolMonomial_add]
/-- Character evaluation of `codeGenFun C`. -/
theorem boolChar_codeGenFun (u : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    boolChar (R := R) u (codeGenFun C) =
      ∑ c ∈ (Set.toFinite C).toFinset, (-1 : R) ^ (dotProduct u c).val := by
  rw [codeGenFun_def, map_sum]; simp_rw [boolChar_boolMonomial]
/-- Character evaluation of a translated code `((e + ·) '' C)`. -/
theorem boolChar_translate (u e : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    boolChar (R := R) u (codeGenFun ((e + ·) '' C)) =
      boolChar (R := R) u (boolMonomial e) * boolChar (R := R) u (codeGenFun C) := by
  rw [codeGenFun_translate, map_mul]
@[simp] theorem boolChar_zero_codeGenFun (C : Set (ι → ZMod 2)) :
    boolChar (R := R) 0 (codeGenFun C) = Nat.card C := by
  rw [boolChar_codeGenFun]; simp [Nat.card_eq_card_finite_toFinset (Set.toFinite C)]

/-- Character evaluation of `elemSymmBoolPoly ι R i` recovers `TauCeti.krawtchouk 2`. -/
theorem boolChar_elemSymmBoolPoly (u : ι → ZMod 2) (i : ℕ) :
    boolChar (R := R) u (elemSymmBoolPoly ι R i) =
      (TauCeti.krawtchouk 2 (Fintype.card ι) i (hammingNorm u) : R) := by
  classical
  have hP_expand :
      (∏ k : ι, (1 + Polynomial.C (Ideal.Quotient.mk (boolPolyIdeal ι R) (MvPolynomial.X k)) *
        Polynomial.X)) = ∑ m ∈ Finset.range (Fintype.card ι + 1),
          Polynomial.C (elemSymmBoolPoly ι R m) * Polynomial.X ^ m := by
    rw [Finset.prod_one_add, sum_powerset_eq_sum_zmod2]
    have hbij : (∑ w : ι → ZMod 2, ∏ k ∈ zmodTwoFunEquivFinset ι w,
          Polynomial.C (Ideal.Quotient.mk (boolPolyIdeal ι R) (MvPolynomial.X k)) * Polynomial.X) =
          ∑ w : ι → ZMod 2, Polynomial.C (boolMonomial w : BoolPolyRing ι R) *
            Polynomial.X ^ hammingNorm w := Finset.sum_congr rfl fun w _ ↦ by
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const,
        zmodTwoFunEquivFinset_card, boolMonomial_def, prod_zmodTwoFunEquivFinset]
    rw [hbij, ← Finset.sum_fiberwise_of_maps_to (g := hammingNorm)
      (t := Finset.range (Fintype.card ι + 1))
      fun _ _ ↦ Finset.mem_range_succ_iff.mpr hammingNorm_le_card_fintype]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfilt : (Finset.univ.filter fun w : ι → ZMod 2 ↦ hammingNorm w = m) =
        hammingSphere (0 : ι → ZMod 2) m := by
      ext w; simp [mem_hammingSphere, hammingDist_zero_left]
    rw [Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2], ← Finset.sum_mul,
      ← map_sum, hfilt, elemSymmBoolPoly_def]
  have hmap := congrArg (Polynomial.map (boolChar (R := R) u : BoolPolyRing ι R →+* R)) hP_expand
  have hLHS : Polynomial.map (boolChar (R := R) u : BoolPolyRing ι R →+* R)
        (∏ k : ι, (1 + Polynomial.C (Ideal.Quotient.mk (boolPolyIdeal ι R) (MvPolynomial.X k)) *
          Polynomial.X)) = (1 + Polynomial.X) ^ (Fintype.card ι - hammingNorm u) *
            (1 - Polynomial.X) ^ hammingNorm u := by
    rw [Polynomial.map_prod, Finset.prod_congr rfl fun k _ ↦ show
        Polynomial.map (boolChar (R := R) u : BoolPolyRing ι R →+* R)
          (1 + Polynomial.C (Ideal.Quotient.mk (boolPolyIdeal ι R) (MvPolynomial.X k)) *
            Polynomial.X) = if u k = 0 then (1 + Polynomial.X : Polynomial R) else 1 - Polynomial.X
        from by
          simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_X, RingHom.coe_coe, boolChar_mk, MvPolynomial.aeval_X]
          rcases zmod2_cases (u k) with h | h <;> simp [h, sub_eq_add_neg]]
    simp_rw [Finset.prod_ite, Finset.prod_const]
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (fun k ↦ u k = 0)
    rw [Finset.card_univ] at hpart
    rw [show (Finset.univ.filter fun k : ι ↦ u k = 0).card = Fintype.card ι - hammingNorm u by
      have : (Finset.univ.filter fun k : ι ↦ ¬ u k = 0).card = hammingNorm u := rfl; omega,
      show (Finset.univ.filter fun k : ι ↦ ¬ u k = 0).card = hammingNorm u from rfl]
  have hRHS : (Polynomial.map (boolChar (R := R) u : BoolPolyRing ι R →+* R)
        (∑ m ∈ Finset.range (Fintype.card ι + 1),
          Polynomial.C (elemSymmBoolPoly ι R m) * Polynomial.X ^ m)).coeff i =
        boolChar (R := R) u (elemSymmBoolPoly ι R i) := by
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow, eq_comm (a := i)]
    rw [Finset.sum_ite_eq']; split_ifs with hi
    · rfl
    · rw [map_zero, elemSymmBoolPoly_def, hammingSphere_eq_empty_of_lt _
        (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hi), Finset.sum_empty, map_zero]
  have hZ : ((1 + Polynomial.X : Polynomial R) ^ (Fintype.card ι - hammingNorm u) *
        (1 - Polynomial.X) ^ hammingNorm u).coeff i =
      (TauCeti.krawtchouk 2 (Fintype.card ι) i (hammingNorm u) : R) := by
    have hmapZ : ((1 + ((2 : ℕ) - 1 : Polynomial ℤ) * Polynomial.X) ^
          (Fintype.card ι - hammingNorm u) * (1 - Polynomial.X) ^ hammingNorm u).map
          (Int.castRingHom R) = (1 + Polynomial.X : Polynomial R) ^
          (Fintype.card ι - hammingNorm u) * (1 - Polynomial.X) ^ hammingNorm u := by
      rw [show (1 + ((2 : ℕ) - 1 : Polynomial ℤ) * Polynomial.X) = 1 + Polynomial.X by norm_num]
      simp [Polynomial.map_pow]
    rw [← hmapZ, Polynomial.coeff_map, TauCeti.coeff_krawtchouk_generating]; rfl
  rw [hLHS] at hmap
  have hcoeff := congrArg (fun q : Polynomial R ↦ q.coeff i) hmap; rw [hRHS, hZ] at hcoeff
  exact hcoeff.symm

/-- Coefficient at `x` of `codeGenFun C * elemSymmBoolPoly ι R k` counts `c ∈ C` at distance `k`
from `x`. -/
theorem boolCoeff_codeGenFun_mul_elemSymmBoolPoly (C : Set (ι → ZMod 2))
    (x : ι → ZMod 2) (k : ℕ) :
    boolCoeff ((codeGenFun C : BoolPolyRing ι R) * elemSymmBoolPoly ι R k) x =
      (((Set.toFinite C).toFinset.filter fun c ↦ hammingDist c x = k).card : R) := by
  classical
  rw [codeGenFun_def, elemSymmBoolPoly_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, boolMonomial_mul_boolMonomial, boolCoeff_sum, boolCoeff_boolMonomial,
    zmod2_add_eq_iff, Finset.sum_ite_eq']
  have hmem : ∀ c : ι → ZMod 2,
      (c + x ∈ hammingSphere (0 : ι → ZMod 2) k) ↔ hammingDist c x = k := fun c ↦ by
    rw [mem_hammingSphere, hammingDist_zero_left, hammingNorm_add_eq_hammingDist]
  simp_rw [hmem, ← Finset.sum_filter]; simp

end CodeGenFunAndElemSymm

/-! ### 2. Nonlinear MacWilliams Transforms, Distance Distribution, and External Distance -/

section WeightTransformAndMacWilliams

private theorem natCard_pos_of_nonempty {ι : Type*} [Finite ι] {C : Set (ι → ZMod 2)}
    (hC : C.Nonempty) : 0 < Nat.card C := by
  rw [Nat.card_eq_card_finite_toFinset (Set.toFinite C), Finset.card_pos]
  obtain ⟨c, hc⟩ := hC; exact ⟨c, (Set.toFinite C).mem_toFinset.mpr hc⟩

variable {ι : Type*} [Fintype ι]

/-- Ring-homomorphism compatibility of `boolChar` evaluated on `codeGenFun C`. -/
theorem map_boolChar_codeGenFun {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (u : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    f (boolChar (R := R) u (codeGenFun C)) = boolChar (R := S) u (codeGenFun C) := by
  rw [boolChar_codeGenFun, boolChar_codeGenFun, map_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by simp
/-- Real-cast compatibility of `boolChar (R := ℚ)` and `boolChar (R := ℝ)` on `codeGenFun C`. -/
@[simp, norm_cast] theorem ratCast_boolChar_codeGenFun (u : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    (boolChar (R := ℚ) u (codeGenFun C) : ℝ) = boolChar (R := ℝ) u (codeGenFun C) :=
  map_boolChar_codeGenFun (Rat.castHom ℝ) u C
/-- MacWilliams weight transform $A'_i(C) = |C|^{-1} \sum_{\mathrm{wt}(u) = i} \chi_u(G_C)$. -/
noncomputable def weightTransform (C : Set (ι → ZMod 2)) (i : ℕ) : ℚ :=
  (Nat.card C : ℚ)⁻¹ *
    ∑ u ∈ hammingSphere (0 : ι → ZMod 2) i, boolChar (R := ℚ) u (codeGenFun C)
/-- Definitional expansion of `InformationTheory.weightTransform`. -/
theorem weightTransform_def (C : Set (ι → ZMod 2)) (i : ℕ) :
    weightTransform C i = (Nat.card C : ℚ)⁻¹ *
      ∑ u ∈ hammingSphere (0 : ι → ZMod 2) i, boolChar (R := ℚ) u (codeGenFun C) := rfl
@[simp] theorem weightTransform_empty (i : ℕ) :
    weightTransform (∅ : Set (ι → ZMod 2)) i = 0 := by simp [weightTransform_def]
/-- The weight transform vanishes above `Fintype.card ι`. -/
theorem weightTransform_eq_zero_of_lt {C : Set (ι → ZMod 2)} {i : ℕ} (hi : Fintype.card ι < i) :
    weightTransform C i = 0 := by simp [weightTransform_def, hammingSphere_eq_empty_of_lt _ hi]
@[simp] theorem weightTransform_zero {C : Set (ι → ZMod 2)} (hC : C.Nonempty) :
    weightTransform C 0 = 1 := by
  have hpos : (Nat.card C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (natCard_pos_of_nonempty hC).ne'
  rw [weightTransform_def, hammingSphere_zero, Finset.sum_singleton, boolChar_zero_codeGenFun,
    inv_mul_cancel₀ hpos]
/-- Krawtchouk expansion $A'_i(C) = |C|^{-1} \sum_{j=0}^n A_j(C) K_i(j)$. -/
theorem weightTransform_eq_sum_krawtchouk (C : Set (ι → ZMod 2)) (i : ℕ) :
    weightTransform C i = (Nat.card C : ℚ)⁻¹ *
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        (C.weightDistribution j : ℚ) * (TauCeti.krawtchouk 2 (Fintype.card ι) i j : ℚ) := by
  rw [weightTransform_def]; congr 1; rw [codeGenFun_def]; simp_rw [map_sum]; rw [Finset.sum_comm]
  have hinner : ∀ c ∈ (Set.toFinite C).toFinset,
      (∑ u ∈ hammingSphere (0 : ι → ZMod 2) i, boolChar (R := ℚ) u (boolMonomial c)) =
        (TauCeti.krawtchouk 2 (Fintype.card ι) i (hammingNorm c) : ℚ) := fun c _ ↦ by
    simp_rw [boolChar_boolMonomial_comm (R := ℚ) _ c, ← map_sum, ← elemSymmBoolPoly_def]
    exact boolChar_elemSymmBoolPoly (R := ℚ) c i
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_fiberwise_of_maps_to (g := hammingNorm)
    (t := Finset.range (Fintype.card ι + 1))
    fun _ _ ↦ Finset.mem_range_succ_iff.mpr hammingNorm_le_card_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2], Finset.sum_const,
    nsmul_eq_mul, Set.weightDistribution_eq_card_filter (Set.toFinite C),
    Finset.filter_congr_decidable]

private noncomputable def homogBivPoly (n : ℕ) (a : ℕ → ℚ) : MvPolynomial (Fin 2) ℚ :=
  ∑ w ∈ Finset.range (n + 1), MvPolynomial.C (a w) * MvPolynomial.X 0 ^ (n - w) *
    MvPolynomial.X 1 ^ w

private theorem aeval_homogBivPoly (n : ℕ) (a : ℕ → ℚ) :
    MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1,
        MvPolynomial.X 0 - MvPolynomial.X 1] (homogBivPoly n a) =
      homogBivPoly n (fun i ↦ ∑ j ∈ Finset.range (n + 1),
        a j * (TauCeti.krawtchouk 2 n i j : ℚ)) := by
  rw [homogBivPoly, map_sum]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      MvPolynomial.aeval ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1,
          MvPolynomial.X 0 - MvPolynomial.X 1]
          (MvPolynomial.C (a j) * MvPolynomial.X 0 ^ (n - j) * MvPolynomial.X 1 ^ j) =
        ∑ i ∈ Finset.range (n + 1),
          MvPolynomial.C (a j * (TauCeti.krawtchouk 2 n i j : ℚ)) *
            MvPolynomial.X 0 ^ (n - i) * MvPolynomial.X 1 ^ i := fun j hj ↦ by
    simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq]
    have hk := Krawtchouk.sum_pow_mul_coeff (1 : MvPolynomial (Fin 2) ℚ) 1 1
      (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X (1 : Fin 2))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    simp only [one_mul] at hk
    have hcongr : (∑ i ∈ Finset.range (n + 1), MvPolynomial.X (0 : Fin 2) ^ (n - i) *
          MvPolynomial.X (1 : Fin 2) ^ i *
            Krawtchouk.coeff (1 : MvPolynomial (Fin 2) ℚ) 1 1 i j n) =
          ∑ i ∈ Finset.range (n + 1), MvPolynomial.C (TauCeti.krawtchouk 2 n i j : ℚ) *
              MvPolynomial.X (0 : Fin 2) ^ (n - i) * MvPolynomial.X (1 : Fin 2) ^ i :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Krawtchouk.coeff_one_one_one_eq_tauCeti_two]; simp only [map_intCast]; ring
    rw [mul_assoc (MvPolynomial.C (a j)), ← hk, hcongr, Finset.mul_sum]; simp_rw [← mul_assoc]
  refine (Finset.sum_congr rfl hterm).trans ?_; rw [Finset.sum_comm, homogBivPoly]
  exact Finset.sum_congr rfl fun i _ ↦ by simp_rw [map_sum, Finset.sum_mul]
private theorem aeval_twice_homogBivPoly (n : ℕ) (a : ℕ → ℚ) :
    MvPolynomial.aeval (![MvPolynomial.X (R := ℚ) (0 : Fin 2) + MvPolynomial.X (R := ℚ) 1,
        MvPolynomial.X (R := ℚ) 0 - MvPolynomial.X (R := ℚ) 1] : Fin 2 → MvPolynomial (Fin 2) ℚ)
        (MvPolynomial.aeval (![MvPolynomial.X (R := ℚ) (0 : Fin 2) + MvPolynomial.X (R := ℚ) 1,
          MvPolynomial.X (R := ℚ) 0 - MvPolynomial.X (R := ℚ) 1] :
            Fin 2 → MvPolynomial (Fin 2) ℚ) (homogBivPoly n a)) =
      (2 : ℚ) ^ n • homogBivPoly n a := by
  let f : Fin 2 → MvPolynomial (Fin 2) ℚ :=
    ![MvPolynomial.X (R := ℚ) (0 : Fin 2) + MvPolynomial.X (R := ℚ) 1,
      MvPolynomial.X (R := ℚ) 0 - MvPolynomial.X (R := ℚ) 1]
  let g : Fin 2 → MvPolynomial (Fin 2) ℚ :=
    ![2 * MvPolynomial.X (R := ℚ) (0 : Fin 2), 2 * MvPolynomial.X (R := ℚ) 1]
  have hcomp : (MvPolynomial.aeval f).comp (MvPolynomial.aeval f) = MvPolynomial.aeval g :=
    MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [f, g] <;> ring
  change (MvPolynomial.aeval f) ((MvPolynomial.aeval f) (homogBivPoly n a)) = _
  rw [← AlgHom.comp_apply, hcomp, homogBivPoly, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw_le : w ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq, mul_pow,
    Algebra.smul_def, map_ofNat, g]
  rw [show MvPolynomial.C (a w) * ((2 : MvPolynomial (Fin 2) ℚ) ^ (n - w) *
      MvPolynomial.X 0 ^ (n - w)) * ((2 : MvPolynomial (Fin 2) ℚ) ^ w *
      MvPolynomial.X 1 ^ w) = (2 : MvPolynomial (Fin 2) ℚ) ^ (n - w + w) *
      (MvPolynomial.C (a w) * MvPolynomial.X 0 ^ (n - w) * MvPolynomial.X 1 ^ w) by
    rw [pow_add]; ring, Nat.sub_add_cancel hw_le]
private theorem coeff_homogBivPoly (n : ℕ) (a : ℕ → ℚ) {d : ℕ} (hd : d ≤ n) :
    (homogBivPoly n a).coeff (Finsupp.single 0 (n - d) + Finsupp.single 1 d) = a d := by
  rw [homogBivPoly, MvPolynomial.coeff_sum]
  have hterm : ∀ w ∈ Finset.range (n + 1),
      (MvPolynomial.C (a w) * MvPolynomial.X 0 ^ (n - w) * MvPolynomial.X 1 ^ w :
        MvPolynomial (Fin 2) ℚ).coeff (Finsupp.single 0 (n - d) + Finsupp.single 1 d) =
        if w = d then a w else 0 := fun w _ ↦ by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, mul_assoc,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    exact if_congr ⟨fun h ↦ by simpa using DFunLike.congr_fun h.symm 1, by rintro rfl; rfl⟩
      rfl rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [Nat.lt_succ_of_le hd]
private theorem homogBivPoly_fwd (n m : ℕ) (a b : ℕ → ℚ)
    (hb : ∀ i, b i = (m : ℚ)⁻¹ *
      ∑ j ∈ Finset.range (n + 1), a j * (TauCeti.krawtchouk 2 n i j : ℚ)) :
    homogBivPoly n b = (m : ℚ)⁻¹ • MvPolynomial.aeval
      ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1, MvPolynomial.X 0 - MvPolynomial.X 1]
      (homogBivPoly n a) := by
  rw [aeval_homogBivPoly, homogBivPoly, homogBivPoly, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hb i, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← mul_assoc, ← map_mul]
private theorem homogBivPoly_inv (n m : ℕ) (hm : m ≠ 0) (P Q : MvPolynomial (Fin 2) ℚ)
    (a : ℕ → ℚ) (hQ : Q = homogBivPoly n a)
    (hPQ : P = (m : ℚ)⁻¹ • MvPolynomial.aeval
      ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1, MvPolynomial.X 0 - MvPolynomial.X 1] Q) :
    Q = ((m : ℚ) / (2 : ℚ) ^ n) • MvPolynomial.aeval
      ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1, MvPolynomial.X 0 - MvPolynomial.X 1] P := by
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h2 : ((2 : ℚ) ^ n) ≠ 0 := by positivity
  rw [hPQ, map_smul, hQ, aeval_twice_homogBivPoly, smul_smul, smul_smul,
    show (m : ℚ) / (2 : ℚ) ^ n * (m : ℚ)⁻¹ * (2 : ℚ) ^ n = 1 by field_simp [hm', h2], one_smul]
private theorem homogBivPoly_coeff_inv (n m : ℕ) (a b : ℕ → ℚ) {k : ℕ} (hk : k ≤ n)
    (h : homogBivPoly n a = ((m : ℚ) / (2 : ℚ) ^ n) • MvPolynomial.aeval
      ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1, MvPolynomial.X 0 - MvPolynomial.X 1]
      (homogBivPoly n b)) :
    a k = ((m : ℚ) / (2 : ℚ) ^ n) *
      ∑ i ∈ Finset.range (n + 1), b i * (TauCeti.krawtchouk 2 n k i : ℚ) := by
  have hc := congrArg (fun P : MvPolynomial (Fin 2) ℚ ↦
    P.coeff (Finsupp.single 0 (n - k) + Finsupp.single 1 k)) h
  rw [coeff_homogBivPoly _ _ hk, MvPolynomial.smul_eq_C_mul, aeval_homogBivPoly,
    MvPolynomial.coeff_C_mul, coeff_homogBivPoly _ _ hk] at hc; exact hc

/-- Homogeneous bivariate MacWilliams weight transform polynomial. -/
noncomputable def weightTransformPoly (C : Set (ι → ZMod 2)) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ Finset.range (Fintype.card ι + 1),
    MvPolynomial.C (weightTransform C i) * MvPolynomial.X 0 ^ (Fintype.card ι - i) *
      MvPolynomial.X 1 ^ i
/-- Definitional expansion of `InformationTheory.weightTransformPoly`. -/
theorem weightTransformPoly_def (C : Set (ι → ZMod 2)) :
    weightTransformPoly C = ∑ i ∈ Finset.range (Fintype.card ι + 1),
      MvPolynomial.C (weightTransform C i) * MvPolynomial.X 0 ^ (Fintype.card ι - i) *
        MvPolynomial.X 1 ^ i := rfl
/-- Univariate MacWilliams weight transform polynomial. -/
noncomputable def weightTransformPolynomial (C : Set (ι → ZMod 2)) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (Fintype.card ι + 1), Polynomial.monomial i (weightTransform C i)
/-- Definitional expansion of `InformationTheory.weightTransformPolynomial`. -/
theorem weightTransformPolynomial_def (C : Set (ι → ZMod 2)) :
    weightTransformPolynomial C =
      ∑ i ∈ Finset.range (Fintype.card ι + 1), Polynomial.monomial i (weightTransform C i) := rfl
@[simp] theorem coeff_weightTransformPolynomial (C : Set (ι → ZMod 2)) (i : ℕ) :
    (weightTransformPolynomial C).coeff i = weightTransform C i := by
  rw [weightTransformPolynomial_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply]; rw [Finset.sum_ite_eq, ite_eq_left_iff]
  intro hi; rw [weightTransform_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using hi)]
/-- Specialization `X₀ = 1, X₁ = X` sends `weightTransformPoly C` to
`weightTransformPolynomial C`. -/
theorem aeval_weightTransformPoly (C : Set (ι → ZMod 2)) :
    MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℚ)] (weightTransformPoly C) =
      weightTransformPolynomial C := by
  simp only [weightTransformPoly_def, weightTransformPolynomial_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [← Polynomial.C_mul_X_pow_eq_monomial]
private theorem map_weightEnumerator_eq_homogBivPoly (C : Set (ι → ZMod 2)) :
    MvPolynomial.map (Int.castRingHom ℚ) C.weightEnumerator =
      homogBivPoly (Fintype.card ι) (fun j ↦ (C.weightDistribution j : ℚ)) := by
  rw [Set.weightEnumerator_def, homogBivPoly, map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by simp
private theorem aeval_intWeightEnumerator_mv (C : Set (ι → ZMod 2))
    (f : Fin 2 → MvPolynomial (Fin 2) ℚ) : MvPolynomial.aeval f C.weightEnumerator =
      MvPolynomial.aeval f (MvPolynomial.map (Int.castRingHom ℚ) C.weightEnumerator) := by
  rw [Set.weightEnumerator_def]; simp
private theorem aeval_intWeightEnumerator_poly (C : Set (ι → ZMod 2)) (f : Fin 2 → Polynomial ℚ) :
    MvPolynomial.aeval f C.weightEnumerator =
      MvPolynomial.aeval f (MvPolynomial.map (Int.castRingHom ℚ) C.weightEnumerator) := by
  rw [Set.weightEnumerator_def]; simp
/-- **Nonlinear bivariate MacWilliams identity (forward form)**. -/
theorem weightTransformPoly_eq (C : Set (ι → ZMod 2)) :
    weightTransformPoly C = (Nat.card C : ℚ)⁻¹ • MvPolynomial.aeval
      ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0 - MvPolynomial.X 1]
      C.weightEnumerator := by
  rw [aeval_intWeightEnumerator_mv, map_weightEnumerator_eq_homogBivPoly, weightTransformPoly_def]
  exact homogBivPoly_fwd (Fintype.card ι) (Nat.card C) _ _ (weightTransform_eq_sum_krawtchouk C)
/-- **Nonlinear bivariate MacWilliams identity (inverse form)**. -/
theorem weightEnumerator_eq_weightTransformPoly (C : Set (ι → ZMod 2)) :
    MvPolynomial.map (Int.castRingHom ℚ) C.weightEnumerator =
      ((Nat.card C : ℚ) / (2 : ℚ) ^ Fintype.card ι) • MvPolynomial.aeval
        ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0 - MvPolynomial.X 1]
        (weightTransformPoly C) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · have hwe : (∅ : Set (ι → ZMod 2)).weightEnumerator = 0 := by
      simp [Set.weightEnumerator_def, Set.weightDistribution_def]
    simp [hwe, weightTransformPoly_def]
  · refine homogBivPoly_inv (Fintype.card ι) (Nat.card C) (natCard_pos_of_nonempty hC).ne'
      (weightTransformPoly C) _ _ (map_weightEnumerator_eq_homogBivPoly C) ?_
    rw [weightTransformPoly_eq, aeval_intWeightEnumerator_mv]
private theorem aeval_one_X_comp_macWilliams_rat (P : MvPolynomial (Fin 2) ℚ) :
    MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℚ)]
        (MvPolynomial.aeval (![MvPolynomial.X (R := ℚ) (0 : Fin 2) + MvPolynomial.X (R := ℚ) 1,
          MvPolynomial.X (R := ℚ) 0 - MvPolynomial.X (R := ℚ) 1] :
            Fin 2 → MvPolynomial (Fin 2) ℚ) P) =
      MvPolynomial.aeval ![1 + (Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] P := by
  have hcomp :
      (MvPolynomial.aeval (![1, (Polynomial.X : Polynomial ℚ)] : Fin 2 → Polynomial ℚ)).comp
        (MvPolynomial.aeval (![MvPolynomial.X (R := ℚ) (0 : Fin 2) + MvPolynomial.X (R := ℚ) 1,
          MvPolynomial.X (R := ℚ) 0 - MvPolynomial.X (R := ℚ) 1] :
            Fin 2 → MvPolynomial (Fin 2) ℚ)) =
        MvPolynomial.aeval (![1 + (Polynomial.X : Polynomial ℚ), 1 - Polynomial.X] :
          Fin 2 → Polynomial ℚ) := MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp
  exact AlgHom.congr_fun hcomp P
/-- **Nonlinear univariate MacWilliams identity (forward form)**. -/
theorem weightTransformPolynomial_eq (C : Set (ι → ZMod 2)) :
    weightTransformPolynomial C = (Nat.card C : ℚ)⁻¹ •
      MvPolynomial.aeval ![1 + (Polynomial.X : Polynomial ℚ), 1 - Polynomial.X]
        C.weightEnumerator := by
  have h := congrArg (MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℚ)])
    (weightTransformPoly_eq C)
  rw [aeval_weightTransformPoly, map_smul, aeval_intWeightEnumerator_mv,
    aeval_one_X_comp_macWilliams_rat, ← aeval_intWeightEnumerator_poly] at h; exact h
/-- **Nonlinear univariate MacWilliams identity (inverse form)**. -/
theorem weightPolynomial_eq_weightTransformPolynomial (C : Set (ι → ZMod 2)) :
    Polynomial.map (Int.castRingHom ℚ) C.weightPolynomial =
      ((Nat.card C : ℚ) / (2 : ℚ) ^ Fintype.card ι) •
        MvPolynomial.aeval ![1 + (Polynomial.X : Polynomial ℚ), 1 - Polynomial.X]
          (weightTransformPoly C) := by
  have h := congrArg (MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℚ)])
    (weightEnumerator_eq_weightTransformPoly C)
  have hLHS : MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℚ)]
      (MvPolynomial.map (Int.castRingHom ℚ) C.weightEnumerator) =
      Polynomial.map (Int.castRingHom ℚ) C.weightPolynomial := by
    rw [← Set.aeval_weightEnumerator C, Set.weightEnumerator_def]
    simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  rwa [hLHS, map_smul, aeval_one_X_comp_macWilliams_rat] at h
/-- Explicit Krawtchouk inversion formula expressing `C.weightDistribution k`. -/
theorem weightDistribution_eq_sum_weightTransform (C : Set (ι → ZMod 2)) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    (C.weightDistribution k : ℚ) = ((Nat.card C : ℚ) / (2 : ℚ) ^ Fintype.card ι) *
      ∑ i ∈ Finset.range (Fintype.card ι + 1),
        weightTransform C i * (TauCeti.krawtchouk 2 (Fintype.card ι) k i : ℚ) :=
  homogBivPoly_coeff_inv (Fintype.card ι) (Nat.card C) _ _ hk (by
    have h := weightEnumerator_eq_weightTransformPoly C
    rwa [map_weightEnumerator_eq_homogBivPoly C, weightTransformPoly_def] at h)
end WeightTransformAndMacWilliams
section DistanceDistribAndTransform
variable {ι : Type*} [Fintype ι]
/-- Distance distribution $B_i(C) =
|C|^{-1} \#\{(x, y) \in C \times C : d_{\mathrm{H}}(x, y) = i\}$. -/
noncomputable def distDistrib (C : Set (ι → ZMod 2)) (i : ℕ) : ℚ :=
  (TauCeti.codeDistCount (Set.toFinite C).toFinset i : ℚ) / (Nat.card C : ℚ)
/-- Definitional expansion of `InformationTheory.distDistrib`. -/
theorem distDistrib_def (C : Set (ι → ZMod 2)) (i : ℕ) :
    distDistrib C i =
      (TauCeti.codeDistCount (Set.toFinite C).toFinset i : ℚ) / (Nat.card C : ℚ) := rfl
theorem distDistrib_nonneg (C : Set (ι → ZMod 2)) (i : ℕ) : 0 ≤ distDistrib C i := by
  rw [distDistrib_def]; positivity
@[simp] theorem distDistrib_zero {C : Set (ι → ZMod 2)} (hC : C.Nonempty) :
    distDistrib C 0 = 1 := by
  have hpos : (Nat.card C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (natCard_pos_of_nonempty hC).ne'
  rw [distDistrib_def, TauCeti.codeDistCount_zero,
    ← Nat.card_eq_card_finite_toFinset (Set.toFinite C), div_self hpos]
/-- The distance distribution vanishes above `Fintype.card ι`. -/
theorem distDistrib_eq_zero_of_lt {C : Set (ι → ZMod 2)} {i : ℕ} (hi : Fintype.card ι < i) :
    distDistrib C i = 0 := by
  rw [distDistrib_def, TauCeti.codeDistCount_def]
  have hempty : ((Set.toFinite C).toFinset ×ˢ (Set.toFinite C).toFinset).filter
      (fun p ↦ hammingDist p.1 p.2 = i) = ∅ := Finset.filter_eq_empty_iff.mpr fun p _ hp ↦
    ((hammingDist_le_card_fintype (x := p.1) (y := p.2)).trans_lt hi).ne hp
  rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
private theorem card_filter_translate_eq (C : Set (ι → ZMod 2)) (c : ι → ZMod 2) (i : ℕ) :
    ((c + ·) '' C).weightDistribution i =
      ((Set.toFinite C).toFinset.filter fun x ↦ hammingDist c x = i).card := by
  have himg : (Set.toFinite ((c + ·) '' C)).toFinset =
      ((Set.toFinite C).toFinset).image (c + ·) := by ext y; simp
  rw [Set.weightDistribution_eq_card_filter (Set.toFinite _), himg, Finset.filter_image,
    Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h)]
  congr 1; ext x; simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact and_congr_right fun _ ↦ by rw [hammingNorm_add_eq_hammingDist]

/-- Average-translate identity for `distDistrib`. -/
theorem distDistrib_eq_avg_translate (C : Set (ι → ZMod 2)) (i : ℕ) :
    distDistrib C i =
      (∑ c ∈ (Set.toFinite C).toFinset, (((c + ·) '' C).weightDistribution i : ℚ)) /
        (Nat.card C : ℚ) := by
  rw [distDistrib_def, TauCeti.codeDistCount_def]; congr 1
  simp_rw [card_filter_translate_eq, Finset.card_filter, Finset.sum_product]
  push_cast; rfl
/-- A binary code `C` is *distance invariant* if every translate `(e + ·) '' C` (`e ∈ C`)
has the same weight distribution as `C`. -/
def IsDistanceInvariant (C : Set (ι → ZMod 2)) : Prop :=
  ∀ e ∈ C, ∀ i, ((e + ·) '' C).weightDistribution i = C.weightDistribution i
/-- Definitional expansion of `InformationTheory.IsDistanceInvariant`. -/
theorem isDistanceInvariant_def (C : Set (ι → ZMod 2)) :
    IsDistanceInvariant C =
      (∀ e ∈ C, ∀ i, ((e + ·) '' C).weightDistribution i = C.weightDistribution i) := rfl
@[simp, grind =] theorem isDistanceInvariant_iff {C : Set (ι → ZMod 2)} :
    IsDistanceInvariant C ↔
      ∀ e ∈ C, ∀ i, ((e + ·) '' C).weightDistribution i = C.weightDistribution i := Iff.rfl
/-- Every additive subgroup of `ι → ZMod 2` is distance invariant. -/
theorem isDistanceInvariant_addSubgroup (C : AddSubgroup (ι → ZMod 2)) :
    IsDistanceInvariant (C : Set (ι → ZMod 2)) := fun e he i ↦ by
  have himg : (e + ·) '' (C : Set (ι → ZMod 2)) = C := by
    ext x; simp only [Set.mem_image, SetLike.mem_coe]
    exact ⟨fun ⟨c, hc, hcx⟩ ↦ hcx ▸ C.add_mem he hc,
      fun hx ↦ ⟨-e + x, C.add_mem (C.neg_mem he) hx, by simp⟩⟩
  rw [himg]
/-- For a distance-invariant code `C`, `distDistrib C i = C.weightDistribution i`. -/
theorem distDistrib_eq_weightDistribution_of_isDistanceInvariant {C : Set (ι → ZMod 2)}
    (hC : IsDistanceInvariant C) (i : ℕ) : distDistrib C i = (C.weightDistribution i : ℚ) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp [distDistrib_def, TauCeti.codeDistCount_def, Set.weightDistribution_def]
  · have hpos : (Nat.card C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (natCard_pos_of_nonempty hne).ne'
    rw [distDistrib_eq_avg_translate]
    rw [Finset.sum_congr rfl fun c hc ↦
        congrArg Nat.cast (hC c ((Set.toFinite C).mem_toFinset.mp hc) i),
      Finset.sum_const, nsmul_eq_mul, ← Nat.card_eq_card_finite_toFinset (Set.toFinite C),
      mul_div_cancel_left₀ _ hpos]
/-- MacWilliams distance transform $B'_i(C) = |C|^{-2} \sum_{\mathrm{wt}(u) = i} \chi_u(G_C)^2$. -/
noncomputable def distTransform (C : Set (ι → ZMod 2)) (i : ℕ) : ℚ :=
  (Nat.card C : ℚ)⁻¹ ^ 2 *
    ∑ u ∈ hammingSphere (0 : ι → ZMod 2) i, (boolChar (R := ℚ) u (codeGenFun C)) ^ 2
/-- Definitional expansion of `InformationTheory.distTransform`. -/
theorem distTransform_def (C : Set (ι → ZMod 2)) (i : ℕ) :
    distTransform C i = (Nat.card C : ℚ)⁻¹ ^ 2 *
      ∑ u ∈ hammingSphere (0 : ι → ZMod 2) i, (boolChar (R := ℚ) u (codeGenFun C)) ^ 2 := rfl
theorem distTransform_nonneg (C : Set (ι → ZMod 2)) (i : ℕ) : 0 ≤ distTransform C i :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
@[simp] theorem distTransform_empty (i : ℕ) :
    distTransform (∅ : Set (ι → ZMod 2)) i = 0 := by simp [distTransform_def]
/-- The distance transform vanishes above `Fintype.card ι`. -/
theorem distTransform_eq_zero_of_lt {C : Set (ι → ZMod 2)} {i : ℕ} (hi : Fintype.card ι < i) :
    distTransform C i = 0 := by simp [distTransform_def, hammingSphere_eq_empty_of_lt _ hi]
@[simp] theorem distTransform_zero {C : Set (ι → ZMod 2)} (hC : C.Nonempty) :
    distTransform C 0 = 1 := by
  have hpos : (Nat.card C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (natCard_pos_of_nonempty hC).ne'
  rw [distTransform_def, hammingSphere_zero, Finset.sum_singleton, boolChar_zero_codeGenFun,
    ← mul_pow, inv_mul_cancel₀ hpos, one_pow]
/-- Krawtchouk expansion $B'_i(C) = |C|^{-1} \sum_{d=0}^n B_d(C) K_i(d)$. -/
theorem distTransform_eq_sum_krawtchouk (C : Set (ι → ZMod 2)) (i : ℕ) :
    distTransform C i = (Nat.card C : ℚ)⁻¹ *
      ∑ d ∈ Finset.range (Fintype.card ι + 1),
        distDistrib C d * (TauCeti.krawtchouk 2 (Fintype.card ι) i d : ℚ) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  · rw [distTransform_def, codeGenFun_def]
    simp_rw [show ∀ u : ι → ZMod 2,
        (boolChar (R := ℚ) u (∑ c ∈ (Set.toFinite C).toFinset, boolMonomial c)) ^ 2 =
          ∑ x ∈ (Set.toFinite C).toFinset, ∑ y ∈ (Set.toFinite C).toFinset,
            boolChar (R := ℚ) u (boolMonomial (x + y)) from fun u ↦ by
      rw [map_sum, sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by rw [← map_mul]; simp]
    rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := hammingSphere (0 : ι → ZMod 2) i)]
    have hinner : ∀ x ∈ (Set.toFinite C).toFinset, ∀ y ∈ (Set.toFinite C).toFinset,
        (∑ u ∈ hammingSphere (0 : ι → ZMod 2) i, boolChar (R := ℚ) u (boolMonomial (x + y))) =
          (TauCeti.krawtchouk 2 (Fintype.card ι) i (hammingDist x y) : ℚ) := fun x _ y _ ↦ by
      simp_rw [boolChar_boolMonomial_comm (R := ℚ) _ (x + y), ← map_sum, ← elemSymmBoolPoly_def]
      rw [boolChar_elemSymmBoolPoly (R := ℚ) (x + y) i, hammingNorm_add_eq_hammingDist]
    rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hinner x hx y hy,
      ← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to
        (g := fun p : (ι → ZMod 2) × (ι → ZMod 2) ↦ hammingDist p.1 p.2)
        (t := Finset.range (Fintype.card ι + 1))
        fun _ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le hammingDist_le_card_fintype)]
    rw [sq, mul_assoc]; congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, nsmul_eq_mul, ← TauCeti.codeDistCount_def, distDistrib_def,
      div_eq_mul_inv]; ring
/-- Expresses `distTransform C i` via `Krawtchouk.dualTransform`. -/
theorem distTransform_eq_dualTransform (C : Set (ι → ZMod 2)) (i : Fin (Fintype.card ι + 1)) :
    distTransform C (i : ℕ) = (Nat.card C : ℚ)⁻¹ *
      Krawtchouk.dualTransform (1 : ℚ) 1 1 (Fintype.card ι) (fun d ↦ distDistrib C (d : ℕ)) i := by
  rw [distTransform_eq_sum_krawtchouk, Krawtchouk.dualTransform_apply, ← Fin.sum_univ_eq_sum_range]
  exact congrArg _ (Finset.sum_congr rfl fun d _ ↦ by
    rw [Krawtchouk.coeff_one_one_one_eq_tauCeti_two, mul_comm])

/-- Homogeneous distance enumerator $D_C(X_0, X_1) = \sum_{d=0}^n B_d(C) X_0^{n - d} X_1^d$. -/
noncomputable def distEnumerator (C : Set (ι → ZMod 2)) : MvPolynomial (Fin 2) ℚ :=
  ∑ d ∈ Finset.range (Fintype.card ι + 1),
    MvPolynomial.C (distDistrib C d) * MvPolynomial.X 0 ^ (Fintype.card ι - d) *
      MvPolynomial.X 1 ^ d
/-- Definitional expansion of `InformationTheory.distEnumerator`. -/
theorem distEnumerator_def (C : Set (ι → ZMod 2)) :
    distEnumerator C = ∑ d ∈ Finset.range (Fintype.card ι + 1),
      MvPolynomial.C (distDistrib C d) * MvPolynomial.X 0 ^ (Fintype.card ι - d) *
        MvPolynomial.X 1 ^ d := rfl
/-- Homogeneous MacWilliams distance-transform polynomial. -/
noncomputable def distTransformPoly (C : Set (ι → ZMod 2)) : MvPolynomial (Fin 2) ℚ :=
  ∑ i ∈ Finset.range (Fintype.card ι + 1),
    MvPolynomial.C (distTransform C i) * MvPolynomial.X 0 ^ (Fintype.card ι - i) *
      MvPolynomial.X 1 ^ i
/-- Definitional expansion of `InformationTheory.distTransformPoly`. -/
theorem distTransformPoly_def (C : Set (ι → ZMod 2)) :
    distTransformPoly C = ∑ i ∈ Finset.range (Fintype.card ι + 1),
      MvPolynomial.C (distTransform C i) * MvPolynomial.X 0 ^ (Fintype.card ι - i) *
        MvPolynomial.X 1 ^ i := rfl
/-- **Nonlinear bivariate MacWilliams distance identity (forward form)**. -/
theorem distTransformPoly_eq (C : Set (ι → ZMod 2)) :
    distTransformPoly C = (Nat.card C : ℚ)⁻¹ •
      MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.X 1,
        MvPolynomial.X 0 - MvPolynomial.X 1] (distEnumerator C) := by
  rw [distTransformPoly_def, distEnumerator_def]
  exact homogBivPoly_fwd (Fintype.card ι) (Nat.card C) _ _ (distTransform_eq_sum_krawtchouk C)
/-- **Nonlinear bivariate MacWilliams distance identity (inverse form)**. -/
theorem distEnumerator_eq_distTransformPoly (C : Set (ι → ZMod 2)) :
    distEnumerator C = ((Nat.card C : ℚ) / (2 : ℚ) ^ Fintype.card ι) •
      MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.X 1,
        MvPolynomial.X 0 - MvPolynomial.X 1] (distTransformPoly C) := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp [distEnumerator_def, distTransformPoly_def, distDistrib_def]
  · exact homogBivPoly_inv (Fintype.card ι) (Nat.card C) (natCard_pos_of_nonempty hC).ne'
      (distTransformPoly C) (distEnumerator C) (distDistrib C) (distEnumerator_def C)
      (distTransformPoly_eq C)
/-- Explicit Krawtchouk inversion formula expressing `distDistrib C d`. -/
theorem distDistrib_eq_sum_krawtchouk (C : Set (ι → ZMod 2)) {d : ℕ} (hd : d ≤ Fintype.card ι) :
    distDistrib C d = ((Nat.card C : ℚ) / (2 : ℚ) ^ Fintype.card ι) *
      ∑ i ∈ Finset.range (Fintype.card ι + 1),
        distTransform C i * (TauCeti.krawtchouk 2 (Fintype.card ι) d i : ℚ) :=
  homogBivPoly_coeff_inv (Fintype.card ι) (Nat.card C) _ _ hd (by
    have h := distEnumerator_eq_distTransformPoly C
    rwa [distEnumerator_def, distTransformPoly_def] at h)
/-- Vanishing characterization of `distTransform C i`. -/
theorem distTransform_eq_zero_iff (C : Set (ι → ZMod 2)) (i : ℕ) :
    distTransform C i = 0 ↔
      ∀ u ∈ hammingSphere (0 : ι → ZMod 2) i, boolChar (R := ℚ) u (codeGenFun C) = 0 := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp
  · have hpos : ((Nat.card C : ℚ)⁻¹ ^ 2) ≠ 0 :=
      pow_ne_zero 2 (inv_ne_zero (Nat.cast_ne_zero.mpr (natCard_pos_of_nonempty hC).ne'))
    rw [distTransform_def, mul_eq_zero, or_iff_right hpos,
      Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ sq_nonneg _]; simp
/-- Vanishing of `distTransform C i` forces vanishing of `weightTransform C i`. -/
theorem weightTransform_eq_zero_of_distTransform_eq_zero {C : Set (ι → ZMod 2)} {i : ℕ}
    (h : distTransform C i = 0) : weightTransform C i = 0 := by
  rw [weightTransform_def, Finset.sum_eq_zero ((distTransform_eq_zero_iff C i).mp h), mul_zero]
/-- Translation invariance of `distTransform`. -/
theorem distTransform_translate (e : ι → ZMod 2) (C : Set (ι → ZMod 2)) (i : ℕ) :
    distTransform ((e + ·) '' C) i = distTransform C i := by
  rw [distTransform_def, distTransform_def,
    Nat.card_congr (Equiv.Set.image (e + ·) C (fun _ _ h ↦ add_left_cancel h)).symm]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [boolChar_translate, mul_pow, boolChar_boolMonomial_sq, one_mul]
/-- External distance $s'(C)$: number of positive indices $i \in \{1, \dots, n\}$ where
`distTransform C i ≠ 0`. -/
noncomputable def externalDist (C : Set (ι → ZMod 2)) : ℕ := by
  classical
  exact ((Finset.range (Fintype.card ι + 1)).filter fun i ↦ i ≠ 0 ∧ distTransform C i ≠ 0).card
/-- Definitional expansion of `InformationTheory.externalDist`. -/
theorem externalDist_def (C : Set (ι → ZMod 2)) :
    externalDist C = ((Finset.range (Fintype.card ι + 1)).filter
      fun i ↦ i ≠ 0 ∧ distTransform C i ≠ 0).card := by
  classical unfold externalDist; congr 1
/-- External distance never exceeds `Fintype.card ι`. -/
theorem externalDist_le (C : Set (ι → ZMod 2)) : externalDist C ≤ Fintype.card ι := by
  classical rw [externalDist_def]
  have hsub : ((Finset.range (Fintype.card ι + 1)).filter
      fun i ↦ i ≠ 0 ∧ distTransform C i ≠ 0) ⊆ Finset.Icc 1 (Fintype.card ι) := fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
  exact (Finset.card_le_card hsub).trans (by simp)
@[simp] theorem externalDist_empty : externalDist (∅ : Set (ι → ZMod 2)) = 0 := by
  simp [externalDist_def]
/-- Translation invariance of `externalDist`. -/
theorem externalDist_translate (e : ι → ZMod 2) (C : Set (ι → ZMod 2)) :
    externalDist ((e + ·) '' C) = externalDist C := by
  classical simp_rw [externalDist_def, distTransform_translate]
end DistanceDistribAndTransform

/-! ### 3. Delsarte–MacWilliams Uniqueness and Covering-Radius Bound -/

section KrawtchoukLagrangeUniqueness

private noncomputable def krawtchoukPoly (N k : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (k + 1),
    Polynomial.C ((-1 : ℚ) ^ i / ((i.factorial : ℚ) * ((k - i).factorial : ℚ))) *
      ((descPochhammer ℚ (k - i)).comp (Polynomial.C (N : ℚ) - Polynomial.X) *
        descPochhammer ℚ i)
private theorem krawtchoukPoly_eval {N k j : ℕ} (hj : j ≤ N) :
    (krawtchoukPoly N k).eval (j : ℚ) = Krawtchouk.coeff (1 : ℚ) 1 1 k j N := by
  rw [krawtchoukPoly, Polynomial.eval_finsetSum, Krawtchouk.coeff_def, one_pow, one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, one_pow, mul_one]
  rw [show (N : ℚ) - (j : ℚ) = ((N - j : ℕ) : ℚ) from (Nat.cast_sub hj).symm,
    Nat.cast_choose_eq_descPochhammer_div ℚ (N - j) (k - i),
    Nat.cast_choose_eq_descPochhammer_div ℚ j i]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))]
private theorem natDegree_C_sub_X (N : ℕ) :
    (Polynomial.C (N : ℚ) - Polynomial.X).natDegree = 1 := by
  rw [show Polynomial.C (N : ℚ) - Polynomial.X = -(Polynomial.X - Polynomial.C (N : ℚ)) by ring,
    Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]
private theorem krawtchoukPoly_natDegree (N k : ℕ) :
    (krawtchoukPoly N k).natDegree = k ∧ (krawtchoukPoly N k).leadingCoeff ≠ 0 := by
  have hdeg_le : (krawtchoukPoly N k).natDegree ≤ k :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ by
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
      rw [Polynomial.natDegree_comp, descPochhammer_natDegree, descPochhammer_natDegree,
        natDegree_C_sub_X, mul_one]; omega
  have hlc_sub : (Polynomial.C (N : ℚ) - Polynomial.X).leadingCoeff = -1 := by
    rw [show Polynomial.C (N : ℚ) - Polynomial.X = -(Polynomial.X - Polynomial.C (N : ℚ)) by ring,
      Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X_sub_C]
  have hcoeff_k : (krawtchoukPoly N k).coeff k = (-2 : ℚ) ^ k / (k.factorial : ℚ) := by
    rw [krawtchoukPoly, Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (Polynomial.C ((-1 : ℚ) ^ i / ((i.factorial : ℚ) * ((k - i).factorial : ℚ))) *
          ((descPochhammer ℚ (k - i)).comp (Polynomial.C (N : ℚ) - Polynomial.X) *
            descPochhammer ℚ i)).coeff k =
          ((-1 : ℚ) ^ k / (k.factorial : ℚ)) * (k.choose i : ℚ) := by
      intro i hi; have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      let p := (descPochhammer ℚ (k - i)).comp (Polynomial.C (N : ℚ) - Polynomial.X)
      let q := descPochhammer ℚ i
      have hp_deg : p.natDegree = k - i := by
        dsimp [p]
        rw [Polynomial.natDegree_comp, descPochhammer_natDegree, natDegree_C_sub_X, mul_one]
      have hp_lc : p.leadingCoeff = (-1 : ℚ) ^ (k - i) := by
        dsimp [p]; rw [Polynomial.leadingCoeff_comp (by rw [natDegree_C_sub_X]; omega),
          (monic_descPochhammer ℚ (k - i)).leadingCoeff, hlc_sub, descPochhammer_natDegree, one_mul]
      have hp_ne : p ≠ 0 := fun hp0 ↦ by
        rw [hp0, Polynomial.leadingCoeff_zero] at hp_lc
        exact pow_ne_zero (k - i) (by norm_num) hp_lc.symm
      have hpq_deg : (p * q).natDegree = k := by
        rw [Polynomial.natDegree_mul hp_ne (monic_descPochhammer ℚ i).ne_zero, hp_deg,
          descPochhammer_natDegree]; omega
      have hpq_coeff : (p * q).coeff k = (-1 : ℚ) ^ (k - i) := by
        have hlc : (p * q).coeff (p * q).natDegree = (p * q).leadingCoeff := rfl
        rw [hpq_deg, Polynomial.leadingCoeff_mul, hp_lc,
          (monic_descPochhammer ℚ i).leadingCoeff, mul_one] at hlc; exact hlc
      rw [Polynomial.coeff_C_mul]; change _ * (p * q).coeff k = _; rw [hpq_coeff]
      have hchoose : (k.factorial : ℚ) =
          (k.choose i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi_le).symm
      have hpow : (-1 : ℚ) ^ i * (-1 : ℚ) ^ (k - i) = (-1 : ℚ) ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hi_le]
      have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hif : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hkif : ((k - i).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
      have hch : (k.choose i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi_le).ne'
      rw [hchoose]; field_simp [hkf, hif, hkif, hch]; rw [← hpow]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℚ)) = (2 : ℚ) ^ k from
        by exact_mod_cast Nat.sum_range_choose k, div_mul_eq_mul_div, ← mul_pow, neg_one_mul]
  have hcoeff_ne : (krawtchoukPoly N k).coeff k ≠ 0 := by
    rw [hcoeff_k]; exact div_ne_zero (pow_ne_zero k (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hdeg : (krawtchoukPoly N k).natDegree = k :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
  exact ⟨hdeg, by rwa [Polynomial.leadingCoeff, hdeg]⟩
private theorem exists_sum_mul_krawtchoukPoly_eq (N s : ℕ) (Q : Polynomial ℚ)
    (hQ : Q.degree < s) :
    ∃ c : ℕ → ℚ, Q = ∑ k ∈ Finset.range s, Polynomial.C (c k) * krawtchoukPoly N k := by
  induction s generalizing Q with
  | zero => exact ⟨0, by simp [Polynomial.degree_eq_bot.mp (by simpa using hQ)]⟩
  | succ s ih =>
    by_cases hlt : Q.degree < s
    · obtain ⟨c, hc⟩ := ih Q hlt; refine ⟨fun k ↦ if k = s then 0 else c k, ?_⟩
      rw [Finset.sum_range_succ]; dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, map_zero, zero_mul, add_zero, hc]
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_range.mp hk).ne]
    · have hQ0 : Q ≠ 0 := fun h ↦ by simp [h] at hlt
      rw [Polynomial.degree_eq_natDegree hQ0, Nat.cast_lt] at hQ hlt
      have hQs : Q.natDegree = s := by omega
      obtain ⟨hPdeg, hPlc⟩ := krawtchoukPoly_natDegree N s
      let α : ℚ := Q.leadingCoeff / (krawtchoukPoly N s).leadingCoeff
      let Q' : Polynomial ℚ := Q - Polynomial.C α * krawtchoukPoly N s
      have hQ'lt : Q'.degree < s := by
        by_cases hQ'0 : Q' = 0
        · simp [hQ'0]
        · rw [Polynomial.degree_eq_natDegree hQ'0, Nat.cast_lt]
          have hle : Q'.natDegree ≤ s := (Polynomial.natDegree_sub_le_of_le (by omega)
            ((Polynomial.natDegree_C_mul_le _ _).trans hPdeg.le)).trans_eq (max_self s)
          have hc0 : Q'.coeff s = 0 := by
            rw [show Q' = Q - Polynomial.C α * krawtchoukPoly N s from rfl,
              Polynomial.coeff_sub, Polynomial.coeff_C_mul,
              show Q.coeff s = Q.leadingCoeff by rw [← hQs, Polynomial.coeff_natDegree],
              show (krawtchoukPoly N s).coeff s = (krawtchoukPoly N s).leadingCoeff by
                conv_rhs => rw [Polynomial.leadingCoeff, hPdeg]]
            dsimp [α]; field_simp [hPlc]; ring
          have hne : Q'.natDegree ≠ s := fun heq ↦ Polynomial.leadingCoeff_ne_zero.mpr hQ'0
            (by rw [Polynomial.leadingCoeff, heq, hc0])
          omega
      obtain ⟨c', hc'⟩ := ih Q' hQ'lt; refine ⟨fun k ↦ if k = s then α else c' k, ?_⟩
      rw [Finset.sum_range_succ]; dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Finset.sum_congr rfl fun k hk ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_range.mp hk).ne], ← hc']
      dsimp [Q']; ring
private theorem eval_sum_krawtchoukPoly_mul {N s : ℕ} (hs : s ≤ N + 1) {Q : Polynomial ℚ}
    {c : ℕ → ℚ} (hc : Q = ∑ k ∈ Finset.range s, Polynomial.C (c k) * krawtchoukPoly N k)
    (b : Fin (N + 1) → ℚ) : (∑ j : Fin (N + 1), Q.eval (j : ℚ) * b j) =
      ∑ k ∈ Finset.range s, c k *
        if hk : k < s then Krawtchouk.dualTransform (1 : ℚ) 1 1 N b ⟨k, hk.trans_le hs⟩
        else 0 := by
  have heval : ∀ m : Fin (N + 1), Q.eval (m : ℚ) =
      ∑ k ∈ Finset.range s, c k * Krawtchouk.coeff (1 : ℚ) 1 1 k (m : ℕ) N := fun m ↦ by
    rw [hc, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_C, krawtchoukPoly_eval (Nat.lt_succ_iff.mp m.isLt)]
  simp_rw [heval, Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_range.mp hk, ↓reduceDIte, Krawtchouk.dualTransform_apply]
  simp_rw [mul_assoc, ← Finset.mul_sum]
/-- **Krawtchouk dual-transform uniqueness via polynomial degree and Lagrange interpolation**. -/
theorem eq_zero_of_dualTransform_eq_zero {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    {a : Fin (N + 1) → ℚ} (ha0 : a 0 = 0)
    (ha_supp : ∀ j : Fin (N + 1), (j : ℕ) ∉ insert 0 S → a j = 0)
    (hdual : ∀ k : Fin (N + 1), (k : ℕ) < S.card →
      Krawtchouk.dualTransform (1 : ℚ) 1 1 N a k = 0) : a = 0 := by
  funext j
  by_cases hjS : (j : ℕ) ∈ S
  · have hS_le : S.card ≤ N := (Finset.card_le_card hS).trans (by simp)
    have hInj : Set.InjOn (fun m : ℕ ↦ (m : ℚ)) S := fun _ _ _ _ hxy ↦ Nat.cast_injective hxy
    let Q : Polynomial ℚ := Lagrange.basis S (fun m : ℕ ↦ (m : ℚ)) (j : ℕ)
    obtain ⟨c, hc⟩ := exists_sum_mul_krawtchoukPoly_eq N S.card Q (by
      rw [Lagrange.degree_basis hInj hjS, Nat.cast_lt]
      exact Nat.pred_lt (Finset.card_ne_zero_of_mem hjS))
    have hsum1 : (∑ m : Fin (N + 1), Q.eval (m : ℚ) * a m) = a j := by
      rw [Finset.sum_eq_single j]
      · simp [Q, Lagrange.eval_basis_self hInj hjS]
      · intro m _ hmj
        by_cases hmS : (m : ℕ) ∈ S
        · rw [Lagrange.eval_basis_of_ne (fun h ↦ hmj (Fin.ext h).symm) hmS, zero_mul]
        · by_cases hm0 : m = 0
          · subst hm0; rw [ha0, mul_zero]
          · rw [ha_supp m (Finset.mem_insert.not.mpr (not_or.mpr
              ⟨fun h ↦ hm0 (Fin.ext h), hmS⟩)), mul_zero]
      · intro hj_mem; exact absurd (Finset.mem_univ j) hj_mem
    have hsum2 : (∑ m : Fin (N + 1), Q.eval (m : ℚ) * a m) = 0 := by
      rw [eval_sum_krawtchoukPoly_mul (hS_le.trans (Nat.le_succ N)) hc a]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_range.mp hk, ↓reduceDIte,
        hdual ⟨k, (Finset.mem_range.mp hk).trans_le (hS_le.trans (Nat.le_succ N))⟩
          (Finset.mem_range.mp hk), mul_zero]
    exact hsum1.symm.trans hsum2
  · by_cases hj0 : j = 0
    · subst hj0; exact ha0
    · exact ha_supp j (Finset.mem_insert.not.mpr (not_or.mpr ⟨fun h ↦ hj0 (Fin.ext h), hjS⟩))
end KrawtchoukLagrangeUniqueness

section UniquenessAndCoveringBound
variable {ι : Type*} [Fintype ι]
private theorem weightDist_eq_dualTransform_weightTransform (C : Set (ι → ZMod 2))
    (k : Fin (Fintype.card ι + 1)) :
    (C.weightDistribution (k : ℕ) : ℚ) = ((Nat.card C : ℚ) / (2 : ℚ) ^ Fintype.card ι) *
      Krawtchouk.dualTransform (1 : ℚ) 1 1 (Fintype.card ι)
        (fun j ↦ weightTransform C (j : ℕ)) k := by
  rw [weightDistribution_eq_sum_weightTransform C (Nat.lt_succ_iff.mp k.isLt),
    Krawtchouk.dualTransform_apply, ← Fin.sum_univ_eq_sum_range]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by
    rw [Krawtchouk.coeff_one_one_one_eq_tauCeti_two, mul_comm])

/-- **Delsarte–MacWilliams uniqueness theorem (general form)**. -/
theorem eq_weightDistribution_of_eq_lt_externalDist {C₁ C₂ : Set (ι → ZMod 2)}
    (hC₁ : C₁.Nonempty) (hC₂ : C₂.Nonempty) (hcard : Nat.card C₁ = Nat.card C₂)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (Fintype.card ι))
    (hsupp₁ : ∀ i ∈ Finset.Icc 1 (Fintype.card ι), distTransform C₁ i ≠ 0 → i ∈ S)
    (hsupp₂ : ∀ i ∈ Finset.Icc 1 (Fintype.card ι), distTransform C₂ i ≠ 0 → i ∈ S)
    (heq : ∀ i < S.card, C₁.weightDistribution i = C₂.weightDistribution i) (i : ℕ) :
    C₁.weightDistribution i = C₂.weightDistribution i := by
  let n : ℕ := Fintype.card ι
  let a : Fin (n + 1) → ℚ := fun j ↦ weightTransform C₁ (j : ℕ) - weightTransform C₂ (j : ℕ)
  have ha0 : a 0 = 0 := by simp [a, weightTransform_zero hC₁, weightTransform_zero hC₂]
  have ha_supp : ∀ j : Fin (n + 1), (j : ℕ) ∉ insert 0 S → a j = 0 := fun j hj ↦ by
    have hj_Icc : (j : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero fun h ↦ hj (Finset.mem_insert.mpr (.inl h)), Nat.lt_succ_iff.mp j.isLt⟩
    have hjS : (j : ℕ) ∉ S := fun h ↦ hj (Finset.mem_insert.mpr (.inr h))
    dsimp [a]
    rw [weightTransform_eq_zero_of_distTransform_eq_zero
        (by_contra fun hne ↦ hjS (hsupp₁ _ hj_Icc hne)),
      weightTransform_eq_zero_of_distTransform_eq_zero
        (by_contra fun hne ↦ hjS (hsupp₂ _ hj_Icc hne)), sub_zero]
  have hpos : (Nat.card C₁ : ℚ) / (2 : ℚ) ^ n ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (natCard_pos_of_nonempty hC₁).ne') (by positivity)
  have hdual : ∀ k : Fin (n + 1), (k : ℕ) < S.card →
      Krawtchouk.dualTransform (1 : ℚ) 1 1 n a k = 0 := fun k hk ↦ by
    have hlin : Krawtchouk.dualTransform (1 : ℚ) 1 1 n a k =
        Krawtchouk.dualTransform (1 : ℚ) 1 1 n (fun j ↦ weightTransform C₁ (j : ℕ)) k -
          Krawtchouk.dualTransform (1 : ℚ) 1 1 n (fun j ↦ weightTransform C₂ (j : ℕ)) k := by
      simp [a, Krawtchouk.dualTransform_apply, mul_sub, Finset.sum_sub_distrib]
    have heqk := congrArg (Nat.cast : ℕ → ℚ) (heq (k : ℕ) hk)
    rw [weightDist_eq_dualTransform_weightTransform C₁ k,
      weightDist_eq_dualTransform_weightTransform C₂ k, hcard] at heqk
    exact (mul_eq_zero.mp (by rw [hlin, mul_sub, hcard, heqk, sub_self] :
      ((Nat.card C₁ : ℚ) / (2 : ℚ) ^ n) *
        Krawtchouk.dualTransform (1 : ℚ) 1 1 n a k = 0)).resolve_left hpos
  have ha_zero := eq_zero_of_dualTransform_eq_zero hS ha0 ha_supp hdual
  have hwt_eq : ∀ j : Fin (n + 1), weightTransform C₁ (j : ℕ) = weightTransform C₂ (j : ℕ) :=
    fun j ↦ sub_eq_zero.mp (congrFun ha_zero j)
  rcases le_or_gt i n with hin | hin
  · have h1 := weightDist_eq_dualTransform_weightTransform C₁ ⟨i, Nat.lt_succ_of_le hin⟩
    have h2 := weightDist_eq_dualTransform_weightTransform C₂ ⟨i, Nat.lt_succ_of_le hin⟩
    rw [hcard, show Krawtchouk.dualTransform (1 : ℚ) 1 1 n (fun j ↦ weightTransform C₁ (j : ℕ))
        ⟨i, Nat.lt_succ_of_le hin⟩ = Krawtchouk.dualTransform (1 : ℚ) 1 1 n
        (fun j ↦ weightTransform C₂ (j : ℕ)) ⟨i, Nat.lt_succ_of_le hin⟩ by
      congr 1; funext j; exact hwt_eq j] at h1
    exact_mod_cast h1.trans h2.symm
  · rw [Set.weightDistribution_eq_zero_of_card_lt hin,
      Set.weightDistribution_eq_zero_of_card_lt hin]
/-- **Delsarte–MacWilliams uniqueness theorem (two-translate form)**. -/
theorem eq_weightDistribution_translate_of_eq_lt_externalDist {C : Set (ι → ZMod 2)}
    (hC : C.Nonempty) (e₁ e₂ : ι → ZMod 2)
    (heq : ∀ i < externalDist C,
      ((e₁ + ·) '' C).weightDistribution i = ((e₂ + ·) '' C).weightDistribution i) (i : ℕ) :
    ((e₁ + ·) '' C).weightDistribution i = ((e₂ + ·) '' C).weightDistribution i := by
  classical
  let S := (Finset.range (Fintype.card ι + 1)).filter fun j ↦ j ≠ 0 ∧ distTransform C j ≠ 0
  have hS : S ⊆ Finset.Icc 1 (Fintype.card ι) := fun j hj ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
  have hsupp : ∀ e : ι → ZMod 2,
      ∀ j ∈ Finset.Icc 1 (Fintype.card ι), distTransform ((e + ·) '' C) j ≠ 0 → j ∈ S := by
    intro e j hj hne; rw [distTransform_translate] at hne
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢
    exact ⟨Nat.lt_succ_of_le hj.2, Nat.ne_of_gt hj.1, hne⟩
  exact eq_weightDistribution_of_eq_lt_externalDist (hC.image _) (hC.image _)
    ((Nat.card_congr (Equiv.Set.image (e₁ + ·) C (fun _ _ h ↦ add_left_cancel h)).symm).trans
      (Nat.card_congr
        (Equiv.Set.image (e₂ + ·) C (fun _ _ h ↦ add_left_cancel h)).symm).symm)
    hS (hsupp e₁) (hsupp e₂) (fun j hj ↦ heq j ((externalDist_def C).symm ▸ hj)) i
/-- **Delsarte–MacWilliams uniqueness theorem (single-translate form)**. -/
theorem translate_weightDistribution_eq_of_eq_lt_externalDist {C : Set (ι → ZMod 2)}
    (hC : C.Nonempty) (e : ι → ZMod 2)
    (heq : ∀ i < externalDist C, ((e + ·) '' C).weightDistribution i = C.weightDistribution i)
    (i : ℕ) : ((e + ·) '' C).weightDistribution i = C.weightDistribution i := by
  have h0 : (0 + ·) '' C = C := by ext x; simp
  have hres := eq_weightDistribution_translate_of_eq_lt_externalDist hC e 0
    (fun j hj ↦ by rw [h0]; exact heq j hj) i; rwa [h0] at hres
/-- **Sufficient condition for distance invariance**: `0 ∈ C` and
`externalDist C ≤ C.hammingMinDist` imply `IsDistanceInvariant C`. -/
theorem isDistanceInvariant_of_hammingMinDist_ge_externalDist {C : Set (ι → ZMod 2)}
    (h0 : 0 ∈ C) (hd : externalDist C ≤ C.hammingMinDist) : IsDistanceInvariant C := by
  intro e he
  refine translate_weightDistribution_eq_of_eq_lt_externalDist ⟨0, h0⟩ e fun i hi ↦ ?_
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · have h0tr : (0 : ι → ZMod 2) ∈ (e + ·) '' C := ⟨e, he, zmod2_add_self e⟩
    rw [Set.weightDistribution_zero h0, Set.weightDistribution_zero h0tr]
  · have hilt : i < C.hammingMinDist := hi.trans_le hd
    have hC_zero : C.weightDistribution i = 0 := by
      by_contra hne
      obtain ⟨c, hc, hwc⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite C)).mp hne
      have hc0 : c ≠ 0 := fun hc0 ↦ by simp [hc0] at hwc; omega
      have hle := Set.hammingMinDist_le_hammingNorm h0 hc hc0; omega
    have heC_zero : ((e + ·) '' C).weightDistribution i = 0 := by
      by_contra hne
      obtain ⟨_, ⟨c, hc, rfl⟩, hwy⟩ :=
        (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hne
      dsimp only at hwy
      have hne_ec : e ≠ c := fun hec ↦ by
        subst hec; rw [zmod2_add_self, hammingNorm_zero] at hwy; omega
      rw [hammingNorm_add_eq_hammingDist] at hwy
      have hle := Set.hammingMinDist_le he hc hne_ec; omega
    rw [heC_zero, hC_zero]
/-- **Delsarte covering-radius bound**: `coveringRadius C ≤ externalDist C` for nonempty `C`. -/
theorem coveringRadius_le_externalDist {C : Set (ι → ZMod 2)} (hC : C.Nonempty) :
    coveringRadius C ≤ externalDist C := by
  classical rw [coveringRadius_le_iff hC]; intro y
  let n : ℕ := Fintype.card ι
  let S : Finset ℕ := (Finset.range (n + 1)).filter fun i ↦ i ≠ 0 ∧ distTransform C i ≠ 0
  have hS : S ⊆ Finset.Icc 1 n := fun i hi ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
  have hScard : S.card = externalDist C := (externalDist_def C).symm
  have hS_le : S.card ≤ n := (Finset.card_le_card hS).trans (by simp)
  let Q : Polynomial ℚ := ∏ i ∈ S, (Polynomial.C (i : ℚ) - Polynomial.X)
  have hQ_deg : Q.degree < (S.card + 1 : ℕ) := by
    have hle : Q.natDegree ≤ S.card := (Polynomial.natDegree_prod_le S _).trans
      (by simpa using Finset.sum_le_sum fun i _ ↦ (natDegree_C_sub_X i).le)
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · rw [Polynomial.degree_eq_natDegree hQ0, Nat.cast_lt]; omega
  obtain ⟨c, hc⟩ := exists_sum_mul_krawtchoukPoly_eq n (S.card + 1) Q hQ_deg
  let C' : Set (ι → ZMod 2) := (y + ·) '' C; have hC' : C'.Nonempty := hC.image _
  have hsum1 : (∑ j : Fin (n + 1), Q.eval (j : ℚ) * weightTransform C' (j : ℕ)) = Q.eval 0 := by
    rw [Finset.sum_eq_single 0]
    · simp [weightTransform_zero hC']
    · intro j _ hj0
      by_cases hjS : (j : ℕ) ∈ S
      · rw [show Q.eval ((j : ℕ) : ℚ) = 0 from by
          dsimp [Q]; rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hjS (by simp), zero_mul]
      · rw [weightTransform_eq_zero_of_distTransform_eq_zero (by
          rw [distTransform_translate]; exact by_contra fun hne ↦ hjS (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr j.isLt, fun h ↦ hj0 (Fin.ext h), hne⟩)), mul_zero]
    · intro h0; exact absurd (Finset.mem_univ (0 : Fin (n + 1))) h0
  have hQ0_ne : Q.eval 0 ≠ 0 := by
    dsimp [Q]; rw [Polynomial.eval_prod]; simp only [Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, sub_zero, Finset.prod_ne_zero_iff]
    intro i hi; exact Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp (hS hi)).1; omega)
  have hsum2 : (∑ j : Fin (n + 1), Q.eval (j : ℚ) * weightTransform C' (j : ℕ)) =
      ((2 : ℚ) ^ n / (Nat.card C' : ℚ)) *
        ∑ k ∈ Finset.range (S.card + 1), c k * (C'.weightDistribution k : ℚ) := by
    rw [eval_sum_krawtchoukPoly_mul (Nat.add_le_add_right hS_le 1) hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hwd := weightDist_eq_dualTransform_weightTransform C'
      ⟨k, (Finset.mem_range.mp hk).trans_le (Nat.add_le_add_right hS_le 1)⟩
    dsimp only [n] at hwd ⊢; simp only [Finset.mem_range.mp hk, ↓reduceDIte, hwd]
    have hpos : (Nat.card C' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (natCard_pos_of_nonempty hC').ne'
    have h2 : ((2 : ℚ) ^ Fintype.card ι) ≠ 0 := by positivity
    field_simp [hpos, h2]
  have hex_ne : ∃ k ∈ Finset.range (S.card + 1), C'.weightDistribution k ≠ 0 := by
    by_contra h_all; push Not at h_all
    have hzero : (∑ k ∈ Finset.range (S.card + 1), c k * (C'.weightDistribution k : ℚ)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [h_all k hk, Nat.cast_zero, mul_zero]
    rw [hzero, mul_zero] at hsum2; exact hQ0_ne (hsum1.symm.trans hsum2)
  obtain ⟨k, hk_mem, hk_ne⟩ := hex_ne
  obtain ⟨_, ⟨x, hx, rfl⟩, hwk⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite C')).mp hk_ne
  rw [hammingNorm_add_eq_hammingDist, hammingDist_comm] at hwk
  exact ⟨x, hx, mem_hammingBall.mpr
    (hwk.le.trans (hScard ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)))⟩
end UniquenessAndCoveringBound

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `Fin 3 → ZMod 2` -/

section ConcreteWitnesses

private theorem krawtchouk_two_three_eval (i d : Fin 4) :
    (TauCeti.krawtchouk 2 3 i.val d.val : ℚ) =
      ![![(1 : ℚ), 1, 1, 1], ![3, 1, -1, -3], ![3, -1, -1, 3], ![1, -1, 1, -1]] i d := by
  fin_cases i <;> fin_cases d <;> simp [TauCeti.krawtchouk_def, Finset.sum_range_succ, Nat.choose]
private theorem distTransform_fin_three_of_codeDistCount {C : Set (Fin 3 → ZMod 2)}
    {S : Finset (Fin 3 → ZMod 2)} (hfin : (Set.toFinite C).toFinset = S) {m : ℕ}
    (hcard : Nat.card C = m) (v : Fin 4 → ℕ)
    (hdd : ∀ d : Fin 4, TauCeti.codeDistCount S d.val = v d) (i : Fin 4) :
    distTransform C i.val = (m : ℚ)⁻¹ * ∑ d : Fin 4, ((v d : ℚ) / (m : ℚ)) *
      ![![(1 : ℚ), 1, 1, 1], ![3, 1, -1, -3], ![3, -1, -1, 3], ![1, -1, 1, -1]] i d := by
  rw [distTransform_eq_sum_krawtchouk, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range, hcard]
  congr 1; exact Finset.sum_congr rfl fun d _ ↦ by
    rw [distDistrib_def, hfin, hcard, hdd d, krawtchouk_two_three_eval]
private theorem externalDist_eq_one_of_three {C : Set (Fin 3 → ZMod 2)}
    (h1 : distTransform C 1 = 0) (h2 : distTransform C 2 = 0) (h3 : distTransform C 3 ≠ 0) :
    externalDist C = 1 := by
  classical rw [externalDist_def, Fintype.card_fin]
  have hfilt : ((Finset.range 4).filter fun i ↦ i ≠ 0 ∧ distTransform C i ≠ 0) = {3} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    refine ⟨fun ⟨hi4, hi0, hne⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨by omega, by omega, h3⟩⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact absurd rfl hi0
    · exact absurd h1 hne
    · exact absurd h2 hne
    · rfl
  rw [hfilt, Finset.card_singleton]
private theorem distTransform_fin_three_4_0_12_0 {C : Set (Fin 3 → ZMod 2)}
    {S : Finset (Fin 3 → ZMod 2)} (hfin : (Set.toFinite C).toFinset = S)
    (hcard : Nat.card C = 4) (hdd : ∀ d : Fin 4, TauCeti.codeDistCount S d.val =
        (![4, 0, 12, 0] d)) :
    distTransform C 1 = 0 ∧ distTransform C 2 = 0 ∧ distTransform C 3 = 1 ∧ externalDist C = 1 := by
  have hdt := distTransform_fin_three_of_codeDistCount hfin hcard ![4, 0, 12, 0] hdd
  have h1 : distTransform C 1 = 0 := by have h := hdt 1; norm_num [Fin.sum_univ_four] at h; exact h
  have h2 : distTransform C 2 = 0 := by have h := hdt 2; norm_num [Fin.sum_univ_four] at h; exact h
  have h3 : distTransform C 3 = 1 := by have h := hdt 3; norm_num [Fin.sum_univ_four] at h; exact h
  exact ⟨h1, h2, h3, externalDist_eq_one_of_three h1 h2 (by rw [h3]; norm_num)⟩
/-- **Positive nonlinear witness on `Fin 3 → ZMod 2`**: the odd-weight code
`{100, 010, 001, 111}`. -/
theorem witness_oddWeightCode_fin_three :
    let C : Set (Fin 3 → ZMod 2) := {x | hammingNorm x % 2 = 1}
    C.Nonempty ∧ (0 : Fin 3 → ZMod 2) ∉ C ∧ Nat.card C = 4 ∧
      distTransform C 1 = 0 ∧ distTransform C 2 = 0 ∧ distTransform C 3 = 1 ∧
      externalDist C = 1 ∧ coveringRadius C ≤ externalDist C := by
  let C : Set (Fin 3 → ZMod 2) := {x | hammingNorm x % 2 = 1}
  let S : Finset (Fin 3 → ZMod 2) := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1]}
  have hfin : (Set.toFinite C).toFinset = S := by
    classical ext x; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, C, S,
      Finset.mem_insert, Finset.mem_singleton]; revert x; decide
  have hcard : Nat.card C = 4 := by
    rw [Nat.card_eq_card_finite_toFinset (Set.toFinite C), hfin]; decide
  have hne : C.Nonempty := ⟨![1, 1, 1], by
    change hammingNorm (![1, 1, 1] : Fin 3 → ZMod 2) % 2 = 1; decide⟩
  obtain ⟨h1, h2, h3, hext⟩ := distTransform_fin_three_4_0_12_0 hfin hcard (by decide)
  exact ⟨hne, by change ¬(hammingNorm (0 : Fin 3 → ZMod 2) % 2 = 1); decide,
    hcard, h1, h2, h3, hext, coveringRadius_le_externalDist hne⟩
/-- **Negative sharpness witness on `Fin 3 → ZMod 2`**: the 3-element nonlinear code
`{(0,0,0), (1,0,0), (0,1,1)}` is not distance invariant and has `hammingMinDist < externalDist`. -/
theorem witness_nonDistInvCode_fin_three :
    let e0 : Fin 3 → ZMod 2 := Pi.single 0 1
    let e12 : Fin 3 → ZMod 2 := Pi.single 1 1 + Pi.single 2 1
    let C : Set (Fin 3 → ZMod 2) := {0, e0, e12}
    0 ∈ C ∧ Nat.card C = 3 ∧ C.hammingMinDist = 1 ∧ externalDist C = 3 ∧
      ¬ IsDistanceInvariant C ∧ distDistrib C 2 ≠ (C.weightDistribution 2 : ℚ) ∧
      coveringRadius C ≤ externalDist C := by
  let e0 : Fin 3 → ZMod 2 := Pi.single 0 1
  let e12 : Fin 3 → ZMod 2 := Pi.single 1 1 + Pi.single 2 1
  let C : Set (Fin 3 → ZMod 2) := {0, e0, e12}; let S : Finset (Fin 3 → ZMod 2) := {0, e0, e12}
  have h0 : (0 : Fin 3 → ZMod 2) ∈ C := by simp [C]
  have hfin : (Set.toFinite C).toFinset = S := by classical ext x; simp [C, S]
  have hcard : Nat.card C = 3 := by
    rw [Nat.card_eq_card_finite_toFinset (Set.toFinite C), hfin]; decide
  have hmin : C.hammingMinDist = 1 := by
    have hle := (Set.hammingMinDist_le h0 (by simp [C])
      (by decide : (0 : Fin 3 → ZMod 2) ≠ e0)).trans_eq
      (by decide : hammingDist (0 : Fin 3 → ZMod 2) e0 = 1)
    have hge := Set.hammingMinDist_pos_iff.mpr ⟨0, h0, e0, by simp [C], by decide⟩; omega
  have hdd : ∀ d : Fin 4, TauCeti.codeDistCount S d.val = (![3, 2, 2, 2] d) := by decide
  have hdt := distTransform_fin_three_of_codeDistCount hfin hcard ![3, 2, 2, 2] hdd
  have h1 : distTransform C 1 = 1 / 3 := by
    have h := hdt 1; norm_num [Fin.sum_univ_four] at h; exact h
  have h2 : distTransform C 2 = 11 / 9 := by
    have h := hdt 2; norm_num [Fin.sum_univ_four] at h; exact h
  have h3 : distTransform C 3 = 1 / 9 := by
    have h := hdt 3; norm_num [Fin.sum_univ_four] at h; exact h
  have hext : externalDist C = 3 := by
    classical rw [externalDist_def, Fintype.card_fin]
    have hfilt : ((Finset.range 4).filter
        fun i ↦ i ≠ 0 ∧ distTransform C i ≠ 0) = {1, 2, 3} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hi4, hi0, _⟩ ↦ by omega, ?_⟩
      rintro (rfl | rfl | rfl)
      · exact ⟨by omega, by omega, by rw [h1]; norm_num⟩
      · exact ⟨by omega, by omega, by rw [h2]; norm_num⟩
      · exact ⟨by omega, by omega, by rw [h3]; norm_num⟩
    rw [hfilt]; decide
  have hwd2 : C.weightDistribution 2 = 1 := by
    rw [Set.weightDistribution_eq_card_filter (Set.toFinite C), hfin]; decide
  have htr_wd2 : ((e0 + ·) '' C).weightDistribution 2 = 0 := by
    rw [card_filter_translate_eq, hfin]; decide
  have hnot : ¬ IsDistanceInvariant C := fun hinv ↦ by
    have h := hinv e0 (by simp [C]) 2; rw [htr_wd2, hwd2] at h; omega
  have hdd2 : distDistrib C 2 = 2 / 3 := by
    rw [distDistrib_def, hfin, hcard, hdd ⟨2, by omega⟩]; norm_num
  exact ⟨h0, hcard, hmin, hext, hnot, by rw [hdd2, hwd2]; norm_num,
    coveringRadius_le_externalDist ⟨0, h0⟩⟩
/-- **Active sufficiency witness on `Fin 3 → ZMod 2`**: the `[3, 2, 2]_2` single-parity-check code
satisfies `externalDist C = 1 ≤ 2 = C.hammingMinDist`. -/
theorem witness_singleParityCheckCode_externalDist_fin_three :
    let C : Set (Fin 3 → ZMod 2) := (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2))
    0 ∈ C ∧ externalDist C = 1 ∧ C.hammingMinDist = 2 ∧
      IsDistanceInvariant C ∧ distDistrib C 2 = (C.weightDistribution 2 : ℚ) := by
  let C : Set (Fin 3 → ZMod 2) := (singleParityCheckCode (ZMod 2) (Fin 3) : Set (Fin 3 → ZMod 2))
  let S : Finset (Fin 3 → ZMod 2) := {![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]}
  have h0 : (0 : Fin 3 → ZMod 2) ∈ C := (singleParityCheckCode (ZMod 2) (Fin 3)).zero_mem
  have hfin : (Set.toFinite C).toFinset = S := by
    classical ext x; simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, mem_singleParityCheckCode,
      C, S, Finset.mem_insert, Finset.mem_singleton]; revert x; decide
  have hcard : Nat.card C = 4 := by
    change Nat.card (singleParityCheckCode (ZMod 2) (Fin 3)) = 4
    rw [natCard_singleParityCheckCode]; simp
  obtain ⟨_, _, _, hext⟩ := distTransform_fin_three_4_0_12_0 hfin hcard (by decide)
  have hmin : C.hammingMinDist = 2 := by
    have hxS0 : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ C := by
      rw [← (Set.toFinite C).mem_toFinset, hfin]; decide
    have hle := (Set.hammingMinDist_le_hammingNorm h0 hxS0
      (by decide : (![1, 1, 0] : Fin 3 → ZMod 2) ≠ 0)).trans_eq
      (by decide : hammingNorm (![1, 1, 0] : Fin 3 → ZMod 2) = 2)
    have hge : 2 ≤ C.hammingMinDist := by
      rw [Set.le_hammingMinDist_iff ⟨0, h0, ![1, 1, 0], hxS0, by decide⟩]
      intro x hx y hy hxy
      have hxS : x ∈ S := hfin ▸ (Set.toFinite C).mem_toFinset.mpr hx
      have hyS : y ∈ S := hfin ▸ (Set.toFinite C).mem_toFinset.mpr hy
      clear hx hy; revert x y hxS hyS hxy; decide
    omega
  have hinv := isDistanceInvariant_of_hammingMinDist_ge_externalDist h0 (by omega)
  exact ⟨h0, hext, hmin, hinv, distDistrib_eq_weightDistribution_of_isDistanceInvariant hinv 2⟩
end ConcreteWitnesses
end InformationTheory
