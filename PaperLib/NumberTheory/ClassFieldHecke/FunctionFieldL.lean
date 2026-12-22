module

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldEuler
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldReciprocity

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Function-Field Hecke $L$-Functions: Artin Factorization, Weil RH, and Rosen's Theorem

This module completes the analytic and arithmetic theory of complete Hecke $L$-functions
$\Lambda(s, \xi)$ for unitary idelic Hecke characters $\xi : \mathbb{A}_K^\times \to^* \mathbb{T}$
on a geometric global function field $K/\mathbb{F}_q$:

1. **Finite-order geometric reduction** (`exists_finOrder_mul_normTwist_ideleDegree_one`):
   every idelic Hecke character $\xi$ factors as $\xi = \xi_1 \cdot \xi_{\mathrm{norm}}$ where
   $\xi_1$ has finite order and $\ker \xi_1$ is open of finite index, contains $K^\times$, and
   contains a degree-$1$ idele.
2. **Artin factorization and Weil Riemann Hypothesis** (`heckeCompleteLRecipPoly`,
   `heckeCompleteLPoly_eq_prod_roots`, `norm_root_heckeCompleteLRecipPoly_eq_sqrt`):
   applying global function-field class field theory
   (`functionField_reciprocity_and_chebotarev_corollaries`) to $H = \ker \xi_1$ produces a
   geometric abelian Galois extension $L/K$ whose zeta polynomial factorizes over the characters of
   $\mathrm{Gal}(L/K)$. Combining the Weil Riemann Hypothesis for $L/\mathbb{F}_q$
   (`norm_root_zetaRecipPoly_eq_sqrt`) with the exact leading-coefficient norm
   $|a_N(\xi_1)| = q^{N/2}$ forces every reciprocal root $\alpha$ of
   $\Lambda_{\mathrm{poly}}(u, \xi)$ to satisfy $|\alpha| = q^{1/2}$.
3. **Functional equation and Rosen's theorem** (`heckeCompleteLPoly_functional_equation`,
   `heckeCompleteL_functional_equation`, `heckeCompleteL_re_eq_half_of_eq_zero`,
   `heckeCompleteL_rosen`):
   deduces $\Lambda(s, \xi) = W(\xi) q^{N(1/2 - s)} \Lambda(1 - s, \overline{\xi})$ with
   $|W(\xi)| = 1$ and $N = 2g - 2 + \deg \mathfrak{m}(\xi)$, and proves that all zeros of
   $\Lambda(s, \xi)$ lie on the critical line $\mathrm{Re}(s) = 1/2$.

## Main declarations

* `TauCeti.FunctionField.exists_finOrder_mul_normTwist_ideleDegree_one`
* `TauCeti.FunctionField.heckeCompleteLRecipPoly`,
  `TauCeti.FunctionField.heckeCompleteLRecipPoly_monic_and_degree`,
  `TauCeti.FunctionField.heckeCompleteLPoly_eq_prod_roots`
* `TauCeti.FunctionField.norm_root_heckeCompleteLRecipPoly_eq_sqrt`
* `TauCeti.FunctionField.coeff_heckeCompleteLPoly_inv`,
  `TauCeti.FunctionField.heckeCompleteLPoly_functional_equation`,
  `TauCeti.FunctionField.heckeCompleteL_functional_equation`
* `TauCeti.FunctionField.heckeCompleteL_re_eq_half_of_eq_zero`,
  `TauCeti.FunctionField.heckeCompleteL_rosen`
-/

@[expose] public section

open TauCeti Filter Topology
open scoped BigOperators

namespace TauCeti.FunctionField

/-! ### 1. Finite-order geometric reduction and Artin divisibility -/

section ArtinFactorization

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]

/-- Every idelic Hecke character on a geometric global function field $K/\mathbb{F}_q$ factors as
$\xi = \xi_1 \cdot \xi_{\mathrm{norm}}$ where $\xi_1$ is a finite-order idelic Hecke character
whose kernel is open, of finite index, contains $K^\times$, and contains a degree-$1$ idele. -/
theorem exists_finOrder_mul_normTwist_ideleDegree_one (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) :
    ∃ (ξ₁ : FunctionFieldIdeleGroup Fq K →* Circle) (t : ℝ)
      (z₀ : FunctionFieldIdeleGroup Fq K),
      IsIdelicHeckeChar hK ξ₁ ∧
      (∃ n : ℕ, 0 < n ∧ ∀ x, ξ₁ x ^ n = 1) ∧
      ξ = ξ₁ * normTwistChar Fq K t ∧
      IsOpen (ξ₁.ker : Set (FunctionFieldIdeleGroup Fq K)) ∧
      ξ₁.ker.FiniteIndex ∧
      (functionFieldPrincipalIdeleHom hK).range ≤ ξ₁.ker ∧
      z₀ ∈ ξ₁.ker ∧ ideleDegree z₀ = 1 := by
  obtain ⟨ξ₀, t₀, hξ₀, ⟨n, hn, hξ₀_pow⟩, hξ_eq, hopen₀, _, _⟩ :=
    exists_finOrder_mul_normTwist Fq K hK hξ
  obtain ⟨z₀, hz₀_deg⟩ :=
    (functionField_reciprocity_and_chebotarev_corollaries.{_, _, 0}).2.2.2.2.2.2.2.1 hK hex
  have hlog0 : Real.log (Nat.card Fq) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast Finite.one_lt_card (α := Fq))).ne'
  let t₁ : ℝ := -(Complex.arg (ξ₀ z₀ : ℂ)) / Real.log (Nat.card Fq)
  have ht₁_z₀ : normTwistChar Fq K t₁ z₀ = ξ₀ z₀ := Circle.ext (by
    rw [normTwistChar_apply, hz₀_deg, Circle.coe_exp,
      show -(t₁ * Real.log (Nat.card Fq) * ((1 : ℤ) : ℝ)) = Complex.arg (ξ₀ z₀ : ℂ) by
        dsimp only [t₁]; push_cast; field_simp [hlog0]]
    simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (ξ₀ z₀ : ℂ))
  let ξ₁ : FunctionFieldIdeleGroup Fq K →* Circle := ξ₀ * (normTwistChar Fq K t₁)⁻¹
  have hnt_z₀_pow : ∀ x : FunctionFieldIdeleGroup Fq K,
      normTwistChar Fq K t₁ x = (ξ₀ z₀) ^ ideleDegree x := fun x ↦ by
    rw [← ht₁_z₀, ← map_zpow, normTwistChar_apply, normTwistChar_apply, ideleDegree_zpow,
      hz₀_deg, mul_one]
  have hξ₁_hecke : IsIdelicHeckeChar hK ξ₁ :=
    ⟨hξ₀.continuous.mul (isIdelicHeckeChar_normTwistChar Fq K hK t₁).continuous.inv,
     fun α ↦ by
       change ξ₀ (functionFieldPrincipalIdeleHom hK α) *
         (normTwistChar Fq K t₁ (functionFieldPrincipalIdeleHom hK α))⁻¹ = 1
       rw [hξ₀.map_principal, (isIdelicHeckeChar_normTwistChar Fq K hK t₁).map_principal,
         inv_one, mul_one]⟩
  have hξ₁_pow : ∀ x, ξ₁ x ^ n = 1 := fun x ↦ by
    change (ξ₀ x * (normTwistChar Fq K t₁ x)⁻¹) ^ n = 1
    have hpow_nt : normTwistChar Fq K t₁ x ^ n = 1 := by
      rw [hnt_z₀_pow x, ← zpow_natCast, ← zpow_mul, mul_comm (ideleDegree x) (n : ℤ),
        zpow_mul, zpow_natCast, hξ₀_pow z₀, one_zpow]
    rw [mul_pow, inv_pow, hξ₀_pow x, hpow_nt, inv_one, one_mul]
  have hξ_fac : ξ = ξ₁ * normTwistChar Fq K (t₀ + t₁) := MonoidHom.ext fun x ↦ by
    have hadd : normTwistChar Fq K (t₀ + t₁) x =
        normTwistChar Fq K t₀ x * normTwistChar Fq K t₁ x := by
      simp only [normTwistChar_apply, ← Circle.exp_add]; congr 1; ring
    change ξ x = (ξ₀ x * (normTwistChar Fq K t₁ x)⁻¹) * normTwistChar Fq K (t₀ + t₁) x
    rw [hξ_eq, MonoidHom.mul_apply, hadd, mul_comm (normTwistChar Fq K t₀ x), ← mul_assoc,
      mul_assoc (ξ₀ x), inv_mul_cancel, mul_one]
  have hopen₁ : IsOpen (ξ₁.ker : Set (FunctionFieldIdeleGroup Fq K)) := by
    let U_set : Set (FunctionFieldIdeleGroup Fq K) :=
      (ξ₀.ker : Set (FunctionFieldIdeleGroup Fq K)) ∩
        {y : FunctionFieldIdeleGroup Fq K |
          (∀ P ∈ (∅ : Finset (Place Fq K)), let _ := isNonarchimedeanLocalField_completion hK P
            ideleCoordUnit P y ∈ unitFiltration P.Completion 0) ∧
          (∀ P, y.val P ∈ P.completionPlace.integers ∧ y⁻¹.val P ∈ P.completionPlace.integers)}
    have hU_open : IsOpen U_set :=
      hopen₀.inter (isOpen_ideleCongruenceSubgroup hK ∅ (fun _ ↦ 0))
    have hU_nhds : U_set ∈ 𝓝 (1 : FunctionFieldIdeleGroup Fq K) :=
      hU_open.mem_nhds ⟨one_mem _, fun _ h ↦ absurd h (Finset.notMem_empty _),
        fun _ ↦ ⟨one_mem _, one_mem _⟩⟩
    refine Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset hU_nhds fun x ⟨hx0, hxU⟩ ↦ ?_)
    change ξ₀ x * (normTwistChar Fq K t₁ x)⁻¹ = 1
    have hx0' : ξ₀ x = 1 := hx0
    have hdeg0 : ideleDegree x = 0 := by
      rw [ideleDegree_def]
      exact finsum_eq_zero_of_forall_eq_zero fun P ↦ by
        rw [ord_eq_zero_of_idele_mem_integers (hxU.2 P).1 (hxU.2 P).2, mul_zero]
    rw [hx0', hnt_z₀_pow x, hdeg0, zpow_zero, inv_one, one_mul]
  have hfin₁ : ξ₁.ker.FiniteIndex := by
    have _ : Finite ξ₁.range := by
      let rootsN := {z : Circle // z ^ n = 1}
      have _ : Finite rootsN := by
        let f : rootsN → {z : ℂ // z ∈ (Polynomial.X ^ n - 1 : Polynomial ℂ).roots} := fun z ↦
          ⟨(z.val : ℂ), (Polynomial.mem_roots
            (by simpa using Polynomial.X_pow_sub_C_ne_zero hn (1 : ℂ))).mpr (by
              simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
                Polynomial.eval_X, Polynomial.eval_one, ← Circle.coe_pow, z.property,
                    Circle.coe_one,
                sub_self])⟩
        exact Finite.of_injective f fun a b h ↦
          Subtype.ext (Circle.ext (congrArg (fun x ↦ x.val) h))
      exact Finite.of_injective (fun y : ξ₁.range ↦ (⟨y.val, by
        obtain ⟨x, hx⟩ := y.property; rw [← hx]; exact hξ₁_pow x⟩ : rootsN)) fun a b h ↦
          Subtype.ext (congrArg (fun r : rootsN ↦ r.val) h)
    have _ : Finite (FunctionFieldIdeleGroup Fq K ⧸ ξ₁.ker) :=
      Finite.of_equiv ξ₁.range (QuotientGroup.quotientKerEquivRange ξ₁).symm.toEquiv
    exact Subgroup.finiteIndex_of_finite_quotient
  have hprin₁ : (functionFieldPrincipalIdeleHom hK).range ≤ ξ₁.ker := by
    rintro _ ⟨α, rfl⟩; rw [MonoidHom.mem_ker]; exact hξ₁_hecke.map_principal α
  have hz₀_ker : z₀ ∈ ξ₁.ker := by
    rw [MonoidHom.mem_ker]
    change ξ₀ z₀ * (normTwistChar Fq K t₁ z₀)⁻¹ = 1
    rw [ht₁_z₀, mul_inv_cancel]
  exact ⟨ξ₁, t₀ + t₁, z₀, hξ₁_hecke, ⟨n, hn, hξ₁_pow⟩, hξ_fac, hopen₁, hfin₁, hprin₁,
    hz₀_ker, hz₀_deg⟩

end ArtinFactorization

section ArtinDivisibility

/-- Order and fiber cardinality for an unramified local Artin symbol in a finite Galois extension
$L/K$ of function fields. -/
private lemma orderOf_and_fiber_card_of_hasUnramifiedPlaceArtinSymbol {Fq K L : Type*}
    [Field Fq] [Fintype Fq] [Field K] [Algebra Fq K] [Field L]
    [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L] [FiniteDimensional K L] [IsGalois K L]
    (hK : IsFunctionField Fq K) {P : Place Fq K} {σ : L ≃ₐ[K] L}
    (hArt : HasUnramifiedPlaceArtinSymbol Fq K L P σ) :
    ({Q : Place Fq L | Q.restrict Fq K = P}).ncard =
        Fintype.card (L ≃ₐ[K] L) / orderOf σ ∧
      ∀ Q : Place Fq L, Q.restrict Fq K = P → Q.degree = P.degree * orderOf σ := by
  have hL : IsFunctionField Fq L := hK.finite_extension
  obtain ⟨hPunram, Q₀, hQ₀, hσD, hfrob⟩ :=
    (hasUnramifiedPlaceArtinSymbol_iff_residueAut_eq_frobenius hK P σ).mp hArt
  have _ : FiniteDimensional Fq (Q₀.restrict Fq K).ResidueField :=
    hQ₀ ▸ P.finiteDimensional_residueField hK
  have _ : FiniteDimensional Fq Q₀.ResidueField := Q₀.finiteDimensional_residueField hL
  have _ : Finite (Q₀.restrict Fq K).ResidueField := Module.finite_of_finite Fq
  have _ : Finite Q₀.ResidueField := Module.finite_of_finite Fq
  let _ : Fintype (Q₀.restrict Fq K).ResidueField := Fintype.ofFinite _
  have _ : Algebra.IsSeparable (Q₀.restrict Fq K).ResidueField Q₀.ResidueField :=
    hPunram.isSeparable hQ₀
  have hinertia : Nat.card (Q₀.integers.inertiaSubgroup K) = 1 := by
    rw [Place.card_inertiaSubgroup K Q₀, hPunram.ramificationIdx_eq_one hQ₀]
  have hinj : Function.Injective (Place.residueAut K Q₀) := by
    rw [← MonoidHom.ker_eq_bot_iff, Place.ker_residueAut]
    ext g; simp only [Subgroup.mem_bot]
    refine ⟨fun hg ↦ ?_, fun hg ↦ hg ▸ Subgroup.one_mem _⟩
    exact congrArg Subtype.val ((Nat.card_eq_one_iff_unique.mp hinertia).1.elim ⟨g, hg⟩ 1)
  have hord_sub : orderOf (⟨σ, hσD⟩ : Q₀.integers.decompositionSubgroup K) =
      Q₀.relativeDegree Fq K := by
    rw [← orderOf_injective (Place.residueAut K Q₀) hinj ⟨σ, hσD⟩, hfrob,
      FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, Place.relativeDegree_def]
  have hord_eq : orderOf σ = Q₀.relativeDegree Fq K :=
    (Subgroup.orderOf_coe ⟨σ, hσD⟩).trans hord_sub
  have hram1 : Place.ramificationIdx K Q₀ = 1 := hPunram.ramificationIdx_eq_one hQ₀
  have hfund : ({Q : Place Fq L | Q.restrict Fq K = P}).ncard * orderOf σ =
      Fintype.card (L ≃ₐ[K] L) := by
    have h := Place.ncard_mul_ramificationIdx_mul_relativeDegree_eq_finrank (k := Fq) (F := K) Q₀
    rw [hQ₀, hram1, one_mul, ← hord_eq, ← IsGalois.card_aut_eq_finrank K L,
      Nat.card_eq_fintype_card] at h
    exact h
  have hord_pos : 0 < orderOf σ := by
    rw [hord_eq]; exact lt_of_lt_of_le Nat.zero_lt_one (Place.one_le_relativeDegree Fq K Q₀)
  refine ⟨Nat.eq_div_of_mul_eq_left hord_pos.ne' hfund, fun Q hQ ↦ ?_⟩
  rw [Place.degree_eq_degree_restrict_mul_relativeDegree (k := Fq) (F := K) (P' := Q), hQ]
  have hrel : Q.relativeDegree Fq K = Q₀.relativeDegree Fq K :=
    Place.relativeDegree_eq_of_restrict_eq (k := Fq) (F := K) (hQ.trans hQ₀.symm)
  rw [hrel, hord_eq]

private lemma finite_placesAbove_finset {Fq K L : Type*} [Field Fq] [Field K] [Algebra Fq K]
    [Field L] [Algebra Fq L] [Algebra K L] [IsScalarTower Fq K L] [FiniteDimensional K L]
    (S : Finset (Place Fq K)) :
    {Q : Place Fq L | Q.restrict Fq K ∈ S}.Finite := by
  have hEq : {Q : Place Fq L | Q.restrict Fq K ∈ S} =
      ⋃ P ∈ (S : Set (Place Fq K)), {Q : Place Fq L | Q.restrict Fq K = P} := by
    ext Q; simp
  rw [hEq]
  exact S.finite_toSet.biUnion fun P _ ↦ Place.finite_setOf_restrict_eq (k' := Fq) (F' := L) Fq K P

/-- **Artin divisibility for finite-order Hecke $L$-polynomials**: for every non-norm-twist
finite-order idelic Hecke character $\xi_1$ whose kernel contains a degree-$1$ idele, there exists
a geometric finite abelian Galois extension $L/K$ and a finite set $S_L$ of places of $L$ such that
$\Lambda_{\mathrm{poly}}(u, \xi_1)$ divides $L_L(u) \prod_{Q \in S_L} (1 - u^{\deg Q})$ in
$\mathbb{C}[u]$. -/
private lemma heckeCompleteLPoly_dvd_zetaPolynomial_mul.{u, v} {Fq : Type u} {K : Type v}
    [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ₁ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ₁ : IsIdelicHeckeChar hK ξ₁) (hnot : ¬ IsNormTwist Fq K ξ₁)
    (hopen : IsOpen (ξ₁.ker : Set (FunctionFieldIdeleGroup Fq K)))
    (hfin : ξ₁.ker.FiniteIndex)
    (hprin : (functionFieldPrincipalIdeleHom hK).range ≤ ξ₁.ker)
    {z₀ : FunctionFieldIdeleGroup Fq K} (hz₀_ker : z₀ ∈ ξ₁.ker) (hz₀_deg : ideleDegree z₀ = 1) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra Fq L) (_ : Algebra K L)
      (_ : IsScalarTower Fq K L) (_ : FiniteDimensional K L) (_ : IsIntegrallyClosedIn Fq L)
      (SL : Finset (Place Fq L)),
      heckeCompleteLPoly hK ξ₁ ∣
        ((zetaPolynomial Fq L).map (Int.castRingHom ℂ)) *
          ∏ Q ∈ SL, (1 - Polynomial.X ^ Q.degree) := by
  classical
  let _ : Fintype Fq := Fintype.ofFinite Fq
  obtain ⟨L, _, _, _, _, _, _, _, θ, hexL, hθ⟩ :=
    (functionField_reciprocity_and_chebotarev_corollaries.{u, v, 0}).2.1 hK ξ₁.ker hopen
      hfin hprin ⟨z₀, hz₀_ker, hz₀_deg⟩
  have hL : IsFunctionField Fq L := hK.finite_extension
  -- Pass to `Abelianization (L ≃ₐ[K] L)` so we have a canonical `CommGroup` instance!
  let G := Group.Abelianization (L ≃ₐ[K] L)
  let _ : CommGroup (L ≃ₐ[K] L) := { mul_comm := mul_comm' }
  let eAb : (L ≃ₐ[K] L) ≃* G := Group.Abelianization.equivOfComm (H := L ≃ₐ[K] L)
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  let θG : FunctionFieldIdeleGroup Fq K →* G := eAb.toMonoidHom.comp θ
  obtain ⟨S, hS⟩ := exists_finset_ker_basicOpen_of_continuous hξ₁.continuous
  have hS_unram : ∀ P ∉ S, localUnitIdeleSubgroup P ≤ ξ₁.ker := by
    intro P hPS z hz
    obtain ⟨u, hu, rfl⟩ := mem_localUnitIdeleSubgroup_iff.mp hz
    rw [MonoidHom.mem_ker]
    refine hS (ofPlaceCompletionUnits P u)
      (fun Q hQ ↦ ofPlaceCompletionUnits_val_of_ne (by rintro rfl; exact hPS hQ) u) (fun Q _ ↦ ?_)
    by_cases hQP : Q = P
    · subst hQP
      rw [ofPlaceCompletionUnits_val_same,
        show ((ofPlaceCompletionUnits Q u)⁻¹.val Q) = ((u⁻¹ : Q.Completionˣ) : Q.Completion) by
          rw [← map_inv]; exact ofPlaceCompletionUnits_val_same Q u⁻¹]
      exact ⟨hu.1, hu.2⟩
    · rw [ofPlaceCompletionUnits_val_of_ne hQP,
        show ((ofPlaceCompletionUnits P u)⁻¹.val Q) = 1 by
          rw [← map_inv]; exact ofPlaceCompletionUnits_val_of_ne hQP u⁻¹]
      exact ⟨one_mem _, one_mem _⟩
  let SL : Finset (Place Fq L) :=
    (finite_placesAbove_finset (Fq := Fq) (K := K) (L := L) S).toFinset
  let toCircle (χ : G →* ℂˣ) : G →* Circle :=
    { toFun := fun g ↦ ⟨(χ g : ℂ), mem_sphere_zero_iff_norm.mpr (norm_char_eq_one χ g)⟩
      map_one' := Circle.ext (by simp)
      map_mul' := fun a b ↦ Circle.ext (by
        change ((χ (a * b) : ℂˣ) : ℂ) = (χ a : ℂ) * (χ b : ℂ)
        simp) }
  let ξc (χ : G →* ℂˣ) : FunctionFieldIdeleGroup Fq K →* Circle := (toCircle χ).comp θG
  have hξc_hecke (χ : G →* ℂˣ) : IsIdelicHeckeChar hK (ξc χ) := by
    have hker_le : ξ₁.ker ≤ (ξc χ).ker := fun x hx ↦ by
      rw [MonoidHom.mem_ker] at hx ⊢
      have hxθ : θ x = 1 := MonoidHom.mem_ker.mp (hθ.ker_eq.symm ▸ hx)
      change toCircle χ (eAb (θ x)) = 1; rw [hxθ, map_one, map_one]
    have hopen_c : IsOpen ((ξc χ).ker : Set (FunctionFieldIdeleGroup Fq K)) :=
      Subgroup.isOpen_mono hker_le hopen
    have hcont : Continuous (ξc χ) := continuous_of_continuousAt_one (ξc χ) (by
      rw [ContinuousAt, map_one, Filter.tendsto_def]
      intro U hU
      exact Filter.mem_of_superset (hopen_c.mem_nhds (one_mem (ξc χ).ker)) fun x hx ↦ by
        change ξc χ x ∈ U
        rw [MonoidHom.mem_ker.mp hx]; exact mem_of_mem_nhds hU)
    exact ⟨hcont, fun α ↦ MonoidHom.mem_ker.mp (hker_le (hprin ⟨α, rfl⟩))⟩
  have hξc_not_nt (χ : G →* ℂˣ) (hχ : χ ≠ 1) : ¬ IsNormTwist Fq K (ξc χ) := by
    rintro ⟨t, ht⟩
    have hz : normTwistChar Fq K t z₀ = 1 := by
      rw [← ht]; change toCircle χ (eAb (θ z₀)) = 1
      have hz₀_θ : θ z₀ = 1 := MonoidHom.mem_ker.mp (hθ.ker_eq.symm ▸ hz₀_ker)
      rw [hz₀_θ, map_one, map_one]
    have htriv : normTwistChar Fq K t = 1 := MonoidHom.ext fun x ↦ by
      have hx : normTwistChar Fq K t x = (normTwistChar Fq K t z₀) ^ ideleDegree x := by
        rw [← map_zpow, normTwistChar_apply, normTwistChar_apply, ideleDegree_zpow, hz₀_deg,
          mul_one]
      rw [hx, hz, one_zpow]; rfl
    rw [htriv] at ht
    apply hχ; refine MonoidHom.ext fun g ↦ ?_
    obtain ⟨x, hx⟩ := hθ.surjective (eAb.symm g)
    have hx' : θG x = g := by change eAb (θ x) = g; rw [hx, eAb.apply_symm_apply]
    have h1 := congrArg (fun f : FunctionFieldIdeleGroup Fq K →* Circle ↦ (f x : ℂ)) ht
    change ((χ (θG x) : ℂˣ) : ℂ) = 1 at h1
    rw [hx'] at h1; exact Units.ext h1
  have hξc_place (χ : G →* ℂˣ) {P : Place Fq K} (hPS : P ∉ S) :
      heckePlaceValue hK (ξc χ) P =
        let _ := isNonarchimedeanLocalField_completion hK P
        ((χ (θG (ofPlaceCompletionUnits P
          (exists_isUniformizer P.Completion).choose)) : ℂˣ) : ℂ) := by
    have hunr : localConductorExp hK (ξc χ) P = 0 := by
      rw [← isUnramifiedAt_def, isUnramifiedAt_iff hK (hξc_hecke χ).continuous P]
      let _ := isNonarchimedeanLocalField_completion hK P
      dsimp only; rw [le_iff_mem_imp_mem]; intro u hu
      have hmem : ofPlaceCompletionUnits P u ∈ localUnitIdeleSubgroup P := by
        have h0 := (mem_unitFiltration_zero_completion_iff_ord_eq_zero P).mp hu
        refine ⟨u, ⟨P.completionPlace.mem_integers_iff_ord_nonneg.mpr (by
            simp only [Units.coeHom_apply]; omega),
          P.completionPlace.mem_integers_iff_ord_nonneg.mpr (by
            simp only [Units.coeHom_apply, Units.val_inv_eq_inv_val, P.completionPlace.ord_inv]
            omega)⟩, rfl⟩
      have hθ1 : θ (ofPlaceCompletionUnits P u) = 1 :=
        MonoidHom.mem_ker.mp (hθ.ker_eq.symm ▸ hS_unram P hPS hmem)
      rw [MonoidHom.mem_ker, localComponent_apply]
      change toCircle χ (eAb (θ (ofPlaceCompletionUnits P u))) = 1; rw [hθ1, map_one, map_one]
    rw [heckePlaceValue_def, ite_eq_left hunr]; rfl
  -- Pointwise polynomial identity on `[0, q⁻¹)`.
  have hpoly_eval : ∀ t : ℝ, 0 ≤ t → (Nat.card Fq : ℝ) * t < 1 →
      (((zetaPolynomial Fq K).map (Int.castRingHom ℂ)).eval (t : ℂ) *
        ∏ P ∈ S, (1 - (t : ℂ) ^ P.degree)) *
      (∏ χ ∈ Finset.univ.erase (1 : G →* ℂˣ),
        ((heckeCompleteLPoly hK (ξc χ)).eval (t : ℂ) *
          ∏ P ∈ S, (1 - heckePlaceValue hK (ξc χ) P * (t : ℂ) ^ P.degree))) =
      ((zetaPolynomial Fq L).map (Int.castRingHom ℂ)).eval (t : ℂ) *
        ∏ Q ∈ SL, (1 - (t : ℂ) ^ Q.degree) := by
    intro t ht0 htq
    let TLabove (M : ℕ) : Finset (Place Fq L) :=
      (finite_placesAbove_finset (Fq := Fq) (K := K) (L := L) (placesAwayLe hK S M)).toFinset
    have hfin_eq (M : ℕ) :
        (∏ χ : G →* ℂˣ, ∏ P ∈ placesAwayLe hK S M,
          ((1 : ℂ) - heckePlaceValue hK (ξc χ) P * (t : ℂ) ^ P.degree)⁻¹) =
        ∏ Q ∈ TLabove M, ((1 : ℂ) - (t : ℂ) ^ Q.degree)⁻¹ := by
      rw [Finset.prod_comm]
      have hgroup : (∏ Q ∈ TLabove M, ((1 : ℂ) - (t : ℂ) ^ Q.degree)⁻¹) =
          ∏ P ∈ placesAwayLe hK S M,
            ∏ Q ∈ (TLabove M).filter (fun Q ↦ Q.restrict Fq K = P),
              ((1 : ℂ) - (t : ℂ) ^ Q.degree)⁻¹ :=
        (Finset.prod_fiberwise_of_maps_to (fun Q hQ ↦ by simpa [TLabove] using hQ) _).symm
      rw [hgroup]
      refine Finset.prod_congr rfl fun P hP ↦ ?_
      have hPS : P ∉ S := ((mem_placesAwayLe_iff hK S M P).mp hP).2
      let _ := isNonarchimedeanLocalField_completion hK P
      let ϖ := (exists_isUniformizer P.Completion).choose
      have hϖ_ord : P.completionPlace.ord (ϖ : P.Completion) = 1 := by
        have hu := (isUniformizer_def ϖ).mp (exists_isUniformizer P.Completion).choose_spec
        rw [← toAdd_normalizedValuation_completion, hu, toAdd_ofAdd]
      let σP : L ≃ₐ[K] L := θ (ofPlaceCompletionUnits P ϖ)
      let gP : G := θG (ofPlaceCompletionUnits P ϖ)
      have hord_gP : orderOf gP = orderOf σP := eAb.orderOf_eq σP
      have hcard_G : Fintype.card G = Fintype.card (L ≃ₐ[K] L) :=
        Fintype.card_congr eAb.symm.toEquiv
      have hArt : HasUnramifiedPlaceArtinSymbol Fq K L P σP :=
        hθ.hasUnramifiedPlaceArtinSymbol (hS_unram P hPS) hϖ_ord
      obtain ⟨hcard_fib, hdeg_fib⟩ :=
        orderOf_and_fiber_card_of_hasUnramifiedPlaceArtinSymbol hK hArt
      have hLHS : (∏ χ : G →* ℂˣ,
            ((1 : ℂ) - heckePlaceValue hK (ξc χ) P * (t : ℂ) ^ P.degree)⁻¹) =
          ((1 - ((t : ℂ) ^ P.degree) ^ orderOf σP) ^
            (Fintype.card (L ≃ₐ[K] L) / orderOf σP))⁻¹ := by
        rw [Finset.prod_inv_distrib]
        congr 1
        have hrew : (∏ χ : G →* ℂˣ, (1 - heckePlaceValue hK (ξc χ) P * (t : ℂ) ^ P.degree)) =
            ∏ χ : G →* ℂˣ, (1 - ((χ gP : ℂˣ) : ℂ) * (t : ℂ) ^ P.degree) :=
          Finset.prod_congr rfl fun χ _ ↦ by rw [hξc_place χ hPS]
        rw [hrew, prod_char_one_sub gP ((t : ℂ) ^ P.degree), hord_gP, hcard_G]
      have hfib_eq : (TLabove M).filter (fun Q ↦ Q.restrict Fq K = P) =
          (Place.finite_setOf_restrict_eq (k' := Fq) (F' := L) Fq K P).toFinset := by
        ext Q
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, TLabove, Set.mem_ofPred_eq]
        exact ⟨fun hQ ↦ hQ.2, fun hQ ↦ ⟨hQ.symm ▸ hP, hQ⟩⟩
      rw [hLHS, hfib_eq, ← inv_pow, ← pow_mul]
      have hconst : ∀ Q ∈ (Place.finite_setOf_restrict_eq (k' := Fq) (F' := L) Fq K P).toFinset,
          ((1 : ℂ) - (t : ℂ) ^ Q.degree)⁻¹ =
            ((1 : ℂ) - (t : ℂ) ^ (P.degree * orderOf σP))⁻¹ := fun Q hQ ↦ by
        rw [hdeg_fib Q ((Set.Finite.mem_toFinset _).mp hQ)]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        ← Set.ncard_eq_toFinset_card _ (Place.finite_setOf_restrict_eq _ _ _), hcard_fib]
    have htriv_L (Q : Place Fq L) :
        heckePlaceValue hL (1 : FunctionFieldIdeleGroup Fq L →* Circle) Q = 1 := by
      have h0 : localConductorExp hL (1 : FunctionFieldIdeleGroup Fq L →* Circle) Q = 0 := by
        rw [← isUnramifiedAt_def, isUnramifiedAt_iff hL continuous_const Q]
        let _ := isNonarchimedeanLocalField_completion hL Q
        dsimp only; rw [le_iff_mem_imp_mem]; intro u _; simp [localComponent_apply]
      rw [heckePlaceValue_def, ite_eq_left h0]; simp
    have htriv_Ldiv (D : Divisor Fq L) :
        heckeDivisorValue hL (1 : FunctionFieldIdeleGroup Fq L →* Circle) D = 1 := by
      rw [heckeDivisorValue_def]; exact Finset.prod_eq_one fun Q _ ↦ by rw [htriv_L Q, one_pow]
    have hlim_L : Tendsto (fun M : ℕ ↦ ∏ Q ∈ TLabove M, ((1 : ℂ) - (t : ℂ) ^ Q.degree)⁻¹)
        atTop (nhds (∑' D : effAway SL, (t : ℂ) ^ (Divisor.degree D.val.val).toNat)) := by
      have h1 := tendsto_heckeEulerProd_of_contains_placesAwayLe hL 1 SL TLabove
        (fun M ↦ Finset.disjoint_left.mpr fun Q hQ hQSL ↦ by
          have h1 : Q.restrict Fq K ∈ placesAwayLe hK S M := by simpa [TLabove] using hQ
          have h2 : Q.restrict Fq K ∈ S := by simpa [SL] using hQSL
          exact ((mem_placesAwayLe_iff hK S M _).mp h1).2 h2)
        (fun M Q hQ ↦ by
          rw [mem_placesAwayLe_iff] at hQ
          rw [Set.Finite.mem_toFinset]
          change Q.restrict Fq K ∈ placesAwayLe hK S M
          rw [mem_placesAwayLe_iff]
          have hdeg_le : (Q.restrict Fq K).degree ≤ Q.degree := by
            rw [Place.degree_eq_degree_restrict_mul_relativeDegree (k := Fq) (F := K) (P' := Q)]
            exact Nat.le_mul_of_pos_right _
              (lt_of_lt_of_le Nat.zero_lt_one (Place.one_le_relativeDegree Fq K Q))
          exact ⟨hdeg_le.trans hQ.1, fun hPS ↦ hQ.2 ((Set.Finite.mem_toFinset _).mpr hPS)⟩)
        ht0 htq
      simpa only [htriv_L, one_mul, htriv_Ldiv] using h1
    have hlim_LHS : Tendsto (fun M : ℕ ↦ ∏ χ : G →* ℂˣ, ∏ P ∈ placesAwayLe hK S M,
        ((1 : ℂ) - heckePlaceValue hK (ξc χ) P * (t : ℂ) ^ P.degree)⁻¹)
        atTop (nhds (∏ χ : G →* ℂˣ, ∑' D : effAway S,
          heckeDivisorValue hK (ξc χ) D.val.val * (t : ℂ) ^ (Divisor.degree D.val.val).toNat)) :=
      tendsto_finsetProd _ fun χ _ ↦ tendsto_heckeEulerProd_away hK (ξc χ) S ht0 htq
    have htsum_prod_eq : (∏ χ : G →* ℂˣ, ∑' D : effAway S,
          heckeDivisorValue hK (ξc χ) D.val.val * (t : ℂ) ^ (Divisor.degree D.val.val).toNat) =
        ∑' D : effAway SL, (t : ℂ) ^ (Divisor.degree D.val.val).toNat :=
      tendsto_nhds_unique hlim_LHS (hlim_L.congr fun M ↦ (hfin_eq M).symm)
    have h1_eq : ξc (1 : G →* ℂˣ) = 1 := MonoidHom.ext fun _ ↦ Circle.ext rfl
    have htriv_divK (D : Divisor Fq K) :
        heckeDivisorValue hK (1 : FunctionFieldIdeleGroup Fq K →* Circle) D = 1 := by
      rw [heckeDivisorValue_def]
      exact Finset.prod_eq_one fun P _ ↦ by
        have h0 : localConductorExp hK (1 : FunctionFieldIdeleGroup Fq K →* Circle) P = 0 := by
          rw [← isUnramifiedAt_def, isUnramifiedAt_iff hK continuous_const P]
          let _ := isNonarchimedeanLocalField_completion hK P
          dsimp only; rw [le_iff_mem_imp_mem]; intro u _; simp [localComponent_apply]
        rw [heckePlaceValue_def, ite_eq_left h0]; simp
    have hsplit : (∑' D : effAway S, (t : ℂ) ^ (Divisor.degree D.val.val).toNat) *
        (∏ χ ∈ Finset.univ.erase (1 : G →* ℂˣ),
          ((heckeCompleteLPoly hK (ξc χ)).eval (t : ℂ) *
            ∏ P ∈ S, (1 - heckePlaceValue hK (ξc χ) P * (t : ℂ) ^ P.degree))) =
        ∑' D : effAway SL, (t : ℂ) ^ (Divisor.degree D.val.val).toNat := by
      rw [← htsum_prod_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : G →* ℂˣ))]
      congr 1
      · simp_rw [h1_eq, htriv_divK, one_mul]
      · refine Finset.prod_congr rfl fun χ hχ ↦ ?_
        exact (tsum_effAway_eq_eval_heckeCompleteLPoly_mul hK hex (hξc_hecke χ)
          (hξc_not_nt χ (Finset.ne_of_mem_erase hχ)) S ht0 htq).symm
    have hmul := congrArg (· * ((1 - (t : ℂ)) * (1 - (Nat.card Fq : ℂ) * (t : ℂ)))) hsplit
    rw [mul_right_comm, tsum_effAway_one_eq_zetaPolynomial_eval hK hex S ht0 htq,
      tsum_effAway_one_eq_zetaPolynomial_eval hL hexL SL ht0 htq] at hmul
    exact hmul
  let P_lhs : Polynomial ℂ :=
    (((zetaPolynomial Fq K).map (Int.castRingHom ℂ)) * ∏ P ∈ S, (1 - Polynomial.X ^ P.degree)) *
    ∏ χ ∈ Finset.univ.erase (1 : G →* ℂˣ),
      (heckeCompleteLPoly hK (ξc χ) *
        ∏ P ∈ S, (1 - Polynomial.C (heckePlaceValue hK (ξc χ) P) * Polynomial.X ^ P.degree))
  let P_rhs : Polynomial ℂ :=
    ((zetaPolynomial Fq L).map (Int.castRingHom ℂ)) * ∏ Q ∈ SL, (1 - Polynomial.X ^ Q.degree)
  have hpoly_eq : P_lhs = P_rhs := by
    refine Polynomial.eq_of_infinite_eval_eq P_lhs P_rhs ?_
    have hinf : (Set.Ioo (0 : ℝ) ((Nat.card Fq : ℝ)⁻¹)).Infinite :=
      Set.Ioo_infinite (inv_pos.mpr (by exact_mod_cast Nat.card_pos (α := Fq)))
    refine (hinf.image (Complex.ofReal_injective.injOn)).mono ?_
    rintro _ ⟨t, ⟨ht0, htq⟩, rfl⟩
    have htq' : (Nat.card Fq : ℝ) * t < 1 := by
      have hqpos : (0 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast Nat.card_pos (α := Fq)
      calc (Nat.card Fq : ℝ) * t
          < (Nat.card Fq : ℝ) * (Nat.card Fq : ℝ)⁻¹ := mul_lt_mul_of_pos_left htq hqpos
        _ = 1 := mul_inv_cancel₀ hqpos.ne'
    change P_lhs.eval (t : ℂ) = P_rhs.eval (t : ℂ)
    simp only [P_lhs, P_rhs, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact hpoly_eval t ht0.le htq'
  let circleToUnits : Circle →* ℂˣ :=
    { toFun := fun z ↦ Units.mk0 (z : ℂ) z.coe_ne_zero
      map_one' := Units.ext rfl
      map_mul' := fun _ _ ↦ Units.ext rfl }
  let χ₀ : G →* ℂˣ :=
    ((circleToUnits.comp (QuotientGroup.kerLift ξ₁)).comp
      hθ.quotientMulEquiv.symm.toMonoidHom).comp eAb.symm.toMonoidHom
  have hχ₀_eq : ξc χ₀ = ξ₁ := MonoidHom.ext fun x ↦ Circle.ext (by
    change ((χ₀ (eAb (θ x)) : ℂˣ) : ℂ) = (ξ₁ x : ℂ)
    simp only [χ₀, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      hθ.quotientMulEquiv_symm_apply, QuotientGroup.kerLift_mk, circleToUnits,
      MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0])
  have hχ₀_ne : χ₀ ≠ 1 := fun h1 ↦ hnot ⟨0, by
    rw [← hχ₀_eq, h1]
    exact MonoidHom.ext fun x ↦ Circle.ext (by
      change (((1 : G →* ℂˣ) (θG x) : ℂˣ) : ℂ) = (normTwistChar Fq K 0 x : ℂ)
      simp [normTwistChar_apply])⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hexL,
    SL, ?_⟩
  change heckeCompleteLPoly hK ξ₁ ∣ P_rhs
  rw [← hpoly_eq]
  have hmem : χ₀ ∈ Finset.univ.erase (1 : G →* ℂˣ) :=
    Finset.mem_erase.mpr ⟨hχ₀_ne, Finset.mem_univ _⟩
  have hdvd1 : heckeCompleteLPoly hK ξ₁ ∣
      heckeCompleteLPoly hK (ξc χ₀) *
        ∏ P ∈ S, (1 - Polynomial.C (heckePlaceValue hK (ξc χ₀) P) * Polynomial.X ^ P.degree) := by
    rw [hχ₀_eq]; exact dvd_mul_right _ _
  have hdvd2 := Finset.dvd_prod_of_mem
    (fun χ : G →* ℂˣ ↦ heckeCompleteLPoly hK (ξc χ) *
      ∏ P ∈ S, (1 - Polynomial.C (heckePlaceValue hK (ξc χ) P) * Polynomial.X ^ P.degree)) hmem
  exact (hdvd1.trans hdvd2).trans (dvd_mul_left _ _)

end ArtinDivisibility

/-! ### 2. Reciprocal Hecke $L$-polynomial, Weil RH, Functional Equation, and Rosen's Theorem -/

section WeilRHAndFunctionalEquation

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]

/-- Evaluates `P.reverse` at `z ≠ 0` in terms of `P.eval z⁻¹`. -/
private lemma eval_reverse_eq_pow_mul_eval_inv (P : Polynomial ℂ) {z : ℂ} (hz : z ≠ 0) :
    P.reverse.eval z = z ^ P.natDegree * P.eval z⁻¹ := by
  let N := P.natDegree
  have hrev_lt : P.reverse.natDegree < N + 1 :=
    Nat.lt_succ_of_le (Polynomial.reverse_natDegree_le P)
  have hlt : P.natDegree < N + 1 := Nat.lt_succ_self N
  rw [Polynomial.eval_eq_sum_range' hrev_lt, Polynomial.eval_eq_sum_range' hlt, Finset.mul_sum,
    ← Finset.sum_range_reflect (fun i ↦ P.reverse.coeff i * z ^ i) (N + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Nat.add_sub_cancel]
  rw [Polynomial.coeff_reverse, show P.natDegree = N from rfl,
    Polynomial.revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hle, inv_pow]
  have hpow : z ^ N = z ^ (N - i) * z ^ i := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]; field_simp [hz]

private lemma norm_multiset_prod_complex (T : Multiset ℂ) :
    ‖T.prod‖ = (T.map norm).prod := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

/-- Reciprocal complete Hecke $L$-polynomial
$P_{\mathrm{rev}}(T, \xi) = T^{N(\xi)} \Lambda_{\mathrm{poly}}(T^{-1}, \xi) \in \mathbb{C}[T]$. -/
noncomputable def heckeCompleteLRecipPoly (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) : Polynomial ℂ :=
  (heckeCompleteLPoly hK ξ).reverse

lemma heckeCompleteLRecipPoly_def (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) :
    heckeCompleteLRecipPoly hK ξ = (heckeCompleteLPoly hK ξ).reverse := rfl

/-- The reciprocal Hecke $L$-polynomial is monic of degree
$N(\xi) = 2g - 2 + \deg \mathfrak{m}(\xi)$ and has $N(\xi)$ complex roots counted with
multiplicity. -/
theorem heckeCompleteLRecipPoly_monic_and_degree (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (hnot : ¬ IsNormTwist Fq K ξ) :
    (heckeCompleteLRecipPoly hK ξ).Monic ∧
      (heckeCompleteLRecipPoly hK ξ).natDegree = heckeLDegree hK ξ ∧
      (heckeCompleteLRecipPoly hK ξ).roots.card = heckeLDegree hK ξ := by
  have hdeg := natDegree_heckeCompleteLPoly hK hex hξ hnot
  have h0 : (heckeCompleteLPoly hK ξ).coeff 0 = 1 := by
    rw [coeff_heckeCompleteLPoly, ite_eq_left (Nat.zero_le _), heckeLSeriesCoeff_zero]
  have htrail : (heckeCompleteLPoly hK ξ).natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [h0]; exact one_ne_zero))
  have hrev_deg : (heckeCompleteLRecipPoly hK ξ).natDegree = heckeLDegree hK ξ := by
    rw [heckeCompleteLRecipPoly_def, Polynomial.reverse_natDegree, htrail, Nat.sub_zero, hdeg]
  have hmonic : (heckeCompleteLRecipPoly hK ξ).Monic := by
    rw [Polynomial.Monic, heckeCompleteLRecipPoly_def,
      Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, htrail, h0]
  have hcard : (heckeCompleteLRecipPoly hK ξ).roots.card = heckeLDegree hK ξ := by
    rw [← hrev_deg]; exact IsAlgClosed.card_roots_eq_natDegree
  exact ⟨hmonic, hrev_deg, hcard⟩

/-- Factorization of the complete Hecke $L$-polynomial in terms of its reciprocal roots:
$\Lambda_{\mathrm{poly}}(u, \xi) = \prod_{\alpha} (1 - \alpha u)$. -/
theorem heckeCompleteLPoly_eq_prod_roots (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (hnot : ¬ IsNormTwist Fq K ξ) :
    heckeCompleteLPoly hK ξ =
      ((heckeCompleteLRecipPoly hK ξ).roots.map
        fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod := by
  set Lc := heckeCompleteLPoly hK ξ
  set R := heckeCompleteLRecipPoly hK ξ
  set S := R.roots
  have ⟨hmonic, hrev_deg, hcard⟩ := heckeCompleteLRecipPoly_monic_and_degree hK hex hξ hnot
  have hdeg : Lc.natDegree = heckeLDegree hK ξ := natDegree_heckeCompleteLPoly hK hex hξ hnot
  have hsplit : R = (S.map fun α ↦ Polynomial.X - Polynomial.C α).prod := by
    have hs := Polynomial.Splits.eq_prod_roots (IsAlgClosed.splits R)
    rw [hmonic.leadingCoeff, map_one, one_mul] at hs
    exact hs
  have heval_eq : ∀ z : ℂ, z ≠ 0 →
      Lc.eval z = ((S.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod).eval z := by
    intro z hz
    have h1 : R.eval z⁻¹ = (z⁻¹) ^ heckeLDegree hK ξ * Lc.eval z := by
      have h := eval_reverse_eq_pow_mul_eval_inv Lc (inv_ne_zero hz)
      rw [inv_inv, hdeg] at h; exact h
    have h2_gen (T : Multiset ℂ) :
        ((T.map fun α ↦ Polynomial.X - Polynomial.C α).prod).eval z⁻¹ =
          (z⁻¹) ^ T.card *
            ((T.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod).eval z := by
      induction T using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ',
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          Polynomial.eval_one]
        rw [ih]
        have hfac : z⁻¹ - a = z⁻¹ * (1 - a * z) := by field_simp [hz]
        rw [hfac]; ring
    have h2 := h2_gen S
    rw [← hsplit, hcard] at h2
    exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero hz)) (h1.symm.trans h2)
  have hinf : (Set.univ \ ({0} : Set ℂ)).Infinite :=
    Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))
  have hsub : Set.univ \ ({0} : Set ℂ) ⊆
      {z : ℂ | Lc.eval z = ((S.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod).eval z} :=
    fun z hz ↦ heval_eq z hz.2
  exact Polynomial.eq_of_infinite_eval_eq Lc _ (hinf.mono hsub)

/-- Every reciprocal root of a finite-order non-norm-twist Hecke character with a degree-$1$ kernel
element satisfies $\|\alpha\| = \sqrt{|F_q|}$. -/
private lemma norm_root_heckeCompleteLRecipPoly_finOrder (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ₁ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ₁ : IsIdelicHeckeChar hK ξ₁) (hnot : ¬ IsNormTwist Fq K ξ₁)
    (hopen : IsOpen (ξ₁.ker : Set (FunctionFieldIdeleGroup Fq K)))
    (hfin : ξ₁.ker.FiniteIndex)
    (hprin : (functionFieldPrincipalIdeleHom hK).range ≤ ξ₁.ker)
    {z₀ : FunctionFieldIdeleGroup Fq K} (hz₀_ker : z₀ ∈ ξ₁.ker) (hz₀_deg : ideleDegree z₀ = 1)
    {α : ℂ} (hα : α ∈ (heckeCompleteLRecipPoly hK ξ₁).roots) :
    ‖α‖ = Real.sqrt (Nat.card Fq) := by
  obtain ⟨L, _, _, _, _, _, hexL, SL, hdvd⟩ :=
    heckeCompleteLPoly_dvd_zetaPolynomial_mul hK hex hξ₁ hnot hopen hfin hprin hz₀_ker hz₀_deg
  have hL : IsFunctionField Fq L := hK.finite_extension
  set N := heckeLDegree hK ξ₁
  set R := heckeCompleteLRecipPoly hK ξ₁
  have ⟨hmonic, _, hcard⟩ := heckeCompleteLRecipPoly_monic_and_degree hK hex hξ₁ hnot
  have hdeg := natDegree_heckeCompleteLPoly hK hex hξ₁ hnot
  have hR0_eq : R.coeff 0 = heckeLSeriesCoeff hK ξ₁ N := by
    change (heckeCompleteLPoly hK ξ₁).reverse.coeff 0 = heckeLSeriesCoeff hK ξ₁ N
    rw [Polynomial.coeff_zero_reverse, Polynomial.leadingCoeff, hdeg,
      coeff_heckeCompleteLPoly, ite_eq_left le_rfl]
  have hα_ne : ∀ β ∈ R.roots, β ≠ 0 := fun β hβ h0 ↦ by
    have hrt := (Polynomial.mem_roots hmonic.ne_zero).mp (h0 ▸ hβ)
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, hR0_eq] at hrt
    have hn := norm_heckeLSeriesCoeff_top hK hex hξ₁ hnot
    rw [hrt, norm_zero] at hn
    exact (Real.rpow_pos_of_pos (by exact_mod_cast Nat.card_pos (α := Fq)) _).ne hn
  have hq_ge1 : (1 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast Nat.card_pos (α := Fq)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (Nat.card Fq) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq_ge1
  have hle : ∀ β ∈ R.roots, ‖β‖ ≤ Real.sqrt (Nat.card Fq) := fun β hβ ↦ by
    have hβ0 : β ≠ 0 := hα_ne β hβ
    have hR0 : R.eval β = 0 := (Polynomial.mem_roots hmonic.ne_zero).mp hβ
    have hL0 : (heckeCompleteLPoly hK ξ₁).eval β⁻¹ = 0 := by
      have h := eval_reverse_eq_pow_mul_eval_inv (heckeCompleteLPoly hK ξ₁) hβ0
      change R.eval β = _ at h
      rw [hR0] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hβ0)
    obtain ⟨Qpoly, hQpoly⟩ := hdvd
    have hprod0 : (((zetaPolynomial Fq L).map (Int.castRingHom ℂ)) *
        ∏ Q ∈ SL, (1 - Polynomial.X ^ Q.degree)).eval β⁻¹ = 0 := by
      rw [hQpoly, Polynomial.eval_mul, hL0, zero_mul]
    rw [Polynomial.eval_mul, mul_eq_zero] at hprod0
    rcases hprod0 with hzeta0 | hfac0
    · have hrev0 : (zetaRecipPoly Fq L).eval β = 0 := by
        rw [zetaRecipPoly_def, eval_reverse_eq_pow_mul_eval_inv _ hβ0, hzeta0, mul_zero]
      have hmem : β ∈ (zetaRecipPoly Fq L).roots :=
        (Polynomial.mem_roots (zetaRecipPoly_monic_and_degree hL hexL).1.ne_zero).mpr hrev0
      exact le_of_eq (norm_root_zetaRecipPoly_eq_sqrt hL hexL hmem)
    · rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hfac0
      obtain ⟨Q, _, hQ0⟩ := hfac0
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X, sub_eq_zero] at hQ0
      have hQpos : 0 < Q.degree :=
        lt_of_lt_of_le Nat.zero_lt_one (Q.one_le_degree_of_isFunctionField hL)
      have hnorm_pow : ‖β⁻¹‖ ^ Q.degree = 1 := by rw [← norm_pow, ← hQ0, norm_one]
      have hnorm_inv : ‖β⁻¹‖ = 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (pow_lt_one₀ (norm_nonneg _) hlt hQpos.ne').ne hnorm_pow
        · exact (one_lt_pow₀ hgt hQpos.ne').ne' hnorm_pow
      rw [norm_inv, inv_eq_one] at hnorm_inv
      exact hnorm_inv.le.trans hsqrt_ge1
  have hprod_roots : (R.roots.map norm).prod = (Real.sqrt (Nat.card Fq)) ^ N := by
    have hsplit : R = (R.roots.map fun β ↦ Polynomial.X - Polynomial.C β).prod := by
      have hs := Polynomial.Splits.eq_prod_roots (IsAlgClosed.splits R)
      rw [hmonic.leadingCoeff, map_one, one_mul] at hs; exact hs
    have hcoeff0 : R.coeff 0 = (-1 : ℂ) ^ R.roots.card * R.roots.prod := by
      have h := congrArg (Polynomial.eval 0) hsplit
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod,
        Multiset.map_map] at h
      have hmap : (R.roots.map (Polynomial.eval 0 ∘ fun β ↦ Polynomial.X - Polynomial.C β)) =
          R.roots.map fun β ↦ (-1 : ℂ) * β :=
        Multiset.map_congr rfl fun β _ ↦ by simp
      rw [hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
        Multiset.map_id'] at h
      exact h
    have hnorm0 : ‖R.roots.prod‖ = (Real.sqrt (Nat.card Fq)) ^ N := by
      have h1 := congrArg norm (hR0_eq.symm.trans hcoeff0)
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_heckeLSeriesCoeff_top hK hex hξ₁ hnot] at h1
      rw [← h1, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; ring
    rw [← hnorm0, ← norm_multiset_prod_complex]
  by_contra hne
  have hlt : ‖α‖ < Real.sqrt (Nat.card Fq) := lt_of_le_of_ne (hle α hα) hne
  obtain ⟨S', hS'⟩ := Multiset.exists_cons_of_mem hα
  have hS'_card : S'.card + 1 = N := by
    have := congrArg Multiset.card hS'; rw [Multiset.card_cons, hcard] at this; exact this.symm
  have hS'_le : (S'.map norm).prod ≤ (Real.sqrt (Nat.card Fq)) ^ S'.card := by
    have hprod_rep : (Real.sqrt (Nat.card Fq)) ^ S'.card =
        (S'.map fun _ ↦ Real.sqrt (Nat.card Fq)).prod := by simp
    rw [hprod_rep]
    have hgen : ∀ T : Multiset ℂ, (∀ β ∈ T, ‖β‖ ≤ Real.sqrt (Nat.card Fq)) →
        (T.map norm).prod ≤ (T.map fun _ ↦ Real.sqrt (Nat.card Fq)).prod := fun T hT ↦ by
      induction T using Multiset.induction_on with
      | empty => simp
      | cons b t ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        exact mul_le_mul (hT b (Multiset.mem_cons_self _ _))
          (ih fun c hc ↦ hT c (Multiset.mem_cons_of_mem hc))
          (Multiset.prod_nonneg fun x hx ↦ by
            obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg c)
          (Real.sqrt_nonneg _)
    exact hgen S' fun β hβ ↦ hle β (hS'.symm ▸ Multiset.mem_cons_of_mem hβ)
  have hS'_pos : 0 < (Real.sqrt (Nat.card Fq)) ^ S'.card :=
    pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast Nat.card_pos (α := Fq))) _
  have hprod_lt : (R.roots.map norm).prod < (Real.sqrt (Nat.card Fq)) ^ N := by
    rw [hS', Multiset.map_cons, Multiset.prod_cons, ← hS'_card, pow_succ']
    calc ‖α‖ * (S'.map norm).prod
        ≤ ‖α‖ * (Real.sqrt (Nat.card Fq)) ^ S'.card :=
          mul_le_mul_of_nonneg_left hS'_le (norm_nonneg α)
      _ < Real.sqrt (Nat.card Fq) * (Real.sqrt (Nat.card Fq)) ^ S'.card :=
          mul_lt_mul_of_pos_right hlt hS'_pos
  exact hprod_lt.ne hprod_roots

/-- **Weil Riemann Hypothesis for Hecke $L$-polynomials**: for every non-norm-twist idelic Hecke
character $\xi$ on a geometric global function field $K/\mathbb{F}_q$, every reciprocal root
$\alpha$ of $\Lambda_{\mathrm{poly}}(u, \xi)$ has $\|\alpha\| = \sqrt{|F_q|}$. -/
theorem norm_root_heckeCompleteLRecipPoly_eq_sqrt (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (hnot : ¬ IsNormTwist Fq K ξ)
    {α : ℂ} (hα : α ∈ (heckeCompleteLRecipPoly hK ξ).roots) :
    ‖α‖ = Real.sqrt (Nat.card Fq) := by
  obtain ⟨ξ₁, t, z₀, hξ₁, _, hξ_eq, hopen, hfin, hprin, hz₀_ker, hz₀_deg⟩ :=
    exists_finOrder_mul_normTwist_ideleDegree_one hK hex hξ
  have hnot₁ : ¬ IsNormTwist Fq K ξ₁ := fun ⟨s, hs⟩ ↦ hnot ⟨s + t, by
    rw [hξ_eq, hs]; ext x
    simp only [MonoidHom.mul_apply, normTwistChar_apply, ← Circle.exp_add]
    congr 2; ring⟩
  set c : Circle := Circle.exp (-(t * Real.log (Nat.card Fq)))
  have hdeg_eq : heckeLDegree hK ξ = heckeLDegree hK ξ₁ := by
    rw [hξ_eq, heckeLDegree_mul_normTwist hK hξ₁.continuous t]
  have hpoly_eval (u : ℂ) : (heckeCompleteLPoly hK ξ).eval u =
      (heckeCompleteLPoly hK ξ₁).eval ((c : ℂ) * u) := by
    rw [Polynomial.eval_eq_sum_range' (by
        rw [natDegree_heckeCompleteLPoly hK hex hξ hnot, hdeg_eq]; exact Nat.lt_succ_self _),
      Polynomial.eval_eq_sum_range' (by
        rw [natDegree_heckeCompleteLPoly hK hex hξ₁ hnot₁]; exact Nat.lt_succ_self _)]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hle₁ : n ≤ heckeLDegree hK ξ₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hle : n ≤ heckeLDegree hK ξ := hdeg_eq.symm ▸ hle₁
    rw [coeff_heckeCompleteLPoly, ite_eq_left hle, coeff_heckeCompleteLPoly, ite_eq_left hle₁,
      hξ_eq, heckeLSeriesCoeff_mul_normTwist hK hξ₁.continuous t n, mul_pow]
    ring
  have ⟨hmonic, _, _⟩ := heckeCompleteLRecipPoly_monic_and_degree hK hex hξ hnot
  have ⟨hmonic₁, _, _⟩ := heckeCompleteLRecipPoly_monic_and_degree hK hex hξ₁ hnot₁
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    have hrt := (Polynomial.mem_roots hmonic.ne_zero).mp (h0 ▸ hα)
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, heckeCompleteLRecipPoly_def,
      Polynomial.coeff_zero_reverse, Polynomial.leadingCoeff,
      natDegree_heckeCompleteLPoly hK hex hξ hnot, coeff_heckeCompleteLPoly,
      ite_eq_left le_rfl] at hrt
    have hn := norm_heckeLSeriesCoeff_top hK hex hξ hnot
    rw [hrt, norm_zero] at hn
    exact (Real.rpow_pos_of_pos (by exact_mod_cast Nat.card_pos (α := Fq)) _).ne hn
  have hL0 : (heckeCompleteLPoly hK ξ).eval α⁻¹ = 0 := by
    have hR0 : (heckeCompleteLRecipPoly hK ξ).eval α = 0 :=
      (Polynomial.mem_roots hmonic.ne_zero).mp hα
    have h := eval_reverse_eq_pow_mul_eval_inv (heckeCompleteLPoly hK ξ) hα_ne
    rw [← heckeCompleteLRecipPoly_def, hR0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hα_ne)
  have hc_ne : (c : ℂ) ≠ 0 := c.coe_ne_zero
  have hβ_ne : (c : ℂ)⁻¹ * α ≠ 0 := mul_ne_zero (inv_ne_zero hc_ne) hα_ne
  have hL₁0 : (heckeCompleteLPoly hK ξ₁).eval ((c : ℂ)⁻¹ * α)⁻¹ = 0 := by
    rw [mul_inv, inv_inv, ← hpoly_eval α⁻¹, hL0]
  have hR₁0 : (heckeCompleteLRecipPoly hK ξ₁).eval ((c : ℂ)⁻¹ * α) = 0 := by
    rw [heckeCompleteLRecipPoly_def, eval_reverse_eq_pow_mul_eval_inv _ hβ_ne, hL₁0, mul_zero]
  have hβ_norm := norm_root_heckeCompleteLRecipPoly_finOrder hK hex hξ₁ hnot₁ hopen hfin hprin
    hz₀_ker hz₀_deg ((Polynomial.mem_roots hmonic₁.ne_zero).mpr hR₁0)
  rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul] at hβ_norm
  exact hβ_norm

/-- Conjugation symmetry of the complete Hecke $L$-polynomial:
$\Lambda_{\mathrm{poly}}(u, \xi^{-1})$ has coefficients conjugate to those of
$\Lambda_{\mathrm{poly}}(u, \xi)$. -/
theorem coeff_heckeCompleteLPoly_inv (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) (n : ℕ) :
    (heckeCompleteLPoly hK ξ⁻¹).coeff n = starRingEnd ℂ ((heckeCompleteLPoly hK ξ).coeff n) := by
  rw [coeff_heckeCompleteLPoly, coeff_heckeCompleteLPoly, heckeLDegree_inv hK hξ]
  split_ifs
  · exact heckeLSeriesCoeff_inv hK ξ n
  · simp

/-- Polynomial functional equation for the complete Hecke $L$-polynomial: for every non-norm-twist
idelic Hecke character $\xi$ with $N = 2g - 2 + \deg \mathfrak{m}(\xi)$ and every $u \neq 0$,
$\Lambda_{\mathrm{poly}}(u, \xi) = a_N(\xi) u^N \Lambda_{\mathrm{poly}}((q u)^{-1}, \xi^{-1})$. -/
theorem heckeCompleteLPoly_functional_equation (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (hnot : ¬ IsNormTwist Fq K ξ) {u : ℂ} (hu : u ≠ 0) :
    (heckeCompleteLPoly hK ξ).eval u =
      heckeLSeriesCoeff hK ξ (heckeLDegree hK ξ) * u ^ (heckeLDegree hK ξ) *
        (heckeCompleteLPoly hK ξ⁻¹).eval (((Nat.card Fq : ℂ) * u)⁻¹) := by
  set N := heckeLDegree hK ξ
  set qC : ℂ := (Nat.card Fq : ℂ)
  set S := (heckeCompleteLRecipPoly hK ξ).roots
  have hqC_ne : qC ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have ⟨hmonic, _, hcard⟩ := heckeCompleteLRecipPoly_monic_and_degree hK hex hξ hnot
  have hS_card : S.card = N := hcard
  have hfac := heckeCompleteLPoly_eq_prod_roots hK hex hξ hnot
  have hfac_inv : heckeCompleteLPoly hK ξ⁻¹ =
      (S.map fun α ↦ 1 - Polynomial.C (starRingEnd ℂ α) * Polynomial.X).prod := by
    have hmap : heckeCompleteLPoly hK ξ⁻¹ =
        (heckeCompleteLPoly hK ξ).map (starRingEnd ℂ) := by
      ext n; rw [Polynomial.coeff_map, coeff_heckeCompleteLPoly_inv hK hξ.continuous n]
    rw [hmap, hfac, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1; exact Multiset.map_congr rfl fun α _ ↦ by
      simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        Polynomial.map_one]
  have haN : heckeLSeriesCoeff hK ξ N = (-1 : ℂ) ^ N * S.prod := by
    have hsplit : heckeCompleteLRecipPoly hK ξ =
        (S.map fun α ↦ Polynomial.X - Polynomial.C α).prod := by
      have hs := Polynomial.Splits.eq_prod_roots (IsAlgClosed.splits (heckeCompleteLRecipPoly hK ξ))
      rw [hmonic.leadingCoeff, map_one, one_mul] at hs; exact hs
    have h := congrArg (Polynomial.eval 0) hsplit
    rw [← Polynomial.coeff_zero_eq_eval_zero, heckeCompleteLRecipPoly_def,
      Polynomial.coeff_zero_reverse, Polynomial.leadingCoeff,
      natDegree_heckeCompleteLPoly hK hex hξ hnot, coeff_heckeCompleteLPoly,
      ite_eq_left le_rfl, Polynomial.eval_multiset_prod, Multiset.map_map] at h
    have hmap : (S.map (Polynomial.eval 0 ∘ fun α ↦ Polynomial.X - Polynomial.C α)) =
        S.map fun α ↦ (-1 : ℂ) * α := Multiset.map_congr rfl fun α _ ↦ by simp
    rw [hmap, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      Multiset.map_id', hS_card] at h
    exact h
  rw [hfac, hfac_inv, haN, Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod,
    Multiset.map_map, Multiset.map_map]
  have hterm : ∀ α ∈ S,
      (1 - α * u) = ((-1 : ℂ) * α * u) * (1 - starRingEnd ℂ α * (qC * u)⁻¹) := fun α hα ↦ by
    have hα_norm := norm_root_heckeCompleteLRecipPoly_eq_sqrt hK hex hξ hnot hα
    have hmul_conj : α * starRingEnd ℂ α = qC := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hα_norm,
        Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    have hprod_one : (α * starRingEnd ℂ α) * ((qC * u)⁻¹ * u) = 1 := by
      rw [hmul_conj]; field_simp [hqC_ne, hu]
    calc 1 - α * u
        = (α * starRingEnd ℂ α) * ((qC * u)⁻¹ * u) - α * u := by rw [hprod_one]
      _ = ((-1 : ℂ) * α * u) * (1 - starRingEnd ℂ α * (qC * u)⁻¹) := by ring
  have hprod_id : ∀ T : Multiset ℂ,
      (∀ α ∈ T, 1 - α * u = ((-1 : ℂ) * α * u) * (1 - starRingEnd ℂ α * (qC * u)⁻¹)) →
      (T.map fun α ↦ 1 - α * u).prod =
        (-1 : ℂ) ^ T.card * T.prod * u ^ T.card *
          (T.map fun α ↦ 1 - starRingEnd ℂ α * (qC * u)⁻¹).prod := fun T hT ↦ by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
      rw [hT a (Multiset.mem_cons_self _ _), ih fun b hb ↦ hT b (Multiset.mem_cons_of_mem hb)]
      ring
  have hL : (S.map (Polynomial.eval u ∘ fun α ↦ 1 - Polynomial.C α * Polynomial.X)).prod =
      (S.map fun α ↦ 1 - α * u).prod := by
    congr 1; exact Multiset.map_congr rfl fun α _ ↦ by simp
  have hR : (S.map (Polynomial.eval (qC * u)⁻¹ ∘
        fun α ↦ 1 - Polynomial.C (starRingEnd ℂ α) * Polynomial.X)).prod =
      (S.map fun α ↦ 1 - starRingEnd ℂ α * (qC * u)⁻¹).prod := by
    congr 1; exact Multiset.map_congr rfl fun α _ ↦ by simp
  rw [hL, hR, ← hS_card]
  exact hprod_id S hterm

/-- **Functional equation for complete Hecke $L$-functions**: for every
non-norm-twist idelic Hecke character $\xi$ on a geometric global function field $K/\mathbb{F}_q$
with $N = 2g - 2 + \deg \mathfrak{m}(\xi)$, there exists a root number $W(\xi) \in \mathbb{C}$
with $\|W(\xi)\| = 1$ such that for all $s \in \mathbb{C}$,
$\Lambda(s, \xi) = W(\xi)\, q^{N(1/2 - s)}\, \Lambda(1 - s, \xi^{-1})$. -/
theorem heckeCompleteL_functional_equation (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (hnot : ¬ IsNormTwist Fq K ξ) :
    ∃ W : ℂ, ‖W‖ = 1 ∧ ∀ s : ℂ,
      heckeCompleteL hK ξ s =
        W * (Nat.card Fq : ℂ) ^ ((heckeLDegree hK ξ : ℂ) * (1 / 2 - s)) *
          heckeCompleteL hK ξ⁻¹ (1 - s) := by
  set N := heckeLDegree hK ξ
  set qC : ℂ := (Nat.card Fq : ℂ)
  have hq_pos : (0 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast Nat.card_pos (α := Fq)
  have hqC_ne : qC ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let W : ℂ := heckeLSeriesCoeff hK ξ N / qC ^ ((N : ℂ) / 2)
  have hq_half_norm : ‖qC ^ ((N : ℂ) / 2)‖ = (Nat.card Fq : ℝ) ^ ((N : ℝ) / 2) := by
    have harg : (qC : ℂ) = ((Nat.card Fq : ℝ) : ℂ) := rfl
    rw [harg, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
    simp
  have hW_norm : ‖W‖ = 1 := by
    rw [norm_div, hq_half_norm, norm_heckeLSeriesCoeff_top hK hex hξ hnot,
      div_self (Real.rpow_pos_of_pos hq_pos _).ne']
  refine ⟨W, hW_norm, fun s ↦ ?_⟩
  have hu_ne : qC ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hqC_ne]; exact Complex.exp_ne_zero _
  have hfe := heckeCompleteLPoly_functional_equation hK hex hξ hnot hu_ne
  rw [heckeCompleteL_def, heckeCompleteL_def, hfe]
  have harg_inv : (qC * qC ^ (-s))⁻¹ = qC ^ (-(1 - s)) := by
    rw [Complex.cpow_def_of_ne_zero hqC_ne, Complex.cpow_def_of_ne_zero hqC_ne]
    calc (qC * Complex.exp (Complex.log qC * -s))⁻¹
        = (Complex.exp (Complex.log qC) * Complex.exp (Complex.log qC * -s))⁻¹ := by
          rw [Complex.exp_log hqC_ne]
      _ = (Complex.exp (Complex.log qC + Complex.log qC * -s))⁻¹ := by rw [← Complex.exp_add]
      _ = Complex.exp (-(Complex.log qC + Complex.log qC * -s)) := (Complex.exp_neg _).symm
      _ = Complex.exp (Complex.log qC * -(1 - s)) := by congr 1; ring
  have hpow_eq : (qC ^ (-s)) ^ N = qC ^ (-(N : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero hqC_ne, Complex.cpow_def_of_ne_zero hqC_ne,
      ← Complex.exp_natCast_mul]
    congr 1; ring
  have hW_mul : heckeLSeriesCoeff hK ξ N * (qC ^ (-s)) ^ N =
      W * qC ^ ((N : ℂ) * (1 / 2 - s)) := by
    have hq_half_ne : qC ^ ((N : ℂ) / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hqC_ne]; exact Complex.exp_ne_zero _
    have hcpow_split : qC ^ ((N : ℂ) / 2) * qC ^ (-(N : ℂ) * s) =
        qC ^ ((N : ℂ) * (1 / 2 - s)) := by
      rw [Complex.cpow_def_of_ne_zero hqC_ne, Complex.cpow_def_of_ne_zero hqC_ne,
        Complex.cpow_def_of_ne_zero hqC_ne, ← Complex.exp_add]
      congr 1; ring
    rw [hpow_eq, ← hcpow_split]
    dsimp only [W]; field_simp [hq_half_ne]
  rw [harg_inv, hW_mul]

/-- **Riemann Hypothesis for complete Hecke $L$-functions**: every zero $s \in \mathbb{C}$ of
$\Lambda(s, \xi)$ lies on the critical line $\mathrm{Re}(s) = 1/2$. -/
theorem heckeCompleteL_re_eq_half_of_eq_zero (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (hnot : ¬ IsNormTwist Fq K ξ)
    {s : ℂ} (hs : heckeCompleteL hK ξ s = 0) :
    s.re = 1 / 2 := by
  rw [heckeCompleteL_def, heckeCompleteLPoly_eq_prod_roots hK hex hξ hnot,
    Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hs
  obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.mp hs
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hp
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, sub_eq_zero] at hp0
  have hα_norm := norm_root_heckeCompleteLRecipPoly_eq_sqrt hK hex hξ hnot hα
  have hnorm1 : ‖α * (Nat.card Fq : ℂ) ^ (-s)‖ = 1 := by rw [← hp0, norm_one]
  have hq_pos : (0 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast Nat.card_pos (α := Fq)
  have hq_gt1 : (1 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast Finite.one_lt_card (α := Fq)
  rw [norm_mul, hα_norm, Real.sqrt_eq_rpow,
    show (Nat.card Fq : ℂ) = ((Nat.card Fq : ℝ) : ℂ) from rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos hq_pos, Complex.neg_re,
    ← Real.rpow_add hq_pos] at hnorm1
  have hexp0 : (1 / 2 : ℝ) + -s.re = 0 := by
    have hlog := congrArg Real.log hnorm1
    rw [Real.log_rpow hq_pos, Real.log_one] at hlog
    exact (mul_eq_zero.mp hlog).resolve_right (Real.log_pos hq_gt1).ne'
  linarith

/-- **Rosen's Theorem**: for any non-norm-twist idelic Hecke character $\xi$
on a geometric global function field $K/\mathbb{F}_q$:
1. $\Lambda_{\mathrm{poly}}(u, \xi)$ is a polynomial of exact degree
   $N = 2g - 2 + \deg \mathfrak{m}(\xi) \ge 0$;
2. $\Lambda(s, \xi)$ satisfies the functional equation
   $\Lambda(s, \xi) = W(\xi)\, q^{N(1/2 - s)}\, \Lambda(1 - s, \xi^{-1})$ with $\|W(\xi)\| = 1$;
3. Every complex zero $s$ of $\Lambda(s, \xi)$ satisfies $\mathrm{Re}(s) = 1/2$. -/
theorem heckeCompleteL_rosen (hK : IsFunctionField Fq K) (hex : IsIntegrallyClosedIn Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : IsIdelicHeckeChar hK ξ)
    (hnot : ¬ IsNormTwist Fq K ξ) :
    (0 ≤ 2 * (genus Fq K : ℤ) - 2 + Divisor.degree (conductorDivisor hK ξ)) ∧
      (heckeCompleteLPoly hK ξ).natDegree = heckeLDegree hK ξ ∧
      (∃ W : ℂ, ‖W‖ = 1 ∧ ∀ s : ℂ,
        heckeCompleteL hK ξ s =
          W * (Nat.card Fq : ℂ) ^ ((heckeLDegree hK ξ : ℂ) * (1 / 2 - s)) *
            heckeCompleteL hK ξ⁻¹ (1 - s)) ∧
      (∀ s : ℂ, heckeCompleteL hK ξ s = 0 → s.re = 1 / 2) :=
  ⟨two_mul_genus_sub_two_add_degree_conductorDivisor_nonneg hK hex hξ hnot,
   natDegree_heckeCompleteLPoly hK hex hξ hnot,
   heckeCompleteL_functional_equation hK hex hξ hnot,
   fun _ hs ↦ heckeCompleteL_re_eq_half_of_eq_zero hK hex hξ hnot hs⟩

end WeilRHAndFunctionalEquation

end TauCeti.FunctionField
