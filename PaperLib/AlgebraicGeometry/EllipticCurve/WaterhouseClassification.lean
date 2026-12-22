module

public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

import PaperLib.AlgebraicGeometry.EllipticCurve.QuadraticTwistTrace
import PaperLib.AlgebraicGeometry.EllipticCurve.SpecialAut
import PaperLib.AlgebraicGeometry.EllipticCurve.WaterhouseTraces
import PaperLib.NumberTheory.ClassFieldHecke.DeuringExistence
import PaperLib.NumberTheory.ClassFieldHecke.DeuringReduction
import PaperLib.NumberTheory.ClassFieldHecke.SupersingularMass
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.LegendreSymbol.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisDescent
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.PowTrace
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Naturality
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Twist.Descent

/-!
# Waterhouse's Classification of Frobenius Traces of Elliptic Curves over Finite Fields

This module proves Waterhouse's full necessary and sufficient characterization of the integers
$\beta \in \mathbb{Z}$ occurring as Frobenius traces $a_q(W) = q + 1 - \lvert W(F)\rvert$ of
elliptic curves $W$ over a finite field $F$ of characteristic $p$ and cardinality $q = p^a$,
under standard Lean axioms.

## Main results

- `WeierstrassCurve.frobeniusTrace_waterhouse_iff`: an integer $\beta$ is the Frobenius trace of
  some elliptic curve $W / F$ if and only if $\beta^2 \le 4 p^a$ and one of the six Waterhouse
  conditions holds:
  1. $\gcd(\beta, p) = 1$,
  2. $a$ is even and $\beta = \pm 2 p^{a/2}$,
  3. $a$ is even, $p \not\equiv 1 \pmod 3$, and $\beta = \pm p^{a/2}$,
  4. $a$ is odd, $p \in \{2, 3\}$, and $\beta = \pm p^{(a+1)/2}$,
  5. $a$ is odd and $\beta = 0$,
  6. $a$ is even, $p \not\equiv 1 \pmod 4$, and $\beta = 0$.

## References

* Eleanor McSpirit, Ken Ono, *Hypergeometry and the AGM over Finite Fields*, arXiv:2302.10387
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Polynomial TauCeti.Isogeny
open scoped WeierstrassCurve

namespace WeierstrassCurve

/-! ### Quadratic twists and Galois-descent twist realization -/

section GaloisTwist

private theorem exists_isElliptic_frobeniusTrace_neg_of_isElliptic {F : Type*} [Field F]
    [Finite F] {p : ℕ} (hp : p.Prime) [CharP F p] (W : WeierstrassCurve F) [W.IsElliptic] :
    ∃ (W' : WeierstrassCurve F) (_ : W'.IsElliptic), W'.frobeniusTrace = -W.frobeniusTrace := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero 2 := ⟨by decide⟩
  let L := FiniteField.Extension F p 2
  have _ : Algebra.IsQuadraticExtension F L := ⟨FiniteField.finrank_extension F p 2⟩
  exact ⟨W.quadraticTwist L, inferInstance, W.frobeniusTrace_quadraticTwist L⟩

private lemma map_iterateFrobenius_baseChange_eq {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] {p a : ℕ} [ExpChar K p] (hq : Nat.card F = p ^ a) (W : WeierstrassCurve F) :
    (W⁄K).map (iterateFrobenius K p a) = W⁄K := by
  let _ := Fintype.ofFinite F
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1
  ext x
  simp only [RingHom.comp_apply, iterateFrobenius_def, ← map_pow, ← hq,
    Nat.card_eq_fintype_card, FiniteField.pow_card]

private def castCodomain {K : Type*} [Field K] {U V V' : WeierstrassCurve.Affine K}
    (e : V = V') (φ : TauCeti.Isogeny U V) : TauCeti.Isogeny U V' :=
  e ▸ φ

private lemma iterateRelativeFrobeniusIsogeny_eq_baseChangeFrobenius {F K : Type*}
    [Field F] [Finite F] [Field K] [Algebra F K] {p a : ℕ} [ExpChar K p]
    (hq : Nat.card F = p ^ a) (W : WeierstrassCurve F) :
    have he : (W⁄K).toAffine.map (iterateFrobenius K p a) = (W⁄K).toAffine :=
      congrArg WeierstrassCurve.toAffine (map_iterateFrobenius_baseChange_eq hq W)
    castCodomain he (iterateRelativeFrobeniusIsogeny p (W⁄K).toAffine a) =
      baseChangeFrobenius K W.toAffine := by
  intro he
  have hcast : ∀ {V : WeierstrassCurve.Affine K}
      (e : (W⁄K).toAffine.map (iterateFrobenius K p a) = V)
      (ψ : TauCeti.Isogeny (W⁄K).toAffine V),
      ψ.fieldPullback V.genericX = (W⁄K).toAffine.genericX ^ p ^ a →
      ψ.fieldPullback V.genericY = (W⁄K).toAffine.genericY ^ p ^ a →
      castCodomain e (iterateRelativeFrobeniusIsogeny p (W⁄K).toAffine a) = ψ := by
    rintro _ rfl ψ hX hY
    change iterateRelativeFrobeniusIsogeny p (W⁄K).toAffine a = ψ
    have hfp :
        (iterateRelativeFrobeniusIsogeny p (W⁄K).toAffine a).fieldPullback.toRingHom =
          ψ.fieldPullback.toRingHom :=
      WeierstrassCurve.Affine.FunctionField.ringHom_ext
        (fun c ↦ by
          change (iterateRelativeFrobeniusIsogeny p (W⁄K).toAffine a).fieldPullback
              (algebraMap K _ c) = ψ.fieldPullback (algebraMap K _ c)
          simp only [AlgHom.commutes])
        (by
          change (iterateRelativeFrobeniusIsogeny p (W⁄K).toAffine a).fieldPullback _ =
            ψ.fieldPullback _
          rw [fieldPullback_iterateRelativeFrobeniusIsogeny_genericX, hX])
        (by
          change (iterateRelativeFrobeniusIsogeny p (W⁄K).toAffine a).fieldPullback _ =
            ψ.fieldPullback _
          rw [fieldPullback_iterateRelativeFrobeniusIsogeny_genericY, hY])
    exact TauCeti.Isogeny.ext (AlgHom.ext fun x ↦ by
      rw [← fieldPullback_algebraMap, ← fieldPullback_algebraMap]
      exact RingHom.congr_fun hfp _)
  exact hcast he (baseChangeFrobenius K W.toAffine)
    (by rw [fieldPullback_baseChangeFrobenius_genericX, hq])
    (by rw [fieldPullback_baseChangeFrobenius_genericY, hq])

private lemma conjugate_varCh_comp_baseChangeFrobenius {K₀ K : Type*} [Field K₀] [Finite K₀]
    [Field K] [Algebra K₀ K] {p m : ℕ} [ExpChar K p] (hq : Nat.card K₀ = p ^ m)
    {W₁ W₂ : WeierstrassCurve K₀} {C u v : VariableChange K} (hC : C • (W₁⁄K) = W₂⁄K)
    (huv : C⁻¹ * u * C.map (iterateFrobenius K p m) = v)
    {hC_aff : C • (W₁⁄K).toAffine = (W₂⁄K).toAffine}
    {hCi_aff : C⁻¹ • (W₂⁄K).toAffine = (W₁⁄K).toAffine}
    {hu_aff : u • (W₂⁄K).toAffine = (W₂⁄K).toAffine}
    {hv_aff : v • (W₁⁄K).toAffine = (W₁⁄K).toAffine} :
    (Hom.ofIsogeny (variableChangeIsogeny C⁻¹ hCi_aff)).comp
        ((Hom.ofIsogeny ((variableChangeIsogeny u hu_aff).comp
          (baseChangeFrobenius K W₂.toAffine))).comp
          (Hom.ofIsogeny (variableChangeIsogeny C hC_aff))) =
      Hom.ofIsogeny ((variableChangeIsogeny v hv_aff).comp
        (baseChangeFrobenius K W₁.toAffine)) := by
  let σ := iterateFrobenius K p m
  have hW₁_fix := map_iterateFrobenius_baseChange_eq (K := K) hq W₁
  have hW₂_fix := map_iterateFrobenius_baseChange_eq (K := K) hq W₂
  have hFr₁ := iterateRelativeFrobeniusIsogeny_eq_baseChangeFrobenius (K := K) hq W₁
  have hFr₂ := iterateRelativeFrobeniusIsogeny_eq_baseChangeFrobenius (K := K) hq W₂
  have hnat := iterateRelativeFrobeniusIsogeny_comp p (variableChangeIsogeny C hC_aff) m
  have hCσ : C.map σ • (W₁⁄K).toAffine = (W₂⁄K).toAffine := by
    have h1 : (C.map σ) • ((W₁⁄K).map σ) = (W₂⁄K).map σ := by rw [map_variableChange, hC]
    rw [hW₁_fix, hW₂_fix] at h1
    exact congrArg WeierstrassCurve.toAffine h1
  have hstep :
      (baseChangeFrobenius K W₂.toAffine).comp (variableChangeIsogeny C hC_aff) =
        (variableChangeIsogeny (C.map σ) hCσ).comp (baseChangeFrobenius K W₁.toAffine) := by
    rw [← hFr₁, ← hFr₂]
    have hCm : C.map σ • (W₁⁄K).toAffine.map σ = (W₂⁄K).toAffine.map σ := by
      rw [map_variableChange]; exact congrArg (·.map σ) hC_aff
    have hcast : ∀ {V₁ V₂ : WeierstrassCurve.Affine K}
        (f₁ : (W₂⁄K).toAffine.map σ = V₁) (f₂ : (W₁⁄K).toAffine.map σ = V₂)
        (ψ₁ : TauCeti.Isogeny (W₂⁄K).toAffine ((W₂⁄K).toAffine.map σ))
        (ψ₂ : TauCeti.Isogeny (W₁⁄K).toAffine ((W₁⁄K).toAffine.map σ))
        (hc₁ : C.map σ • (W₁⁄K).toAffine.map σ = (W₂⁄K).toAffine.map σ)
        (hc₂ : C.map σ • V₂ = V₁),
        ψ₁.comp (variableChangeIsogeny C hC_aff) =
          (variableChangeIsogeny (C.map σ) hc₁).comp ψ₂ →
        (castCodomain f₁ ψ₁).comp (variableChangeIsogeny C hC_aff) =
          (variableChangeIsogeny (C.map σ) hc₂).comp (castCodomain f₂ ψ₂) := by
      rintro _ _ rfl rfl _ _ _ _ h; exact h
    refine hcast (congrArg WeierstrassCurve.toAffine hW₂_fix)
      (congrArg WeierstrassCurve.toAffine hW₁_fix) _ _ hCm hCσ ?_
    rw [hnat, TauCeti.DeuringReduction.map_variableChangeIsogeny σ C hC_aff hCm]
  rw [Hom.ofIsogeny_comp_ofIsogeny, Hom.ofIsogeny_comp_ofIsogeny,
    TauCeti.Isogeny.comp_assoc, hstep,
    ← TauCeti.Isogeny.comp_assoc, ← TauCeti.Isogeny.comp_assoc,
    variableChangeIsogeny_comp, variableChangeIsogeny_comp]
  have hv_eq : ∀ hp1,
      variableChangeIsogeny (C⁻¹ * u * C.map σ) hp1 = variableChangeIsogeny v hv_aff :=
    fun _ ↦ (variableChangeIsogeny_inj _ _ _ _).2 huv
  rw [hv_eq]

private lemma baseChangeFrobenius_charpoly {K₀ K : Type*} [Field K₀] [Finite K₀] [Field K]
    [Algebra K₀ K] (W : WeierstrassCurve K₀) [W.IsElliptic] :
    Hom.ofIsogeny (baseChangeFrobenius K W.toAffine) ^ 2 -
      W.frobeniusTrace • Hom.ofIsogeny (baseChangeFrobenius K W.toAffine) +
      (Nat.card K₀ : ℤ) • 1 = 0 := by
  have h0 := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W.toAffine
  rw [← Hom.mul_def, ← sq, ← Hom.one_def, ← natCast_zsmul] at h0
  have hcp := congrArg (Hom.mapRingHom (W₁ := W.toAffine) (algebraMap K₀ K)) h0
  simp only [Hom.mapRingHom_apply, map_sub, map_pow, map_zsmul, map_one,
    Hom.ofIsogeny_map, ← baseChangeFrobenius_def] at hcp
  have heq : Hom.ofIsogeny (baseChangeFrobenius K W.toAffine) ^ 2 =
      W.frobeniusTrace • Hom.ofIsogeny (baseChangeFrobenius K W.toAffine) -
        (Nat.card K₀ : ℤ) • 1 := hcp
  rw [heq]
  abel

private theorem exists_twist_with_frobenius_eq {F : Type*} [Field F] [Finite F]
    {p a : ℕ} [Fact p.Prime] [CharP F p] [ExpChar (AlgebraicClosure F) p]
    (hq : Nat.card F = p ^ a) (W₁ : WeierstrassCurve F) [W₁.IsElliptic]
    (u : VariableChange (AlgebraicClosure F))
    (hu : u • (W₁⁄(AlgebraicClosure F)) = W₁⁄(AlgebraicClosure F)) :
    ∃ (W₂ : WeierstrassCurve F) (_ : W₂.IsElliptic) (C : VariableChange (AlgebraicClosure F)),
      C • (W₂⁄(AlgebraicClosure F)) = W₁⁄(AlgebraicClosure F) ∧
      u = C * (C.map (iterateFrobenius (AlgebraicClosure F) p a))⁻¹ := by
  classical
  let Kbar := AlgebraicClosure F
  have _ : CharP Kbar p := charP_of_injective_ringHom (algebraMap F Kbar).injective p
  let _ := Fintype.ofFinite F
  let S : Set Kbar := {(u.u : Kbar), ((u.u⁻¹ : Kbarˣ) : Kbar), u.r, u.s, u.t}
  have _ : Finite S :=
    ((((Set.finite_singleton _).insert _).insert _).insert _ |>.insert _).to_subtype
  let E₀ : IntermediateField F Kbar := IntermediateField.adjoin F S
  have _ : FiniteDimensional F E₀ :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have _ : Finite E₀ := Module.finite_of_finite F
  let u₀ : VariableChange E₀ :=
    ⟨{ val := ⟨(u.u : Kbar), IntermediateField.subset_adjoin F S (by simp [S])⟩
       inv := ⟨((u.u⁻¹ : Kbarˣ) : Kbar), IntermediateField.subset_adjoin F S (by simp [S])⟩
       val_inv := Subtype.ext u.u.mul_inv
       inv_val := Subtype.ext u.u.inv_mul },
     ⟨u.r, IntermediateField.subset_adjoin F S (by simp [S])⟩,
     ⟨u.s, IntermediateField.subset_adjoin F S (by simp [S])⟩,
     ⟨u.t, IntermediateField.subset_adjoin F S (by simp [S])⟩⟩
  have hu₀_map : u₀.map E₀.val.toRingHom = u := by ext <;> rfl
  have hu₀_stab : u₀ • (W₁⁄E₀) = W₁⁄E₀ := by
    refine WeierstrassCurve.map_injective E₀.val.injective ?_
    dsimp only
    rw [← map_variableChange, hu₀_map]
    have hW : (W₁⁄E₀).map E₀.val.toRingHom = W₁⁄Kbar := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]; rfl
    rw [hW, hu]
  let d₀ : ℕ := Module.finrank F E₀
  have hd₀_pos : 0 < d₀ := Module.finrank_pos
  let φq : E₀ ≃ₐ[F] E₀ := FiniteField.frobeniusAlgEquivOfAlgebraic F E₀
  have hφq_pow : φq ^ d₀ = 1 := by
    dsimp only [d₀]
    rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F E₀]
    exact pow_orderOf_eq_one φq
  let g : ℕ → VariableChange E₀ := Nat.rec 1 (fun _ acc ↦ u₀ * acc.map φq.toRingHom)
  have hg_add : ∀ j k, g (j + k) = g j * (g k).map (φq ^ j : E₀ ≃ₐ[F] E₀).toRingHom := by
    intro j
    induction j with
    | zero =>
      intro k
      rw [zero_add, pow_zero]
      change g k = 1 * (g k).map (1 : E₀ ≃ₐ[F] E₀).toRingHom
      rw [one_mul]
      exact (VariableChange.map_id (g k)).symm
    | succ j ih =>
      intro k
      rw [Nat.add_right_comm j 1 k]
      change u₀ * (g (j + k)).map φq.toRingHom =
        u₀ * (g j).map φq.toRingHom * (g k).map (φq ^ (j + 1)).toRingHom
      rw [ih k, VariableChange.map_mul, VariableChange.map_map, ← mul_assoc]
      have hring : φq.toRingHom.comp (φq ^ j : E₀ ≃ₐ[F] E₀).toRingHom =
          (φq ^ (j + 1) : E₀ ≃ₐ[F] E₀).toRingHom := RingHom.ext fun x ↦ by
        change φq ((φq ^ j) x) = (φq ^ (j + 1)) x; rw [pow_succ', AlgEquiv.mul_apply]
      rw [hring]
  have hg_stab : ∀ k, g k • (W₁⁄E₀) = W₁⁄E₀ := by
    intro k
    induction k with
    | zero => exact one_smul _ _
    | succ k ih =>
      change (u₀ * (g k).map φq.toRingHom) • (W₁⁄E₀) = W₁⁄E₀
      have hWφ : (W₁⁄E₀).map φq.toRingHom = W₁⁄E₀ :=
        WeierstrassCurve.map_baseChange W₁ φq.toAlgHom
      rw [mul_smul, ← hWφ, map_variableChange, ih, hWφ, hu₀_stab]
  let N : VariableChange E₀ := g d₀
  have _ : Finite (VariableChange E₀) :=
    Finite.of_equiv (E₀ˣ × E₀ × E₀ × E₀)
      { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
        invFun := fun C ↦ (C.u, C.r, C.s, C.t)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hr_pos : 0 < orderOf N := orderOf_pos_iff.mpr (isOfFinOrder_of_finite N)
  let r : ℕ := orderOf N
  have hg_mul : ∀ m, g (m * d₀) = N ^ m := by
    intro m
    induction m with
    | zero => simp [g]
    | succ m ih =>
      rw [Nat.succ_mul, add_comm, hg_add, ih, hφq_pow]
      have hid : (N ^ m).map (1 : E₀ ≃ₐ[F] E₀).toRingHom = N ^ m := VariableChange.map_id _
      rw [hid, pow_succ']
  have hg_d : g (r * d₀) = 1 := by rw [hg_mul, pow_orderOf_eq_one N]
  let d : ℕ := r * d₀
  have _ : NeZero d := ⟨(Nat.mul_pos hr_pos hd₀_pos).ne'⟩
  let E := FiniteField.Extension F p d
  have hd_finrank : Module.finrank F E = d := FiniteField.finrank_extension F p d
  obtain ⟨ι₀⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (show Module.finrank F E₀ ∣ Module.finrank F E by rw [hd_finrank]; exact dvd_mul_left d₀ r)
  let τ : Gal(E/F) := FiniteField.Extension.frob F p d
  have hτ_comm : ∀ x : E₀, τ (ι₀ x) = ι₀ (φq x) := fun x ↦ by
    rw [FiniteField.Extension.frob_apply, Nat.card_eq_fintype_card, ← map_pow]; rfl
  have hτ_pow_comm : ∀ (k : ℕ) (x : E₀), (τ ^ k) (ι₀ x) = ι₀ ((φq ^ k) x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [pow_succ', AlgEquiv.mul_apply, ih, hτ_comm, pow_succ', AlgEquiv.mul_apply]
  have hτ_d : τ ^ d = 1 := by
    ext x
    rw [FiniteField.Extension.frob_iterate_apply, AlgEquiv.one_apply,
      ← FiniteField.natCard_extension F p d]
    let _ := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card x
  let gE : ℕ → VariableChange E := fun k ↦ (g k).map ι₀.toRingHom
  have hgE_add : ∀ j k, gE (j + k) = gE j * (gE k).map (τ ^ j : Gal(E/F)).toRingHom := by
    intro j k; dsimp only [gE]
    rw [hg_add j k, VariableChange.map_mul, VariableChange.map_map, VariableChange.map_map]
    congr 2; ext x; exact (hτ_pow_comm j x).symm
  have hgE_d : gE d = 1 := by dsimp only [gE, d]; rw [hg_d, VariableChange.map_one]
  have hgE_mod : ∀ k, gE (k % d) = gE k := by
    intro k
    have hmul_d : ∀ m, gE (m * d) = 1 := by
      intro m
      induction m with
      | zero => simp [gE, g]
      | succ m ih =>
        rw [Nat.succ_mul, add_comm, hgE_add, hgE_d, ih, one_mul, VariableChange.map_one]
    conv_rhs => rw [← Nat.div_add_mod k d, mul_comm, hgE_add, hmul_d, one_mul]
    have hpow : τ ^ (k / d * d) = 1 := by rw [mul_comm, pow_mul, hτ_d, one_pow]
    rw [hpow]; exact (VariableChange.map_id _).symm
  have hsurj : ∀ σ : Gal(E/F), ∃ i < d, τ ^ i = σ :=
    FiniteField.Extension.exists_frob_pow_eq F p d
  let f : Gal(E/F) → VariableChange E := fun σ ↦ gE (Classical.choose (hsurj σ))
  have hf_pow : ∀ k, f (τ ^ k) = gE k := by
    intro k
    have hord_τ : orderOf τ = d := by
      have h1 : τ = FiniteField.frobeniusAlgEquivOfAlgebraic F E := by
        ext x; rw [FiniteField.Extension.frob_apply, Nat.card_eq_fintype_card]; rfl
      rw [h1, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hd_finrank]
    have hmod_eq : Classical.choose (hsurj (τ ^ k)) % d = k % d := by
      have hmod := pow_eq_pow_iff_modEq.mp (Classical.choose_spec (hsurj (τ ^ k))).2
      rwa [hord_τ] at hmod
    dsimp only [f]; rw [← hgE_mod (Classical.choose (hsurj (τ ^ k))), hmod_eq, hgE_mod]
  have hf_coc : ∀ σ₁ σ₂ : Gal(E/F), f (σ₁ * σ₂) = f σ₁ * (f σ₂).map (σ₁ : E →+* E) := by
    intro σ₁ σ₂
    obtain ⟨i, -, rfl⟩ := hsurj σ₁
    obtain ⟨j, -, rfl⟩ := hsurj σ₂
    rw [← pow_add, hf_pow, hf_pow, hf_pow, hgE_add]; rfl
  have hf_stab : ∀ σ : Gal(E/F), f σ • (W₁⁄E) = W₁⁄E := by
    intro σ; dsimp only [f, gE]
    have hW : (W₁⁄E₀).map ι₀.toRingHom = W₁⁄E := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1; exact ι₀.comp_algebraMap
    rw [← hW, map_variableChange, hg_stab]
  have hf_lc : IsLocallyConstant f := by
    have _ : DiscreteTopology Gal(E/F) :=
      krullTopology_discreteTopology_of_finiteDimensional F E
    exact IsLocallyConstant.of_discrete f
  obtain ⟨C_E, hC_E⟩ := VariableChange.exists_eq_mul_map_inv hf_lc hf_coc
  have hfix : ∀ σ : Gal(E/F),
      (C_E⁻¹ • (W₁⁄E)).map (σ : E →+* E) = C_E⁻¹ • (W₁⁄E) := fun σ ↦ by
    have hσ : C_E.map (σ : E →+* E) = (f σ)⁻¹ * C_E := by rw [hC_E σ]; group
    have hWσ : (W₁⁄E).map (σ : E →+* E) = W₁⁄E :=
      WeierstrassCurve.map_baseChange W₁ σ.toAlgHom
    rw [← map_variableChange, VariableChange.map_inv, hσ, hWσ, mul_inv_rev, inv_inv, mul_smul,
      hf_stab]
  obtain ⟨W₂, hW₂_eq⟩ :=
    (WeierstrassCurve.mem_range_baseChange_iff_fixed (C_E⁻¹ • (W₁⁄E))).2 hfix
  have hC_E_smul : C_E • (W₂⁄E) = W₁⁄E := by
    have hW₂_eq' : W₂⁄E = C_E⁻¹ • (W₁⁄E) := hW₂_eq; rw [hW₂_eq', smul_inv_smul]
  let _ : Algebra E₀ E := ι₀.toRingHom.toAlgebra
  let ιE : E →ₐ[E₀] Kbar := IsAlgClosed.lift
  have hιE_F : ∀ x : F, ιE (algebraMap F E x) = algebraMap F Kbar x := fun x ↦ by
    have h1 : algebraMap F E x = algebraMap E₀ E (algebraMap F E₀ x) := by
      change algebraMap F E x = ι₀ (algebraMap F E₀ x); rw [AlgHom.commutes]
    rw [h1, AlgHom.commutes]; rfl
  let C : VariableChange Kbar := C_E.map ιE.toRingHom
  have hC_smul : C • (W₂⁄Kbar) = W₁⁄Kbar := by
    have hW₂_map : (W₂⁄E).map ιE.toRingHom = W₂⁄Kbar := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1; ext x; exact hιE_F x
    have hW₁_map : (W₁⁄E).map ιE.toRingHom = W₁⁄Kbar := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1; ext x; exact hιE_F x
    rw [← hW₂_map, ← hW₁_map, map_variableChange, hC_E_smul]
  have hW₂_ell : W₂.IsElliptic := by
    have h1 : (W₂⁄Kbar).IsElliptic := by
      have : (W₁⁄Kbar).IsElliptic := inferInstanceAs (W₁.map _).IsElliptic
      have h2 : (C⁻¹ • (W₁⁄Kbar)).IsElliptic := inferInstance
      rwa [← hC_smul, inv_smul_smul] at h2
    exact ⟨isUnit_iff_ne_zero.2 fun h0 ↦ h1.isUnit.ne_zero (by
      change (W₂.map (algebraMap F Kbar)).Δ = 0; rw [WeierstrassCurve.map_Δ, h0, map_zero])⟩
  have hu_eq : u = C * (C.map (iterateFrobenius Kbar p a))⁻¹ := by
    have h1 := hC_E τ
    have hfτ : f τ = u₀.map ι₀.toRingHom := by
      have h1' : f (τ ^ 1) = gE 1 := hf_pow 1
      rw [pow_one] at h1'; rw [h1']
      change (u₀ * (1 : VariableChange E₀).map φq.toRingHom).map ι₀.toRingHom = _
      rw [VariableChange.map_one, mul_one]
    rw [hfτ] at h1
    have h2 := congrArg (VariableChange.map · ιE.toRingHom) h1
    rw [VariableChange.map_mul, VariableChange.map_inv, VariableChange.map_map,
      VariableChange.map_map] at h2
    have hL : u₀.map (ιE.toRingHom.comp ι₀.toRingHom) = u := by
      have hc : ιE.toRingHom.comp ι₀.toRingHom = E₀.val.toRingHom := RingHom.ext fun x ↦ by
        change ιE (algebraMap E₀ E x) = x.val; rw [AlgHom.commutes]; rfl
      rw [hc, hu₀_map]
    have hR : C_E.map (ιE.toRingHom.comp (τ : E →+* E)) =
        C.map (iterateFrobenius Kbar p a) := by
      dsimp only [C]; rw [VariableChange.map_map]; congr 1; exact RingHom.ext fun x ↦ by
        change ιE (τ x) = iterateFrobenius Kbar p a (ιE x)
        rw [FiniteField.Extension.frob_apply, hq, map_pow, iterateFrobenius_def]
    rwa [hL, hR] at h2
  exact ⟨W₂, hW₂_ell, C, hC_smul, hu_eq⟩

private theorem exists_isElliptic_frobeniusTrace_eq_of_varCh_comp_frobenius_quadratic
    {F : Type*} [Field F] [Finite F] {p a : ℕ} (hp : p.Prime) [CharP F p]
    (hq : Nat.card F = p ^ a) (W₁ : WeierstrassCurve F) [W₁.IsElliptic]
    (u : VariableChange (AlgebraicClosure F))
    (hu : u • (W₁⁄(AlgebraicClosure F)) = W₁⁄(AlgebraicClosure F))
    {β : ℤ}
    (hψ : let Kbar := AlgebraicClosure F
      have hu_aff : u • (W₁⁄Kbar).toAffine = (W₁⁄Kbar).toAffine :=
        congrArg WeierstrassCurve.toAffine hu
      let ψ : Hom (W₁⁄Kbar).toAffine (W₁⁄Kbar).toAffine :=
        Hom.ofIsogeny ((variableChangeIsogeny u hu_aff).comp (baseChangeFrobenius Kbar W₁.toAffine))
      ψ ^ 2 - β • ψ + ((p : ℤ) ^ a) • 1 = 0) :
    ∃ (W₂ : WeierstrassCurve F) (_ : W₂.IsElliptic), W₂.frobeniusTrace = β := by
  classical
  let Kbar := AlgebraicClosure F
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP Kbar p := charP_of_injective_ringHom (algebraMap F Kbar).injective p
  have _ : ExpChar Kbar p := ExpChar.prime hp
  obtain ⟨W₂, hW₂, C, hC, hu_cob⟩ := exists_twist_with_frobenius_eq hq W₁ u hu
  have hC_aff : C • (W₂⁄Kbar).toAffine = (W₁⁄Kbar).toAffine :=
    congrArg WeierstrassCurve.toAffine hC
  have hCi_aff : C⁻¹ • (W₁⁄Kbar).toAffine = (W₂⁄Kbar).toAffine := by
    rw [← hC_aff, inv_smul_smul]
  have huv : C⁻¹ * u * C.map (iterateFrobenius Kbar p a) = 1 := by
    rw [hu_cob]; dsimp only [Kbar]; group
  have hconj_iso := conjugate_varCh_comp_baseChangeFrobenius (p := p) (m := a) hq hC huv
    (hC_aff := hC_aff) (hCi_aff := hCi_aff)
    (hu_aff := congrArg WeierstrassCurve.toAffine hu)
    (hv_aff := congrArg WeierstrassCurve.toAffine (one_smul _ (W₂⁄Kbar)))
  have hvar1 : ∀ hp1,
      variableChangeIsogeny (1 : VariableChange Kbar) hp1 =
        TauCeti.Isogeny.id (W₂⁄Kbar).toAffine :=
    fun _ ↦ variableChangeIsogeny_one _
  rw [hvar1 _, TauCeti.Isogeny.id_comp] at hconj_iso
  let π₂ : Hom (W₂⁄Kbar).toAffine (W₂⁄Kbar).toAffine :=
    Hom.ofIsogeny (baseChangeFrobenius Kbar W₂.toAffine)
  have hconj := TauCeti.DeuringReduction.conjugate_quadratic C⁻¹ hCi_aff hψ
  have hinv : variableChangeIsogeny C⁻¹⁻¹ (by rw [← hCi_aff, inv_smul_smul]) =
      variableChangeIsogeny C hC_aff :=
    (variableChangeIsogeny_inj _ _ _ _).2 (inv_inv C)
  have hπ₂_quad : π₂ ^ 2 - β • π₂ + ((p : ℤ) ^ a) • 1 = 0 := by
    simpa only [π₂, hconj_iso, hinv] using hconj
  have hcp := baseChangeFrobenius_charpoly (K := Kbar) W₂
  rw [hq, Nat.cast_pow] at hcp
  have hsub : (W₂.frobeniusTrace - β) • π₂ = 0 := by
    rw [sub_smul]
    calc W₂.frobeniusTrace • π₂ - β • π₂
        = (π₂ ^ 2 - β • π₂ + ((p : ℤ) ^ a) • 1) -
            (π₂ ^ 2 - W₂.frobeniusTrace • π₂ + ((p : ℤ) ^ a) • 1) := by abel
      _ = 0 := by rw [hπ₂_quad, hcp, sub_zero]
  rw [zsmul_eq_mul] at hsub
  have h0 : ((W₂.frobeniusTrace - β : ℤ) : Hom (W₂⁄Kbar).toAffine (W₂⁄Kbar).toAffine) = 0 :=
    (mul_eq_zero.mp hsub).resolve_right (Hom.ofIsogeny_ne_zero _)
  rw [Int.cast_eq_zero] at h0
  exact ⟨W₂, hW₂, sub_eq_zero.mp h0⟩

private theorem exists_isElliptic_frobeniusTrace_pm_of_varCh_comp_frobenius_quadratic
    {F : Type*} [Field F] [Finite F] {p a : ℕ} (hp : p.Prime) [CharP F p]
    (hq : Nat.card F = p ^ a) (W₁ : WeierstrassCurve F) [W₁.IsElliptic]
    (u : VariableChange (AlgebraicClosure F))
    (hu : u • (W₁⁄(AlgebraicClosure F)) = W₁⁄(AlgebraicClosure F))
    {γ β : ℤ} (hβ : β = γ ∨ β = -γ)
    (hψ : let Kbar := AlgebraicClosure F
      have hu_aff : u • (W₁⁄Kbar).toAffine = (W₁⁄Kbar).toAffine :=
        congrArg WeierstrassCurve.toAffine hu
      let ψ : Hom (W₁⁄Kbar).toAffine (W₁⁄Kbar).toAffine :=
        Hom.ofIsogeny ((variableChangeIsogeny u hu_aff).comp (baseChangeFrobenius Kbar W₁.toAffine))
      ψ ^ 2 - γ • ψ + ((p : ℤ) ^ a) • 1 = 0) :
    ∃ (W₂ : WeierstrassCurve F) (_ : W₂.IsElliptic), W₂.frobeniusTrace = β := by
  obtain ⟨W₂, hW₂, htr⟩ :=
    exists_isElliptic_frobeniusTrace_eq_of_varCh_comp_frobenius_quadratic hp hq W₁ u hu hψ
  rcases hβ with rfl | rfl
  · exact ⟨W₂, hW₂, htr⟩
  · obtain ⟨W₃, hW₃, htr₃⟩ := exists_isElliptic_frobeniusTrace_neg_of_isElliptic hp W₂
    exact ⟨W₃, hW₃, htr₃.trans (congrArg Neg.neg htr)⟩

end GaloisTwist

/-! ### Case (1): Ordinary traces `Int.gcd β p = 1` -/

section OrdinaryRealization

private theorem exists_fundamental_factorization (M : ℕ) (hM : 0 < M)
    (hM4 : M % 4 = 0 ∨ M % 4 = 3) :
    ∃ (f D_K : ℕ), 0 < f ∧ 0 < D_K ∧ (D_K % 4 = 0 ∨ D_K % 4 = 3) ∧
      (∀ d : ℕ, 0 < d → d ^ 2 ∣ D_K →
        ((D_K / d ^ 2) % 4 = 0 ∨ (D_K / d ^ 2) % 4 = 3) → d = 1) ∧
      f ^ 2 * D_K = M := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hfund : ∀ d : ℕ, 0 < d → d ^ 2 ∣ M →
        ((M / d ^ 2) % 4 = 0 ∨ (M / d ^ 2) % 4 = 3) → d = 1
    · exact ⟨1, M, Nat.one_pos, hM, hM4, hfund, by ring⟩
    · push Not at hfund
      obtain ⟨d, hd_pos, hd_dvd, hmod', hd_ne⟩ := hfund
      have hd2 : 2 ≤ d := by omega
      have hd_sq : 4 ≤ d ^ 2 := by nlinarith
      have hM'_pos : 0 < M / d ^ 2 := Nat.div_pos (Nat.le_of_dvd hM hd_dvd) (by positivity)
      have hM'_lt : M / d ^ 2 < M := Nat.div_lt_self hM (by omega)
      obtain ⟨f', D_K, hf'_pos, hD_pos, hD_mod, hD_fund, hprod⟩ :=
        ih (M / d ^ 2) hM'_lt hM'_pos hmod'
      refine ⟨d * f', D_K, Nat.mul_pos hd_pos hf'_pos, hD_pos, hD_mod, hD_fund, ?_⟩
      calc (d * f') ^ 2 * D_K = d ^ 2 * (f' ^ 2 * D_K) := by ring
        _ = d ^ 2 * (M / d ^ 2) := by rw [hprod]
        _ = M := Nat.mul_div_cancel' hd_dvd

private theorem exists_isElliptic_frobeniusTrace_eq_of_gcd_eq_one {F : Type*} [Field F]
    [Finite F] {p a : ℕ} (hp : p.Prime) [CharP F p] (ha : 0 < a)
    (hq : Nat.card F = p ^ a) {β : ℤ} (hHasse : β ^ 2 ≤ 4 * (p : ℤ) ^ a)
    (hgcd : Int.gcd β p = 1) :
    ∃ (W : WeierstrassCurve F) (_ : W.IsElliptic), W.frobeniusTrace = β := by
  have hp_not_dvd : ¬ (p : ℤ) ∣ β := by
    intro hdvd
    have h1 : (p : ℤ) ∣ (Int.gcd β p : ℤ) := Int.dvd_coe_gcd hdvd (dvd_refl (p : ℤ))
    rw [hgcd, Nat.cast_one] at h1
    have := Int.le_of_dvd zero_lt_one h1
    have := hp.two_le
    omega
  have hlt : β ^ 2 < 4 * (p : ℤ) ^ a := by
    refine lt_of_le_of_ne hHasse fun heq ↦ hp_not_dvd ?_
    have hp_dvd_pow : (p : ℤ) ∣ (p : ℤ) ^ a := dvd_pow_self (p : ℤ) ha.ne'
    exact Int.Prime.dvd_pow' hp (by rw [heq]; exact dvd_mul_of_dvd_right hp_dvd_pow 4)
  let M : ℕ := (4 * (p : ℤ) ^ a - β ^ 2).toNat
  have hM_coe : (M : ℤ) = 4 * (p : ℤ) ^ a - β ^ 2 := Int.toNat_of_nonneg (by omega)
  have hM_mod : M % 4 = 0 ∨ M % 4 = 3 := by
    have hβ2 : β ^ 2 % 4 = 0 ∨ β ^ 2 % 4 = 1 := by
      rcases Int.emod_two_eq_zero_or_one β with h0 | h1
      · left
        obtain ⟨k, rfl⟩ : ∃ k, β = 2 * k := ⟨β / 2, by omega⟩
        rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]; omega
      · right
        obtain ⟨k, rfl⟩ : ∃ k, β = 2 * k + 1 := ⟨β / 2, by omega⟩
        rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]; omega
    omega
  obtain ⟨f, D_K, hf_pos, hD_pos, hD_mod, hfund, hprod⟩ :=
    exists_fundamental_factorization M (by omega) hM_mod
  have hnorm : (f : ℤ) ^ 2 * (D_K : ℤ) = 4 * (Nat.card F : ℤ) - β ^ 2 := by
    rw [hq, Nat.cast_pow, ← hM_coe, ← hprod]; push_cast; ring
  obtain ⟨c, hc⟩ := TauCeti.DeuringExistence.nonempty_curveFiber_of_fundamental
    hp hp_not_dvd hf_pos hD_pos hD_mod hfund hnorm
  obtain ⟨⟨W, hW⟩, rfl⟩ := Quotient.exists_rep c
  refine ⟨W, hW, ?_⟩
  have htr := (TauCeti.IdealAction.mem_curveFiber.mp hc).1
  rwa [TauCeti.BurnsideMass.IsoClass.frobeniusTrace_mk] at htr

end OrdinaryRealization

/-! ### Base supersingular models over `𝔽_p` and Case (5) / Case (2) -/

section SupersingularBaseAndEndomorphisms

private lemma frobeniusPowTrace_of_trace_zero_even {p : ℕ} [Fact p.Prime]
    (W₀ : WeierstrassCurve (ZMod p)) [W₀.IsElliptic] (htr : W₀.frobeniusTrace = 0) (m : ℕ) :
    W₀.frobeniusPowTrace (2 * m) = 2 * (-1 : ℤ) ^ m * (p : ℤ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add, mul_one, W₀.frobeniusPowTrace_add_two (2 * m), htr, zero_mul, zero_sub,
      Nat.card_zmod, ih]
    ring

private lemma frobeniusPowTrace_of_trace_zero_odd {p : ℕ} [Fact p.Prime]
    (W₀ : WeierstrassCurve (ZMod p)) [W₀.IsElliptic] (htr : W₀.frobeniusTrace = 0) (k : ℕ) :
    W₀.frobeniusPowTrace (2 * k + 1) = 0 := by
  induction k with
  | zero => rw [mul_zero, zero_add, frobeniusPowTrace_one, htr]
  | succ k ih =>
    have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
    rw [heq, W₀.frobeniusPowTrace_add_two, htr, zero_mul, zero_sub, ih, mul_zero, neg_zero]

private lemma zmod_two_trace_zero :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let W : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩
    W.IsElliptic ∧ W.frobeniusTrace = 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let W : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩
  have hpc : W.pointCount = 3 := by
    rw [pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun P : ZMod 2 × ZMod 2 ↦ P.2 ^ 2 + P.2 = P.1 ^ 3) fun P ↦ by
        rw [Affine.equation_iff]; simp [W]), Nat.card_eq_fintype_card]; decide
  exact ⟨by rw [isElliptic_iff]; decide, by rw [frobeniusTrace_def, hpc, Nat.card_zmod]; norm_num⟩

private lemma zmod_three_trace_zero :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let W : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, 0⟩
    W.IsElliptic ∧ W.frobeniusTrace = 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let W : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, 0⟩
  have hpc : W.pointCount = 4 := by
    rw [pointCount_def, Nat.card_congr (Equiv.subtypeEquivRight
      (q := fun P : ZMod 3 × ZMod 3 ↦ P.2 ^ 2 = P.1 ^ 3 - P.1) fun P ↦ by
        rw [Affine.equation_iff]; simp [W]), Nat.card_eq_fintype_card]; decide
  exact ⟨by rw [isElliptic_iff]; decide, by rw [frobeniusTrace_def, hpc, Nat.card_zmod]; norm_num⟩

private theorem exists_zmod_supersingular_trace_zero {p : ℕ} [Fact p.Prime] :
    ∃ (W₀ : WeierstrassCurve (ZMod p)) (_ : W₀.IsElliptic), W₀.frobeniusTrace = 0 := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨hE, htr⟩ := zmod_two_trace_zero
    exact ⟨⟨0, 0, 1, 0, 0⟩, hE, htr⟩
  by_cases hp3 : p = 3
  · subst hp3
    obtain ⟨hE, htr⟩ := zmod_three_trace_zero
    exact ⟨⟨0, 0, 0, -1, 0⟩, hE, htr⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hp2
    · omega
  obtain ⟨W₀, hW₀, hss⟩ := TauCeti.DeuringReduction.exists_supersingular_of_prime (F := ZMod p) hp
  exact ⟨W₀, hW₀, TauCeti.SupersingularMass.frobeniusTrace_eq_zero_of_isSupersingular_odd
    hp hp5 (by rw [Nat.card_zmod, mul_zero, zero_add, pow_one]) W₀ hss⟩

private theorem baseChangeFrobenius_eq_zsmul_id_of_even {F : Type*} [Field F] [Finite F]
    {p m : ℕ} [Fact p.Prime] (hq : Nat.card F = p ^ (2 * m))
    (W₀ : WeierstrassCurve (ZMod p)) [W₀.IsElliptic] (htr : W₀.frobeniusTrace = 0)
    [Algebra (ZMod p) F] :
    Hom.ofIsogeny (baseChangeFrobenius (AlgebraicClosure F) (W₀.baseChange F).toAffine) =
      ((-1 : ℤ) ^ m * (p : ℤ) ^ m) • 1 := by
  have hp : p.Prime := Fact.out
  let Kbar := AlgebraicClosure F
  let W₁ := W₀.baseChange F
  let ε : ℤ := (-1 : ℤ) ^ m * (p : ℤ) ^ m
  have hfin : Module.finrank (ZMod p) F = 2 * m := by
    have hpow := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
    rw [Nat.card_zmod, hq] at hpow
    exact (Nat.pow_right_injective hp.two_le hpow).symm
  have hW₁_tr : W₁.frobeniusTrace = 2 * ε := by
    rw [← W₀.frobeniusPowTrace_finrank F, hfin, frobeniusPowTrace_of_trace_zero_even W₀ htr m]
    dsimp [ε]; ring
  let π₀ : Hom W₁.toAffine W₁.toAffine := Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine)
  have hπ₀_deg : (π₀.degree : ℤ) = ε ^ 2 := by
    rw [Hom.degree_ofIsogeny, degree_frobeniusIsogeny, hq, Nat.cast_pow]
    have h1 : ((-1 : ℤ) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow]
    dsimp only [ε]
    rw [mul_pow, h1, one_mul, ← pow_mul, mul_comm m 2]
  have hsum : π₀ + π₀.dual = (2 * ε) • 1 := by
    rw [Hom.dual_ofIsogeny, dual_frobeniusIsogeny, Hom.one_def,
      ofIsogeny_frobeniusIsogeny_add_ofIsogeny_dualFrobeniusIsogeny, hW₁_tr]
  have hdual_self : π₀.dual * π₀ = (ε ^ 2) • (1 : Hom W₁.toAffine W₁.toAffine) := by
    rw [Hom.mul_def, Hom.dual_comp_self, ← Hom.one_def, ← natCast_zsmul, hπ₀_deg]
  have hprod : (π₀ - ε • 1).dual * (π₀ - ε • 1) = 0 := by
    rw [Hom.dual_sub, Hom.dual_zsmul, Hom.one_def, Hom.dual_id, ← Hom.one_def]
    simp only [zsmul_eq_mul, mul_one] at hsum hdual_self ⊢
    rw [sub_mul, mul_sub, mul_sub, hdual_self]
    have hcomm : (ε : Hom W₁.toAffine W₁.toAffine) * π₀ =
        π₀ * (ε : Hom W₁.toAffine W₁.toAffine) := Int.cast_comm ε π₀
    rw [hcomm]
    calc ((ε ^ 2 : ℤ) : Hom _ _) - π₀.dual * (ε : Hom _ _) -
          (π₀ * (ε : Hom _ _) - (ε : Hom _ _) * (ε : Hom _ _))
        = ((ε ^ 2 : ℤ) : Hom _ _) - (π₀ + π₀.dual) * (ε : Hom _ _) +
          ((ε ^ 2 : ℤ) : Hom _ _) := by
          rw [add_mul, Int.cast_pow, ← sq]; abel
      _ = 0 := by
          rw [hsum]; push_cast; simp only [two_mul, add_mul, sq]; abel
  have hdeg0 : ((π₀ - ε • 1).degree : ℤ) • Hom.id W₁.toAffine = 0 := by
    rwa [natCast_zsmul, ← Hom.dual_comp_self, ← Hom.mul_def]
  have hdeg_nat : (π₀ - ε • 1).degree = 0 := by
    have hdeg_z : ((π₀ - ε • 1).degree : ℤ) = 0 :=
      Hom.zsmul_id_injective (W₁ := W₁.toAffine) (by simpa using hdeg0)
    exact Int.natCast_eq_zero.mp hdeg_z
  have hπ₀_eq : π₀ = ε • 1 := sub_eq_zero.mp ((Hom.degree_eq_zero_iff _).mp hdeg_nat)
  have hmap := congrArg (Hom.mapRingHom (W₁ := W₁.toAffine) (algebraMap F Kbar)) hπ₀_eq
  dsimp only [π₀] at hmap
  rw [Hom.mapRingHom_apply, Hom.mapRingHom_apply, Hom.ofIsogeny_map,
    ← baseChangeFrobenius_def, Hom.map_zsmul, Hom.map_one] at hmap
  exact hmap

end SupersingularBaseAndEndomorphisms

/-! ### Cases (3), (6), and (4): Special endomorphisms and Frobenius twists -/

section SpecialCasesThreeSixFour

private lemma exists_root_quad {K : Type*} [Field K] [IsAlgClosed K] (b c : K) :
    ∃ x : K, x ^ 2 + b * x + c = 0 := by
  have hlt : (C b * X + C c : K[X]).degree < (X ^ 2 : K[X]).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt (by compute_degree!) (by decide)
  have hdeg : (X ^ 2 + (C b * X + C c) : K[X]).degree = 2 := by
    rw [degree_add_eq_left_of_degree_lt hlt, degree_X_pow]; norm_num
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ (by rw [hdeg]; decide)
  exact ⟨x, by simpa [add_assoc] using hx⟩

private lemma zmod_algebraMap_tower {F K : Type*} [Field F] [Field K] [Algebra F K] (p : ℕ)
    [NeZero p] [Algebra (ZMod p) F] [Algebra (ZMod p) K] (W : WeierstrassCurve (ZMod p)) :
    (W.baseChange F).baseChange K = W.baseChange K := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1
  ext x
  have hx : x = ((x.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val x).symm
  rw [RingHom.comp_apply]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [map_natCast, map_natCast, map_natCast]

private lemma frobeniusTrace_shortCurve_zero_one_of_mod_three_eq_two {p : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hp3 : p % 3 = 2) :
    (shortCurve (0 : ZMod p) 1).IsElliptic ∧ (shortCurve (0 : ZMod p) 1).frobeniusTrace = 0 := by
  have hp : p.Prime := Fact.out
  have hEll : (shortCurve (0 : ZMod p) 1).IsElliptic := by
    rw [isElliptic_iff, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆, isUnit_iff_ne_zero]
    intro h
    have h432 : ((-432 : ℤ) : ZMod p) = 0 := by push_cast; linear_combination h
    have hdvd : p ∣ 432 := Int.natCast_dvd.mp
      (dvd_neg.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (-432) p).mp h432))
    rcases hp.dvd_mul.mp (show p ∣ 2 ^ 4 * 3 ^ 3 from hdvd) with h2 | h3
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h3); omega
  let k : ℕ := (2 * p - 1) / 3
  have hk_eq : 3 * k = 2 * (p - 1) + 1 := by omega
  let cub : ZMod p ≃ ZMod p :=
    { toFun := fun x ↦ x ^ 3
      invFun := fun y ↦ y ^ k
      left_inv := fun x ↦ by
        dsimp only
        rw [← pow_mul, hk_eq, pow_add, pow_one, mul_comm 2 (p - 1), pow_mul]
        rcases eq_or_ne x 0 with rfl | hx
        · rw [zero_pow (by omega), zero_pow (by decide), zero_mul]
        · rw [ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]
      right_inv := fun y ↦ by
        dsimp only
        rw [← pow_mul, mul_comm k 3, hk_eq, pow_add, pow_one, mul_comm 2 (p - 1), pow_mul]
        rcases eq_or_ne y 0 with rfl | hy
        · rw [zero_pow (by omega), zero_pow (by decide), zero_mul]
        · rw [ZMod.pow_card_sub_one_eq_one hy, one_pow, one_mul] }
  let eqv : {P : ZMod p × ZMod p // (shortCurve (0 : ZMod p) 1).toAffine.Equation P.1 P.2} ≃
      ZMod p :=
    { toFun := fun P ↦ P.val.2
      invFun := fun y ↦ ⟨(cub.symm (y ^ 2 - 1), y), by
        rw [Affine.equation_iff]
        simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
          zero_mul, add_zero]
        have hcub := cub.apply_symm_apply (y ^ 2 - 1)
        change (cub.symm (y ^ 2 - 1)) ^ 3 = y ^ 2 - 1 at hcub
        linear_combination -hcub⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
        rw [Affine.equation_iff] at h
        simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, shortCurve_a₆,
          zero_mul, add_zero] at h
        ext
        · dsimp only
          have hxy : y ^ 2 - 1 = cub x := by change y ^ 2 - 1 = x ^ 3; linear_combination h
          rw [hxy, cub.symm_apply_apply]
        · rfl
      right_inv := fun _ ↦ rfl }
  have hpc : (shortCurve (0 : ZMod p) 1).pointCount = p + 1 := by
    rw [pointCount_def, Nat.card_congr eqv, Nat.card_zmod]
  exact ⟨hEll, by rw [frobeniusTrace_def, hpc, Nat.card_zmod]; push_cast; ring⟩

private lemma frobeniusTrace_curveX3SubX_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) :
    (TauCeti.CurveX3SubX.curve (ZMod p)).IsElliptic ∧
      (TauCeti.CurveX3SubX.curve (ZMod p)).frobeniusTrace = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have h2_ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp h0); omega
  have _ : NeZero (2 : ZMod p) := ⟨h2_ne⟩
  have hEll : (TauCeti.CurveX3SubX.curve (ZMod p)).IsElliptic := inferInstance
  let c (a : ZMod p) : ℕ := Fintype.card {y : ZMod p // y ^ 2 = a}
  have hnot_sq : ¬ IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.not.mpr (by omega)
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hc_pair : ∀ a : ZMod p, c a + c (-a) = 2 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      have hcard0 : c 0 = 1 := by
        dsimp [c]; rw [Fintype.card_eq_one_iff]
        exact ⟨⟨0, by simp⟩, fun ⟨y, hy⟩ ↦ Subtype.ext (sq_eq_zero_iff.mp hy)⟩
      rw [neg_zero, hcard0]
    · have hc_sq : ∀ b : ZMod p, b ≠ 0 → IsSquare b → c b = 2 := by
        intro b hb ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h0 ↦ hb (by rw [hr, h0, mul_zero])
        have hr_neg : r ≠ -r := fun h ↦
          hr0 (mul_left_cancel₀ h2_ne (by rw [mul_zero]; linear_combination h))
        let e2 : {y : ZMod p // y ^ 2 = b} ≃ Bool :=
          { toFun := fun ⟨y, _⟩ ↦ decide (y = r)
            invFun := fun t ↦ if t then ⟨r, by rw [sq, ← hr]⟩ else ⟨-r, by rw [neg_sq, sq, ← hr]⟩
            left_inv := fun ⟨y, hy⟩ ↦ by
              have hfac : (y - r) * (y + r) = 0 := by
                have hy2 : y ^ 2 = r ^ 2 := by rw [hy, hr, sq]
                linear_combination hy2
              rcases mul_eq_zero.mp hfac with h1 | h2
              · have := sub_eq_zero.mp h1; subst this; simp
              · have := eq_neg_of_add_eq_zero_left h2; subst this; simp [hr_neg.symm]
            right_inv := fun t ↦ by cases t <;> simp [hr_neg.symm] }
        exact Fintype.card_congr e2
      have hc_nsq : ∀ b : ZMod p, ¬ IsSquare b → c b = 0 := fun b hnb ↦ by
        dsimp [c]; rw [Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨y, hy⟩ ↦ hnb ⟨y, by rw [← hy, sq]⟩⟩
      have ha_pow : a ^ (Fintype.card (ZMod p) / 2) = 1 ∨
          a ^ (Fintype.card (ZMod p) / 2) = -1 := by
        have hsq : (a ^ (Fintype.card (ZMod p) / 2)) ^ 2 = 1 := by
          rw [← pow_mul, ZMod.card, show p / 2 * 2 = p - 1 by omega]
          exact ZMod.pow_card_sub_one_eq_one ha
        exact sq_eq_one_iff.mp hsq
      have hm1_pow : (-1 : ZMod p) ^ (Fintype.card (ZMod p) / 2) = -1 := by
        have hne : (-1 : ZMod p) ^ (Fintype.card (ZMod p) / 2) ≠ 1 := fun h ↦
          hnot_sq ((FiniteField.isSquare_iff hchar (by norm_num)).mpr h)
        have hsq : ((-1 : ZMod p) ^ (Fintype.card (ZMod p) / 2)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        exact (sq_eq_one_iff.mp hsq).resolve_left hne
      rcases ha_pow with h1 | hm1
      · have hsq_a : IsSquare a := (FiniteField.isSquare_iff hchar ha).mpr h1
        have hnsq_na : ¬ IsSquare (-a) := by
          rw [FiniteField.isSquare_iff hchar (neg_ne_zero.mpr ha), neg_eq_neg_one_mul, mul_pow,
            hm1_pow, h1, mul_one]
          intro h; exact h2_ne (by linear_combination -h)
        rw [hc_sq a ha hsq_a, hc_nsq (-a) hnsq_na]
      · have hnsq_a : ¬ IsSquare a := by
          rw [FiniteField.isSquare_iff hchar ha, hm1]
          intro h; exact h2_ne (by linear_combination -h)
        have hsq_na : IsSquare (-a) := by
          rw [FiniteField.isSquare_iff hchar (neg_ne_zero.mpr ha), neg_eq_neg_one_mul, mul_pow,
            hm1_pow, hm1]; ring
        rw [hc_nsq a hnsq_a, hc_sq (-a) (neg_ne_zero.mpr ha) hsq_na]
  let f : ZMod p → ZMod p := fun x ↦ x ^ 3 - x
  let sigEquiv :
      {P : ZMod p × ZMod p // (TauCeti.CurveX3SubX.curve (ZMod p)).toAffine.Equation P.1 P.2} ≃
        Σ x : ZMod p, {y : ZMod p // y ^ 2 = f x} :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, ⟨y, (TauCeti.CurveX3SubX.equation_iff x y).mp h⟩⟩
      invFun := fun ⟨x, ⟨y, hy⟩⟩ ↦ ⟨⟨x, y⟩, (TauCeti.CurveX3SubX.equation_iff x y).mpr hy⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hsum_eq : Nat.card {P : ZMod p × ZMod p //
      (TauCeti.CurveX3SubX.curve (ZMod p)).toAffine.Equation P.1 P.2} = ∑ x : ZMod p, c (f x) := by
    rw [Nat.card_congr sigEquiv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have h2sum : 2 * ∑ x : ZMod p, c (f x) = 2 * p := by
    have hneg_sum : ∑ x : ZMod p, c (f x) = ∑ x : ZMod p, c (-f x) := by
      calc ∑ x : ZMod p, c (f x)
          = ∑ x : ZMod p, c (f (-x)) :=
            (Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun _ ↦ rfl).symm
        _ = ∑ x : ZMod p, c (-f x) := by
          simp_rw [show ∀ x : ZMod p, f (-x) = -f x by intro x; dsimp [f]; ring]
    calc 2 * ∑ x : ZMod p, c (f x)
        = (∑ x : ZMod p, c (f x)) + ∑ x : ZMod p, c (f x) := two_mul _
      _ = (∑ x : ZMod p, c (f x)) + ∑ x : ZMod p, c (-f x) := by conv_lhs => rhs; rw [hneg_sum]
      _ = ∑ x : ZMod p, (c (f x) + c (-f x)) := (Finset.sum_add_distrib).symm
      _ = ∑ _x : ZMod p, 2 := Finset.sum_congr rfl fun x _ ↦ hc_pair (f x)
      _ = 2 * p := by simp [Finset.card_univ, ZMod.card, mul_comm]
  have hpc : (TauCeti.CurveX3SubX.curve (ZMod p)).pointCount = p + 1 := by
    rw [pointCount_def, hsum_eq]; omega
  exact ⟨hEll, by rw [frobeniusTrace_def, hpc, Nat.card_zmod]; push_cast; ring⟩

private lemma exists_zmod_cubeRootAut_trace_zero {Kbar : Type*} [Field Kbar] [IsAlgClosed Kbar]
    {p : ℕ} [Fact p.Prime] [CharP Kbar p] [Algebra (ZMod p) Kbar] (hp3 : p % 3 ≠ 1) :
    ∃ (W₀ : WeierstrassCurve (ZMod p)) (_ : W₀.IsElliptic),
      W₀.frobeniusTrace = 0 ∧
      ∃ (u : VariableChange Kbar),
        u • (W₀.baseChange Kbar) = W₀.baseChange Kbar ∧ u ^ 3 = 1 ∧ u ≠ 1 := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨hEll, htr⟩ := zmod_two_trace_zero
    let W₀ : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩
    obtain ⟨ζ, hζ⟩ := exists_root_quad (1 : Kbar) 1
    have hζ' : ζ ^ 2 + ζ + 1 = 0 := by linear_combination hζ
    have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ'
    have hζ1 : ζ ≠ 1 := fun h ↦ by
      rw [h] at hζ'
      have hdvd : 2 ∣ 3 := (CharP.cast_eq_zero_iff Kbar 2 3).mp (by linear_combination hζ')
      omega
    let u := VariableChange.scaleHom (cubeRootUnityUnit hζ')
    have hu_smul : u • (W₀.baseChange Kbar) = W₀.baseChange Kbar := by
      ext <;> simp [u, W₀, baseChange, variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆, hζ3]
    have hu3 : u ^ 3 = 1 := by
      dsimp [u]
      rw [← map_pow,
        show cubeRootUnityUnit hζ' ^ 3 = 1 by
          exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one,
            coe_cubeRootUnityUnit, hζ3]),
        map_one]
    have hu_ne : u ≠ 1 := fun h ↦ hζ1 (by
      simpa [u, VariableChange.one_def] using
        congrArg (fun c : VariableChange Kbar ↦ (c.u : Kbar)) h)
    exact ⟨W₀, hEll, htr, u, hu_smul, hu3, hu_ne⟩
  · by_cases hp3_eq : p = 3
    · subst hp3_eq
      obtain ⟨hEll, htr⟩ := zmod_three_trace_zero
      let W₀ : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, 0⟩
      let u : VariableChange Kbar := ⟨1, 1, 0, 0⟩
      have h30 : (3 : Kbar) = 0 := (CharP.cast_eq_zero_iff Kbar 3 3).mpr (dvd_refl 3)
      have hu_smul : u • (W₀.baseChange Kbar) = W₀.baseChange Kbar := by
        ext <;> simp [u, W₀, baseChange, variableChange_a₁, variableChange_a₂, variableChange_a₃,
          variableChange_a₄, variableChange_a₆, h30]
      have hu3 : u ^ 3 = 1 := by
        rw [pow_three]
        have h111 : (1 : Kbar) + (1 + 1) = 0 := by linear_combination h30
        ext <;> simp [u, VariableChange.mul_def, VariableChange.one_def, h111]
      have hu_ne : u ≠ 1 := fun h ↦ by
        have hr := congrArg VariableChange.r h
        dsimp [u] at hr
        rw [VariableChange.one_def] at hr
        exact one_ne_zero hr
      exact ⟨W₀, hEll, htr, u, hu_smul, hu3, hu_ne⟩
    · have hp5 : 5 ≤ p := by
        rcases hp.eq_two_or_odd with hp_eq2 | _
        · exact absurd hp_eq2 hp2
        · have := hp.two_le; omega
      have hp3_mod2 : p % 3 = 2 := by
        have hdiv : ¬ 3 ∣ p := fun h ↦
          hp3_eq ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
        omega
      obtain ⟨hEll, htr⟩ := frobeniusTrace_shortCurve_zero_one_of_mod_three_eq_two hp5 hp3_mod2
      let W₀ := shortCurve (0 : ZMod p) 1
      obtain ⟨ζ, hζ⟩ := exists_root_quad (1 : Kbar) 1
      have hζ' : ζ ^ 2 + ζ + 1 = 0 := by linear_combination hζ
      have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ'
      have hζ1 : ζ ≠ 1 := fun h ↦ by
        rw [h] at hζ'
        have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff Kbar p 3).mp (by linear_combination hζ')
        have := Nat.le_of_dvd (by decide) hdvd; omega
      let u := VariableChange.scaleHom (cubeRootUnityUnit hζ')
      have hu_smul : u • (W₀.baseChange Kbar) = W₀.baseChange Kbar := by
        have hbase : W₀.baseChange Kbar = shortCurve (0 : Kbar) 1 := by
          ext <;> simp [W₀, baseChange]
        rw [hbase, VariableChange.scaleHom_smul_shortCurve, mul_zero]
        have hinv6 : (↑(cubeRootUnityUnit hζ')⁻¹ : Kbar) ^ 6 = 1 := by
          rw [coe_cubeRootUnityUnit_inv, ← pow_mul, show 2 * 6 = 3 * 4 by norm_num, pow_mul,
            hζ3, one_pow]
        rw [hinv6, one_mul]
      have hu3 : u ^ 3 = 1 := by
        dsimp [u]
        rw [← map_pow,
          show cubeRootUnityUnit hζ' ^ 3 = 1 by
            exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_one,
              coe_cubeRootUnityUnit, hζ3]),
          map_one]
      have hu_ne : u ≠ 1 := fun h ↦ hζ1 (by
        simpa [u, VariableChange.one_def] using
          congrArg (fun c : VariableChange Kbar ↦ (c.u : Kbar)) h)
      exact ⟨W₀, hEll, htr, u, hu_smul, hu3, hu_ne⟩

private lemma exists_zmod_iAut_trace_zero {Kbar : Type*} [Field Kbar] [IsAlgClosed Kbar]
    {p : ℕ} [Fact p.Prime] [CharP Kbar p] [Algebra (ZMod p) Kbar] (hp4 : p % 4 ≠ 1) :
    ∃ (W₀ : WeierstrassCurve (ZMod p)) (_ : W₀.IsElliptic),
      W₀.frobeniusTrace = 0 ∧
      ∃ (u : VariableChange Kbar),
        u • (W₀.baseChange Kbar) = W₀.baseChange Kbar ∧
        u * u = (W₀.baseChange Kbar).negVariableChange := by
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨hEll, htr⟩ := zmod_two_trace_zero
    let W₀ : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩
    have h20 : (2 : Kbar) = 0 := (CharP.cast_eq_zero_iff Kbar 2 2).mpr (dvd_refl 2)
    obtain ⟨t, ht⟩ := exists_root_quad (1 : Kbar) 1
    have ht' : t ^ 2 + t + 1 = 0 := by linear_combination ht
    let u : VariableChange Kbar := ⟨1, 1, 1, t⟩
    have hu_smul : u • (W₀.baseChange Kbar) = W₀.baseChange Kbar := by
      ext <;> simp only [baseChange, variableChange_a₁, variableChange_a₂, variableChange_a₃,
        variableChange_a₄, variableChange_a₆, inv_one, Units.val_one, one_pow, map_a₁, map_a₂,
        map_a₃, map_a₄, map_a₆, map_zero, map_one, mul_zero, mul_one, one_mul, zero_add,
        add_zero, sub_self, zero_sub, sub_zero, add_eq_left, mul_eq_zero, u, W₀]
      · exact h20
      · linear_combination h20
      · exact Or.inl h20
      · linear_combination (1 - t) * h20
      · linear_combination h20 - ht'
    have hu_sq : u * u = (W₀.baseChange Kbar).negVariableChange := by
      have hm1 : (-1 : Kbar) = 1 := by linear_combination -h20
      have h11 : (1 : Kbar) + 1 = 0 := by linear_combination h20
      have htt : t + 1 + t = 1 := by linear_combination t * h20
      ext <;> simp [u, W₀, baseChange, VariableChange.mul_def, hm1, h11, htt]
    exact ⟨W₀, hEll, htr, u, hu_smul, hu_sq⟩
  · have hp4_mod3 : p % 4 = 3 := by
      rcases hp.eq_two_or_odd with hp_eq2 | _
      · exact absurd hp_eq2 hp2
      · omega
    obtain ⟨hEll, htr⟩ := frobeniusTrace_curveX3SubX_of_mod_four_eq_three hp4_mod3
    let W₀ := TauCeti.CurveX3SubX.curve (ZMod p)
    obtain ⟨i, hi⟩ := exists_root_quad (0 : Kbar) 1
    have hi_sq : i ^ 2 = -1 := by linear_combination hi
    let u := VariableChange.scaleHom (unitOfSqEqNegOne hi_sq)
    have hu_smul : u • (W₀.baseChange Kbar) = W₀.baseChange Kbar := by
      have hbase : W₀.baseChange Kbar = shortCurve (-1 : Kbar) 0 := by ext <;> simp [W₀, baseChange]
      rw [hbase, VariableChange.scaleHom_smul_shortCurve, mul_zero]
      have hinv4 : (↑(unitOfSqEqNegOne hi_sq)⁻¹ : Kbar) ^ 4 = 1 := by
        rw [coe_unitOfSqEqNegOne_inv, show (-i) ^ 4 = (i ^ 2) ^ 2 by ring, hi_sq, neg_one_sq]
      rw [hinv4, one_mul]
    have hu_sq : u * u = (W₀.baseChange Kbar).negVariableChange := by
      have hii : i * i = -1 := by rw [← sq, hi_sq]
      ext <;> simp [u, W₀, baseChange, VariableChange.mul_def, hii]
    exact ⟨W₀, hEll, htr, u, hu_smul, hu_sq⟩

private lemma zsmul_sq {R : Type*} [Ring R] (z : ℤ) (a : R) :
    (z • a) ^ 2 = (z ^ 2) • a ^ 2 := by
  rw [zsmul_eq_mul, zsmul_eq_mul, sq, sq, sq, mul_assoc, ← mul_assoc a (z : R) a,
    ← Int.cast_comm z a, mul_assoc (z : R) a a, ← mul_assoc (z : R) (z : R), ← Int.cast_mul]

private noncomputable def castEnd {K : Type*} [Field K] {U V : WeierstrassCurve.Affine K}
    [U.IsElliptic] [V.IsElliptic] (e : U = V) : Hom U U ≃+* Hom V V :=
  e ▸ RingEquiv.refl _

private lemma castEnd_apply_zsmul {K : Type*} [Field K] {U V : WeierstrassCurve.Affine K}
    [U.IsElliptic] [V.IsElliptic] (e : U = V) (z : ℤ) (f : Hom U U) :
    castEnd e (z • f) = z • castEnd e f := by
  subst e; rfl

private lemma ofIsogeny_castEnd_baseChangeFrobenius_eq_pow {Kbar : Type*} [Field Kbar]
    {p : ℕ} [Fact p.Prime] (W₀ : WeierstrassCurve (ZMod p)) [Algebra (ZMod p) Kbar] [W₀.IsElliptic]
    {U : WeierstrassCurve.Affine Kbar} [U.IsElliptic] (e : U = (W₀.baseChange Kbar).toAffine)
    (φ : TauCeti.Isogeny U U) (n : ℕ)
    (hX : φ.fieldPullback U.genericX = U.genericX ^ p ^ n)
    (hY : φ.fieldPullback U.genericY = U.genericY ^ p ^ n) :
    castEnd e (Hom.ofIsogeny φ) =
      Hom.ofIsogeny (baseChangeFrobenius Kbar W₀.toAffine) ^ n := by
  subst e
  change Hom.ofIsogeny φ = Hom.ofIsogeny (baseChangeFrobenius Kbar W₀.toAffine) ^ n
  let V := (W₀.baseChange Kbar).toAffine
  let φpow : ℕ → TauCeti.Isogeny V V :=
    Nat.rec (TauCeti.Isogeny.id V) (fun _ acc ↦ (baseChangeFrobenius Kbar W₀.toAffine).comp acc)
  have hpow_hom : ∀ m, Hom.ofIsogeny (φpow m) =
      Hom.ofIsogeny (baseChangeFrobenius Kbar W₀.toAffine) ^ m := by
    intro m
    induction m with
    | zero =>
      dsimp only [φpow]; rw [pow_zero, Hom.one_def, Hom.id_def]; rfl
    | succ m ih =>
      simp only [φpow]; rw [← Hom.ofIsogeny_comp_ofIsogeny, ih, pow_succ', Hom.mul_def]
  have hpow_XY : ∀ m,
      (φpow m).fieldPullback V.genericX = V.genericX ^ p ^ m ∧
      (φpow m).fieldPullback V.genericY = V.genericY ^ p ^ m := by
    intro m
    induction m with
    | zero =>
      change (TauCeti.Isogeny.id V).fieldPullback V.genericX = V.genericX ^ p ^ 0 ∧
        (TauCeti.Isogeny.id V).fieldPullback V.genericY = V.genericY ^ p ^ 0
      simp only [pow_zero, pow_one, id_fieldPullback, AlgHom.id_apply, and_self]
    | succ m ih =>
      change ((baseChangeFrobenius Kbar W₀.toAffine).comp (φpow m)).fieldPullback V.genericX =
          V.genericX ^ p ^ (m + 1) ∧
        ((baseChangeFrobenius Kbar W₀.toAffine).comp (φpow m)).fieldPullback V.genericY =
          V.genericY ^ p ^ (m + 1)
      simp only [comp_fieldPullback, AlgHom.comp_apply]
      have hX1 : (baseChangeFrobenius Kbar W₀.toAffine).fieldPullback V.genericX =
          V.genericX ^ p := by
        simp [V]
      have hY1 : (baseChangeFrobenius Kbar W₀.toAffine).fieldPullback V.genericY =
          V.genericY ^ p := by
        simp [V]
      rw [hX1, hY1, map_pow, map_pow, ih.1, ih.2, ← pow_mul, ← pow_mul, ← pow_succ]
      exact ⟨rfl, rfl⟩
  have hfp : φ.fieldPullback.toRingHom = (φpow n).fieldPullback.toRingHom :=
    WeierstrassCurve.Affine.FunctionField.ringHom_ext
      (fun c ↦ by
        change φ.fieldPullback (algebraMap Kbar V.FunctionField c) =
          (φpow n).fieldPullback (algebraMap Kbar V.FunctionField c)
        rw [AlgHom.commutes, AlgHom.commutes])
      (hX.trans (hpow_XY n).1.symm) (hY.trans (hpow_XY n).2.symm)
  have hiso : φ = φpow n := TauCeti.Isogeny.ext (AlgHom.ext fun x ↦ by
    rw [← fieldPullback_algebraMap, ← fieldPullback_algebraMap]
    exact RingHom.congr_fun hfp _)
  rw [hiso, hpow_hom]

private theorem exists_isElliptic_frobeniusTrace_eq_case_three {F : Type*} [Field F] [Finite F]
    {p m : ℕ} (hp : p.Prime) [CharP F p] (hq : Nat.card F = p ^ (2 * m)) (hp3 : p % 3 ≠ 1)
    {β : ℤ} (hβ : β = (p : ℤ) ^ m ∨ β = -((p : ℤ) ^ m)) :
    ∃ (W : WeierstrassCurve F) (_ : W.IsElliptic), W.frobeniusTrace = β := by
  have _ : Fact p.Prime := ⟨hp⟩
  let Kbar := AlgebraicClosure F
  have _ : CharP Kbar p := charP_of_injective_ringHom (algebraMap F Kbar).injective p
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : Algebra (ZMod p) Kbar := ZMod.algebra Kbar p
  obtain ⟨W₀, hW₀, htr₀, u, hu_smul, hu3, hu_ne⟩ :=
    exists_zmod_cubeRootAut_trace_zero (Kbar := Kbar) hp3
  let W₁ := W₀.baseChange F
  have _ : W₁.IsElliptic := inferInstance
  have hu_smul₁ : u • (W₁⁄Kbar) = W₁⁄Kbar := by
    rw [zmod_algebraMap_tower p W₀]; exact hu_smul
  have hu_aff : u • (W₁⁄Kbar).toAffine = (W₁⁄Kbar).toAffine :=
    congrArg WeierstrassCurve.toAffine hu_smul₁
  let α : Hom (W₁⁄Kbar).toAffine (W₁⁄Kbar).toAffine :=
    Hom.ofIsogeny (variableChangeIsogeny u hu_aff)
  have hα3 : α ^ 3 = 1 := by
    dsimp only [α]
    rw [pow_three, Hom.mul_def, Hom.mul_def, Hom.ofIsogeny_comp_ofIsogeny,
      Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp, variableChangeIsogeny_comp]
    have hmul : u * (u * u) = 1 := by rw [← pow_three]; exact hu3
    have hv : ∀ {D : VariableChange Kbar}
        (hd : D • (W₁⁄Kbar).toAffine = (W₁⁄Kbar).toAffine),
        D = 1 → variableChangeIsogeny D hd = TauCeti.Isogeny.id (W₁⁄Kbar).toAffine := by
      rintro _ hd rfl; exact variableChangeIsogeny_one hd
    rw [hv _ hmul, ← Hom.id_def, ← Hom.one_def]
  have hα_ne : α ≠ 1 := fun h ↦ hu_ne (by
    rw [Hom.one_def, Hom.id_def] at h
    have hv : variableChangeIsogeny (1 : VariableChange Kbar) (one_smul _ _) =
        TauCeti.Isogeny.id (W₁⁄Kbar).toAffine := variableChangeIsogeny_one _
    have h1 := Hom.ofIsogeny_injective h
    rwa [← hv, variableChangeIsogeny_inj] at h1)
  have hα_quad : α ^ 2 + α + 1 = 0 := by
    have hfac : (α - 1) * (α ^ 2 + α + 1) = 0 := by
      rw [sub_mul, mul_add, mul_add, one_mul, mul_one, ← pow_succ', ← sq, hα3]; abel
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hα_ne)
  let ε : ℤ := (-1 : ℤ) ^ m * (p : ℤ) ^ m
  have hπ₁ : Hom.ofIsogeny (baseChangeFrobenius Kbar W₁.toAffine) = ε • 1 :=
    baseChangeFrobenius_eq_zsmul_id_of_even hq W₀ htr₀
  let ψ : Hom (W₁⁄Kbar).toAffine (W₁⁄Kbar).toAffine :=
    Hom.ofIsogeny ((variableChangeIsogeny u hu_aff).comp (baseChangeFrobenius Kbar W₁.toAffine))
  have hψ_eq : ψ = ε • α := by
    dsimp only [ψ]
    rw [← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.mul_def, hπ₁, zsmul_eq_mul, zsmul_eq_mul, mul_one,
      Int.cast_comm]
  have hε_sq : ε ^ 2 = (p : ℤ) ^ (2 * m) := by
    dsimp only [ε]
    rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul, ← pow_mul,
      mul_comm 2 m]
  have hψ_quad : ψ ^ 2 - (-ε) • ψ + ((p : ℤ) ^ (2 * m)) • 1 = 0 := by
    rw [hψ_eq, neg_zsmul, sub_neg_eq_add, zsmul_sq, ← mul_smul, ← sq, ← hε_sq,
      zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, mul_one]
    calc ((ε ^ 2 : ℤ) : Hom _ _) * α ^ 2 + ((ε ^ 2 : ℤ) : Hom _ _) * α +
          ((ε ^ 2 : ℤ) : Hom _ _)
        = ((ε ^ 2 : ℤ) : Hom _ _) * (α ^ 2 + α + 1) := by rw [mul_add, mul_add, mul_one]
      _ = 0 := by rw [hα_quad, mul_zero]
  have hβ_pm : β = -ε ∨ β = -(-ε) := by
    rcases neg_one_pow_eq_or ℤ m with h1 | h1 <;>
      · dsimp only [ε]; rw [h1]; simp only [one_mul, neg_one_mul, neg_neg]; tauto
  exact exists_isElliptic_frobeniusTrace_pm_of_varCh_comp_frobenius_quadratic hp hq W₁ u hu_smul₁
    hβ_pm hψ_quad

private theorem exists_isElliptic_frobeniusTrace_eq_case_six {F : Type*} [Field F] [Finite F]
    {p m : ℕ} (hp : p.Prime) [CharP F p] (hq : Nat.card F = p ^ (2 * m)) (hp4 : p % 4 ≠ 1) :
    ∃ (W : WeierstrassCurve F) (_ : W.IsElliptic), W.frobeniusTrace = 0 := by
  have _ : Fact p.Prime := ⟨hp⟩
  let Kbar := AlgebraicClosure F
  have _ : CharP Kbar p := charP_of_injective_ringHom (algebraMap F Kbar).injective p
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : Algebra (ZMod p) Kbar := ZMod.algebra Kbar p
  obtain ⟨W₀, hW₀, htr₀, u, hu_smul, hu_sq⟩ := exists_zmod_iAut_trace_zero (Kbar := Kbar) hp4
  let W₁ := W₀.baseChange F
  have _ : W₁.IsElliptic := inferInstance
  have htower : W₁.baseChange Kbar = W₀.baseChange Kbar := zmod_algebraMap_tower p W₀
  have hu_smul₁ : u • (W₁⁄Kbar) = W₁⁄Kbar := by rw [htower]; exact hu_smul
  have hu_aff : u • (W₁⁄Kbar).toAffine = (W₁⁄Kbar).toAffine :=
    congrArg WeierstrassCurve.toAffine hu_smul₁
  have hneg_eq : (W₀.baseChange Kbar).negVariableChange = (W₁⁄Kbar).toAffine.negVariableChange := by
    change (W₀.baseChange Kbar).negVariableChange = (W₁.baseChange Kbar).negVariableChange
    rw [htower]
  let α : Hom (W₁⁄Kbar).toAffine (W₁⁄Kbar).toAffine :=
    Hom.ofIsogeny (variableChangeIsogeny u hu_aff)
  have hα_sq : α ^ 2 = -1 := by
    dsimp only [α]
    rw [sq, Hom.mul_def, Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp]
    have h1 : u * u = (W₁⁄Kbar).toAffine.negVariableChange := hu_sq.trans hneg_eq
    have hv : ∀ {D : VariableChange Kbar}
        (hd : D • (W₁⁄Kbar).toAffine = (W₁⁄Kbar).toAffine),
        D = (W₁⁄Kbar).toAffine.negVariableChange →
        variableChangeIsogeny D hd = negIsogeny (W₁⁄Kbar).toAffine := by
      rintro _ hd rfl; exact variableChangeIsogeny_negVariableChange hd
    rw [hv _ h1, Hom.ofIsogeny_negIsogeny]
  let ε : ℤ := (-1 : ℤ) ^ m * (p : ℤ) ^ m
  have hπ₁ : Hom.ofIsogeny (baseChangeFrobenius Kbar W₁.toAffine) = ε • 1 :=
    baseChangeFrobenius_eq_zsmul_id_of_even hq W₀ htr₀
  let ψ : Hom (W₁⁄Kbar).toAffine (W₁⁄Kbar).toAffine :=
    Hom.ofIsogeny ((variableChangeIsogeny u hu_aff).comp (baseChangeFrobenius Kbar W₁.toAffine))
  have hψ_eq : ψ = ε • α := by
    dsimp only [ψ]
    rw [← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.mul_def, hπ₁, zsmul_eq_mul, zsmul_eq_mul, mul_one,
      Int.cast_comm]
  have hε_sq : ε ^ 2 = (p : ℤ) ^ (2 * m) := by
    dsimp only [ε]
    rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, one_mul, ← pow_mul,
      mul_comm 2 m]
  have hψ_quad : ψ ^ 2 - (0 : ℤ) • ψ + ((p : ℤ) ^ (2 * m)) • 1 = 0 := by
    rw [zero_smul, sub_zero, hψ_eq, zsmul_sq, hε_sq, hα_sq, zsmul_eq_mul, zsmul_eq_mul,
      mul_neg_one, mul_one, neg_add_cancel]
  exact exists_isElliptic_frobeniusTrace_eq_of_varCh_comp_frobenius_quadratic hp hq W₁ u hu_smul₁
    hψ_quad

private lemma zmod_two_j_zero_pair :
    ∃ (W₀ W₀' : WeierstrassCurve (ZMod 2)) (_ : W₀.IsElliptic) (_ : W₀'.IsElliptic),
      W₀.frobeniusTrace = 0 ∧ W₀'.frobeniusTrace = -2 ∧ W₀.j = 0 ∧ W₀'.j = 0 := by
  obtain ⟨hE₀, htr₀⟩ := zmod_two_trace_zero
  let W₀ : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩
  let W₀' : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 1, 0⟩
  have hΔ' : W₀'.Δ = 1 := by rw [Δ, b₂, b₄, b₆, b₈]; simp [W₀']; norm_num; rfl
  have hE₀' : W₀'.IsElliptic := by rw [isElliptic_iff, hΔ']; exact isUnit_one
  have hz2_eq : ∀ x : ZMod 2, x ^ 2 + x = 0 ∧ x ^ 3 + x = 0 := fun x ↦ by
    fin_cases x <;> constructor <;> · norm_num; rfl
  let eqv : {P : ZMod 2 × ZMod 2 // W₀'.toAffine.Equation P.1 P.2} ≃ ZMod 2 × ZMod 2 :=
    { toFun := Subtype.val
      invFun := fun P ↦ ⟨P, by
        rw [Affine.equation_iff]
        simp only [W₀', zero_mul, add_zero, one_mul]
        have h1 := (hz2_eq P.1).2
        have h2 := (hz2_eq P.2).1
        linear_combination h2 - h1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hpc' : W₀'.pointCount = 5 := by
    rw [pointCount_def, Nat.card_congr eqv, Nat.card_prod, Nat.card_zmod]
  have htr₀' : W₀'.frobeniusTrace = -2 := by
    rw [frobeniusTrace_def, hpc', Nat.card_zmod]; norm_num
  have hc4₀ : W₀.c₄ = 0 := by rw [c₄, b₂, b₄]; simp [W₀]
  have hc4₀' : W₀'.c₄ = 0 := by
    have h24 : (24 : ZMod 2) = 0 := rfl; rw [c₄, b₂, b₄]; dsimp only [W₀']; rw [h24]; ring
  exact ⟨W₀, W₀', hE₀, hE₀', htr₀, htr₀',
    WeierstrassCurve.j_eq_zero W₀ hc4₀, WeierstrassCurve.j_eq_zero W₀' hc4₀'⟩

private lemma zmod_three_j_zero_pair :
    ∃ (W₀ W₀' : WeierstrassCurve (ZMod 3)) (_ : W₀.IsElliptic) (_ : W₀'.IsElliptic),
      W₀.frobeniusTrace = 0 ∧ W₀'.frobeniusTrace = -3 ∧ W₀.j = 0 ∧ W₀'.j = 0 := by
  obtain ⟨hE₀, htr₀⟩ := zmod_three_trace_zero
  let W₀ : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, 0⟩
  let W₀' : WeierstrassCurve (ZMod 3) := ⟨0, 0, 0, -1, 1⟩
  have hΔ' : W₀'.Δ = 1 := by rw [Δ, b₂, b₄, b₆, b₈]; simp [W₀']; norm_num; rfl
  have hE₀' : W₀'.IsElliptic := by rw [isElliptic_iff, hΔ']; exact isUnit_one
  have hz3_cub : ∀ x : ZMod 3, x ^ 3 - x = 0 := fun x ↦ by fin_cases x <;> rfl
  have hz3_sq : ∀ y : ZMod 3, y ^ 2 = 1 → y = 1 ∨ y = 2 := fun y hy ↦ by
    fin_cases y
    · exfalso; change (0 : ZMod 3) ^ 2 = 1 at hy; norm_num at hy
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h2sq : (2 : ZMod 3) ^ 2 = 1 := by norm_num; rfl
  have h2ne1 : (2 : ZMod 3) ≠ 1 := fun h ↦ by cases congrArg ZMod.val h
  let eqv : {P : ZMod 3 × ZMod 3 // W₀'.toAffine.Equation P.1 P.2} ≃ ZMod 3 × Bool :=
    { toFun := fun P ↦ (P.val.1, decide (P.val.2 = 1))
      invFun := fun p ↦ ⟨(p.1, if p.2 then 1 else 2), by
        rw [Affine.equation_iff]
        simp only [W₀', zero_mul, add_zero, neg_one_mul]
        cases p.2 <;> simp [h2sq]⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
        rw [Affine.equation_iff] at h
        simp only [W₀', zero_mul, add_zero, neg_one_mul] at h
        have hy2 : y ^ 2 = 1 := by linear_combination h + hz3_cub x
        rcases hz3_sq y hy2 with rfl | rfl
        · rfl
        · ext <;> simp [h2ne1]
      right_inv := fun ⟨x, b⟩ ↦ by cases b <;> simp [h2ne1] }
  have hpc' : W₀'.pointCount = 7 := by
    rw [pointCount_def, Nat.card_congr eqv, Nat.card_prod, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_bool]
  have htr₀' : W₀'.frobeniusTrace = -3 := by
    rw [frobeniusTrace_def, hpc', Nat.card_zmod]; norm_num
  have hc4₀ : W₀.c₄ = 0 := by
    have h24 : (24 : ZMod 3) = 0 := rfl
    rw [c₄, b₂, b₄]
    dsimp only [W₀]; rw [h24]
    ring
  have hc4₀' : W₀'.c₄ = 0 := by
    have h24 : (24 : ZMod 3) = 0 := rfl; rw [c₄, b₂, b₄]; dsimp only [W₀']; rw [h24]; ring
  exact ⟨W₀, W₀', hE₀, hE₀', htr₀, htr₀',
    WeierstrassCurve.j_eq_zero W₀ hc4₀, WeierstrassCurve.j_eq_zero W₀' hc4₀'⟩

private lemma exists_zmod_two_or_three_j_zero_pair {p : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3) :
    ∃ (W₀ W₀' : WeierstrassCurve (ZMod p)) (_ : W₀.IsElliptic) (_ : W₀'.IsElliptic),
      W₀.frobeniusTrace = 0 ∧ W₀'.frobeniusTrace = -(p : ℤ) ∧ W₀.j = 0 ∧ W₀'.j = 0 := by
  rcases hp23 with rfl | rfl
  · exact zmod_two_j_zero_pair
  · exact zmod_three_j_zero_pair

private theorem exists_isElliptic_frobeniusTrace_eq_case_four {F : Type*} [Field F] [Finite F]
    {p k : ℕ} (hp : p.Prime) [CharP F p] (hq : Nat.card F = p ^ (2 * k + 1))
    (hp23 : p = 2 ∨ p = 3) {β : ℤ}
    (hβ : β = (p : ℤ) ^ (k + 1) ∨ β = -((p : ℤ) ^ (k + 1))) :
    ∃ (W : WeierstrassCurve F) (_ : W.IsElliptic), W.frobeniusTrace = β := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  let Kbar := AlgebraicClosure F
  have _ : CharP Kbar p := charP_of_injective_ringHom (algebraMap F Kbar).injective p
  have _ : ExpChar Kbar p := ExpChar.prime hp
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : Algebra (ZMod p) Kbar := ZMod.algebra Kbar p
  obtain ⟨W₀, W₀', hW₀, hW₀', htr₀, htr₀', hj₀, hj₀'⟩ :=
    exists_zmod_two_or_three_j_zero_pair hp23
  have hj_bar : (W₀.baseChange Kbar).j = (W₀'.baseChange Kbar).j := by
    change (W₀.map (algebraMap (ZMod p) Kbar)).j = (W₀'.map (algebraMap (ZMod p) Kbar)).j
    rw [map_j, map_j, hj₀, hj₀']
  obtain ⟨C₀, hC₀⟩ := WeierstrassCurve.exists_variableChange_of_j_eq _ _ hj_bar
  let σp := iterateFrobenius Kbar p 1
  have hW₀_fix : (W₀.baseChange Kbar).map σp = W₀.baseChange Kbar :=
    map_iterateFrobenius_baseChange_eq (by rw [Nat.card_zmod, pow_one]) W₀
  have hW₀'_fix : (W₀'.baseChange Kbar).map σp = W₀'.baseChange Kbar :=
    map_iterateFrobenius_baseChange_eq (by rw [Nat.card_zmod, pow_one]) W₀'
  let u₀ : VariableChange Kbar := C₀⁻¹ * C₀.map σp
  have hu₀_smul : u₀ • (W₀.baseChange Kbar) = W₀.baseChange Kbar := by
    dsimp [u₀]; rw [mul_smul]
    have hmap : C₀.map σp • (W₀.baseChange Kbar) = W₀'.baseChange Kbar := by
      have h1 : C₀.map σp • ((W₀.baseChange Kbar).map σp) = (W₀'.baseChange Kbar).map σp := by
        rw [map_variableChange, hC₀]
      rwa [hW₀_fix, hW₀'_fix] at h1
    rw [hmap, ← hC₀, inv_smul_smul]
  have hC₀_aff : C₀ • (W₀.baseChange Kbar).toAffine = (W₀'.baseChange Kbar).toAffine :=
    congrArg WeierstrassCurve.toAffine hC₀
  have hC₀i_aff : C₀⁻¹ • (W₀'.baseChange Kbar).toAffine = (W₀.baseChange Kbar).toAffine := by
    rw [← hC₀_aff, inv_smul_smul]
  have hu₀_aff : u₀ • (W₀.baseChange Kbar).toAffine = (W₀.baseChange Kbar).toAffine :=
    congrArg WeierstrassCurve.toAffine hu₀_smul
  let π₀ : Hom (W₀.baseChange Kbar).toAffine (W₀.baseChange Kbar).toAffine :=
    Hom.ofIsogeny (baseChangeFrobenius Kbar W₀.toAffine)
  let π₀' : Hom (W₀'.baseChange Kbar).toAffine (W₀'.baseChange Kbar).toAffine :=
    Hom.ofIsogeny (baseChangeFrobenius Kbar W₀'.toAffine)
  let ψ₀ : Hom (W₀.baseChange Kbar).toAffine (W₀.baseChange Kbar).toAffine :=
    Hom.ofIsogeny ((variableChangeIsogeny u₀ hu₀_aff).comp (baseChangeFrobenius Kbar W₀.toAffine))
  have hψ₀_conj :
      (Hom.ofIsogeny (variableChangeIsogeny C₀⁻¹ hC₀i_aff)).comp
        (π₀'.comp (Hom.ofIsogeny (variableChangeIsogeny C₀ hC₀_aff))) = ψ₀ := by
    have hconj_iso := conjugate_varCh_comp_baseChangeFrobenius (p := p) (m := 1) (u := 1)
      (v := u₀) (by rw [Nat.card_zmod, pow_one]) hC₀ (by simp [u₀, σp])
      (hC_aff := hC₀_aff) (hCi_aff := hC₀i_aff)
      (hu_aff := congrArg WeierstrassCurve.toAffine (one_smul _ (W₀'.baseChange Kbar)))
      (hv_aff := hu₀_aff)
    have hvar1 : ∀ hp1,
        variableChangeIsogeny (1 : VariableChange Kbar) hp1 =
          TauCeti.Isogeny.id (W₀'.baseChange Kbar).toAffine :=
      fun _ ↦ variableChangeIsogeny_one _
    dsimp only [π₀', ψ₀]
    rw [hvar1 _, TauCeti.Isogeny.id_comp] at hconj_iso
    exact hconj_iso
  have hπ₀'_quad : π₀' ^ 2 - (-(p : ℤ)) • π₀' + (p : ℤ) • 1 = 0 := by
    have h := baseChangeFrobenius_charpoly (K := Kbar) W₀'
    rw [Nat.card_zmod, htr₀'] at h
    exact h
  have hψ₀_quad : ψ₀ ^ 2 - (-(p : ℤ)) • ψ₀ + (p : ℤ) • 1 = 0 := by
    have h := TauCeti.DeuringReduction.conjugate_quadratic C₀⁻¹ hC₀i_aff hπ₀'_quad
    have hinv : variableChangeIsogeny C₀⁻¹⁻¹ (by rw [← hC₀i_aff, inv_smul_smul]) =
        variableChangeIsogeny C₀ hC₀_aff := (variableChangeIsogeny_inj _ _ _ _).2 (inv_inv C₀)
    simpa only [hψ₀_conj, hinv] using h
  have hπ₀_sq : π₀ ^ 2 = -((p : ℤ) • 1) := by
    have hcp := baseChangeFrobenius_charpoly (K := Kbar) W₀
    rw [Nat.card_zmod, htr₀, zero_smul, sub_zero] at hcp
    exact eq_neg_of_add_eq_zero_left hcp
  have hπ₀_odd : ∀ j : ℕ, π₀ ^ (2 * j + 1) = (-(p : ℤ)) ^ j • π₀ := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have heq : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by ring
      rw [heq, pow_add, ih, hπ₀_sq, zsmul_eq_mul, zsmul_eq_mul, mul_neg, mul_one, mul_assoc,
        (Int.cast_comm (p : ℤ) π₀).symm, ← mul_assoc, ← Int.cast_mul, mul_comm _ (p : ℤ),
        ← neg_mul, ← Int.cast_neg, ← neg_mul, ← pow_succ', ← zsmul_eq_mul]
  let W₁ := W₀.baseChange F
  have _ : W₁.IsElliptic := inferInstance
  have htower : W₁⁄Kbar = W₀.baseChange Kbar := zmod_algebraMap_tower p W₀
  have he_aff : (W₁⁄Kbar).toAffine = (W₀.baseChange Kbar).toAffine :=
    congrArg WeierstrassCurve.toAffine htower
  have hu₀_smul₁ : u₀ • (W₁⁄Kbar) = W₁⁄Kbar := by rw [htower]; exact hu₀_smul
  have hu₀_aff₁ : u₀ • (W₁⁄Kbar).toAffine = (W₁⁄Kbar).toAffine :=
    congrArg WeierstrassCurve.toAffine hu₀_smul₁
  have hπ₁_cast : castEnd he_aff (Hom.ofIsogeny (baseChangeFrobenius Kbar W₁.toAffine)) =
      (-(p : ℤ)) ^ k • π₀ :=
    (ofIsogeny_castEnd_baseChangeFrobenius_eq_pow W₀ he_aff
      (baseChangeFrobenius Kbar W₁.toAffine) (2 * k + 1)
      (by rw [fieldPullback_baseChangeFrobenius_genericX, hq])
      (by rw [fieldPullback_baseChangeFrobenius_genericY, hq])).trans (hπ₀_odd k)
  let ψ : Hom (W₁⁄Kbar).toAffine (W₁⁄Kbar).toAffine :=
    Hom.ofIsogeny ((variableChangeIsogeny u₀ hu₀_aff₁).comp (baseChangeFrobenius Kbar W₁.toAffine))
  have hcast_u₀ :
      castEnd he_aff (Hom.ofIsogeny (variableChangeIsogeny u₀ hu₀_aff₁)) =
        Hom.ofIsogeny (variableChangeIsogeny u₀ hu₀_aff) := by
    have hlem : ∀ {U : WeierstrassCurve.Affine Kbar} [U.IsElliptic]
        (e : U = (W₀.baseChange Kbar).toAffine) (hu1 : u₀ • U = U),
        castEnd e (Hom.ofIsogeny (variableChangeIsogeny u₀ hu1)) =
          Hom.ofIsogeny (variableChangeIsogeny u₀ hu₀_aff) := by
      rintro _ _ rfl _; rfl
    exact hlem he_aff hu₀_aff₁
  let s : ℤ := (-(p : ℤ)) ^ k
  have hψ_cast : castEnd he_aff ψ = s • ψ₀ := by
    dsimp only [ψ]
    rw [← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.mul_def, map_mul, hcast_u₀, hπ₁_cast,
      zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc]
    have hcomm :=
      Int.cast_comm ((-(p : ℤ)) ^ k) (Hom.ofIsogeny (variableChangeIsogeny u₀ hu₀_aff))
    rw [← hcomm, mul_assoc]
    dsimp only [ψ₀, π₀, s]
    congr 1; rw [Hom.mul_def, Hom.ofIsogeny_comp_ofIsogeny]
  have hs_sq : (p : ℤ) * s ^ 2 = (p : ℤ) ^ (2 * k + 1) := by
    dsimp only [s]; rw [← pow_mul, mul_comm k 2, pow_mul, neg_sq, ← pow_mul, mul_comm 2 k]; ring
  have hs_p : -(p : ℤ) * s = -((-1 : ℤ) ^ k * (p : ℤ) ^ (k + 1)) := by
    dsimp only [s]; rw [neg_eq_neg_one_mul (p : ℤ), mul_pow]; ring
  have hψ'_quad : (s • ψ₀) ^ 2 - (-((-1 : ℤ) ^ k * (p : ℤ) ^ (k + 1))) • (s • ψ₀) +
      ((p : ℤ) ^ (2 * k + 1)) • 1 = 0 := by
    have hψ₀_sq : ψ₀ ^ 2 = (-(p : ℤ)) • ψ₀ - (p : ℤ) • 1 := eq_sub_of_add_eq (by
      calc ψ₀ ^ 2 + (p : ℤ) • 1
          = ψ₀ ^ 2 - (-(p : ℤ)) • ψ₀ + (p : ℤ) • 1 + (-(p : ℤ)) • ψ₀ := by abel
        _ = (-(p : ℤ)) • ψ₀ := by rw [hψ₀_quad, zero_add])
    rw [zsmul_sq, hψ₀_sq]
    simp only [zsmul_eq_mul, mul_one, mul_sub, ← mul_assoc, ← Int.cast_mul]
    have hc1 : s ^ 2 * -(p : ℤ) - -((-1 : ℤ) ^ k * (p : ℤ) ^ (k + 1)) * s = 0 := by
      calc s ^ 2 * -(p : ℤ) - -((-1 : ℤ) ^ k * (p : ℤ) ^ (k + 1)) * s
          = s * (-(p : ℤ) * s + (-1 : ℤ) ^ k * (p : ℤ) ^ (k + 1)) := by ring
        _ = 0 := by rw [hs_p]; ring
    have hc2 : -(s ^ 2 * (p : ℤ)) + (p : ℤ) ^ (2 * k + 1) = 0 := by linarith [hs_sq]
    calc ((s ^ 2 * -(p : ℤ) : ℤ) : Hom _ _) * ψ₀ - ((s ^ 2 * (p : ℤ) : ℤ) : Hom _ _) -
          ((-((-1 : ℤ) ^ k * (p : ℤ) ^ (k + 1)) * s : ℤ) : Hom _ _) * ψ₀ +
          (((p : ℤ) ^ (2 * k + 1) : ℤ) : Hom _ _)
        = ((s ^ 2 * -(p : ℤ) - -((-1 : ℤ) ^ k * (p : ℤ) ^ (k + 1)) * s : ℤ) : Hom _ _) * ψ₀ +
          ((-(s ^ 2 * (p : ℤ)) + (p : ℤ) ^ (2 * k + 1) : ℤ) : Hom _ _) := by
          rw [Int.cast_sub, Int.cast_add, Int.cast_neg, sub_mul]; abel
      _ = 0 := by rw [hc1, hc2, Int.cast_zero, zero_mul, zero_add]
  have hψ_quad : ψ ^ 2 - (-((-1 : ℤ) ^ k * (p : ℤ) ^ (k + 1))) • ψ +
      ((p : ℤ) ^ (2 * k + 1)) • 1 = 0 := by
    apply (castEnd he_aff).injective
    rw [map_add, map_sub, map_pow, map_zero, castEnd_apply_zsmul, castEnd_apply_zsmul, map_one,
      hψ_cast]
    exact hψ'_quad
  have hβ_pm : β = -((-1 : ℤ) ^ k * (p : ℤ) ^ (k + 1)) ∨
      β = -(-((-1 : ℤ) ^ k * (p : ℤ) ^ (k + 1))) := by
    rcases neg_one_pow_eq_or ℤ k with h1 | h1 <;>
      · rw [h1]; simp only [one_mul, neg_one_mul, neg_neg]; tauto
  exact exists_isElliptic_frobeniusTrace_pm_of_varCh_comp_frobenius_quadratic hp hq W₁ u₀
    hu₀_smul₁ hβ_pm hψ_quad

end SpecialCasesThreeSixFour

/-! ### Main Waterhouse Classification Theorem -/

section WaterhouseClassification

/-- **Waterhouse's classification of Frobenius traces of elliptic curves over finite fields**
(Waterhouse 1969, Theorem 4.1): for a finite field $F$ of characteristic $p$ and cardinality
$\lvert F\rvert = p^a$, an integer $\beta \in \mathbb{Z}$ equals the Frobenius trace
$a_q(W) = p^a + 1 - \lvert W(F)\rvert$ of some elliptic curve $W / F$ if and only if
$\beta^2 \le 4 p^a$ and one of the six Waterhouse conditions holds:
1. $\gcd(\beta, p) = 1$,
2. $a$ is even and $\beta = \pm 2 p^{a/2}$,
3. $a$ is even, $p \not\equiv 1 \pmod 3$, and $\beta = \pm p^{a/2}$,
4. $a$ is odd, $p \in \{2, 3\}$, and $\beta = \pm p^{(a+1)/2}$,
5. $a$ is odd and $\beta = 0$,
6. $a$ is even, $p \not\equiv 1 \pmod 4$, and $\beta = 0$. -/
theorem frobeniusTrace_waterhouse_iff.{u} {F : Type u} [Field F] [Finite F] (p a : ℕ)
    [CharP F p] (hq : Nat.card F = p ^ a) (β : ℤ) :
    (∃ (W : WeierstrassCurve F) (_ : W.IsElliptic), W.frobeniusTrace = β) ↔
      β ^ 2 ≤ 4 * (p : ℤ) ^ a ∧
        (Int.gcd β p = 1 ∨
          (Even a ∧ (β = 2 * (p : ℤ) ^ (a / 2) ∨ β = -(2 * (p : ℤ) ^ (a / 2)))) ∨
          (Even a ∧ p % 3 ≠ 1 ∧ (β = (p : ℤ) ^ (a / 2) ∨ β = -((p : ℤ) ^ (a / 2)))) ∨
          (Odd a ∧ (p = 2 ∨ p = 3) ∧
            (β = (p : ℤ) ^ ((a + 1) / 2) ∨ β = -((p : ℤ) ^ ((a + 1) / 2)))) ∨
          (Odd a ∧ β = 0) ∨
          (Even a ∧ p % 4 ≠ 1 ∧ β = 0)) := by
  constructor
  · rintro ⟨W, hW, rfl⟩
    refine ⟨?_, PaperLib.WeierstrassCurve.frobeniusTrace_waterhouse_cases p a W hq⟩
    have hH := W.frobeniusTrace_sq_le_four_mul_card
    rw [hq, Nat.cast_pow] at hH
    exact hH
  · rintro ⟨hHasse, hcond⟩
    have hp : p.Prime := CharP.char_is_prime F p
    have _ : Fact p.Prime := ⟨hp⟩
    have ha_pos : 0 < a := by
      rcases eq_or_ne a 0 with rfl | ha0
      · rw [pow_zero] at hq
        exact absurd hq (Finite.one_lt_card (α := F)).ne'
      · exact Nat.pos_of_ne_zero ha0
    rcases hcond with hgcd | ⟨⟨m, rfl⟩, h2⟩ | ⟨⟨m, rfl⟩, hp3, h3⟩ | ⟨⟨k, rfl⟩, hp23, h4⟩ |
        ⟨⟨k, rfl⟩, rfl⟩ | ⟨⟨m, rfl⟩, hp4, rfl⟩
    · exact exists_isElliptic_frobeniusTrace_eq_of_gcd_eq_one hp ha_pos hq hHasse hgcd
    · rw [← two_mul] at hq h2
      simp only [Nat.mul_div_cancel_left m two_pos] at h2
      obtain ⟨W₀, hW₀, htr₀⟩ := exists_zmod_supersingular_trace_zero (p := p)
      let _ : Algebra (ZMod p) F := ZMod.algebra F p
      let W₁ := W₀.baseChange F
      have hfin : Module.finrank (ZMod p) F = 2 * m := by
        have hpow := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
        rw [Nat.card_zmod, hq] at hpow
        exact (Nat.pow_right_injective hp.two_le hpow).symm
      have hW₁_tr : W₁.frobeniusTrace = 2 * (-1 : ℤ) ^ m * (p : ℤ) ^ m := by
        rw [← W₀.frobeniusPowTrace_finrank F, hfin, frobeniusPowTrace_of_trace_zero_even W₀ htr₀ m]
      have hpm : β = 2 * (-1 : ℤ) ^ m * (p : ℤ) ^ m ∨
          β = -(2 * (-1 : ℤ) ^ m * (p : ℤ) ^ m) := by
        rcases neg_one_pow_eq_or ℤ m with h1 | h1 <;>
          · rw [h1]; simp only [mul_one, mul_neg_one, neg_mul, neg_neg]; tauto
      rcases hpm with rfl | rfl
      · exact ⟨W₁, inferInstance, hW₁_tr⟩
      · obtain ⟨W₂, hW₂, htr₂⟩ := exists_isElliptic_frobeniusTrace_neg_of_isElliptic hp W₁
        exact ⟨W₂, hW₂, htr₂.trans (congrArg Neg.neg hW₁_tr)⟩
    · rw [← two_mul] at hq h3
      simp only [Nat.mul_div_cancel_left m two_pos] at h3
      exact exists_isElliptic_frobeniusTrace_eq_case_three hp hq hp3 h3
    · simp only [show (2 * k + 1 + 1) / 2 = k + 1 by omega] at h4
      exact exists_isElliptic_frobeniusTrace_eq_case_four hp hq hp23 h4
    · obtain ⟨W₀, hW₀, htr₀⟩ := exists_zmod_supersingular_trace_zero (p := p)
      let _ : Algebra (ZMod p) F := ZMod.algebra F p
      let W₁ := W₀.baseChange F
      have hfin : Module.finrank (ZMod p) F = 2 * k + 1 := by
        have hpow := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
        rw [Nat.card_zmod, hq] at hpow
        exact (Nat.pow_right_injective hp.two_le hpow).symm
      have hW₁_tr : W₁.frobeniusTrace = 0 := by
        rw [← W₀.frobeniusPowTrace_finrank F, hfin, frobeniusPowTrace_of_trace_zero_odd W₀ htr₀ k]
      exact ⟨W₁, inferInstance, hW₁_tr⟩
    · rw [← two_mul] at hq
      exact exists_isElliptic_frobeniusTrace_eq_case_six hp hq hp4

end WaterhouseClassification

end WeierstrassCurve

end
