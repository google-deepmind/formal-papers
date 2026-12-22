module

public import PaperLib.InformationTheory.Coding.SubfieldSubcode
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Separable

import Mathlib.Algebra.Polynomial.Derivative

/-!
# Alternant Codes, Goppa Codes, Patterson's Theorem, and Möbius Invariance

This module formalizes alternant codes (`InformationTheory.alternantCode`), the barycentric nodal
derivative formula for dual GRS multipliers, Frobenius invariance and the Bardet–Mora–Tillich dual
decomposition of alternant codes, classical Goppa codes (`InformationTheory.goppaCode`), Patterson's
squaring theorem for binary square-free Goppa codes
(`InformationTheory.goppaCode_sq_eq_self_of_binary_squarefree`), Möbius transformation invariance of
GRS and alternant codes, and concrete non-vacuity witnesses on a `[8, 2]_2` binary Goppa code over
`GF(8)`.

## Main declarations

* `InformationTheory.alternantCode`,
  `InformationTheory.coe_grsNodalUnit_eq_eval_derivative_nodalPoly_inv`,
  `InformationTheory.alternantCode_eq_subfieldSubcode_grsCode`,
  `InformationTheory.extendScalars_euclideanDual_alternantCode`,
  `InformationTheory.extendScalars_euclideanDual_alternantCode_eq_iSup_grsCode`,
  `InformationTheory.alternantCode_frobenius_invariant`: alternant codes, nodal derivative dual
  formula, Frobenius invariance, and the Frobenius-sum decomposition of
  `(alternantCode F r x y)ᗮ_E`.
* `InformationTheory.goppaUnit`, `InformationTheory.goppaCode`,
  `InformationTheory.goppaCode_sq_eq_self_of_binary_squarefree`: Goppa codes and Patterson's theorem
  `G(x, Γ) = G(x, Γ^2)` for square-free binary Goppa codes.
* `InformationTheory.mobiusSupport`, `InformationTheory.mobiusMultiplier`,
  `InformationTheory.injective_mobiusSupport`, `InformationTheory.grsCode_mobiusPair`,
  `InformationTheory.alternantCode_mobiusPair`: Möbius transformation invariance of GRS and
  alternant codes.
* `InformationTheory.gf8_goppaPoly_ne_zero`, `InformationTheory.finrank_binaryGoppa_gf8_witness`,
  `InformationTheory.binaryGoppa_patterson_gf8_witness`: concrete non-vacuity and Patterson squaring
  witnesses on a `[8, 2]_2` binary Goppa code over `GF(8)`.

## References

* Rocco Mora, *On the matrix code of quadratic relationships for a Goppa code*, arXiv:2310.20497
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace InformationTheory

open TauCeti

/-! ### Alternant codes, GRS derivative dual, and Bardet–Mora–Tillich dual decomposition -/

section AlternantCodes

/-- The **alternant code** `alternantCode F r x y ≤ ι → F` of degree `r` over `F` with support
`x : ι → E` and multiplier `y : ι → Eˣ`, defined as
`LinearCode.subfieldSubcode F (grsCode x y r).euclideanDual`. -/
def alternantCode (F : Type*) [Field F] {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    (r : ℕ) (x : ι → E) (y : ι → Eˣ) : LinearCode F ι :=
  LinearCode.subfieldSubcode F (grsCode x y r).euclideanDual

/-- Defining equation for `alternantCode`. -/
theorem alternantCode_def (F : Type*) [Field F] {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    (r : ℕ) (x : ι → E) (y : ι → Eˣ) :
    alternantCode F r x y = LinearCode.subfieldSubcode F (grsCode x y r).euclideanDual := (rfl)

/-- Membership in `alternantCode F r x y` means
`embedCodeword F E ι c ∈ (grsCode x y r).euclideanDual`. -/
@[simp, grind =]
theorem mem_alternantCode_iff (F : Type*) [Field F] {E ι : Type*} [Field E] [Algebra F E]
    [Fintype ι] {r : ℕ} {x : ι → E} {y : ι → Eˣ} {c : ι → F} :
    c ∈ alternantCode F r x y ↔
      LinearCode.embedCodeword F E ι c ∈ (grsCode x y r).euclideanDual :=
  LinearCode.mem_subfieldSubcode_iff F

/-- Explicit orthogonality characterization of `alternantCode F r x y`: a word `c : ι → F` belongs
to `alternantCode F r x y` if and only if `∑ i, (y i : E) * (x i)^k * algebraMap F E (c i) = 0`
for all `k < r`. -/
theorem mem_alternantCode_iff_forall_pow (F : Type*) [Field F] {E ι : Type*} [Field E]
    [Algebra F E] [Fintype ι] {r : ℕ} {x : ι → E} {y : ι → Eˣ} {c : ι → F} :
    c ∈ alternantCode F r x y ↔
      ∀ k < r, ∑ i : ι, (y i : E) * (x i) ^ k * algebraMap F E (c i) = 0 := by
  rw [mem_alternantCode_iff, Submodule.mem_euclideanDual]
  constructor
  · intro hc k hk
    have hmem : (fun i ↦ (y i : E) * (x i) ^ k) ∈ grsCode x y r :=
      mem_grsCode.2 ⟨Polynomial.X ^ k, Polynomial.mem_degreeLT.2
        (by rw [Polynomial.degree_X_pow]; exact Nat.cast_lt.2 hk), fun i ↦ by simp⟩
    simpa [dotProduct, LinearCode.embedCodeword_apply] using hc _ hmem
  · intro hc w hw
    obtain ⟨P, hP, hPx⟩ := mem_grsCode.1 hw
    rw [Polynomial.mem_degreeLT] at hP
    by_cases hP0 : P = 0
    · subst hP0
      have hw0 : w = 0 := funext fun i ↦ by simpa using (hPx i).symm
      simp [hw0]
    · have hsum : w ⬝ᵥ LinearCode.embedCodeword F E ι c =
          ∑ k ∈ Finset.range r, P.coeff k *
            ∑ i : ι, (y i : E) * (x i) ^ k * algebraMap F E (c i) := by
        simp only [dotProduct, LinearCode.embedCodeword_apply]
        have hPx' : ∀ i, w i = ∑ k ∈ Finset.range r, P.coeff k * ((y i : E) * (x i) ^ k) := by
          intro i
          rw [← hPx i,
            Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt hP0).2 hP),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        simp_rw [hPx', Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hsum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [hc k (Finset.mem_range.1 hk), mul_zero]

/-- Derivative formula for the barycentric nodal weight unit:
`(grsNodalUnit hx i : E) = ((Polynomial.derivative (∏ j : ι, (X - C (x j)))).eval (x i))⁻¹`. -/
theorem coe_grsNodalUnit_eq_eval_derivative_nodalPoly_inv {E ι : Type*} [Field E] [Fintype ι]
    {x : ι → E} (hx : Function.Injective x) (i : ι) :
    (grsNodalUnit hx i : E) =
      ((Polynomial.derivative (∏ j : ι, (Polynomial.X - Polynomial.C (x j)))).eval (x i))⁻¹ := by
  classical
  rw [coe_grsNodalUnit]
  have hprod : (∏ j : ι, (Polynomial.X - Polynomial.C (x j))) =
      (Polynomial.X - Polynomial.C (x i)) *
        (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (x j))) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ Polynomial.X - Polynomial.C (x j))
      (Finset.mem_univ i)).symm
  rw [hprod, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, Polynomial.eval_prod]
  simp

/-- Presentation of an alternant code as the subfield subcode of the dual GRS code
`grsCode x (grsDualMultiplier hx y) (Fintype.card ι - r)`. -/
theorem alternantCode_eq_subfieldSubcode_grsCode (F : Type*) [Field F] {E ι : Type*} [Field E]
    [Algebra F E] [Fintype ι] {r : ℕ} {x : ι → E} (hx : Function.Injective x) (y : ι → Eˣ)
    (hr : r ≤ Fintype.card ι) :
    alternantCode F r x y =
      LinearCode.subfieldSubcode F (grsCode x (grsDualMultiplier hx y) (Fintype.card ι - r)) := by
  rw [alternantCode_def, euclideanDual_grsCode hx y hr]

/-- Frobenius invariance of alternant codes: raising both `x` and `y` to the `q^j`-th power
leaves `alternantCode F r x y` unchanged. -/
theorem alternantCode_frobenius_invariant (F : Type*) [Field F] [Fintype F] {E ι : Type*}
    [Field E] [Finite E] [Algebra F E] [Fintype ι] (j r : ℕ) (x : ι → E) (y : ι → Eˣ) :
    alternantCode F r (fun i ↦ x i ^ Fintype.card F ^ j) (fun i ↦ y i ^ Fintype.card F ^ j) =
      alternantCode F r x y := by
  ext c
  rw [mem_alternantCode_iff, ← LinearCode.frobeniusImage_grsCode,
    LinearCode.euclideanDual_frobeniusImage, LinearCode.mem_frobeniusImage_iff,
    mem_alternantCode_iff]
  have hfix : LinearCode.frobeniusWordMap (Fintype.card F ^ j) E ι
      (LinearCode.embedCodeword F E ι c) = LinearCode.embedCodeword F E ι c := by
    ext i
    simp only [LinearCode.frobeniusWordMap_apply, LinearCode.embedCodeword_apply, ← map_pow]
    congr 1
    induction j with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, FiniteField.pow_card, ih]
  constructor
  · rintro ⟨w, hw, hwc⟩
    have hw_eq : w = LinearCode.embedCodeword F E ι c :=
      LinearCode.injective_frobeniusWordMap F j E ι (hwc.trans hfix.symm)
    exact hw_eq ▸ hw
  · intro hc
    exact ⟨LinearCode.embedCodeword F E ι c, hc, hfix⟩

/-- **Bardet–Mora–Tillich (2023) dual decomposition of alternant codes**:
over a finite field extension `E / F` of degree `m = Module.finrank F E`, the scalar extension
of `(alternantCode F r x y).euclideanDual` equals
`⨆ j : Fin m, LinearCode.frobeniusImage F j (grsCode x y r)`. -/
theorem extendScalars_euclideanDual_alternantCode (F : Type*) [Field F] [Fintype F]
    {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    (r : ℕ) (x : ι → E) (y : ι → Eˣ) :
    LinearCode.extendScalars E (alternantCode F r x y).euclideanDual =
      ⨆ j : Fin (Module.finrank F E), LinearCode.frobeniusImage F j.val (grsCode x y r) := by
  let _ : Fintype E := Fintype.ofFinite E
  let m := Module.finrank F E
  have hm : 0 < m := Module.finrank_pos
  let G := grsCode x y r
  let D : LinearCode E ι := ⨆ j : Fin m, LinearCode.frobeniusImage F j.val G
  have hpow : ∀ a : E, a ^ Fintype.card F ^ m = a := by
    intro a
    have hcard : Fintype.card E = Fintype.card F ^ m := by
      simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := E)
    rw [← hcard, FiniteField.pow_card]
  have hcyc : LinearCode.frobeniusImage F m G = G := by
    ext z
    rw [LinearCode.mem_frobeniusImage_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      have heq : LinearCode.frobeniusWordMap (Fintype.card F ^ m) E ι c = c := by
        ext i; simp [LinearCode.frobeniusWordMap_apply, hpow]
      rw [heq]
      exact hc
    · intro hz
      exact ⟨z, hz, by ext i; simp [LinearCode.frobeniusWordMap_apply, hpow]⟩
  have hD_frob : LinearCode.frobeniusImage F 1 D = D := by
    dsimp only [D]
    rw [LinearCode.frobeniusImage_iSup]
    simp_rw [LinearCode.frobeniusImage_add]
    refine le_antisymm (iSup_le fun j ↦ ?_) (iSup_le fun k ↦ ?_)
    · by_cases hj : 1 + j.val < m
      · exact le_iSup (fun t : Fin m ↦ LinearCode.frobeniusImage F t.val G) ⟨1 + j.val, hj⟩
      · have hjm : 1 + j.val = m := by omega
        rw [hjm, hcyc]
        exact le_iSup_of_le ⟨0, hm⟩ (by simp)
    · by_cases hk : k.val = 0
      · have h0 : k = ⟨0, hm⟩ := Fin.ext hk
        subst h0
        have hm1 : 1 + (m - 1) = m := by omega
        refine le_iSup_of_le ⟨m - 1, by omega⟩ ?_
        rw [hm1, hcyc, LinearCode.frobeniusImage_zero]
      · refine le_iSup_of_le ⟨k.val - 1, by omega⟩ ?_
        have hk1 : 1 + (k.val - 1) = k.val := by omega
        rw [hk1]
  let U := D.euclideanDual
  have hU_frob : LinearCode.frobeniusImage F 1 U = U := by
    dsimp only [U]
    rw [← LinearCode.euclideanDual_frobeniusImage, hD_frob]
  have hdesc := LinearCode.extendScalars_subfieldSubcode_eq_of_frobeniusImage_eq F hU_frob
  have hsub : LinearCode.subfieldSubcode F U = alternantCode F r x y := by
    ext c
    rw [LinearCode.mem_subfieldSubcode_iff, mem_alternantCode_iff]
    dsimp only [U, D]
    simp only [Submodule.mem_euclideanDual]
    constructor
    · intro hc w hw
      have hwD : w ∈ ⨆ j : Fin m, LinearCode.frobeniusImage F j.val G :=
        le_iSup (fun j : Fin m ↦ LinearCode.frobeniusImage F j.val G) ⟨0, hm⟩
          (by simpa [G] using hw)
      exact hc w hwD
    · intro hc w hw
      rw [Submodule.iSup_eq_span] at hw
      induction hw using Submodule.span_induction with
      | mem z hz =>
        rcases Set.mem_iUnion.1 hz with ⟨j, hjz⟩
        rw [SetLike.mem_coe, LinearCode.mem_frobeniusImage_iff F] at hjz
        rcases hjz with ⟨g, hg, rfl⟩
        have hfix : LinearCode.frobeniusWordMap (Fintype.card F ^ j.val) E ι
            (LinearCode.embedCodeword F E ι c) = LinearCode.embedCodeword F E ι c := by
          ext i
          simp only [LinearCode.frobeniusWordMap_apply, LinearCode.embedCodeword_apply, ← map_pow]
          congr 1
          induction j.val with
          | zero => simp
          | succ n ih => rw [pow_succ, pow_mul, FiniteField.pow_card, ih]
        have hcg : g ⬝ᵥ LinearCode.embedCodeword F E ι c = 0 := hc g hg
        let φ := ((FiniteField.frobeniusAlgHom F E) ^ j.val).toRingHom
        have hφ : ∀ a : E, φ a = a ^ Fintype.card F ^ j.val := fun a ↦ by
          change (FiniteField.frobeniusAlgHom F E ^ j.val) a = a ^ Fintype.card F ^ j.val
          induction j.val generalizing a with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', AlgHom.mul_apply, ih, FiniteField.frobeniusAlgHom_apply,
              ← pow_mul, ← pow_succ]
        have hpow_dot :
            (∑ i : ι, g i ^ Fintype.card F ^ j.val * LinearCode.embedCodeword F E ι c i) = 0 := by
          calc (∑ i : ι, g i ^ Fintype.card F ^ j.val * LinearCode.embedCodeword F E ι c i)
              = ∑ i : ι, φ (g i) * φ (LinearCode.embedCodeword F E ι c i) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hi := congrFun hfix i
                simp only [LinearCode.frobeniusWordMap_apply] at hi
                rw [hφ (g i), hφ (LinearCode.embedCodeword F E ι c i), hi]
            _ = φ (g ⬝ᵥ LinearCode.embedCodeword F E ι c) := by
                simp only [dotProduct, map_sum, map_mul]
            _ = 0 := by rw [hcg, map_zero]
        simpa [dotProduct] using hpow_dot
      | zero => simp
      | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
      | smul r a _ ha => rw [smul_dotProduct, ha, smul_zero]
  rw [hsub] at hdesc
  have hdual_eq :
      LinearCode.extendScalars E (alternantCode F r x y).euclideanDual = U.euclideanDual := by
    rw [LinearCode.extendScalars_euclideanDual, hdesc]
  simpa only [U, Submodule.euclideanDual_euclideanDual] using hdual_eq

/-- Coordinate-power presentation of the Bardet–Mora–Tillich dual decomposition:
`extendScalars E (alternantCode F r x y).euclideanDual =`
`⨆ j : Fin m, grsCode (x ^ q^j) (y ^ q^j) r`. -/
theorem extendScalars_euclideanDual_alternantCode_eq_iSup_grsCode (F : Type*) [Field F]
    [Fintype F] {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    (r : ℕ) (x : ι → E) (y : ι → Eˣ) :
    LinearCode.extendScalars E (alternantCode F r x y).euclideanDual =
      ⨆ j : Fin (Module.finrank F E),
        grsCode (fun i ↦ x i ^ Fintype.card F ^ j.val)
            (fun i ↦ y i ^ Fintype.card F ^ j.val) r := by
  rw [extendScalars_euclideanDual_alternantCode]
  refine iSup_congr fun j ↦ LinearCode.frobeniusImage_grsCode F j.val r x y

end AlternantCodes

/-! ### Goppa codes and Patterson's squaring theorem -/

section GoppaCodes

/-- Column multiplier unit `i ↦ (Γ.eval (x i))⁻¹` of a Goppa code. -/
def goppaUnit {E ι : Type*} [Field E] (x : ι → E) (Γ : E[X])
    (hΓ : ∀ i, Γ.eval (x i) ≠ 0) (i : ι) : Eˣ :=
  (Units.mk0 (Γ.eval (x i)) (hΓ i))⁻¹

/-- Underlying field value of `goppaUnit x Γ hΓ i`. -/
@[simp, grind =]
theorem coe_goppaUnit {E ι : Type*} [Field E] (x : ι → E) (Γ : E[X])
    (hΓ : ∀ i, Γ.eval (x i) ≠ 0) (i : ι) :
    (goppaUnit x Γ hΓ i : E) = (Γ.eval (x i))⁻¹ := (rfl)

/-- The **Goppa code** `goppaCode F x Γ hΓ ≤ ι → F` with support `x : ι → E` and Goppa polynomial
`Γ : E[X]` nonvanishing on `x`, defined as `alternantCode F Γ.natDegree x (goppaUnit x Γ hΓ)`. -/
def goppaCode (F : Type*) [Field F] {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    (x : ι → E) (Γ : E[X]) (hΓ : ∀ i, Γ.eval (x i) ≠ 0) : LinearCode F ι :=
  alternantCode F Γ.natDegree x (goppaUnit x Γ hΓ)

/-- Defining equation for `goppaCode`. -/
theorem goppaCode_def (F : Type*) [Field F] {E ι : Type*} [Field E] [Algebra F E] [Fintype ι]
    (x : ι → E) (Γ : E[X]) (hΓ : ∀ i, Γ.eval (x i) ≠ 0) :
    goppaCode F x Γ hΓ = alternantCode F Γ.natDegree x (goppaUnit x Γ hΓ) := (rfl)

/-- Membership in `goppaCode F x Γ hΓ` characterized via polynomial evaluations of degree
`< Γ.natDegree`. -/
theorem mem_goppaCode_iff (F : Type*) [Field F] {E ι : Type*} [Field E] [Algebra F E]
    [Fintype ι] {x : ι → E} {Γ : E[X]} {hΓ : ∀ i, Γ.eval (x i) ≠ 0} {c : ι → F} :
    c ∈ goppaCode F x Γ hΓ ↔
      ∀ P ∈ Polynomial.degreeLT E Γ.natDegree,
        ∑ i : ι, (Γ.eval (x i))⁻¹ * P.eval (x i) * algebraMap F E (c i) = 0 := by
  rw [goppaCode_def, mem_alternantCode_iff, Submodule.mem_euclideanDual]
  constructor
  · intro hc P hP
    have hmem : (fun i ↦ (goppaUnit x Γ hΓ i : E) * P.eval (x i)) ∈
        grsCode x (goppaUnit x Γ hΓ) Γ.natDegree :=
      mem_grsCode.2 ⟨P, hP, fun _ ↦ rfl⟩
    simpa [dotProduct, LinearCode.embedCodeword_apply] using hc _ hmem
  · intro hc w hw
    obtain ⟨P, hP, hPx⟩ := mem_grsCode.1 hw
    have hw_eq : w = fun i ↦ (Γ.eval (x i))⁻¹ * P.eval (x i) := by
      ext i
      simpa using (hPx i).symm
    rw [hw_eq]
    simpa [dotProduct, LinearCode.embedCodeword_apply] using hc P hP

private theorem squarefree_dvd_of_dvd_sq {E : Type*} [Field E] {Γ g : E[X]}
    (hsq : Squarefree Γ) (hdvd : Γ ∣ g ^ 2) : Γ ∣ g := by
  classical
  by_contra hnot
  let d := EuclideanDomain.gcd Γ g
  have hdΓ : d ∣ Γ := EuclideanDomain.gcd_dvd_left Γ g
  have hdg : d ∣ g := EuclideanDomain.gcd_dvd_right Γ g
  obtain ⟨u, hu⟩ := hdΓ
  obtain ⟨v, hv⟩ := hdg
  have hd0 : d ≠ 0 := fun h ↦ hsq.ne_zero (by rw [hu, h, zero_mul])
  have huv_cop : IsCoprime u v := by
    let a := EuclideanDomain.gcdA Γ g
    let b := EuclideanDomain.gcdB Γ g
    have hab : d = Γ * a + g * b := EuclideanDomain.gcd_eq_gcd_ab Γ g
    refine ⟨a, b, ?_⟩
    apply mul_left_cancel₀ hd0
    calc d * (a * u + b * v) = (d * u) * a + (d * v) * b := by ring
      _ = Γ * a + g * b := by rw [← hu, ← hv]
      _ = d := hab.symm
      _ = d * 1 := (mul_one d).symm
  have hud : u ∣ d := by
    have hudv : u ∣ d * v ^ 2 := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply mul_left_cancel₀ hd0
      calc d * (d * v ^ 2) = (d * v) ^ 2 := by ring
        _ = g ^ 2 := by rw [← hv]
        _ = Γ * k := hk
        _ = (d * u) * k := by rw [hu]
        _ = d * (u * k) := by ring
    exact (huv_cop.pow_right (n := 2)).dvd_of_dvd_mul_right hudv
  have hu_unit : IsUnit u := hsq u (by
    rcases hud with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [hu, hw]
    ring)
  rcases hu_unit with ⟨uU, rfl⟩
  have hΓd : Γ ∣ d := ⟨(uU⁻¹ : E[X]ˣ), by rw [hu, mul_assoc, Units.mul_inv, mul_one]⟩
  exact hnot (hΓd.trans (EuclideanDomain.gcd_dvd_right Γ g))

/-- **Patterson's Theorem (1975)**: For a binary Goppa code (`Fintype.card F = 2`) with a
square-free Goppa polynomial `Γ` of degree `r`, squaring `Γ` preserves the code:
`goppaCode F x Γ hΓ = goppaCode F x (Γ ^ 2) hΓsq = alternantCode F (2 * r) x (1 / Γ(x)^2)`. -/
theorem goppaCode_sq_eq_self_of_binary_squarefree (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {E ι : Type*} [Field E] [Finite E] [Algebra F E] [Fintype ι]
    (x : ι → E) {Γ : E[X]} (hsq : Squarefree Γ) (hΓ : ∀ i, Γ.eval (x i) ≠ 0) :
    goppaCode F x Γ hΓ =
      goppaCode F x (Γ ^ 2) (fun i ↦ by simpa using pow_ne_zero 2 (hΓ i)) := by
  classical
  have hΓ0 : Γ ≠ 0 := hsq.ne_zero
  have hdeg_sq : (Γ ^ 2).natDegree = 2 * Γ.natDegree := by
    rw [sq, Polynomial.natDegree_mul hΓ0 hΓ0, two_mul]
  have h2F : (2 : F) = 0 := by
    have hcardU : Fintype.card Fˣ = 1 := by rw [Fintype.card_units, hF]
    have hsub : Subsingleton Fˣ := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have hneg1 : (-1 : Fˣ) = 1 := Subsingleton.elim _ _
    have hneg1' : (-1 : F) = 1 := congrArg Units.val hneg1
    calc (2 : F) = 1 + 1 := one_add_one_eq_two.symm
      _ = 1 + (-1 : F) := by rw [hneg1']
      _ = 0 := add_neg_cancel 1
  have h2E : (2 : E) = 0 := by
    calc (2 : E) = algebraMap F E 2 := (map_ofNat (algebraMap F E) 2).symm
      _ = 0 := by rw [h2F, map_zero]
  have hF_sq : ∀ a : F, a ^ 2 = a := by
    intro a
    by_cases ha : a = 0
    · subst ha; simp
    · have hcardU : Fintype.card Fˣ = 1 := by rw [Fintype.card_units, hF]
      have hsub : Subsingleton Fˣ := Fintype.card_le_one_iff_subsingleton.1 (by omega)
      have ha1 : Units.mk0 a ha = 1 := Subsingleton.elim _ _
      have ha1' : a = 1 := congrArg Units.val ha1
      subst ha1'
      simp
  ext c
  rw [mem_goppaCode_iff, mem_goppaCode_iff, hdeg_sq]
  constructor
  · intro hc P hP
    let R := E[X] ⧸ Ideal.span {Γ}
    let monicΓ : E[X] := Polynomial.C Γ.leadingCoeff⁻¹ * Γ
    have hmonic : monicΓ.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.2 hΓ0)]
    have hdeg_monic : monicΓ.natDegree = Γ.natDegree := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hΓ0))]
    have hspan_eq : Ideal.span {monicΓ} = Ideal.span {Γ} := by
      refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
      · intro p hp
        rw [Set.mem_singleton_iff] at hp
        rw [hp]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton Γ))
      · intro p hp
        rw [Set.mem_singleton_iff] at hp
        have hΓ_eq : Γ = Polynomial.C Γ.leadingCoeff * monicΓ := by
          dsimp only [monicΓ]
          rw [← mul_assoc, ← Polynomial.C_mul,
            mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.2 hΓ0), Polynomial.C_1, one_mul]
        rw [hp, hΓ_eq]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton monicΓ))
    let quotMap : Polynomial.degreeLT E Γ.natDegree →ₗ[E] R :=
      { toFun := fun f ↦ Ideal.Quotient.mk (Ideal.span {Γ}) f.val
        map_add' := fun f g ↦ by simp
        map_smul' := fun r f ↦ by
          change Ideal.Quotient.mk (Ideal.span {Γ}) (r • f.val) =
            r • Ideal.Quotient.mk (Ideal.span {Γ}) f.val
          rw [Algebra.smul_def, Algebra.smul_def, map_mul]
          rfl }
    have hquot_surj : Function.Surjective quotMap := by
      intro q
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hlt : (g %ₘ monicΓ).degree < ↑Γ.natDegree := by
        rw [← hdeg_monic, ← Polynomial.degree_eq_natDegree hmonic.ne_zero]
        exact Polynomial.degree_modByMonic_lt g hmonic
      refine ⟨⟨g %ₘ monicΓ, Polynomial.mem_degreeLT.2 hlt⟩, ?_⟩
      dsimp only [quotMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← hspan_eq,
        Ideal.mem_span_singleton]
      exact Polynomial.dvd_modByMonic_sub g monicΓ
    have : Finite (Polynomial.degreeLT E Γ.natDegree) := by
      let iso : Polynomial.degreeLT E Γ.natDegree →ₗ[E] (Fin Γ.natDegree → E) :=
        { toFun := fun f i ↦ f.val.coeff i.val
          map_add' := fun f g ↦ by ext i; simp
          map_smul' := fun r f ↦ by ext i; simp }
      have hinj : Function.Injective iso := by
        intro f g hfg
        ext n
        by_cases hn : n < Γ.natDegree
        · exact congrFun hfg ⟨n, hn⟩
        · have hf := Polynomial.mem_degreeLT.1 f.property
          have hg := Polynomial.mem_degreeLT.1 g.property
          rw [Polynomial.degree_lt_iff_coeff_zero] at hf hg
          rw [hf n (not_lt.1 hn), hg n (not_lt.1 hn)]
      exact Finite.of_injective iso hinj
    have : Finite R := Finite.of_surjective quotMap hquot_surj
    have h2R : (2 : R) = 0 := by
      calc (2 : R) = Ideal.Quotient.mk (Ideal.span {Γ}) (2 : E[X]) :=
            (map_ofNat (Ideal.Quotient.mk (Ideal.span {Γ})) 2).symm
        _ = Ideal.Quotient.mk (Ideal.span {Γ}) (Polynomial.C (2 : E)) := by
            rw [Polynomial.C_ofNat]
        _ = 0 := by rw [h2E, Polynomial.C_0, map_zero]
    let sqHom : R →+* R :=
      { toFun := fun q ↦ q ^ 2
        map_one' := one_pow 2
        map_mul' := fun a b ↦ mul_pow a b 2
        map_zero' := zero_pow (by decide)
        map_add' := fun a b ↦ by
          rw [add_sq]
          have h2ab : 2 * a * b = 0 := by rw [h2R, zero_mul, zero_mul]
          rw [h2ab, add_zero] }
    have hquot_sq_zero : ∀ q : R, q ^ 2 = 0 → q = 0 := by
      intro q hq2
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq2
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact squarefree_dvd_of_dvd_sq hsq hq2
    have hfrob_inj : Function.Injective sqHom := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      exact hquot_sq_zero q hq
    have hfrob_surj : Function.Surjective sqHom :=
      (Finite.injective_iff_bijective).1 hfrob_inj |>.2
    obtain ⟨B₀R, hB₀R⟩ := hfrob_surj (Ideal.Quotient.mk (Ideal.span {Γ}) P)
    obtain ⟨B₀, rfl⟩ := Ideal.Quotient.mk_surjective B₀R
    let B : E[X] := B₀ %ₘ monicΓ
    have hB_deg : B ∈ Polynomial.degreeLT E Γ.natDegree := by
      rw [Polynomial.mem_degreeLT, ← hdeg_monic, ← Polynomial.degree_eq_natDegree hmonic.ne_zero]
      exact Polynomial.degree_modByMonic_lt B₀ hmonic
    have hB_dvd : Γ ∣ P - B ^ 2 := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      have hB₀_eq :
          Ideal.Quotient.mk (Ideal.span {Γ}) B = Ideal.Quotient.mk (Ideal.span {Γ}) B₀ := by
        rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← hspan_eq,
          Ideal.mem_span_singleton]
        exact Polynomial.dvd_modByMonic_sub B₀ monicΓ
      rw [map_pow, hB₀_eq, ← map_pow]
      exact hB₀R.symm
    rcases hB_dvd with ⟨A, hA_eq⟩
    have hA_deg : A ∈ Polynomial.degreeLT E Γ.natDegree := by
      rw [Polynomial.mem_degreeLT] at hP hB_deg ⊢
      by_cases hA0 : A = 0
      · subst hA0
        simp
      · have hB2_deg : (B ^ 2).degree < ↑(2 * Γ.natDegree) := by
          refine (Polynomial.degree_pow_le B 2).trans_lt ?_
          cases hBd : B.degree with
          | bot =>
            rw [show (2 • (⊥ : WithBot ℕ)) = ⊥ from by simp]
            exact WithBot.bot_lt_coe _
          | coe d =>
            rw [hBd] at hB_deg
            have hd : d < Γ.natDegree := WithBot.coe_lt_coe.1 hB_deg
            have h2d : 2 * d < 2 * Γ.natDegree := by omega
            change (2 • (d : WithBot ℕ)) < ((2 * Γ.natDegree : ℕ) : WithBot ℕ)
            rw [nsmul_eq_mul, ← Nat.cast_ofNat, ← Nat.cast_mul]
            exact WithBot.coe_lt_coe.2 h2d
        have hPsub_deg : (P - B ^ 2).degree < ↑(2 * Γ.natDegree) :=
          (Polynomial.degree_sub_le P (B ^ 2)).trans_lt (max_lt hP hB2_deg)
        have hmul_lt : (Γ * A).natDegree < 2 * Γ.natDegree := by
          rw [← hA_eq]
          exact (Polynomial.natDegree_lt_iff_degree_lt
            (by rw [hA_eq]; exact mul_ne_zero hΓ0 hA0)).2 hPsub_deg
        rw [Polynomial.natDegree_mul hΓ0 hA0] at hmul_lt
        exact (Polynomial.natDegree_lt_iff_degree_lt hA0).1 (by omega)
    have hP_eq : P = A * Γ + B ^ 2 := by linear_combination hA_eq
    have hsum_sq : ∀ (s : Finset ι) (f : ι → E), (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq, ih]
        have h2zero : (2 : E) * f a * (∑ i ∈ s, f i) = 0 := by rw [h2E, zero_mul, zero_mul]
        rw [h2zero, add_zero]
    have hA_sum := hc A hA_deg
    have hB_sum := hc B hB_deg
    simp only [Polynomial.eval_pow]
    calc ∑ i : ι, (Γ.eval (x i) ^ 2)⁻¹ * P.eval (x i) * algebraMap F E (c i)
        = ∑ i : ι, (Γ.eval (x i) ^ 2)⁻¹ * (A.eval (x i) * Γ.eval (x i) + B.eval (x i) ^ 2) *
            algebraMap F E (c i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hP_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow]
      _ = (∑ i : ι, (Γ.eval (x i))⁻¹ * A.eval (x i) * algebraMap F E (c i)) +
            (∑ i : ι, (Γ.eval (x i))⁻¹ * B.eval (x i) * algebraMap F E (c i)) ^ 2 := by
          rw [hsum_sq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : Γ.eval (x i) ≠ 0 := hΓ i
          have hci : algebraMap F E (c i) ^ 2 = algebraMap F E (c i) := by
            rw [← map_pow, hF_sq (c i)]
          have hterm1 : (Γ.eval (x i) ^ 2)⁻¹ * (A.eval (x i) * Γ.eval (x i)) =
              (Γ.eval (x i))⁻¹ * A.eval (x i) := by
            rw [sq, mul_inv]
            calc (Γ.eval (x i))⁻¹ * (Γ.eval (x i))⁻¹ * (A.eval (x i) * Γ.eval (x i))
                = (Γ.eval (x i))⁻¹ * A.eval (x i) * ((Γ.eval (x i))⁻¹ * Γ.eval (x i)) := by ring
              _ = (Γ.eval (x i))⁻¹ * A.eval (x i) := by rw [inv_mul_cancel₀ hi, mul_one]
          have hterm2 : (Γ.eval (x i) ^ 2)⁻¹ * B.eval (x i) ^ 2 * algebraMap F E (c i) =
              ((Γ.eval (x i))⁻¹ * B.eval (x i) * algebraMap F E (c i)) ^ 2 := by
            rw [sq (Γ.eval (x i)), mul_inv]
            calc ((Γ.eval (x i))⁻¹ * (Γ.eval (x i))⁻¹) * B.eval (x i) ^ 2 *
                  algebraMap F E (c i)
                = ((Γ.eval (x i))⁻¹ * B.eval (x i)) ^ 2 * algebraMap F E (c i) ^ 2 := by
                  rw [hci]; ring
              _ = ((Γ.eval (x i))⁻¹ * B.eval (x i) * algebraMap F E (c i)) ^ 2 := by ring
          rw [mul_add, add_mul, hterm1, hterm2]
      _ = 0 := by rw [hA_sum, hB_sum]; simp
  · intro hc P hP
    have hPQ : P * Γ ∈ Polynomial.degreeLT E (2 * Γ.natDegree) := by
      rw [Polynomial.mem_degreeLT] at hP ⊢
      calc (P * Γ).degree ≤ P.degree + Γ.degree := Polynomial.degree_mul_le P Γ
        _ < ↑Γ.natDegree + Γ.degree :=
          WithBot.add_lt_add_right (Polynomial.degree_ne_bot.2 hΓ0) hP
        _ = ↑(2 * Γ.natDegree) := by
          rw [Polynomial.degree_eq_natDegree hΓ0]
          norm_cast
          omega
    have hsum := hc (P * Γ) hPQ
    refine Eq.trans ?_ hsum
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : Γ.eval (x i) ≠ 0 := hΓ i
    simp only [Polynomial.eval_mul, Polynomial.eval_pow]
    rw [sq, mul_inv]
    calc (Γ.eval (x i))⁻¹ * P.eval (x i) * algebraMap F E (c i)
        = (Γ.eval (x i))⁻¹ * ((Γ.eval (x i))⁻¹ * Γ.eval (x i)) *
            P.eval (x i) * algebraMap F E (c i) := by rw [inv_mul_cancel₀ hi, mul_one]
      _ = (Γ.eval (x i))⁻¹ * (Γ.eval (x i))⁻¹ * (P.eval (x i) * Γ.eval (x i)) *
            algebraMap F E (c i) := by ring

end GoppaCodes

/-! ### Möbius transformation invariance of GRS and alternant codes -/

section MobiusInvariance

/-- Möbius-transformed support `x'_i = (a * x_i + b) / (c * x_i + d)`. -/
def mobiusSupport {E ι : Type*} [Field E] (a b c d : E) (x : ι → E) : ι → E :=
  fun i ↦ (a * x i + b) * (c * x i + d)⁻¹

/-- Evaluation formula for `mobiusSupport`. -/
@[simp, grind =]
theorem mobiusSupport_apply {E ι : Type*} [Field E] (a b c d : E) (x : ι → E) (i : ι) :
    mobiusSupport a b c d x i = (a * x i + b) * (c * x i + d)⁻¹ := (rfl)

/-- Injectivity of `mobiusSupport a b c d x` whenever `x` is injective, `a * d - b * c ≠ 0`, and
`c * x i + d ≠ 0` for all `i`. -/
theorem injective_mobiusSupport {E ι : Type*} [Field E] {a b c d : E} {x : ι → E}
    (hx : Function.Injective x) (hdet : a * d - b * c ≠ 0) (hden : ∀ i, c * x i + d ≠ 0) :
    Function.Injective (mobiusSupport a b c d x) := by
  intro i j hij
  simp only [mobiusSupport_apply] at hij
  have hi : c * x i + d ≠ 0 := hden i
  have hj : c * x j + d ≠ 0 := hden j
  have hcross : (a * x i + b) * (c * x j + d) = (a * x j + b) * (c * x i + d) := by
    calc (a * x i + b) * (c * x j + d)
        = ((a * x i + b) * (c * x i + d)⁻¹) * (c * x i + d) * (c * x j + d) := by
          rw [mul_assoc (a * x i + b), inv_mul_cancel₀ hi, mul_one]
      _ = ((a * x j + b) * (c * x j + d)⁻¹) * (c * x i + d) * (c * x j + d) := by rw [hij]
      _ = (a * x j + b) * (c * x i + d) := by
          rw [mul_right_comm _ (c * x i + d), mul_assoc (a * x j + b), inv_mul_cancel₀ hj, mul_one]
  have hdiff : (a * d - b * c) * (x i - x j) = 0 := by linear_combination hcross
  rw [mul_eq_zero] at hdiff
  exact hx (sub_eq_zero.1 (hdiff.resolve_left hdet))

/-- Möbius-transformed column multiplier `y'_i = λ * (c * x_i + d)^{r - 1} * y_i`. -/
def mobiusMultiplier {E ι : Type*} [Field E] (c d lam : E) (r : ℕ) (x : ι → E) (y : ι → Eˣ)
    (hden : ∀ i, c * x i + d ≠ 0) (hlam : lam ≠ 0) : ι → Eˣ :=
  fun i ↦ Units.mk0 (lam * (c * x i + d) ^ ((r : ℤ) - 1))
    (mul_ne_zero hlam (zpow_ne_zero _ (hden i))) * y i

/-- Underlying field value of `mobiusMultiplier`. -/
@[simp, grind =]
theorem coe_mobiusMultiplier {E ι : Type*} [Field E] (c d lam : E) (r : ℕ) (x : ι → E)
    (y : ι → Eˣ) (hden : ∀ i, c * x i + d ≠ 0) (hlam : lam ≠ 0) (i : ι) :
    (mobiusMultiplier c d lam r x y hden hlam i : E) =
      lam * (c * x i + d) ^ ((r : ℤ) - 1) * (y i : E) := (rfl)

private theorem mobiusSupport_inv {E : Type*} [Field E] {a b c d x : E}
    (hdet : a * d - b * c ≠ 0) (hi : c * x + d ≠ 0) :
    (d * ((a * x + b) * (c * x + d)⁻¹) + (-b)) *
      ((-c) * ((a * x + b) * (c * x + d)⁻¹) + a)⁻¹ = x := by
  have hb_eq : (-b) = (-b * (c * x + d)) * (c * x + d)⁻¹ := by
    rw [mul_assoc, mul_inv_cancel₀ hi, mul_one]
  have ha_eq : a = (a * (c * x + d)) * (c * x + d)⁻¹ := by
    rw [mul_assoc, mul_inv_cancel₀ hi, mul_one]
  have hnum : d * ((a * x + b) * (c * x + d)⁻¹) + (-b) =
      (a * d - b * c) * x * (c * x + d)⁻¹ := by
    calc d * ((a * x + b) * (c * x + d)⁻¹) + (-b)
        = d * ((a * x + b) * (c * x + d)⁻¹) + ((-b * (c * x + d)) * (c * x + d)⁻¹) := by
          rw [← hb_eq]
      _ = (a * d - b * c) * x * (c * x + d)⁻¹ := by ring
  have hden' : (-c) * ((a * x + b) * (c * x + d)⁻¹) + a =
      (a * d - b * c) * (c * x + d)⁻¹ := by
    calc (-c) * ((a * x + b) * (c * x + d)⁻¹) + a
        = (-c) * ((a * x + b) * (c * x + d)⁻¹) + ((a * (c * x + d)) * (c * x + d)⁻¹) := by
          rw [← ha_eq]
      _ = (a * d - b * c) * (c * x + d)⁻¹ := by ring
  rw [hnum, hden', mul_inv, inv_inv]
  calc (a * d - b * c) * x * (c * x + d)⁻¹ * ((a * d - b * c)⁻¹ * (c * x + d))
      = x * ((a * d - b * c) * (a * d - b * c)⁻¹) * ((c * x + d)⁻¹ * (c * x + d)) := by ring
    _ = x := by rw [mul_inv_cancel₀ hdet, inv_mul_cancel₀ hi, mul_one, mul_one]

private theorem degree_linear_le_one {E : Type*} [Field E] (a b : E) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).degree ≤ ((1 : ℕ) : WithBot ℕ) := by
  refine (Polynomial.degree_add_le _ _).trans
    (max_le ?_ (Polynomial.degree_C_le.trans (by simp)))
  exact (Polynomial.degree_mul_le _ _).trans
    (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le)

private theorem degree_linear_pow_le {E : Type*} [Field E] (a b : E) (k : ℕ) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ k).degree ≤ ((k : ℕ) : WithBot ℕ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine (Polynomial.degree_mul_le _ _).trans ?_
    have h1 := degree_linear_le_one a b
    have hadd : ((n : ℕ) : WithBot ℕ) + ((1 : ℕ) : WithBot ℕ) = ((n + 1 : ℕ) : WithBot ℕ) := by
      norm_cast
    exact (add_le_add ih h1).trans_eq hadd

private theorem degree_linear_mul_pow_lt {E : Type*} [Field E] (c a b d e : E) (k m : ℕ) :
    (Polynomial.C c * (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ k *
      (Polynomial.C d * Polynomial.X + Polynomial.C e) ^ m).degree < ↑(k + m + 1) := by
  have hp1 := degree_linear_pow_le a b k
  have hp2 := degree_linear_pow_le d e m
  have h1 : (Polynomial.C c * (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ k).degree ≤
      ((k : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_mul_le _ _).trans ?_
    exact (add_le_add Polynomial.degree_C_le hp1).trans_eq (zero_add _)
  have hmul : (Polynomial.C c * (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ k *
      (Polynomial.C d * Polynomial.X + Polynomial.C e) ^ m).degree ≤
      ((k + m : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_mul_le _ _).trans ?_
    have hadd : ((k : ℕ) : WithBot ℕ) + ((m : ℕ) : WithBot ℕ) = ((k + m : ℕ) : WithBot ℕ) := by
      norm_cast
    exact (add_le_add h1 hp2).trans_eq hadd
  exact hmul.trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_self (k + m)))

/-- **Möbius invariance of Generalized Reed–Solomon codes**: for `a * d - b * c ≠ 0`, `lam ≠ 0`,
and `c * x i + d ≠ 0` for all `i`,
`grsCode (mobiusSupport a b c d x) (mobiusMultiplier c d lam r x y hden hlam) r = grsCode x y r`. -/
theorem grsCode_mobiusPair {E ι : Type*} [Field E] (a b c d lam : E) (r : ℕ)
    (x : ι → E) (y : ι → Eˣ) (hdet : a * d - b * c ≠ 0)
    (hden : ∀ i, c * x i + d ≠ 0) (hlam : lam ≠ 0) :
    grsCode (mobiusSupport a b c d x) (mobiusMultiplier c d lam r x y hden hlam) r =
      grsCode x y r := by
  ext w
  rw [mem_grsCode, mem_grsCode]
  constructor
  · rintro ⟨P, hP, hPx⟩
    rw [Polynomial.mem_degreeLT] at hP
    let Q : E[X] := ∑ k ∈ Finset.range r, Polynomial.C (lam * P.coeff k) *
      (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ k *
      (Polynomial.C c * Polynomial.X + Polynomial.C d) ^ (r - 1 - k)
    refine ⟨Q, Polynomial.mem_degreeLT.2 ?_, fun i ↦ ?_⟩
    · refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe r)).2 fun k hk ↦ ?_)
      have hkr : k < r := Finset.mem_range.1 hk
      have hr_eq : k + (r - 1 - k) + 1 = r := by omega
      have hdeg := degree_linear_mul_pow_lt (lam * P.coeff k) a b c d k (r - 1 - k)
      rwa [hr_eq] at hdeg
    · rw [← hPx i, coe_mobiusMultiplier, mobiusSupport_apply]
      have hi : c * x i + d ≠ 0 := hden i
      have hP_eval : P.eval ((a * x i + b) * (c * x i + d)⁻¹) =
          ∑ k ∈ Finset.range r, P.coeff k * ((a * x i + b) * (c * x i + d)⁻¹) ^ k := by
        by_cases hP0 : P = 0
        · subst hP0; simp
        · exact Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt hP0).2 hP) _
      have hQ_eval : Q.eval (x i) = ∑ k ∈ Finset.range r,
          lam * P.coeff k * (a * x i + b) ^ k * (c * x i + d) ^ (r - 1 - k) := by
        dsimp only [Q]
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X]
      rw [hP_eval, hQ_eval, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k < r := Finset.mem_range.1 hk
      have hpow_id : (c * x i + d) ^ ((r : ℤ) - 1) * ((a * x i + b) * (c * x i + d)⁻¹) ^ k =
          (a * x i + b) ^ k * (c * x i + d) ^ (r - 1 - k) := by
        rw [mul_pow, inv_pow, ← zpow_natCast (c * x i + d) k,
          ← zpow_natCast (c * x i + d) (r - 1 - k)]
        have hexp : ((r : ℤ) - 1) + (-(k : ℤ)) = ((r - 1 - k : ℕ) : ℤ) := by omega
        calc (c * x i + d) ^ ((r : ℤ) - 1) * ((a * x i + b) ^ k * ((c * x i + d) ^ (k : ℤ))⁻¹)
            = (a * x i + b) ^ k *
                ((c * x i + d) ^ ((r : ℤ) - 1) * (c * x i + d) ^ (-(k : ℤ))) := by
              rw [← zpow_neg]; ring
          _ = (a * x i + b) ^ k * (c * x i + d) ^ (((r : ℤ) - 1) + (-(k : ℤ))) := by
              rw [← zpow_add₀ hi]
          _ = (a * x i + b) ^ k * (c * x i + d) ^ ((r - 1 - k : ℕ) : ℤ) := by rw [hexp]
      calc (y i : E) * (lam * P.coeff k * (a * x i + b) ^ k * (c * x i + d) ^ (r - 1 - k))
          = (y i : E) * (lam * P.coeff k *
              ((a * x i + b) ^ k * (c * x i + d) ^ (r - 1 - k))) := by ring
        _ = (y i : E) * (lam * P.coeff k *
              ((c * x i + d) ^ ((r : ℤ) - 1) * ((a * x i + b) * (c * x i + d)⁻¹) ^ k)) := by
            rw [← hpow_id]
        _ = lam * (c * x i + d) ^ ((r : ℤ) - 1) * (y i : E) *
              (P.coeff k * ((a * x i + b) * (c * x i + d)⁻¹) ^ k) := by ring
  · rintro ⟨Q, hQ, hQx⟩
    rw [Polynomial.mem_degreeLT] at hQ
    let x' := mobiusSupport a b c d x
    let y' := mobiusMultiplier c d lam r x y hden hlam
    have hden' : ∀ i, (-c) * x' i + a ≠ 0 := by
      intro i
      have hi : c * x i + d ≠ 0 := hden i
      have hid : (-c) * ((a * x i + b) * (c * x i + d)⁻¹) + a =
          (a * d - b * c) * (c * x i + d)⁻¹ := by
        have ha_eq : a = (a * (c * x i + d)) * (c * x i + d)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hi, mul_one]
        calc (-c) * ((a * x i + b) * (c * x i + d)⁻¹) + a
            = (-c) * ((a * x i + b) * (c * x i + d)⁻¹) +
                ((a * (c * x i + d)) * (c * x i + d)⁻¹) := by rw [← ha_eq]
          _ = (a * d - b * c) * (c * x i + d)⁻¹ := by ring
      dsimp only [x']
      rw [mobiusSupport_apply, hid]
      exact mul_ne_zero hdet (inv_ne_zero hi)
    have hx_inv : ∀ i, mobiusSupport d (-b) (-c) a x' i = x i := by
      intro i
      dsimp only [x']
      simp only [mobiusSupport_apply]
      exact mobiusSupport_inv hdet (hden i)
    have hy_inv : ∀ i,
        lam⁻¹ * (a * d - b * c) ^ (1 - (r : ℤ)) * ((-c) * x' i + a) ^ ((r : ℤ) - 1) *
          (y' i : E) = (y i : E) := by
      intro i
      have hi : c * x i + d ≠ 0 := hden i
      have hid : (-c) * x' i + a = (a * d - b * c) * (c * x i + d)⁻¹ := by
        simp only [x', mobiusSupport_apply]
        have ha_eq : a = (a * (c * x i + d)) * (c * x i + d)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hi, mul_one]
        calc (-c) * ((a * x i + b) * (c * x i + d)⁻¹) + a
            = (-c) * ((a * x i + b) * (c * x i + d)⁻¹) +
                ((a * (c * x i + d)) * (c * x i + d)⁻¹) := by rw [← ha_eq]
          _ = (a * d - b * c) * (c * x i + d)⁻¹ := by ring
      simp only [y', coe_mobiusMultiplier]
      rw [hid, mul_zpow, inv_zpow, ← zpow_neg]
      have h1 : (a * d - b * c) ^ (1 - (r : ℤ)) * (a * d - b * c) ^ ((r : ℤ) - 1) = 1 := by
        rw [← zpow_add₀ hdet]
        simp
      have h2 : (c * x i + d) ^ (-((r : ℤ) - 1)) * (c * x i + d) ^ ((r : ℤ) - 1) = 1 := by
        rw [← zpow_add₀ hi]
        simp
      calc lam⁻¹ * (a * d - b * c) ^ (1 - (r : ℤ)) *
            ((a * d - b * c) ^ ((r : ℤ) - 1) * (c * x i + d) ^ (-((r : ℤ) - 1))) *
            (lam * (c * x i + d) ^ ((r : ℤ) - 1) * (y i : E))
          = (lam⁻¹ * lam) *
              ((a * d - b * c) ^ (1 - (r : ℤ)) * (a * d - b * c) ^ ((r : ℤ) - 1)) *
              ((c * x i + d) ^ (-((r : ℤ) - 1)) * (c * x i + d) ^ ((r : ℤ) - 1)) *
              (y i : E) := by ring
        _ = (y i : E) := by rw [inv_mul_cancel₀ hlam, h1, h2, one_mul, one_mul, one_mul]
    let lam' := lam⁻¹ * (a * d - b * c) ^ (1 - (r : ℤ))
    let P : E[X] := ∑ k ∈ Finset.range r, Polynomial.C (lam' * Q.coeff k) *
      (Polynomial.C d * Polynomial.X + Polynomial.C (-b)) ^ k *
      (Polynomial.C (-c) * Polynomial.X + Polynomial.C a) ^ (r - 1 - k)
    refine ⟨P, Polynomial.mem_degreeLT.2 ?_, fun i ↦ ?_⟩
    · refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe r)).2 fun k hk ↦ ?_)
      have hkr : k < r := Finset.mem_range.1 hk
      have hr_eq : k + (r - 1 - k) + 1 = r := by omega
      have hdeg := degree_linear_mul_pow_lt (lam' * Q.coeff k) d (-b) (-c) a k (r - 1 - k)
      rwa [hr_eq] at hdeg
    · rw [← hQx i]
      have hi' : (-c) * x' i + a ≠ 0 := hden' i
      have hQ_eval : Q.eval (x i) =
          ∑ k ∈ Finset.range r, Q.coeff k * ((d * x' i + (-b)) * ((-c) * x' i + a)⁻¹) ^ k := by
        rw [← hx_inv i, mobiusSupport_apply]
        by_cases hQ0 : Q = 0
        · subst hQ0; simp
        · exact Polynomial.eval_eq_sum_range' ((Polynomial.natDegree_lt_iff_degree_lt hQ0).2 hQ) _
      have hP_eval : P.eval (x' i) = ∑ k ∈ Finset.range r,
          lam' * Q.coeff k * (d * x' i + (-b)) ^ k * ((-c) * x' i + a) ^ (r - 1 - k) := by
        dsimp only [P]
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X]
      rw [hQ_eval, hP_eval, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k < r := Finset.mem_range.1 hk
      have hpow_id : ((-c) * x' i + a) ^ ((r : ℤ) - 1) *
            ((d * x' i + (-b)) * ((-c) * x' i + a)⁻¹) ^ k =
          (d * x' i + (-b)) ^ k * ((-c) * x' i + a) ^ (r - 1 - k) := by
        rw [mul_pow, inv_pow, ← zpow_natCast ((-c) * x' i + a) k,
          ← zpow_natCast ((-c) * x' i + a) (r - 1 - k)]
        have hexp : ((r : ℤ) - 1) + (-(k : ℤ)) = ((r - 1 - k : ℕ) : ℤ) := by omega
        calc ((-c) * x' i + a) ^ ((r : ℤ) - 1) *
              ((d * x' i + (-b)) ^ k * (((-c) * x' i + a) ^ (k : ℤ))⁻¹)
            = (d * x' i + (-b)) ^ k *
                (((-c) * x' i + a) ^ ((r : ℤ) - 1) * ((-c) * x' i + a) ^ (-(k : ℤ))) := by
              rw [← zpow_neg]; ring
          _ = (d * x' i + (-b)) ^ k * ((-c) * x' i + a) ^ (((r : ℤ) - 1) + (-(k : ℤ))) := by
              rw [← zpow_add₀ hi']
          _ = (d * x' i + (-b)) ^ k * ((-c) * x' i + a) ^ ((r - 1 - k : ℕ) : ℤ) := by rw [hexp]
      calc (y' i : E) * (lam' * Q.coeff k * (d * x' i + (-b)) ^ k * ((-c) * x' i + a) ^ (r - 1 - k))
          = (y' i : E) * (lam' * Q.coeff k *
              (((-c) * x' i + a) ^ ((r : ℤ) - 1) *
                ((d * x' i + (-b)) * ((-c) * x' i + a)⁻¹) ^ k)) := by
              rw [hpow_id]
              ring
        _ = (lam' * ((-c) * x' i + a) ^ ((r : ℤ) - 1) * (y' i : E)) *
              (Q.coeff k * ((d * x' i + (-b)) * ((-c) * x' i + a)⁻¹) ^ k) := by ring
        _ = (y i : E) * (Q.coeff k * ((d * x' i + (-b)) * ((-c) * x' i + a)⁻¹) ^ k) := by
            rw [hy_inv i]

/-- **Möbius invariance of alternant codes**: for `a * d - b * c ≠ 0`, `lam ≠ 0`, and
`c * x i + d ≠ 0` for all `i`,
`alternantCode F r (mobiusSupport a b c d x) (mobiusMultiplier c d lam r x y hden hlam)` equals
`alternantCode F r x y`. -/
theorem alternantCode_mobiusPair (F : Type*) [Field F] {E ι : Type*} [Field E] [Algebra F E]
    [Fintype ι] (a b c d lam : E) (r : ℕ) (x : ι → E) (y : ι → Eˣ)
    (hdet : a * d - b * c ≠ 0) (hden : ∀ i, c * x i + d ≠ 0) (hlam : lam ≠ 0) :
    alternantCode F r (mobiusSupport a b c d x) (mobiusMultiplier c d lam r x y hden hlam) =
      alternantCode F r x y := by
  rw [alternantCode_def, alternantCode_def, grsCode_mobiusPair a b c d lam r x y hdet hden hlam]

end MobiusInvariance

/-! ### Concrete non-vacuity and Patterson witnesses over GF(8) -/

section GF8Witness

/-- Over `GF(8) = GaloisField 2 3`, `z^2 + z + 1` has no roots. -/
theorem gf8_goppaPoly_ne_zero (a : GaloisField 2 3) :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : (GaloisField 2 3)[X]).eval a ≠ 0 := by
  classical
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  intro ha
  have ha' : a ^ 2 + a + 1 = 0 := by simpa using ha
  by_cases ha0 : a = 0
  · subst ha0
    simp at ha'
  · have h2 : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero (GaloisField 2 3) 2
    have h11 : (1 : GaloisField 2 3) + 1 = 0 := by
      calc (1 : GaloisField 2 3) + 1 = (2 : GaloisField 2 3) := one_add_one_eq_two
        _ = 0 := h2
    have ha2 : a ^ 2 = a + 1 := by
      calc a ^ 2 = a ^ 2 + (a + 1) + (a + 1) := by
            have hdup : (a + 1) + (a + 1) = 0 := by
              calc (a + 1) + (a + 1) = (2 : GaloisField 2 3) * (a + 1) := by ring
                _ = 0 := by rw [h2, zero_mul]
            rw [add_assoc, hdup, add_zero]
        _ = (a ^ 2 + a + 1) + (a + 1) := by ring
        _ = a + 1 := by rw [ha', zero_add]
    have ha3 : a ^ 3 = 1 := by
      calc a ^ 3 = a * a ^ 2 := by ring
        _ = a * (a + 1) := by rw [ha2]
        _ = a ^ 2 + a := by ring
        _ = (a ^ 2 + a + 1) + 1 := by
            calc a ^ 2 + a = a ^ 2 + a + ((1 : GaloisField 2 3) + 1) := by rw [h11, add_zero]
              _ = (a ^ 2 + a + 1) + 1 := by ring
        _ = 1 := by rw [ha', zero_add]
    have hcard : Fintype.card (GaloisField 2 3) = 8 :=
      Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 3 (by norm_num))
    have ha7 : a ^ 7 = 1 := by
      simpa [hcard] using FiniteField.pow_card_sub_one_eq_one a ha0
    have ha1 : a = 1 := by
      calc a = a * (a ^ 3) ^ 2 := by rw [ha3]; ring
        _ = a ^ 7 := by ring
        _ = 1 := ha7
    subst ha1
    have h10 : (1 : GaloisField 2 3) = 0 := by
      calc (1 : GaloisField 2 3) = 1 ^ 2 + 1 + 1 := by
            calc (1 : GaloisField 2 3) = 1 + ((1 : GaloisField 2 3) + 1) := by rw [h11, add_zero]
              _ = 1 ^ 2 + 1 + 1 := by ring
        _ = 0 := ha'
    exact one_ne_zero h10

private theorem gf8_goppaPoly_squarefree :
    Squarefree (Polynomial.X ^ 2 + Polynomial.X + 1 : (GaloisField 2 3)[X]) := by
  have h2 : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero (GaloisField 2 3) 2
  have hderiv : (Polynomial.X ^ 2 + Polynomial.X + 1 : (GaloisField 2 3)[X]).derivative = 1 := by
    rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_one, add_zero]
    simp [h2]
  have hsep : Polynomial.Separable
      (Polynomial.X ^ 2 + Polynomial.X + 1 : (GaloisField 2 3)[X]) := by
    rw [Polynomial.Separable, hderiv]
    exact isCoprime_one_right
  exact hsep.squarefree

/-- Concrete `[8, 2]_2` binary Goppa code dimension witness over `GF(8) = GaloisField 2 3`
with full support `x = id` and square-free degree-`2` Goppa polynomial `Γ(z) = z^2 + z + 1`. -/
theorem finrank_binaryGoppa_gf8_witness :
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    Module.finrank (ZMod 2)
      (goppaCode (ZMod 2) (id : GaloisField 2 3 → GaloisField 2 3)
        (Polynomial.X ^ 2 + Polynomial.X + 1) gf8_goppaPoly_ne_zero) = 2 := by
  classical
  let E := GaloisField 2 3
  let _ : Fintype E := Fintype.ofFinite E
  let Γ : E[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  let C := goppaCode (ZMod 2) (id : E → E) Γ gf8_goppaPoly_ne_zero
  have hcardE : Fintype.card E = 8 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 3 (by norm_num))
  have hm : Module.finrank (ZMod 2) E = 3 :=
    GaloisField.finrank 2 (by norm_num)
  have hdual_add := Submodule.finrank_add_finrank_euclideanDual C
  have hfinE : Module.finrank (ZMod 2) (E → ZMod 2) = 8 := by
    rw [Module.finrank_fintype_fun_eq_card, hcardE]
  have hext_dim : Module.finrank E (LinearCode.extendScalars E C.euclideanDual) = 6 := by
    have hdegΓ : Γ.natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 + Polynomial.X : E[X]).natDegree = 2 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
      rw [show Γ = (Polynomial.X ^ 2 + Polynomial.X) + 1 from rfl,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · rw [h1]; simp
    have hdecomp : LinearCode.extendScalars E C.euclideanDual =
        ⨆ j : Fin (Module.finrank (ZMod 2) E),
          grsCode (fun a : E ↦ a ^ 2 ^ j.val)
            (fun a : E ↦ goppaUnit id Γ gf8_goppaPoly_ne_zero a ^ 2 ^ j.val) 2 := by
      dsimp only [C]
      rw [goppaCode_def, hdegΓ]
      simpa [ZMod.card] using extendScalars_euclideanDual_alternantCode_eq_iSup_grsCode
        (ZMod 2) 2 (id : E → E) (goppaUnit id Γ gf8_goppaPoly_ne_zero)
    have hle : Module.finrank E (LinearCode.extendScalars E C.euclideanDual) ≤ 6 := by
      rw [hdecomp]
      let gen : Fin (Module.finrank (ZMod 2) E) × Fin 2 → E → E := fun p a ↦
        (goppaUnit id Γ gf8_goppaPoly_ne_zero a : E) ^ 2 ^ p.1.val * (a ^ 2 ^ p.1.val) ^ p.2.val
      have hspan : (⨆ j : Fin (Module.finrank (ZMod 2) E),
          grsCode (fun a : E ↦ a ^ 2 ^ j.val)
            (fun a : E ↦ goppaUnit id Γ gf8_goppaPoly_ne_zero a ^ 2 ^ j.val) 2) ≤
          Submodule.span E (Set.range gen) := by
        refine iSup_le fun j w hw ↦ ?_
        obtain ⟨P, hP, hPw⟩ := mem_grsCode.1 hw
        rw [Polynomial.mem_degreeLT] at hP
        have hw_eq : w = ∑ k : Fin 2, P.coeff k.val • gen (j, k) := by
          ext a
          have hP_eval : P.eval (a ^ 2 ^ j.val) =
              ∑ k ∈ Finset.range 2, P.coeff k * (a ^ 2 ^ j.val) ^ k := by
            by_cases hP0 : P = 0
            · subst hP0; simp
            · exact Polynomial.eval_eq_sum_range'
                ((Polynomial.natDegree_lt_iff_degree_lt hP0).2 hP) _
          rw [← hPw a, hP_eval, Finset.sum_range_succ, Finset.sum_range_one]
          simp [gen]
          ring
        rw [hw_eq]
        exact Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, k), rfl⟩)
      have hcard_gen : Fintype.card (Fin (Module.finrank (ZMod 2) E) × Fin 2) = 6 := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hm]
      have hspan_le_card : Module.finrank E (Submodule.span E (Set.range gen)) ≤
          Fintype.card (Fin (Module.finrank (ZMod 2) E) × Fin 2) := by
        calc Module.finrank E (Submodule.span E (Set.range gen))
            ≤ (Set.range gen).toFinset.card := finrank_span_le_card _
          _ ≤ (Finset.image gen Finset.univ).card := by
              refine Finset.card_le_card fun x hx ↦ ?_
              rcases Set.mem_toFinset.1 hx with ⟨p, rfl⟩
              exact Finset.mem_image_of_mem gen (Finset.mem_univ p)
          _ ≤ Finset.univ.card := Finset.card_image_le
          _ = Fintype.card (Fin (Module.finrank (ZMod 2) E) × Fin 2) := rfl
      exact (Submodule.finrank_mono hspan).trans (hspan_le_card.trans hcard_gen.le)
    have hge : 6 ≤ Module.finrank E (LinearCode.extendScalars E C.euclideanDual) := by
      let u4 : E → Eˣ := fun a ↦ Units.mk0 (Γ.eval a ^ 4) (pow_ne_zero 4 (gf8_goppaPoly_ne_zero a))
      let v : E → Eˣ := fun a ↦ (u4 a)⁻¹
      have hv_val : ∀ a : E, (v a : E) = (Γ.eval a ^ 4)⁻¹ := fun a ↦ rfl
      let ePoly : Fin 6 → E[X] := ![
        1,
        Polynomial.X ^ 2,
        Polynomial.X ^ 4,
        Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X,
        Polynomial.X ^ 6,
        Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X
      ]
      have heDeg : ∀ k : Fin 6, (ePoly k).natDegree = ![0, 2, 4, 5, 6, 7] k := by
        intro k
        fin_cases k
        · simp [ePoly]
        · simp [ePoly]
        · simp [ePoly]
        · change (Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X : E[X]).natDegree = 5
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt,
            Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · exact Polynomial.natDegree_X_pow 5
          · simp
          · have hd : (Polynomial.X ^ 5 + Polynomial.X ^ 3 : E[X]).natDegree = 5 := by
              rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
            rw [hd]; simp
        · simp [ePoly]
        · change (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 4 +
              Polynomial.X ^ 2 + Polynomial.X : E[X]).natDegree = 7
          have h1 : (Polynomial.X ^ 7 + Polynomial.X ^ 6 : E[X]).natDegree = 7 := by
            rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt] <;> simp
          have h2 :
              (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 4 : E[X]).natDegree = 7 := by
            rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, h1]
            rw [h1]; simp
          have h3 : (Polynomial.X ^ 7 + Polynomial.X ^ 6 + Polynomial.X ^ 4 + Polynomial.X ^ 2 :
              E[X]).natDegree = 7 := by
            rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, h2]
            rw [h2]; simp
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, h3]
          rw [h3]; simp
      have heLT : ∀ k : Fin 6, ePoly k ∈ Polynomial.degreeLT E 8 := by
        intro k
        rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        have hlt : (ePoly k).natDegree < m := by
          have hk8 : ![0, 2, 4, 5, 6, 7] k < 8 := by fin_cases k <;> decide
          have hkdeg : (ePoly k).natDegree < 8 := (heDeg k).symm ▸ hk8
          omega
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      have hliPoly :
          LinearIndependent E (fun k : Fin 6 ↦ (⟨ePoly k, heLT k⟩ : Polynomial.degreeLT E 8)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        by_contra hne
        push Not at hne
        let s : Finset (Fin 6) := Finset.univ.filter fun k ↦ c k ≠ 0
        have hs : s.Nonempty := by
          obtain ⟨k, hk⟩ := hne
          exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
        obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image s (fun k ↦ (ePoly k).natDegree) hs
        have hc₀ : c k₀ ≠ 0 := (Finset.mem_filter.1 hk₀).2
        let d := (ePoly k₀).natDegree
        have hcoeff0 : (∑ k : Fin 6, c k • ePoly k).coeff d = 0 := by
          have h0 : (∑ k : Fin 6, c k • (⟨ePoly k, heLT k⟩ : Polynomial.degreeLT E 8)).val = 0 :=
            congrArg Subtype.val hc
          simpa using congrArg (fun p : E[X] ↦ p.coeff d) h0
        change (Polynomial.lcoeff E d) (∑ k : Fin 6, c k • ePoly k) = 0 at hcoeff0
        rw [map_sum] at hcoeff0
        simp only [map_smul, Polynomial.lcoeff_apply, smul_eq_mul] at hcoeff0
        rw [Finset.sum_eq_single k₀] at hcoeff0
        · rw [mul_eq_zero] at hcoeff0
          have hlead0 : (ePoly k₀).coeff d = 0 := hcoeff0.resolve_left hc₀
          have hne0 : ePoly k₀ ≠ 0 := by
            intro hzero
            have hd0 : d = 0 := by simp [d, hzero]
            have hk0_eq : k₀ = 0 := by
              have hdeg_val := (heDeg k₀).symm.trans hd0
              fin_cases k₀ <;> simp_all
            subst hk0_eq
            simp [ePoly] at hzero
          exact (Polynomial.leadingCoeff_ne_zero.2 hne0) hlead0
        · intro k _ hkk₀
          by_cases hck : c k = 0
          · simp [hck]
          · have hks : k ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ k, hck⟩
            have hle_d : (ePoly k).natDegree ≤ d := hmax k hks
            have hlt_d : (ePoly k).natDegree < d := by
              have hne_deg : (ePoly k).natDegree ≠ d := by
                have hk_deg := heDeg k
                have hk0_deg := heDeg k₀
                change (ePoly k).natDegree ≠ (ePoly k₀).natDegree
                rw [hk_deg, hk0_deg]
                revert hkk₀
                fin_cases k <;> fin_cases k₀ <;> decide
              omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt_d]
        · intro hk₀'
          exact absurd (Finset.mem_univ k₀) hk₀'
      have hliWords : LinearIndependent E (fun k : Fin 6 ↦
          grsEvalLinearMap (id : E → E) v 8 ⟨ePoly k, heLT k⟩) :=
        hliPoly.map' (grsEvalLinearMap (id : E → E) v 8)
          (LinearMap.ker_eq_bot.2
            (injective_grsEvalLinearMap Function.injective_id v (by simp [hcardE])))
      have hmemExt : ∀ k : Fin 6,
          grsEvalLinearMap (id : E → E) v 8 ⟨ePoly k, heLT k⟩ ∈
            LinearCode.extendScalars E C.euclideanDual := by
        rw [hdecomp]
        have hmem_grs : ∀ (j : Fin 3) (Q : E[X]), Q ∈ Polynomial.degreeLT E 2 →
            (fun a : E ↦ (goppaUnit id Γ gf8_goppaPoly_ne_zero a : E) ^ 2 ^ j.val *
              Q.eval (a ^ 2 ^ j.val)) ∈
            ⨆ i : Fin 3,
              grsCode (fun a : E ↦ a ^ 2 ^ i.val)
                (fun a : E ↦ goppaUnit id Γ gf8_goppaPoly_ne_zero a ^ 2 ^ i.val) 2 := by
          intro j Q hQ
          exact le_iSup (fun i : Fin 3 ↦
            grsCode (fun a : E ↦ a ^ 2 ^ i.val)
              (fun a : E ↦ goppaUnit id Γ gf8_goppaPoly_ne_zero a ^ 2 ^ i.val) 2) j
            (mem_grsCode.2 ⟨Q, hQ, fun _ ↦ rfl⟩)
        have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
        have hadd_self : ∀ z : E, z + z = 0 := fun z ↦ by
          calc z + z = (2 : E) * z := by ring
            _ = 0 := by rw [h2, zero_mul]
        let target := ⨆ i : Fin 3,
          grsCode (fun a : E ↦ a ^ 2 ^ i.val)
            (fun a : E ↦ goppaUnit id Γ gf8_goppaPoly_ne_zero a ^ 2 ^ i.val) 2
        have hw0 : (fun a : E ↦ (v a : E) * 1) ∈ target := by
          simpa [target, hv_val, Γ] using hmem_grs ⟨2, by decide⟩ 1
            (Polynomial.mem_degreeLT.2 (by simp))
        have hw1 : (fun a : E ↦ (v a : E) * a ^ 4) ∈ target := by
          simpa [target, hv_val, Γ] using hmem_grs ⟨2, by decide⟩ Polynomial.X
            (Polynomial.mem_degreeLT.2 (by simp))
        have hw2 : (fun a : E ↦ (v a : E) * (a ^ 4 + a ^ 2 + 1)) ∈ target := by
          have heq : (fun a : E ↦ (v a : E) * (a ^ 4 + a ^ 2 + 1)) =
              fun a : E ↦ (goppaUnit id Γ gf8_goppaPoly_ne_zero a : E) ^ 2 ^ 1 *
                (1 : E[X]).eval (a ^ 2 ^ 1) := by
            ext a
            have ha0 : a ^ 2 + a + 1 ≠ 0 := by simpa [Γ] using gf8_goppaPoly_ne_zero a
            have hpoly : (a ^ 2 + a + 1) ^ 2 = a ^ 4 + a ^ 2 + 1 := by
              calc (a ^ 2 + a + 1) ^ 2
                  = (a ^ 4 + a ^ 2 + 1) + ((a ^ 3 + a ^ 2 + a) + (a ^ 3 + a ^ 2 + a)) := by ring
                _ = a ^ 4 + a ^ 2 + 1 := by rw [hadd_self, add_zero]
            simp only [hv_val, coe_goppaUnit, Polynomial.eval_one, mul_one, pow_one, Γ,
              Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, id_eq]
            rw [← hpoly, ← inv_pow]
            calc ((a ^ 2 + a + 1)⁻¹) ^ 4 * (a ^ 2 + a + 1) ^ 2
                = ((a ^ 2 + a + 1)⁻¹) ^ 2 *
                    (((a ^ 2 + a + 1)⁻¹ * (a ^ 2 + a + 1)) ^ 2) := by ring
              _ = ((a ^ 2 + a + 1)⁻¹) ^ 2 := by rw [inv_mul_cancel₀ ha0, one_pow, mul_one]
          rw [heq]
          exact hmem_grs ⟨1, by decide⟩ 1 (Polynomial.mem_degreeLT.2 (by simp))
        have hw3 : (fun a : E ↦ (v a : E) * (a ^ 6 + a ^ 4 + a ^ 2)) ∈ target := by
          have heq : (fun a : E ↦ (v a : E) * (a ^ 6 + a ^ 4 + a ^ 2)) =
              fun a : E ↦ (goppaUnit id Γ gf8_goppaPoly_ne_zero a : E) ^ 2 ^ 1 *
                Polynomial.X.eval (a ^ 2 ^ 1) := by
            ext a
            have ha0 : a ^ 2 + a + 1 ≠ 0 := by simpa [Γ] using gf8_goppaPoly_ne_zero a
            have hpoly : a ^ 2 * (a ^ 2 + a + 1) ^ 2 = a ^ 6 + a ^ 4 + a ^ 2 := by
              calc a ^ 2 * (a ^ 2 + a + 1) ^ 2
                  = (a ^ 6 + a ^ 4 + a ^ 2) +
                      ((a ^ 5 + a ^ 4 + a ^ 3) + (a ^ 5 + a ^ 4 + a ^ 3)) := by ring
                _ = a ^ 6 + a ^ 4 + a ^ 2 := by rw [hadd_self, add_zero]
            simp only [hv_val, coe_goppaUnit, Polynomial.eval_X, pow_one, Γ, Polynomial.eval_add,
              Polynomial.eval_pow, Polynomial.eval_one, id_eq]
            rw [← hpoly, ← inv_pow]
            calc ((a ^ 2 + a + 1)⁻¹) ^ 4 * (a ^ 2 * (a ^ 2 + a + 1) ^ 2)
                = ((a ^ 2 + a + 1)⁻¹) ^ 2 * a ^ 2 *
                    (((a ^ 2 + a + 1)⁻¹ * (a ^ 2 + a + 1)) ^ 2) := by ring
              _ = ((a ^ 2 + a + 1)⁻¹) ^ 2 * a ^ 2 := by rw [inv_mul_cancel₀ ha0, one_pow, mul_one]
          rw [heq]
          exact hmem_grs ⟨1, by decide⟩ Polynomial.X (Polynomial.mem_degreeLT.2 (by simp))
        have hw4 : (fun a : E ↦ (v a : E) * (a ^ 6 + a ^ 5 + a ^ 3 + a + 1)) ∈ target := by
          have heq : (fun a : E ↦ (v a : E) * (a ^ 6 + a ^ 5 + a ^ 3 + a + 1)) =
              fun a : E ↦ (goppaUnit id Γ gf8_goppaPoly_ne_zero a : E) ^ 2 ^ 0 *
                (1 : E[X]).eval (a ^ 2 ^ 0) := by
            ext a
            have ha0 : a ^ 2 + a + 1 ≠ 0 := by simpa [Γ] using gf8_goppaPoly_ne_zero a
            have hpoly : (a ^ 2 + a + 1) ^ 3 = a ^ 6 + a ^ 5 + a ^ 3 + a + 1 := by
              have hsq : (a ^ 2 + a + 1) ^ 2 = a ^ 4 + a ^ 2 + 1 := by
                calc (a ^ 2 + a + 1) ^ 2
                    = (a ^ 4 + a ^ 2 + 1) + ((a ^ 3 + a ^ 2 + a) + (a ^ 3 + a ^ 2 + a)) := by ring
                  _ = a ^ 4 + a ^ 2 + 1 := by rw [hadd_self, add_zero]
              calc (a ^ 2 + a + 1) ^ 3 = (a ^ 2 + a + 1) * (a ^ 2 + a + 1) ^ 2 := by ring
                _ = (a ^ 2 + a + 1) * (a ^ 4 + a ^ 2 + 1) := by rw [hsq]
                _ = (a ^ 6 + a ^ 5 + a ^ 3 + a + 1) +
                      ((a ^ 4 + a ^ 2) + (a ^ 4 + a ^ 2)) := by ring
                _ = a ^ 6 + a ^ 5 + a ^ 3 + a + 1 := by rw [hadd_self, add_zero]
            simp only [hv_val, coe_goppaUnit, Polynomial.eval_one, mul_one, pow_zero, pow_one, Γ,
              Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, id_eq]
            rw [← hpoly, ← inv_pow]
            calc ((a ^ 2 + a + 1)⁻¹) ^ 4 * (a ^ 2 + a + 1) ^ 3
                = (a ^ 2 + a + 1)⁻¹ *
                    (((a ^ 2 + a + 1)⁻¹ * (a ^ 2 + a + 1)) ^ 3) := by ring
              _ = (a ^ 2 + a + 1)⁻¹ := by rw [inv_mul_cancel₀ ha0, one_pow, mul_one]
          rw [heq]
          exact hmem_grs ⟨0, by decide⟩ 1 (Polynomial.mem_degreeLT.2 (by simp))
        have hw5 : (fun a : E ↦ (v a : E) * (a ^ 7 + a ^ 6 + a ^ 4 + a ^ 2 + a)) ∈ target := by
          have heq : (fun a : E ↦ (v a : E) * (a ^ 7 + a ^ 6 + a ^ 4 + a ^ 2 + a)) =
              fun a : E ↦ (goppaUnit id Γ gf8_goppaPoly_ne_zero a : E) ^ 2 ^ 0 *
                Polynomial.X.eval (a ^ 2 ^ 0) := by
            ext a
            have ha0 : a ^ 2 + a + 1 ≠ 0 := by simpa [Γ] using gf8_goppaPoly_ne_zero a
            have hpoly : a * (a ^ 2 + a + 1) ^ 3 = a ^ 7 + a ^ 6 + a ^ 4 + a ^ 2 + a := by
              have hcube : (a ^ 2 + a + 1) ^ 3 = a ^ 6 + a ^ 5 + a ^ 3 + a + 1 := by
                have hsq : (a ^ 2 + a + 1) ^ 2 = a ^ 4 + a ^ 2 + 1 := by
                  calc (a ^ 2 + a + 1) ^ 2
                      = (a ^ 4 + a ^ 2 + 1) +
                          ((a ^ 3 + a ^ 2 + a) + (a ^ 3 + a ^ 2 + a)) := by ring
                    _ = a ^ 4 + a ^ 2 + 1 := by rw [hadd_self, add_zero]
                calc (a ^ 2 + a + 1) ^ 3 = (a ^ 2 + a + 1) * (a ^ 2 + a + 1) ^ 2 := by ring
                  _ = (a ^ 2 + a + 1) * (a ^ 4 + a ^ 2 + 1) := by rw [hsq]
                  _ = (a ^ 6 + a ^ 5 + a ^ 3 + a + 1) +
                        ((a ^ 4 + a ^ 2) + (a ^ 4 + a ^ 2)) := by ring
                  _ = a ^ 6 + a ^ 5 + a ^ 3 + a + 1 := by rw [hadd_self, add_zero]
              rw [hcube]; ring
            simp only [hv_val, coe_goppaUnit, Polynomial.eval_X, pow_zero, pow_one, Γ,
              Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one, id_eq]
            rw [← hpoly, ← inv_pow]
            calc ((a ^ 2 + a + 1)⁻¹) ^ 4 * (a * (a ^ 2 + a + 1) ^ 3)
                = (a ^ 2 + a + 1)⁻¹ * a *
                    (((a ^ 2 + a + 1)⁻¹ * (a ^ 2 + a + 1)) ^ 3) := by ring
              _ = (a ^ 2 + a + 1)⁻¹ * a := by rw [inv_mul_cancel₀ ha0, one_pow, mul_one]
          rw [heq]
          exact hmem_grs ⟨0, by decide⟩ Polynomial.X (Polynomial.mem_degreeLT.2 (by simp))
        have h2eq : (fun a : E ↦ (v a : E) * a ^ 2) =
            (fun a : E ↦ (v a : E) * (a ^ 4 + a ^ 2 + 1)) +
            (fun a : E ↦ (v a : E) * a ^ 4) +
            (fun a : E ↦ (v a : E) * 1) := by
          ext a
          simp only [Pi.add_apply]
          linear_combination -(hadd_self ((v a : E) * (a ^ 4 + 1)))
        have h5eq : (fun a : E ↦ (v a : E) * (a ^ 5 + a ^ 3 + a)) =
            (fun a : E ↦ (v a : E) * (a ^ 6 + a ^ 5 + a ^ 3 + a + 1)) +
            (fun a : E ↦ (v a : E) * (a ^ 6 + a ^ 4 + a ^ 2)) +
            (fun a : E ↦ (v a : E) * (a ^ 4 + a ^ 2 + 1)) := by
          ext a
          simp only [Pi.add_apply]
          linear_combination -(hadd_self ((v a : E) * (a ^ 6 + a ^ 4 + a ^ 2 + 1)))
        have h6eq : (fun a : E ↦ (v a : E) * a ^ 6) =
            (fun a : E ↦ (v a : E) * (a ^ 6 + a ^ 4 + a ^ 2)) +
            (fun a : E ↦ (v a : E) * (a ^ 4 + a ^ 2 + 1)) +
            (fun a : E ↦ (v a : E) * 1) := by
          ext a
          simp only [Pi.add_apply]
          linear_combination -(hadd_self ((v a : E) * (a ^ 4 + a ^ 2 + 1)))
        have hmem_target : ∀ k : Fin 6,
            (fun a : E ↦ (v a : E) * (ePoly k).eval a) ∈ target := by
          intro k
          fin_cases k
          · simpa [ePoly] using hw0
          · simpa [ePoly, h2eq] using
              Submodule.add_mem target (Submodule.add_mem target hw2 hw1) hw0
          · simpa [ePoly] using hw1
          · simpa [ePoly, h5eq] using
              Submodule.add_mem target (Submodule.add_mem target hw4 hw3) hw2
          · simpa [ePoly, h6eq] using
              Submodule.add_mem target (Submodule.add_mem target hw3 hw2) hw0
          · simpa [ePoly] using hw5
        intro k
        have h_eq : grsEvalLinearMap (id : E → E) v 8 ⟨ePoly k, heLT k⟩ =
            fun a : E ↦ (v a : E) * (ePoly k).eval a := by
          ext a
          simp [grsEvalLinearMap_apply]
        rw [h_eq]
        have htarget : target = ⨆ i : Fin (Module.finrank (ZMod 2) E),
            grsCode (fun a : E ↦ a ^ 2 ^ i.val)
              (fun a : E ↦ goppaUnit id Γ gf8_goppaPoly_ne_zero a ^ 2 ^ i.val) 2 := by
          refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun i ↦ ?_)
          · exact le_iSup (fun j : Fin (Module.finrank (ZMod 2) E) ↦
              grsCode (fun a : E ↦ a ^ 2 ^ j.val)
                (fun a : E ↦ goppaUnit id Γ gf8_goppaPoly_ne_zero a ^ 2 ^ j.val) 2)
              (Fin.cast hm.symm i)
          · exact le_iSup (fun j : Fin 3 ↦
              grsCode (fun a : E ↦ a ^ 2 ^ j.val)
                (fun a : E ↦ goppaUnit id Γ gf8_goppaPoly_ne_zero a ^ 2 ^ j.val) 2)
              (Fin.cast hm i)
        exact htarget ▸ hmem_target k
      have hspan_le : Submodule.span E
          (Set.range fun k : Fin 6 ↦ grsEvalLinearMap (id : E → E) v 8 ⟨ePoly k, heLT k⟩) ≤
          LinearCode.extendScalars E C.euclideanDual :=
        Submodule.span_le.2 (Set.range_subset_iff.2 hmemExt)
      calc 6 = Fintype.card (Fin 6) := (Fintype.card_fin 6).symm
        _ = Module.finrank E (Submodule.span E
              (Set.range fun k : Fin 6 ↦ grsEvalLinearMap (id : E → E) v 8 ⟨ePoly k, heLT k⟩)) :=
            (finrank_span_eq_card hliWords).symm
        _ ≤ Module.finrank E (LinearCode.extendScalars E C.euclideanDual) :=
            Submodule.finrank_mono hspan_le
    exact le_antisymm hle hge
  rw [LinearCode.finrank_extendScalars] at hext_dim
  have hdual_sum : Module.finrank (ZMod 2) C + Module.finrank (ZMod 2) C.euclideanDual = 8 := by
    simpa [hcardE] using hdual_add
  change Module.finrank (ZMod 2) C = 2
  omega

/-- Concrete Patterson squaring identity `G(x, Γ) = G(x, Γ^2)` on the `[8, 2]_2` binary Goppa
code over `GF(8) = GaloisField 2 3`. -/
theorem binaryGoppa_patterson_gf8_witness :
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    goppaCode (ZMod 2) (id : GaloisField 2 3 → GaloisField 2 3)
        (Polynomial.X ^ 2 + Polynomial.X + 1) gf8_goppaPoly_ne_zero =
      goppaCode (ZMod 2) (id : GaloisField 2 3 → GaloisField 2 3)
        ((Polynomial.X ^ 2 + Polynomial.X + 1) ^ 2)
        (fun i ↦ by simpa using pow_ne_zero 2 (gf8_goppaPoly_ne_zero i)) := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  exact goppaCode_sq_eq_self_of_binary_squarefree (ZMod 2) (ZMod.card 2)
    (id : GaloisField 2 3 → GaloisField 2 3) gf8_goppaPoly_squarefree gf8_goppaPoly_ne_zero

end GF8Witness

end InformationTheory
