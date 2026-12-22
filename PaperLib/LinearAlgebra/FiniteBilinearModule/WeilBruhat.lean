module

public import PaperLib.LinearAlgebra.FiniteBilinearModule.Adjoint
public import PaperLib.LinearAlgebra.FiniteBilinearModule.WeilRep
public import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.Basic

import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.Decomposition
import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.GaussSum

/-!
# Bruhat Operators for Odd Prime-Power Weil Representations

For a nondegenerate finite quadratic module `A` of odd order annihilated by an odd prime power
`p ^ k`, this module develops the finite Bruhat generators on `A → ℂ`:
the quadratic phase operator `weilCongruenceU`, the quadratic Gauss-sum twist ratio
`weilTwistRatio`, the scaling-multiplier operator `weilCongruenceD`, and the Fourier reflection
`weilCongruenceW`, together with their multiplicative laws and the Bruhat Weyl relation
`w * u(x) * w = u(-x⁻¹) * d(x) * w * u(-x⁻¹)` for `x : (ZMod (p ^ k))ˣ`.

## Main declarations

* `TauCeti.FiniteQuadraticModule.odd_of_pow_kill`: any module annihilated by a power of an odd
  number has odd cardinality.
* `TauCeti.FiniteQuadraticModule.weilCongruenceU`: unipotent upper-triangular action
  `weilCongruenceU A x f γ = expCircle (x.val • A.quadratic γ) * f γ`, with `weilCongruenceU_def`,
  `weilCongruenceU_apply`, `weilCongruenceU_add`, `weilCongruenceU_zero`, `weilCongruenceU_one`.
* `TauCeti.FiniteQuadraticModule.weilTwistRatio`: Gauss-sum ratio
  `(A.twist a.val.val).gaussSum / A.gaussSum`, with `weilTwistRatio_mul`, `weilTwistRatio_sq`,
  `weilTwistRatio_ne_zero`, `weilTwistRatio_one`, `weilTwistRatio_neg_one`.
* `TauCeti.FiniteQuadraticModule.weilCongruenceD`: diagonal torus operator scaling by
  `weilTwistRatio A a` and permuting by `a⁻¹`, with
  `weilCongruenceD_apply`, `weilCongruenceD_mul`, `weilCongruenceD_one`,
  `weilCongruenceD_mul_weilCongruenceU`.
* `TauCeti.FiniteQuadraticModule.weilCongruenceW`: normalized `S`-reflection `weilRepEquiv hA mpS`,
  with `weilCongruenceW_def`, `weilCongruenceW_apply`, `weilCongruenceD_mul_weilCongruenceW`,
  `weilCongruenceW_sq_eq_weilCongruenceD_neg_one`,
  `weilCongruenceW_mul_weilCongruenceU_mul_weilCongruenceW`.

## References

* Shaul Zemel, *Integral Bases and Invariant Vectors for Weil Representations*, arXiv:2106.03247
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex ModularGroup
open scoped Real

namespace TauCeti.FiniteQuadraticModule

universe u

private lemma nsmul_eq_of_modEq {A : Type u} [AddCommGroup A] {m u v : ℕ}
    (hkill : ∀ x : A, m • x = 0) (h : u ≡ v [MOD m]) (x : A) :
    u • x = v • x := by
  rw [← Nat.div_add_mod u m, ← Nat.div_add_mod v m, add_nsmul, add_nsmul, mul_comm m, mul_nsmul,
    mul_nsmul, hkill, hkill]
  simp only [smul_zero, zero_add]
  exact congrArg (· • x) h

private lemma zsmul_eq_of_int_modEq {A : Type u} [AddCommGroup A] {m : ℕ} {x : A}
    (hkill : m • x = 0) {u v : ℤ} (h : (u : ZMod m) = (v : ZMod m)) :
    u • x = v • x := by
  have hdvd : (m : ℤ) ∣ u - v := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hsub : (u - v) • x = 0 := by
    rw [hk, mul_comm (m : ℤ) k, mul_zsmul, natCast_zsmul, hkill, zsmul_zero]
  rw [sub_zsmul] at hsub
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hsub)

/-- Any finite additive group annihilated by a power `p ^ k` of an odd integer `p` has odd
cardinality. -/
lemma odd_of_pow_kill {A : FiniteQuadraticModule.{u}} {p k : ℕ} (hp_odd : Odd p)
    (hkill : ∀ x : A, (p ^ k) • x = 0) : Odd (Nat.card A) := by
  rw [← Nat.not_even_iff_odd]
  intro hev
  have h2 : 2 ∣ Nat.card A := even_iff_two_dvd.mp hev
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  cases nonempty_fintype A
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2
    (by simpa [Nat.card_eq_fintype_card] using h2)
  have h2k : 2 ∣ p ^ k := by rw [← hx]; exact addOrderOf_dvd_of_nsmul_eq_zero (hkill x)
  exact hp_odd.not_two_dvd_nat (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2k)

private lemma isCoprime_zmod_val_of_isUnit {m : ℕ} (hm : 0 < m) (a : (ZMod m)ˣ) :
    IsCoprime (m : ℤ) ((a : ZMod m).val : ℤ) := by
  have : NeZero m := ⟨hm.ne'⟩
  exact (ZMod.isUnit_intCast_iff_isCoprime ((a : ZMod m).val : ℤ) m).mp (by simp)

private lemma isCoprime_p_of_zmod_pow_unit {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (a : (ZMod (p ^ k))ˣ) : IsCoprime (p : ℤ) (a.val.val : ℤ) := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  exact IsCoprime.of_isCoprime_of_dvd_left (isCoprime_zmod_val_of_isUnit (pow_pos hp.pos k) a)
    (by exact_mod_cast dvd_pow_self p hk.ne')

private noncomputable def scalePerm {A : FiniteQuadraticModule.{u}} {m : ℕ} [NeZero m]
    (hkill : ∀ x : A, m • x = 0) (a : (ZMod m)ˣ) : (A → ℂ) ≃ₗ[ℂ] (A → ℂ) where
  toFun f x := f ((a⁻¹ : (ZMod m)ˣ).val.val • x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f x := f (a.val.val • x)
  left_inv f := funext fun x ↦ by
    dsimp only
    rw [← mul_nsmul]
    congr 1
    refine (nsmul_eq_of_modEq hkill ?_ x).trans (one_nsmul x)
    rw [← ZMod.natCast_eq_natCast_iff]
    simp
  right_inv f := funext fun x ↦ by
    dsimp only
    rw [← mul_nsmul]
    congr 1
    refine (nsmul_eq_of_modEq hkill ?_ x).trans (one_nsmul x)
    rw [← ZMod.natCast_eq_natCast_iff]
    simp

private lemma scalePerm_apply {A : FiniteQuadraticModule.{u}} {m : ℕ} [NeZero m]
    (hkill : ∀ x : A, m • x = 0) (a : (ZMod m)ˣ) (f : A → ℂ) (x : A) :
    scalePerm hkill a f x = f ((a⁻¹ : (ZMod m)ˣ).val.val • x) := rfl

private lemma scalePerm_mul {A : FiniteQuadraticModule.{u}} {m : ℕ} [NeZero m]
    (hkill : ∀ x : A, m • x = 0) (a b : (ZMod m)ˣ) :
    scalePerm hkill (a * b) = scalePerm hkill a * scalePerm hkill b := by
  ext f x
  rw [mul_apply_eq_comp]
  simp only [scalePerm_apply, ← mul_nsmul]
  congr 1
  refine nsmul_eq_of_modEq hkill ?_ x
  rw [← ZMod.natCast_eq_natCast_iff]
  simp [mul_inv_rev, mul_comm]

private lemma scalePerm_one {A : FiniteQuadraticModule.{u}} {m : ℕ} [NeZero m] (hm : 1 < m)
    (hkill : ∀ x : A, m • x = 0) :
    scalePerm hkill (1 : (ZMod m)ˣ) = 1 := by
  have : Fact (1 < m) := ⟨hm⟩
  ext f x
  simp only [scalePerm_apply, FunLike.coe_one_eq_id, id_eq, inv_one, Units.val_one, ZMod.val_one,
    one_nsmul]

private lemma odd_prime_pow_twist_gaussSum_ratio {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hkill : ∀ x : A, (p ^ k) • x = 0) {a b : ℤ}
    (ha : IsCoprime (p : ℤ) a) (hb : IsCoprime (p : ℤ) b) :
    ((A.twist (a * b)).gaussSum / A.gaussSum =
      ((A.twist a).gaussSum / A.gaussSum) * ((A.twist b).gaussSum / A.gaussSum)) ∧
    (((A.twist a).gaussSum / A.gaussSum) ^ 2 = 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hoddA : Odd (Nat.card A) := odd_of_pow_kill hp_odd hkill
  obtain ⟨α, m, hm, θ, hmθ, ⟨eP⟩⟩ := exists_isometry_pi_oddCyclic A hA hoddA
  set P := pi fun i : Fin α ↦ oddCyclic (m i) (hm i) (θ i)
  have hm_pow : ∀ i, ∃ ei : ℕ, m i = p ^ ei := fun i ↦ by
    obtain ⟨q, ei, hq, _, hqi⟩ := (isPrimePow_nat_iff _).mp (hmθ i).1
    rcases eq_or_ne ei 0 with rfl | hei
    · exact ⟨0, by simp [← hqi]⟩
    · have hqdvd : q ∣ Nat.card A := by
        rw [← Nat.card_congr eP.toLinearEquiv.toEquiv, Nat.card_pi]
        rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]
        refine dvd_mul_of_dvd_left ?_ _
        rw [natCard_oddCyclic, ← hqi]; exact dvd_pow_self q hei
      have : Fact q.Prime := ⟨hq⟩
      cases nonempty_fintype A
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card q
        (by simpa [Nat.card_eq_fintype_card] using hqdvd)
      have hqk : q ∣ p ^ k := by rw [← hx]; exact addOrderOf_dvd_of_nsmul_eq_zero (hkill x)
      have hqp : q = p :=
        (hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hqk)).resolve_left hq.ne_one
      exact ⟨ei, by rw [← hqi, hqp]⟩
  choose ei hei using hm_pow
  have htwist_ratio (t : ℤ) (ht : IsCoprime (p : ℤ) t) :
      (A.twist t).gaussSum / A.gaussSum =
        ∏ i : Fin α, (legendreSym p t : ℂ) ^ (ei i) := by
    have ePt : Isometry (P.twist t) (A.twist t) :=
      { toLinearEquiv := eP.toLinearEquiv
        map_app' := fun x ↦ by
          let x' : P := x
          exact (twist_quadratic A t (eP x')).trans <| by
            rw [eP.map_app]; exact (twist_quadratic P t x').symm }
    rw [← ePt.gaussSum_eq, ← eP.gaussSum_eq]
    let Pt := pi fun i : Fin α ↦ oddCyclic (m i) (hm i) (t * θ i)
    have ePt2 : Isometry Pt (P.twist t) :=
      { toLinearEquiv := LinearEquiv.refl ℤ _
        map_app' := fun x ↦ by
          let x' : P := x
          refine (twist_quadratic P t x').trans ?_
          rw [pi_quadratic, Finset.smul_sum]
          refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (pi_quadratic _ x).symm
          obtain ⟨j, hj⟩ := ZMod.intCast_surjective (x' i)
          have hxi : x i = (j : ZMod (m i)) := hj.symm
          rw [← hj, hxi, oddCyclic_quadratic_intCast, oddCyclic_quadratic_intCast,
            ← AddCircle.coe_zsmul, zsmul_eq_mul]
          congr 1; push_cast; ring }
    rw [← ePt2.gaussSum_eq, gaussSum_pi, gaussSum_pi]
    have hfactor (i : Fin α) :
        (oddCyclic (m i) (hm i) (t * θ i)).gaussSum / (oddCyclic (m i) (hm i) (θ i)).gaussSum =
          (legendreSym p t : ℂ) ^ (ei i) := by
      have hcongr (m₁ m₂ : ℕ) (h : m₁ = m₂) (hm₁ : Odd m₁) (hm₂ : Odd m₂) (ϑ : ℤ) :
          (oddCyclic m₁ hm₁ ϑ).gaussSum = (oddCyclic m₂ hm₂ ϑ).gaussSum := by
        subst h; rfl
      rw [hcongr _ _ (hei i) (hm i) hp_odd.pow (t * θ i),
        hcongr _ _ (hei i) (hm i) hp_odd.pow (θ i)]
      rcases eq_or_ne (ei i) 0 with h0 | hne
      · have hcard0 : Nat.card (oddCyclic (p ^ ei i) hp_odd.pow (t * θ i)) = 1 := by
          rw [natCard_oddCyclic, h0, pow_zero]
        have hcard1 : Nat.card (oddCyclic (p ^ ei i) hp_odd.pow (θ i)) = 1 := by
          rw [natCard_oddCyclic, h0, pow_zero]
        have hsub0 : Subsingleton (oddCyclic (p ^ ei i) hp_odd.pow (t * θ i)) :=
          (Nat.card_eq_one_iff_unique.mp hcard0).1
        have hsub1 : Subsingleton (oddCyclic (p ^ ei i) hp_odd.pow (θ i)) :=
          (Nat.card_eq_one_iff_unique.mp hcard1).1
        cases nonempty_fintype (oddCyclic (p ^ ei i) hp_odd.pow (t * θ i))
        cases nonempty_fintype (oddCyclic (p ^ ei i) hp_odd.pow (θ i))
        have h1 : (oddCyclic (p ^ ei i) hp_odd.pow (t * θ i)).gaussSum = 1 := by
          rw [gaussSum_eq_sum, Fintype.sum_subsingleton _ 0]; simp
        have h2 : (oddCyclic (p ^ ei i) hp_odd.pow (θ i)).gaussSum = 1 := by
          rw [gaussSum_eq_sum, Fintype.sum_subsingleton _ 0]; simp
        rw [h1, h2, h0, div_one, pow_zero]
      · have hθi : IsCoprime (p : ℤ) (θ i) :=
          IsCoprime.of_isCoprime_of_dvd_left (hmθ i).2
            (by rw [hei i]; exact_mod_cast dvd_pow_self p hne)
        rw [gaussSum_oddCyclic_eq_legendreSym_pow_mul hp_odd (ei i) (ht.mul_right hθi),
          gaussSum_oddCyclic_eq_legendreSym_pow_mul hp_odd (ei i) hθi, legendreSym.mul,
          Int.cast_mul, mul_pow]
        have hG1 : (oddCyclic (p ^ ei i) hp_odd.pow 1).gaussSum ≠ 0 := by
          have hnd : (oddCyclic (p ^ ei i) hp_odd.pow 1).IsNondegenerate := by
            rw [isNondegenerate_oddCyclic_iff]; exact isCoprime_one_right
          have hn := hnd.norm_gaussSum
          intro hz; rw [hz, norm_zero] at hn
          exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne hn
        have hleg : (legendreSym p (θ i) : ℂ) ^ (ei i) ≠ 0 := by
          have hθ0 : (θ i : ZMod p) ≠ 0 :=
            ((ZMod.isUnit_intCast_iff_isCoprime (θ i) p).mpr hθi).ne_zero
          rcases legendreSym.eq_one_or_neg_one p hθ0 with h | h <;> rw [h] <;> simp
        field_simp
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ hfactor i
  rw [htwist_ratio (a * b) (ha.mul_right hb), htwist_ratio a ha, htwist_ratio b hb]
  refine ⟨?_, ?_⟩
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [legendreSym.mul, Int.cast_mul, mul_pow]
  · rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have ha0 : (a : ZMod p) ≠ 0 := ((ZMod.isUnit_intCast_iff_isCoprime a p).mpr ha).ne_zero
    rcases legendreSym.eq_one_or_neg_one p ha0 with h | h <;> rw [h]
    · simp
    · rw [Int.cast_neg, Int.cast_one, ← pow_mul, mul_comm (ei i) 2, pow_mul, neg_one_sq,
        one_pow]

private theorem eq_of_pairing_and_quadratic_eq_aux {C : Type u} [AddCommGroup C] [Finite C]
    {p₁ p₂ : C →+ CharacterModule C} {hc₁ : ∀ x y, p₁ x y = p₁ y x}
    {hc₂ : ∀ x y, p₂ x y = p₂ y x}
    {q₁ q₂ : QuadraticMap ℤ C (AddCircle (1 : ℚ))}
    {hp₁ : ∀ x y, QuadraticMap.polar q₁ x y = p₁ x y}
    {hp₂ : ∀ x y, QuadraticMap.polar q₂ x y = p₂ x y}
    (hp : p₁ = p₂) (hq : q₁ = q₂) :
    ({ toFiniteBilinearModule := { carrier := C, pairing := p₁, pairing_comm := hc₁ }
       quadratic := q₁
       polar_eq_pairing' := hp₁ } : FiniteQuadraticModule.{u}) =
      { toFiniteBilinearModule := { carrier := C, pairing := p₂, pairing_comm := hc₂ }
        quadratic := q₂
        polar_eq_pairing' := hp₂ } := by
  subst hp; subst hq; rfl

private lemma twist_eq_of_int_modEq {A : FiniteQuadraticModule.{u}} {m : ℕ} (hm_odd : Odd m)
    (hkill : ∀ x : A, m • x = 0) {u v : ℤ} (h : (u : ZMod m) = (v : ZMod m)) :
    A.twist u = A.twist v := by
  have hqkill : ∀ x : A, m • A.quadratic x = 0 :=
    fun x ↦ A.nsmul_quadratic_of_odd hm_odd x (hkill x)
  have hpkill : ∀ x y : A, m • A.toFiniteBilinearModule.pairing x y = 0 := fun x y ↦ by
    rw [← map_nsmul, hkill, map_zero]
  rcases A with ⟨⟨C, pair, hc⟩, q, hp_eq⟩
  exact eq_of_pairing_and_quadratic_eq_aux
    (by ext x y; exact zsmul_eq_of_int_modEq (hpkill x y) h)
    (by ext x; exact zsmul_eq_of_int_modEq (hqkill x) h)

/-! ## 1. Unipotent phase operator `weilCongruenceU` -/

/-- Unipotent congruence generator `u(x) = T_A^{x.val}` on `A → ℂ` for `x : ZMod m`. -/
noncomputable def weilCongruenceU (A : FiniteQuadraticModule.{u}) {m : ℕ} (x : ZMod m) :
    (A → ℂ) ≃ₗ[ℂ] (A → ℂ) :=
  A.weilTEquiv ^ x.val

/-- Definitional equation for `weilCongruenceU`. -/
theorem weilCongruenceU_def (A : FiniteQuadraticModule.{u}) {m : ℕ} (x : ZMod m) :
    A.weilCongruenceU x = A.weilTEquiv ^ x.val := by rfl

/-- Pointwise evaluation of `weilCongruenceU`. -/
@[simp]
theorem weilCongruenceU_apply (A : FiniteQuadraticModule.{u}) {m : ℕ} (x : ZMod m)
    (f : A → ℂ) (γ : A) :
    A.weilCongruenceU x f γ = expCircle ((x.val : ℤ) • A.quadratic γ) * f γ := by
  have hpow : ∀ n : ℕ, (A.weilTEquiv ^ n) f γ =
      expCircle ((n : ℤ) • A.quadratic γ) * f γ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, A.weilTEquiv_apply, ih, ← mul_assoc,
        ← AddChar.map_add_eq_mul, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul,
        add_comm (A.quadratic γ)]
  exact hpow x.val

/-- Additivity of `weilCongruenceU` when `m` is odd and annihilates `A`. -/
theorem weilCongruenceU_add {A : FiniteQuadraticModule.{u}} {m : ℕ}
    (hm_odd : Odd m) (hkill : ∀ x : A, m • x = 0) (x y : ZMod m) :
    A.weilCongruenceU (x + y) = A.weilCongruenceU x * A.weilCongruenceU y := by
  have : NeZero m := ⟨hm_odd.pos.ne'⟩
  ext f γ
  rw [mul_apply_eq_comp, weilCongruenceU_apply, weilCongruenceU_apply, weilCongruenceU_apply,
    ← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  have hqkill : m • A.quadratic γ = 0 := A.nsmul_quadratic_of_odd hm_odd γ (hkill γ)
  have hmod : (((x + y).val : ℤ) : ZMod m) = (((x.val + y.val : ℕ) : ℤ) : ZMod m) := by
    push_cast; simp
  rw [← add_zsmul]
  exact zsmul_eq_of_int_modEq hqkill hmod

/-- Identity evaluation `weilCongruenceU A 0 = 1`. -/
@[simp]
theorem weilCongruenceU_zero (A : FiniteQuadraticModule.{u}) (m : ℕ) :
    A.weilCongruenceU (0 : ZMod m) = 1 := by
  ext f γ; simp [weilCongruenceU_apply]

/-- Generator evaluation `weilCongruenceU A 1 = A.weilTEquiv` for `1 < m`. -/
@[simp]
theorem weilCongruenceU_one (A : FiniteQuadraticModule.{u}) {m : ℕ} (hm1 : 1 < m) :
    A.weilCongruenceU (1 : ZMod m) = A.weilTEquiv := by
  have : Fact (1 < m) := ⟨hm1⟩
  simp [weilCongruenceU, ZMod.val_one]

/-! ## 2. Quadratic Gauss-sum twist ratio `weilTwistRatio` -/

/-- The quadratic Gauss-sum twist ratio `G(A, a • q) / G(A, q)` for `a : (ZMod (p ^ k))ˣ`. -/
noncomputable def weilTwistRatio (A : FiniteQuadraticModule.{u}) {p k : ℕ}
    (a : (ZMod (p ^ k))ˣ) : ℂ :=
  (A.twist (a.val.val : ℤ)).gaussSum / A.gaussSum

/-- Definitional equation for `weilTwistRatio`. -/
theorem weilTwistRatio_def (A : FiniteQuadraticModule.{u}) {p k : ℕ} (a : (ZMod (p ^ k))ˣ) :
    A.weilTwistRatio a = (A.twist (a.val.val : ℤ)).gaussSum / A.gaussSum := by rfl

/-- Multiplicativity of `weilTwistRatio` on `(ZMod (p ^ k))ˣ`. -/
theorem weilTwistRatio_mul {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (a b : (ZMod (p ^ k))ˣ) :
    A.weilTwistRatio (a * b) = A.weilTwistRatio a * A.weilTwistRatio b := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have h1 := (odd_prime_pow_twist_gaussSum_ratio hA hp hp_odd hkill
    (isCoprime_p_of_zmod_pow_unit hp hk a) (isCoprime_p_of_zmod_pow_unit hp hk b)).1
  have hab : (((a * b : (ZMod (p ^ k))ˣ).val.val : ℤ) : ZMod (p ^ k)) =
      ((a.val.val * b.val.val : ℤ) : ZMod (p ^ k)) := by
    push_cast; simp
  change (A.twist ((a * b).val.val : ℤ)).gaussSum / A.gaussSum = _
  rw [twist_eq_of_int_modEq hp_odd.pow hkill hab]
  exact h1

/-- Quadratic character property `weilTwistRatio A a ^ 2 = 1`. -/
theorem weilTwistRatio_sq {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (a : (ZMod (p ^ k))ˣ) :
    A.weilTwistRatio a ^ 2 = 1 :=
  (odd_prime_pow_twist_gaussSum_ratio hA hp hp_odd hkill
    (isCoprime_p_of_zmod_pow_unit hp hk a) (isCoprime_p_of_zmod_pow_unit hp hk a)).2

/-- Non-vanishing of `weilTwistRatio A a`. -/
theorem weilTwistRatio_ne_zero {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (a : (ZMod (p ^ k))ˣ) : A.weilTwistRatio a ≠ 0 := by
  intro hz
  have h1 := weilTwistRatio_sq hA hp hp_odd hk hkill a
  rw [hz, zero_pow two_ne_zero] at h1
  exact zero_ne_one h1

/-- Value of `weilTwistRatio` at `1`. -/
@[simp]
theorem weilTwistRatio_one {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hk : 0 < k) :
    A.weilTwistRatio (1 : (ZMod (p ^ k))ˣ) = 1 := by
  have : Fact (1 < p ^ k) := ⟨one_lt_pow₀ hp.one_lt hk.ne'⟩
  have h1 : ((1 : (ZMod (p ^ k))ˣ).val.val : ℤ) = 1 := by simp [ZMod.val_one]
  rw [weilTwistRatio, h1, twist_one]
  have hAne : A.gaussSum ≠ 0 := by
    have hn := hA.norm_gaussSum
    intro hz; rw [hz, norm_zero] at hn
    exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne hn
  exact div_self hAne

/-- Value of `weilTwistRatio` at `-1`. -/
theorem weilTwistRatio_neg_one {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hkill : ∀ x : A, (p ^ k) • x = 0) :
    A.weilTwistRatio (-1 : (ZMod (p ^ k))ˣ) =
      expCircle (-((2 : ℕ) • ZMod.toRatAddCircle 8 A.gaussSign)) := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  have hneg :
      (((-1 : (ZMod (p ^ k))ˣ).val.val : ℤ) : ZMod (p ^ k)) = ((-1 : ℤ) : ZMod (p ^ k)) := by
    simp
  have htw : A.twist ((-1 : (ZMod (p ^ k))ˣ).val.val : ℤ) = A.neg := by
    rw [twist_eq_of_int_modEq hp_odd.pow hkill hneg, A.twist_neg_one]
  have hsqrt : (√(Nat.card A) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 Nat.card_pos))
  rw [weilTwistRatio, htw, gaussSum_neg, hA.gaussSum_eq, map_mul, Complex.conj_ofReal,
    ← TauCeti.expCircle_neg, mul_div_mul_left _ _ hsqrt, div_eq_mul_inv,
    ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul, ← neg_add, ← two_nsmul]

/-! ## 3. Diagonal torus operator `weilCongruenceD` and reflection `weilCongruenceW` -/

/-- Diagonal congruence generator `d(a)` on `A → ℂ` scaling by `weilTwistRatio A a` and
permuting argument `x ↦ a⁻¹ • x`. -/
noncomputable def weilCongruenceD {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (a : (ZMod (p ^ k))ˣ) : (A → ℂ) ≃ₗ[ℂ] (A → ℂ) :=
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  let c := A.weilTwistRatio a
  have hc : c ≠ 0 := weilTwistRatio_ne_zero hA hp hp_odd hk hkill a
  let P := scalePerm hkill a
  LinearEquiv.ofLinearMap (c • P.toLinearMap) (c⁻¹ • P.symm.toLinearMap)
    (by
      rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, inv_mul_cancel₀ hc, one_smul,
        LinearEquiv.comp_symm])
    (by
      rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, mul_inv_cancel₀ hc, one_smul,
        LinearEquiv.symm_comp])

/-- Pointwise evaluation of `weilCongruenceD`. -/
@[simp]
theorem weilCongruenceD_apply {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (a : (ZMod (p ^ k))ˣ) (f : A → ℂ) (x : A) :
    weilCongruenceD hA hp hp_odd hk hkill a f x =
      A.weilTwistRatio a * f ((a⁻¹ : (ZMod (p ^ k))ˣ).val.val • x) := by
  rw [weilCongruenceD, ← LinearEquiv.coe_toLinearMap, LinearEquiv.toLinearMap_ofLinearMap]
  rfl

/-- Multiplicativity of `weilCongruenceD` on `(ZMod (p ^ k))ˣ`. -/
theorem weilCongruenceD_mul {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0)
    (a b : (ZMod (p ^ k))ˣ) :
    weilCongruenceD hA hp hp_odd hk hkill (a * b) =
      weilCongruenceD hA hp hp_odd hk hkill a * weilCongruenceD hA hp hp_odd hk hkill b := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  ext f x
  rw [mul_apply_eq_comp]
  simp only [weilCongruenceD_apply, weilTwistRatio_mul hA hp hp_odd hk hkill, mul_assoc]
  congr 2
  have h := congrArg (fun e : (A → ℂ) ≃ₗ[ℂ] (A → ℂ) ↦ e f x) (scalePerm_mul hkill a b)
  simpa [scalePerm_apply, mul_apply_eq_comp] using h

/-- Identity evaluation `weilCongruenceD ... 1 = 1`. -/
@[simp]
theorem weilCongruenceD_one {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) {p k : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k) (hkill : ∀ x : A, (p ^ k) • x = 0) :
    weilCongruenceD hA hp hp_odd hk hkill 1 = 1 := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  ext f x
  simp only [weilCongruenceD_apply, weilTwistRatio_one hA hp hk, one_mul, FunLike.coe_one_eq_id,
    id_eq]
  have h := congrArg (fun e : (A → ℂ) ≃ₗ[ℂ] (A → ℂ) ↦ e f x)
    (scalePerm_one (one_lt_pow₀ hp.one_lt hk.ne') hkill)
  simpa [scalePerm_apply] using h

/-- Torus-unipotent commutation relation `d(a) * u(x) = u(a⁻² x) * d(a)`. -/
theorem weilCongruenceD_mul_weilCongruenceU {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k)
    (hkill : ∀ x : A, (p ^ k) • x = 0) (a : (ZMod (p ^ k))ˣ) (x : ZMod (p ^ k)) :
    weilCongruenceD hA hp hp_odd hk hkill a * A.weilCongruenceU x =
      A.weilCongruenceU (((a⁻¹ : (ZMod (p ^ k))ˣ).val ^ 2) * x) *
        weilCongruenceD hA hp hp_odd hk hkill a := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  ext f γ
  simp only [mul_apply_eq_comp, weilCongruenceD_apply, weilCongruenceU_apply]
  have hq : (x.val : ℤ) • A.quadratic ((a⁻¹ : (ZMod (p ^ k))ˣ).val.val • γ) =
      ((((a⁻¹ : (ZMod (p ^ k))ˣ).val ^ 2 * x).val : ℤ)) • A.quadratic γ := by
    rw [← Nat.cast_smul_eq_nsmul ℤ ((a⁻¹ : (ZMod (p ^ k))ˣ).val.val),
      QuadraticMap.map_smul, smul_smul]
    have hqkill : (p ^ k) • A.quadratic γ = 0 := A.nsmul_quadratic_of_odd hp_odd.pow γ (hkill γ)
    refine zsmul_eq_of_int_modEq hqkill ?_
    push_cast
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, sq]
    ring
  rw [hq]
  ring

/-- Normalized `S`-reflection generator `w := weilRepEquiv hA mpS` for Bruhat decompositions. -/
noncomputable def weilCongruenceW {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) :
    (A → ℂ) ≃ₗ[ℂ] (A → ℂ) :=
  weilRepEquiv hA mpS

/-- Definitional equation for `weilCongruenceW`. -/
theorem weilCongruenceW_def {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) :
    weilCongruenceW hA = weilRepEquiv hA mpS := by rfl

/-- Evaluation of `weilCongruenceW hA` agrees with `weilRep hA mpS`. -/
theorem weilCongruenceW_apply {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    (f : A → ℂ) (γ : A) :
    weilCongruenceW hA f γ = weilRep hA mpS f γ := by
  rw [weilRep_apply_eq]; rfl

/-- Commutation relation `d(a) * w = w * d(a⁻¹)` between torus and Weyl reflection. -/
theorem weilCongruenceD_mul_weilCongruenceW {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k)
    (hkill : ∀ x : A, (p ^ k) • x = 0) (a : (ZMod (p ^ k))ˣ) :
    weilCongruenceD hA hp hp_odd hk hkill a * weilCongruenceW hA =
      weilCongruenceW hA * weilCongruenceD hA hp hp_odd hk hkill a⁻¹ := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  cases nonempty_fintype A
  ext f γ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, weilCongruenceD_apply]
  have hchi : A.weilTwistRatio a = A.weilTwistRatio a⁻¹ := by
    have h1 := weilTwistRatio_mul hA hp hp_odd hk hkill a a⁻¹
    rw [mul_inv_cancel, weilTwistRatio_one hA hp hk] at h1
    have hsq := weilTwistRatio_sq hA hp hp_odd hk hkill a
    calc A.weilTwistRatio a = A.weilTwistRatio a * (A.weilTwistRatio a * A.weilTwistRatio a⁻¹) := by
          rw [← h1, mul_one]
      _ = (A.weilTwistRatio a ^ 2) * A.weilTwistRatio a⁻¹ := by ring
      _ = A.weilTwistRatio a⁻¹ := by rw [hsq, one_mul]
  have hwL : weilCongruenceW hA f ((a⁻¹ : (ZMod (p ^ k))ˣ).val.val • γ) =
      weilRep hA mpS f ((a⁻¹ : (ZMod (p ^ k))ˣ).val.val • γ) := weilCongruenceW_apply hA f _
  have hwR : weilCongruenceW hA (weilCongruenceD hA hp hp_odd hk hkill a⁻¹ f) γ =
      weilRep hA mpS (weilCongruenceD hA hp hp_odd hk hkill a⁻¹ f) γ :=
    weilCongruenceW_apply hA _ γ
  rw [hwL, hwR, weilRep_mpS_eq_inv_gaussSum_smul_weilFourier hA, LinearMap.smul_apply,
    LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    weilFourier_apply_eq_sum, weilFourier_apply_eq_sum, hchi,
    mul_left_comm (A.weilTwistRatio a⁻¹)]
  congr 1
  have hsum : ∑ y : A, expCircle (-A.toFiniteBilinearModule.pairing γ y) *
      weilCongruenceD hA hp hp_odd hk hkill a⁻¹ f y =
      A.weilTwistRatio a⁻¹ * ∑ y : A, expCircle (-A.toFiniteBilinearModule.pairing γ y) *
        f (a.val.val • y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [weilCongruenceD_apply, inv_inv]
    ring
  rw [hsum]
  congr 1
  let e : A ≃ A :=
    { toFun := fun y ↦ a.val.val • y
      invFun := fun y ↦ (a⁻¹ : (ZMod (p ^ k))ˣ).val.val • y
      left_inv := fun y ↦ by
        dsimp only
        rw [← mul_nsmul]
        refine (nsmul_eq_of_modEq hkill ?_ y).trans (one_nsmul y)
        rw [← ZMod.natCast_eq_natCast_iff]; simp
      right_inv := fun y ↦ by
        dsimp only
        rw [← mul_nsmul]
        refine (nsmul_eq_of_modEq hkill ?_ y).trans (one_nsmul y)
        rw [← ZMod.natCast_eq_natCast_iff]; simp }
  refine (Fintype.sum_equiv e _ _ fun y ↦ ?_).symm
  change expCircle (-A.toFiniteBilinearModule.pairing γ y) * f (a.val.val • y) =
    expCircle (-A.toFiniteBilinearModule.pairing
      ((a⁻¹ : (ZMod (p ^ k))ˣ).val.val • γ) (a.val.val • y)) * f (a.val.val • y)
  congr 2
  have hp_eq : A.toFiniteBilinearModule.pairing ((a⁻¹ : (ZMod (p ^ k))ˣ).val.val • γ)
      (a.val.val • y) =
      ((a⁻¹ : (ZMod (p ^ k))ˣ).val.val * a.val.val) • A.toFiniteBilinearModule.pairing γ y := by
    rw [A.toFiniteBilinearModule.pairing_nsmul_left,
      A.toFiniteBilinearModule.pairing_comm γ (a.val.val • y),
      A.toFiniteBilinearModule.pairing_nsmul_left, A.toFiniteBilinearModule.pairing_comm y γ,
      ← mul_nsmul, mul_comm]
  rw [hp_eq, ← natCast_zsmul]
  have hpkill : (p ^ k) • A.toFiniteBilinearModule.pairing γ y = 0 := by
    rw [← map_nsmul, hkill, map_zero]
  congr 1
  refine ((zsmul_eq_of_int_modEq hpkill (v := (1 : ℤ)) ?_).trans (one_zsmul _)).symm
  push_cast; simp

/-- Reflection square relation `w ^ 2 = d(-1)`. -/
theorem weilCongruenceW_sq_eq_weilCongruenceD_neg_one {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k)
    (hkill : ∀ x : A, (p ^ k) • x = 0) :
    weilCongruenceW hA ^ 2 = weilCongruenceD hA hp hp_odd hk hkill (-1) := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  ext f γ
  have hw2 : (weilCongruenceW hA ^ 2) f γ =
      expCircle (-((2 : ℕ) • ZMod.toRatAddCircle 8 A.gaussSign)) * f (-γ) := by
    have h := DFunLike.congr_fun (weilRep_mpZ hA) f
    rw [mpZ_def, map_pow, weilRep_apply_eq] at h
    have h' := congrFun h γ
    change ((weilRepEquiv hA mpS ^ 2) f γ) = _ at h'
    simpa [weilCongruenceW, chargeConj_apply] using h'
  rw [hw2, weilCongruenceD_apply, weilTwistRatio_neg_one hA hp hp_odd hkill]
  congr 2
  have hneg :
      ((((-1 : (ZMod (p ^ k))ˣ)⁻¹).val.val : ℤ) : ZMod (p ^ k)) = ((-1 : ℤ) : ZMod (p ^ k)) := by
    simp
  have h := zsmul_eq_of_int_modEq (hkill γ) hneg
  rw [natCast_zsmul, neg_one_zsmul] at h
  exact h.symm

/-- Bruhat-Weyl conjugation identity `w * u(x) * w = u(-x⁻¹) * d(x) * w * u(-x⁻¹)` for
invertible `x : (ZMod (p ^ k))ˣ`. -/
theorem weilCongruenceW_mul_weilCongruenceU_mul_weilCongruenceW {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hk : 0 < k)
    (hkill : ∀ x : A, (p ^ k) • x = 0) (x : (ZMod (p ^ k))ˣ) :
    weilCongruenceW hA * A.weilCongruenceU x.val * weilCongruenceW hA =
      A.weilCongruenceU (-x⁻¹.val) * weilCongruenceD hA hp hp_odd hk hkill x *
        weilCongruenceW hA * A.weilCongruenceU (-x⁻¹.val) := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  cases nonempty_fintype A
  suffices h :
      A.weilCongruenceU x⁻¹.val * weilCongruenceW hA * A.weilCongruenceU x.val *
        weilCongruenceW hA * A.weilCongruenceU x⁻¹.val =
        weilCongruenceD hA hp hp_odd hk hkill x * weilCongruenceW hA by
    have hmul := congrArg
      (fun e ↦ A.weilCongruenceU (-x⁻¹.val) * e * A.weilCongruenceU (-x⁻¹.val)) h
    have hL :
        A.weilCongruenceU (-x⁻¹.val) * (A.weilCongruenceU x⁻¹.val * weilCongruenceW hA *
          A.weilCongruenceU x.val * weilCongruenceW hA * A.weilCongruenceU x⁻¹.val) *
          A.weilCongruenceU (-x⁻¹.val) =
          weilCongruenceW hA * A.weilCongruenceU x.val * weilCongruenceW hA := by
      calc A.weilCongruenceU (-x⁻¹.val) * (A.weilCongruenceU x⁻¹.val * weilCongruenceW hA *
            A.weilCongruenceU x.val * weilCongruenceW hA * A.weilCongruenceU x⁻¹.val) *
            A.weilCongruenceU (-x⁻¹.val)
          = (A.weilCongruenceU (-x⁻¹.val) * A.weilCongruenceU x⁻¹.val) * weilCongruenceW hA *
              A.weilCongruenceU x.val * weilCongruenceW hA *
              (A.weilCongruenceU x⁻¹.val * A.weilCongruenceU (-x⁻¹.val)) := by simp only [mul_assoc]
        _ = A.weilCongruenceU (-x⁻¹.val + x⁻¹.val) * weilCongruenceW hA * A.weilCongruenceU x.val *
              weilCongruenceW hA * A.weilCongruenceU (x⁻¹.val + -x⁻¹.val) := by
              rw [← weilCongruenceU_add hp_odd.pow hkill, ← weilCongruenceU_add hp_odd.pow hkill]
        _ = weilCongruenceW hA * A.weilCongruenceU x.val * weilCongruenceW hA := by
              rw [neg_add_cancel, add_neg_cancel, weilCongruenceU_zero, one_mul, mul_one]
    exact hL.symm.trans hmul
  ext f z
  simp only [mul_apply_eq_comp, weilCongruenceU_apply]
  have hwF : ∀ g : A → ℂ, ∀ u : A,
      weilCongruenceW hA g u = A.gaussSum⁻¹ * A.weilFourier g u := fun g u ↦ by
    rw [weilCongruenceW_apply, weilRep_mpS_eq_inv_gaussSum_smul_weilFourier hA,
      LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [hwF, weilFourier_apply_eq_sum]
  simp only [weilCongruenceU_apply, hwF, weilFourier_apply_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (w : A) :
      ∑ y : A, expCircle ((x⁻¹.val.val : ℤ) • A.quadratic z) * (A.gaussSum⁻¹ *
        (expCircle (-A.toFiniteBilinearModule.pairing z y) *
          (expCircle ((x.val.val : ℤ) • A.quadratic y) *
            (A.gaussSum⁻¹ * (expCircle (-A.toFiniteBilinearModule.pairing y w) *
              (expCircle ((x⁻¹.val.val : ℤ) • A.quadratic w) * f w)))))) =
      (A.gaussSum⁻¹ * A.gaussSum⁻¹ * (A.twist (x.val.val : ℤ)).gaussSum) *
        (expCircle (-A.toFiniteBilinearModule.pairing ((x⁻¹.val.val : ℤ) • z) w) * f w) := by
    let shift : A := (x⁻¹.val.val : ℤ) • (z + w)
    have hterm (y : A) :
        expCircle ((x⁻¹.val.val : ℤ) • A.quadratic z) * (A.gaussSum⁻¹ *
          (expCircle (-A.toFiniteBilinearModule.pairing z y) *
            (expCircle ((x.val.val : ℤ) • A.quadratic y) *
              (A.gaussSum⁻¹ * (expCircle (-A.toFiniteBilinearModule.pairing y w) *
                (expCircle ((x⁻¹.val.val : ℤ) • A.quadratic w) * f w)))))) =
        (A.gaussSum⁻¹ * A.gaussSum⁻¹ *
          (expCircle (-A.toFiniteBilinearModule.pairing ((x⁻¹.val.val : ℤ) • z) w) * f w)) *
          expCircle ((x.val.val : ℤ) • A.quadratic (y - shift)) := by
      have hqkill : ∀ u : A, (p ^ k) • A.quadratic u = 0 :=
        fun u ↦ A.nsmul_quadratic_of_odd hp_odd.pow u (hkill u)
      have hpkill : ∀ u v : A, (p ^ k) • A.toFiniteBilinearModule.pairing u v = 0 := fun u v ↦ by
        rw [← map_nsmul, hkill, map_zero]
      have hquad :
          (x.val.val : ℤ) • A.quadratic (y - shift) =
            (x.val.val : ℤ) • A.quadratic y - A.toFiniteBilinearModule.pairing z y -
              A.toFiniteBilinearModule.pairing y w + (x⁻¹.val.val : ℤ) • A.quadratic z +
              (x⁻¹.val.val : ℤ) • A.quadratic w +
              A.toFiniteBilinearModule.pairing ((x⁻¹.val.val : ℤ) • z) w := by
        rw [sub_eq_add_neg, QuadraticMap.map_add A.quadratic, A.quadratic.map_neg,
          A.polar_eq_pairing, A.toFiniteBilinearModule.pairing_neg_right, smul_add, smul_add,
          smul_neg]
        have hqshift :
            (x.val.val : ℤ) • A.quadratic shift = (x⁻¹.val.val : ℤ) • A.quadratic (z + w) := by
          dsimp [shift]
          rw [QuadraticMap.map_smul, smul_smul]
          refine zsmul_eq_of_int_modEq (hqkill (z + w)) ?_
          push_cast; simp
        have hpshift : (x.val.val : ℤ) • A.toFiniteBilinearModule.pairing y shift =
            A.toFiniteBilinearModule.pairing z y + A.toFiniteBilinearModule.pairing y w := by
          dsimp [shift]
          rw [map_zsmul (A.toFiniteBilinearModule.pairing y), ← mul_zsmul]
          have h1 : ((x.val.val * x⁻¹.val.val : ℤ) : ZMod (p ^ k)) = ((1 : ℤ) : ZMod (p ^ k)) := by
            push_cast; simp
          rw [zsmul_eq_of_int_modEq (hpkill y (z + w)) h1, one_zsmul,
            A.toFiniteBilinearModule.pairing_add_right, A.toFiniteBilinearModule.pairing_comm y z]
        have hpzw : (x⁻¹.val.val : ℤ) • A.toFiniteBilinearModule.pairing z w =
            A.toFiniteBilinearModule.pairing ((x⁻¹.val.val : ℤ) • z) w := by
          rw [A.toFiniteBilinearModule.pairing_comm ((x⁻¹.val.val : ℤ) • z) w,
            map_zsmul (A.toFiniteBilinearModule.pairing w),
            A.toFiniteBilinearModule.pairing_comm z w]
        rw [hqshift, hpshift, QuadraticMap.map_add A.quadratic, A.polar_eq_pairing, smul_add,
          smul_add, hpzw]
        abel
      calc expCircle ((x⁻¹.val.val : ℤ) • A.quadratic z) * (A.gaussSum⁻¹ *
            (expCircle (-A.toFiniteBilinearModule.pairing z y) *
              (expCircle ((x.val.val : ℤ) • A.quadratic y) *
                (A.gaussSum⁻¹ * (expCircle (-A.toFiniteBilinearModule.pairing y w) *
                  (expCircle ((x⁻¹.val.val : ℤ) • A.quadratic w) * f w))))))
          = (A.gaussSum⁻¹ * A.gaussSum⁻¹ * f w) *
              (expCircle ((x⁻¹.val.val : ℤ) • A.quadratic z) *
                expCircle (-A.toFiniteBilinearModule.pairing z y) *
                expCircle ((x.val.val : ℤ) • A.quadratic y) *
                expCircle (-A.toFiniteBilinearModule.pairing y w) *
                expCircle ((x⁻¹.val.val : ℤ) • A.quadratic w)) := by ring
        _ = (A.gaussSum⁻¹ * A.gaussSum⁻¹ * f w) *
              expCircle (-A.toFiniteBilinearModule.pairing ((x⁻¹.val.val : ℤ) • z) w +
                (x.val.val : ℤ) • A.quadratic (y - shift)) := by
            simp only [← AddChar.map_add_eq_mul]
            congr 2
            rw [hquad]
            abel
        _ = (A.gaussSum⁻¹ * A.gaussSum⁻¹ *
              (expCircle (-A.toFiniteBilinearModule.pairing ((x⁻¹.val.val : ℤ) • z) w) * f w)) *
              expCircle ((x.val.val : ℤ) • A.quadratic (y - shift)) := by
            rw [AddChar.map_add_eq_mul]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [mul_right_comm]
    congr 1
    congr 1
    have hgtw : (A.twist (x.val.val : ℤ)).gaussSum =
        ∑ y : A, expCircle ((x.val.val : ℤ) • A.quadratic y) := by
      rw [gaussSum_twist_natCast, scaledGaussSum_eq_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [natCast_zsmul]
    rw [hgtw]
    let e : A ≃ A := Equiv.subRight shift
    exact Fintype.sum_equiv e _ _ fun y ↦ rfl
  simp_rw [hinner, ← Finset.mul_sum]
  rw [weilCongruenceD_apply, hwF, weilFourier_apply_eq_sum]
  have hrat : A.gaussSum⁻¹ * A.gaussSum⁻¹ * (A.twist (x.val.val : ℤ)).gaussSum =
      A.weilTwistRatio x * A.gaussSum⁻¹ := by
    rw [weilTwistRatio]; field_simp
  rw [hrat, mul_assoc, natCast_zsmul]

end TauCeti.FiniteQuadraticModule
