module

public import PaperLib.AlgebraicGeometry.EllipticCurve.ConstantJ
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.Height.EllipticCurve
public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Basic
public import TauCeti.NumberTheory.Height.NumberField

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TorsionReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.NumberField.AdjoinPair

/-!
# Rational Torsion, Supersingular Reduction, and Absolute Canonical Height for $j = 0$ Curves

Arithmetic of Mordell elliptic curves $E_d : y^2 = x^3 + d$ ($j = 0$) over finite fields,
$\mathbb{Q}$, and algebraically closed fields of characteristic zero, plus the absolute
Néron--Tate canonical height and bounded-degree Northcott theorem over $\mathbb{Q}$.

## Main declarations

* Supersingular count & sextic scaling: `WeierstrassCurve.cube_bijective_zmod`,
  `WeierstrassCurve.shortCurve_zero_left_isElliptic`,
  `WeierstrassCurve.natCard_shortCurve_zero_left_zmod`,
  `WeierstrassCurve.shortCurveZeroLeftScaleEquiv`
* Rational torsion on $y^2 = x^3 + d$:
  `WeierstrassCurve.shortCurve_zero_left_rat_natCard_torsion_dvd_six`,
  `WeierstrassCurve.shortCurve_zero_left_rat_finite_torsion`,
  `WeierstrassCurve.shortCurve_zero_left_rat_exists_addOrderOf_eq_{two,three,six}_iff`,
  `WeierstrassCurve.shortCurve_zero_left_rat_natCard_torsion_eq_{six,three,two,one}_iff`,
  `WeierstrassCurve.shortCurve_zero_one_rat_torsion_mem_iff`
* Algebraically closed torsion: `WeierstrassCurve.exists_addOrderOf_eq_of_isSepClosed`,
  `WeierstrassCurve.exists_addOrderOf_eq_of_isAlgClosed_charZero`
* Absolute height & witnesses: `WeierstrassCurve.absNaiveHeight`,
  `WeierstrassCurve.absCanonicalHeight`,
  `WeierstrassCurve.abs_absCanonicalHeight_sub_absNaiveHeight_le`,
  `WeierstrassCurve.absCanonicalHeight_eq_zero_iff_isOfFinAddOrder`,
  `WeierstrassCurve.finite_setOf_absCanonicalHeight_le`,
  `WeierstrassCurve.jZero_rat_torsion_witnesses`,
  `WeierstrassCurve.jZero_supersingular_and_height_witnesses`

## References

* Jef Laga, Ari Shnidman, *Ceresa cycles of bielliptic Picard curves*, arXiv:2312.12965 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace WeierstrassCurve

/-! ### Supersingular point count for $y^2 = x^3 + d$ at $p \equiv 2 \pmod{3}$ -/

section SupersingularZMod

/-- If $p$ is a prime with $p \equiv 2 \pmod{3}$, then $x \mapsto x^3$ is bijective on
$\mathbb{Z}/p\mathbb{Z}$. -/
theorem cube_bijective_zmod {p : ℕ} [hp : Fact p.Prime] (hp3 : p % 3 = 2) :
    Function.Bijective (fun x : ZMod p ↦ x ^ 3) := by
  by_cases hp2 : p = 2
  · subst hp2; have h3 : ∀ x : ZMod 2, x ^ 3 = x := fun ⟨n, _⟩ ↦ by interval_cases n <;> rfl
    exact ⟨fun x y h ↦ by simpa [h3] using h, fun y ↦ ⟨y, h3 y⟩⟩
  have := hp.out.two_le; have : NeZero (p - 1) := ⟨by omega⟩; have : Fact (1 < p - 1) := ⟨by omega⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime 3 (p - 1)).mpr
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr fun h ↦ by omega)
  let k : ℕ := ((u⁻¹ : (ZMod (p - 1))ˣ) : ZMod (p - 1)).val + (p - 1)
  have hu1 : (3 * k) % (p - 1) = 1 := by
    have hv := congrArg ZMod.val (show ((3 : ℕ) : ZMod (p - 1)) *
      ((u⁻¹ : (ZMod (p - 1))ˣ) : ZMod (p - 1)) = 1 by rw [← hu, Units.mul_inv])
    rw [ZMod.val_mul, ZMod.val_natCast, ZMod.val_one, Nat.mod_mul_mod] at hv
    simpa [k, mul_add, Nat.add_mul_mod_self_left] using hv
  have hinv : ∀ x : ZMod p, (x ^ 3) ^ k = x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; rw [zero_pow (by decide), zero_pow (by omega)]
    · have hq := Nat.div_add_mod (3 * k) (p - 1)
      rw [← pow_mul, show 3 * k = (p - 1) * ((3 * k) / (p - 1)) + 1 by omega, pow_add, pow_mul,
        ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul, pow_one]
  exact ⟨fun x y h ↦ by dsimp only at h; rw [← hinv x, h, hinv y],
    fun y ↦ ⟨y ^ k, by dsimp only; rw [← pow_mul, mul_comm, pow_mul]; exact hinv y⟩⟩

/-- For any field $K$ of characteristic $\ne 2, 3$ and any $d \ne 0$, $y^2 = x^3 + d$
is elliptic. -/
theorem shortCurve_zero_left_isElliptic {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    {d : K} (hd : d ≠ 0) : (shortCurve 0 d).IsElliptic := by
  rw [isElliptic_iff, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆, zero_pow (by decide),
    mul_zero, zero_add, neg_mul, ← mul_assoc, show (16 : K) = 2 ^ 4 by norm_num,
    show (27 : K) = 3 ^ 3 by norm_num]
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (NeZero.ne 2))
    (pow_ne_zero 3 (NeZero.ne 3))) (pow_ne_zero 2 hd))).isUnit

/-- For a prime $p \equiv 2 \pmod{3}$ ($p \ne 2$) and $d \ne 0$ in $\mathbb{Z}/p\mathbb{Z}$,
$y^2 = x^3 + d$ has $p + 1$ points over $\mathbb{F}_p$. -/
theorem natCard_shortCurve_zero_left_zmod {p : ℕ} [hp : Fact p.Prime] (hp3 : p % 3 = 2)
    (hp2 : p ≠ 2) {d : ZMod p} (hd : d ≠ 0) : Nat.card (shortCurve 0 d).toAffine.Point = p + 1 := by
  have hp_gt : 3 < p := by have := hp.out.two_le; omega
  have hnz : ∀ n : ℕ, 0 < n → n ≤ 3 → NeZero (n : ZMod p) := fun n hn0 hn3 ↦ ⟨fun h ↦ by
    rw [ZMod.natCast_eq_zero_iff] at h; have := Nat.le_of_dvd hn0 h; omega⟩
  have := hnz 2 (by decide) (by decide); have := hnz 3 (by decide) (by decide)
  have hbij := cube_bijective_zmod hp3; let invCube := Function.surjInv hbij.2
  have hinvCube : ∀ z : ZMod p, (invCube z) ^ 3 = z := Function.surjInv_eq hbij.2
  let e : (shortCurve 0 d).toAffine.Point ≃ Option (ZMod p) :=
    { toFun := fun | .zero => none | .some _ y _ => some y
      invFun := fun
        | none => 0
        | some y => .some (invCube (y ^ 2 - d)) y (by
            rw [Affine.nonsingular_iff', shortCurve_equation_iff]
            refine ⟨by linear_combination -(hinvCube (y ^ 2 - d)), ?_⟩
            simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, mul_zero,
              zero_mul, zero_sub, add_zero, neg_ne_zero]
            by_cases hy : y = 0
            · refine Or.inl (mul_ne_zero (NeZero.ne 3) (pow_ne_zero 2 fun hx0 ↦ ?_))
              have h0 := hinvCube (y ^ 2 - d)
              rw [hx0, zero_pow (by decide), hy, zero_pow (by decide), zero_sub] at h0
              exact hd (neg_eq_zero.mp h0.symm)
            · exact Or.inr (mul_ne_zero (NeZero.ne 2) hy))
      left_inv := fun
        | .zero => rfl
        | .some x y h => by
          simp only [Affine.Point.some.injEq, and_true]; apply hbij.1
          rw [show (fun x : ZMod p ↦ x ^ 3) (invCube (y ^ 2 - d)) = y ^ 2 - d from hinvCube _]
          linear_combination (shortCurve_equation_iff 0 d x y).mp h.1
      right_inv := fun | none => rfl | some _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]

end SupersingularZMod

/-! ### Sextic-scaling isomorphism for $y^2 = x^3 + d$ -/

section SexticScale

variable {K : Type*} [Field K]

/-- Over a field $K$, $(x, y) \mapsto (u^2 x, u^3 y)$ maps nonsingular points of $y^2 = x^3 + d$
to nonsingular points of $y^2 = x^3 + u^6 d$. -/
theorem shortCurve_zero_left_nonsingular_scale (u : Kˣ) (d : K) {x y : K}
    (h : (shortCurve 0 d).toAffine.Nonsingular x y) :
    (shortCurve 0 ((u : K) ^ 6 * d)).toAffine.Nonsingular ((u : K) ^ 2 * x) ((u : K) ^ 3 * y) := by
  rw [Affine.nonsingular_iff', shortCurve_equation_iff] at h ⊢
  refine ⟨by linear_combination (u : K) ^ 6 * h.1, ?_⟩
  simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, mul_zero, zero_mul,
    zero_sub, add_zero, neg_ne_zero] at h ⊢
  exact h.2.elim
    (fun hx ↦ Or.inl (by convert mul_ne_zero (pow_ne_zero 4 u.ne_zero) hx using 1; ring))
    (fun hy ↦ Or.inr (by convert mul_ne_zero (pow_ne_zero 3 u.ne_zero) hy using 1; ring))

private lemma scaleHom_smul_shortCurve_zero_left (u : Kˣ) (d : K) :
    VariableChange.scaleHom u • shortCurve 0 ((u : K) ^ 6 * d) = shortCurve 0 d := by
  rw [VariableChange.scaleHom_smul_shortCurve, mul_zero, ← mul_assoc, ← mul_pow, Units.inv_mul,
    one_pow, one_mul]

variable [DecidableEq K]

/-- Explicit additive group isomorphism between the rational points of $y^2 = x^3 + d$ and
$y^2 = x^3 + u^6 d$ sending $(x, y) \mapsto (u^2 x, u^3 y)$. -/
noncomputable def shortCurveZeroLeftScaleEquiv (u : Kˣ) (d : K) :
    (shortCurve 0 d).toAffine.Point ≃+ (shortCurve 0 ((u : K) ^ 6 * d)).toAffine.Point :=
  (AddEquiv.cast (M := fun V : WeierstrassCurve K ↦ V.toAffine.Point)
      (scaleHom_smul_shortCurve_zero_left u d).symm).trans
    (Affine.Point.addEquivVariableChange (shortCurve 0 ((u : K) ^ 6 * d))
      (VariableChange.scaleHom u))

@[simp] theorem shortCurveZeroLeftScaleEquiv_zero (u : Kˣ) (d : K) :
    shortCurveZeroLeftScaleEquiv u d 0 = 0 := map_zero _

@[simp] theorem shortCurveZeroLeftScaleEquiv_some (u : Kˣ) (d : K) {x y : K}
    (h : (shortCurve 0 d).toAffine.Nonsingular x y) :
    shortCurveZeroLeftScaleEquiv u d (.some x y h) = .some ((u : K) ^ 2 * x) ((u : K) ^ 3 * y)
      (shortCurve_zero_left_nonsingular_scale u d h) := by
  rw [shortCurveZeroLeftScaleEquiv, AddEquiv.trans_apply, AddEquiv.cast_apply,
    Affine.Point.cast_some (scaleHom_smul_shortCurve_zero_left u d).symm,
    Affine.Point.coe_addEquivVariableChange, Affine.Point.equivVariableChange_some]
  simp [VariableChange.scaleHom_u, VariableChange.scaleHom_r, VariableChange.scaleHom_s,
    VariableChange.scaleHom_t]

@[simp] theorem shortCurveZeroLeftScaleEquiv_symm_some (u : Kˣ) (d : K) {x y : K}
    (h : (shortCurve 0 ((u : K) ^ 6 * d)).toAffine.Nonsingular x y) :
    (shortCurveZeroLeftScaleEquiv u d).symm (.some x y h) =
      .some ((↑u⁻¹ : K) ^ 2 * x) ((↑u⁻¹ : K) ^ 3 * y) (by
        have h' := shortCurve_zero_left_nonsingular_scale u⁻¹ ((u : K) ^ 6 * d) h
        rwa [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul] at h') := by
  apply (shortCurveZeroLeftScaleEquiv u d).injective
  rw [AddEquiv.apply_symm_apply, shortCurveZeroLeftScaleEquiv_some]
  simp only [Affine.Point.some.injEq]
  constructor <;> rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]

/-- The sextic-scaling isomorphism preserves additive order. -/
theorem addOrderOf_shortCurveZeroLeftScaleEquiv (u : Kˣ) (d : K)
    (P : (shortCurve 0 d).toAffine.Point) :
    addOrderOf (shortCurveZeroLeftScaleEquiv u d P) = addOrderOf P :=
  (shortCurveZeroLeftScaleEquiv u d).addOrderOf_eq P

/-- The sextic-scaling isomorphism preserves the cardinality of the torsion subgroup. -/
theorem natCard_torsion_shortCurve_zero_left_scale (u : Kˣ) (d : K) :
    Nat.card (AddCommGroup.torsion (shortCurve 0 ((u : K) ^ 6 * d)).toAffine.Point) =
      Nat.card (AddCommGroup.torsion (shortCurve 0 d).toAffine.Point) :=
  (Nat.card_congr ((shortCurveZeroLeftScaleEquiv u d).toEquiv.subtypeEquiv fun P ↦ by
    simp only [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, AddCommGroup.mem_torsion,
      ← addOrderOf_pos_iff, addOrderOf_shortCurveZeroLeftScaleEquiv])).symm

end SexticScale

/-! ### Full rational torsion classification for $y^2 = x^3 + d$ over $\mathbb{Q}$ -/

section RationalTorsion

open IsDedekindDomain IsLocalRing

/-- For $d' \in \mathbb{Z}$ and a prime $p > 3$ with $p \equiv 2 \pmod{3}$ and $p \nmid d'$,
the rational torsion order of $y^2 = x^3 + d'$ divides $p + 1$. -/
theorem shortCurve_zero_left_rat_natCard_torsion_dvd_of_prime {d' : ℤ}
    {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) (hp_gt : 3 < p) (hpd : ¬ (p : ℤ) ∣ d') :
    Nat.card (AddCommGroup.torsion ((shortCurve (0 : ℤ) d').baseChange ℚ).toAffine.Point) ∣
      p + 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let v := HeightOneSpectrum.ofPrime
    (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp hp))
  let E : WeierstrassCurve ℤ := shortCurve 0 d'
  have hΔv : E.Δ ∉ v.asIdeal := by
    rw [show v.asIdeal = Ideal.span {(p : ℤ)} from rfl, Ideal.mem_span_singleton,
      Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
    simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add, neg_mul, dvd_neg]
    intro hd
    rw [show (16 : ℤ) * (27 * d' ^ 2) = ((2 ^ 4 * 3 ^ 3 : ℕ) : ℤ) * d' ^ 2 by ring] at hd
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h1 | h2
    · rcases hp.dvd_mul.mp (by exact_mod_cast h1 : p ∣ 2 ^ 4 * 3 ^ 3) with h2 | h3 <;>
        [have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2);
         have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h3)] <;> omega
    · exact hpd ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h2)
  have : (integralModel (v.valuation ℚ).valuationSubring (E.baseChange ℚ)).IsElliptic :=
    E.isElliptic_integralModel_baseChange v hΔv
  have hram : ∀ q : ℕ, q.Prime → (q : ℤ) ∉ v.asIdeal ^ (q - 1) := fun q hq hm ↦ by
    have hq2 := hq.two_le; by_cases hqp : q = p
    · subst hqp; rw [show v.asIdeal = Ideal.span {(q : ℤ)} from rfl, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at hm
      have : q ^ (q - 1) ≤ q := by exact_mod_cast Int.le_of_dvd (by positivity) hm
      have := Nat.pow_lt_pow_right (by omega : 1 < q) (by omega : 1 < q - 1)
      rw [pow_one] at this; omega
    · have hm' := Ideal.pow_le_self (by omega) hm
      rw [show v.asIdeal = Ideal.span {(p : ℤ)} from rfl, Ideal.mem_span_singleton] at hm'
      exact hqp ((hq.dvd_iff_eq hp.ne_one).mp (by exact_mod_cast hm'))
  have hdvd := Affine.Point.card_torsion_dvd_card_reduction (W := (E.baseChange ℚ).toAffine) v hram
  rw [card_point_reduction_baseChange E v p rfl,
    show E.map (Int.castRingHom (ZMod p)) = shortCurve 0 (d' : ZMod p) by simp [E]] at hdvd
  rwa [natCard_shortCurve_zero_left_zmod hp3 (by omega)
    (fun h0 ↦ hpd ((ZMod.intCast_zmod_eq_zero_iff_dvd d' p).mp h0))] at hdvd

private lemma dvd_six_of_not_dvd {T : ℕ} (h4 : ¬ 4 ∣ T) (h9 : ¬ 9 ∣ T)
    (hge5 : ∀ l : ℕ, l.Prime → 5 ≤ l → ¬ l ∣ T) : T ∣ 6 := by
  let g := Nat.gcd T 6; have hgT : g ∣ T := Nat.gcd_dvd_left T 6
  have hm1 : T / g = 1 := by
    by_contra hne
    have hp := Nat.minFac_prime hne; have hpm := Nat.minFac_dvd (T / g)
    have hpT := hpm.trans (Nat.div_dvd_of_dvd hgT)
    have : (T / g).minFac < 5 := by by_contra hge; exact hge5 _ hp (by omega) hpT
    have hsq : ∀ d, (T / g).minFac = d → d ∣ 6 → d * d ∣ T := fun d hd hd6 ↦ by
      rw [← Nat.mul_div_cancel' hgT]; exact mul_dvd_mul (Nat.dvd_gcd (hd ▸ hpT) hd6) (hd ▸ hpm)
    have : (T / g).minFac ≠ 4 := fun h4' ↦ by rw [h4'] at hp; exact absurd hp (by decide)
    rcases show (T / g).minFac = 2 ∨ (T / g).minFac = 3 by have := hp.two_le; omega with h | h <;>
      [exact h4 (hsq 2 h (by decide)); exact h9 (hsq 3 h (by decide))]
  rw [← Nat.mul_div_cancel' hgT, hm1, mul_one]; exact Nat.gcd_dvd_right T 6

/-- For any nonzero $d \in \mathbb{Q}$, the rational torsion order of $y^2 = x^3 + d$
divides $6$. -/
theorem shortCurve_zero_left_rat_natCard_torsion_dvd_six {d : ℚ} (hd : d ≠ 0) :
    Nat.card (AddCommGroup.torsion (shortCurve 0 d).toAffine.Point) ∣ 6 := by
  let u : ℚˣ := Units.mk0 (d.den : ℚ) (Nat.cast_ne_zero.mpr d.den_nz)
  let d' : ℤ := d.num * (d.den : ℤ) ^ 5
  have hd' : d' ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hd) (pow_ne_zero 5 (by positivity))
  have hcurve : ((shortCurve (0 : ℤ) d').baseChange ℚ) = shortCurve 0 ((u : ℚ) ^ 6 * d) := by
    have h0 : (d.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.den_nz
    rw [show (u : ℚ) ^ 6 * d = (d' : ℚ) by
      simp only [u, Units.val_mk0, d']; push_cast; rw [← Rat.mul_den_eq_num]; field_simp [h0]]
    simp [baseChange_shortCurve]
  set T := Nat.card (AddCommGroup.torsion (shortCurve 0 d).toAffine.Point)
  have hT_dvd : ∀ {p : ℕ}, p.Prime → p % 3 = 2 → max 3 d'.natAbs < p → T ∣ p + 1 :=
    fun {p} hp hp3 hpB ↦ by
      rw [show T = _ from (natCard_torsion_shortCurve_zero_left_scale u d).symm, ← hcurve]
      refine shortCurve_zero_left_rat_natCard_torsion_dvd_of_prime hp hp3 (by omega) fun hdiv ↦ ?_
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hd') (Int.natCast_dvd.mp hdiv); omega
  refine dvd_six_of_not_dvd (fun h4T ↦ ?_) (fun h9T ↦ ?_) fun l hl hl5 hlT ↦ ?_
  · obtain ⟨p, hpB, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max 3 d'.natAbs)
      (q := 12) (a := 5) (by decide) (by decide)
    have : p % 12 = 5 := hm; have := h4T.trans (hT_dvd hp (by omega) hpB); omega
  · obtain ⟨p, hpB, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max 3 d'.natAbs)
      (q := 9) (a := 2) (by decide) (by decide)
    have : p % 9 = 2 := hm; have := h9T.trans (hT_dvd hp (by omega) hpB); omega
  · let a : ℕ := if l % 3 = 1 then l + 1 else 2 * l + 1
    have hl3 : ¬ 3 ∣ l := fun h ↦ by have := (hl.dvd_iff_eq (by decide)).mp h; omega
    have ha3 : a % 3 = 2 := by dsimp only [a]; split_ifs <;> omega
    have hal : a % l = 1 := by
      dsimp only [a]; split_ifs <;>
        simp [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt (by omega : 1 < l)]
    have hcop : a.Coprime (3 * l) := Nat.Coprime.mul_right
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)))
      (Nat.coprime_comm.mp (hl.coprime_iff_not_dvd.mpr (by omega)))
    obtain ⟨p, hpB, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (max 3 d'.natAbs)
      (q := 3 * l) (a := a) (by omega) hcop
    have hp3 : p % 3 = 2 := by
      rwa [← Nat.mod_mod_of_dvd p (dvd_mul_right 3 l), hm, Nat.mod_mod_of_dvd a (dvd_mul_right 3 l)]
    have hpl : p % l = 1 := by
      rwa [← Nat.mod_mod_of_dvd p (dvd_mul_left l 3), hm, Nat.mod_mod_of_dvd a (dvd_mul_left l 3)]
    have h0 : (p + 1) % l = 0 := Nat.dvd_iff_mod_eq_zero.mp (hlT.trans (hT_dvd hp hp3 hpB))
    have h2 : (p + 1) % l = 2 := by
      rw [Nat.add_mod, hpl, Nat.mod_eq_of_lt (by omega : 1 < l), Nat.mod_eq_of_lt (by omega)]
    omega

/-- For any nonzero $d \in \mathbb{Q}$, the rational torsion subgroup of $y^2 = x^3 + d$ is
finite. -/
theorem shortCurve_zero_left_rat_finite_torsion {d : ℚ} (hd : d ≠ 0) :
    Finite (AddCommGroup.torsion (shortCurve 0 d).toAffine.Point) :=
  Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero (by decide)
    (shortCurve_zero_left_rat_natCard_torsion_dvd_six hd))

/-- Over $\mathbb{Q}$, $y^2 = x^3 + d$ ($d \ne 0$) has a point of order $2$ iff $d = c^3$. -/
theorem shortCurve_zero_left_rat_exists_addOrderOf_eq_two_iff {d : ℚ} (hd : d ≠ 0) :
    (∃ P : (shortCurve 0 d).toAffine.Point, addOrderOf P = 2) ↔ ∃ c : ℚ, d = c ^ 3 := by
  rw [shortCurve_zero_left_exists_addOrderOf_eq_two_iff hd]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, by rw [← neg_neg d, ← ht]; ring⟩, fun ⟨c, hc⟩ ↦ ⟨-c, by rw [hc]; ring⟩⟩

/-- Over $\mathbb{Q}$, $y^2 = x^3 + d$ ($d \ne 0$) has a point of order $3$ iff $d = c^2$ or
$d = -432 m^6$. -/
theorem shortCurve_zero_left_rat_exists_addOrderOf_eq_three_iff {d : ℚ} (hd : d ≠ 0) :
    (∃ P : (shortCurve 0 d).toAffine.Point, addOrderOf P = 3) ↔
      (∃ c : ℚ, d = c ^ 2) ∨ (∃ m : ℚ, d = -432 * m ^ 6) := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, ?_⟩
  · obtain ⟨x, y, -, -, ⟨-, hy2⟩ | ⟨hx3, hy2⟩⟩ :=
      (shortCurve_zero_left_addOrderOf_eq_three_iff hd P).mp hP
    · exact Or.inl ⟨y, by linarith⟩
    · have hx0 : x ≠ 0 := fun h0 ↦ hd (by rw [h0, zero_pow (by decide)] at hx3; linarith)
      refine Or.inr ⟨y / (3 * x), ?_⟩
      rw [div_pow, mul_div_assoc', eq_comm,
        div_eq_iff (pow_ne_zero 6 (mul_ne_zero (by norm_num) hx0)),
        show (3 * x) ^ 6 = 729 * (x ^ 3) ^ 2 by ring, hx3, show y ^ 6 = (y ^ 2) ^ 3 by ring, hy2]
      ring
  · rintro (⟨c, hc⟩ | ⟨m, hm⟩)
    · subst hc; obtain ⟨hns, hord⟩ := shortCurve_zero_left_addOrderOf_zero_of_sq (f := c)
        (by rintro rfl; exact hd (by norm_num))
      exact ⟨.some 0 c hns, hord⟩
    · subst hm; have hm0 : m ≠ 0 := fun h0 ↦ hd (by simp [h0])
      have hns : (shortCurve 0 (-432 * m ^ 6)).toAffine.Nonsingular (12 * m ^ 2) (36 * m ^ 3) := by
        rw [Affine.nonsingular_iff', shortCurve_equation_iff]
        exact ⟨by ring, Or.inr (by simpa [a₁_of_isCharNeTwoNF, a₃_of_isCharNeTwoNF] using hm0)⟩
      exact ⟨.some (12 * m ^ 2) (36 * m ^ 3) hns, (shortCurve_zero_left_addOrderOf_eq_three_iff hd
        _).mpr ⟨12 * m ^ 2, 36 * m ^ 3, hns, rfl, Or.inr ⟨by ring, by ring⟩⟩⟩

private lemma rat_pow_ne_two {n : ℕ} (hn : 2 ≤ n) (r : ℚ) : r ^ n ≠ 2 := fun hr ↦ by
  have hnum : r.num ^ n = 2 * (r.den : ℤ) ^ n := by
    exact_mod_cast show (r.num : ℚ) ^ n = 2 * (r.den : ℚ) ^ n by
      rw [← Rat.mul_den_eq_num, mul_pow, hr]
  have hnat : r.num.natAbs ^ n = 2 * r.den ^ n := by
    simpa [Int.natAbs_pow, Int.natAbs_mul] using congrArg Int.natAbs hnum
  obtain ⟨k, hk⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨r.den ^ n, hnat⟩
  have h2den : 2 ∣ r.den := Nat.prime_two.dvd_of_dvd_pow (n := n) ⟨2 ^ (n - 2) * k ^ n, by
    have hp : (2 * k) ^ n = 2 * (2 * (2 ^ (n - 2) * k ^ n)) := by
      rw [mul_pow, show 2 ^ n = 2 * (2 * 2 ^ (n - 2)) by
        rw [← pow_succ', ← pow_succ', show n - 2 + 1 + 1 = n by omega]]; ring
    rw [hk, hp] at hnat; exact Nat.eq_of_mul_eq_mul_left (by decide) hnat.symm⟩
  have hcop := Nat.dvd_gcd ⟨k, hk⟩ h2den; rw [r.reduced] at hcop; omega

private lemma rat_not_cube_and_neg_432_mul_sixth {d : ℚ} (hd : d ≠ 0) :
    ¬ ((∃ c : ℚ, d = c ^ 3) ∧ (∃ m : ℚ, d = -432 * m ^ 6)) := by
  rintro ⟨⟨c, hc⟩, ⟨m, hm⟩⟩; have hm0 : m ≠ 0 := fun h0 ↦ hd (by simp [hm, h0])
  refine rat_pow_ne_two (n := 3) (by decide) (-c / (6 * m ^ 2)) ?_
  rw [div_pow, div_eq_iff (pow_ne_zero 3 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hm0))),
    show (-c) ^ 3 = -(c ^ 3) by ring, ← hc, hm]; ring

/-- Over $\mathbb{Q}$, $y^2 = x^3 + d$ ($d \ne 0$) has a point of order $6$ iff $d = u^6$. -/
theorem shortCurve_zero_left_rat_exists_addOrderOf_eq_six_iff {d : ℚ} (hd : d ≠ 0) :
    (∃ P : (shortCurve 0 d).toAffine.Point, addOrderOf P = 6) ↔ ∃ u : ℚ, d = u ^ 6 := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hfinP : IsOfFinAddOrder P := addOrderOf_pos_iff.mp (by omega)
    obtain ⟨c₁, hc₁⟩ := (shortCurve_zero_left_rat_exists_addOrderOf_eq_two_iff hd).mp
      ⟨3 • P, by rw [hfinP.addOrderOf_nsmul, hP]; norm_num⟩
    rcases (shortCurve_zero_left_rat_exists_addOrderOf_eq_three_iff hd).mp
      ⟨2 • P, by rw [hfinP.addOrderOf_nsmul, hP]; norm_num⟩ with ⟨c₂, hc₂⟩ | ⟨m, hm⟩
    · refine ⟨c₂ / c₁, ?_⟩
      rw [div_pow, eq_div_iff (pow_ne_zero 6 fun h0 ↦ hd (by simp [hc₁, h0])),
        show d * c₁ ^ 6 = d * (c₁ ^ 3) ^ 2 by ring, ← hc₁, show d * d ^ 2 = d ^ 3 by ring, hc₂]
      ring
    · exact absurd ⟨⟨c₁, hc₁⟩, ⟨m, hm⟩⟩ (rat_not_cube_and_neg_432_mul_sixth hd)
  · obtain ⟨P₂, hP₂⟩ := (shortCurve_zero_left_rat_exists_addOrderOf_eq_two_iff hd).mpr
      ⟨u ^ 2, by rw [hu]; ring⟩
    obtain ⟨P₃, hP₃⟩ := (shortCurve_zero_left_rat_exists_addOrderOf_eq_three_iff hd).mpr
      (Or.inl ⟨u ^ 3, by rw [hu]; ring⟩)
    exact ⟨P₂ + P₃, by rw [AddCommute.addOrderOf_add_eq_mul_addOrderOf_of_coprime
      (AddCommute.all _ _) (by rw [hP₂, hP₃]; decide), hP₂, hP₃]⟩

private lemma prime_dvd_natCard_torsion_iff {G : Type*} [AddCommGroup G]
    (hfin : Finite (AddCommGroup.torsion G)) {p : ℕ} (hp : p.Prime) :
    p ∣ Nat.card (AddCommGroup.torsion G) ↔ ∃ P : G, addOrderOf P = p := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun h ↦ ?_, fun ⟨P, hP⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p h
    exact ⟨x.val, by simpa [AddSubgroup.addOrderOf_coe] using hx⟩
  · exact (show addOrderOf (⟨P, addOrderOf_pos_iff.mp (hP ▸ hp.pos)⟩ : AddCommGroup.torsion G) = p
      by rw [← AddSubgroup.addOrderOf_coe, hP]) ▸ addOrderOf_dvd_natCard _

private lemma rat_torsion_card_cases {d : ℚ} (hd : d ≠ 0) :
    let T := Nat.card (AddCommGroup.torsion (shortCurve 0 d).toAffine.Point)
    (T = 1 ∨ T = 2 ∨ T = 3 ∨ T = 6) ∧
      (2 ∣ T ↔ ∃ c : ℚ, d = c ^ 3) ∧
      (3 ∣ T ↔ (∃ c : ℚ, d = c ^ 2) ∨ ∃ m : ℚ, d = -432 * m ^ 6) := by
  have hfin := shortCurve_zero_left_rat_finite_torsion hd
  have hdvd := shortCurve_zero_left_rat_natCard_torsion_dvd_six hd
  have := Nat.le_of_dvd (by decide) hdvd
  refine ⟨by interval_cases Nat.card (AddCommGroup.torsion (shortCurve 0 d).toAffine.Point) <;>
        tauto,
    (prime_dvd_natCard_torsion_iff hfin Nat.prime_two).trans
      (shortCurve_zero_left_rat_exists_addOrderOf_eq_two_iff hd),
    (prime_dvd_natCard_torsion_iff hfin Nat.prime_three).trans
      (shortCurve_zero_left_rat_exists_addOrderOf_eq_three_iff hd)⟩

/-- Over $\mathbb{Q}$, $y^2 = x^3 + d$ ($d \ne 0$) has torsion order $6$ iff $d = u^6$. -/
theorem shortCurve_zero_left_rat_natCard_torsion_eq_six_iff {d : ℚ} (hd : d ≠ 0) :
    Nat.card (AddCommGroup.torsion (shortCurve 0 d).toAffine.Point) = 6 ↔ ∃ u : ℚ, d = u ^ 6 := by
  obtain ⟨hcases, h2, h3⟩ := rat_torsion_card_cases hd
  have h6 : (Nat.card (AddCommGroup.torsion (shortCurve 0 d).toAffine.Point) = 6) ↔
      (2 ∣ Nat.card (AddCommGroup.torsion (shortCurve 0 d).toAffine.Point) ∧
        3 ∣ Nat.card (AddCommGroup.torsion (shortCurve 0 d).toAffine.Point)) := by
    rcases hcases with h | h | h | h <;> rw [h] <;> decide
  rw [h6, h2, h3]
  refine ⟨?_, fun ⟨u, hu⟩ ↦ ⟨⟨u ^ 2, by rw [hu]; ring⟩, Or.inl ⟨u ^ 3, by rw [hu]; ring⟩⟩⟩
  rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩ | ⟨m, hm⟩⟩
  · refine ⟨c₂ / c₁, ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 6 fun h0 ↦ hd (by simp [hc₁, h0])),
      show d * c₁ ^ 6 = d * (c₁ ^ 3) ^ 2 by ring, ← hc₁, show d * d ^ 2 = d ^ 3 by ring, hc₂]; ring
  · exact absurd ⟨⟨c₁, hc₁⟩, ⟨m, hm⟩⟩ (rat_not_cube_and_neg_432_mul_sixth hd)

/-- Over $\mathbb{Q}$, $y^2 = x^3 + d$ ($d \ne 0$) has torsion order $3$ iff $d$ is a square or
$-432 m^6$, and not a cube. -/
theorem shortCurve_zero_left_rat_natCard_torsion_eq_three_iff {d : ℚ} (hd : d ≠ 0) :
    Nat.card (AddCommGroup.torsion (shortCurve 0 d).toAffine.Point) = 3 ↔
      ((∃ c : ℚ, d = c ^ 2) ∨ (∃ m : ℚ, d = -432 * m ^ 6)) ∧ ¬ ∃ c : ℚ, d = c ^ 3 := by
  obtain ⟨hcases, h2, h3⟩ := rat_torsion_card_cases hd; rw [← h3, ← h2]
  rcases hcases with h | h | h | h <;> rw [h] <;> decide

/-- Over $\mathbb{Q}$, $y^2 = x^3 + d$ ($d \ne 0$) has torsion order $2$ iff $d$ is a cube and
not a square. -/
theorem shortCurve_zero_left_rat_natCard_torsion_eq_two_iff {d : ℚ} (hd : d ≠ 0) :
    Nat.card (AddCommGroup.torsion (shortCurve 0 d).toAffine.Point) = 2 ↔
      (∃ c : ℚ, d = c ^ 3) ∧ ¬ ∃ c : ℚ, d = c ^ 2 := by
  obtain ⟨hcases, h2, h3⟩ := rat_torsion_card_cases hd
  refine ⟨fun ht ↦ ⟨h2.mp (by rw [ht]), fun hsq ↦ by
    have := h3.mpr (Or.inl hsq); rw [ht] at this; exact absurd this (by decide)⟩,
    fun ⟨hc3, hnsq⟩ ↦ ?_⟩
  have h2d := h2.mpr hc3
  have hn3 : ¬ 3 ∣ Nat.card (AddCommGroup.torsion (shortCurve 0 d).toAffine.Point) := by
    rw [h3]; exact fun h ↦ h.elim hnsq fun hm ↦ rat_not_cube_and_neg_432_mul_sixth hd ⟨hc3, hm⟩
  rcases hcases with h | h | h | h <;> rw [h] at h2d hn3 <;> omega

/-- Over $\mathbb{Q}$, $y^2 = x^3 + d$ ($d \ne 0$) has trivial torsion iff $d$ is neither a cube,
a square, nor $-432 m^6$. -/
theorem shortCurve_zero_left_rat_natCard_torsion_eq_one_iff {d : ℚ} (hd : d ≠ 0) :
    Nat.card (AddCommGroup.torsion (shortCurve 0 d).toAffine.Point) = 1 ↔
      (¬ ∃ c : ℚ, d = c ^ 3) ∧ (¬ ∃ c : ℚ, d = c ^ 2) ∧ (¬ ∃ m : ℚ, d = -432 * m ^ 6) := by
  obtain ⟨hcases, h2, h3⟩ := rat_torsion_card_cases hd; rw [← h2, ← not_or, ← h3]
  rcases hcases with h | h | h | h <;> rw [h] <;> decide

/-- Explicit torsion list for $y^2 = x^3 + 1$ over $\mathbb{Q}$: $O$, $(-1, 0)$, $(0, \pm 1)$, and
$(2, \pm 3)$. -/
theorem shortCurve_zero_one_rat_torsion_mem_iff (P : (shortCurve 0 (1 : ℚ)).toAffine.Point) :
    IsOfFinAddOrder P ↔
      P = 0 ∨ (∃ h, P = .some (-1) 0 h) ∨ (∃ h, P = .some 0 1 h) ∨
      (∃ h, P = .some 0 (-1) h) ∨ (∃ h, P = .some 2 3 h) ∨ (∃ h, P = .some 2 (-3) h) := by
  have mkNs : ∀ x y : ℚ, y ^ 2 = x ^ 3 + 1 → x ≠ 0 ∨ y ≠ 0 →
      (shortCurve 0 (1 : ℚ)).toAffine.Nonsingular x y := fun x y heq hne ↦ by
    rw [Affine.nonsingular_iff', shortCurve_equation_iff]
    refine ⟨by linear_combination heq, ?_⟩
    simp only [shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄, mul_zero, zero_mul,
      zero_sub, add_zero, neg_ne_zero]
    exact hne.elim (fun hx ↦ Or.inl (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)))
      fun hy ↦ Or.inr (mul_ne_zero (by norm_num) hy)
  have hm1 := mkNs (-1) 0 (by norm_num) (Or.inl (by norm_num))
  have h01 := mkNs 0 1 (by norm_num) (Or.inr (by norm_num))
  have h0m1 := mkNs 0 (-1) (by norm_num) (Or.inr (by norm_num))
  have h23 := mkNs 2 3 (by norm_num) (Or.inr (by norm_num))
  have h2m3 := mkNs 2 (-3) (by norm_num) (Or.inr (by norm_num))
  have ho_m1 : addOrderOf (Affine.Point.some (-1) 0 hm1) = 2 :=
    (shortCurve_addOrderOf_eq_two_iff 0 (1 : ℚ) _).mpr ⟨-1, hm1, rfl⟩
  have ho_0 : ∀ y (h0 : (shortCurve 0 (1 : ℚ)).toAffine.Nonsingular 0 y), y = 1 ∨ y = -1 →
      addOrderOf (Affine.Point.some 0 y h0) = 3 := fun y h0 hy ↦
    (shortCurve_zero_left_addOrderOf_eq_three_iff one_ne_zero _).mpr
      ⟨0, y, h0, rfl, Or.inl ⟨rfl, by rcases hy with rfl | rfl <;> norm_num⟩⟩
  have ho_2 : ∀ y y' (h0 : (shortCurve 0 (1 : ℚ)).toAffine.Nonsingular 0 y)
      (h2 : (shortCurve 0 (1 : ℚ)).toAffine.Nonsingular 2 y'),
      (y = 1 ∧ y' = -3) ∨ (y = -1 ∧ y' = 3) → addOrderOf (Affine.Point.some 2 y' h2) = 6 :=
    fun y y' h0 h2 hy ↦ by
      have hadd : (Affine.Point.some (-1) 0 hm1 : (shortCurve 0 (1 : ℚ)).toAffine.Point) +
          .some 0 y h0 = .some 2 y' h2 := by
        rw [Affine.Point.add_of_X_ne (by norm_num : (-1 : ℚ) ≠ 0)]
        simp only [Affine.Point.some.injEq, Affine.addX, Affine.addY, Affine.negAddY,
          Affine.slope_of_X_ne (by norm_num : (-1 : ℚ) ≠ 0), Affine.negY, shortCurve_a₁,
          shortCurve_a₂, shortCurve_a₃]
        rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      rw [← hadd, AddCommute.addOrderOf_add_eq_mul_addOrderOf_of_coprime (AddCommute.all _ _)
        (by rw [ho_m1, ho_0 y h0 (hy.imp And.left And.left)]; decide),
        ho_m1, ho_0 y h0 (hy.imp And.left And.left)]
  have hfin_of : ∀ {Q : (shortCurve 0 (1 : ℚ)).toAffine.Point},
      addOrderOf Q = 2 ∨ addOrderOf Q = 3 ∨ addOrderOf Q = 6 → IsOfFinAddOrder Q :=
    fun h ↦ addOrderOf_pos_iff.mp (by rcases h with h | h | h <;> omega)
  let pts : Fin 6 → AddCommGroup.torsion (shortCurve 0 (1 : ℚ)).toAffine.Point :=
    ![⟨0, IsOfFinAddOrder.zero⟩, ⟨.some (-1) 0 hm1, hfin_of (Or.inl ho_m1)⟩,
      ⟨.some 0 1 h01, hfin_of (Or.inr (Or.inl (ho_0 1 h01 (Or.inl rfl))))⟩,
      ⟨.some 0 (-1) h0m1, hfin_of (Or.inr (Or.inl (ho_0 (-1) h0m1 (Or.inr rfl))))⟩,
      ⟨.some 2 3 h23, hfin_of (Or.inr (Or.inr (ho_2 (-1) 3 h0m1 h23 (Or.inr ⟨rfl, rfl⟩))))⟩,
      ⟨.some 2 (-3) h2m3, hfin_of (Or.inr (Or.inr (ho_2 1 (-3) h01 h2m3 (Or.inl ⟨rfl, rfl⟩))))⟩]
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have := shortCurve_zero_left_rat_finite_torsion one_ne_zero
    let := Fintype.ofFinite (AddCommGroup.torsion (shortCurve 0 (1 : ℚ)).toAffine.Point)
    let tag : AddCommGroup.torsion (shortCurve 0 (1 : ℚ)).toAffine.Point → ℤ × ℚ × ℚ
      | ⟨0, _⟩ => (0, 0, 0) | ⟨.some x y _, _⟩ => (1, x, y)
    have hS := Finset.eq_univ_of_card (Finset.univ.image pts) (by
      rw [Finset.card_image_of_injective _ fun i j hij ↦ by
          have ht := congrArg tag hij
          fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [pts, tag] at ht; norm_num at ht),
        Finset.card_fin, ← Nat.card_eq_fintype_card,
        (shortCurve_zero_left_rat_natCard_torsion_eq_six_iff one_ne_zero).mpr ⟨1, by norm_num⟩])
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hS ▸ Finset.mem_univ (⟨P, hP⟩ :
      AddCommGroup.torsion (shortCurve 0 (1 : ℚ)).toAffine.Point))
    have hPi : P = (pts i).val := (congrArg Subtype.val hi).symm
    fin_cases i <;> dsimp [pts] at hPi
    · exact Or.inl hPi
    · exact Or.inr (Or.inl ⟨hm1, hPi⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h01, hPi⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0m1, hPi⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h23, hPi⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2m3, hPi⟩))))
  · rintro (rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact IsOfFinAddOrder.zero
    · exact hfin_of (Or.inl (by rw [show h = hm1 from Subsingleton.elim _ _, ho_m1]))
    · exact hfin_of (Or.inr (Or.inl (ho_0 1 h (Or.inl rfl))))
    · exact hfin_of (Or.inr (Or.inl (ho_0 (-1) h (Or.inr rfl))))
    · exact hfin_of (Or.inr (Or.inr (ho_2 (-1) 3 h0m1 h (Or.inr ⟨rfl, rfl⟩))))
    · exact hfin_of (Or.inr (Or.inr (ho_2 1 (-3) h01 h (Or.inl ⟨rfl, rfl⟩))))

end RationalTorsion

/-! ### Unbounded torsion orders over separably and algebraically closed fields -/

section AlgClosedTorsion

/-- Over any separably closed field $\Omega$, for any elliptic curve $W/\Omega$ and any
$n \ge 1$ invertible in $\Omega$, $W(\Omega)$ has a point of order $n$. -/
theorem exists_addOrderOf_eq_of_isSepClosed {Ω : Type*} [Field Ω] [IsSepClosed Ω] [DecidableEq Ω]
    (W : WeierstrassCurve Ω) [W.IsElliptic] {n : ℕ} (hn1 : 1 ≤ n) (hn : (n : Ω) ≠ 0) :
    ∃ P : W.toAffine.Point, addOrderOf P = n := by
  obtain ⟨e⟩ : Nonempty (AddSubgroup.torsionBy W.toAffine.Point (n : ℤ) ≃+ ZMod n × ZMod n) := by
    convert W.torsion_addEquiv_prod n hn
  have : NeZero n := ⟨by omega⟩
  have hx : addOrderOf ((1, 0) : ZMod n × ZMod n) = n := by
    rw [Prod.addOrderOf, ZMod.addOrderOf_one, addOrderOf_zero, Nat.lcm_one_right]
  exact ⟨(e.symm (1, 0)).val, by rw [AddSubgroup.addOrderOf_coe, e.symm.addOrderOf_eq, hx]⟩

/-- Over any algebraically closed field $\Omega$ of characteristic $0$, every elliptic curve
$W/\Omega$ admits a point of exact additive order $n$ for every $n \ge 1$. -/
theorem exists_addOrderOf_eq_of_isAlgClosed_charZero {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] [DecidableEq Ω] (W : WeierstrassCurve Ω) [W.IsElliptic]
    {n : ℕ} (hn1 : 1 ≤ n) : ∃ P : W.toAffine.Point, addOrderOf P = n :=
  exists_addOrderOf_eq_of_isSepClosed W hn1 (Nat.cast_ne_zero.mpr (by omega))

end AlgClosedTorsion

/-! ### Absolute Néron--Tate canonical height and bounded-degree Northcott -/

section AbsCanonicalHeight

open Height Module MvPolynomial NumberField

private lemma finitePlace_intCast_le_one {K : Type*} [Field K] [NumberField K]
    (w : FinitePlace K) (m : ℤ) : w (m : K) ≤ 1 := by
  have hnat : ∀ n : ℕ, w (n : K) ≤ 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_add, Nat.cast_one]; exact (w.add_le _ 1).trans (max_le ih (by simp))
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n => rw [Int.cast_negSucc]; exact (w.val.map_neg _).trans_le (hnat (n + 1))

private noncomputable def ratPolyHeightConst {ι ι' : Type*} [Fintype ι']
    (p : ι' → MvPolynomial ι ℚ) : ℝ :=
  max ((⨆ j : ι', (AddMonoidAlgebra.coeff <| p j).sum fun _ q ↦ |(q : ℝ)|) *
    (∏ j : ι', ∏ s ∈ (p j).support, ((p j).coeff s).den : ℕ)) 1

private lemma mulHeightBound_map_le {ι ι' : Type*} [Fintype ι'] [Nonempty ι']
    (p : ι' → MvPolynomial ι ℚ) (K : Type*) [Field K] [NumberField K] :
    max (mulHeightBound (fun j ↦ (p j).map (algebraMap ℚ K))) 1 ≤
      ratPolyHeightConst p ^ finrank ℚ K := by
  let pK : ι' → MvPolynomial ι K := fun j ↦ (p j).map (algebraMap ℚ K)
  let B : ℝ := ⨆ j : ι', (AddMonoidAlgebra.coeff <| p j).sum fun _ q ↦ |(q : ℝ)|
  let N : ℕ := ∏ j : ι', ∏ s ∈ (p j).support, ((p j).coeff s).den
  have hB0 : 0 ≤ B := Real.iSup_nonneg fun _ ↦ Finsupp.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hNK : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun s _ ↦ ((p _).coeff s).pos).ne'
  have harch : (AdmissibleAbsValues.archAbsVal.map
      fun v : AbsoluteValue K ℝ ↦ ⨆ j, (AddMonoidAlgebra.coeff <| pK j).sum fun _ c ↦ v c).prod ≤
      B ^ finrank ℚ K := by
    rw [prod_archAbsVal_eq]
    have hv_le : ∀ v : InfinitePlace K,
        ⨆ j, (AddMonoidAlgebra.coeff <| pK j).sum (fun _ c ↦ v c) ≤ B := fun v ↦ ciSup_le fun j ↦
      (show (AddMonoidAlgebra.coeff <| pK j).sum (fun _ c ↦ v c) =
          (AddMonoidAlgebra.coeff <| p j).sum fun _ q ↦ |(q : ℝ)| by
        change ∑ s ∈ (pK j).support, v ((pK j).coeff s) = ∑ s ∈ (p j).support, |((p j).coeff s : ℝ)|
        rw [support_map_of_injective _ (algebraMap ℚ K).injective]
        refine Finset.sum_congr rfl fun s _ ↦ by
          rw [coeff_map, ← v.norm_embedding_eq, eq_ratCast, map_ratCast, ← Complex.ofReal_ratCast,
            Complex.norm_real, Real.norm_eq_abs]) ▸ le_ciSup (Finite.bddAbove_range
        fun j : ι' ↦ (AddMonoidAlgebra.coeff <| p j).sum fun _ q ↦ |(q : ℝ)|) j
    have hnn : ∀ v : InfinitePlace K, 0 ≤ ⨆ j, (AddMonoidAlgebra.coeff <| pK j).sum fun _ c ↦ v c :=
      fun _ ↦ Real.iSup_nonneg fun _ ↦ Finsupp.sum_nonneg fun _ _ ↦ AbsoluteValue.nonneg _ _
    exact (Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (hnn v) _) fun v _ ↦
      pow_le_pow_left₀ (hnn v) (hv_le v) _).trans_eq
        (by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq])
  have hnonarch : (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K),
      ⨆ j, max (⨆ s : (pK j).support, v.val ((pK j).coeff s)) 1) ≤ (N : ℝ) ^ finrank ℚ K := by
    rw [prod_nonarchAbsVal_eq (fun v ↦ ⨆ j, max (⨆ s : (pK j).support, v ((pK j).coeff s)) 1)]
    have hw_le : ∀ w : FinitePlace K,
        (⨆ j, max (⨆ s : (pK j).support, w ((pK j).coeff s)) 1) ≤ (w (N : K))⁻¹ := fun w ↦ by
      have hwN : 0 < w (N : K) := FinitePlace.pos_iff.mpr hNK
      refine ciSup_le fun j ↦ max_le (Real.iSup_le (fun s ↦ ?_) (inv_nonneg.mpr hwN.le))
        ((one_le_inv₀ hwN).mpr (by simpa using finitePlace_intCast_le_one w (N : ℤ)))
      obtain ⟨k, hk⟩ := (Finset.dvd_prod_of_mem _ (support_map_subset _ _ s.property)).trans
        (Finset.dvd_prod_of_mem (fun j ↦ ∏ t ∈ (p j).support, ((p j).coeff t).den)
          (Finset.mem_univ j))
      have hmul : (N : ℚ) * (p j).coeff s.val = (((p j).coeff s.val).num * (k : ℤ) : ℤ) := by
        rw [show (N : ℚ) = (k : ℚ) * ((p j).coeff s.val).den by
            exact_mod_cast hk.trans (mul_comm _ _),
          mul_assoc, mul_comm (((p j).coeff s.val).den : ℚ), Rat.mul_den_eq_num]; push_cast; ring
      rw [inv_eq_one_div, le_div_iff₀ hwN, mul_comm, ← map_mul,
        show (N : K) * (pK j).coeff s.val = ((((p j).coeff s.val).num * (k : ℤ) : ℤ) : K) by
          rw [show (pK j).coeff s.val = algebraMap ℚ K ((p j).coeff s.val) by simp [pK, coeff_map],
            ← map_natCast (algebraMap ℚ K), ← map_mul, hmul, map_intCast]]
      exact finitePlace_intCast_le_one w _
    have hsupp_l : Function.HasFiniteMulSupport fun w : FinitePlace K ↦
        ⨆ j, max (⨆ s : (pK j).support, w ((pK j).coeff s)) 1 := by
      refine Set.Finite.subset (Set.finite_iUnion fun j ↦ Set.finite_iUnion fun s : (pK j).support ↦
        FinitePlace.hasFiniteMulSupport (mem_support_iff.mp s.property)) fun w hw ↦ ?_
      rw [Function.mem_mulSupport] at hw; by_contra hm
      simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hm
      exact hw (by simp [fun j ↦ show max (⨆ s : (pK j).support, w ((pK j).coeff s)) 1 = 1 by
        simp only [hm j]; exact max_eq_right (Real.iSup_le (fun _ ↦ le_rfl) zero_le_one)])
    have hprod : (∏ᶠ w : FinitePlace K, (w (N : K))⁻¹) = (N : ℝ) ^ finrank ℚ K := by
      rw [finprod_inv_distrib]; have h1 := prod_abs_eq_one hNK
      rw [show (∏ v : InfinitePlace K, v (N : K) ^ v.mult) = (N : ℝ) ^ finrank ℚ K by
        simp_rw [fun v : InfinitePlace K ↦ show v (N : K) = (N : ℝ) by
          rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast],
          Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]] at h1
      exact inv_eq_of_mul_eq_one_left h1
    exact (finprod_le_finprod₀ hsupp_l
      (fun _ ↦ Real.iSup_nonneg fun _ ↦ zero_le_one.trans (le_max_right _ _))
      (by simpa only [Function.HasFiniteMulSupport, Function.mulSupport_fun_inv] using
        FinitePlace.hasFiniteMulSupport hNK) hw_le).trans_eq hprod
  have hmul : mulHeightBound pK ≤ (B * N) ^ finrank ℚ K := by
    rw [mulHeightBound_eq, mul_pow]
    exact mul_le_mul harch hnonarch
      (finprod_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ zero_le_one.trans (le_max_right _ _))
      (pow_nonneg hB0 _)
  exact max_le (hmul.trans (pow_le_pow_left₀ (mul_nonneg hB0 (by positivity)) (le_max_left _ _) _))
    ((one_pow _).symm.trans_le (pow_le_pow_left₀ zero_le_one (le_max_right _ _) _))

private lemma logHeight_eval_map_le {ι ι' : Type*} [Finite ι] [Fintype ι'] [Nonempty ι']
    {N : ℕ} (p : ι' → MvPolynomial ι ℚ) (hp : ∀ j, (p j).IsHomogeneous N)
    {K : Type*} [Field K] [NumberField K] (x : ι → K) :
    logHeight (fun j ↦ ((p j).map (algebraMap ℚ K)).eval x) ≤
      finrank ℚ K * Real.log (ratPolyHeightConst p) + N * logHeight x := by
  have := logHeight_eval_le (fun j ↦ (hp j).map (algebraMap ℚ K)) x
  have := (Real.log_le_log (by positivity) (mulHeightBound_map_le p K)).trans_eq (Real.log_pow _ _)
  linarith

private lemma logHeight_eval_map_ge {ι ι' : Type*} [Fintype ι] [Fintype ι'] [Nonempty ι]
    [Nonempty ι'] {M N : ℕ} (q : ι × ι' → MvPolynomial ι ℚ) (hq : ∀ a, (q a).IsHomogeneous M)
    (p : ι' → MvPolynomial ι ℚ) {K : Type*} [Field K] [NumberField K] {x : ι → K}
    (hx : ∀ k, ∑ j, ((q (k, j)).map (algebraMap ℚ K)).eval x *
        ((p j).map (algebraMap ℚ K)).eval x = x k ^ (M + N)) :
    -(finrank ℚ K * Real.log (Nat.card ι' * ratPolyHeightConst q)) + N * logHeight x ≤
      logHeight (fun j ↦ ((p j).map (algebraMap ℚ K)).eval x) := by
  have := logHeight_eval_ge (fun a ↦ (hq a).map (algebraMap ℚ K))
    (fun j ↦ (p j).map (algebraMap ℚ K)) hx
  have hcard : (0 : ℝ) < Nat.card ι' := by exact_mod_cast Nat.card_pos (α := ι')
  have hlog : Real.log ((Nat.card ι' : ℝ) ^ totalWeight K *
      max (mulHeightBound (fun a ↦ (q a).map (algebraMap ℚ K))) 1) ≤
      finrank ℚ K * Real.log (Nat.card ι' * ratPolyHeightConst q) :=
    (Real.log_le_log (by positivity) (by
      rw [totalWeight_eq_finrank K, mul_pow]
      exact mul_le_mul_of_nonneg_left (mulHeightBound_map_le q K) (by positivity))).trans_eq
      (Real.log_pow _ _)
  linarith

private noncomputable def sym2RatConst : ℝ :=
  max (Real.log (ratPolyHeightConst (![X 0, X 1 + X 2, X 3] : Fin 3 → MvPolynomial (Fin 4) ℚ)))
    (Real.log (3 * ratPolyHeightConst
      (![![X 0, 0, 0], ![0, X 1, -X 0], ![0, X 2, -X 0], ![0, 0, X 3]].uncurry :
        Fin 4 × Fin 3 → MvPolynomial (Fin 4) ℚ)))

private lemma abs_sub_le_finrank_mul_max {d a b x y : ℝ} (hd : 0 ≤ d) (hx : x ≤ d * a + y)
    (hy : y ≤ d * b + x) : |x - y| ≤ d * max a b :=
  abs_sub_le_iff.mpr
    ⟨by linarith [mul_le_mul_of_nonneg_left (le_max_left a b) hd],
     by linarith [mul_le_mul_of_nonneg_left (le_max_right a b) hd]⟩

private lemma abs_logHeight_sym2_sub_le_uniform {K : Type*} [Field K] [NumberField K]
    {a b c d : K} (hab : ![a, b] ≠ 0) (hcd : ![c, d] ≠ 0) :
    |logHeight ![a * c, a * d + b * c, b * d] - (logHeight ![a, b] + logHeight ![c, d])| ≤
      finrank ℚ K * sym2RatConst := by
  let p : Fin 3 → MvPolynomial (Fin 4) ℚ := ![X 0, X 1 + X 2, X 3]
  let q : Fin 4 × Fin 3 → MvPolynomial (Fin 4) ℚ :=
    ![![X 0, 0, 0], ![0, X 1, -X 0], ![0, X 2, -X 0], ![0, 0, X 3]].uncurry
  let z : Fin 4 → K := ![a * c, a * d, b * c, b * d]
  have hz : logHeight z = logHeight ![a, b] + logHeight ![c, d] := by
    have hmul : mulHeight ![a, b] * mulHeight ![c, d] = mulHeight z := by
      rw [← mulHeight_fun_mul_eq hab hcd, ← show z ∘ finProdFinEquiv =
          fun ij : Fin 2 × Fin 2 ↦ ![a, b] ij.1 * ![c, d] ij.2 by
        ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl, mulHeight_comp_equiv]
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
      ← Real.log_mul (by positivity) (by positivity), hmul]
  have hev : (fun j ↦ ((p j).map (algebraMap ℚ K)).eval z) = ![a * c, a * d + b * c, b * d] := by
    ext j; fin_cases j <;> simp [p, z]
  have hp : ∀ i, (p i).IsHomogeneous 1 := fun i ↦ by
    fin_cases i <;> first | exact isHomogeneous_X _ _ |
      exact (isHomogeneous_X _ _).add (isHomogeneous_X _ _)
  have hq : ∀ i, (q i).IsHomogeneous 1 := fun i ↦ by
    fin_cases i <;> simp only [q, Function.uncurry_apply_pair, Fin.isValue, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val_fin_one,
      Fin.mk_one, Fin.zero_eta, Matrix.cons_val] <;>
      first | exact isHomogeneous_zero .. | exact isHomogeneous_X .. |
        exact (isHomogeneous_X ..).neg
  have hup := logHeight_eval_map_le p hp z
  have hlo := logHeight_eval_map_ge (M := 1) (N := 1) q hq p (x := z) fun k ↦ by
    fin_cases k <;> simp [p, q, z, Fin.sum_univ_three] <;> ring
  rw [hev, hz] at hup hlo; norm_num at hup hlo
  exact abs_sub_le_finrank_mul_max (Nat.cast_nonneg _) hup hlo

private noncomputable def addSubMapCoeffRat (W : WeierstrassCurve ℚ) :
    Fin 3 × Fin 3 → MvPolynomial (Fin 3) ℚ :=
  let s : MvPolynomial (Fin 3) ℚ := X 0; let t : MvPolynomial (Fin 3) ℚ := X 1
  let u : MvPolynomial (Fin 3) ℚ := X 2
  let b₂ := W.b₂; let b₄ := W.b₄; let b₆ := W.b₆; let b₈ := W.b₈
  ![![C (-b₂ ^ 2 * b₈ + 9 * b₂ * b₄ * b₆ - 8 * b₄ ^ 3 - 27 * b₆ ^ 2) * s ^ 2 +
        C (2 * b₂ * b₄ * b₈ - 2 * b₄ ^ 2 * b₆ - 10 * b₆ * b₈) * s * t +
        C (-b₂ * b₆ * b₈ + b₄ * b₆ ^ 2) * s * u + C (3 * b₄ ^ 2 * b₈ - 3 * b₄ * b₆ ^ 2) * t ^ 2 +
        C (3 * b₄ * b₆ * b₈ - 3 * b₆ ^ 3) * t * u,
      C (-b₂ * b₄ * b₈ + b₄ ^ 2 * b₆ + 5 * b₆ * b₈) * s ^ 2 +
        C (2 * b₂ * b₆ * b₈ - 2 * b₄ * b₆ ^ 2 - 10 * b₈ ^ 2) * s * t +
        C (-b₂ * b₈ ^ 2 + b₄ * b₆ * b₈) * s * u + C (3 * b₄ * b₆ * b₈ - 3 * b₆ ^ 3) * t ^ 2 +
        C (3 * b₄ * b₈ ^ 2 - 3 * b₆ ^ 2 * b₈) * t * u,
      C (b₂ * b₆ * b₈ - 8 * b₄ ^ 2 * b₈ + 7 * b₄ * b₆ ^ 2) * s ^ 2 +
        C (-6 * b₄ * b₆ * b₈ + 6 * b₆ ^ 3) * s * t +
        C (-8 * b₄ * b₈ ^ 2 + 8 * b₆ ^ 2 * b₈) * s * u],
    ![C (96 * b₆) * s * t + C (12 * b₂ * b₆ - 64 * b₈) * t ^ 2 + C (16 * b₄ * b₆) * t * u,
      C (-48 * b₆) * s ^ 2 + C (32 * b₈) * s * t +
        C (-4 * b₂ * b₈ + 16 * b₄ * b₆) * t ^ 2 + C (16 * b₄ * b₈) * t * u,
      C (-12 * b₂ * b₆) * s ^ 2 + C (8 * b₂ * b₈ - 32 * b₄ * b₆) * s * t +
        C (-12 * b₆ ^ 2) * s * u +
        C (-b₂ ^ 2 * b₈ + 9 * b₂ * b₄ * b₆ - 8 * b₄ ^ 3 - 27 * b₆ ^ 2) * t ^ 2 +
        C (4 * b₂ * b₄ * b₈ - 4 * b₂ * b₆ ^ 2) * t * u],
    ![C (-12) * t ^ 2 + C (-4 * b₂) * t * u + C (b₂ ^ 2 - 32 * b₄) * u ^ 2,
      C 6 * s * t + C (-b₂) * s * u + C (-5 * b₄) * t * u + C (b₂ * b₄ - 27 * b₆) * u ^ 2,
      C (-8 * b₄) * s * u + C (-12 * b₆) * t * u + C (b₄ ^ 2 - 28 * b₈) * u ^ 2]].uncurry

private lemma isHomogeneous_addSubMapCoeffRat (W : WeierstrassCurve ℚ) (ij : Fin 3 × Fin 3) :
    (addSubMapCoeffRat W ij).IsHomogeneous 2 := by
  fin_cases ij <;> simp only [addSubMapCoeffRat, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue,
    Function.uncurry_apply_pair, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    neg_mul, Fin.mk_one, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta] <;>
    repeat' apply IsHomogeneous.add
  all_goals first | exact isHomogeneous_C_mul_X_pow .. |
    exact (isHomogeneous_C_mul_X ..).mul (isHomogeneous_X ..)

private lemma addSubMapCoeffRat_eval_condition (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {K : Type*} [Field K] [CharZero K] (x : Fin 3 → K) (k : Fin 3) :
    ∑ j : Fin 3, ((C (↑W.Δ'⁻¹ : ℚ) * addSubMapCoeffRat W (k, j)).map (algebraMap ℚ K)).eval x *
      ((addSubMap W j).map (algebraMap ℚ K)).eval x = x k ^ 4 := by
  have hb8 : algebraMap ℚ K W.b₈ =
      (algebraMap ℚ K W.b₂ * algebraMap ℚ K W.b₆ - algebraMap ℚ K W.b₄ ^ 2) / 4 := by
    have h4 : (4 : K) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h4
    rw [← map_ofNat (algebraMap ℚ K) 4, ← map_mul, W.b_relation]; simp; field_simp [h4]
  have hmul_Δ : ∑ j : Fin 3, ((addSubMapCoeffRat W (k, j)).map (algebraMap ℚ K)).eval x *
      ((addSubMap W j).map (algebraMap ℚ K)).eval x = algebraMap ℚ K W.Δ * x k ^ 4 := by
    rw [Fin.sum_univ_three, addSubMap, addSubMapCoeffRat, Δ]
    fin_cases k <;> simp only [Fin.isValue, Function.uncurry_apply_pair, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, map_add, map_sub, map_mul, map_pow,
      map_neg, map_C, map_X, map_ofNat, eval_C, eval_X] <;> rw [hb8] <;> field_simp <;> ring
  simp_rw [map_mul, map_C, eval_C, mul_assoc, ← Finset.mul_sum, hmul_Δ, ← mul_assoc, ← map_mul,
    ← coe_Δ', Units.inv_mul, map_one, one_mul]

private noncomputable def addSubMapRatConst (W : WeierstrassCurve ℚ) [W.IsElliptic] : ℝ :=
  3 * sym2RatConst + max (Real.log (ratPolyHeightConst (addSubMap W)))
    (Real.log (3 * ratPolyHeightConst (fun ij ↦ C (↑W.Δ'⁻¹ : ℚ) * addSubMapCoeffRat W ij)))

private lemma uniform_approx_parallelogram_law (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {K : Type*} [Field K] [NumberField K] [DecidableEq K]
    (P Q : (W.baseChange K).toAffine.Point) :
    |(P + Q).naiveHeight + (P - Q).naiveHeight - 2 * (P.naiveHeight + Q.naiveHeight)| ≤
      finrank ℚ K * addSubMapRatConst W := by
  have hvec : ∀ v : Fin 2 → K, ![v 0, v 1] = v := fun v ↦ by ext i; fin_cases i <;> rfl
  have hsym : ∀ A B : (W.baseChange K).toAffine.Point,
      |logHeight (A.sym2x B) - (A.naiveHeight + B.naiveHeight)| ≤ finrank ℚ K * sym2RatConst :=
    fun A B ↦ by
      rw [A.naiveHeight_eq_logHeight, B.naiveHeight_eq_logHeight, Affine.Point.sym2x_eq]
      have h := abs_logHeight_sym2_sub_le_uniform
        (hvec A.xRep ▸ A.xRep_ne_zero) (hvec B.xRep ▸ B.xRep_ne_zero)
      rwa [hvec A.xRep, hvec B.xRep] at h
  have hsymPQ := hsym P Q; have hsymAddSub := hsym (P + Q) (P - Q)
  obtain ⟨t, ht0, ht⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  have hlog_eq := congrArg logHeight ht; rw [logHeight_smul_eq_logHeight _ ht0] at hlog_eq
  let q : Fin 3 × Fin 3 → MvPolynomial (Fin 3) ℚ :=
    fun ij ↦ C (↑W.Δ'⁻¹ : ℚ) * addSubMapCoeffRat W ij
  have hmap : ∀ i, (addSubMap W i).map (algebraMap ℚ K) = addSubMap (W.baseChange K) i :=
    fun i ↦ by fin_cases i <;> simp [addSubMap, baseChange]
  have hup := logHeight_eval_map_le (addSubMap W) (isHomogeneous_addSubMap W) (P.sym2x Q)
  have hlo := logHeight_eval_map_ge (M := 2) (N := 2) q
    (fun ij ↦ (isHomogeneous_addSubMapCoeffRat W ij).C_mul ↑W.Δ'⁻¹) (addSubMap W)
    (x := P.sym2x Q) fun k ↦ addSubMapCoeffRat_eval_condition W (P.sym2x Q) k
  simp_rw [hmap] at hup hlo; rw [← hlog_eq] at hup hlo; norm_num at hup hlo
  have hadd := abs_sub_le_finrank_mul_max (Nat.cast_nonneg _) hup hlo
  dsimp only [addSubMapRatConst]; grind only [= abs.eq_1, = max_def]

section AbsCanonicalHeightAPI

variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- **Absolute naïve height** of a point on $W/\mathbb{Q}$ over $\Omega$, defined as
`absLogHeight₁ P.xCoord`. -/
@[expose] noncomputable def absNaiveHeight {W : WeierstrassCurve ℚ}
    (P : (W.baseChange Ω).toAffine.Point) : ℝ := absLogHeight₁ P.xCoord

/-- Definitional formula for `absNaiveHeight`. -/
theorem absNaiveHeight_def {W : WeierstrassCurve ℚ} (P : (W.baseChange Ω).toAffine.Point) :
    absNaiveHeight P = absLogHeight₁ P.xCoord := rfl

@[simp] theorem absNaiveHeight_zero (W : WeierstrassCurve ℚ) :
    absNaiveHeight (0 : (W.baseChange Ω).toAffine.Point) = 0 := by simp [absNaiveHeight]

@[simp] theorem absNaiveHeight_some {W : WeierstrassCurve ℚ} {x y : Ω}
    (h : (W.baseChange Ω).toAffine.Nonsingular x y) :
    absNaiveHeight (.some x y h : (W.baseChange Ω).toAffine.Point) = absLogHeight₁ x := by
  rw [absNaiveHeight, Affine.Point.xCoord_some]

@[simp] theorem absNaiveHeight_neg {W : WeierstrassCurve ℚ} (P : (W.baseChange Ω).toAffine.Point) :
    absNaiveHeight (-P) = absNaiveHeight P := by simp [absNaiveHeight]

/-- The absolute naïve height is non-negative. -/
theorem absNaiveHeight_nonneg {W : WeierstrassCurve ℚ} (P : (W.baseChange Ω).toAffine.Point) :
    0 ≤ absNaiveHeight P := zero_le_absLogHeight₁ _

@[simp] theorem absNaiveHeight_map {W : WeierstrassCurve ℚ} {F : Type*} [Field F] [CharZero F]
    [DecidableEq F] [DecidableEq Ω] (f : F →ₐ[ℚ] Ω) (P : (W.baseChange F).toAffine.Point) :
    absNaiveHeight (Affine.Point.map f P) = absNaiveHeight P := by
  cases P
  · rw [← Affine.Point.zero_def, map_zero, absNaiveHeight_zero, absNaiveHeight_zero]
  · rw [Affine.Point.map_some, absNaiveHeight_some, absNaiveHeight_some]
    exact absLogHeight₁_map (f : F →+* Ω) _

/-- Over a number field $K$, `absNaiveHeight` equals `P.naiveHeight / [K : ℚ]`. -/
theorem absNaiveHeight_eq_naiveHeight_div {W : WeierstrassCurve ℚ} {K : Type*} [Field K]
    [NumberField K] (P : (W.baseChange K).toAffine.Point) :
    absNaiveHeight P = P.naiveHeight / finrank ℚ K := by
  cases P
  · rw [← Affine.Point.zero_def, absNaiveHeight_zero, Affine.Point.naiveHeight_zero, zero_div]
  · rw [absNaiveHeight_some, absLogHeight₁_eq_div, Affine.Point.naiveHeight_eq_logHeight₁,
      Affine.Point.xRep_some, Matrix.cons_val_zero]

/-- **Absolute Néron--Tate canonical height** on $(W/\mathbb{Q})(\Omega)$:
$\hat{h}(P) = \lim_{n \to \infty} h_{\mathrm{abs}}(2^n P) / 4^n$. -/
@[expose] noncomputable def absCanonicalHeight {W : WeierstrassCurve ℚ} [DecidableEq Ω]
    (P : (W.baseChange Ω).toAffine.Point) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ ↦ absNaiveHeight ((2 ^ n) • P) / 4 ^ n

/-- Definitional formula for `absCanonicalHeight`. -/
theorem absCanonicalHeight_def {W : WeierstrassCurve ℚ} [DecidableEq Ω]
    (P : (W.baseChange Ω).toAffine.Point) :
    absCanonicalHeight P =
      Filter.limUnder Filter.atTop fun n : ℕ ↦ absNaiveHeight ((2 ^ n) • P) / 4 ^ n := rfl

@[simp] theorem absCanonicalHeight_zero (W : WeierstrassCurve ℚ) [DecidableEq Ω] :
    absCanonicalHeight (0 : (W.baseChange Ω).toAffine.Point) = 0 := by
  simpa [absCanonicalHeight] using tendsto_const_nhds.limUnder_eq

@[simp] theorem absCanonicalHeight_neg {W : WeierstrassCurve ℚ} [DecidableEq Ω]
    (P : (W.baseChange Ω).toAffine.Point) : absCanonicalHeight (-P) = absCanonicalHeight P := by
  simp only [absCanonicalHeight, smul_neg, absNaiveHeight_neg]

@[simp] theorem absCanonicalHeight_map {W : WeierstrassCurve ℚ} {F : Type*} [Field F] [CharZero F]
    [DecidableEq F] [DecidableEq Ω] (f : F →ₐ[ℚ] Ω) (P : (W.baseChange F).toAffine.Point) :
    absCanonicalHeight (Affine.Point.map f P) = absCanonicalHeight P := by
  simp only [absCanonicalHeight, ← map_nsmul, absNaiveHeight_map]

/-- Over a number field $K$, `absCanonicalHeight` agrees with `Point.canonicalHeight / [K : ℚ]`. -/
theorem absCanonicalHeight_eq_canonicalHeight_div {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {K : Type*} [Field K] [NumberField K] [DecidableEq K] (P : (W.baseChange K).toAffine.Point) :
    absCanonicalHeight P = P.canonicalHeight / finrank ℚ K := by
  rw [show absCanonicalHeight P = Filter.limUnder Filter.atTop
      (fun n : ℕ ↦ (((2 ^ n) • P).naiveHeight / 4 ^ n) / finrank ℚ K) from by
    simp only [absCanonicalHeight, absNaiveHeight_eq_naiveHeight_div, div_right_comm]]
  exact (P.tendsto_naiveHeight_two_pow_nsmul_div_four_pow.div_const _).limUnder_eq

private lemma isAlgebraic_xCoord_zero {W : WeierstrassCurve ℚ} :
    IsAlgebraic ℚ (0 : (W.baseChange Ω).toAffine.Point).xCoord := by
  rw [Affine.Point.xCoord_zero]; exact isAlgebraic_zero

private lemma isAlgebraic_y_of_x {W : WeierstrassCurve ℚ} {x y : Ω}
    (h : (W.baseChange Ω).toAffine.Nonsingular x y) (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ y := by
  have hxi := hx.isIntegral
  have ha : ∀ c : ℚ, _root_.IsIntegral ℚ (algebraMap ℚ Ω c) := fun _ ↦ _root_.isIntegral_algebraMap
  let c₁ : Ω := (W.baseChange Ω).a₁ * x + (W.baseChange Ω).a₃
  let c₀ : Ω :=
    -(x ^ 3 + (W.baseChange Ω).a₂ * x ^ 2 + (W.baseChange Ω).a₄ * x + (W.baseChange Ω).a₆)
  let R : Subalgebra ℚ Ω := Algebra.adjoin ℚ {c₁, c₀}
  have : _root_.Algebra.IsIntegral ℚ R := _root_.Algebra.IsIntegral.adjoin fun z hz ↦ by
    rcases hz with rfl | rfl
    · exact ((ha _).mul hxi).add (ha _)
    · exact ((((hxi.pow 3).add ((ha _).mul (hxi.pow 2))).add ((ha _).mul hxi)).add (ha _)).neg
  let poly : Polynomial R := Polynomial.X ^ 2 + (Polynomial.C ⟨c₁, Algebra.subset_adjoin
    (by simp)⟩ * Polynomial.X + Polynomial.C ⟨c₀, Algebra.subset_adjoin (by simp)⟩)
  refine (_root_.isIntegral_trans y ⟨poly, Polynomial.monic_X_pow_add ((Polynomial.degree_add_le _ _
    ).trans_lt (max_lt ((Polynomial.degree_C_mul_X_le _).trans_lt (by decide))
      (Polynomial.degree_C_le.trans_lt (by decide)))), by
    simp only [poly, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change y ^ 2 + (c₁ * y + c₀) = 0
    linear_combination (Affine.equation_iff x y).mp h.1⟩).isAlgebraic

private lemma exists_numberField_lift_pair (W : WeierstrassCurve ℚ) [DecidableEq Ω]
    {P Q : (W.baseChange Ω).toAffine.Point}
    (hP : IsAlgebraic ℚ P.xCoord) (hQ : IsAlgebraic ℚ Q.xCoord) :
    ∃ (K : IntermediateField ℚ Ω) (_ : NumberField K) (_ : DecidableEq K)
      (PK QK : (W.baseChange K).toAffine.Point),
      Affine.Point.map K.val PK = P ∧ Affine.Point.map K.val QK = Q := by
  have hy : ∀ R : (W.baseChange Ω).toAffine.Point, IsAlgebraic ℚ R.xCoord →
      IsAlgebraic ℚ R.yCoord := fun R hR ↦ by
    rcases R with _ | ⟨x, y, h⟩
    · change IsAlgebraic ℚ (0 : (W.baseChange Ω).toAffine.Point).yCoord
      rw [Affine.Point.yCoord_zero]; exact isAlgebraic_zero
    · rw [Affine.Point.yCoord_some]; exact isAlgebraic_y_of_x h (by simpa using hR)
  have hyP := hy P hP; have hyQ := hy Q hQ
  obtain ⟨K, hNF, z, hz⟩ := TauCeti.exists_numberField_comp
    (x := ![P.xCoord, P.yCoord, Q.xCoord, Q.yCoord]) fun i ↦ by fin_cases i <;> assumption
  classical
  have liftPt : ∀ (R : (W.baseChange Ω).toAffine.Point) (a b : K), (a : Ω) = R.xCoord →
      (b : Ω) = R.yCoord →
      ∃ RK : (W.baseChange K).toAffine.Point, Affine.Point.map K.val RK = R := by
    rintro (_ | ⟨x, y, h⟩) a b ha hb
    · exact ⟨0, rfl⟩
    · have ha' : (a : Ω) = x := by simpa using ha
      have hb' : (b : Ω) = y := by simpa using hb
      have hK : (W.baseChange K).toAffine.Nonsingular a b := by
        rw [Affine.nonsingular_iff'] at h ⊢
        refine ⟨(Affine.equation_iff a b).mpr (K.val.injective ?_), ?_⟩
        · simpa [baseChange, ha', hb'] using (Affine.equation_iff x y).mp h.1
        · have hxy := h.2; rw [← ha', ← hb'] at hxy
          refine hxy.elim (fun hx ↦ Or.inl fun h0 ↦ hx ?_) (fun hy ↦ Or.inr fun h0 ↦ hy ?_) <;>
            · have h0' := congrArg K.val h0; simpa [baseChange, ← map_ofNat K.val] using h0'
      exact ⟨.some a b hK, by rw [Affine.Point.map_some]; simp [ha', hb']⟩
  obtain ⟨PK, hPK⟩ := liftPt P (z 0) (z 1) (congrFun hz 0) (congrFun hz 1)
  obtain ⟨QK, hQK⟩ := liftPt Q (z 2) (z 3) (congrFun hz 2) (congrFun hz 3)
  exact ⟨K, hNF, inferInstance, PK, QK, hPK, hQK⟩

/-- On algebraic points over a characteristic-zero field, `absCanonicalHeight` is non-negative. -/
theorem absCanonicalHeight_nonneg {W : WeierstrassCurve ℚ} [W.IsElliptic] [DecidableEq Ω]
    {P : (W.baseChange Ω).toAffine.Point} (hP : IsAlgebraic ℚ P.xCoord) :
    0 ≤ absCanonicalHeight P := by
  obtain ⟨K, _, _, PK, _, rfl, _⟩ := exists_numberField_lift_pair W hP isAlgebraic_xCoord_zero
  rw [absCanonicalHeight_map, absCanonicalHeight_eq_canonicalHeight_div]
  exact div_nonneg PK.canonicalHeight_nonneg (Nat.cast_nonneg _)

/-- **Uniform curve-only bound between absolute canonical and naïve heights**: for every elliptic
curve $W/\mathbb{Q}$, there exists $D \ge 0$ depending only on $W$ (independent of $\Omega$ and
number-field degree) with $\lvert\hat{h}(P) - h_{\mathrm{abs}}(P)\rvert \le D$ for all algebraic
points $P \in W(\Omega)$. -/
theorem abs_absCanonicalHeight_sub_absNaiveHeight_le (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {Ω : Type*} [Field Ω] [CharZero Ω] [DecidableEq Ω]
      (P : (W.baseChange Ω).toAffine.Point),
      IsAlgebraic ℚ P.xCoord → |absCanonicalHeight P - absNaiveHeight P| ≤ D := by
  refine ⟨addSubMapRatConst W / 3, ?_, fun {Ω} _ _ _ P hP ↦ ?_⟩
  · have h0 := uniform_approx_parallelogram_law W (K := ℚ) 0 0
    simp only [add_zero, sub_zero, mul_zero, Affine.Point.naiveHeight_zero, abs_zero,
      finrank_self, Nat.cast_one, one_mul] at h0
    linarith [h0]
  · obtain ⟨K, _, _, PK, _, rfl, _⟩ := exists_numberField_lift_pair W hP isAlgebraic_xCoord_zero
    rw [absCanonicalHeight_map, absNaiveHeight_map, absCanonicalHeight_eq_canonicalHeight_div,
      absNaiveHeight_eq_naiveHeight_div]
    have hd_pos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
    have hdist : ∀ n : ℕ, dist (((2 ^ n) • PK).naiveHeight / finrank ℚ K / 4 ^ n)
        (((2 ^ (n + 1)) • PK).naiveHeight / finrank ℚ K / 4 ^ (n + 1)) ≤
        addSubMapRatConst W / 4 * (1 / 4) ^ n := fun n ↦ by
      have key : (2 ^ (n + 1) : ℕ) • PK = 2 • ((2 ^ n : ℕ) • PK) := by rw [smul_smul]; congr 1; ring
      have hpar := uniform_approx_parallelogram_law W ((2 ^ n : ℕ) • PK) ((2 ^ n : ℕ) • PK)
      rw [sub_self, Affine.Point.naiveHeight_zero, add_zero, ← two_nsmul, ← key, abs_sub_comm,
        show 2 * (((2 ^ n : ℕ) • PK).naiveHeight + ((2 ^ n : ℕ) • PK).naiveHeight) =
          4 * ((2 ^ n : ℕ) • PK).naiveHeight by ring] at hpar
      rw [Real.dist_eq, show ((2 ^ n : ℕ) • PK).naiveHeight / finrank ℚ K / 4 ^ n -
          ((2 ^ (n + 1)) • PK).naiveHeight / finrank ℚ K / 4 ^ (n + 1) =
          (4 * ((2 ^ n : ℕ) • PK).naiveHeight - ((2 ^ (n + 1)) • PK).naiveHeight) /
            (finrank ℚ K * 4 ^ (n + 1)) by field_simp [pow_succ]; ring,
        abs_div, abs_of_pos (mul_pos hd_pos (by positivity)),
        div_le_iff₀ (mul_pos hd_pos (by positivity))]
      have h1 : ((1 : ℝ) / 4) ^ n * 4 ^ n = 1 := by rw [← mul_pow]; norm_num
      have h2 : addSubMapRatConst W / 4 * (1 / 4 : ℝ) ^ n * (finrank ℚ K * 4 ^ (n + 1)) =
          finrank ℚ K * addSubMapRatConst W := by
        linear_combination (finrank ℚ K * addSubMapRatConst W) * h1
      linarith
    have hd := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (addSubMapRatConst W / 4) (by norm_num)
      hdist (by simpa only [div_right_comm] using
        PK.tendsto_naiveHeight_two_pow_nsmul_div_four_pow.div_const (finrank ℚ K : ℝ))
    simp only [Real.dist_eq, pow_zero, one_nsmul, div_one, abs_sub_comm] at hd
    exact hd.trans_eq (by ring)

/-- On algebraic points over a characteristic-zero field, `absCanonicalHeight` satisfies the
parallelogram law. -/
theorem absCanonicalHeight_parallelogram_law {W : WeierstrassCurve ℚ} [W.IsElliptic] [DecidableEq Ω]
    {P Q : (W.baseChange Ω).toAffine.Point}
    (hP : IsAlgebraic ℚ P.xCoord) (hQ : IsAlgebraic ℚ Q.xCoord) :
    absCanonicalHeight (P + Q) + absCanonicalHeight (P - Q) =
      2 * (absCanonicalHeight P + absCanonicalHeight Q) := by
  obtain ⟨K, _, _, PK, QK, rfl, rfl⟩ := exists_numberField_lift_pair W hP hQ
  rw [← map_add, ← map_sub]
  simp only [absCanonicalHeight_map, absCanonicalHeight_eq_canonicalHeight_div]
  rw [← add_div, ← add_div, mul_div_assoc', PK.canonicalHeight_parallelogram_law QK]

/-- On algebraic points, `absCanonicalHeight` scales quadratically under `ℤ`-multiplication. -/
theorem absCanonicalHeight_zsmul {W : WeierstrassCurve ℚ} [W.IsElliptic] [DecidableEq Ω]
    (n : ℤ) {P : (W.baseChange Ω).toAffine.Point} (hP : IsAlgebraic ℚ P.xCoord) :
    absCanonicalHeight (n • P) = (n : ℝ) ^ 2 * absCanonicalHeight P := by
  obtain ⟨K, _, _, PK, _, rfl, _⟩ := exists_numberField_lift_pair W hP isAlgebraic_xCoord_zero
  rw [← map_zsmul]; simp only [absCanonicalHeight_map, absCanonicalHeight_eq_canonicalHeight_div,
    Affine.Point.canonicalHeight_zsmul, mul_div_assoc']

/-- On algebraic points, `absCanonicalHeight` scales quadratically under `ℕ`-multiplication. -/
theorem absCanonicalHeight_nsmul {W : WeierstrassCurve ℚ} [W.IsElliptic] [DecidableEq Ω]
    (n : ℕ) {P : (W.baseChange Ω).toAffine.Point} (hP : IsAlgebraic ℚ P.xCoord) :
    absCanonicalHeight (n • P) = (n : ℝ) ^ 2 * absCanonicalHeight P := by
  rw [← natCast_zsmul, absCanonicalHeight_zsmul (n : ℤ) hP]; push_cast; rfl

/-- Over any characteristic-zero field, an algebraic point on $W/\mathbb{Q}$ has absolute
canonical height $0$ if and only if it is a torsion point. -/
theorem absCanonicalHeight_eq_zero_iff_isOfFinAddOrder {W : WeierstrassCurve ℚ} [W.IsElliptic]
    [DecidableEq Ω] {P : (W.baseChange Ω).toAffine.Point} (hP : IsAlgebraic ℚ P.xCoord) :
    absCanonicalHeight P = 0 ↔ IsOfFinAddOrder P := by
  obtain ⟨K, _, _, PK, _, rfl, _⟩ := exists_numberField_lift_pair W hP isAlgebraic_xCoord_zero
  rw [absCanonicalHeight_map, absCanonicalHeight_eq_canonicalHeight_div, div_eq_zero_iff,
    or_iff_left (Nat.cast_ne_zero.mpr finrank_pos.ne'),
    Affine.Point.canonicalHeight_eq_zero_iff_isOfFinAddOrder,
    isOfFinAddOrder_iff_nsmul_eq_zero, isOfFinAddOrder_iff_nsmul_eq_zero]
  exact ⟨fun ⟨n, hn, h0⟩ ↦ ⟨n, hn, by rw [← map_nsmul, h0, map_zero]⟩,
    fun ⟨n, hn, h0⟩ ↦ ⟨n, hn, Affine.Point.map_injective K.val (by simpa [map_nsmul] using h0)⟩⟩

/-- **Bounded-degree Northcott theorem for the absolute canonical height**: over any
characteristic-zero field $\Omega$, for any $d \in \mathbb{N}$ and $B \in \mathbb{R}$, there are
only finitely many algebraic points $P \in W(\Omega)$ with $\deg_{\mathbb{Q}}(x(P)) \le d$ and
$\hat{h}(P) \le B$. -/
theorem finite_setOf_absCanonicalHeight_le (W : WeierstrassCurve ℚ) [W.IsElliptic] [DecidableEq Ω]
    (d : ℕ) (B : ℝ) :
    {P : (W.baseChange Ω).toAffine.Point |
      IsAlgebraic ℚ P.xCoord ∧ (minpoly ℚ P.xCoord).natDegree ≤ d ∧
        absCanonicalHeight P ≤ B}.Finite := by
  obtain ⟨D, _, hD⟩ := abs_absCanonicalHeight_sub_absNaiveHeight_le W
  have hfib : ∀ x : Ω, {P : (W.baseChange Ω).toAffine.Point | P.xCoord = x}.Finite := fun x ↦ by
    by_cases hne : ∃ P₀ : (W.baseChange Ω).toAffine.Point, P₀ ≠ 0 ∧ P₀.xCoord = x
    · obtain ⟨P₀, hP0, hx0⟩ := hne
      refine (Set.Finite.insert (0 : (W.baseChange Ω).toAffine.Point)
        (Set.Finite.insert P₀ (Set.finite_singleton (-P₀)))).subset fun P hPx ↦ ?_
      rcases P with _ | ⟨px, py, hp⟩; · exact Or.inl rfl
      rcases P₀ with _ | ⟨p0x, p0y, hp0⟩; · exact absurd rfl hP0
      exact (Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep (by
        simp [(by simpa using hPx : px = x).trans (by simpa using hx0 : p0x = x).symm])).elim
        (fun h ↦ Or.inr (Or.inl h)) fun h ↦ Or.inr (Or.inr h)
    · push Not at hne
      exact (Set.finite_singleton (0 : (W.baseChange Ω).toAffine.Point)).subset fun P hPx ↦
        by_contra fun hP ↦ hne P hP hPx
  refine ((TauCeti.finite_setOf_absMulHeight₁_le (F := Ω) d (Real.exp (B + D))).biUnion
    fun x _ ↦ hfib x).subset fun P ⟨hx, hdeg, hB⟩ ↦ Set.mem_biUnion ⟨hx, hdeg, ?_⟩ rfl
  have hn : absNaiveHeight P ≤ B + D := by linarith [(abs_le.mp (hD P hx)).1]
  rwa [absNaiveHeight_def, absLogHeight₁,
    Real.log_le_iff_le_exp (zero_lt_one.trans_le (one_le_absMulHeight₁ _))] at hn

section IsAlgebraicBase

variable [Algebra.IsAlgebraic ℚ Ω]

/-- Over an algebraic extension of $\mathbb{Q}$ (such as $\overline{\mathbb{Q}}$),
`absCanonicalHeight P = 0` holds if and only if `P` is a torsion point. -/
theorem absCanonicalHeight_eq_zero_iff_isOfFinAddOrder_of_isAlgebraic {W : WeierstrassCurve ℚ}
    [W.IsElliptic] [DecidableEq Ω] (P : (W.baseChange Ω).toAffine.Point) :
    absCanonicalHeight P = 0 ↔ IsOfFinAddOrder P :=
  absCanonicalHeight_eq_zero_iff_isOfFinAddOrder (Algebra.IsAlgebraic.isAlgebraic P.xCoord)

/-- Over an algebraic extension of $\mathbb{Q}$ (such as $\overline{\mathbb{Q}}$), there are
only finitely many points $P \in W(\Omega)$ with $\deg_{\mathbb{Q}}(x(P)) \le d$ and
$\hat{h}(P) \le B$. -/
theorem finite_setOf_absCanonicalHeight_le_of_isAlgebraic (W : WeierstrassCurve ℚ) [W.IsElliptic]
    [DecidableEq Ω] (d : ℕ) (B : ℝ) :
    {P : (W.baseChange Ω).toAffine.Point |
      (minpoly ℚ P.xCoord).natDegree ≤ d ∧ absCanonicalHeight P ≤ B}.Finite :=
  (finite_setOf_absCanonicalHeight_le W d B).subset
    fun P ⟨hdeg, hB⟩ ↦ ⟨Algebra.IsAlgebraic.isAlgebraic P.xCoord, hdeg, hB⟩

end IsAlgebraicBase

end AbsCanonicalHeightAPI

end AbsCanonicalHeight

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Concrete positive and negative rational torsion witnesses for Mordell curves $y^2 = x^3 + d$
with torsion cardinalities $6$, $1$, $2$, and $3$ (both $x = 0$ and $x \ne 0$). -/
theorem jZero_rat_torsion_witnesses :
    Nat.card (AddCommGroup.torsion (shortCurve 0 (1 : ℚ)).toAffine.Point) = 6 ∧
    Nat.card (AddCommGroup.torsion (shortCurve 0 (2 : ℚ)).toAffine.Point) = 1 ∧
    Nat.card (AddCommGroup.torsion (shortCurve 0 (8 : ℚ)).toAffine.Point) = 2 ∧
    (∃ h : (shortCurve 0 (-432 : ℚ)).toAffine.Nonsingular 12 36,
      addOrderOf (Affine.Point.some 12 36 h) = 3) ∧
    (∃ h : (shortCurve 0 (4 : ℚ)).toAffine.Nonsingular 0 2,
      addOrderOf (Affine.Point.some 0 2 h) = 3) := by
  have hns : (shortCurve 0 (-432 : ℚ)).toAffine.Nonsingular 12 36 := by
    rw [Affine.nonsingular_iff', shortCurve_equation_iff]; exact ⟨by norm_num, Or.inr (by simp)⟩
  refine ⟨(shortCurve_zero_left_rat_natCard_torsion_eq_six_iff one_ne_zero).mpr ⟨1, by norm_num⟩,
    (shortCurve_zero_left_rat_natCard_torsion_eq_one_iff (by norm_num)).mpr
      ⟨fun ⟨r, hr⟩ ↦ rat_pow_ne_two (n := 3) (by decide) r hr.symm,
       fun ⟨r, hr⟩ ↦ rat_pow_ne_two (n := 2) (by decide) r hr.symm,
       fun ⟨m, hm⟩ ↦ by nlinarith [sq_nonneg (m ^ 3)]⟩,
    (shortCurve_zero_left_rat_natCard_torsion_eq_two_iff (by norm_num)).mpr
      ⟨⟨2, by norm_num⟩, fun ⟨c, hc⟩ ↦ rat_pow_ne_two (n := 2) (by decide) (c / 2) (by linarith)⟩,
    ⟨hns, (shortCurve_zero_left_addOrderOf_eq_three_iff (by norm_num) _).mpr
      ⟨12, 36, hns, rfl, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩,
    shortCurve_zero_left_addOrderOf_zero_of_sq (by norm_num : (2 : ℚ) ≠ 0)⟩

/-- Concrete witnesses for supersingular point counts over $\mathbb{F}_5$, unbounded torsion
orders over $\mathbb{C}$, and zero vs. positive absolute canonical heights on rational points. -/
theorem jZero_supersingular_and_height_witnesses :
    Nat.card (shortCurve 0 (1 : ZMod 5)).toAffine.Point = 6 ∧
    (∃ P : (shortCurve 0 (1 : ℂ)).toAffine.Point, addOrderOf P = 7) ∧
    (∃ h₁ : ((shortCurve 0 (1 : ℚ)).baseChange ℚ).toAffine.Nonsingular 2 3,
      absCanonicalHeight (Affine.Point.some 2 3 h₁) = 0) ∧
    (∃ h₂ : ((shortCurve 0 (2 : ℚ)).baseChange ℚ).toAffine.Nonsingular (-1) 1,
      0 < absCanonicalHeight (Affine.Point.some (-1) 1 h₂)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : (shortCurve 0 (1 : ℂ)).IsElliptic := shortCurve_zero_left_isElliptic one_ne_zero
  have : (shortCurve 0 (1 : ℚ)).IsElliptic := shortCurve_zero_left_isElliptic one_ne_zero
  have : (shortCurve 0 (2 : ℚ)).IsElliptic := shortCurve_zero_left_isElliptic (by norm_num)
  have mkNs : ∀ d x y : ℚ, y ^ 2 = x ^ 3 + d → y ≠ 0 →
      (shortCurve 0 d).toAffine.Nonsingular x y := fun d x y heq hy ↦ by
    rw [Affine.nonsingular_iff', shortCurve_equation_iff]
    exact ⟨by linear_combination heq, Or.inr (by simp [hy])⟩
  have hns1' := mkNs 1 2 3 (by norm_num) (by norm_num)
  have hns2' := mkNs 2 (-1) 1 (by norm_num) (by norm_num)
  refine ⟨natCard_shortCurve_zero_left_zmod (p := 5) (by decide) (by decide) one_ne_zero,
    exists_addOrderOf_eq_of_isAlgClosed_charZero (shortCurve 0 (1 : ℂ)) (by decide),
    ⟨by simpa [baseChange_shortCurve] using hns1', ?_⟩,
    ⟨by simpa [baseChange_shortCurve] using hns2', ?_⟩⟩
  · obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
      ((shortCurve_zero_one_rat_torsion_mem_iff _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hns1', rfl⟩))))))
    rw [absCanonicalHeight_eq_zero_iff_isOfFinAddOrder (Algebra.IsAlgebraic.isAlgebraic _),
      isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨n, hn, by
      rw [← Affine.Point.equivBaseChangeSelf_some (shortCurve 0 (1 : ℚ)).toAffine hns1',
        ← map_nsmul, h0, map_zero]⟩
  · refine lt_of_le_of_ne (absCanonicalHeight_nonneg (Algebra.IsAlgebraic.isAlgebraic _))
      fun h0 ↦ ?_
    obtain ⟨n, hn, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
      ((absCanonicalHeight_eq_zero_iff_isOfFinAddOrder
        (Algebra.IsAlgebraic.isAlgebraic _)).mp h0.symm)
    have hfin' : IsOfFinAddOrder (Affine.Point.some (-1) 1 hns2') :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn,
        (Affine.Point.equivBaseChangeSelf (shortCurve 0 (2 : ℚ)).toAffine).injective (by
          rw [map_nsmul, map_zero, Affine.Point.equivBaseChangeSelf_some]; simpa using hn0)⟩
    have : Subsingleton (AddCommGroup.torsion (shortCurve 0 (2 : ℚ)).toAffine.Point) :=
      (Nat.card_eq_one_iff_unique.mp jZero_rat_torsion_witnesses.2.1).1
    exact Affine.Point.some_ne_zero hns2' (congrArg Subtype.val (Subsingleton.elim (⟨_, hfin'⟩ :
      AddCommGroup.torsion (shortCurve 0 (2 : ℚ)).toAffine.Point) 0))

end Witnesses

end WeierstrassCurve

end
