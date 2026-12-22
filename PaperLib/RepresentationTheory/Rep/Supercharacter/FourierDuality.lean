module

public import PaperLib.RepresentationTheory.Rep.Supercharacter.SchurRing

import Mathlib.Data.ZMod.Aut
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Discrete Fourier Equivalence, Pontryagin Annihilators, and Dual Cyclic Theories

This module constructs unit-multiplier automorphisms, subgroup/quotient `ZMod` identifications,
discrete Fourier `ℂ`-algebra equivalence, Pontryagin annihilators, and the Fourier dual
supercharacter theory `dualTheory 𝒯` on `C_n = Multiplicative (ZMod n)`:

1. **Unit multipliers and discrete Fourier equivalence**: `zmodMulAutHom n` embeds `(ZMod n)ˣ`
   bijectively onto `MulAut C_n`; `zmodSubgroupMulEquiv` and `zmodQuotientMulEquiv` identify
   `zmodSubgroup n d` and `C_n ⧸ zmodSubgroup n (n / d)` with `Multiplicative (ZMod d)`; and for
   any primitive `n`-th root of unity `ζ ∈ ℂ`, `zmodFourierAlgEquiv hζ` is the `ℂ`-algebra
   isomorphism `MonoidAlgebra ℂ C_n ≃ₐ[ℂ] (ZMod n → ℂ)` with explicit `1 / n`
   character-orthogonality inverse.
2. **Pontryagin annihilator and Fourier dual theory**: `zmodAnnihilator` is the Pontryagin
   annihilator anti-involution on `Subgroup C_n`, and `dualTheory 𝒯` is the Fourier dual
   supercharacter theory on `C_n`, satisfying involutivity (`dualTheory_dualTheory`), equal
   superclass count (`card_dualTheory_superclasses`), supernormality duality
   (`isSupernormal_dualTheory_iff`), and extremal invariance (`dualTheory_maximal`).

## Main declarations

All declarations below reside in `PaperLib.RepresentationTheory.Rep.Supercharacter`:

* `zmodMulAutHom`, `zmodSubgroupMulEquiv`, `zmodQuotientMulEquiv`, `zmodFourierAlgEquiv`,
  `zmodAnnihilator`, `dualTheory`.
* `same_dualTheory_superclass_iff`, `dualTheory_dualTheory`, `card_dualTheory_superclasses`,
  `isSupernormal_dualTheory_iff`, `dualTheory_maximal`.

## References

* H. Wielandt, *Finite Permutation Groups*, Academic Press, 1964, §23.
* K. H. Leung and S. H. Man, *On Schur rings over cyclic groups, II*, J. Algebra **183** (1996),
  273--285; *On Schur rings over cyclic groups*, Israel J. Math. **106** (1998), 251--267.
* A. O. F. Hendrickson, *Supercharacter theory constructions corresponding to Schur ring products*,
  Comm. Algebra **40** (2012), 4420--4438.
-/

public section

open scoped Pointwise
open TauCeti

namespace PaperLib.RepresentationTheory.Rep.Supercharacter

/-! ### 1. Unit Multipliers, Subgroup/Quotient Isomorphisms, and Discrete Fourier Equivalence -/

/-- Canonical homomorphism `(ZMod n)ˣ →* MulAut (Multiplicative (ZMod n))` sending a unit `u` to
multiplication by `(u : ZMod n)` in additive coordinates. -/
def zmodMulAutHom (n : ℕ) : (ZMod n)ˣ →* MulAut (Multiplicative (ZMod n)) where
  toFun u :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((u : ZMod n) * Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd ((↑u⁻¹ : ZMod n) * Multiplicative.toAdd x)
      left_inv := fun x ↦ by simp [← mul_assoc]
      right_inv := fun x ↦ by simp [← mul_assoc]
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd ((u : ZMod n) * (Multiplicative.toAdd x +
            Multiplicative.toAdd y)) = _
        rw [mul_add, ofAdd_add] }
  map_one' := by ext x; simp
  map_mul' u v := by
    ext x
    change Multiplicative.ofAdd (((u : ZMod n) * (v : ZMod n)) * Multiplicative.toAdd x) =
      Multiplicative.ofAdd ((u : ZMod n) * ((v : ZMod n) * Multiplicative.toAdd x))
    rw [mul_assoc]

@[simp]
theorem zmodMulAutHom_apply (n : ℕ) (u : (ZMod n)ˣ) (a : ZMod n) :
    zmodMulAutHom n u (Multiplicative.ofAdd a) = Multiplicative.ofAdd ((u : ZMod n) * a) := by
  rfl

theorem zmodMulAutHom_eq_pow {n : ℕ} [NeZero n] (u : (ZMod n)ˣ)
    (x : Multiplicative (ZMod n)) :
    zmodMulAutHom n u x = x ^ (u : ZMod n).val := by
  have hx : x = Multiplicative.ofAdd (Multiplicative.toAdd x) := (ofAdd_toAdd x).symm
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [zmodMulAutHom_apply, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

theorem image_zmodMulAutHom_mul (n : ℕ) (u v : (ZMod n)ˣ)
    (S : Set (Multiplicative (ZMod n))) :
    zmodMulAutHom n (u * v) '' S = zmodMulAutHom n u '' (zmodMulAutHom n v '' S) := by
  rw [map_mul, MulAut.mul_def]
  exact Set.image_comp (zmodMulAutHom n u) (zmodMulAutHom n v) S

theorem image_zmodMulAutHom_one (n : ℕ) (S : Set (Multiplicative (ZMod n))) :
    zmodMulAutHom n 1 '' S = S := by
  rw [map_one]; exact Set.image_id S

/-- Every multiplicative automorphism of `Multiplicative (ZMod n)` arises from a unit in
`(ZMod n)ˣ` via `zmodMulAutHom n`. -/
theorem zmodMulAutHom_surjective (n : ℕ) : Function.Surjective (zmodMulAutHom n) := by
  intro φ
  let ψ : AddAut (ZMod n) :=
    { toFun := fun a ↦ Multiplicative.toAdd (φ (Multiplicative.ofAdd a))
      invFun := fun a ↦ Multiplicative.toAdd (φ.symm (Multiplicative.ofAdd a))
      left_inv := fun a ↦ by simp
      right_inv := fun a ↦ by simp
      map_add' := fun a b ↦ by simp [ofAdd_add, map_mul] }
  let u : (ZMod n)ˣ := Additive.toMul (ZMod.AddAutEquivUnits n ψ)
  refine ⟨u, ?_⟩
  ext x
  have hψ := DFunLike.congr_fun ((ZMod.AddAutEquivUnits n).symm_apply_apply ψ)
    (Multiplicative.toAdd x)
  change (u : ZMod n) * Multiplicative.toAdd x = Multiplicative.toAdd (φ x) at hψ
  have hEq : zmodMulAutHom n u x = Multiplicative.ofAdd (Multiplicative.toAdd (φ x)) := by
    conv_lhs => rw [← ofAdd_toAdd x, zmodMulAutHom_apply]
    exact congrArg Multiplicative.ofAdd hψ
  simpa using hEq

theorem zmodMulAutHom_injective (n : ℕ) : Function.Injective (zmodMulAutHom n) := by
  intro u v huv
  have h1 := DFunLike.congr_fun huv (Multiplicative.ofAdd 1)
  simp only [zmodMulAutHom_apply, mul_one] at h1
  exact Units.ext (Multiplicative.ofAdd.injective h1)

/-- Canonical isomorphism `Multiplicative (ZMod d) ≃* zmodSubgroup n d` for `d ∣ n` (`n > 0`),
sending `ofAdd y` to `ofAdd (y.val * (n / d))`. -/
def zmodSubgroupMulEquiv {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    Multiplicative (ZMod d) ≃* zmodSubgroup n d := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne n (zero_dvd_iff.mp (h0 ▸ hd))
  let q := n / d
  have hq : n = d * q := (Nat.mul_div_cancel' hd).symm
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne n (by rw [h0, mul_zero] at hq; exact hq)
  have : NeZero d := ⟨hd0.ne'⟩
  have hnd : n / d = q := rfl
  refine
    { toFun := fun y ↦
        ⟨Multiplicative.ofAdd (((Multiplicative.toAdd y).val * (n / d) : ℕ) : ZMod n), by
          rw [mem_zmodSubgroup_ofAdd_iff hd, hnd,
            ZMod.val_natCast_of_lt (hq ▸ by nlinarith [ZMod.val_lt (Multiplicative.toAdd y)])]
          exact dvd_mul_left q _⟩
      invFun := fun x ↦
        Multiplicative.ofAdd (((Multiplicative.toAdd x.val).val / (n / d) : ℕ) : ZMod d)
      left_inv := fun y ↦ by
        simp only [hnd, toAdd_ofAdd]
        rw [ZMod.val_natCast_of_lt (hq ▸ by nlinarith [ZMod.val_lt (Multiplicative.toAdd y)]),
          Nat.mul_div_cancel _ hq0, ZMod.natCast_zmod_val, ofAdd_toAdd]
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        have hdvd :=
          (mem_zmodSubgroup_ofAdd_iff hd (Multiplicative.toAdd x)).mp (by simpa using hx)
        have hlt : (Multiplicative.toAdd x).val / (n / d) < d :=
          Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hd]; exact ZMod.val_lt _)
        simp only [toAdd_ofAdd, ZMod.val_natCast_of_lt hlt]
        change Multiplicative.ofAdd
          (((Multiplicative.toAdd x).val / (n / d) * (n / d) : ℕ) : ZMod n) = x
        rw [Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val, ofAdd_toAdd]
      map_mul' := fun y₁ y₂ ↦ by
        apply Subtype.ext
        simp only [hnd, Subgroup.coe_mul, toAdd_mul, ZMod.val_add]
        rw [← ofAdd_add]
        congr 1
        rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
        have hdiv := Nat.mod_add_div ((Multiplicative.toAdd y₁).val +
          (Multiplicative.toAdd y₂).val) d
        let k := ((Multiplicative.toAdd y₁).val + (Multiplicative.toAdd y₂).val) / d
        have hmod : (((Multiplicative.toAdd y₁).val + (Multiplicative.toAdd y₂).val) % d) * q +
            n * k = (Multiplicative.toAdd y₁).val * q + (Multiplicative.toAdd y₂).val * q := by
          calc
            (((Multiplicative.toAdd y₁).val + (Multiplicative.toAdd y₂).val) % d) * q + n * k
              = (((Multiplicative.toAdd y₁).val + (Multiplicative.toAdd y₂).val) % d +
                  d * k) * q := by rw [hq]; ring
            _ = (Multiplicative.toAdd y₁).val * q + (Multiplicative.toAdd y₂).val * q := by
                rw [hdiv]; ring
        rw [← hmod, Nat.ModEq, Nat.add_mul_mod_self_left] }

@[simp]
theorem coe_zmodSubgroupMulEquiv_apply {n d : ℕ} [NeZero n] (hd : d ∣ n) (y : ZMod d) :
    (zmodSubgroupMulEquiv hd (Multiplicative.ofAdd y) : Multiplicative (ZMod n)) =
      Multiplicative.ofAdd ((y.val * (n / d) : ℕ) : ZMod n) := by
  rfl

/-- Canonical quotient isomorphism `(Multiplicative (ZMod n) ⧸ zmodSubgroup n (n / d)) ≃*
Multiplicative (ZMod d)` for `d ∣ n` (`n > 0`), induced by `ZMod.castHom hd (ZMod d)`. -/
noncomputable def zmodQuotientMulEquiv {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    (Multiplicative (ZMod n) ⧸ zmodSubgroup n (n / d)) ≃* Multiplicative (ZMod d) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne n (zero_dvd_iff.mp (h0 ▸ hd))
  let q := n / d
  have hq : n = d * q := (Nat.mul_div_cancel' hd).symm
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne n (by rw [h0, mul_zero] at hq; exact hq)
  have : NeZero d := ⟨hd0.ne'⟩
  have hnd : n / d = q := rfl
  have hnq : n / (n / d) = d := by
    calc
      n / (n / d) = (d * q) / q := congrArg (· / q) hq
      _ = d := Nat.mul_div_cancel _ hq0
  have hqdvd : n / d ∣ n := Nat.div_dvd_of_dvd hd
  let π : Multiplicative (ZMod n) →* Multiplicative (ZMod d) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (ZMod.castHom hd (ZMod d) (Multiplicative.toAdd x))
      map_one' := by rw [toAdd_one, map_zero, ofAdd_zero]
      map_mul' := fun x y ↦ by rw [toAdd_mul, map_add, ofAdd_add] }
  have hker : ∀ x : Multiplicative (ZMod n), x ∈ zmodSubgroup n (n / d) ↔ π x = 1 := fun x ↦ by
    conv_lhs => rw [← ofAdd_toAdd x]
    rw [mem_zmodSubgroup_ofAdd_iff hqdvd, hnq]
    change d ∣ (Multiplicative.toAdd x).val ↔
      Multiplicative.ofAdd (ZMod.castHom hd (ZMod d) (Multiplicative.toAdd x)) = 1
    rw [ofAdd_eq_one]
    conv_rhs =>
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), map_natCast, ZMod.natCast_eq_zero_iff]
  refine MulEquiv.ofBijective
    (QuotientGroup.lift (zmodSubgroup n (n / d)) π fun x hx ↦ (hker x).mp hx) ⟨?_, ?_⟩
  · intro q₁ q₂ hEq
    obtain ⟨x₁, rfl⟩ := QuotientGroup.mk'_surjective _ q₁
    obtain ⟨x₂, rfl⟩ := QuotientGroup.mk'_surjective _ q₂
    change π x₁ = π x₂ at hEq
    have hx : x₁⁻¹ * x₂ ∈ zmodSubgroup n (n / d) :=
      (hker _).mpr (by rw [map_mul, map_inv, hEq, inv_mul_cancel])
    exact QuotientGroup.eq.mpr hx
  · intro y
    refine ⟨QuotientGroup.mk (Multiplicative.ofAdd ((Multiplicative.toAdd y).val : ZMod n)), ?_⟩
    change Multiplicative.ofAdd (ZMod.castHom hd (ZMod d)
      ((Multiplicative.toAdd y).val : ZMod n)) = y
    rw [map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]

theorem zmodQuotientMulEquiv_mk {n d : ℕ} [NeZero n] (hd : d ∣ n) (a : ZMod n) :
    zmodQuotientMulEquiv hd (QuotientGroup.mk' (zmodSubgroup n (n / d)) (Multiplicative.ofAdd a)) =
      Multiplicative.ofAdd (ZMod.castHom hd (ZMod d) a) := by
  rfl

private def zmodCharHom {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (a : ZMod n) :
    Multiplicative (ZMod n) →* ℂ where
  toFun x := ζ ^ (a * Multiplicative.toAdd x).val
  map_one' := by change ζ ^ (a * (0 : ZMod n)).val = 1; simp
  map_mul' x y := by
    change ζ ^ (a * (Multiplicative.toAdd x + Multiplicative.toAdd y)).val =
      ζ ^ (a * Multiplicative.toAdd x).val * ζ ^ (a * Multiplicative.toAdd y).val
    rw [mul_add, ZMod.val_add]
    have hmod : ∀ m : ℕ, ζ ^ (m % n) = ζ ^ m := fun m ↦ by
      conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
    rw [hmod, pow_add]

private noncomputable def zmodFourierAlgHom {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) :
    MonoidAlgebra ℂ (Multiplicative (ZMod n)) →ₐ[ℂ] (ZMod n → ℂ) :=
  AlgHom.pi fun a : ZMod n ↦
    MonoidAlgebra.liftNCAlgHom (Algebra.ofId ℂ ℂ) (zmodCharHom hζ a) fun _ _ ↦ Commute.all _ _

theorem pow_zmod_val_mul {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (a b : ZMod n) :
    ζ ^ (a * b).val = ζ ^ (a.val * b.val) := by
  rw [ZMod.val_mul]
  conv_rhs =>
    rw [← Nat.mod_add_div (a.val * b.val) n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private theorem sum_zmod_pow_mul {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (y : ZMod n) :
    ∑ a : ZMod n, ζ ^ (a * y).val = if y = 0 then (n : ℂ) else 0 := by
  by_cases hy : y = 0
  · subst hy; simp [ZMod.card]
  · rw [ite_eq_right hy]
    let w : ℂ := ζ ^ y.val
    have hw_terms : ∀ a : ZMod n, ζ ^ (a * y).val = w ^ a.val := fun a ↦ by
      rw [mul_comm, pow_zmod_val_mul hζ y a, pow_mul]
    simp_rw [hw_terms]
    have hbij : ∑ a : ZMod n, w ^ a.val = ∑ k ∈ Finset.range n, w ^ k :=
      Finset.sum_bij (fun (a : ZMod n) _ ↦ a.val) (fun a _ ↦ Finset.mem_range.mpr a.val_lt)
        (fun _ _ _ _ h ↦ ZMod.val_injective n h)
        (fun k hk ↦ ⟨(k : ZMod n), Finset.mem_univ _, ZMod.val_cast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    have hwn : w ^ n = 1 := by dsimp [w]; rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hw1 : w ≠ 1 := fun hw1 ↦ by
      have hdvd : n ∣ y.val := hζ.dvd_of_pow_eq_one y.val hw1
      have h0 : y.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd y.val_lt
      exact hy (ZMod.val_injective n (by simpa using h0))
    have hmul := geom_sum_mul w n
    rw [hwn, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hw1)

private noncomputable def zmodFourierInv {n : ℕ} [NeZero n] (ζ : ℂ) (f : ZMod n → ℂ) :
    MonoidAlgebra ℂ (Multiplicative (ZMod n)) :=
  (n : ℂ)⁻¹ • ∑ x : Multiplicative (ZMod n),
    (∑ a : ZMod n, f a * ζ ^ (-a * Multiplicative.toAdd x).val) •
      MonoidAlgebra.of ℂ (Multiplicative (ZMod n)) x

private theorem coeff_zmodFourierInv {n : ℕ} [NeZero n] (ζ : ℂ) (f : ZMod n → ℂ)
    (x : Multiplicative (ZMod n)) :
    (zmodFourierInv ζ f).coeff x =
      (n : ℂ)⁻¹ * ∑ a : ZMod n, f a * ζ ^ (-a * Multiplicative.toAdd x).val := by
  dsimp only [zmodFourierInv]
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum, sum_apply]
  congr 1
  have hterm : ∀ y : Multiplicative (ZMod n),
      ((∑ a : ZMod n, f a * ζ ^ (-a * Multiplicative.toAdd y).val) •
          MonoidAlgebra.of ℂ (Multiplicative (ZMod n)) y).coeff x =
        if x = y then ∑ a : ZMod n, f a * ζ ^ (-a * Multiplicative.toAdd y).val else 0 :=
    fun y ↦ by
      rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.of_apply,
        MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> simp
  simp_rw [hterm]
  simp

private theorem zmodFourierAlgHom_zmodFourierInv {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (f : ZMod n → ℂ) :
    zmodFourierAlgHom hζ (zmodFourierInv ζ f) = f := by
  ext b
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h_of : ∀ x : Multiplicative (ZMod n),
      zmodFourierAlgHom hζ (MonoidAlgebra.of ℂ (Multiplicative (ZMod n)) x) b =
        ζ ^ (b * Multiplicative.toAdd x).val := fun x ↦ by
    simp [zmodFourierAlgHom, zmodCharHom, MonoidAlgebra.of_apply]
  dsimp only [zmodFourierInv]
  simp only [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, h_of]
  have hswap : ∑ x : Multiplicative (ZMod n),
      (∑ a : ZMod n, f a * ζ ^ (-a * Multiplicative.toAdd x).val) *
        ζ ^ (b * Multiplicative.toAdd x).val =
      ∑ a : ZMod n, f a * ∑ y : ZMod n, ζ ^ (y * (b - a)).val := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun x ↦ ?_
    have hmod : ∀ m : ℕ, ζ ^ (m % n) = ζ ^ m := fun m ↦ by
      conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
    rw [← pow_add, ← hmod, ← ZMod.val_add]
    congr 2; ring
  rw [hswap]
  simp_rw [sum_zmod_pow_mul hζ]
  simp only [sub_eq_zero]
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte]
    rw [mul_comm (f b), ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  · intro a _ hab; simp [Ne.symm hab]
  · exact fun h ↦ absurd (Finset.mem_univ b) h

private theorem zmodFourierInv_zmodFourierAlgHom {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (z : MonoidAlgebra ℂ (Multiplicative (ZMod n))) :
    zmodFourierInv ζ (zmodFourierAlgHom hζ z) = z := by
  ext x
  rw [coeff_zmodFourierInv]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hval : ∀ a : ZMod n, zmodFourierAlgHom hζ z a =
      ∑ y : Multiplicative (ZMod n), z.coeff y * ζ ^ (a * Multiplicative.toAdd y).val :=
    fun a ↦ by
      have hz_eq : z = ∑ y : Multiplicative (ZMod n),
          z.coeff y • MonoidAlgebra.of ℂ (Multiplicative (ZMod n)) y := by
        ext y
        rw [MonoidAlgebra.coeff_sum, sum_apply]
        have hterm : ∀ w : Multiplicative (ZMod n),
            (z.coeff w • MonoidAlgebra.of ℂ (Multiplicative (ZMod n)) w).coeff y =
              if y = w then z.coeff w else 0 := fun w ↦ by
          rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.of_apply,
            MonoidAlgebra.coeff_single, Finsupp.single_apply]
          split_ifs <;> simp
        simp_rw [hterm]
        simp
      conv_lhs => rw [hz_eq]
      simp [zmodFourierAlgHom, zmodCharHom, MonoidAlgebra.of_apply]
  simp_rw [hval, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Multiplicative (ZMod n),
      ∑ a : ZMod n, z.coeff y * (ζ ^ (a * Multiplicative.toAdd y).val *
        ζ ^ (-a * Multiplicative.toAdd x).val) =
      z.coeff y * if Multiplicative.toAdd y = Multiplicative.toAdd x
        then (n : ℂ) else 0 := fun y ↦ by
    rw [← Finset.mul_sum]
    congr 1
    have h1 : ∀ a : ZMod n,
        ζ ^ (a * Multiplicative.toAdd y).val * ζ ^ (-a * Multiplicative.toAdd x).val =
          ζ ^ (a * (Multiplicative.toAdd y - Multiplicative.toAdd x)).val := fun a ↦ by
      have hmod : ∀ m : ℕ, ζ ^ (m % n) = ζ ^ m := fun m ↦ by
        conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
      rw [← pow_add, ← hmod, ← ZMod.val_add]
      congr 2; ring
    simp_rw [h1]
    rw [sum_zmod_pow_mul hζ]
    simp only [sub_eq_zero]
  simp_rw [hinner, Multiplicative.toAdd.injective.eq_iff]
  rw [Finset.sum_eq_single x]
  · simp [mul_comm (z.coeff x), ← mul_assoc, inv_mul_cancel₀ hn0]
  · intro y _ hyx; simp [hyx]
  · exact fun h ↦ absurd (Finset.mem_univ x) h

/-- **Discrete Fourier `ℂ`-algebra equivalence**
`MonoidAlgebra ℂ (Multiplicative (ZMod n)) ≃ₐ[ℂ] (ZMod n → ℂ)` associated with a primitive `n`-th
root of unity `ζ ∈ ℂ`. -/
noncomputable def zmodFourierAlgEquiv {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) :
    MonoidAlgebra ℂ (Multiplicative (ZMod n)) ≃ₐ[ℂ] (ZMod n → ℂ) :=
  AlgEquiv.ofAlgHom (zmodFourierAlgHom hζ)
    { toFun := zmodFourierInv ζ
      map_one' := by
        apply (Function.LeftInverse.injective (zmodFourierInv_zmodFourierAlgHom hζ))
        rw [zmodFourierAlgHom_zmodFourierInv hζ, map_one]
      map_mul' := fun f g ↦ by
        apply (Function.LeftInverse.injective (zmodFourierInv_zmodFourierAlgHom hζ))
        rw [map_mul, zmodFourierAlgHom_zmodFourierInv hζ, zmodFourierAlgHom_zmodFourierInv hζ,
          zmodFourierAlgHom_zmodFourierInv hζ]
      map_zero' := by ext x; simp [coeff_zmodFourierInv]
      map_add' := fun f g ↦ by
        ext x
        simp [coeff_zmodFourierInv, add_mul, Finset.sum_add_distrib, mul_add]
      commutes' := fun c ↦ by
        apply (Function.LeftInverse.injective (zmodFourierInv_zmodFourierAlgHom hζ))
        rw [zmodFourierAlgHom_zmodFourierInv hζ, AlgHom.commutes] }
    (AlgHom.ext (zmodFourierAlgHom_zmodFourierInv hζ))
    (AlgHom.ext (zmodFourierInv_zmodFourierAlgHom hζ))

theorem zmodFourierAlgEquiv_of {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (x : Multiplicative (ZMod n)) (a : ZMod n) :
    zmodFourierAlgEquiv hζ (MonoidAlgebra.of ℂ (Multiplicative (ZMod n)) x) a =
      ζ ^ (a * Multiplicative.toAdd x).val := by
  simp [zmodFourierAlgEquiv, zmodFourierAlgHom, zmodCharHom, MonoidAlgebra.of_apply]

theorem zmodFourierAlgEquiv_apply {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (z : MonoidAlgebra ℂ (Multiplicative (ZMod n))) (a : ZMod n) :
    zmodFourierAlgEquiv hζ z a =
      ∑ x : Multiplicative (ZMod n), z.coeff x * ζ ^ (a * Multiplicative.toAdd x).val := by
  have hz_eq : z = ∑ x : Multiplicative (ZMod n),
      z.coeff x • MonoidAlgebra.of ℂ (Multiplicative (ZMod n)) x := by
    ext x
    rw [MonoidAlgebra.coeff_sum, sum_apply]
    have hterm : ∀ w : Multiplicative (ZMod n),
        (z.coeff w • MonoidAlgebra.of ℂ (Multiplicative (ZMod n)) w).coeff x =
          if x = w then z.coeff w else 0 := fun w ↦ by
      rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, MonoidAlgebra.of_apply,
        MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> simp
    simp_rw [hterm]
    simp
  conv_lhs => rw [hz_eq]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    zmodFourierAlgEquiv_of]

theorem zmodFourierAlgEquiv_setSum {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (S : Set (Multiplicative (ZMod n))) [Fintype S] (a : ZMod n) :
    zmodFourierAlgEquiv hζ (setSum ℂ S) a =
      ∑ x ∈ S.toFinset, ζ ^ (a * Multiplicative.toAdd x).val := by
  rw [setSum_def, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun x _ ↦ zmodFourierAlgEquiv_of hζ x a

theorem coeff_zmodFourierAlgEquiv_symm {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)
    (f : ZMod n → ℂ) (x : Multiplicative (ZMod n)) :
    ((zmodFourierAlgEquiv hζ).symm f).coeff x =
      (n : ℂ)⁻¹ * ∑ a : ZMod n, f a * ζ ^ (-a * Multiplicative.toAdd x).val :=
  coeff_zmodFourierInv ζ f x

/-! ### 2. Pontryagin Annihilator and Fourier Dual Supercharacter Theory -/

/-- The **Pontryagin annihilator** `H^\perp` of a subgroup `H ≤ Multiplicative (ZMod n)` in
additive `ZMod n` pairing coordinates. -/
def zmodAnnihilator {n : ℕ} (H : Subgroup (Multiplicative (ZMod n))) :
    Subgroup (Multiplicative (ZMod n)) where
  carrier := {a | ∀ x ∈ H, Multiplicative.toAdd a * Multiplicative.toAdd x = 0}
  one_mem' _ _ := by simp
  mul_mem' {a b} ha hb x hx := by
    rw [toAdd_mul, add_mul, ha x hx, hb x hx, add_zero]
  inv_mem' {a} ha x hx := by
    rw [toAdd_inv, neg_mul, ha x hx, neg_zero]

theorem mem_zmodAnnihilator_iff {n : ℕ} {H : Subgroup (Multiplicative (ZMod n))}
    {a : Multiplicative (ZMod n)} :
    a ∈ zmodAnnihilator H ↔ ∀ x ∈ H, Multiplicative.toAdd a * Multiplicative.toAdd x = 0 := by
  rfl

/-- For `d ∣ n` (`n > 0`), `zmodAnnihilator (zmodSubgroup n d) = zmodSubgroup n (n / d)`. -/
theorem zmodAnnihilator_zmodSubgroup {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    zmodAnnihilator (zmodSubgroup n d) = zmodSubgroup n (n / d) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne n (zero_dvd_iff.mp (h0 ▸ hd))
  let q := n / d
  have hq : n = d * q := (Nat.mul_div_cancel' hd).symm
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne n (by rw [h0, mul_zero] at hq; exact hq)
  have hnd : n / d = q := rfl
  have hnq : n / (n / d) = d := by
    calc
      n / (n / d) = (d * q) / q := congrArg (· / q) hq
      _ = d := Nat.mul_div_cancel _ hq0
  have hqdvd : n / d ∣ n := Nat.div_dvd_of_dvd hd
  ext a
  conv_lhs => rw [← ofAdd_toAdd a]
  conv_rhs => rw [← ofAdd_toAdd a]
  rw [mem_zmodAnnihilator_iff, mem_zmodSubgroup_ofAdd_iff hqdvd, hnq]
  simp only [toAdd_ofAdd]
  constructor
  · intro h
    have hq_mem : Multiplicative.ofAdd ((q : ℕ) : ZMod n) ∈ zmodSubgroup n d := by
      rw [mem_zmodSubgroup_ofAdd_iff hd, hnd]
      by_cases hlt : q < n
      · rw [ZMod.val_natCast_of_lt hlt]
      · have hqn : q = n := le_antisymm (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n))
          (hq ▸ dvd_mul_left q d)) (not_lt.mp hlt)
        rw [hqn, ZMod.natCast_self, ZMod.val_zero]; exact dvd_zero n
    have hmul := h _ hq_mem
    simp only [toAdd_ofAdd] at hmul
    rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd a), ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at hmul
    obtain ⟨k, hk⟩ := hmul
    exact (Nat.mul_dvd_mul_iff_right hq0).mp ⟨k, hk.trans (by rw [hq])⟩
  · rintro ⟨k, hk⟩ x hx
    have hx' : Multiplicative.ofAdd (Multiplicative.toAdd x) ∈ zmodSubgroup n d := by
      rwa [ofAdd_toAdd]
    have hxdvd := (mem_zmodSubgroup_ofAdd_iff hd (Multiplicative.toAdd x)).mp hx'
    rw [hnd] at hxdvd
    obtain ⟨m, hm⟩ := hxdvd
    rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd a),
      ← ZMod.natCast_zmod_val (Multiplicative.toAdd x), ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff]
    exact ⟨k * m, (congrArg₂ (· * ·) hk hm).trans (by rw [hq]; ring)⟩

/-- `zmodAnnihilator` is an involution on `Subgroup (Multiplicative (ZMod n))`. -/
@[simp]
theorem zmodAnnihilator_zmodAnnihilator {n : ℕ} [NeZero n]
    (H : Subgroup (Multiplicative (ZMod n))) :
    zmodAnnihilator (zmodAnnihilator H) = H := by
  obtain ⟨hd, hEq⟩ := eq_zmodSubgroup_card H
  have hd0 : 0 < Nat.card H := Nat.card_pos
  let q := n / Nat.card H
  have hq : n = Nat.card H * q := (Nat.mul_div_cancel' hd).symm
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne n (by rw [h0, mul_zero] at hq; exact hq)
  have hnq : n / (n / Nat.card H) = Nat.card H := by
    calc
      n / (n / Nat.card H) = (Nat.card H * q) / q := congrArg (· / q) hq
      _ = Nat.card H := Nat.mul_div_cancel _ hq0
  conv_lhs => rw [hEq]
  rw [zmodAnnihilator_zmodSubgroup hd, zmodAnnihilator_zmodSubgroup (Nat.div_dvd_of_dvd hd),
    hnq, ← hEq]

theorem card_zmodAnnihilator {n : ℕ} [NeZero n] (H : Subgroup (Multiplicative (ZMod n))) :
    Nat.card (zmodAnnihilator H) = n / Nat.card H := by
  obtain ⟨hd, hEq⟩ := eq_zmodSubgroup_card H
  conv_lhs => rw [hEq]
  rw [zmodAnnihilator_zmodSubgroup hd, card_zmodSubgroup (Nat.div_dvd_of_dvd hd)]

theorem zmodAnnihilator_le_iff {n : ℕ} [NeZero n]
    {H₁ H₂ : Subgroup (Multiplicative (ZMod n))} :
    zmodAnnihilator H₁ ≤ zmodAnnihilator H₂ ↔ H₂ ≤ H₁ := by
  refine ⟨fun h ↦ ?_, fun h a ha x hx ↦ ha x (h hx)⟩
  rw [← zmodAnnihilator_zmodAnnihilator H₂, ← zmodAnnihilator_zmodAnnihilator H₁]
  exact fun a ha x hx ↦ ha x (h hx)

@[simp]
theorem zmodAnnihilator_bot (n : ℕ) :
    zmodAnnihilator (⊥ : Subgroup (Multiplicative (ZMod n))) = ⊤ := by
  ext a; simp [mem_zmodAnnihilator_iff]

@[simp]
theorem zmodAnnihilator_top (n : ℕ) [NeZero n] :
    zmodAnnihilator (⊤ : Subgroup (Multiplicative (ZMod n))) = ⊥ := by
  rw [← zmodAnnihilator_bot n, zmodAnnihilator_zmodAnnihilator]

/-- Fourier transform of a subgroup sum: `Φ_ζ(setSum ℂ H) = |H| • 1_{H^\perp}`. -/
theorem zmodFourierAlgEquiv_setSum_subgroup {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (H : Subgroup (Multiplicative (ZMod n))) (a : ZMod n) :
    zmodFourierAlgEquiv hζ (setSum ℂ (H : Set (Multiplicative (ZMod n)))) a =
      (zmodAnnihilator H : Set (Multiplicative (ZMod n))).indicator
        (fun _ ↦ (Nat.card H : ℂ)) (Multiplicative.ofAdd a) := by
  classical
  obtain ⟨hd, hEq⟩ := eq_zmodSubgroup_card H
  set d := Nat.card H
  have hd0 : 0 < d := Nat.card_pos
  let q := n / d
  have hq : n = d * q := (Nat.mul_div_cancel' hd).symm
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h0 ↦
    NeZero.ne n (by rw [h0, mul_zero] at hq; exact hq)
  have : NeZero d := ⟨hd0.ne'⟩
  have hnd : n / d = q := rfl
  have hnq : n / (n / d) = d := by
    calc
      n / (n / d) = (d * q) / q := congrArg (· / q) hq
      _ = d := Nat.mul_div_cancel _ hq0
  rw [hEq, zmodAnnihilator_zmodSubgroup hd, zmodFourierAlgEquiv_setSum]
  have hbij : ∑ x ∈ (zmodSubgroup n d : Set (Multiplicative (ZMod n))).toFinset,
      ζ ^ (a * Multiplicative.toAdd x).val =
      ∑ y : ZMod d, (ζ ^ (a.val * q)) ^ y.val := by
    let e : ZMod d ≃ zmodSubgroup n d :=
      Multiplicative.ofAdd.trans (zmodSubgroupMulEquiv hd).toEquiv
    refine (Finset.sum_bij (fun (y : ZMod d) _ ↦ (e y).val)
      (fun y _ ↦ Set.mem_toFinset.mpr (e y).property)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
      (fun x hx ↦ ⟨e.symm ⟨x, Set.mem_toFinset.mp hx⟩, Finset.mem_univ _, by simp⟩)
      (fun y _ ↦ ?_)).symm
    symm
    change ζ ^ (a * ((y.val * (n / d) : ℕ) : ZMod n)).val = (ζ ^ (a.val * q)) ^ y.val
    rw [hnd, pow_zmod_val_mul hζ, ZMod.val_natCast_of_lt (hq ▸ by nlinarith [y.val_lt]),
      ← pow_mul, mul_comm y.val q, ← mul_assoc]
  rw [hbij]
  let w : ℂ := ζ ^ (a.val * q)
  have hbij2 : ∑ y : ZMod d, w ^ y.val = ∑ k ∈ Finset.range d, w ^ k :=
    Finset.sum_bij (fun (y : ZMod d) _ ↦ y.val) (fun y _ ↦ Finset.mem_range.mpr y.val_lt)
      (fun _ _ _ _ h ↦ ZMod.val_injective d h)
      (fun k hk ↦ ⟨(k : ZMod d), Finset.mem_univ _, ZMod.val_cast_of_lt (Finset.mem_range.mp hk)⟩)
      (fun _ _ ↦ rfl)
  change ∑ y : ZMod d, w ^ y.val = _
  rw [hbij2]
  have hwd : w ^ d = 1 := by
    dsimp [w]
    rw [← pow_mul, mul_assoc, mul_comm q d, ← hq, mul_comm a.val n, pow_mul, hζ.pow_eq_one,
      one_pow]
  have hmem_iff : Multiplicative.ofAdd a ∈ zmodSubgroup n (n / d) ↔ n ∣ a.val * q := by
    rw [mem_zmodSubgroup_ofAdd_iff (Nat.div_dvd_of_dvd hd), hnq]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk, hq]; ring⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, Nat.eq_of_mul_eq_mul_right hq0 (by rw [hk, hq]; ring)⟩⟩
  by_cases hmem : Multiplicative.ofAdd a ∈ (zmodSubgroup n (n / d) : Set (Multiplicative (ZMod n)))
  · rw [Set.indicator_of_mem hmem]
    obtain ⟨k, hk⟩ := hmem_iff.mp hmem
    have hw1 : w = 1 := by dsimp [w]; rw [hk, pow_mul, hζ.pow_eq_one, one_pow]
    simp [hw1]
  · rw [Set.indicator_of_notMem hmem]
    have hw1 : w ≠ 1 := fun hw1 ↦ hmem (hmem_iff.mpr (hζ.dvd_of_pow_eq_one _ hw1))
    have hmul := geom_sum_mul w d
    rw [hwd, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hw1)

/-- Canonical primitive `n`-th root of unity `exp(2 π i / n) ∈ ℂ`. -/
noncomputable def zmodPrimRoot (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

theorem isPrimitiveRoot_zmodPrimRoot (n : ℕ) [NeZero n] :
    IsPrimitiveRoot (zmodPrimRoot n) n :=
  Complex.isPrimitiveRoot_exp n (NeZero.ne n)

theorem zmodPrimRoot_pow_div {n d : ℕ} [NeZero n] [NeZero d] (hd : d ∣ n) :
    zmodPrimRoot n ^ (n / d) = zmodPrimRoot d := by
  have ⟨q, hq⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hq0 : (q : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr fun h0 ↦ NeZero.ne n (by rw [h0, mul_zero] at hq; exact hq)
  have hnd : n / d = q := by rw [hq, Nat.mul_div_cancel_left q hd0]
  dsimp only [zmodPrimRoot]
  rw [hnd, ← Complex.exp_natCast_mul, hq, Nat.cast_mul]
  congr 1
  field_simp

/-- Subalgebra of functions `ZMod n → ℂ` constant on every block of `P`. -/
def constOnSubalgebraZMod {n : ℕ} (P : Set (Set (ZMod n))) :
    Subalgebra ℂ (ZMod n → ℂ) where
  carrier := {f : ZMod n → ℂ | ∀ L ∈ P, ∀ a ∈ L, ∀ b ∈ L, f a = f b}
  mul_mem' {f g} hf hg L hL a ha b hb := by
    rw [Pi.mul_apply, Pi.mul_apply, hf L hL a ha b hb, hg L hL a ha b hb]
  one_mem' _ _ _ _ _ _ := rfl
  add_mem' {f g} hf hg L hL a ha b hb := by
    rw [Pi.add_apply, Pi.add_apply, hf L hL a ha b hb, hg L hL a ha b hb]
  zero_mem' _ _ _ _ _ _ := rfl
  algebraMap_mem' _ _ _ _ _ _ _ := rfl

theorem mem_constOnSubalgebraZMod_iff {n : ℕ} {P : Set (Set (ZMod n))} {f : ZMod n → ℂ} :
    f ∈ constOnSubalgebraZMod P ↔ ∀ L ∈ P, ∀ a ∈ L, ∀ b ∈ L, f a = f b := by
  rfl

private theorem indicator_mem_constOnSubalgebraZMod {n : ℕ} {P : Set (Set (ZMod n))}
    (hP : Setoid.IsPartition P) {L : Set (ZMod n)} (hL : L ∈ P) :
    L.indicator (fun _ ↦ (1 : ℂ)) ∈ constOnSubalgebraZMod P := by
  intro M hM a ha b hb
  by_cases haL : a ∈ L
  · have hML := Setoid.eq_of_mem_eqv_class hP.2 hM ha hL haL
    subst hML; simp [Set.indicator_of_mem, ha, hb]
  · have hbL : b ∉ L := fun hbL ↦ haL (Setoid.eq_of_mem_eqv_class hP.2 hL hbL hM hb ▸ ha)
    simp [Set.indicator_of_notMem, haL, hbL]

private noncomputable def constOnZModLinearEquiv {n : ℕ} {P : Set (Set (ZMod n))}
    (hP : Setoid.IsPartition P) : constOnSubalgebraZMod P ≃ₗ[ℂ] (P → ℂ) where
  toFun f L := f.val (Setoid.nonempty_of_mem_partition hP L.property).some
  invFun c := ⟨fun a ↦ c ⟨(hP.2 a).choose, (hP.2 a).choose_spec.1.1⟩, fun L hL a ha b hb ↦ by
    have haL := (hP.2 a).unique (hP.2 a).choose_spec.1 ⟨hL, ha⟩
    have hbL := (hP.2 b).unique (hP.2 b).choose_spec.1 ⟨hL, hb⟩
    exact congrArg c (Subtype.ext (haL.trans hbL.symm))⟩
  left_inv f := Subtype.ext <| funext fun a ↦ by
    obtain ⟨hL, ha⟩ := (hP.2 a).choose_spec.1
    exact f.property _ hL _ (Setoid.nonempty_of_mem_partition hP hL).some_mem a ha
  right_inv c := funext fun L ↦ congrArg c <| Subtype.ext <|
    (hP.2 _).unique (hP.2 _).choose_spec.1
      ⟨L.property, (Setoid.nonempty_of_mem_partition hP L.property).some_mem⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finrank_constOnSubalgebraZMod {n : ℕ} [NeZero n] {P : Set (Set (ZMod n))}
    (hP : Setoid.IsPartition P) :
    Module.finrank ℂ (constOnSubalgebraZMod P) = Nat.card P := by
  let _ : Fintype P := Fintype.ofFinite P
  rw [LinearEquiv.finrank_eq (constOnZModLinearEquiv hP), Module.finrank_pi_fintype]
  simp

/-- Level-set equivalence relation of a unital subalgebra `A ≤ (ZMod n → ℂ)`. -/
def levelSetoidZMod {n : ℕ} (A : Subalgebra ℂ (ZMod n → ℂ)) : Setoid (ZMod n) where
  r a b := ∀ f ∈ A, f a = f b
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h f hf ↦ (h f hf).symm,
    fun h₁ h₂ f hf ↦ (h₁ f hf).trans (h₂ f hf)⟩

private theorem levelSetoidZMod_constOnSubalgebraZMod {n : ℕ} {P : Set (Set (ZMod n))}
    (hP : Setoid.IsPartition P) :
    (levelSetoidZMod (constOnSubalgebraZMod P)).classes = P := by
  ext L
  constructor
  · rintro ⟨a₀, rfl⟩
    obtain ⟨M, ⟨hM, ha₀M⟩, -⟩ := hP.2 a₀
    have hEq : {a : ZMod n | (levelSetoidZMod (constOnSubalgebraZMod P)) a a₀} = M := by
      ext a
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun hrel ↦ ?_, fun haM f hf ↦ hf M hM a haM a₀ ha₀M⟩
      have hval := hrel (M.indicator (fun _ ↦ (1 : ℂ)))
        (indicator_mem_constOnSubalgebraZMod hP hM)
      rw [Set.indicator_of_mem ha₀M] at hval
      by_contra haM
      rw [Set.indicator_of_notMem haM] at hval
      exact zero_ne_one hval
    exact hEq.symm ▸ hM
  · intro hL
    obtain ⟨a₀, ha₀L⟩ := Setoid.nonempty_of_mem_partition hP hL
    refine ⟨a₀, Set.ext fun a ↦ ⟨fun haL f hf ↦ hf L hL a haL a₀ ha₀L, fun hrel ↦ ?_⟩⟩
    have hval := hrel (L.indicator (fun _ ↦ (1 : ℂ)))
      (indicator_mem_constOnSubalgebraZMod hP hL)
    rw [Set.indicator_of_mem ha₀L] at hval
    by_contra haL
    rw [Set.indicator_of_notMem haL] at hval
    exact zero_ne_one hval

theorem constOnSubalgebraZMod_levelSetoid_eq {n : ℕ} [NeZero n]
    (A : Subalgebra ℂ (ZMod n → ℂ)) :
    constOnSubalgebraZMod (levelSetoidZMod A).classes = A := by
  classical
  refine le_antisymm ?_ fun f hf L ⟨a₀, hL⟩ a ha b hb ↦ by
    subst hL; exact (ha f hf).trans (hb f hf).symm
  intro f hf
  have hsep : ∀ (a₀ b : ZMod n), ¬ (levelSetoidZMod A) b a₀ →
      ∃ g ∈ A, (∀ a, (levelSetoidZMod A) a a₀ → g a = 1) ∧ g b = 0 := fun a₀ b hb ↦ by
    change ¬ ∀ g ∈ A, g b = g a₀ at hb; push Not at hb
    obtain ⟨g, hg, hne⟩ := hb
    let h : ZMod n → ℂ := (g a₀ - g b)⁻¹ • (g - algebraMap ℂ (ZMod n → ℂ) (g b))
    exact ⟨h, A.smul_mem (A.sub_mem hg (A.algebraMap_mem (g b))) _,
      fun a ha ↦ by simp [h, ha g hg, inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm)], by simp [h]⟩
  have hind : ∀ L ∈ (levelSetoidZMod A).classes, L.indicator (fun _ ↦ (1 : ℂ)) ∈ A := by
    rintro _ ⟨a₀, rfl⟩
    choose g hgA hg1 hg0 using hsep a₀
    let s : Finset (ZMod n) := Finset.univ.filter fun b ↦ ¬ (levelSetoidZMod A) b a₀
    have hprod_mem : (∏ b ∈ s, if hb : b ∈ s then g b (Finset.mem_filter.mp hb).2 else 1) ∈ A :=
      A.prod_mem fun b hb ↦ by simp [hb, hgA]
    have hEq : Set.indicator {a : ZMod n | (levelSetoidZMod A) a a₀} (fun _ ↦ (1 : ℂ)) =
        ∏ b ∈ s, if hb : b ∈ s then g b (Finset.mem_filter.mp hb).2 else 1 := by
      ext a; rw [Finset.prod_apply]
      by_cases ha : (levelSetoidZMod A) a a₀
      · rw [Set.indicator_of_mem ha, eq_comm]
        exact Finset.prod_eq_one fun b hb ↦
          by simp [hb, hg1 b (Finset.mem_filter.mp hb).2 a ha]
      · rw [Set.indicator_of_notMem ha, eq_comm]
        have has : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
        exact Finset.prod_eq_zero has (by simp [has, hg0 a ha])
    exact hEq.symm ▸ hprod_mem
  let P := (levelSetoidZMod A).classes
  have hP := Setoid.isPartition_classes (levelSetoidZMod A)
  let _ : Fintype P := Fintype.ofFinite P
  have hf_eq : f = ∑ L : P, f (Setoid.nonempty_of_mem_partition hP L.property).some •
      L.val.indicator (fun _ ↦ (1 : ℂ)) := by
    ext a
    obtain ⟨L₀, ⟨hL₀, ha⟩, -⟩ := hP.2 a
    rw [Finset.sum_apply, Finset.sum_eq_single ⟨L₀, hL₀⟩]
    · rw [Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem ha, mul_one]
      exact (hf L₀ hL₀ _ (Setoid.nonempty_of_mem_partition hP hL₀).some_mem a ha).symm
    · intro L _ hL
      have haL : a ∉ L.val := fun hm ↦
        hL (Subtype.ext (Setoid.eq_of_mem_eqv_class hP.2 L.property hm hL₀ ha))
      simp [Set.indicator_of_notMem haL]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hf_eq]
  exact A.sum_mem fun L _ ↦ A.smul_mem (hind L.val L.property) _

private noncomputable def schurSubalgebra {G : Type*} [Group G] [Finite G]
    (𝒯 : SupercharacterTheory G) : Subalgebra ℂ (MonoidAlgebra ℂ G) :=
  let halg := isCentralSubalgebra_iff.mp 𝒯.isCentralSubalgebra_span_setSum
  { carrier := Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses)
    mul_mem' := fun hx hy ↦ halg.2.2 _ hx _ hy
    one_mem' := halg.2.1
    add_mem' := fun hx hy ↦ Submodule.add_mem _ hx hy
    zero_mem' := Submodule.zero_mem _
    algebraMap_mem' := fun c ↦ by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c halg.2.1 }

private theorem finrank_schurSubalgebra {G : Type*} [Group G] [Finite G]
    (𝒯 : SupercharacterTheory G) :
    Module.finrank ℂ (schurSubalgebra 𝒯) = Nat.card 𝒯.superclasses := by
  classical
  let 𝒦 := 𝒯.superclasses
  let _ : Fintype 𝒦 := Fintype.ofFinite 𝒦
  let b : 𝒦 → schurSubalgebra 𝒯 :=
      fun K ↦ ⟨setSum ℂ K.val, Submodule.subset_span ⟨K.val, K.property, rfl⟩⟩
  have hli : LinearIndependent ℂ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc K₀
    obtain ⟨x₀, hx₀⟩ := 𝒯.nonempty_of_mem_superclasses K₀.property
    have hval := congrArg (fun z : MonoidAlgebra ℂ G ↦ z.coeff x₀) (congrArg Subtype.val hc)
    rw [AddSubmonoidClass.coe_finsetSum, MonoidAlgebra.coeff_sum, sum_apply,
      ZeroMemClass.coe_zero, MonoidAlgebra.coeff_zero] at hval
    simp_rw [SetLike.val_smul, MonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hval
    change ∑ K : 𝒦, c K * (setSum ℂ K.val).coeff x₀ = 0 at hval
    rw [Finset.sum_eq_single K₀] at hval
    · rw [coeff_setSum, ite_eq_left hx₀, mul_one] at hval; exact hval
    · intro K _ hKK₀
      have hx₀K : x₀ ∉ K.val := fun hm ↦
        hKK₀ (Subtype.ext (Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2
          K.property hm K₀.property hx₀))
      rw [coeff_setSum, ite_eq_right hx₀K, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ K₀) h
  have hle : Module.finrank ℂ (schurSubalgebra 𝒯) ≤ Fintype.card 𝒦 := by
    change Module.finrank ℂ (Submodule.span ℂ (setSum ℂ '' 𝒦)) ≤ Fintype.card 𝒦
    calc
      Module.finrank ℂ (Submodule.span ℂ (setSum ℂ '' 𝒦))
        ≤ (Set.toFinset (setSum ℂ '' 𝒦)).card := finrank_span_le_card _
      _ ≤ (Set.toFinset 𝒦).card := by rw [Set.toFinset_image]; exact Finset.card_image_le
      _ = Fintype.card 𝒦 := Set.toFinset_card 𝒦
  rw [Nat.card_eq_fintype_card]
  exact le_antisymm hle hli.fintype_card_le_finrank

/-- Image of the central Schur subalgebra of `𝒯` under `zmodFourierAlgEquiv`. -/
noncomputable def fourierImageSubalgebra {n : ℕ} [NeZero n]
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n))) :
    Subalgebra ℂ (ZMod n → ℂ) :=
  (schurSubalgebra 𝒯).map
    (zmodFourierAlgEquiv (isPrimitiveRoot_zmodPrimRoot n)).toAlgHom

theorem mem_fourierImageSubalgebra_iff {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))} {f : ZMod n → ℂ} :
    f ∈ fourierImageSubalgebra 𝒯 ↔
      ∃ w ∈ Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses),
        zmodFourierAlgEquiv (isPrimitiveRoot_zmodPrimRoot n) w = f := by
  rfl

private theorem coeff_symm_coeffFn_eq_fourier {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (z : MonoidAlgebra ℂ (Multiplicative (ZMod n))) (b : ZMod n) :
    ((zmodFourierAlgEquiv hζ).symm (fun a ↦ z.coeff (Multiplicative.ofAdd a))).coeff
        (Multiplicative.ofAdd (-b)) =
      (n : ℂ)⁻¹ * zmodFourierAlgEquiv hζ z b := by
  rw [coeff_zmodFourierAlgEquiv_symm hζ, zmodFourierAlgEquiv_apply hζ]
  congr 1
  refine Fintype.sum_equiv Multiplicative.ofAdd _ _ fun a ↦ ?_
  simp only [toAdd_ofAdd]
  congr 3; ring

private theorem isPartition_dualClasses {n : ℕ} [NeZero n]
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n))) :
    Setoid.IsPartition
      (Set.image Multiplicative.ofAdd '' (levelSetoidZMod (fourierImageSubalgebra 𝒯)).classes) := by
  let hP := Setoid.isPartition_classes (levelSetoidZMod (fourierImageSubalgebra 𝒯))
  refine ⟨?_, fun x ↦ ?_⟩
  · rintro ⟨L, hL, hempty⟩
    exact hP.1 (Set.image_eq_empty.mp hempty ▸ hL)
  · obtain ⟨L, ⟨hL, hxL⟩, huniq⟩ := hP.2 (Multiplicative.toAdd x)
    refine ⟨Multiplicative.ofAdd '' L, ⟨⟨L, hL, rfl⟩, ⟨_, hxL, ofAdd_toAdd x⟩⟩, ?_⟩
    rintro _ ⟨⟨M, hM, rfl⟩, ⟨a, haM, hax⟩⟩
    rw [huniq M ⟨hM, Multiplicative.ofAdd.injective hax ▸ haM⟩]

private theorem mem_span_dualClasses_iff {n : ℕ} [NeZero n]
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n)))
    (z : MonoidAlgebra ℂ (Multiplicative (ZMod n))) :
    z ∈ Submodule.span ℂ
        (setSum ℂ '' (Set.image Multiplicative.ofAdd ''
          (levelSetoidZMod (fourierImageSubalgebra 𝒯)).classes)) ↔
      zmodFourierAlgEquiv (isPrimitiveRoot_zmodPrimRoot n) z ∈
        constOnSubalgebraZMod (Set.image Multiplicative.toAdd '' 𝒯.superclasses) := by
  let hζ := isPrimitiveRoot_zmodPrimRoot n
  let Φ := zmodFourierAlgEquiv hζ
  let A := fourierImageSubalgebra 𝒯
  let P_cls := (levelSetoidZMod A).classes
  have h𝒦' := isPartition_dualClasses 𝒯
  have h1 : z ∈ Submodule.span ℂ (setSum ℂ '' (Set.image Multiplicative.ofAdd '' P_cls)) ↔
      (fun a : ZMod n ↦ z.coeff (Multiplicative.ofAdd a)) ∈ constOnSubalgebraZMod P_cls := by
    rw [mem_span_setSum_iff h𝒦', mem_constOnSubalgebraZMod_iff]
    constructor
    · intro hz L hL a ha b hb
      exact hz (Multiplicative.ofAdd '' L) ⟨L, hL, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    · rintro hz _ ⟨L, hL, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact hz L hL a ha b hb
  rw [h1, constOnSubalgebraZMod_levelSetoid_eq A]
  have h2 : (fun a : ZMod n ↦ z.coeff (Multiplicative.ofAdd a)) ∈ A ↔
      Φ.symm (fun a : ZMod n ↦ z.coeff (Multiplicative.ofAdd a)) ∈ schurSubalgebra 𝒯 := by
    dsimp only [A]
    rw [mem_fourierImageSubalgebra_iff]
    exact ⟨fun ⟨w, hw, hEq⟩ ↦ by rwa [← hEq, Φ.symm_apply_apply],
      fun hw ↦ ⟨_, hw, Φ.apply_symm_apply _⟩⟩
  rw [h2]
  change Φ.symm (fun a : ZMod n ↦ z.coeff (Multiplicative.ofAdd a)) ∈
    Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses) ↔ _
  rw [mem_span_setSum_iff 𝒯.isPartition_superclasses, mem_constOnSubalgebraZMod_iff]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  constructor
  · rintro hz _ ⟨K, hK, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hKinv : K⁻¹ ∈ 𝒯.superclasses := inv_mem_superclasses hK
    have heq := hz K⁻¹ hKinv x⁻¹ (Set.inv_mem_inv.mpr hx) y⁻¹ (Set.inv_mem_inv.mpr hy)
    have hx' : x⁻¹ = Multiplicative.ofAdd (-Multiplicative.toAdd x) := by simp
    have hy' : y⁻¹ = Multiplicative.ofAdd (-Multiplicative.toAdd y) := by simp
    rw [hx', hy', coeff_symm_coeffFn_eq_fourier hζ, coeff_symm_coeffFn_eq_fourier hζ] at heq
    exact mul_left_cancel₀ (inv_ne_zero hn0) heq
  · intro hΦ K hK x hx y hy
    have hKinv : K⁻¹ ∈ 𝒯.superclasses := inv_mem_superclasses hK
    have heq := hΦ (Multiplicative.toAdd '' K⁻¹) ⟨K⁻¹, hKinv, rfl⟩
      (-Multiplicative.toAdd x) ⟨x⁻¹, Set.inv_mem_inv.mpr hx, toAdd_inv x⟩
      (-Multiplicative.toAdd y) ⟨y⁻¹, Set.inv_mem_inv.mpr hy, toAdd_inv y⟩
    have hx' : x = Multiplicative.ofAdd (- -Multiplicative.toAdd x) := by simp
    have hy' : y = Multiplicative.ofAdd (- -Multiplicative.toAdd y) := by simp
    rw [hx', hy', coeff_symm_coeffFn_eq_fourier hζ, coeff_symm_coeffFn_eq_fourier hζ, heq]

private theorem exists_dualTheory {n : ℕ} [NeZero n]
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n))) :
    ∃ 𝒯' : SupercharacterTheory (Multiplicative (ZMod n)),
      𝒯'.superclasses =
        Set.image Multiplicative.ofAdd '' (levelSetoidZMod (fourierImageSubalgebra 𝒯)).classes := by
  rw [exists_supercharacterTheory_iff_isCentralSubalgebra (isPartition_dualClasses 𝒯),
    isCentralSubalgebra_iff]
  refine ⟨?_, ?_, fun x hx y hy ↦ ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨C, _, rfl⟩
    change setSum ℂ C ∈ Subalgebra.center ℂ _
    rw [setSum_mem_center_iff]
    exact fun g hg h ↦ by simpa [mul_comm, mul_left_comm] using hg
  · rw [mem_span_dualClasses_iff 𝒯, map_one]
    exact (constOnSubalgebraZMod _).one_mem
  · rw [mem_span_dualClasses_iff 𝒯, map_mul]
    exact (constOnSubalgebraZMod _).mul_mem
      ((mem_span_dualClasses_iff 𝒯 x).mp hx) ((mem_span_dualClasses_iff 𝒯 y).mp hy)

/-- The **Fourier dual supercharacter theory** `𝒯*` of `𝒯 : SupercharacterTheory C_n`. -/
noncomputable def dualTheory {n : ℕ} [NeZero n]
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n))) :
    SupercharacterTheory (Multiplicative (ZMod n)) :=
  (exists_dualTheory 𝒯).choose

theorem dualTheory_superclasses {n : ℕ} [NeZero n]
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n))) :
    (dualTheory 𝒯).superclasses =
      Set.image Multiplicative.ofAdd '' (levelSetoidZMod (fourierImageSubalgebra 𝒯)).classes :=
  (exists_dualTheory 𝒯).choose_spec

theorem mem_span_dualTheory_iff {n : ℕ} [NeZero n]
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n)))
    (z : MonoidAlgebra ℂ (Multiplicative (ZMod n))) :
    z ∈ Submodule.span ℂ (setSum ℂ '' (dualTheory 𝒯).superclasses) ↔
      zmodFourierAlgEquiv (isPrimitiveRoot_zmodPrimRoot n) z ∈
        constOnSubalgebraZMod (Set.image Multiplicative.toAdd '' 𝒯.superclasses) := by
  rw [dualTheory_superclasses]
  exact mem_span_dualClasses_iff 𝒯 z

/-- Two elements `ofAdd a` and `ofAdd b` lie in the same superclass of `dualTheory 𝒯` if and only
if `Φ_{ζ_n}(setSum ℂ K)(a) = Φ_{ζ_n}(setSum ℂ K)(b)` for every `K ∈ 𝒯.superclasses`. -/
theorem same_dualTheory_superclass_iff {n : ℕ} [NeZero n]
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n))) (a b : ZMod n) :
    (∃ L ∈ (dualTheory 𝒯).superclasses,
        Multiplicative.ofAdd a ∈ L ∧ Multiplicative.ofAdd b ∈ L) ↔
      ∀ K ∈ 𝒯.superclasses,
        zmodFourierAlgEquiv (isPrimitiveRoot_zmodPrimRoot n) (setSum ℂ K) a =
          zmodFourierAlgEquiv (isPrimitiveRoot_zmodPrimRoot n) (setSum ℂ K) b := by
  let Φ := zmodFourierAlgEquiv (isPrimitiveRoot_zmodPrimRoot n)
  let A := fourierImageSubalgebra 𝒯
  have hrel : (∃ L ∈ (dualTheory 𝒯).superclasses,
        Multiplicative.ofAdd a ∈ L ∧ Multiplicative.ofAdd b ∈ L) ↔
      (levelSetoidZMod A) a b := by
    rw [dualTheory_superclasses]
    constructor
    · rintro ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, ⟨a', ha', ha_eq⟩, ⟨b', hb', hb_eq⟩⟩
      have ha_c : (levelSetoidZMod A) a c := Multiplicative.ofAdd.injective ha_eq ▸ ha'
      have hb_c : (levelSetoidZMod A) b c := Multiplicative.ofAdd.injective hb_eq ▸ hb'
      exact (levelSetoidZMod A).trans ha_c ((levelSetoidZMod A).symm hb_c)
    · intro hab
      exact ⟨Multiplicative.ofAdd '' {x | (levelSetoidZMod A) x b},
        ⟨_, ⟨b, rfl⟩, rfl⟩, ⟨a, hab, rfl⟩, ⟨b, (levelSetoidZMod A).refl b, rfl⟩⟩
  rw [hrel]
  refine ⟨fun hab K hK ↦ hab (Φ (setSum ℂ K))
    (mem_fourierImageSubalgebra_iff.mpr ⟨setSum ℂ K, Submodule.subset_span ⟨K, hK, rfl⟩, rfl⟩),
    fun hK f hf ↦ ?_⟩
  obtain ⟨z, hz, hzf⟩ := mem_fourierImageSubalgebra_iff.mp hf
  rw [← hzf]
  clear hf hzf f
  induction hz using Submodule.span_induction with
  | mem _ hm => obtain ⟨K, hK', rfl⟩ := hm; exact hK K hK'
  | zero => simp
  | add _ _ _ _ hx hy => simp [map_add, hx, hy]
  | smul c _ _ hx => simp [map_smul, hx]

/-- **Involutivity of Fourier duality**: `dualTheory (dualTheory 𝒯) = 𝒯`. -/
@[simp]
theorem dualTheory_dualTheory {n : ℕ} [NeZero n]
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n))) :
    dualTheory (dualTheory 𝒯) = 𝒯 := by
  let Φ := zmodFourierAlgEquiv (isPrimitiveRoot_zmodPrimRoot n)
  let P_T : Set (Set (ZMod n)) := Set.image Multiplicative.toAdd '' 𝒯.superclasses
  have hP_T : Setoid.IsPartition P_T := by
    refine ⟨?_, fun a ↦ ?_⟩
    · rintro ⟨K, hK, hempty⟩
      exact 𝒯.isPartition_superclasses.1 (Set.image_eq_empty.mp hempty ▸ hK)
    · obtain ⟨K, ⟨hK, haK⟩, huniq⟩ := 𝒯.isPartition_superclasses.2 (Multiplicative.ofAdd a)
      refine ⟨Multiplicative.toAdd '' K, ⟨⟨K, hK, rfl⟩, ⟨_, haK, toAdd_ofAdd a⟩⟩, ?_⟩
      rintro _ ⟨⟨K', hK', rfl⟩, ⟨x, hxK', hxa⟩⟩
      rw [huniq K' ⟨hK', (show x = Multiplicative.ofAdd a by rw [← hxa, ofAdd_toAdd]) ▸ hxK'⟩]
  have hA_dual : fourierImageSubalgebra (dualTheory 𝒯) = constOnSubalgebraZMod P_T := by
    ext f
    rw [mem_fourierImageSubalgebra_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (mem_span_dualTheory_iff 𝒯 z).mp hz
    · intro hf
      exact ⟨Φ.symm f, (mem_span_dualTheory_iff 𝒯 _).mpr (by rwa [Φ.apply_symm_apply]),
        Φ.apply_symm_apply f⟩
  apply SupercharacterTheory.ext_superclasses
  rw [dualTheory_superclasses, hA_dual, levelSetoidZMod_constOnSubalgebraZMod hP_T]
  ext K
  simp only [P_T, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    have hEq : Multiplicative.ofAdd '' (Multiplicative.toAdd '' C) = C := by
      ext x; simp
    rwa [hEq]
  · intro hK
    refine ⟨Multiplicative.toAdd '' K, ⟨K, hK, rfl⟩, ?_⟩
    ext x; simp

/-- `dualTheory 𝒯` has the same number of superclasses as `𝒯`. -/
theorem card_dualTheory_superclasses {n : ℕ} [NeZero n]
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod n))) :
    Nat.card (dualTheory 𝒯).superclasses = Nat.card 𝒯.superclasses := by
  let Φ := zmodFourierAlgEquiv (isPrimitiveRoot_zmodPrimRoot n)
  let P_T : Set (Set (ZMod n)) := Set.image Multiplicative.toAdd '' 𝒯.superclasses
  have hP_T : Setoid.IsPartition P_T := by
    refine ⟨?_, fun a ↦ ?_⟩
    · rintro ⟨K, hK, hempty⟩
      exact 𝒯.isPartition_superclasses.1 (Set.image_eq_empty.mp hempty ▸ hK)
    · obtain ⟨K, ⟨hK, haK⟩, huniq⟩ := 𝒯.isPartition_superclasses.2 (Multiplicative.ofAdd a)
      refine ⟨Multiplicative.toAdd '' K, ⟨⟨K, hK, rfl⟩, ⟨_, haK, toAdd_ofAdd a⟩⟩, ?_⟩
      rintro _ ⟨⟨K', hK', rfl⟩, ⟨x, hxK', hxa⟩⟩
      rw [huniq K' ⟨hK', (show x = Multiplicative.ofAdd a by rw [← hxa, ofAdd_toAdd]) ▸ hxK'⟩]
  have hequiv : (schurSubalgebra (dualTheory 𝒯)) ≃ₗ[ℂ] constOnSubalgebraZMod P_T :=
    { toFun := fun z ↦ ⟨Φ z.val, (mem_span_dualTheory_iff 𝒯 z.val).mp z.property⟩
      invFun := fun f ↦ ⟨Φ.symm f.val,
        (mem_span_dualTheory_iff 𝒯 _).mpr (by rw [Φ.apply_symm_apply]; exact f.property)⟩
      left_inv := fun z ↦ Subtype.ext (Φ.symm_apply_apply z.val)
      right_inv := fun f ↦ Subtype.ext (Φ.apply_symm_apply f.val)
      map_add' := fun x y ↦ Subtype.ext (map_add Φ x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul Φ c x.val) }
  rw [← finrank_schurSubalgebra (dualTheory 𝒯), LinearEquiv.finrank_eq hequiv,
    finrank_constOnSubalgebraZMod hP_T]
  exact Nat.card_image_of_injective (Set.image_injective.mpr Multiplicative.toAdd.injective)
    𝒯.superclasses

/-- **Supernormality duality**: `H ≤ C_n` is `(dualTheory 𝒯)`-supernormal if and only if
`zmodAnnihilator H` is `𝒯`-supernormal. -/
theorem isSupernormal_dualTheory_iff {n : ℕ} [NeZero n]
    {𝒯 : SupercharacterTheory (Multiplicative (ZMod n))}
    {H : Subgroup (Multiplicative (ZMod n))} :
    (dualTheory 𝒯).IsSupernormal H ↔ 𝒯.IsSupernormal (zmodAnnihilator H) := by
  rw [isSupernormal_iff_isSuperclassUnion, isSuperclassUnion_iff_setSum_mem,
    mem_span_dualTheory_iff 𝒯, mem_constOnSubalgebraZMod_iff,
    SupercharacterTheory.isSupernormal_iff_forall_inter_nonempty_subset]
  have hcard0 : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  constructor
  · intro hΦ K hK ⟨x, hxK, hxH⟩ y hyK
    have heq := hΦ (Multiplicative.toAdd '' K) ⟨K, hK, rfl⟩
      (Multiplicative.toAdd x) ⟨x, hxK, rfl⟩ (Multiplicative.toAdd y) ⟨y, hyK, rfl⟩
    rw [zmodFourierAlgEquiv_setSum_subgroup, zmodFourierAlgEquiv_setSum_subgroup,
      ofAdd_toAdd, ofAdd_toAdd, Set.indicator_of_mem hxH] at heq
    by_contra hyH
    rw [Set.indicator_of_notMem hyH] at heq
    exact hcard0 heq
  · rintro hsub _ ⟨K, hK, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [zmodFourierAlgEquiv_setSum_subgroup, zmodFourierAlgEquiv_setSum_subgroup,
      ofAdd_toAdd, ofAdd_toAdd]
    by_cases hxH : x ∈ (zmodAnnihilator H : Set (Multiplicative (ZMod n)))
    · have hyH : y ∈ (zmodAnnihilator H : Set (Multiplicative (ZMod n))) :=
        hsub K hK ⟨x, hx, hxH⟩ hy
      rw [Set.indicator_of_mem hxH, Set.indicator_of_mem hyH]
    · have hyH : y ∉ (zmodAnnihilator H : Set (Multiplicative (ZMod n))) :=
        fun hm ↦ hxH (hsub K hK ⟨y, hy, hm⟩ hx)
      rw [Set.indicator_of_notMem hxH, Set.indicator_of_notMem hyH]

/-- **Extremal invariance**: `dualTheory (maximal C_n) = maximal C_n`. -/
@[simp]
theorem dualTheory_maximal {n : ℕ} [NeZero n] [Nontrivial (Multiplicative (ZMod n))] :
    dualTheory (SupercharacterTheory.maximal (Multiplicative (ZMod n))) =
      SupercharacterTheory.maximal (Multiplicative (ZMod n)) := by
  let C_n := Multiplicative (ZMod n)
  let 𝒟 := dualTheory (SupercharacterTheory.maximal C_n)
  have hcard : Nat.card 𝒟.superclasses = 2 := by
    rw [card_dualTheory_superclasses, SupercharacterTheory.card_superclasses_maximal]
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : C_n)
  obtain ⟨K₀, ⟨hK₀, hg₀K₀⟩, -⟩ := 𝒟.isPartition_superclasses.2 g₀
  have hK₀1 : K₀ ≠ {1} := fun h ↦ hg₀ (Set.mem_singleton_iff.mp (h ▸ hg₀K₀))
  have hK₀_eq : K₀ = ({1} : Set C_n)ᶜ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun hxK₀ hx1 ↦ hK₀1 (Setoid.eq_of_mem_eqv_class 𝒟.isPartition_superclasses.2
      hK₀ (hx1 ▸ hxK₀) 𝒟.singleton_one_mem_superclasses (Set.mem_singleton 1)), fun hx1 ↦ ?_⟩
    obtain ⟨C, ⟨hC, hxC⟩, -⟩ := 𝒟.isPartition_superclasses.2 x
    have hC1 : C ≠ {1} := fun h ↦ hx1 (Set.mem_singleton_iff.mp (h ▸ hxC))
    by_contra hxK₀
    have hCK₀ : C ≠ K₀ := fun h ↦ hxK₀ (h ▸ hxC)
    classical
    let _ : Fintype 𝒟.superclasses := Fintype.ofFinite 𝒟.superclasses
    have hcard_univ : (Finset.univ : Finset 𝒟.superclasses).card = 2 := by
      rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
    let c1 : 𝒟.superclasses := ⟨{1}, 𝒟.singleton_one_mem_superclasses⟩
    let c2 : 𝒟.superclasses := ⟨K₀, hK₀⟩
    let c3 : 𝒟.superclasses := ⟨C, hC⟩
    have hm1 : c1 ∉ ({c2, c3} : Finset 𝒟.superclasses) := by
      simp [c1, c2, c3, Subtype.ext_iff, Ne.symm hK₀1, Ne.symm hC1]
    have hm2 : c2 ∉ ({c3} : Finset 𝒟.superclasses) := by
      simp [c2, c3, Subtype.ext_iff, Ne.symm hCK₀]
    have h3 : 3 ≤ (Finset.univ : Finset 𝒟.superclasses).card := by
      calc
        3 = ({c1, c2, c3} : Finset 𝒟.superclasses).card := by
          rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
            Finset.card_singleton]
        _ ≤ (Finset.univ : Finset 𝒟.superclasses).card := Finset.card_le_univ _
    omega
  apply SupercharacterTheory.ext_superclasses
  rw [SupercharacterTheory.maximal_superclasses]
  ext C
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hC ↦ ?_, fun h ↦ h.elim (· ▸ 𝒟.singleton_one_mem_superclasses) (· ▸ hK₀_eq ▸ hK₀)⟩
  obtain ⟨x, hxC⟩ := 𝒟.nonempty_of_mem_superclasses hC
  by_cases hx1 : x = 1
  · exact Or.inl (Setoid.eq_of_mem_eqv_class 𝒟.isPartition_superclasses.2
      hC (hx1 ▸ hxC) 𝒟.singleton_one_mem_superclasses (Set.mem_singleton 1))
  · exact Or.inr (hK₀_eq ▸ Setoid.eq_of_mem_eqv_class 𝒟.isPartition_superclasses.2
      hC hxC hK₀ (hK₀_eq.symm ▸ hx1))

end PaperLib.RepresentationTheory.Rep.Supercharacter
