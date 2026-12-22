module

public import PaperLib.LinearAlgebra.Projectivization.Collineation.FundamentalTheorem

import PaperLib.FieldTheory.Finite.DicksonAlgebra
import PaperLib.FieldTheory.Galois.SemilinearGroup.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.Ring

/-!
# Finite-Field Power-Unit Cosets, Frobenius Automorphisms, and Affine-Line Rigidity

Arithmetic, Frobenius-automorphism, projective-collineation, and linearized-polynomial rigidity
results over finite fields:

1. **Coprime power-exponent unit cosets**: `gcd_pow_sub_one_of_coprime` and
   `pow_sub_one_eq_iff_mem_subfield_units` ($\gcd(s, [E : F]) = 1$ characterizes
   $u^{q^s-1} = v^{q^s-1}$ via $u \in F^\times v$), with sharpness witness
   `not_gcd_pow_sub_one_composite`.
2. **Wilson missing-unit products and `RingAut` Frobenius powers**: `prod_erase_units_eq_neg_inv`,
   `prod_erase_units_char_two`, `inv_prod_erase_units_char_two`, `charP_of_prime_dvd_natCard`,
   `charP_two_of_even_natCard`, `exists_pow_eq_natCard_of_charP`,
   `ringAut_eq_pow_prime_pow_finrank`, and `ringAut_eq_pow_prime_pow`.
3. **Affine coset preservation and semilinear rigidity**:
   `affine_coset_preserving_of_qFrob_quot_linear`, `isCollineation_of_affine_coset_preserving`,
   `semilinearEquiv_of_affine_coset_preserving`, `affine_coset_preserving_of_ne`, and
   `not_exists_semilinear_qLinearized_pow_rel`.

## Main results

* `PaperLib.FiniteField.gcd_pow_sub_one_of_coprime`
* `PaperLib.FiniteField.pow_sub_one_eq_iff_mem_subfield_units`
* `PaperLib.FiniteField.prod_erase_units_eq_neg_inv`
* `PaperLib.FiniteField.prod_erase_units_char_two`
* `PaperLib.FiniteField.inv_prod_erase_units_char_two`
* `PaperLib.FiniteField.charP_of_prime_dvd_natCard`
* `PaperLib.FiniteField.charP_two_of_even_natCard`
* `PaperLib.FiniteField.exists_pow_eq_natCard_of_charP`
* `PaperLib.FiniteField.ringAut_eq_pow_prime_pow_finrank`
* `PaperLib.FiniteField.ringAut_eq_pow_prime_pow`
* `PaperLib.FiniteField.affine_coset_preserving_of_qFrob_quot_linear`
* `PaperLib.Projectivization.isCollineation_of_affine_coset_preserving`
* `PaperLib.Projectivization.semilinearEquiv_of_affine_coset_preserving`
* `PaperLib.Projectivization.affine_coset_preserving_of_ne`
* `PaperLib.FiniteField.not_exists_semilinear_qLinearized_pow_rel`
* `PaperLib.FiniteField.not_gcd_pow_sub_one_composite`

## References

* Sam Adriaensen, Simeon Ball, *On additive MDS codes with linear projections*, arXiv:2209.09767
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Projectivization _root_.FiniteField
open scoped LinearAlgebra.Projectivization Projectivization

namespace FiniteField

/-! ### 1. Coprime power-exponent greatest common divisors and unit cosets -/

section GcdAndUnitCoset

private lemma sub_one_dvd_pow_sub_one (q n : ℕ) : q - 1 ∣ q ^ n - 1 := by
  simpa using Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd n)

/-- For coprime exponents $\gcd(s, h) = 1$, $\gcd(q^s - 1, q^h - 1) = q - 1$. -/
theorem gcd_pow_sub_one_of_coprime {q s h : ℕ} (hcop : Nat.Coprime s h) :
    Nat.gcd (q ^ s - 1) (q ^ h - 1) = q - 1 := by
  rw [Nat.pow_sub_one_gcd_pow_sub_one, hcop.gcd_eq_one, pow_one]

/-- In a finite field extension $E / F$ of degree $h := [E : F]$ with $q := |F|$ and
$\gcd(s, h) = 1$, units $u, v \in E^\times$ satisfy $u^{q^s - 1} = v^{q^s - 1}$ if and only if
$u = \iota_{F \to E}(a) v$ for some $a \in F^\times$. -/
theorem pow_sub_one_eq_iff_mem_subfield_units {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {s : ℕ}
    (hcop : Nat.Coprime s (Module.finrank F E)) (u v : Eˣ) :
    u ^ (Nat.card F ^ s - 1) = v ^ (Nat.card F ^ s - 1) ↔
      ∃ a : Fˣ, u = Units.map (algebraMap F E : F →* E) a * v := by
  classical
  have : Module.Finite F E := Module.Finite.of_finite
  let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite E
  set q : ℕ := Nat.card F; set h : ℕ := Module.finrank F E
  have hq2 : 2 ≤ q := Finite.one_lt_card (α := F)
  have hcardF : Fintype.card Fˣ = q - 1 := by rw [Fintype.card_units, ← Nat.card_eq_fintype_card]
  have hcardE : Fintype.card Eˣ = q ^ h - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F) (V := E)]
  constructor
  · intro huv
    set w : Eˣ := u * v⁻¹
    have hw_s : w ^ (q ^ s - 1) = 1 := by rw [mul_pow, inv_pow, huv, mul_inv_cancel]
    have hw_h : w ^ (q ^ h - 1) = 1 := hcardE ▸ pow_card_eq_one
    have hw_q : w ^ (q - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp <| by
      rw [← gcd_pow_sub_one_of_coprime hcop]
      exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hw_s) (orderOf_dvd_of_pow_eq_one hw_h)
    let P : Polynomial E := Polynomial.X ^ (q - 1) - 1
    have hP_deg : P.natDegree = q - 1 := by
      rw [show P = Polynomial.X ^ (q - 1) - Polynomial.C (1 : E) by simp [P],
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow (q - 1)
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
    have hP_ne : P ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
    let S : Finset E := Finset.univ.image (fun a : Fˣ ↦ algebraMap F E (a : F))
    have hS_card : S.card = q - 1 := by
      rw [Finset.card_image_of_injective _ fun a b hab ↦
        Units.ext ((algebraMap F E).injective hab), Finset.card_univ, hcardF]
    have hS_sub : S ⊆ P.roots.toFinset := fun x hx ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]
      have haq : a ^ (q - 1) = 1 := hcardF ▸ pow_card_eq_one
      rw [← map_pow, ← Units.val_pow_eq_pow_val, haq, Units.val_one, map_one, sub_self]
    have hroots_le : P.roots.toFinset.card ≤ q - 1 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans_eq hP_deg)
    have hS_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hw_root : (w : E) ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, ← Units.val_pow_eq_pow_val, hw_q, Units.val_one, sub_self]
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hS_eq ▸ hw_root)
    exact ⟨a, (mul_inv_eq_iff_eq_mul.mp (Units.ext ha.symm))⟩
  · rintro ⟨a, rfl⟩
    rw [mul_pow]
    obtain ⟨k, hk⟩ := sub_one_dvd_pow_sub_one q s
    have haq : a ^ (q - 1) = 1 := hcardF ▸ pow_card_eq_one
    rw [← map_pow, hk, pow_mul, haq, one_pow, map_one, one_mul]

end GcdAndUnitCoset

/-! ### 2. Wilson's missing-unit product and Frobenius representation of `RingAut` -/

section WilsonAndRingAut

/-- In any finite field $E$, the product of all units omitting a single unit $c \in E^\times$
equals $-c^{-1}$. -/
theorem prod_erase_units_eq_neg_inv {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (c : Eˣ) :
    ∏ x ∈ Finset.univ.erase c, x = -c⁻¹ := by
  have hmul : c * ∏ x ∈ Finset.univ.erase c, x = -1 :=
    (Finset.mul_prod_erase Finset.univ (fun x : Eˣ ↦ x) (Finset.mem_univ c)).trans
      prod_univ_units_id_eq_neg_one
  rw [← inv_mul_cancel_left c (∏ x ∈ Finset.univ.erase c, x), hmul, mul_neg, mul_one]

/-- In a finite field $E$ of characteristic $2$, the product of all units omitting $c \in E^\times$
equals $c^{-1}$. -/
theorem prod_erase_units_char_two {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [CharP E 2] (c : Eˣ) :
    ∏ x ∈ Finset.univ.erase c, x = c⁻¹ := by
  rw [prod_erase_units_eq_neg_inv c]
  exact Units.ext (by simp [CharTwo.neg_eq])

/-- In a finite field $E$ of characteristic $2$, the inverse of the product of all units omitting
$c \in E^\times$ equals $c$ in $E$. -/
theorem inv_prod_erase_units_char_two {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    [CharP E 2] (c : Eˣ) :
    (∏ x ∈ Finset.univ.erase c, (x : E))⁻¹ = (c : E) := by
  have h : (∏ x ∈ Finset.univ.erase c, x)⁻¹ = c := by
    rw [prod_erase_units_char_two c, inv_inv]
  simpa only [Units.coeHom_apply, map_inv, map_prod] using congrArg (Units.coeHom E) h

/-- Every prime dividing the cardinality of a finite field $F$ is the characteristic of $F$. -/
theorem charP_of_prime_dvd_natCard {F : Type*} [Field F] [Finite F] {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ Nat.card F) : CharP F p := by
  let _ := Fintype.ofFinite F
  obtain ⟨q, hq_char, n, hq_prime, hcard⟩ := card' (K := F)
  have hqp : q = p := by
    have hp_dvd_qn : p ∣ q ^ (n : ℕ) := by
      rwa [← hcard, ← Nat.card_eq_fintype_card]
    have hd := (Nat.dvd_prime hq_prime).mp (hp.dvd_of_dvd_pow hp_dvd_qn)
    exact (hd.resolve_left hp.ne_one).symm
  exact hqp ▸ hq_char

/-- Every finite field $F$ of even order has characteristic $2$. -/
theorem charP_two_of_even_natCard {F : Type*} [Field F] [Finite F]
    (heven : Even (Nat.card F)) : CharP F 2 :=
  charP_of_prime_dvd_natCard Nat.prime_two (even_iff_two_dvd.mp heven)

/-- Every finite field $F$ of prime characteristic $p$ has cardinality $p^e$ for some $e \ge 1$. -/
theorem exists_pow_eq_natCard_of_charP {F : Type*} [Field F] [Finite F] {p : ℕ}
    (hp : p.Prime) [CharP F p] :
    ∃ e : ℕ, 1 ≤ e ∧ Nat.card F = p ^ e := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  exact ⟨Module.finrank (ZMod p) F, Module.finrank_pos, (pow_finrank_eq_natCard p F).symm⟩

/-- Every ring automorphism $\sigma \in \mathrm{Aut}(F)$ of a finite field $F$ over $\mathbb{F}_p$
is given by $x \mapsto x^{p^m}$ for some $0 \le m < [F : \mathbb{F}_p]$. -/
theorem ringAut_eq_pow_prime_pow_finrank {F : Type*} [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (σ : RingAut F) :
    ∃ m : ℕ, m < Module.finrank (ZMod p) F ∧ ∀ x : F, σ x = x ^ (p ^ m) := by
  set e : ℕ := Module.finrank (ZMod p) F
  have he_pos : 0 < e := Module.finrank_pos
  let τ : Gal(F/ZMod p) := PaperLib.SemilinearGroup.ringAutEquivGalZMod p F σ
  let φ : Gal(F/ZMod p) := frobeniusAlgEquivOfAlgebraic (ZMod p) F
  have hzpowers : Subgroup.zpowers φ = ⊤ := Subgroup.eq_top_of_card_eq _ <| by
    rw [Nat.card_zpowers, orderOf_frobeniusAlgEquivOfAlgebraic, IsGalois.card_aut_eq_finrank]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hzpowers ▸ Subgroup.mem_top τ)
  have hord : orderOf φ = e := orderOf_frobeniusAlgEquivOfAlgebraic (K := ZMod p) (L := F)
  set m : ℕ := (k % (e : ℤ)).toNat
  have hm_cast : (m : ℤ) = k % (e : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
  have hm_lt_int : k % (e : ℤ) < (e : ℤ) := Int.emod_lt_of_pos k (by omega)
  have hφm : φ ^ m = τ := by
    have he_z : (m : ℤ) ≡ k [ZMOD (e : ℤ)] := hm_cast ▸ Int.mod_modEq k (e : ℤ)
    rw [← zpow_natCast φ m, zpow_eq_zpow_iff_modEq.mpr (hord ▸ he_z), hk]
  refine ⟨m, by omega, fun x ↦ ?_⟩
  have h1 : σ x = (φ ^ m) x := by
    rw [hφm]; exact (PaperLib.SemilinearGroup.ringAutEquivGalZMod_apply p F σ x).symm
  have h3 : (φ ^ m) x = (⇑φ)^[m] x := by
    clear h1 hφm hk τ
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, Function.iterate_succ_apply', ih]
  rw [h1, h3, congrFun (coe_frobeniusAlgEquivOfAlgebraic_iterate (K := ZMod p) (L := F) m) x,
    ZMod.card p]

/-- Every ring automorphism $\sigma \in \mathrm{Aut}(F)$ of a finite field $F$ of prime
characteristic $p$ is given by $x \mapsto x^{p^m}$ for some $m$ with $p^m < |F|$. -/
theorem ringAut_eq_pow_prime_pow {F : Type*} [Field F] [Finite F] {p : ℕ}
    (hp : p.Prime) [CharP F p] (σ : RingAut F) :
    ∃ m : ℕ, p ^ m < Nat.card F ∧ ∀ x : F, σ x = x ^ (p ^ m) := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  obtain ⟨m, hm, hσ⟩ := ringAut_eq_pow_prime_pow_finrank p σ
  refine ⟨m, ?_, hσ⟩
  rw [← pow_finrank_eq_natCard p F]
  exact Nat.pow_lt_pow_right hp.one_lt hm

end WilsonAndRingAut

/-! ### 3. Affine coset preservation from linearized difference-quotient relations -/

section CosetPreservation

/-- If a bijection $f : E \simeq E$ and an $F$-linear map $\Theta_k : E \to_F E$ satisfy
injectivity of $y_k(c) := (f(c) - f(k)) / (c - k)$ on $E \setminus \{k\}$ and
$(f(c) - f(k))^{q^s} / (c - k) = \Theta_k(y_k(c))$ for all $c \ne k$ (where $q := |F|$ and
$\gcd(s, [E : F]) = 1$), then $f$ preserves punctured $F$-affine lines through $k$. -/
theorem affine_coset_preserving_of_qFrob_quot_linear {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] {s : ℕ}
    (hcop : Nat.Coprime s (Module.finrank F E))
    {f : E ≃ E} {k : E} {Θk : E →ₗ[F] E}
    (hinj : Set.InjOn (fun c : E ↦ (f c - f k) / (c - k)) {k}ᶜ)
    (hrel : ∀ c : E, c ≠ k →
      (f c - f k) ^ (Nat.card F ^ s) / (c - k) = Θk ((f c - f k) / (c - k))) :
    ∀ c : E, c ≠ k → ∀ μ : Fˣ, ∃ ν : Fˣ,
      f ((1 - (μ : F)) • k + (μ : F) • c) - f k = (ν : F) • (f c - f k) := by
  classical
  have : Module.Finite F E := Module.Finite.of_finite
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  set q : ℕ := Nat.card F
  have hq2 : 2 ≤ q := Finite.one_lt_card (α := F)
  have hqs_pos : 1 ≤ q ^ s := Nat.one_le_pow s q (by omega)
  have ha_pow : ∀ (n : ℕ) (a : Fˣ), (a : F) ^ (q ^ n) = (a : F) := by
    intro n a
    have haq : (a : F) ^ q = (a : F) := by simpa [q] using (pow_card (a : F))
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, ih, haq]
  have hsub_ne : ∀ {c : E}, c ≠ k → c - k ≠ 0 := fun hc ↦ sub_ne_zero.mpr hc
  have hfc_ne : ∀ {c : E}, c ≠ k → f c - f k ≠ 0 := fun hc ↦ sub_ne_zero.mpr (f.injective.ne hc)
  let yk : {c : E // c ≠ k} → Eˣ := fun c ↦
    Units.mk0 ((f c.val - f k) / (c.val - k)) (div_ne_zero (hfc_ne c.property) (hsub_ne c.property))
  have hyk_bij : Function.Bijective yk := (Fintype.bijective_iff_injective_and_card yk).mpr
    ⟨fun c₁ c₂ h12 ↦ Subtype.ext (hinj c₁.property c₂.property
        (congrArg Units.val h12)), Fintype.card_congr
      { toFun := fun c ↦ Units.mk0 (c.val - k) (hsub_ne c.property)
        invFun := fun z ↦ ⟨k + (z : E), fun h ↦ z.ne_zero (by linear_combination h)⟩
        left_inv := fun _ ↦ Subtype.ext (by simp)
        right_inv := fun _ ↦ Units.ext (by simp) }⟩
  have hΘ_ne : ∀ y : Eˣ, Θk (y : E) ≠ 0 := fun y ↦ by
    obtain ⟨c, hc⟩ := hyk_bij.2 y
    have hrel_c := hrel c.val c.property
    rw [show (f c.val - f k) / (c.val - k) = (y : E) from congrArg Units.val hc] at hrel_c
    rw [← hrel_c]; exact div_ne_zero (pow_ne_zero _ (hfc_ne c.property)) (hsub_ne c.property)
  let Φk : Eˣ → Eˣ := fun y ↦
    Units.mk0 (Θk (y : E) / (y : E) ^ (q ^ s)) (div_ne_zero (hΘ_ne y) (pow_ne_zero _ y.ne_zero))
  let p : Eˣ →* Eˣ :=
    { toFun := fun z ↦ z ^ (q ^ s - 1), map_one' := one_pow _, map_mul' := fun a b ↦ mul_pow a b _ }
  have hΦ_yk : ∀ c : {c : E // c ≠ k}, Φk (yk c) = p (Units.mk0 (c.val - k) (hsub_ne c.property)) :=
    fun c ↦ Units.ext <| by
      simp only [Φk, p, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, Units.val_pow_eq_pow_val]
      have hrel_c : (f c.val - f k) ^ (q ^ s) / (c.val - k) = Θk (yk c : E) := hrel c.val c.property
      have hpow_split : (c.val - k) ^ (q ^ s) = (c.val - k) ^ (q ^ s - 1) * (c.val - k) := by
        rw [← pow_succ, Nat.sub_add_cancel hqs_pos]
      rw [← hrel_c, show (yk c : E) = (f c.val - f k) / (c.val - k) from rfl, div_pow, hpow_split]
      field_simp [hfc_ne c.property, hsub_ne c.property]
  let H : Subgroup Eˣ := (Units.map (algebraMap F E : F →* E)).range
  have hker_eq : p.ker = H := by
    ext z
    have h1 : (p z = 1) ↔ (z ^ (q ^ s - 1) = (1 : Eˣ) ^ (q ^ s - 1)) := by simp [p]
    rw [MonoidHom.mem_ker, h1, pow_sub_one_eq_iff_mem_subfield_units hcop z 1]
    simp [H, eq_comm]
  have hΦ_H : ∀ (a : Fˣ) (y : Eˣ), Φk (Units.map (algebraMap F E : F →* E) a * y) = Φk y :=
    fun a y ↦ Units.ext <| by
      simp only [Φk, Units.val_mk0, Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass]
      have hsmul : Θk (algebraMap F E (a : F) * (y : E)) = algebraMap F E (a : F) * Θk (y : E) :=
        by rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
      have haE_ne : algebraMap F E (a : F) ≠ 0 := by
        simpa only [map_zero] using (algebraMap F E).injective.ne a.ne_zero
      rw [hsmul, mul_pow, ← map_pow, ha_pow s a, mul_div_mul_left _ _ haE_ne]
  have hΦ_mem : ∀ y : Eˣ, Φk y ∈ p.range := fun y ↦ by
    obtain ⟨c, hc⟩ := hyk_bij.2 y; rw [← hc, hΦ_yk]; exact ⟨_, rfl⟩
  let Φbar : Eˣ ⧸ H → p.range :=
    Quotient.lift (fun y ↦ ⟨Φk y, hΦ_mem y⟩) fun y₁ y₂ hrel_y ↦ Subtype.ext <| by
      change Φk y₁ = Φk y₂
      obtain ⟨a, ha⟩ := (QuotientGroup.leftRel_apply).mp hrel_y
      rw [inv_mul_eq_iff_eq_mul.mp ha.symm, mul_comm y₁, hΦ_H]
  have hΦbar_surj : Function.Surjective Φbar := by
    rintro ⟨w, z, rfl⟩
    have hz_ne : k + (z : E) ≠ k := fun h ↦ z.ne_zero (by linear_combination h)
    refine ⟨QuotientGroup.mk (yk ⟨k + (z : E), hz_ne⟩), Subtype.ext ?_⟩
    change Φk (yk ⟨k + (z : E), hz_ne⟩) = p z; rw [hΦ_yk]; congr 1; exact Units.ext (by simp)
  have hΦbar_inj : Function.Injective Φbar := by
    let _ := Fintype.ofFinite (Eˣ ⧸ H); let _ := Fintype.ofFinite p.range
    have hcard_quot : Nat.card (Eˣ ⧸ H) = Nat.card p.range := by
      have h_eq := Nat.card_congr (QuotientGroup.quotientKerEquivRange p).toEquiv
      rwa [hker_eq] at h_eq
    exact ((Fintype.bijective_iff_surjective_and_card Φbar).mpr
      ⟨hΦbar_surj, by simpa only [Nat.card_eq_fintype_card] using hcard_quot⟩).1
  intro c hc μ
  set c' : E := (1 - (μ : F)) • k + (μ : F) • c
  have hc'_sub : c' - k = (μ : F) • (c - k) := by simp only [c', sub_smul, one_smul, smul_sub]; abel
  have hc'_ne : c' ≠ k := fun heq ↦
    (smul_eq_zero.mp (by rw [← hc'_sub, heq, sub_self])).elim μ.ne_zero (hsub_ne hc)
  have hpc' : p (Units.mk0 (c' - k) (hsub_ne hc'_ne)) = p (Units.mk0 (c - k) (hsub_ne hc)) :=
    Units.ext <| by
      simp only [p, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val, Units.val_mk0]
      rw [hc'_sub, Algebra.smul_def, mul_pow, ← map_pow]
      obtain ⟨m, hm⟩ := sub_one_dvd_pow_sub_one q s
      have hμq : μ ^ (q - 1) = 1 :=
        (show Fintype.card Fˣ = q - 1 by rw [Fintype.card_units, ← Nat.card_eq_fintype_card]) ▸
          pow_card_eq_one
      have hμqs : (μ : F) ^ (q ^ s - 1) = 1 := by
        rw [hm, pow_mul, ← Units.val_pow_eq_pow_val, hμq, Units.val_one, one_pow]
      rw [hμqs, map_one, one_mul]
  have hΦ_eq : Φbar (QuotientGroup.mk (yk ⟨c, hc⟩)) =
      Φbar (QuotientGroup.mk (yk ⟨c', hc'_ne⟩)) := by
    apply Subtype.ext; change Φk (yk ⟨c, hc⟩) = Φk (yk ⟨c', hc'_ne⟩); rw [hΦ_yk, hΦ_yk, hpc']
  obtain ⟨lam, hlam⟩ := QuotientGroup.eq.mp (hΦbar_inj hΦ_eq)
  have hy_eq : (yk ⟨c', hc'_ne⟩ : E) = algebraMap F E (lam : F) * (yk ⟨c, hc⟩ : E) := by
    have hprod : yk ⟨c', hc'_ne⟩ = Units.map (algebraMap F E : F →* E) lam * yk ⟨c, hc⟩ := by
      rw [inv_mul_eq_iff_eq_mul.mp hlam.symm, mul_comm]
    simpa only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass] using congrArg Units.val hprod
  refine ⟨μ * lam, ?_⟩
  have h1 : f c' - f k =
      (algebraMap F E (lam : F) * ((f c - f k) / (c - k))) * (c' - k) := by
    change (f c' - f k) / (c' - k) = algebraMap F E (lam : F) * ((f c - f k) / (c - k)) at hy_eq
    rw [← hy_eq]; exact (div_mul_cancel₀ _ (hsub_ne hc'_ne)).symm
  rw [h1, hc'_sub, Algebra.smul_def, Algebra.smul_def, Units.val_mul, map_mul]
  have hc_ne : c - k ≠ 0 := hsub_ne hc; field_simp [hc_ne]

end CosetPreservation

/-! ### 4. Base-`q` non-existence of semilinear `q`-linearized quotient relations -/

section BaseQContradiction

private lemma add_pow_two_pow {E : Type*} [CommRing E] (h2 : (2 : E) = 0) :
    ∀ (k : ℕ) (x y : E), (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k)
  | 0, x, y => by simp
  | k + 1, x, y => by
    rw [pow_succ, pow_mul, pow_mul, pow_mul, add_pow_two_pow h2 k x y]
    have hexp : ∀ u v : E, (u + v) ^ 2 = u ^ 2 + v ^ 2 + 2 * (u * v) := fun u v ↦ by ring
    rw [hexp, h2, zero_mul, add_zero]

private lemma sum_pow_two_pow {E ι : Type*} [CommRing E] (h2 : (2 : E) = 0)
    (s : Finset ι) (g : ι → E) (k : ℕ) :
    (∑ i ∈ s, g i) ^ (2 ^ k) = ∑ i ∈ s, g i ^ (2 ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero k (by decide : 2 ≠ 0))]
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_pow_two_pow h2, ih, Finset.sum_insert ha]

private def baseQVal (q h : ℕ) (u : Fin h → ℕ) : ℕ :=
  ∑ t : Fin h, u t * q ^ (t : ℕ)

private lemma baseQVal_prefix_lt {q h : ℕ} (hq : 0 < q) (u : Fin h → ℕ) :
    ∀ k : ℕ, k ≤ h → (∀ t : Fin h, (t : ℕ) < k → u t < q) →
      ∑ t ∈ Finset.univ.filter (fun t : Fin h ↦ (t : ℕ) < k), u t * q ^ (t : ℕ) < q ^ k
  | 0, _, _ => by simp
  | k + 1, hk, hu => by
    have ih := baseQVal_prefix_lt hq u k (Nat.le_of_succ_le hk)
      (fun t ht ↦ hu t (Nat.lt_succ_of_lt ht))
    let kFin : Fin h := ⟨k, hk⟩
    have hsplit : Finset.univ.filter (fun t : Fin h ↦ (t : ℕ) < k + 1) =
        insert kFin (Finset.univ.filter (fun t : Fin h ↦ (t : ℕ) < k)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, kFin]; omega
    rw [hsplit, Finset.sum_insert (by simp [kFin])]
    have hterm : u kFin * q ^ (kFin : ℕ) ≤ (q - 1) * q ^ k :=
      Nat.mul_le_mul_right (q ^ k) (Nat.le_pred_of_lt (hu kFin (by simp [kFin])))
    have hsucc : q ^ k + (q - 1) * q ^ k = q ^ (k + 1) := by
      rw [show q ^ k + (q - 1) * q ^ k = (1 + (q - 1)) * q ^ k by ring,
        show 1 + (q - 1) = q by omega, pow_succ']
    omega

private lemma baseQVal_lt_pow_sub_one {q h : ℕ} (hq : 1 < q) {u : Fin h → ℕ}
    (hu : ∀ t : Fin h, u t < q) (ht0 : ∃ t₀ : Fin h, u t₀ < q - 1) :
    baseQVal q h u < q ^ h - 1 := by
  obtain ⟨t₀, ht₀⟩ := ht0
  have hsum_top : ∑ t : Fin h, (q - 1) * q ^ (t : ℕ) = q ^ h - 1 := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ q ^ i)]
    zify [show 1 ≤ q by omega, Nat.one_le_pow h q (by omega)]
    simpa [mul_comm] using (geom_sum_mul (q : ℤ) h)
  rw [baseQVal, ← hsum_top]
  exact Finset.sum_lt_sum (fun t _ ↦ Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (hu t)))
    ⟨t₀, Finset.mem_univ t₀, Nat.mul_lt_mul_of_pos_right ht₀ (pow_pos (by omega) _)⟩

private lemma baseQVal_inj {q h : ℕ} (hq : 0 < q) {u v : Fin h → ℕ}
    (hu : ∀ t : Fin h, u t < q) (hv : ∀ t : Fin h, v t < q)
    (heq : baseQVal q h u = baseQVal q h v) : u = v := by
  classical
  by_contra hne
  let S : Finset (Fin h) := Finset.univ.filter (fun t : Fin h ↦ u t ≠ v t)
  have hS : S.Nonempty := by
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  let k : Fin h := S.max' hS
  have hk_ne : u k ≠ v k := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  let P_lt := Finset.univ.filter (fun t : Fin h ↦ (t : ℕ) < (k : ℕ))
  let P_gt := Finset.univ.filter (fun t : Fin h ↦ (k : ℕ) < (t : ℕ))
  have hdisj : Disjoint (insert k P_lt) P_gt := Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, P_lt, P_gt,
      Fin.ext_iff] at ht1 ht2; omega
  have huniv : Finset.univ = insert k P_lt ∪ P_gt := by
    ext t; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_filter,
      true_and, P_lt, P_gt, Fin.ext_iff, true_iff]; omega
  have hsplit : ∀ w : Fin h → ℕ, baseQVal q h w =
      (∑ t ∈ P_lt, w t * q ^ (t : ℕ)) + w k * q ^ (k : ℕ) + ∑ t ∈ P_gt, w t * q ^ (t : ℕ) :=
    fun w ↦ by
      rw [baseQVal]
      conv_lhs => rw [huniv, Finset.sum_union hdisj, Finset.sum_insert (by simp [P_lt])]
      ring
  have hsum_gt : ∑ t ∈ P_gt, u t * q ^ (t : ℕ) = ∑ t ∈ P_gt, v t * q ^ (t : ℕ) :=
    Finset.sum_congr rfl fun t ht ↦ by
      suffices u t = v t by rw [this]
      by_contra hne'
      exact not_le_of_gt (Finset.mem_filter.mp ht).2
        (Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne'⟩))
  have hlt_u : ∑ t ∈ P_lt, u t * q ^ (t : ℕ) < q ^ (k : ℕ) :=
    baseQVal_prefix_lt hq u (k : ℕ) (Nat.le_of_lt k.isLt) (fun t _ ↦ hu t)
  have hlt_v : ∑ t ∈ P_lt, v t * q ^ (t : ℕ) < q ^ (k : ℕ) :=
    baseQVal_prefix_lt hq v (k : ℕ) (Nat.le_of_lt k.isLt) (fun t _ ↦ hv t)
  rw [hsplit u, hsplit v, hsum_gt] at heq
  rcases lt_or_gt_of_ne hk_ne with huk | hvk
  · have hmul : (u k + 1) * q ^ (k : ℕ) ≤ v k * q ^ (k : ℕ) := Nat.mul_le_mul_right _ huk
    have hadd : u k * q ^ (k : ℕ) + q ^ (k : ℕ) = (u k + 1) * q ^ (k : ℕ) := by ring
    omega
  · have hmul : (v k + 1) * q ^ (k : ℕ) ≤ u k * q ^ (k : ℕ) := Nat.mul_le_mul_right _ hvk
    have hadd : v k * q ^ (k : ℕ) + q ^ (k : ℕ) = (v k + 1) * q ^ (k : ℕ) := by ring
    omega

private def lhsTuple (d : ℕ) {h : ℕ} (r : Fin h) : Fin h → ℕ :=
  fun t ↦ if t = r then d else 0

private def eTuple (q d : ℕ) {h : ℕ} [NeZero h] (i j : Fin h) : Fin h → ℕ :=
  fun t ↦
    if j = 0 then if t = i then d else 0
    else if i = 0 then if t = 0 then 1 else if t = j then d - 1 else 0
    else
      let r := i + j
      if j < r then
        if t = r then d - 1 else if j ≤ t ∧ t < r then q - 1 else if t = 0 then 1 else 0
      else if t = r then d else if j ≤ t then q - 1 else 0

private lemma lhsTuple_lt_sub_one {q d h : ℕ} (hq : 4 ≤ q) (hdq : d ≤ q - 2)
    (hh2 : 2 ≤ h) (r : Fin h) :
    (∀ t : Fin h, lhsTuple d r t < q) ∧ ∃ t₀ : Fin h, lhsTuple d r t₀ < q - 1 := by
  refine ⟨fun t ↦ by by_cases ht : t = r <;> simp [lhsTuple, ht] <;> omega, ?_⟩
  by_cases hr : r = ⟨0, by omega⟩
  · exact ⟨⟨1, by omega⟩, by simp [lhsTuple, hr, Fin.ext_iff]; omega⟩
  · exact ⟨⟨0, by omega⟩, by simp [lhsTuple, Ne.symm hr]; omega⟩

private lemma baseQVal_lhsTuple {q d h : ℕ} (r : Fin h) :
    baseQVal q h (lhsTuple d r) = d * q ^ (r : ℕ) := by
  rw [baseQVal, Finset.sum_eq_single r]
  · simp [lhsTuple]
  · intro t _ ht; simp [lhsTuple, ht]
  · intro hr; exact False.elim (hr (Finset.mem_univ r))

private lemma eTuple_lt_sub_one {q d h : ℕ} [NeZero h] (hq : 4 ≤ q) (hd2 : 2 ≤ d) (hdq : d ≤ q - 2)
    (hh2 : 2 ≤ h) (i j : Fin h) :
    (∀ t : Fin h, eTuple q d i j t < q) ∧ ∃ t₀ : Fin h, eTuple q d i j t₀ < q - 1 := by
  refine ⟨fun t ↦ by dsimp only [eTuple]; split_ifs <;> omega, ?_⟩
  by_cases hj0 : j = 0
  · obtain ⟨t₀, ht₀⟩ := (lhsTuple_lt_sub_one hq hdq hh2 i).2
    exact ⟨t₀, by simpa [eTuple, hj0, lhsTuple] using ht₀⟩
  · by_cases hi0 : i = 0
    · exact ⟨0, by simp [eTuple, hj0, hi0]; omega⟩
    · set r := i + j
      by_cases hjr : j < r
      · have h0_ne_r : (0 : Fin h) ≠ r := fun h0r ↦ by
          have : (j : ℕ) < (0 : Fin h).val := h0r ▸ hjr; simp at this
        have h0_not : ¬ (j ≤ (0 : Fin h)) := fun h0j ↦ hj0 (Fin.ext (Nat.eq_zero_of_le_zero h0j))
        exact ⟨0, by simp [eTuple, hj0, hi0, r, hjr, h0_ne_r, h0_not]; omega⟩
      · exact ⟨r, by simp [eTuple, hj0, hi0, r, hjr]; omega⟩

private lemma sum_Ico_pred_mul_pow (q a b : ℕ) (hq : 1 ≤ q) (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (q - 1) * q ^ t = q ^ b - q ^ a := by
  have hle : q ^ a ≤ q ^ b := Nat.pow_le_pow_right hq hab
  zify [hq, hle]
  have hgeom : ∀ n : ℕ, ((q : ℤ) - 1) * ∑ t ∈ Finset.range n, (q : ℤ) ^ t = (q : ℤ) ^ n - 1 :=
    fun n ↦ by simpa [mul_comm] using geom_sum_mul (q : ℤ) n
  have hsplit : ∑ t ∈ Finset.range b, (q : ℤ) ^ t =
      (∑ t ∈ Finset.range a, (q : ℤ) ^ t) + ∑ t ∈ Finset.Ico a b, (q : ℤ) ^ t := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le a) hab).symm
  rw [← Finset.mul_sum, show ∑ i ∈ Finset.Ico a b, (q : ℤ) ^ i =
      ∑ t ∈ Finset.range b, (q : ℤ) ^ t - ∑ t ∈ Finset.range a, (q : ℤ) ^ t from
    eq_sub_of_add_eq' hsplit.symm, mul_sub, hgeom b, hgeom a]
  ring

private lemma sum_fin_ite_Ico (q h a b : ℕ) (hq : 1 ≤ q) (hab : a ≤ b) (hbh : b ≤ h) :
    ∑ t : Fin h, (if a ≤ (t : ℕ) ∧ (t : ℕ) < b then (q - 1) * q ^ (t : ℕ) else 0) =
      q ^ b - q ^ a := by
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ if a ≤ t ∧ t < b then (q - 1) * q ^ t else 0),
    ← Finset.sum_filter]
  have hfilt : Finset.filter (fun t ↦ a ≤ t ∧ t < b) (Finset.range h) = Finset.Ico a b := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hfilt, sum_Ico_pred_mul_pow q a b hq hab]

private lemma pow_eTuple_eq {E : Type*} [Field E] {q d h : ℕ} [NeZero h] (hq : 4 ≤ q)
    (hd2 : 2 ≤ d) {c : E} (hc_ord : c ^ (q ^ h - 1) = 1) (i j : Fin h) :
    c ^ (1 + (d * q ^ (i : ℕ) - 1) * q ^ (j : ℕ)) = c ^ baseQVal q h (eTuple q d i j) := by
  have hq_ge1 : 1 ≤ q := by omega
  have hdqi : 1 ≤ d * q ^ (i : ℕ) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by omega) (pow_pos (by omega) _))
  by_cases hj0 : j = 0
  · subst hj0
    have hval : baseQVal q h (eTuple q d i 0) = d * q ^ (i : ℕ) := by
      rw [show eTuple q d i 0 = lhsTuple d i from funext fun t ↦ by simp [eTuple, lhsTuple],
        baseQVal_lhsTuple]
    have hexp : 1 + (d * q ^ (i : ℕ) - 1) * q ^ ((0 : Fin h) : ℕ) = d * q ^ (i : ℕ) := by
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, mul_one]; omega
    rw [hexp, hval]
  · by_cases hi0 : i = 0
    · subst hi0
      have hval : baseQVal q h (eTuple q d 0 j) = 1 + (d - 1) * q ^ (j : ℕ) := by
        have hpt : ∀ t : Fin h, eTuple q d 0 j t * q ^ (t : ℕ) =
            (if t = 0 then 1 else 0) + (if t = j then (d - 1) * q ^ (j : ℕ) else 0) := fun t ↦ by
          by_cases ht0 : t = 0 <;> by_cases htj : t = j
          · exact False.elim (hj0 (htj ▸ ht0))
          · subst ht0; simp [eTuple, hj0, htj]
          · subst htj; simp [eTuple, hj0]
          · simp [eTuple, hj0, ht0, htj]
        rw [baseQVal, Finset.sum_congr rfl fun t _ ↦ hpt t, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp
      rw [show 1 + (d * q ^ ((0 : Fin h) : ℕ) - 1) * q ^ (j : ℕ) = 1 + (d - 1) * q ^ (j : ℕ) by
        simp, hval]
    · set r : Fin h := i + j
      have hrj_ne : r ≠ j := fun heq ↦ hi0 (by simpa [r] using congrArg (· - j) heq)
      by_cases hjr : j < r
      · have hval_sum : (r : ℕ) = (i : ℕ) + (j : ℕ) := by
          have hr_mod : (r : ℕ) = ((i : ℕ) + (j : ℕ)) % h := Fin.val_add i j
          by_cases hlt : (i : ℕ) + (j : ℕ) < h
          · rw [hr_mod, Nat.mod_eq_of_lt hlt]
          · have hmod : ((i : ℕ) + (j : ℕ)) % h = (i : ℕ) + (j : ℕ) - h := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            have hlt' : (r : ℕ) < (j : ℕ) := by rw [hr_mod, hmod]; omega
            exact False.elim ((not_lt_of_gt hjr) hlt')
        have h0_ne_r : (0 : Fin h) ≠ r := fun h0r ↦ by
          have hlt : (j : ℕ) < (0 : Fin h).val := h0r ▸ hjr; simp at hlt
        have hpt : ∀ t : Fin h, eTuple q d i j t * q ^ (t : ℕ) =
            (if t = r then (d - 1) * q ^ (r : ℕ) else 0) +
              (if (j : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) < (r : ℕ) then (q - 1) * q ^ (t : ℕ) else 0) +
              (if t = 0 then 1 else 0) := fun t ↦ by
          by_cases htr : t = r
          · subst htr; simp [eTuple, hj0, hi0, r, hjr, h0_ne_r.symm]
          · by_cases hmid : (j : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) < (r : ℕ)
            · have ht0 : t ≠ 0 := fun h0t ↦ by subst h0t; simp at hmid; omega
              simp [eTuple, hj0, hi0, r, hjr, htr, hmid, show j ≤ t ∧ t < r from hmid, ht0]
            · by_cases ht0 : t = 0
              · subst ht0; simp [eTuple, hj0, hi0, r, hjr, htr]
              · simp [eTuple, hj0, hi0, r, hjr, htr, show ¬ (j ≤ t ∧ t < r) from hmid, ht0]
        have hval : baseQVal q h (eTuple q d i j) =
            (d - 1) * q ^ (r : ℕ) + (q ^ (r : ℕ) - q ^ (j : ℕ)) + 1 := by
          rw [baseQVal, Finset.sum_congr rfl fun t _ ↦ hpt t, Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
            sum_fin_ite_Ico q h (j : ℕ) (r : ℕ) hq_ge1 (le_of_lt hjr) (le_of_lt r.isLt)]
          simp
        have hexp_eq :
            1 + (d * q ^ (i : ℕ) - 1) * q ^ (j : ℕ) = baseQVal q h (eTuple q d i j) := by
          have hle1 : q ^ (j : ℕ) ≤ q ^ (r : ℕ) := Nat.pow_le_pow_right hq_ge1 (le_of_lt hjr)
          have hqr_z : (q : ℤ) ^ (i : ℕ) * (q : ℤ) ^ (j : ℕ) = (q : ℤ) ^ (r : ℕ) := by
            exact_mod_cast
              (show q ^ (i : ℕ) * q ^ (j : ℕ) = q ^ (r : ℕ) by rw [← pow_add, ← hval_sum])
          rw [hval]; zify [hle1, hdqi, show 1 ≤ d by omega]
          calc 1 + ((d : ℤ) * (q : ℤ) ^ (i : ℕ) - 1) * (q : ℤ) ^ (j : ℕ)
              = 1 + (d : ℤ) * ((q : ℤ) ^ (i : ℕ) * (q : ℤ) ^ (j : ℕ)) - (q : ℤ) ^ (j : ℕ) := by
                  ring
            _ = ((d : ℤ) - 1) * (q : ℤ) ^ (r : ℕ) + ((q : ℤ) ^ (r : ℕ) - (q : ℤ) ^ (j : ℕ)) +
                  1 := by rw [hqr_z]; ring
        rw [hexp_eq]
      · have hrj : r < j := lt_of_le_of_ne (not_lt.mp hjr) hrj_ne
        have hij_ge : h ≤ (i : ℕ) + (j : ℕ) := by
          by_contra hlt
          have hmod : (r : ℕ) = (i : ℕ) + (j : ℕ) := by
            rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
          have : (r : ℕ) < (j : ℕ) := hrj; omega
        have hval_sum : (i : ℕ) + (j : ℕ) = h + (r : ℕ) := by
          have hmod : (r : ℕ) = (i : ℕ) + (j : ℕ) - h := by
            rw [Fin.val_add, Nat.mod_eq_sub_mod hij_ge, Nat.mod_eq_of_lt (by omega)]
          omega
        have hpt : ∀ t : Fin h, eTuple q d i j t * q ^ (t : ℕ) =
            (if t = r then d * q ^ (r : ℕ) else 0) +
              (if (j : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) < h then (q - 1) * q ^ (t : ℕ) else 0) :=
          fun t ↦ by
            by_cases htr : t = r
            · subst htr; simp [eTuple, hj0, hi0, r, hjr, not_le_of_gt hrj]
            · have hlt_h : (t : ℕ) < h := t.isLt
              by_cases hjt : (j : ℕ) ≤ (t : ℕ)
              · simp [eTuple, hj0, hi0, r, hjr, htr, (show j ≤ t from hjt), hlt_h]
              · simp [eTuple, hj0, hi0, r, hjr, htr, (show ¬ (j ≤ t) from hjt), hjt]
        have hval : baseQVal q h (eTuple q d i j) = d * q ^ (r : ℕ) + (q ^ h - q ^ (j : ℕ)) := by
          rw [baseQVal, Finset.sum_congr rfl fun t _ ↦ hpt t, Finset.sum_add_distrib,
            Finset.sum_ite_eq', sum_fin_ite_Ico q h (j : ℕ) h hq_ge1 (le_of_lt j.isLt) le_rfl]
          simp
        have hexp_congr : 1 + (d * q ^ (i : ℕ) - 1) * q ^ (j : ℕ) + (q ^ h - 1) =
            baseQVal q h (eTuple q d i j) + d * q ^ (r : ℕ) * (q ^ h - 1) := by
          have hqj_le : q ^ (j : ℕ) ≤ q ^ h := Nat.pow_le_pow_right hq_ge1 (le_of_lt j.isLt)
          have hqh_ge : 1 ≤ q ^ h := Nat.one_le_pow h q hq_ge1
          have hqij_z : (q : ℤ) ^ (i : ℕ) * (q : ℤ) ^ (j : ℕ) =
              (q : ℤ) ^ h * (q : ℤ) ^ (r : ℕ) := by
            exact_mod_cast (show q ^ (i : ℕ) * q ^ (j : ℕ) = q ^ h * q ^ (r : ℕ) by
              rw [← pow_add, ← pow_add, hval_sum])
          rw [hval]; zify [hdqi, hqj_le, hqh_ge]
          calc 1 + ((d : ℤ) * (q : ℤ) ^ (i : ℕ) - 1) * (q : ℤ) ^ (j : ℕ) + ((q : ℤ) ^ h - 1)
              = (d : ℤ) * ((q : ℤ) ^ (i : ℕ) * (q : ℤ) ^ (j : ℕ)) + (q : ℤ) ^ h -
                  (q : ℤ) ^ (j : ℕ) := by ring
            _ = (d : ℤ) * (q : ℤ) ^ (r : ℕ) + ((q : ℤ) ^ h - (q : ℤ) ^ (j : ℕ)) +
                  (d : ℤ) * (q : ℤ) ^ (r : ℕ) * ((q : ℤ) ^ h - 1) := by rw [hqij_z]; ring
        calc c ^ (1 + (d * q ^ (i : ℕ) - 1) * q ^ (j : ℕ))
            = c ^ (1 + (d * q ^ (i : ℕ) - 1) * q ^ (j : ℕ)) * c ^ (q ^ h - 1) := by
                rw [hc_ord, mul_one]
          _ = c ^ (1 + (d * q ^ (i : ℕ) - 1) * q ^ (j : ℕ) + (q ^ h - 1)) := (pow_add _ _ _).symm
          _ = c ^ baseQVal q h (eTuple q d i j) := by
                rw [hexp_congr, pow_add, pow_mul', hc_ord, one_pow, mul_one]

private lemma lhsTuple_ne_eTuple_of_j_ne_zero {q d h : ℕ} [NeZero h] (hq : 4 ≤ q)
    (hd2 : 2 ≤ d) (hdq : d ≤ q - 2) (r i j : Fin h) (hj : j ≠ 0) :
    lhsTuple d r ≠ eTuple q d i j := by
  intro heq
  by_cases hi0 : i = 0
  · have h0 := congrFun heq 0
    simp only [lhsTuple, eTuple, hj, ↓reduceIte, hi0] at h0; split_ifs at h0; omega
  · have hj_eq := congrFun heq j
    have hr'j : j ≠ i + j := fun h ↦ hi0 (by simpa using congrArg (· - j) h.symm)
    by_cases hjr : j < i + j
    · simp only [lhsTuple, eTuple, hj, ↓reduceIte, hi0, hjr, hr'j, le_rfl, and_self] at hj_eq
      split_ifs at hj_eq <;> omega
    · simp only [lhsTuple, eTuple, hj, ↓reduceIte, hi0, hjr, hr'j, le_rfl] at hj_eq
      split_ifs at hj_eq <;> omega

private lemma lhsTuple_eq_eTuple_zero_iff {q d h : ℕ} [NeZero h] (hd2 : 2 ≤ d) (r i : Fin h) :
    lhsTuple d r = eTuple q d i 0 ↔ r = i := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ by subst heq; ext t; simp [lhsTuple, eTuple]⟩
  have hr := congrFun heq r; simp only [lhsTuple, ↓reduceIte, eTuple] at hr
  split_ifs at hr with hri
  · exact hri
  · omega

private lemma eTuple_zero_ne_eTuple_of_j_ne {q d h : ℕ} [NeZero h] (hq : 4 ≤ q)
    (hd2 : 2 ≤ d) (hdq : d ≤ q - 2) (j i' j' : Fin h) (hj : j ≠ 0) :
    eTuple q d 0 j = eTuple q d i' j' → i' = 0 ∧ j' = j := by
  intro heq
  by_cases hj' : j' = 0
  · have h0 := congrFun heq 0
    simp only [eTuple, hj, ↓reduceIte, hj'] at h0; split_ifs at h0; omega
  · by_cases hi' : i' = 0
    · refine ⟨hi', ?_⟩
      have hj'val := congrFun heq j'
      simp only [eTuple, hj, ↓reduceIte, hi', hj'] at hj'val
      split_ifs at hj'val with hjj'
      · exact hjj'
      · omega
    · exfalso
      have hj'val := congrFun heq j'
      have hr'j' : j' ≠ i' + j' := fun h ↦ hi' (by simpa using congrArg (· - j') h.symm)
      by_cases hjr : j' < i' + j'
      · simp only [eTuple, hj, ↓reduceIte, hi', hj', hjr, hr'j', le_rfl, and_self] at hj'val
        split_ifs at hj'val <;> omega
      · simp only [eTuple, hj, ↓reduceIte, hi', hj', hjr, hr'j', le_rfl] at hj'val
        split_ifs at hj'val <;> omega

/-- For a finite field $F$ of even order $q := |F| > 2$, a finite field extension $E / F$ of
degree $h := [E : F] \ge 2$, and $0 < s < h$ with $\gcd(s, h) = 1$, there do not exist
$\sigma \in \mathrm{Aut}(F)$, a $\sigma$-semilinear automorphism $L : E \simeq_\sigma E$, and an
$F$-linear endomorphism $\Theta_0 : E \to_F E$ such that $c \mapsto L(c) / c$ is injective on
$E \setminus \{0\}$ and $L(c)^{q^s} / c = \Theta_0(L(c) / c)$ for all $c \ne 0$. -/
theorem not_exists_semilinear_qLinearized_pow_rel {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] (heven : Even (Nat.card F)) (hq2 : 2 < Nat.card F)
    {s : ℕ} (hs0 : 0 < s) (hh2 : 2 ≤ Module.finrank F E) (hsh : s < Module.finrank F E)
    (hcop : Nat.Coprime s (Module.finrank F E)) :
    ¬ ∃ (σ : RingAut F) (L : E ≃ₛₗ[σ.toRingHom] E) (Θ₀ : E →ₗ[F] E),
      Set.InjOn (fun c : E ↦ L c / c) {0}ᶜ ∧
        ∀ c : E, c ≠ 0 → L c ^ (Nat.card F ^ s) / c = Θ₀ (L c / c) := by
  classical
  rintro ⟨σ, L, Θ₀, hinj, hrel⟩
  have : Module.Finite F E := Module.Finite.of_finite
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  set q : ℕ := Nat.card F
  set h : ℕ := Module.finrank F E
  have : NeZero h := ⟨by omega⟩
  have hcharF : CharP F 2 := charP_two_of_even_natCard heven
  let _ : CharP F 2 := hcharF
  obtain ⟨e, he1, hcardF⟩ := exists_pow_eq_natCard_of_charP (F := F) Nat.prime_two
  have hq_pow : q = 2 ^ e := hcardF
  have he2 : 2 ≤ e := by
    by_contra he_lt; have he_eq : e = 1 := by omega
    rw [he_eq, pow_one] at hq_pow; omega
  have hq4 : 4 ≤ q := by have h4 : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he2; omega
  have h2F : (2 : F) = 0 := CharTwo.two_eq_zero
  have h2E : (2 : E) = 0 := by rw [← map_ofNat (algebraMap F E) 2, h2F, map_zero]
  obtain ⟨m, hm_pow, hm_eq⟩ := ringAut_eq_pow_prime_pow (F := F) Nat.prime_two σ
  have hm_lt : m < e := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hcardF ▸ hm_pow)
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    have hσid : ∀ x : F, σ x = x := fun x ↦ by rw [hm_eq x, hm0, pow_zero, pow_one]
    have hpos : 0 < (Finset.univ \ ({0, 1} : Finset F)).card := by
      have hle := Finset.card_sdiff_add_card_inter (Finset.univ : Finset F) {0, 1}
      have hinter : ((Finset.univ : Finset F) ∩ ({0, 1} : Finset F)).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans
          ((Finset.card_insert_le _ _).trans (by simp))
      have hFcard : 4 ≤ Fintype.card F := by rwa [← Nat.card_eq_fintype_card]
      rw [Finset.card_univ] at hle; omega
    obtain ⟨μ, hμ⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hμ
    let c : E := algebraMap F E μ
    have hc0 : c ≠ 0 := by simpa [c] using (algebraMap F E).injective.ne hμ.1
    have hc1 : c ≠ 1 := fun h1 ↦ hμ.2 ((algebraMap F E).injective (by simpa [c] using h1))
    have hLc : L c = c * L 1 := by
      calc L c = L (μ • (1 : E)) := by simp [c, Algebra.smul_def]
        _ = σ.toRingHom μ • L 1 := L.map_smulₛₗ μ 1
        _ = c * L 1 := by rw [show σ.toRingHom μ = μ from hσid μ, Algebra.smul_def]
    exact hc1 (hinj hc0 one_ne_zero (by dsimp only; rw [hLc, mul_div_cancel_left₀ _ hc0, div_one]))
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm_ne0
  set d : ℕ := 2 ^ m
  have hd2 : 2 ≤ d := by simpa [d] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm1
  have hdq : d ≤ q - 2 := by
    have h2d : 2 * d ≤ q :=
      (pow_succ' 2 m).symm.trans_le ((Nat.pow_le_pow_right (by decide) hm_lt).trans_eq hq_pow.symm)
    omega
  let φd : E →+* E :=
    { toFun := fun x ↦ x ^ d, map_one' := one_pow d, map_mul' := fun x y ↦ mul_pow x y d,
      map_zero' := zero_pow (by omega), map_add' := add_pow_two_pow h2E m }
  let eφ : E ≃+* E :=
    RingEquiv.ofBijective φd ⟨φd.injective, Finite.injective_iff_surjective.mp φd.injective⟩
  let Llin : E →ₗ[F] E :=
    { toFun := fun x ↦ eφ.symm (L x)
      map_add' := fun x y ↦ by rw [L.map_add, eφ.symm.map_add]
      map_smul' := fun μ x ↦ by
        rw [RingHom.id_apply, L.map_smulₛₗ, show σ.toRingHom μ = μ ^ d from hm_eq μ,
          Algebra.smul_def, map_pow, show (algebraMap F E μ) ^ d = eφ (algebraMap F E μ) from rfl,
          eφ.symm.map_mul, eφ.symm_apply_apply, Algebra.smul_def] }
  let b : Fin h → E := (qLinearizedFinEquiv F E rfl).symm Llin
  let a : Fin h → E := fun i ↦ (b i) ^ d
  let θ : Fin h → E := (qLinearizedFinEquiv F E rfl).symm Θ₀
  have hL_eval : ∀ c : E, L c = ∑ i : Fin h, a i * c ^ (d * q ^ (i : ℕ)) := fun c ↦ by
    have h1 := (qLinearizedFinEquiv_symm_eval rfl Llin c).symm
    rw [← eφ.apply_symm_apply (L c), show eφ.symm (L c) = Llin c from rfl, h1, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, show eφ (b i) = a i from rfl,
      show eφ (c ^ (q ^ (i : ℕ))) = (c ^ (q ^ (i : ℕ))) ^ d from rfl, ← pow_mul, mul_comm _ d]
  have hΘ_eval : ∀ y : E, Θ₀ y = ∑ j : Fin h, θ j * y ^ (q ^ (j : ℕ)) :=
    fun y ↦ (qLinearizedFinEquiv_symm_eval rfl Θ₀ y).symm
  have hcardE : Fintype.card Eˣ = q ^ h - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F) (V := E)]
  let s₀ : Fin h := ⟨s, hsh⟩
  have hc_ord : ∀ c : E, c ≠ 0 → c ^ (q ^ h - 1) = 1 := fun c hc ↦ by
    simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
      congrArg Units.val (hcardE ▸ pow_card_eq_one : (Units.mk0 c hc) ^ (q ^ h - 1) = 1)
  have hc_qh : ∀ c : E, c ^ (q ^ h) = c := fun c ↦ by
    rw [← Module.natCard_eq_pow_finrank (K := F) (V := E), Nat.card_eq_fintype_card]
    exact pow_card c
  let P : Polynomial E :=
    (∑ i : Fin h, Polynomial.C (a i ^ (q ^ s)) *
        Polynomial.X ^ baseQVal q h (lhsTuple d (i + s₀))) -
      ∑ j : Fin h, ∑ i : Fin h,
        Polynomial.C (θ j * a i ^ (q ^ (j : ℕ))) * Polynomial.X ^ baseQVal q h (eTuple q d i j)
  have hPeval : ∀ c : E, c ≠ 0 → P.eval c = 0 := by
    intro c hc
    have hlhs : (∑ i : Fin h, Polynomial.C (a i ^ (q ^ s)) *
          Polynomial.X ^ baseQVal q h (lhsTuple d (i + s₀))).eval c = L c ^ (q ^ s) := by
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [hL_eval c, show q ^ s = 2 ^ (e * s) by rw [hq_pow, pow_mul], sum_pow_two_pow h2E]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, baseQVal_lhsTuple, show 2 ^ (e * s) = q ^ s by rw [hq_pow, pow_mul]]
      congr 1; symm
      have hs₀_val : (s₀ : ℕ) = s := rfl
      by_cases hlt : (i : ℕ) + s < h
      · have hmod : ((i + s₀ : Fin h) : ℕ) = (i : ℕ) + s := by
          rw [Fin.val_add, hs₀_val, Nat.mod_eq_of_lt hlt]
        rw [← pow_mul, mul_assoc, ← pow_add, hmod]
      · have hi_lt : (i : ℕ) < h := i.isLt
        have hmod : ((i + s₀ : Fin h) : ℕ) = (i : ℕ) + s - h := by
          rw [Fin.val_add, hs₀_val, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hval : (i : ℕ) + s = h + ((i + s₀ : Fin h) : ℕ) := by omega
        calc (c ^ (d * q ^ (i : ℕ))) ^ (q ^ s)
            = c ^ (d * q ^ (h + ((i + s₀ : Fin h) : ℕ))) := by
                rw [← pow_mul, mul_assoc, ← pow_add, hval]
          _ = (c ^ (q ^ h)) ^ (d * q ^ ((i + s₀ : Fin h) : ℕ)) := by
                rw [pow_add, mul_left_comm d (q ^ h), pow_mul]
          _ = c ^ (d * q ^ ((i + s₀ : Fin h) : ℕ)) := by rw [hc_qh c]
    have hrhs : (∑ j : Fin h, ∑ i : Fin h, Polynomial.C (θ j * a i ^ (q ^ (j : ℕ))) *
          Polynomial.X ^ baseQVal q h (eTuple q d i j)).eval c = c * Θ₀ (L c / c) := by
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [hΘ_eval (L c / c), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hL_eval c, div_eq_mul_inv, Finset.sum_mul,
        show q ^ (j : ℕ) = 2 ^ (e * (j : ℕ)) by rw [hq_pow, pow_mul],
        sum_pow_two_pow h2E, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show 2 ^ (e * (j : ℕ)) = q ^ (j : ℕ) by rw [hq_pow, pow_mul], ← div_eq_mul_inv,
        div_pow, mul_pow, mul_div_assoc]
      have hdqi : 1 ≤ d * q ^ (i : ℕ) :=
        Nat.succ_le_of_lt (Nat.mul_pos (by omega) (pow_pos (by omega) _))
      have hdiv_pow : (c ^ (d * q ^ (i : ℕ))) ^ (q ^ (j : ℕ)) / c ^ (q ^ (j : ℕ)) =
          c ^ ((d * q ^ (i : ℕ) - 1) * q ^ (j : ℕ)) := by
        rw [← div_pow, div_eq_mul_inv, show c⁻¹ = (c ^ 1)⁻¹ by rw [pow_one],
          ← pow_sub₀ c hc hdqi, ← pow_mul]
      rw [hdiv_pow]; symm
      calc c * (θ j * (a i ^ (q ^ (j : ℕ)) * c ^ ((d * q ^ (i : ℕ) - 1) * q ^ (j : ℕ))))
          = θ j * a i ^ (q ^ (j : ℕ)) * c ^ (1 + (d * q ^ (i : ℕ) - 1) * q ^ (j : ℕ)) := by
              rw [add_comm 1 _, pow_succ]; ring
        _ = θ j * a i ^ (q ^ (j : ℕ)) * c ^ baseQVal q h (eTuple q d i j) := by
              rw [pow_eTuple_eq hq4 hd2 (hc_ord c hc) i j]
    rw [Polynomial.eval_sub, hlhs, hrhs, ← hrel c hc, mul_div_cancel₀ _ hc, sub_self]
  have hP_deg_lt : P.natDegree < q ^ h - 1 := by
    have hqh_sub_pos : 1 ≤ q ^ h - 1 := by
      have : 4 ^ 2 ≤ q ^ h :=
        (Nat.pow_le_pow_left hq4 2).trans (Nat.pow_le_pow_right (by omega) hh2)
      omega
    have hP_le : P.natDegree ≤ q ^ h - 2 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      have hn_ge : q ^ h - 1 ≤ n := by omega
      simp only [P, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      have h1 : ∑ i : Fin h,
          (if n = baseQVal q h (lhsTuple d (i + s₀)) then a i ^ (q ^ s) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hne ↦ by
          have hlt := lhsTuple_lt_sub_one hq4 hdq hh2 (i + s₀)
          exact absurd (hne ▸ hn_ge) (not_le_of_gt (baseQVal_lt_pow_sub_one (by omega) hlt.1 hlt.2))
      have h2 : ∑ j : Fin h, ∑ i : Fin h,
          (if n = baseQVal q h (eTuple q d i j) then θ j * a i ^ (q ^ (j : ℕ)) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun hne ↦ by
          have hlt := eTuple_lt_sub_one hq4 hd2 hdq hh2 i j
          exact absurd (hne ▸ hn_ge) (not_le_of_gt (baseQVal_lt_pow_sub_one (by omega) hlt.1 hlt.2))
      rw [h1, h2, sub_zero]
    omega
  have hP_zero : P = 0 := by
    by_contra hPne
    let S : Finset E := Finset.univ.image (fun c : Eˣ ↦ (c : E))
    have hS_sub : S ⊆ P.roots.toFinset := fun x hx ↦ by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
      exact hPeval (c : E) c.ne_zero
    have hS_card : S.card = q ^ h - 1 := by
      rw [Finset.card_image_of_injective _ Units.val_injective, Finset.card_univ, hcardE]
    have hcard_le : S.card ≤ P.natDegree :=
      (Finset.card_le_card hS_sub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
    omega
  have hP_coeff_eq : ∀ M : ℕ,
      (∑ i : Fin h, if M = baseQVal q h (lhsTuple d (i + s₀)) then a i ^ (q ^ s) else 0) =
        ∑ j : Fin h, ∑ i : Fin h,
          if M = baseQVal q h (eTuple q d i j) then θ j * a i ^ (q ^ (j : ℕ)) else 0 := fun M ↦ by
    have hcoeff := congrArg (fun Q : Polynomial E ↦ Q.coeff M) hP_zero
    simp only [P, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero, sub_eq_zero] at hcoeff
    exact hcoeff
  have ha_rec : ∀ r : Fin h, a (r - s₀) ^ (q ^ s) = θ 0 * a r := fun r ↦ by
    have hc := hP_coeff_eq (baseQVal q h (lhsTuple d r))
    have hlhs_r : (∑ i : Fin h,
        if baseQVal q h (lhsTuple d r) = baseQVal q h (lhsTuple d (i + s₀))
        then a i ^ (q ^ s) else 0) = a (r - s₀) ^ (q ^ s) := by
      rw [Finset.sum_eq_single (r - s₀)]
      · simp
      · intro i _ hi
        refine ite_eq_right_iff.mpr fun heq ↦ False.elim (hi ?_)
        have htup := baseQVal_inj (by omega)
          (lhsTuple_lt_sub_one hq4 hdq hh2 r).1 (lhsTuple_lt_sub_one hq4 hdq hh2 (i + s₀)).1 heq
        have hr_eq : r = i + s₀ := by
          have := (lhsTuple_eq_eTuple_zero_iff (q := q) hd2 r (i + s₀)).mp
          simpa [eTuple, lhsTuple] using this htup
        rw [hr_eq, add_sub_cancel_right]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    have hrhs_r : (∑ j : Fin h, ∑ i : Fin h,
        if baseQVal q h (lhsTuple d r) = baseQVal q h (eTuple q d i j)
        then θ j * a i ^ (q ^ (j : ℕ)) else 0) = θ 0 * a r := by
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single r]
        · have h0 : baseQVal q h (lhsTuple d r) = baseQVal q h (eTuple q d r 0) :=
            congrArg (baseQVal q h) ((lhsTuple_eq_eTuple_zero_iff (q := q) hd2 r r).mpr rfl)
          simp [h0]
        · intro i _ hi
          refine ite_eq_right_iff.mpr fun heq ↦ False.elim (hi ?_)
          have htup := baseQVal_inj (by omega)
            (lhsTuple_lt_sub_one hq4 hdq hh2 r).1 (eTuple_lt_sub_one hq4 hd2 hdq hh2 i 0).1 heq
          exact ((lhsTuple_eq_eTuple_zero_iff (q := q) hd2 r i).mp htup).symm
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
      · intro j _ hj
        refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
        have htup := baseQVal_inj (by omega)
          (lhsTuple_lt_sub_one hq4 hdq hh2 r).1 (eTuple_lt_sub_one hq4 hd2 hdq hh2 i j).1 heq
        exact lhsTuple_ne_eTuple_of_j_ne_zero hq4 hd2 hdq r i j hj htup
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    rwa [hlhs_r, hrhs_r] at hc
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin h, a r₀ ≠ 0 := by
    by_contra! ha0
    have hL1 : L 1 = 0 := by
      rw [hL_eval 1]; exact Finset.sum_eq_zero fun i _ ↦ by rw [ha0 i, zero_mul]
    exact one_ne_zero (L.injective (hL1.trans L.map_zero.symm))
  have ha_step : ∀ x : Fin h, a x ≠ 0 → a (x + s₀) ≠ 0 := fun x hx hxs ↦ by
    have hrec := ha_rec (x + s₀)
    rw [add_sub_cancel_right, hxs, mul_zero] at hrec
    exact (pow_ne_zero (q ^ s) hx) hrec
  have ha_shift : ∀ k : ℕ, a (r₀ + ⟨(k * s) % h, Nat.mod_lt _ (by omega)⟩) ≠ 0 := fun k ↦ by
    induction k with
    | zero => simpa using hr₀
    | succ k ih =>
      have hmod_eq : ((k + 1) * s) % h = (k * s % h + s) % h := by
        rw [Nat.add_mul, one_mul, ← Nat.mod_add_mod]
      have heq : r₀ + ⟨((k + 1) * s) % h, Nat.mod_lt _ (by omega)⟩ =
          (r₀ + ⟨(k * s) % h, Nat.mod_lt _ (by omega)⟩) + s₀ := by
        rw [add_assoc]; congr 1; ext; simpa [Fin.val_add, s₀] using hmod_eq
      rw [heq]; exact ha_step _ ih
  have ha_all : ∀ r : Fin h, a r ≠ 0 := fun r ↦ by
    obtain ⟨c, _, hc_mod⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega : 1 < h)
    let k : ℕ := c * (r - r₀ : Fin h).val
    have hk_eq : (⟨(k * s) % h, Nat.mod_lt _ (by omega)⟩ : Fin h) = r - r₀ := by
      apply Fin.ext; dsimp only
      have hk_mul : k * s = (s * c) * (r - r₀ : Fin h).val := by simp [k]; ring
      rw [hk_mul, Nat.mul_mod, hc_mod, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (r - r₀).isLt]
    simpa [hk_eq, add_sub_cancel] using ha_shift k
  have hθ_zero : ∀ j : Fin h, j ≠ 0 → θ j = 0 := fun j hj ↦ by
    have hc := hP_coeff_eq (baseQVal q h (eTuple q d 0 j))
    have hlhs_0 : (∑ i : Fin h,
        if baseQVal q h (eTuple q d 0 j) = baseQVal q h (lhsTuple d (i + s₀))
        then a i ^ (q ^ s) else 0) = 0 := Finset.sum_eq_zero fun i _ ↦
      ite_eq_right_iff.mpr fun heq ↦ False.elim <| by
        have htup := baseQVal_inj (by omega)
          (eTuple_lt_sub_one hq4 hd2 hdq hh2 0 j).1 (lhsTuple_lt_sub_one hq4 hdq hh2 (i + s₀)).1 heq
        exact (lhsTuple_ne_eTuple_of_j_ne_zero hq4 hd2 hdq (i + s₀) 0 j hj) htup.symm
    have hrhs_j : (∑ j' : Fin h, ∑ i' : Fin h,
        if baseQVal q h (eTuple q d 0 j) = baseQVal q h (eTuple q d i' j')
        then θ j' * a i' ^ (q ^ (j' : ℕ)) else 0) = θ j * a 0 ^ (q ^ (j : ℕ)) := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro i' _ hi'
          refine ite_eq_right_iff.mpr fun heq ↦ False.elim (hi' ?_)
          have htup := baseQVal_inj (by omega)
            (eTuple_lt_sub_one hq4 hd2 hdq hh2 0 j).1 (eTuple_lt_sub_one hq4 hd2 hdq hh2 i' j).1 heq
          exact (eTuple_zero_ne_eTuple_of_j_ne hq4 hd2 hdq j i' j hj htup).1
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun i' _ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim (hj' ?_)
        have htup := baseQVal_inj (by omega)
          (eTuple_lt_sub_one hq4 hd2 hdq hh2 0 j).1 (eTuple_lt_sub_one hq4 hd2 hdq hh2 i' j').1 heq
        exact (eTuple_zero_ne_eTuple_of_j_ne hq4 hd2 hdq j i' j' hj htup).2
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
    rw [hlhs_0, hrhs_j] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_right (pow_ne_zero _ (ha_all 0))
  have hΘ_scalar : ∀ y : E, Θ₀ y = θ 0 * y := fun y ↦ by
    rw [hΘ_eval y, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; rw [hθ_zero j hj, zero_mul]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  have hL_pow : ∀ y : E, y ≠ 0 → y ^ (q ^ s) = θ 0 * y := fun y hy ↦ by
    let c : E := L.symm y
    have hc0 : c ≠ 0 :=
      fun h0 ↦ hy (by rw [← L.apply_symm_apply y, show L.symm y = 0 from h0, L.map_zero])
    have hrel_c := hrel c hc0
    rw [L.apply_symm_apply y, hΘ_scalar (y / c)] at hrel_c
    have h1 := congrArg (· * c) hrel_c
    rwa [div_mul_cancel₀ _ hc0, mul_assoc, div_mul_cancel₀ _ hc0] at h1
  have hθ0_one : θ 0 = 1 := by simpa only [one_pow, mul_one] using (hL_pow 1 one_ne_zero).symm
  let Q : Polynomial E := Polynomial.X ^ (q ^ s - 1) - 1
  have hqs_ge2 : 2 ≤ q ^ s := by
    have : 4 ^ 1 ≤ q ^ s := (Nat.pow_le_pow_left hq4 1).trans (Nat.pow_le_pow_right (by omega) hs0)
    omega
  have hQ_deg : Q.natDegree = q ^ s - 1 := by
    rw [show Q = Polynomial.X ^ (q ^ s - 1) - Polynomial.C (1 : E) by simp [Q],
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow (q ^ s - 1)
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
  let S : Finset E := Finset.univ.image (fun y : Eˣ ↦ (y : E))
  have hS_sub : S ⊆ Q.roots.toFinset := fun y hy ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hpow := hL_pow (u : E) u.ne_zero
    rw [hθ0_one, one_mul, show (u : E) ^ (q ^ s) = (u : E) ^ (q ^ s - 1) * (u : E) by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q ^ s)]] at hpow
    rw [mul_right_cancel₀ u.ne_zero (hpow.trans (one_mul _).symm), sub_self]
  have hS_card : S.card = q ^ h - 1 := by
    rw [Finset.card_image_of_injective _ Units.val_injective, Finset.card_univ, hcardE]
  have hcard_le : q ^ h - 1 ≤ q ^ s - 1 :=
    hS_card.symm.trans_le <| (Finset.card_le_card hS_sub).trans <|
      (Multiset.toFinset_card_le _).trans <| (Polynomial.card_roots' Q).trans_eq hQ_deg
  have hlt_pow : q ^ s < q ^ h := Nat.pow_lt_pow_right (by omega) hsh
  omega

end BaseQContradiction

/-! ### 5. Arithmetic sharpness witness -/

section Witnesses

/-- Non-coprime sharpness witness: for $q = 4$, $s = 2$, and $h = 4$,
$\gcd(4^2 - 1, 4^4 - 1) = 15 \ne 4 - 1$, showing that coprimality $\gcd(s, h) = 1$ is necessary
in `PaperLib.FiniteField.gcd_pow_sub_one_of_coprime`. -/
theorem not_gcd_pow_sub_one_composite :
    Nat.gcd (4 ^ 2 - 1) (4 ^ 4 - 1) ≠ 4 - 1 := by
  decide

end Witnesses

end FiniteField

/-! ### 6. From affine coset preservation to collineations and semilinear equivalence -/

namespace Projectivization

private lemma ncard_span_singleton_eq {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {x : V} (hx : x ≠ 0) :
    ((F ∙ x : Submodule F V) : Set V).ncard = Nat.card F := by
  have himg : ((fun a : F ↦ a • x) '' Set.univ : Set V) = (F ∙ x : Submodule F V) := by
    ext y; simp [SetLike.mem_coe, Submodule.mem_span_singleton]
  rw [← himg, Set.ncard_image_of_injective _ (smul_left_injective F hx), Set.ncard_univ]

private lemma ncard_affineLine_eq {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {a b : V} (hab : a ≠ b) :
    ((fun t : F ↦ a + t • (b - a)) '' Set.univ : Set V).ncard = Nat.card F := by
  have hinj : Function.Injective (fun t : F ↦ a + t • (b - a)) := fun _ _ ht ↦
    smul_left_injective F (sub_ne_zero.mpr hab.symm) (add_left_cancel ht)
  rw [Set.ncard_image_of_injective _ hinj, Set.ncard_univ]

private lemma exists_ne_zero_ne_one {F : Type*} [Field F] [Finite F] (hq : 3 ≤ Nat.card F) :
    ∃ μ : F, μ ≠ 0 ∧ μ ≠ 1 := by
  classical
  let _ := Fintype.ofFinite F
  have hpos : 0 < (Finset.univ \ ({0, 1} : Finset F)).card := by
    have hle := Finset.card_sdiff_add_card_inter (Finset.univ : Finset F) {0, 1}
    have hinter : ((Finset.univ : Finset F) ∩ ({0, 1} : Finset F)).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans
        ((Finset.card_insert_le _ _).trans (by simp))
    have hFcard : 3 ≤ Fintype.card F := by rwa [← Nat.card_eq_fintype_card]
    rw [Finset.card_univ] at hle; omega
  obtain ⟨μ, hμ⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hμ
  exact ⟨μ, hμ.1, hμ.2⟩

private lemma finite_and_ncard_joinLine {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] {p q : ℙ F V} (hpq : p ≠ q) :
    (joinLine p q : Set (ℙ F V)).Finite ∧ (joinLine p q : Set (ℙ F V)).ncard = Nat.card F + 1 := by
  classical
  induction p using ind with | h v hv =>
  induction q using ind with | h w hw =>
  have hli : LinearIndependent F ![v, w] := by
    rw [← independent_mk_iff_LinearIndependent hv hw, independent_pair_iff_ne]; exact hpq
  have hli2 : ∀ x y : F, x • v + y • w = 0 → x = 0 ∧ y = 0 := fun x y h ↦ by
    have hc := Fintype.linearIndependent_iff.mp hli ![x, y] (by simpa [Fin.sum_univ_two] using h)
    exact ⟨hc 0, hc 1⟩
  have hvw : ∀ a : F, v + a • w ≠ 0 := fun a ha ↦
    one_ne_zero (hli2 1 a (by simpa using ha)).1
  let φ : Option F → (joinLine (mk F v hv) (mk F w hw) : Set (ℙ F V)) := fun
    | none => ⟨mk F w hw, mem_joinLine_right _ _⟩
    | some a => ⟨mk F (v + a • w) (hvw a), by
        rw [SetLike.mem_coe, ← Subspace.mem_submodule_iff _ (hvw a), submodule_joinLine,
          submodule_mk, submodule_mk]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v))
          (Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self w)))⟩
  have hφ_inj : Function.Injective φ := by
    rintro (_ | a) (_ | b) hab
    · rfl
    · obtain ⟨c, hc⟩ := (mk_eq_mk_iff F _ _ _ _).mp (congrArg Subtype.val hab)
      have h1 : (c : F) • v + ((c : F) * b - 1) • w = 0 := by
        rw [sub_smul, one_smul, mul_smul, ← add_sub_assoc, ← smul_add, ← Units.smul_def, hc,
          sub_self]
      exact (c.ne_zero (hli2 _ _ h1).1).elim
    · obtain ⟨c, hc⟩ := (mk_eq_mk_iff F _ _ _ _).mp (congrArg Subtype.val hab)
      have h1 : (1 : F) • v + (a - (c : F)) • w = 0 := by
        rw [one_smul, sub_smul, ← add_sub_assoc, ← Units.smul_def, ← hc, sub_self]
      exact (one_ne_zero (hli2 _ _ h1).1).elim
    · obtain ⟨c, hc⟩ := (mk_eq_mk_iff F _ _ _ _).mp (congrArg Subtype.val hab)
      have h1 : ((c : F) - 1) • v + ((c : F) * b - a) • w = 0 := by
        have h' : (c : F) • v + (c : F) • (b • w) = v + a • w := by
          simpa [smul_add, Units.smul_def] using hc
        rw [sub_smul, one_smul, sub_smul, mul_smul]
        calc ((c : F) • v - v) + ((c : F) • (b • w) - a • w)
            = ((c : F) • v + (c : F) • (b • w)) - (v + a • w) := by abel
          _ = 0 := by rw [h', sub_self]
      obtain ⟨hc1, hab'⟩ := hli2 _ _ h1
      have hc' : (c : F) = 1 := sub_eq_zero.mp hc1
      exact congrArg some (sub_eq_zero.mp (by simpa [hc'] using hab')).symm
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨r, hr⟩
    induction r using ind with | h u hu =>
    have hu_mem : u ∈ (F ∙ v) ⊔ (F ∙ w) := by
      have hm := (Subspace.mem_submodule_iff _ hu).mpr hr
      rwa [submodule_joinLine, submodule_mk, submodule_mk] at hm
    obtain ⟨_, hu₁, _, hu₂, hu_eq⟩ := Submodule.mem_sup.mp hu_mem
    obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
    by_cases hx : x = 0
    · subst hx
      have hy0 : y ≠ 0 := fun hy ↦ hu (by simpa [hy] using hu_eq.symm)
      refine ⟨none, Subtype.ext ((mk_eq_mk_iff' F _ _ _ _).mpr ⟨Units.mk0 y hy0, ?_⟩).symm⟩
      simpa using hu_eq
    · refine ⟨some (x⁻¹ * y), Subtype.ext ((mk_eq_mk_iff' F _ _ _ _).mpr ⟨Units.mk0 x hx, ?_⟩).symm⟩
      change x • (v + (x⁻¹ * y) • w) = u
      rw [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hx, one_mul, hu_eq]
  let e : Option F ≃ (joinLine (mk F v hv) (mk F w hw) : Set (ℙ F V)) :=
    Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  refine ⟨Set.finite_coe_iff.mp (Finite.of_equiv (Option F) e), ?_⟩
  let _ := Fintype.ofFinite F
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card]

/-- Over a finite field $F$ with $|F| \ge 3$ and any $F$-vector space $V$, a bijection
$f : V \simeq V$ fixing $0$ that preserves punctured $F$-affine lines induces a collineation
$T : \mathbb{P}_F(V) \simeq \mathbb{P}_F(V)$ with $T([v]_F) = [f(v)]_F$. -/
theorem isCollineation_of_affine_coset_preserving {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] (hq : 3 ≤ Nat.card F) {f : V ≃ V} (hf0 : f 0 = 0)
    (hcoset : ∀ k c : V, c ≠ k → ∀ μ : Fˣ, ∃ ν : Fˣ,
      f ((1 - (μ : F)) • k + (μ : F) • c) - f k = (ν : F) • (f c - f k)) :
    ∃ T : ℙ F V ≃ ℙ F V, IsCollineation T ∧
      ∀ (v : V) (hv : v ≠ 0),
        T (mk F v hv) = mk F (f v) (fun h ↦ hv (f.injective (h.trans hf0.symm))) := by
  classical
  have h0_coset : ∀ c : V, c ≠ 0 → ∀ μ : Fˣ, ∃ ν : Fˣ, f ((μ : F) • c) = (ν : F) • f c :=
    fun c hc μ ↦ by obtain ⟨ν, hν⟩ := hcoset 0 c hc μ; exact ⟨ν, by simpa [hf0] using hν⟩
  have hf_ne : ∀ {x : V}, x ≠ 0 → f x ≠ 0 :=
    fun hx hfx ↦ hx (f.injective (hfx.trans hf0.symm))
  let Tfun : ℙ F V → ℙ F V := fun p ↦ mk F (f p.rep) (hf_ne p.rep_ne_zero)
  have hTfun_mk : ∀ (v : V) (hv : v ≠ 0), Tfun (mk F v hv) = mk F (f v) (hf_ne hv) :=
    fun v hv ↦ by
      obtain ⟨μ, hμ⟩ := exists_smul_eq_mk_rep F v hv
      obtain ⟨ν, hν⟩ := h0_coset v hv μ
      exact (mk_eq_mk_iff' F _ _ _ _).mpr ⟨ν, by rw [← hν, ← Units.smul_def, hμ]⟩
  have hTfun_inj : Function.Injective Tfun := by
    intro p₁ p₂ hp
    induction p₁ using ind with | h v₁ hv₁ =>
    induction p₂ using ind with | h v₂ hv₂ =>
    rw [hTfun_mk v₁ hv₁, hTfun_mk v₂ hv₂, mk_eq_mk_iff] at hp
    obtain ⟨ν, hν⟩ := hp
    have hmap_sub : f '' (F ∙ v₁ : Submodule F V) ⊆ (F ∙ f v₁ : Submodule F V) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      by_cases ha : a = 0
      · subst ha; simp [hf0]
      · obtain ⟨ν', hν'⟩ := h0_coset v₁ hv₁ (Units.mk0 a ha)
        rw [show a • v₁ = ((Units.mk0 a ha : Fˣ) : F) • v₁ from rfl, hν']
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hfin_span : ((F ∙ f v₁ : Submodule F V) : Set V).Finite := by
      rw [show ((F ∙ f v₁ : Submodule F V) : Set V) = (fun a : F ↦ a • f v₁) '' Set.univ by
        ext y; simp [SetLike.mem_coe, Submodule.mem_span_singleton]]
      exact Set.toFinite _
    have himg_eq : f '' (F ∙ v₁ : Submodule F V) = (F ∙ f v₁ : Submodule F V) :=
      Set.eq_of_subset_of_ncard_le hmap_sub (by
        rw [Set.ncard_image_of_injective _ f.injective, ncard_span_singleton_eq hv₁,
          ncard_span_singleton_eq (hf_ne hv₁)]) hfin_span
    have hfv2_mem : f v₂ ∈ (F ∙ f v₁ : Submodule F V) := by
      rw [← inv_smul_smul ν (f v₂), hν, Units.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    rw [← SetLike.mem_coe, ← himg_eq] at hfv2_mem
    obtain ⟨x, hx, hfx⟩ := hfv2_mem
    exact ((mk_eq_mk_iff_mem_span hv₂ hv₁).mpr ((f.injective hfx) ▸ hx)).symm
  have hTfun_surj : Function.Surjective Tfun := fun q ↦ by
    induction q using ind with | h w hw =>
    have hfw : f.symm w ≠ 0 := fun h0 ↦ hw (by rw [← f.apply_symm_apply w, h0, hf0])
    exact ⟨mk F (f.symm w) hfw, by rw [hTfun_mk]; simp [f.apply_symm_apply w]⟩
  let T : ℙ F V ≃ ℙ F V := Equiv.ofBijective Tfun ⟨hTfun_inj, hTfun_surj⟩
  have hT_mk : ∀ (v : V) (hv : v ≠ 0), T (mk F v hv) = mk F (f v) (hf_ne hv) := hTfun_mk
  have hT_fwd : ∀ p q r : ℙ F V, r ∈ joinLine p q → T r ∈ joinLine (T p) (T q) := by
    intro p q r hr
    by_cases hpq : p = q
    · subst hpq; rw [mem_joinLine_self_iff] at hr; subst hr; exact mem_joinLine_left _ _
    · by_cases hrp : r = p
      · subst hrp; exact mem_joinLine_left _ _
      · by_cases hrq : r = q
        · subst hrq; exact mem_joinLine_right _ _
        · induction p using ind with | h k₁ hk₁ =>
          induction q using ind with | h k₂ hk₂ =>
          induction r using ind with | h w hw =>
          have hw_sub : w ∈ (F ∙ k₁) ⊔ (F ∙ k₂) := by
            have hm := (Subspace.mem_submodule_iff _ hw).mpr hr
            rwa [submodule_joinLine, submodule_mk, submodule_mk] at hm
          obtain ⟨_, hu₁, _, hu₂, hw_eq⟩ := Submodule.mem_sup.mp hw_sub
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
          obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
          have ha0 : a ≠ 0 := fun ha ↦ hrq ((mk_eq_mk_iff_mem_span hw hk₂).mpr (by
            subst ha; rw [zero_smul, zero_add] at hw_eq
            exact hw_eq ▸ Submodule.smul_mem _ b (Submodule.mem_span_singleton_self k₂)))
          have hb0 : b ≠ 0 := fun hb ↦ hrp ((mk_eq_mk_iff_mem_span hw hk₁).mpr (by
            subst hb; rw [zero_smul, add_zero] at hw_eq
            exact hw_eq ▸ Submodule.smul_mem _ a (Submodule.mem_span_singleton_self k₁)))
          obtain ⟨μ, hμ0, hμ1⟩ := exists_ne_zero_ne_one hq
          have h1μ : 1 - μ ≠ 0 := sub_ne_zero.mpr hμ1.symm
          let u₁' : Fˣ := Units.mk0 ((1 - μ)⁻¹ * a) (mul_ne_zero (inv_ne_zero h1μ) ha0)
          let u₂' : Fˣ := Units.mk0 (μ⁻¹ * b) (mul_ne_zero (inv_ne_zero hμ0) hb0)
          let k₁' : V := (u₁' : F) • k₁; let k₂' : V := (u₂' : F) • k₂
          have hk₁'_ne0 : k₁' ≠ 0 := smul_ne_zero u₁'.ne_zero hk₁
          have hk₂'_ne0 : k₂' ≠ 0 := smul_ne_zero u₂'.ne_zero hk₂
          have hmk₁ : mk F k₁ hk₁ = mk F k₁' hk₁'_ne0 :=
            ((mk_eq_mk_iff' F _ _ _ _).mpr ⟨u₁', rfl⟩).symm
          have hmk₂ : mk F k₂ hk₂ = mk F k₂' hk₂'_ne0 :=
            ((mk_eq_mk_iff' F _ _ _ _).mpr ⟨u₂', rfl⟩).symm
          have hk₂'_ne : k₂' ≠ k₁' := fun heq ↦ hpq (by rw [hmk₁, hmk₂]; simp [heq])
          have hcomb : (1 - μ) • k₁' + μ • k₂' = w := by
            rw [show k₁' = ((1 - μ)⁻¹ * a) • k₁ from rfl, show k₂' = (μ⁻¹ * b) • k₂ from rfl,
              smul_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ h1μ, one_mul,
              ← mul_assoc, mul_inv_cancel₀ hμ0, one_mul, hw_eq]
          obtain ⟨ν, hν⟩ := hcoset k₁' k₂' hk₂'_ne (Units.mk0 μ hμ0)
          have hν' : f ((1 - μ) • k₁' + μ • k₂') - f k₁' = (ν : F) • (f k₂' - f k₁') := hν
          have hfw : f w = (1 - (ν : F)) • f k₁' + (ν : F) • f k₂' := by
            rw [← hcomb]
            calc f ((1 - μ) • k₁' + μ • k₂')
                = (f ((1 - μ) • k₁' + μ • k₂') - f k₁') + f k₁' := by abel
              _ = (1 - (ν : F)) • f k₁' + (ν : F) • f k₂' := by
                    rw [hν', sub_smul, one_smul, smul_sub]; abel
          rw [hT_mk w hw, hmk₁, hmk₂, hT_mk k₁' hk₁'_ne0, hT_mk k₂' hk₂'_ne0,
            ← Subspace.mem_submodule_iff _ (hf_ne hw), submodule_joinLine, submodule_mk,
            submodule_mk, hfw]
          refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_) <;>
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine ⟨T, fun p q r ↦ ⟨hT_fwd p q r, fun hr ↦ ?_⟩, hT_mk⟩
  by_cases hpq : p = q
  · subst hpq; rw [mem_joinLine_self_iff] at hr ⊢; exact T.injective hr
  · have himg_sub : T '' (joinLine p q : Set (ℙ F V)) ⊆ (joinLine (T p) (T q) : Set (ℙ F V)) :=
      fun _ ⟨x, hx, hxt⟩ ↦ hxt ▸ hT_fwd p q x hx
    obtain ⟨hfin_rhs, hcard_rhs⟩ := finite_and_ncard_joinLine (T.injective.ne hpq)
    have himg_eq := Set.eq_of_subset_of_ncard_le himg_sub (by
      rw [Set.ncard_image_of_injective _ T.injective, (finite_and_ncard_joinLine hpq).2,
        hcard_rhs]) hfin_rhs
    rw [← SetLike.mem_coe, ← himg_eq] at hr
    obtain ⟨x, hx, hxt⟩ := hr; rwa [← T.injective hxt]

/-- Over a finite field $F$ with $|F| \ge 3$ and any $F$-vector space $V$ with
$\mathrm{rank}_F(V) \ge 3$, every bijection $f : V \simeq V$ fixing $0$ that preserves punctured
$F$-affine lines agrees globally with a $\sigma$-semilinear automorphism $L : V \simeq_\sigma V$
for some $\sigma \in \mathrm{Aut}(F)$. -/
theorem semilinearEquiv_of_affine_coset_preserving {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] (hq : 3 ≤ Nat.card F) (hV : 3 ≤ Module.rank F V)
    {f : V ≃ V} (hf0 : f 0 = 0)
    (hcoset : ∀ k c : V, c ≠ k → ∀ μ : Fˣ, ∃ ν : Fˣ,
      f ((1 - (μ : F)) • k + (μ : F) • c) - f k = (ν : F) • (f c - f k)) :
    ∃ (σ : RingAut F) (L : V ≃ₛₗ[σ.toRingHom] V), ∀ x : V, f x = L x := by
  classical
  have hf_ne : ∀ {x : V}, x ≠ 0 → f x ≠ 0 :=
    fun hx hfx ↦ hx (f.injective (hfx.trans hf0.symm))
  obtain ⟨T, hT_col, hT_mk⟩ := isCollineation_of_affine_coset_preserving hq hf0 hcoset
  obtain ⟨σ, L₀, hL₀_eq⟩ := hT_col.exists_semilinearEquiv_apply hV
  have hL₀_scale : ∀ {x : V} (hx : x ≠ 0), ∃ a : Fˣ, L₀ x = (a : F) • f x := fun {x} hx ↦ by
    have hmk : mk F (L₀ x) (map_zero L₀ ▸ L₀.injective.ne hx) = mk F (f x) (hf_ne hx) :=
      (semilinearMapEquiv_mk L₀ x hx).symm.trans ((hL₀_eq (mk F x hx)).symm.trans (hT_mk x hx))
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff F _ _ _ _).mp hmk
    exact ⟨a, ha.symm⟩
  let τ : V → Fˣ := fun x ↦ if hx : x = 0 then 1 else Classical.choose (hL₀_scale hx)
  have hτ_spec : ∀ {x : V}, x ≠ 0 → L₀ x = (τ x : F) • f x := fun {x} hx ↦ by
    simp only [τ, hx, ↓reduceDIte]; exact Classical.choose_spec (hL₀_scale hx)
  have hτ_indep : ∀ {u v : V} (hu : u ≠ 0) (hv : v ≠ 0),
      mk F u hu ≠ mk F v hv → τ u = τ v := by
    intro u v hu hv huv
    have hli : LinearIndependent F ![f u, f v] := by
      rw [← independent_mk_iff_LinearIndependent (hf_ne hu) (hf_ne hv), independent_pair_iff_ne]
      intro heq; apply huv; apply T.injective; rw [hT_mk u hu, hT_mk v hv, heq]
    have haff : ∀ μ : F, μ ≠ 0 → μ ≠ 1 → (τ u : F) + σ μ * ((τ v : F) - (τ u : F)) ≠ 0 := by
      intro μ hμ0 _
      let w : V := (1 - μ) • u + μ • v
      have hw0 : w ≠ 0 := fun hwz ↦ huv <| (mk_eq_mk_iff_mem_span hv hu).mpr (by
        have hmem : μ • v ∈ (F ∙ u) := by
          rw [show μ • v = -(1 - μ) • u by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hwz]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
        rw [show v = μ⁻¹ • (μ • v) from (inv_smul_smul₀ hμ0 v).symm]
        exact Submodule.smul_mem _ _ hmem) |>.symm
      obtain ⟨ν, hν⟩ := hcoset u v (fun h ↦ huv (by subst h; rfl)) (Units.mk0 μ hμ0)
      have hfw : f w = (1 - (ν : F)) • f u + (ν : F) • f v := by
        have hν' : f w - f u = (ν : F) • (f v - f u) := by simpa [w] using hν
        calc f w = (f w - f u) + f u := by abel
          _ = (1 - (ν : F)) • f u + (ν : F) • f v := by rw [hν', sub_smul, one_smul, smul_sub]; abel
      have hL₀w1 : L₀ w = ((τ w : F) * (1 - (ν : F))) • f u + ((τ w : F) * (ν : F)) • f v := by
        rw [hτ_spec hw0, hfw, smul_add, smul_smul, smul_smul]
      have hL₀w2 : L₀ w = (σ (1 - μ) * (τ u : F)) • f u + (σ μ * (τ v : F)) • f v := by
        dsimp only [w]
        rw [L₀.map_add, L₀.map_smulₛₗ, L₀.map_smulₛₗ, hτ_spec hu, hτ_spec hv, smul_smul, smul_smul]
        rfl
      have hcoeffs := Fintype.linearIndependent_iff.mp hli
        ![(τ w : F) * (1 - (ν : F)) - σ (1 - μ) * (τ u : F),
          (τ w : F) * (ν : F) - σ μ * (τ v : F)]
        (by
          rw [Fin.sum_univ_two]
          calc ((τ w : F) * (1 - (ν : F)) - σ (1 - μ) * (τ u : F)) • f u +
                ((τ w : F) * (ν : F) - σ μ * (τ v : F)) • f v
              = (((τ w : F) * (1 - (ν : F))) • f u + ((τ w : F) * (ν : F)) • f v) -
                  ((σ (1 - μ) * (τ u : F)) • f u + (σ μ * (τ v : F)) • f v) := by
                    simp only [sub_smul]; abel
            _ = 0 := by rw [← hL₀w1, ← hL₀w2, sub_self])
      have hsum_τ : (τ w : F) = (τ u : F) + σ μ * ((τ v : F) - (τ u : F)) := by
        have hc0 := sub_eq_zero.mp (hcoeffs 0); have hc1 := sub_eq_zero.mp (hcoeffs 1)
        calc (τ w : F) = (τ w : F) * (1 - (ν : F)) + (τ w : F) * (ν : F) := by ring
          _ = (1 - σ μ) * (τ u : F) + σ μ * (τ v : F) := by rw [hc0, hc1, map_sub, map_one]
          _ = (τ u : F) + σ μ * ((τ v : F) - (τ u : F)) := by ring
      exact hsum_τ ▸ (τ w).ne_zero
    by_contra hne
    have hdiff_ne : (τ v : F) - (τ u : F) ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (Units.ext h.symm))
    let μ₀ : F := σ.symm (-(τ u : F) / ((τ v : F) - (τ u : F)))
    have hμ₀_ne0 : μ₀ ≠ 0 := fun h0 ↦ (τ u).ne_zero <| by
      have h0' : -(τ u : F) / ((τ v : F) - (τ u : F)) = 0 := by simpa [μ₀] using congrArg σ h0
      simp [hdiff_ne] at h0'
    have hμ₀_ne1 : μ₀ ≠ 1 := fun h1 ↦ (τ v).ne_zero <| by
      have h1' : -(τ u : F) / ((τ v : F) - (τ u : F)) = 1 := by simpa [μ₀] using congrArg σ h1
      linear_combination -(div_eq_one_iff_eq hdiff_ne).mp h1'
    have hzero := haff μ₀ hμ₀_ne0 hμ₀_ne1
    rw [σ.apply_symm_apply, div_mul_cancel₀ _ hdiff_ne, add_neg_cancel] at hzero
    exact hzero rfl
  have hτ_const : ∀ {x y : V} (hx : x ≠ 0) (hy : y ≠ 0), τ x = τ y := fun {x y} hx hy ↦ by
    let S : Submodule F V := Submodule.span F ({x, y} : Set V)
    have hS_lt : S < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
      have hrank_S : Module.rank F S ≤ 2 := (rank_span_le _).trans
        (Cardinal.mk_insert_le.trans (by rw [Cardinal.mk_singleton]; norm_num))
      have h32 : (3 : Cardinal) ≤ 2 := hV.trans (by rw [← rank_top F V, ← htop]; exact hrank_S)
      norm_num at h32
    obtain ⟨z, hz⟩ : ∃ z : V, z ∉ S := by
      by_contra! hall; exact hS_lt.ne (Submodule.eq_top_iff'.mpr hall)
    have hz_x : z ∉ (F ∙ x : Submodule F V) := fun h ↦
      hz (Submodule.span_mono (Set.singleton_subset_iff.mpr (by simp)) h)
    have hz_y : z ∉ (F ∙ y : Submodule F V) := fun h ↦
      hz (Submodule.span_mono (Set.singleton_subset_iff.mpr (by simp)) h)
    have hz0 : z ≠ 0 := fun h ↦ hz (h ▸ S.zero_mem)
    exact (hτ_indep hx hz0 (fun h ↦ hz_x ((mk_eq_mk_iff_mem_span hz0 hx).mp h.symm))).trans
      (hτ_indep hz0 hy (fun h ↦ hz_y ((mk_eq_mk_iff_mem_span hz0 hy).mp h)))
  obtain ⟨x₀, hx₀0⟩ : ∃ x₀ : V, x₀ ≠ 0 := by
    by_contra! hall
    have : Subsingleton V := ⟨fun a b ↦ by rw [hall a, hall b]⟩
    have h30 : (3 : Cardinal) ≤ 0 := by rwa [rank_subsingleton' F V] at hV
    norm_num at h30
  let τ₀ : Fˣ := τ x₀
  let L : V ≃ₛₗ[σ.toRingHom] V :=
    { toFun := fun x ↦ ((τ₀⁻¹ : Fˣ) : F) • L₀ x, invFun := fun y ↦ L₀.symm ((τ₀ : F) • y)
      left_inv := fun x ↦ by
        dsimp only; rw [smul_smul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ τ₀.ne_zero, one_smul,
          L₀.symm_apply_apply]
      right_inv := fun y ↦ by
        dsimp only; rw [L₀.apply_symm_apply, smul_smul, Units.val_inv_eq_inv_val,
          inv_mul_cancel₀ τ₀.ne_zero, one_smul]
      map_add' := fun x y ↦ by rw [L₀.map_add, smul_add]
      map_smul' := fun μ x ↦ by
        rw [L₀.map_smulₛₗ, smul_smul, mul_comm ((τ₀⁻¹ : Fˣ) : F), ← smul_smul] }
  refine ⟨σ, L, fun x ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; rw [hf0, L.map_zero]
  · change f x = ((τ₀⁻¹ : Fˣ) : F) • L₀ x
    rw [hτ_spec hx0, hτ_const hx0 hx₀0, smul_smul, Units.val_inv_eq_inv_val,
      inv_mul_cancel₀ τ₀.ne_zero, one_smul]

/-- Over a finite field $F$, if a bijection $f : V \simeq V$ preserves punctured $F$-affine lines
through every basepoint $k \ne c_0$, then $f$ preserves punctured $F$-affine lines through every
basepoint $k \in V$ (including $c_0$). -/
theorem affine_coset_preserving_of_ne {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] {f : V ≃ V} {c₀ : V}
    (hcoset : ∀ k : V, k ≠ c₀ → ∀ c : V, c ≠ k → ∀ μ : Fˣ, ∃ ν : Fˣ,
      f ((1 - (μ : F)) • k + (μ : F) • c) - f k = (ν : F) • (f c - f k)) :
    ∀ k c : V, c ≠ k → ∀ μ : Fˣ, ∃ ν : Fˣ,
      f ((1 - (μ : F)) • k + (μ : F) • c) - f k = (ν : F) • (f c - f k) := by
  classical
  intro k c hck μ
  by_cases hkc : k = c₀
  · subst hkc
    by_cases hμ1 : μ = 1
    · subst hμ1; exact ⟨1, by simp⟩
    · have h1μ : 1 - (μ : F) ≠ 0 := sub_ne_zero.mpr (fun h ↦ hμ1 (Units.ext h.symm))
      let w : V := (1 - (μ : F)) • k + (μ : F) • c
      have hwc_eq : w - c = (1 - (μ : F)) • (k - c) := by
        simp only [w, sub_smul, one_smul, smul_sub]; abel
      have hwc : w ≠ c := fun h ↦ (smul_eq_zero.mp (by rw [← hwc_eq, h, sub_self])).elim
        h1μ (sub_ne_zero.mpr hck.symm)
      have hwk : w ≠ k := fun h ↦ (smul_eq_zero.mp (by
        rw [show (μ : F) • (c - k) = w - k by simp only [w, sub_smul, one_smul, smul_sub]; abel,
          h, sub_self])).elim μ.ne_zero (sub_ne_zero.mpr hck)
      let L' : Set V := (fun s : F ↦ f c + s • (f w - f c)) '' Set.univ
      have hL'_card : L'.ncard = Nat.card F := ncard_affineLine_eq (f.injective.ne hwc.symm)
      let pFun : Fˣ → V := fun t ↦ (1 - (t : F)) • k + (t : F) • c
      have hpFun_inj : Function.Injective pFun := fun t₁ t₂ ht ↦ Units.ext <| sub_eq_zero.mp <|
        (smul_eq_zero.mp (by
          rw [show ((t₁ : F) - (t₂ : F)) • (c - k) = pFun t₁ - pFun t₂ by
            simp only [pFun, sub_smul, one_smul, smul_sub]; abel, ht, sub_self])).resolve_right
          (sub_ne_zero.mpr hck)
      have hpFun_mem : ∀ t : Fˣ, f (pFun t) ∈ L' := fun t ↦ by
        let s : F := (1 - (t : F)) * (1 - (μ : F))⁻¹
        have hcomb : (1 - s) • c + s • w = pFun t := by
          have hsw : s • (w - c) = (1 - (t : F)) • (k - c) := by
            rw [hwc_eq, smul_smul, inv_mul_cancel_right₀ h1μ _]
          calc (1 - s) • c + s • w = c + s • (w - c) := by rw [sub_smul, one_smul, smul_sub]; abel
            _ = pFun t := by rw [hsw]; simp only [pFun, sub_smul, one_smul, smul_sub]; abel
        by_cases hs0 : s = 0
        · exact ⟨0, Set.mem_univ _, by simp [show pFun t = c by rw [← hcomb, hs0]; simp]⟩
        · obtain ⟨ν, hν⟩ := hcoset c hck w hwc (Units.mk0 s hs0)
          refine ⟨(ν : F), Set.mem_univ _, ?_⟩
          dsimp only; rw [← hcomb]
          calc f c + (ν : F) • (f w - f c)
              = f c + (f ((1 - s) • c + s • w) - f c) := by rw [← hν]; rfl
            _ = f ((1 - s) • c + s • w) := by abel
      have hfk_mem : f k ∈ L' := by
        let S₀ : Set V := (f ∘ pFun) '' Set.univ
        have hS₀_card : S₀.ncard = Nat.card F - 1 := by
          let _ := Fintype.ofFinite F
          rw [Set.ncard_image_of_injective _ (f.injective.comp hpFun_inj), Set.ncard_univ,
            Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]
        obtain ⟨y, hyL', hyS₀⟩ : ∃ y ∈ L', y ∉ S₀ := by
          have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card (α := F)
          by_contra! hall
          have hle : L'.ncard ≤ S₀.ncard := Set.ncard_le_ncard hall (Set.toFinite _)
          omega
        let z : V := f.symm y; have hfz : f z = y := f.apply_symm_apply y
        by_cases hzk : z = k
        · rwa [← hzk, hfz]
        · exfalso
          have hzc : z ≠ c := fun heq ↦ hyS₀ ⟨1, Set.mem_univ _, by simp [pFun, ← heq, hfz]⟩
          have hz_not : ∀ t : Fˣ, z ≠ pFun t := fun t heq ↦
            hyS₀ ⟨t, Set.mem_univ _, by dsimp only [Function.comp_apply]; rw [← heq, hfz]⟩
          let M : Set V := (fun s : F ↦ c + s • (z - c)) '' Set.univ
          have hL'_eq : (fun u : F ↦ f c + u • (f z - f c)) '' Set.univ = L' := by
            obtain ⟨u₀, _, hu₀⟩ := hyL'
            have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hzc (f.injective (by simpa [h0, hfz] using hu₀.symm))
            ext v; constructor
            · rintro ⟨u, _, rfl⟩
              refine ⟨u * u₀, Set.mem_univ _, ?_⟩
              dsimp only; rw [hfz, ← hu₀, add_sub_cancel_left, smul_smul]
            · rintro ⟨s, _, rfl⟩
              refine ⟨s * u₀⁻¹, Set.mem_univ _, ?_⟩
              dsimp only
              rw [hfz, ← hu₀, add_sub_cancel_left, smul_smul, inv_mul_cancel_right₀ hu₀_ne]
          have hfM_sub : f '' M ⊆ L' := by
            rw [← hL'_eq]; rintro _ ⟨_, ⟨s, _, rfl⟩, rfl⟩
            by_cases hs0 : s = 0
            · exact ⟨0, Set.mem_univ _, by simp [hs0]⟩
            · obtain ⟨ν, hν⟩ := hcoset c hck z hzc (Units.mk0 s hs0)
              refine ⟨(ν : F), Set.mem_univ _, ?_⟩
              have hpt : (1 - s) • c + s • z = c + s • (z - c) := by
                rw [sub_smul, one_smul, smul_sub]; abel
              dsimp only; rw [← hpt]
              calc f c + (ν : F) • (f z - f c)
                  = f c + (f ((1 - s) • c + s • z) - f c) := by rw [← hν]; rfl
                _ = f ((1 - s) • c + s • z) := by abel
          have hfM_eq : f '' M = L' := Set.eq_of_subset_of_ncard_le hfM_sub (by
            rw [Set.ncard_image_of_injective _ f.injective, ncard_affineLine_eq hzc.symm,
              hL'_card]) (Set.toFinite _)
          obtain ⟨_, ⟨s, _, rfl⟩, hfm⟩ : f w ∈ f '' M := hfM_eq.symm ▸ ⟨1, Set.mem_univ _, by simp⟩
          have hwm : c + s • (z - c) = w := f.injective hfm
          have hs0 : s ≠ 0 := fun h0 ↦ hwc (by simpa [h0] using hwm.symm)
          have hzc_eq : z - c = (s⁻¹ * (1 - (μ : F))) • (k - c) := by
            rw [mul_smul, ← show s • (z - c) = (1 - (μ : F)) • (k - c) by
              rw [eq_sub_of_add_eq' hwm, hwc_eq], inv_smul_smul₀ hs0]
          let t₀ : F := 1 - s⁻¹ * (1 - (μ : F))
          have hz_comb : z = (1 - t₀) • k + t₀ • c := by
            calc z = c + (z - c) := by abel
              _ = (1 - t₀) • k + t₀ • c := by
                    rw [hzc_eq]; simp only [t₀, sub_sub_cancel, sub_smul, one_smul, smul_sub]; abel
          by_cases ht₀ : t₀ = 0
          · exact hzk (by simpa [ht₀] using hz_comb)
          · exact hz_not (Units.mk0 t₀ ht₀) hz_comb
      obtain ⟨u, _, hu⟩ := hfk_mem
      have hu0 : u ≠ 0 := fun h0 ↦ hck (f.injective (by simpa [h0] using hu))
      have hu1 : u ≠ 1 := fun h1 ↦ hwk (f.injective (by simpa [h1] using hu))
      have h1u : 1 - u⁻¹ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hu1 (by rw [← inv_inv u, ← h, inv_one]))
      refine ⟨Units.mk0 (1 - u⁻¹) h1u, ?_⟩
      change f w - f k = (1 - u⁻¹) • (f c - f k)
      have hfw_sub : f w - f c = u⁻¹ • (f k - f c) := by
        rw [show f k - f c = u • (f w - f c) by rw [← hu, add_sub_cancel_left], inv_smul_smul₀ hu0]
      calc f w - f k = (f w - f c) - (f k - f c) := by abel
        _ = (1 - u⁻¹) • (f c - f k) := by rw [hfw_sub, sub_smul, one_smul, smul_sub, smul_sub]; abel
  · exact hcoset k hkc c hck μ

end Projectivization

end PaperLib
