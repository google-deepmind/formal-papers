module

public import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.Defs
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Prime-Norm Forms, Cox's Prime Representation Formula, and Class Sums

Prime-norm binary quadratic forms, Cox's formula relating prime representation numbers `r_f(p)` to
stabilizer orders and properly equivalent modular roots, modular root counts via Kronecker symbols,
the Dirichlet--Weber class-sum identity over `primitiveReducedForms`, and universal prime
representation bounds (`≤ 6` and `≤ 12`) on `TauCeti.BinaryQuadraticForm ℤ`.

## Main declarations

* `TauCeti.BinaryQuadraticForm.discrim_primeNormForm`,
  `TauCeti.BinaryQuadraticForm.a_pos_primeNormForm`,
  `TauCeti.BinaryQuadraticForm.isPrimitive_primeNormForm`: discriminant, positivity, and
  primitivity of the prime-norm form `P_{D,p,r}`.
* `TauCeti.BinaryQuadraticForm.reprCount_prime_eq_card_stabilizer_mul`,
  `TauCeti.BinaryQuadraticForm.reprCount_prime_of_isPrimitive`: Cox's prime representation formula
  `r_f(p) = |Stab(f)| * |Z_f^{eq}(p)|` and its primitive specialization `w(D) * |Z_f^{eq}(p)|`.
* `TauCeti.BinaryQuadraticForm.card_modRootFinset_le_one_of_dvd`,
  `TauCeti.BinaryQuadraticForm.card_modRootFinset_of_not_dvd`,
  `TauCeti.BinaryQuadraticForm.card_modRootFinset_le_two`: modular root counts `|Z_D(p)|` in terms
  of `1 + kroneckerSym D p`.
* `TauCeti.BinaryQuadraticForm.sum_primitiveReducedForms_reprCount_eq`,
  `TauCeti.BinaryQuadraticForm.sum_primitiveReducedForms_reprCount_of_discrim_eq`: the
  Dirichlet--Weber class-sum identity over primitive reduced forms.
* `TauCeti.BinaryQuadraticForm.reprCount_prime_le_card_stabilizer_of_dvd`,
  `TauCeti.BinaryQuadraticForm.reprCount_prime_le_six_of_dvd`,
  `TauCeti.BinaryQuadraticForm.reprCount_prime_eq_zero_of_not_isPrimitive`,
  `TauCeti.BinaryQuadraticForm.reprCount_prime_le_six_of_not_isPrimitive`,
  `TauCeti.BinaryQuadraticForm.reprCount_prime_le_twelve`: ramified, imprimitive, and universal
  prime representation bounds.
-/

@[expose] public section

open Finset MulAction
open scoped MatrixGroups

namespace TauCeti.BinaryQuadraticForm

/-! ### Prime-norm forms, Cox's prime representation formula, and class sums -/

/-- Whenever `D ≡ 0, 1 (mod 4)` and `r ∈ modRootFinset D p`, `(primeNormForm D p r).discrim = D`. -/
theorem discrim_primeNormForm {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) {p r : ℕ}
    (hr : r ∈ modRootFinset D p) : (primeNormForm D p r).discrim = D := by
  have hmul := Int.mul_ediv_cancel' (mem_modRootFinset.mp hr).2
  rw [discrim_def, _root_.discrim, primeNormForm_a, primeNormForm_b, primeNormForm_c]
  linear_combination -4 * hmul - four_mul_normPoly hD r

/-- Whenever `r ∈ modRootFinset D p`, `0 < (primeNormForm D p r).a`. -/
theorem a_pos_primeNormForm {D : ℤ} {p r : ℕ} (hr : r ∈ modRootFinset D p) :
    0 < (primeNormForm D p r).a := by
  have hrp := (mem_modRootFinset.mp hr).1; rw [primeNormForm_a]; omega

/-- For `D ≡ 0, 1 (mod 4)`, prime `p ∤ D`, and `r ∈ modRootFinset D p`, `primeNormForm D p r` is
primitive. -/
theorem isPrimitive_primeNormForm {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) {p r : ℕ} (hp : p.Prime)
    (hndvd : ¬ (p : ℤ) ∣ D) (hr : r ∈ modRootFinset D p) :
    (primeNormForm D p r).IsPrimitive := by
  rw [isPrimitive_iff]; by_contra hne1
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
  obtain ⟨hqa, hqb, _⟩ := ((primeNormForm D p r).dvd_content_iff q).mp hqdvd
  rw [primeNormForm_a, Int.natCast_dvd_natCast] at hqa
  obtain rfl : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqa
  apply hndvd; rw [← discrim_primeNormForm hD hr, discrim_def, _root_.discrim, primeNormForm_a]
  exact dvd_sub (dvd_pow hqb two_ne_zero) ((dvd_mul_of_dvd_right dvd_rfl 4).mul_right _)

private theorem eq_T_zpow_mul_of_bottom_eq {γ₁ γ₂ : SL(2, ℤ)}
    (h10 : γ₂ 1 0 = γ₁ 1 0) (h11 : γ₂ 1 1 = γ₁ 1 1) :
    ∃ k : ℤ, γ₂ = ModularGroup.T ^ k * γ₁ := by
  set M : SL(2, ℤ) := γ₂ * γ₁⁻¹
  have hM10 : M 1 0 = 0 := by
    simp only [M, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.inv_apply_zero_zero, Matrix.SpecialLinearGroup.inv_apply_one_zero,
      h10, h11]; ring
  have hM11 : M 1 1 = 1 := by
    have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ₁
    simp only [M, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.inv_apply_zero_one, Matrix.SpecialLinearGroup.inv_apply_one_one,
      h10, h11]; linear_combination hdet
  have hM00 : M 0 0 = 1 := by
    have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one M
    rw [hM10, hM11] at hdet; linear_combination hdet
  refine ⟨M 0 1, ?_⟩
  have hMT : ModularGroup.T ^ (M 0 1) = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hM00, hM10, hM11]
  rw [hMT]; simp [M]

private def primeReprMatrices (f : BinaryQuadraticForm ℤ) (p : ℕ) : Set SL(2, ℤ) :=
  {γ : SL(2, ℤ) | ∃ r ∈ f.equivModRootFinset p, γ • f = primeNormForm f.discrim p r}

private theorem primeReprMatrices_to_shell_bijective {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) {p : ℕ} (hp : p.Prime) :
    Function.Bijective (fun γ : ↥(primeReprMatrices f p) ↦
      (⟨(γ.val 1 1, -γ.val 1 0), by
        obtain ⟨r, -, hγ⟩ := γ.property; rw [mem_reprShell_iff_of_posDef ha hD]
        calc f.eval (γ.val 1 1) (-γ.val 1 0) = (γ.val • f).eval 1 0 := by rw [eval_smul]; simp
          _ = (p : ℤ) := by rw [eval_one_zero, hγ, primeNormForm_a]⟩ : ↥(f.reprShell p))) := by
  constructor
  · rintro ⟨γ₁, r₁, hr₁, hγ₁⟩ ⟨γ₂, r₂, hr₂, hγ₂⟩ heq
    have hpair := Prod.mk.inj (congrArg Subtype.val heq); dsimp only at hpair
    obtain ⟨k, hk⟩ := eq_T_zpow_mul_of_bottom_eq (by linarith [hpair.2]) hpair.1.symm
    have hb_eq : (γ₂ • f).b = (ModularGroup.T ^ k • (γ₁ • f)).b := by rw [hk, mul_smul]
    rw [hγ₁, hγ₂, T_zpow_smul, primeNormForm_a, primeNormForm_b, primeNormForm_b] at hb_eq
    dsimp only at hb_eq
    have hr₁p := (mem_modRootFinset.mp (mem_equivModRootFinset.mp hr₁).1).1
    have hr₂p := (mem_modRootFinset.mp (mem_equivModRootFinset.mp hr₂).1).1
    have hpk : (p : ℤ) * k = (r₁ : ℤ) - (r₂ : ℤ) := by linarith
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hkn | rfl | hkp <;> [nlinarith; rfl; nlinarith]
    exact Subtype.ext (by dsimp only; rw [hk, hk0, zpow_zero, one_mul])
  · rintro ⟨⟨s, t⟩, hst⟩
    have heval : f.eval s t = (p : ℤ) := (mem_reprShell_iff_of_posDef ha hD).mp hst
    have hst_ne : s ≠ 0 ∨ t ≠ 0 := by
      by_contra! h0; rcases h0 with ⟨rfl, rfl⟩
      have h0p : (0 : ℤ) = p := by simpa [eval_def] using heval
      exact hp.ne_zero (by omega)
    obtain ⟨_, _, -, _, _, hscale⟩ := exists_isCoprime_eval_eq_gcd_sq_mul f s t hst_ne
    have hgcd_sq_dvd : Int.gcd s t ^ 2 ∣ p := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_pow, ← heval, hscale]; exact dvd_mul_right _ _
    have hgcd1 : Int.gcd s t = 1 :=
      (hp.eq_one_or_self_of_dvd _ ((Dvd.intro_left _ rfl).trans hgcd_sq_dvd)).resolve_right
        fun hp' ↦ by nlinarith [Nat.le_of_dvd hp.pos (hp' ▸ hgcd_sq_dvd), hp.two_le]
    obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd1
    let γ₀ : SL(2, ℤ) := ⟨Matrix.of ![![u, v], ![-t, s]], by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination huv⟩
    have hγ₀a : (γ₀ • f).a = (p : ℤ) := by
      rw [← eval_one_zero, eval_smul]; simpa [γ₀] using heval
    have hpar : ((γ₀ • f).b - discrParity f.discrim) % 2 = 0 := by
      have hmod := Int.discrim_emod_four (γ₀ • f).a (γ₀ • f).b (γ₀ • f).c
      rw [← discrim_def, discrim_smul] at hmod; rw [discrParity_def]
      rcases f.discrim_emod_four_eq_zero_or_one with h4 | h4 <;> simp [h4] at hmod ⊢ <;> omega
    set m : ℤ := ((γ₀ • f).b - discrParity f.discrim) / 2
    have hm : (γ₀ • f).b = 2 * m + discrParity f.discrim := by omega
    have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
    set k : ℤ := m / (p : ℤ); set r : ℕ := (m % (p : ℤ)).toNat
    have hr_lt : r < p := by
      have := Int.emod_nonneg m hp_pos.ne'; have := Int.emod_lt_of_pos m hp_pos; omega
    have hr_eq : (r : ℤ) = m - (p : ℤ) * k := by
      linarith [Int.toNat_of_nonneg (Int.emod_nonneg m hp_pos.ne'), Int.mul_ediv_add_emod m p]
    set γ : SL(2, ℤ) := ModularGroup.T ^ k * γ₀
    have hγa : (γ • f).a = (p : ℤ) := by rw [mul_smul, T_zpow_smul, hγ₀a]
    have hγb : (γ • f).b = 2 * (r : ℤ) + discrParity f.discrim := by
      rw [mul_smul, T_zpow_smul, hγ₀a, hm, hr_eq]; dsimp only; ring
    have hpc : (p : ℤ) * (γ • f).c = normPoly f.discrim r := by
      have hd := discrim_smul γ f; rw [discrim_def, _root_.discrim, hγa, hγb] at hd
      linarith [four_mul_normPoly f.discrim_emod_four_eq_zero_or_one r]
    have hγ_form : γ • f = primeNormForm f.discrim p r := by
      ext; exacts [hγa, hγb, by rw [primeNormForm_c, ← hpc, Int.mul_ediv_cancel_left _ hp_pos.ne']]
    refine ⟨⟨γ, r, mem_equivModRootFinset.mpr ⟨mem_modRootFinset.mpr ⟨hr_lt, ⟨_, hpc.symm⟩⟩,
      ⟨γ, hγ_form⟩⟩, hγ_form⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change ((ModularGroup.T ^ k * γ₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = s
      rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
      simp [γ₀, Matrix.mul_apply, Fin.sum_univ_two]
    · change -(((ModularGroup.T ^ k * γ₀ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = t
      rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
      simp [γ₀, Matrix.mul_apply, Fin.sum_univ_two]

private theorem prod_stabilizer_to_primeReprMatrices_bijective (f : BinaryQuadraticForm ℤ)
    (p : ℕ) :
    Function.Bijective
      (fun x : ↥(f.equivModRootFinset p) × ↥(stabilizer SL(2, ℤ) f) ↦
        (⟨Classical.choose (mem_equivModRootFinset.mp x.1.property).2 * x.2.val, x.1.val,
          x.1.property, by
            rw [mul_smul, mem_stabilizer_iff.mp x.2.property]
            exact Classical.choose_spec (mem_equivModRootFinset.mp x.1.property).2⟩ :
          ↥(primeReprMatrices f p))) := by
  constructor
  · rintro ⟨⟨r₁, hr₁⟩, ⟨σ₁, hσ₁⟩⟩ ⟨⟨r₂, hr₂⟩, ⟨σ₂, hσ₂⟩⟩ heq
    have hmat := congrArg Subtype.val heq
    dsimp only at hmat
    have hforms : primeNormForm f.discrim p r₁ = primeNormForm f.discrim p r₂ := by
      calc primeNormForm f.discrim p r₁
          = (Classical.choose (mem_equivModRootFinset.mp hr₁).2 * σ₁) • f := by
              rw [mul_smul, mem_stabilizer_iff.mp hσ₁]
              exact (Classical.choose_spec (mem_equivModRootFinset.mp hr₁).2).symm
        _ = primeNormForm f.discrim p r₂ := by
              rw [hmat, mul_smul, mem_stabilizer_iff.mp hσ₂]
              exact Classical.choose_spec (mem_equivModRootFinset.mp hr₂).2
    have hr_eq : r₁ = r₂ := by
      have hb := congrArg BinaryQuadraticForm.b hforms; simp only [primeNormForm_b] at hb; omega
    subst hr_eq; exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmat))
  · rintro ⟨γ, r, hr, hγ⟩
    set γ_r := Classical.choose (mem_equivModRootFinset.mp hr).2
    have hstab : γ_r⁻¹ * γ ∈ stabilizer SL(2, ℤ) f := by
      rw [mem_stabilizer_iff, mul_smul, hγ,
        ← Classical.choose_spec (mem_equivModRootFinset.mp hr).2, inv_smul_smul]
    exact ⟨(⟨r, hr⟩, ⟨γ_r⁻¹ * γ, hstab⟩), Subtype.ext (mul_inv_cancel_left γ_r γ)⟩

/-- **Cox's prime representation formula**: for positive definite `f` and prime `p`,
`f.reprCount p = Nat.card (MulAction.stabilizer SL(2, ℤ) f) * #(f.equivModRootFinset p)`. -/
theorem reprCount_prime_eq_card_stabilizer_mul {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) {p : ℕ} (hp : p.Prime) :
    f.reprCount p = Nat.card (stabilizer SL(2, ℤ) f) * #(f.equivModRootFinset p) := by
  have hcard1 := (Nat.card_eq_of_bijective _ (primeReprMatrices_to_shell_bijective ha hD hp)).trans
    (Nat.card_eq_finsetCard _)
  have hcard2 := Nat.card_eq_of_bijective _ (prod_stabilizer_to_primeReprMatrices_bijective f p)
  rw [reprCount_def, ← hcard1, ← hcard2, Nat.card_prod, Nat.card_eq_finsetCard, mul_comm]

/-- **Cox's prime representation formula for primitive forms**: for primitive positive definite `f`
and prime `p`, `f.reprCount p = orderUnitCount f.discrim * #(f.equivModRootFinset p)`. -/
theorem reprCount_prime_of_isPrimitive {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) (hf : f.IsPrimitive) {p : ℕ} (hp : p.Prime) :
    f.reprCount p = orderUnitCount f.discrim * #(f.equivModRootFinset p) := by
  rw [reprCount_prime_eq_card_stabilizer_mul ha hD hp, card_stabilizer_of_isPrimitive hf hD]

/-- When prime `p ∣ D` (`D ≡ 0, 1 (mod 4)`), `#(modRootFinset D p) ≤ 1`. -/
theorem card_modRootFinset_le_one_of_dvd {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) {p : ℕ}
    (hp : p.Prime) (hdvd : (p : ℤ) ∣ D) : #(modRootFinset D p) ≤ 1 := by
  refine card_le_one_iff.mpr fun {r₁ r₂} hr₁ hr₂ ↦ ?_
  obtain ⟨hr₁p, hd₁⟩ := mem_modRootFinset.mp hr₁; obtain ⟨hr₂p, hd₂⟩ := mem_modRootFinset.mp hr₂
  rcases eq_or_ne p 2 with rfl | hp2
  · have hD4 : D % 4 = 0 := by omega
    rw [normPoly_def, discrParity_of_emod_four_eq_zero hD4, zero_mul, add_zero] at hd₁ hd₂
    have hdiff : (2 : ℤ) ∣ (r₁ : ℤ) ^ 2 - (r₂ : ℤ) ^ 2 := by simpa using dvd_sub hd₁ hd₂
    rcases (by omega : r₁ = 0 ∨ r₁ = 1) with rfl | rfl <;>
      rcases (by omega : r₂ = 0 ∨ r₂ = 1) with rfl | rfl <;> first | rfl | omega
  · have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hlin (r : ℕ) (hd : (p : ℤ) ∣ normPoly D r) : (p : ℤ) ∣ 2 * (r : ℤ) + discrParity D := by
      have : (p : ℤ) ∣ 4 * normPoly D r + D := dvd_add (hd.mul_left 4) hdvd
      rw [four_mul_normPoly hD r, sub_add_cancel] at this; exact hpr.dvd_of_dvd_pow this
    have hsub : (p : ℤ) ∣ 2 * ((r₁ : ℤ) - (r₂ : ℤ)) := by
      convert dvd_sub (hlin r₁ hd₁) (hlin r₂ hd₂) using 1; ring
    have hnot2 : ¬ (p : ℤ) ∣ 2 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.natCast_dvd_natCast]
      exact fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    obtain ⟨k, hk⟩ := (hpr.dvd_or_dvd hsub).resolve_left hnot2
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hkn | rfl | hkp <;> [nlinarith; rfl; nlinarith]
    rw [hk0, mul_zero] at hk; omega

/-- When prime `p ∤ D` (`D ≡ 0, 1 (mod 4)`), `(#(modRootFinset D p) : ℤ) = 1 + kroneckerSym D p`. -/
theorem card_modRootFinset_of_not_dvd {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) {p : ℕ}
    (hp : p.Prime) (hndvd : ¬ (p : ℤ) ∣ D) :
    (#(modRootFinset D p) : ℤ) = 1 + kroneckerSym D p := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hD4 : D % 4 = 1 := hD.resolve_left fun h ↦ hndvd (by omega)
    have hb : discrParity D = 1 := discrParity_of_emod_four_ne_zero (by omega)
    have h4a : 4 * discrParam D = D - 1 := by have := four_mul_discrParam hD; omega
    rw [Nat.cast_ofNat, kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight]
    have hodd : D % 2 ≠ 0 := by omega
    rcases (by omega : D % 8 = 1 ∨ D % 8 = 5) with h8 | h8
    · have ha_even : (2 : ℤ) ∣ discrParam D := by omega
      have hset : modRootFinset D 2 = {0, 1} := by
        ext r; simp only [mem_modRootFinset, normPoly_def, hb, one_mul, mem_insert, mem_singleton]
        refine ⟨fun ⟨_, _⟩ ↦ by omega, ?_⟩; rintro (rfl | rfl)
        · exact ⟨by omega, by simpa using ha_even.neg_right⟩
        · exact ⟨by omega, by convert dvd_sub (dvd_refl (2 : ℤ)) ha_even using 1; ring⟩
      rw [hset]; simp [hodd, h8]
    · have ha_odd : ¬ (2 : ℤ) ∣ discrParam D := by omega
      have hset : modRootFinset D 2 = ∅ := by
        ext r; simp only [mem_modRootFinset, normPoly_def, hb, one_mul, notMem_empty, iff_false,
          not_and]
        intro hr2 hd; rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
        · exact ha_odd (by omega)
        · exact ha_odd (by omega)
      rw [hset]; simp [hodd, h8]
  · let : Fact p.Prime := ⟨hp⟩
    rw [kroneckerSym_eq_legendreSym D p hp2, add_comm, ← legendreSym.card_sqrts p hp2 D]
    congr 1
    have h2ne : (2 : ZMod p) ≠ 0 := by
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) from rfl, Ne, CharP.cast_eq_zero_iff (ZMod p) p]
      exact fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hnot2 : ¬ (p : ℤ) ∣ 2 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, Int.natCast_dvd_natCast]
      exact fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    refine card_nbij' (fun r ↦ 2 * (r : ZMod p) + (discrParity D : ZMod p))
      (fun x ↦ ((2 : ZMod p)⁻¹ * (x - (discrParity D : ZMod p))).val) ?_ ?_ ?_ ?_
    · intro r hr
      have h4dvd : (p : ℤ) ∣ (2 * (r : ℤ) + discrParity D) ^ 2 - D := by
        rw [← four_mul_normPoly hD r]; exact ((mem_modRootFinset.mp (mem_coe.mp hr)).2).mul_left 4
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h4dvd; push_cast at hz
      exact mem_coe.mpr (Set.mem_toFinset.mpr (sub_eq_zero.mp hz))
    · intro x hx
      have hx2 : x ^ 2 = (D : ZMod p) := Set.mem_toFinset.mp (mem_coe.mp hx)
      set y : ZMod p := (2 : ZMod p)⁻¹ * (x - (discrParity D : ZMod p))
      refine mem_coe.mpr (mem_modRootFinset.mpr ⟨y.val_lt, ?_⟩)
      have hy_eq : 2 * (y.val : ZMod p) + (discrParity D : ZMod p) = x := by
        rw [ZMod.natCast_zmod_val]; dsimp only [y]; rw [mul_inv_cancel_left₀ h2ne, sub_add_cancel]
      have hz : (((2 * (y.val : ℤ) + discrParity D) ^ 2 - D : ℤ) : ZMod p) = 0 := by
        push_cast; rw [hy_eq, hx2, sub_self]
      have h4dvd : (p : ℤ) ∣ 4 * normPoly D y.val := by
        rw [four_mul_normPoly hD y.val]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
      have h2dvd : (p : ℤ) ∣ 2 * normPoly D y.val :=
        (hpr.dvd_or_dvd (by convert h4dvd using 1; ring :
          (p : ℤ) ∣ 2 * (2 * normPoly D y.val))).resolve_left hnot2
      exact (hpr.dvd_or_dvd h2dvd).resolve_left hnot2
    · intro r hr; dsimp only
      rw [add_sub_cancel_right, inv_mul_cancel_left₀ h2ne, ZMod.val_natCast,
        Nat.mod_eq_of_lt (mem_modRootFinset.mp (mem_coe.mp hr)).1]
    · intro x _; dsimp only; rw [ZMod.natCast_zmod_val, mul_inv_cancel_left₀ h2ne, sub_add_cancel]

/-- For `D ≡ 0, 1 (mod 4)` and prime `p`, `#(modRootFinset D p) ≤ 2`. -/
theorem card_modRootFinset_le_two {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) {p : ℕ} (hp : p.Prime) :
    #(modRootFinset D p) ≤ 2 := by
  by_cases hdvd : (p : ℤ) ∣ D
  · exact (card_modRootFinset_le_one_of_dvd hD hp hdvd).trans (by omega)
  · have h := card_modRootFinset_of_not_dvd hD hp hdvd
    rcases kroneckerSym_trichotomy D p with hk | hk | hk <;> omega

/-- **Dirichlet--Weber class-sum identity**: for `n ≠ 0` with `-n ≡ 0, 1 (mod 4)` and prime
`p ∤ -n`, `∑ Q ∈ primitiveReducedForms n, Q.reprCount p = w(-n) * (1 + kroneckerSym (-n) p)`. -/
theorem sum_primitiveReducedForms_reprCount_eq {n p : ℕ} (hn0 : n ≠ 0)
    (hn : (-n : ℤ) % 4 = 0 ∨ (-n : ℤ) % 4 = 1) (hp : p.Prime)
    (hndvd : ¬ (p : ℤ) ∣ (-n : ℤ)) :
    (∑ Q ∈ primitiveReducedForms n, (Q.reprCount p : ℤ)) =
      (orderUnitCount (-n : ℤ) : ℤ) * (1 + kroneckerSym (-n : ℤ) p) := by
  have : NeZero n := ⟨hn0⟩; have hneg : (-n : ℤ) < 0 := by omega
  have hQ_pos : ∀ Q ∈ primitiveReducedForms n,
      Q.discrim = (-n : ℤ) ∧ 0 < Q.a ∧ Q.IsPrimitive := fun Q hQ ↦
    (mem_posDef_inf_primitiveForms n).mp
      (mem_posDef_inf_primitiveForms_of_mem_primitiveReducedForms hQ)
  have hpart : modRootFinset (-n : ℤ) p =
      (primitiveReducedForms n).biUnion (fun Q ↦ Q.equivModRootFinset p) := by
    ext r; simp only [mem_biUnion]
    refine ⟨fun hr ↦ ?_, fun ⟨Q, hQ, hr⟩ ↦
      (hQ_pos Q hQ).1 ▸ equivModRootFinset_subset_modRootFinset Q p hr⟩
    have hP_mem : primeNormForm (-n : ℤ) p r ∈ posDef n ⊓ primitiveForms (-n : ℤ) :=
      (mem_posDef_inf_primitiveForms n).mpr
        ⟨discrim_primeNormForm hn hr, a_pos_primeNormForm hr,
          isPrimitive_primeNormForm hn hp hndvd hr⟩
    obtain ⟨⟨Q, hQ⟩, hquot⟩ := posDefProperClass_mk_primitiveReducedForms_bijective.2
      (Quotient.mk'' ⟨primeNormForm (-n : ℤ) p r, hP_mem⟩)
    obtain ⟨γ, hγ⟩ := Quotient.exact' hquot
    have hγ' : γ • primeNormForm (-n : ℤ) p r = Q := by
      simpa only [SubMulAction.val_smul] using congrArg Subtype.val hγ
    have hQD : Q.discrim = (-n : ℤ) := (hQ_pos Q hQ).1
    exact ⟨Q, hQ, mem_equivModRootFinset.mpr ⟨hQD ▸ hr, ⟨γ⁻¹, by rw [hQD, ← hγ', inv_smul_smul]⟩⟩⟩
  have hdisj : Set.PairwiseDisjoint (primitiveReducedForms n : Set (BinaryQuadraticForm ℤ))
      (fun Q ↦ Q.equivModRootFinset p) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    obtain ⟨γ₁, hγ₁⟩ := (mem_equivModRootFinset.mp hr₁).2
    obtain ⟨γ₂, hγ₂⟩ := (mem_equivModRootFinset.mp hr₂).2
    rw [(hQ_pos Q₁ hQ₁).1] at hγ₁; rw [(hQ_pos Q₂ hQ₂).1] at hγ₂
    have horb : (γ₁⁻¹ * γ₂) • Q₂ = Q₁ := by rw [mul_smul, hγ₂, ← hγ₁, inv_smul_smul]
    have hbij := posDefProperClass_mk_primitiveReducedForms_bijective (D := n).1
      (a₁ := ⟨Q₁, hQ₁⟩) (a₂ := ⟨Q₂, hQ₂⟩) <| Quotient.sound' ⟨γ₁⁻¹ * γ₂, Subtype.ext <| by
        simpa only [SubMulAction.val_smul] using horb⟩
    exact hne (congrArg Subtype.val hbij)
  have hsum_nat : (∑ Q ∈ primitiveReducedForms n, Q.reprCount p) =
      orderUnitCount (-n : ℤ) * #(modRootFinset (-n : ℤ) p) := by
    calc ∑ Q ∈ primitiveReducedForms n, Q.reprCount p
        = ∑ Q ∈ primitiveReducedForms n, orderUnitCount (-n : ℤ) * #(Q.equivModRootFinset p) :=
            sum_congr rfl fun Q hQ ↦ by
              obtain ⟨hQD, hQa, hQp⟩ := hQ_pos Q hQ
              rw [reprCount_prime_of_isPrimitive hQa (hQD ▸ hneg) hQp hp, hQD]
      _ = orderUnitCount (-n : ℤ) * #(modRootFinset (-n : ℤ) p) := by
            rw [← mul_sum, hpart, card_biUnion hdisj]
  rw [← Nat.cast_sum, hsum_nat, Nat.cast_mul, card_modRootFinset_of_not_dvd hn hp hndvd]

/-- Specialization of `sum_primitiveReducedForms_reprCount_eq` when `f.discrim = -n`. -/
theorem sum_primitiveReducedForms_reprCount_of_discrim_eq {f : BinaryQuadraticForm ℤ} {n p : ℕ}
    (hn0 : n ≠ 0) (hfD : f.discrim = (-n : ℤ)) (hp : p.Prime)
    (hndvd : ¬ (p : ℤ) ∣ (-n : ℤ)) :
    (∑ Q ∈ primitiveReducedForms n, (Q.reprCount p : ℤ)) =
      (orderUnitCount (-n : ℤ) : ℤ) * (1 + kroneckerSym (-n : ℤ) p) :=
  sum_primitiveReducedForms_reprCount_eq hn0 (hfD ▸ f.discrim_emod_four_eq_zero_or_one) hp hndvd

/-- When prime `p ∣ f.discrim`, `f.reprCount p ≤ Nat.card (stabilizer SL(2, ℤ) f)`. -/
theorem reprCount_prime_le_card_stabilizer_of_dvd {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ f.discrim) :
    f.reprCount p ≤ Nat.card (stabilizer SL(2, ℤ) f) := by
  rw [reprCount_prime_eq_card_stabilizer_mul ha hD hp]
  have hle1 : #(f.equivModRootFinset p) ≤ 1 :=
    (card_le_card (equivModRootFinset_subset_modRootFinset f p)).trans
      (card_modRootFinset_le_one_of_dvd f.discrim_emod_four_eq_zero_or_one hp hdvd)
  exact (Nat.mul_le_mul_left _ hle1).trans (Nat.mul_one _).le

/-- When prime `p ∣ f.discrim`, `f.reprCount p ≤ 6`. -/
theorem reprCount_prime_le_six_of_dvd {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) {p : ℕ} (hp : p.Prime) (hdvd : (p : ℤ) ∣ f.discrim) :
    f.reprCount p ≤ 6 :=
  (reprCount_prime_le_card_stabilizer_of_dvd ha hD hp hdvd).trans (card_stabilizer_le_six hD)

/-- Imprimitive positive definite `f` represents no prime `p ≠ f.content`: `f.reprCount p = 0`. -/
theorem reprCount_prime_eq_zero_of_not_isPrimitive {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) (hf : ¬ f.IsPrimitive) {p : ℕ} (hp : p.Prime) (hne : p ≠ f.content) :
    f.reprCount p = 0 := by
  rw [reprCount_eq_zero_iff_of_posDef ha hD]; intro x y hxy
  have hdvd : f.content ∣ p := Int.natCast_dvd_natCast.mp <| by
    rw [← hxy]; exact (f.dvd_content_iff_forall_eval f.content).mp dvd_rfl x y
  rcases hp.eq_one_or_self_of_dvd f.content hdvd with h1 | heq
  · exact hf ((isPrimitive_iff f).mpr h1)
  · exact hne heq.symm

/-- For imprimitive positive definite `f` and prime `p`, `f.reprCount p ≤ 6`. -/
theorem reprCount_prime_le_six_of_not_isPrimitive {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) (hf : ¬ f.IsPrimitive) {p : ℕ} (hp : p.Prime) :
    f.reprCount p ≤ 6 := by
  by_cases hpc : p = f.content
  · refine reprCount_prime_le_six_of_dvd ha hD hp ?_
    rw [hpc, f.discrim_eq_content_sq_mul, sq, mul_assoc]; exact dvd_mul_right _ _
  · rw [reprCount_prime_eq_zero_of_not_isPrimitive ha hD hf hp hpc]; omega

/-- **Universal prime bound**: for positive definite `f` and prime `p`, `f.reprCount p ≤ 12`. -/
theorem reprCount_prime_le_twelve {f : BinaryQuadraticForm ℤ} (ha : 0 < f.a) (hD : f.discrim < 0)
    {p : ℕ} (hp : p.Prime) : f.reprCount p ≤ 12 := by
  rw [reprCount_prime_eq_card_stabilizer_mul ha hD hp]
  exact Nat.mul_le_mul (card_stabilizer_le_six hD)
    ((card_le_card (equivModRootFinset_subset_modRootFinset f p)).trans
      (card_modRootFinset_le_two f.discrim_emod_four_eq_zero_or_one hp))

end TauCeti.BinaryQuadraticForm
