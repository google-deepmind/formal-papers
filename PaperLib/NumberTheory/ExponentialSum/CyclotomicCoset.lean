module

public import PaperLib.NumberTheory.ExponentialSum.PowerGaussSum
public import PaperLib.NumberTheory.ExponentialSum.SplitCharSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.NumberTheory.ExponentialSum.KummerCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.IntervalCases

/-!
# Cyclotomic Cosets and Buratti–Pasotti Shifted Coset-Intersection Bounds

For a finite field $F$ of cardinality $q = |F|$, a primitive root $r \in F^\times$ of order
$q - 1$, and a divisor $\lambda \mid q - 1$, the **cyclotomic classes (cosets) of order
$\lambda$** are the cosets
$$
  C_\gamma = \{ r^{\gamma.\mathrm{val}} u^\lambda \mid u \in F^\times \}
  \qquad (\gamma \in \mathbb{Z}/\lambda\mathbb{Z})
$$
of the $\lambda$-th power subgroup $(F^\times)^\lambda \le F^\times$.

This module develops two general suites of results under standard Lean axioms:

1. **Algebraic structure and character characterization of cyclotomic classes**:
   - Membership, non-membership of $0$ (`ExponentialSum.zero_notMem_cyclotomicClass`), and exact
     cardinality $(q - 1)/\lambda$ (`ExponentialSum.card_cyclotomicClass`).
   - Characterization via a multiplicative character $\chi_0 : F^\times \to \mathbb{C}^\times$ of
     exact order $\lambda$ sending $r \mapsto e^{2\pi i / \lambda}$
     (`ExponentialSum.exists_mulChar_cyclotomicClass_iff`).
   - Pairwise disjointness (`ExponentialSum.disjoint_cyclotomicClass_of_ne`), partition of
     $F \setminus \{0\}$ (`ExponentialSum.biUnion_cyclotomicClass_eq_erase_zero`), multiplicative
     coset law $C_{\gamma_1} \cdot C_{\gamma_2} \subseteq C_{\gamma_1 + \gamma_2}$
     (`ExponentialSum.mul_mem_cyclotomicClass`), and location of $-1$ in $C_{\lambda / 2}$ when
     $2 \mid \lambda$ and $q \equiv \lambda + 1 \pmod{2\lambda}$
     (`ExponentialSum.neg_one_mem_cyclotomicClass_half`) or in $C_0$ when $2\lambda \mid q - 1$
     (`ExponentialSum.neg_one_mem_cyclotomicClass_zero`).

2. **Buratti–Pasotti coset-intersection counting (`Fin t` and `S : Finset ι` forms)**:
   - Explicit Weil lower bound on $X = \{x \in F \mid \forall i,\, x - c_i \in C_{\gamma_i}\}$
     (`ExponentialSum.card_filter_sub_mem_cyclotomicClass_ge`,
     `ExponentialSum.card_filter_finset_sub_mem_cyclotomicClass_ge`) proved via
     `ExponentialSum.norm_sum_mulChar_prod_sub_pow_le`.
   - Arbitrarily large intersection size $M < |X|$ whenever $(M + t)^2 \lambda^{2t} < q$
     (`ExponentialSum.lt_card_filter_sub_mem_cyclotomicClass`,
     `ExponentialSum.lt_card_filter_finset_sub_mem_cyclotomicClass`).
   - Nonemptiness $0 < |X|$ whenever $t^2 \lambda^{2t} < q$ for all $t \ge 1, \lambda \ge 1$
     (`ExponentialSum.nonempty_filter_sub_mem_cyclotomicClass`,
     `ExponentialSum.card_pos_filter_finset_sub_mem_cyclotomicClass`,
     `ExponentialSum.filter_finset_sub_mem_cyclotomicClass_nonempty`).
   - Sharp Buratti–Pasotti $2\lambda^{t - 1} < |X|$ threshold whenever $t^2 \lambda^{2t} < q$ and
     $2 \le t \lor 3 \le \lambda$
     (`ExponentialSum.two_mul_pow_lt_card_filter_sub_mem_cyclotomicClass`,
     `ExponentialSum.two_mul_pow_lt_card_filter_finset_sub_mem_cyclotomicClass`).
   - Exact $t = 1$ count $(q - 1)/\lambda$
     (`ExponentialSum.card_filter_sub_mem_cyclotomicClass_one`) together with concrete sharpness
     counterexamples at $(t = 1, \lambda = 1, F = \mathbb{Z}/2\mathbb{Z})$ and
     $(t = 1, \lambda = 2, F = \mathbb{Z}/5\mathbb{Z})$ and a positive witness at
     $(t = 1, \lambda = 3, F = \mathbb{Z}/13\mathbb{Z})$.

## Main declarations

- `ExponentialSum.cyclotomicClass`, `ExponentialSum.cyclotomicClass_def`,
  `ExponentialSum.mem_cyclotomicClass_iff`, `ExponentialSum.zero_notMem_cyclotomicClass`,
  `ExponentialSum.card_cyclotomicClass`, `ExponentialSum.exists_mulChar_cyclotomicClass_iff`
- `ExponentialSum.disjoint_cyclotomicClass_of_ne`,
  `ExponentialSum.biUnion_cyclotomicClass_eq_erase_zero`,
  `ExponentialSum.mul_mem_cyclotomicClass`,
  `ExponentialSum.neg_one_mem_cyclotomicClass_half`,
  `ExponentialSum.neg_one_mem_cyclotomicClass_zero`
- `ExponentialSum.card_filter_sub_mem_cyclotomicClass_ge`,
  `ExponentialSum.lt_card_filter_sub_mem_cyclotomicClass`,
  `ExponentialSum.nonempty_filter_sub_mem_cyclotomicClass`,
  `ExponentialSum.two_mul_pow_lt_card_filter_sub_mem_cyclotomicClass`,
  `ExponentialSum.card_filter_sub_mem_cyclotomicClass_one`
- `ExponentialSum.card_filter_finset_sub_mem_cyclotomicClass_ge`,
  `ExponentialSum.lt_card_filter_finset_sub_mem_cyclotomicClass`,
  `ExponentialSum.card_pos_filter_finset_sub_mem_cyclotomicClass`,
  `ExponentialSum.filter_finset_sub_mem_cyclotomicClass_nonempty`,
  `ExponentialSum.two_mul_pow_lt_card_filter_finset_sub_mem_cyclotomicClass`
- `ExponentialSum.sharpness_filter_sub_mem_cyclotomicClass_zmod_two`,
  `ExponentialSum.sharpness_filter_sub_mem_cyclotomicClass_zmod_five`,
  `ExponentialSum.nonvacuity_filter_sub_mem_cyclotomicClass_zmod_thirteen`

## References

* Marco Buratti, Anamari Nakić, *Super-regular Steiner 2-designs*, arXiv:2202.04588 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

namespace ExponentialSum

/-! ### 1. Cyclotomic classes, partition of `Fˣ`, and coset multiplication -/

section CyclotomicClasses

/-- The $\gamma$-th cyclotomic class $\{r^{\gamma.\mathrm{val}} u \mid u \in (F^\times)^\lambda\}$
of order $\lambda$ in a finite field $F$ with base element $r$. -/
noncomputable def cyclotomicClass (F : Type*) [Field F] [Finite F]
    (r : F) (lam : ℕ) (γ : ZMod lam) : Finset F :=
  let _ := Classical.decEq F
  (Units.nthPowerFinset F lam).image (fun u : F ↦ r ^ γ.val * u)

/-- Definitional unfolding of `ExponentialSum.cyclotomicClass`. -/
lemma cyclotomicClass_def (F : Type*) [Field F] [Finite F]
    (r : F) (lam : ℕ) (γ : ZMod lam) :
    cyclotomicClass F r lam γ =
      let _ := Classical.decEq F
      (Units.nthPowerFinset F lam).image (fun u : F ↦ r ^ γ.val * u) := by rfl

@[simp, grind =]
theorem mem_cyclotomicClass_iff {F : Type*} [Field F] [Finite F]
    {r : F} {lam : ℕ} {γ : ZMod lam} {y : F} :
    y ∈ cyclotomicClass F r lam γ ↔ ∃ u : Fˣ, r ^ γ.val * (u : F) ^ lam = y := by
  classical
  simp only [cyclotomicClass_def, mem_image, Units.mem_nthPowerFinset_iff]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨v, by rw [Units.val_pow_eq_pow_val]⟩
  · rintro ⟨v, rfl⟩; exact ⟨((v ^ lam : Fˣ) : F), ⟨v, rfl⟩, by rw [Units.val_pow_eq_pow_val]⟩

/-- Zero never belongs to any cyclotomic class associated to a nonzero base element $r \ne 0$. -/
theorem zero_notMem_cyclotomicClass {F : Type*} [Field F] [Finite F]
    {r : F} (hr : r ≠ 0) (lam : ℕ) (γ : ZMod lam) :
    (0 : F) ∉ cyclotomicClass F r lam γ := by
  rw [mem_cyclotomicClass_iff]
  rintro ⟨u, hu⟩
  exact mul_ne_zero (pow_ne_zero _ hr) (pow_ne_zero _ u.ne_zero) hu

/-- Cardinality of `ExponentialSum.cyclotomicClass F r lam γ`: equals $(|F| - 1) / \lambda$ when
$r$ is a primitive root of order $|F| - 1$ and $\lambda \mid |F| - 1$. -/
theorem card_cyclotomicClass {F : Type*} [Field F] [Fintype F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam : ℕ} (hdvd : lam ∣ Fintype.card F - 1) (γ : ZMod lam) :
    (cyclotomicClass F r lam γ).card = (Fintype.card F - 1) / lam := by
  classical
  have hr0 : r ≠ 0 := hr.ne_zero (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  rw [cyclotomicClass_def, card_image_of_injective _ (mul_right_injective₀ (pow_ne_zero _ hr0)),
    Units.card_nthPowerFinset_eq_div hdvd]

/-- **Multiplicative character characterization of cyclotomic classes**: for a primitive root $r$
of order $|F| - 1$ and $0 < \lambda \mid |F| - 1$, there exists a multiplicative character
$\chi_0$ of order $\lambda$ with $\chi_0(r) = e^{2\pi i / \lambda}$ such that for every
$\gamma \in \mathbb{Z}/\lambda\mathbb{Z}$ and $y \in F$,
$y \in C_\gamma \iff \chi_0(y) = \chi_0(r)^{\gamma.\mathrm{val}}$. -/
theorem exists_mulChar_cyclotomicClass_iff {F : Type*} [Field F] [Fintype F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam : ℕ} (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1) :
    ∃ χ₀ : MulChar F ℂ, orderOf χ₀ = lam ∧
      χ₀ r = Complex.exp (2 * Real.pi * Complex.I / lam) ∧
      ∀ (γ : ZMod lam) (y : F),
        y ∈ cyclotomicClass F r lam γ ↔ χ₀ y = (χ₀ r) ^ γ.val := by
  classical
  have hq1 : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  set ru : Fˣ := (hr.isUnit hq1.ne').unit
  have hru_top : Subgroup.zpowers ru = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, ← orderOf_units, IsUnit.unit_spec, ← hr.eq_orderOf,
      Nat.card_eq_fintype_card, Fintype.card_units])
  have hru_gen : ∀ u : Fˣ, u ∈ Subgroup.zpowers ru := fun u ↦ hru_top ▸ Subgroup.mem_top u
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / lam)
  have hζ : IsPrimitiveRoot ζ lam := Complex.isPrimitiveRoot_exp lam hlam.ne'
  set ζu : ℂˣ := (hζ.isUnit hlam.ne').unit
  have hζu_mem : ζu ∈ rootsOfUnity (Fintype.card Fˣ) ℂ := by
    rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
    exact (hζ.pow_eq_one_iff_dvd _).mpr (Fintype.card_units (α := F) ▸ hdvd)
  set χ₀ : MulChar F ℂ := MulChar.ofRootOfUnity hζu_mem hru_gen
  have hχ₀_r : χ₀ r = ζ := by
    change χ₀ (ru : F) = (ζu : ℂ); exact MulChar.ofRootOfUnity_spec hζu_mem hru_gen
  have hχ₀_pow : χ₀ ^ lam = 1 := by
    rw [MulChar.eq_iff hru_gen, MulChar.pow_apply' χ₀ hlam.ne' (ru : F),
      MulChar.one_apply ru.isUnit, IsUnit.unit_spec, hχ₀_r, hζ.pow_eq_one]
  have hχ₀_ord : orderOf χ₀ = lam := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hχ₀_pow) (hζ.dvd_of_pow_eq_one _ ?_)
    have h := congrArg (fun ξ : MulChar F ℂ ↦ ξ r) (pow_orderOf_eq_one χ₀)
    rwa [MulChar.pow_apply' χ₀ (orderOf_mulChar_pos χ₀).ne' r,
      MulChar.one_apply (hr.isUnit hq1.ne'), hχ₀_r] at h
  refine ⟨χ₀, hχ₀_ord, hχ₀_r, fun γ y ↦ ?_⟩
  rw [mem_cyclotomicClass_iff]
  constructor
  · rintro ⟨u, rfl⟩
    rw [map_mul, map_pow, map_pow, ← MulChar.pow_apply' χ₀ hlam.ne' (u : F),
      hχ₀_pow, MulChar.one_apply u.isUnit, mul_one]
  · intro hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [MulChar.map_nonunit χ₀ not_isUnit_zero, hχ₀_r] at hy
      exact pow_ne_zero _ (Complex.exp_ne_zero _) hy.symm
    set yu : Fˣ := Units.mk0 y hy0
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hru_gen (yu * ru⁻¹ ^ γ.val))
    have hζk : ζ ^ k = 1 := by
      have h1 : (χ₀.toUnitHom (yu * ru⁻¹ ^ γ.val) : ℂ) = ζ ^ k := by
        rw [← hk, map_zpow, Units.val_zpow_eq_zpow_val, MulChar.coe_toUnitHom,
          IsUnit.unit_spec, hχ₀_r]
      have h2 : (χ₀.toUnitHom (yu * ru⁻¹ ^ γ.val) : ℂ) = 1 := by
        simp only [map_mul, map_pow, map_inv, Units.val_mul, Units.val_pow_eq_pow_val,
          Units.val_inv_eq_inv_val, MulChar.coe_toUnitHom]
        dsimp only [yu, ru]
        rw [Units.val_mk0, IsUnit.unit_spec, hy, hχ₀_r, ← mul_pow,
          mul_inv_cancel₀ (Complex.exp_ne_zero _), one_pow]
      exact h1.symm.trans h2
    obtain ⟨m, rfl⟩ : (lam : ℤ) ∣ k := (hζ.zpow_eq_one_iff_dvd k).mp hζk
    have hyu : yu = ru ^ γ.val * (ru ^ m) ^ lam := by
      calc yu = (yu * ru⁻¹ ^ γ.val) * ru ^ γ.val := by
            rw [mul_assoc, ← mul_pow, inv_mul_cancel, one_pow, mul_one]
        _ = ru ^ ((lam : ℤ) * m) * ru ^ γ.val := by rw [hk]
        _ = ru ^ γ.val * (ru ^ m) ^ lam := by
            rw [mul_comm (lam : ℤ) m, zpow_mul, zpow_natCast, mul_comm]
    refine ⟨ru ^ m, ?_⟩
    have h := (congrArg Units.val hyu).symm
    simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h
    dsimp only [yu, ru] at h
    rwa [IsUnit.unit_spec, Units.val_mk0] at h

/-- Distinct coset indices $\gamma_1 \ne \gamma_2 \in \mathbb{Z}/\lambda\mathbb{Z}$ yield disjoint
cyclotomic classes. -/
theorem disjoint_cyclotomicClass_of_ne {F : Type*} [Field F] [Fintype F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam : ℕ} (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1)
    {γ₁ γ₂ : ZMod lam} (hne : γ₁ ≠ γ₂) :
    Disjoint (cyclotomicClass F r lam γ₁) (cyclotomicClass F r lam γ₂) := by
  classical
  have _ : NeZero lam := ⟨hlam.ne'⟩
  obtain ⟨χ₀, _, hχ₀_r, hχ₀_iff⟩ := exists_mulChar_cyclotomicClass_iff hr hlam hdvd
  have hζ : IsPrimitiveRoot (χ₀ r) lam := hχ₀_r ▸ Complex.isPrimitiveRoot_exp lam hlam.ne'
  have hζ_ne : χ₀ r ≠ 0 := hχ₀_r ▸ Complex.exp_ne_zero _
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  have heq : (χ₀ r) ^ γ₁.val = (χ₀ r) ^ γ₂.val :=
    ((hχ₀_iff γ₁ y).mp hy₁).symm.trans ((hχ₀_iff γ₂ y).mp hy₂)
  have hpow_inj : ∀ {a b : ℕ}, a < b → b < lam → (χ₀ r) ^ a = (χ₀ r) ^ b → False := by
    intro a b hab hbl hpow
    have hmul : (χ₀ r) ^ (b - a) * (χ₀ r) ^ a = 1 * (χ₀ r) ^ a := by
      rw [← pow_add, Nat.sub_add_cancel hab.le, one_mul, hpow]
    have hd : lam ∣ b - a :=
      hζ.dvd_of_pow_eq_one (b - a) (mul_right_cancel₀ (pow_ne_zero a hζ_ne) hmul)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hd
    omega
  rcases lt_trichotomy γ₁.val γ₂.val with hlt | hval | hgt
  · exact hpow_inj hlt γ₂.val_lt heq
  · exact hne (ZMod.val_injective lam hval)
  · exact hpow_inj hgt γ₁.val_lt heq.symm

/-- The cyclotomic classes $\{C_\gamma\}_{\gamma \in \mathbb{Z}/\lambda\mathbb{Z}}$ partition
$F \setminus \{0\}$. -/
theorem biUnion_cyclotomicClass_eq_erase_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam : ℕ} [NeZero lam] (hdvd : lam ∣ Fintype.card F - 1) :
    (univ : Finset (ZMod lam)).biUnion (cyclotomicClass F r lam) =
      (univ : Finset F).erase 0 := by
  have hlam : 0 < lam := NeZero.pos lam
  have hq1 : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hr0 : r ≠ 0 := hr.ne_zero hq1.ne'
  have hsub : (univ : Finset (ZMod lam)).biUnion (cyclotomicClass F r lam) ⊆
      (univ : Finset F).erase 0 := by
    intro y hy
    rw [mem_biUnion] at hy
    obtain ⟨γ, _, hyγ⟩ := hy
    exact mem_erase.mpr ⟨fun h0 ↦ zero_notMem_cyclotomicClass hr0 lam γ (h0 ▸ hyγ), mem_univ y⟩
  refine eq_of_subset_of_card_le hsub ?_
  rw [card_biUnion (fun γ₁ _ γ₂ _ hne ↦ disjoint_cyclotomicClass_of_ne hr hlam hdvd hne),
    sum_congr rfl fun γ _ ↦ card_cyclotomicClass hr hdvd γ, sum_const, card_univ, ZMod.card,
    smul_eq_mul, Nat.mul_div_cancel' hdvd, card_erase_of_mem (mem_univ (0 : F)), card_univ]

/-- Multiplicative coset rule for cyclotomic classes: $x \in C_{\gamma_1}$ and
$y \in C_{\gamma_2}$ imply $x y \in C_{\gamma_1 + \gamma_2}$. -/
theorem mul_mem_cyclotomicClass {F : Type*} [Field F] [Finite F]
    {r : F} (hr : r ≠ 0) {lam : ℕ} [NeZero lam] {γ₁ γ₂ : ZMod lam} {x y : F}
    (hx : x ∈ cyclotomicClass F r lam γ₁) (hy : y ∈ cyclotomicClass F r lam γ₂) :
    x * y ∈ cyclotomicClass F r lam (γ₁ + γ₂) := by
  rw [mem_cyclotomicClass_iff] at hx hy ⊢
  obtain ⟨u₁, rfl⟩ := hx; obtain ⟨u₂, rfl⟩ := hy
  have hval : γ₁.val + γ₂.val = lam * ((γ₁.val + γ₂.val) / lam) + (γ₁ + γ₂).val := by
    rw [ZMod.val_add, Nat.div_add_mod]
  let ru : Fˣ := Units.mk0 r hr
  refine ⟨ru ^ ((γ₁.val + γ₂.val) / lam) * u₁ * u₂, ?_⟩
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  calc r ^ (γ₁ + γ₂).val * (r ^ ((γ₁.val + γ₂.val) / lam) * (u₁ : F) * (u₂ : F)) ^ lam
      = r ^ (γ₁ + γ₂).val *
          (r ^ (lam * ((γ₁.val + γ₂.val) / lam)) * (u₁ : F) ^ lam * (u₂ : F) ^ lam) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm ((γ₁.val + γ₂.val) / lam) lam]
    _ = r ^ (lam * ((γ₁.val + γ₂.val) / lam) + (γ₁ + γ₂).val) *
          ((u₁ : F) ^ lam * (u₂ : F) ^ lam) := by rw [pow_add]; ring
    _ = (r ^ γ₁.val * (u₁ : F) ^ lam) * (r ^ γ₂.val * (u₂ : F) ^ lam) := by
          rw [← hval, pow_add]; ring

private lemma pow_card_sub_one_div_two_eq_neg_one {F : Type*} [Field F] [Fintype F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    (hdvd2 : 2 ∣ Fintype.card F - 1) :
    r ^ ((Fintype.card F - 1) / 2) = -1 := by
  set m := (Fintype.card F - 1) / 2
  have hq1 : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have h2m : 2 * m = Fintype.card F - 1 := Nat.mul_div_cancel' hdvd2
  have hm_pos : 0 < m := by omega
  have hm_lt : m < Fintype.card F - 1 := by omega
  have hsq : (r ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm m 2, h2m, hr.pow_eq_one]
  refine (sq_eq_one_iff.mp hsq).resolve_left fun h1 ↦ ?_
  have hle := Nat.le_of_dvd hm_pos (hr.dvd_of_pow_eq_one m h1)
  omega

/-- When $\lambda > 0$ is even and $|F| \equiv \lambda + 1 \pmod{2\lambda}$, the element $-1$
belongs to the half-period cyclotomic class $C_{\lambda / 2}$. -/
theorem neg_one_mem_cyclotomicClass_half {F : Type*} [Field F] [Fintype F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam : ℕ} (hlam : 0 < lam) (heven : Even lam)
    (hmod : Fintype.card F ≡ lam + 1 [MOD 2 * lam]) :
    (-1 : F) ∈ cyclotomicClass F r lam (lam / 2 : ℕ) := by
  have _ : NeZero lam := ⟨hlam.ne'⟩
  obtain ⟨c, hc⟩ := heven
  have hlam_eq : lam = 2 * c := by omega
  have hc_eq : lam / 2 = c := by omega
  have hlt : lam + 1 < 2 * lam := by omega
  set q := Fintype.card F
  set k := q / (2 * lam)
  have hrem : q % (2 * lam) = lam + 1 := by
    change q % (2 * lam) = (lam + 1) % (2 * lam) at hmod
    rwa [Nat.mod_eq_of_lt hlt] at hmod
  have hq_eq : (2 * lam) * k + (lam + 1) = q := by
    have h := Nat.div_add_mod q (2 * lam)
    rwa [hrem] at h
  have hq1_eq : q - 1 = 2 * (c + lam * k) := by
    calc q - 1 = (2 * lam) * k + lam := by omega
      _ = 2 * (c + lam * k) := by rw [hlam_eq]; ring
  have hdvd2 : 2 ∣ q - 1 := ⟨c + lam * k, hq1_eq⟩
  have hdiv2 : (q - 1) / 2 = c + lam * k := by
    rw [hq1_eq, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hneg1 : r ^ (c + lam * k) = -1 := by
    rw [← hdiv2]; exact pow_card_sub_one_div_two_eq_neg_one hr hdvd2
  have hval : ((lam / 2 : ℕ) : ZMod lam).val = c := by
    rw [ZMod.val_natCast_of_lt (by omega), hc_eq]
  have hr0 : r ≠ 0 := hr.ne_zero (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  rw [mem_cyclotomicClass_iff]
  refine ⟨(Units.mk0 r hr0) ^ k, ?_⟩
  simp only [hval, Units.val_pow_eq_pow_val, Units.val_mk0]
  rw [← pow_mul, mul_comm k lam, ← pow_add, hneg1]

/-- When $2\lambda \mid |F| - 1$ ($\lambda > 0$), the element $-1$ belongs to the principal
cyclotomic class $C_0 = (F^\times)^\lambda$. -/
theorem neg_one_mem_cyclotomicClass_zero {F : Type*} [Field F] [Fintype F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam : ℕ} (hlam : 0 < lam) (hdvd : 2 * lam ∣ Fintype.card F - 1) :
    (-1 : F) ∈ cyclotomicClass F r lam 0 := by
  have _ : NeZero lam := ⟨hlam.ne'⟩
  obtain ⟨k, hk⟩ := hdvd
  have h2 : Fintype.card F - 1 = 2 * (lam * k) := by rw [hk]; ring
  have hdvd2 : 2 ∣ Fintype.card F - 1 := ⟨lam * k, h2⟩
  have hdiv2 : (Fintype.card F - 1) / 2 = lam * k := by
    rw [h2, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hneg1 : r ^ (lam * k) = -1 := by
    rw [← hdiv2]; exact pow_card_sub_one_div_two_eq_neg_one hr hdvd2
  have hr0 : r ≠ 0 := hr.ne_zero (Nat.sub_pos_of_lt Fintype.one_lt_card).ne'
  rw [mem_cyclotomicClass_iff]
  refine ⟨(Units.mk0 r hr0) ^ k, ?_⟩
  simp only [ZMod.val_zero, pow_zero, one_mul, Units.val_pow_eq_pow_val, Units.val_mk0]
  rw [← pow_mul, mul_comm k lam, hneg1]

end CyclotomicClasses

/-! ### 2. Buratti–Pasotti coset-intersection counting (`Fin t` and `Finset ι`) -/

section BurattiPasotti

private lemma norm_mulChar_eq_one {F : Type*} [Field F] [Finite F] (ψ : MulChar F ℂ) {y : F}
    (hy : y ≠ 0) : ‖ψ y‖ = 1 := by
  have hd := orderOf_mulChar_pos ψ
  have hpow : (ψ y) ^ orderOf ψ = 1 := by
    have h := congrArg (fun ξ : MulChar F ℂ ↦ ξ y) (pow_orderOf_eq_one ψ)
    rwa [MulChar.pow_apply' ψ hd.ne' y, MulChar.one_apply (isUnit_iff_ne_zero.mpr hy)] at h
  have hn : ‖ψ y‖ ^ orderOf ψ = 1 := by rw [← norm_pow, hpow, norm_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg _) hlt hd.ne').ne hn
  · exact (one_lt_pow₀ hgt hd.ne').ne' hn

private lemma sum_card_filter_eq {t lam : ℕ} (hlam : 0 < lam)
    (p : Fin lam → Prop) [DecidablePred p] :
    (∑ j : Fin t → Fin lam, (univ.filter (fun i : Fin t ↦ p (j i))).card) =
      t * (univ.filter p).card * lam ^ (t - 1) := by
  have _ : NeZero lam := ⟨hlam.ne'⟩
  simp_rw [card_filter]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin t, (∑ j : Fin t → Fin lam, if p (j i) then 1 else 0) =
      (univ.filter p).card * lam ^ (t - 1) := fun i ↦ by
    rw [← card_filter]
    let e : {j : Fin t → Fin lam // p (j i)} ≃
        {a : Fin lam // p a} × ({i' : Fin t // i' ≠ i} → Fin lam) :=
      { toFun := fun j ↦ (⟨j.val i, j.property⟩, fun k ↦ j.val k.val)
        invFun := fun ⟨a, r⟩ ↦ ⟨fun k ↦ if hk : k = i then a.val else r ⟨k, hk⟩,
          by simpa using a.property⟩
        left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (funext fun k ↦ by
          dsimp only; split_ifs with hk <;> [rw [hk]; rfl])
        right_inv := fun ⟨⟨_, _⟩, r⟩ ↦ Prod.ext (Subtype.ext (by simp))
          (funext fun ⟨k, hk⟩ ↦ by simp [hk]) }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype,
      Fintype.card_fun, Fintype.card_fin]
    congr 2
    simp
  rw [sum_congr rfl fun i _ ↦ hcoord i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    ← mul_assoc, card_filter]

private lemma sum_inv_pow_mul_mulChar_pow {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {r : F} {lam : ℕ} (hlam : 0 < lam) {χ₀ : MulChar F ℂ} (hχ₀_ord : orderOf χ₀ = lam)
    (hζ_ne : χ₀ r ≠ 0) (hζ_pow : χ₀ r ^ lam = 1)
    (hχ₀_iff : ∀ (γ : ZMod lam) (y : F),
      y ∈ cyclotomicClass F r lam γ ↔ χ₀ y = (χ₀ r) ^ γ.val)
    (γ₀ : ZMod lam) (y : F) :
    (∑ k ∈ range lam, (χ₀ r)⁻¹ ^ (k * γ₀.val) * (χ₀ ^ k) y) =
      if y ∈ cyclotomicClass F r lam γ₀ then (lam : ℂ) else 0 := by
  by_cases hy0 : y = 0
  · subst hy0
    have hnot : (0 : F) ∉ cyclotomicClass F r lam γ₀ := fun hmem ↦ by
      have h := (hχ₀_iff γ₀ 0).mp hmem
      rw [MulChar.map_nonunit χ₀ not_isUnit_zero] at h
      exact pow_ne_zero _ hζ_ne h.symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    exact sum_eq_zero fun k _ ↦ by rw [MulChar.map_nonunit (χ₀ ^ k) not_isUnit_zero, mul_zero]
  · set w : ℂ := (χ₀ r)⁻¹ ^ γ₀.val * χ₀ y
    have hw_pow : w ^ lam = 1 := by
      rw [mul_pow, ← pow_mul, mul_comm γ₀.val lam, pow_mul, inv_pow, hζ_pow, inv_one, one_pow,
        one_mul, ← MulChar.pow_apply' χ₀ hlam.ne' y, ← hχ₀_ord, pow_orderOf_eq_one χ₀,
        MulChar.one_apply (isUnit_iff_ne_zero.mpr hy0)]
    have hterm : ∀ k ∈ range lam, (χ₀ r)⁻¹ ^ (k * γ₀.val) * (χ₀ ^ k) y = w ^ k := fun k _ ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [MulChar.one_apply (isUnit_iff_ne_zero.mpr hy0)]
      · rw [MulChar.pow_apply' χ₀ hk0 y, mul_comm k γ₀.val, pow_mul, ← mul_pow]
    rw [sum_congr rfl hterm]
    by_cases hmem : y ∈ cyclotomicClass F r lam γ₀
    · have hw1 : w = 1 := by
        dsimp only [w]
        rw [(hχ₀_iff γ₀ y).mp hmem, ← mul_pow, inv_mul_cancel₀ hζ_ne, one_pow]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]; simp [hw1]
    · have hwne : w ≠ 1 := fun hw1 ↦ hmem <| (hχ₀_iff γ₀ y).mpr <| by
        calc χ₀ y = (χ₀ r) ^ γ₀.val * w := by
              dsimp only [w]
              rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hζ_ne, one_pow, one_mul]
          _ = (χ₀ r) ^ γ₀.val := by rw [hw1, mul_one]
      have hg := geom_sum_mul w lam
      rw [hw_pow, sub_self] at hg
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
      exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hwne)

private lemma sum_prod_mulChar_pow_sub_split {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {t lam : ℕ} (χ₀ : MulChar F ℂ) (c : Fin t → F) (j : Fin t → Fin lam) :
    let S_j := univ.filter (fun i : Fin t ↦ (j i).val ≠ 0)
    let Z_j := univ.filter (fun i : Fin t ↦ (j i).val = 0)
    (∑ x : F, ∏ i : Fin t, (χ₀ ^ (j i).val) (x - c i)) =
      (∑ x : F, ∏ i ∈ S_j, (χ₀ ^ (j i).val) (x - c i)) -
        ∑ x ∈ Z_j.image c, ∏ i ∈ S_j, (χ₀ ^ (j i).val) (x - c i) := by
  intro S_j Z_j
  set T_j : Finset F := Z_j.image c
  rw [← sum_sdiff_eq_sub (subset_univ T_j)]
  have hTj0 : (∑ x ∈ T_j, ∏ i : Fin t, (χ₀ ^ (j i).val) (x - c i)) = 0 := by
    refine sum_eq_zero fun x hx ↦ ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact prod_eq_zero (mem_univ i) (by rw [sub_self, MulChar.map_nonunit _ not_isUnit_zero])
  rw [← sum_sdiff (subset_univ T_j), hTj0, add_zero]
  refine sum_congr rfl fun x hx ↦ ?_
  have hx_not : x ∉ T_j := (mem_sdiff.mp hx).2
  have hZj1 : (∏ i ∈ Z_j, (χ₀ ^ (j i).val) (x - c i)) = 1 := by
    refine prod_eq_one fun i hi ↦ ?_
    have hne : x - c i ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hx_not (mem_image.mpr ⟨i, hi, heq.symm⟩)
    rw [(mem_filter.mp hi).2, pow_zero, MulChar.one_apply (isUnit_iff_ne_zero.mpr hne)]
  have hZj_eq : univ.filter (fun i : Fin t ↦ ¬ (j i).val ≠ 0) = Z_j :=
    filter_congr fun i _ ↦ not_ne_iff
  rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin t ↦ (j i).val ≠ 0),
    hZj_eq, hZj1, mul_one]

/-- **Buratti–Pasotti cyclotomic coset-intersection counting bound (`Fin t` form)**: for a
primitive root $r$ of order $|F| - 1$, $0 < \lambda \mid |F| - 1$, $t > 0$, injective shifts
$c : \mathrm{Fin}\,t \to F$, and coset indices
$\gamma : \mathrm{Fin}\,t \to \mathbb{Z}/\lambda\mathbb{Z}$, letting
$X = \{x \in F \mid \forall i,\, x - c_i \in C_{\gamma_i}\}$,
$$
  \lambda^t |X| \ge |F| - \bigl((t\lambda - t - \lambda)\lambda^{t - 1} + 1\bigr)\sqrt{|F|}
    - t\lambda^{t - 1}.
$$ -/
theorem card_filter_sub_mem_cyclotomicClass_ge {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam t : ℕ} (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1) (ht : 0 < t)
    {c : Fin t → F} (hc : Function.Injective c) (γ : Fin t → ZMod lam) :
    let X := (univ : Finset F).filter
      (fun x ↦ ∀ i : Fin t, x - c i ∈ cyclotomicClass F r lam (γ i))
    (lam : ℝ) ^ t * (X.card : ℝ) ≥
      (Fintype.card F : ℝ) -
        (((t * lam - t - lam : ℤ) : ℝ) * (lam : ℝ) ^ (t - 1) + 1) *
          Real.sqrt (Fintype.card F) -
        (t : ℝ) * (lam : ℝ) ^ (t - 1) := by
  intro X
  obtain ⟨χ₀, hχ₀_ord, hχ₀_r, hχ₀_iff⟩ := exists_mulChar_cyclotomicClass_iff hr hlam hdvd
  set ζ : ℂ := χ₀ r
  have hζ_ne : ζ ≠ 0 := by rw [hχ₀_r]; exact Complex.exp_ne_zero _
  have hζ_norm : ‖ζ‖ = 1 := by
    rw [hχ₀_r, show (2 * Real.pi * Complex.I / (lam : ℂ)) =
      ((2 * Real.pi / (lam : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hζ_pow : ζ ^ lam = 1 := by
    have h := congrArg (fun ξ : MulChar F ℂ ↦ ξ r) (pow_orderOf_eq_one χ₀)
    rwa [hχ₀_ord, MulChar.pow_apply' χ₀ hlam.ne' r,
      MulChar.one_apply (hr.isUnit (Nat.sub_pos_of_lt Fintype.one_lt_card).ne')] at h
  have hlhs : (lam : ℂ) ^ t * (X.card : ℂ) =
      ∑ x : F, ∏ i : Fin t, ∑ k ∈ range lam, ζ⁻¹ ^ (k * (γ i).val) * (χ₀ ^ k) (x - c i) := by
    have horth_prod : ∀ x : F,
        (∏ i : Fin t, ∑ k ∈ range lam, ζ⁻¹ ^ (k * (γ i).val) * (χ₀ ^ k) (x - c i)) =
          if x ∈ X then (lam : ℂ) ^ t else 0 := fun x ↦ by
      rw [prod_congr rfl fun i _ ↦
        sum_inv_pow_mul_mulChar_pow hlam hχ₀_ord hζ_ne hζ_pow hχ₀_iff (γ i) (x - c i)]
      split_ifs with hx
      · simp [(mem_filter.mp hx).2]
      · have hex : ∃ i : Fin t, x - c i ∉ cyclotomicClass F r lam (γ i) := by
          by_contra hall; push Not at hall; exact hx (mem_filter.mpr ⟨mem_univ x, hall⟩)
        obtain ⟨i₀, hi₀⟩ := hex
        exact prod_eq_zero (mem_univ i₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hi₀)
    simp_rw [horth_prod, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    ring
  have _ : NeZero lam := ⟨hlam.ne'⟩
  have hrhs :
      (∑ x : F, ∏ i : Fin t, ∑ k ∈ range lam, ζ⁻¹ ^ (k * (γ i).val) * (χ₀ ^ k) (x - c i)) =
        ∑ j : Fin t → Fin lam, (∏ i : Fin t, ζ⁻¹ ^ ((j i).val * (γ i).val)) *
          ∑ x : F, ∏ i : Fin t, (χ₀ ^ (j i).val) (x - c i) := by
    have hswap : ∀ x : F,
        (∏ i : Fin t, ∑ k ∈ range lam, ζ⁻¹ ^ (k * (γ i).val) * (χ₀ ^ k) (x - c i)) =
          ∑ j : Fin t → Fin lam, (∏ i : Fin t, ζ⁻¹ ^ ((j i).val * (γ i).val)) *
            ∏ i : Fin t, (χ₀ ^ (j i).val) (x - c i) := fun x ↦ by
      rw [prod_congr rfl fun i _ ↦
        (Fin.sum_univ_eq_sum_range (fun k ↦ ζ⁻¹ ^ (k * (γ i).val) * (χ₀ ^ k) (x - c i)) lam).symm,
        Fintype.prod_sum (fun i (k : Fin lam) ↦ ζ⁻¹ ^ (k.val * (γ i).val) * (χ₀ ^ k.val) (x - c i))]
      exact sum_congr rfl fun j _ ↦ prod_mul_distrib
    simp_rw [hswap]; rw [Finset.sum_comm]
    exact sum_congr rfl fun j _ ↦ (mul_sum _ _ _).symm
  set Z_j : (Fin t → Fin lam) → Finset (Fin t) := fun j ↦ univ.filter (fun i ↦ (j i).val = 0)
  set S_j : (Fin t → Fin lam) → Finset (Fin t) := fun j ↦ univ.filter (fun i ↦ (j i).val ≠ 0)
  have hj0_eq : (∑ x : F, ∏ i : Fin t, (χ₀ ^ ((0 : Fin t → Fin lam) i).val) (x - c i)) =
      (Fintype.card F : ℂ) - (t : ℂ) := by
    rw [sum_prod_mulChar_pow_sub_split χ₀ c 0]
    have hS0 : S_j 0 = ∅ := by ext i; simp [S_j]
    have hZ0 : Z_j 0 = univ := by ext i; simp [Z_j]
    have h1 : (∑ x : F, ∏ i ∈ S_j 0, (χ₀ ^ ((0 : Fin t → Fin lam) i).val) (x - c i)) =
        (Fintype.card F : ℂ) := by simp [hS0]
    have h2 : (∑ x ∈ (Z_j 0).image c,
        ∏ i ∈ S_j 0, (χ₀ ^ ((0 : Fin t → Fin lam) i).val) (x - c i)) = (t : ℂ) := by
      simp [hS0, hZ0, card_image_of_injective _ hc]
    change (∑ x : F, ∏ i ∈ S_j 0, _) - ∑ x ∈ (Z_j 0).image c, ∏ i ∈ S_j 0, _ = _
    rw [h1, h2]
  have hj_bound : ∀ j ∈ univ.erase (0 : Fin t → Fin lam),
      ‖(∏ i : Fin t, ζ⁻¹ ^ ((j i).val * (γ i).val)) *
          ∑ x : F, ∏ i : Fin t, (χ₀ ^ (j i).val) (x - c i)‖ ≤
        (((S_j j).card : ℤ) - 1 : ℝ) * Real.sqrt (Fintype.card F) + ((Z_j j).card : ℝ) := by
    intro j hj
    have hSj_ne : (S_j j).Nonempty := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (mem_erase.mp hj).1
      exact ⟨i₀, mem_filter.mpr ⟨mem_univ i₀, fun h0 ↦ hi₀ (Fin.ext h0)⟩⟩
    have hζ_prod : ‖∏ i : Fin t, ζ⁻¹ ^ ((j i).val * (γ i).val)‖ = 1 := by
      rw [norm_prod]
      exact prod_eq_one fun i _ ↦ by rw [norm_pow, norm_inv, hζ_norm, inv_one, one_pow]
    rw [norm_mul, hζ_prod, one_mul, sum_prod_mulChar_pow_sub_split χ₀ c j]
    set T_j : Finset F := (Z_j j).image c
    have hTj_norm : ‖∑ x ∈ T_j, ∏ i ∈ S_j j, (χ₀ ^ (j i).val) (x - c i)‖ ≤ (T_j.card : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ x ∈ T_j, ‖∏ i ∈ S_j j, (χ₀ ^ (j i).val) (x - c i)‖ = 1 := fun x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
        rw [norm_prod]
        refine prod_eq_one fun i' hi' ↦ norm_mulChar_eq_one _ (sub_ne_zero.mpr fun heq ↦ ?_)
        exact (mem_filter.mp hi').2 ((hc heq) ▸ (mem_filter.mp hi).2)
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
    have hnt : ∃ i ∈ S_j j, χ₀ ^ (j i).val ≠ 1 := by
      obtain ⟨i₀, hi₀⟩ := hSj_ne
      refine ⟨i₀, hi₀, fun h1 ↦ ?_⟩
      have hdvd_ord : orderOf χ₀ ∣ (j i₀).val := orderOf_dvd_of_pow_eq_one h1
      rw [hχ₀_ord] at hdvd_ord
      have hpos_j : 0 < (j i₀).val := Nat.pos_of_ne_zero (mem_filter.mp hi₀).2
      exact absurd (Nat.le_of_dvd hpos_j hdvd_ord) (by have := (j i₀).isLt; omega)
    have hWeil := norm_sum_mulChar_prod_sub_pow_le hc.injOn hnt
    have hcast_Sj : ((S_j j).card : ℝ) - 1 = (((S_j j).card : ℤ) - 1 : ℝ) := by push_cast; rfl
    rw [← hcast_Sj]
    have hTj_le : (T_j.card : ℝ) ≤ ((Z_j j).card : ℝ) := by
      exact_mod_cast (card_image_le : T_j.card ≤ (Z_j j).card)
    exact (norm_sub_le _ _).trans (add_le_add hWeil (hTj_norm.trans hTj_le))
  set W : ℂ := ∑ j ∈ univ.erase (0 : Fin t → Fin lam),
    (∏ i : Fin t, ζ⁻¹ ^ ((j i).val * (γ i).val)) *
      ∑ x : F, ∏ i : Fin t, (χ₀ ^ (j i).val) (x - c i)
  have hcomb : (((lam : ℝ) ^ t * (X.card : ℝ) : ℝ) : ℂ) =
      (((Fintype.card F : ℝ) - (t : ℝ) : ℝ) : ℂ) + W := by
    push_cast
    rw [hlhs, hrhs, ← add_sum_erase _ _ (mem_univ (0 : Fin t → Fin lam))]
    have h0_term : (∏ i : Fin t, ζ⁻¹ ^ (((0 : Fin t → Fin lam) i).val * (γ i).val)) *
        ∑ x : F, ∏ i : Fin t, (χ₀ ^ ((0 : Fin t → Fin lam) i).val) (x - c i) =
        (Fintype.card F : ℂ) - (t : ℂ) := by
      rw [hj0_eq, prod_eq_one fun i _ ↦ by simp, one_mul]
    rw [h0_term]
  have hre : (lam : ℝ) ^ t * (X.card : ℝ) = (Fintype.card F : ℝ) - (t : ℝ) + W.re := by
    have h := congrArg Complex.re hcomb
    rwa [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at h
  have hW_re : -‖W‖ ≤ W.re := neg_le_of_abs_le (Complex.abs_re_le_norm W)
  have hZ_sum : (t : ℝ) + ∑ j ∈ univ.erase (0 : Fin t → Fin lam), ((Z_j j).card : ℝ) =
      (t : ℝ) * (lam : ℝ) ^ (t - 1) := by
    have hz0 : (Z_j (0 : Fin t → Fin lam)).card = t := by simp [Z_j]
    have hcard0 : (univ.filter (fun a : Fin lam ↦ a.val = 0)).card = 1 :=
      Finset.card_eq_one.mpr ⟨0, by ext ⟨a, ha⟩; simp⟩
    have hnat : t + ∑ j ∈ univ.erase (0 : Fin t → Fin lam), (Z_j j).card =
        t * lam ^ (t - 1) := by
      have h1 := add_sum_erase (univ : Finset (Fin t → Fin lam)) (fun j ↦ (Z_j j).card)
        (mem_univ 0)
      rw [hz0] at h1
      have h2 := sum_card_filter_eq (t := t) hlam (fun a : Fin lam ↦ a.val = 0)
      rw [hcard0, mul_one] at h2
      exact h1.trans h2
    exact_mod_cast hnat
  have hS_sum : (∑ j ∈ univ.erase (0 : Fin t → Fin lam), (((S_j j).card : ℤ) - 1 : ℝ)) =
      ((t * lam - t - lam : ℤ) : ℝ) * (lam : ℝ) ^ (t - 1) + 1 := by
    have hs0 : ((S_j (0 : Fin t → Fin lam)).card : ℤ) - 1 = -1 := by simp [S_j]
    have hint : (∑ j ∈ univ.erase (0 : Fin t → Fin lam), (((S_j j).card : ℤ) - 1)) =
        (t * lam - t - lam : ℤ) * (lam : ℤ) ^ (t - 1) + 1 := by
      have hcard_ne : ((univ.filter (fun a : Fin lam ↦ a.val ≠ 0)).card : ℤ) = (lam : ℤ) - 1 := by
        have h1 : (univ.filter (fun a : Fin lam ↦ a.val ≠ 0)).card = lam - 1 := by
          rw [show univ.filter (fun a : Fin lam ↦ a.val ≠ 0) = univ.erase (0 : Fin lam) by
            ext ⟨a, ha⟩; simp]
          simp
        rw [h1, Nat.cast_sub hlam, Nat.cast_one]
      have htot : (∑ j : Fin t → Fin lam, (((S_j j).card : ℤ) - 1)) =
          (t * lam - t - lam : ℤ) * (lam : ℤ) ^ (t - 1) := by
        have hsum_int : (∑ j : Fin t → Fin lam, ((S_j j).card : ℤ)) =
            (t : ℤ) * ((lam : ℤ) - 1) * (lam : ℤ) ^ (t - 1) := by
          have h := congrArg (Nat.cast (R := ℤ))
            (sum_card_filter_eq (t := t) hlam (fun a : Fin lam ↦ a.val ≠ 0))
          rw [Nat.cast_sum] at h
          rw [h, Nat.cast_mul, Nat.cast_mul, hcard_ne, Nat.cast_pow]
        rw [sum_sub_distrib, hsum_int, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
        have ht_pow : (lam : ℤ) ^ t = (lam : ℤ) * (lam : ℤ) ^ (t - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel ht, pow_add, pow_one, mul_comm]
        rw [ht_pow]; ring
      have hadd := add_sum_erase (univ : Finset (Fin t → Fin lam))
        (fun j ↦ (((S_j j).card : ℤ) - 1)) (mem_univ (0 : Fin t → Fin lam))
      rw [hs0, htot] at hadd; omega
    exact_mod_cast hint
  have hW_norm : ‖W‖ ≤
      (((t * lam - t - lam : ℤ) : ℝ) * (lam : ℝ) ^ (t - 1) + 1) *
          Real.sqrt (Fintype.card F) +
        ∑ j ∈ univ.erase (0 : Fin t → Fin lam), ((Z_j j).card : ℝ) := by
    calc ‖W‖
        ≤ ∑ j ∈ univ.erase (0 : Fin t → Fin lam),
            ‖(∏ i : Fin t, ζ⁻¹ ^ ((j i).val * (γ i).val)) *
              ∑ x : F, ∏ i : Fin t, (χ₀ ^ (j i).val) (x - c i)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ univ.erase (0 : Fin t → Fin lam),
            ((((S_j j).card : ℤ) - 1 : ℝ) * Real.sqrt (Fintype.card F) +
              ((Z_j j).card : ℝ)) := sum_le_sum hj_bound
      _ = (∑ j ∈ univ.erase (0 : Fin t → Fin lam), (((S_j j).card : ℤ) - 1 : ℝ)) *
            Real.sqrt (Fintype.card F) +
            ∑ j ∈ univ.erase (0 : Fin t → Fin lam), ((Z_j j).card : ℝ) := by
          rw [sum_add_distrib, ← sum_mul]
      _ = (((t * lam - t - lam : ℤ) : ℝ) * (lam : ℝ) ^ (t - 1) + 1) *
            Real.sqrt (Fintype.card F) +
            ∑ j ∈ univ.erase (0 : Fin t → Fin lam), ((Z_j j).card : ℝ) := by rw [hS_sum]
  linarith

private lemma mul_pow_card_filter_sub_mem_gt {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam t : ℕ} (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1) (ht : 0 < t)
    {c : Fin t → F} (hc : Function.Injective c) (γ : Fin t → ZMod lam)
    (hq : t ^ 2 * lam ^ (2 * t) < Fintype.card F) :
    let L : ℝ := (lam : ℝ)
    let T : ℝ := (t : ℝ)
    let A : ℝ := ((t * lam - t - lam : ℤ) : ℝ) * L ^ (t - 1) + 1
    let X := (univ : Finset F).filter
      (fun x ↦ ∀ i : Fin t, x - c i ∈ cyclotomicClass F r lam (γ i))
    T * L ^ t * (T * L ^ t - A) - T * L ^ (t - 1) < L ^ t * (X.card : ℝ) := by
  intro L T A X
  have hge := card_filter_sub_mem_cyclotomicClass_ge hr hlam hdvd ht hc γ
  set q : ℝ := (Fintype.card F : ℝ)
  have hL1 : 1 ≤ L := Nat.one_le_cast.mpr hlam
  have hT1 : 1 ≤ T := Nat.one_le_cast.mpr ht
  have hLt_pow1 : 1 ≤ L ^ t := one_le_pow₀ hL1
  have hsqrt_gt : T * L ^ t < Real.sqrt q := by
    have hsq : (T * L ^ t) ^ 2 < q := by
      have hp : (L ^ t) ^ 2 = L ^ (2 * t) := by rw [← pow_mul, mul_comm t 2]
      rw [mul_pow, hp]; dsimp only [T, L, q]; exact_mod_cast hq
    exact Real.lt_sqrt_of_sq_lt hsq
  have hsqrt_pos : 0 < Real.sqrt q := lt_of_le_of_lt (by positivity) hsqrt_gt
  have hLt_split : L ^ t = L * L ^ (t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_add, pow_one, mul_comm]
  have hA_diff : T * L ^ t - A = T * L ^ (t - 1) + (L ^ t - 1) := by
    have hcast : ((t * lam - t - lam : ℤ) : ℝ) = T * L - T - L := by push_cast; rfl
    rw [show A = ((t * lam - t - lam : ℤ) : ℝ) * L ^ (t - 1) + 1 from rfl, hcast, hLt_split]
    ring
  have hA_diff_pos : 0 < T * L ^ t - A := by
    have : 0 < T * L ^ (t - 1) := mul_pos (by positivity) (by positivity)
    linarith
  have h1 : T * L ^ t * Real.sqrt q < q := by
    calc T * L ^ t * Real.sqrt q < Real.sqrt q * Real.sqrt q :=
          mul_lt_mul_of_pos_right hsqrt_gt hsqrt_pos
      _ = q := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have h2 : T * L ^ t * (T * L ^ t - A) < (T * L ^ t - A) * Real.sqrt q := by
    rw [mul_comm (T * L ^ t)]
    exact mul_lt_mul_of_pos_left hsqrt_gt hA_diff_pos
  linarith

/-- **Arbitrarily large coset-intersection size (`Fin t` form)**: for any $M \in \mathbb{N}$, if
$(M + t)^2 \lambda^{2t} < |F|$, then
$|\{x \in F \mid \forall i,\, x - c_i \in C_{\gamma_i}\}| > M$. -/
theorem lt_card_filter_sub_mem_cyclotomicClass {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam t : ℕ} (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1) (ht : 0 < t)
    {c : Fin t → F} (hc : Function.Injective c) (γ : Fin t → ZMod lam) (M : ℕ)
    (hq : (M + t) ^ 2 * lam ^ (2 * t) < Fintype.card F) :
    let X := (univ : Finset F).filter
      (fun x ↦ ∀ i : Fin t, x - c i ∈ cyclotomicClass F r lam (γ i))
    M < X.card := by
  intro X
  have hge := card_filter_sub_mem_cyclotomicClass_ge hr hlam hdvd ht hc γ
  set q : ℝ := (Fintype.card F : ℝ)
  set L : ℝ := (lam : ℝ); set T : ℝ := (t : ℝ)
  set B : ℝ := ((M : ℝ) + T) * L ^ t
  set A : ℝ := ((t * lam - t - lam : ℤ) : ℝ) * L ^ (t - 1) + 1
  have hL1 : 1 ≤ L := Nat.one_le_cast.mpr hlam
  have hT1 : 1 ≤ T := Nat.one_le_cast.mpr ht
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hLt1 : 1 ≤ L ^ t := one_le_pow₀ hL1
  have hLt1_sub : 1 ≤ L ^ (t - 1) := one_le_pow₀ hL1
  have hB1 : 1 ≤ B := by
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ ((M : ℝ) + T) * L ^ t := mul_le_mul (by linarith) hLt1 zero_le_one (by linarith)
  have hB_sq : B ^ 2 < q := by
    have hq_r : (((M + t) ^ 2 * lam ^ (2 * t) : ℕ) : ℝ) < q := Nat.cast_lt.mpr hq
    have hp : (L ^ t) ^ 2 = L ^ (2 * t) := by rw [← pow_mul, mul_comm t 2]
    calc B ^ 2 = ((M : ℝ) + T) ^ 2 * (L ^ t) ^ 2 := mul_pow ((M : ℝ) + T) (L ^ t) 2
      _ = ((M : ℝ) + T) ^ 2 * L ^ (2 * t) := by rw [hp]
      _ = (((M + t) ^ 2 * lam ^ (2 * t) : ℕ) : ℝ) := by push_cast; rfl
      _ < q := hq_r
  have hsqrt_gt : B < Real.sqrt q := Real.lt_sqrt_of_sq_lt hB_sq
  have hsqrt_pos : 0 < Real.sqrt q := lt_of_lt_of_le zero_lt_one (hB1.trans hsqrt_gt.le)
  have hLt_split : L ^ t = L * L ^ (t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_add, pow_one, mul_comm]
  have hBA : B - A = (M : ℝ) * L ^ t + T * L ^ (t - 1) + (L ^ t - 1) := by
    have hcast : ((t * lam - t - lam : ℤ) : ℝ) = T * L - T - L := by push_cast; rfl
    dsimp only [B, A]; rw [hcast, hLt_split]; ring
  have hTL_pos : 0 < T * L ^ (t - 1) := mul_pos (by positivity) (by positivity)
  have hML_nonneg : 0 ≤ (M : ℝ) * L ^ t := mul_nonneg hM0 (by positivity)
  have hBA_pos : 0 < B - A := by linarith
  have hq_eq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hprod_lt : (B - A) * B < q - A * Real.sqrt q := by
    calc (B - A) * B < (B - A) * Real.sqrt q := mul_lt_mul_of_pos_left hsqrt_gt hBA_pos
      _ < (Real.sqrt q - A) * Real.sqrt q := mul_lt_mul_of_pos_right (by linarith) hsqrt_pos
      _ = q - A * Real.sqrt q := by rw [sub_mul, hq_eq]
  have hBB_ge : B - A ≤ (B - A) * B := le_mul_of_one_le_right hBA_pos.le hB1
  have hmul_lt : (M : ℝ) * L ^ t < (X.card : ℝ) * L ^ t := by linarith
  have hlt_real : (M : ℝ) < (X.card : ℝ) := lt_of_mul_lt_mul_right hmul_lt (by positivity)
  exact Nat.cast_lt.mp hlt_real

/-- **Buratti–Pasotti nonemptiness criterion (`Fin t` form)**: if $t^2 \lambda^{2t} < |F|$, then
there exists $x \in F$ such that $x - c_i \in C_{\gamma_i}$ for all $i \in \mathrm{Fin}\,t$
(valid for all $t \ge 1$ and $\lambda \ge 1$). -/
theorem nonempty_filter_sub_mem_cyclotomicClass {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam t : ℕ} (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1) (ht : 0 < t)
    {c : Fin t → F} (hc : Function.Injective c) (γ : Fin t → ZMod lam)
    (hq : t ^ 2 * lam ^ (2 * t) < Fintype.card F) :
    let X := (univ : Finset F).filter
      (fun x ↦ ∀ i : Fin t, x - c i ∈ cyclotomicClass F r lam (γ i))
    0 < X.card :=
  lt_card_filter_sub_mem_cyclotomicClass hr hlam hdvd ht hc γ 0
    (by simpa only [zero_add] using hq)

/-- **Buratti–Pasotti $2\lambda^{t - 1}$ counting threshold (`Fin t` form)**: if
$t^2 \lambda^{2t} < |F|$ and $2 \le t \lor 3 \le \lambda$, then $|X| > 2 \lambda^{t - 1}$. -/
theorem two_mul_pow_lt_card_filter_sub_mem_cyclotomicClass {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam t : ℕ} (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1) (ht : 0 < t)
    {c : Fin t → F} (hc : Function.Injective c) (γ : Fin t → ZMod lam)
    (hq : t ^ 2 * lam ^ (2 * t) < Fintype.card F)
    (hcase : 2 ≤ t ∨ 3 ≤ lam) :
    let X := (univ : Finset F).filter
      (fun x ↦ ∀ i : Fin t, x - c i ∈ cyclotomicClass F r lam (γ i))
    2 * lam ^ (t - 1) < X.card := by
  intro X
  have hmain := mul_pow_card_filter_sub_mem_gt hr hlam hdvd ht hc γ hq
  set L : ℝ := (lam : ℝ); set T : ℝ := (t : ℝ)
  set A : ℝ := ((t * lam - t - lam : ℤ) : ℝ) * L ^ (t - 1) + 1
  have hL1 : 1 ≤ L := Nat.one_le_cast.mpr hlam
  have hLt_split : L ^ t = L * L ^ (t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_add, pow_one, mul_comm]
  have hA_diff : T * L ^ t - A = T * L ^ (t - 1) + L ^ t - 1 := by
    have hcast : ((t * lam - t - lam : ℤ) : ℝ) = T * L - T - L := by push_cast; rfl
    rw [show A = ((t * lam - t - lam : ℤ) : ℝ) * L ^ (t - 1) + 1 from rfl, hcast, hLt_split]
    ring
  have hpoly_ge : 2 * L ^ (2 * t - 1) ≤ T * L ^ t * (T * L ^ t - A) - T * L ^ (t - 1) := by
    have hp1 : L ^ t * L ^ (t - 1) = L ^ (2 * t - 1) := by rw [← pow_add]; congr 1; omega
    have hp2 : L ^ t * L ^ t = L ^ (t - 1) * L ^ (t + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hid : T * L ^ t * (T * L ^ t - A) - T * L ^ (t - 1) - 2 * L ^ (2 * t - 1) =
        (T ^ 2 - 2) * L ^ (2 * t - 1) + T * L ^ (t - 1) * (L ^ (t + 1) - L - 1) := by
      rw [hA_diff]
      calc T * L ^ t * (T * L ^ (t - 1) + L ^ t - 1) - T * L ^ (t - 1) - 2 * L ^ (2 * t - 1)
          = T ^ 2 * (L ^ t * L ^ (t - 1)) + T * (L ^ t * L ^ t) - T * L ^ t -
              T * L ^ (t - 1) - 2 * L ^ (2 * t - 1) := by ring
        _ = T ^ 2 * L ^ (2 * t - 1) + T * (L ^ (t - 1) * L ^ (t + 1)) -
              T * (L ^ (t - 1) * L) - T * L ^ (t - 1) - 2 * L ^ (2 * t - 1) := by
            rw [hp1, hp2, hLt_split]; ring
        _ = _ := by ring
    have hnonneg : 0 ≤ (T ^ 2 - 2) * L ^ (2 * t - 1) +
        T * L ^ (t - 1) * (L ^ (t + 1) - L - 1) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht) with ht1 | ht2
      · have hL3 : 3 ≤ L := Nat.cast_le.mpr (hcase.resolve_left (by omega))
        have hT1 : T = 1 := by simp [T, ← ht1]
        subst ht1
        rw [hT1, show (1 : ℝ) ^ 2 - 2 = -1 by norm_num, show (1 : ℕ) - 1 = 0 by rfl,
          show 2 * (1 : ℕ) - 1 = 1 by rfl, show (1 : ℕ) + 1 = 2 by rfl, pow_zero, pow_one,
          mul_one, one_mul]
        nlinarith
      · have hT2 : 2 ≤ T := Nat.cast_le.mpr ht2
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlam) with hlam1 | hlam2
        · have hL1' : L = 1 := by simp [L, ← hlam1]
          rw [hL1']; simp only [one_pow, mul_one, sub_self]; nlinarith
        · have hL2 : 2 ≤ L := Nat.cast_le.mpr hlam2
          have hL3_pow : L ^ 3 ≤ L ^ (t + 1) := pow_le_pow_right₀ hL1 (by omega)
          have hL2_sq : 2 * L ≤ L ^ 2 := by nlinarith
          have hL3_ge : L + 1 ≤ L ^ 3 := by nlinarith
          exact add_nonneg (mul_nonneg (by nlinarith) (by positivity))
            (mul_nonneg (by positivity) (by linarith))
    linarith
  have hlt_cast : (2 * L ^ (t - 1)) * L ^ t < (X.card : ℝ) * L ^ t := by
    have hp : 2 * L ^ (t - 1) * L ^ t = 2 * L ^ (2 * t - 1) := by
      rw [mul_assoc, ← pow_add]; congr 2; omega
    linarith
  have hlt_real : ((2 * lam ^ (t - 1) : ℕ) : ℝ) < (X.card : ℝ) := by
    have hlt_r : 2 * L ^ (t - 1) < (X.card : ℝ) := lt_of_mul_lt_mul_right hlt_cast (by positivity)
    simpa [L] using hlt_r
  exact Nat.cast_lt.mp hlt_real

/-- Exact coset-intersection count when `t = 1`: for any primitive root $r$ of order $|F| - 1$
and $\lambda \mid |F| - 1$,
$|\{x \in F \mid x - c_0 \in C_{\gamma_0}\}| = (|F| - 1) / \lambda$. -/
theorem card_filter_sub_mem_cyclotomicClass_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam : ℕ} (hdvd : lam ∣ Fintype.card F - 1)
    (c : Fin 1 → F) (γ : Fin 1 → ZMod lam) :
    let X := (univ : Finset F).filter
      (fun x ↦ ∀ i : Fin 1, x - c i ∈ cyclotomicClass F r lam (γ i))
    X.card = (Fintype.card F - 1) / lam := by
  intro X
  have hX : X = (cyclotomicClass F r lam (γ 0)).image (fun y : F ↦ y + c 0) := by
    ext x
    simp only [X, mem_filter, mem_univ, true_and, Fin.forall_fin_one, Fin.isValue, mem_image]
    exact ⟨fun h ↦ ⟨x - c 0, h, sub_add_cancel x (c 0)⟩,
      fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy⟩
  rw [hX, card_image_of_injective _ (add_left_injective (c 0)),
    card_cyclotomicClass hr hdvd (γ 0)]

private lemma exists_fin_reindex_filter_sub_mem_cyclotomicClass {F ι : Type*} [Field F]
    [Fintype F] [DecidableEq F] (r : F) (lam : ℕ) (S : Finset ι) {c : ι → F} (hc : Set.InjOn c S)
    (γ : ι → ZMod lam) :
    ∃ (c' : Fin S.card → F) (γ' : Fin S.card → ZMod lam),
      Function.Injective c' ∧
      (univ : Finset F).filter
          (fun x ↦ ∀ i ∈ S, x - c i ∈ cyclotomicClass F r lam (γ i)) =
        (univ : Finset F).filter
          (fun x ↦ ∀ k : Fin S.card, x - c' k ∈ cyclotomicClass F r lam (γ' k)) := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨fun k ↦ c (e k).val, fun k ↦ γ (e k).val, fun k₁ k₂ heq ↦ e.injective
    (Subtype.ext (hc (e k₁).property (e k₂).property heq)), filter_congr fun x _ ↦ ?_⟩
  exact ⟨fun h k ↦ h (e k).val (e k).property, fun h i hi ↦ by simpa using h (e.symm ⟨i, hi⟩)⟩

/-- **Buratti–Pasotti cyclotomic coset-intersection counting bound (`Finset ι` form)**: for a
nonempty finite index set $S$, injective shifts $c : S \to F$, and coset indices
$\gamma : \iota \to \mathbb{Z}/\lambda\mathbb{Z}$, letting
$X = \{x \in F \mid \forall i \in S,\, x - c_i \in C_{\gamma_i}\}$,
$$
  \lambda^{|S|} |X| \ge |F| - \bigl((|S|\lambda - |S| - \lambda)\lambda^{|S| - 1} + 1\bigr)
    \sqrt{|F|} - |S|\lambda^{|S| - 1}.
$$ -/
theorem card_filter_finset_sub_mem_cyclotomicClass_ge {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam : ℕ} (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1)
    {S : Finset ι} (hS : S.Nonempty) {c : ι → F} (hc : Set.InjOn c S) (γ : ι → ZMod lam) :
    let X := (univ : Finset F).filter
      (fun x ↦ ∀ i ∈ S, x - c i ∈ cyclotomicClass F r lam (γ i))
    (lam : ℝ) ^ S.card * (X.card : ℝ) ≥
      (Fintype.card F : ℝ) -
        (((S.card * lam - S.card - lam : ℤ) : ℝ) * (lam : ℝ) ^ (S.card - 1) + 1) *
          Real.sqrt (Fintype.card F) -
        (S.card : ℝ) * (lam : ℝ) ^ (S.card - 1) := by
  intro X
  obtain ⟨c', γ', hc', hX_eq⟩ := exists_fin_reindex_filter_sub_mem_cyclotomicClass r lam S hc γ
  change (lam : ℝ) ^ S.card * ((filter _ univ).card : ℝ) ≥ _
  rw [hX_eq]
  exact card_filter_sub_mem_cyclotomicClass_ge hr hlam hdvd hS.card_pos hc' γ'

/-- **Arbitrarily large coset-intersection size (`Finset ι` form)**: for any $M \in \mathbb{N}$
and nonempty finite index set $S$, if $(M + |S|)^2 \lambda^{2|S|} < |F|$, then
$|\{x \in F \mid \forall i \in S,\, x - c_i \in C_{\gamma_i}\}| > M$. -/
theorem lt_card_filter_finset_sub_mem_cyclotomicClass {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam : ℕ} (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1)
    {S : Finset ι} (hS : S.Nonempty) {c : ι → F} (hc : Set.InjOn c S) (γ : ι → ZMod lam)
    (M : ℕ) (hq : (M + S.card) ^ 2 * lam ^ (2 * S.card) < Fintype.card F) :
    let X := (univ : Finset F).filter
      (fun x ↦ ∀ i ∈ S, x - c i ∈ cyclotomicClass F r lam (γ i))
    M < X.card := by
  intro X
  obtain ⟨c', γ', hc', hX_eq⟩ := exists_fin_reindex_filter_sub_mem_cyclotomicClass r lam S hc γ
  change M < (filter _ univ).card
  rw [hX_eq]
  exact lt_card_filter_sub_mem_cyclotomicClass hr hlam hdvd hS.card_pos hc' γ' M hq

/-- **Buratti–Pasotti positive cardinality criterion (`Finset ι` form)**: for any nonempty finite
index set $S$, if $|S|^2 \lambda^{2|S|} < |F|$, then
$0 < |\{x \in F \mid \forall i \in S,\, x - c_i \in C_{\gamma_i}\}|$. -/
theorem card_pos_filter_finset_sub_mem_cyclotomicClass {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam : ℕ} (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1)
    {S : Finset ι} (hS : S.Nonempty) {c : ι → F} (hc : Set.InjOn c S) (γ : ι → ZMod lam)
    (hq : S.card ^ 2 * lam ^ (2 * S.card) < Fintype.card F) :
    let X := (univ : Finset F).filter
      (fun x ↦ ∀ i ∈ S, x - c i ∈ cyclotomicClass F r lam (γ i))
    0 < X.card :=
  lt_card_filter_finset_sub_mem_cyclotomicClass hr hlam hdvd hS hc γ 0
    (by simpa only [zero_add] using hq)

/-- **Buratti–Pasotti nonemptiness criterion (`Finset ι` form)**: for any nonempty finite index
set $S$, if $|S|^2 \lambda^{2|S|} < |F|$, then the shifted coset intersection
$\{x \in F \mid \forall i \in S,\, x - c_i \in C_{\gamma_i}\}$ is nonempty. -/
theorem filter_finset_sub_mem_cyclotomicClass_nonempty {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam : ℕ} (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1)
    {S : Finset ι} (hS : S.Nonempty) {c : ι → F} (hc : Set.InjOn c S) (γ : ι → ZMod lam)
    (hq : S.card ^ 2 * lam ^ (2 * S.card) < Fintype.card F) :
    ((univ : Finset F).filter
      (fun x ↦ ∀ i ∈ S, x - c i ∈ cyclotomicClass F r lam (γ i))).Nonempty :=
  card_pos.mp (card_pos_filter_finset_sub_mem_cyclotomicClass hr hlam hdvd hS hc γ hq)

/-- **Buratti–Pasotti $2\lambda^{|S| - 1}$ counting threshold (`Finset ι` form)**: if
$|S|^2 \lambda^{2|S|} < |F|$ and $2 \le |S| \lor 3 \le \lambda$, then
$2 \lambda^{|S| - 1} < |\{x \in F \mid \forall i \in S,\, x - c_i \in C_{\gamma_i}\}|$. -/
theorem two_mul_pow_lt_card_filter_finset_sub_mem_cyclotomicClass {F ι : Type*} [Field F]
    [Fintype F] [DecidableEq F] {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    {lam : ℕ} (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1)
    {S : Finset ι} (hS : S.Nonempty) {c : ι → F} (hc : Set.InjOn c S) (γ : ι → ZMod lam)
    (hq : S.card ^ 2 * lam ^ (2 * S.card) < Fintype.card F)
    (hcase : 2 ≤ S.card ∨ 3 ≤ lam) :
    let X := (univ : Finset F).filter
      (fun x ↦ ∀ i ∈ S, x - c i ∈ cyclotomicClass F r lam (γ i))
    2 * lam ^ (S.card - 1) < X.card := by
  intro X
  obtain ⟨c', γ', hc', hX_eq⟩ := exists_fin_reindex_filter_sub_mem_cyclotomicClass r lam S hc γ
  change 2 * lam ^ (S.card - 1) < (filter _ univ).card
  rw [hX_eq]
  exact two_mul_pow_lt_card_filter_sub_mem_cyclotomicClass hr hlam hdvd hS.card_pos hc' γ' hq
    hcase

end BurattiPasotti

/-! ### 3. Concrete sharpness counterexamples and positive witnesses -/

section Witnesses

local instance instFactPrimeTwoCoset : Fact (Nat.Prime 2) := ⟨by decide⟩

local instance instFactPrimeFiveCoset : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeThirteenCoset : Fact (Nat.Prime 13) := ⟨by decide⟩

private lemma isPrimitiveRoot_zmod_two_of_pow {p : ℕ} [Fact p.Prime] (hp : 0 < p - 1)
    (h1 : (2 : ZMod p) ^ (p - 1) = 1) (h2 : ∀ r, 0 < r → r < p - 1 → (2 : ZMod p) ^ r ≠ 1) :
    IsPrimitiveRoot (2 : ZMod p) (Fintype.card (ZMod p) - 1) := by
  rw [ZMod.card, IsPrimitiveRoot.iff_def]
  refine ⟨h1, fun l hl ↦ ?_⟩
  rw [← Nat.div_add_mod l (p - 1), pow_add, pow_mul, h1, one_pow, one_mul] at hl
  by_cases h0 : l % (p - 1) = 0
  · exact Nat.dvd_of_mod_eq_zero h0
  · exact absurd hl (h2 (l % (p - 1)) (Nat.pos_of_ne_zero h0) (Nat.mod_lt l hp))

/-- Concrete sharpness witness for $(t = 1, \lambda = 1)$ over $F = \mathbb{Z}/2\mathbb{Z}$:
$1^2 \cdot 1^2 = 1 < |F| = 2$, yet $|X| = 1 \le 2 \cdot 1^0$, showing that
$2 \le t \lor 3 \le \lambda$ cannot be dropped at $(1, 1)$. -/
theorem sharpness_filter_sub_mem_cyclotomicClass_zmod_two
    (c : Fin 1 → ZMod 2) (γ : Fin 1 → ZMod 1) :
    let X := (univ : Finset (ZMod 2)).filter
      (fun x ↦ ∀ i : Fin 1, x - c i ∈ cyclotomicClass (ZMod 2) 1 1 (γ i))
    1 ^ 2 * 1 ^ (2 * 1) < Fintype.card (ZMod 2) ∧
      X.card = 1 ∧ X.card ≤ 2 * 1 ^ (1 - 1) := by
  intro X
  have hr : IsPrimitiveRoot (1 : ZMod 2) (Fintype.card (ZMod 2) - 1) := by
    rw [ZMod.card]; exact IsPrimitiveRoot.one
  have hcard : X.card = 1 := by
    rw [card_filter_sub_mem_cyclotomicClass_one hr
      (by decide : 1 ∣ Fintype.card (ZMod 2) - 1) c γ]
    decide
  refine ⟨by decide, hcard, by omega⟩

/-- Concrete sharpness witness for $(t = 1, \lambda = 2)$ over $F = \mathbb{Z}/5\mathbb{Z}$:
$1^2 \cdot 2^2 = 4 < |F| = 5$, yet $|X| = 2 \le 2 \cdot 2^0$, showing that
$2 \le t \lor 3 \le \lambda$ cannot be dropped at $(1, 2)$. -/
theorem sharpness_filter_sub_mem_cyclotomicClass_zmod_five
    (c : Fin 1 → ZMod 5) (γ : Fin 1 → ZMod 2) :
    let X := (univ : Finset (ZMod 5)).filter
      (fun x ↦ ∀ i : Fin 1, x - c i ∈ cyclotomicClass (ZMod 5) 2 2 (γ i))
    1 ^ 2 * 2 ^ (2 * 1) < Fintype.card (ZMod 5) ∧
      X.card = 2 ∧ X.card ≤ 2 * 2 ^ (1 - 1) := by
  intro X
  have hr : IsPrimitiveRoot (2 : ZMod 5) (Fintype.card (ZMod 5) - 1) :=
    isPrimitiveRoot_zmod_two_of_pow (by decide) (by decide) fun r hr1 hr2 ↦ by
      interval_cases r <;> decide
  have hcard : X.card = 2 := by
    rw [card_filter_sub_mem_cyclotomicClass_one hr
      (by decide : 2 ∣ Fintype.card (ZMod 5) - 1) c γ]
    decide
  refine ⟨by decide, hcard, by omega⟩

/-- Concrete positive witness for
`ExponentialSum.two_mul_pow_lt_card_filter_sub_mem_cyclotomicClass` at $(t = 1, \lambda = 3)$
over $F = \mathbb{Z}/13\mathbb{Z}$: $1^2 \cdot 3^2 = 9 < |F| = 13$ and
$|X| = 4 > 2 \cdot 3^0 = 2$. -/
theorem nonvacuity_filter_sub_mem_cyclotomicClass_zmod_thirteen
    (c : Fin 1 → ZMod 13) (γ : Fin 1 → ZMod 3) :
    let X := (univ : Finset (ZMod 13)).filter
      (fun x ↦ ∀ i : Fin 1, x - c i ∈ cyclotomicClass (ZMod 13) 2 3 (γ i))
    1 ^ 2 * 3 ^ (2 * 1) < Fintype.card (ZMod 13) ∧
      X.card = 4 ∧ 2 * 3 ^ (1 - 1) < X.card := by
  intro X
  have hr : IsPrimitiveRoot (2 : ZMod 13) (Fintype.card (ZMod 13) - 1) :=
    isPrimitiveRoot_zmod_two_of_pow (by decide) (by decide) fun r hr1 hr2 ↦ by
      interval_cases r <;> decide
  have hcard : X.card = 4 := by
    rw [card_filter_sub_mem_cyclotomicClass_one hr
      (by decide : 3 ∣ Fintype.card (ZMod 13) - 1) c γ]
    decide
  refine ⟨by decide, hcard, by omega⟩

end Witnesses

end ExponentialSum
