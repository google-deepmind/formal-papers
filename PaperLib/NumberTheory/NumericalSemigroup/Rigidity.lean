module

public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import Mathlib.Tactic.NormNum

/-!
# Isomorphism and Surjective Rigidity of Numerical Semigroups

This module formalizes Higgins' (1969) rigidity theorem for numerical semigroups
`S : AddSubmonoid ℕ` (`S.IsNumericalSemigroup`): every additive homomorphism `S₁ →ₙ+ S₂` (or
`S₁ →+ S₂`) from a numerical semigroup is multiplication by a fixed natural number `d`, every
surjective homomorphism between numerical semigroups has `d = 1` and forces `S₁ = S₂`, any
additive equivalence `S₁ ≃+ S₂` is pointwise the identity (so `Nonempty (S₁ ≃+ S₂) ↔ S₁ = S₂`),
and every numerical semigroup has a trivial automorphism group (`Subsingleton (AddAut S)`).

## Main declarations

- `AddSubmonoid.IsNumericalSemigroup.exists_nat_mul_eq_of_addHom`,
  `AddSubmonoid.IsNumericalSemigroup.exists_nat_mul_eq_of_addMonoidHom`: every additive
  homomorphism out of a numerical semigroup acts as `x ↦ d * x`.
- `AddSubmonoid.IsNumericalSemigroup.surjective_addHom_apply_eq`,
  `AddSubmonoid.IsNumericalSemigroup.eq_of_surjective_addHom`,
  `AddSubmonoid.IsNumericalSemigroup.surjective_addMonoidHom_apply_eq`,
  `AddSubmonoid.IsNumericalSemigroup.eq_of_surjective_addMonoidHom`: surjective additive
  homomorphisms between numerical semigroups act as the identity and force equality.
- `AddSubmonoid.IsNumericalSemigroup.addEquiv_apply_eq`,
  `AddSubmonoid.IsNumericalSemigroup.eq_of_addEquiv`,
  `AddSubmonoid.IsNumericalSemigroup.nonempty_addEquiv_iff`: Higgins' isomorphism rigidity theorem.
- `AddSubmonoid.IsNumericalSemigroup.subsingleton_addAut`: triviality of `AddAut S`.
- `AddSubmonoid.not_nonempty_addEquiv_closure_two_three_two_five`,
  `AddSubmonoid.exists_addEquiv_ne_not_isNumericalSemigroup`: examples showing non-isomorphic
  numerical semigroups and the necessity of the finite-complement hypothesis.

## References

* Salvatore Tringali, Weihao Yan, *A conjecture by Bienvenu and Geroldinger on power monoids*,
  arXiv:2310.17713 (2023) (source licensed under CC BY 4.0).
-/

namespace AddSubmonoid

namespace IsNumericalSemigroup

private lemma addHom_succ_nsmul {S₁ S₂ : AddSubmonoid ℕ} (f : S₁ →ₙ+ S₂)
    (k : ℕ) (x : S₁) : (f ((k + 1) • x) : ℕ) = (k + 1) * (f x : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, map_add, coe_add, ih]
    ring

private lemma addHom_mul_comm {S₁ S₂ : AddSubmonoid ℕ} (f : S₁ →ₙ+ S₂)
    {m : ℕ} (hm_pos : 0 < m) (hm : m ∈ S₁) (x : S₁) :
    m * (f x : ℕ) = (x : ℕ) * (f ⟨m, hm⟩ : ℕ) := by
  rcases Nat.eq_zero_or_pos (x : ℕ) with hx0 | hx_pos
  · have hx : x = 0 := Subtype.ext hx0
    subst hx
    have h0 : f 0 + f 0 = f 0 := by rw [← map_add, add_zero]
    have h0_nat : (f 0 : ℕ) + (f 0 : ℕ) = (f 0 : ℕ) := by
      simpa only [coe_add] using congrArg Subtype.val h0
    have hf0 : (f 0 : ℕ) = 0 := by omega
    simp [hf0]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hx_pos.ne'
    have hk' : m = k + 1 := hk
    have hr' : (x : ℕ) = r + 1 := hr
    have hmul : (k + 1) • x = (r + 1) • (⟨m, hm⟩ : S₁) := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_nsmul, smul_eq_mul]
      rw [← hk', ← hr', mul_comm]
    have hlhs := addHom_succ_nsmul f k x
    have hrhs := addHom_succ_nsmul f r ⟨m, hm⟩
    rw [hmul, hrhs] at hlhs
    calc m * (f x : ℕ) = (k + 1) * (f x : ℕ) := by rw [hk']
      _ = (r + 1) * (f ⟨m, hm⟩ : ℕ) := hlhs.symm
      _ = (x : ℕ) * (f ⟨m, hm⟩ : ℕ) := by rw [← hr']

/-- Every additive semigroup homomorphism from a numerical semigroup `S₁` into an additive
submonoid `S₂ ≤ ℕ` is multiplication by a fixed natural number `d`. -/
public theorem exists_nat_mul_eq_of_addHom {S₁ S₂ : AddSubmonoid ℕ} (h₁ : S₁.IsNumericalSemigroup)
    (f : S₁ →ₙ+ S₂) : ∃ d : ℕ, ∀ x : S₁, (f x : ℕ) = d * x := by
  let c : ℕ := S₁.numericalConductor
  have hc1 : c + 1 ∈ S₁ := mem_of_numericalConductor_le h₁ (by omega)
  have hc2 : c + 2 ∈ S₁ := mem_of_numericalConductor_le h₁ (by omega)
  have hrel : (c + 2) * (f ⟨c + 1, hc1⟩ : ℕ) = (c + 1) * (f ⟨c + 2, hc2⟩ : ℕ) := by
    simpa only using addHom_mul_comm f (by omega : 0 < c + 2) hc2 ⟨c + 1, hc1⟩
  have hle : (f ⟨c + 1, hc1⟩ : ℕ) ≤ (f ⟨c + 2, hc2⟩ : ℕ) := by
    zify at hrel ⊢
    nlinarith
  refine ⟨(f ⟨c + 2, hc2⟩ : ℕ) - (f ⟨c + 1, hc1⟩ : ℕ), fun x ↦ ?_⟩
  have h1 := addHom_mul_comm f (by omega : 0 < c + 1) hc1 x
  have h2 := addHom_mul_comm f (by omega : 0 < c + 2) hc2 x
  zify [hle] at h1 h2 ⊢
  linarith

/-- Every additive monoid homomorphism from a numerical semigroup `S₁` into an additive submonoid
`S₂ ≤ ℕ` is multiplication by a fixed natural number `d`. -/
public theorem exists_nat_mul_eq_of_addMonoidHom {S₁ S₂ : AddSubmonoid ℕ}
    (h₁ : S₁.IsNumericalSemigroup) (f : S₁ →+ S₂) : ∃ d : ℕ, ∀ x : S₁, (f x : ℕ) = d * x :=
  exists_nat_mul_eq_of_addHom h₁ f.toAddHom

/-- Every surjective additive semigroup homomorphism between numerical semigroups acts pointwise
as the identity on `ℕ`. -/
public theorem surjective_addHom_apply_eq {S₁ S₂ : AddSubmonoid ℕ} (h₁ : S₁.IsNumericalSemigroup)
    (h₂ : S₂.IsNumericalSemigroup) {f : S₁ →ₙ+ S₂} (hf : Function.Surjective f) (x : S₁) :
    (f x : ℕ) = x := by
  obtain ⟨d, hd⟩ := exists_nat_mul_eq_of_addHom h₁ f
  let c₂ : ℕ := S₂.numericalConductor
  have hc₂0 : c₂ ∈ S₂ := mem_of_numericalConductor_le h₂ (le_rfl)
  have hc₂1 : c₂ + 1 ∈ S₂ := mem_of_numericalConductor_le h₂ (by omega)
  obtain ⟨x₀, hx₀⟩ := hf ⟨c₂, hc₂0⟩
  obtain ⟨x₁, hx₁⟩ := hf ⟨c₂ + 1, hc₂1⟩
  have hdx₀ : d * x₀ = c₂ := by simpa only [hd x₀] using congrArg Subtype.val hx₀
  have hdx₁ : d * x₁ = c₂ + 1 := by simpa only [hd x₁] using congrArg Subtype.val hx₁
  have hd_dvd : d ∣ 1 := (Nat.dvd_add_iff_right ⟨x₀, hdx₀.symm⟩).mpr ⟨x₁, hdx₁.symm⟩
  have hd_one : d = 1 := Nat.dvd_one.mp hd_dvd
  rw [hd x, hd_one, one_mul]

/-- Two numerical semigroups admitting a surjective additive semigroup homomorphism between them
are equal. -/
public theorem eq_of_surjective_addHom {S₁ S₂ : AddSubmonoid ℕ} (h₁ : S₁.IsNumericalSemigroup)
    (h₂ : S₂.IsNumericalSemigroup) {f : S₁ →ₙ+ S₂} (hf : Function.Surjective f) :
    S₁ = S₂ := by
  ext n
  constructor
  · intro hn
    have hfx : (f ⟨n, hn⟩ : ℕ) = n := surjective_addHom_apply_eq h₁ h₂ hf ⟨n, hn⟩
    exact hfx ▸ (f ⟨n, hn⟩).property
  · intro hn
    obtain ⟨x, hx⟩ := hf ⟨n, hn⟩
    have hfx := surjective_addHom_apply_eq h₁ h₂ hf x
    have hxn : (x : ℕ) = n := hfx.symm.trans (congrArg Subtype.val hx)
    exact hxn ▸ x.property

/-- Every surjective additive monoid homomorphism between numerical semigroups acts pointwise as
the identity on `ℕ`. -/
public theorem surjective_addMonoidHom_apply_eq {S₁ S₂ : AddSubmonoid ℕ}
    (h₁ : S₁.IsNumericalSemigroup) (h₂ : S₂.IsNumericalSemigroup) {f : S₁ →+ S₂}
    (hf : Function.Surjective f) (x : S₁) : (f x : ℕ) = x :=
  surjective_addHom_apply_eq h₁ h₂ (f := f.toAddHom) hf x

/-- Two numerical semigroups admitting a surjective additive monoid homomorphism between them are
equal. -/
public theorem eq_of_surjective_addMonoidHom {S₁ S₂ : AddSubmonoid ℕ}
    (h₁ : S₁.IsNumericalSemigroup) (h₂ : S₂.IsNumericalSemigroup) {f : S₁ →+ S₂}
    (hf : Function.Surjective f) : S₁ = S₂ :=
  eq_of_surjective_addHom h₁ h₂ (f := f.toAddHom) hf

/-- Every additive equivalence between two numerical semigroups acts as the identity on `ℕ`. -/
public theorem addEquiv_apply_eq {S₁ S₂ : AddSubmonoid ℕ} (h₁ : S₁.IsNumericalSemigroup)
    (h₂ : S₂.IsNumericalSemigroup) (e : S₁ ≃+ S₂) (x : S₁) : (e x : ℕ) = x :=
  surjective_addHom_apply_eq h₁ h₂ (f := e.toAddHom) e.surjective x

/-- Two isomorphic numerical semigroups are equal (Higgins 1969). -/
public theorem eq_of_addEquiv {S₁ S₂ : AddSubmonoid ℕ} (h₁ : S₁.IsNumericalSemigroup)
    (h₂ : S₂.IsNumericalSemigroup) (e : S₁ ≃+ S₂) : S₁ = S₂ :=
  eq_of_surjective_addHom h₁ h₂ (f := e.toAddHom) e.surjective

/-- Two numerical semigroups are additively isomorphic if and only if they are equal. -/
public theorem nonempty_addEquiv_iff {S₁ S₂ : AddSubmonoid ℕ} (h₁ : S₁.IsNumericalSemigroup)
    (h₂ : S₂.IsNumericalSemigroup) : Nonempty (S₁ ≃+ S₂) ↔ S₁ = S₂ :=
  ⟨fun ⟨e⟩ ↦ eq_of_addEquiv h₁ h₂ e, fun h ↦ ⟨h ▸ AddEquiv.refl S₁⟩⟩

/-- Every numerical semigroup has a trivial additive automorphism group. -/
public theorem subsingleton_addAut {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    Subsingleton (AddAut S) :=
  ⟨fun e₁ e₂ ↦ AddEquiv.ext fun x ↦ Subtype.ext
    ((addEquiv_apply_eq hS hS e₁ x).trans (addEquiv_apply_eq hS hS e₂ x).symm)⟩

end IsNumericalSemigroup

/-! ### Examples and necessity of the finite-complement hypothesis -/

/-- The numerical semigroups `⟨2, 3⟩` and `⟨2, 5⟩` are distinct, hence not additively
isomorphic. -/
public theorem not_nonempty_addEquiv_closure_two_three_two_five :
    IsEmpty (closure ({2, 3} : Set ℕ) ≃+ closure ({2, 5} : Set ℕ)) := by
  refine ⟨fun e ↦ ?_⟩
  have h₁ : (closure ({2, 3} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_pair_iff 2 3).mpr (by decide)
  have h₂ : (closure ({2, 5} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_pair_iff 2 5).mpr (by decide)
  have heq := IsNumericalSemigroup.eq_of_addEquiv h₁ h₂ e
  have h3_in : (3 : ℕ) ∈ closure ({2, 3} : Set ℕ) := subset_closure (by simp)
  rw [heq, mem_closure_pair] at h3_in
  obtain ⟨a, b, hab⟩ := h3_in
  simp only [smul_eq_mul] at hab
  omega

/-- The finite-complement hypothesis is necessary for isomorphism rigidity: `ℕ` and
`2ℕ = closure {2}` are additively isomorphic via `x ↦ 2 * x` yet unequal. -/
public theorem exists_addEquiv_ne_not_isNumericalSemigroup :
    ∃ S₁ S₂ : AddSubmonoid ℕ,
      S₁.IsNumericalSemigroup ∧ ¬ S₂.IsNumericalSemigroup ∧ Nonempty (S₁ ≃+ S₂) ∧ S₁ ≠ S₂ := by
  refine ⟨⊤, closure ({2} : Set ℕ), isNumericalSemigroup_top, ?_, ⟨?_⟩, ?_⟩
  · rw [isNumericalSemigroup_closure_iff]
    intro h
    have h2 : Nat.setGcd ({2} : Set ℕ) = 2 := by
      rw [← Set.pair_eq_singleton 2, Nat.setGcd_pair]
      decide
    omega
  · refine
      { toFun := fun x ↦ ⟨2 * x.val, by
          have : 2 * x.val = x.val • 2 := by simp [mul_comm]
          rw [this]
          exact nsmul_mem (subset_closure (Set.mem_singleton 2)) x.val⟩
        invFun := fun y ↦ ⟨y.val / 2, trivial⟩
        left_inv := fun x ↦ Subtype.ext (by simp)
        right_inv := fun y ↦ Subtype.ext ?_
        map_add' := fun x y ↦ Subtype.ext (by simp [mul_add]) }
    have hy : ∃ k : ℕ, k * 2 = y.val := by
      simpa only [mem_closure_singleton, smul_eq_mul] using y.property
    obtain ⟨k, hk⟩ := hy
    change 2 * (y.val / 2) = y.val
    omega
  · intro h
    have h1 : (1 : ℕ) ∈ closure ({2} : Set ℕ) := h ▸ (by trivial : (1 : ℕ) ∈ (⊤ : AddSubmonoid ℕ))
    simp only [mem_closure_singleton, smul_eq_mul] at h1
    obtain ⟨k, hk⟩ := h1
    omega

end AddSubmonoid
