module

public import PaperLib.GroupTheory.SpecificGroups.BaumslagSolitar
public import Mathlib.GroupTheory.HNNExtension

/-!
# Ascending HNN-Extensions: Normal Form, Level Homomorphism, Base Sections, and $\mathrm{BS}(1, N)$

This module develops the theory of ascending HNN-extensions built directly on Mathlib's
`HNNExtension`:

1. **Ascending HNN-extension**: for any group `G` and injective endomorphism `ψ : G →* G`,
   `HNNExtension.monoidHomEquivRange ψ hψ : (⊤ : Subgroup G) ≃* ψ.range` and
   `HNNExtension.Ascending G ψ hψ := HNNExtension G ⊤ ψ.range (monoidHomEquivRange ψ hψ)`,
   together with its fundamental commutation and iterated conjugation identities (`t_mul_of`,
   `of_mul_t_inv`, `t_pow_mul_of`, `of_mul_t_inv_pow`, `t_inv_pow_mul_of_iterate`,
   `conj_t_pow_of`, `conj_t_of`, `t_inv_mul_of_apply_mul_t`, `commute_of_t_iff`).
2. **Level homomorphism**: `HNNExtension.Ascending.levelHom` and `HNNExtension.Ascending.level`
   with complete `@[simp, grind =]` API, proving `t ≠ 1`, injectivity of `k ↦ t ^ k`, and
   `Infinite (HNNExtension.Ascending G ψ hψ)`.
3. **Canonical normal form**: `HNNExtension.Ascending.NormalForm G ψ`, representing reduced words
   `(t ^ negExp)⁻¹ * of base * t ^ posExp` with `base ∈ ψ.range → posExp = 0 ∨ negExp = 0`,
   together with existence (`exists_t_inv_pow_mul_of_mul_t_pow`, `NormalForm.eval_surjective`),
   uniqueness (`NormalForm.eval_injective`) over arbitrary `[Group G]`, the canonical bijection
   `HNNExtension.Ascending.normalFormEquiv : HNNExtension.Ascending G ψ hψ ≃ NormalForm G ψ`, and
   quantifier forms `exists_normalForm` and `exists_unique_normalForm`.
4. **Base $G$-sections**: left cosets `HNNExtension.Ascending.gSection h` with membership,
   invariance, constant-level, disjointness, and non-membership witnesses.
5. **Canonical isomorphism with `BaumslagSolitar 1 N`**: for every nonzero `N : ℤ`, the power
   endomorphism `BaumslagSolitar.zpowMonoidHom N` of `Multiplicative ℤ`, the group isomorphism
   `BaumslagSolitar.oneMulEquivAscendingHNN : BaumslagSolitar 1 N ≃* HNNExtension.Ascending ...`,
   compatibility with `BaumslagSolitar.exponentHom`, injectivity of `k ↦ (a 1 N) ^ k`,
   commutation characterization `commute_a_t_iff`, and unique normal forms
   `BaumslagSolitar.exists_unique_normalForm`.
6. **Nontriviality and sharpness witnesses**: concrete witnesses in `BaumslagSolitar 1 2` and its
   ascending HNN-extension showing `a 1 2 ≠ 1`, `t 1 2 ≠ 1`, `¬ Commute (a 1 2) (t 1 2)`, a
   reduced normal form `(1, 1, 1)` outside `⟨a⟩`, and a non-reduced triple `(1, 2, 1)` colliding
   with `(0, 1, 0)`.

## Main declarations

- `HNNExtension.monoidHomEquivRange`, `HNNExtension.Ascending`.
- `HNNExtension.Ascending.t_mul_of`, `HNNExtension.Ascending.of_mul_t_inv`,
  `HNNExtension.Ascending.t_pow_mul_of`, `HNNExtension.Ascending.of_mul_t_inv_pow`,
  `HNNExtension.Ascending.t_inv_pow_mul_of_iterate`, `HNNExtension.Ascending.conj_t_pow_of`,
  `HNNExtension.Ascending.conj_t_of`, `HNNExtension.Ascending.t_inv_mul_of_apply_mul_t`,
  `HNNExtension.Ascending.commute_of_t_iff`.
- `HNNExtension.Ascending.levelHom`, `HNNExtension.Ascending.level`,
  `HNNExtension.Ascending.t_ne_one`, `HNNExtension.Ascending.injective_t_zpow`,
  `HNNExtension.Ascending.instInfinite`.
- `HNNExtension.Ascending.NormalForm`, `HNNExtension.Ascending.NormalForm.eval`,
  `HNNExtension.Ascending.NormalForm.level_eval`,
  `HNNExtension.Ascending.exists_t_inv_pow_mul_of_mul_t_pow`,
  `HNNExtension.Ascending.NormalForm.eval_surjective`,
  `HNNExtension.Ascending.NormalForm.eval_injective`, `HNNExtension.Ascending.normalFormEquiv`,
  `HNNExtension.Ascending.exists_normalForm`, `HNNExtension.Ascending.exists_unique_normalForm`.
- `HNNExtension.Ascending.gSection`, `HNNExtension.Ascending.mem_gSection_iff`,
  `HNNExtension.Ascending.self_mem_gSection`, `HNNExtension.Ascending.gSection_eq_of_mem`,
  `HNNExtension.Ascending.level_eq_of_mem_gSection`, `HNNExtension.Ascending.gSection_mul_of`,
  `HNNExtension.Ascending.mul_of_mem_gSection`, `HNNExtension.Ascending.gSection_disjoint_or_eq`,
  `HNNExtension.Ascending.mul_t_notMem_gSection`.
- `BaumslagSolitar.zpowMonoidHom`, `BaumslagSolitar.zpowMonoidHom_injective`,
  `BaumslagSolitar.mem_range_zpowMonoidHom_iff`, `BaumslagSolitar.oneMulEquivAscendingHNN`,
  `BaumslagSolitar.level_oneMulEquivAscendingHNN`, `BaumslagSolitar.injective_a_zpow`,
  `BaumslagSolitar.a_ne_one_of_ne_zero`, `BaumslagSolitar.commute_a_t_iff`,
  `BaumslagSolitar.exists_unique_normalForm`.
- `BaumslagSolitar.a_one_two_ne_one`, `BaumslagSolitar.t_one_two_ne_one`,
  `BaumslagSolitar.not_commute_a_t_one_two`, `BaumslagSolitar.oneTwoReducedNormalForm`,
  `BaumslagSolitar.oneTwoReducedNormalForm_eval_notMem_range`,
  `BaumslagSolitar.oneTwo_nonreduced_collision`,
  `BaumslagSolitar.oneTwo_ascendingHNN_nonreduced_collision`.

## References

* Eduardo Silva, *Subshifts and colorings on ascending HNN-extensions of finitely generated
  abelian groups*, arXiv:2103.04414 (2021) (source licensed under CC BY 4.0).
-/

public section

/-! ### Ascending HNN-extension definition -/

namespace HNNExtension

/-- The canonical isomorphism `(⊤ : Subgroup G) ≃* ψ.range` induced by an injective endomorphism
`ψ : G →* G`, sending `⟨g, _⟩ ↦ ⟨ψ g, g, rfl⟩`. -/
@[expose] noncomputable def monoidHomEquivRange {G : Type*} [Group G] (ψ : G →* G)
    (hψ : Function.Injective ψ) : (⊤ : Subgroup G) ≃* ψ.range :=
  Subgroup.topEquiv.trans (MonoidHom.ofInjective hψ)

/-- Unfolding equation for `HNNExtension.monoidHomEquivRange`. -/
theorem monoidHomEquivRange_def {G : Type*} [Group G] (ψ : G →* G)
    (hψ : Function.Injective ψ) :
    monoidHomEquivRange ψ hψ = Subgroup.topEquiv.trans (MonoidHom.ofInjective hψ) := rfl

/-- Evaluation of `HNNExtension.monoidHomEquivRange ψ hψ` as an element of `ψ.range`. -/
@[simp, grind =]
theorem monoidHomEquivRange_apply {G : Type*} [Group G] (ψ : G →* G)
    (hψ : Function.Injective ψ) (a : (⊤ : Subgroup G)) :
    monoidHomEquivRange ψ hψ a = ⟨ψ (a : G), a, rfl⟩ := rfl

/-- Applying `ψ` to the inverse of `HNNExtension.monoidHomEquivRange ψ hψ` recovers the element. -/
@[simp, grind =]
theorem apply_monoidHomEquivRange_symm {G : Type*} [Group G] (ψ : G →* G)
    (hψ : Function.Injective ψ) (b : ψ.range) :
    ψ ((monoidHomEquivRange ψ hψ).symm b : G) = (b : G) :=
  MonoidHom.apply_ofInjective_symm hψ b

/-- Inverse evaluation of `HNNExtension.monoidHomEquivRange ψ hψ` on an explicit image element. -/
@[simp, grind =]
theorem monoidHomEquivRange_symm_mk {G : Type*} [Group G] (ψ : G →* G)
    (hψ : Function.Injective ψ) (g : G) (hg : ψ g ∈ ψ.range) :
    (monoidHomEquivRange ψ hψ).symm ⟨ψ g, hg⟩ = ⟨g, Subgroup.mem_top g⟩ := by
  apply (monoidHomEquivRange ψ hψ).injective
  simp

/-- The ascending HNN-extension of a group `G` along an injective endomorphism `ψ : G →* G`,
built directly on Mathlib's `HNNExtension` with associated subgroups `⊤` and `ψ.range`. -/
noncomputable abbrev Ascending (G : Type*) [Group G] (ψ : G →* G)
    (hψ : Function.Injective ψ) : Type _ :=
  HNNExtension G ⊤ ψ.range (monoidHomEquivRange ψ hψ)

namespace Ascending

section Commutation

variable {G : Type*} [Group G] {ψ : G →* G} {hψ : Function.Injective ψ}

/-- Fundamental commutation relation `t * of g = of (ψ g) * t` in `Ascending G ψ hψ`. -/
theorem t_mul_of (g : G) :
    (HNNExtension.t : Ascending G ψ hψ) * HNNExtension.of g =
      HNNExtension.of (ψ g) * HNNExtension.t := by
  simpa using HNNExtension.t_mul_of (φ := monoidHomEquivRange ψ hψ)
    ⟨g, Subgroup.mem_top g⟩

/-- Inverse commutation relation `of g * t⁻¹ = t⁻¹ * of (ψ g)` in `Ascending G ψ hψ`. -/
theorem of_mul_t_inv (g : G) :
    (HNNExtension.of g : Ascending G ψ hψ) * HNNExtension.t⁻¹ =
      HNNExtension.t⁻¹ * HNNExtension.of (ψ g) := by
  simpa using HNNExtension.of_mul_inv_t (φ := HNNExtension.monoidHomEquivRange ψ hψ)
    ⟨g, Subgroup.mem_top g⟩

/-- Iterated commutation relation `t ^ j * of g = of (ψ^[j] g) * t ^ j` in
`Ascending G ψ hψ`. -/
theorem t_pow_mul_of (j : ℕ) (g : G) :
    (HNNExtension.t : Ascending G ψ hψ) ^ j * HNNExtension.of g =
      HNNExtension.of (ψ^[j] g) * HNNExtension.t ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, t_mul_of, mul_assoc, ← pow_succ',
      Function.iterate_succ_apply']

/-- Iterated inverse commutation relation `of g * (t ^ j)⁻¹ = (t ^ j)⁻¹ * of (ψ^[j] g)` in
`Ascending G ψ hψ`. -/
theorem of_mul_t_inv_pow (j : ℕ) (g : G) :
    (HNNExtension.of g : Ascending G ψ hψ) * (HNNExtension.t ^ j)⁻¹ =
      (HNNExtension.t ^ j)⁻¹ * HNNExtension.of (ψ^[j] g) := by
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← t_pow_mul_of, inv_mul_cancel_left]

/-- Equivalent form `(t ^ j)⁻¹ * of (ψ^[j] g) = of g * (t ^ j)⁻¹` of iterated inverse commutation
in `Ascending G ψ hψ`. -/
theorem t_inv_pow_mul_of_iterate (j : ℕ) (g : G) :
    ((HNNExtension.t : Ascending G ψ hψ) ^ j)⁻¹ * HNNExtension.of (ψ^[j] g) =
      HNNExtension.of g * (HNNExtension.t ^ j)⁻¹ :=
  (of_mul_t_inv_pow j g).symm

/-- Iterated conjugation `t ^ j * of g * (t ^ j)⁻¹ = of (ψ^[j] g)` in `Ascending G ψ hψ`. -/
theorem conj_t_pow_of (j : ℕ) (g : G) :
    (HNNExtension.t : Ascending G ψ hψ) ^ j * HNNExtension.of g * (HNNExtension.t ^ j)⁻¹ =
      HNNExtension.of (ψ^[j] g) := by
  rw [t_pow_mul_of, mul_inv_cancel_right]

/-- Conjugation by the stable letter: `t * of g * t⁻¹ = of (ψ g)` in `Ascending G ψ hψ`. -/
theorem conj_t_of (g : G) :
    (HNNExtension.t : Ascending G ψ hψ) * HNNExtension.of g * HNNExtension.t⁻¹ =
      HNNExtension.of (ψ g) := by
  simpa using conj_t_pow_of (hψ := hψ) 1 g

/-- Cancellation identity `t⁻¹ * of (ψ g) * t = of g` in `Ascending G ψ hψ`. -/
theorem t_inv_mul_of_apply_mul_t (g : G) :
    (HNNExtension.t : Ascending G ψ hψ)⁻¹ * HNNExtension.of (ψ g) * HNNExtension.t =
      HNNExtension.of g := by
  rw [mul_assoc, ← t_mul_of, inv_mul_cancel_left]

/-- An element `of g` of the base group commutes with the stable letter `t` in
`Ascending G ψ hψ` if and only if `ψ g = g`. -/
theorem commute_of_t_iff (g : G) :
    Commute (HNNExtension.of g : Ascending G ψ hψ) HNNExtension.t ↔ ψ g = g := by
  rw [Commute, SemiconjBy, t_mul_of, mul_left_inj,
    (HNNExtension.of_injective (φ := HNNExtension.monoidHomEquivRange ψ hψ)).eq_iff, eq_comm]

end Commutation

/-! ### Level homomorphism -/

section Level

variable {G : Type*} [Group G] {ψ : G →* G} {hψ : Function.Injective ψ}

/-- The level (stable-letter exponent sum) homomorphism `Ascending G ψ hψ →* Multiplicative ℤ`
sending `HNNExtension.of g ↦ 1` and `HNNExtension.t ↦ Multiplicative.ofAdd 1`. -/
@[expose] noncomputable def levelHom : Ascending G ψ hψ →* Multiplicative ℤ :=
  HNNExtension.lift 1 (Multiplicative.ofAdd (1 : ℤ)) (by simp)

/-- Unfolding equation for `Ascending.levelHom`. -/
theorem levelHom_def :
    (levelHom : Ascending G ψ hψ →* Multiplicative ℤ) =
      HNNExtension.lift 1 (Multiplicative.ofAdd (1 : ℤ)) (by simp) := rfl

/-- Evaluation of `Ascending.levelHom` on `HNNExtension.of g`. -/
@[simp, grind =]
theorem levelHom_of (g : G) : levelHom (HNNExtension.of g : Ascending G ψ hψ) = 1 :=
  HNNExtension.lift_of _ _ _ g

/-- Evaluation of `Ascending.levelHom` on `HNNExtension.t`. -/
@[simp, grind =]
theorem levelHom_t :
    levelHom (HNNExtension.t : Ascending G ψ hψ) = Multiplicative.ofAdd 1 :=
  HNNExtension.lift_t _ _ _

/-- The integer level (total exponent of `t`) of an element of `Ascending G ψ hψ`. -/
@[expose] noncomputable def level (x : Ascending G ψ hψ) : ℤ :=
  Multiplicative.toAdd (levelHom x)

/-- Unfolding equation for `Ascending.level`. -/
theorem level_def (x : Ascending G ψ hψ) : level x = Multiplicative.toAdd (levelHom x) := rfl

/-- The level of the identity element is `0`. -/
@[simp, grind =]
theorem level_one : level (1 : Ascending G ψ hψ) = 0 := by
  simp [level_def]

/-- Every element of the base group `G` has level `0`. -/
@[simp, grind =]
theorem level_of (g : G) : level (HNNExtension.of g : Ascending G ψ hψ) = 0 := by
  simp [level_def]

/-- The stable letter `t` has level `1`. -/
@[simp, grind =]
theorem level_t : level (HNNExtension.t : Ascending G ψ hψ) = 1 := by
  simp [level_def]

/-- `Ascending.level` is additive on products. -/
@[simp, grind =]
theorem level_mul (x y : Ascending G ψ hψ) : level (x * y) = level x + level y := by
  simp [level_def]

/-- `Ascending.level` negates on inverses. -/
@[simp, grind =]
theorem level_inv (x : Ascending G ψ hψ) : level x⁻¹ = -level x := by
  simp [level_def]

/-- `Ascending.level` scales by `n : ℕ` on natural powers. -/
@[simp, grind =]
theorem level_pow (x : Ascending G ψ hψ) (n : ℕ) : level (x ^ n) = (n : ℤ) * level x := by
  simp [level_def]

/-- `Ascending.level` scales by `n : ℤ` on integer powers. -/
@[simp, grind =]
theorem level_zpow (x : Ascending G ψ hψ) (n : ℤ) : level (x ^ n) = n * level x := by
  simp [level_def]

/-- The stable letter `t` is never equal to `1` in `Ascending G ψ hψ`. -/
theorem t_ne_one : (HNNExtension.t : Ascending G ψ hψ) ≠ 1 := fun h ↦ by
  have hlev := congrArg level h
  simp at hlev

/-- Integer powers of the stable letter `t` inject `ℤ` into `Ascending G ψ hψ`. -/
theorem injective_t_zpow :
    Function.Injective (fun k : ℤ ↦ (HNNExtension.t : Ascending G ψ hψ) ^ k) :=
  fun _ _ hjk ↦ by
    have hlev := congrArg level hjk
    simpa using hlev

/-- Every ascending HNN-extension `Ascending G ψ hψ` is infinite. -/
scoped instance instInfinite : Infinite (Ascending G ψ hψ) :=
  Infinite.of_injective _ injective_t_zpow

end Level

/-! ### Canonical normal form -/

/-- Canonical reduced normal form representing `(t ^ negExp)⁻¹ * of base * t ^ posExp` in
`Ascending G ψ hψ`. -/
@[ext]
structure NormalForm (G : Type*) [Group G] (ψ : G →* G) where
  /-- Nonnegative exponent of `t⁻¹` on the left. -/
  negExp : ℕ
  /-- Base group element in the middle. -/
  base : G
  /-- Nonnegative exponent of `t` on the right. -/
  posExp : ℕ
  /-- Reducedness: whenever `base ∈ ψ.range`, at least one of `posExp` or `negExp` is `0`. -/
  reduced : base ∈ ψ.range → posExp = 0 ∨ negExp = 0

section NormalForm

variable {G : Type*} [Group G] {ψ : G →* G}

/-- Evaluate a canonical normal form `w : NormalForm G ψ` as the element
`(t ^ w.negExp)⁻¹ * of w.base * t ^ w.posExp` of `Ascending G ψ hψ`. -/
@[expose] noncomputable def NormalForm.eval (hψ : Function.Injective ψ) (w : NormalForm G ψ) :
    Ascending G ψ hψ :=
  (HNNExtension.t ^ w.negExp)⁻¹ * HNNExtension.of w.base * HNNExtension.t ^ w.posExp

/-- Unfolding equation for `Ascending.NormalForm.eval`. -/
theorem NormalForm.eval_def (hψ : Function.Injective ψ) (w : NormalForm G ψ) :
    w.eval hψ =
      (HNNExtension.t ^ w.negExp)⁻¹ * HNNExtension.of w.base * HNNExtension.t ^ w.posExp := rfl

/-- The level of `w.eval hψ` equals `w.posExp - w.negExp`. -/
@[simp, grind =]
theorem NormalForm.level_eval (hψ : Function.Injective ψ) (w : NormalForm G ψ) :
    level (w.eval hψ) = (w.posExp : ℤ) - (w.negExp : ℤ) := by
  rw [NormalForm.eval_def]
  simp [sub_eq_neg_add]

/-- Every element of `Ascending G ψ hψ` can be written in pre-normal form
`(t ^ j)⁻¹ * of g * t ^ i` for some `j i : ℕ` and `g : G`. -/
theorem exists_t_inv_pow_mul_of_mul_t_pow {hψ : Function.Injective ψ}
    (x : Ascending G ψ hψ) :
    ∃ (j : ℕ) (g : G) (i : ℕ),
      x = (HNNExtension.t ^ j)⁻¹ * HNNExtension.of g * HNNExtension.t ^ i := by
  induction x using HNNExtension.induction_on with
  | of g => exact ⟨0, g, 0, by simp⟩
  | t => exact ⟨0, 1, 1, by simp⟩
  | mul x y ihx ihy =>
    rcases ihx with ⟨j₁, g₁, i₁, rfl⟩
    rcases ihy with ⟨j₂, g₂, i₂, rfl⟩
    rcases le_total j₂ i₁ with hle | hle
    · refine ⟨j₁, g₁ * ψ^[i₁ - j₂] g₂, (i₁ - j₂) + i₂, ?_⟩
      have hi₁ : (HNNExtension.t : Ascending G ψ hψ) ^ i₁ * (HNNExtension.t ^ j₂)⁻¹ =
          HNNExtension.t ^ (i₁ - j₂) := by
        conv_lhs => rw [show i₁ = (i₁ - j₂) + j₂ by omega]
        rw [pow_add, mul_inv_cancel_right]
      calc ((HNNExtension.t : Ascending G ψ hψ) ^ j₁)⁻¹ * HNNExtension.of g₁ *
              HNNExtension.t ^ i₁ *
            ((HNNExtension.t ^ j₂)⁻¹ * HNNExtension.of g₂ * HNNExtension.t ^ i₂)
          = (HNNExtension.t ^ j₁)⁻¹ * HNNExtension.of g₁ *
              (HNNExtension.t ^ i₁ * (HNNExtension.t ^ j₂)⁻¹) *
              HNNExtension.of g₂ * HNNExtension.t ^ i₂ := by group
        _ = (HNNExtension.t ^ j₁)⁻¹ * HNNExtension.of g₁ *
              (HNNExtension.t ^ (i₁ - j₂) * HNNExtension.of g₂) *
              HNNExtension.t ^ i₂ := by rw [hi₁]; group
        _ = (HNNExtension.t ^ j₁)⁻¹ * HNNExtension.of g₁ *
              (HNNExtension.of (ψ^[i₁ - j₂] g₂) * HNNExtension.t ^ (i₁ - j₂)) *
              HNNExtension.t ^ i₂ := by rw [t_pow_mul_of]
        _ = (HNNExtension.t ^ j₁)⁻¹ * HNNExtension.of (g₁ * ψ^[i₁ - j₂] g₂) *
              HNNExtension.t ^ ((i₁ - j₂) + i₂) := by
          rw [map_mul, pow_add]; group
    · refine ⟨(j₂ - i₁) + j₁, ψ^[j₂ - i₁] g₁ * g₂, i₂, ?_⟩
      have hj₂ : (HNNExtension.t : Ascending G ψ hψ) ^ i₁ * (HNNExtension.t ^ j₂)⁻¹ =
          (HNNExtension.t ^ (j₂ - i₁))⁻¹ := by
        conv_lhs => rw [show j₂ = (j₂ - i₁) + i₁ by omega]
        rw [pow_add, mul_inv_rev, mul_inv_cancel_left]
      calc ((HNNExtension.t : Ascending G ψ hψ) ^ j₁)⁻¹ * HNNExtension.of g₁ *
              HNNExtension.t ^ i₁ *
            ((HNNExtension.t ^ j₂)⁻¹ * HNNExtension.of g₂ * HNNExtension.t ^ i₂)
          = (HNNExtension.t ^ j₁)⁻¹ * HNNExtension.of g₁ *
              (HNNExtension.t ^ i₁ * (HNNExtension.t ^ j₂)⁻¹) *
              HNNExtension.of g₂ * HNNExtension.t ^ i₂ := by group
        _ = (HNNExtension.t ^ j₁)⁻¹ *
              (HNNExtension.of g₁ * (HNNExtension.t ^ (j₂ - i₁))⁻¹) *
              HNNExtension.of g₂ * HNNExtension.t ^ i₂ := by rw [hj₂]; group
        _ = (HNNExtension.t ^ j₁)⁻¹ *
              ((HNNExtension.t ^ (j₂ - i₁))⁻¹ * HNNExtension.of (ψ^[j₂ - i₁] g₁)) *
              HNNExtension.of g₂ * HNNExtension.t ^ i₂ := by rw [of_mul_t_inv_pow]
        _ = (HNNExtension.t ^ ((j₂ - i₁) + j₁))⁻¹ *
              HNNExtension.of (ψ^[j₂ - i₁] g₁ * g₂) * HNNExtension.t ^ i₂ := by
          rw [pow_add, mul_inv_rev, map_mul]; group
  | inv x ihx =>
    rcases ihx with ⟨j, g, i, rfl⟩
    refine ⟨i, g⁻¹, j, ?_⟩
    rw [map_inv]
    group

private lemma exists_normalForm_of_triple (hψ : Function.Injective ψ)
    (j : ℕ) (g : G) (i : ℕ) :
    ∃ w : NormalForm G ψ,
      w.eval hψ = (HNNExtension.t ^ j)⁻¹ * HNNExtension.of g * HNNExtension.t ^ i := by
  induction j generalizing g i with
  | zero => exact ⟨⟨0, g, i, fun _ ↦ Or.inr rfl⟩, rfl⟩
  | succ j ih =>
    cases i with
    | zero => exact ⟨⟨j + 1, g, 0, fun _ ↦ Or.inl rfl⟩, rfl⟩
    | succ i =>
      by_cases hg : g ∈ ψ.range
      · rcases hg with ⟨g₀, rfl⟩
        rcases ih g₀ i with ⟨w, hw⟩
        refine ⟨w, hw.trans ?_⟩
        calc ((HNNExtension.t : Ascending G ψ hψ) ^ j)⁻¹ * HNNExtension.of g₀ *
                HNNExtension.t ^ i
            = (HNNExtension.t ^ j)⁻¹ *
                (HNNExtension.t⁻¹ * HNNExtension.of (ψ g₀) * HNNExtension.t) *
                HNNExtension.t ^ i := by rw [t_inv_mul_of_apply_mul_t]
          _ = (HNNExtension.t ^ (j + 1))⁻¹ * HNNExtension.of (ψ g₀) *
                HNNExtension.t ^ (i + 1) := by
            rw [pow_succ', pow_succ', mul_inv_rev]; group
      · exact ⟨⟨j + 1, g, i + 1, fun h ↦ absurd h hg⟩, rfl⟩

/-- Every element of `Ascending G ψ hψ` is the evaluation of a canonical reduced normal form. -/
theorem NormalForm.eval_surjective (hψ : Function.Injective ψ) :
    Function.Surjective (NormalForm.eval hψ) := fun x ↦ by
  rcases exists_t_inv_pow_mul_of_mul_t_pow x with ⟨j, g, i, rfl⟩
  exact exists_normalForm_of_triple hψ j g i

private lemma normalForm_eq_of_eval_eq_of_le (hψ : Function.Injective ψ)
    {w₁ w₂ : NormalForm G ψ} (heq : w₁.eval hψ = w₂.eval hψ) (hle : w₁.negExp ≤ w₂.negExp) :
    w₁ = w₂ := by
  have hlev : (w₁.posExp : ℤ) - (w₁.negExp : ℤ) = (w₂.posExp : ℤ) - (w₂.negExp : ℤ) := by
    simpa only [NormalForm.level_eval] using congrArg level heq
  let d : ℕ := w₂.negExp - w₁.negExp
  have hneg : w₂.negExp = d + w₁.negExp := by omega
  have hpos : w₂.posExp = d + w₁.posExp := by omega
  have hmul := congrArg
    (fun z : Ascending G ψ hψ ↦ HNNExtension.t ^ w₂.negExp * z * (HNNExtension.t ^ w₁.posExp)⁻¹)
    heq
  have hlhs : (HNNExtension.t : Ascending G ψ hψ) ^ w₂.negExp * w₁.eval hψ *
      (HNNExtension.t ^ w₁.posExp)⁻¹ = HNNExtension.of (ψ^[d] w₁.base) * HNNExtension.t ^ d := by
    rw [NormalForm.eval_def, hneg, pow_add]
    calc (HNNExtension.t : Ascending G ψ hψ) ^ d * HNNExtension.t ^ w₁.negExp *
            ((HNNExtension.t ^ w₁.negExp)⁻¹ * HNNExtension.of w₁.base *
              HNNExtension.t ^ w₁.posExp) * (HNNExtension.t ^ w₁.posExp)⁻¹
        = HNNExtension.t ^ d * HNNExtension.of w₁.base := by group
      _ = HNNExtension.of (ψ^[d] w₁.base) * HNNExtension.t ^ d := t_pow_mul_of d w₁.base
  have hrhs : (HNNExtension.t : Ascending G ψ hψ) ^ w₂.negExp * w₂.eval hψ *
      (HNNExtension.t ^ w₁.posExp)⁻¹ = HNNExtension.of w₂.base * HNNExtension.t ^ d := by
    rw [NormalForm.eval_def, hpos, pow_add]
    group
  rw [hlhs, hrhs] at hmul
  have hbase : ψ^[d] w₁.base = w₂.base :=
    HNNExtension.of_injective (φ := HNNExtension.monoidHomEquivRange ψ hψ)
      (mul_right_cancel hmul)
  cases hd : d with
  | zero =>
    have hbase' : w₁.base = w₂.base := by simpa [hd] using hbase
    exact NormalForm.ext (by omega) hbase' (by omega)
  | succ k =>
    have hmem : w₂.base ∈ ψ.range := by
      refine ⟨ψ^[k] w₁.base, ?_⟩
      simpa [hd, Function.iterate_succ_apply'] using hbase
    rcases w₂.reduced hmem with hpos0 | hneg0 <;> omega

/-- Uniqueness of canonical normal forms in `Ascending G ψ hψ` over any group `G`. -/
theorem NormalForm.eval_injective (hψ : Function.Injective ψ) :
    Function.Injective (NormalForm.eval hψ) := fun w₁ w₂ heq ↦ by
  rcases le_total w₁.negExp w₂.negExp with hle | hle
  · exact normalForm_eq_of_eval_eq_of_le hψ heq hle
  · exact (normalForm_eq_of_eval_eq_of_le hψ heq.symm hle).symm

/-- Canonical bijection identifying `Ascending G ψ hψ` with `NormalForm G ψ`. -/
noncomputable def normalFormEquiv {hψ : Function.Injective ψ} :
    Ascending G ψ hψ ≃ NormalForm G ψ :=
  (Equiv.ofBijective (NormalForm.eval hψ)
    ⟨NormalForm.eval_injective hψ, NormalForm.eval_surjective hψ⟩).symm

/-- Unfolding equation for `(Ascending.normalFormEquiv).symm`. -/
@[simp, grind =]
theorem normalFormEquiv_symm_apply {hψ : Function.Injective ψ} (w : NormalForm G ψ) :
    (normalFormEquiv (hψ := hψ)).symm w = w.eval hψ := by
  simp [normalFormEquiv]; rfl

/-- Evaluating `normalFormEquiv x` recovers `x`. -/
@[simp, grind =]
theorem eval_normalFormEquiv {hψ : Function.Injective ψ} (x : Ascending G ψ hψ) :
    (normalFormEquiv x).eval hψ = x :=
  (normalFormEquiv (hψ := hψ)).symm_apply_apply x

/-- Taking the canonical normal form of `w.eval hψ` recovers `w`. -/
@[simp, grind =]
theorem normalFormEquiv_eval {hψ : Function.Injective ψ} (w : NormalForm G ψ) :
    normalFormEquiv (w.eval hψ) = w :=
  (normalFormEquiv (hψ := hψ)).apply_symm_apply w

/-- Every element of `Ascending G ψ hψ` admits a canonical normal form. -/
theorem exists_normalForm {hψ : Function.Injective ψ} (x : Ascending G ψ hψ) :
    ∃ w : NormalForm G ψ, w.eval hψ = x :=
  NormalForm.eval_surjective hψ x

/-- Every element of `Ascending G ψ hψ` admits a unique canonical normal form. -/
theorem exists_unique_normalForm {hψ : Function.Injective ψ} (x : Ascending G ψ hψ) :
    ∃! w : NormalForm G ψ, w.eval hψ = x :=
  ⟨normalFormEquiv x, eval_normalFormEquiv x, fun _ hw ↦
    NormalForm.eval_injective hψ (hw.trans (eval_normalFormEquiv x).symm)⟩

/-- Canonical normal form of `HNNExtension.of g` in `Ascending G ψ hψ`. -/
@[simp, grind =]
theorem normalFormEquiv_of {hψ : Function.Injective ψ} (g : G) :
    normalFormEquiv (HNNExtension.of g : Ascending G ψ hψ) = ⟨0, g, 0, fun _ ↦ Or.inl rfl⟩ :=
  NormalForm.eval_injective hψ (by rw [eval_normalFormEquiv, NormalForm.eval_def]; simp)

/-- Canonical normal form of `1` in `Ascending G ψ hψ`. -/
@[simp, grind =]
theorem normalFormEquiv_one {hψ : Function.Injective ψ} :
    normalFormEquiv (1 : Ascending G ψ hψ) = ⟨0, 1, 0, fun _ ↦ Or.inl rfl⟩ :=
  NormalForm.eval_injective hψ (by rw [eval_normalFormEquiv, NormalForm.eval_def]; simp)

/-- Canonical normal form of `HNNExtension.t` in `Ascending G ψ hψ`. -/
@[simp, grind =]
theorem normalFormEquiv_t {hψ : Function.Injective ψ} :
    normalFormEquiv (HNNExtension.t : Ascending G ψ hψ) = ⟨0, 1, 1, fun _ ↦ Or.inr rfl⟩ :=
  NormalForm.eval_injective hψ (by rw [eval_normalFormEquiv, NormalForm.eval_def]; simp)

/-- Canonical normal form of `HNNExtension.t⁻¹` in `Ascending G ψ hψ`. -/
@[simp, grind =]
theorem normalFormEquiv_t_inv {hψ : Function.Injective ψ} :
    normalFormEquiv ((HNNExtension.t : Ascending G ψ hψ)⁻¹) = ⟨1, 1, 0, fun _ ↦ Or.inl rfl⟩ :=
  NormalForm.eval_injective hψ (by rw [eval_normalFormEquiv, NormalForm.eval_def]; simp)

end NormalForm

/-! ### Base $G$-sections -/

section GSection

variable {G : Type*} [Group G] {ψ : G →* G} {hψ : Function.Injective ψ}

/-- The $G$-section through `h : Ascending G ψ hψ`, i.e. the left coset
`{ h * of g | g : G }` of `HNNExtension.of.range`. -/
@[expose] noncomputable def gSection (h : Ascending G ψ hψ) : Set (Ascending G ψ hψ) :=
  Set.range (fun g : G ↦ h * HNNExtension.of g)

/-- Unfolding equation for `Ascending.gSection`. -/
theorem gSection_def (h : Ascending G ψ hψ) :
    gSection h = Set.range (fun g : G ↦ h * HNNExtension.of g) := rfl

/-- Membership characterization for `Ascending.gSection`. -/
@[simp, grind =]
theorem mem_gSection_iff (h x : Ascending G ψ hψ) :
    x ∈ gSection h ↔ ∃ g : G, h * HNNExtension.of g = x := Iff.rfl

/-- Every element belongs to its own $G$-section. -/
theorem self_mem_gSection (h : Ascending G ψ hψ) : h ∈ gSection h :=
  ⟨1, by simp⟩

/-- Every $G$-section is nonempty. -/
theorem gSection_nonempty (h : Ascending G ψ hψ) : (gSection h).Nonempty :=
  ⟨h, self_mem_gSection h⟩

/-- Right multiplication by an element of the base group stays in the same $G$-section. -/
theorem mul_of_mem_gSection (h : Ascending G ψ hψ) (g : G) :
    h * HNNExtension.of g ∈ gSection h :=
  ⟨g, rfl⟩

/-- Any element belonging to `gSection h₁` determines the same $G$-section as `h₁`. -/
theorem gSection_eq_of_mem {h₁ h₂ : Ascending G ψ hψ} (h : h₂ ∈ gSection h₁) :
    gSection h₂ = gSection h₁ := by
  rcases h with ⟨g₀, rfl⟩
  ext x
  simp only [mem_gSection_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g₀ * g, by rw [map_mul, mul_assoc]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g₀⁻¹ * g, by rw [map_mul, map_inv, mul_assoc, ← mul_assoc (HNNExtension.of g₀),
      mul_inv_cancel, one_mul]⟩

/-- Right multiplication by `HNNExtension.of g` leaves `gSection h` unchanged. -/
@[simp, grind =]
theorem gSection_mul_of (h : Ascending G ψ hψ) (g : G) :
    gSection (h * HNNExtension.of g) = gSection h :=
  gSection_eq_of_mem (mul_of_mem_gSection h g)

/-- Two $G$-sections coincide if and only if the basepoint of the first lies in the second. -/
theorem gSection_eq_iff (h₁ h₂ : Ascending G ψ hψ) :
    gSection h₁ = gSection h₂ ↔ h₁ ∈ gSection h₂ :=
  ⟨fun h ↦ h ▸ self_mem_gSection h₁, gSection_eq_of_mem⟩

/-- Membership in `gSection h` is equivalent to `h⁻¹ * x ∈ HNNExtension.of.range`. -/
theorem mem_gSection_iff_inv_mul_mem_range (h x : Ascending G ψ hψ) :
    x ∈ gSection h ↔ h⁻¹ * x ∈ (HNNExtension.of : G →* Ascending G ψ hψ).range := by
  simp only [mem_gSection_iff, MonoidHom.mem_range]
  constructor <;> rintro ⟨g, hg⟩
  · exact ⟨g, by rw [← hg, inv_mul_cancel_left]⟩
  · exact ⟨g, by rw [hg, mul_inv_cancel_left]⟩

/-- Every element in `gSection h` has the same level as `h`. -/
theorem level_eq_of_mem_gSection {h x : Ascending G ψ hψ} (hx : x ∈ gSection h) :
    level x = level h := by
  rcases hx with ⟨g, rfl⟩
  simp

/-- Any two $G$-sections are either disjoint or equal. -/
theorem gSection_disjoint_or_eq (h₁ h₂ : Ascending G ψ hψ) :
    Disjoint (gSection h₁) (gSection h₂) ∨ gSection h₁ = gSection h₂ := by
  by_cases h : ∃ x, x ∈ gSection h₁ ∧ x ∈ gSection h₂
  · rcases h with ⟨x, hx₁, hx₂⟩
    exact Or.inr ((gSection_eq_of_mem hx₁).symm.trans (gSection_eq_of_mem hx₂))
  · left
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact h ⟨x, hx₁, hx₂⟩

/-- Left multiplication translates $G$-sections equivariantly. -/
theorem mul_mem_gSection_of_mem {h₁ h₂ x : Ascending G ψ hψ} (hx : x ∈ gSection h₂) :
    h₁ * x ∈ gSection (h₁ * h₂) := by
  rcases hx with ⟨g, rfl⟩
  exact ⟨g, mul_assoc h₁ h₂ (HNNExtension.of g)⟩

/-- Right multiplication by the stable letter `t` always leaves the $G$-section `gSection h`. -/
theorem mul_t_notMem_gSection (h : Ascending G ψ hψ) :
    h * HNNExtension.t ∉ gSection h := fun hmem ↦ by
  have hlev := level_eq_of_mem_gSection hmem
  simp at hlev

end GSection

end Ascending

end HNNExtension

/-! ### Canonical isomorphism with `BaumslagSolitar 1 N` -/

namespace BaumslagSolitar

/-- The integer-power endomorphism `x ↦ x ^ N` of `Multiplicative ℤ` (multiplication by `N` on
`ℤ`). -/
@[expose] def zpowMonoidHom (N : ℤ) : Multiplicative ℤ →* Multiplicative ℤ where
  toFun x := x ^ N
  map_one' := one_zpow N
  map_mul' x y := mul_zpow x y N

/-- Unfolding equation for `BaumslagSolitar.zpowMonoidHom`. -/
theorem zpowMonoidHom_def (N : ℤ) (x : Multiplicative ℤ) : zpowMonoidHom N x = x ^ N := rfl

/-- Evaluation of `BaumslagSolitar.zpowMonoidHom N` on `x : Multiplicative ℤ`. -/
@[simp, grind =]
theorem zpowMonoidHom_apply (N : ℤ) (x : Multiplicative ℤ) : zpowMonoidHom N x = x ^ N := rfl

/-- Additive action of `BaumslagSolitar.zpowMonoidHom N` on `Multiplicative ℤ`. -/
theorem toAdd_zpowMonoidHom (N : ℤ) (x : Multiplicative ℤ) :
    Multiplicative.toAdd (zpowMonoidHom N x) = N * Multiplicative.toAdd x := by
  simp

/-- For every nonzero integer `N ≠ 0`, `zpowMonoidHom N` is injective. -/
theorem zpowMonoidHom_injective {N : ℤ} (hN : N ≠ 0) : Function.Injective (zpowMonoidHom N) :=
  fun x y hxy ↦ by
    apply Multiplicative.toAdd.injective
    have h := congrArg Multiplicative.toAdd hxy
    simp only [toAdd_zpowMonoidHom] at h
    exact mul_left_cancel₀ hN h

/-- An element `x : Multiplicative ℤ` lies in `(zpowMonoidHom N).range` if and only if
`N ∣ Multiplicative.toAdd x`. -/
theorem mem_range_zpowMonoidHom_iff (N : ℤ) (x : Multiplicative ℤ) :
    x ∈ (zpowMonoidHom N).range ↔ N ∣ Multiplicative.toAdd x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨Multiplicative.toAdd y, toAdd_zpowMonoidHom N y⟩
  · rintro ⟨q, hq⟩
    refine ⟨Multiplicative.ofAdd q, Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_zpowMonoidHom, toAdd_ofAdd, hq]

private lemma ofAdd_one_zpow_eq (k : ℤ) :
    (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k :=
  Multiplicative.toAdd.injective (by simp)

/-- Canonical group isomorphism identifying `BaumslagSolitar 1 N` (`N ≠ 0`) with the ascending
HNN-extension of `Multiplicative ℤ` along `zpowMonoidHom N`, sending
`a 1 N ↦ HNNExtension.of (Multiplicative.ofAdd 1)` and `t 1 N ↦ HNNExtension.t`. -/
noncomputable def oneMulEquivAscendingHNN {N : ℤ} (hN : N ≠ 0) :
    BaumslagSolitar 1 N ≃*
      HNNExtension.Ascending (Multiplicative ℤ) (zpowMonoidHom N) (zpowMonoidHom_injective hN) :=
  MonoidHom.toMulEquiv
    (lift (m := 1) (n := N)
      (HNNExtension.of (Multiplicative.ofAdd (1 : ℤ)))
      HNNExtension.t
      (by
        rw [zpow_one, HNNExtension.Ascending.conj_t_of, zpowMonoidHom_apply, map_zpow]))
    (HNNExtension.lift (zpowersHom (BaumslagSolitar 1 N) (a 1 N)) (t 1 N) fun u ↦ by
      simp only [HNNExtension.monoidHomEquivRange_apply, zpowMonoidHom_apply, map_zpow,
        zpowersHom_apply]
      have hconj : t 1 N * a 1 N * (t 1 N)⁻¹ = (a 1 N) ^ N := by
        simpa using conj_t_a_zpow 1 N
      have hpow : t 1 N * (a 1 N) ^ Multiplicative.toAdd (u : Multiplicative ℤ) * (t 1 N)⁻¹ =
          ((a 1 N) ^ Multiplicative.toAdd (u : Multiplicative ℤ)) ^ N := by
        have hc := map_zpow (MulAut.conj (t 1 N)).toMonoidHom (a 1 N)
          (Multiplicative.toAdd (u : Multiplicative ℤ))
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hc
        rw [hc, hconj, ← zpow_mul, ← zpow_mul, mul_comm]
      exact (eq_mul_inv_iff_mul_eq.mp hpow.symm).symm)
    (by
      ext
      · simp
      · simp)
    (HNNExtension.hom_ext
      (MonoidHom.ext_mint (by simp))
      (by simp))

/-- Forward evaluation of `BaumslagSolitar.oneMulEquivAscendingHNN` on `a 1 N`. -/
@[simp, grind =]
theorem oneMulEquivAscendingHNN_a {N : ℤ} (hN : N ≠ 0) :
    oneMulEquivAscendingHNN hN (a 1 N) = HNNExtension.of (Multiplicative.ofAdd 1) := by
  simp [oneMulEquivAscendingHNN]

/-- Forward evaluation of `BaumslagSolitar.oneMulEquivAscendingHNN` on `t 1 N`. -/
@[simp, grind =]
theorem oneMulEquivAscendingHNN_t {N : ℤ} (hN : N ≠ 0) :
    oneMulEquivAscendingHNN hN (t 1 N) = HNNExtension.t := by
  simp [oneMulEquivAscendingHNN]

/-- Inverse evaluation of `BaumslagSolitar.oneMulEquivAscendingHNN` on `HNNExtension.of u`. -/
@[simp, grind =]
theorem oneMulEquivAscendingHNN_symm_of {N : ℤ} (hN : N ≠ 0) (u : Multiplicative ℤ) :
    (oneMulEquivAscendingHNN hN).symm (HNNExtension.of u) =
      (a 1 N) ^ Multiplicative.toAdd u := by
  simp [oneMulEquivAscendingHNN]

/-- Inverse evaluation of `BaumslagSolitar.oneMulEquivAscendingHNN` on `HNNExtension.t`. -/
@[simp, grind =]
theorem oneMulEquivAscendingHNN_symm_t {N : ℤ} (hN : N ≠ 0) :
    (oneMulEquivAscendingHNN hN).symm HNNExtension.t = t 1 N := by
  simp [oneMulEquivAscendingHNN]

/-- Forward evaluation of `BaumslagSolitar.oneMulEquivAscendingHNN` on `(a 1 N) ^ k`. -/
theorem oneMulEquivAscendingHNN_a_zpow {N : ℤ} (hN : N ≠ 0) (k : ℤ) :
    oneMulEquivAscendingHNN hN ((a 1 N) ^ k) = HNNExtension.of (Multiplicative.ofAdd k) := by
  rw [map_zpow, oneMulEquivAscendingHNN_a, ← map_zpow, ofAdd_one_zpow_eq]

/-- `HNNExtension.Ascending.levelHom` composed with `oneMulEquivAscendingHNN hN` agrees with
`BaumslagSolitar.exponentHom 1 N`. -/
theorem levelHom_comp_oneMulEquivAscendingHNN {N : ℤ} (hN : N ≠ 0) :
    HNNExtension.Ascending.levelHom.comp (oneMulEquivAscendingHNN hN).toMonoidHom =
      exponentHom 1 N := by
  ext <;> simp

/-- Under `oneMulEquivAscendingHNN hN`, the ascending HNN level coincides with the integer
`t`-exponent `Multiplicative.toAdd (exponentHom 1 N x)`. -/
@[simp, grind =]
theorem level_oneMulEquivAscendingHNN {N : ℤ} (hN : N ≠ 0) (x : BaumslagSolitar 1 N) :
    HNNExtension.Ascending.level (oneMulEquivAscendingHNN hN x) =
      Multiplicative.toAdd (exponentHom 1 N x) := by
  rw [HNNExtension.Ascending.level_def]
  exact congrArg Multiplicative.toAdd
    (DFunLike.congr_fun (levelHom_comp_oneMulEquivAscendingHNN hN) x)

/-- For every nonzero integer `N ≠ 0`, integer powers of `a 1 N` inject `ℤ` into
`BaumslagSolitar 1 N`. -/
theorem injective_a_zpow {N : ℤ} (hN : N ≠ 0) :
    Function.Injective (fun k : ℤ ↦ (a 1 N) ^ k) := fun k₁ k₂ hk ↦ by
  have hmap := congrArg (oneMulEquivAscendingHNN hN) hk
  rw [oneMulEquivAscendingHNN_a_zpow, oneMulEquivAscendingHNN_a_zpow] at hmap
  exact Multiplicative.ofAdd.injective
    (HNNExtension.of_injective
      (φ := HNNExtension.monoidHomEquivRange (zpowMonoidHom N) (zpowMonoidHom_injective hN)) hmap)

/-- For every nonzero integer `N ≠ 0`, the base generator `a 1 N` is nontrivial. -/
theorem a_ne_one_of_ne_zero {N : ℤ} (hN : N ≠ 0) : a 1 N ≠ 1 := fun h1 ↦ by
  have h : (a 1 N) ^ (1 : ℤ) = (a 1 N) ^ (0 : ℤ) := by simpa using h1
  exact one_ne_zero (injective_a_zpow hN h)

/-- For nonzero `N : ℤ`, `a 1 N` commutes with `t 1 N` if and only if `N = 1`. -/
theorem commute_a_t_iff {N : ℤ} (hN : N ≠ 0) : Commute (a 1 N) (t 1 N) ↔ N = 1 := by
  constructor
  · intro hcomm
    have hconj : t 1 N * a 1 N * (t 1 N)⁻¹ = a 1 N := by
      rw [← hcomm.eq, mul_inv_cancel_right]
    have hpow : (a 1 N) ^ N = (a 1 N) ^ (1 : ℤ) := by
      simpa [hconj] using (conj_t_a_zpow 1 N).symm
    exact injective_a_zpow hN hpow
  · rintro rfl
    exact commute_a_t_one_one

/-- **Canonical normal form in `BaumslagSolitar 1 N`** (`N ≠ 0`): every element `x` admits a
unique triple `(j, k, i) : ℕ × ℤ × ℕ` satisfying `(N ∣ k → i = 0 ∨ j = 0)` and
`x = (t 1 N ^ j)⁻¹ * (a 1 N) ^ k * (t 1 N) ^ i`. -/
theorem exists_unique_normalForm {N : ℤ} (hN : N ≠ 0) (x : BaumslagSolitar 1 N) :
    ∃! p : ℕ × ℤ × ℕ,
      (N ∣ p.2.1 → p.2.2 = 0 ∨ p.1 = 0) ∧
        x = (t 1 N ^ p.1)⁻¹ * (a 1 N) ^ p.2.1 * (t 1 N) ^ p.2.2 := by
  let e := oneMulEquivAscendingHNN hN
  let w := HNNExtension.Ascending.normalFormEquiv (e x)
  refine ⟨(w.negExp, Multiplicative.toAdd w.base, w.posExp), ⟨?_, ?_⟩, ?_⟩
  · intro hdvd
    exact w.reduced ((mem_range_zpowMonoidHom_iff N w.base).mpr hdvd)
  · apply e.injective
    calc e x = w.eval (zpowMonoidHom_injective hN) :=
            (HNNExtension.Ascending.eval_normalFormEquiv (e x)).symm
      _ = (HNNExtension.t ^ w.negExp)⁻¹ * HNNExtension.of w.base * HNNExtension.t ^ w.posExp :=
            rfl
      _ = e ((t 1 N ^ w.negExp)⁻¹ * (a 1 N) ^ Multiplicative.toAdd w.base * t 1 N ^ w.posExp) := by
            simp [e, oneMulEquivAscendingHNN_a_zpow]
  · rintro ⟨j, k, i⟩ ⟨hred, hxeq⟩
    let w' : HNNExtension.Ascending.NormalForm (Multiplicative ℤ) (zpowMonoidHom N) :=
      { negExp := j
        base := Multiplicative.ofAdd k
        posExp := i
        reduced := fun hmem ↦ hred (by simpa using (mem_range_zpowMonoidHom_iff N _).mp hmem) }
    have heval : w'.eval (zpowMonoidHom_injective hN) = w.eval (zpowMonoidHom_injective hN) := by
      rw [HNNExtension.Ascending.eval_normalFormEquiv, hxeq]
      simp [w', e, HNNExtension.Ascending.NormalForm.eval_def, oneMulEquivAscendingHNN_a_zpow]
    have hww' : w' = w :=
      HNNExtension.Ascending.NormalForm.eval_injective (zpowMonoidHom_injective hN) heval
    refine Prod.ext (congrArg HNNExtension.Ascending.NormalForm.negExp hww') (Prod.ext ?_
      (congrArg HNNExtension.Ascending.NormalForm.posExp hww'))
    simpa [w'] using congrArg (fun u ↦ Multiplicative.toAdd u.base) hww'

/-! ### Nontriviality and sharpness witnesses in `BaumslagSolitar 1 2` -/

/-- Concrete nontriviality witness: `a 1 2 ≠ 1` in `BaumslagSolitar 1 2`. -/
theorem a_one_two_ne_one : a 1 2 ≠ 1 :=
  a_ne_one_of_ne_zero (by decide)

/-- Concrete nontriviality witness: `t 1 2 ≠ 1` in `BaumslagSolitar 1 2`. -/
theorem t_one_two_ne_one : t 1 2 ≠ 1 := fun h1 ↦ by
  have h : (t 1 2) ^ (1 : ℤ) = (t 1 2) ^ (0 : ℤ) := by simpa using h1
  exact one_ne_zero (injective_t_zpow 1 2 h)

/-- Concrete non-commutativity witness: `a 1 2` and `t 1 2` do not commute in
`BaumslagSolitar 1 2`. -/
theorem not_commute_a_t_one_two : ¬ Commute (a 1 2) (t 1 2) := by
  rw [commute_a_t_iff (by decide)]
  decide

/-- Concrete reduced normal form `(negExp = 1, base = ofAdd 1, posExp = 1)` in the ascending
HNN-extension model of `BaumslagSolitar 1 2`: both exponents are positive yet irreducible because
`2 ∤ 1`. -/
def oneTwoReducedNormalForm :
    HNNExtension.Ascending.NormalForm (Multiplicative ℤ) (zpowMonoidHom 2) where
  negExp := 1
  base := Multiplicative.ofAdd 1
  posExp := 1
  reduced := fun hmem ↦ by
    have hdvd : (2 : ℤ) ∣ 1 := by
      simpa using (mem_range_zpowMonoidHom_iff 2 (Multiplicative.ofAdd 1)).mp hmem
    omega

/-- The reduced normal form `(1, 1, 1)` evaluates to an element of level `0` outside the base
subgroup `HNNExtension.of.range` in the ascending HNN-extension for `N = 2`. -/
theorem oneTwoReducedNormalForm_eval_notMem_range :
    let h2 : Function.Injective (zpowMonoidHom 2) := zpowMonoidHom_injective (by decide)
    HNNExtension.Ascending.level (oneTwoReducedNormalForm.eval h2) = 0 ∧
      oneTwoReducedNormalForm.eval h2 ∉
        (HNNExtension.of : Multiplicative ℤ →*
          HNNExtension.Ascending (Multiplicative ℤ) (zpowMonoidHom 2) h2).range := by
  intro h2
  refine ⟨by simp [oneTwoReducedNormalForm], ?_⟩
  rintro ⟨u, hu⟩
  let w0 : HNNExtension.Ascending.NormalForm (Multiplicative ℤ) (zpowMonoidHom 2) :=
    ⟨0, u, 0, fun _ ↦ Or.inl rfl⟩
  have heq : w0.eval h2 = oneTwoReducedNormalForm.eval h2 := by
    simpa [w0, HNNExtension.Ascending.NormalForm.eval_def] using hu
  have hneg := congrArg HNNExtension.Ascending.NormalForm.negExp
    (HNNExtension.Ascending.NormalForm.eval_injective h2 heq)
  simp [w0, oneTwoReducedNormalForm] at hneg

/-- Sharpness of the reducedness condition in `HNNExtension.Ascending` for `N = 2`: the unreduced
triple `(1, 2, 1)` violates `reduced` and evaluates to the same element as `(0, 1, 0)`, whereas
`(1, 1, 1)` is reduced and distinct from every `HNNExtension.of u`. -/
theorem oneTwo_ascendingHNN_nonreduced_collision :
    let h2 : Function.Injective (zpowMonoidHom 2) := zpowMonoidHom_injective (by decide)
    (¬ (Multiplicative.ofAdd (2 : ℤ) ∈ (zpowMonoidHom 2).range → (1 : ℕ) = 0 ∨ (1 : ℕ) = 0)) ∧
      ((HNNExtension.t :
          HNNExtension.Ascending (Multiplicative ℤ) (zpowMonoidHom 2) h2) ^ 1)⁻¹ *
          HNNExtension.of (Multiplicative.ofAdd 2) * HNNExtension.t ^ 1 =
        (HNNExtension.t ^ 0)⁻¹ * HNNExtension.of (Multiplicative.ofAdd 1) * HNNExtension.t ^ 0 := by
  intro h2
  refine ⟨fun hred ↦ ?_, ?_⟩
  · have hmem : Multiplicative.ofAdd (2 : ℤ) ∈ (zpowMonoidHom 2).range :=
      (mem_range_zpowMonoidHom_iff 2 (Multiplicative.ofAdd 2)).mpr (dvd_refl 2)
    rcases hred hmem with h0 | h0 <;> exact one_ne_zero h0
  · have h2eq : zpowMonoidHom 2 (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 2 :=
      Multiplicative.toAdd.injective (by simp)
    simpa [h2eq] using
      HNNExtension.Ascending.t_inv_mul_of_apply_mul_t (hψ := h2) (Multiplicative.ofAdd 1)

/-- Sharpness of the reducedness condition in `BaumslagSolitar 1 2`: the triple `(1, 1, 1)` is
reduced and yields an element outside `⟨a 1 2⟩`, whereas the non-reduced triple `(1, 2, 1)`
collides with `(0, 1, 0)` (both evaluate to `a 1 2`). -/
theorem oneTwo_nonreduced_collision :
    (¬ ((2 : ℤ) ∣ 2 → (1 : ℕ) = 0 ∨ (1 : ℕ) = 0)) ∧
      ((t 1 2 ^ 1)⁻¹ * (a 1 2) ^ (2 : ℤ) * (t 1 2) ^ 1 =
        (t 1 2 ^ 0)⁻¹ * (a 1 2) ^ (1 : ℤ) * (t 1 2) ^ 0) ∧
      (∀ k : ℤ, (t 1 2 ^ 1)⁻¹ * (a 1 2) ^ (1 : ℤ) * (t 1 2) ^ 1 ≠ (a 1 2) ^ k) := by
  refine ⟨fun hred ↦ ?_, ?_, ?_⟩
  · rcases hred (dvd_refl 2) with h0 | h0 <;> exact one_ne_zero h0
  · simpa using conj_t_inv_a_zpow 1 2
  · intro k hk
    have hmap := congrArg (oneMulEquivAscendingHNN (by decide : (2 : ℤ) ≠ 0)) hk
    have hnot := oneTwoReducedNormalForm_eval_notMem_range.2
    apply hnot
    refine ⟨Multiplicative.ofAdd k, ?_⟩
    simpa [oneTwoReducedNormalForm, HNNExtension.Ascending.NormalForm.eval_def,
      oneMulEquivAscendingHNN_a_zpow] using hmap.symm

end BaumslagSolitar

end

