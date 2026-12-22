module

public import Mathlib.RingTheory.Depth.Basic

import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import TauCeti.Algebra.Homology.Ext.Coproduct
import TauCeti.Algebra.Homology.Ext.Projective.Resolution
import TauCeti.RingTheory.Depth.Basic

/-!
# Sharp Depth Lemma Equalities, Retracts, Products, and Direct Sums

This module establishes Kaplansky's sharp three-term depth equalities across short exact sequences
and exact infimum formulas for retracts, binary products, arbitrary indexed products, and arbitrary
direct sums, extending `Mathlib.RingTheory.Depth.Basic` and `TauCeti.RingTheory.Depth.Basic`:

- **Kaplansky's sharp three-term depth equalities**: whenever strict inequality or non-cancellation
  occurs in the covariant or contravariant `Ext` depth inequalities for a short exact sequence
  `0 → X₁ → X₂ → X₃ → 0`, the inequalities lock into exact equalities for `ModuleCat.depth`,
  `Ideal.depth`, and `IsLocalRing.depth` (including cross-universe linear-map sequences).
- **Retracts, products, and direct sums**: monotonicity of depth under categorical and linear
  retracts in either slot; infimum formulas for binary products, arbitrary indexed products in the
  second slot, arbitrary direct sums in the first slot, and—over a Noetherian ring—arbitrary
  direct sums of (not necessarily finitely generated) modules in the second slot against any
  finitely generated test module, ideal, or maximal ideal.
- **Concrete arithmetic witnesses**: self-contained `[Nontrivial]` grade and relative-depth
  evaluations over `ℤ` at `(2)` on `ℤ`, `ℤ ⧸ (2)`, `ℤ × (ℤ ⧸ (2))`, `ℕ → ℤ`, and `⨁ _ : ℕ, ℤ`.

## Main declarations

- `ModuleCat.depth_fst_eq_succ_of_lt_right`, `ModuleCat.depth_fst_eq_succ_of_fst_lt_right`,
  `ModuleCat.one_le_depth_fst_of_lt_right`, `ModuleCat.depth_trd_eq_pred_of_lt_right`,
  `ModuleCat.depth_snd_eq_inf_of_ne_add_one_right`, `ModuleCat.depth_snd_eq_fst_of_lt_right`,
  `ModuleCat.depth_snd_eq_trd_of_add_one_lt_right`, `ModuleCat.depth_snd_eq_fst_of_eq_right`:
  covariant Kaplansky sharp depth equalities for short exact sequences in `ModuleCat`.
- `ModuleCat.depth_trd_eq_succ_of_lt_left`, `ModuleCat.depth_trd_eq_succ_of_trd_lt_left`,
  `ModuleCat.one_le_depth_trd_of_lt_left`, `ModuleCat.depth_fst_eq_pred_of_lt_left`,
  `ModuleCat.depth_snd_eq_inf_of_ne_add_one_left`: contravariant dual sharp depth equalities.
- `Ideal.depth_fst_eq_succ_of_lt_of_exact`, `Ideal.depth_fst_eq_succ_of_fst_lt_of_exact`,
  `Ideal.depth_trd_eq_pred_of_lt_of_exact`, `Ideal.depth_snd_eq_inf_of_ne_add_one_of_exact`,
  `IsLocalRing.depth_fst_eq_succ_of_lt_of_exact`,
  `IsLocalRing.depth_fst_eq_succ_of_fst_lt_of_exact`,
  `IsLocalRing.depth_trd_eq_pred_of_lt_of_exact`,
  `IsLocalRing.depth_snd_eq_inf_of_ne_add_one_of_exact`: cross-universe linear-map sharp equalities.
- `CategoryTheory.Retract.depth_le_right`, `CategoryTheory.Retract.depth_le_left`,
  `Ideal.depth_le_of_retract`, `IsLocalRing.depth_le_of_retract`: retract monotonicity of depth.
- `ModuleCat.depth_prod_right`, `ModuleCat.depth_prod_left`, `Ideal.depth_prod`,
  `ModuleCat.depth_pi_right`, `Ideal.depth_pi`, `IsLocalRing.depth_pi`,
  `ModuleCat.depth_directSum_left`, `ModuleCat.depth_directSum_right`, `Ideal.depth_directSum`,
  `IsLocalRing.depth_directSum`: depth of binary products, arbitrary products, and direct sums.
- `Int.depth_span_two_quotient`, `Int.depth_span_two_self`, `Int.depth_span_two_prod_quotient`,
  `Int.depth_span_two_pi_nat`, `Int.depth_span_two_directSum_nat`,
  `Int.depth_directSum_quotient_span_two_left`: concrete `[Nontrivial]` witnesses over `ℤ`.
-/

public section

universe u v w t

open CategoryTheory Limits Abelian DirectSum IsLocalRing Pointwise

/-! ### Order-theoretic helpers in `ℕ∞` for three-term depth systems -/

section ENatHelpers

private lemma enat_eq_succ_of_lt_snd {d₁ d₂ d₃ : ℕ∞}
    (h₁ : d₂ ⊓ (d₃ + 1) ≤ d₁) (h₃ : d₂ ⊓ (d₁ - 1) ≤ d₃) (hlt : d₃ < d₂) :
    d₁ = d₃ + 1 := by
  have hle₁ : d₃ + 1 ≤ d₁ := (le_inf (Order.add_one_le_of_lt hlt) le_rfl).trans h₁
  have hsub : d₁ - 1 ≤ d₃ := by
    rcases le_total d₂ (d₁ - 1) with h | h
    · exact absurd ((inf_of_le_left h ▸ h₃).trans_lt hlt) (lt_irrefl d₂)
    · exact inf_of_le_right h ▸ h₃
  exact le_antisymm (tsub_le_iff_right.1 hsub) hle₁

private lemma enat_eq_succ_of_fst_lt_snd {d₁ d₂ d₃ : ℕ∞}
    (h₁ : d₂ ⊓ (d₃ + 1) ≤ d₁) (h₃ : d₂ ⊓ (d₁ - 1) ≤ d₃) (hlt : d₁ < d₂) :
    d₁ = d₃ + 1 := by
  have hle₁ : d₃ + 1 ≤ d₁ := by
    rcases le_total d₂ (d₃ + 1) with h | h
    · exact absurd ((inf_of_le_left h ▸ h₁).trans_lt hlt) (lt_irrefl d₂)
    · exact inf_of_le_right h ▸ h₁
  have hsub : d₁ - 1 ≤ d₃ := (le_inf (tsub_le_self.trans hlt.le) le_rfl).trans h₃
  exact le_antisymm (tsub_le_iff_right.1 hsub) hle₁

private lemma enat_eq_pred_of_fst_lt_snd {d₁ d₂ d₃ : ℕ∞}
    (h₁ : d₂ ⊓ (d₃ + 1) ≤ d₁) (h₃ : d₂ ⊓ (d₁ - 1) ≤ d₃) (hlt : d₁ < d₂) :
    d₃ = d₁ - 1 := by
  have heq := enat_eq_succ_of_fst_lt_snd h₁ h₃ hlt
  cases d₃ with
  | top => exact absurd (by simp [heq]) hlt.ne_top
  | coe n₃ => rw [heq]; norm_cast

private lemma enat_snd_eq_inf_of_ne_succ {d₁ d₂ d₃ : ℕ∞}
    (h₂ : d₁ ⊓ d₃ ≤ d₂) (h₁ : d₂ ⊓ (d₃ + 1) ≤ d₁) (h₃ : d₂ ⊓ (d₁ - 1) ≤ d₃)
    (hne : d₁ ≠ d₃ + 1) :
    d₂ = d₁ ⊓ d₃ := by
  refine le_antisymm ?_ h₂
  by_contra! hlt
  rcases le_or_gt d₁ d₃ with hle | hgt
  · exact hne (enat_eq_succ_of_fst_lt_snd h₁ h₃ ((inf_of_le_left hle) ▸ hlt))
  · exact hne (enat_eq_succ_of_lt_snd h₁ h₃ ((inf_of_le_right hgt.le) ▸ hlt))

end ENatHelpers

/-! ### Kaplansky's sharp three-term depth equalities -/

namespace ModuleCat

section SharpExact

variable {R : Type u} [CommRing R] [Small.{v} R]

/-- **Covariant sharp depth lemma (quotient strictly below middle).** For a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of `R`-modules, if `N.depth X₃ < N.depth X₂`, then
`N.depth X₁ = N.depth X₃ + 1`. -/
theorem depth_fst_eq_succ_of_lt_right (N : ModuleCat.{v} R)
    {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact) (hlt : N.depth S.X₃ < N.depth S.X₂) :
    N.depth S.X₁ = N.depth S.X₃ + 1 :=
  enat_eq_succ_of_lt_snd (depth_min_snd_trd_add_one_le_fst_right N S hS)
    (depth_min_snd_fst_sub_one_le_trd_right N S hS) hlt

/-- **Covariant sharp depth lemma (subobject strictly below middle).** For a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of `R`-modules, if `N.depth X₁ < N.depth X₂`, then
`N.depth X₁ = N.depth X₃ + 1`. -/
theorem depth_fst_eq_succ_of_fst_lt_right (N : ModuleCat.{v} R)
    {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact) (hlt : N.depth S.X₁ < N.depth S.X₂) :
    N.depth S.X₁ = N.depth S.X₃ + 1 :=
  enat_eq_succ_of_fst_lt_snd (depth_min_snd_trd_add_one_le_fst_right N S hS)
    (depth_min_snd_fst_sub_one_le_trd_right N S hS) hlt

/-- For a short exact sequence `0 → X₁ → X₂ → X₃ → 0`, if `N.depth X₁ < N.depth X₂`, then
`1 ≤ N.depth X₁`. -/
theorem one_le_depth_fst_of_lt_right (N : ModuleCat.{v} R)
    {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact) (hlt : N.depth S.X₁ < N.depth S.X₂) :
    1 ≤ N.depth S.X₁ := by
  rw [depth_fst_eq_succ_of_fst_lt_right N hS hlt]; exact le_add_self

/-- For a short exact sequence `0 → X₁ → X₂ → X₃ → 0`, if `N.depth X₁ < N.depth X₂`, then
`N.depth X₃ = N.depth X₁ - 1`. -/
theorem depth_trd_eq_pred_of_lt_right (N : ModuleCat.{v} R)
    {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact) (hlt : N.depth S.X₁ < N.depth S.X₂) :
    N.depth S.X₃ = N.depth S.X₁ - 1 :=
  enat_eq_pred_of_fst_lt_snd (depth_min_snd_trd_add_one_le_fst_right N S hS)
    (depth_min_snd_fst_sub_one_le_trd_right N S hS) hlt

/-- **Covariant sharp depth lemma (non-cancellation).** For a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of `R`-modules, if `N.depth X₁ ≠ N.depth X₃ + 1`, then
`N.depth X₂ = N.depth X₁ ⊓ N.depth X₃`. -/
theorem depth_snd_eq_inf_of_ne_add_one_right (N : ModuleCat.{v} R)
    {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
    (hne : N.depth S.X₁ ≠ N.depth S.X₃ + 1) :
    N.depth S.X₂ = N.depth S.X₁ ⊓ N.depth S.X₃ :=
  enat_snd_eq_inf_of_ne_succ (depth_min_fst_trd_le_snd_right N S hS)
    (depth_min_snd_trd_add_one_le_fst_right N S hS)
    (depth_min_snd_fst_sub_one_le_trd_right N S hS) hne

/-- If `N.depth X₁ < N.depth X₃` in a short exact sequence `0 → X₁ → X₂ → X₃ → 0`, then
`N.depth X₂ = N.depth X₁`. -/
theorem depth_snd_eq_fst_of_lt_right (N : ModuleCat.{v} R)
    {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact) (hlt : N.depth S.X₁ < N.depth S.X₃) :
    N.depth S.X₂ = N.depth S.X₁ := by
  rw [depth_snd_eq_inf_of_ne_add_one_right N hS (hlt.trans_le le_self_add).ne,
    inf_of_le_left hlt.le]

/-- If `N.depth X₃ + 1 < N.depth X₁` in a short exact sequence `0 → X₁ → X₂ → X₃ → 0`, then
`N.depth X₂ = N.depth X₃`. -/
theorem depth_snd_eq_trd_of_add_one_lt_right (N : ModuleCat.{v} R)
    {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
    (hlt : N.depth S.X₃ + 1 < N.depth S.X₁) :
    N.depth S.X₂ = N.depth S.X₃ := by
  rw [depth_snd_eq_inf_of_ne_add_one_right N hS hlt.ne',
    inf_of_le_right (le_self_add.trans hlt.le)]

/-- If `N.depth X₁ = N.depth X₃` in a short exact sequence `0 → X₁ → X₂ → X₃ → 0` (including the
infinite-depth boundary case as well as `N.depth X₁ = N.depth X₃ < ⊤`), then
`N.depth X₂ = N.depth X₁`. -/
theorem depth_snd_eq_fst_of_eq_right (N : ModuleCat.{v} R)
    {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact) (heq : N.depth S.X₁ = N.depth S.X₃) :
    N.depth S.X₂ = N.depth S.X₁ := by
  cases hd : N.depth S.X₁ with
  | top => exact top_unique (by simpa [← heq, hd] using depth_min_fst_trd_le_snd_right N S hS)
  | coe n =>
    have hne : N.depth S.X₁ ≠ N.depth S.X₃ + 1 := by rw [← heq, hd]; norm_cast; omega
    rw [depth_snd_eq_inf_of_ne_add_one_right N hS hne, ← heq, inf_idem, hd]

/-- **Contravariant sharp depth lemma (subobject strictly below middle).** For a short exact
sequence `0 → X₁ → X₂ → X₃ → 0` of `R`-modules, if `X₁.depth M < X₂.depth M`, then
`X₃.depth M = X₁.depth M + 1`. -/
theorem depth_trd_eq_succ_of_lt_left {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
    (M : ModuleCat.{v} R) (hlt : S.X₁.depth M < S.X₂.depth M) :
    S.X₃.depth M = S.X₁.depth M + 1 :=
  enat_eq_succ_of_lt_snd (depth_min_snd_fst_add_one_le_trd_left S hS M)
    (depth_min_snd_trd_sub_one_le_fst_left S hS M) hlt

/-- **Contravariant sharp depth lemma (quotient strictly below middle).** For a short exact
sequence `0 → X₁ → X₂ → X₃ → 0` of `R`-modules, if `X₃.depth M < X₂.depth M`, then
`X₃.depth M = X₁.depth M + 1`. -/
theorem depth_trd_eq_succ_of_trd_lt_left {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
    (M : ModuleCat.{v} R) (hlt : S.X₃.depth M < S.X₂.depth M) :
    S.X₃.depth M = S.X₁.depth M + 1 :=
  enat_eq_succ_of_fst_lt_snd (depth_min_snd_fst_add_one_le_trd_left S hS M)
    (depth_min_snd_trd_sub_one_le_fst_left S hS M) hlt

/-- For a short exact sequence `0 → X₁ → X₂ → X₃ → 0`, if `X₃.depth M < X₂.depth M`, then
`1 ≤ X₃.depth M`. -/
theorem one_le_depth_trd_of_lt_left {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
    (M : ModuleCat.{v} R) (hlt : S.X₃.depth M < S.X₂.depth M) :
    1 ≤ S.X₃.depth M := by
  rw [depth_trd_eq_succ_of_trd_lt_left hS M hlt]; exact le_add_self

/-- For a short exact sequence `0 → X₁ → X₂ → X₃ → 0`, if `X₃.depth M < X₂.depth M`, then
`X₁.depth M = X₃.depth M - 1`. -/
theorem depth_fst_eq_pred_of_lt_left {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)
    (M : ModuleCat.{v} R) (hlt : S.X₃.depth M < S.X₂.depth M) :
    S.X₁.depth M = S.X₃.depth M - 1 :=
  enat_eq_pred_of_fst_lt_snd (depth_min_snd_fst_add_one_le_trd_left S hS M)
    (depth_min_snd_trd_sub_one_le_fst_left S hS M) hlt

/-- **Contravariant sharp depth lemma (non-cancellation).** For a short exact sequence
`0 → X₁ → X₂ → X₃ → 0` of `R`-modules, if `X₃.depth M ≠ X₁.depth M + 1`, then
`X₂.depth M = X₁.depth M ⊓ X₃.depth M`. -/
theorem depth_snd_eq_inf_of_ne_add_one_left {S : ShortComplex (ModuleCat.{v} R)}
    (hS : S.ShortExact) (M : ModuleCat.{v} R) (hne : S.X₃.depth M ≠ S.X₁.depth M + 1) :
    S.X₂.depth M = S.X₁.depth M ⊓ S.X₃.depth M := by
  have h₂ : S.X₃.depth M ⊓ S.X₁.depth M ≤ S.X₂.depth M := by
    rw [inf_comm]; exact depth_min_fst_trd_le_snd_left S hS M
  rw [inf_comm]
  exact enat_snd_eq_inf_of_ne_succ h₂ (depth_min_snd_fst_add_one_le_trd_left S hS M)
    (depth_min_snd_trd_sub_one_le_fst_left S hS M) hne

end SharpExact

end ModuleCat

namespace Ideal

section SharpExact

variable {R : Type u} [CommRing R] (I : Ideal R)
  {M : Type v} {N : Type w} {Q : Type t}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup Q] [Module R Q] [Small.{v} R] [Small.{w} R] [Small.{t} R]

/-- For a short exact sequence `0 → M → N → Q → 0` of linear maps across arbitrary universes, if
`I.depth Q < I.depth N`, then `I.depth M = I.depth Q + 1`. -/
theorem depth_fst_eq_succ_of_lt_of_exact (first : M →ₗ[R] N) (second : N →ₗ[R] Q)
    (exactness : Function.Exact first second) (injective : Function.Injective first)
    (surjective : Function.Surjective second)
    (hlt : Ideal.depth.{t, u} I (ModuleCat.of R Q) < Ideal.depth.{w, u} I (ModuleCat.of R N)) :
    Ideal.depth.{v, u} I (ModuleCat.of R M) = Ideal.depth.{t, u} I (ModuleCat.of R Q) + 1 :=
  enat_eq_succ_of_lt_snd
    (depth_min_snd_trd_add_one_le_fst_of_exact (M := M) (N := N) (Q := Q) I
      first second exactness injective surjective)
    (depth_min_snd_fst_sub_one_le_trd_of_exact (M := M) (N := N) (Q := Q) I
      first second exactness injective surjective) hlt

/-- For a short exact sequence `0 → M → N → Q → 0` of linear maps across arbitrary universes, if
`I.depth M < I.depth N`, then `I.depth M = I.depth Q + 1`. -/
theorem depth_fst_eq_succ_of_fst_lt_of_exact (first : M →ₗ[R] N) (second : N →ₗ[R] Q)
    (exactness : Function.Exact first second) (injective : Function.Injective first)
    (surjective : Function.Surjective second)
    (hlt : Ideal.depth.{v, u} I (ModuleCat.of R M) < Ideal.depth.{w, u} I (ModuleCat.of R N)) :
    Ideal.depth.{v, u} I (ModuleCat.of R M) = Ideal.depth.{t, u} I (ModuleCat.of R Q) + 1 :=
  enat_eq_succ_of_fst_lt_snd
    (depth_min_snd_trd_add_one_le_fst_of_exact (M := M) (N := N) (Q := Q) I
      first second exactness injective surjective)
    (depth_min_snd_fst_sub_one_le_trd_of_exact (M := M) (N := N) (Q := Q) I
      first second exactness injective surjective) hlt

/-- For a short exact sequence `0 → M → N → Q → 0` of linear maps across arbitrary universes, if
`I.depth M < I.depth N`, then `I.depth Q = I.depth M - 1`. -/
theorem depth_trd_eq_pred_of_lt_of_exact (first : M →ₗ[R] N) (second : N →ₗ[R] Q)
    (exactness : Function.Exact first second) (injective : Function.Injective first)
    (surjective : Function.Surjective second)
    (hlt : Ideal.depth.{v, u} I (ModuleCat.of R M) < Ideal.depth.{w, u} I (ModuleCat.of R N)) :
    Ideal.depth.{t, u} I (ModuleCat.of R Q) = Ideal.depth.{v, u} I (ModuleCat.of R M) - 1 :=
  enat_eq_pred_of_fst_lt_snd
    (depth_min_snd_trd_add_one_le_fst_of_exact (M := M) (N := N) (Q := Q) I
      first second exactness injective surjective)
    (depth_min_snd_fst_sub_one_le_trd_of_exact (M := M) (N := N) (Q := Q) I
      first second exactness injective surjective) hlt

/-- For a short exact sequence `0 → M → N → Q → 0` of linear maps across arbitrary universes, if
`I.depth M ≠ I.depth Q + 1`, then `I.depth N = I.depth M ⊓ I.depth Q`. -/
theorem depth_snd_eq_inf_of_ne_add_one_of_exact (first : M →ₗ[R] N) (second : N →ₗ[R] Q)
    (exactness : Function.Exact first second) (injective : Function.Injective first)
    (surjective : Function.Surjective second)
    (hne : Ideal.depth.{v, u} I (ModuleCat.of R M) ≠
      Ideal.depth.{t, u} I (ModuleCat.of R Q) + 1) :
    Ideal.depth.{w, u} I (ModuleCat.of R N) =
      Ideal.depth.{v, u} I (ModuleCat.of R M) ⊓ Ideal.depth.{t, u} I (ModuleCat.of R Q) :=
  enat_snd_eq_inf_of_ne_succ
    (depth_min_fst_trd_le_snd_of_exact (M := M) (N := N) (Q := Q) I
      first second exactness injective surjective)
    (depth_min_snd_trd_add_one_le_fst_of_exact (M := M) (N := N) (Q := Q) I
      first second exactness injective surjective)
    (depth_min_snd_fst_sub_one_le_trd_of_exact (M := M) (N := N) (Q := Q) I
      first second exactness injective surjective) hne

end SharpExact

end Ideal

namespace IsLocalRing

section SharpExact

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {M : Type v} {N : Type w} {Q : Type t}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup Q] [Module R Q] [Small.{v} R] [Small.{w} R] [Small.{t} R]

/-- Local-ring form of `Ideal.depth_fst_eq_succ_of_lt_of_exact`. -/
theorem depth_fst_eq_succ_of_lt_of_exact (first : M →ₗ[R] N) (second : N →ₗ[R] Q)
    (exactness : Function.Exact first second) (injective : Function.Injective first)
    (surjective : Function.Surjective second)
    (hlt : IsLocalRing.depth.{t, u} (ModuleCat.of R Q) <
      IsLocalRing.depth.{w, u} (ModuleCat.of R N)) :
    IsLocalRing.depth.{v, u} (ModuleCat.of R M) =
      IsLocalRing.depth.{t, u} (ModuleCat.of R Q) + 1 :=
  Ideal.depth_fst_eq_succ_of_lt_of_exact
    (M := M) (N := N) (Q := Q) (maximalIdeal R) first second exactness injective surjective hlt

/-- Local-ring form of `Ideal.depth_fst_eq_succ_of_fst_lt_of_exact`. -/
theorem depth_fst_eq_succ_of_fst_lt_of_exact (first : M →ₗ[R] N) (second : N →ₗ[R] Q)
    (exactness : Function.Exact first second) (injective : Function.Injective first)
    (surjective : Function.Surjective second)
    (hlt : IsLocalRing.depth.{v, u} (ModuleCat.of R M) <
      IsLocalRing.depth.{w, u} (ModuleCat.of R N)) :
    IsLocalRing.depth.{v, u} (ModuleCat.of R M) =
      IsLocalRing.depth.{t, u} (ModuleCat.of R Q) + 1 :=
  Ideal.depth_fst_eq_succ_of_fst_lt_of_exact
    (M := M) (N := N) (Q := Q) (maximalIdeal R) first second exactness injective surjective hlt

/-- Local-ring form of `Ideal.depth_trd_eq_pred_of_lt_of_exact`. -/
theorem depth_trd_eq_pred_of_lt_of_exact (first : M →ₗ[R] N) (second : N →ₗ[R] Q)
    (exactness : Function.Exact first second) (injective : Function.Injective first)
    (surjective : Function.Surjective second)
    (hlt : IsLocalRing.depth.{v, u} (ModuleCat.of R M) <
      IsLocalRing.depth.{w, u} (ModuleCat.of R N)) :
    IsLocalRing.depth.{t, u} (ModuleCat.of R Q) =
      IsLocalRing.depth.{v, u} (ModuleCat.of R M) - 1 :=
  Ideal.depth_trd_eq_pred_of_lt_of_exact
    (M := M) (N := N) (Q := Q) (maximalIdeal R) first second exactness injective surjective hlt

/-- Local-ring form of `Ideal.depth_snd_eq_inf_of_ne_add_one_of_exact`. -/
theorem depth_snd_eq_inf_of_ne_add_one_of_exact (first : M →ₗ[R] N) (second : N →ₗ[R] Q)
    (exactness : Function.Exact first second) (injective : Function.Injective first)
    (surjective : Function.Surjective second)
    (hne : IsLocalRing.depth.{v, u} (ModuleCat.of R M) ≠
      IsLocalRing.depth.{t, u} (ModuleCat.of R Q) + 1) :
    IsLocalRing.depth.{w, u} (ModuleCat.of R N) =
      IsLocalRing.depth.{v, u} (ModuleCat.of R M) ⊓ IsLocalRing.depth.{t, u} (ModuleCat.of R Q) :=
  Ideal.depth_snd_eq_inf_of_ne_add_one_of_exact
    (M := M) (N := N) (Q := Q) (maximalIdeal R) first second exactness injective surjective hne

end SharpExact

end IsLocalRing

/-! ### Retracts, arbitrary products, and direct sums -/

namespace CategoryTheory.Retract

variable {R : Type u} [CommRing R] [Small.{v} R]

/-- If `M₁` is a retract of `M₂` in `ModuleCat R`, then `N.depth M₂ ≤ N.depth M₁` for every
`R`-module `N`. -/
theorem depth_le_right {M₁ M₂ : ModuleCat.{v} R} (h : Retract M₁ M₂) (N : ModuleCat.{v} R) :
    N.depth M₂ ≤ N.depth M₁ := by
  refine sSup_le_sSup fun n hn i hi ↦ ?_
  have := hn i hi
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hcomp : (x.comp (Ext.mk₀ h.i) (add_zero i)).comp (Ext.mk₀ h.r) (add_zero i) = x := by
    simp [h.retract]
  rw [← hcomp, Subsingleton.elim (x.comp (Ext.mk₀ h.i) (add_zero i)) 0, Ext.zero_comp]

/-- If `N₁` is a retract of `N₂` in `ModuleCat R`, then `N₂.depth M ≤ N₁.depth M` for every
`R`-module `M`. -/
theorem depth_le_left {N₁ N₂ : ModuleCat.{v} R} (h : Retract N₁ N₂) (M : ModuleCat.{v} R) :
    N₂.depth M ≤ N₁.depth M := by
  refine sSup_le_sSup fun n hn i hi ↦ ?_
  have := hn i hi
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hcomp : (Ext.mk₀ h.i).comp ((Ext.mk₀ h.r).comp x (zero_add i)) (zero_add i) = x := by
    simp [h.retract]
  rw [← hcomp, Subsingleton.elim ((Ext.mk₀ h.r).comp x (zero_add i)) 0, Ext.comp_zero]

end CategoryTheory.Retract

namespace Ideal

variable {R : Type u} [CommRing R] (I : Ideal R)
  {M₁ : Type v} {M₂ : Type w} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [Small.{v} R] [Small.{w} R]

/-- If `M₁` is an `R`-linear retract of `M₂` (across possibly distinct universes), then
`I.depth M₂ ≤ I.depth M₁`. -/
theorem depth_le_of_retract (iota : M₁ →ₗ[R] M₂) (retraction : M₂ →ₗ[R] M₁)
    (h : retraction.comp iota = LinearMap.id) :
    Ideal.depth.{w, u} I (ModuleCat.of R M₂) ≤ Ideal.depth.{v, u} I (ModuleCat.of R M₁) := by
  have : Small.{max v w} R := small_lift R
  let e₁ : ULift.{max v w} M₁ ≃ₗ[R] M₁ := ULift.moduleEquiv
  let e₂ : ULift.{max v w} M₂ ≃ₗ[R] M₂ := ULift.moduleEquiv
  let r : Retract (ModuleCat.of R (ULift.{max v w} M₁)) (ModuleCat.of R (ULift.{max v w} M₂)) :=
    { i := ModuleCat.ofHom (e₂.symm.toLinearMap ∘ₗ iota ∘ₗ e₁.toLinearMap)
      r := ModuleCat.ofHom (e₁.symm.toLinearMap ∘ₗ retraction ∘ₗ e₂.toLinearMap)
      retract := by ext x; simpa using congrArg e₁.symm (LinearMap.congr_fun h (e₁ x)) }
  rw [← Ideal.depth_eq_of_linearEquiv I e₂, ← Ideal.depth_eq_of_linearEquiv I e₁]
  exact r.depth_le_right _

end Ideal

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]
  {M₁ : Type v} {M₂ : Type w} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [Small.{v} R] [Small.{w} R]

/-- Local-ring form of `Ideal.depth_le_of_retract`: if `M₁` is an `R`-linear retract of `M₂`, then
`depth M₂ ≤ depth M₁`. -/
theorem depth_le_of_retract (iota : M₁ →ₗ[R] M₂) (retraction : M₂ →ₗ[R] M₁)
    (h : retraction.comp iota = LinearMap.id) :
    IsLocalRing.depth.{w, u} (ModuleCat.of R M₂) ≤
      IsLocalRing.depth.{v, u} (ModuleCat.of R M₁) :=
  Ideal.depth_le_of_retract (M₁ := M₁) (M₂ := M₂) (maximalIdeal R) iota retraction h

end IsLocalRing

namespace ModuleCat

section ProductsAndDirectSums

variable {R : Type u} [CommRing R] [Small.{v} R]

private lemma le_depth_iff {n : ℕ∞} {N M : ModuleCat.{v} R} :
    n ≤ N.depth M ↔ ∀ i : ℕ, (i : ℕ∞) < n → Subsingleton (Ext N M i) :=
  ⟨fun hn _ hi ↦ subsingleton_ext_of_lt_depth (hi.trans_le hn), fun hn ↦ le_sSup hn⟩

private lemma depth_eq_iInf_of_subsingleton_ext_iff {N M : ModuleCat.{v} R} {ι : Type*}
    {N' M' : ι → ModuleCat.{v} R}
    (h : ∀ i : ℕ, Subsingleton (Ext N M i) ↔ ∀ j : ι, Subsingleton (Ext (N' j) (M' j) i)) :
    N.depth M = ⨅ j : ι, (N' j).depth (M' j) :=
  eq_of_forall_le_iff fun n ↦ by
    simp only [le_depth_iff, le_iInf_iff, h]
    exact ⟨fun H j i hi ↦ H i hi j, fun H i hi j ↦ H j i hi⟩

/-- The depth of a binary product of `R`-modules in the second argument is the minimum of their
depths. -/
@[simp]
theorem depth_prod_right (N : ModuleCat.{v} R) (M₁ M₂ : Type v)
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] :
    N.depth (ModuleCat.of R (M₁ × M₂)) =
      N.depth (ModuleCat.of R M₁) ⊓ N.depth (ModuleCat.of R M₂) := by
  let S₁ : ShortComplex (ModuleCat.{v} R) :=
    ShortComplex.mk (ofHom (LinearMap.inl R M₁ M₂)) (ofHom (LinearMap.snd R M₁ M₂)) (by ext; simp)
  have hS₁ : S₁.ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
        Function.Exact.inl_snd
      mono_f := (ModuleCat.mono_iff_injective _).2 LinearMap.inl_injective
      epi_g := (ModuleCat.epi_iff_surjective _).2 LinearMap.snd_surjective }
  let r₁ : Retract (ModuleCat.of R M₁) (ModuleCat.of R (M₁ × M₂)) :=
    { i := ofHom (LinearMap.inl R M₁ M₂), r := ofHom (LinearMap.fst R M₁ M₂) }
  let r₂ : Retract (ModuleCat.of R M₂) (ModuleCat.of R (M₁ × M₂)) :=
    { i := ofHom (LinearMap.inr R M₁ M₂), r := ofHom (LinearMap.snd R M₁ M₂) }
  exact le_antisymm (le_inf (r₁.depth_le_right N) (r₂.depth_le_right N))
    (depth_min_fst_trd_le_snd_right N S₁ hS₁)

/-- The depth of a binary product of `R`-modules in the first argument is the minimum of their
depths. -/
@[simp]
theorem depth_prod_left (N₁ N₂ : Type v)
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂] (M : ModuleCat.{v} R) :
    (ModuleCat.of R (N₁ × N₂)).depth M =
      (ModuleCat.of R N₁).depth M ⊓ (ModuleCat.of R N₂).depth M := by
  let S₁ : ShortComplex (ModuleCat.{v} R) :=
    ShortComplex.mk (ofHom (LinearMap.inl R N₁ N₂)) (ofHom (LinearMap.snd R N₁ N₂)) (by ext; simp)
  have hS₁ : S₁.ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
        Function.Exact.inl_snd
      mono_f := (ModuleCat.mono_iff_injective _).2 LinearMap.inl_injective
      epi_g := (ModuleCat.epi_iff_surjective _).2 LinearMap.snd_surjective }
  let r₁ : Retract (ModuleCat.of R N₁) (ModuleCat.of R (N₁ × N₂)) :=
    { i := ofHom (LinearMap.inl R N₁ N₂), r := ofHom (LinearMap.fst R N₁ N₂) }
  let r₂ : Retract (ModuleCat.of R N₂) (ModuleCat.of R (N₁ × N₂)) :=
    { i := ofHom (LinearMap.inr R N₁ N₂), r := ofHom (LinearMap.snd R N₁ N₂) }
  exact le_antisymm (le_inf (r₁.depth_le_left M) (r₂.depth_le_left M))
    (depth_min_fst_trd_le_snd_left S₁ hS₁ M)

/-- **Depth of an arbitrary product in the second slot.** For any index type `ι` (possibly infinite
or empty) and any family `M : ι → Type v` of `R`-modules, `N.depth (∀ j, M j)` equals the infimum
`⨅ j, N.depth (M j)`. -/
@[simp]
theorem depth_pi_right (N : ModuleCat.{v} R) {ι : Type v} (M : ι → Type v)
    [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)] :
    N.depth (ModuleCat.of R (∀ j : ι, M j)) = ⨅ j : ι, N.depth (ModuleCat.of R (M j)) := by
  classical
  let P : ProjectiveResolution N := projectiveResolution N
  have hsingle_proj (j : ι) :
      ofHom (LinearMap.single R M j) ≫ ofHom (LinearMap.proj j) = 𝟙 (ModuleCat.of R (M j)) := by
    ext x; simp
  refine depth_eq_iInf_of_subsingleton_ext_iff fun i ↦ ?_
  cases i with
  | zero =>
    simp only [P.subsingleton_ext_zero_iff]
    refine ⟨fun h j f₀ hf₀ ↦ ?_, fun h f hf ↦ ?_⟩
    · have hf0 := h (f₀ ≫ ofHom (LinearMap.single R M j))
        (by rw [← Category.assoc, hf₀, zero_comp])
      simpa [Category.assoc, hsingle_proj] using hf0 =≫ ofHom (LinearMap.proj j)
    · have hj (j : ι) : f ≫ ofHom (LinearMap.proj j) = 0 :=
        h j _ (by rw [← Category.assoc, hf, zero_comp])
      ext x j; exact congrArg (fun φ ↦ φ.hom x) (hj j)
  | succ n =>
    simp only [P.subsingleton_ext_succ_iff]
    refine ⟨fun h j f₀ hf₀ ↦ ?_, fun h f hf ↦ ?_⟩
    · obtain ⟨g, hg⟩ := h (f₀ ≫ ofHom (LinearMap.single R M j))
        (by rw [← Category.assoc, hf₀, zero_comp])
      exact ⟨g ≫ ofHom (LinearMap.proj j),
        by rw [← Category.assoc, hg, Category.assoc, hsingle_proj, Category.comp_id]⟩
    · choose g hg using fun j ↦ h j (f ≫ ofHom (LinearMap.proj j))
        (by rw [← Category.assoc, hf, zero_comp])
      refine ⟨ofHom (LinearMap.pi fun j ↦ (g j).hom), ?_⟩
      ext x j; exact congrArg (fun φ ↦ φ.hom x) (hg j)

/-- **Depth of an arbitrary direct sum in the first slot.** For any index type `ι` (with no
decidability or finiteness hypothesis) and any family `N : ι → Type v` of `R`-modules,
`(⨁ j, N j).depth M` equals the infimum `⨅ j, (N j).depth M`. -/
@[simp]
theorem depth_directSum_left {ι : Type v} (N : ι → Type v)
    [∀ j, AddCommGroup (N j)] [∀ j, Module R (N j)] (M : ModuleCat.{v} R) :
    (ModuleCat.of R (⨁ j : ι, N j)).depth M = ⨅ j : ι, (ModuleCat.of R (N j)).depth M := by
  classical
  let Z : ι → ModuleCat.{v} R := fun j ↦ ModuleCat.of R (N j)
  let hc := ModuleCat.coproductCoconeIsColimit Z
  refine depth_eq_iInf_of_subsingleton_ext_iff fun i ↦ ?_
  refine (Ext.coproductAddEquiv hc M i).subsingleton_congr.trans
    ⟨fun h j ↦ ⟨fun a b ↦ by
        let f₁ := Function.update (0 : ∀ k, Ext (ModuleCat.of R (N k)) M i) j a
        let f₂ := Function.update (0 : ∀ k, Ext (ModuleCat.of R (N k)) M i) j b
        simpa [f₁, f₂] using congr_fun (@Subsingleton.elim _ h f₁ f₂) j⟩,
      fun h ↦ ⟨fun a b ↦ funext fun j ↦ @Subsingleton.elim _ (h j) (a j) (b j)⟩⟩

/-- **Depth of an arbitrary direct sum in the second slot against a finite module over a Noetherian
ring.** Over a Noetherian commutative ring `R`, for any finitely generated `R`-module `N`, any
index type `ι`, and any family `M : ι → Type v` of (not necessarily finitely generated) `R`-modules,
`N.depth (⨁ j, M j)` equals `⨅ j, N.depth (M j)`. -/
@[simp]
theorem depth_directSum_right [IsNoetherianRing R] (N : ModuleCat.{v} R) [Module.Finite R N]
    {ι : Type v} (M : ι → Type v) [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)] :
    N.depth (ModuleCat.of R (⨁ j : ι, M j)) = ⨅ j : ι, N.depth (ModuleCat.of R (M j)) := by
  classical
  refine le_antisymm ?_ ?_
  · refine le_iInf fun j ↦ ?_
    let r : Retract (ModuleCat.of R (M j)) (ModuleCat.of R (⨁ k : ι, M k)) :=
      { i := ofHom (DirectSum.lof R ι M j)
        r := ofHom (DirectSum.component R ι M j)
        retract := by ext x; simp }
    exact r.depth_le_right N
  · have hExt : ∀ (i : ℕ) (X : ModuleCat.{v} R) [Module.Finite R X],
        (∀ j : ι, Subsingleton (Ext X (ModuleCat.of R (M j)) i)) →
          Subsingleton (Ext X (ModuleCat.of R (⨁ j : ι, M j)) i) := by
      intro i
      induction i with
      | zero =>
        intro X _ h
        rw [Ext.homEquiv₀.subsingleton_congr]
        refine subsingleton_of_forall_eq 0 fun f ↦ ?_
        ext x : 2
        refine DirectSum.ext_component R fun j ↦ ?_
        have hj : Subsingleton (X ⟶ ModuleCat.of R (M j)) :=
          Ext.homEquiv₀.subsingleton_congr.1 (h j)
        have hcomp : f ≫ ofHom (DirectSum.component R ι M j) = 0 := Subsingleton.elim _ _
        simpa [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero,
          LinearMap.comp_apply] using congrArg (fun φ ↦ φ.hom x) hcomp
      | succ i ih =>
        intro X _ h
        obtain ⟨P, _, _, _, _, g, hg⟩ := Module.exists_finite_presentation R X
        let K := LinearMap.ker g
        have : Module.Finite R K := Module.IsNoetherian.finite R K
        have : Projective (g.shortComplexKer.X₂) :=
          ModuleCat.projective_of_categoryTheory_projective g.shortComplexKer.X₂
        have hS := LinearMap.shortExact_shortComplexKer hg
        cases i with
        | zero =>
          refine subsingleton_of_forall_eq 0 (hS.ext_eq_zero_of_exists_f_comp_eq fun φ ↦ ?_)
          obtain ⟨r, u, hu⟩ := Submodule.fg_iff_exists_fin_generating_family.1
            (Module.Finite.fg_top (R := R) (M := K))
          let s : Finset ι := Finset.univ.biUnion fun a : Fin r ↦ (φ.hom (u a)).support
          have hsupp : ∀ z : K, ∀ j ∉ s, DirectSum.component R ι M j (φ.hom z) = 0 := by
            intro z j hj
            have hz : z ∈ Submodule.span R (Set.range u) := hu ▸ Submodule.mem_top
            refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
              (fun x y _ _ hx hy ↦ by simp [hx, hy]) (fun c x _ hx ↦ by simp [hx]) hz
            obtain ⟨a, rfl⟩ := hy
            exact DFinsupp.notMem_support_iff.1 fun hmem ↦
              hj (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, hmem⟩)
          choose ψ hψ using fun j ↦ hS.exists_f_comp_eq_of_ext_eq_zero
            (fun e ↦ @Subsingleton.elim _ (h j) e 0) (φ ≫ ofHom (DirectSum.component R ι M j))
          refine ⟨ofHom (∑ j ∈ s, DirectSum.lof R ι M j ∘ₗ (ψ j).hom), ?_⟩
          ext z : 2
          refine DirectSum.ext_component R fun j₀ ↦ ?_
          change DirectSum.component R ι M j₀
            ((∑ j ∈ s, DirectSum.lof R ι M j ∘ₗ (ψ j).hom) (g.shortComplexKer.f.hom z)) =
            DirectSum.component R ι M j₀ (φ.hom z)
          simp only [LinearMap.sum_apply, map_sum, LinearMap.comp_apply]
          by_cases hj₀ : j₀ ∈ s
          · rw [Finset.sum_eq_single j₀]
            · rw [DirectSum.component.lof_self]; exact congrArg (fun η ↦ η.hom z) (hψ j₀)
            · intro j _ hne; simp [DirectSum.component.of, hne]
            · exact fun hnot ↦ absurd hj₀ hnot
          · rw [Finset.sum_eq_zero, hsupp z j₀ hj₀]
            intro j hj
            have hne : j ≠ j₀ := fun heq ↦ hj₀ (heq ▸ hj)
            simp [DirectSum.component.of, hne]
        | succ k =>
          have hbij (Z : ModuleCat.{v} R) :
              Subsingleton (Ext (ModuleCat.of R K) Z (k + 1)) ↔
                Subsingleton (Ext X Z (k + 2)) := by
            have h12 : 1 + (k + 1) = k + 2 := Nat.add_comm 1 (k + 1)
            have hbij_map : Function.Bijective (hS.extClass.precomp Z h12) := by
              refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun w ↦ ?_⟩
              · obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Z x h12 hx
                rw [Ext.eq_zero_of_projective y, Ext.comp_zero]
              · exact Ext.contravariant_sequence_exact₃ hS Z w
                  (Ext.eq_zero_of_projective _) h12
            exact (Equiv.ofBijective _ hbij_map).subsingleton_congr
          exact (hbij _).1 (ih (ModuleCat.of R K) fun j ↦ (hbij _).2 (h j))
    rw [le_depth_iff]
    intro i hi
    exact hExt i N fun j ↦ subsingleton_ext_of_lt_depth (hi.trans_le (iInf_le _ j))

end ProductsAndDirectSums

end ModuleCat

namespace Ideal

section ProductsAndDirectSums

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The grade `I.depth` of a binary product of `R`-modules is the minimum of their grades. -/
@[simp]
theorem depth_prod [Small.{v} R] (M₁ M₂ : Type v) [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] :
    I.depth (ModuleCat.of R (M₁ × M₂)) =
      I.depth (ModuleCat.of R M₁) ⊓ I.depth (ModuleCat.of R M₂) :=
  ModuleCat.depth_prod_right _ M₁ M₂

/-- The grade `I.depth` of an arbitrary product of `R`-modules (across possibly distinct index and
module universes) equals the infimum of the grades of its factors. -/
@[simp]
theorem depth_pi {ι : Type w} (M : ι → Type v) [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    [Small.{v} R] [Small.{max w v} R] :
    Ideal.depth.{max w v, u} I (ModuleCat.of R (∀ j : ι, M j)) =
      ⨅ j : ι, Ideal.depth.{v, u} I (ModuleCat.of R (M j)) := by
  let e : (∀ j : ULift.{v} ι, ULift.{w} (M j.down)) ≃ₗ[R] (∀ j : ι, M j) :=
    { toFun f j := (f (ULift.up j)).down, invFun g j := ULift.up (g j.down),
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  refine (Ideal.depth_eq_of_linearEquiv I e).symm.trans ((ModuleCat.depth_pi_right _ _).trans ?_)
  refine le_antisymm (le_iInf fun j ↦ (iInf_le _ (ULift.up j)).trans_eq ?_)
    (le_iInf fun j ↦ (iInf_le _ j.down).trans_eq ?_)
  · exact Ideal.depth_eq_of_linearEquiv (M := ULift.{w} (M j)) (M' := M j) I ULift.moduleEquiv
  · exact Ideal.depth_eq_of_linearEquiv (M := M j.down) (M' := ULift.{w} (M j.down)) I
      ULift.moduleEquiv.symm

/-- Over a Noetherian ring `R`, the grade `I.depth` of an arbitrary direct sum of (not necessarily
finitely generated) `R`-modules equals the infimum of the grades of its summands. -/
@[simp]
theorem depth_directSum [IsNoetherianRing R] {ι : Type w} (M : ι → Type v)
    [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)] [Small.{v} R] [Small.{max w v} R] :
    Ideal.depth.{max w v, u} I (ModuleCat.of R (⨁ j : ι, M j)) =
      ⨅ j : ι, Ideal.depth.{v, u} I (ModuleCat.of R (M j)) := by
  classical
  have : Module.Finite R (Shrink.{max w v} (R ⧸ I)) :=
    Module.Finite.equiv (Shrink.linearEquiv R (R ⧸ I)).symm
  let M' : ULift.{v} ι → Type (max w v) := fun j ↦ ULift.{w} (M j.down)
  let e : (⨁ j : ULift.{v} ι, M' j) ≃ₗ[R] (⨁ j : ι, M j) :=
    LinearEquiv.ofLinearMap
      (DirectSum.toModule R _ _ fun j ↦
        DirectSum.lof R ι M j.down ∘ₗ (ULift.moduleEquiv (R := R) (M := M j.down)).toLinearMap)
      (DirectSum.toModule R _ _ fun j ↦
        DirectSum.lof R (ULift.{v} ι) M' (ULift.up j) ∘ₗ
          (ULift.moduleEquiv (R := R) (M := M j)).symm.toLinearMap)
      (DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun x ↦ by simp [M'])
      (DirectSum.linearMap_ext R fun j ↦ LinearMap.ext fun x ↦ by simp [M'])
  refine (Ideal.depth_eq_of_linearEquiv I e).symm.trans
    ((ModuleCat.depth_directSum_right _ M').trans ?_)
  refine le_antisymm (le_iInf fun j ↦ (iInf_le _ (ULift.up j)).trans_eq ?_)
    (le_iInf fun j ↦ (iInf_le _ j.down).trans_eq ?_)
  · exact Ideal.depth_eq_of_linearEquiv (M := M' (ULift.up j)) (M' := M j) I ULift.moduleEquiv
  · exact Ideal.depth_eq_of_linearEquiv (M := M j.down) (M' := M' j) I ULift.moduleEquiv.symm

end ProductsAndDirectSums

end Ideal

namespace IsLocalRing

section ProductsAndDirectSums

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Over a local ring, the depth of an arbitrary product of modules equals the infimum of the
depths of its factors. -/
@[simp]
theorem depth_pi {ι : Type w} (M : ι → Type v) [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    [Small.{v} R] [Small.{max w v} R] :
    IsLocalRing.depth.{max w v, u} (ModuleCat.of R (∀ j : ι, M j)) =
      ⨅ j : ι, IsLocalRing.depth.{v, u} (ModuleCat.of R (M j)) :=
  Ideal.depth_pi (maximalIdeal R) M

/-- Over a Noetherian local ring, the depth of an arbitrary direct sum of (not necessarily finitely
generated) modules equals the infimum of the depths of its summands. -/
@[simp]
theorem depth_directSum [IsNoetherianRing R] {ι : Type w} (M : ι → Type v)
    [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)] [Small.{v} R] [Small.{max w v} R] :
    IsLocalRing.depth.{max w v, u} (ModuleCat.of R (⨁ j : ι, M j)) =
      ⨅ j : ι, IsLocalRing.depth.{v, u} (ModuleCat.of R (M j)) :=
  Ideal.depth_directSum (maximalIdeal R) M

end ProductsAndDirectSums

end IsLocalRing

/-! ### Concrete `[Nontrivial]` arithmetic witnesses over `ℤ` -/

namespace Int

/-- Over `ℤ` at `I = (2)`, the nontrivial cyclic quotient `ℤ ⧸ (2)` has grade `0`. -/
theorem depth_span_two_quotient :
    (Ideal.span {(2 : ℤ)}).depth (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) = 0 := by
  have : Nontrivial (ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
    Submodule.Quotient.nontrivial_iff.2 (Ideal.span_singleton_eq_top.not.2 (by decide))
  exact (ModuleCat.depth_eq_zero_iff_nontrivial_linearMap _ _).2
    ⟨(Shrink.linearEquiv ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})).toLinearMap, 0, fun h ↦
      one_ne_zero (α := ℤ ⧸ Ideal.span {(2 : ℤ)})
        (by simpa using LinearMap.congr_fun h (equivShrink _ 1))⟩

/-- Over `ℤ` at `I = (2)`, the regular module `ℤ` has grade `1` (computed directly via the sharp
exact-sequence equality `Ideal.depth_fst_eq_succ_of_lt_of_exact` on `0 → ℤ → ℤ → ℤ ⧸ (2) → 0`). -/
theorem depth_span_two_self :
    (Ideal.span {(2 : ℤ)}).depth (ModuleCat.of ℤ ℤ) = 1 := by
  have hpos : 1 ≤ (Ideal.span {(2 : ℤ)}).depth (ModuleCat.of ℤ ℤ) := by
    rw [Order.one_le_iff_ne_zero]
    intro h0
    have h0' : (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})).depth (ModuleCat.of ℤ ℤ) = 0 :=
      (ModuleCat.depth_eq_of_linearEquiv
        (Shrink.linearEquiv ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})).symm (LinearEquiv.refl ℤ ℤ)).trans h0
    have hsub : Subsingleton ((ℤ ⧸ Ideal.span {(2 : ℤ)}) →ₗ[ℤ] ℤ) := by
      refine subsingleton_of_forall_eq 0 fun f ↦ LinearMap.ext fun q ↦ ?_
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hsmul : (2 : ℤ) • Submodule.Quotient.mk (p := Ideal.span {(2 : ℤ)}) r = 0 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.mk_eq_zero]
        exact Ideal.mem_span_singleton.2 ⟨r, rfl⟩
      have h2 : (2 : ℤ) • f (Submodule.Quotient.mk r) = 0 :=
        (map_smul f (2 : ℤ) _).symm.trans (by rw [hsmul, map_zero])
      simp only [smul_eq_mul, LinearMap.zero_apply] at h2 ⊢
      omega
    exact not_subsingleton_iff_nontrivial.2
      ((ModuleCat.depth_eq_zero_iff_nontrivial_linearMap _ _).1 h0') hsub
  have hexact : Function.Exact (LinearMap.lsmul ℤ ℤ (2 : ℤ))
      (Ideal.span {(2 : ℤ)}).mkQ := fun y ↦ by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩
  have hinj : Function.Injective (LinearMap.lsmul ℤ ℤ (2 : ℤ)) := fun a b hab ↦ by
    simp only [LinearMap.lsmul_apply, smul_eq_mul] at hab; omega
  have hlt : (Ideal.span {(2 : ℤ)}).depth (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) <
      (Ideal.span {(2 : ℤ)}).depth (ModuleCat.of ℤ ℤ) := by
    rw [depth_span_two_quotient]; exact zero_lt_one.trans_le hpos
  have heq := Ideal.depth_fst_eq_succ_of_lt_of_exact (Ideal.span {(2 : ℤ)})
    (LinearMap.lsmul ℤ ℤ (2 : ℤ)) (Ideal.span {(2 : ℤ)}).mkQ hexact hinj
    (Ideal.span {(2 : ℤ)}).mkQ_surjective hlt
  simpa [depth_span_two_quotient] using heq

/-- Over `ℤ` at `I = (2)`, the mixed product `ℤ × (ℤ ⧸ (2))` has grade `0`. -/
theorem depth_span_two_prod_quotient :
    (Ideal.span {(2 : ℤ)}).depth (ModuleCat.of ℤ (ℤ × (ℤ ⧸ Ideal.span {(2 : ℤ)}))) = 0 := by
  rw [Ideal.depth_prod, depth_span_two_self, depth_span_two_quotient]; rfl

/-- Over `ℤ` at `I = (2)`, the infinite product `ℕ → ℤ` has grade `1`. -/
theorem depth_span_two_pi_nat :
    (Ideal.span {(2 : ℤ)}).depth (ModuleCat.of ℤ (ℕ → ℤ)) = 1 := by
  rw [Ideal.depth_pi, depth_span_two_self, iInf_const]

/-- Over `ℤ` at `I = (2)`, the infinite direct sum `⨁ _ : ℕ, ℤ` has grade `1`. -/
theorem depth_span_two_directSum_nat :
    (Ideal.span {(2 : ℤ)}).depth (ModuleCat.of ℤ (⨁ _ : ℕ, ℤ)) = 1 := by
  rw [Ideal.depth_directSum, depth_span_two_self, iInf_const]

/-- Over `ℤ`, the relative depth of `ℤ` with respect to the countable direct sum
`⨁ _ : ℕ, (ℤ ⧸ (2))` equals `1`. -/
theorem depth_directSum_quotient_span_two_left :
    (ModuleCat.of ℤ (⨁ _ : ℕ, ℤ ⧸ Ideal.span {(2 : ℤ)})).depth (ModuleCat.of ℤ ℤ) = 1 := by
  rw [ModuleCat.depth_directSum_left, iInf_const]
  exact (ModuleCat.depth_eq_of_linearEquiv
    (Shrink.linearEquiv ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})).symm (LinearEquiv.refl ℤ ℤ)).trans
    depth_span_two_self

end Int

end
