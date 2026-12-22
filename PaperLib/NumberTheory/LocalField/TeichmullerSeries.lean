module

public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.Teichmuller
public import TauCeti.RingTheory.LaurentSeries.LocalField
public import TauCeti.RingTheory.PowerSeries.ValuationTopology
public import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology
public import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

import TauCeti.NumberTheory.LocalField.WorkedExamples.Padic.Teichmuller
import TauCeti.Topology.Algebra.ValuativeRel.Integer

/-!
# Teichmüller Digit Expansions and Equal-Characteristic Laurent Series

For a nonarchimedean local field `K` and a uniformizer `ϖ ∈ 𝒪[K]` (`Irreducible ϖ`), subtracting
the zero-preserving Teichmüller lift `TauCeti.teichmullerLift K : 𝓀[K] →*₀ 𝒪[K]` of the residue
class of `x ∈ 𝒪[K]` and dividing by `ϖ` generates canonical remainder and digit sequences
`teichmullerRem` and `teichmullerDigit`. Every sequence of residue digits defines an
unconditionally convergent Teichmüller power series in `𝒪[K]` (and in `K`), every `x ∈ 𝒪[K]`
is uniquely represented as the sum of its Teichmüller series, and this series establishes a
homeomorphism `(ℕ → 𝓀[K]) ≃ₜ 𝒪[K]` when `𝓀[K]` carries the discrete topology.

When `K` has prime characteristic `p > 0` (equal characteristic), `𝓀[K]` also has characteristic
`p` and `teichmullerLift K` is additive, bundling into an injective ring homomorphism
`teichmullerRingHom K : 𝓀[K] →+* 𝒪[K]` (and `teichmullerFieldHom K : 𝓀[K] →+* K`). Formal
power-series evaluation at `X ↦ ϖ` then defines a topological ring isomorphism
`powerSeriesEquivIntegerRing : 𝓀[K]⟦X⟧ ≃+* 𝒪[K]`, whose fraction-field extension yields a
valuative topological ring isomorphism `laurentSeriesRingEquiv : 𝓀[K]⸨X⸩ ≃+* K` bundled as
`laurentSeriesContinuousRingEquiv : 𝓀[K]⸨X⸩ ≃ₜ+* K`.

## Main declarations

- `TauCeti.existsUnique_mul_eq_sub_teichmullerLift`, `TauCeti.teichmullerStep`,
  `TauCeti.teichmullerRem`, `TauCeti.teichmullerDigit`: one-step Teichmüller quotient, iterated
  remainders, and `ϖ`-adic Teichmüller digits on `𝒪[K]`.
- `TauCeti.eq_sum_teichmullerLift_mul_pow_add_pow_mul_rem`,
  `TauCeti.sub_sum_teichmullerLift_mul_pow_mem_maximalIdeal_pow`,
  `TauCeti.summable_teichmullerLift_mul_pow`, `TauCeti.hasSum_teichmullerDigit`,
  `TauCeti.tsum_teichmullerDigit`, `TauCeti.eq_teichmullerDigit_of_hasSum`,
  `TauCeti.teichmullerSeriesEquiv`, `TauCeti.teichmullerSeriesHomeomorph`: finite truncation
  identities, unconditional convergence, unique Teichmüller series representation, and topological
  coordinate homeomorphism `(ℕ → 𝓀[K]) ≃ₜ 𝒪[K]`.
- `TauCeti.charP_residueField_of_charP`, `TauCeti.teichmullerLift_add`,
  `TauCeti.teichmullerRingHom`, `TauCeti.teichmullerFieldHom`: equal-characteristic residue
  characteristic, additivity of the Teichmüller lift, and bundled ring/field homomorphisms.
- `ContinuousRingEquiv` (`≃ₜ+*`), `TauCeti.powerSeriesEquivIntegerRing`,
  `TauCeti.powerSeriesContinuousRingEquiv`, `TauCeti.laurentSeriesRingEquiv`,
  `TauCeti.laurentSeriesContinuousRingEquiv`, `TauCeti.vle_iff_laurentSeriesRingEquiv_vle`:
  bundled topological ring equivalences and the equal-characteristic power-series and
  Laurent-series topological ring isomorphisms.

## References

* Chatchawan Panraksa, Pornrat Ruengrot, *Integrality of Averages of Roots of Unity and Perfect
  Isometries*, arXiv:2605.31161 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology ValuativeRel IsLocalRing
open scoped LaurentSeries PowerSeries

/-! ### 1. Bundled topological ring equivalences -/

/-- `ContinuousRingEquiv R S`, with notation `R ≃ₜ+* S`, is the type of two-sided continuous ring
isomorphisms (bijections that are simultaneously `RingEquiv`s and `Homeomorph`s) between
topological semirings `R` and `S`. -/
structure ContinuousRingEquiv (R S : Type*) [Semiring R] [TopologicalSpace R]
    [Semiring S] [TopologicalSpace S] extends R ≃+* S, R ≃ₜ S

/-- Underlying ring isomorphism of a topological ring isomorphism. -/
add_decl_doc ContinuousRingEquiv.toRingEquiv
/-- Underlying homeomorphism of a topological ring isomorphism. -/
add_decl_doc ContinuousRingEquiv.toHomeomorph

namespace ContinuousRingEquiv

/-- Scoped notation `R ≃ₜ+* S` for bundled topological ring isomorphisms
`ContinuousRingEquiv R S`. -/
scoped[ContinuousRingEquiv] infixl:25 " ≃ₜ+* " => ContinuousRingEquiv

section Semiring

variable {R S T : Type*} [Semiring R] [TopologicalSpace R]
  [Semiring S] [TopologicalSpace S] [Semiring T] [TopologicalSpace T]

/-- `EquivLike` instance for topological ring equivalences. -/
instance instEquivLike : EquivLike (R ≃ₜ+* S) R S where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h₁ _ := by cases f; cases g; congr; exact RingEquiv.ext (congrFun h₁)

/-- `RingEquivClass` instance for topological ring equivalences. -/
instance instRingEquivClass : RingEquivClass (R ≃ₜ+* S) R S where
  map_mul f := f.map_mul'
  map_add f := f.map_add'

/-- `HomeomorphClass` instance for topological ring equivalences. -/
instance instHomeomorphClass : HomeomorphClass (R ≃ₜ+* S) R S :=
  ⟨(·.continuous_toFun), (·.continuous_invFun)⟩

/-- Two topological ring isomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : R ≃ₜ+* S} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Coercing a `ContinuousRingEquiv` built from a `RingEquiv` recovers the underlying function. -/
@[simp, grind =] theorem coe_mk (e : R ≃+* S) (h₁ : Continuous e) (h₂ : Continuous e.symm) :
    ⇑(mk e h₁ h₂) = e := rfl

/-- Coercion of `e.toRingEquiv` agrees with coercion of `e`. -/
@[simp, grind =] theorem coe_toRingEquiv (e : R ≃ₜ+* S) : ⇑e.toRingEquiv = e := rfl

/-- Coercion of `e.toHomeomorph` agrees with coercion of `e`. -/
@[simp, grind =] theorem coe_toHomeomorph (e : R ≃ₜ+* S) : ⇑e.toHomeomorph = e := rfl

/-- The forward map of a topological ring isomorphism is continuous. -/
@[fun_prop] theorem continuous (e : R ≃ₜ+* S) : Continuous e := e.continuous_toFun

variable (R) in
/-- Identity topological ring isomorphism on a topological semiring `R`. -/
def refl : R ≃ₜ+* R := ⟨RingEquiv.refl R, continuous_id, continuous_id⟩

/-- Evaluation of the identity topological ring isomorphism. -/
@[simp, grind =] theorem refl_apply (x : R) : ContinuousRingEquiv.refl R x = x := rfl

/-- The underlying `RingEquiv` of `ContinuousRingEquiv.refl R` is `RingEquiv.refl R`. -/
@[simp, grind =] theorem toRingEquiv_refl :
    (ContinuousRingEquiv.refl R).toRingEquiv = RingEquiv.refl R := rfl

/-- Inverse of a topological ring isomorphism. -/
@[symm] def symm (e : R ≃ₜ+* S) : S ≃ₜ+* R :=
  ⟨e.toRingEquiv.symm, e.continuous_invFun, e.continuous_toFun⟩

/-- The underlying `RingEquiv` of `e.symm` is `e.toRingEquiv.symm`. -/
@[simp, grind =] theorem symm_toRingEquiv (e : R ≃ₜ+* S) :
    e.symm.toRingEquiv = e.toRingEquiv.symm := rfl

/-- The underlying `Homeomorph` of `e.symm` is `e.toHomeomorph.symm`. -/
@[simp, grind =] theorem symm_toHomeomorph (e : R ≃ₜ+* S) :
    e.symm.toHomeomorph = e.toHomeomorph.symm := rfl

/-- Right-inverse cancellation `e (e.symm y) = y`. -/
@[simp, grind =] theorem apply_symm_apply (e : R ≃ₜ+* S) (y : S) : e (e.symm y) = y :=
  e.toRingEquiv.apply_symm_apply y

/-- Left-inverse cancellation `e.symm (e x) = x`. -/
@[simp, grind =] theorem symm_apply_apply (e : R ≃ₜ+* S) (x : R) : e.symm (e x) = x :=
  e.toRingEquiv.symm_apply_apply x

/-- Involution property `e.symm.symm = e`. -/
@[simp, grind =] theorem symm_symm (e : R ≃ₜ+* S) : e.symm.symm = e := rfl

/-- The inverse map of a topological ring isomorphism is continuous. -/
@[fun_prop] theorem continuous_symm (e : R ≃ₜ+* S) : Continuous e.symm := e.continuous_invFun

/-- Composition of two topological ring isomorphisms. -/
@[trans] def trans (e₁ : R ≃ₜ+* S) (e₂ : S ≃ₜ+* T) : R ≃ₜ+* T :=
  ⟨e₁.toRingEquiv.trans e₂.toRingEquiv, e₂.continuous_toFun.comp e₁.continuous_toFun,
    e₁.continuous_invFun.comp e₂.continuous_invFun⟩

/-- Evaluation of a composite topological ring isomorphism. -/
@[simp, grind =] theorem trans_apply (e₁ : R ≃ₜ+* S) (e₂ : S ≃ₜ+* T) (x : R) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- The underlying `RingEquiv` of `e₁.trans e₂` is `e₁.toRingEquiv.trans e₂.toRingEquiv`. -/
@[simp, grind =] theorem toRingEquiv_trans (e₁ : R ≃ₜ+* S) (e₂ : S ≃ₜ+* T) :
    (e₁.trans e₂).toRingEquiv = e₁.toRingEquiv.trans e₂.toRingEquiv := rfl

/-- Left-inverse composition `e.symm.trans e = refl S`. -/
@[simp, grind =] theorem symm_trans_self (e : R ≃ₜ+* S) :
    e.symm.trans e = ContinuousRingEquiv.refl S := ext e.apply_symm_apply

/-- Right-inverse composition `e.trans e.symm = refl R`. -/
@[simp, grind =] theorem self_trans_symm (e : R ≃ₜ+* S) :
    e.trans e.symm = ContinuousRingEquiv.refl R := ext e.symm_apply_apply

/-- Non-vacuity and non-tautology witness for `ContinuousRingEquiv`: with the discrete topology on
the nontrivial semirings `ℕ` and `ℤ`, `ℤ ≃ₜ+* ℤ` is nonempty while `ℕ ≃ₜ+* ℤ` is empty. -/
theorem exists_nontrivial_witness :
    ∃ (_ : TopologicalSpace ℕ) (_ : TopologicalSpace ℤ),
      Nontrivial ℕ ∧ Nontrivial ℤ ∧ Nonempty (ℤ ≃ₜ+* ℤ) ∧ IsEmpty (ℕ ≃ₜ+* ℤ) := by
  let _ : TopologicalSpace ℕ := ⊥
  let _ : TopologicalSpace ℤ := ⊥
  refine ⟨⊥, ⊥, inferInstance, inferInstance, ⟨ContinuousRingEquiv.refl ℤ⟩, ⟨fun e ↦ ?_⟩⟩
  have h0 : e (e.symm (-1) + 1) = 0 := by
    rw [map_add, map_one, apply_symm_apply, neg_add_cancel]
  have h1 : e.symm (-1) + 1 = 0 := e.injective (h0.trans (map_zero e).symm)
  omega

end Semiring

end ContinuousRingEquiv

open scoped ContinuousRingEquiv

namespace TauCeti

/-! ### 2. Teichmüller step, remainders, and digits -/

section Digits

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {ϖ : 𝒪[K]}

/-- For a uniformizer `ϖ ∈ 𝒪[K]` and any `x ∈ 𝒪[K]`, there exists a unique `y ∈ 𝒪[K]` such that
`x - ω_K(res_K(x)) = ϖ * y`. -/
theorem existsUnique_mul_eq_sub_teichmullerLift (hϖ : Irreducible ϖ) (x : 𝒪[K]) :
    ∃! y : 𝒪[K], x - teichmullerLift K (residue 𝒪[K] x) = ϖ * y := by
  have hmem : x - teichmullerLift K (residue 𝒪[K] x) ∈ Ideal.span {ϖ} := by
    rw [← hϖ.maximalIdeal_eq, ← residue_eq_zero_iff, map_sub, residue_teichmullerLift, sub_self]
  rcases Ideal.mem_span_singleton.mp hmem with ⟨y, hy⟩
  exact ⟨y, hy, fun y' hy' ↦ mul_left_cancel₀ hϖ.ne_zero (hy'.symm.trans hy)⟩

/-- One-step Teichmüller quotient `δ_ϖ(x) ∈ 𝒪[K]` attached to a uniformizer `ϖ ∈ 𝒪[K]`, defined as
the unique element satisfying `x - ω_K(res_K(x)) = ϖ * δ_ϖ(x)`. -/
noncomputable def teichmullerStep (hϖ : Irreducible ϖ) (x : 𝒪[K]) : 𝒪[K] :=
  (existsUnique_mul_eq_sub_teichmullerLift hϖ x).choose

/-- Defining formula for `TauCeti.teichmullerStep`. -/
theorem teichmullerStep_def (hϖ : Irreducible ϖ) (x : 𝒪[K]) :
    teichmullerStep hϖ x = (existsUnique_mul_eq_sub_teichmullerLift hϖ x).choose := rfl

/-- Defining equation `x - ω_K(res_K(x)) = ϖ * δ_ϖ(x)` for `TauCeti.teichmullerStep`. -/
theorem teichmullerStep_spec (hϖ : Irreducible ϖ) (x : 𝒪[K]) :
    x - teichmullerLift K (residue 𝒪[K] x) = ϖ * teichmullerStep hϖ x :=
  (existsUnique_mul_eq_sub_teichmullerLift hϖ x).choose_spec.1

/-- Multiplying the one-step Teichmüller quotient by `ϖ` recovers `x - ω_K(res_K(x))`. -/
@[simp, grind =] theorem mul_teichmullerStep (hϖ : Irreducible ϖ) (x : 𝒪[K]) :
    ϖ * teichmullerStep hϖ x = x - teichmullerLift K (residue 𝒪[K] x) :=
  (teichmullerStep_spec hϖ x).symm

/-- Decomposition `x = ω_K(res_K(x)) + ϖ * δ_ϖ(x)` of an integer `x ∈ 𝒪[K]`. -/
theorem eq_teichmullerLift_add_mul_teichmullerStep (hϖ : Irreducible ϖ) (x : 𝒪[K]) :
    x = teichmullerLift K (residue 𝒪[K] x) + ϖ * teichmullerStep hϖ x := by simp

/-- Uniqueness characterization of `TauCeti.teichmullerStep`. -/
theorem eq_teichmullerStep_iff (hϖ : Irreducible ϖ) {x y : 𝒪[K]} :
    y = teichmullerStep hϖ x ↔ x - teichmullerLift K (residue 𝒪[K] x) = ϖ * y :=
  ⟨fun hy ↦ hy ▸ teichmullerStep_spec hϖ x,
    (existsUnique_mul_eq_sub_teichmullerLift hϖ x).choose_spec.2 y⟩

/-- The one-step Teichmüller quotient of `0` is `0`. -/
@[simp, grind =] theorem teichmullerStep_zero (hϖ : Irreducible ϖ) :
    teichmullerStep hϖ 0 = 0 := ((eq_teichmullerStep_iff hϖ).mpr (by simp)).symm

/-- The one-step Teichmüller quotient of any Teichmüller lift `ω_K(a)` is `0`. -/
@[simp, grind =] theorem teichmullerStep_teichmullerLift (hϖ : Irreducible ϖ) (a : 𝓀[K]) :
    teichmullerStep hϖ (teichmullerLift K a) = 0 :=
  ((eq_teichmullerStep_iff hϖ).mpr (by simp)).symm

/-- The one-step Teichmüller quotient of `ω_K(a) + ϖ * y` equals `y`. -/
@[simp, grind =]
theorem teichmullerStep_teichmullerLift_add_mul (hϖ : Irreducible ϖ) (a : 𝓀[K]) (y : 𝒪[K]) :
    teichmullerStep hϖ (teichmullerLift K a + ϖ * y) = y := by
  symm
  rw [eq_teichmullerStep_iff]
  have hmem : ϖ * y ∈ 𝓂[K] :=
    Ideal.mul_mem_right y 𝓂[K] (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ)
  rw [map_add, residue_teichmullerLift, (residue_eq_zero_iff _).mpr hmem, add_zero,
    add_sub_cancel_left]

/-- The one-step Teichmüller quotient of `ϖ * y` equals `y`. -/
@[simp, grind =] theorem teichmullerStep_mul_uniformizer (hϖ : Irreducible ϖ) (y : 𝒪[K]) :
    teichmullerStep hϖ (ϖ * y) = y := by simpa using teichmullerStep_teichmullerLift_add_mul hϖ 0 y

/-- Iterated `n`-th Teichmüller remainder `r_{ϖ, n}(x) ∈ 𝒪[K]`, defined recursively by
`r_{ϖ, 0}(x) = x` and `r_{ϖ, n + 1}(x) = δ_ϖ(r_{ϖ, n}(x))`. -/
noncomputable def teichmullerRem (hϖ : Irreducible ϖ) : ℕ → 𝒪[K] → 𝒪[K]
  | 0, x => x
  | n + 1, x => teichmullerStep hϖ (teichmullerRem hϖ n x)

/-- Characterization of `teichmullerRem hϖ n` as the `n`-th iterate of `teichmullerStep hϖ`. -/
theorem teichmullerRem_def (hϖ : Irreducible ϖ) (n : ℕ) (x : 𝒪[K]) :
    teichmullerRem hϖ n x = (teichmullerStep hϖ)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- The `0`-th Teichmüller remainder of `x` is `x`. -/
@[simp, grind =] theorem teichmullerRem_zero (hϖ : Irreducible ϖ) (x : 𝒪[K]) :
    teichmullerRem hϖ 0 x = x := rfl

/-- Recursive step `r_{ϖ, n + 1}(x) = δ_ϖ(r_{ϖ, n}(x))` for Teichmüller remainders. -/
@[simp, grind =] theorem teichmullerRem_succ (hϖ : Irreducible ϖ) (n : ℕ) (x : 𝒪[K]) :
    teichmullerRem hϖ (n + 1) x = teichmullerStep hϖ (teichmullerRem hϖ n x) := rfl

/-- Commuting step identity `r_{ϖ, n + 1}(x) = r_{ϖ, n}(δ_ϖ(x))` for Teichmüller remainders. -/
theorem teichmullerRem_succ' (hϖ : Irreducible ϖ) (n : ℕ) (x : 𝒪[K]) :
    teichmullerRem hϖ (n + 1) x = teichmullerRem hϖ n (teichmullerStep hϖ x) := by
  rw [teichmullerRem_def, teichmullerRem_def, Function.iterate_succ_apply]

/-- Every Teichmüller remainder of `0` is `0`. -/
@[simp, grind =] theorem teichmullerRem_zero_right (hϖ : Irreducible ϖ) (n : ℕ) :
    teichmullerRem hϖ n 0 = 0 := by induction n <;> simp [*]

/-- The `n`-th Teichmüller digit `d_{ϖ, n}(x) ∈ 𝓀[K]` of `x ∈ 𝒪[K]` with respect to a uniformizer
`ϖ ∈ 𝒪[K]`, given by `res_K(r_{ϖ, n}(x))`. -/
noncomputable def teichmullerDigit (hϖ : Irreducible ϖ) (n : ℕ) (x : 𝒪[K]) : 𝓀[K] :=
  residue 𝒪[K] (teichmullerRem hϖ n x)

/-- Defining formula for `TauCeti.teichmullerDigit`. -/
theorem teichmullerDigit_def (hϖ : Irreducible ϖ) (n : ℕ) (x : 𝒪[K]) :
    teichmullerDigit hϖ n x = residue 𝒪[K] (teichmullerRem hϖ n x) := rfl

/-- The `0`-th Teichmüller digit of `x` is its residue class `residue 𝒪[K] x`. -/
@[simp, grind =] theorem teichmullerDigit_zero (hϖ : Irreducible ϖ) (x : 𝒪[K]) :
    teichmullerDigit hϖ 0 x = residue 𝒪[K] x := rfl

/-- Shift identity `d_{ϖ, n + 1}(x) = d_{ϖ, n}(δ_ϖ(x))` for Teichmüller digits. -/
theorem teichmullerDigit_succ (hϖ : Irreducible ϖ) (n : ℕ) (x : 𝒪[K]) :
    teichmullerDigit hϖ (n + 1) x = teichmullerDigit hϖ n (teichmullerStep hϖ x) :=
  congrArg (residue 𝒪[K]) (teichmullerRem_succ' hϖ n x)

/-- Every Teichmüller digit of `0` is `0`. -/
@[simp, grind =] theorem teichmullerDigit_zero_right (hϖ : Irreducible ϖ) (n : ℕ) :
    teichmullerDigit hϖ n 0 = 0 := by simp [teichmullerDigit_def]

/-- The `n`-th Teichmüller digit of a Teichmüller lift `ω_K(a)` is `a` at `n = 0` and `0` for
`n > 0`. -/
@[simp, grind =] theorem teichmullerDigit_teichmullerLift (hϖ : Irreducible ϖ) (n : ℕ) (a : 𝓀[K]) :
    teichmullerDigit hϖ n (teichmullerLift K a) = if n = 0 then a else 0 := by
  cases n <;> simp [teichmullerDigit_succ]

/-- The `(n + 1)`-st Teichmüller digit of `ω_K(a) + ϖ * y` equals the `n`-th digit of `y`. -/
@[simp, grind =] theorem teichmullerDigit_teichmullerLift_add_mul_succ (hϖ : Irreducible ϖ)
    (n : ℕ) (a : 𝓀[K]) (y : 𝒪[K]) :
    teichmullerDigit hϖ (n + 1) (teichmullerLift K a + ϖ * y) = teichmullerDigit hϖ n y := by
  rw [teichmullerDigit_succ, teichmullerStep_teichmullerLift_add_mul]

/-- Step relation `r_{ϖ, n}(x) = ω_K(d_{ϖ, n}(x)) + ϖ * r_{ϖ, n + 1}(x)` between consecutive
Teichmüller remainders. -/
theorem teichmullerRem_eq_teichmullerLift_add_mul_succ (hϖ : Irreducible ϖ) (n : ℕ) (x : 𝒪[K]) :
    teichmullerRem hϖ n x =
      teichmullerLift K (teichmullerDigit hϖ n x) + ϖ * teichmullerRem hϖ (n + 1) x :=
  eq_teichmullerLift_add_mul_teichmullerStep hϖ (teichmullerRem hϖ n x)

end Digits

/-! ### 3. Finite truncation, unconditional convergence, and unique Teichmüller series -/

section Expansion

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {ϖ : 𝒪[K]}

/-- Finite truncation identity in `𝒪[K]`: for every `x ∈ 𝒪[K]` and cutoff `N ∈ ℕ`,
`x = ∑_{n = 0}^{N - 1} ω_K(d_{ϖ, n}(x)) ϖ^n + ϖ^N r_{ϖ, N}(x)`. -/
theorem eq_sum_teichmullerLift_mul_pow_add_pow_mul_rem (hϖ : Irreducible ϖ) (x : 𝒪[K]) (N : ℕ) :
    x = (∑ n ∈ Finset.range N, teichmullerLift K (teichmullerDigit hϖ n x) * ϖ ^ n) +
      ϖ ^ N * teichmullerRem hϖ N x := by
  induction N with
  | zero => simp
  | succ N ih =>
    conv_lhs => rw [ih, teichmullerRem_eq_teichmullerLift_add_mul_succ hϖ N x]
    rw [Finset.sum_range_succ, pow_succ]; ring

/-- Modulo `𝓂[K] ^ N`, every `x ∈ 𝒪[K]` is congruent to its length-`N` Teichmüller partial sum. -/
theorem sub_sum_teichmullerLift_mul_pow_mem_maximalIdeal_pow (hϖ : Irreducible ϖ) (x : 𝒪[K])
    (N : ℕ) :
    x - (∑ n ∈ Finset.range N, teichmullerLift K (teichmullerDigit hϖ n x) * ϖ ^ n) ∈
      𝓂[K] ^ N := by
  rw [show x - (∑ n ∈ Finset.range N, teichmullerLift K (teichmullerDigit hϖ n x) * ϖ ^ n) =
      ϖ ^ N * teichmullerRem hϖ N x by
    linear_combination eq_sum_teichmullerLift_mul_pow_add_pow_mul_rem hϖ x N]
  exact Ideal.mul_mem_right _ _
    (Ideal.pow_mem_pow (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ) N)

private theorem teichmullerLift_mul_pow_mem_maximalIdeal_pow (hϖ : Irreducible ϖ)
    (c : ℕ → 𝓀[K]) (n : ℕ) : teichmullerLift K (c n) * ϖ ^ n ∈ 𝓂[K] ^ n :=
  Ideal.mul_mem_left _ _
    (Ideal.pow_mem_pow (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ) n)

/-- Unconditional summability in `𝒪[K]` of the Teichmüller series `∑_{n=0}^∞ ω_K(c_n) ϖ^n` for any
digit sequence `c : ℕ → 𝓀[K]`. -/
theorem summable_teichmullerLift_mul_pow (hϖ : Irreducible ϖ) (c : ℕ → 𝓀[K]) :
    Summable (fun n ↦ teichmullerLift K (c n) * ϖ ^ n) := by
  have hadic : IsAdic 𝓂[K] := isAdic_maximalIdeal K
  have : NonarchimedeanRing 𝒪[K] := hadic ▸ 𝓂[K].nonarchimedean
  have htop : IsTopologicalAddGroup K := inferInstance
  let _ : UniformSpace K := @IsTopologicalAddGroup.rightUniformSpace K _ _ htop
  have _ : IsUniformAddGroup K := @isUniformAddGroup_of_addCommGroup K _ _ htop
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact hadic.tendsto_zero_of_mem_pow
    (.of_forall (teichmullerLift_mul_pow_mem_maximalIdeal_pow hϖ c)) tendsto_id

/-- Unconditional summability in `K` of the coerced Teichmüller series `∑_{n=0}^∞ ω_K(c_n) ϖ^n`
for any digit sequence `c : ℕ → 𝓀[K]`. -/
theorem summable_coe_teichmullerLift_mul_pow (hϖ : Irreducible ϖ) (c : ℕ → 𝓀[K]) :
    Summable (fun n ↦ (teichmullerLift K (c n) : K) * (ϖ : K) ^ n) := by
  simpa only [Function.comp_def, Subring.coe_subtype, Subring.coe_mul, SubmonoidClass.coe_pow]
    using (summable_teichmullerLift_mul_pow hϖ c).map (Subring.subtype 𝒪[K]) continuous_subtypeVal

private theorem tsum_sub_sum_teichmullerLift_mul_pow_mem_maximalIdeal_pow (hϖ : Irreducible ϖ)
    (c : ℕ → 𝓀[K]) (N : ℕ) :
    (∑' n, teichmullerLift K (c n) * ϖ ^ n) -
      (∑ n ∈ Finset.range N, teichmullerLift K (c n) * ϖ ^ n) ∈ 𝓂[K] ^ N := by
  rw [← (summable_teichmullerLift_mul_pow hϖ c).sum_add_tsum_nat_add N, add_sub_cancel_left]
  refine tsum_mem ((isAdic_maximalIdeal K).isClosed_pow N) fun n ↦ ?_
  rw [pow_add, ← mul_assoc]
  exact Ideal.mul_mem_left _ _
    (Ideal.pow_mem_pow (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ) N)

/-- Every `x ∈ 𝒪[K]` is the unconditional sum in `𝒪[K]` of its Teichmüller series
`∑_{n=0}^∞ ω_K(d_{ϖ, n}(x)) ϖ^n`. -/
theorem hasSum_teichmullerDigit (hϖ : Irreducible ϖ) (x : 𝒪[K]) :
    HasSum (fun n ↦ teichmullerLift K (teichmullerDigit hϖ n x) * ϖ ^ n) x := by
  have hsum := summable_teichmullerLift_mul_pow hϖ fun n ↦ teichmullerDigit hϖ n x
  rw [hsum.hasSum_iff_tendsto_nat, ← tendsto_sub_nhds_zero_iff]
  refine (isAdic_maximalIdeal K).hasBasis_nhds_zero.tendsto_right_iff.mpr fun N _ ↦
    Filter.eventually_atTop.mpr ⟨N, fun M hMN ↦ ?_⟩
  change (∑ i ∈ Finset.range M, teichmullerLift K (teichmullerDigit hϖ i x) * ϖ ^ i) - x ∈
    𝓂[K] ^ N
  simpa only [neg_sub] using (𝓂[K] ^ N).neg_mem (Ideal.pow_le_pow_right hMN
    (sub_sum_teichmullerLift_mul_pow_mem_maximalIdeal_pow hϖ x M))

/-- The infinite Teichmüller series of `x ∈ 𝒪[K]` evaluates to `x`. -/
@[simp] theorem tsum_teichmullerDigit (hϖ : Irreducible ϖ) (x : 𝒪[K]) :
    (∑' n, teichmullerLift K (teichmullerDigit hϖ n x) * ϖ ^ n) = x :=
  (hasSum_teichmullerDigit hϖ x).tsum_eq

/-- Every `x ∈ 𝒪[K]` is the unconditional sum in `K` of its coerced Teichmüller series
`∑_{n=0}^∞ ω_K(d_{ϖ, n}(x)) ϖ^n`. -/
theorem hasSum_coe_teichmullerDigit (hϖ : Irreducible ϖ) (x : 𝒪[K]) :
    HasSum (fun n ↦ (teichmullerLift K (teichmullerDigit hϖ n x) : K) * (ϖ : K) ^ n) (x : K) := by
  simpa only [Function.comp_def, Subring.coe_subtype, Subring.coe_mul, SubmonoidClass.coe_pow]
    using (hasSum_teichmullerDigit hϖ x).map (Subring.subtype 𝒪[K]) continuous_subtypeVal

/-- Coerced to `K`, the infinite Teichmüller series of `x ∈ 𝒪[K]` evaluates to `(x : K)`. -/
@[simp] theorem tsum_coe_teichmullerDigit (hϖ : Irreducible ϖ) (x : 𝒪[K]) :
    (∑' n, (teichmullerLift K (teichmullerDigit hϖ n x) : K) * (ϖ : K) ^ n) = (x : K) :=
  (hasSum_coe_teichmullerDigit hϖ x).tsum_eq

private theorem tsum_teichmullerLift_mul_pow_eq_add_mul_shift (hϖ : Irreducible ϖ)
    (c : ℕ → 𝓀[K]) :
    (∑' n, teichmullerLift K (c n) * ϖ ^ n) =
      teichmullerLift K (c 0) + ϖ * ∑' n, teichmullerLift K (c (n + 1)) * ϖ ^ n := by
  have hsplit := (summable_teichmullerLift_mul_pow hϖ c).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, pow_zero, mul_one] at hsplit
  rw [← hsplit]
  congr 1
  have hmul : HasSum (fun n ↦ ϖ * (teichmullerLift K (c (n + 1)) * ϖ ^ n))
      (ϖ * ∑' n, teichmullerLift K (c (n + 1)) * ϖ ^ n) :=
    (summable_teichmullerLift_mul_pow hϖ (fun n ↦ c (n + 1))).hasSum.mul_left ϖ
  exact (hmul.congr_fun fun n ↦ by rw [pow_succ']; ring).tsum_eq

/-- The residue class of the Teichmüller series `∑ ω_K(c_n) ϖ^n` equals its constant digit `c 0`. -/
@[simp] theorem residue_tsum_teichmullerLift_mul_pow (hϖ : Irreducible ϖ) (c : ℕ → 𝓀[K]) :
    residue 𝒪[K] (∑' n, teichmullerLift K (c n) * ϖ ^ n) = c 0 := by
  rw [tsum_teichmullerLift_mul_pow_eq_add_mul_shift hϖ c, map_add, residue_teichmullerLift]
  have hmem : ϖ * (∑' n, teichmullerLift K (c (n + 1)) * ϖ ^ n) ∈ 𝓂[K] :=
    Ideal.mul_mem_right _ 𝓂[K] (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ)
  rw [(residue_eq_zero_iff _).mpr hmem, add_zero]

/-- Applying `teichmullerStep hϖ` to `∑ ω_K(c_n) ϖ^n` shifts the digit sequence by `1`. -/
@[simp] theorem teichmullerStep_tsum_teichmullerLift_mul_pow (hϖ : Irreducible ϖ) (c : ℕ → 𝓀[K]) :
    teichmullerStep hϖ (∑' n, teichmullerLift K (c n) * ϖ ^ n) =
      ∑' n, teichmullerLift K (c (n + 1)) * ϖ ^ n := by
  rw [tsum_teichmullerLift_mul_pow_eq_add_mul_shift hϖ c, teichmullerStep_teichmullerLift_add_mul]

/-- The `n`-th Teichmüller remainder of `∑ ω_K(c_m) ϖ^m` shifts the digit sequence by `n`. -/
@[simp]
theorem teichmullerRem_tsum_teichmullerLift_mul_pow (hϖ : Irreducible ϖ) (n : ℕ) (c : ℕ → 𝓀[K]) :
    teichmullerRem hϖ n (∑' m, teichmullerLift K (c m) * ϖ ^ m) =
      ∑' m, teichmullerLift K (c (m + n)) * ϖ ^ m := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [teichmullerRem_succ', teichmullerStep_tsum_teichmullerLift_mul_pow hϖ c, ih]
    exact tsum_congr fun m ↦ by rw [Nat.add_assoc]

/-- The `n`-th Teichmüller digit of `∑ ω_K(c_m) ϖ^m` recovers `c n`. -/
@[simp] theorem teichmullerDigit_tsum_teichmullerLift_mul_pow (hϖ : Irreducible ϖ) (n : ℕ)
    (c : ℕ → 𝓀[K]) :
    teichmullerDigit hϖ n (∑' m, teichmullerLift K (c m) * ϖ ^ m) = c n := by
  rw [teichmullerDigit_def, teichmullerRem_tsum_teichmullerLift_mul_pow hϖ n c,
    residue_tsum_teichmullerLift_mul_pow hϖ, Nat.zero_add]

/-- Uniqueness of Teichmüller digits: if `∑_{n=0}^∞ ω_K(c_n) ϖ^n` sums to `x ∈ 𝒪[K]`, then
`c_n = d_{ϖ, n}(x)` for every `n ∈ ℕ`. -/
theorem eq_teichmullerDigit_of_hasSum (hϖ : Irreducible ϖ) {c : ℕ → 𝓀[K]} {x : 𝒪[K]}
    (h : HasSum (fun n ↦ teichmullerLift K (c n) * ϖ ^ n) x) (n : ℕ) :
    c n = teichmullerDigit hϖ n x := by simp [← h.tsum_eq]

/-- Uniqueness of Teichmüller digits for `K`-valued sums: if the coerced series
`∑_{n=0}^∞ ω_K(c_n) ϖ^n` sums in `K` to `(x : K)`, then `c_n = d_{ϖ, n}(x)` for every `n ∈ ℕ`. -/
theorem eq_teichmullerDigit_of_hasSum_coe (hϖ : Irreducible ϖ) {c : ℕ → 𝓀[K]} {x : 𝒪[K]}
    (h : HasSum (fun n ↦ (teichmullerLift K (c n) : K) * (ϖ : K) ^ n) (x : K)) (n : ℕ) :
    c n = teichmullerDigit hϖ n x := by
  have hsum_coe : HasSum (fun n ↦ (teichmullerLift K (c n) : K) * (ϖ : K) ^ n)
      ((∑' m, teichmullerLift K (c m) * ϖ ^ m : 𝒪[K]) : K) := by
    simpa only [Function.comp_def, Subring.coe_subtype, Subring.coe_mul, SubmonoidClass.coe_pow]
      using (summable_teichmullerLift_mul_pow hϖ c).hasSum.map (Subring.subtype 𝒪[K])
        continuous_subtypeVal
  rw [← Subtype.ext (hsum_coe.unique h), teichmullerDigit_tsum_teichmullerLift_mul_pow]

/-- Two digit sequences in `𝓀[K]` have equal Teichmüller sums in `𝒪[K]` if and only if they are
equal pointwise. -/
@[simp] theorem tsum_teichmullerLift_mul_pow_eq_iff (hϖ : Irreducible ϖ) {c c' : ℕ → 𝓀[K]} :
    (∑' n, teichmullerLift K (c n) * ϖ ^ n) = (∑' n, teichmullerLift K (c' n) * ϖ ^ n) ↔
      c = c' := by
  refine ⟨fun h ↦ funext fun n ↦ ?_, fun h ↦ h ▸ rfl⟩
  simpa only [teichmullerDigit_tsum_teichmullerLift_mul_pow] using
    congrArg (teichmullerDigit hϖ n) h

/-- Explicit bijection `(ℕ → 𝓀[K]) ≃ 𝒪[K]` given by Teichmüller series summation and `ϖ`-adic
Teichmüller digit extraction. -/
noncomputable def teichmullerSeriesEquiv (hϖ : Irreducible ϖ) : (ℕ → 𝓀[K]) ≃ 𝒪[K] where
  toFun c := ∑' n, teichmullerLift K (c n) * ϖ ^ n
  invFun x n := teichmullerDigit hϖ n x
  left_inv c := funext fun n ↦ teichmullerDigit_tsum_teichmullerLift_mul_pow hϖ n c
  right_inv x := tsum_teichmullerDigit hϖ x

/-- Evaluation of `teichmullerSeriesEquiv hϖ` as a Teichmüller series in `𝒪[K]`. -/
@[simp, grind =] theorem teichmullerSeriesEquiv_apply (hϖ : Irreducible ϖ) (c : ℕ → 𝓀[K]) :
    teichmullerSeriesEquiv hϖ c = ∑' n, teichmullerLift K (c n) * ϖ ^ n := rfl

/-- Evaluation of `(teichmullerSeriesEquiv hϖ).symm` as `ϖ`-adic Teichmüller digits. -/
@[simp, grind =] theorem teichmullerSeriesEquiv_symm_apply (hϖ : Irreducible ϖ) (x : 𝒪[K]) (n : ℕ) :
    (teichmullerSeriesEquiv hϖ).symm x n = teichmullerDigit hϖ n x := rfl

/-- When `𝓀[K]` carries the discrete topology, Teichmüller series summation `c ↦ ∑ ω_K(c_n) ϖ^n`
is continuous for the product topology on `ℕ → 𝓀[K]` and the valuation topology on `𝒪[K]`. -/
theorem continuous_teichmullerSeriesEquiv [TopologicalSpace 𝓀[K]] [DiscreteTopology 𝓀[K]]
    (hϖ : Irreducible ϖ) : Continuous (teichmullerSeriesEquiv hϖ) := by
  have hadic : IsAdic 𝓂[K] := isAdic_maximalIdeal K
  rw [continuous_iff_continuousAt]; intro c₀; rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  refine hadic.hasBasis_nhds_zero.tendsto_right_iff.mpr fun N _ ↦ ?_
  have hev : ∀ᶠ c : ℕ → 𝓀[K] in 𝓝 c₀, ∀ n ∈ Finset.range N, c n = c₀ n := by
    rw [Filter.eventually_all_finset]
    intro n _
    have ht := (continuous_apply n : Continuous fun c : ℕ → 𝓀[K] ↦ c n).continuousAt (x := c₀)
    rwa [ContinuousAt, nhds_discrete 𝓀[K], tendsto_pure] at ht
  filter_upwards [hev] with c hc
  have hsum_eq : (∑ n ∈ Finset.range N, teichmullerLift K (c n) * ϖ ^ n) =
      ∑ n ∈ Finset.range N, teichmullerLift K (c₀ n) * ϖ ^ n :=
    Finset.sum_congr rfl fun n hn ↦ by rw [hc n hn]
  have h1 := tsum_sub_sum_teichmullerLift_mul_pow_mem_maximalIdeal_pow hϖ c N
  have h2 := tsum_sub_sum_teichmullerLift_mul_pow_mem_maximalIdeal_pow hϖ c₀ N
  rw [hsum_eq] at h1
  have hsub : teichmullerSeriesEquiv hϖ c - teichmullerSeriesEquiv hϖ c₀ =
      ((∑' n, teichmullerLift K (c n) * ϖ ^ n) -
        ∑ n ∈ Finset.range N, teichmullerLift K (c₀ n) * ϖ ^ n) -
      ((∑' n, teichmullerLift K (c₀ n) * ϖ ^ n) -
        ∑ n ∈ Finset.range N, teichmullerLift K (c₀ n) * ϖ ^ n) := by
    simp only [teichmullerSeriesEquiv_apply]; ring
  change teichmullerSeriesEquiv hϖ c - teichmullerSeriesEquiv hϖ c₀ ∈ 𝓂[K] ^ N
  rw [hsub]
  exact (𝓂[K] ^ N).sub_mem h1 h2

/-- Homeomorphism `(ℕ → 𝓀[K]) ≃ₜ 𝒪[K]` between the product of discrete copies of `𝓀[K]` and the
compact integer ring `𝒪[K]`, induced by Teichmüller series summation. -/
noncomputable def teichmullerSeriesHomeomorph [TopologicalSpace 𝓀[K]] [DiscreteTopology 𝓀[K]]
    (hϖ : Irreducible ϖ) : (ℕ → 𝓀[K]) ≃ₜ 𝒪[K] :=
  ⟨teichmullerSeriesEquiv hϖ, continuous_teichmullerSeriesEquiv hϖ,
    (continuous_teichmullerSeriesEquiv hϖ).continuous_symm_of_equiv_compact_to_t2⟩

/-- Evaluation of `teichmullerSeriesHomeomorph hϖ` as a Teichmüller series in `𝒪[K]`. -/
@[simp, grind =]
theorem teichmullerSeriesHomeomorph_apply [TopologicalSpace 𝓀[K]] [DiscreteTopology 𝓀[K]]
    (hϖ : Irreducible ϖ) (c : ℕ → 𝓀[K]) :
    teichmullerSeriesHomeomorph hϖ c = ∑' n, teichmullerLift K (c n) * ϖ ^ n := rfl

/-- Evaluation of `(teichmullerSeriesHomeomorph hϖ).symm` as `ϖ`-adic Teichmüller digits. -/
@[simp, grind =]
theorem teichmullerSeriesHomeomorph_symm_apply [TopologicalSpace 𝓀[K]] [DiscreteTopology 𝓀[K]]
    (hϖ : Irreducible ϖ) (x : 𝒪[K]) (n : ℕ) :
    (teichmullerSeriesHomeomorph hϖ).symm x n = teichmullerDigit hϖ n x := rfl

/-- The underlying bijection of `teichmullerSeriesHomeomorph hϖ` is `teichmullerSeriesEquiv hϖ`. -/
@[simp, grind =]
theorem toEquiv_teichmullerSeriesHomeomorph [TopologicalSpace 𝓀[K]] [DiscreteTopology 𝓀[K]]
    (hϖ : Irreducible ϖ) :
    (teichmullerSeriesHomeomorph hϖ).toEquiv = teichmullerSeriesEquiv hϖ := rfl

end Expansion

/-! ### 4. Concrete mixed-characteristic Teichmüller witnesses on `ℚ_[5]` -/

section PadicWitnesses

/-- Concrete `[Nontrivial]` witness in `𝒪[ℚ_[5]]` with uniformizer `5`: the integer `4 ∈ 𝒪[ℚ_[5]]`
has Teichmüller expansion `4 = -1 + 5 * 1 = ω(4) + ω(1) * 5`, so its `5`-adic Teichmüller digits
are `d_0(4) = 4`, `d_1(4) = 1`, and `d_{n + 2}(4) = 0`. -/
theorem exists_nontrivial_teichmullerDigit_padic_five :
    ∃ (p : ℕ) (_ : Fact p.Prime) (ϖ : 𝒪[ℚ_[p]]) (hϖ : Irreducible ϖ) (x : 𝒪[ℚ_[p]]),
      p = 5 ∧ Nontrivial 𝒪[ℚ_[p]] ∧
      teichmullerDigit hϖ 0 x = 4 ∧
      teichmullerDigit hϖ 1 x = 1 ∧
      ∀ n : ℕ, teichmullerDigit hϖ (n + 2) x = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hϖ : Irreducible (5 : 𝒪[ℚ_[5]]) := Padic.irreducible_natCast_self 5
  have h4 : (4 : 𝒪[ℚ_[5]]) =
      teichmullerLift ℚ_[5] 4 + (5 : 𝒪[ℚ_[5]]) * teichmullerLift ℚ_[5] 1 := by
    rw [Padic.teichmullerLift_padic_five_four, map_one]; norm_num
  refine ⟨5, inferInstance, (5 : 𝒪[ℚ_[5]]), hϖ, (4 : 𝒪[ℚ_[5]]), rfl, inferInstance, ?_, ?_, ?_⟩
  · have hmem : (5 : 𝒪[ℚ_[5]]) ∈ 𝓂[ℚ_[5]] :=
      hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self _
    rw [teichmullerDigit_zero, h4, map_one, mul_one, map_add, residue_teichmullerLift,
      (residue_eq_zero_iff _).mpr hmem, add_zero]
  · rw [h4, teichmullerDigit_teichmullerLift_add_mul_succ, teichmullerDigit_teichmullerLift]; rfl
  · intro n; rw [h4, show n + 2 = (n + 1) + 1 from rfl,
      teichmullerDigit_teichmullerLift_add_mul_succ, teichmullerDigit_teichmullerLift]; simp

/-- Non-tautology witness in mixed characteristic: on the nontrivial local field `ℚ_[5]`, the
zero-preserving Teichmüller lift `teichmullerLift ℚ_[5]` is *not* additive
(`ω(1 + 1) ≠ ω(1) + ω(1)`), showing that the equal-characteristic hypothesis `[CharP K p]` in
`teichmullerLift_add` is essential. -/
theorem exists_nontrivial_not_teichmullerLift_add :
    ∃ (p : ℕ) (_ : Fact p.Prime) (a b : 𝓀[ℚ_[p]]),
      p = 5 ∧ Nontrivial ℚ_[p] ∧
      teichmullerLift ℚ_[p] (a + b) ≠ teichmullerLift ℚ_[p] a + teichmullerLift ℚ_[p] b := by
  let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨5, inferInstance, 1, 1, rfl, inferInstance, fun h ↦ ?_⟩
  have hsq : teichmullerLift ℚ_[5] (1 + 1) ^ 2 = -1 := by
    simpa only [one_add_one_eq_two] using Padic.teichmullerLift_padic_five_two_sq
  rw [h, map_one] at hsq
  have hcoe : (((1 + 1 : 𝒪[ℚ_[5]]) ^ 2 : 𝒪[ℚ_[5]]) : ℚ_[5]) = ((-1 : 𝒪[ℚ_[5]]) : ℚ_[5]) :=
    congrArg Subtype.val hsq
  push_cast at hcoe
  norm_num at hcoe

end PadicWitnesses

/-! ### 5. Equal-characteristic Teichmüller ring hom and Laurent-series topological isomorphism -/

section EqualCharRingHom

variable (K : Type*) [Field K] [ValuativeRel K]
variable {p : ℕ}

/-- If a valuative field `K` has characteristic `p`, then its valuation ring `𝒪[K]` also has
characteristic `p`. -/
theorem charP_integerRing_of_charP [CharP K p] : CharP 𝒪[K] p :=
  ⟨fun n ↦ by rw [← Subtype.coe_inj, Subring.coe_natCast, ZeroMemClass.coe_zero,
    CharP.cast_eq_zero_iff K p]⟩

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- In an equal-characteristic nonarchimedean local field `K` of prime characteristic `p`, the
residue field `𝓀[K]` also has characteristic `p`. -/
theorem charP_residueField_of_charP [Fact p.Prime] [CharP K p] : CharP 𝓀[K] p := by
  have : CharP 𝒪[K] p := charP_integerRing_of_charP (p := p) K
  have hp : (p : 𝓀[K]) = 0 := by rw [← map_natCast (residue 𝒪[K]), CharP.cast_eq_zero, map_zero]
  have heq : ringChar 𝓀[K] = p :=
    (Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar 𝓀[K]) Fact.out).mp (ringChar.dvd hp)
  exact heq ▸ ringChar.charP 𝓀[K]

/-- In an equal-characteristic nonarchimedean local field `K` of prime characteristic `p`,
`ringChar 𝓀[K] = p`. -/
theorem ringChar_residueField_eq_of_charP [Fact p.Prime] [CharP K p] : ringChar 𝓀[K] = p :=
  @ringChar.eq 𝓀[K] _ p (charP_residueField_of_charP (p := p) K)

variable {K} in
/-- In an equal-characteristic nonarchimedean local field `K` of prime characteristic `p`, the
zero-preserving Teichmüller lift `ω_K : 𝓀[K] →*₀ 𝒪[K]` is additive. -/
theorem teichmullerLift_add [Fact p.Prime] [CharP K p] (a b : 𝓀[K]) :
    teichmullerLift K (a + b) = teichmullerLift K a + teichmullerLift K b := by
  have : CharP 𝒪[K] p := charP_integerRing_of_charP (p := p) K
  have : CharP 𝓀[K] p := charP_residueField_of_charP (p := p) K
  symm
  rw [eq_teichmullerLift_iff]
  refine ⟨by rw [map_add, residue_teichmullerLift, residue_teichmullerLift], ?_⟩
  classical
  let _ := Fintype.ofFinite 𝓀[K]
  obtain ⟨n, _, hn⟩ := FiniteField.card 𝓀[K] p
  rw [Nat.card_eq_fintype_card, hn, add_pow_char_pow, ← hn, ← Nat.card_eq_fintype_card,
    teichmullerLift_pow_natCard, teichmullerLift_pow_natCard]

variable [Fact p.Prime] [CharP K p]

/-- Bundled Teichmüller ring homomorphism `ω_K : 𝓀[K] →+* 𝒪[K]` of an equal-characteristic
nonarchimedean local field `K` of prime characteristic `p`. -/
noncomputable def teichmullerRingHom : 𝓀[K] →+* 𝒪[K] :=
  { teichmullerLift K with map_add' := teichmullerLift_add (K := K) (p := p) }

/-- Evaluation of `teichmullerRingHom K` agrees with the multiplicative Teichmüller lift
`teichmullerLift K`. -/
@[simp] theorem teichmullerRingHom_apply (a : 𝓀[K]) :
    teichmullerRingHom K (p := p) a = teichmullerLift K a := rfl

/-- Bundled Teichmüller field embedding `𝓀[K] →+* K` of an equal-characteristic nonarchimedean
local field `K` of prime characteristic `p`. -/
noncomputable def teichmullerFieldHom : 𝓀[K] →+* K :=
  (Subring.subtype 𝒪[K]).comp (teichmullerRingHom K (p := p))

/-- Defining formula for `teichmullerFieldHom`. -/
theorem teichmullerFieldHom_def :
    teichmullerFieldHom K (p := p) = (Subring.subtype 𝒪[K]).comp (teichmullerRingHom K (p := p)) :=
  rfl

/-- Evaluation of `teichmullerFieldHom K` agrees with the coerced Teichmüller lift
`(teichmullerLift K a : K)`. -/
@[simp] theorem teichmullerFieldHom_apply (a : 𝓀[K]) :
    teichmullerFieldHom K (p := p) a = (teichmullerLift K a : K) := rfl

/-- `residue 𝒪[K] ∘ teichmullerRingHom K = id` as ring homomorphisms on `𝓀[K]`. -/
@[simp] theorem residue_comp_teichmullerRingHom :
    (residue 𝒪[K]).comp (teichmullerRingHom K (p := p)) = RingHom.id 𝓀[K] := by
  ext a; exact residue_teichmullerLift K a

/-- The Teichmüller ring homomorphism `teichmullerRingHom K : 𝓀[K] →+* 𝒪[K]` is injective. -/
theorem injective_teichmullerRingHom :
    Function.Injective (teichmullerRingHom K (p := p)) :=
  Function.LeftInverse.injective (residue_teichmullerLift K)

/-- The Teichmüller field homomorphism `teichmullerFieldHom K : 𝓀[K] →+* K` is injective. -/
theorem injective_teichmullerFieldHom :
    Function.Injective (teichmullerFieldHom K (p := p)) :=
  (teichmullerFieldHom K (p := p)).injective

end EqualCharRingHom

section EqualCharPowerSeriesAndLaurent

open scoped TauCeti.PowerSeries.WithValuationTopology

/-- For any discrete field `k`, the valuation topology `TauCeti.PowerSeries.WithValuationTopology`
on `k⟦X⟧` coincides with the coefficientwise product topology `PowerSeries.WithPiTopology`. -/
theorem powerSeries_valuationTopology_eq_piTopology (k : Type*) [Field k]
    [TopologicalSpace k] [DiscreteTopology k] :
    TauCeti.PowerSeries.WithValuationTopology.instTopologicalSpace (K := k) =
      PowerSeries.WithPiTopology.instTopologicalSpace k := by
  refine TopologicalSpace.ext_nhds fun g ↦ le_antisymm ?_ ?_
  · change Tendsto id
      (@nhds (k⟦X⟧) TauCeti.PowerSeries.WithValuationTopology.instTopologicalSpace g)
      (@nhds (k⟦X⟧) (PowerSeries.WithPiTopology.instTopologicalSpace k) g)
    let _ := TauCeti.PowerSeries.WithValuationTopology.instTopologicalSpace (K := k)
    have h1 := (TauCeti.PowerSeries.WithValuationTopology.tendsto_iff_coeff id g).mp tendsto_id
    exact (@PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto k _ _ (k⟦X⟧) id (𝓝 g) g).mpr
      fun d ↦ by rw [nhds_discrete k, tendsto_pure]; exact h1 d
  · change Tendsto id
      (@nhds (k⟦X⟧) (PowerSeries.WithPiTopology.instTopologicalSpace k) g)
      (@nhds (k⟦X⟧) TauCeti.PowerSeries.WithValuationTopology.instTopologicalSpace g)
    let _ := PowerSeries.WithPiTopology.instTopologicalSpace k
    have h2 := (@PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto k _ _ (k⟦X⟧) id (𝓝 g) g).mp
      tendsto_id
    exact (@TauCeti.PowerSeries.WithValuationTopology.tendsto_iff_coeff k _ (k⟦X⟧) (𝓝 g) id g).mpr
      fun d ↦ by have hd := h2 d; rwa [nhds_discrete k, tendsto_pure] at hd

private theorem isOpenEmbedding_powerSeries_coe (k : Type*) [Field k] :
    IsOpenEmbedding (fun f : k⟦X⟧ ↦ (f : k⸨X⸩)) := by
  refine ⟨TauCeti.PowerSeries.WithValuationTopology.isEmbedding_coe, ?_⟩
  have hrange : Set.range (fun f : k⟦X⟧ ↦ (f : k⸨X⸩)) =
      ((_root_.LaurentSeries.powerSeries_as_subring k : Subring k⸨X⸩) : Set k⸨X⸩) := by
    ext g; simp [_root_.LaurentSeries.powerSeries_as_subring]
  rw [hrange]
  exact Huber.LaurentSeries.isOpen_powerSeries_as_subring k

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {p : ℕ} [Fact p.Prime] [CharP K p]
variable {ϖ : 𝒪[K]}

/-- Ring isomorphism `Φ_ϖ^+ : 𝓀[K]⟦X⟧ ≃+* 𝒪[K]` for an equal-characteristic nonarchimedean local
field `K` of prime characteristic `p` with uniformizer `ϖ ∈ 𝒪[K]`, sending `∑ c_n X^n` to
`∑ ω_K(c_n) ϖ^n` with inverse `x ↦ ∑ d_{ϖ, n}(x) X^n`. -/
noncomputable def powerSeriesEquivIntegerRing (hϖ : Irreducible ϖ) : 𝓀[K]⟦X⟧ ≃+* 𝒪[K] where
  toFun f := ∑' n, teichmullerLift K (PowerSeries.coeff n f) * ϖ ^ n
  invFun x := PowerSeries.mk fun n ↦ teichmullerDigit hϖ n x
  left_inv f := by ext n; rw [PowerSeries.coeff_mk, teichmullerDigit_tsum_teichmullerLift_mul_pow]
  right_inv x := by simp only [PowerSeries.coeff_mk, tsum_teichmullerDigit]
  map_add' f g := by
    rw [← (summable_teichmullerLift_mul_pow hϖ fun n ↦ PowerSeries.coeff n f).tsum_add
      (summable_teichmullerLift_mul_pow hϖ fun n ↦ PowerSeries.coeff n g)]
    exact tsum_congr fun n ↦ by rw [map_add, teichmullerLift_add (K := K) (p := p), add_mul]
  map_mul' f g := by
    have hadic : IsAdic 𝓂[K] := isAdic_maximalIdeal K
    have : NonarchimedeanRing 𝒪[K] := hadic ▸ 𝓂[K].nonarchimedean
    have hf := summable_teichmullerLift_mul_pow hϖ fun n ↦ PowerSeries.coeff n f
    have hg := summable_teichmullerLift_mul_pow hϖ fun n ↦ PowerSeries.coeff n g
    have hfg : Summable fun kl : ℕ × ℕ ↦
        (teichmullerLift K (PowerSeries.coeff kl.1 f) * ϖ ^ kl.1) *
          (teichmullerLift K (PowerSeries.coeff kl.2 g) * ϖ ^ kl.2) := by
      have htop : IsTopologicalAddGroup K := inferInstance
      let _ : UniformSpace K := @IsTopologicalAddGroup.rightUniformSpace K _ _ htop
      have _ : IsUniformAddGroup K := @isUniformAddGroup_of_addCommGroup K _ _ htop
      exact hf.mul_of_nonarchimedean hg
    rw [hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hfg]
    refine tsum_congr fun n ↦ ?_
    rw [PowerSeries.coeff_mul, ← teichmullerRingHom_apply K (p := p), map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add,
      teichmullerRingHom_apply K (p := p), map_mul]
    ring

/-- Evaluation of `powerSeriesEquivIntegerRing hϖ` as a Teichmüller power series in `𝒪[K]`. -/
@[grind =] theorem powerSeriesEquivIntegerRing_apply (hϖ : Irreducible ϖ) (f : 𝓀[K]⟦X⟧) :
    powerSeriesEquivIntegerRing (p := p) hϖ f =
      ∑' n, teichmullerLift K (PowerSeries.coeff n f) * ϖ ^ n := rfl

/-- Evaluation of `(powerSeriesEquivIntegerRing hϖ).symm` as the formal power series of Teichmüller
digits. -/
@[grind =] theorem powerSeriesEquivIntegerRing_symm_apply (hϖ : Irreducible ϖ) (x : 𝒪[K]) :
    (powerSeriesEquivIntegerRing (p := p) hϖ).symm x =
      PowerSeries.mk fun n ↦ teichmullerDigit hϖ n x := rfl

/-- The `n`-th coefficient of `(powerSeriesEquivIntegerRing hϖ).symm x` is the `n`-th Teichmüller
digit `teichmullerDigit hϖ n x`. -/
@[simp] theorem coeff_powerSeriesEquivIntegerRing_symm (hϖ : Irreducible ϖ) (x : 𝒪[K]) (n : ℕ) :
    PowerSeries.coeff n ((powerSeriesEquivIntegerRing (p := p) hϖ).symm x) =
      teichmullerDigit hϖ n x := by
  rw [powerSeriesEquivIntegerRing_symm_apply, PowerSeries.coeff_mk]

/-- `powerSeriesEquivIntegerRing hϖ` sends the constant series `PowerSeries.C a` to
`teichmullerRingHom K a`. -/
@[simp] theorem powerSeriesEquivIntegerRing_C (hϖ : Irreducible ϖ) (a : 𝓀[K]) :
    powerSeriesEquivIntegerRing (p := p) hϖ (PowerSeries.C a) = teichmullerRingHom K (p := p) a :=
  by rw [powerSeriesEquivIntegerRing_apply,
    tsum_eq_single 0 fun n hn ↦ by simp [PowerSeries.coeff_C, hn]]; simp

/-- `powerSeriesEquivIntegerRing hϖ` sends the indeterminate `PowerSeries.X` to `ϖ`. -/
@[simp] theorem powerSeriesEquivIntegerRing_X (hϖ : Irreducible ϖ) :
    powerSeriesEquivIntegerRing (p := p) hϖ PowerSeries.X = ϖ := by
  rw [powerSeriesEquivIntegerRing_apply, tsum_eq_single 1 (fun n hn ↦ by
    rw [PowerSeries.coeff_X, ite_eq_right hn, map_zero, zero_mul])]; simp

/-- `(powerSeriesEquivIntegerRing hϖ).symm` sends the uniformizer `ϖ` to `PowerSeries.X`. -/
@[simp] theorem powerSeriesEquivIntegerRing_symm_uniformizer (hϖ : Irreducible ϖ) :
    (powerSeriesEquivIntegerRing (p := p) hϖ).symm ϖ = PowerSeries.X :=
  (powerSeriesEquivIntegerRing (p := p) hϖ).injective
    (by rw [RingEquiv.apply_symm_apply, powerSeriesEquivIntegerRing_X])

/-- `(powerSeriesEquivIntegerRing hϖ).symm` sends `teichmullerLift K a` to `PowerSeries.C a`. -/
@[simp] theorem powerSeriesEquivIntegerRing_symm_teichmullerLift (hϖ : Irreducible ϖ) (a : 𝓀[K]) :
    (powerSeriesEquivIntegerRing (p := p) hϖ).symm (teichmullerLift K a) = PowerSeries.C a :=
  (powerSeriesEquivIntegerRing (p := p) hϖ).injective (by
    rw [RingEquiv.apply_symm_apply, powerSeriesEquivIntegerRing_C, teichmullerRingHom_apply])

/-- Continuity of `powerSeriesEquivIntegerRing hϖ : 𝓀[K]⟦X⟧ → 𝒪[K]` with respect to the valuation
topology on `𝓀[K]⟦X⟧`. -/
theorem continuous_powerSeriesEquivIntegerRing (hϖ : Irreducible ϖ) :
    Continuous (powerSeriesEquivIntegerRing (p := p) hϖ) := by
  have hadic : IsAdic 𝓂[K] := isAdic_maximalIdeal K
  rw [continuous_iff_continuousAt]; intro f₀; rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  refine hadic.hasBasis_nhds_zero.tendsto_right_iff.mpr fun N _ ↦ ?_
  filter_upwards [(TauCeti.PowerSeries.WithValuationTopology.tendsto_iff_X_pow_dvd id f₀).mp
    tendsto_id N] with f ⟨g, hg⟩
  have hsub : f - f₀ = PowerSeries.X ^ N * g := hg
  rw [← map_sub, hsub, map_mul, map_pow, powerSeriesEquivIntegerRing_X]
  exact Ideal.mul_mem_right _ _
    (Ideal.pow_mem_pow (hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ) N)

/-- Continuity of `(powerSeriesEquivIntegerRing hϖ).symm : 𝒪[K] → 𝓀[K]⟦X⟧` with respect to the
valuation topology on `𝓀[K]⟦X⟧`. -/
theorem continuous_powerSeriesEquivIntegerRing_symm (hϖ : Irreducible ϖ) :
    Continuous (powerSeriesEquivIntegerRing (p := p) hϖ).symm := by
  have hadic : IsAdic 𝓂[K] := isAdic_maximalIdeal K
  refine continuous_of_continuousAt_zero
    (powerSeriesEquivIntegerRing (p := p) hϖ).symm.toRingHom ?_
  rw [ContinuousAt, map_zero]
  refine (TauCeti.PowerSeries.WithValuationTopology.hasBasis_nhds 0).tendsto_right_iff.mpr
    fun N _ ↦ ?_
  filter_upwards [(hadic.isOpen_pow N).mem_nhds (zero_mem _)] with x hx
  rw [SetLike.mem_coe, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hx
  rcases hx with ⟨y, rfl⟩
  simp only [sub_zero, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
    map_pow, powerSeriesEquivIntegerRing_symm_uniformizer]
  exact dvd_mul_right (PowerSeries.X ^ N) _

/-- Bundled topological ring isomorphism `𝓀[K]⟦X⟧ ≃ₜ+* 𝒪[K]` in equal characteristic `p`, where
`𝓀[K]⟦X⟧` carries `TauCeti.PowerSeries.WithValuationTopology`. -/
noncomputable def powerSeriesContinuousRingEquiv (hϖ : Irreducible ϖ) : 𝓀[K]⟦X⟧ ≃ₜ+* 𝒪[K] :=
  ⟨powerSeriesEquivIntegerRing (p := p) hϖ, continuous_powerSeriesEquivIntegerRing (p := p) hϖ,
    continuous_powerSeriesEquivIntegerRing_symm (p := p) hϖ⟩

/-- Evaluation of `powerSeriesContinuousRingEquiv hϖ` agrees with `powerSeriesEquivIntegerRing hϖ`.
-/
@[simp] theorem powerSeriesContinuousRingEquiv_apply (hϖ : Irreducible ϖ) (f : 𝓀[K]⟦X⟧) :
    powerSeriesContinuousRingEquiv (p := p) hϖ f = powerSeriesEquivIntegerRing (p := p) hϖ f := rfl

/-- Evaluation of `(powerSeriesContinuousRingEquiv hϖ).symm` agrees with
`(powerSeriesEquivIntegerRing hϖ).symm`. -/
@[simp] theorem powerSeriesContinuousRingEquiv_symm_apply (hϖ : Irreducible ϖ) (x : 𝒪[K]) :
    (powerSeriesContinuousRingEquiv (p := p) hϖ).symm x =
      (powerSeriesEquivIntegerRing (p := p) hϖ).symm x := rfl

/-- The underlying `RingEquiv` of `powerSeriesContinuousRingEquiv hϖ` is
`powerSeriesEquivIntegerRing hϖ`. -/
@[simp] theorem toRingEquiv_powerSeriesContinuousRingEquiv (hϖ : Irreducible ϖ) :
    (powerSeriesContinuousRingEquiv (p := p) hϖ).toRingEquiv =
      powerSeriesEquivIntegerRing (p := p) hϖ := rfl

/-- Fraction-field extension of `powerSeriesEquivIntegerRing` to a field isomorphism
`Φ_ϖ : 𝓀[K]⸨X⸩ ≃+* K` in equal characteristic `p`. -/
noncomputable def laurentSeriesRingEquiv (hϖ : Irreducible ϖ) : 𝓀[K]⸨X⸩ ≃+* K :=
  IsFractionRing.ringEquivOfRingEquiv (powerSeriesEquivIntegerRing (p := p) hϖ)

/-- Defining formula for `laurentSeriesRingEquiv`. -/
theorem laurentSeriesRingEquiv_def (hϖ : Irreducible ϖ) :
    laurentSeriesRingEquiv (p := p) hϖ =
      IsFractionRing.ringEquivOfRingEquiv (powerSeriesEquivIntegerRing (p := p) hϖ) := rfl

/-- On formal power series `f : 𝓀[K]⟦X⟧`, `laurentSeriesRingEquiv hϖ` agrees with
`powerSeriesEquivIntegerRing hϖ`. -/
@[simp] theorem laurentSeriesRingEquiv_coe_powerSeries (hϖ : Irreducible ϖ) (f : 𝓀[K]⟦X⟧) :
    laurentSeriesRingEquiv (p := p) hϖ (f : 𝓀[K]⸨X⸩) =
      (powerSeriesEquivIntegerRing (p := p) hϖ f : K) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := 𝓀[K]⸨X⸩) (L := K)
    (powerSeriesEquivIntegerRing (p := p) hϖ) f

/-- On integral elements `x : 𝒪[K]`, `(laurentSeriesRingEquiv hϖ).symm` agrees with
`(powerSeriesEquivIntegerRing hϖ).symm`. -/
@[simp] theorem laurentSeriesRingEquiv_symm_coe_integer (hϖ : Irreducible ϖ) (x : 𝒪[K]) :
    (laurentSeriesRingEquiv (p := p) hϖ).symm (x : K) =
      ((powerSeriesEquivIntegerRing (p := p) hϖ).symm x : 𝓀[K]⸨X⸩) := by
  apply (laurentSeriesRingEquiv (p := p) hϖ).injective
  rw [RingEquiv.apply_symm_apply, laurentSeriesRingEquiv_coe_powerSeries,
    RingEquiv.apply_symm_apply]

/-- `laurentSeriesRingEquiv hϖ` maps the formal variable `X ∈ 𝓀[K]⸨X⸩` to `(ϖ : K)`. -/
theorem laurentSeriesRingEquiv_X (hϖ : Irreducible ϖ) :
    laurentSeriesRingEquiv (p := p) hϖ ((PowerSeries.X : 𝓀[K]⟦X⟧) : 𝓀[K]⸨X⸩) = (ϖ : K) := by
  rw [laurentSeriesRingEquiv_coe_powerSeries, powerSeriesEquivIntegerRing_X]

/-- `laurentSeriesRingEquiv hϖ` maps `HahnSeries.single 1 1` (the monomial `X`) to `(ϖ : K)`. -/
@[simp] theorem laurentSeriesRingEquiv_single_one (hϖ : Irreducible ϖ) :
    laurentSeriesRingEquiv (p := p) hϖ (HahnSeries.single 1 1) = (ϖ : K) := by
  rw [← HahnSeries.ofPowerSeries_X, laurentSeriesRingEquiv_X]

/-- `laurentSeriesRingEquiv hϖ` maps a constant series `C a ∈ 𝓀[K]⸨X⸩` to the Teichmüller field
lift of `a`. -/
theorem laurentSeriesRingEquiv_C (hϖ : Irreducible ϖ) (a : 𝓀[K]) :
    laurentSeriesRingEquiv (p := p) hϖ ((PowerSeries.C a : 𝓀[K]⟦X⟧) : 𝓀[K]⸨X⸩) =
      teichmullerFieldHom K (p := p) a := by
  rw [laurentSeriesRingEquiv_coe_powerSeries, powerSeriesEquivIntegerRing_C,
    teichmullerFieldHom_apply, teichmullerRingHom_apply]

/-- `laurentSeriesRingEquiv hϖ` maps `HahnSeries.single 0 a` to `teichmullerFieldHom K a`. -/
@[simp] theorem laurentSeriesRingEquiv_single_zero (hϖ : Irreducible ϖ) (a : 𝓀[K]) :
    laurentSeriesRingEquiv (p := p) hϖ (HahnSeries.single 0 a) =
      teichmullerFieldHom K (p := p) a := by
  rw [← HahnSeries.C_apply, ← HahnSeries.ofPowerSeries_C, laurentSeriesRingEquiv_C]

/-- `(laurentSeriesRingEquiv hϖ).symm` maps `(ϖ : K)` to the formal variable `X ∈ 𝓀[K]⸨X⸩`. -/
theorem laurentSeriesRingEquiv_symm_uniformizer (hϖ : Irreducible ϖ) :
    (laurentSeriesRingEquiv (p := p) hϖ).symm (ϖ : K) = ((PowerSeries.X : 𝓀[K]⟦X⟧) : 𝓀[K]⸨X⸩) := by
  simp

/-- Continuity of `laurentSeriesRingEquiv hϖ : 𝓀[K]⸨X⸩ → K`. -/
theorem continuous_laurentSeriesRingEquiv (hϖ : Irreducible ϖ) :
    Continuous (laurentSeriesRingEquiv (p := p) hϖ) := by
  refine continuous_of_continuousAt_zero (laurentSeriesRingEquiv (p := p) hϖ).toRingHom ?_
  have hi : IsOpenEmbedding (fun f : 𝓀[K]⟦X⟧ ↦ (f : 𝓀[K]⸨X⸩)) :=
    isOpenEmbedding_powerSeries_coe 𝓀[K]
  have hcont :
      Continuous (laurentSeriesRingEquiv (p := p) hϖ ∘ fun f : 𝓀[K]⟦X⟧ ↦ (f : 𝓀[K]⸨X⸩)) := by
    have heq : (laurentSeriesRingEquiv (p := p) hϖ ∘ fun f : 𝓀[K]⟦X⟧ ↦ (f : 𝓀[K]⸨X⸩)) =
        Subtype.val ∘ powerSeriesEquivIntegerRing (p := p) hϖ :=
      funext (laurentSeriesRingEquiv_coe_powerSeries (p := p) hϖ)
    rw [heq]
    exact continuous_subtypeVal.comp (continuous_powerSeriesEquivIntegerRing (p := p) hϖ)
  have hnhds : Filter.map (fun f : 𝓀[K]⟦X⟧ ↦ (f : 𝓀[K]⸨X⸩)) (𝓝 0) = 𝓝 0 := by
    simpa using hi.map_nhds_eq 0
  rw [ContinuousAt, map_zero, ← hnhds, Filter.tendsto_map'_iff]
  have hc := hcont.continuousAt (x := 0)
  rw [ContinuousAt] at hc
  simpa only [Function.comp_apply, map_zero, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] using hc

/-- Continuity of `(laurentSeriesRingEquiv hϖ).symm : K → 𝓀[K]⸨X⸩`. -/
theorem continuous_laurentSeriesRingEquiv_symm (hϖ : Irreducible ϖ) :
    Continuous (laurentSeriesRingEquiv (p := p) hϖ).symm := by
  refine continuous_of_continuousAt_zero (laurentSeriesRingEquiv (p := p) hϖ).symm.toRingHom ?_
  have hi : IsOpenEmbedding (Subtype.val : 𝒪[K] → K) := by
    simpa only [TauCeti.coe_ofId_integer] using TauCeti.isOpenEmbedding_ofId_integer (E := K)
  have hcont :
      Continuous ((laurentSeriesRingEquiv (p := p) hϖ).symm ∘ (Subtype.val : 𝒪[K] → K)) := by
    have heq : ((laurentSeriesRingEquiv (p := p) hϖ).symm ∘ (Subtype.val : 𝒪[K] → K)) =
        (fun f : 𝓀[K]⟦X⟧ ↦ (f : 𝓀[K]⸨X⸩)) ∘ (powerSeriesEquivIntegerRing (p := p) hϖ).symm :=
      funext (laurentSeriesRingEquiv_symm_coe_integer (p := p) hϖ)
    rw [heq]
    exact TauCeti.PowerSeries.WithValuationTopology.isInducing_coe.continuous.comp
      (continuous_powerSeriesEquivIntegerRing_symm (p := p) hϖ)
  have hnhds : Filter.map (Subtype.val : 𝒪[K] → K) (𝓝 0) = 𝓝 0 := by simpa using hi.map_nhds_eq 0
  rw [ContinuousAt, map_zero, ← hnhds, Filter.tendsto_map'_iff]
  have hc := hcont.continuousAt (x := 0)
  rw [ContinuousAt, Function.comp_apply, ZeroMemClass.coe_zero, map_zero] at hc
  exact hc

/-- Bundled topological ring isomorphism `Φ_ϖ : 𝓀[K]⸨X⸩ ≃ₜ+* K` between the formal Laurent-series
field over the residue field and an equal-characteristic nonarchimedean local field `K`. -/
noncomputable def laurentSeriesContinuousRingEquiv (hϖ : Irreducible ϖ) : 𝓀[K]⸨X⸩ ≃ₜ+* K :=
  ⟨laurentSeriesRingEquiv (p := p) hϖ, continuous_laurentSeriesRingEquiv (p := p) hϖ,
    continuous_laurentSeriesRingEquiv_symm (p := p) hϖ⟩

/-- Evaluation of `laurentSeriesContinuousRingEquiv hϖ` agrees with `laurentSeriesRingEquiv hϖ`. -/
@[simp] theorem laurentSeriesContinuousRingEquiv_apply (hϖ : Irreducible ϖ) (f : 𝓀[K]⸨X⸩) :
    laurentSeriesContinuousRingEquiv (p := p) hϖ f = laurentSeriesRingEquiv (p := p) hϖ f := rfl

/-- Evaluation of `(laurentSeriesContinuousRingEquiv hϖ).symm` agrees with
`(laurentSeriesRingEquiv hϖ).symm`. -/
@[simp] theorem laurentSeriesContinuousRingEquiv_symm_apply (hϖ : Irreducible ϖ) (x : K) :
    (laurentSeriesContinuousRingEquiv (p := p) hϖ).symm x =
      (laurentSeriesRingEquiv (p := p) hϖ).symm x := rfl

/-- The underlying `RingEquiv` of `laurentSeriesContinuousRingEquiv hϖ` is
`laurentSeriesRingEquiv hϖ`. -/
@[simp] theorem toRingEquiv_laurentSeriesContinuousRingEquiv (hϖ : Irreducible ϖ) :
    (laurentSeriesContinuousRingEquiv (p := p) hϖ).toRingEquiv =
      laurentSeriesRingEquiv (p := p) hϖ := rfl

/-- Valuative compatibility of the equal-characteristic Laurent-series isomorphism: for all
`f, g ∈ 𝓀[K]⸨X⸩`, `Φ_ϖ(f) ≤ᵥ Φ_ϖ(g) ↔ f ≤ᵥ g`. -/
@[simp] theorem laurentSeriesRingEquiv_vle_iff (hϖ : Irreducible ϖ) (f g : 𝓀[K]⸨X⸩) :
    laurentSeriesRingEquiv (p := p) hϖ f ≤ᵥ laurentSeriesRingEquiv (p := p) hϖ g ↔ f ≤ᵥ g := by
  have : IsNonarchimedeanLocalField (𝓀[K]⸨X⸩) := LaurentSeries.isNonarchimedeanLocalField 𝓀[K]
  have : MulArchimedean (ValueGroupWithZero (𝓀[K]⸨X⸩)) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  have : MulArchimedean (ValueGroupWithZero K) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  exact (laurentSeriesRingEquiv (p := p) hϖ).toRingHom.map_vle_map_iff_of_continuous
    (continuous_laurentSeriesRingEquiv (p := p) hϖ) f g

/-- Valuative compatibility of the equal-characteristic Laurent-series isomorphism: for all
`f, g ∈ 𝓀[K]⸨X⸩`, `f ≤ᵥ g ↔ Φ_ϖ(f) ≤ᵥ Φ_ϖ(g)`. -/
theorem vle_iff_laurentSeriesRingEquiv_vle (hϖ : Irreducible ϖ) (f g : 𝓀[K]⸨X⸩) :
    f ≤ᵥ g ↔ laurentSeriesRingEquiv (p := p) hϖ f ≤ᵥ laurentSeriesRingEquiv (p := p) hϖ g :=
  (laurentSeriesRingEquiv_vle_iff (p := p) hϖ f g).symm

end EqualCharPowerSeriesAndLaurent

/-! ### 6. Concrete equal-characteristic witness on `(ZMod p)⸨X⸩` -/

section EqualCharWitness

/-- Concrete `[Nontrivial]` equal-characteristic witness: for every prime `p`, the formal Laurent
series field `(ZMod p)⸨X⸩` is a nontrivial nonarchimedean local field of characteristic `p`
admitting a valuative topological ring isomorphism `𝓀[(ZMod p)⸨X⸩]⸨X⸩ ≃ₜ+* (ZMod p)⸨X⸩` sending
`X` to `X`. -/
theorem exists_nontrivial_equal_char_laurentSeries_iso (p : ℕ) [Fact p.Prime] :
    ∃ (_ : CharP ((ZMod p)⸨X⸩) p) (ϖ : 𝒪[(ZMod p)⸨X⸩]) (hϖ : Irreducible ϖ),
      Nontrivial ((ZMod p)⸨X⸩) ∧
      IsNonarchimedeanLocalField ((ZMod p)⸨X⸩) ∧
      laurentSeriesContinuousRingEquiv (p := p) hϖ
        ((PowerSeries.X : 𝓀[(ZMod p)⸨X⸩]⟦X⟧) : 𝓀[(ZMod p)⸨X⸩]⸨X⸩) = (ϖ : (ZMod p)⸨X⸩) ∧
      ∀ f g : 𝓀[(ZMod p)⸨X⸩]⸨X⸩,
        f ≤ᵥ g ↔ laurentSeriesContinuousRingEquiv (p := p) hϖ f ≤ᵥ
          laurentSeriesContinuousRingEquiv (p := p) hϖ g := by
  let _ : CharP ((ZMod p)⸨X⸩) p :=
    charP_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ) (R := ZMod p)) p
  let e : (ZMod p)⟦X⟧ ≃+* 𝒪[(ZMod p)⸨X⸩] :=
    (_root_.LaurentSeries.powerSeriesEquivSubring (ZMod p)).trans
      (RingEquiv.subringCongr (LaurentSeries.integer_eq_powerSeries_as_subring (ZMod p))).symm
  let ϖ : 𝒪[(ZMod p)⸨X⸩] := e PowerSeries.X
  have hϖ : Irreducible ϖ := PowerSeries.irreducible_X.map e
  exact ⟨inferInstance, ϖ, hϖ, inferInstance, inferInstance, by simp, fun f g ↦ by simp⟩

end EqualCharWitness

end TauCeti
