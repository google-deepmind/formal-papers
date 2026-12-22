module

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Flag and Triple Subspace Intersection Enumeration over Finite Fields

This module develops closed-form enumeration formulas for subspaces of a finite-dimensional
vector space $E$ over a finite field $F$ having prescribed intersection dimensions with a flag of
subspaces or with a triple of subspaces $U_1 = U_2 \sqcap U_3, U_2, U_3$:

1. **Flag subspace enumeration (`Submodule.flagSubspaceCount`)**: for an ascending chain
   $\perp = U_0 \le U_1 \le \dots \le U_s \le E$ and nondecreasing integers
   $0 = v_0 \le v_1 \le \dots \le v_s$ with $v_i \le \dim_F U_i$, counts subspaces
   $V \le U_s$ with $\dim_F V = v_s$ and $\dim_F(U_i \sqcap V) = v_i$ for $1 \le i \le s$,
   proving the one-step extension formula `Submodule.card_finrank_eq_and_inf_eq_of_le` and the
   product formula `Submodule.flagSubspaceCount_eq_prod`.
2. **Triple subspace intersection enumeration (`Submodule.tripleSubspaceCount`)**: for subspaces
   $U_2, U_3 \le E$ with $U_1 = U_2 \sqcap U_3$, counts $r$-dimensional subspaces $V \le E$
   satisfying $\dim_F(U_1 \sqcap V) = v_1$, $\dim_F(U_2 \sqcap V) = v_2$, and
   $\dim_F(U_3 \sqcap V) = v_3$:
   - Complementary trivial-intersection base case (`Submodule.tripleSubspaceCount_eq_of_isCompl`,
     `Submodule.tripleSubspaceCount_eq_ite_of_isCompl`) when $U_2 \sqcap U_3 = \perp$ and
     $\dim_F U_2 + \dim_F U_3 = \dim_F E$, via quotienting by $(U_2 \sqcap V) \sqcup (U_3 \sqcap V)$
     and identifying complements with graphs of linear equivalences counted by $|\mathrm{GL}_t(F)|$.
   - General trivial-intersection sum formula (`Submodule.tripleSubspaceCount_eq_sum_of_inf_eq_bot`)
     when $U_2 \sqcap U_3 = \perp$.
   - Line-intersection reductions (`Submodule.tripleSubspaceCount_eq_map_mkQ_of_finrank_inf_eq_one`
     for $v_1 = 1$, and `Submodule.tripleSubspaceCount_zero_eq_pow_mul`,
     `Submodule.tripleSubspaceCount_zero_eq_pow_mul_map_mkQ` for $v_1 = 0$) when
     $\dim_F(U_2 \sqcap U_3) = 1$.
   - Closed-form natural-number evaluator `Submodule.tripleInterCount` and equivalence theorem
     `Submodule.tripleSubspaceCount_eq_tripleInterCount` whenever $\dim_F(U_2 \sqcap U_3) \le 1$.
3. **Concrete witnesses**: explicit evaluation witnesses for `flagSubspaceCount` and
   `tripleSubspaceCount` on `Fin 4 → ZMod 2`.

## Main declarations

* `Submodule.flagSubspaceCount`, `Submodule.flagSubspaceCount_def`,
  `Submodule.flagSubspaceCount_zero`, `Submodule.card_finrank_eq_and_inf_eq_of_le`,
  `Submodule.flagSubspaceCount_eq_prod`: flag subspace intersection counts and product formula.
* `Submodule.tripleSubspaceCount`, `Submodule.tripleSubspaceCount_def`,
  `Submodule.tripleSubspaceCount_eq_of_isCompl`,
  `Submodule.tripleSubspaceCount_eq_ite_of_isCompl`,
  `Submodule.tripleSubspaceCount_eq_sum_of_inf_eq_bot`,
  `Submodule.tripleSubspaceCount_eq_map_mkQ_of_finrank_inf_eq_one`,
  `Submodule.tripleSubspaceCount_zero_eq_pow_mul`,
  `Submodule.tripleSubspaceCount_zero_eq_pow_mul_map_mkQ`: triple subspace intersection formulas.
* `Submodule.tripleInterCount`, `Submodule.tripleInterCount_def`,
  `Submodule.tripleSubspaceCount_eq_tripleInterCount`: closed-form evaluator and equality with
  `Submodule.tripleSubspaceCount`.
* `Submodule.flagSubspaceCount_witness_fin_four`,
  `Submodule.tripleSubspaceCount_witness_fin_four`: non-vacuity witnesses on `Fin 4 → ZMod 2`.

## References

* Xu Pan, Hao Chen, Hongwei Liu, Shengwei Liu, *Optimal Few-GHW Linear Codes and Their Subcode
  Support Weight Distributions*, arXiv:2408.10005 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset

namespace Submodule

private lemma natCard_sigma_const {α : Type*} {β : α → Type*} [Finite α] [∀ a, Finite (β a)]
    (c : ℕ) (hc : ∀ a, Nat.card (β a) = c) :
    Nat.card (Σ a, β a) = Nat.card α * c := by
  classical
  cases nonempty_fintype α
  rw [Nat.card_sigma, Finset.sum_congr rfl fun a _ ↦ hc a, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

/-! ### Flag subspace intersection enumeration -/

section FlagSubspaceCount

/-- Given a sequence of subspaces $U : \mathbb{N} \to \mathrm{Submodule}\, F\, E$ and target
dimensions $v : \mathbb{N} \to \mathbb{N}$, `flagSubspaceCount s U v` counts the subspaces
$V \le U_s$ satisfying $\dim_F V = v_s$ and $\dim_F(U_i \sqcap V) = v_i$ for all
$1 \le i \le s$. -/
noncomputable def flagSubspaceCount {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] (s : ℕ) (U : ℕ → Submodule F E) (v : ℕ → ℕ) : ℕ :=
  Nat.card {V : Submodule F E //
    V ≤ U s ∧ Module.finrank F V = v s ∧
      ∀ i, 1 ≤ i → i ≤ s → Module.finrank F ↥(U i ⊓ V) = v i}

/-- Defining equation for `flagSubspaceCount`. -/
theorem flagSubspaceCount_def {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] (s : ℕ) (U : ℕ → Submodule F E) (v : ℕ → ℕ) :
    flagSubspaceCount s U v =
      Nat.card {V : Submodule F E //
        V ≤ U s ∧ Module.finrank F V = v s ∧
          ∀ i, 1 ≤ i → i ≤ s → Module.finrank F ↥(U i ⊓ V) = v i} :=
  rfl

/-- At `s = 0`, when `U 0 = ⊥` and `v 0 = 0`, there is a unique matching subspace `⊥`. -/
theorem flagSubspaceCount_zero {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] {U : ℕ → Submodule F E} {v : ℕ → ℕ} (hU0 : U 0 = ⊥) (hv0 : v 0 = 0) :
    flagSubspaceCount 0 U v = 1 := by
  rw [flagSubspaceCount_def, Nat.card_eq_one_iff_exists]
  refine ⟨⟨⊥, hU0 ▸ le_rfl, by rw [finrank_bot, hv0], fun i hi1 hi0 ↦ by omega⟩, fun V ↦ ?_⟩
  exact Subtype.ext (le_bot_iff.mp (hU0 ▸ V.property.1))

/-- For the constant zero flag and zero target dimensions, `flagSubspaceCount` at `0` is `1`. -/
@[simp] theorem flagSubspaceCount_bot_zero {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] :
    flagSubspaceCount 0 (fun _ : ℕ ↦ (⊥ : Submodule F E)) (fun _ : ℕ ↦ 0) = 1 :=
  flagSubspaceCount_zero rfl rfl

/-- **One-Step Flag Extension Count**: for nested subspaces $V_0 \le U_0 \le U_1 \le E$ and
$\dim_F V_0 \le v_1$, the number of $v_1$-dimensional subspaces $V \le U_1$ satisfying
$U_0 \sqcap V = V_0$ is
$$q^{(\dim_F U_0 - \dim_F V_0)(v_1 - \dim_F V_0)}
\binom{\dim_F U_1 - \dim_F U_0}{v_1 - \dim_F V_0}_q.$$ -/
theorem card_finrank_eq_and_inf_eq_of_le {F E : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {V₀ U₀ U₁ : Submodule F E} (hVU : V₀ ≤ U₀) (hUU : U₀ ≤ U₁)
    {v₁ : ℕ} (hv : Module.finrank F V₀ ≤ v₁) :
    Nat.card {V : Submodule F E // V ≤ U₁ ∧ Module.finrank F V = v₁ ∧ U₀ ⊓ V = V₀} =
      Nat.card F ^ ((Module.finrank F U₀ - Module.finrank F V₀) *
        (v₁ - Module.finrank F V₀)) *
        qBinom (Nat.card F) (Module.finrank F U₁ - Module.finrank F U₀)
          (v₁ - Module.finrank F V₀) := by
  let a : Submodule F ↥U₁ := U₀.comap U₁.subtype
  let w : Submodule F ↥U₁ := V₀.comap U₁.subtype
  have hwa : w ≤ a := comap_mono hVU
  have ha_dim : Module.finrank F a = Module.finrank F U₀ :=
    (comapSubtypeEquivOfLe hUU).finrank_eq
  have hw_dim : Module.finrank F w = Module.finrank F V₀ :=
    (comapSubtypeEquivOfLe (hVU.trans hUU)).finrank_eq
  let d : ℕ := v₁ - Module.finrank F V₀
  have hcount := natCard_finrank_eq_add_and_inf_eq a w hwa d
  have hbij : Nat.card {V : Submodule F E // V ≤ U₁ ∧ Module.finrank F V = v₁ ∧ U₀ ⊓ V = V₀} =
      Nat.card {b : Submodule F ↥U₁ // Module.finrank F b = Module.finrank F w + d ∧ b ⊓ a = w} :=
    by
      refine Nat.card_congr ?_
      exact
        { toFun := fun V ↦ ⟨V.val.comap U₁.subtype,
            by
              rw [(comapSubtypeEquivOfLe V.property.1).finrank_eq, V.property.2.1, hw_dim]
              exact (Nat.add_sub_of_le hv).symm,
            by
              simp only [a, w, ← comap_inf, inf_comm V.val U₀, V.property.2.2]⟩
          invFun := fun b ↦ ⟨b.val.map U₁.subtype, map_subtype_le U₁ b.val,
            by
              rw [(equivMapOfInjective U₁.subtype U₁.injective_subtype b.val).symm.finrank_eq,
                b.property.1, hw_dim]
              exact Nat.add_sub_of_le hv,
            by
              have hU₀ : a.map U₁.subtype = U₀ := by
                rw [map_comap_subtype, inf_eq_right.mpr hUU]
              have hV₀ : w.map U₁.subtype = V₀ := by
                rw [map_comap_subtype, inf_eq_right.mpr (hVU.trans hUU)]
              rw [← hU₀, ← map_inf U₁.subtype U₁.injective_subtype, inf_comm a b.val,
                  b.property.2, hV₀]⟩
          left_inv := fun V ↦ Subtype.ext (by
            change (V.val.comap U₁.subtype).map U₁.subtype = V.val
            rw [map_comap_subtype, inf_eq_right.mpr V.property.1])
          right_inv := fun b ↦ Subtype.ext (by
            change (b.val.map U₁.subtype).comap U₁.subtype = b.val
            exact comap_map_eq_of_injective U₁.injective_subtype b.val) }
  rw [hbij, hcount, ha_dim, hw_dim, mul_comm]

private lemma flagSubspaceCount_eq_prod_aux {F E : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (s : ℕ) {U : ℕ → Submodule F E} {v : ℕ → ℕ}
    (hU_mono : Monotone U) (hU0 : U 0 = ⊥)
    (hv_mono : Monotone v) (hv0 : v 0 = 0) :
    flagSubspaceCount s U v =
      ∏ i ∈ Finset.Icc 1 s,
        Nat.card F ^ ((Module.finrank F (U (i - 1)) - v (i - 1)) * (v i - v (i - 1))) *
          qBinom (Nat.card F) (Module.finrank F (U i) - Module.finrank F (U (i - 1)))
            (v i - v (i - 1)) := by
  have : Finite E := Module.finite_of_finite F
  induction s with
  | zero =>
    rw [flagSubspaceCount_zero hU0 hv0, Finset.Icc_eq_empty_of_lt (by omega), Finset.prod_empty]
  | succ s ih =>
    let P₀ := {V' : Submodule F E //
      V' ≤ U s ∧ Module.finrank F V' = v s ∧
        ∀ i, 1 ≤ i → i ≤ s → Module.finrank F ↥(U i ⊓ V') = v i}
    let P₁ := {V : Submodule F E //
      V ≤ U (s + 1) ∧ Module.finrank F V = v (s + 1) ∧
        ∀ i, 1 ≤ i → i ≤ s + 1 → Module.finrank F ↥(U i ⊓ V) = v i}
    let Fib : P₀ → Type _ := fun V' ↦
      {V : Submodule F E // V ≤ U (s + 1) ∧ Module.finrank F V = v (s + 1) ∧ U s ⊓ V = V'.val}
    have e : P₁ ≃ Σ V' : P₀, Fib V' :=
      { toFun := fun ⟨V, hVU, hVdim, hinter⟩ ↦
          ⟨⟨U s ⊓ V, inf_le_left,
            (by
              rcases s with _ | s'
              · rw [hU0, bot_inf_eq, finrank_bot, hv0]
              · exact hinter (s' + 1) (by omega) (by omega)),
            fun i hi1 his ↦ by
              rw [← inf_assoc, inf_eq_left.mpr (hU_mono his)]
              exact hinter i hi1 (by omega)⟩,
            ⟨V, hVU, hVdim, rfl⟩⟩
        invFun := fun ⟨⟨V', hV'U, hV'dim, hV'inter⟩, ⟨V, hVU, hVdim, hinf⟩⟩ ↦
          ⟨V, hVU, hVdim, fun i hi1 his ↦ by
            rcases Nat.lt_or_eq_of_le his with hilt | rfl
            · rw [show U i ⊓ V = U i ⊓ (U s ⊓ V) by
                rw [← inf_assoc, inf_eq_left.mpr (hU_mono (by omega))], hinf]
              exact hV'inter i hi1 (by omega)
            · rw [inf_eq_right.mpr hVU, hVdim]⟩
        left_inv := fun ⟨V, _⟩ ↦ rfl
        right_inv := fun ⟨⟨V', _⟩, ⟨V, _, _, hinf⟩⟩ ↦ by cases hinf; rfl }
    let _ : Finite P₀ := Subtype.finite
    let _ : ∀ V' : P₀, Finite (Fib V') := fun _ ↦ Subtype.finite
    rw [flagSubspaceCount_def, Nat.card_congr e,
      natCard_sigma_const (Nat.card F ^ ((Module.finrank F (U s) - v s) * (v (s + 1) - v s)) *
        qBinom (Nat.card F) (Module.finrank F (U (s + 1)) - Module.finrank F (U s))
          (v (s + 1) - v s)) fun V' ↦ ?_]
    · rw [← flagSubspaceCount_def, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ s + 1),
        Nat.add_sub_cancel, mul_comm]
    · have hstep := card_finrank_eq_and_inf_eq_of_le V'.property.1 (hU_mono (Nat.le_succ s))
        (V'.property.2.1 ▸ hv_mono (Nat.le_succ s))
      rwa [V'.property.2.1] at hstep

/-- **Flag Subspace Intersection Product Formula**: for an ascending chain
$\perp = U_0 \le U_1 \le \dots \le U_s \le E$ and nondecreasing integers
$0 = v_0 \le v_1 \le \dots \le v_s$,
$$\mathrm{flagSubspaceCount}\, s\, U\, v =
\prod_{i=1}^s q^{(\dim_F U_{i-1} - v_{i-1})(v_i - v_{i-1})}
\binom{\dim_F U_i - \dim_F U_{i-1}}{v_i - v_{i-1}}_q.$$ -/
theorem flagSubspaceCount_eq_prod {F E : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (s : ℕ) {U : ℕ → Submodule F E} {v : ℕ → ℕ}
    (hU_mono : Monotone U) (hU0 : U 0 = ⊥)
    (hv_mono : Monotone v) (hv0 : v 0 = 0) :
    flagSubspaceCount s U v =
      ∏ i ∈ Finset.Icc 1 s,
        Nat.card F ^ ((Module.finrank F (U (i - 1)) - v (i - 1)) * (v i - v (i - 1))) *
          qBinom (Nat.card F) (Module.finrank F (U i) - Module.finrank F (U (i - 1)))
            (v i - v (i - 1)) :=
  flagSubspaceCount_eq_prod_aux s hU_mono hU0 hv_mono hv0

end FlagSubspaceCount

/-! ### Triple subspace intersection enumeration -/

section TripleSubspaceCount

/-- Given subspaces $U_2, U_3 \le E$ (with $U_1 = U_2 \sqcap U_3$), `tripleSubspaceCount U₂ U₃
v₁ v₂ v₃ r` counts the $r$-dimensional subspaces $V \le E$ satisfying
$\dim_F((U_2 \sqcap U_3) \sqcap V) = v_1$, $\dim_F(U_2 \sqcap V) = v_2$, and
$\dim_F(U_3 \sqcap V) = v_3$. -/
noncomputable def tripleSubspaceCount {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] (U₂ U₃ : Submodule F E) (v₁ v₂ v₃ r : ℕ) : ℕ :=
  Nat.card {V : Submodule F E //
    Module.finrank F V = r ∧
      Module.finrank F ↥((U₂ ⊓ U₃) ⊓ V) = v₁ ∧
      Module.finrank F ↥(U₂ ⊓ V) = v₂ ∧
      Module.finrank F ↥(U₃ ⊓ V) = v₃}

/-- Defining equation for `tripleSubspaceCount`. -/
theorem tripleSubspaceCount_def {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] (U₂ U₃ : Submodule F E) (v₁ v₂ v₃ r : ℕ) :
    tripleSubspaceCount U₂ U₃ v₁ v₂ v₃ r =
      Nat.card {V : Submodule F E //
        Module.finrank F V = r ∧
          Module.finrank F ↥((U₂ ⊓ U₃) ⊓ V) = v₁ ∧
          Module.finrank F ↥(U₂ ⊓ V) = v₂ ∧
          Module.finrank F ↥(U₃ ⊓ V) = v₃} :=
  rfl

/-- At `v₁ = v₂ = v₃ = r = 0`, the unique matching subspace is `⊥`. -/
@[simp] theorem tripleSubspaceCount_zero_dim {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] (U₂ U₃ : Submodule F E) :
    tripleSubspaceCount U₂ U₃ 0 0 0 0 = 1 := by
  rw [tripleSubspaceCount_def, Nat.card_eq_one_iff_exists]
  exact ⟨⟨⊥, finrank_bot F E, by rw [inf_bot_eq, finrank_bot],
    by rw [inf_bot_eq, finrank_bot], by rw [inf_bot_eq, finrank_bot]⟩,
    fun V ↦ Subtype.ext (finrank_eq_zero.mp V.property.1)⟩

private noncomputable def linearEquivGLEquiv {F A₂ A₃ : Type*} [Field F]
    [AddCommGroup A₂] [Module F A₂] [FiniteDimensional F A₂]
    [AddCommGroup A₃] [Module F A₃] [FiniteDimensional F A₃]
    {t : ℕ} (h₂ : Module.finrank F A₂ = t) (h₃ : Module.finrank F A₃ = t) :
    (A₂ ≃ₗ[F] A₃) ≃ GL (Fin t) F :=
  let b₂ := (Module.finBasisOfFinrankEq F A₂ h₂).equivFun
  let b₃ := (Module.finBasisOfFinrankEq F A₃ h₃).equivFun
  let e₁ : (A₂ ≃ₗ[F] A₃) ≃ ((Fin t → F) ≃ₗ[F] (Fin t → F)) :=
    { toFun := fun ψ ↦ b₂.symm.trans (ψ.trans b₃)
      invFun := fun φ ↦ b₂.trans (φ.trans b₃.symm)
      left_inv := fun ψ ↦ by ext x; simp
      right_inv := fun φ ↦ by ext x; simp }
  let e₂ : GL (Fin t) F ≃ ((Fin t → F) ≃ₗ[F] (Fin t → F)) :=
    (Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin t → F))).toEquiv
  e₁.trans e₂.symm

private lemma card_linearEquiv_eq {F A₂ A₃ : Type*} [Field F] [Fintype F]
    [AddCommGroup A₂] [Module F A₂] [FiniteDimensional F A₂]
    [AddCommGroup A₃] [Module F A₃] [FiniteDimensional F A₃]
    {t : ℕ} (h₂ : Module.finrank F A₂ = t) (h₃ : Module.finrank F A₃ = t) :
    Nat.card (A₂ ≃ₗ[F] A₃) =
      ∏ i ∈ Finset.range t, (Fintype.card F ^ t - Fintype.card F ^ i) := by
  rw [Nat.card_congr (linearEquivGLEquiv h₂ h₃), Matrix.card_GL_field t,
    Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ Fintype.card F ^ t - Fintype.card F ^ i)]

private lemma sigma_linearEquiv_ext {F B₂ B₃ : Type*} [Field F]
    [AddCommGroup B₂] [Module F B₂] [AddCommGroup B₃] [Module F B₃] {t : ℕ}
    {A₂ A₂' : {A : Submodule F B₂ // Module.finrank F A = t}}
    {A₃ A₃' : {A : Submodule F B₃ // Module.finrank F A = t}}
    {ψ : A₂.val ≃ₗ[F] A₃.val} {ψ' : A₂'.val ≃ₗ[F] A₃'.val}
    (h₂ : A₂.val = A₂'.val) (h₃ : A₃.val = A₃'.val)
    (hψ : ∀ (x : B₂) (hx : x ∈ A₂.val), (ψ ⟨x, hx⟩ : B₃) = (ψ' ⟨x, h₂ ▸ hx⟩ : B₃)) :
    (⟨A₂, A₃, ψ⟩ : Σ (X : {A : Submodule F B₂ // Module.finrank F A = t})
      (Y : {A : Submodule F B₃ // Module.finrank F A = t}), X.val ≃ₗ[F] Y.val) =
      ⟨A₂', A₃', ψ'⟩ := by
  rcases A₂ with ⟨A₂, hA₂⟩; rcases A₂' with ⟨A₂', hA₂'⟩
  rcases A₃ with ⟨A₃, hA₃⟩; rcases A₃' with ⟨A₃', hA₃'⟩
  dsimp at h₂ h₃ hψ; subst h₂ h₃
  have : hA₂ = hA₂' := rfl; subst this
  have : hA₃ = hA₃' := rfl; subst this
  congr 1; congr 1; apply LinearEquiv.ext; intro x; apply Subtype.ext; exact hψ x.val x.property

private lemma fst_comp_subtype_injective {F B₂ B₃ : Type*} [Field F]
    [AddCommGroup B₂] [Module F B₂] [AddCommGroup B₃] [Module F B₃]
    {M : Submodule F (B₂ × B₃)}
    (hMinr : M ⊓ LinearMap.range (LinearMap.inr F B₂ B₃) = ⊥) :
    Function.Injective ((LinearMap.fst F B₂ B₃).comp M.subtype) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨x, y⟩, hxy⟩ hzero
  have hx : x = 0 := hzero; subst hx
  have hmem : ((0 : B₂), y) ∈ M ⊓ LinearMap.range (LinearMap.inr F B₂ B₃) := ⟨hxy, ⟨y, rfl⟩⟩
  rw [hMinr, mem_bot] at hmem; exact Subtype.ext hmem

private lemma snd_comp_subtype_injective {F B₂ B₃ : Type*} [Field F]
    [AddCommGroup B₂] [Module F B₂] [AddCommGroup B₃] [Module F B₃]
    {M : Submodule F (B₂ × B₃)}
    (hMinl : M ⊓ LinearMap.range (LinearMap.inl F B₂ B₃) = ⊥) :
    Function.Injective ((LinearMap.snd F B₂ B₃).comp M.subtype) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨x, y⟩, hxy⟩ hzero
  have hy : y = 0 := hzero; subst hy
  have hmem : (x, (0 : B₃)) ∈ M ⊓ LinearMap.range (LinearMap.inl F B₂ B₃) := ⟨hxy, ⟨x, rfl⟩⟩
  rw [hMinl, mem_bot] at hmem; exact Subtype.ext hmem

private lemma graphMap_injective {F B₂ B₃ : Type*} [Field F]
    [AddCommGroup B₂] [Module F B₂] [AddCommGroup B₃] [Module F B₃]
    (A₂ : Submodule F B₂) (A₃ : Submodule F B₃) (ψ : A₂ ≃ₗ[F] A₃) :
    Function.Injective (LinearMap.prod A₂.subtype (A₃.subtype.comp ψ.toLinearMap)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha; exact Subtype.ext (congrArg Prod.fst ha)

private lemma graphRange_inf_inl {F B₂ B₃ : Type*} [Field F]
    [AddCommGroup B₂] [Module F B₂] [AddCommGroup B₃] [Module F B₃]
    (A₂ : Submodule F B₂) (A₃ : Submodule F B₃) (ψ : A₂ ≃ₗ[F] A₃) :
    LinearMap.range (LinearMap.prod A₂.subtype (A₃.subtype.comp ψ.toLinearMap)) ⊓
      LinearMap.range (LinearMap.inl F B₂ B₃) = ⊥ := by
  refine eq_bot_iff.mpr fun p ⟨⟨a, ha⟩, ⟨x, hx⟩⟩ ↦ ?_
  have hy : (ψ a).val = (ψ 0).val :=
    (congrArg Prod.snd (ha.trans hx.symm)).trans (congrArg Subtype.val (map_zero ψ)).symm
  have ha0 : a = 0 := ψ.injective (Subtype.ext hy)
  rw [← ha, ha0, map_zero, mem_bot]

private lemma graphRange_inf_inr {F B₂ B₃ : Type*} [Field F]
    [AddCommGroup B₂] [Module F B₂] [AddCommGroup B₃] [Module F B₃]
    (A₂ : Submodule F B₂) (A₃ : Submodule F B₃) (ψ : A₂ ≃ₗ[F] A₃) :
    LinearMap.range (LinearMap.prod A₂.subtype (A₃.subtype.comp ψ.toLinearMap)) ⊓
      LinearMap.range (LinearMap.inr F B₂ B₃) = ⊥ := by
  refine eq_bot_iff.mpr fun p ⟨⟨a, ha⟩, ⟨y, hy⟩⟩ ↦ ?_
  have hx : a.val = 0 := congrArg Prod.fst (ha.trans hy.symm)
  have ha0 : a = 0 := Subtype.ext hx
  rw [← ha, ha0, map_zero, mem_bot]

private lemma card_submodules_prod_inf_eq_bot {F B₂ B₃ : Type*} [Field F] [Fintype F]
    [AddCommGroup B₂] [Module F B₂] [Finite B₂]
    [AddCommGroup B₃] [Module F B₃] [Finite B₃] (t : ℕ) :
    Nat.card {M : Submodule F (B₂ × B₃) //
      Module.finrank F M = t ∧
        M ⊓ LinearMap.range (LinearMap.inl F B₂ B₃) = ⊥ ∧
        M ⊓ LinearMap.range (LinearMap.inr F B₂ B₃) = ⊥} =
      qBinom (Fintype.card F) (Module.finrank F B₂) t *
        qBinom (Fintype.card F) (Module.finrank F B₃) t *
        ∏ i ∈ Finset.range t, (Fintype.card F ^ t - Fintype.card F ^ i) := by
  classical
  let _ : FiniteDimensional F B₂ := Module.Finite.of_finite
  let _ : FiniteDimensional F B₃ := Module.Finite.of_finite
  let S := {M : Submodule F (B₂ × B₃) //
    Module.finrank F M = t ∧
      M ⊓ LinearMap.range (LinearMap.inl F B₂ B₃) = ⊥ ∧
      M ⊓ LinearMap.range (LinearMap.inr F B₂ B₃) = ⊥}
  let P₂ := {A₂ : Submodule F B₂ // Module.finrank F A₂ = t}
  let P₃ := {A₃ : Submodule F B₃ // Module.finrank F A₃ = t}
  cases nonempty_fintype P₂
  cases nonempty_fintype P₃
  let _ : ∀ (A₂ : P₂) (A₃ : P₃), Finite (A₂.val ≃ₗ[F] A₃.val) :=
    fun _ _ ↦ Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let T := Σ (A₂ : P₂) (A₃ : P₃), (A₂.val ≃ₗ[F] A₃.val)
  have hST : S ≃ T :=
    { toFun := fun ⟨M, hMdim, hMinl, hMinr⟩ ↦
        let p₂ := (LinearMap.fst F B₂ B₃).comp M.subtype
        let p₃ := (LinearMap.snd F B₂ B₃).comp M.subtype
        let e₂ := LinearEquiv.ofInjective p₂ (fst_comp_subtype_injective hMinr)
        let e₃ := LinearEquiv.ofInjective p₃ (snd_comp_subtype_injective hMinl)
        ⟨⟨LinearMap.range p₂, e₂.symm.finrank_eq.trans hMdim⟩,
          ⟨LinearMap.range p₃, e₃.symm.finrank_eq.trans hMdim⟩, e₂.symm.trans e₃⟩
      invFun := fun ⟨⟨A₂, hA₂⟩, ⟨A₃, hA₃⟩, ψ⟩ ↦
        let g := LinearMap.prod A₂.subtype (A₃.subtype.comp ψ.toLinearMap)
        ⟨LinearMap.range g,
          (LinearEquiv.ofInjective g (graphMap_injective A₂ A₃ ψ)).symm.finrank_eq.trans hA₂,
          graphRange_inf_inl A₂ A₃ ψ,
          graphRange_inf_inr A₂ A₃ ψ⟩
      left_inv := fun ⟨M, hMdim, hMinl, hMinr⟩ ↦ by
        ext ⟨x, y⟩
        let e₂ := LinearEquiv.ofInjective ((LinearMap.fst F B₂ B₃).comp M.subtype)
          (fst_comp_subtype_injective hMinr)
        let e₃ := LinearEquiv.ofInjective ((LinearMap.snd F B₂ B₃).comp M.subtype)
          (snd_comp_subtype_injective hMinl)
        constructor
        · rintro ⟨⟨x', hx'⟩, hxy⟩
          rcases hx' with ⟨m, rfl⟩
          have h1 : (LinearMap.fst F B₂ B₃ ∘ₗ M.subtype) m = x := congrArg Prod.fst hxy
          have h2 : (e₃ (e₂.symm (e₂ m)) : B₃) = y := congrArg Prod.snd hxy
          rw [e₂.symm_apply_apply] at h2
          rcases m with ⟨⟨a, b⟩, habM⟩
          have ha : a = x := h1
          have hb : b = y := h2
          subst ha hb
          exact habM
        · intro hxy
          let m : M := ⟨(x, y), hxy⟩
          refine ⟨⟨x, ⟨m, rfl⟩⟩, ?_⟩
          have hm : e₂.symm ⟨x, ⟨m, rfl⟩⟩ = m := (e₂.symm_apply_eq).mpr (Subtype.ext rfl)
          have h2 : (e₃ (e₂.symm ⟨x, ⟨m, rfl⟩⟩) : B₃) = y := by rw [hm]; rfl
          ext
          · rfl
          · exact h2
      right_inv := fun ⟨⟨A₂, hA₂⟩, ⟨A₃, hA₃⟩, ψ⟩ ↦ by
        let g := LinearMap.prod A₂.subtype (A₃.subtype.comp ψ.toLinearMap)
        let M := LinearMap.range g
        let p₂ := (LinearMap.fst F B₂ B₃).comp M.subtype
        let p₃ := (LinearMap.snd F B₂ B₃).comp M.subtype
        have hA₂' : LinearMap.range p₂ = A₂ := by
          ext x
          constructor
          · rintro ⟨⟨⟨x', y'⟩, a, ha⟩, rfl⟩
            have hmem : p₂ ⟨(x', y'), ⟨a, ha⟩⟩ = a.val := (congrArg Prod.fst ha).symm
            rw [hmem]
            exact a.property
          · intro hx
            exact ⟨⟨(x, (ψ ⟨x, hx⟩).val), ⟨x, hx⟩, rfl⟩, rfl⟩
        have hA₃' : LinearMap.range p₃ = A₃ := by
          ext y
          constructor
          · rintro ⟨⟨⟨x', y'⟩, a, ha⟩, rfl⟩
            have hmem : p₃ ⟨(x', y'), ⟨a, ha⟩⟩ = (ψ a).val := (congrArg Prod.snd ha).symm
            rw [hmem]
            exact (ψ a).property
          · intro hy
            obtain ⟨a, ha⟩ := ψ.surjective ⟨y, hy⟩
            have hga : g a = (a.val, y) := by
              ext
              · rfl
              · exact congrArg Subtype.val ha
            exact ⟨⟨(a.val, y), a, hga⟩, rfl⟩
        refine sigma_linearEquiv_ext hA₂' hA₃' fun x hx ↦ ?_
        dsimp only
        let e₂ := LinearEquiv.ofInjective _
          (fst_comp_subtype_injective (graphRange_inf_inr A₂ A₃ ψ))
        let e₃ := LinearEquiv.ofInjective _
          (snd_comp_subtype_injective (graphRange_inf_inl A₂ A₃ ψ))
        let x' : A₂ := ⟨x, hA₂' ▸ hx⟩
        let m : LinearMap.range g := ⟨(x, (ψ x').val), ⟨x', rfl⟩⟩
        have hm2 : e₂ m = ⟨x, hx⟩ := Subtype.ext rfl
        have hm2' : e₂.symm ⟨x, hx⟩ = m := (e₂.symm_apply_eq).mpr hm2.symm
        change (e₃ (e₂.symm ⟨x, hx⟩) : B₃) = (ψ x').val
        rw [hm2']
        rfl }
  rw [Nat.card_congr hST, Nat.card_sigma]
  have hinner : ∀ A₂ : P₂,
      Nat.card (Σ A₃ : P₃, (A₂.val ≃ₗ[F] A₃.val)) =
        qBinom (Fintype.card F) (Module.finrank F B₃) t *
          ∏ i ∈ Finset.range t, (Fintype.card F ^ t - Fintype.card F ^ i) := by
    intro A₂
    rw [Nat.card_sigma]
    have hconst : ∀ A₃ : P₃, Nat.card (A₂.val ≃ₗ[F] A₃.val) =
        ∏ i ∈ Finset.range t, (Fintype.card F ^ t - Fintype.card F ^ i) :=
      fun A₃ ↦ card_linearEquiv_eq A₂.property A₃.property
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, natCard_finrank_eq, Nat.card_eq_fintype_card]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, natCard_finrank_eq, Nat.card_eq_fintype_card, mul_assoc]

private lemma card_fiber_of_isCompl {F E : Type*} [Field F] [Fintype F]
    [AddCommGroup E] [Module F E] [Finite E]
    {U₂ U₃ W₂ W₃ : Submodule F E} (hinf : U₂ ⊓ U₃ = ⊥)
    (hsum : Module.finrank F U₂ + Module.finrank F U₃ = Module.finrank F E)
    (hW₂U : W₂ ≤ U₂) (hW₃U : W₃ ≤ U₃) {v₂ v₃ : ℕ}
    (hW₂dim : Module.finrank F W₂ = v₂) (hW₃dim : Module.finrank F W₃ = v₃) (t : ℕ) :
    Nat.card {V : Submodule F E //
      Module.finrank F V = v₂ + v₃ + t ∧ U₂ ⊓ V = W₂ ∧ U₃ ⊓ V = W₃} =
      qBinom (Fintype.card F) (Module.finrank F U₂ - v₂) t *
        qBinom (Fintype.card F) (Module.finrank F U₃ - v₃) t *
        ∏ i ∈ Finset.range t, (Fintype.card F ^ t - Fintype.card F ^ i) := by
  classical
  let K := W₂ ⊔ W₃
  let Q := E ⧸ K
  let π : E →ₗ[F] Q := K.mkQ
  let B₂ := U₂.map π
  let B₃ := U₃.map π
  let _ : Finite Q := Quotient.finite _
  let _ : Finite B₂ := Subtype.finite
  let _ : Finite B₃ := Subtype.finite
  have hWinf : W₂ ⊓ W₃ = ⊥ := le_bot_iff.mp (hinf ▸ inf_le_inf hW₂U hW₃U)
  have hKdim : Module.finrank F K = v₂ + v₃ := by
    have h := finrank_sup_add_finrank_inf_eq W₂ W₃
    rw [hWinf, finrank_bot, add_zero, hW₂dim, hW₃dim] at h
    exact h
  have hU₂K : U₂ ⊓ K = W₂ := by
    refine le_antisymm ?_ (le_inf hW₂U le_sup_left)
    rintro x ⟨hxU₂, hxK⟩
    have hxK' : x ∈ W₂ ⊔ W₃ := hxK
    rw [mem_sup] at hxK'
    rcases hxK' with ⟨w₂, hw₂, w₃, hw₃, rfl⟩
    have hw₃U₂ : w₃ ∈ U₂ := by have hsub := sub_mem hxU₂ (hW₂U hw₂); simpa using hsub
    have hw₃_bot : w₃ ∈ U₂ ⊓ U₃ := ⟨hw₃U₂, hW₃U hw₃⟩
    rw [hinf, mem_bot] at hw₃_bot
    simpa [hw₃_bot] using hw₂
  have hU₃K : U₃ ⊓ K = W₃ := by
    refine le_antisymm ?_ (le_inf hW₃U le_sup_right)
    rintro x ⟨hxU₃, hxK⟩
    have hxK' : x ∈ W₂ ⊔ W₃ := hxK
    rw [mem_sup] at hxK'
    rcases hxK' with ⟨w₂, hw₂, w₃, hw₃, rfl⟩
    have hw₂U₃ : w₂ ∈ U₃ := by have hsub := sub_mem hxU₃ (hW₃U hw₃); simpa using hsub
    have hw₂_bot : w₂ ∈ U₂ ⊓ U₃ := ⟨hW₂U hw₂, hw₂U₃⟩
    rw [hinf, mem_bot] at hw₂_bot
    simpa [hw₂_bot] using hw₃
  have hBinf : B₂ ⊓ B₃ = ⊥ := by
    refine eq_bot_iff.mpr fun q ⟨hq₂, hq₃⟩ ↦ ?_
    rcases mem_map.mp hq₂ with ⟨x₂, hx₂, rfl⟩
    rcases mem_map.mp hq₃ with ⟨x₃, hx₃, hqx⟩
    have hker : x₂ - x₃ ∈ W₂ ⊔ W₃ := by
      change x₂ - x₃ ∈ K
      rw [← ker_mkQ K, LinearMap.mem_ker, map_sub, hqx, sub_self]
    rw [mem_sup] at hker
    rcases hker with ⟨w₂, hw₂, w₃, hw₃, hdiff⟩
    have heq : x₂ - w₂ = x₃ + w₃ := by
      rw [sub_eq_iff_eq_add', add_comm x₃ w₃, ← add_assoc, hdiff, sub_add_cancel]
    have hmem : x₂ - w₂ ∈ U₂ ⊓ U₃ :=
      ⟨sub_mem hx₂ (hW₂U hw₂), heq ▸ add_mem hx₃ (hW₃U hw₃)⟩
    rw [hinf, mem_bot, sub_eq_zero] at hmem
    have hx₂K : x₂ ∈ LinearMap.ker π := by
      rw [ker_mkQ K, hmem]; exact Submodule.mem_sup_left hw₂
    exact hx₂K
  have hBsup : B₂ ⊔ B₃ = ⊤ := by
    have hUtop : U₂ ⊔ U₃ = ⊤ := by
      refine eq_top_of_finrank_eq ?_
      have h := finrank_sup_add_finrank_inf_eq U₂ U₃
      rw [hinf, finrank_bot, add_zero] at h
      omega
    rw [← map_sup, hUtop, map_top, LinearMap.range_eq_top]
    exact mkQ_surjective K
  have hcompl : IsCompl B₂ B₃ := ⟨disjoint_iff.mpr hBinf, codisjoint_iff.mpr hBsup⟩
  have hB₂dim : Module.finrank F B₂ = Module.finrank F U₂ - v₂ := by
    let f₂ : U₂ →ₗ[F] Q := π.comp U₂.subtype
    have hrange : LinearMap.range f₂ = B₂ := by ext q; simp [B₂, f₂]
    have hker : LinearMap.ker f₂ = W₂.comap U₂.subtype := by
      ext ⟨x, hx⟩
      rw [LinearMap.mem_ker, LinearMap.coe_comp, coe_subtype, Function.comp_apply, mem_comap]
      change K.mkQ x = 0 ↔ x ∈ W₂
      rw [← LinearMap.mem_ker, ker_mkQ K]
      exact ⟨fun hK ↦ by rw [← hU₂K]; exact ⟨hx, hK⟩, fun hW₂ ↦ Submodule.mem_sup_left hW₂⟩
    have hker_dim : Module.finrank F (LinearMap.ker f₂) = v₂ := by
      rw [hker, (comapSubtypeEquivOfLe hW₂U).finrank_eq, hW₂dim]
    have hrn := f₂.finrank_range_add_finrank_ker
    rw [hrange, hker_dim] at hrn
    omega
  have hB₃dim : Module.finrank F B₃ = Module.finrank F U₃ - v₃ := by
    let f₃ : U₃ →ₗ[F] Q := π.comp U₃.subtype
    have hrange : LinearMap.range f₃ = B₃ := by ext q; simp [B₃, f₃]
    have hker : LinearMap.ker f₃ = W₃.comap U₃.subtype := by
      ext ⟨x, hx⟩
      rw [LinearMap.mem_ker, LinearMap.coe_comp, coe_subtype, Function.comp_apply, mem_comap]
      change K.mkQ x = 0 ↔ x ∈ W₃
      rw [← LinearMap.mem_ker, ker_mkQ K]
      exact ⟨fun hK ↦ by rw [← hU₃K]; exact ⟨hx, hK⟩, fun hW₃ ↦ Submodule.mem_sup_right hW₃⟩
    have hker_dim : Module.finrank F (LinearMap.ker f₃) = v₃ := by
      rw [hker, (comapSubtypeEquivOfLe hW₃U).finrank_eq, hW₃dim]
    have hrn := f₃.finrank_range_add_finrank_ker
    rw [hrange, hker_dim] at hrn
    omega
  let eQ : Q ≃ₗ[F] B₂ × B₃ := (B₂.prodEquivOfIsCompl B₃ hcompl).symm
  have hB₂_map : B₂.map eQ.toLinearMap = LinearMap.range (LinearMap.inl F B₂ B₃) := by
    ext ⟨b₂, b₃⟩
    simp only [mem_map, LinearEquiv.coe_toLinearMap, LinearMap.mem_range, LinearMap.inl_apply]
    constructor
    · rintro ⟨q, hqB₂, hqeq⟩
      rw [← hqeq]
      exact ⟨⟨q, hqB₂⟩, (B₂.prodEquivOfIsCompl_symm_apply_left B₃ hcompl ⟨q, hqB₂⟩).symm⟩
    · rintro ⟨x₂, hxy⟩
      rw [← hxy]
      exact ⟨x₂.val, x₂.property, B₂.prodEquivOfIsCompl_symm_apply_left B₃ hcompl x₂⟩
  have hB₃_map : B₃.map eQ.toLinearMap = LinearMap.range (LinearMap.inr F B₂ B₃) := by
    ext ⟨b₂, b₃⟩
    simp only [mem_map, LinearEquiv.coe_toLinearMap, LinearMap.mem_range, LinearMap.inr_apply]
    constructor
    · rintro ⟨q, hqB₃, hqeq⟩
      rw [← hqeq]
      exact ⟨⟨q, hqB₃⟩, (B₂.prodEquivOfIsCompl_symm_apply_right B₃ hcompl ⟨q, hqB₃⟩).symm⟩
    · rintro ⟨x₃, hxy⟩
      rw [← hxy]
      exact ⟨x₃.val, x₃.property, B₂.prodEquivOfIsCompl_symm_apply_right B₃ hcompl x₃⟩
  have hfinrank_quot : ∀ V : Submodule F E, K ≤ V →
      Module.finrank F (V.map π) + (v₂ + v₃) = Module.finrank F V := by
    intro V hKV
    let g : V →ₗ[F] Q := π.comp V.subtype
    have hrange : LinearMap.range g = V.map π := by ext q; simp [g]
    have hker : LinearMap.ker g = K.comap V.subtype := by
      ext ⟨x, hx⟩
      rw [LinearMap.mem_ker, LinearMap.coe_comp, coe_subtype, Function.comp_apply, mem_comap]
      change K.mkQ x = 0 ↔ x ∈ K
      rw [← LinearMap.mem_ker, ker_mkQ K]
    have hker_dim : Module.finrank F (LinearMap.ker g) = v₂ + v₃ := by
      rw [hker, (comapSubtypeEquivOfLe hKV).finrank_eq, hKdim]
    have hrn := g.finrank_range_add_finrank_ker
    rwa [hrange, hker_dim] at hrn
  have hbij : Nat.card {V : Submodule F E //
      Module.finrank F V = v₂ + v₃ + t ∧ U₂ ⊓ V = W₂ ∧ U₃ ⊓ V = W₃} =
      Nat.card {M : Submodule F (B₂ × B₃) //
        Module.finrank F M = t ∧
          M ⊓ LinearMap.range (LinearMap.inl F B₂ B₃) = ⊥ ∧
          M ⊓ LinearMap.range (LinearMap.inr F B₂ B₃) = ⊥} := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun ⟨V, hVdim, hVU₂, hVU₃⟩ ↦
          have hKV : K ≤ V := sup_le (hVU₂ ▸ inf_le_right) (hVU₃ ▸ inf_le_right)
          have hVbar_dim : Module.finrank F (V.map π) = t := by
            have hrn := hfinrank_quot V hKV; omega
          have hB₂Vbar : B₂ ⊓ V.map π = ⊥ := by
            refine eq_bot_iff.mpr fun q ⟨hq₂, hqV⟩ ↦ ?_
            rcases mem_map.mp hq₂ with ⟨x₂, hx₂, rfl⟩
            rcases mem_map.mp hqV with ⟨y, hy, hxy⟩
            have hker : x₂ - y ∈ K := by
              rw [← ker_mkQ K, LinearMap.mem_ker, map_sub, hxy, sub_self]
            have hx₂V : x₂ ∈ V := by
              have hadd := add_mem hy (hKV hker); simpa using hadd
            have hx₂W₂ : x₂ ∈ W₂ := hVU₂ ▸ ⟨hx₂, hx₂V⟩
            change x₂ ∈ LinearMap.ker π
            rw [ker_mkQ K]
            exact Submodule.mem_sup_left hx₂W₂
          have hB₃Vbar : B₃ ⊓ V.map π = ⊥ := by
            refine eq_bot_iff.mpr fun q ⟨hq₃, hqV⟩ ↦ ?_
            rcases mem_map.mp hq₃ with ⟨x₃, hx₃, rfl⟩
            rcases mem_map.mp hqV with ⟨y, hy, hxy⟩
            have hker : x₃ - y ∈ K := by
              rw [← ker_mkQ K, LinearMap.mem_ker, map_sub, hxy, sub_self]
            have hx₃V : x₃ ∈ V := by
              have hadd := add_mem hy (hKV hker); simpa using hadd
            have hx₃W₃ : x₃ ∈ W₃ := hVU₃ ▸ ⟨hx₃, hx₃V⟩
            change x₃ ∈ LinearMap.ker π
            rw [ker_mkQ K]
            exact Submodule.mem_sup_right hx₃W₃
          ⟨(V.map π).map eQ.toLinearMap,
            (LinearEquiv.finrank_map_eq eQ (V.map π)).trans hVbar_dim,
            by rw [← hB₂_map, ← map_inf _ eQ.injective, inf_comm, hB₂Vbar, map_bot],
            by rw [← hB₃_map, ← map_inf _ eQ.injective, inf_comm, hB₃Vbar, map_bot]⟩
        invFun := fun ⟨M, hMdim, hMinl, hMinr⟩ ↦
          let Vbar := M.map eQ.symm.toLinearMap
          let V := Vbar.comap π
          have hKV : K ≤ V := by
            intro x hx
            have hπx : π x = 0 := by rw [← LinearMap.mem_ker, ker_mkQ K]; exact hx
            rw [mem_comap, hπx]
            exact Vbar.zero_mem
          have hVmap : V.map π = Vbar :=
            map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr (mkQ_surjective K)]; exact le_top)
          have hVbar_dim : Module.finrank F Vbar = t :=
            (LinearEquiv.finrank_map_eq eQ.symm M).trans hMdim
          have hVdim : Module.finrank F V = v₂ + v₃ + t := by
            have hrn := hfinrank_quot V hKV; rw [hVmap, hVbar_dim] at hrn; omega
          have hVbar_map : Vbar.map eQ.toLinearMap = M := by ext p; simp [Vbar]
          have hVU₂ : U₂ ⊓ V = W₂ := by
            refine le_antisymm ?_ (le_inf hW₂U (hKV.trans' le_sup_left))
            rintro x ⟨hxU₂, hxV⟩
            have hmem : eQ (π x) ∈ M ⊓ LinearMap.range (LinearMap.inl F B₂ B₃) :=
              ⟨hVbar_map ▸ mem_map_of_mem hxV, hB₂_map ▸ mem_map_of_mem (mem_map_of_mem hxU₂)⟩
            rw [hMinl, mem_bot, LinearEquiv.map_eq_zero_iff] at hmem
            have hxK : x ∈ K := by rw [← ker_mkQ K, LinearMap.mem_ker]; exact hmem
            exact hU₂K ▸ ⟨hxU₂, hxK⟩
          have hVU₃ : U₃ ⊓ V = W₃ := by
            refine le_antisymm ?_ (le_inf hW₃U (hKV.trans' le_sup_right))
            rintro x ⟨hxU₃, hxV⟩
            have hmem : eQ (π x) ∈ M ⊓ LinearMap.range (LinearMap.inr F B₂ B₃) :=
              ⟨hVbar_map ▸ mem_map_of_mem hxV, hB₃_map ▸ mem_map_of_mem (mem_map_of_mem hxU₃)⟩
            rw [hMinr, mem_bot, LinearEquiv.map_eq_zero_iff] at hmem
            have hxK : x ∈ K := by rw [← ker_mkQ K, LinearMap.mem_ker]; exact hmem
            exact hU₃K ▸ ⟨hxU₃, hxK⟩
          ⟨V, hVdim, hVU₂, hVU₃⟩
        left_inv := fun ⟨V, _, hVU₂, hVU₃⟩ ↦ by
          ext x
          have hKV : K ≤ V := sup_le (hVU₂ ▸ inf_le_right) (hVU₃ ▸ inf_le_right)
          have heq : ((V.map π).map eQ.toLinearMap).map eQ.symm.toLinearMap = V.map π := by
            ext q; simp
          rw [mem_comap, heq, mem_map]
          constructor
          · rintro ⟨y, hy, hyx⟩
            have hker : x - y ∈ K := by
              rw [← ker_mkQ K, LinearMap.mem_ker, map_sub, hyx, sub_self]
            have hadd := add_mem hy (hKV hker); simpa using hadd
          · intro hx
            exact ⟨x, hx, rfl⟩
        right_inv := fun ⟨M, _⟩ ↦ by
          ext p
          have h1 : (((M.map eQ.symm.toLinearMap).comap π).map π) =
              M.map eQ.symm.toLinearMap :=
            map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr (mkQ_surjective K)]; exact le_top)
          change p ∈ ((((M.map eQ.symm.toLinearMap).comap π).map π).map eQ.toLinearMap) ↔ p ∈ M
          rw [h1]
          simp }
  rw [hbij, card_submodules_prod_inf_eq_bot t, hB₂dim, hB₃dim]

/-- **Triple Subspace Intersection Count (Complementary Base Case)**: when $U_2 \sqcap U_3 = \perp$
and $\dim_F U_2 + \dim_F U_3 = \dim_F E$,
$$\mathrm{tripleSubspaceCount}\, U_2\, U_3\, 0\, v_2\, v_3\, (v_2 + v_3 + t) =
\binom{u_2 - v_2}{t}_q \binom{u_3 - v_3}{t}_q \binom{u_2}{v_2}_q \binom{u_3}{v_3}_q
\prod_{i=0}^{t-1} (q^t - q^i).$$ -/
theorem tripleSubspaceCount_eq_of_isCompl {F E : Type*} [Field F] [Finite F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {U₂ U₃ : Submodule F E} (hinf : U₂ ⊓ U₃ = ⊥)
    (hsum : Module.finrank F U₂ + Module.finrank F U₃ = Module.finrank F E)
    (v₂ v₃ t : ℕ) :
    tripleSubspaceCount U₂ U₃ 0 v₂ v₃ (v₂ + v₃ + t) =
      qBinom (Nat.card F) (Module.finrank F U₂ - v₂) t *
        qBinom (Nat.card F) (Module.finrank F U₃ - v₃) t *
        qBinom (Nat.card F) (Module.finrank F U₂) v₂ *
        qBinom (Nat.card F) (Module.finrank F U₃) v₃ *
        ∏ i ∈ Finset.range t, (Nat.card F ^ t - Nat.card F ^ i) := by
  have : Finite E := Module.finite_of_finite F
  cases nonempty_fintype F
  let P₂ := {W₂ : Submodule F E // W₂ ≤ U₂ ∧ Module.finrank F W₂ = v₂}
  let P₃ := {W₃ : Submodule F E // W₃ ≤ U₃ ∧ Module.finrank F W₃ = v₃}
  let S := {V : Submodule F E //
    Module.finrank F V = v₂ + v₃ + t ∧
      Module.finrank F ↥((U₂ ⊓ U₃) ⊓ V) = 0 ∧
      Module.finrank F ↥(U₂ ⊓ V) = v₂ ∧
      Module.finrank F ↥(U₃ ⊓ V) = v₃}
  let Fib : P₂ × P₃ → Type _ := fun ⟨W₂, W₃⟩ ↦
    {V : Submodule F E // Module.finrank F V = v₂ + v₃ + t ∧ U₂ ⊓ V = W₂.val ∧ U₃ ⊓ V = W₃.val}
  have e : S ≃ Σ p : P₂ × P₃, Fib p :=
    { toFun := fun ⟨V, hVdim, _, h₂, h₃⟩ ↦
        ⟨(⟨U₂ ⊓ V, inf_le_left, h₂⟩, ⟨U₃ ⊓ V, inf_le_left, h₃⟩), ⟨V, hVdim, rfl, rfl⟩⟩
      invFun := fun ⟨⟨⟨W₂, _, hW₂dim⟩, ⟨W₃, _, hW₃dim⟩⟩, ⟨V, hVdim, h₂, h₃⟩⟩ ↦
        ⟨V, hVdim, by rw [hinf, bot_inf_eq, finrank_bot], h₂ ▸ hW₂dim, h₃ ▸ hW₃dim⟩
      left_inv := fun ⟨V, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨W₂, _⟩, ⟨W₃, _⟩⟩, ⟨V, _, h₂, h₃⟩⟩ ↦ by cases h₂; cases h₃; rfl }
  let _ : Finite P₂ := Subtype.finite
  let _ : Finite P₃ := Subtype.finite
  let _ : ∀ p : P₂ × P₃, Finite (Fib p) := fun _ ↦ Subtype.finite
  rw [tripleSubspaceCount_def, Nat.card_congr e, natCard_sigma_const _ fun ⟨W₂, W₃⟩ ↦
    card_fiber_of_isCompl hinf hsum W₂.property.1 W₃.property.1 W₂.property.2 W₃.property.2 t,
    Nat.card_prod, natCard_le_and_finrank_eq U₂ v₂, natCard_le_and_finrank_eq U₃ v₃,
    Nat.card_eq_fintype_card]
  ring

/-- Split `if 0 < t` / `t = 0` form of `tripleSubspaceCount_eq_of_isCompl`. -/
theorem tripleSubspaceCount_eq_ite_of_isCompl {F E : Type*} [Field F] [Finite F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {U₂ U₃ : Submodule F E} (hinf : U₂ ⊓ U₃ = ⊥)
    (hsum : Module.finrank F U₂ + Module.finrank F U₃ = Module.finrank F E)
    (v₂ v₃ t : ℕ) :
    tripleSubspaceCount U₂ U₃ 0 v₂ v₃ (v₂ + v₃ + t) =
      if 0 < t then
        qBinom (Nat.card F) (Module.finrank F U₂ - v₂) t *
          qBinom (Nat.card F) (Module.finrank F U₃ - v₃) t *
          qBinom (Nat.card F) (Module.finrank F U₂) v₂ *
          qBinom (Nat.card F) (Module.finrank F U₃) v₃ *
          ∏ i ∈ Finset.range t, (Nat.card F ^ t - Nat.card F ^ i)
      else
        qBinom (Nat.card F) (Module.finrank F U₂) v₂ *
          qBinom (Nat.card F) (Module.finrank F U₃) v₃ := by
  rw [tripleSubspaceCount_eq_of_isCompl hinf hsum v₂ v₃ t]
  split_ifs with ht
  · rfl
  · obtain rfl : t = 0 := by omega
    simp

/-- **Triple Subspace Intersection Count (Trivial Intersection `U₂ ⊓ U₃ = ⊥`)**: when
$U_2 \sqcap U_3 = \perp$, $v_2 \le \dim_F U_2$, $v_3 \le \dim_F U_3$, and $v_2 + v_3 \le r$,
$$\mathrm{tripleSubspaceCount}\, U_2\, U_3\, 0\, v_2\, v_3\, r =
\sum_{t=0}^{\min(u_2 - v_2, u_3 - v_3, r - v_2 - v_3)}
q^{(u_2 + u_3 - v_2 - v_3 - t)(r - v_2 - v_3 - t)}
M_{\mathrm{compl}}(t) \binom{k - u_2 - u_3}{r - v_2 - v_3 - t}_q.$$ -/
theorem tripleSubspaceCount_eq_sum_of_inf_eq_bot {F E : Type*} [Field F] [Finite F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {U₂ U₃ : Submodule F E} (hinf : U₂ ⊓ U₃ = ⊥)
    {v₂ v₃ r : ℕ} (hv₂ : v₂ ≤ Module.finrank F U₂) (hv₃ : v₃ ≤ Module.finrank F U₃)
    (hvr : v₂ + v₃ ≤ r) :
    tripleSubspaceCount U₂ U₃ 0 v₂ v₃ r =
      ∑ t ∈ Finset.Icc 0 (min (Module.finrank F U₂ - v₂)
          (min (Module.finrank F U₃ - v₃) (r - v₂ - v₃))),
        Nat.card F ^ ((Module.finrank F U₂ + Module.finrank F U₃ - v₂ - v₃ - t) *
            (r - v₂ - v₃ - t)) *
          (qBinom (Nat.card F) (Module.finrank F U₂ - v₂) t *
            qBinom (Nat.card F) (Module.finrank F U₃ - v₃) t *
            qBinom (Nat.card F) (Module.finrank F U₂) v₂ *
            qBinom (Nat.card F) (Module.finrank F U₃) v₃ *
            ∏ i ∈ Finset.range t, (Nat.card F ^ t - Nat.card F ^ i)) *
          qBinom (Nat.card F) (Module.finrank F E - Module.finrank F U₂ - Module.finrank F U₃)
            (r - v₂ - v₃ - t) := by
  have : Finite E := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype E
  classical
  set q := Fintype.card F
  set u₂ := Module.finrank F U₂
  set u₃ := Module.finrank F U₃
  set k := Module.finrank F E
  set U₂₃ := U₂ ⊔ U₃
  have hU₂₃_dim : Module.finrank F U₂₃ = u₂ + u₃ := by
    have h := finrank_sup_add_finrank_inf_eq U₂ U₃
    rw [hinf, finrank_bot, add_zero] at h
    exact h
  have hsum : u₂ + u₃ ≤ k := hU₂₃_dim ▸ Submodule.finrank_le U₂₃
  let S : Finset (Submodule F E) :=
    Finset.univ.filter fun V : Submodule F E ↦
      Module.finrank F V = r ∧
        Module.finrank F ↥((U₂ ⊓ U₃) ⊓ V) = 0 ∧
        Module.finrank F ↥(U₂ ⊓ V) = v₂ ∧
        Module.finrank F ↥(U₃ ⊓ V) = v₃
  have hS : tripleSubspaceCount U₂ U₃ 0 v₂ v₃ r = S.card := by
    rw [tripleSubspaceCount_def]
    exact Nat.subtype_card S fun V ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ V))
  let Fset : ℕ → Finset (Submodule F E) := fun t ↦
    Finset.univ.filter fun W : Submodule F E ↦
      W ≤ U₂₃ ∧ Module.finrank F W = v₂ + v₃ + t ∧
        Module.finrank F ↥(U₂ ⊓ W) = v₂ ∧ Module.finrank F ↥(U₃ ⊓ W) = v₃
  have hFcard : ∀ t : ℕ,
      (Fset t).card =
        qBinom q (u₂ - v₂) t * qBinom q (u₃ - v₃) t *
          qBinom q u₂ v₂ * qBinom q u₃ v₃ *
          ∏ i ∈ Finset.range t, (q ^ t - q ^ i) := by
    intro t
    let U'₂ : Submodule F ↥U₂₃ := U₂.comap U₂₃.subtype
    let U'₃ : Submodule F ↥U₂₃ := U₃.comap U₂₃.subtype
    have hinf' : U'₂ ⊓ U'₃ = ⊥ := by
      rw [← Submodule.comap_inf U₂ U₃, hinf, comap_bot, ker_subtype]
    have hU'₂_dim : Module.finrank F U'₂ = u₂ :=
      (comapSubtypeEquivOfLe le_sup_left).finrank_eq
    have hU'₃_dim : Module.finrank F U'₃ = u₃ :=
      (comapSubtypeEquivOfLe le_sup_right).finrank_eq
    have hsum' : Module.finrank F U'₂ + Module.finrank F U'₃ = Module.finrank F ↥U₂₃ := by
      rw [hU'₂_dim, hU'₃_dim, hU₂₃_dim]
    have hbase := tripleSubspaceCount_eq_of_isCompl hinf' hsum' v₂ v₃ t
    rw [hU'₂_dim, hU'₃_dim, Nat.card_eq_fintype_card] at hbase
    rw [← hbase, tripleSubspaceCount_def,
      ← Nat.subtype_card (Fset t) fun W ↦ Finset.mem_filter.trans
        (and_iff_right (Finset.mem_univ W))]
    have hcomap_dim : ∀ (A W : Submodule F E), A ≤ U₂₃ → W ≤ U₂₃ →
        Module.finrank F ↥(A.comap U₂₃.subtype ⊓ W.comap U₂₃.subtype) =
          Module.finrank F ↥(A ⊓ W) := by
      intro A W hAU hWU
      have heq : (A.comap U₂₃.subtype ⊓ W.comap U₂₃.subtype).map U₂₃.subtype = A ⊓ W := by
        rw [map_inf U₂₃.subtype U₂₃.injective_subtype, map_comap_subtype, inf_eq_right.mpr hAU,
          map_comap_subtype, inf_eq_right.mpr hWU]
      exact (equivMapOfInjective U₂₃.subtype U₂₃.injective_subtype _).finrank_eq.trans
        (congrArg (fun M : Submodule F E ↦ Module.finrank F M) heq)
    have hmap_dim : ∀ (A : Submodule F E) (W' : Submodule F ↥U₂₃), A ≤ U₂₃ →
        Module.finrank F ↥(A ⊓ W'.map U₂₃.subtype) =
          Module.finrank F ↥(A.comap U₂₃.subtype ⊓ W') := by
      intro A W' hAU
      have heq : A ⊓ W'.map U₂₃.subtype = (A.comap U₂₃.subtype ⊓ W').map U₂₃.subtype := by
        rw [map_inf U₂₃.subtype U₂₃.injective_subtype, map_comap_subtype, inf_eq_right.mpr hAU]
      exact ((equivMapOfInjective U₂₃.subtype U₂₃.injective_subtype _).finrank_eq.trans
        (congrArg (fun M : Submodule F E ↦ Module.finrank F M) heq.symm)).symm
    refine Nat.card_congr
      { toFun := fun ⟨W, hWU, hWdim, hW₂, hW₃⟩ ↦
          ⟨W.comap U₂₃.subtype, (comapSubtypeEquivOfLe hWU).finrank_eq.trans hWdim,
            by rw [hinf', bot_inf_eq, finrank_bot],
            (hcomap_dim U₂ W le_sup_left hWU).trans hW₂,
            (hcomap_dim U₃ W le_sup_right hWU).trans hW₃⟩
        invFun := fun ⟨W', hW'dim, _, hW'₂, hW'₃⟩ ↦
          ⟨W'.map U₂₃.subtype, map_subtype_le U₂₃ W',
            (equivMapOfInjective U₂₃.subtype U₂₃.injective_subtype W').symm.finrank_eq.trans hW'dim,
            (hmap_dim U₂ W' le_sup_left).trans hW'₂,
            (hmap_dim U₃ W' le_sup_right).trans hW'₃⟩
        left_inv := fun ⟨W, hWU, _⟩ ↦ Subtype.ext (by
          change (W.comap U₂₃.subtype).map U₂₃.subtype = W
          rw [map_comap_subtype, inf_eq_right.mpr hWU])
        right_inv := fun ⟨W', _⟩ ↦ Subtype.ext (by
          change (W'.map U₂₃.subtype).comap U₂₃.subtype = W'
          exact comap_map_eq_of_injective U₂₃.injective_subtype W') }
  have hlow_of : ∀ V : Submodule F E,
      Module.finrank F ↥(U₂ ⊓ V) + Module.finrank F ↥(U₃ ⊓ V) ≤
        Module.finrank F ↥(U₂₃ ⊓ V) := by
    intro V
    have hdisj : (U₂ ⊓ V) ⊓ (U₃ ⊓ V) = ⊥ := by
      have hassoc : (U₂ ⊓ V) ⊓ (U₃ ⊓ V) = (U₂ ⊓ U₃) ⊓ V := by ac_rfl
      rw [hassoc, hinf, bot_inf_eq]
    have h1 := finrank_sup_add_finrank_inf_eq (U₂ ⊓ V) (U₃ ⊓ V)
    rw [hdisj, finrank_bot, add_zero] at h1
    exact h1 ▸ Submodule.finrank_mono
      (sup_le (inf_le_inf_right V le_sup_left) (inf_le_inf_right V le_sup_right))
  have hU₂_inf : ∀ V : Submodule F E, U₂ ⊓ (U₂₃ ⊓ V) = U₂ ⊓ V := fun V ↦ by
    rw [← inf_assoc, inf_eq_left.mpr (le_sup_left : U₂ ≤ U₂₃)]
  have hU₃_inf : ∀ V : Submodule F E, U₃ ⊓ (U₂₃ ⊓ V) = U₃ ⊓ V := fun V ↦ by
    rw [← inf_assoc, inf_eq_left.mpr (le_sup_right : U₃ ≤ U₂₃)]
  let tmax := min (u₂ - v₂) (min (u₃ - v₃) (r - v₂ - v₃))
  have hS_part : S.card = ∑ t ∈ Finset.Icc 0 tmax,
      (S.filter fun V ↦ Module.finrank F ↥(U₂₃ ⊓ V) - (v₂ + v₃) = t).card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun V : Submodule F E ↦ Module.finrank F ↥(U₂₃ ⊓ V) - (v₂ + v₃))
      (t := Finset.Icc 0 tmax)]
    intro V hV
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hV
    rcases hV with ⟨hVdim, _, hV₂, hV₃⟩
    have hlow : v₂ + v₃ ≤ Module.finrank F ↥(U₂₃ ⊓ V) := by have := hlow_of V; omega
    have hr_le : Module.finrank F ↥(U₂₃ ⊓ V) ≤ r := hVdim ▸ Submodule.finrank_mono inf_le_right
    have hu₃_le : Module.finrank F ↥(U₂₃ ⊓ V) - (v₂ + v₃) ≤ u₃ - v₃ := by
      have h1 := finrank_sup_add_finrank_inf_eq U₂ (U₂₃ ⊓ V)
      rw [hU₂_inf V, hV₂] at h1
      have h2 := Submodule.finrank_mono (sup_le le_sup_left inf_le_left : U₂ ⊔ (U₂₃ ⊓ V) ≤ U₂₃)
      rw [hU₂₃_dim] at h2; omega
    have hu₂_le : Module.finrank F ↥(U₂₃ ⊓ V) - (v₂ + v₃) ≤ u₂ - v₂ := by
      have h1 := finrank_sup_add_finrank_inf_eq U₃ (U₂₃ ⊓ V)
      rw [hU₃_inf V, hV₃] at h1
      have h2 := Submodule.finrank_mono (sup_le le_sup_right inf_le_left : U₃ ⊔ (U₂₃ ⊓ V) ≤ U₂₃)
      rw [hU₂₃_dim] at h2; omega
    dsimp only; rw [Finset.mem_coe, Finset.mem_Icc]; omega
  have hterm : ∀ t ∈ Finset.Icc 0 tmax,
      (S.filter fun V ↦ Module.finrank F ↥(U₂₃ ⊓ V) - (v₂ + v₃) = t).card =
        q ^ ((u₂ + u₃ - v₂ - v₃ - t) * (r - v₂ - v₃ - t)) *
          (Fset t).card *
          qBinom q (k - u₂ - u₃) (r - v₂ - v₃ - t) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have htr : t ≤ r - v₂ - v₃ := le_trans ht.2 (le_trans (min_le_right _ _) (min_le_right _ _))
    let S_t := S.filter fun V ↦ Module.finrank F ↥(U₂₃ ⊓ V) - (v₂ + v₃) = t
    have hmap_t : ∀ V ∈ S_t, U₂₃ ⊓ V ∈ Fset t := by
      intro V hV
      rw [Finset.mem_filter, Finset.mem_filter] at hV
      rcases hV with ⟨⟨_, _, _, hV₂, hV₃⟩, hWsub⟩
      have hlow : v₂ + v₃ ≤ Module.finrank F ↥(U₂₃ ⊓ V) := by have := hlow_of V; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, inf_le_left, by omega,
        by rw [hU₂_inf V, hV₂], by rw [hU₃_inf V, hV₃]⟩
    have hfib_t : ∀ W ∈ Fset t,
        (S_t.filter fun V ↦ U₂₃ ⊓ V = W).card =
          qBinom q (k - u₂ - u₃) (r - v₂ - v₃ - t) *
            q ^ ((u₂ + u₃ - v₂ - v₃ - t) * (r - v₂ - v₃ - t)) := by
      intro W hW
      rw [Finset.mem_filter] at hW
      rcases hW.2 with ⟨hWU, hWdim, hW₂, hW₃⟩
      have hfilt : (S_t.filter fun V ↦ U₂₃ ⊓ V = W) =
          Finset.univ.filter fun V : Submodule F E ↦
            Module.finrank F V = Module.finrank F W + (r - v₂ - v₃ - t) ∧ V ⊓ U₂₃ = W := by
        ext V
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_t, S]
        constructor
        · rintro ⟨⟨⟨hVdim, _, _, _⟩, _⟩, hinfW⟩; exact ⟨by omega, by rw [inf_comm, hinfW]⟩
        · rintro ⟨hVdim, hinfW⟩
          have hinfW' : U₂₃ ⊓ V = W := by rw [inf_comm, hinfW]
          have hU₂V : U₂ ⊓ V = U₂ ⊓ W := by
            rw [← hinfW', ← inf_assoc, inf_eq_left.mpr (le_sup_left : U₂ ≤ U₂₃)]
          have hU₃V : U₃ ⊓ V = U₃ ⊓ W := by
            rw [← hinfW', ← inf_assoc, inf_eq_left.mpr (le_sup_right : U₃ ≤ U₂₃)]
          exact ⟨⟨⟨by omega, by rw [hinf, bot_inf_eq, finrank_bot],
            by rw [hU₂V, hW₂], by rw [hU₃V, hW₃]⟩, by rw [hinfW', hWdim]; omega⟩, hinfW'⟩
      rw [hfilt, ← Nat.subtype_card _ fun V ↦ Finset.mem_filter.trans
        (and_iff_right (Finset.mem_univ V))]
      have hnat := natCard_finrank_eq_add_and_inf_eq U₂₃ W hWU (r - v₂ - v₃ - t)
      rw [hU₂₃_dim] at hnat
      have hexp1 : k - (u₂ + u₃) = k - u₂ - u₃ := by omega
      have hexp2 : u₂ + u₃ - Module.finrank F W = u₂ + u₃ - v₂ - v₃ - t := by rw [hWdim]; omega
      rw [hexp1, hexp2] at hnat
      simpa [q] using hnat
    rw [Finset.card_eq_sum_card_fiberwise hmap_t, Finset.sum_congr rfl hfib_t,
      Finset.sum_const, smul_eq_mul]
    ring
  rw [Nat.card_eq_fintype_card, hS, hS_part]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [hterm t ht, hFcard t]

/-- **Triple Subspace Intersection Reduction (`u₁ = 1, v₁ = 1`)**: when
$\dim_F(U_2 \sqcap U_3) = 1$ and $1 \le v_2, v_3, r$, quotienting by $U_1 = U_2 \sqcap U_3$
gives
$$\mathrm{tripleSubspaceCount}\, U_2\, U_3\, 1\, v_2\, v_3\, r =
\mathrm{tripleSubspaceCount}\, (U_2 / U_1)\, (U_3 / U_1)\, 0\, (v_2 - 1)\, (v_3 - 1)\,
(r - 1).$$ -/
theorem tripleSubspaceCount_eq_map_mkQ_of_finrank_inf_eq_one {F E : Type*} [DivisionRing F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {U₂ U₃ : Submodule F E} (hU₁ : Module.finrank F ↥(U₂ ⊓ U₃) = 1)
    {v₂ v₃ r : ℕ} (hv₂ : 1 ≤ v₂) (hv₃ : 1 ≤ v₃) (hr : 1 ≤ r) :
    tripleSubspaceCount U₂ U₃ 1 v₂ v₃ r =
      tripleSubspaceCount (U₂.map (U₂ ⊓ U₃).mkQ) (U₃.map (U₂ ⊓ U₃).mkQ)
        0 (v₂ - 1) (v₃ - 1) (r - 1) := by
  obtain ⟨U₁, hU₁eq⟩ : ∃ U₁ : Submodule F E, U₁ = U₂ ⊓ U₃ := ⟨_, rfl⟩
  rw [← hU₁eq] at hU₁ ⊢
  have hU₁_iff : ∀ V : Submodule F E, Module.finrank F ↥(U₁ ⊓ V) = 1 ↔ U₁ ≤ V := by
    intro V
    constructor
    · intro hdim; exact inf_eq_left.mp (eq_of_le_of_finrank_eq inf_le_left (hdim.trans hU₁.symm))
    · intro hle; rw [inf_eq_left.mpr hle, hU₁]
  have hmap_inf : ∀ (A V : Submodule F E), U₁ ≤ A → U₁ ≤ V →
      A.map U₁.mkQ ⊓ V.map U₁.mkQ = (A ⊓ V).map U₁.mkQ := by
    intro A V _ hUV
    refine le_antisymm ?_ (Submodule.map_inf_le U₁.mkQ)
    rintro q ⟨hqA, hqV⟩
    rcases mem_map.mp hqA with ⟨x, hxA, rfl⟩
    rcases mem_map.mp hqV with ⟨y, hyV, hxy⟩
    have hker : x - y ∈ U₁ := by rw [← ker_mkQ U₁, LinearMap.mem_ker, map_sub, hxy, sub_self]
    have hxV : x ∈ V := by have hadd := add_mem hyV (hUV hker); simpa using hadd
    exact mem_map_of_mem ⟨hxA, hxV⟩
  have hfinrank_quot : ∀ A : Submodule F E, U₁ ≤ A →
      Module.finrank F (A.map U₁.mkQ) + 1 = Module.finrank F A := by
    intro A hUA
    let g : A →ₗ[F] E ⧸ U₁ := U₁.mkQ.comp A.subtype
    have hrange : LinearMap.range g = A.map U₁.mkQ := by ext q; simp [g]
    have hker : LinearMap.ker g = U₁.comap A.subtype := by
      ext ⟨x, hx⟩
      rw [LinearMap.mem_ker, LinearMap.coe_comp, coe_subtype, Function.comp_apply, mem_comap]
      change U₁.mkQ x = 0 ↔ x ∈ U₁
      rw [← LinearMap.mem_ker, ker_mkQ U₁]
    have hker_dim : Module.finrank F (LinearMap.ker g) = 1 := by
      rw [hker, (comapSubtypeEquivOfLe hUA).finrank_eq, hU₁]
    have hrn := g.finrank_range_add_finrank_ker
    rwa [hrange, hker_dim] at hrn
  have hUbar_inf : U₂.map U₁.mkQ ⊓ U₃.map U₁.mkQ = ⊥ := by
    rw [hmap_inf U₂ U₃ (hU₁eq ▸ inf_le_left) (hU₁eq ▸ inf_le_right)]
    refine eq_bot_iff.mpr fun q hq ↦ ?_
    rcases mem_map.mp hq with ⟨x, hx, rfl⟩
    change x ∈ LinearMap.ker U₁.mkQ
    rw [ker_mkQ U₁]
    exact hU₁eq ▸ hx
  rw [tripleSubspaceCount_def, tripleSubspaceCount_def]
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨V, hVdim, hV₁, hV₂, hV₃⟩ ↦
        have hU₁V : U₁ ≤ V := (hU₁_iff V).mp (hU₁eq ▸ hV₁)
        have hVbar_dim : Module.finrank F (V.map U₁.mkQ) = r - 1 := by
          have hrn := hfinrank_quot V hU₁V; omega
        have hVbar₂ : Module.finrank F ↥(U₂.map U₁.mkQ ⊓ V.map U₁.mkQ) = v₂ - 1 := by
          rw [hmap_inf U₂ V (hU₁eq ▸ inf_le_left) hU₁V]
          have hrn := hfinrank_quot (U₂ ⊓ V) (le_inf (hU₁eq ▸ inf_le_left) hU₁V); omega
        have hVbar₃ : Module.finrank F ↥(U₃.map U₁.mkQ ⊓ V.map U₁.mkQ) = v₃ - 1 := by
          rw [hmap_inf U₃ V (hU₁eq ▸ inf_le_right) hU₁V]
          have hrn := hfinrank_quot (U₃ ⊓ V) (le_inf (hU₁eq ▸ inf_le_right) hU₁V); omega
        ⟨V.map U₁.mkQ, hVbar_dim, by rw [hUbar_inf, bot_inf_eq, finrank_bot], hVbar₂, hVbar₃⟩
      invFun := fun ⟨Vbar, hVbar_dim, _, hVbar₂, hVbar₃⟩ ↦
        let V := Vbar.comap U₁.mkQ
        have hU₁V : U₁ ≤ V := by
          intro x hx
          have hπx : U₁.mkQ x = 0 := by rw [← LinearMap.mem_ker, ker_mkQ U₁]; exact hx
          rw [mem_comap, hπx]
          exact Vbar.zero_mem
        have hVdim : Module.finrank F V = r := by
          let g : V →ₗ[F] Vbar :=
            { toFun := fun x ↦ ⟨U₁.mkQ x, x.property⟩
              map_add' := fun x y ↦ Subtype.ext (map_add U₁.mkQ x.val y.val)
              map_smul' := fun c x ↦ Subtype.ext (map_smul U₁.mkQ c x.val) }
          have hsurj : Function.Surjective g := by
            rintro ⟨q, hq⟩; obtain ⟨x, rfl⟩ := mkQ_surjective U₁ q; exact ⟨⟨x, hq⟩, rfl⟩
          have hker : LinearMap.ker g = U₁.comap V.subtype := by
            ext ⟨x, hx⟩
            simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, mem_comap]
            change U₁.mkQ x = 0 ↔ x ∈ U₁
            rw [← LinearMap.mem_ker, ker_mkQ U₁]
          have hrn := g.finrank_range_add_finrank_ker
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
            (comapSubtypeEquivOfLe hU₁V).finrank_eq, hU₁] at hrn
          omega
        have hV₂ : Module.finrank F ↥(U₂ ⊓ V) = v₂ := by
          let g₂ : ↥(U₂ ⊓ V) →ₗ[F] ↥(U₂.map U₁.mkQ ⊓ Vbar) :=
            { toFun := fun x ↦ ⟨U₁.mkQ x.val, mem_map_of_mem x.property.1, x.property.2⟩
              map_add' := fun x y ↦ Subtype.ext (map_add U₁.mkQ x.val y.val)
              map_smul' := fun c x ↦ Subtype.ext (map_smul U₁.mkQ c x.val) }
          have hsurj : Function.Surjective g₂ := by
            rintro ⟨q, hq₂, hqV⟩; rcases mem_map.mp hq₂ with ⟨x₂, hx₂, rfl⟩
            exact ⟨⟨x₂, hx₂, hqV⟩, rfl⟩
          have hker : LinearMap.ker g₂ = U₁.comap (U₂ ⊓ V).subtype := by
            ext ⟨x, hx⟩
            simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, mem_comap]
            change U₁.mkQ x = 0 ↔ x ∈ U₁
            rw [← LinearMap.mem_ker, ker_mkQ U₁]
          have hrn := g₂.finrank_range_add_finrank_ker
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
            (comapSubtypeEquivOfLe (le_inf (hU₁eq ▸ inf_le_left) hU₁V)).finrank_eq, hU₁] at hrn
          omega
        have hV₃ : Module.finrank F ↥(U₃ ⊓ V) = v₃ := by
          let g₃ : ↥(U₃ ⊓ V) →ₗ[F] ↥(U₃.map U₁.mkQ ⊓ Vbar) :=
            { toFun := fun x ↦ ⟨U₁.mkQ x.val, mem_map_of_mem x.property.1, x.property.2⟩
              map_add' := fun x y ↦ Subtype.ext (map_add U₁.mkQ x.val y.val)
              map_smul' := fun c x ↦ Subtype.ext (map_smul U₁.mkQ c x.val) }
          have hsurj : Function.Surjective g₃ := by
            rintro ⟨q, hq₃, hqV⟩; rcases mem_map.mp hq₃ with ⟨x₃, hx₃, rfl⟩
            exact ⟨⟨x₃, hx₃, hqV⟩, rfl⟩
          have hker : LinearMap.ker g₃ = U₁.comap (U₃ ⊓ V).subtype := by
            ext ⟨x, hx⟩
            simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero, mem_comap]
            change U₁.mkQ x = 0 ↔ x ∈ U₁
            rw [← LinearMap.mem_ker, ker_mkQ U₁]
          have hrn := g₃.finrank_range_add_finrank_ker
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
            (comapSubtypeEquivOfLe (le_inf (hU₁eq ▸ inf_le_right) hU₁V)).finrank_eq, hU₁] at hrn
          omega
        ⟨V, hVdim, hU₁eq ▸ (hU₁_iff V).mpr hU₁V, hV₂, hV₃⟩
      left_inv := fun ⟨V, _, hV₁, _, _⟩ ↦ by
        ext x
        have hU₁V : U₁ ≤ V := (hU₁_iff V).mp (hU₁eq ▸ hV₁)
        simp only [mem_comap, mem_map]
        constructor
        · rintro ⟨y, hy, hyx⟩
          have hker : x - y ∈ U₁ := by
            rw [← ker_mkQ U₁, LinearMap.mem_ker, map_sub, hyx, sub_self]
          have hadd := add_mem hy (hU₁V hker); simpa using hadd
        · intro hx; exact ⟨x, hx, rfl⟩
      right_inv := fun ⟨Vbar, _⟩ ↦ by
        ext q
        simp only [mem_map, mem_comap]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hq; exact ⟨q.out, by simpa [Quotient.out_eq] using hq, Quotient.out_eq q⟩ }

/-- **Triple Subspace Intersection Reduction (`u₁ = 1, v₁ = 0`)**: when
$\dim_F(U_2 \sqcap U_3) = 1$,
$$\mathrm{tripleSubspaceCount}\, U_2\, U_3\, 0\, v_2\, v_3\, r =
q^r \, \mathrm{tripleSubspaceCount}\, U_2\, U_3\, 1\, (v_2 + 1)\, (v_3 + 1)\, (r + 1).$$ -/
theorem tripleSubspaceCount_zero_eq_pow_mul {F E : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {U₂ U₃ : Submodule F E} (hU₁ : Module.finrank F ↥(U₂ ⊓ U₃) = 1) (v₂ v₃ r : ℕ) :
    tripleSubspaceCount U₂ U₃ 0 v₂ v₃ r =
      Nat.card F ^ r * tripleSubspaceCount U₂ U₃ 1 (v₂ + 1) (v₃ + 1) (r + 1) := by
  have : Finite E := Module.finite_of_finite F
  let U₁ := U₂ ⊓ U₃
  let Λ₀ := {V : Submodule F E //
    Module.finrank F V = r ∧ Module.finrank F ↥(U₁ ⊓ V) = 0 ∧
      Module.finrank F ↥(U₂ ⊓ V) = v₂ ∧ Module.finrank F ↥(U₃ ⊓ V) = v₃}
  let Λ₁ := {V' : Submodule F E //
    Module.finrank F V' = r + 1 ∧ Module.finrank F ↥(U₁ ⊓ V') = 1 ∧
      Module.finrank F ↥(U₂ ⊓ V') = v₂ + 1 ∧ Module.finrank F ↥(U₃ ⊓ V') = v₃ + 1}
  have hmod : ∀ (A V : Submodule F E), U₁ ≤ A → Module.finrank F ↥(U₁ ⊓ V) = 0 →
      Module.finrank F ↥(A ⊓ (V ⊔ U₁)) = Module.finrank F ↥(A ⊓ V) + 1 := by
    intro A V hUA hdisj
    have hinf_eq : U₁ ⊓ V = ⊥ := finrank_eq_zero.mp hdisj
    have hassoc : A ⊓ (V ⊔ U₁) = (A ⊓ V) ⊔ U₁ := by
      rw [inf_comm A (V ⊔ U₁), sup_comm V U₁, sup_inf_assoc_of_le V hUA, inf_comm V A,
        sup_comm U₁ _]
    have hdisjA : (A ⊓ V) ⊓ U₁ = ⊥ := by rw [inf_assoc, inf_comm V U₁, hinf_eq, inf_bot_eq]
    have h1 := finrank_sup_add_finrank_inf_eq (A ⊓ V) U₁
    rw [← hassoc, hdisjA, finrank_bot, add_zero, hU₁] at h1
    exact h1
  let Fib : Λ₁ → Type _ := fun V' ↦
    {V : Submodule F E // V ≤ V'.val ∧ Module.finrank F V = r ∧ U₁ ⊓ V = ⊥}
  have e : Λ₀ ≃ Σ V' : Λ₁, Fib V' :=
    { toFun := fun ⟨V, hVdim, hV₁, hV₂, hV₃⟩ ↦
        have hinf_eq : V ⊓ U₁ = ⊥ := by rw [inf_comm]; exact finrank_eq_zero.mp hV₁
        have hdim_sup : Module.finrank F ↥(V ⊔ U₁) = r + 1 := by
          have h1 := finrank_sup_add_finrank_inf_eq V U₁
          rw [hinf_eq, finrank_bot, add_zero, hVdim, hU₁] at h1
          exact h1
        ⟨⟨V ⊔ U₁, hdim_sup, by rw [inf_eq_left.mpr le_sup_right, hU₁],
          by rw [hmod U₂ V inf_le_left hV₁, hV₂],
          by rw [hmod U₃ V inf_le_right hV₁, hV₃]⟩,
          ⟨V, le_sup_left, hVdim, finrank_eq_zero.mp hV₁⟩⟩
      invFun := fun ⟨⟨V', hV'dim, hV'₁, hV'₂, hV'₃⟩, ⟨V, hVV', hVdim, hinf⟩⟩ ↦
        have hU₁V' : U₁ ≤ V' :=
          inf_eq_left.mp (eq_of_le_of_finrank_eq inf_le_left (hV'₁.trans hU₁.symm))
        have hV₁ : Module.finrank F ↥(U₁ ⊓ V) = 0 := by rw [hinf, finrank_bot]
        have hsup : V ⊔ U₁ = V' := by
          refine eq_of_le_of_finrank_eq (sup_le hVV' hU₁V') ?_
          have h1 := finrank_sup_add_finrank_inf_eq V U₁
          rw [inf_comm, hinf, finrank_bot, add_zero, hVdim, hU₁] at h1
          exact h1.trans hV'dim.symm
        ⟨V, hVdim, hV₁,
          by have hm := hmod U₂ V inf_le_left hV₁; rw [hsup, hV'₂] at hm; omega,
          by have hm := hmod U₃ V inf_le_right hV₁; rw [hsup, hV'₃] at hm; omega⟩
      left_inv := fun ⟨V, _⟩ ↦ rfl
      right_inv := fun ⟨⟨V', hV'dim, hV'₁, _⟩, ⟨V, hVV', hVdim, hinf⟩⟩ ↦ by
        have hU₁V' : U₁ ≤ V' :=
          inf_eq_left.mp (eq_of_le_of_finrank_eq inf_le_left (hV'₁.trans hU₁.symm))
        have hsup : V ⊔ U₁ = V' := by
          refine eq_of_le_of_finrank_eq (sup_le hVV' hU₁V') ?_
          have h1 := finrank_sup_add_finrank_inf_eq V U₁
          rw [inf_comm, hinf, finrank_bot, add_zero, hVdim, hU₁] at h1
          exact h1.trans hV'dim.symm
        subst hsup
        rfl }
  let _ : Finite Λ₁ := Subtype.finite
  let _ : ∀ V' : Λ₁, Finite (Fib V') := fun _ ↦ Subtype.finite
  rw [tripleSubspaceCount_def, tripleSubspaceCount_def, Nat.card_congr e,
    natCard_sigma_const (Nat.card F ^ r) fun V' ↦ ?_, mul_comm]
  have hU₁V' : U₁ ≤ V'.val :=
    inf_eq_left.mp (eq_of_le_of_finrank_eq inf_le_left (V'.property.2.1.trans hU₁.symm))
  have hstep := card_finrank_eq_and_inf_eq_of_le (bot_le : (⊥ : Submodule F E) ≤ U₁)
    hU₁V' (v₁ := r) (by rw [finrank_bot]; exact Nat.zero_le r)
  rw [finrank_bot, hU₁, V'.property.1] at hstep
  simp only [tsub_zero, one_mul, add_tsub_cancel_right, qBinom_self, mul_one] at hstep
  exact hstep

/-- Quotient form of `tripleSubspaceCount_zero_eq_pow_mul`: when $\dim_F(U_2 \sqcap U_3) = 1$,
$$\mathrm{tripleSubspaceCount}\, U_2\, U_3\, 0\, v_2\, v_3\, r =
q^r \, \mathrm{tripleSubspaceCount}\, (U_2 / U_1)\, (U_3 / U_1)\, 0\, v_2\, v_3\, r.$$ -/
theorem tripleSubspaceCount_zero_eq_pow_mul_map_mkQ {F E : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {U₂ U₃ : Submodule F E} (hU₁ : Module.finrank F ↥(U₂ ⊓ U₃) = 1) (v₂ v₃ r : ℕ) :
    tripleSubspaceCount U₂ U₃ 0 v₂ v₃ r =
      Nat.card F ^ r *
        tripleSubspaceCount (U₂.map (U₂ ⊓ U₃).mkQ) (U₃.map (U₂ ⊓ U₃).mkQ) 0 v₂ v₃ r := by
  rw [tripleSubspaceCount_zero_eq_pow_mul hU₁,
    tripleSubspaceCount_eq_map_mkQ_of_finrank_inf_eq_one hU₁
      (by omega : 1 ≤ v₂ + 1) (by omega : 1 ≤ v₃ + 1) (by omega : 1 ≤ r + 1),
    Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- Auxiliary $u_1 = 0$ summation kernel for `tripleInterCount`. -/
def tripleInterZeroCount (q u₂ u₃ k v₂ v₃ r : ℕ) : ℕ :=
  if v₂ ≤ u₂ ∧ v₃ ≤ u₃ ∧ v₂ + v₃ ≤ r then
    ∑ t ∈ Finset.Icc 0 (min (u₂ - v₂) (min (u₃ - v₃) (r - v₂ - v₃))),
      q ^ ((u₂ + u₃ - v₂ - v₃ - t) * (r - v₂ - v₃ - t)) *
        (qBinom q (u₂ - v₂) t * qBinom q (u₃ - v₃) t *
          qBinom q u₂ v₂ * qBinom q u₃ v₃ *
          ∏ i ∈ Finset.range t, (q ^ t - q ^ i)) *
        qBinom q (k - u₂ - u₃) (r - v₂ - v₃ - t)
  else 0

/-- Defining equation for `tripleInterZeroCount`. -/
theorem tripleInterZeroCount_def (q u₂ u₃ k v₂ v₃ r : ℕ) :
    tripleInterZeroCount q u₂ u₃ k v₂ v₃ r =
      if v₂ ≤ u₂ ∧ v₃ ≤ u₃ ∧ v₂ + v₃ ≤ r then
        ∑ t ∈ Finset.Icc 0 (min (u₂ - v₂) (min (u₃ - v₃) (r - v₂ - v₃))),
          q ^ ((u₂ + u₃ - v₂ - v₃ - t) * (r - v₂ - v₃ - t)) *
            (qBinom q (u₂ - v₂) t * qBinom q (u₃ - v₃) t *
              qBinom q u₂ v₂ * qBinom q u₃ v₃ * ∏ i ∈ Finset.range t, (q ^ t - q ^ i)) *
            qBinom q (k - u₂ - u₃) (r - v₂ - v₃ - t)
      else 0 := rfl

/-- At zero intersection and target dimensions, `tripleInterZeroCount` equals `1`. -/
@[simp] theorem tripleInterZeroCount_zero_dim (q u₂ u₃ k : ℕ) :
    tripleInterZeroCount q u₂ u₃ k 0 0 0 = 1 := by simp [tripleInterZeroCount]

/-- Pure natural-number closed-form evaluator $M^{u_1, u_2, u_3, k}_{v_1, v_2, v_3, r}$ for
`tripleSubspaceCount` when $u_1 \in \{0, 1\}$. -/
def tripleInterCount (q u₁ u₂ u₃ k v₁ v₂ v₃ r : ℕ) : ℕ :=
  if v₁ ≤ u₁ ∧ v₁ ≤ v₂ ∧ v₁ ≤ v₃ ∧ v₂ ≤ u₂ ∧ v₃ ≤ u₃ ∧ v₂ + v₃ ≤ r + v₁ then
    match u₁ with
    | 0 => tripleInterZeroCount q u₂ u₃ k v₂ v₃ r
    | 1 => if v₁ = 0 then q ^ r * tripleInterZeroCount q (u₂ - 1) (u₃ - 1) (k - 1) v₂ v₃ r
      else tripleInterZeroCount q (u₂ - 1) (u₃ - 1) (k - 1) (v₂ - 1) (v₃ - 1) (r - 1)
    | _ + 2 => 0
  else 0

/-- Defining equation for `tripleInterCount`. -/
theorem tripleInterCount_def (q u₁ u₂ u₃ k v₁ v₂ v₃ r : ℕ) :
    tripleInterCount q u₁ u₂ u₃ k v₁ v₂ v₃ r =
      if v₁ ≤ u₁ ∧ v₁ ≤ v₂ ∧ v₁ ≤ v₃ ∧ v₂ ≤ u₂ ∧ v₃ ≤ u₃ ∧ v₂ + v₃ ≤ r + v₁ then
        match u₁ with
        | 0 => tripleInterZeroCount q u₂ u₃ k v₂ v₃ r
        | 1 => if v₁ = 0 then q ^ r * tripleInterZeroCount q (u₂ - 1) (u₃ - 1) (k - 1) v₂ v₃ r
          else tripleInterZeroCount q (u₂ - 1) (u₃ - 1) (k - 1) (v₂ - 1) (v₃ - 1) (r - 1)
        | _ + 2 => 0
      else 0 := rfl

/-- At $u_1 = 0$ and zero target dimensions, `tripleInterCount` equals `1`. -/
@[simp] theorem tripleInterCount_zero_u1_zero_dim (q u₂ u₃ k : ℕ) :
    tripleInterCount q 0 u₂ u₃ k 0 0 0 0 = 1 := by simp [tripleInterCount]

/-- At $u_1 = 1$ and zero target dimensions, `tripleInterCount` equals `1`. -/
@[simp] theorem tripleInterCount_one_u1_zero_dim (q u₂ u₃ k : ℕ) :
    tripleInterCount q 1 u₂ u₃ k 0 0 0 0 = 1 := by simp [tripleInterCount]

private lemma finrank_map_mkQ_of_le {F E : Type*} [DivisionRing F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {K A : Submodule F E} (hKA : K ≤ A) :
    Module.finrank F (A.map K.mkQ) = Module.finrank F A - Module.finrank F K := by
  let g : A →ₗ[F] E ⧸ K := K.mkQ.comp A.subtype
  have hrange : LinearMap.range g = A.map K.mkQ := by ext q; simp [g]
  have hker : LinearMap.ker g = K.comap A.subtype := by ext ⟨x, hx⟩; simp [g]
  have hker_dim : Module.finrank F (LinearMap.ker g) = Module.finrank F K := by
    rw [hker, (comapSubtypeEquivOfLe hKA).finrank_eq]
  have hrn := g.finrank_range_add_finrank_ker
  rw [hrange, hker_dim] at hrn
  omega

private lemma tripleSubspaceCount_eq_zero_of_invalid {F E : Type*} [DivisionRing F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (U₂ U₃ : Submodule F E) (v₁ v₂ v₃ r : ℕ)
    (hbad : ¬ (v₁ ≤ Module.finrank F ↥(U₂ ⊓ U₃) ∧ v₁ ≤ v₂ ∧ v₁ ≤ v₃ ∧
      v₂ ≤ Module.finrank F U₂ ∧ v₃ ≤ Module.finrank F U₃ ∧ v₂ + v₃ ≤ r + v₁)) :
    tripleSubspaceCount U₂ U₃ v₁ v₂ v₃ r = 0 := by
  rw [tripleSubspaceCount_def, Nat.card_eq_zero]
  refine .inl ⟨fun ⟨V, hVdim, hV₁, hV₂, hV₃⟩ ↦ hbad ?_⟩
  have hdisj : (U₂ ⊓ V) ⊓ (U₃ ⊓ V) = (U₂ ⊓ U₃) ⊓ V := by ac_rfl
  have h1 := finrank_sup_add_finrank_inf_eq (U₂ ⊓ V) (U₃ ⊓ V)
  rw [hdisj, hV₁, hV₂, hV₃] at h1
  have h2 := Submodule.finrank_mono (sup_le inf_le_right inf_le_right : (U₂ ⊓ V) ⊔ (U₃ ⊓ V) ≤ V)
  exact ⟨hV₁ ▸ Submodule.finrank_mono inf_le_left,
    by rw [← hV₁, ← hV₂]; exact Submodule.finrank_mono (inf_le_inf_right V inf_le_left),
    by rw [← hV₁, ← hV₃]; exact Submodule.finrank_mono (inf_le_inf_right V inf_le_right),
    hV₂ ▸ Submodule.finrank_mono inf_le_left, hV₃ ▸ Submodule.finrank_mono inf_le_left, by omega⟩

/-- **Exact Closed-Form Evaluation of Triple Subspace Intersection Counts**: whenever
$\dim_F(U_2 \sqcap U_3) \le 1$, `tripleSubspaceCount U₂ U₃ v₁ v₂ v₃ r` coincides with
`tripleInterCount (Nat.card F) (dim (U₂ ⊓ U₃)) (dim U₂) (dim U₃) (dim E) v₁ v₂ v₃ r`. -/
theorem tripleSubspaceCount_eq_tripleInterCount {F E : Type*} [Field F] [Finite F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (U₂ U₃ : Submodule F E) (hU₁ : Module.finrank F ↥(U₂ ⊓ U₃) ≤ 1)
    (v₁ v₂ v₃ r : ℕ) :
    tripleSubspaceCount U₂ U₃ v₁ v₂ v₃ r =
      tripleInterCount (Nat.card F) (Module.finrank F ↥(U₂ ⊓ U₃))
        (Module.finrank F U₂) (Module.finrank F U₃) (Module.finrank F E) v₁ v₂ v₃ r := by
  by_cases hvalid : v₁ ≤ Module.finrank F ↥(U₂ ⊓ U₃) ∧ v₁ ≤ v₂ ∧ v₁ ≤ v₃ ∧
      v₂ ≤ Module.finrank F U₂ ∧ v₃ ≤ Module.finrank F U₃ ∧ v₂ + v₃ ≤ r + v₁
  · rcases hvalid with ⟨hv₁, hv₁₂, hv₁₃, hv₂, hv₃, hvr⟩
    have hU₂₃_dim : Module.finrank F ↥(U₂ ⊔ U₃) + Module.finrank F ↥(U₂ ⊓ U₃) =
        Module.finrank F U₂ + Module.finrank F U₃ :=
      finrank_sup_add_finrank_inf_eq U₂ U₃
    have hU₂₃_le : Module.finrank F ↥(U₂ ⊔ U₃) ≤ Module.finrank F E :=
      Submodule.finrank_le (U₂ ⊔ U₃)
    rcases Nat.lt_or_eq_of_le hU₁ with hu1_lt | hu1_eq
    · have hu1_0 : Module.finrank F ↥(U₂ ⊓ U₃) = 0 := by omega
      have hv1_0 : v₁ = 0 := by omega
      subst hv1_0
      have hinf : U₂ ⊓ U₃ = ⊥ := finrank_eq_zero.mp hu1_0
      rw [hu1_0, tripleInterCount_def,
        ite_eq_left ⟨le_rfl, hv₁₂, hv₁₃, hv₂, hv₃, hvr⟩]
      dsimp only
      rw [tripleInterZeroCount_def, ite_eq_left ⟨hv₂, hv₃, by omega⟩]
      exact tripleSubspaceCount_eq_sum_of_inf_eq_bot hinf hv₂ hv₃ (by omega)
    · rw [hu1_eq, tripleInterCount_def,
        ite_eq_left ⟨hu1_eq ▸ hv₁, hv₁₂, hv₁₃, hv₂, hv₃, hvr⟩]
      dsimp only
      let U₁ := U₂ ⊓ U₃
      let π := U₁.mkQ
      let Ubar₂ := U₂.map π
      let Ubar₃ := U₃.map π
      have hinf' : Ubar₂ ⊓ Ubar₃ = ⊥ := by
        refine eq_bot_iff.mpr fun q ⟨hq₂, hq₃⟩ ↦ ?_
        rcases mem_map.mp hq₂ with ⟨x₂, hx₂, rfl⟩
        rcases mem_map.mp hq₃ with ⟨x₃, hx₃, hqx⟩
        have hker : x₂ - x₃ ∈ U₁ := by
          rw [← ker_mkQ U₁, LinearMap.mem_ker, map_sub, hqx, sub_self]
        have hx₂U₃ : x₂ ∈ U₃ := by have hadd := add_mem hker.2 hx₃; simpa using hadd
        have hx₂K : x₂ ∈ LinearMap.ker π := by rw [ker_mkQ U₁]; exact ⟨hx₂, hx₂U₃⟩
        exact hx₂K
      have hU2_pos : 1 ≤ Module.finrank F U₂ := by
        rw [← hu1_eq]; exact Submodule.finrank_mono inf_le_left
      have hU3_pos : 1 ≤ Module.finrank F U₃ := by
        rw [← hu1_eq]; exact Submodule.finrank_mono inf_le_right
      have hUbar₂_dim : Module.finrank F Ubar₂ = Module.finrank F U₂ - 1 := by
        rw [finrank_map_mkQ_of_le inf_le_left, hu1_eq]
      have hUbar₃_dim : Module.finrank F Ubar₃ = Module.finrank F U₃ - 1 := by
        rw [finrank_map_mkQ_of_le inf_le_right, hu1_eq]
      have hQ_dim : Module.finrank F (E ⧸ U₁) = Module.finrank F E - 1 := by
        have hrn := Submodule.finrank_quotient_add_finrank U₁
        rw [hu1_eq] at hrn
        omega
      rcases Nat.lt_or_eq_of_le (hu1_eq ▸ hv₁) with hv1_lt | rfl
      · have hv1_0 : v₁ = 0 := by omega
        subst hv1_0
        rw [ite_eq_left rfl, tripleSubspaceCount_zero_eq_pow_mul_map_mkQ hu1_eq]
        congr 1
        by_cases hsub : v₂ ≤ Module.finrank F U₂ - 1 ∧ v₃ ≤ Module.finrank F U₃ - 1
        · rw [tripleInterZeroCount_def, ite_eq_left ⟨hsub.1, hsub.2, by omega⟩]
          have hmain := tripleSubspaceCount_eq_sum_of_inf_eq_bot hinf'
            (hUbar₂_dim ▸ hsub.1) (hUbar₃_dim ▸ hsub.2) (by omega)
          rwa [hUbar₂_dim, hUbar₃_dim, hQ_dim] at hmain
        · rw [tripleInterZeroCount_def, ite_eq_right (fun h ↦ hsub ⟨h.1, h.2.1⟩)]
          exact tripleSubspaceCount_eq_zero_of_invalid Ubar₂ Ubar₃ 0 v₂ v₃ r (by omega)
      · have hr1 : 1 ≤ r := by omega
        have hcond : v₂ - 1 ≤ Module.finrank F U₂ - 1 ∧ v₃ - 1 ≤ Module.finrank F U₃ - 1 ∧
            (v₂ - 1) + (v₃ - 1) ≤ r - 1 := by omega
        rw [ite_eq_right (by omega),
          tripleSubspaceCount_eq_map_mkQ_of_finrank_inf_eq_one hu1_eq hv₁₂ hv₁₃ hr1,
          tripleInterZeroCount_def, ite_eq_left hcond]
        have hmain := tripleSubspaceCount_eq_sum_of_inf_eq_bot hinf'
          (v₂ := v₂ - 1) (v₃ := v₃ - 1) (r := r - 1)
          (by rw [hUbar₂_dim]; omega) (by rw [hUbar₃_dim]; omega) (by omega)
        rwa [hUbar₂_dim, hUbar₃_dim, hQ_dim] at hmain
  · rw [tripleInterCount_def, ite_eq_right hvalid]
    exact tripleSubspaceCount_eq_zero_of_invalid U₂ U₃ v₁ v₂ v₃ r hvalid

end TripleSubspaceCount

/-! ### Non-vacuity witnesses -/

section Witnesses

private lemma finrank_span_pair_single (i j : Fin 4) (hij : i ≠ j) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      ({Pi.single i (1 : ZMod 2), Pi.single j 1} : Set (Fin 4 → ZMod 2))) = 2 := by
  have hli := Pi.linearIndependent_single_one (Fin 4) (ZMod 2)
  let f : Fin 2 → Fin 4 := ![i, j]
  have hf : Function.Injective f := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [f]
  have hr : ({Pi.single i (1 : ZMod 2), Pi.single j 1} : Set (Fin 4 → ZMod 2)) =
      Set.range ((fun k : Fin 4 ↦ Pi.single k (1 : ZMod 2)) ∘ f) := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      Function.comp_apply, Fin.exists_fin_two, f]; tauto
  rw [hr, finrank_span_eq_card (hli.comp f hf)]; simp

/-- Concrete witness on `Fin 4 → ZMod 2` for `flagSubspaceCount_eq_prod`: for the standard flag
$\perp = U_0 \le U_1 \le U_2 \le \mathbb{F}_2^4$ with $\dim U_1 = 1$, $\dim U_2 = 2$ and
target intersection dimensions $(v_0, v_1, v_2) = (0, 1, 2)$, the count is $1$. -/
theorem flagSubspaceCount_witness_fin_four :
    let e : Fin 4 → (Fin 4 → ZMod 2) := fun i ↦ Pi.single i 1
    let U : ℕ → Submodule (ZMod 2) (Fin 4 → ZMod 2) := fun i ↦
      if i = 0 then ⊥
      else if i = 1 then Submodule.span (ZMod 2) {e 0}
      else Submodule.span (ZMod 2) {e 0, e 1}
    let v : ℕ → ℕ := fun i ↦ if i = 0 then 0 else if i = 1 then 1 else 2
    flagSubspaceCount (F := ZMod 2) 2 U v = 1 := by
  intro e U v
  have hU0 : U 0 = ⊥ := rfl
  have hU1 : Module.finrank (ZMod 2) (U 1) = 1 :=
    finrank_span_singleton ((Pi.linearIndependent_single_one (Fin 4) (ZMod 2)).ne_zero 0)
  have hU2 : Module.finrank (ZMod 2) (U 2) = 2 :=
    finrank_span_pair_single 0 1 (by decide)
  have hU_mono : Monotone U := by
    intro a b hab
    rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
      first | omega | exact le_rfl | exact bot_le | exact Submodule.span_mono (by simp)
  have hv_mono : Monotone v := by
    intro a b hab; rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp [v] <;> omega
  have hU0_dim : Module.finrank (ZMod 2) (U 0) = 0 := by rw [hU0, finrank_bot]
  rw [flagSubspaceCount_eq_prod 2 hU_mono hU0 hv_mono rfl,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_pair (by decide)]
  simp [v, hU0_dim, hU1, hU2]

/-- Concrete witness on `Fin 4 → ZMod 2` for `tripleSubspaceCount_eq_tripleInterCount`: for two
complementary $2$-dimensional coordinate planes $U_2, U_3 \le \mathbb{F}_2^4$, the number of
$2$-dimensional subspaces $V \le \mathbb{F}_2^4$ meeting both $U_2$ and $U_3$ trivially is
$|\mathrm{GL}_2(\mathbb{F}_2)| = 6$. -/
theorem tripleSubspaceCount_witness_fin_four :
    let e : Fin 4 → (Fin 4 → ZMod 2) := fun i ↦ Pi.single i 1
    let U₂ := Submodule.span (ZMod 2) {e 0, e 1}
    let U₃ := Submodule.span (ZMod 2) {e 2, e 3}
    tripleSubspaceCount (F := ZMod 2) U₂ U₃ 0 0 0 2 = 6 := by
  intro e U₂ U₃
  have hU₂ : Module.finrank (ZMod 2) U₂ = 2 := finrank_span_pair_single 0 1 (by decide)
  have hU₃ : Module.finrank (ZMod 2) U₃ = 2 := finrank_span_pair_single 2 3 (by decide)
  have hinf : U₂ ⊓ U₃ = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hx₂, hx₃⟩
    change x ∈ Submodule.span (ZMod 2) {e 0, e 1} at hx₂
    change x ∈ Submodule.span (ZMod 2) {e 2, e 3} at hx₃
    rw [Submodule.mem_span_pair] at hx₂ hx₃
    rcases hx₂ with ⟨a₀, a₁, rfl⟩; rcases hx₃ with ⟨b₀, b₁, h⟩
    have h0 : a₀ = 0 := by have := congrFun h 0; simpa [e] using this.symm
    have h1 : a₁ = 0 := by have := congrFun h 1; simpa [e] using this.symm
    simp [h0, h1]
  have hsum : Module.finrank (ZMod 2) U₂ + Module.finrank (ZMod 2) U₃ =
      Module.finrank (ZMod 2) (Fin 4 → ZMod 2) := by
    rw [hU₂, hU₃, Module.finrank_fin_fun]
  have hcount := tripleSubspaceCount_eq_of_isCompl hinf hsum 0 0 2
  rw [zero_add, zero_add, hU₂, hU₃, Nat.card_zmod] at hcount
  rw [hcount]; decide

end Witnesses

end Submodule
