/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachAlgebra.RieszIdempotent
public import PaperLib.RingTheory.SimpleRing.JordanPrimeExt
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Operator.Bilinear

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Operator-Algebra Socle and Eidelheit–Sourour Jordan Isomorphism Theorem

This module develops the structural theory of the bounded operator algebra `X →L[ℂ] X` on a complex
normed or Banach space `X` and proves the Eidelheit–Sourour classification of algebraic Jordan
isomorphisms `(X →L[ℂ] X) ≃ₗ[ℂ] (Y →L[ℂ] Y)`:

1. **Banach dual and rank-one operators** (`BanachAlgebra.dualOp`, `BanachAlgebra.rankOneOp`):
   `dualOp S : StrongDual ℂ X →L[ℂ] StrongDual ℂ X` (`f ↦ f.comp S`) is a linear anti-multiplicative
   isometry; `rankOneOp x f = f.smulRight x` satisfies absorption laws and characterizes minimal
   idempotents of `X →L[ℂ] X` (`Q = rankOneOp y h` with `h y = 1`).
2. **Operator-algebra structure** (`isPrimeRing_continuousLinearMap`,
   `jacobson_continuousLinearMap_eq_bot`, `rankOneOp_mem_socle`,
   `isEssential_socle_continuousLinearMap`): `X →L[ℂ] X` is Jacobson-semisimple, prime when
   `Nontrivial X`, contains all rank-one operators in `TauCeti.socle`, and has essential socle.
3. **Eidelheit–Sourour classification** (`exists_continuousLinearEquiv_of_algEquiv`,
   `exists_continuousLinearEquiv_dual_of_algEquivMulOpposite`,
   `exists_conj_or_dual_conj_of_jordanEquiv`): every algebra isomorphism is spatial conjugation
   `S ↦ T ∘L S ∘L T⁻¹`, every anti-isomorphism is dual conjugation `S ↦ V ∘L dualOp S ∘L V⁻¹`, and
   by Herstein's prime-ring theorem every unital Jordan isomorphism has one of these two forms.
4. **Non-vacuity and branch-separation witnesses** on `Fin 2 → ℂ`.

## Main declarations

* `BanachAlgebra.dualOp`, `BanachAlgebra.dualOp_def`, `BanachAlgebra.dualOp_apply`,
  `BanachAlgebra.dualOp_zero`, `BanachAlgebra.dualOp_one`, `BanachAlgebra.dualOp_add`,
  `BanachAlgebra.dualOp_sub`, `BanachAlgebra.dualOp_neg`, `BanachAlgebra.dualOp_smul`,
  `BanachAlgebra.dualOp_comp`, `BanachAlgebra.dualOp_mul`, `BanachAlgebra.norm_dualOp_le`,
  `BanachAlgebra.norm_dualOp`.
* `BanachAlgebra.rankOneOp`, `BanachAlgebra.rankOneOp_def`, `BanachAlgebra.rankOneOp_apply`,
  `BanachAlgebra.rankOneOp_zero_left`, `BanachAlgebra.rankOneOp_zero_right`,
  `BanachAlgebra.rankOneOp_add_left`, `BanachAlgebra.rankOneOp_add_right`,
  `BanachAlgebra.rankOneOp_smul_left`, `BanachAlgebra.rankOneOp_smul_right`,
  `BanachAlgebra.comp_rankOneOp`, `BanachAlgebra.mul_rankOneOp`, `BanachAlgebra.rankOneOp_comp`,
  `BanachAlgebra.rankOneOp_mul`, `BanachAlgebra.rankOneOp_mul_rankOneOp`.
* `BanachAlgebra.rankOneOp_isMinimalIdempotent`,
  `BanachAlgebra.exists_rankOneOp_of_isMinimalIdempotent`,
  `BanachAlgebra.isMinimalIdempotent_iff_exists_rankOneOp`,
  `BanachAlgebra.IsMinimalIdempotent.map_algEquiv`,
  `BanachAlgebra.IsMinimalIdempotent.unop_map_algEquivMulOpposite`.
* `BanachAlgebra.isPrimeRing_continuousLinearMap`,
  `BanachAlgebra.jacobson_continuousLinearMap_eq_bot`, `BanachAlgebra.rankOneOp_mem_socle`,
  `BanachAlgebra.isEssential_socle_continuousLinearMap`.
* `BanachAlgebra.exists_continuousLinearEquiv_of_algEquiv`,
  `BanachAlgebra.exists_continuousLinearEquiv_dual_of_algEquivMulOpposite`,
  `BanachAlgebra.exists_conj_or_dual_conj_of_jordanEquiv`.
* `BanachAlgebra.finTwoComplex_operatorAlgebra_structure`,
  `BanachAlgebra.finTwoComplex_jordanEquiv_conj_witness`,
  `BanachAlgebra.finTwoComplex_jordanEquiv_dualConj_witness`.

## References

* Francois Schulz, *Banach algebra mappings preserving the invertibility of linear pencils*,
  arXiv:2402.03950 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

namespace BanachAlgebra

private lemma exists_apply_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : StrongDual ℂ E} (hf : f ≠ 0) : ∃ x : E, f x = 1 := by
  have hex : ∃ x₀ : E, f x₀ ≠ 0 := by
    by_contra h; push Not at h; exact hf (ContinuousLinearMap.ext h)
  obtain ⟨x₀, hx₀⟩ := hex
  exact ⟨(f x₀)⁻¹ • x₀, by simp [inv_mul_cancel₀ hx₀]⟩

/-! ## Section 1: Banach-space dual operators and rank-one operators -/

section DualAndRankOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The Banach-space dual (adjoint) operator `S^* : StrongDual ℂ X →L[ℂ] StrongDual ℂ X`
sending a bounded linear functional `f` to `f.comp S`. -/
noncomputable def dualOp (S : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X :=
  (ContinuousLinearMap.compL ℂ X X ℂ).flip S

/-- Unfolding lemma for `BanachAlgebra.dualOp`. -/
theorem dualOp_def (S : X →L[ℂ] X) (f : StrongDual ℂ X) : dualOp S f = f.comp S := rfl

@[simp] theorem dualOp_apply (S : X →L[ℂ] X) (f : StrongDual ℂ X) (x : X) :
    dualOp S f x = f (S x) := rfl

@[simp] theorem dualOp_zero : dualOp (0 : X →L[ℂ] X) = 0 := by ext f x; simp

@[simp] theorem dualOp_one : dualOp (1 : X →L[ℂ] X) = 1 := by ext f x; rfl

@[simp] theorem dualOp_add (S T : X →L[ℂ] X) : dualOp (S + T) = dualOp S + dualOp T := by
  ext f x; simp

@[simp] theorem dualOp_sub (S T : X →L[ℂ] X) : dualOp (S - T) = dualOp S - dualOp T := by
  ext f x; simp

@[simp] theorem dualOp_neg (S : X →L[ℂ] X) : dualOp (-S) = -dualOp S := by ext f x; simp

@[simp] theorem dualOp_smul (c : ℂ) (S : X →L[ℂ] X) : dualOp (c • S) = c • dualOp S := by
  ext f x; simp

@[simp] theorem dualOp_comp (S T : X →L[ℂ] X) :
    dualOp (S.comp T) = (dualOp T).comp (dualOp S) := by ext f x; rfl

@[simp] theorem dualOp_mul (S T : X →L[ℂ] X) : dualOp (S * T) = dualOp T * dualOp S := by
  ext f x; rfl

/-- The Banach dual operator is contractive: `‖dualOp S‖ ≤ ‖S‖`. -/
theorem norm_dualOp_le (S : X →L[ℂ] X) : ‖dualOp S‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound (dualOp S) (norm_nonneg S) fun f ↦ ?_
  calc ‖dualOp S f‖ = ‖f.comp S‖ := rfl
    _ ≤ ‖f‖ * ‖S‖ := ContinuousLinearMap.opNorm_comp_le f S
    _ = ‖S‖ * ‖f‖ := mul_comm _ _

/-- The Banach dual operator is an isometry: `‖dualOp S‖ = ‖S‖`. -/
@[simp] theorem norm_dualOp (S : X →L[ℂ] X) : ‖dualOp S‖ = ‖S‖ := by
  refine le_antisymm (norm_dualOp_le S) ?_
  refine ContinuousLinearMap.opNorm_le_bound S (norm_nonneg (dualOp S)) fun x ↦ ?_
  by_cases hx : ‖S x‖ = 0
  · rw [hx]; positivity
  · obtain ⟨f, hf_norm, hf_val⟩ := exists_dual_vector ℂ (S x) hx
    have hval : ‖S x‖ = ‖dualOp S f x‖ := by rw [dualOp_apply, hf_val]; simp
    calc ‖S x‖ = ‖dualOp S f x‖ := hval
      _ ≤ ‖dualOp S f‖ * ‖x‖ := (dualOp S f).le_opNorm x
      _ ≤ (‖dualOp S‖ * ‖f‖) * ‖x‖ := by gcongr; exact (dualOp S).le_opNorm f
      _ = ‖dualOp S‖ * ‖x‖ := by rw [hf_norm, mul_one]

/-- The rank-one bounded operator `z ↦ f z • x` determined by `x : X` and `f : StrongDual ℂ X`. -/
noncomputable def rankOneOp (x : X) (f : StrongDual ℂ X) : X →L[ℂ] X := f.smulRight x

/-- Unfolding lemma for `BanachAlgebra.rankOneOp`. -/
theorem rankOneOp_def (x : X) (f : StrongDual ℂ X) : rankOneOp x f = f.smulRight x := rfl

@[simp] theorem rankOneOp_apply (x : X) (f : StrongDual ℂ X) (z : X) :
    rankOneOp x f z = f z • x := rfl

@[simp] theorem rankOneOp_zero_left (f : StrongDual ℂ X) : rankOneOp (0 : X) f = 0 := by
  ext z; simp

@[simp] theorem rankOneOp_zero_right (x : X) : rankOneOp x (0 : StrongDual ℂ X) = 0 := by
  ext z; simp

theorem rankOneOp_add_left (x y : X) (f : StrongDual ℂ X) :
    rankOneOp (x + y) f = rankOneOp x f + rankOneOp y f := by ext z; simp [smul_add]

theorem rankOneOp_add_right (x : X) (f g : StrongDual ℂ X) :
    rankOneOp x (f + g) = rankOneOp x f + rankOneOp x g := by ext z; simp [add_smul]

@[simp] theorem rankOneOp_smul_left (c : ℂ) (x : X) (f : StrongDual ℂ X) :
    rankOneOp (c • x) f = c • rankOneOp x f := by ext z; exact smul_comm (f z) c x

@[simp] theorem rankOneOp_smul_right (c : ℂ) (x : X) (f : StrongDual ℂ X) :
    rankOneOp x (c • f) = c • rankOneOp x f := by ext z; simp [mul_smul]

@[simp] theorem comp_rankOneOp (S : X →L[ℂ] X) (x : X) (f : StrongDual ℂ X) :
    S.comp (rankOneOp x f) = rankOneOp (S x) f := by ext z; simp

@[simp] theorem mul_rankOneOp (S : X →L[ℂ] X) (x : X) (f : StrongDual ℂ X) :
    S * rankOneOp x f = rankOneOp (S x) f := by ext z; simp

@[simp] theorem rankOneOp_comp (x : X) (f : StrongDual ℂ X) (S : X →L[ℂ] X) :
    (rankOneOp x f).comp S = rankOneOp x (dualOp S f) := by ext z; rfl

@[simp] theorem rankOneOp_mul (x : X) (f : StrongDual ℂ X) (S : X →L[ℂ] X) :
    rankOneOp x f * S = rankOneOp x (dualOp S f) := by ext z; rfl

/-- Product of two rank-one operators: `(x ⊗ f)(y ⊗ g) = f(y) • (x ⊗ g)`. -/
theorem rankOneOp_mul_rankOneOp (x y : X) (f g : StrongDual ℂ X) :
    rankOneOp x f * rankOneOp y g = f y • rankOneOp x g := by ext z; simp

/-- Every rank-one operator `rankOneOp x f` with `f x = 1` is a minimal idempotent in
`X →L[ℂ] X`. -/
theorem rankOneOp_isMinimalIdempotent {x : X} {f : StrongDual ℂ X} (hfx : f x = 1) :
    IsMinimalIdempotent (rankOneOp x f) := by
  refine ⟨by rw [rankOneOp_mul_rankOneOp, hfx, one_smul], fun h0 ↦ ?_, fun S ↦ ⟨f (S x), ?_⟩⟩
  · have hx : x = 0 := by simpa [hfx] using DFunLike.congr_fun h0 x
    exact one_ne_zero (show (1 : ℂ) = 0 by simpa [hx] using hfx.symm)
  · rw [mul_assoc, mul_rankOneOp, rankOneOp_mul_rankOneOp]

/-- **Characterization of minimal idempotents in `X →L[ℂ] X`:** every minimal idempotent `Q` is a
rank-one projection `rankOneOp y h` with `h y = 1`. -/
theorem exists_rankOneOp_of_isMinimalIdempotent {Q : X →L[ℂ] X} (hQ : IsMinimalIdempotent Q) :
    ∃ (y : X) (h : StrongDual ℂ X), h y = 1 ∧ Q = rankOneOp y h := by
  obtain ⟨hQidem, hQne, hQdim⟩ := hQ
  have hex : ∃ y₀ : X, Q y₀ ≠ 0 := by
    by_contra h; push Not at h; exact hQne (ContinuousLinearMap.ext h)
  obtain ⟨y₀, hy₀⟩ := hex
  set y : X := Q y₀
  have hQy : Q y = y := by change (Q * Q) y₀ = Q y₀; rw [hQidem]
  obtain ⟨f₀, hf₀⟩ := SeparatingDual.exists_eq_one (R := ℂ) hy₀
  refine ⟨y, dualOp Q f₀, by rw [dualOp_apply, hQy, hf₀], ?_⟩
  ext z
  obtain ⟨c, hc⟩ := hQdim (rankOneOp z f₀)
  have hQz : Q z = c • y := by
    have hev := DFunLike.congr_fun hc y
    change Q (rankOneOp z f₀ (Q y)) = c • Q y at hev
    rwa [hQy, rankOneOp_apply, hf₀, one_smul] at hev
  have hc_eq : c = f₀ (Q z) := by rw [hQz, map_smul, hf₀, smul_eq_mul, mul_one]
  rw [rankOneOp_apply, dualOp_apply, ← hc_eq, hQz]

/-- An operator `Q : X →L[ℂ] X` is a minimal idempotent if and only if it is a rank-one projection
`rankOneOp y h` with `h y = 1`. -/
theorem isMinimalIdempotent_iff_exists_rankOneOp {Q : X →L[ℂ] X} :
    IsMinimalIdempotent Q ↔ ∃ (y : X) (h : StrongDual ℂ X), h y = 1 ∧ Q = rankOneOp y h :=
  ⟨exists_rankOneOp_of_isMinimalIdempotent,
    fun ⟨_, _, hy, hQ⟩ ↦ hQ ▸ rankOneOp_isMinimalIdempotent hy⟩

end DualAndRankOne

/-! ## Section 2: Operator-algebra structure of `X →L[ℂ] X` -/

section OperatorAlgebraStructure

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- For any nontrivial complex normed space `X`, the operator algebra `X →L[ℂ] X` is a prime
ring. -/
theorem isPrimeRing_continuousLinearMap [Nontrivial X] : IsPrimeRing (X →L[ℂ] X) := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨inferInstance, fun S T hST ↦ ?_⟩
  by_cases hT : T = 0
  · exact Or.inr hT
  · left; by_contra hS
    have hexT : ∃ x₀ : X, T x₀ ≠ 0 := by
      by_contra h; push Not at h; exact hT (ContinuousLinearMap.ext h)
    have hexS : ∃ x₁ : X, S x₁ ≠ 0 := by
      by_contra h; push Not at h; exact hS (ContinuousLinearMap.ext h)
    obtain ⟨x₀, hx₀⟩ := hexT; obtain ⟨x₁, hx₁⟩ := hexS
    obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℂ) hx₀
    have h0 := DFunLike.congr_fun (hST (rankOneOp x₁ f)) x₀
    change S (rankOneOp x₁ f (T x₀)) = 0 at h0
    rw [rankOneOp_apply, hf, one_smul] at h0
    exact hx₁ h0

/-- For any complex normed space `X`, the operator algebra `X →L[ℂ] X` is Jacobson-semisimple. -/
theorem jacobson_continuousLinearMap_eq_bot : Ring.jacobson (X →L[ℂ] X) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro T hT; ext x₀; by_contra hx₀
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℂ) hx₀
  obtain ⟨u, hu⟩ :=
    (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hT) (-rankOneOp x₀ f)
  have hkill : (u : X →L[ℂ] X) x₀ = 0 := by
    rw [hu]; change x₀ + (-(rankOneOp x₀ f (T x₀))) = 0
    rw [rankOneOp_apply, hf, one_smul, add_neg_cancel]
  have hx0 : x₀ = 0 := by
    have hinv := DFunLike.congr_fun u.inv_mul x₀
    change (↑u⁻¹ : X →L[ℂ] X) ((u : X →L[ℂ] X) x₀) = x₀ at hinv
    rw [hkill, map_zero] at hinv; exact hinv.symm
  exact hx₀ (by rw [hx0, map_zero]; rfl)

private lemma isSimpleModule_span_rankOneOp {x : X} {f : StrongDual ℂ X} (hfx : f x = 1) :
    IsSimpleModule (X →L[ℂ] X) (Ideal.span {rankOneOp x f}) := by
  set p : X →L[ℂ] X := rankOneOp x f
  have hp_min := rankOneOp_isMinimalIdempotent hfx
  refine isSimpleModule_iff_isAtom.mpr ⟨fun hbot ↦ hp_min.2.1
    ((Submodule.eq_bot_iff _).mp hbot p (Ideal.subset_span (Set.mem_singleton p))),
    fun L hL ↦ ?_⟩
  by_contra hL0
  obtain ⟨A, hAL, hA0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
  have hAp : A * p = A := by
    obtain ⟨R, rfl⟩ := Ideal.mem_span_singleton'.mp (hL.le hAL); rw [mul_assoc, hp_min.1]
  have hAz : ∀ z : X, A z = f z • A x := fun z ↦ by
    have h1 : A z = (A * p) z := by rw [hAp]
    rw [h1]; change A (f z • x) = f z • A x; rw [map_smul]
  have hAx : A x ≠ 0 := fun hzero ↦ hA0 (by ext z; rw [hAz z, hzero, smul_zero]; rfl)
  obtain ⟨g, hg⟩ := SeparatingDual.exists_eq_one (R := ℂ) hAx
  have hp_eq : rankOneOp x g * A = p := by
    ext z; change g (A z) • x = f z • x; rw [hAz z, map_smul, smul_eq_mul, hg, mul_one]
  have hpL : p ∈ L := hp_eq ▸ L.smul_mem (rankOneOp x g) hAL
  exact hL.ne (le_antisymm hL.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hpL)))

/-- Every rank-one operator lies in the left socle of `X →L[ℂ] X`. -/
theorem rankOneOp_mem_socle (x : X) (f : StrongDual ℂ X) :
    rankOneOp x f ∈ TauCeti.socle (X →L[ℂ] X) (X →L[ℂ] X) := by
  by_cases hf : f = 0
  · rw [hf, rankOneOp_zero_right]; exact Submodule.zero_mem _
  · obtain ⟨x₁, hfx₁⟩ := exists_apply_eq_one hf
    have hmem : rankOneOp x f ∈ Ideal.span {rankOneOp x₁ f} :=
      Ideal.mem_span_singleton'.mpr ⟨rankOneOp x f, by rw [rankOneOp_mul_rankOneOp, hfx₁, one_smul]⟩
    exact TauCeti.le_socle (isSimpleModule_span_rankOneOp hfx₁) hmem

/-- The left socle of `X →L[ℂ] X` is an essential left ideal. -/
theorem isEssential_socle_continuousLinearMap :
    TauCeti.IsEssential (TauCeti.socle (X →L[ℂ] X) (X →L[ℂ] X)) := by
  rw [isEssential_socle_iff_forall_mul_eq_zero jacobson_continuousLinearMap_eq_bot]
  intro S hS; ext x
  by_cases hx : x = 0
  · rw [hx, map_zero]; rfl
  · obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℂ) hx
    simpa [hf] using DFunLike.congr_fun (hS (rankOneOp x f) (rankOneOp_mem_socle x f)) x

end OperatorAlgebraStructure

/-! ## Section 3: Eidelheit–Sourour classification of Jordan isomorphisms -/

section EidelheitSourour

/-- Minimal idempotents are preserved by `ℂ`-algebra isomorphisms. -/
theorem IsMinimalIdempotent.map_algEquiv {A B : Type*} [Ring A] [Algebra ℂ A]
    [Ring B] [Algebra ℂ B] (e : A ≃ₐ[ℂ] B) {p : A} (hp : IsMinimalIdempotent p) :
    IsMinimalIdempotent (e p) := by
  obtain ⟨hpidem, hpne, hpdim⟩ := hp
  refine ⟨by rw [← map_mul, hpidem], fun h0 ↦ hpne (e.injective (h0.trans (map_zero e).symm)),
    fun b ↦ ?_⟩
  obtain ⟨c, hc⟩ := hpdim (e.symm b)
  refine ⟨c, ?_⟩
  calc e p * b * e p = e p * e (e.symm b) * e p := by rw [e.apply_symm_apply]
    _ = e (p * e.symm b * p) := by rw [← map_mul, ← map_mul]
    _ = c • e p := by rw [hc, map_smul]

/-- Minimal idempotents are preserved by `ℂ`-algebra anti-isomorphisms `A ≃ₐ[ℂ] Bᵐᵒᵖ`. -/
theorem IsMinimalIdempotent.unop_map_algEquivMulOpposite {A B : Type*} [Ring A] [Algebra ℂ A]
    [Ring B] [Algebra ℂ B] (e : A ≃ₐ[ℂ] Bᵐᵒᵖ) {p : A} (hp : IsMinimalIdempotent p) :
    IsMinimalIdempotent (MulOpposite.unop (e p)) := by
  obtain ⟨hpidem, hpne, hpdim⟩ := hp
  set q : B := MulOpposite.unop (e p)
  have hqop : MulOpposite.op q = e p := MulOpposite.op_unop (e p)
  refine ⟨MulOpposite.op_injective (by rw [MulOpposite.op_mul, hqop, ← map_mul, hpidem]),
    fun h0 ↦ hpne (e.injective (by rw [← hqop, h0, MulOpposite.op_zero, map_zero])), fun b ↦ ?_⟩
  obtain ⟨c, hc⟩ := hpdim (e.symm (MulOpposite.op b))
  refine ⟨c, MulOpposite.op_injective ?_⟩
  calc MulOpposite.op (q * b * q)
      = MulOpposite.op q * MulOpposite.op b * MulOpposite.op q := by
        rw [MulOpposite.op_mul, MulOpposite.op_mul, mul_assoc]
    _ = e p * e (e.symm (MulOpposite.op b)) * e p := by rw [hqop, e.apply_symm_apply]
    _ = e (p * e.symm (MulOpposite.op b) * p) := by rw [← map_mul, ← map_mul]
    _ = c • MulOpposite.op q := by rw [hc, map_smul, hqop]
    _ = MulOpposite.op (c • q) := (MulOpposite.op_smul c q).symm

private lemma subsingleton_of_subsingleton_clm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (h : Subsingleton (E →L[ℂ] E)) : Subsingleton E := by
  refine ⟨fun x y ↦ ?_⟩
  have h10 : (1 : E →L[ℂ] E) = 0 := Subsingleton.elim 1 0
  have hx : x = 0 := by simpa using DFunLike.congr_fun h10 x
  have hy : y = 0 := by simpa using DFunLike.congr_fun h10 y
  rw [hx, hy]

private def continuousLinearEquivOfSubsingleton {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [Subsingleton E] [Subsingleton F] : E ≃L[ℂ] F where
  toFun _ := 0
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := Subsingleton.elim _ _
  map_smul' _ _ := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- Weakly continuous linear maps between complex Banach spaces are norm-continuous by the
Closed Graph Theorem. -/
private lemma continuous_of_forall_dual_continuous {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →ₗ[ℂ] F) (hL : ∀ g : StrongDual ℂ F, Continuous fun x ↦ g (L x)) : Continuous L := by
  refine L.continuous_of_seq_closed_graph fun u x y hu hLu ↦ ?_
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)]
  exact fun g ↦ tendsto_nhds_unique ((g.continuous.tendsto y).comp hLu) (((hL g).tendsto x).comp hu)

section EidelheitIso

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **Eidelheit's Theorem (algebra isomorphism case):** every `ℂ`-algebra isomorphism
`e : (X →L[ℂ] X) ≃ₐ[ℂ] (Y →L[ℂ] Y)` between operator algebras on complex Banach spaces is spatial
conjugation `S ↦ T ∘L S ∘L T⁻¹` for some `T : X ≃L[ℂ] Y`. -/
theorem exists_continuousLinearEquiv_of_algEquiv (e : (X →L[ℂ] X) ≃ₐ[ℂ] (Y →L[ℂ] Y)) :
    ∃ T : X ≃L[ℂ] Y, ∀ S : X →L[ℂ] X,
      e S = T.toContinuousLinearMap.comp (S.comp T.symm.toContinuousLinearMap) := by
  by_cases hX : Nontrivial X
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    obtain ⟨f₀, hf₀⟩ := SeparatingDual.exists_eq_one (R := ℂ) hx₀
    set P₀ : X →L[ℂ] X := rankOneOp x₀ f₀
    obtain ⟨y₀, h₀, hh₀, heP₀⟩ :=
      exists_rankOneOp_of_isMinimalIdempotent ((rankOneOp_isMinimalIdempotent hf₀).map_algEquiv e)
    let T_lin : X →ₗ[ℂ] Y :=
      { toFun := fun x ↦ e (rankOneOp x f₀) y₀
        map_add' := fun x₁ x₂ ↦ by rw [rankOneOp_add_left, map_add]; rfl
        map_smul' := fun c x ↦ by rw [rankOneOp_smul_left, map_smul]; rfl }
    let T_inv : Y →ₗ[ℂ] X :=
      { toFun := fun y ↦ e.symm (rankOneOp y h₀) x₀
        map_add' := fun y₁ y₂ ↦ by rw [rankOneOp_add_left, map_add]; rfl
        map_smul' := fun c y ↦ by rw [rankOneOp_smul_left, map_smul]; rfl }
    have hT_inter : ∀ (S : X →L[ℂ] X) (x : X), T_lin (S x) = e S (T_lin x) := fun S x ↦ by
      change e (rankOneOp (S x) f₀) y₀ = e S (e (rankOneOp x f₀) y₀)
      rw [← mul_rankOneOp, map_mul]; rfl
    have hTinv_inter : ∀ (U : Y →L[ℂ] Y) (y : Y), T_inv (U y) = e.symm U (T_inv y) := fun U y ↦ by
      change e.symm (rankOneOp (U y) h₀) x₀ = e.symm U (e.symm (rankOneOp y h₀) x₀)
      rw [← mul_rankOneOp, map_mul]; rfl
    have hTx₀ : T_lin x₀ = y₀ := by
      change e P₀ y₀ = y₀; rw [heP₀, rankOneOp_apply, hh₀, one_smul]
    have hTinv_y₀ : T_inv y₀ = x₀ := by
      change e.symm (rankOneOp y₀ h₀) x₀ = x₀
      rw [← heP₀, e.symm_apply_apply]; simp [hf₀]
    have hleft : ∀ x : X, T_inv (T_lin x) = x := fun x ↦ by
      change T_inv (e (rankOneOp x f₀) y₀) = x
      rw [hTinv_inter, e.symm_apply_apply, hTinv_y₀, rankOneOp_apply, hf₀, one_smul]
    have hright : ∀ y : Y, T_lin (T_inv y) = y := fun y ↦ by
      change T_lin (e.symm (rankOneOp y h₀) x₀) = y
      rw [hT_inter, e.apply_symm_apply, hTx₀, rankOneOp_apply, hh₀, one_smul]
    have hT_cont : Continuous T_lin := by
      refine continuous_of_forall_dual_continuous T_lin fun g ↦ ?_
      by_cases hg : g = 0
      · rw [hg]; exact continuous_const
      · obtain ⟨y₂, hgy₂⟩ := exists_apply_eq_one hg
        have hy₂_ne : T_inv y₂ ≠ 0 := fun h0 ↦ by
          have : y₂ = 0 := by rw [← hright y₂, h0, map_zero]
          exact one_ne_zero (show (1 : ℂ) = 0 by simpa [this] using hgy₂.symm)
        obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℂ) hy₂_ne
        let R : X →L[ℂ] X := e.symm (rankOneOp y₂ g)
        have hfun : (fun x ↦ g (T_lin x)) = fun x ↦ f (R x) := by
          funext x
          have hRx : R x = g (T_lin x) • T_inv y₂ := by
            calc R x = e.symm (rankOneOp y₂ g) (T_inv (T_lin x)) := by rw [hleft]
              _ = T_inv (rankOneOp y₂ g (T_lin x)) := (hTinv_inter _ _).symm
              _ = g (T_lin x) • T_inv y₂ := by rw [rankOneOp_apply, map_smul]
          rw [hRx, map_smul, smul_eq_mul, hf, mul_one]
        rw [hfun]; exact (f.comp R).continuous
    let T_clm : X →L[ℂ] Y := ⟨T_lin, hT_cont⟩
    let T : X ≃L[ℂ] Y := ContinuousLinearEquiv.ofBijective T_clm
      (LinearMap.ker_eq_bot.mpr (Function.LeftInverse.injective hleft))
      (LinearMap.range_eq_top.mpr (Function.RightInverse.surjective hright))
    refine ⟨T, fun S ↦ ?_⟩
    ext y; change e S y = T_lin (S (T.symm y))
    rw [hT_inter]; congr 1; exact (T.apply_symm_apply y).symm
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hX
    have : Subsingleton (Y →L[ℂ] Y) := e.symm.injective.subsingleton
    have : Subsingleton Y := subsingleton_of_subsingleton_clm inferInstance
    exact ⟨continuousLinearEquivOfSubsingleton, fun _ ↦ Subsingleton.elim _ _⟩

end EidelheitIso

section EidelheitAnti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **Eidelheit's Theorem (algebra anti-isomorphism case):** every `ℂ`-algebra anti-isomorphism
`e : (X →L[ℂ] X) ≃ₐ[ℂ] (Y →L[ℂ] Y)ᵐᵒᵖ` from the operator algebra of a complex normed space `X` to
the opposite operator algebra of a complex Banach space `Y` is dual conjugation
`S ↦ V ∘L dualOp S ∘L V⁻¹` for some `V : StrongDual ℂ X ≃L[ℂ] Y`. -/
theorem exists_continuousLinearEquiv_dual_of_algEquivMulOpposite
    (e : (X →L[ℂ] X) ≃ₐ[ℂ] (Y →L[ℂ] Y)ᵐᵒᵖ) :
    ∃ V : StrongDual ℂ X ≃L[ℂ] Y, ∀ S : X →L[ℂ] X,
      MulOpposite.unop (e S) =
        V.toContinuousLinearMap.comp ((dualOp S).comp V.symm.toContinuousLinearMap) := by
  by_cases hX : Nontrivial X
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    obtain ⟨f₀, hf₀⟩ := SeparatingDual.exists_eq_one (R := ℂ) hx₀
    set P₀ : X →L[ℂ] X := rankOneOp x₀ f₀
    obtain ⟨y₀, h₀, hh₀, heP₀⟩ := exists_rankOneOp_of_isMinimalIdempotent
      ((rankOneOp_isMinimalIdempotent hf₀).unop_map_algEquivMulOpposite e)
    have heP₀_op : e P₀ = MulOpposite.op (rankOneOp y₀ h₀) := by rw [← heP₀, MulOpposite.op_unop]
    let V_lin : StrongDual ℂ X →ₗ[ℂ] Y :=
      { toFun := fun f ↦ MulOpposite.unop (e (rankOneOp x₀ f)) y₀
        map_add' := fun f₁ f₂ ↦ by rw [rankOneOp_add_right, map_add, MulOpposite.unop_add]; rfl
        map_smul' := fun c f ↦ by rw [rankOneOp_smul_right, map_smul, MulOpposite.unop_smul]; rfl }
    let W_lin : Y →ₗ[ℂ] StrongDual ℂ X :=
      { toFun := fun y ↦ dualOp (e.symm (MulOpposite.op (rankOneOp y h₀))) f₀
        map_add' := fun y₁ y₂ ↦ by
          rw [rankOneOp_add_left, MulOpposite.op_add, map_add, dualOp_add]; rfl
        map_smul' := fun c y ↦ by
          rw [rankOneOp_smul_left, MulOpposite.op_smul, map_smul, dualOp_smul]; rfl }
    have hV_inter : ∀ (S : X →L[ℂ] X) (f : StrongDual ℂ X),
        V_lin (dualOp S f) = MulOpposite.unop (e S) (V_lin f) := fun S f ↦ by
      change MulOpposite.unop (e (rankOneOp x₀ (dualOp S f))) y₀ =
        MulOpposite.unop (e S) (MulOpposite.unop (e (rankOneOp x₀ f)) y₀)
      rw [← rankOneOp_mul, map_mul, MulOpposite.unop_mul]; rfl
    have hW_inter : ∀ (U : Y →L[ℂ] Y) (y : Y),
        W_lin (U y) = dualOp (e.symm (MulOpposite.op U)) (W_lin y) := fun U y ↦ by
      change dualOp (e.symm (MulOpposite.op (rankOneOp (U y) h₀))) f₀ =
        dualOp (e.symm (MulOpposite.op U))
          (dualOp (e.symm (MulOpposite.op (rankOneOp y h₀))) f₀)
      rw [← mul_rankOneOp, MulOpposite.op_mul, map_mul, dualOp_mul]; rfl
    have hVf₀ : V_lin f₀ = y₀ := by
      change MulOpposite.unop (e P₀) y₀ = y₀; rw [heP₀, rankOneOp_apply, hh₀, one_smul]
    have hWy₀ : W_lin y₀ = f₀ := by
      change dualOp (e.symm (MulOpposite.op (rankOneOp y₀ h₀))) f₀ = f₀
      rw [← heP₀_op, e.symm_apply_apply]; ext x
      rw [dualOp_apply, rankOneOp_apply, map_smul, smul_eq_mul, hf₀, mul_one]
    have hleft : ∀ f : StrongDual ℂ X, W_lin (V_lin f) = f := fun f ↦ by
      change W_lin (MulOpposite.unop (e (rankOneOp x₀ f)) y₀) = f
      rw [hW_inter, MulOpposite.op_unop, e.symm_apply_apply, hWy₀]; ext x
      rw [dualOp_apply, rankOneOp_apply, map_smul, smul_eq_mul, hf₀, mul_one]
    have hright : ∀ y : Y, V_lin (W_lin y) = y := fun y ↦ by
      change V_lin (dualOp (e.symm (MulOpposite.op (rankOneOp y h₀))) f₀) = y
      rw [hV_inter, e.apply_symm_apply, MulOpposite.unop_op, hVf₀, rankOneOp_apply, hh₀, one_smul]
    have hV_cont : Continuous V_lin := by
      refine continuous_of_forall_dual_continuous V_lin fun g ↦ ?_
      by_cases hg : g = 0
      · rw [hg]; exact continuous_const
      · obtain ⟨y₂, hgy₂⟩ := exists_apply_eq_one hg
        have hWy₂_ne : W_lin y₂ ≠ 0 := fun h0 ↦ by
          have : y₂ = 0 := by rw [← hright y₂, h0, map_zero]
          exact one_ne_zero (show (1 : ℂ) = 0 by simpa [this] using hgy₂.symm)
        obtain ⟨x₂, hWx₂⟩ := exists_apply_eq_one hWy₂_ne
        let S : X →L[ℂ] X := e.symm (MulOpposite.op (rankOneOp y₂ g))
        have hfun : (fun f : StrongDual ℂ X ↦ g (V_lin f)) =
            fun f ↦ ContinuousLinearMap.apply ℂ ℂ (S x₂) f := by
          funext f
          have hSf : dualOp S f = g (V_lin f) • W_lin y₂ := by
            calc dualOp S f = dualOp S (W_lin (V_lin f)) := by rw [hleft]
              _ = W_lin (rankOneOp y₂ g (V_lin f)) := (hW_inter _ _).symm
              _ = g (V_lin f) • W_lin y₂ := by rw [rankOneOp_apply, map_smul]
          simpa [dualOp_apply, hWx₂] using (DFunLike.congr_fun hSf x₂).symm
        rw [hfun]; exact (ContinuousLinearMap.apply ℂ ℂ (S x₂)).continuous
    let V_clm : StrongDual ℂ X →L[ℂ] Y := ⟨V_lin, hV_cont⟩
    let V : StrongDual ℂ X ≃L[ℂ] Y := ContinuousLinearEquiv.ofBijective V_clm
      (LinearMap.ker_eq_bot.mpr (Function.LeftInverse.injective hleft))
      (LinearMap.range_eq_top.mpr (Function.RightInverse.surjective hright))
    refine ⟨V, fun S ↦ ?_⟩
    ext y; change MulOpposite.unop (e S) y = V_lin (dualOp S (V.symm y))
    rw [hV_inter]; congr 1; exact (V.apply_symm_apply y).symm
  · have : Subsingleton X := not_nontrivial_iff_subsingleton.mp hX
    have : Subsingleton (Y →L[ℂ] Y)ᵐᵒᵖ := e.symm.injective.subsingleton
    have : Subsingleton (Y →L[ℂ] Y) := MulOpposite.op_injective.subsingleton
    have : Subsingleton Y := subsingleton_of_subsingleton_clm inferInstance
    exact ⟨continuousLinearEquivOfSubsingleton, fun _ ↦ Subsingleton.elim _ _⟩

end EidelheitAnti

section EidelheitJordan

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **Eidelheit–Sourour Theorem:** every unital square-preserving `ℂ`-linear equivalence
`J : (X →L[ℂ] X) ≃ₗ[ℂ] (Y →L[ℂ] Y)` between operator algebras on complex Banach spaces is either
spatial conjugation `S ↦ T ∘L S ∘L T⁻¹` by a `T : X ≃L[ℂ] Y` or dual conjugation
`S ↦ V ∘L dualOp S ∘L V⁻¹` by a `V : StrongDual ℂ X ≃L[ℂ] Y`. -/
theorem exists_conj_or_dual_conj_of_jordanEquiv
    (J : (X →L[ℂ] X) ≃ₗ[ℂ] (Y →L[ℂ] Y))
    (h1 : J 1 = 1) (hsq : ∀ S : X →L[ℂ] X, J (S ^ 2) = J S ^ 2) :
    (∃ T : X ≃L[ℂ] Y, ∀ S : X →L[ℂ] X,
      J S = T.toContinuousLinearMap.comp (S.comp T.symm.toContinuousLinearMap)) ∨
    (∃ V : StrongDual ℂ X ≃L[ℂ] Y, ∀ S : X →L[ℂ] X,
      J S = V.toContinuousLinearMap.comp ((dualOp S).comp V.symm.toContinuousLinearMap)) := by
  by_cases hY : Nontrivial Y
  · have : IsPrimeRing (Y →L[ℂ] Y) := isPrimeRing_continuousLinearMap
    have h2 : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.mpr two_ne_zero
    rcases J.exists_algEquiv_or_algEquivMulOpposite_of_map_sq h1 h2 hsq with
      ⟨e, he⟩ | ⟨e, he⟩
    · left
      obtain ⟨T, hT⟩ := exists_continuousLinearEquiv_of_algEquiv e
      exact ⟨T, fun S ↦ (he S).symm.trans (hT S)⟩
    · right
      obtain ⟨V, hV⟩ := exists_continuousLinearEquiv_dual_of_algEquivMulOpposite e
      exact ⟨V, fun S ↦ (he S).symm.trans (hV S)⟩
  · have : Subsingleton Y := not_nontrivial_iff_subsingleton.mp hY
    have : Subsingleton (X →L[ℂ] X) := J.injective.subsingleton
    have : Subsingleton X := subsingleton_of_subsingleton_clm inferInstance
    exact Or.inl ⟨continuousLinearEquivOfSubsingleton, fun _ ↦ Subsingleton.elim _ _⟩

end EidelheitJordan

end EidelheitSourour

/-! ## Section 4: Non-vacuity and branch-separation witnesses on `Fin 2 → ℂ` -/

section Witnesses

private abbrev E2 : Type := Fin 2 → ℂ

private def e2Vec (i : Fin 2) : E2 := Pi.single i 1

private noncomputable def e2Dual (i : Fin 2) : StrongDual ℂ E2 := ContinuousLinearMap.proj i

private lemma e2Dual_e2Vec (i j : Fin 2) : e2Dual i (e2Vec j) = if i = j then 1 else 0 := by
  simp [e2Dual, e2Vec, Pi.single_apply]

private lemma finTwoComplex_noncomm :
    ∃ A B : E2 →L[ℂ] E2, A * B ≠ B * A := by
  refine ⟨rankOneOp (e2Vec 0) (e2Dual 1), rankOneOp (e2Vec 1) (e2Dual 0), fun h ↦ ?_⟩
  have hev := congr_fun (DFunLike.congr_fun h (e2Vec 0)) 0
  change (e2Dual 1 (e2Dual 0 (e2Vec 0) • e2Vec 1) • e2Vec 0) 0 =
    (e2Dual 0 (e2Dual 1 (e2Vec 0) • e2Vec 0) • e2Vec 1) 0 at hev
  rw [map_smul, map_smul, e2Dual_e2Vec, e2Dual_e2Vec, e2Dual_e2Vec] at hev
  simp [e2Vec] at hev

private noncomputable def finTwoDualEquiv : StrongDual ℂ E2 ≃L[ℂ] E2 := by
  let V_lin : StrongDual ℂ E2 →ₗ[ℂ] E2 :=
    { toFun := fun f i ↦ f (e2Vec i)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  let W_lin : E2 →ₗ[ℂ] StrongDual ℂ E2 :=
    { toFun := fun y ↦ y 0 • e2Dual 0 + y 1 • e2Dual 1
      map_add' := fun _ _ ↦ by ext x; simp [add_smul]; ring
      map_smul' := fun _ _ ↦ by ext x; simp [mul_smul, smul_add] }
  have hleft : ∀ f : StrongDual ℂ E2, W_lin (V_lin f) = f := fun f ↦ by
    ext x
    have hx : x = x 0 • e2Vec 0 + x 1 • e2Vec 1 := by ext i; fin_cases i <;> simp [e2Vec]
    conv_rhs => rw [hx]
    simp [W_lin, V_lin, e2Dual, mul_comm]
  have hright : ∀ y : E2, V_lin (W_lin y) = y := fun y ↦ by
    ext i; fin_cases i <;> simp [V_lin, W_lin, e2Dual_e2Vec]
  let V_clm : StrongDual ℂ E2 →L[ℂ] E2 :=
    ⟨V_lin, continuous_pi fun i ↦ (ContinuousLinearMap.apply ℂ ℂ (e2Vec i)).continuous⟩
  exact ContinuousLinearEquiv.ofBijective V_clm
    (LinearMap.ker_eq_bot.mpr (Function.LeftInverse.injective hleft))
    (LinearMap.range_eq_top.mpr (Function.RightInverse.surjective hright))

/-- Non-vacuity witness on `Fin 2 → ℂ`: `(Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)` is prime,
Jacobson-semisimple, has essential socle, and possesses a proper minimal idempotent in its socle. -/
theorem finTwoComplex_operatorAlgebra_structure :
    IsPrimeRing ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) ∧
      Ring.jacobson ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) = ⊥ ∧
      TauCeti.IsEssential (TauCeti.socle ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))
        ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))) ∧
      ∃ P : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ),
        IsMinimalIdempotent P ∧ P ≠ 1 ∧
          P ∈ TauCeti.socle ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))
            ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) := by
  refine ⟨isPrimeRing_continuousLinearMap, jacobson_continuousLinearMap_eq_bot,
    isEssential_socle_continuousLinearMap, rankOneOp (e2Vec 0) (e2Dual 0),
    rankOneOp_isMinimalIdempotent (by simp [e2Dual_e2Vec]), fun h1 ↦ ?_,
    rankOneOp_mem_socle (e2Vec 0) (e2Dual 0)⟩
  have hev := congr_fun (DFunLike.congr_fun h1 (e2Vec 1)) 1
  change (e2Dual 0 (e2Vec 1) • e2Vec 0) 1 = e2Vec 1 1 at hev
  rw [e2Dual_e2Vec] at hev; simp [e2Vec] at hev

/-- Non-vacuity witness (spatial-conjugation branch): on `Fin 2 → ℂ`, the identity Jordan
automorphism satisfies the hypotheses of `exists_conj_or_dual_conj_of_jordanEquiv`, is spatial
conjugation by `ContinuousLinearEquiv.refl`, and is not anti-multiplicative. -/
theorem finTwoComplex_jordanEquiv_conj_witness :
    let J := LinearEquiv.refl ℂ ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))
    J 1 = 1 ∧
      (∀ S : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ), J (S ^ 2) = J S ^ 2) ∧
      (∃ T : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ), ∀ S,
        J S = T.toContinuousLinearMap.comp (S.comp T.symm.toContinuousLinearMap)) ∧
      ¬ (∀ A B : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ), J (A * B) = J B * J A) := by
  refine ⟨rfl, fun _ ↦ rfl, ⟨ContinuousLinearEquiv.refl ℂ _, fun _ ↦ by ext x; rfl⟩,
    fun hanti ↦ ?_⟩
  obtain ⟨A, B, hne⟩ := finTwoComplex_noncomm; exact hne (hanti A B)

/-- Non-vacuity witness (dual-conjugation branch): on `Fin 2 → ℂ`, dual conjugation by
`StrongDual ℂ (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ)` defines a unital square-preserving linear equivalence
that is anti-multiplicative and not multiplicative. -/
theorem finTwoComplex_jordanEquiv_dualConj_witness :
    ∃ J : ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) ≃ₗ[ℂ] ((Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)),
      J 1 = 1 ∧
      (∀ S : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ), J (S ^ 2) = J S ^ 2) ∧
      (∃ V : StrongDual ℂ (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ), ∀ S,
        J S = V.toContinuousLinearMap.comp ((dualOp S).comp V.symm.toContinuousLinearMap)) ∧
      ¬ (∀ A B : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ), J (A * B) = J A * J B) := by
  let V : StrongDual ℂ E2 ≃L[ℂ] E2 := finTwoDualEquiv
  let f : (E2 →L[ℂ] E2) → (E2 →L[ℂ] E2) :=
    fun S ↦ V.toContinuousLinearMap.comp ((dualOp S).comp V.symm.toContinuousLinearMap)
  have hf_mul : ∀ A B : E2 →L[ℂ] E2, f (A * B) = f B * f A := fun A B ↦ by
    apply ContinuousLinearMap.ext; intro x
    change V (dualOp (A * B) (V.symm x)) = V (dualOp B (V.symm (V (dualOp A (V.symm x)))))
    rw [V.symm_apply_apply, dualOp_mul]; rfl
  have hf_inv : ∀ S : E2 →L[ℂ] E2, f (f S) = S := fun S ↦ by
    ext x i
    have hV : ∀ (g : StrongDual ℂ E2) (j : Fin 2), V g j = g (e2Vec j) := fun _ _ ↦ rfl
    have hVs : ∀ (y : E2) (z : E2), V.symm y z = y 0 * z 0 + y 1 * z 1 := fun y z ↦ by
      have h1 : V (y 0 • e2Dual 0 + y 1 • e2Dual 1) = y := by
        ext j; fin_cases j <;> simp [hV, e2Dual_e2Vec]
      have h2 : V.symm y = y 0 • e2Dual 0 + y 1 • e2Dual 1 :=
        V.injective (by rw [V.apply_symm_apply, h1])
      rw [h2]; simp [e2Dual]
    have hx : x = x 0 • e2Vec 0 + x 1 • e2Vec 1 := by ext j; fin_cases j <;> simp [e2Vec]
    change V (dualOp (f S) (V.symm x)) i = S x i
    rw [hV, dualOp_apply, hVs]
    change x 0 * V (dualOp S (V.symm (e2Vec i))) 0 +
      x 1 * V (dualOp S (V.symm (e2Vec i))) 1 = S x i
    rw [hV, hV, dualOp_apply, dualOp_apply, hVs, hVs]
    conv_rhs => rw [hx, map_add, map_smul, map_smul]
    fin_cases i <;> simp [e2Vec]
  let J : (E2 →L[ℂ] E2) ≃ₗ[ℂ] (E2 →L[ℂ] E2) :=
    { toFun := f, invFun := f, left_inv := hf_inv, right_inv := hf_inv
      map_add' := fun A B ↦ by ext x; simp [f, dualOp_add]
      map_smul' := fun c A ↦ by ext x; simp [f, dualOp_smul] }
  refine ⟨J, ?_, fun S ↦ by simp only [sq]; exact hf_mul S S, ⟨V, fun _ ↦ rfl⟩, fun hmul ↦ ?_⟩
  · apply ContinuousLinearMap.ext; intro x
    change V (dualOp (1 : E2 →L[ℂ] E2) (V.symm x)) = x; simp
  · obtain ⟨A, B, hne⟩ := finTwoComplex_noncomm
    exact hne (J.injective ((hf_mul A B).trans (hmul B A).symm))

end Witnesses

end BanachAlgebra
