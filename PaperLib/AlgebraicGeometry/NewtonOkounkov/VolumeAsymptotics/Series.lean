module

public import PaperLib.AlgebraicGeometry.NewtonOkounkov.LinearValuation.Basic
public import PaperLib.AlgebraicGeometry.NewtonOkounkov.LinearValuation.FlagValuation
public import PaperLib.AlgebraicGeometry.NewtonOkounkov.SemigroupBody.Basic
public import PaperLib.AlgebraicGeometry.NewtonOkounkov.SemigroupBody.Polyhedral
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Graded Linear Series, Valuation Semigroups, and Hilbert Realization

Given a graded linear series `W : ℕ → Submodule k A` in a commutative `k`-algebra `A` with a
`k`-algebra valuation `v : AlgebraValuation k A Γ`, this module defines `IsGradedLinearSeries`,
coordinate transport equivalences (`lexPiToPiIntAddEquiv`, `lexFinsuppToPiIntAddEquiv`,
`lexPiCastAddHom`), and the graded valuation semigroup `v.seriesSemigroup W`, Okounkov cone
`v.seriesOkounkovCone W ι`, and Newton–Okounkov body `v.seriesNewtonOkounkovBody W ι`, together
with the exact Hilbert realization `|(v.seriesSemigroup W)_m| = finrank k (W m)` under
one-dimensional leaves.

## Main declarations

* `IsGradedLinearSeries`, `isGradedLinearSeries_def`, `isGradedLinearSeries_iff`,
  `IsGradedLinearSeries.algebraMap_mem_zero`, `IsGradedLinearSeries.mul_le`,
  `IsGradedLinearSeries.pow_mem`, `IsGradedLinearSeries.comp_mul_left`,
  `IsGradedLinearSeries.inf`, `IsGradedLinearSeries.comap`, `IsGradedLinearSeries.prod_mem`,
  `instIsGradedLinearSeriesConstTop`, `Submodule.instIsGradedLinearSeriesPow`,
  `not_isGradedLinearSeries_const_bot`,
  `MvPolynomial.instIsGradedLinearSeriesRestrictTotalDegreeMul`,
  `MvPolynomial.instIsGradedLinearSeriesRestrictTotalDegree`,
  `MvPolynomial.exists_nontrivial_isGradedLinearSeries`,
  `Polynomial.not_isGradedLinearSeries_degreeLE_succ`.
* `lexPiToPiIntAddEquiv`, `lexFinsuppToPiIntAddEquiv`, `lexPiCastAddHom`,
  `AddSubmonoid.gradedLevel_map_prodMap`, `AddSubmonoid.scaledLevel_map_prodMap`,
  `AddSubmonoid.rescaledPoints_map_prodMap`, `AddSubmonoid.okounkovCone_map_prodMap`,
  `AddSubmonoid.newtonOkounkovBody_map_prodMap`.
* `AlgebraValuation.seriesSemigroup`, `AlgebraValuation.gradedLevel_seriesSemigroup`,
  `AlgebraValuation.hasZeroDegreeBase_seriesSemigroup_of_le_one`,
  `AlgebraValuation.seriesOkounkovCone`, `AlgebraValuation.mem_seriesOkounkovCone_iff`,
  `AlgebraValuation.seriesNewtonOkounkovBody`,
  `AlgebraValuation.mem_seriesNewtonOkounkovBody_iff`,
  `AlgebraValuation.finite_gradedLevel_seriesSemigroup`,
  `AlgebraValuation.ncard_gradedLevel_seriesSemigroup_le_finrank`,
  `AlgebraValuation.ncard_gradedLevel_seriesSemigroup_eq_finrank`,
  `AlgebraValuation.finite_and_ncard_gradedLevel_seriesSemigroup_eq_finrank`,
  `AlgebraValuation.seriesSemigroup_mono`.

## References

* Alexey Yashunsky, Dmitrii Tabalin, *Value distributions for read-once polynomials on finite
  fields*, arXiv:2608.00081 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped Polynomial

/-! ### 1. Graded Linear Series -/

/-- Family `W : ℕ → Submodule k A` with `1 ∈ W 0` and `f ∈ W m → g ∈ W n → f * g ∈ W (m + n)`. -/
class IsGradedLinearSeries {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    (W : ℕ → Submodule k A) : Prop where
  /-- The multiplicative identity lies in degree zero. -/
  one_mem_zero : (1 : A) ∈ W 0
  /-- Multiplication of graded pieces lands in the summed degree. -/
  mul_mem : ∀ {m n : ℕ} {f g : A}, f ∈ W m → g ∈ W n → f * g ∈ W (m + n)

section GradedLinearSeriesAPI
variable {k A : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
/-- Definitional characterization of `IsGradedLinearSeries W`. -/
theorem isGradedLinearSeries_def (W : ℕ → Submodule k A) : IsGradedLinearSeries W ↔
    (1 : A) ∈ W 0 ∧ ∀ {m n : ℕ} {f g : A}, f ∈ W m → g ∈ W n → f * g ∈ W (m + n) :=
  ⟨fun h ↦ ⟨h.one_mem_zero, h.mul_mem⟩, fun ⟨h0, hmul⟩ ↦ ⟨h0, hmul⟩⟩

/-- `IsGradedLinearSeries W` holds iff `1 ∈ W 0` and products from `W m` and `W n` land in
`W (m + n)`. -/
@[grind =] theorem isGradedLinearSeries_iff {W : ℕ → Submodule k A} : IsGradedLinearSeries W ↔
    (1 : A) ∈ W 0 ∧ ∀ {m n : ℕ} {f g : A}, f ∈ W m → g ∈ W n → f * g ∈ W (m + n) :=
  isGradedLinearSeries_def W
namespace IsGradedLinearSeries
/-- Every scalar `algebraMap k A c` belongs to `W 0` in a graded linear series `W`. -/
theorem algebraMap_mem_zero (W : ℕ → Submodule k A) [IsGradedLinearSeries W] (c : k) :
    algebraMap k A c ∈ W 0 := by simpa [Algebra.smul_def] using (W 0).smul_mem c one_mem_zero

/-- Submodule product inclusion `W m * W n ≤ W (m + n)` for a graded linear series `W`. -/
theorem mul_le (W : ℕ → Submodule k A) [IsGradedLinearSeries W] (m n : ℕ) :
    W m * W n ≤ W (m + n) := Submodule.mul_le.mpr fun _ hf _ hg ↦ mul_mem hf hg

/-- For `f ∈ W m` and `r : ℕ`, the power `f ^ r` belongs to `W (r * m)`. -/
theorem pow_mem {W : ℕ → Submodule k A} [IsGradedLinearSeries W] {m : ℕ} {f : A}
    (hf : f ∈ W m) (r : ℕ) : f ^ r ∈ W (r * m) :=
  Nat.rec (by simpa using one_mem_zero)
    (fun _ ih ↦ by rw [pow_succ, Nat.succ_mul]; exact mul_mem ih hf) r

/-- Veronese rescaling `fun m ↦ W (p * m)` preserves `IsGradedLinearSeries`. -/
theorem comp_mul_left {W : ℕ → Submodule k A} (hW : IsGradedLinearSeries W) (p : ℕ) :
    IsGradedLinearSeries (fun m ↦ W (p * m)) :=
  ⟨by simpa using hW.one_mem_zero, fun hf hg ↦ by simpa [mul_add] using hW.mul_mem hf hg⟩

/-- Levelwise intersection of two graded linear series is a graded linear series. -/
theorem inf {W₁ W₂ : ℕ → Submodule k A} (h₁ : IsGradedLinearSeries W₁)
    (h₂ : IsGradedLinearSeries W₂) : IsGradedLinearSeries (fun m ↦ W₁ m ⊓ W₂ m) :=
  ⟨⟨h₁.one_mem_zero, h₂.one_mem_zero⟩, fun hf hg ↦ ⟨h₁.mul_mem hf.1 hg.1, h₂.mul_mem hf.2 hg.2⟩⟩

/-- Pulling back a graded linear series along a `k`-algebra homomorphism preserves it. -/
theorem comap {B : Type*} [Semiring B] [Algebra k B] {W : ℕ → Submodule k A}
    (hW : IsGradedLinearSeries W) (φ : B →ₐ[k] A) :
    IsGradedLinearSeries (fun m ↦ (W m).comap φ.toLinearMap) :=
  ⟨by simpa using hW.one_mem_zero, fun hf hg ↦ by simpa using hW.mul_mem hf hg⟩
end IsGradedLinearSeries
/-- The constant top family `fun _ ↦ ⊤` is a graded linear series. -/
instance instIsGradedLinearSeriesConstTop :
    IsGradedLinearSeries (fun _ : ℕ ↦ (⊤ : Submodule k A)) := ⟨Submodule.mem_top, fun _ _ ↦ trivial⟩
namespace Submodule
/-- Submodule powers `fun m ↦ V ^ m` of any `V : Submodule k A` form a graded linear series. -/
instance instIsGradedLinearSeriesPow (V : Submodule k A) :
    IsGradedLinearSeries (fun m : ℕ ↦ V ^ m) :=
  ⟨by rw [pow_zero]; exact Submodule.mem_one.mpr ⟨1, map_one (algebraMap k A)⟩,
    fun {_ _ _ _} hf hg ↦ by rw [pow_add]; exact Submodule.mul_mem_mul hf hg⟩
end Submodule
/-- Over a nontrivial `k`-algebra, `fun _ ↦ ⊥` is not a graded linear series. -/
theorem not_isGradedLinearSeries_const_bot [Nontrivial A] :
    ¬ IsGradedLinearSeries (fun _ : ℕ ↦ (⊥ : Submodule k A)) :=
  fun h ↦ one_ne_zero ((Submodule.mem_bot k).mp h.one_mem_zero)
end GradedLinearSeriesAPI
section GradedLinearSeriesComm
variable {k A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]
/-- Finite products in a commutative `k`-algebra respect graded linear series degrees. -/
theorem IsGradedLinearSeries.prod_mem {W : ℕ → Submodule k A} [IsGradedLinearSeries W] {ι : Type*}
    (s : Finset ι) (d : ι → ℕ) (f : ι → A) (hf : ∀ i ∈ s, f i ∈ W (d i)) :
    (∏ i ∈ s, f i) ∈ W (∑ i ∈ s, d i) := by
  classical induction s using Finset.cons_induction with
  | empty => simpa using IsGradedLinearSeries.one_mem_zero
  | cons a t _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact IsGradedLinearSeries.mul_mem (hf a (Finset.mem_cons_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
end GradedLinearSeriesComm
namespace MvPolynomial
/-- Polynomials of total degree at most `r * m` form a graded linear series. -/
instance instIsGradedLinearSeriesRestrictTotalDegreeMul (σ k : Type*) [CommSemiring k] (r : ℕ) :
    IsGradedLinearSeries (fun m : ℕ ↦ MvPolynomial.restrictTotalDegree σ k (r * m)) :=
  ⟨by rw [mul_zero, mem_restrictTotalDegree]; exact totalDegree_one.le, fun {m n f g} hf hg ↦ by
    rw [mem_restrictTotalDegree] at hf hg ⊢
    exact (totalDegree_mul f g).trans ((add_le_add hf hg).trans_eq (mul_add r m n).symm)⟩

/-- Polynomials of total degree at most `m` form a graded linear series in `MvPolynomial σ k`. -/
instance instIsGradedLinearSeriesRestrictTotalDegree (σ k : Type*) [CommSemiring k] :
    IsGradedLinearSeries (fun m : ℕ ↦ MvPolynomial.restrictTotalDegree σ k m) :=
  ⟨by rw [mem_restrictTotalDegree]; exact totalDegree_one.le, fun {_ _ f g} hf hg ↦ by
    rw [mem_restrictTotalDegree] at hf hg ⊢; exact (totalDegree_mul f g).trans (add_le_add hf hg)⟩

/-- Non-vacuity witness: `restrictTotalDegree (Fin (d + 1)) ℚ` satisfies `W 0 < W 1`. -/
theorem exists_nontrivial_isGradedLinearSeries (d : ℕ) :
    ∃ W : ℕ → Submodule ℚ (MvPolynomial (Fin (d + 1)) ℚ), IsGradedLinearSeries W ∧ W 0 < W 1 := by
  refine ⟨restrictTotalDegree (Fin (d + 1)) ℚ, inferInstance, lt_of_le_of_ne (fun p hp ↦
    (mem_restrictTotalDegree _ _ _).mpr (((mem_restrictTotalDegree _ _ _).mp hp).trans
      (Nat.zero_le 1))) fun h01 ↦ ?_⟩
  have hX := SetLike.ext_iff.mp h01 (X 0); simp [mem_restrictTotalDegree] at hX
end MvPolynomial
namespace Polynomial
/-- Witness on `ℚ[X]`: `fun m ↦ Polynomial.degreeLE ℚ (m + 1)` fails `IsGradedLinearSeries`. -/
theorem not_isGradedLinearSeries_degreeLE_succ :
    ¬ IsGradedLinearSeries (fun m : ℕ ↦ Polynomial.degreeLE ℚ ((m + 1 : ℕ) : WithBot ℕ)) := by
  intro h; have hX2 : (X ^ 2 : ℚ[X]) ∈ degreeLE ℚ ((1 + 1 : ℕ) : WithBot ℕ) := by
    rw [mem_degreeLE, degree_X_pow]
  have hm := h.mul_mem hX2 hX2; rw [← pow_add, mem_degreeLE, degree_X_pow] at hm; norm_cast at hm
end Polynomial

/-! ### 2. Semigroups, Cones, Bodies, and Hilbert Realization for Graded Linear Series -/

/-- Canonical additive equivalence `Lex (Fin d → ℤ) ≃+ (Fin d → ℤ)` stripping the `Lex` tag. -/
def lexPiToPiIntAddEquiv (d : ℕ) : Lex (Fin d → ℤ) ≃+ (Fin d → ℤ) where
  toFun := ofLex; invFun := toLex
  left_inv := toLex_ofLex; right_inv := ofLex_toLex; map_add' _ _ := rfl

/-- Evaluating `lexPiToPiIntAddEquiv d` strips the `Lex` wrapper via `ofLex`. -/
@[simp, grind =] theorem lexPiToPiIntAddEquiv_apply (d : ℕ) (x : Lex (Fin d → ℤ)) :
    lexPiToPiIntAddEquiv d x = ofLex x := rfl

/-- Evaluating `(lexPiToPiIntAddEquiv d).symm` applies `toLex`. -/
@[simp, grind =] theorem lexPiToPiIntAddEquiv_symm_apply (d : ℕ) (u : Fin d → ℤ) :
    (lexPiToPiIntAddEquiv d).symm u = toLex u := rfl

/-- Canonical additive equivalence between `Lex (Fin d →₀ ℤ)` and `Fin d → ℤ`. -/
noncomputable def lexFinsuppToPiIntAddEquiv (d : ℕ) : Lex (Fin d →₀ ℤ) ≃+ (Fin d → ℤ) where
  toFun x i := ofLex x i; invFun u := toLex (Finsupp.equivFunOnFinite.symm u)
  left_inv x := ofLex.injective (by ext i; simp); right_inv u := funext fun i ↦ by simp
  map_add' _ _ := funext fun _ ↦ rfl

/-- Definitional unfolding of `lexFinsuppToPiIntAddEquiv d x` as `fun i ↦ ofLex x i`. -/
theorem lexFinsuppToPiIntAddEquiv_def (d : ℕ) (x : Lex (Fin d →₀ ℤ)) :
    lexFinsuppToPiIntAddEquiv d x = fun i ↦ ofLex x i := rfl

/-- Evaluating `lexFinsuppToPiIntAddEquiv d x` at coordinate `i` gives `ofLex x i`. -/
@[simp, grind =] theorem lexFinsuppToPiIntAddEquiv_apply (d : ℕ) (x : Lex (Fin d →₀ ℤ))
    (i : Fin d) : lexFinsuppToPiIntAddEquiv d x i = ofLex x i := rfl

/-- Coordinate `i` of `ofLex ((lexFinsuppToPiIntAddEquiv d).symm u)` equals `u i`. -/
@[simp, grind =] theorem ofLex_lexFinsuppToPiIntAddEquiv_symm_apply (d : ℕ) (u : Fin d → ℤ)
    (i : Fin d) : ofLex ((lexFinsuppToPiIntAddEquiv d).symm u) i = u i :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply u) i

/-- Canonical additive cast `Lex (Fin d →₀ ℤ) →+ (Fin d → ℝ)` into Euclidean coordinate space. -/
noncomputable def lexPiCastAddHom (d : ℕ) : Lex (Fin d →₀ ℤ) →+ (Fin d → ℝ) :=
  (intPiCastAddHom d).comp (lexFinsuppToPiIntAddEquiv d).toAddMonoidHom

/-- Definitional unfolding of `lexPiCastAddHom d` as a composition through `intPiCastAddHom d`. -/
theorem lexPiCastAddHom_def (d : ℕ) :
    lexPiCastAddHom d = (intPiCastAddHom d).comp (lexFinsuppToPiIntAddEquiv d).toAddMonoidHom := rfl

/-- Evaluating `lexPiCastAddHom d x` at coordinate `i` yields `(ofLex x i : ℝ)`. -/
@[simp, grind =] theorem lexPiCastAddHom_apply (d : ℕ) (x : Lex (Fin d →₀ ℤ)) (i : Fin d) :
    lexPiCastAddHom d x i = (ofLex x i : ℝ) := rfl
namespace AddSubmonoid
section Transport
variable {M N E : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid E] [Module ℝ E]
/-- Mapping `S` along `e.prodMap (AddMonoidHom.id ℕ)` acts by `e '' ·` on `gradedLevel m`. -/
@[simp] theorem gradedLevel_map_prodMap (S : AddSubmonoid (M × ℕ)) (e : M →+ N) (m : ℕ) :
    (S.map (e.prodMap (AddMonoidHom.id ℕ))).gradedLevel m = e '' S.gradedLevel m := by
  ext y; simp [mem_gradedLevel_iff, AddSubmonoid.mem_map, Prod.ext_iff]

/-- Rescaled levels of `S.map (e.prodMap (.id ℕ))` along `ι` equal those of `S` along `ι.comp e`. -/
@[simp] theorem scaledLevel_map_prodMap (S : AddSubmonoid (M × ℕ)) (e : M →+ N) (ι : N →+ E)
    (m : ℕ) : (S.map (e.prodMap (AddMonoidHom.id ℕ))).scaledLevel ι m =
      S.scaledLevel (ι.comp e) m := by
  rw [scaledLevel_def, gradedLevel_map_prodMap, ← image_comp, ← AddMonoidHom.coe_comp]; rfl

/-- Rescaled points of `S.map (e.prodMap (.id ℕ))` along `ι` equal those of `S` along `ι.comp e`. -/
@[simp] theorem rescaledPoints_map_prodMap (S : AddSubmonoid (M × ℕ)) (e : M →+ N) (ι : N →+ E) :
    (S.map (e.prodMap (AddMonoidHom.id ℕ))).rescaledPoints ι = S.rescaledPoints (ι.comp e) := by
  simp only [rescaledPoints_def, scaledLevel_map_prodMap]

/-- The Okounkov cone of `S.map (e.prodMap (.id ℕ))` along `ι` equals that along `ι.comp e`. -/
@[simp] theorem okounkovCone_map_prodMap (S : AddSubmonoid (M × ℕ)) (e : M →+ N) (ι : N →+ E) :
    (S.map (e.prodMap (AddMonoidHom.id ℕ))).okounkovCone ι = S.okounkovCone (ι.comp e) := by
  rw [okounkovCone_def, okounkovCone_def, AddSubmonoid.coe_map, ← image_comp]; rfl

/-- The Newton–Okounkov body of `S.map (e.prodMap (.id ℕ))` along `ι` equals that along
`ι.comp e`. -/
@[simp] theorem newtonOkounkovBody_map_prodMap [TopologicalSpace E] (S : AddSubmonoid (M × ℕ))
    (e : M →+ N) (ι : N →+ E) : (S.map (e.prodMap (AddMonoidHom.id ℕ))).newtonOkounkovBody ι =
      S.newtonOkounkovBody (ι.comp e) := by
  simp only [newtonOkounkovBody_def, newtonOkounkovCore_def, rescaledPoints_map_prodMap]
end Transport
end AddSubmonoid
namespace AlgebraValuation
section SeriesSemigroup
variable {k A Γ : Type*} [Field k] [CommRing A] [Algebra k A]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  (v : AlgebraValuation k A Γ) (W : ℕ → Submodule k A) [IsGradedLinearSeries W]
/-- Graded valuation semigroup `{(γ, m) | ∃ f ∈ W m, v f = γ}` of `W` with respect to `v`. -/
def seriesSemigroup : AddSubmonoid (Γ × ℕ) where
  carrier := {p : Γ × ℕ | ∃ f ∈ W p.2, v f = (p.1 : WithTop Γ)}
  zero_mem' := ⟨1, IsGradedLinearSeries.one_mem_zero, v.map_one⟩
  add_mem' := fun ⟨f, hf, hvf⟩ ⟨g, hg, hvg⟩ ↦
    ⟨f * g, IsGradedLinearSeries.mul_mem hf hg, by rw [v.map_mul, hvf, hvg, ← WithTop.coe_add]; rfl⟩

/-- The underlying set of `v.seriesSemigroup W` is
`{p : Γ × ℕ | ∃ f ∈ W p.2, v f = (p.1 : WithTop Γ)}`. -/
theorem seriesSemigroup_def : (v.seriesSemigroup W : Set (Γ × ℕ)) =
    {p : Γ × ℕ | ∃ f ∈ W p.2, v f = (p.1 : WithTop Γ)} := rfl

/-- Membership in `v.seriesSemigroup W` holds iff `v f = (p.1 : WithTop Γ)` for some `f ∈ W p.2`. -/
@[simp, grind =] theorem mem_seriesSemigroup_iff {p : Γ × ℕ} :
    p ∈ v.seriesSemigroup W ↔ ∃ f ∈ W p.2, v f = (p.1 : WithTop Γ) := Iff.rfl

/-- Membership in `v.seriesSemigroup W` equivalently witnesses a nonzero `f ∈ W p.2 \ {0}`. -/
theorem mem_seriesSemigroup_iff_ne_zero {p : Γ × ℕ} :
    p ∈ v.seriesSemigroup W ↔ ∃ f ∈ W p.2, f ≠ 0 ∧ v f = (p.1 : WithTop Γ) :=
  ⟨fun ⟨f, hf, hvf⟩ ↦ ⟨f, hf, v.map_ne_top_iff.mp (hvf ▸ WithTop.coe_ne_top), hvf⟩,
    fun ⟨f, hf, _, hvf⟩ ↦ ⟨f, hf, hvf⟩⟩

/-- The degree-`m` graded level of `v.seriesSemigroup W` equals `(v.restrict (W m)).valueSet`. -/
@[simp, grind =] theorem gradedLevel_seriesSemigroup (m : ℕ) :
    (v.seriesSemigroup W).gradedLevel m = (v.toLinearValuation.restrict (W m)).valueSet := by
  ext γ; simp [LinearValuation.mem_valueSet_iff]

/-- When `W 0 ≤ 1` (`W 0 = k · 1`), `v.seriesSemigroup W` has a trivial zero-degree base. -/
theorem hasZeroDegreeBase_seriesSemigroup_of_le_one (hW0 : W 0 ≤ 1) :
    (v.seriesSemigroup W).HasZeroDegreeBase := by
  rw [AddSubmonoid.hasZeroDegreeBase_iff]; rintro γ ⟨f, hf, hvf⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_one.mp (hW0 hf); have hc0 : c ≠ 0 := fun hc ↦ by simp [hc] at hvf
  rw [v.map_algebraMap_of_ne_zero hc0] at hvf; exact WithTop.coe_eq_zero.mp hvf.symm

/-- The Okounkov cone `C_v(W) ⊆ E × ℝ` of a graded linear series `W` along `ι : Γ →+ E`. -/
def seriesOkounkovCone {E : Type*} [AddCommMonoid E] [Module ℝ E] (ι : Γ →+ E) :
    PointedCone ℝ (E × ℝ) := (v.seriesSemigroup W).okounkovCone ι

/-- Definitional unfolding of `v.seriesOkounkovCone W ι` as
`(v.seriesSemigroup W).okounkovCone ι`. -/
theorem seriesOkounkovCone_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (ι : Γ →+ E) :
    v.seriesOkounkovCone W ι = (v.seriesSemigroup W).okounkovCone ι := rfl

/-- Membership in `v.seriesOkounkovCone W ι` coincides with membership in
`(v.seriesSemigroup W).okounkovCone ι`. -/
@[simp, grind =] theorem mem_seriesOkounkovCone_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ι : Γ →+ E} {p : E × ℝ} :
    p ∈ v.seriesOkounkovCone W ι ↔ p ∈ (v.seriesSemigroup W).okounkovCone ι := Iff.rfl

/-- The Newton–Okounkov body `Δ_v(W) ⊆ E` of a graded linear series `W` along `ι : Γ →+ E`. -/
noncomputable def seriesNewtonOkounkovBody {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] (ι : Γ →+ E) : Set E := (v.seriesSemigroup W).newtonOkounkovBody ι

/-- Definitional unfolding of `v.seriesNewtonOkounkovBody W ι` as
`(v.seriesSemigroup W).newtonOkounkovBody ι`. -/
theorem seriesNewtonOkounkovBody_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] (ι : Γ →+ E) :
    v.seriesNewtonOkounkovBody W ι = (v.seriesSemigroup W).newtonOkounkovBody ι := rfl

/-- Membership in `v.seriesNewtonOkounkovBody W ι` coincides with membership in
`(v.seriesSemigroup W).newtonOkounkovBody ι`. -/
@[simp, grind =] theorem mem_seriesNewtonOkounkovBody_iff {E : Type*} [AddCommMonoid E]
    [Module ℝ E] [TopologicalSpace E] {ι : Γ →+ E} {x : E} :
    x ∈ v.seriesNewtonOkounkovBody W ι ↔ x ∈ (v.seriesSemigroup W).newtonOkounkovBody ι := Iff.rfl

/-- On any finite-dimensional piece `W m`, `(v.seriesSemigroup W).gradedLevel m` is finite. -/
theorem finite_gradedLevel_seriesSemigroup (m : ℕ) [FiniteDimensional k (W m)] :
    ((v.seriesSemigroup W).gradedLevel m).Finite :=
  v.gradedLevel_seriesSemigroup W m ▸ (v.toLinearValuation.restrict (W m)).finite_valueSet

/-- On any finite-dimensional piece `W m`, `|(v.seriesSemigroup W)_m| ≤ Module.finrank k (W m)`. -/
theorem ncard_gradedLevel_seriesSemigroup_le_finrank (m : ℕ) [FiniteDimensional k (W m)] :
    ((v.seriesSemigroup W).gradedLevel m).ncard ≤ Module.finrank k (W m) :=
  v.gradedLevel_seriesSemigroup W m ▸ (v.toLinearValuation.restrict (W m)).ncard_valueSet_le_finrank

/-- **Exact Hilbert realization**: `v.HasOneDimLeaves` gives `|(Γ_v(W))_m| = finrank k (W m)`. -/
theorem ncard_gradedLevel_seriesSemigroup_eq_finrank (hv : v.HasOneDimLeaves) (m : ℕ)
    [FiniteDimensional k (W m)] :
    ((v.seriesSemigroup W).gradedLevel m).ncard = Module.finrank k (W m) :=
  v.gradedLevel_seriesSemigroup W m ▸ (v.toLinearValuation.restrict
    (W m)).ncard_valueSet_eq_finrank_of_hasOneDimLeaves (hv.restrict (W m))

/-- Combined finiteness and exact dimension identity under `v.HasOneDimLeaves`. -/
theorem finite_and_ncard_gradedLevel_seriesSemigroup_eq_finrank (hv : v.HasOneDimLeaves) (m : ℕ)
    [FiniteDimensional k (W m)] : ((v.seriesSemigroup W).gradedLevel m).Finite ∧
      ((v.seriesSemigroup W).gradedLevel m).ncard = Module.finrank k (W m) :=
  ⟨v.finite_gradedLevel_seriesSemigroup W m, v.ncard_gradedLevel_seriesSemigroup_eq_finrank W hv m⟩
end SeriesSemigroup
/-- The graded valuation semigroup `v.seriesSemigroup W` is monotone under levelwise inclusion. -/
@[gcongr] theorem seriesSemigroup_mono {k A Γ : Type*} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (v : AlgebraValuation k A Γ)
    {W₁ W₂ : ℕ → Submodule k A} [IsGradedLinearSeries W₁] [IsGradedLinearSeries W₂]
    (hW : ∀ m : ℕ, W₁ m ≤ W₂ m) : v.seriesSemigroup W₁ ≤ v.seriesSemigroup W₂ :=
  fun p ⟨f, hf, hvf⟩ ↦ ⟨f, hW p.2 hf, hvf⟩
end AlgebraValuation
