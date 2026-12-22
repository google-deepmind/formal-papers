module

public import PaperLib.Analysis.BoundedVariation.Polygonal.Basic

import PaperLib.Analysis.BoundedVariation.Polygonal.Contraction

/-!
# Uniform Piecewise-Linear Approximation on Compact Intervals

Reusable piecewise-linear approximation infrastructure for continuous univariate functions on
compact real intervals and separable continuous functions on compact finite-dimensional boxes:
the uniform absolute approximation predicate `Optimization.IsAbsApproxOn` (and global
`Optimization.IsAbsApprox`) with its complete order, congruence, and algebraic calculus, and
uniform $\delta$-approximation by `IntervalSubdivision.piecewiseLinear` and `TauCeti.IsPLOn` /
`TauCeti.IsPiecewiseAffineOn` interpolants on `[a, b]` and product boxes.

## Main declarations

- **Uniform absolute approximation**: `Optimization.IsAbsApproxOn`,
  `Optimization.isAbsApproxOn_def`, `Optimization.isAbsApproxOn_iff`, `Optimization.IsAbsApprox`,
  `Optimization.isAbsApprox_def`, `Optimization.isAbsApprox_iff`,
  `Optimization.isAbsApproxOn_empty`, `Optimization.isAbsApproxOn_self`,
  `Optimization.IsAbsApproxOn.nonneg`, `Optimization.IsAbsApproxOn.mono`,
  `Optimization.IsAbsApproxOn.mono_bound`, `Optimization.IsAbsApproxOn.of_eqOn`,
  `Optimization.IsAbsApproxOn.congr`, `Optimization.IsAbsApproxOn.symm`,
  `Optimization.IsAbsApproxOn.trans`,
  `Optimization.IsAbsApproxOn.add`, `Optimization.IsAbsApproxOn.sub`,
  `Optimization.IsAbsApproxOn.neg`, `Optimization.IsAbsApproxOn.smul`,
  `Optimization.IsAbsApproxOn.const_add`, `Optimization.IsAbsApproxOn.sum`,
  `Optimization.IsAbsApproxOn.comp`.
- **Uniform piecewise-linear approximation theorems**:
  `Optimization.exists_intervalSubdivision_isAbsApproxOn_Icc`,
  `Optimization.exists_pwl_isAbsApproxOn_Icc`,
  `Optimization.exists_separable_pwl_isAbsApproxOn_box`.

## References

* Aloïs Duguet, Margarida Carvalho, Gabriele Dragotto, Sandra Ulrich Ngueveu, *Computing
  Approximate Nash Equilibria for Integer Programming Games*, arXiv:2402.04250 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace Optimization

/-! ### Uniform absolute approximation predicate and calculus -/

section AbsApprox

variable {α : Type*}

/-- Uniform absolute $\delta$-approximation on `s`: `|f x - g x| ≤ δ` for every `x ∈ s`. -/
def IsAbsApproxOn (f g : α → ℝ) (s : Set α) (δ : ℝ) : Prop :=
  ∀ x ∈ s, |f x - g x| ≤ δ

/-- Definitional unfolding lemma for `IsAbsApproxOn`. -/
theorem isAbsApproxOn_def (f g : α → ℝ) (s : Set α) (δ : ℝ) :
    IsAbsApproxOn f g s δ = (∀ x ∈ s, |f x - g x| ≤ δ) := by rfl

/-- Logical equivalence unfolding `IsAbsApproxOn`. -/
theorem isAbsApproxOn_iff (f g : α → ℝ) (s : Set α) (δ : ℝ) :
    IsAbsApproxOn f g s δ ↔ ∀ x ∈ s, |f x - g x| ≤ δ := Iff.rfl

/-- Global uniform absolute $\delta$-approximation on `Set.univ`. -/
abbrev IsAbsApprox (f g : α → ℝ) (δ : ℝ) : Prop :=
  IsAbsApproxOn f g Set.univ δ

/-- Definitional unfolding lemma for `IsAbsApprox`. -/
theorem isAbsApprox_def (f g : α → ℝ) (δ : ℝ) :
    IsAbsApprox f g δ = IsAbsApproxOn f g Set.univ δ := by rfl

/-- Pointwise characterization of global uniform absolute $\delta$-approximation. -/
theorem isAbsApprox_iff (f g : α → ℝ) (δ : ℝ) :
    IsAbsApprox f g δ ↔ ∀ x, |f x - g x| ≤ δ := by
  simp only [IsAbsApprox, isAbsApproxOn_iff, Set.mem_univ, forall_const]

/-- On the empty set, `IsAbsApproxOn f g ∅ δ` holds vacuously for every `δ : ℝ`. -/
theorem isAbsApproxOn_empty (f g : α → ℝ) (δ : ℝ) : IsAbsApproxOn f g ∅ δ := by
  simp [isAbsApproxOn_iff]

/-- Every function uniformly approximates itself within any nonnegative tolerance `0 ≤ δ`. -/
theorem isAbsApproxOn_self (f : α → ℝ) (s : Set α) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsAbsApproxOn f f s δ := fun _ _ ↦ by
  simpa only [sub_self, abs_zero] using hδ

/-- On any nonempty domain `s`, uniform $\delta$-approximation forces `0 ≤ δ`. -/
theorem IsAbsApproxOn.nonneg {f g : α → ℝ} {s : Set α} {δ : ℝ}
    (h : IsAbsApproxOn f g s δ) (hs : s.Nonempty) : 0 ≤ δ :=
  let ⟨x, hx⟩ := hs
  (abs_nonneg (f x - g x)).trans (h x hx)

/-- Restriction monotonicity: uniform approximation on `t` passes to every subset `s ⊆ t`. -/
theorem IsAbsApproxOn.mono {f g : α → ℝ} {s t : Set α} {δ : ℝ}
    (h : IsAbsApproxOn f g t δ) (hst : s ⊆ t) : IsAbsApproxOn f g s δ :=
  fun x hx ↦ h x (hst hx)

/-- Tolerance monotonicity: enlarging the error bound `δ₁ ≤ δ₂` preserves `IsAbsApproxOn`. -/
theorem IsAbsApproxOn.mono_bound {f g : α → ℝ} {s : Set α} {δ₁ δ₂ : ℝ}
    (h : IsAbsApproxOn f g s δ₁) (hδ : δ₁ ≤ δ₂) : IsAbsApproxOn f g s δ₂ :=
  fun x hx ↦ (h x hx).trans hδ

/-- Transport along pointwise equality on `s`. -/
theorem IsAbsApproxOn.of_eqOn {f f' g g' : α → ℝ} {s : Set α} {δ : ℝ}
    (h : IsAbsApproxOn f' g' s δ) (hf : Set.EqOn f f' s) (hg : Set.EqOn g g' s) :
    IsAbsApproxOn f g s δ := fun x hx ↦ by
  rw [hf hx, hg hx]
  exact h x hx

/-- Congruence of `IsAbsApproxOn` under functions agreeing on `s`. -/
theorem IsAbsApproxOn.congr {f f' g g' : α → ℝ} {s : Set α} {δ : ℝ}
    (hf : Set.EqOn f f' s) (hg : Set.EqOn g g' s) :
    IsAbsApproxOn f g s δ ↔ IsAbsApproxOn f' g' s δ :=
  ⟨fun h ↦ h.of_eqOn hf.symm hg.symm, fun h ↦ h.of_eqOn hf hg⟩

/-- Symmetry of uniform absolute approximation. -/
theorem IsAbsApproxOn.symm {f g : α → ℝ} {s : Set α} {δ : ℝ}
    (h : IsAbsApproxOn f g s δ) : IsAbsApproxOn g f s δ := fun x hx ↦ by
  rw [abs_sub_comm]
  exact h x hx

/-- Triangle inequality for uniform absolute approximation with additive tolerances. -/
theorem IsAbsApproxOn.trans {f g h : α → ℝ} {s : Set α} {δ₁ δ₂ : ℝ}
    (h₁ : IsAbsApproxOn f g s δ₁) (h₂ : IsAbsApproxOn g h s δ₂) :
    IsAbsApproxOn f h s (δ₁ + δ₂) := fun x hx ↦
  (abs_sub_le (f x) (g x) (h x)).trans (add_le_add (h₁ x hx) (h₂ x hx))

/-- Addition of uniform approximations adds their error tolerances. -/
theorem IsAbsApproxOn.add {f₁ g₁ f₂ g₂ : α → ℝ} {s : Set α} {δ₁ δ₂ : ℝ}
    (h₁ : IsAbsApproxOn f₁ g₁ s δ₁) (h₂ : IsAbsApproxOn f₂ g₂ s δ₂) :
    IsAbsApproxOn (f₁ + f₂) (g₁ + g₂) s (δ₁ + δ₂) := fun x hx ↦ by
  have hsub : (f₁ + f₂) x - (g₁ + g₂) x = (f₁ x - g₁ x) + (f₂ x - g₂ x) := by
    simp only [Pi.add_apply]; ring
  rw [hsub]
  exact (abs_add_le _ _).trans (add_le_add (h₁ x hx) (h₂ x hx))

/-- Subtraction of uniform approximations adds their error tolerances. -/
theorem IsAbsApproxOn.sub {f₁ g₁ f₂ g₂ : α → ℝ} {s : Set α} {δ₁ δ₂ : ℝ}
    (h₁ : IsAbsApproxOn f₁ g₁ s δ₁) (h₂ : IsAbsApproxOn f₂ g₂ s δ₂) :
    IsAbsApproxOn (f₁ - f₂) (g₁ - g₂) s (δ₁ + δ₂) := fun x hx ↦ by
  have hsub : (f₁ - f₂) x - (g₁ - g₂) x = (f₁ x - g₁ x) + -(f₂ x - g₂ x) := by
    simp only [Pi.sub_apply]; ring
  rw [hsub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add (h₁ x hx) (h₂ x hx)

/-- Negation preserves uniform approximation tolerance. -/
theorem IsAbsApproxOn.neg {f g : α → ℝ} {s : Set α} {δ : ℝ}
    (h : IsAbsApproxOn f g s δ) : IsAbsApproxOn (-f) (-g) s δ := fun x hx ↦ by
  have hsub : (-f) x - (-g) x = -(f x - g x) := by
    simp only [Pi.neg_apply]; ring
  rw [hsub, abs_neg]
  exact h x hx

/-- Scalar multiplication scales the uniform approximation tolerance by `|c|`. -/
theorem IsAbsApproxOn.smul {f g : α → ℝ} {s : Set α} {δ : ℝ}
    (h : IsAbsApproxOn f g s δ) (c : ℝ) :
    IsAbsApproxOn (c • f) (c • g) s (|c| * δ) := fun x hx ↦ by
  have hsub : (c • f) x - (c • g) x = c * (f x - g x) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg c)

/-- Shifting both functions by a constant preserves the uniform approximation tolerance. -/
theorem IsAbsApproxOn.const_add {f g : α → ℝ} {s : Set α} {δ : ℝ}
    (h : IsAbsApproxOn f g s δ) (c : ℝ) :
    IsAbsApproxOn (fun x ↦ c + f x) (fun x ↦ c + g x) s δ := fun x hx ↦ by
  simpa only [add_sub_add_left_eq_sub] using h x hx

/-- Finite sums of uniformly approximated functions accumulate the sum of their tolerances. -/
theorem IsAbsApproxOn.sum {ι : Type*} {J : Finset ι} {f g : ι → α → ℝ}
    {s : Set α} {δ : ι → ℝ} (h : ∀ j ∈ J, IsAbsApproxOn (f j) (g j) s (δ j)) :
    IsAbsApproxOn (fun x ↦ ∑ j ∈ J, f j x) (fun x ↦ ∑ j ∈ J, g j x) s (∑ j ∈ J, δ j) :=
  fun x hx ↦ by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ h j hj x hx)

/-- Precomposition along any map `φ : α → β` sending `s` into `t` preserves `IsAbsApproxOn`. -/
theorem IsAbsApproxOn.comp {β : Type*} {f g : β → ℝ} {t : Set β} {δ : ℝ}
    (h : IsAbsApproxOn f g t δ) {φ : α → β} {s : Set α} (hφ : Set.MapsTo φ s t) :
    IsAbsApproxOn (f ∘ φ) (g ∘ φ) s δ := fun x hx ↦
  h (φ x) (hφ hx)

end AbsApprox

/-! ### Uniform piecewise-linear approximation theorems -/

section UniformApproximation

/-- **Uniform subdivision interpolation on `[a, b]`.** Every function `f : ℝ → ℝ` continuous on a
nonempty compact interval `[a, b]` (`a ≤ b`) is uniformly approximated within any `δ > 0` by
`P.piecewiseLinear f` for a finite subdivision `P : IntervalSubdivision a b`. -/
theorem exists_intervalSubdivision_isAbsApproxOn_Icc {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : IntervalSubdivision a b, IsAbsApproxOn f (P.piecewiseLinear f) (Set.Icc a b) δ := by
  let Pseq : ℕ → IntervalSubdivision a b := fun k ↦
    IntervalSubdivision.uniform hab (k + 1) (Nat.succ_pos k)
  have htend : TendstoUniformlyOn (fun k ↦ (Pseq k).piecewiseLinear f) f Filter.atTop
      (Set.Icc a b) :=
    tendstoUniformlyOn_piecewiseLinear hf (IntervalSubdivision.tendsto_mesh_uniform hab)
  obtain ⟨K, hK⟩ := (Metric.tendstoUniformlyOn_iff.mp htend δ hδ).exists
  refine ⟨Pseq K, fun x hx ↦ ?_⟩
  simpa only [Real.dist_eq] using (hK x hx).le

/-- **Uniform piecewise-linear approximation on `[a, b]`.** Every continuous function `f` on
`[a, b]` (`a ≤ b`) admits a globally continuous, globally piecewise-affine map `fHat : ℝ → ℝ` that
is piecewise linear on `[a, b]` and uniformly approximates `f` within `δ > 0` on `[a, b]`. -/
theorem exists_pwl_isAbsApproxOn_Icc {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ fHat : ℝ → ℝ,
      Continuous fHat ∧
      TauCeti.IsPiecewiseAffineOn fHat Set.univ ∧
      TauCeti.IsPLOn fHat (Set.Icc a b) ∧
      IsAbsApproxOn f fHat (Set.Icc a b) δ := by
  obtain ⟨P, hP⟩ := exists_intervalSubdivision_isAbsApproxOn_Icc hab hf hδ
  exact ⟨P.piecewiseLinear f, P.continuous_piecewiseLinear f,
    P.isPiecewiseAffineOn_piecewiseLinear f, P.isPLOn_piecewiseLinear_Icc f, hP⟩

/-- **Separable uniform piecewise-linear approximation on compact product boxes.** Given a finite
coordinate index type `κ`, bounds `a j ≤ b j`, and continuous coordinate functions `phi j` on
`[a j, b j]`, there exist globally continuous, globally piecewise-affine functions `phiHat j`
(piecewise linear on `[a j, b j]`) whose sum uniformly approximates `∑ j, phi j (x j)` within any
`δ > 0` across the product box `∏ j, [a j, b j]`. -/
theorem exists_separable_pwl_isAbsApproxOn_box {κ : Type*} [Fintype κ] {a b : κ → ℝ}
    (hab : ∀ j, a j ≤ b j) {phi : κ → ℝ → ℝ}
    (hcont : ∀ j, ContinuousOn (phi j) (Set.Icc (a j) (b j))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ phiHat : κ → ℝ → ℝ,
      (∀ j, Continuous (phiHat j) ∧
        TauCeti.IsPiecewiseAffineOn (phiHat j) Set.univ ∧
        TauCeti.IsPLOn (phiHat j) (Set.Icc (a j) (b j))) ∧
      IsAbsApproxOn (fun x ↦ ∑ j, phi j (x j)) (fun x ↦ ∑ j, phiHat j (x j))
        (Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)) δ := by
  classical
  rcases isEmpty_or_nonempty κ with hempty | hne
  · refine ⟨fun _ _ ↦ 0, fun j ↦ hempty.elim j, fun x _ ↦ ?_⟩
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, sub_self, abs_zero] using hδ.le
  · have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hδ' : 0 < δ / (Fintype.card κ : ℝ) := div_pos hδ hcard_pos
    have hcoord : ∀ j : κ, ∃ fHat : ℝ → ℝ,
        Continuous fHat ∧
        TauCeti.IsPiecewiseAffineOn fHat Set.univ ∧
        TauCeti.IsPLOn fHat (Set.Icc (a j) (b j)) ∧
        IsAbsApproxOn (phi j) fHat (Set.Icc (a j) (b j)) (δ / (Fintype.card κ : ℝ)) :=
      fun j ↦ exists_pwl_isAbsApproxOn_Icc (hab j) (hcont j) hδ'
    choose phiHat hcontHat haffHat hplHat happrox using hcoord
    refine ⟨phiHat, fun j ↦ ⟨hcontHat j, haffHat j, hplHat j⟩, ?_⟩
    let box : Set (κ → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc (a j) (b j)
    have hcomp : ∀ j ∈ (Finset.univ : Finset κ),
        IsAbsApproxOn (fun x : κ → ℝ ↦ phi j (x j)) (fun x : κ → ℝ ↦ phiHat j (x j)) box
          (δ / (Fintype.card κ : ℝ)) := fun j _ ↦
      (happrox j).comp (φ := fun x : κ → ℝ ↦ x j) fun x hx ↦ hx j (Set.mem_univ j)
    have hsum := IsAbsApproxOn.sum hcomp
    have hδsum : (∑ _j : κ, δ / (Fintype.card κ : ℝ)) = δ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
    simpa only [hδsum] using hsum

end UniformApproximation

end Optimization

end
