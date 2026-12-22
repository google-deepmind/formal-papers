module

public import TauCeti.Analysis.Complex.Wirtinger.Forms
public import TauCeti.Analysis.Complex.Wirtinger.Polydisc

import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.PowerSeries.Polydisc
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Coordinate Bidegree Calculus, Global Dolbeault Exactness on Polydiscs, and Cousin's First Problem

This module develops the coordinate bidegree $\bar{\partial}$-operator `Complex.delBarBiCoeff` and
additive Cousin $1$-cocycles `Complex.IsAdditiveCousinCocycle`, proves the coordinate Leibniz rule
and multivariate Taylor--Runge entire approximation on concentric polydiscs, establishes global
Dolbeault--Grothendieck exactness on extended open polydiscs `∏_i eball (c i) (R i)` and `ι → ℂ`,
and solves Cousin's first problem via smooth $(0, 1)$ $\bar{\partial}$-exactness.

## Main declarations

* `Complex.delBarBiCoeff`, `Complex.delBarBiCoeff_delBarBiCoeff`, `Complex.delBarCoeff_fun_smul`:
  coordinate bidegree $\bar{\partial}$-operator, $\bar{\partial}_{\mathrm{bi}}^2 = 0$, and scalar
  Leibniz rule.
* `Complex.IsAdditiveCousinCocycle`, `Complex.isAdditiveCousinCocycle_of_principalParts`,
  `Complex.exists_isAdditiveCousinCocycle_fin_two`,
  `Complex.exists_not_isAdditiveCousinCocycle_fin_two`: additive Cousin $1$-cocycles and
  non-vacuity witnesses on `Fin 2 → ℂ`.
* `Complex.exists_differentiable_norm_sub_lt_on_closedPolydisc`: multivariate Taylor--Runge entire
  approximation on concentric polydiscs.
* `Complex.exists_contDiffOn_conjWirtingerDeriv_eq_of_eball_pi`,
  `Complex.exists_contDiff_conjWirtingerDeriv_apply_single_eq`,
  `Complex.exists_contDiffOn_delBarCoeff_eq_of_eball_pi`,
  `Complex.exists_contDiff_delBarCoeff_eq`, `Complex.exists_contDiff_delBarBiCoeff_eq`: global
  Dolbeault--Grothendieck exactness on extended open polydiscs and on $\mathbb{C}^\iota$.
* `Complex.IsAdditiveCousinCocycle.exists_differentiableOn_sub_eq_of_dbar_exact`,
  `Complex.IsAdditiveCousinCocycle.exists_differentiableOn_sub_eq_of_eball_pi`,
  `Complex.IsAdditiveCousinCocycle.exists_differentiableOn_sub_eq_univ`,
  `Complex.exists_differentiableOn_sub_principalPart_of_eball_pi`: holomorphic splitting of
  additive Cousin $1$-cocycles and global principal-part gluing.

## References

* Duong Thi Thuy Van, Kieu Phuong Chi, *Oka-Weil approximation theorem for polynomials with
  exponents in compact convex sets in $\mathbb R^n$*, arXiv:2610.21181 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace Complex

/-! ### Coordinate `(p, q)`-Differential and Additive Cousin Cocycles -/

section BidegreeDelBar
variable {ι : Type*} [LinearOrder ι] [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Coordinate bidegree $\bar{\partial}$-differential
`delBarBiCoeff u I J z = (-1)^(#I) • TauCeti.delBarCoeff (u I) J z` of a bigraded coefficient
family `u : Finset ι → Finset ι → (ι → ℂ) → F` on `ι → ℂ`. -/
noncomputable def delBarBiCoeff (u : Finset ι → Finset ι → (ι → ℂ) → F)
    (I J : Finset ι) (z : ι → ℂ) : F :=
  (-1 : ℂ) ^ #I • TauCeti.delBarCoeff (u I) J z

/-- Defining formula for `Complex.delBarBiCoeff`. -/
theorem delBarBiCoeff_def (u : Finset ι → Finset ι → (ι → ℂ) → F) (I J : Finset ι) (z : ι → ℂ) :
    delBarBiCoeff u I J z = (-1 : ℂ) ^ #I • TauCeti.delBarCoeff (u I) J z := rfl

private lemma delBarBiCoeff_eq_fun (u : Finset ι → Finset ι → (ι → ℂ) → F) (I J : Finset ι) :
    delBarBiCoeff u I J = fun z ↦ (-1 : ℂ) ^ #I • TauCeti.delBarCoeff (u I) J z :=
  funext (delBarBiCoeff_def u I J)

/-- `Complex.delBarBiCoeff` vanishes when the antiholomorphic multi-index `J` is empty. -/
@[simp, grind =]
theorem delBarBiCoeff_empty_right (u : Finset ι → Finset ι → (ι → ℂ) → F) (I : Finset ι) :
    delBarBiCoeff u I ∅ = 0 := by ext z; simp [delBarBiCoeff_def]

/-- `Complex.delBarBiCoeff` vanishes on the identically zero bigraded form. -/
@[simp, grind =]
theorem delBarBiCoeff_zero : delBarBiCoeff (0 : Finset ι → Finset ι → (ι → ℂ) → F) = 0 := by
  ext I J z; simp [delBarBiCoeff_def]

/-- Singleton antiholomorphic evaluation of `delBarBiCoeff u I {j} z`. -/
theorem delBarBiCoeff_singleton_right (u : Finset ι → Finset ι → (ι → ℂ) → F) (I : Finset ι)
    (j : ι) (z : ι → ℂ) :
    delBarBiCoeff u I {j} z =
      (-1 : ℂ) ^ #I • TauCeti.conjWirtingerDeriv (u I ∅) z (Pi.single j 1) := by
  simp [delBarBiCoeff_def]

/-- Additivity of `delBarBiCoeff` on real-differentiable coefficient slices at `z`. -/
theorem delBarBiCoeff_add {u w : Finset ι → Finset ι → (ι → ℂ) → F} {I J : Finset ι} {z : ι → ℂ}
    (hu : ∀ j ∈ J, DifferentiableAt ℝ (u I (J.erase j)) z)
    (hw : ∀ j ∈ J, DifferentiableAt ℝ (w I (J.erase j)) z) :
    delBarBiCoeff (u + w) I J z = delBarBiCoeff u I J z + delBarBiCoeff w I J z := by
  rw [delBarBiCoeff_def, Pi.add_apply, TauCeti.delBarCoeff_add hu hw, smul_add,
    ← delBarBiCoeff_def, ← delBarBiCoeff_def]

/-- Subtraction formula for `delBarBiCoeff` on real-differentiable coefficient slices at `z`. -/
theorem delBarBiCoeff_sub {u w : Finset ι → Finset ι → (ι → ℂ) → F} {I J : Finset ι} {z : ι → ℂ}
    (hu : ∀ j ∈ J, DifferentiableAt ℝ (u I (J.erase j)) z)
    (hw : ∀ j ∈ J, DifferentiableAt ℝ (w I (J.erase j)) z) :
    delBarBiCoeff (u - w) I J z = delBarBiCoeff u I J z - delBarBiCoeff w I J z := by
  rw [delBarBiCoeff_def, Pi.sub_apply, TauCeti.delBarCoeff_sub hu hw, smul_sub,
    ← delBarBiCoeff_def, ← delBarBiCoeff_def]

/-- `delBarBiCoeff` commutes with negation. -/
theorem delBarBiCoeff_neg {u : Finset ι → Finset ι → (ι → ℂ) → F} {I J : Finset ι} {z : ι → ℂ} :
    delBarBiCoeff (-u) I J z = -delBarBiCoeff u I J z := by
  rw [delBarBiCoeff_def, Pi.neg_apply, TauCeti.delBarCoeff_neg, smul_neg, ← delBarBiCoeff_def]

/-- `delBarBiCoeff` commutes with constant complex scalar multiplication. -/
theorem delBarBiCoeff_const_smul (c : ℂ) {u : Finset ι → Finset ι → (ι → ℂ) → F} {I J : Finset ι}
    {z : ι → ℂ} : delBarBiCoeff (c • u) I J z = c • delBarBiCoeff u I J z := by
  rw [delBarBiCoeff_def, Pi.smul_apply, TauCeti.delBarCoeff_const_smul, smul_comm,
    ← delBarBiCoeff_def]

/-- `C^m` regularity of `delBarBiCoeff u I J` at `z` when slices are `C^n` with `m + 1 ≤ n`. -/
theorem contDiffAt_delBarBiCoeff {u : Finset ι → Finset ι → (ι → ℂ) → F}
    {I J : Finset ι} {z : ι → ℂ} {m n : WithTop ℕ∞}
    (hu : ∀ j ∈ J, ContDiffAt ℝ n (u I (J.erase j)) z) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (delBarBiCoeff u I J) z :=
  delBarBiCoeff_eq_fun u I J ▸ (TauCeti.contDiffAt_delBarCoeff hu hmn).const_smul _

/-- **`\bar{\partial}_{\mathrm{bi}}^2 = 0` on `C²` bigraded coefficients.** Whenever every slice
`u I ((J.erase j).erase i)` (`j ∈ J`, `i ∈ J.erase j`) is `C²` at `z`, the iterated bidegree
differential `delBarBiCoeff (delBarBiCoeff u) I J z` vanishes. -/
theorem delBarBiCoeff_delBarBiCoeff {u : Finset ι → Finset ι → (ι → ℂ) → F}
    {I J : Finset ι} {z : ι → ℂ}
    (hu : ∀ j ∈ J, ∀ i ∈ J.erase j, ContDiffAt ℝ 2 (u I ((J.erase j).erase i)) z) :
    delBarBiCoeff (delBarBiCoeff u) I J z = 0 := by
  have heq : delBarBiCoeff u I = (-1 : ℂ) ^ #I • TauCeti.delBarCoeff (u I) := by
    ext K w; exact delBarBiCoeff_def u I K w
  rw [delBarBiCoeff_def, heq, TauCeti.delBarCoeff_const_smul,
    TauCeti.delBarCoeff_delBarCoeff hu, smul_zero, smul_zero]

/-- **Coordinate scalar-form Leibniz rule for `\bar{\partial}`** on real-differentiable scalar
`ψ : (ι → ℂ) → ℂ` and `(0, q)`-coefficients `u : Finset ι → (ι → ℂ) → F` at `z`. -/
theorem delBarCoeff_fun_smul {ψ : (ι → ℂ) → ℂ} {u : Finset ι → (ι → ℂ) → F}
    {I : Finset ι} {z : ι → ℂ} (hψ : DifferentiableAt ℝ ψ z)
    (hu : ∀ j ∈ I, DifferentiableAt ℝ (u (I.erase j)) z) :
    TauCeti.delBarCoeff (fun J w ↦ ψ w • u J w) I z =
      ψ z • TauCeti.delBarCoeff u I z +
        ∑ j ∈ I, (-1 : ℂ) ^ #{i ∈ I | i < j} •
          TauCeti.conjWirtingerDeriv ψ z (Pi.single j 1) • u (I.erase j) z := by
  rw [TauCeti.delBarCoeff_def, TauCeti.delBarCoeff_def, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [TauCeti.conjWirtingerDeriv_smul_apply hψ (hu j hj), smul_add, smul_comm ((-1 : ℂ) ^ _)]

end BidegreeDelBar

section AdditiveCousin
variable {ι A : Type*} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- An *additive Cousin `1`-cocycle* (holomorphic Čech `1`-cocycle) on a family of subsets
`U : A → Set (ι → ℂ)` valued in a complex normed space `F` is a family
`g : A → A → (ι → ℂ) → F` such that each `g α β` is complex differentiable on `U α ∩ U β` and
`g α β z + g β γ z = g α γ z` holds on every triple overlap `U α ∩ U β ∩ U γ`. -/
def IsAdditiveCousinCocycle (U : A → Set (ι → ℂ)) (g : A → A → (ι → ℂ) → F) : Prop :=
  (∀ α β, DifferentiableOn ℂ (g α β) (U α ∩ U β)) ∧
    ∀ α β γ, ∀ z ∈ U α ∩ U β ∩ U γ, g α β z + g β γ z = g α γ z

/-- Characterization of `Complex.IsAdditiveCousinCocycle` via pairwise holomorphicity and
triple-overlap cocycle identities. -/
@[simp, grind =]
theorem isAdditiveCousinCocycle_iff {U : A → Set (ι → ℂ)} {g : A → A → (ι → ℂ) → F} :
    IsAdditiveCousinCocycle U g ↔
      (∀ α β, DifferentiableOn ℂ (g α β) (U α ∩ U β)) ∧
        ∀ α β γ, ∀ z ∈ U α ∩ U β ∩ U γ, g α β z + g β γ z = g α γ z := Iff.rfl

/-- Pairwise overlap complex differentiability of an additive Cousin `1`-cocycle. -/
theorem IsAdditiveCousinCocycle.differentiableOn {U : A → Set (ι → ℂ)} {g : A → A → (ι → ℂ) → F}
    (hg : IsAdditiveCousinCocycle U g) (α β : A) : DifferentiableOn ℂ (g α β) (U α ∩ U β) :=
  hg.1 α β

/-- Triple-overlap cocycle identity of an additive Cousin `1`-cocycle. -/
theorem IsAdditiveCousinCocycle.cocycle {U : A → Set (ι → ℂ)} {g : A → A → (ι → ℂ) → F}
    (hg : IsAdditiveCousinCocycle U g) {α β γ : A} {z : ι → ℂ} (hz : z ∈ U α ∩ U β ∩ U γ) :
    g α β z + g β γ z = g α γ z := hg.2 α β γ z hz

/-- Every additive Cousin `1`-cocycle vanishes along the diagonal `g α α z = 0` for `z ∈ U α`. -/
theorem IsAdditiveCousinCocycle.self_eq_zero {U : A → Set (ι → ℂ)} {g : A → A → (ι → ℂ) → F}
    (hg : IsAdditiveCousinCocycle U g) {α : A} {z : ι → ℂ} (hz : z ∈ U α) : g α α z = 0 :=
  add_eq_left.mp (hg.cocycle ⟨⟨hz, hz⟩, hz⟩)

/-- Skew-symmetry `g β α z = -g α β z` of an additive Cousin `1`-cocycle on `U α ∩ U β`. -/
theorem IsAdditiveCousinCocycle.symm_eq_neg {U : A → Set (ι → ℂ)} {g : A → A → (ι → ℂ) → F}
    (hg : IsAdditiveCousinCocycle U g) {α β : A} {z : ι → ℂ} (hz : z ∈ U α ∩ U β) :
    g β α z = -g α β z :=
  eq_neg_of_add_eq_zero_right (by rw [hg.cocycle ⟨⟨hz.1, hz.2⟩, hz.1⟩, hg.self_eq_zero hz.1])

/-- The identically zero family is an additive Cousin `1`-cocycle. -/
theorem isAdditiveCousinCocycle_zero (U : A → Set (ι → ℂ)) :
    IsAdditiveCousinCocycle U (0 : A → A → (ι → ℂ) → F) :=
  ⟨fun _ _ ↦ differentiableOn_const 0, fun _ _ _ _ _ ↦ add_zero 0⟩

/-- Pairwise differences `g α β = m α - m β` of local principal parts `m : A → (ι → ℂ) → F` whose
overlap differences are complex differentiable on `U α ∩ U β` form an additive Cousin
`1`-cocycle. -/
theorem isAdditiveCousinCocycle_of_principalParts {U : A → Set (ι → ℂ)}
    {m : A → (ι → ℂ) → F} (hm : ∀ α β, DifferentiableOn ℂ (m α - m β) (U α ∩ U β)) :
    IsAdditiveCousinCocycle U (fun α β ↦ m α - m β) :=
  ⟨hm, fun α β γ z _ ↦ sub_add_sub_cancel (m α z) (m β z) (m γ z)⟩

/-- Pointwise sum of two additive Cousin `1`-cocycles is an additive Cousin `1`-cocycle. -/
theorem IsAdditiveCousinCocycle.add [Finite ι] {U : A → Set (ι → ℂ)}
    {g₁ g₂ : A → A → (ι → ℂ) → F} (hg₁ : IsAdditiveCousinCocycle U g₁)
    (hg₂ : IsAdditiveCousinCocycle U g₂) :
    IsAdditiveCousinCocycle U (g₁ + g₂) := by
  cases nonempty_fintype ι
  refine ⟨fun α β ↦ (hg₁.differentiableOn α β).add (hg₂.differentiableOn α β),
    fun α β γ z hz ↦ ?_⟩
  simp only [Pi.add_apply]; rw [add_add_add_comm, hg₁.cocycle hz, hg₂.cocycle hz]

/-- Pointwise difference of two additive Cousin `1`-cocycles is an additive Cousin `1`-cocycle. -/
theorem IsAdditiveCousinCocycle.sub [Finite ι] {U : A → Set (ι → ℂ)}
    {g₁ g₂ : A → A → (ι → ℂ) → F} (hg₁ : IsAdditiveCousinCocycle U g₁)
    (hg₂ : IsAdditiveCousinCocycle U g₂) :
    IsAdditiveCousinCocycle U (g₁ - g₂) := by
  cases nonempty_fintype ι
  refine ⟨fun α β ↦ (hg₁.differentiableOn α β).sub (hg₂.differentiableOn α β),
    fun α β γ z hz ↦ ?_⟩
  simp only [Pi.sub_apply]; rw [sub_add_sub_comm, hg₁.cocycle hz, hg₂.cocycle hz]

/-- Constant complex scalar multiple of an additive Cousin `1`-cocycle is an additive Cousin
`1`-cocycle. -/
theorem IsAdditiveCousinCocycle.const_smul [Finite ι] {U : A → Set (ι → ℂ)}
    {g : A → A → (ι → ℂ) → F} (hg : IsAdditiveCousinCocycle U g) (c : ℂ) :
    IsAdditiveCousinCocycle U (c • g) := by
  cases nonempty_fintype ι
  refine ⟨fun α β ↦ (hg.differentiableOn α β).const_smul c, fun α β γ z hz ↦ ?_⟩
  simp only [Pi.smul_apply, ← smul_add, hg.cocycle hz]

/-- Non-vacuity positive witness on `Fin 2 → ℂ`: for any nontrivial complex normed space `F`,
there exist an open cover `U : Bool → Set (Fin 2 → ℂ)` of `Set.univ` with nonempty overlap and a
nontrivial additive Cousin `1`-cocycle `g` taking a nonzero value on `U false ∩ U true`. -/
theorem exists_isAdditiveCousinCocycle_fin_two [Nontrivial F] :
    ∃ (U : Bool → Set (Fin 2 → ℂ)) (g : Bool → Bool → (Fin 2 → ℂ) → F),
      (∀ α, IsOpen (U α)) ∧ (⋃ α, U α) = univ ∧
      IsAdditiveCousinCocycle U g ∧ ∃ z ∈ U false ∩ U true, g false true z ≠ 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  let m : Bool → (Fin 2 → ℂ) → F := fun α _ ↦ if α then 0 else v₀
  refine ⟨fun _ ↦ univ, fun α β ↦ m α - m β, fun _ ↦ isOpen_univ, iUnion_const univ,
    isAdditiveCousinCocycle_of_principalParts fun _ _ ↦
      (differentiableOn_const _).sub (differentiableOn_const _),
    0, ⟨trivial, trivial⟩, by simpa [m] using hv₀⟩

/-- Non-vacuity negative witness on `Fin 2 → ℂ`: for any nontrivial complex normed space `F`,
there exist an open cover `U : Bool → Set (Fin 2 → ℂ)` of `Set.univ` and a pairwise holomorphic
family `g : Bool → Bool → (Fin 2 → ℂ) → F` that fails the additive Cousin cocycle identity. -/
theorem exists_not_isAdditiveCousinCocycle_fin_two [Nontrivial F] :
    ∃ (U : Bool → Set (Fin 2 → ℂ)) (g : Bool → Bool → (Fin 2 → ℂ) → F),
      (∀ α, IsOpen (U α)) ∧ (⋃ α, U α) = univ ∧
      (∀ α β, DifferentiableOn ℂ (g α β) (U α ∩ U β)) ∧ ¬ IsAdditiveCousinCocycle U g := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  refine ⟨fun _ ↦ univ, fun _ _ _ ↦ v₀, fun _ ↦ isOpen_univ, iUnion_const univ,
    fun _ _ ↦ differentiableOn_const v₀,
    fun hg ↦ hv₀ (hg.self_eq_zero (α := false) (z := 0) trivial)⟩

end AdditiveCousin

/-! ### Multivariate Taylor--Runge Entire Approximation on Concentric Polydiscs -/

private lemma differentiable_update_coord {ι : Type*} [DecidableEq ι] (z : ι → ℂ) (i : ι) :
    Differentiable ℂ (fun w : ℂ ↦ Function.update z i w) := by
  refine differentiable_pi.2 fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]; fun_prop
  · simp only [Function.update_of_ne hji]; fun_prop

section TaylorRunge
variable {ι : Type*} [Finite ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F]

/-- **Multivariate Taylor--Runge approximation on concentric polydiscs.** Let `c : ι → ℂ` and
`0 < r i < s i` for all `i : ι`. Every map `h : (ι → ℂ) → F` into a complex Banach space that is
complex differentiable on the open polydisc `∏_i B(c_i, s_i)` can be approximated uniformly within
any `ε > 0` on the concentric closed polydisc `∏_i closedBall(c_i, r_i)` by an entire map
`P : (ι → ℂ) → F` (complex differentiable on all of `ι → ℂ`). -/
theorem exists_differentiable_norm_sub_lt_on_closedPolydisc {c : ι → ℂ} {r s : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hrs : ∀ i, r i < s i) {h : (ι → ℂ) → F}
    (hh : DifferentiableOn ℂ h (univ.pi fun i ↦ ball (c i) (s i))) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : (ι → ℂ) → F, Differentiable ℂ P ∧
      ∀ z ∈ univ.pi (fun i ↦ closedBall (c i) (r i)), ‖h z - P z‖ < ε := by
  cases nonempty_fintype ι
  let e := Fintype.equivFin ι
  let L := ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : Fin (Fintype.card ι) ↦ ℂ) e
  have hL_symm (w : Fin (Fintype.card ι) → ℂ) (i : ι) : L.symm w i = w (e i) :=
    Equiv.piCongrLeft_symm_apply (fun _ ↦ ℂ) e w i
  have hL_apply (z : ι → ℂ) (j) : L z j = z (e.symm j) := by
    simpa using (hL_symm (L z) (e.symm j)).symm
  let c' : Fin (Fintype.card ι) → ℂ := fun j ↦ c (e.symm j)
  let r' : Fin (Fintype.card ι) → ℝ := fun j ↦ r (e.symm j)
  let s' : Fin (Fintype.card ι) → ℝ := fun j ↦ s (e.symm j)
  let R' : Fin (Fintype.card ι) → ℝ := fun j ↦ (r' j + s' j) / 2
  have hrR' (j) : r' j < R' j := by dsimp [R', r', s']; linarith [hrs (e.symm j)]
  have hRs' (j) : R' j < s' j := by dsimp [R', r', s']; linarith [hrs (e.symm j)]
  have hR'_pos (j) : 0 < R' j := (hr (e.symm j)).trans (hrR' j)
  let h' : (Fin (Fintype.card ι) → ℂ) → F := h ∘ L.symm
  have hh'_open : DifferentiableOn ℂ h' (univ.pi fun j ↦ ball (c' j) (s' j)) :=
    hh.comp L.symm.differentiableOn fun w hw i _ ↦ by
      simpa [hL_symm, c', s'] using hw (e i) trivial
  have hsub : (univ.pi fun j ↦ closedBall (c' j) (R' j)) ⊆
      univ.pi fun j ↦ ball (c' j) (s' j) := pi_mono fun j _ ↦ closedBall_subset_ball (hRs' j)
  have hh'_closed : DifferentiableOn ℂ h' (univ.pi fun j ↦ closedBall (c' j) (R' j)) :=
    hh'_open.mono hsub
  obtain ⟨B, hB⟩ :=
    (isCompact_univ_pi fun j ↦ isCompact_sphere (c' j) (R' j)).exists_bound_of_continuousOn
      (hh'_closed.continuousOn.mono (pi_mono fun _ _ ↦ sphere_subset_closedBall))
  have hsep : ∀ w ∈ univ.pi (fun j ↦ closedBall (c' j) (R' j)), ∀ j,
      w j ∈ ball (c' j) (R' j) →
        DifferentiableAt ℂ (fun t ↦ h' (Function.update w j t)) (w j) := fun w hw j _ ↦ by
    have hd_h' : DifferentiableAt ℂ h' (Function.update w j (w j)) := by
      simpa only [Function.update_eq_self] using hh'_open.differentiableAt
        ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball).mem_nhds (hsub hw))
    exact hd_h'.fun_comp' (w j) (differentiable_update_coord w j (w j))
  have hq_lt (j : Fin (Fintype.card ι)) : ‖r' j / R' j‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg (hr (e.symm j)).le (hR'_pos j).le),
      div_lt_one (hR'_pos j)]
    exact hrR' j
  let coeff (α : Fin (Fintype.card ι) → ℕ) : F :=
    (2 * Real.pi * I : ℂ)⁻¹ ^ Fintype.card ι •
      ∯ ζ in T(c', R'), (∏ j, (ζ j - c' j) ^ (α j + 1))⁻¹ • h' ζ
  have hunif : TendstoUniformlyOn
      (fun A : Finset (Fin (Fintype.card ι) → ℕ) ↦ fun w : Fin (Fintype.card ι) → ℂ ↦
        ∑ α ∈ A, (∏ j, w j ^ α j) • coeff α)
      (fun w ↦ h' (c' + w)) atTop (univ.pi fun j ↦ closedBall (0 : ℂ) (r' j)) := by
    refine (tendstoUniformlyOn_tsum
      ((TauCeti.hasSum_prod_geometric_of_norm_lt_one hq_lt).summable.mul_left B)
      fun α w hw ↦ ?_).congr_right fun w hw ↦ ?_
    · rw [norm_smul, norm_prod]
      refine (mul_le_mul (b := ∏ j, r' j ^ α j)
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_)
        (TauCeti.norm_torusIntegral_cauchyCoeff_le hR'_pos hB α) (norm_nonneg _)
        (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hr (e.symm j)).le (α j))).trans_eq ?_
      · rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (by simpa only [mem_closedBall, dist_zero_right] using hw j trivial) _
      · rw [mul_left_comm, ← Finset.prod_mul_distrib]; simp only [← mul_pow, div_eq_mul_inv]
    · exact (hh'_closed.continuousOn.hasSum_torusIntegral_cauchyCoeff hsep fun j ↦ by
        have hw_le : ‖w j‖ ≤ r' j := by
          simpa only [mem_closedBall, dist_zero_right] using hw j trivial
        exact hw_le.trans_lt (hrR' j)).tsum_eq
  obtain ⟨A, hA⟩ := (Metric.tendstoUniformlyOn_iff.1 hunif ε hε).exists
  refine ⟨fun z ↦ ∑ α ∈ A, (∏ j, (L z j - c' j) ^ α j) • coeff α,
    Differentiable.fun_sum fun _ _ ↦ Differentiable.smul (by fun_prop) (differentiable_const _),
    fun z hz ↦ ?_⟩
  have hb : L z - c' ∈ univ.pi fun j ↦ closedBall (0 : ℂ) (r' j) := fun j _ ↦ by
    have hzj := hz (e.symm j) trivial
    rw [mem_closedBall, dist_zero_right, Pi.sub_apply, hL_apply]
    rwa [mem_closedBall, dist_eq_norm] at hzj
  have hdist := hA (L z - c') hb
  have hhz : h' (c' + (L z - c')) = h z := by simp [h', add_sub_cancel]
  rwa [dist_eq_norm, hhz] at hdist

end TaylorRunge

/-! ### Global Dolbeault--Grothendieck Exactness on Extended Open Polydiscs and `ι → ℂ` -/

section GlobalDolbeault

private lemma exists_eball_exhaustion {ι : Type*} [Finite ι]
    (c : ι → ℂ) {R : ι → ℝ≥0∞} (hR : ∀ i, 0 < R i) :
    ∃ r s t : ℕ → ι → ℝ,
      (∀ i, StrictMono fun k ↦ r k i) ∧ (∀ k i, 0 < r k i) ∧
      (∀ k i, r k i < s k i) ∧ (∀ k i, s k i < r (k + 1) i) ∧
      (∀ k i, r (k + 1) i < t k i) ∧ (∀ k i, t k i < r (k + 2) i) ∧
      (∀ k, (univ.pi fun i ↦ ball (c i) (r k i)) ⊆ univ.pi fun i ↦ eball (c i) (R i)) ∧
      (∀ z ∈ univ.pi (fun i ↦ eball (c i) (R i)),
        ∃ m, z ∈ univ.pi fun i ↦ ball (c i) (r m i)) := by
  choose u hu_mono hu_mem hu_lim using fun i ↦ exists_seq_strictMono_tendsto' (hR i)
  have hu_top (i : ι) (k : ℕ) : u i k ≠ ⊤ := ((hu_mem i k).2.trans_le le_top).ne
  let r : ℕ → ι → ℝ := fun k i ↦ (u i k).toReal
  have hr_mono (i : ι) : StrictMono fun k ↦ r k i := fun a b hab ↦
    (ENNReal.toReal_lt_toReal (hu_top i a) (hu_top i b)).2 (hu_mono i hab)
  have hball (k : ℕ) (i : ι) : ball (c i) (r k i) = eball (c i) (u i k) := by
    rw [← eball_ofReal, ENNReal.ofReal_toReal (hu_top i k)]
  refine ⟨r, fun k i ↦ (r k i + r (k + 1) i) / 2, fun k i ↦ (r (k + 1) i + r (k + 2) i) / 2,
    hr_mono, fun k i ↦ ENNReal.toReal_pos (hu_mem i k).1.ne' (hu_top i k),
    fun k i ↦ by linarith [hr_mono i k.lt_succ_self],
    fun k i ↦ by linarith [hr_mono i k.lt_succ_self],
    fun k i ↦ by linarith [hr_mono i (k + 1).lt_succ_self],
    fun k i ↦ by linarith [hr_mono i (k + 1).lt_succ_self],
    fun k ↦ pi_mono fun i _ ↦ (hball k i).trans_subset (eball_subset_eball (hu_mem i k).2.le),
    fun z hz ↦ ?_⟩
  obtain ⟨m, hm⟩ := (eventually_all.2 fun i ↦
    (hu_lim i).eventually (lt_mem_nhds (hz i trivial))).exists
  refine ⟨m, fun i _ ↦ ?_⟩
  change z i ∈ ball (c i) (r m i)
  rw [hball m i]; exact hm i

private lemma isOpen_ball_pi {ι : Type*} [Finite ι] (c : ι → ℂ) (r : ι → ℝ) :
    IsOpen (univ.pi fun i ↦ ball (c i) (r i)) :=
  isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball

private lemma differentiableOn_tsum_pi {ι : Type*} [Finite ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {e : ℕ → (ι → ℂ) → F} {V : Set (ι → ℂ)} (hV : IsOpen V)
    {M : ℕ → ℝ} (hM : Summable M) (he_diff : ∀ k, DifferentiableOn ℂ (e k) V)
    (he_norm : ∀ k, ∀ z ∈ V, ‖e k z‖ ≤ M k) :
    DifferentiableOn ℂ (fun z ↦ ∑' k, e k z) V := by
  classical
  cases nonempty_fintype ι
  have hcont : ContinuousOn (fun z ↦ ∑' k, e k z) V :=
    (tendstoUniformlyOn_tsum hM fun k z hz ↦ he_norm k z hz).continuousOn <|
      Frequently.of_forall fun _ ↦ (DifferentiableOn.fun_sum fun k _ ↦ he_diff k).continuousOn
  refine (hcont.analyticOnNhd_of_differentiableAt_update hV fun z hz i ↦ ?_).differentiableOn
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV z hz
  have hupd_mem (w : ℂ) (hw : w ∈ ball (z i) ε) : Function.update z i w ∈ V := by
    refine hball ((ball_pi z hε).symm ▸ fun j _ ↦ ?_)
    by_cases hji : j = i
    · subst hji; simpa using hw
    · simp [hji, hε]
  have hslice : DifferentiableOn ℂ
      (fun w : ℂ ↦ ∑' k, e k (Function.update z i w)) (ball (z i) ε) :=
    differentiableOn_tsum_of_summable_norm hM
      (fun k ↦ (he_diff k).comp (differentiable_update_coord z i).differentiableOn hupd_mem)
      isOpen_ball fun k w hw ↦ he_norm k _ (hupd_mem w hw)
  exact hslice.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hε))

private lemma exists_differentiableOn_eqOn_add_tsum_pi {ι : Type*} [Finite ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {h P : ℕ → (ι → ℂ) → F}
    {c : ι → ℂ} {r : ℕ → ι → ℝ} (hr : ∀ i, Monotone fun k ↦ r k i)
    (hP : ∀ k, Differentiable ℂ (P k))
    (hdiff : ∀ k, DifferentiableOn ℂ (h (k + 1) - h k) (univ.pi fun i ↦ ball (c i) (r k i)))
    (hP_lt : ∀ k, ∀ z ∈ univ.pi (fun i ↦ closedBall (c i) (r k i)),
      ‖(h (k + 1) - h k) z - P k z‖ < (1 / 2 : ℝ) ^ k)
    (m : ℕ) :
    ∃ K : (ι → ℂ) → F, DifferentiableOn ℂ K (univ.pi fun i ↦ ball (c i) (r m i)) ∧
      EqOn (fun z ↦ h 0 z + ∑' k, (h (k + 1) - h k - P k) z) (h m + K)
        (univ.pi fun i ↦ ball (c i) (r m i)) := by
  cases nonempty_fintype ι
  set Vm := univ.pi fun i ↦ ball (c i) (r m i)
  set e : ℕ → (ι → ℂ) → F := fun k ↦ h (k + 1) - h k - P k
  have he_le {k : ℕ} (hmk : m ≤ k) {z : ι → ℂ} (hz : z ∈ Vm) :
      ‖e k z‖ ≤ (1 / 2 : ℝ) ^ k :=
    (hP_lt k z fun i _ ↦
      closedBall_subset_closedBall (hr i hmk) (ball_subset_closedBall (hz i trivial))).le
  have hsumm : Summable fun k ↦ (1 / 2 : ℝ) ^ (k + m) :=
    (summable_nat_add_iff m).2 summable_geometric_two
  refine ⟨fun z ↦ ∑' k, e (k + m) z - ∑ k ∈ Finset.range m, P k z, ?_, fun z hz ↦ ?_⟩
  · refine DifferentiableOn.sub ?_ (DifferentiableOn.fun_sum fun k _ ↦ (hP k).differentiableOn)
    refine differentiableOn_tsum_pi (isOpen_ball_pi c (r m)) hsumm (fun k ↦ ?_)
      fun k z hz ↦ he_le (Nat.le_add_left m k) hz
    exact ((hdiff (k + m)).sub (hP (k + m)).differentiableOn).mono
      (pi_mono fun i _ ↦ ball_subset_ball (hr i (Nat.le_add_left m k)))
  · have hs : Summable fun k ↦ e k z := (summable_nat_add_iff m).1 <|
      .of_norm_bounded hsumm fun k ↦ he_le (Nat.le_add_left m k) hz
    have htel : ∑ k ∈ Finset.range m, e k z = h m z - h 0 z - ∑ k ∈ Finset.range m, P k z := by
      simp only [e, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_range_sub fun k ↦ h k z]
    simp only [Pi.add_apply]; rw [← hs.sum_add_tsum_nat_add m, htel]; abel

private lemma differentiableAt_of_conjWirtingerDeriv_single_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {g : (ι → ℂ) → F} {z : ι → ℂ} (hg : DifferentiableAt ℝ g z)
    (h0 : ∀ j, TauCeti.conjWirtingerDeriv g z (Pi.single j 1) = 0) :
    DifferentiableAt ℂ g z := by
  refine (TauCeti.differentiableAt_iff_conjWirtingerDeriv_eq_zero hg).2 ?_
  ext v
  have hv : v = ∑ j : ι, v j • Pi.single j (1 : ℂ) := by
    ext i; simp [Pi.single_apply]
  rw [hv, map_sum]
  simp [map_smulₛₗ, h0]

section OneForms
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Global Dolbeault--Grothendieck theorem for `(0, 1)`-forms on extended open polydiscs.**
Every smooth `\bar{\partial}`-closed `(0, 1)`-family `f : ι → (ι → ℂ) → F` into a complex Banach
space `F` on `Ω := ∏_i eball (c i) (R i)` admits a smooth primitive `u` on `Ω`. -/
theorem exists_contDiffOn_conjWirtingerDeriv_eq_of_eball_pi {c : ι → ℂ} {R : ι → ℝ≥0∞}
    {f : ι → (ι → ℂ) → F}
    (hf : ∀ j, ContDiffOn ℝ ∞ (f j) (univ.pi fun i ↦ eball (c i) (R i)))
    (hclosed : ∀ z ∈ univ.pi (fun i ↦ eball (c i) (R i)), ∀ i j,
      TauCeti.conjWirtingerDeriv (f j) z (Pi.single i 1) =
        TauCeti.conjWirtingerDeriv (f i) z (Pi.single j 1)) :
    ∃ u : (ι → ℂ) → F, ContDiffOn ℝ ∞ u (univ.pi fun i ↦ eball (c i) (R i)) ∧
      ∀ z ∈ univ.pi (fun i ↦ eball (c i) (R i)), ∀ j,
        TauCeti.conjWirtingerDeriv u z (Pi.single j 1) = f j z := by
  by_cases hR : ∀ i, 0 < R i
  swap
  · push Not at hR
    obtain ⟨i₀, hi₀⟩ := hR
    have hempty : (univ.pi fun i ↦ eball (c i) (R i)) = ∅ :=
      univ_pi_eq_empty (i := i₀) (by simp [nonpos_iff_eq_zero.mp hi₀])
    exact ⟨0, by simp [hempty], by simp [hempty]⟩
  obtain ⟨r, s, t, hr_mono, hr_pos, hrs, hsr, hrt, htr, hr_sub, hcover⟩ :=
    exists_eball_exhaustion c hR
  have hst (k : ℕ) (i : ι) : s k i < t k i := (hsr k i).trans (hrt k i)
  have ht_mono (i : ι) : StrictMono fun k ↦ t k i :=
    strictMono_nat_of_lt_succ fun k ↦ (htr k i).trans (hrt (k + 1) i)
  have ht_sub (k : ℕ) :
      (univ.pi fun i ↦ ball (c i) (t k i)) ⊆ univ.pi fun i ↦ eball (c i) (R i) :=
    (pi_mono fun i _ ↦ ball_subset_ball (htr k i).le).trans (hr_sub (k + 2))
  choose h hh hh_eq using fun k ↦
    TauCeti.exists_contDiffOn_conjWirtingerDeriv_apply_single_eq_of_polydisc
      (fun j ↦ (hf j).mono (ht_sub k))
      (fun z hz i j ↦ hclosed z (ht_sub k hz) i j)
  have hdiff (k : ℕ) :
      DifferentiableOn ℂ (h (k + 1) - h k) (univ.pi fun i ↦ ball (c i) (s k i)) := fun z hz ↦ by
    have hzt₀ := pi_mono (fun i _ ↦ ball_subset_ball (hst k i).le) hz
    have hzt₁ := pi_mono (fun i _ ↦ ball_subset_ball (ht_mono i k.lt_succ_self).le) hzt₀
    have hd₀ := ((hh k).contDiffAt ((isOpen_ball_pi c (t k)).mem_nhds hzt₀)).differentiableAt
      (by simp)
    have hd₁ := ((hh (k + 1)).contDiffAt
      ((isOpen_ball_pi c (t (k + 1))).mem_nhds hzt₁)).differentiableAt (by simp)
    refine (differentiableAt_of_conjWirtingerDeriv_single_eq_zero (hd₁.sub hd₀)
      fun j ↦ ?_).differentiableWithinAt
    rw [TauCeti.conjWirtingerDeriv_sub hd₁ hd₀, sub_apply,
      hh_eq (k + 1) z hzt₁ j, hh_eq k z hzt₀ j, sub_self]
  choose P hP hP_lt using fun k ↦
    exists_differentiable_norm_sub_lt_on_closedPolydisc (hr_pos k) (hrs k) (hdiff k)
      (ε := (1 / 2 : ℝ) ^ k) (by positivity)
  set u : (ι → ℂ) → F := fun z ↦ h 0 z + ∑' k, (h (k + 1) - h k - P k) z
  have hkey (m : ℕ) :=
    exists_differentiableOn_eqOn_add_tsum_pi (fun i ↦ (hr_mono i).monotone) hP
      (fun k ↦ (hdiff k).mono (pi_mono fun i _ ↦ ball_subset_ball (hrs k i).le)) hP_lt m
  refine ⟨u, contDiffOn_of_locally_contDiffOn fun z hz ↦ ?_, fun z hz j ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hcover z hz
    obtain ⟨K, hK, huK⟩ := hkey m
    have hsm : ContDiffOn ℝ ∞ (h m + K) (univ.pi fun i ↦ ball (c i) (r m i)) :=
      ((hh m).mono (pi_mono fun i _ ↦ ball_subset_ball ((hrs m i).trans (hst m i)).le)).add
        ((hK.contDiffOn_of_finiteDimensional (n := ∞) (isOpen_ball_pi c (r m))).restrict_scalars ℝ)
    exact ⟨_, isOpen_ball_pi c (r m), hm, (hsm.congr huK).mono inter_subset_right⟩
  · obtain ⟨m, hm⟩ := hcover z hz
    obtain ⟨K, hK, huK⟩ := hkey m
    have hzt := pi_mono (fun i _ ↦ ball_subset_ball ((hrs m i).trans (hst m i)).le) hm
    have hKz := hK.differentiableAt ((isOpen_ball_pi c (r m)).mem_nhds hm)
    rw [(huK.eventuallyEq_of_mem ((isOpen_ball_pi c (r m)).mem_nhds hm)).conjWirtingerDeriv_eq,
      TauCeti.conjWirtingerDeriv_add
        (((hh m).contDiffAt ((isOpen_ball_pi c (t m)).mem_nhds hzt)).differentiableAt (by simp))
        (hKz.restrictScalars ℝ),
      hKz.conjWirtingerDeriv_eq_zero, add_apply, zero_apply, add_zero, hh_eq m z hzt j]

/-- **Global Dolbeault--Grothendieck theorem for `(0, 1)`-forms on `ι → ℂ`.** Every globally
smooth `\bar{\partial}`-closed `(0, 1)`-family `f : ι → (ι → ℂ) → F` on `ι → ℂ` admits a globally
smooth primitive `u : (ι → ℂ) → F` satisfying `∂u/∂\bar{z}_j = f j` everywhere on `ι → ℂ`. -/
theorem exists_contDiff_conjWirtingerDeriv_apply_single_eq {f : ι → (ι → ℂ) → F}
    (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hclosed : ∀ z i j,
      TauCeti.conjWirtingerDeriv (f j) z (Pi.single i 1) =
        TauCeti.conjWirtingerDeriv (f i) z (Pi.single j 1)) :
    ∃ u : (ι → ℂ) → F, ContDiff ℝ ∞ u ∧
      ∀ z j, TauCeti.conjWirtingerDeriv u z (Pi.single j 1) = f j z := by
  have huniv : (univ.pi fun _ : ι ↦ eball (0 : ℂ) (⊤ : ℝ≥0∞)) = univ := by ext z; simp
  obtain ⟨u, hu, huf⟩ := exists_contDiffOn_conjWirtingerDeriv_eq_of_eball_pi
    (c := 0) (R := fun _ ↦ ⊤) (fun j ↦ huniv.symm ▸ (hf j).contDiffOn)
    (fun z _ i j ↦ hclosed z i j)
  exact ⟨u, contDiffOn_univ.1 (huniv ▸ hu), fun z j ↦ huf z (huniv ▸ mem_univ z) j⟩

end OneForms

private lemma delBarCoeff_ite_card_eq {ι : Type*} [LinearOrder ι] [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {q : ℕ} (w : Finset ι → (ι → ℂ) → F)
    {I : Finset ι} (hI : #I = q + 1) (z : ι → ℂ) :
    TauCeti.delBarCoeff (fun J ↦ if #J = q then w J else 0) I z =
      TauCeti.delBarCoeff w I z := by
  rw [TauCeti.delBarCoeff_def, TauCeti.delBarCoeff_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hcard : #(I.erase j) = q := by rw [Finset.card_erase_of_mem hj, hI]; omega
  simp [hcard]

section HigherForms
variable {ι : Type*} [LinearOrder ι] [Fintype ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private lemma exists_cutoff_corrected_step {m : ℕ} {c : ι → ℂ} {r s t t' : ι → ℝ}
    (hrs : ∀ i, r i < s i) (hst : ∀ i, s i < t i) (htt' : ∀ i, t i ≤ t' i)
    {f v w' : Finset ι → (ι → ℂ) → F}
    (hv_sm : ∀ J, ContDiffOn ℝ ∞ (v J) (univ.pi fun i ↦ ball (c i) (t i)))
    (hv_supp : ∀ J, #J ≠ m + 1 → v J = 0)
    (hv_eq : ∀ z ∈ univ.pi (fun i ↦ ball (c i) (t i)), ∀ I, #I = m + 2 →
      TauCeti.delBarCoeff v I z = f I z)
    (hw'_sm : ∀ J, ContDiffOn ℝ ∞ (w' J) (univ.pi fun i ↦ ball (c i) (t' i)))
    (hw'_eq : ∀ z ∈ univ.pi (fun i ↦ ball (c i) (t' i)), ∀ I, #I = m + 2 →
      TauCeti.delBarCoeff w' I z = f I z) :
    ∃ v' : Finset ι → (ι → ℂ) → F,
      (∀ J, ContDiffOn ℝ ∞ (v' J) (univ.pi fun i ↦ ball (c i) (t' i))) ∧
      (∀ J, #J ≠ m + 1 → v' J = 0) ∧
      (∀ z ∈ univ.pi (fun i ↦ ball (c i) (t' i)), ∀ I, #I = m + 2 →
        TauCeti.delBarCoeff v' I z = f I z) ∧
      (∀ J, EqOn (v' J) (v J) (univ.pi fun i ↦ ball (c i) (r i))) := by
  have hsub_tt' : (univ.pi fun i ↦ ball (c i) (t i)) ⊆ univ.pi fun i ↦ ball (c i) (t' i) :=
    pi_mono fun i _ ↦ ball_subset_ball (htt' i)
  have hdiff_closed : ∀ z ∈ univ.pi (fun i ↦ ball (c i) (t i)), ∀ I, #I = m + 2 →
      TauCeti.delBarCoeff (w' - v) I z = 0 := fun z hz I hI ↦ by
    have hnhds := (isOpen_ball_pi c t).mem_nhds hz
    rw [TauCeti.delBarCoeff_sub
      (fun _ _ ↦ (((hw'_sm _).mono hsub_tt').contDiffAt hnhds).differentiableAt (by simp))
      (fun _ _ ↦ ((hv_sm _).contDiffAt hnhds).differentiableAt (by simp)),
      hw'_eq z (hsub_tt' hz) I hI, hv_eq z hz I hI, sub_self]
  have hsub_st : (univ.pi fun i ↦ ball (c i) (s i)) ⊆ univ.pi fun i ↦ ball (c i) (t i) :=
    pi_mono fun i _ ↦ ball_subset_ball (hst i).le
  obtain ⟨η, hη_sm, hη_eq⟩ :=
    TauCeti.exists_contDiffOn_delBarCoeff_eq_of_polydisc (q := m)
      (fun J _ ↦ ((hw'_sm J).mono hsub_tt').sub (hv_sm J)) hdiff_closed
  have hKBs : (univ.pi fun i ↦ closedBall (c i) (r i)) ⊆ univ.pi fun i ↦ ball (c i) (s i) :=
    pi_mono fun i _ ↦ closedBall_subset_ball (hrs i)
  have hKcpt := isCompact_univ_pi fun i ↦ isCompact_closedBall (c i) (r i)
  obtain ⟨χ, hχ_sm, -, hχ_one, -, hχ_ts⟩ :=
    hKcpt.exists_contDiff_cutoff_eventuallyEq_one (isOpen_ball_pi c s) hKBs
  let ηtilde : Finset ι → (ι → ℂ) → F := fun L z ↦ χ z • η L z
  have hηtilde_sm (L : Finset ι) : ContDiff ℝ ∞ (ηtilde L) :=
    ((hη_sm L).mono hsub_st).contDiff_smul_of_tsupport_subset (isOpen_ball_pi c s)
      hχ_sm.contDiffOn hχ_ts
  have hd_ηtilde (J : Finset ι) : ContDiff ℝ ∞ (TauCeti.delBarCoeff ηtilde J) :=
    contDiff_iff_contDiffAt.2 fun z ↦
      TauCeti.contDiffAt_delBarCoeff (fun _ _ ↦ (hηtilde_sm _).contDiffAt) (by simp)
  let raw : Finset ι → (ι → ℂ) → F := w' - TauCeti.delBarCoeff ηtilde
  refine ⟨fun J ↦ if #J = m + 1 then raw J else 0,
    fun J ↦ ?_, fun J hJ ↦ by simp [hJ], fun z hz I hI ↦ ?_, fun J z hz ↦ ?_⟩
  · by_cases hJ : #J = m + 1
    · simp only [hJ, ite_true, raw, Pi.sub_apply]; exact (hw'_sm J).sub (hd_ηtilde J).contDiffOn
    · simp only [hJ, ite_false]; exact contDiffOn_const
  · rw [delBarCoeff_ite_card_eq raw hI z, TauCeti.delBarCoeff_sub
      (fun _ _ ↦ ((hw'_sm _).contDiffAt ((isOpen_ball_pi c t').mem_nhds hz)).differentiableAt
        (by simp)) (fun _ _ ↦ (hd_ηtilde _).differentiable (by simp) z), hw'_eq z hz I hI,
      TauCeti.delBarCoeff_delBarCoeff fun _ _ _ _ ↦ (hηtilde_sm _).contDiffAt.of_le (by simp),
      sub_zero]
  · by_cases hJ : #J = m + 1
    · simp only [hJ, ite_true, raw, Pi.sub_apply]
      have hzK := pi_mono (fun i _ ↦ ball_subset_closedBall) hz
      have hcongr : TauCeti.delBarCoeff ηtilde J z = TauCeti.delBarCoeff η J z :=
        TauCeti.delBarCoeff_congr fun _ _ ↦ (hχ_one z hzK).mono fun _ hy ↦ by simp [ηtilde, hy]
      rw [hcongr, hη_eq z (hsub_st (hKBs hzK)) J hJ]; simp [sub_sub_cancel]
    · simp [hJ, hv_supp J hJ]

/-- **Global Dolbeault--Grothendieck theorem for `(0, q + 1)`-forms on extended open polydiscs.**
Every `(0, q + 1)`-form `f : Finset ι → (ι → ℂ) → F` into a complex Banach space `F` with smooth
degree-`(q + 1)` coefficients and vanishing degree-`(q + 2)` `TauCeti.delBarCoeff` on
`Ω := ∏_i eball (c i) (R i)` admits a smooth `(0, q)`-form primitive `u` on `Ω`. -/
theorem exists_contDiffOn_delBarCoeff_eq_of_eball_pi {q : ℕ} {c : ι → ℂ} {R : ι → ℝ≥0∞}
    {f : Finset ι → (ι → ℂ) → F}
    (hf : ∀ I, #I = q + 1 → ContDiffOn ℝ ∞ (f I) (univ.pi fun i ↦ eball (c i) (R i)))
    (hclosed : ∀ z ∈ univ.pi (fun i ↦ eball (c i) (R i)), ∀ I, #I = q + 2 →
      TauCeti.delBarCoeff f I z = 0) :
    ∃ u : Finset ι → (ι → ℂ) → F,
      (∀ J, ContDiffOn ℝ ∞ (u J) (univ.pi fun i ↦ eball (c i) (R i))) ∧
      ∀ z ∈ univ.pi (fun i ↦ eball (c i) (R i)), ∀ I, #I = q + 1 →
        TauCeti.delBarCoeff u I z = f I z := by
  set Ω := univ.pi fun i ↦ eball (c i) (R i)
  cases q with
  | zero =>
    obtain ⟨u₀, hu₀_sm, hu₀_eq⟩ := exists_contDiffOn_conjWirtingerDeriv_eq_of_eball_pi
      (f := fun j ↦ f {j}) (fun j ↦ hf {j} (Finset.card_singleton j)) fun z hz i j ↦ by
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact sub_eq_zero.mp (TauCeti.delBarCoeff_pair f hij z ▸
            hclosed z hz {i, j} (Finset.card_pair hij.ne))
        · rfl
        · exact (sub_eq_zero.mp (TauCeti.delBarCoeff_pair f hji z ▸
            hclosed z hz {j, i} (Finset.card_pair hji.ne))).symm
    refine ⟨fun J ↦ if J = ∅ then u₀ else 0, fun J ↦ ?_, fun z hz I hI ↦ ?_⟩
    · by_cases hJ : J = ∅
      · simpa [hJ] using hu₀_sm
      · simp only [hJ, ite_false]; exact contDiffOn_const
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hI
      simpa [TauCeti.delBarCoeff_singleton] using hu₀_eq z hz j
  | succ m =>
    by_cases hR : ∀ i, 0 < R i
    swap
    · push Not at hR
      obtain ⟨i₀, hi₀⟩ := hR
      have hempty : Ω = ∅ := univ_pi_eq_empty (i := i₀) (by simp [nonpos_iff_eq_zero.mp hi₀])
      exact ⟨0, fun _ ↦ by simp [hempty], by simp [hempty]⟩
    obtain ⟨r, s, t, hr_mono, _, hrs, hsr, hrt, htr, hr_sub, hcover⟩ :=
      exists_eball_exhaustion c hR
    have hst (k : ℕ) (i : ι) : s k i < t k i := (hsr k i).trans (hrt k i)
    have htt' (k : ℕ) (i : ι) : t k i ≤ t (k + 1) i := ((htr k i).trans (hrt (k + 1) i)).le
    have hloc (k : ℕ) : ∃ w : Finset ι → (ι → ℂ) → F,
        (∀ J, ContDiffOn ℝ ∞ (w J) (univ.pi fun i ↦ ball (c i) (t k i))) ∧
        (∀ J, #J ≠ m + 1 → w J = 0) ∧
        ∀ z ∈ univ.pi (fun i ↦ ball (c i) (t k i)), ∀ I, #I = m + 2 →
          TauCeti.delBarCoeff w I z = f I z := by
      have ht_sub : (univ.pi fun i ↦ ball (c i) (t k i)) ⊆ Ω :=
        (pi_mono fun i _ ↦ ball_subset_ball (htr k i).le).trans (hr_sub (k + 2))
      obtain ⟨w₀, hw₀_sm, hw₀_eq⟩ :=
        TauCeti.exists_contDiffOn_delBarCoeff_eq_of_polydisc (q := m + 1)
          (fun I hI ↦ (hf I hI).mono ht_sub)
          (fun z hz I hI ↦ hclosed z (ht_sub hz) I hI)
      refine ⟨fun J ↦ if #J = m + 1 then w₀ J else 0,
        fun J ↦ ?_, fun J hJ ↦ by simp [hJ],
        fun z hz I hI ↦ (delBarCoeff_ite_card_eq w₀ hI z).trans (hw₀_eq z hz I hI)⟩
      by_cases hJ : #J = m + 1
      · simpa [hJ] using hw₀_sm J
      · simp only [hJ, ite_false]; exact contDiffOn_const
    choose w hw_sm hw_supp hw_eq using hloc
    let P (k : ℕ) (v : Finset ι → (ι → ℂ) → F) : Prop :=
      (∀ J, ContDiffOn ℝ ∞ (v J) (univ.pi fun i ↦ ball (c i) (t k i))) ∧
      (∀ J, #J ≠ m + 1 → v J = 0) ∧
      ∀ z ∈ univ.pi (fun i ↦ ball (c i) (t k i)), ∀ I, #I = m + 2 →
        TauCeti.delBarCoeff v I z = f I z
    have hstep (k : ℕ) (v : Finset ι → (ι → ℂ) → F) :
        ∃ v' : Finset ι → (ι → ℂ) → F,
          P k v → P (k + 1) v' ∧
            ∀ J, EqOn (v' J) (v J) (univ.pi fun i ↦ ball (c i) (r k i)) := by
      by_cases hp : P k v
      · obtain ⟨v', hv'_sm, hv'_supp, hv'_eq, hv'_congr⟩ :=
          exists_cutoff_corrected_step (hrs k) (hst k) (htt' k) hp.1 hp.2.1 hp.2.2
            (hw_sm (k + 1)) (hw_eq (k + 1))
        exact ⟨v', fun _ ↦ ⟨⟨hv'_sm, hv'_supp, hv'_eq⟩, hv'_congr⟩⟩
      · exact ⟨0, fun h ↦ absurd h hp⟩
    choose next hnext using hstep
    let v : ℕ → Finset ι → (ι → ℂ) → F := fun k ↦ Nat.rec (w 0) next k
    have hvP : ∀ k, P k (v k) := fun k ↦ by
      induction k with
      | zero => exact ⟨hw_sm 0, hw_supp 0, hw_eq 0⟩
      | succ k ih => exact (hnext k (v k) ih).1
    have hv_step (k : ℕ) (J : Finset ι) :
        EqOn (v (k + 1) J) (v k J) (univ.pi fun i ↦ ball (c i) (r k i)) :=
      (hnext k (v k) (hvP k)).2 J
    have hv_add : ∀ (k d : ℕ) (J : Finset ι),
        EqOn (v (k + d) J) (v k J) (univ.pi fun i ↦ ball (c i) (r k i)) := fun k d J ↦ by
      induction d with
      | zero => simp [EqOn]
      | succ d ih =>
        intro z hz
        have hsub := pi_mono (fun i _ ↦ ball_subset_ball ((hr_mono i).monotone
          (Nat.le_add_right k d))) hz
        rw [Nat.add_succ, hv_step (k + d) J hsub, ih hz]
    classical
    let u : Finset ι → (ι → ℂ) → F := fun J z ↦
      if hz : z ∈ Ω then v (Classical.choose (hcover z hz)) J z else 0
    have hu_eqOn (n : ℕ) (J : Finset ι) :
        EqOn (u J) (v n J) (univ.pi fun i ↦ ball (c i) (r n i)) := fun z hz ↦ by
      have hzΩ : z ∈ Ω := hr_sub n hz
      simp only [u, hzΩ, dite_true]
      generalize ha : Classical.choose (hcover z hzΩ) = a
      have hza : z ∈ univ.pi fun i ↦ ball (c i) (r a i) :=
        ha ▸ Classical.choose_spec (hcover z hzΩ)
      rcases le_total a n with han | hna
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le han; exact (hv_add a d J hza).symm
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hna; exact hv_add n d J hz
    refine ⟨u, fun J ↦ contDiffOn_of_locally_contDiffOn fun z hz ↦ ?_, fun z hz I hI ↦ ?_⟩
    · obtain ⟨n, hn⟩ := hcover z hz
      exact ⟨_, isOpen_ball_pi c (r n), hn, ((((hvP n).1 J).mono
        (pi_mono fun i _ ↦ ball_subset_ball ((hrs n i).trans (hst n i)).le)).congr
        (hu_eqOn n J)).mono inter_subset_right⟩
    · obtain ⟨n, hn⟩ := hcover z hz
      rw [TauCeti.delBarCoeff_congr fun j _ ↦
        (hu_eqOn n (I.erase j)).eventuallyEq_of_mem ((isOpen_ball_pi c (r n)).mem_nhds hn),
        (hvP n).2.2 z (pi_mono (fun i _ ↦ ball_subset_ball ((hrs n i).trans (hst n i)).le) hn)
          I hI]

/-- **Global Dolbeault--Grothendieck theorem for `(0, q + 1)`-forms on `ι → ℂ`.** Every globally
smooth `\bar{\partial}`-closed `(0, q + 1)`-form on `ι → ℂ` admits a globally smooth `(0, q)`-form
primitive on `ι → ℂ`. -/
theorem exists_contDiff_delBarCoeff_eq {q : ℕ} {f : Finset ι → (ι → ℂ) → F}
    (hf : ∀ I, #I = q + 1 → ContDiff ℝ ∞ (f I))
    (hclosed : ∀ z, ∀ I, #I = q + 2 → TauCeti.delBarCoeff f I z = 0) :
    ∃ u : Finset ι → (ι → ℂ) → F,
      (∀ J, ContDiff ℝ ∞ (u J)) ∧
      ∀ z, ∀ I, #I = q + 1 → TauCeti.delBarCoeff u I z = f I z := by
  have huniv : (univ.pi fun _ : ι ↦ eball (0 : ℂ) (⊤ : ℝ≥0∞)) = univ := by ext z; simp
  obtain ⟨u, hu_sm, hu_eq⟩ := exists_contDiffOn_delBarCoeff_eq_of_eball_pi
    (c := 0) (R := fun _ ↦ ⊤) (fun I hI ↦ huniv.symm ▸ (hf I hI).contDiffOn)
    (fun z _ I hI ↦ hclosed z I hI)
  exact ⟨u, fun J ↦ contDiffOn_univ.1 (huniv ▸ hu_sm J),
    fun z I hI ↦ hu_eq z (huniv ▸ mem_univ z) I hI⟩

/-- **Global Dolbeault--Grothendieck theorem for bigraded `(p, q + 1)`-forms on `ι → ℂ`.** Every
globally smooth `\bar{\partial}_{\mathrm{bi}}`-closed `(p, q + 1)`-form on `ι → ℂ` admits a
globally smooth `(p, q)`-form primitive satisfying `delBarBiCoeff u I J z = f I J z`. -/
theorem exists_contDiff_delBarBiCoeff_eq {p q : ℕ} {f : Finset ι → Finset ι → (ι → ℂ) → F}
    (hf : ∀ I J, #I = p → #J = q + 1 → ContDiff ℝ ∞ (f I J))
    (hclosed : ∀ z, ∀ I M, #I = p → #M = q + 2 → delBarBiCoeff f I M z = 0) :
    ∃ u : Finset ι → Finset ι → (ι → ℂ) → F, (∀ I J, ContDiff ℝ ∞ (u I J)) ∧
      ∀ z, ∀ I J, #I = p → #J = q + 1 → delBarBiCoeff u I J z = f I J z := by
  have hslice (I : Finset ι) : ∃ v : Finset ι → (ι → ℂ) → F, (∀ K, ContDiff ℝ ∞ (v K)) ∧
      (#I = p → ∀ z J, #J = q + 1 → TauCeti.delBarCoeff v J z = (-1 : ℂ) ^ #I • f I J z) := by
    by_cases hI : #I = p
    · obtain ⟨v, hv_sm, hv_eq⟩ := exists_contDiff_delBarCoeff_eq (q := q)
        (f := (-1 : ℂ) ^ #I • f I) (fun J hJ ↦ (hf I J hI hJ).const_smul _) fun z M hM ↦ by
          rw [TauCeti.delBarCoeff_const_smul, ← delBarBiCoeff_def, hclosed z I M hI hM]
      exact ⟨v, hv_sm, fun _ ↦ hv_eq⟩
    · exact ⟨0, fun _ ↦ contDiff_const, fun h ↦ absurd h hI⟩
  choose u hu_sm hu_eq using hslice
  refine ⟨u, hu_sm, fun z I J hI hJ ↦ ?_⟩
  rw [delBarBiCoeff_def, hu_eq I hI z J hJ, smul_smul, ← mul_pow]; simp

end HigherForms

end GlobalDolbeault

/-! ### Solution of Cousin's First (Additive) Problem via `(0, 1)` `\bar{\partial}`-Exactness -/

section CousinFirstProblem
variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Solution of Cousin's first (additive) problem via `(0, 1)` `\bar{\partial}`-exactness.**
On any open set `Ω ⊆ ι → ℂ` where smooth `\bar{\partial}`-closed `F`-valued `(0, 1)`-families admit
smooth `\bar{\partial}`-primitives, every additive Cousin `1`-cocycle `g` on an open cover `U` of
`Ω` splits holomorphically as `h β z - h α z = g α β z` on `U α ∩ U β`. -/
theorem IsAdditiveCousinCocycle.exists_differentiableOn_sub_eq_of_dbar_exact
    {Ω : Set (ι → ℂ)} (hΩ : IsOpen Ω)
    (hdbar : ∀ f : ι → (ι → ℂ) → F, (∀ j, ContDiffOn ℝ ∞ (f j) Ω) →
      (∀ z ∈ Ω, ∀ i j,
        TauCeti.conjWirtingerDeriv (f j) z (Pi.single i 1) =
          TauCeti.conjWirtingerDeriv (f i) z (Pi.single j 1)) →
      ∃ u : (ι → ℂ) → F, ContDiffOn ℝ ∞ u Ω ∧
        ∀ z ∈ Ω, ∀ j, TauCeti.conjWirtingerDeriv u z (Pi.single j 1) = f j z)
    {U : A → Set (ι → ℂ)} (hU_open : ∀ α, IsOpen (U α)) (hU_sub : ∀ α, U α ⊆ Ω)
    (hcover : Ω ⊆ ⋃ α, U α) {g : A → A → (ι → ℂ) → F}
    (hg : IsAdditiveCousinCocycle U g) :
    ∃ h : A → (ι → ℂ) → F, (∀ α, DifferentiableOn ℂ (h α) (U α)) ∧
      ∀ α β, ∀ z ∈ U α ∩ U β, h β z - h α z = g α β z := by
  classical
  let Ωo : Opens (ι → ℂ) := ⟨Ω, hΩ⟩
  have : LocallyCompactSpace Ωo := hΩ.locallyCompactSpace
  let V : A → Set Ωo := fun γ ↦ Subtype.val ⁻¹' U γ
  have hVo (γ : A) : IsOpen (V γ) := (hU_open γ).preimage continuous_subtypeVal
  have hVcov : (univ : Set Ωo) ⊆ ⋃ γ, V γ := fun x _ ↦
    let ⟨γ, hxγ⟩ := mem_iUnion.1 (hcover x.property); mem_iUnion.2 ⟨γ, hxγ⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ι → ℂ)
    (M := Ωo) isClosed_univ V hVo hVcov
  let ρe : A → (ι → ℂ) → ℝ := fun γ ↦ Subtype.val.extend (fun x : Ωo ↦ ρ γ x) 0
  have hρe_smooth (γ : A) {z : ι → ℂ} (hz : z ∈ Ω) : ContDiffAt ℝ ∞ (ρe γ) z :=
    ((ContMDiffMap.contMDiffOn_extend Ωo (ρ γ) 0).contDiffOn).contDiffAt (hΩ.mem_nhds hz)
  have hρe_apply (γ : A) {z : ι → ℂ} (hz : z ∈ Ω) : ρe γ z = ρ γ ⟨z, hz⟩ :=
    Subtype.val_injective.extend_apply _ _ ⟨z, hz⟩
  let s : A → (ι → ℂ) → F := fun α z ↦ ∑ᶠ γ, ρe γ z • g γ α z
  have hs_fin (β : A) {z : ι → ℂ} (hzΩ : z ∈ Ω) :
      s β z = ∑ γ ∈ ρ.finsupport ⟨z, hzΩ⟩, ρ γ ⟨z, hzΩ⟩ • g γ β z := by
    change (∑ᶠ γ, ρe γ z • g γ β z) = _
    rw [finsum_eq_sum_of_support_subset _ fun γ hγ ↦ by
      rw [Finset.mem_coe, ρ.mem_finsupport ⟨z, hzΩ⟩, Function.mem_support]
      exact (hρe_apply γ hzΩ) ▸ left_ne_zero_of_smul hγ]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [hρe_apply γ hzΩ]
  have hs_smooth (α : A) {z₀ : ι → ℂ} (hz₀ : z₀ ∈ U α) : ContDiffAt ℝ ∞ (s α) z₀ := by
    let x₀ : Ωo := ⟨z₀, hU_sub α hz₀⟩
    have heq : s α =ᶠ[𝓝 z₀] fun z ↦ ∑ γ ∈ ρ.fintsupport x₀, ρe γ z • g γ α z := by
      filter_upwards [hΩ.isOpenMap_subtypeVal.image_mem_nhds
        (ρ.eventually_finsupport_subset x₀)] with z hz
      rcases hz with ⟨x, hx, rfl⟩
      refine finsum_eq_sum_of_support_subset _ fun γ hγ ↦ hx ?_
      rw [ρ.mem_finsupport x, Function.mem_support]
      exact (hρe_apply γ x.property) ▸ left_ne_zero_of_smul hγ
    refine (ContDiffAt.sum fun γ hγ ↦ (hρe_smooth γ (hU_sub α hz₀)).smul ?_).congr_of_eventuallyEq
      heq
    have hopen : IsOpen (U γ ∩ U α) := (hU_open γ).inter (hU_open α)
    exact (((hg.differentiableOn γ α).contDiffOn_of_finiteDimensional (n := ∞) hopen).contDiffAt
      (hopen.mem_nhds ⟨hρ γ ((ρ.mem_fintsupport_iff x₀ γ).1 hγ), hz₀⟩)).restrict_scalars ℝ
  have hs_diff {α β : A} {z : ι → ℂ} (hz : z ∈ U α ∩ U β) : s β z - s α z = g α β z := by
    have hzΩ : z ∈ Ω := hU_sub α hz.1
    let x : Ωo := ⟨z, hzΩ⟩
    rw [hs_fin β hzΩ, hs_fin α hzΩ, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun γ hγ ↦ by
      have hzγ := hρ γ (subset_tsupport _ ((ρ.mem_finsupport x).1 hγ))
      rw [← smul_sub, sub_eq_of_eq_add' (hg.cocycle ⟨⟨hzγ, hz.1⟩, hz.2⟩).symm],
      ← Finset.sum_smul, ρ.sum_finsupport x (mem_univ x), one_smul]
  let idx (z : ι → ℂ) (hz : z ∈ Ω) : A := Classical.choose (mem_iUnion.1 (hcover hz))
  let f : ι → (ι → ℂ) → F := fun j z ↦
    if hz : z ∈ Ω then TauCeti.conjWirtingerDeriv (s (idx z hz)) z (Pi.single j 1) else 0
  have hf_eq {α : A} {z : ι → ℂ} (hz : z ∈ U α) (j : ι) :
      f j z = TauCeti.conjWirtingerDeriv (s α) z (Pi.single j 1) := by
    have hzΩ : z ∈ Ω := hU_sub α hz
    simp only [f, hzΩ, dite_true]
    set β := idx z hzΩ
    have hzβ : z ∈ U β := Classical.choose_spec (mem_iUnion.1 (hcover hzΩ))
    have hnhds := ((hU_open α).inter (hU_open β)).mem_nhds ⟨hz, hzβ⟩
    have heq : (fun w ↦ s β w - s α w) =ᶠ[𝓝 z] g α β :=
      eventually_of_mem hnhds fun _ hw ↦ hs_diff hw
    have hzero : TauCeti.conjWirtingerDeriv (s β - s α) z (Pi.single j 1) = 0 := by
      change TauCeti.conjWirtingerDeriv (fun w ↦ s β w - s α w) z (Pi.single j 1) = 0
      rw [heq.conjWirtingerDeriv_eq,
        ((hg.differentiableOn α β).differentiableAt hnhds).conjWirtingerDeriv_eq_zero, zero_apply]
    rwa [TauCeti.conjWirtingerDeriv_sub ((hs_smooth β hzβ).differentiableAt (by simp))
      ((hs_smooth α hz).differentiableAt (by simp)), sub_apply, sub_eq_zero] at hzero
  have hf_smooth (j : ι) : ContDiffOn ℝ ∞ (f j) Ω :=
    contDiffOn_of_locally_contDiffOn fun z hz ↦ by
      obtain ⟨α, hzα⟩ := mem_iUnion.1 (hcover hz)
      have hon : ContDiffOn ℝ ∞
          (fun w ↦ TauCeti.conjWirtingerDeriv (s α) w (Pi.single j 1)) (U α) :=
        fun _ hw ↦ ((hs_smooth α hw).conjWirtingerDeriv_apply (m := ∞) (by simp) _).contDiffWithinAt
      exact ⟨U α, hU_open α, hzα, (hon.congr fun _ hw ↦ hf_eq hw j).mono inter_subset_right⟩
  have hf_closed : ∀ z ∈ Ω, ∀ i j,
      TauCeti.conjWirtingerDeriv (f j) z (Pi.single i 1) =
        TauCeti.conjWirtingerDeriv (f i) z (Pi.single j 1) := fun z hz i j ↦ by
    obtain ⟨α, hzα⟩ := mem_iUnion.1 (hcover hz)
    have hev (k : ι) : f k =ᶠ[𝓝 z] fun w ↦ TauCeti.conjWirtingerDeriv (s α) w (Pi.single k 1) :=
      eventually_of_mem ((hU_open α).mem_nhds hzα) fun _ hw ↦ hf_eq hw k
    rw [(hev j).conjWirtingerDeriv_eq, (hev i).conjWirtingerDeriv_eq]
    exact TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_comm
      ((hs_smooth α hzα).of_le (by simp)) (Pi.single j 1) (Pi.single i 1)
  obtain ⟨u, hu_smooth, hu_eq⟩ := hdbar f hf_smooth hf_closed
  refine ⟨fun α ↦ s α - u, fun α z hz ↦ ?_, fun α β z hz ↦ ?_⟩
  · have hs_d := (hs_smooth α hz).differentiableAt (by simp)
    have hu_d := (hu_smooth.contDiffAt (hΩ.mem_nhds (hU_sub α hz))).differentiableAt (by simp)
    refine (differentiableAt_of_conjWirtingerDeriv_single_eq_zero (hs_d.sub hu_d)
      fun j ↦ ?_).differentiableWithinAt
    rw [TauCeti.conjWirtingerDeriv_sub hs_d hu_d, sub_apply, ← hf_eq hz j,
      hu_eq z (hU_sub α hz) j, sub_self]
  · simp only [Pi.sub_apply]; rw [sub_sub_sub_cancel_right, hs_diff hz]

end CousinFirstProblem

section CousinPolydisc
variable {ι A : Type*} [Finite ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [CompleteSpace F]

/-- **Additive Cousin splitting on extended open polydiscs.** Every additive Cousin `1`-cocycle
valued in a complex Banach space `F` on an open cover `U : A → Set (ι → ℂ)` of an extended open
polydisc `∏_i eball (c i) (R i)` splits holomorphically. -/
theorem IsAdditiveCousinCocycle.exists_differentiableOn_sub_eq_of_eball_pi
    {c : ι → ℂ} {R : ι → ℝ≥0∞} {U : A → Set (ι → ℂ)}
    (hU_open : ∀ α, IsOpen (U α))
    (hU_sub : ∀ α, U α ⊆ univ.pi fun i ↦ eball (c i) (R i))
    (hcover : (univ.pi fun i ↦ eball (c i) (R i)) ⊆ ⋃ α, U α)
    {g : A → A → (ι → ℂ) → F} (hg : IsAdditiveCousinCocycle U g) :
    ∃ h : A → (ι → ℂ) → F, (∀ α, DifferentiableOn ℂ (h α) (U α)) ∧
      ∀ α β, ∀ z ∈ U α ∩ U β, h β z - h α z = g α β z := by
  classical
  cases nonempty_fintype ι
  exact hg.exists_differentiableOn_sub_eq_of_dbar_exact
    (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_eball)
    (fun _ hf hcl ↦ exists_contDiffOn_conjWirtingerDeriv_eq_of_eball_pi hf hcl)
    hU_open hU_sub hcover

/-- **Additive Cousin splitting on `ι → ℂ`.** Every additive Cousin `1`-cocycle valued in a complex
Banach space `F` on an open cover `U : A → Set (ι → ℂ)` of `Set.univ` splits holomorphically. -/
theorem IsAdditiveCousinCocycle.exists_differentiableOn_sub_eq_univ
    {U : A → Set (ι → ℂ)} (hU_open : ∀ α, IsOpen (U α))
    (hcover : (univ : Set (ι → ℂ)) ⊆ ⋃ α, U α)
    {g : A → A → (ι → ℂ) → F} (hg : IsAdditiveCousinCocycle U g) :
    ∃ h : A → (ι → ℂ) → F, (∀ α, DifferentiableOn ℂ (h α) (U α)) ∧
      ∀ α β, ∀ z ∈ U α ∩ U β, h β z - h α z = g α β z := by
  have huniv : (univ.pi fun _ : ι ↦ eball (0 : ℂ) (⊤ : ℝ≥0∞)) = univ := by ext z; simp
  exact hg.exists_differentiableOn_sub_eq_of_eball_pi (c := 0) (R := fun _ ↦ ⊤) hU_open
    (fun α ↦ huniv.symm ▸ subset_univ (U α)) (huniv.symm ▸ hcover)

/-- **Global principal-part gluing on extended open polydiscs (Cousin's first problem).**
Given an open cover `U : A → Set (ι → ℂ)` of `∏_i eball (c i) (R i)` and local principal parts
`m : A → (ι → ℂ) → F` whose pairwise differences `m α - m β` are complex differentiable on
`U α ∩ U β`, there exists a global map `M : (ι → ℂ) → F` such that `z ↦ M z - m α z` is complex
differentiable on `U α` for every `α : A`. -/
theorem exists_differentiableOn_sub_principalPart_of_eball_pi {c : ι → ℂ} {R : ι → ℝ≥0∞}
    {U : A → Set (ι → ℂ)} (hU_open : ∀ α, IsOpen (U α))
    (hU_sub : ∀ α, U α ⊆ univ.pi fun i ↦ eball (c i) (R i))
    (hcover : (univ.pi fun i ↦ eball (c i) (R i)) ⊆ ⋃ α, U α) {m : A → (ι → ℂ) → F}
    (hm : ∀ α β, DifferentiableOn ℂ (m α - m β) (U α ∩ U β)) :
    ∃ M : (ι → ℂ) → F, ∀ α, DifferentiableOn ℂ (fun z ↦ M z - m α z) (U α) := by
  obtain ⟨h, hh_hol, hh_sub⟩ :=
    (isAdditiveCousinCocycle_of_principalParts hm).exists_differentiableOn_sub_eq_of_eball_pi
      hU_open hU_sub hcover
  classical
  let idx (z : ι → ℂ) (hz : z ∈ univ.pi fun i ↦ eball (c i) (R i)) :=
    Classical.choose (mem_iUnion.1 (hcover hz))
  refine ⟨fun z ↦ if hz : z ∈ univ.pi (fun i ↦ eball (c i) (R i)) then
      m (idx z hz) z + h (idx z hz) z else 0, fun α ↦ (hh_hol α).congr fun z hz ↦ ?_⟩
  have hzΩ := hU_sub α hz
  simp only [hzΩ, dite_true]
  set β := idx z hzΩ
  have heq : h β z - h α z = m α z - m β z :=
    hh_sub α β z ⟨hz, Classical.choose_spec (mem_iUnion.1 (hcover hzΩ))⟩
  calc m β z + h β z - m α z = m β z + (h β z - h α z) + h α z - m α z := by abel
    _ = m β z + (m α z - m β z) + h α z - m α z := by rw [heq]
    _ = h α z := by abel

end CousinPolydisc

end Complex
