module

public import PaperLib.Analysis.FixedPoint.Demiclosedness

import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Browder's Demiclosedness Principle, Opial Convergence, and Smooth Weak Iteration

Compatibility interface under `NormedSpace` delegating weak cluster points, Browder's
demiclosedness principle, Opial convergence, and smooth weak iteration to the canonical
development in `PaperLib.Analysis.FixedPoint.Demiclosedness`, all under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

`NormedSpace.IsDemiclosedAtOn` / `NormedSpace.IsDemiclosedOn` provide the weaker hypothesis-form
variant (`x ∈ C` assumed in the antecedent rather than proved in the conclusion), while
`NormedSpace.IsWeakSeqClusterPt` aliases `_root_.IsWeakSeqClusterPt`.

## Main declarations

- `NormedSpace.IsDemiclosedAtOn`, `NormedSpace.IsDemiclosedOn`,
  `NormedSpace.IsWeakSeqClusterPt`, `NormedSpace.exists_isWeakSeqClusterPt_of_isBounded`,
  `NormedSpace.tendsto_toWeakSpace_of_isBounded_of_forall_isWeakSeqClusterPt_eq`
- `NormedSpace.isDemiclosedOn_id_sub_of_isNonexpansiveOn`,
  `NormedSpace.isDemiclosedOn_univ_id_sub_of_lipschitzWith`,
  `NormedSpace.exists_mem_fixedPointsOn_isWeakSeqClusterPt_of_isBounded`
- `NormedSpace.limsup_norm_sub_lt_of_tendsto_toWeakSpace`,
  `NormedSpace.existsUnique_mem_and_tendsto_toWeakSpace_of_isFejerMonotone_of_hasOpial`,
  `NormedSpace.existsUnique_fixedPoint_tendsto_toWeakSpace_of_hasOpial`
- `NormedSpace.exists_tendsto_fderiv_norm_sub_of_lipschitzWith`,
  `NormedSpace.existsUnique_fixedPoint_tendsto_toWeakSpace_of_differentiableAt_norm`

## References

- Felix E. Browder, *Nonexpansive Nonlinear Operators in a Banach Space*, Proc. Natl. Acad. Sci.
  54 (1965), 1041–1044. DOI: `10.1073/pnas.54.4.1041`.
- Zdzisław Opial, *Weak convergence of the sequence of successive approximations for nonexpansive
  mappings*, Bull. Amer. Math. Soc. 73 (1967), 591–597. DOI: `10.1090/s0002-9904-1967-11761-0`.
- Simeon Reich, *Weak convergence theorems for nonexpansive mappings in Banach spaces*, J. Math.
  Anal. Appl. 67 (1979), 274–276. DOI: `10.1016/0022-247x(79)90024-6`.
- Kazimierz Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge Univ. Press,
  1990. DOI: `10.1017/cbo9780511526152`.
- Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., Springer, 2017. DOI: `10.1007/978-3-319-48311-5`.
* Arian Bërdëllima, Gabriele Steidl, *On $α$-Firmly Nonexpansive Operators in $r$-Uniformly
  Convex Spaces*, arXiv:2104.05304 (2021) (source licensed under CC BY 4.0).
-/

open Bornology Filter Function Metric Set
open scoped Topology

public section

namespace NormedSpace

section DemiclosedAndWeakCluster

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sequential weak demiclosedness (hypothesis-form compatibility predicate) of `R : E → E` on
`C ⊆ E` at `y ∈ E`: every sequence `u n ∈ C` converging weakly to `x ∈ C` with `R (u n) → y`
satisfies `R x = y`. Prefer `_root_.IsDemiclosedAtOn` for the canonical predicate. -/
@[expose] def IsDemiclosedAtOn (C : Set E) (R : E → E) (y : E) : Prop :=
  ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, u n ∈ C) → x ∈ C →
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
    Tendsto (fun n ↦ R (u n)) atTop (𝓝 y) → R x = y

/-- Definitional equality for `NormedSpace.IsDemiclosedAtOn`. -/
theorem isDemiclosedAtOn_def (C : Set E) (R : E → E) (y : E) :
    IsDemiclosedAtOn C R y = (∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, u n ∈ C) → x ∈ C →
      Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
      Tendsto (fun n ↦ R (u n)) atTop (𝓝 y) → R x = y) := rfl

/-- Unfolding equivalence for `NormedSpace.IsDemiclosedAtOn`. -/
@[simp, grind =] theorem isDemiclosedAtOn_iff {C : Set E} {R : E → E} {y : E} :
    IsDemiclosedAtOn C R y ↔ ∀ ⦃u : ℕ → E⦄ ⦃x : E⦄, (∀ n, u n ∈ C) → x ∈ C →
      Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) →
      Tendsto (fun n ↦ R (u n)) atTop (𝓝 y) → R x = y := Iff.rfl

/-- Sequential weak demiclosedness (hypothesis-form compatibility predicate) of `R : E → E` on
`C ⊆ E` at every `y ∈ E`. Prefer `_root_.IsDemiclosedOn` for the canonical predicate. -/
@[expose] def IsDemiclosedOn (C : Set E) (R : E → E) : Prop := ∀ y : E, IsDemiclosedAtOn C R y

/-- Definitional equality for `NormedSpace.IsDemiclosedOn`. -/
theorem isDemiclosedOn_def (C : Set E) (R : E → E) :
    IsDemiclosedOn C R = ∀ y : E, IsDemiclosedAtOn C R y := rfl

/-- Unfolding equivalence for `NormedSpace.IsDemiclosedOn`. -/
@[simp, grind =] theorem isDemiclosedOn_iff {C : Set E} {R : E → E} :
    IsDemiclosedOn C R ↔ ∀ y : E, IsDemiclosedAtOn C R y := Iff.rfl

/-- Shift invariance of `NormedSpace.IsDemiclosedAtOn`: `R` is demiclosed on `C` at `y` iff
`z ↦ R z - y` is demiclosed on `C` at `0`. -/
theorem isDemiclosedAtOn_iff_sub_const {C : Set E} {R : E → E} {y : E} :
    IsDemiclosedAtOn C R y ↔ IsDemiclosedAtOn C (fun z ↦ R z - y) 0 :=
  ⟨fun h _ _ huC hxC hu_weak hsub ↦
      sub_eq_zero.mpr (h huC hxC hu_weak (by simpa using hsub.add_const y)),
    fun h _ _ huC hxC hu_weak hR ↦
      sub_eq_zero.mp (h huC hxC hu_weak (by simpa using hR.sub_const y))⟩

/-- Reduction of demiclosedness of `I - T` at `y` to demiclosedness of `I - (T + y)` at `0`. -/
theorem isDemiclosedAtOn_id_sub_iff {C : Set E} {T : E → E} {y : E} :
    IsDemiclosedAtOn C (fun z ↦ z - T z) y ↔ IsDemiclosedAtOn C (fun z ↦ z - (T z + y)) 0 := by
  rw [isDemiclosedAtOn_iff_sub_const]; simp only [sub_sub]

/-- Subset monotonicity of `NormedSpace.IsDemiclosedAtOn`. -/
theorem IsDemiclosedAtOn.mono {C' C : Set E} (hsub : C' ⊆ C) {R : E → E} {y : E}
    (h : IsDemiclosedAtOn C R y) : IsDemiclosedAtOn C' R y :=
  fun _ _ hu hx hu_weak hR ↦ h (fun n ↦ hsub (hu n)) (hsub hx) hu_weak hR

/-- Subset monotonicity of `NormedSpace.IsDemiclosedOn`. -/
theorem IsDemiclosedOn.mono {C' C : Set E} (hsub : C' ⊆ C) {R : E → E}
    (h : IsDemiclosedOn C R) : IsDemiclosedOn C' R := fun y ↦ (h y).mono hsub

/-- If `I - T` is demiclosed on `C` at `0`, any `u n ∈ C` with `u n ⇀ x ∈ C` and
`‖u n - T (u n)‖ → 0` satisfies `x ∈ fixedPointsOn C T`. -/
theorem IsDemiclosedAtOn.mem_fixedPointsOn_of_tendsto_weak {C : Set E} {T : E → E}
    (h : IsDemiclosedAtOn C (fun z ↦ z - T z) 0) {u : ℕ → E} {x : E} (huC : ∀ n, u n ∈ C)
    (hxC : x ∈ C) (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hres : Tendsto (fun n ↦ ‖u n - T (u n)‖) atTop (𝓝 0)) : x ∈ fixedPointsOn C T :=
  mem_fixedPointsOn_iff.mpr ⟨hxC, (sub_eq_zero.mp
    (h huC hxC hu_weak (tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa)))).symm⟩

/-- Specialization of `NormedSpace.IsDemiclosedOn` for `I - T` to subset fixed-point membership. -/
theorem IsDemiclosedOn.mem_fixedPointsOn_of_tendsto_weak {C : Set E} {T : E → E}
    (h : IsDemiclosedOn C (fun z ↦ z - T z)) {u : ℕ → E} {x : E} (huC : ∀ n, u n ∈ C) (hxC : x ∈ C)
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hres : Tendsto (fun n ↦ ‖u n - T (u n)‖) atTop (𝓝 0)) : x ∈ fixedPointsOn C T :=
  (h 0).mem_fixedPointsOn_of_tendsto_weak huC hxC hu_weak hres

/-- A point `x ∈ E` is a sequential weak cluster point of `(u n)` if some strictly increasing
subsequence `(u (φ k))` converges weakly to `x`. -/
@[expose] def IsWeakSeqClusterPt (u : ℕ → E) (x : E) : Prop :=
  _root_.IsWeakSeqClusterPt u x

/-- Definitional equality for `NormedSpace.IsWeakSeqClusterPt`. -/
theorem isWeakSeqClusterPt_def (u : ℕ → E) (x : E) :
    IsWeakSeqClusterPt u x = (∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E x))) := rfl

/-- Unfolding equivalence for `NormedSpace.IsWeakSeqClusterPt`. -/
@[simp, grind =] theorem isWeakSeqClusterPt_iff {u : ℕ → E} {x : E} :
    IsWeakSeqClusterPt u x ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (u (φ k))) atTop (𝓝 (toWeakSpace ℝ E x)) := Iff.rfl

/-- Every weak limit of a sequence is a sequential weak cluster point of that sequence. -/
theorem isWeakSeqClusterPt_of_tendsto_toWeakSpace {u : ℕ → E} {x : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) :
    IsWeakSeqClusterPt u x :=
  _root_.isWeakSeqClusterPt_of_tendsto_toWeakSpace hu

/-- Sequential weak cluster points of a subsequence of `u` are cluster points of `u`. -/
theorem IsWeakSeqClusterPt.of_subseq {u : ℕ → E} {ν : ℕ → ℕ} (hν : StrictMono ν) {x : E}
    (hx : IsWeakSeqClusterPt (fun k ↦ u (ν k)) x) : IsWeakSeqClusterPt u x :=
  _root_.IsWeakSeqClusterPt.of_subseq hν hx

/-- Mazur weak-closedness: every sequential weak cluster point of `u n ∈ C` lies in a norm-closed
convex set `C ⊆ E`. -/
theorem IsWeakSeqClusterPt.mem_of_isClosed_of_convex {C : Set E} (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {u : ℕ → E} (huC : ∀ n, u n ∈ C) {x : E}
    (hx : IsWeakSeqClusterPt u x) : x ∈ C :=
  _root_.IsWeakSeqClusterPt.mem_of_isClosed_of_convex hCcl hCconv huC hx

/-- Every norm-bounded sequence in a reflexive real normed space admits a weak cluster point. -/
theorem exists_isWeakSeqClusterPt_of_surjective_inclusionInDoubleDual
    (hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) {u : ℕ → E}
    (hbdd : IsBounded (range u)) : ∃ x : E, IsWeakSeqClusterPt u x :=
  _root_.exists_isWeakSeqClusterPt_of_surjective_inclusionInDoubleDual hrefl hbdd

/-- In a reflexive real normed space, a norm-bounded sequence `(u n)` whose sequential weak cluster
points all equal `x` converges weakly to `x`. -/
theorem tendsto_toWeakSpace_of_surjective_inclusionInDoubleDual
    (hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ E)) {u : ℕ → E}
    (hbdd : IsBounded (range u)) {x : E} (huniq : ∀ y : E, IsWeakSeqClusterPt u y → y = x) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) :=
  _root_.tendsto_toWeakSpace_of_surjective_inclusionInDoubleDual hrefl hbdd huniq

/-- Every norm-bounded sequence in a uniformly convex Banach space admits a weak cluster point. -/
theorem exists_isWeakSeqClusterPt_of_isBounded [UniformConvexSpace E] [CompleteSpace E]
    {u : ℕ → E} (hbdd : IsBounded (range u)) : ∃ x : E, IsWeakSeqClusterPt u x :=
  _root_.exists_isWeakSeqClusterPt_of_isBounded hbdd

/-- In a uniformly convex real Banach space, a norm-bounded sequence `(u n)` whose sequential weak
cluster points all equal `x` converges weakly to `x`. -/
theorem tendsto_toWeakSpace_of_isBounded_of_forall_isWeakSeqClusterPt_eq
    [UniformConvexSpace E] [CompleteSpace E] {u : ℕ → E} (hbdd : IsBounded (range u)) {x : E}
    (huniq : ∀ y : E, IsWeakSeqClusterPt u y → y = x) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) :=
  _root_.tendsto_toWeakSpace_of_isBounded_of_forall_isWeakSeqClusterPt_eq hbdd huniq

end DemiclosedAndWeakCluster

section DemiclosedAndClusterWitnesses

/-- Positive anchor for `NormedSpace.IsDemiclosedOn`: `x ↦ 2 * x` is demiclosed on
`[-1, 1] ⊆ ℝ`. -/
theorem isDemiclosedOn_two_mul_Icc :
    IsDemiclosedOn (Icc (-1 : ℝ) 1) (fun x : ℝ ↦ 2 * x) :=
  fun y _ _ huC _ hu hR ↦ (_root_.isDemiclosedOn_two_mul_Icc y huC hu hR).2

/-- Negative anchor for `NormedSpace.IsDemiclosedAtOn`: `R₀(0) = 1`, `R₀(x) = 0` (`x ≠ 0`) is not
demiclosed on `[-1, 1] ⊆ ℝ` at `0`. -/
theorem not_isDemiclosedAtOn_zeroIndicator_Icc :
    ¬ IsDemiclosedAtOn (Icc (-1 : ℝ) 1) (fun x : ℝ ↦ if x = 0 then (1 : ℝ) else 0) 0 := by
  intro h
  set u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have huC : ∀ n, u n ∈ Icc (-1 : ℝ) 1 := fun n ↦
    ⟨by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity],
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  have hne : ∀ n, u n ≠ 0 := fun n ↦ one_div_ne_zero (by positivity)
  have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ ℝ (u n)) atTop (𝓝 (toWeakSpace ℝ ℝ 0)) :=
    ((toWeakSpaceCLM ℝ ℝ).continuous.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have h01 := h huC ⟨by norm_num, by norm_num⟩ hu_weak (by simp [hne])
  norm_num at h01

/-- Separating anchors for `NormedSpace.IsWeakSeqClusterPt` on `((-1)^n)` in `ℝ`:
`1` and `-1` are sequential weak cluster points whereas `0` is not. -/
theorem isWeakSeqClusterPt_neg_one_pow :
    IsWeakSeqClusterPt (fun n : ℕ ↦ (-1 : ℝ) ^ n) 1 ∧
      IsWeakSeqClusterPt (fun n : ℕ ↦ (-1 : ℝ) ^ n) (-1) ∧
      ¬ IsWeakSeqClusterPt (fun n : ℕ ↦ (-1 : ℝ) ^ n) 0 :=
  _root_.isWeakSeqClusterPt_neg_one_pow

end DemiclosedAndClusterWitnesses

section BrowderDemiclosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]

/-- **Browder's Demiclosedness Principle**: in a uniformly convex real normed space `E`, for every
convex subset `C ⊆ E` and every map `T : E → E` nonexpansive on `C`, the displacement
operator `I - T : z ↦ z - T z` is sequentially weakly demiclosed on `C`. -/
theorem isDemiclosedOn_id_sub_of_isNonexpansiveOn {C : Set E} (hC : Convex ℝ C) {T : E → E}
    (hT : IsNonexpansiveOn C T) : IsDemiclosedOn C (fun z ↦ z - T z) :=
  fun _ _ _ huC hxC hu_weak hres ↦ hT.sub_eq_of_tendsto_toWeakSpace hC huC hxC hu_weak hres

/-- Closed-convex Browder demiclosedness: if `C ⊆ E` is norm-closed and convex and `T` is
nonexpansive on `C`, then `u n ∈ C`, `u n ⇀ x`, and `u n - T (u n) → y` imply
`x ∈ C` and `x - T x = y`. -/
theorem mem_and_sub_eq_of_tendsto_toWeakSpace_of_isNonexpansiveOn {C : Set E} (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {T : E → E} (hT : IsNonexpansiveOn C T) {u : ℕ → E} (huC : ∀ n, u n ∈ C)
    {x y : E} (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)))
    (hres : Tendsto (fun n ↦ u n - T (u n)) atTop (𝓝 y)) : x ∈ C ∧ x - T x = y :=
  hT.isDemiclosedOn_sub hCcl hCconv y huC hu_weak hres

/-- Bounded-closed-convex approximate-fixed-point theorem in a uniformly convex Banach space: every
sequence `u n ∈ C` with `u n - T (u n) → 0` admits a weak cluster point in `fixedPointsOn C T`. -/
theorem exists_mem_fixedPointsOn_isWeakSeqClusterPt_of_isBounded
    [CompleteSpace E] {C : Set E} (hCbdd : IsBounded C) (hCcl : IsClosed C) (hCconv : Convex ℝ C)
    {T : E → E} (hT : IsNonexpansiveOn C T) {u : ℕ → E} (huC : ∀ n, u n ∈ C)
    (hres : Tendsto (fun n ↦ u n - T (u n)) atTop (𝓝 0)) :
    ∃ x ∈ fixedPointsOn C T, IsWeakSeqClusterPt u x :=
  _root_.exists_mem_fixedPointsOn_isWeakSeqClusterPt_of_isBounded hCbdd hCcl hCconv hT huC hres

/-- Global Browder demiclosedness: if `T : E → E` is `1`-Lipschitz on a uniformly convex real
normed space `E`, then `I - T` is sequentially weakly demiclosed on `E`. -/
theorem isDemiclosedOn_univ_id_sub_of_lipschitzWith {T : E → E} (hT : LipschitzWith 1 T) :
    IsDemiclosedOn (univ : Set E) (fun z ↦ z - T z) :=
  fun y _ _ huC _ hu_weak hres ↦
    (_root_.isDemiclosedOn_univ_sub_of_lipschitzWith hT y huC hu_weak hres).2

/-- In a uniformly convex real normed space `E`, if `T : E → E` is `1`-Lipschitz and
`‖T^[n + 1] x₀ - T^[n] x₀‖ → 0`, every sequential weak cluster point of `(T^[n] x₀)` lies in
`Function.fixedPoints T`. -/
theorem isWeakSeqClusterPt_mem_fixedPoints_of_lipschitzWith {T : E → E} (hT : LipschitzWith 1 T)
    {x₀ : E} (hreg : Tendsto (fun n ↦ ‖T^[n + 1] x₀ - T^[n] x₀‖) atTop (𝓝 0)) :
    ∀ x_star : E, IsWeakSeqClusterPt (fun n ↦ T^[n] x₀) x_star →
      x_star ∈ Function.fixedPoints T :=
  _root_.isWeakSeqClusterPt_mem_fixedPoints_of_lipschitzWith hT hreg

end BrowderDemiclosed

section OpialConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.HasOpial ℝ E]

/-- Strict `limsup` Opial inequality: in a real normed space with Opial's property, if `u n`
converges weakly to `x` and `y ≠ x`, then
`limsup (fun n ↦ ‖u n - x‖) atTop < limsup (fun n ↦ ‖u n - y‖) atTop`. -/
theorem limsup_norm_sub_lt_of_tendsto_toWeakSpace {u : ℕ → E} {x y : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x))) (hy : y ≠ x) :
    limsup (fun n ↦ ‖u n - x‖) atTop < limsup (fun n ↦ ‖u n - y‖) atTop :=
  _root_.limsup_norm_sub_lt_of_tendsto_toWeakSpace hu hy

/-- Opial demiclosedness: in any real normed space satisfying Opial's property, if `T` is
nonexpansive on `C ⊆ E`, then `I - T` is sequentially weakly demiclosed on `C`. -/
theorem isDemiclosedOn_id_sub_of_hasOpial {C : Set E} {T : E → E}
    (hT : IsNonexpansiveOn C T) : IsDemiclosedOn C (fun z ↦ z - T z) :=
  fun _ _ _ huC hxC hu_weak hres ↦
    hT.sub_eq_of_tendsto_toWeakSpace_of_hasOpial huC hxC hu_weak hres

/-- Weak cluster-point uniqueness in `S` for Fejér monotone sequences under Opial's property. -/
theorem eq_of_isWeakSeqClusterPt_of_isFejerMonotone_of_hasOpial {S : Set E} {u : ℕ → E}
    (hu : Metric.IsFejerMonotone S u) {x y : E} (hxS : x ∈ S) (hyS : y ∈ S)
    (hx : IsWeakSeqClusterPt u x) (hy : IsWeakSeqClusterPt u y) : x = y :=
  _root_.eq_of_isWeakSeqClusterPt_of_isFejerMonotone_of_hasOpial hu hxS hyS hx hy

/-- Fejér-monotone weak convergence in uniformly convex Banach spaces with Opial's property: if
`S.Nonempty`, `(u n)` is Fejér monotone with respect to `S`, and every sequential weak cluster
point of `(u n)` lies in `S`, then `(u n)` converges weakly to a unique point of `S`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_isFejerMonotone_of_hasOpial
    [UniformConvexSpace E] [CompleteSpace E] {S : Set E} {u : ℕ → E} (hS : S.Nonempty)
    (hu : Metric.IsFejerMonotone S u) (hcluster : ∀ x : E, IsWeakSeqClusterPt u x → x ∈ S) :
    ∃! x : E, x ∈ S ∧ Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) :=
  _root_.existsUnique_mem_and_tendsto_toWeakSpace_of_isFejerMonotone_of_hasOpial hS hu hcluster

/-- **Opial's Fixed-Point Theorem**: in a uniformly convex real Banach space `E` with Opial's
property, if `T : E → E` is `1`-Lipschitz with `(Function.fixedPoints T).Nonempty` and
`‖T^[n + 1] x₀ - T^[n] x₀‖ → 0`, `(T^[n] x₀)` converges weakly to a unique fixed point. -/
theorem existsUnique_fixedPoint_tendsto_toWeakSpace_of_hasOpial
    [UniformConvexSpace E] [CompleteSpace E] {T : E → E} (hT : LipschitzWith 1 T)
    (hFix : (Function.fixedPoints T).Nonempty) {x₀ : E}
    (hreg : Tendsto (fun n ↦ ‖T^[n + 1] x₀ - T^[n] x₀‖) atTop (𝓝 0)) :
    ∃! x_star : E, x_star ∈ Function.fixedPoints T ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ E x_star)) :=
  _root_.existsUnique_fixedPoint_tendsto_toWeakSpace_of_hasOpial hT hFix hreg

end OpialConvergence

section SmoothWeakIteration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E]

/-- In a uniformly convex real Banach space `E`, if `T : E → E` is `1`-Lipschitz with
`(Function.fixedPoints T).Nonempty` and `‖T^[n + 1] x₀ - T^[n] x₀‖ → 0`, then `(T^[n] x₀)`
admits a sequential weak cluster point and every sequential weak cluster point lies in
`Function.fixedPoints T`. -/
theorem exists_isWeakSeqClusterPt_and_forall_mem_fixedPoints [CompleteSpace E] {T : E → E}
    (hT : LipschitzWith 1 T) (hFix : (Function.fixedPoints T).Nonempty) {x₀ : E}
    (hreg : Tendsto (fun n ↦ ‖T^[n + 1] x₀ - T^[n] x₀‖) atTop (𝓝 0)) :
    (∃ x_star : E, IsWeakSeqClusterPt (fun n ↦ T^[n] x₀) x_star) ∧
      ∀ x_star : E, IsWeakSeqClusterPt (fun n ↦ T^[n] x₀) x_star →
        x_star ∈ Function.fixedPoints T :=
  _root_.exists_isWeakSeqClusterPt_and_forall_mem_fixedPoints hT hFix hreg

/-- **Tan--Xu Directional Derivative Limit Lemma**: in a uniformly convex real normed space `E`, if
`T : E → E` is `1`-Lipschitz, `u, v ∈ Function.fixedPoints T`, and `w ↦ ‖w‖` is Fréchet
differentiable at `u - v`, then `fderiv ℝ (fun w ↦ ‖w‖) (u - v) (T^[n] x₀ - v)` converges in `ℝ`
as `n → ∞`. -/
theorem exists_tendsto_fderiv_norm_sub_of_lipschitzWith {T : E → E} (hT : LipschitzWith 1 T)
    {u v : E} (hu : u ∈ Function.fixedPoints T) (hv : v ∈ Function.fixedPoints T)
    (hdiff : DifferentiableAt ℝ (fun w : E ↦ ‖w‖) (u - v)) (x₀ : E) :
    ∃ L : ℝ, Tendsto (fun n ↦ fderiv ℝ (fun w : E ↦ ‖w‖) (u - v) (T^[n] x₀ - v)) atTop (𝓝 L) :=
  _root_.exists_tendsto_fderiv_norm_sub_of_lipschitzWith hT hu hv hdiff x₀

/-- **Smooth Weak Iteration Theorem** (Reich--Tan--Xu): in a uniformly convex real Banach space `E`
whose norm `w ↦ ‖w‖` is Fréchet differentiable at every `z ≠ 0`, if `T : E → E` is `1`-Lipschitz
with `(Function.fixedPoints T).Nonempty` and `‖T^[n + 1] x₀ - T^[n] x₀‖ → 0`, then `(T^[n] x₀)`
converges weakly to a unique fixed point `x_star ∈ Function.fixedPoints T`. -/
theorem existsUnique_fixedPoint_tendsto_toWeakSpace_of_differentiableAt_norm
    [CompleteSpace E] (hdiff : ∀ z : E, z ≠ 0 → DifferentiableAt ℝ (fun w : E ↦ ‖w‖) z)
    {T : E → E} (hT : LipschitzWith 1 T) (hFix : (Function.fixedPoints T).Nonempty) {x₀ : E}
    (hreg : Tendsto (fun n ↦ ‖T^[n + 1] x₀ - T^[n] x₀‖) atTop (𝓝 0)) :
    ∃! x_star : E, x_star ∈ Function.fixedPoints T ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E (T^[n] x₀)) atTop (𝓝 (toWeakSpace ℝ E x_star)) :=
  _root_.existsUnique_fixedPoint_tendsto_toWeakSpace_of_differentiableAt_norm hdiff hT hFix hreg

end SmoothWeakIteration

section SmoothWitnesses

/-- The norm `w ↦ ‖w‖` on `ℝ` is Fréchet differentiable at every `z ≠ 0`. -/
theorem differentiableAt_norm_real (z : ℝ) (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun w : ℝ ↦ ‖w‖) z :=
  _root_.differentiableAt_norm_real z hz

/-- Non-vacuity witness on `ℝ`: `T = (1 / 2) • id` is `1`-Lipschitz, non-identity (`T 1 ≠ 1`),
and asymptotically regular with iterates converging weakly to `0 ∈ Function.fixedPoints T`. -/
theorem existsUnique_fixedPoint_tendsto_toWeakSpace_half_smul_id (x₀ : ℝ) :
    ((1 / 2 : ℝ) • (id : ℝ → ℝ)) 1 ≠ 1 ∧
      ∃! x_star : ℝ, x_star ∈ Function.fixedPoints ((1 / 2 : ℝ) • (id : ℝ → ℝ)) ∧
        Tendsto (fun n ↦ toWeakSpace ℝ ℝ (((1 / 2 : ℝ) • (id : ℝ → ℝ))^[n] x₀))
          atTop (𝓝 (toWeakSpace ℝ ℝ x_star)) :=
  _root_.existsUnique_fixedPoint_tendsto_toWeakSpace_half_smul_id x₀

/-- Sharpness of asymptotic regularity on `ℝ`: `-id` is `1`-Lipschitz with
`(Function.fixedPoints (-id)).Nonempty`, yet `((-id)^[n] 1)` has sequential weak cluster point
`1 ∉ Function.fixedPoints (-id)` and admits no weak limit. -/
theorem sharpness_neg_id_one :
    LipschitzWith 1 (-(id : ℝ → ℝ)) ∧ (Function.fixedPoints (-(id : ℝ → ℝ))).Nonempty ∧
      IsWeakSeqClusterPt (fun n ↦ (-(id : ℝ → ℝ))^[n] (1 : ℝ)) 1 ∧
      (1 : ℝ) ∉ Function.fixedPoints (-(id : ℝ → ℝ)) ∧
      ¬ ∃ x_star : ℝ, Tendsto (fun n ↦ toWeakSpace ℝ ℝ ((-(id : ℝ → ℝ))^[n] (1 : ℝ)))
          atTop (𝓝 (toWeakSpace ℝ ℝ x_star)) :=
  _root_.sharpness_neg_id_one

end SmoothWitnesses

end NormedSpace

end
