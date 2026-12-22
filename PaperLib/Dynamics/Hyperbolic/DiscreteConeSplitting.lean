/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import PaperLib.Dynamics.Hyperbolic.NonautonomousGreen

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Alekseev's Discrete Bi-Infinite Cone-Field Splitting Theorem

This module formalizes Alekseev's discrete bi-infinite cone-field splitting criterion for a
bi-infinite cocycle of continuous linear automorphisms `T : ℤ → (V ≃L[ℝ] V)` relative to a
reference splitting equivalence `Φ : (Es × Eu) ≃L[ℝ] V` into finite-dimensional real normed spaces
`Es` and `Eu` (while allowing `V` to carry any compatible real normed space structure). All results
are proved under standard Lean axioms.

## Main definitions

* `Dynamics.HasDiscreteConeField`: forward invariance and uniform expansion of the `α`-unstable
  cone and backward invariance and uniform expansion of the `β`-stable cone (`0 < α, β < 1`,
  `1 < μ`).
* `Dynamics.IsHyperbolicSubspaceSplitting`: bi-infinite `T`-invariant complementary submodule
  splitting `V = Eu i ⊕ Es i` with exponential contraction rate `μ ^ (-n)` and uniform angular
  separation `δ > 0`.
* `Dynamics.coneGraphCLM`, `Dynamics.coneGraphSubmodule`: graph embedding `y ↦ Φ (L y, y)` and its
  range submodule in `V`.
* `Dynamics.discreteConeUnstableLimit`, `Dynamics.discreteConeUnstable`,
  `Dynamics.discreteConeStable`, `Dynamics.discreteConeSep`: canonical invariant unstable and
  stable subspace families constructed via graph transforms and time-reversal duality, together
  with the explicit uniform separation constant.
* `Dynamics.shearHyperbolicCLE`: nonautonomous shear-perturbed hyperbolic cocycle on `ℝ × ℝ`.

## Main results

* `Dynamics.exists_unstableLimitSlope`, `Dynamics.discreteConeUnstable_spec`,
  `Dynamics.HasDiscreteConeField.timeReverse`, `Dynamics.discreteConeStable_spec`: compactness
  extraction of the invariant unstable and stable subspace families with `finrank` preservation and
  exponential contraction.
* `Dynamics.isHyperbolicSubspaceSplitting_discreteCone`,
  `Dynamics.exists_isHyperbolicSubspaceSplitting_of_hasDiscreteConeField`: Alekseev's discrete
  bi-infinite cone-field splitting theorem in explicit and existential forms.
* `Dynamics.IsHyperbolicSubspaceSplitting.conj`: transfer of bi-infinite hyperbolic splittings
  under uniformly bounded bi-infinite linear conjugacies.
* `Dynamics.hasDiscreteConeField_shearHyperbolicCLE`,
  `Dynamics.exists_nontrivial_discreteConeSplitting`, `Dynamics.not_hasDiscreteConeField_refl`,
  `Dynamics.not_isHyperbolicSubspaceSplitting_refl`, `Dynamics.refl_satisfies_unit_cone_bounds`:
  `[Nontrivial]` nonautonomous realization and `μ = 1` sharpness witnesses.

## References

* V. M. Alekseev, *Quasirandom dynamical systems. I. Quasirandom diffeomorphisms*,
  Math. USSR-Sbornik 5 (1968), 73–128, doi:10.1070/sm1968v005n01abeh002587.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and its Applications 54, Cambridge University Press, 1995,
  doi:10.1017/cbo9780511809187, ISBN 978-0-521-34187-5.
* M. Brin and G. Stuck, *Introduction to Dynamical Systems*, Cambridge University Press, 2002,
  doi:10.1017/cbo9780511755316, ISBN 978-0-521-80841-5.
* Jianxing Du, Xifeng Su, *Anti-integrable limits for generalized Frenkel-Kontorova models on
  almost-periodic media*, arXiv:2501.12142 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter Metric Set Topology

namespace Dynamics

section Predicates

section ConeFieldDefs

variable {Es Eu V : Type*}
  [NormedAddCommGroup Es] [NormedSpace ℝ Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Discrete bi-infinite invariant cone-field condition for a cocycle `T : ℤ → (V ≃L[ℝ] V)`
with respect to a splitting equivalence `Φ : (Es × Eu) ≃L[ℝ] V`, unstable cone aperture
`α ∈ (0, 1)`, stable cone aperture `β ∈ (0, 1)`, and expansion rate `μ > 1`. -/
structure HasDiscreteConeField
    (Φ : (Es × Eu) ≃L[ℝ] V) (T : ℤ → (V ≃L[ℝ] V)) (α β μ : ℝ) : Prop where
  /-- Positivity `0 < α` of the unstable cone aperture. -/
  alpha_pos : 0 < α
  /-- Sub-unit bound `α < 1` on the unstable cone aperture. -/
  alpha_lt_one : α < 1
  /-- Positivity `0 < β` of the stable cone aperture. -/
  beta_pos : 0 < β
  /-- Sub-unit bound `β < 1` on the stable cone aperture. -/
  beta_lt_one : β < 1
  /-- Strict expansion lower bound `1 < μ`. -/
  one_lt_mu : 1 < μ
  /-- Forward invariance of the `α`-unstable cone under each step `T i`. -/
  fwd_cone : ∀ i v, ‖(Φ.symm v).1‖ ≤ α * ‖(Φ.symm v).2‖ →
    ‖(Φ.symm (T i v)).1‖ ≤ α * ‖(Φ.symm (T i v)).2‖
  /-- Backward invariance of the `β`-stable cone under each inverse step `(T i).symm`. -/
  bwd_cone : ∀ i v, ‖(Φ.symm v).2‖ ≤ β * ‖(Φ.symm v).1‖ →
    ‖(Φ.symm ((T i).symm v)).2‖ ≤ β * ‖(Φ.symm ((T i).symm v)).1‖
  /-- Uniform forward expansion of vectors in the `α`-unstable cone. -/
  fwd_expand : ∀ i v, ‖(Φ.symm v).1‖ ≤ α * ‖(Φ.symm v).2‖ → μ * ‖v‖ ≤ ‖T i v‖
  /-- Uniform backward expansion of vectors in the `β`-stable cone. -/
  bwd_expand : ∀ i v, ‖(Φ.symm v).2‖ ≤ β * ‖(Φ.symm v).1‖ → μ * ‖v‖ ≤ ‖(T i).symm v‖

/-- Characterization of `Dynamics.HasDiscreteConeField` as a conjunction of its fields. -/
lemma hasDiscreteConeField_iff {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)} {α β μ : ℝ} :
    HasDiscreteConeField Φ T α β μ ↔
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ 1 < μ ∧
        (∀ i v, ‖(Φ.symm v).1‖ ≤ α * ‖(Φ.symm v).2‖ →
          ‖(Φ.symm (T i v)).1‖ ≤ α * ‖(Φ.symm (T i v)).2‖) ∧
        (∀ i v, ‖(Φ.symm v).2‖ ≤ β * ‖(Φ.symm v).1‖ →
          ‖(Φ.symm ((T i).symm v)).2‖ ≤ β * ‖(Φ.symm ((T i).symm v)).1‖) ∧
        (∀ i v, ‖(Φ.symm v).1‖ ≤ α * ‖(Φ.symm v).2‖ → μ * ‖v‖ ≤ ‖T i v‖) ∧
        (∀ i v, ‖(Φ.symm v).2‖ ≤ β * ‖(Φ.symm v).1‖ → μ * ‖v‖ ≤ ‖(T i).symm v‖) :=
  ⟨fun h ↦ ⟨h.alpha_pos, h.alpha_lt_one, h.beta_pos, h.beta_lt_one, h.one_lt_mu, h.fwd_cone,
      h.bwd_cone, h.fwd_expand, h.bwd_expand⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- Definitional equality for `Dynamics.HasDiscreteConeField`. -/
lemma hasDiscreteConeField_def (Φ : (Es × Eu) ≃L[ℝ] V) (T : ℤ → (V ≃L[ℝ] V)) (α β μ : ℝ) :
    HasDiscreteConeField Φ T α β μ =
      (0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ 1 < μ ∧
        (∀ i v, ‖(Φ.symm v).1‖ ≤ α * ‖(Φ.symm v).2‖ →
          ‖(Φ.symm (T i v)).1‖ ≤ α * ‖(Φ.symm (T i v)).2‖) ∧
        (∀ i v, ‖(Φ.symm v).2‖ ≤ β * ‖(Φ.symm v).1‖ →
          ‖(Φ.symm ((T i).symm v)).2‖ ≤ β * ‖(Φ.symm ((T i).symm v)).1‖) ∧
        (∀ i v, ‖(Φ.symm v).1‖ ≤ α * ‖(Φ.symm v).2‖ → μ * ‖v‖ ≤ ‖T i v‖) ∧
        (∀ i v, ‖(Φ.symm v).2‖ ≤ β * ‖(Φ.symm v).1‖ → μ * ‖v‖ ≤ ‖(T i).symm v‖)) :=
  propext hasDiscreteConeField_iff

end ConeFieldDefs

section SplittingDefs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Bi-infinite hyperbolic invariant subspace splitting for a cocycle `T : ℤ → (V ≃L[ℝ] V)`
into complementary subspaces `Eu i` and `Es i` with exponential rate `μ` and uniform separation
constant `δ > 0`. -/
structure IsHyperbolicSubspaceSplitting
    (T : ℤ → (V ≃L[ℝ] V)) (Eu Es : ℤ → Submodule ℝ V) (μ δ : ℝ) : Prop where
  /-- Complementarity `IsCompl (Eu i) (Es i)` at every step `i : ℤ`. -/
  isCompl : ∀ i, IsCompl (Eu i) (Es i)
  /-- Forward invariance `Submodule.map (T i) (Eu i) = Eu (i + 1)`. -/
  map_unstable : ∀ i, Submodule.map (T i : V →ₗ[ℝ] V) (Eu i) = Eu (i + 1)
  /-- Forward invariance `Submodule.map (T i) (Es i) = Es (i + 1)`. -/
  map_stable : ∀ i, Submodule.map (T i : V →ₗ[ℝ] V) (Es i) = Es (i + 1)
  /-- Backward contraction of `(cocycleFwd T (i - n) n).symm` on `Eu i`. -/
  bwd_contract_unstable : ∀ i (n : ℕ) v, v ∈ Eu i →
    ‖(cocycleFwd T (i - n) n).symm v‖ ≤ μ ^ (- (n : ℤ)) * ‖v‖
  /-- Forward contraction of `cocycleFwd T i n` on `Es i`. -/
  fwd_contract_stable : ∀ i (n : ℕ) v, v ∈ Es i →
    ‖cocycleFwd T i n v‖ ≤ μ ^ (- (n : ℤ)) * ‖v‖
  /-- Positivity `0 < δ` of the uniform separation constant. -/
  delta_pos : 0 < δ
  /-- Uniform lower bound `δ ≤ ‖v - w‖` between unit vectors in `Eu i` and `Es i`. -/
  unit_sep : ∀ i v w, v ∈ Eu i → ‖v‖ = 1 → w ∈ Es i → ‖w‖ = 1 → δ ≤ ‖v - w‖
  /-- Uniform projection bounds `‖v‖ ≤ δ⁻¹ * ‖v + w‖` and `‖w‖ ≤ δ⁻¹ * ‖v + w‖`. -/
  proj_bound : ∀ i v w, v ∈ Eu i → w ∈ Es i → ‖v‖ ≤ δ⁻¹ * ‖v + w‖ ∧ ‖w‖ ≤ δ⁻¹ * ‖v + w‖

/-- Characterization of `Dynamics.IsHyperbolicSubspaceSplitting` as a conjunction of its
fields. -/
@[simp, grind =]
lemma isHyperbolicSubspaceSplitting_iff
    {T : ℤ → (V ≃L[ℝ] V)} {Eu Es : ℤ → Submodule ℝ V} {μ δ : ℝ} :
    IsHyperbolicSubspaceSplitting T Eu Es μ δ ↔
      (∀ i, IsCompl (Eu i) (Es i)) ∧
        (∀ i, Submodule.map (T i : V →ₗ[ℝ] V) (Eu i) = Eu (i + 1)) ∧
        (∀ i, Submodule.map (T i : V →ₗ[ℝ] V) (Es i) = Es (i + 1)) ∧
        (∀ i (n : ℕ) v, v ∈ Eu i →
          ‖(cocycleFwd T (i - n) n).symm v‖ ≤ μ ^ (- (n : ℤ)) * ‖v‖) ∧
        (∀ i (n : ℕ) v, v ∈ Es i →
          ‖cocycleFwd T i n v‖ ≤ μ ^ (- (n : ℤ)) * ‖v‖) ∧
        0 < δ ∧
        (∀ i v w, v ∈ Eu i → ‖v‖ = 1 → w ∈ Es i → ‖w‖ = 1 → δ ≤ ‖v - w‖) ∧
        (∀ i v w, v ∈ Eu i → w ∈ Es i → ‖v‖ ≤ δ⁻¹ * ‖v + w‖ ∧ ‖w‖ ≤ δ⁻¹ * ‖v + w‖) :=
  ⟨fun h ↦ ⟨h.isCompl, h.map_unstable, h.map_stable, h.bwd_contract_unstable,
      h.fwd_contract_stable, h.delta_pos, h.unit_sep, h.proj_bound⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Definitional equality for `Dynamics.IsHyperbolicSubspaceSplitting`. -/
lemma isHyperbolicSubspaceSplitting_def
    (T : ℤ → (V ≃L[ℝ] V)) (Eu Es : ℤ → Submodule ℝ V) (μ δ : ℝ) :
    IsHyperbolicSubspaceSplitting T Eu Es μ δ =
      ((∀ i, IsCompl (Eu i) (Es i)) ∧
        (∀ i, Submodule.map (T i : V →ₗ[ℝ] V) (Eu i) = Eu (i + 1)) ∧
        (∀ i, Submodule.map (T i : V →ₗ[ℝ] V) (Es i) = Es (i + 1)) ∧
        (∀ i (n : ℕ) v, v ∈ Eu i →
          ‖(cocycleFwd T (i - n) n).symm v‖ ≤ μ ^ (- (n : ℤ)) * ‖v‖) ∧
        (∀ i (n : ℕ) v, v ∈ Es i →
          ‖cocycleFwd T i n v‖ ≤ μ ^ (- (n : ℤ)) * ‖v‖) ∧
        0 < δ ∧
        (∀ i v w, v ∈ Eu i → ‖v‖ = 1 → w ∈ Es i → ‖w‖ = 1 → δ ≤ ‖v - w‖) ∧
        (∀ i v w, v ∈ Eu i → w ∈ Es i → ‖v‖ ≤ δ⁻¹ * ‖v + w‖ ∧ ‖w‖ ≤ δ⁻¹ * ‖v + w‖)) :=
  propext isHyperbolicSubspaceSplitting_iff

end SplittingDefs

end Predicates

section CocycleAlgebra

private lemma cocycleFwd_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : ℤ → (V ≃L[ℝ] V)) (m : ℤ) (a b : ℕ) (v : V) :
    cocycleFwd T m (a + b) v = cocycleFwd T (m + a) b (cocycleFwd T m a v) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, cocycleFwd_succ, ih, cocycleFwd_succ]
    congr 2; push_cast; ring

private lemma submodule_map_cle_trans {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e₁ e₂ : V ≃L[ℝ] V) (S : Submodule ℝ V) :
    Submodule.map (e₂ : V →ₗ[ℝ] V) (Submodule.map (e₁ : V →ₗ[ℝ] V) S) =
      Submodule.map (e₁.trans e₂ : V →ₗ[ℝ] V) S := by
  ext v
  simp

private lemma submodule_map_cle_symm_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : V ≃L[ℝ] V) (S : Submodule ℝ V) :
    Submodule.map (e : V →ₗ[ℝ] V) (Submodule.map (e.symm : V →ₗ[ℝ] V) S) = S := by
  ext v
  simp only [Submodule.mem_map]
  exact ⟨by rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw,
    fun hv ↦ ⟨e.symm v, ⟨v, hv, rfl⟩, e.apply_symm_apply v⟩⟩

end CocycleAlgebra

section ConeGraphs

variable {Es Eu V : Type*}
  [NormedAddCommGroup Es] [NormedSpace ℝ Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Continuous linear graph embedding `y ↦ Φ (L y, y)` from `Eu` into `V` associated with
`L : Eu →L[ℝ] Es`. -/
@[expose] def coneGraphCLM (Φ : (Es × Eu) ≃L[ℝ] V) (L : Eu →L[ℝ] Es) : Eu →L[ℝ] V :=
  (Φ : Es × Eu →L[ℝ] V).comp (L.prod (ContinuousLinearMap.id ℝ Eu))

/-- Evaluation of `Dynamics.coneGraphCLM`. -/
@[simp, grind =]
lemma coneGraphCLM_apply (Φ : (Es × Eu) ≃L[ℝ] V) (L : Eu →L[ℝ] Es) (y : Eu) :
    coneGraphCLM Φ L y = Φ (L y, y) := rfl

/-- Graph submodule `{Φ (L y, y) | y ∈ Eu}` in `V` associated with `L : Eu →L[ℝ] Es`. -/
@[expose] def coneGraphSubmodule (Φ : (Es × Eu) ≃L[ℝ] V) (L : Eu →L[ℝ] Es) : Submodule ℝ V :=
  LinearMap.range (coneGraphCLM Φ L : Eu →ₗ[ℝ] V)

/-- Definitional equality for `Dynamics.coneGraphSubmodule`. -/
lemma coneGraphSubmodule_def (Φ : (Es × Eu) ≃L[ℝ] V) (L : Eu →L[ℝ] Es) :
    coneGraphSubmodule Φ L = LinearMap.range (coneGraphCLM Φ L : Eu →ₗ[ℝ] V) := rfl

/-- Membership in `Dynamics.coneGraphSubmodule Φ L` characterized by `πs v = L (πu v)`. -/
@[simp, grind =]
lemma mem_coneGraphSubmodule_iff {Φ : (Es × Eu) ≃L[ℝ] V} {L : Eu →L[ℝ] Es} {v : V} :
    v ∈ coneGraphSubmodule Φ L ↔ (Φ.symm v).1 = L (Φ.symm v).2 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    simp
  · refine ⟨(Φ.symm v).2, Φ.symm.injective ?_⟩
    ext <;> simp [h]

private lemma finrank_coneGraphSubmodule (Φ : (Es × Eu) ≃L[ℝ] V) (L : Eu →L[ℝ] Es) :
    Module.finrank ℝ (coneGraphSubmodule Φ L) = Module.finrank ℝ Eu := by
  have hinj : Function.Injective (coneGraphCLM Φ L : Eu →ₗ[ℝ] V) := fun y₁ y₂ h ↦
    (Prod.ext_iff.mp (Φ.injective h)).2
  exact (LinearEquiv.ofInjective (coneGraphCLM Φ L : Eu →ₗ[ℝ] V) hinj).finrank_eq.symm

private lemma finrank_map_cle_coneGraph (Φ : (Es × Eu) ≃L[ℝ] V) (L : Eu →L[ℝ] Es)
    (e : V ≃L[ℝ] V) :
    Module.finrank ℝ (Submodule.map (e : V →ₗ[ℝ] V) (coneGraphSubmodule Φ L)) =
      Module.finrank ℝ Eu :=
  (e.toLinearEquiv.submoduleMap (coneGraphSubmodule Φ L)).symm.finrank_eq.trans
    (finrank_coneGraphSubmodule Φ L)

private lemma coneGraphSubmodule_subset_cone {Φ : (Es × Eu) ≃L[ℝ] V} {L : Eu →L[ℝ] Es}
    {α : ℝ} (hL : ‖L‖ ≤ α) {v : V} (hv : v ∈ coneGraphSubmodule Φ L) :
    ‖(Φ.symm v).1‖ ≤ α * ‖(Φ.symm v).2‖ := by
  rw [mem_coneGraphSubmodule_iff.mp hv]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

private lemma exists_coneGraph_of_subset_cone
    [FiniteDimensional ℝ Es] [FiniteDimensional ℝ Eu]
    (Φ : (Es × Eu) ≃L[ℝ] V) {α : ℝ} (hα : 0 ≤ α) (W : Submodule ℝ V)
    (hW_cone : ∀ v ∈ W, ‖(Φ.symm v).1‖ ≤ α * ‖(Φ.symm v).2‖)
    (hW_dim : Module.finrank ℝ W = Module.finrank ℝ Eu) :
    ∃ L : Eu →L[ℝ] Es, ‖L‖ ≤ α ∧ W = coneGraphSubmodule Φ L := by
  -- Step 1: Show that projection onto `Eu` restricts to a linear isomorphism `W ≃ₗ[ℝ] Eu`.
  have hfinV : FiniteDimensional ℝ V := Module.Finite.equiv Φ.toLinearEquiv
  let πuLM : V →ₗ[ℝ] Eu := (LinearMap.snd ℝ Es Eu).comp (Φ.symm.toLinearEquiv : V →ₗ[ℝ] Es × Eu)
  let πsLM : V →ₗ[ℝ] Es := (LinearMap.fst ℝ Es Eu).comp (Φ.symm.toLinearEquiv : V →ₗ[ℝ] Es × Eu)
  let p : W →ₗ[ℝ] Eu := πuLM.comp W.subtype
  have hp_inj : Function.Injective p := (injective_iff_map_eq_zero p).mpr fun w hw ↦ by
    have h2 : (Φ.symm (w : V)).2 = 0 := hw
    have h1n : ‖(Φ.symm (w : V)).1‖ ≤ 0 := by
      simpa [h2] using hW_cone w.val w.property
    have h1 : (Φ.symm (w : V)).1 = 0 := norm_le_zero_iff.mp h1n
    have hsymm : Φ.symm (w : V) = 0 := Prod.ext h1 h2
    exact Subtype.ext (Φ.symm.injective (hsymm.trans Φ.symm.map_zero.symm))
  have hr_top : LinearMap.range p = ⊤ := Submodule.eq_top_of_finrank_eq
    ((LinearEquiv.ofInjective p hp_inj).symm.finrank_eq.trans hW_dim)
  have hp_surj : Function.Surjective p := LinearMap.range_eq_top.mp hr_top
  let e : Eu ≃ₗ[ℝ] W := (LinearEquiv.ofBijective p ⟨hp_inj, hp_surj⟩).symm
  have he_snd : ∀ y : Eu, (Φ.symm ((e y : W) : V)).2 = y := fun y ↦
    (LinearEquiv.ofBijective p ⟨hp_inj, hp_surj⟩).apply_symm_apply y
  -- Step 2: Construct the bounded slope `L : Eu →L[ℝ] Es` and identify `W` with its graph.
  let Llin : Eu →ₗ[ℝ] Es := πsLM.comp (W.subtype.comp e.toLinearMap)
  have hmem : ∀ y : Eu, Φ (Llin y, y) ∈ W := fun y ↦ by
    have hpair : Φ.symm ((e y : W) : V) = (Llin y, y) := Prod.ext rfl (he_snd y)
    rw [← hpair, Φ.apply_symm_apply]
    exact (e y).property
  have hbound : ∀ y : Eu, ‖Llin y‖ ≤ α * ‖y‖ := fun y ↦ by
    simpa using hW_cone (Φ (Llin y, y)) (hmem y)
  let L : Eu →L[ℝ] Es := Llin.mkContinuous α hbound
  refine ⟨L, LinearMap.mkContinuous_norm_le Llin hα hbound, Submodule.ext fun v ↦ ?_⟩
  rw [mem_coneGraphSubmodule_iff]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · set y : Eu := (Φ.symm v).2
    have hdiff_mem : v - Φ (L y, y) ∈ W := W.sub_mem hv (hmem y)
    have hdiff_symm : Φ.symm (v - Φ (L y, y)) = ((Φ.symm v).1 - L y, 0) := by
      rw [map_sub, Φ.symm_apply_apply]
      ext <;> simp [y]
    have hdiff_fst : (Φ.symm v).1 - L y = 0 := by
      have hcone := hW_cone _ hdiff_mem
      rw [hdiff_symm] at hcone
      simpa using hcone
    have hdiff_zero : v - Φ (L y, y) = 0 := Φ.symm.injective (by
      rw [hdiff_symm, hdiff_fst, map_zero]; rfl)
    have hv_eq : v = Φ (L y, y) := sub_eq_zero.mp hdiff_zero
    rw [hv_eq]
    simp [y]
  · have hv_eq : v = Φ (L (Φ.symm v).2, (Φ.symm v).2) :=
      Φ.symm.injective (by rw [Φ.symm_apply_apply]; ext <;> simp [hv])
    rw [hv_eq]
    exact hmem _

end ConeGraphs

section SubspaceConstruction

variable {Es Eu V : Type*}
  [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [FiniteDimensional ℝ Eu]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ Es] [FiniteDimensional ℝ Eu] in
private lemma cocycleFwd_mem_unstableCone {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)}
    {α β μ : ℝ} (hT : HasDiscreteConeField Φ T α β μ) (m : ℤ) (k : ℕ) {v : V}
    (hv : ‖(Φ.symm v).1‖ ≤ α * ‖(Φ.symm v).2‖) :
    ‖(Φ.symm (cocycleFwd T m k v)).1‖ ≤ α * ‖(Φ.symm (cocycleFwd T m k v)).2‖ := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [cocycleFwd_succ]
    exact hT.fwd_cone (m + k) _ ih

/-- Existence of an `α`-bounded limit slope `L : Eu →L[ℝ] Es` whose graph remains inside the
`α`-unstable cone under backward cocycle transport `(cocycleFwd T (-p) p).symm` for all `p : ℕ`.
-/
theorem exists_unstableLimitSlope
    {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)} {α β μ : ℝ}
    (hT : HasDiscreteConeField Φ T α β μ) :
    ∃ L : Eu →L[ℝ] Es, ‖L‖ ≤ α ∧ ∀ (p : ℕ) (y : Eu),
      ‖(Φ.symm ((cocycleFwd T (-(p : ℤ)) p).symm (Φ (L y, y)))).1‖ ≤
        α * ‖(Φ.symm ((cocycleFwd T (-(p : ℤ)) p).symm (Φ (L y, y)))).2‖ := by
  -- Step 1: Represent each pushed-forward subspace `Φ_T(-n, n)(Φ({0} × Eu))` as a graph `Lseq n`.
  have hW_prop : ∀ n : ℕ, ∃ L : Eu →L[ℝ] Es, ‖L‖ ≤ α ∧
      Submodule.map (cocycleFwd T (-(n : ℤ)) n : V →ₗ[ℝ] V) (coneGraphSubmodule Φ 0) =
        coneGraphSubmodule Φ L := by
    intro n
    let W : Submodule ℝ V :=
      Submodule.map (cocycleFwd T (-(n : ℤ)) n : V →ₗ[ℝ] V) (coneGraphSubmodule Φ 0)
    have hW_cone : ∀ v ∈ W, ‖(Φ.symm v).1‖ ≤ α * ‖(Φ.symm v).2‖ := by
      rintro v ⟨u, hu, rfl⟩
      refine cocycleFwd_mem_unstableCone hT (-(n : ℤ)) n ?_
      rw [mem_coneGraphSubmodule_iff.mp hu, zero_apply, norm_zero]
      exact mul_nonneg hT.alpha_pos.le (norm_nonneg _)
    have hW_dim : Module.finrank ℝ W = Module.finrank ℝ Eu :=
      finrank_map_cle_coneGraph Φ 0 (cocycleFwd T (-(n : ℤ)) n)
    exact exists_coneGraph_of_subset_cone Φ hT.alpha_pos.le W hW_cone hW_dim
  choose Lseq hLseq_norm hLseq_eq using hW_prop
  -- Step 2: Extract a convergent subsequence `Lseq (φ m) → L` in the closed ball of radius `α`.
  have hfinCLM : FiniteDimensional ℝ (Eu →L[ℝ] Es) :=
    Module.Finite.equiv LinearMap.toContinuousLinearMap
  have hproperCLM : ProperSpace (Eu →L[ℝ] Es) := FiniteDimensional.proper ℝ (Eu →L[ℝ] Es)
  have hcompact : IsCompact (Metric.closedBall (0 : Eu →L[ℝ] Es) α) :=
    isCompact_closedBall (0 : Eu →L[ℝ] Es) α
  have hmem_ball : ∀ n : ℕ, Lseq n ∈ Metric.closedBall (0 : Eu →L[ℝ] Es) α := fun n ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hLseq_norm n
  obtain ⟨L, hL_mem, φ, hφ_mono, hφ_tendsto⟩ := hcompact.tendsto_subseq hmem_ball
  have hL_norm : ‖L‖ ≤ α := by simpa [Metric.mem_closedBall, dist_zero_right] using hL_mem
  -- Step 3: Pass to the limit using closedness of the `α`-unstable cone.
  refine ⟨L, hL_norm, fun p y ↦ ?_⟩
  let S : V ≃L[ℝ] V := (cocycleFwd T (-(p : ℤ)) p).symm
  let cuSet : Set V := {w : V | ‖(Φ.symm w).1‖ ≤ α * ‖(Φ.symm w).2‖}
  have hcu_closed : IsClosed cuSet :=
    isClosed_le
      (continuous_norm.comp (continuous_fst.comp Φ.symm.continuous))
      (continuous_const.mul (continuous_norm.comp (continuous_snd.comp Φ.symm.continuous)))
  have htend_eval : Tendsto (fun m ↦ Lseq (φ m) y) atTop (𝓝 (L y)) :=
    (ContinuousLinearMap.apply ℝ Es y).continuous.continuousAt.tendsto.comp hφ_tendsto
  have htend_graph : Tendsto (fun m ↦ Φ (Lseq (φ m) y, y)) atTop (𝓝 (Φ (L y, y))) :=
    (Φ.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
      htend_eval
  have htend_S : Tendsto (fun m ↦ S (Φ (Lseq (φ m) y, y))) atTop (𝓝 (S (Φ (L y, y)))) :=
    S.continuous.continuousAt.tendsto.comp htend_graph
  have hev : ∀ᶠ m in atTop, S (Φ (Lseq (φ m) y, y)) ∈ cuSet := by
    refine eventually_atTop.mpr ⟨p, fun m hm ↦ ?_⟩
    have hpm : p ≤ φ m := hm.trans (hφ_mono.id_le m)
    have hmem_graph : Φ (Lseq (φ m) y, y) ∈ coneGraphSubmodule Φ (Lseq (φ m)) := ⟨y, rfl⟩
    rw [← hLseq_eq (φ m)] at hmem_graph
    obtain ⟨u, hu, hu_eq⟩ := hmem_graph
    have hu_cone : ‖(Φ.symm u).1‖ ≤ α * ‖(Φ.symm u).2‖ := by
      rw [mem_coneGraphSubmodule_iff.mp hu, zero_apply, norm_zero]
      exact mul_nonneg hT.alpha_pos.le (norm_nonneg _)
    have hdecomp : cocycleFwd T (-(φ m : ℤ)) (φ m) u =
        cocycleFwd T (-(p : ℤ)) p (cocycleFwd T (-(φ m : ℤ)) (φ m - p) u) := by
      have h1 : cocycleFwd T (-(φ m : ℤ)) ((φ m - p) + p) u =
          cocycleFwd T (-(φ m : ℤ) + ((φ m - p : ℕ) : ℤ)) p
            (cocycleFwd T (-(φ m : ℤ)) (φ m - p) u) :=
        cocycleFwd_add T (-(φ m : ℤ)) (φ m - p) p u
      rw [Nat.sub_add_cancel hpm] at h1
      have hidx : -(φ m : ℤ) + ((φ m - p : ℕ) : ℤ) = -(p : ℤ) := by omega
      rwa [hidx] at h1
    have hS_eq : S (Φ (Lseq (φ m) y, y)) = cocycleFwd T (-(φ m : ℤ)) (φ m - p) u := by
      change (cocycleFwd T (-(φ m : ℤ)) (φ m)) u = Φ (Lseq (φ m) y, y) at hu_eq
      change (cocycleFwd T (-(p : ℤ)) p).symm (Φ (Lseq (φ m) y, y)) = _
      rw [← hu_eq, hdecomp, ContinuousLinearEquiv.symm_apply_apply]
    change ‖(Φ.symm (S (Φ (Lseq (φ m) y, y)))).1‖ ≤ α * ‖(Φ.symm (S (Φ (Lseq (φ m) y, y)))).2‖
    rw [hS_eq]
    exact cocycleFwd_mem_unstableCone hT (-(φ m : ℤ)) (φ m - p) hu_cone
  exact hcu_closed.mem_of_tendsto htend_S hev

/-- Canonical limit slope `discreteConeUnstableLimit hT : Eu →L[ℝ] Es` defining the unstable
subspace at index `0` in Alekseev's splitting theorem. -/
@[expose] noncomputable def discreteConeUnstableLimit
    {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)} {α β μ : ℝ}
    (hT : HasDiscreteConeField Φ T α β μ) : Eu →L[ℝ] Es :=
  Classical.choose (exists_unstableLimitSlope hT)

/-- Definitional equality for `Dynamics.discreteConeUnstableLimit`. -/
lemma discreteConeUnstableLimit_def
    {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)} {α β μ : ℝ}
    (hT : HasDiscreteConeField Φ T α β μ) :
    discreteConeUnstableLimit hT = Classical.choose (exists_unstableLimitSlope hT) := rfl

/-- Specification of `Dynamics.discreteConeUnstableLimit`: operator norm bound `‖L‖ ≤ α` and
cone invariance under backward cocycle transport `(cocycleFwd T (-p) p).symm` for all `p : ℕ`. -/
theorem discreteConeUnstableLimit_spec
    {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)} {α β μ : ℝ}
    (hT : HasDiscreteConeField Φ T α β μ) :
    ‖discreteConeUnstableLimit hT‖ ≤ α ∧ ∀ (p : ℕ) (y : Eu),
      ‖(Φ.symm ((cocycleFwd T (-(p : ℤ)) p).symm
        (Φ (discreteConeUnstableLimit hT y, y)))).1‖ ≤
        α * ‖(Φ.symm ((cocycleFwd T (-(p : ℤ)) p).symm
          (Φ (discreteConeUnstableLimit hT y, y)))).2‖ :=
  Classical.choose_spec (exists_unstableLimitSlope hT)

/-- Canonical bi-infinite unstable invariant subspace family `discreteConeUnstable hT : ℤ →
Submodule ℝ V` associated with a discrete cone field `hT : HasDiscreteConeField Φ T α β μ`. -/
@[expose] noncomputable def discreteConeUnstable
    {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)} {α β μ : ℝ}
    (hT : HasDiscreteConeField Φ T α β μ) (i : ℤ) : Submodule ℝ V :=
  if 0 ≤ i then
    Submodule.map (cocycleFwd T 0 i.toNat : V →ₗ[ℝ] V)
      (coneGraphSubmodule Φ (discreteConeUnstableLimit hT))
  else
    Submodule.map ((cocycleFwd T i (-i).toNat).symm : V →ₗ[ℝ] V)
      (coneGraphSubmodule Φ (discreteConeUnstableLimit hT))

/-- Definitional equality for `Dynamics.discreteConeUnstable`. -/
lemma discreteConeUnstable_def
    {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)} {α β μ : ℝ}
    (hT : HasDiscreteConeField Φ T α β μ) (i : ℤ) :
    discreteConeUnstable hT i =
      if 0 ≤ i then
        Submodule.map (cocycleFwd T 0 i.toNat : V →ₗ[ℝ] V)
          (coneGraphSubmodule Φ (discreteConeUnstableLimit hT))
      else
        Submodule.map ((cocycleFwd T i (-i).toNat).symm : V →ₗ[ℝ] V)
          (coneGraphSubmodule Φ (discreteConeUnstableLimit hT)) := rfl

private lemma discreteConeUnstable_nonneg
    {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)} {α β μ : ℝ}
    (hT : HasDiscreteConeField Φ T α β μ) (k : ℕ) :
    discreteConeUnstable hT (k : ℤ) =
      Submodule.map (cocycleFwd T 0 k : V →ₗ[ℝ] V)
        (coneGraphSubmodule Φ (discreteConeUnstableLimit hT)) := by
  simp [discreteConeUnstable]

private lemma discreteConeUnstable_nonpos
    {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)} {α β μ : ℝ}
    (hT : HasDiscreteConeField Φ T α β μ) (p : ℕ) :
    discreteConeUnstable hT (-(p : ℤ)) =
      Submodule.map ((cocycleFwd T (-(p : ℤ)) p).symm : V →ₗ[ℝ] V)
        (coneGraphSubmodule Φ (discreteConeUnstableLimit hT)) := by
  rcases p with _ | p
  · simp [discreteConeUnstable]
  · have hneg : ¬ (0 : ℤ) ≤ -((p + 1 : ℕ) : ℤ) := by omega
    rw [discreteConeUnstable_def, ite_eq_right fun h ↦ absurd h hneg]
    have htoNat : (-(-((p + 1 : ℕ) : ℤ))).toNat = p + 1 := by omega
    rw [htoNat]

omit [FiniteDimensional ℝ Es] [FiniteDimensional ℝ Eu] in
private lemma bwd_contract_of_map_of_expand
    {T : ℤ → (V ≃L[ℝ] V)} {μ : ℝ} (hμ : 1 < μ) (EuSub : ℤ → Submodule ℝ V)
    (hmap : ∀ i, Submodule.map (T i : V →ₗ[ℝ] V) (EuSub i) = EuSub (i + 1))
    (hexp : ∀ i u, u ∈ EuSub i → μ * ‖u‖ ≤ ‖T i u‖) :
    ∀ (i : ℤ) (n : ℕ) (v : V), v ∈ EuSub i →
      ‖(cocycleFwd T (i - n) n).symm v‖ ≤ μ ^ (- (n : ℤ)) * ‖v‖ := by
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  have hpow : ∀ (n : ℕ) (i : ℤ) (v : V), v ∈ EuSub i →
      μ ^ n * ‖(cocycleFwd T (i - n) n).symm v‖ ≤ ‖v‖ := by
    intro n
    induction n with
    | zero =>
      intro i v _
      simp
    | succ n ih =>
      intro i v hv
      have hv_map : v ∈ Submodule.map (T (i - 1) : V →ₗ[ℝ] V) (EuSub (i - 1)) := by
        rw [hmap (i - 1), sub_add_cancel]; exact hv
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv_map
      have hidx1 : (i - ((n + 1 : ℕ) : ℤ)) + (n : ℤ) = i - 1 := by omega
      have hidx2 : (i - ((n + 1 : ℕ) : ℤ)) = (i - 1) - (n : ℤ) := by omega
      have hsymm : (cocycleFwd T (i - ((n + 1 : ℕ) : ℤ)) (n + 1)).symm (T (i - 1) u) =
          (cocycleFwd T ((i - 1) - (n : ℤ)) n).symm u := by
        rw [cocycleFwd_symm_succ, hidx1, ContinuousLinearEquiv.symm_apply_apply, hidx2]
      change μ ^ (n + 1) *
          ‖(cocycleFwd T (i - ((n + 1 : ℕ) : ℤ)) (n + 1)).symm (T (i - 1) u)‖ ≤
        ‖T (i - 1) u‖
      rw [hsymm, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (i - 1) u hu) hμ0.le).trans (hexp (i - 1) u hu)
  intro i n v hv
  rw [zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀' (pow_pos hμ0 n)]
  exact hpow n i v hv

/-- Specification of `Dynamics.discreteConeUnstable`: forward `T`-invariance, `α`-unstable cone
membership, `finrank` preservation, and backward exponential contraction at rate `μ`. -/
theorem discreteConeUnstable_spec
    {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)} {α β μ : ℝ}
    (hT : HasDiscreteConeField Φ T α β μ) :
    (∀ i, Submodule.map (T i : V →ₗ[ℝ] V) (discreteConeUnstable hT i) =
      discreteConeUnstable hT (i + 1)) ∧
    (∀ i v, v ∈ discreteConeUnstable hT i → ‖(Φ.symm v).1‖ ≤ α * ‖(Φ.symm v).2‖) ∧
    (∀ i, Module.finrank ℝ (discreteConeUnstable hT i) = Module.finrank ℝ Eu) ∧
    (∀ i (n : ℕ) v, v ∈ discreteConeUnstable hT i →
      ‖(cocycleFwd T (i - n) n).symm v‖ ≤ μ ^ (- (n : ℤ)) * ‖v‖) := by
  obtain ⟨hL_norm, hL_bwd⟩ := discreteConeUnstableLimit_spec hT
  -- Step 1: Forward `T`-invariance across nonnegative and negative indices.
  have hmap : ∀ i, Submodule.map (T i : V →ₗ[ℝ] V) (discreteConeUnstable hT i) =
      discreteConeUnstable hT (i + 1) := by
    intro i
    by_cases hi : 0 ≤ i
    · let k : ℕ := i.toNat
      have hik : (k : ℤ) = i := Int.toNat_of_nonneg hi
      have hi1 : ((k + 1 : ℕ) : ℤ) = i + 1 := by omega
      rw [← hi1, discreteConeUnstable_nonneg hT (k + 1), ← hik, discreteConeUnstable_nonneg hT k,
        submodule_map_cle_trans]
      congr 1
      ext v
      simp [cocycleFwd_succ, hik]
    · let p : ℕ := (-i - 1).toNat
      have hip : -((p + 1 : ℕ) : ℤ) = i := by omega
      have hi1 : -(p : ℤ) = i + 1 := by omega
      rw [← hi1, discreteConeUnstable_nonpos hT p, ← hip, discreteConeUnstable_nonpos hT (p + 1),
        submodule_map_cle_trans]
      congr 1
      ext v
      have hsub : -((p + 1 : ℕ) : ℤ) = -(p : ℤ) - 1 := by omega
      change T (-((p + 1 : ℕ) : ℤ)) ((cocycleFwd T (-((p + 1 : ℕ) : ℤ)) (p + 1)).symm v) =
        (cocycleFwd T (-(p : ℤ)) p).symm v
      rw [hsub, cocycleFwd_symm_succ_left, ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
  -- Step 2: Containment in the `α`-unstable cone at every index.
  have hcone : ∀ i v, v ∈ discreteConeUnstable hT i →
      ‖(Φ.symm v).1‖ ≤ α * ‖(Φ.symm v).2‖ := by
    intro i v hv
    by_cases hi : 0 ≤ i
    · let k : ℕ := i.toNat
      have hik : (k : ℤ) = i := Int.toNat_of_nonneg hi
      rw [← hik, discreteConeUnstable_nonneg hT k] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact cocycleFwd_mem_unstableCone hT 0 k (coneGraphSubmodule_subset_cone hL_norm hu)
    · let p : ℕ := (-i).toNat
      have hip : -(p : ℤ) = i := by omega
      rw [← hip, discreteConeUnstable_nonpos hT p] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      obtain ⟨y, rfl⟩ := hu
      exact hL_bwd p y
  -- Step 3: Dimension preservation `finrank = finrank ℝ Eu` and backward contraction.
  have hdim : ∀ i, Module.finrank ℝ (discreteConeUnstable hT i) = Module.finrank ℝ Eu := by
    intro i
    by_cases hi : 0 ≤ i
    · let k : ℕ := i.toNat
      have hik : (k : ℤ) = i := Int.toNat_of_nonneg hi
      rw [← hik, discreteConeUnstable_nonneg hT k]
      exact finrank_map_cle_coneGraph Φ _ _
    · let p : ℕ := (-i).toNat
      have hip : -(p : ℤ) = i := by omega
      rw [← hip, discreteConeUnstable_nonpos hT p]
      exact finrank_map_cle_coneGraph Φ _ _
  refine ⟨hmap, hcone, hdim, bwd_contract_of_map_of_expand hT.one_lt_mu _ hmap
    fun i u hu ↦ hT.fwd_expand i u (hcone i u hu)⟩

omit [FiniteDimensional ℝ Es] [FiniteDimensional ℝ Eu] in
/-- Time-reversal duality for `Dynamics.HasDiscreteConeField`: reversing time via
`j ↦ (T (-1 - j)).symm` and swapping `Es` and `Eu` exchanges `(α, β)` while preserving `μ`. -/
theorem HasDiscreteConeField.timeReverse
    {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)} {α β μ : ℝ}
    (hT : HasDiscreteConeField Φ T α β μ) :
    HasDiscreteConeField
      ((ContinuousLinearEquiv.prodComm ℝ Eu Es).trans Φ)
      (fun j ↦ (T (-1 - j)).symm) β α μ where
  alpha_pos := hT.beta_pos
  alpha_lt_one := hT.beta_lt_one
  beta_pos := hT.alpha_pos
  beta_lt_one := hT.alpha_lt_one
  one_lt_mu := hT.one_lt_mu
  fwd_cone j v hv := hT.bwd_cone (-1 - j) v hv
  bwd_cone j v hv := hT.fwd_cone (-1 - j) v hv
  fwd_expand j v hv := hT.bwd_expand (-1 - j) v hv
  bwd_expand j v hv := hT.fwd_expand (-1 - j) v hv

omit [FiniteDimensional ℝ Es] [FiniteDimensional ℝ Eu] in
private lemma cocycleFwd_timeReverse_symm
    (T : ℤ → (V ≃L[ℝ] V)) (i : ℤ) (n : ℕ) (v : V) :
    (cocycleFwd (fun j ↦ (T (-1 - j)).symm) ((-i) - n) n).symm v = cocycleFwd T i n v := by
  induction n generalizing i v with
  | zero => simp
  | succ n ih =>
    have h1 : (-i - ((n + 1 : ℕ) : ℤ)) + (n : ℤ) = -(i + 1) := by omega
    have h2 : (-i - ((n + 1 : ℕ) : ℤ)) = (-(i + 1)) - (n : ℤ) := by omega
    have h3 : -1 - -(i + 1) = i := by omega
    rw [cocycleFwd_symm_succ, h1, h2]
    change (cocycleFwd (fun j ↦ (T (-1 - j)).symm) (-(i + 1) - n) n).symm
        ((T (-1 - -(i + 1))).symm.symm v) =
      cocycleFwd T i (n + 1) v
    rw [h3, ContinuousLinearEquiv.symm_symm, ih (i + 1) (T i v), ← cocycleFwd_succ_left]

/-- Canonical bi-infinite stable invariant subspace family `discreteConeStable hT : ℤ →
Submodule ℝ V` associated with a discrete cone field `hT : HasDiscreteConeField Φ T α β μ`,
constructed via time-reversal duality from `Dynamics.discreteConeUnstable`. -/
@[expose] noncomputable def discreteConeStable
    {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)} {α β μ : ℝ}
    (hT : HasDiscreteConeField Φ T α β μ) (i : ℤ) : Submodule ℝ V :=
  discreteConeUnstable hT.timeReverse (-i)

/-- Definitional equality for `Dynamics.discreteConeStable`. -/
lemma discreteConeStable_def
    {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)} {α β μ : ℝ}
    (hT : HasDiscreteConeField Φ T α β μ) (i : ℤ) :
    discreteConeStable hT i = discreteConeUnstable hT.timeReverse (-i) := rfl

/-- Specification of `Dynamics.discreteConeStable`: forward `T`-invariance, `β`-stable cone
membership, `finrank` preservation, and forward exponential contraction at rate `μ`. -/
theorem discreteConeStable_spec
    {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)} {α β μ : ℝ}
    (hT : HasDiscreteConeField Φ T α β μ) :
    (∀ i, Submodule.map (T i : V →ₗ[ℝ] V) (discreteConeStable hT i) =
      discreteConeStable hT (i + 1)) ∧
    (∀ i v, v ∈ discreteConeStable hT i → ‖(Φ.symm v).2‖ ≤ β * ‖(Φ.symm v).1‖) ∧
    (∀ i, Module.finrank ℝ (discreteConeStable hT i) = Module.finrank ℝ Es) ∧
    (∀ i (n : ℕ) v, v ∈ discreteConeStable hT i →
      ‖cocycleFwd T i n v‖ ≤ μ ^ (- (n : ℤ)) * ‖v‖) := by
  obtain ⟨hmap', hcone', hdim', hbwd'⟩ := discreteConeUnstable_spec hT.timeReverse
  refine ⟨fun i ↦ ?_, fun i v hv ↦ ?_, fun i ↦ hdim' (-i), fun i n v hv ↦ ?_⟩
  · have hm := hmap' (-1 - i)
    have hidx1 : -1 - (-1 - i) = i := by omega
    have hidx2 : (-1 - i : ℤ) = -(i + 1) := by omega
    have hidx3 : -(i + 1 : ℤ) + 1 = -i := by omega
    rw [hidx1, hidx2, hidx3] at hm
    change Submodule.map ((T i).symm : V →ₗ[ℝ] V) (discreteConeStable hT (i + 1)) =
      discreteConeStable hT i at hm
    rw [← hm, submodule_map_cle_symm_self]
  · simpa using hcone' (-i) v hv
  · rw [← cocycleFwd_timeReverse_symm T i n v]
    exact hbwd' (-i) n v hv

end SubspaceConstruction

section SplittingTheorem

variable {Es Eu V : Type*}
  [NormedAddCommGroup Es] [NormedSpace ℝ Es]
  [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Explicit positive angular separation constant associated with `Φ : (Es × Eu) ≃L[ℝ] V` and
cone apertures `α, β ∈ (0, 1)`. -/
@[expose] noncomputable def discreteConeSep (Φ : (Es × Eu) ≃L[ℝ] V) (α β : ℝ) : ℝ :=
  (1 - α * β) / (2 * max ‖(Φ : Es × Eu →L[ℝ] V)‖ 1 * max ‖(Φ.symm : V →L[ℝ] Es × Eu)‖ 1)

/-- Definitional equality for `Dynamics.discreteConeSep`. -/
lemma discreteConeSep_def (Φ : (Es × Eu) ≃L[ℝ] V) (α β : ℝ) :
    discreteConeSep Φ α β =
      (1 - α * β) /
        (2 * max ‖(Φ : Es × Eu →L[ℝ] V)‖ 1 * max ‖(Φ.symm : V →L[ℝ] Es × Eu)‖ 1) := rfl

/-- Positivity of `Dynamics.discreteConeSep Φ α β` whenever `0 < α < 1` and `β < 1`. -/
lemma discreteConeSep_pos (Φ : (Es × Eu) ≃L[ℝ] V) {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ1 : β < 1) :
    0 < discreteConeSep Φ α β := by
  have hab : α * β < 1 := by nlinarith
  have hm1 : (0 : ℝ) < max ‖(Φ : Es × Eu →L[ℝ] V)‖ 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hm2 : (0 : ℝ) < max ‖(Φ.symm : V →L[ℝ] Es × Eu)‖ 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact div_pos (sub_pos.mpr hab) (by positivity)

private lemma cone_coord_bound {a b c d α β M : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hab : 0 < 1 - α * β) (hM : 0 ≤ M)
    (h1 : a ≤ c + β * b) (h2 : b ≤ d + α * a) (hc : c ≤ M) (hd : d ≤ M) :
    a ≤ (2 * M) / (1 - α * β) := by
  have h1' : (1 - α * β) * a ≤ c + β * d := by nlinarith
  have h2' : c + β * d ≤ (1 + β) * M := by nlinarith
  have h3' : (1 + β) * M ≤ 2 * M := by nlinarith
  rw [le_div_iff₀' hab]
  exact h1'.trans (h2'.trans h3')

private lemma cone_proj_bounds (Φ : (Es × Eu) ≃L[ℝ] V) {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    {v w : V} (hv : ‖(Φ.symm v).1‖ ≤ α * ‖(Φ.symm v).2‖)
    (hw : ‖(Φ.symm w).2‖ ≤ β * ‖(Φ.symm w).1‖) :
    ‖v‖ ≤ (discreteConeSep Φ α β)⁻¹ * ‖v + w‖ ∧
      ‖w‖ ≤ (discreteConeSep Φ α β)⁻¹ * ‖v + w‖ := by
  set M₁ : ℝ := max ‖(Φ : Es × Eu →L[ℝ] V)‖ 1
  set M₂ : ℝ := max ‖(Φ.symm : V →L[ℝ] Es × Eu)‖ 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hab : 0 < 1 - α * β := sub_pos.mpr (by nlinarith)
  have hba : 0 < 1 - β * α := by linarith
  have hΦ_le : ∀ z : Es × Eu, ‖Φ z‖ ≤ M₁ * max ‖z.1‖ ‖z.2‖ := fun z ↦ by
    rw [← Prod.norm_def]
    exact ((Φ : Es × Eu →L[ℝ] V).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
  have hΦsymm_fst : ∀ z : V, ‖(Φ.symm z).1‖ ≤ M₂ * ‖z‖ := fun z ↦
    (norm_fst_le (Φ.symm z)).trans (((Φ.symm : V →L[ℝ] Es × Eu).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)))
  have hΦsymm_snd : ∀ z : V, ‖(Φ.symm z).2‖ ≤ M₂ * ‖z‖ := fun z ↦
    (norm_snd_le (Φ.symm z)).trans (((Φ.symm : V →L[ℝ] Es × Eu).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)))
  have hv_norm : ‖v‖ ≤ M₁ * ‖(Φ.symm v).2‖ := by
    have hmax : max ‖(Φ.symm v).1‖ ‖(Φ.symm v).2‖ = ‖(Φ.symm v).2‖ := max_eq_right
      (hv.trans ((mul_le_mul_of_nonneg_right hα1.le (norm_nonneg _)).trans_eq (one_mul _)))
    simpa [hmax] using hΦ_le (Φ.symm v)
  have hw_norm : ‖w‖ ≤ M₁ * ‖(Φ.symm w).1‖ := by
    have hmax : max ‖(Φ.symm w).1‖ ‖(Φ.symm w).2‖ = ‖(Φ.symm w).1‖ := max_eq_left
      (hw.trans ((mul_le_mul_of_nonneg_right hβ1.le (norm_nonneg _)).trans_eq (one_mul _)))
    simpa [hmax] using hΦ_le (Φ.symm w)
  have hu_tri : ‖(Φ.symm v).2‖ ≤ ‖(Φ.symm (v + w)).2‖ + β * ‖(Φ.symm w).1‖ := by
    have heq : (Φ.symm v).2 = (Φ.symm (v + w)).2 - (Φ.symm w).2 := by simp
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hw)
  have hs_tri : ‖(Φ.symm w).1‖ ≤ ‖(Φ.symm (v + w)).1‖ + α * ‖(Φ.symm v).2‖ := by
    have heq : (Φ.symm w).1 = (Φ.symm (v + w)).1 - (Φ.symm v).1 := by simp
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hv)
  have hM₂v : 0 ≤ M₂ * ‖v + w‖ := mul_nonneg hM₂_pos.le (norm_nonneg _)
  have hu_le : ‖(Φ.symm v).2‖ ≤ (2 * M₂ / (1 - α * β)) * ‖v + w‖ := by
    have h := cone_coord_bound hβ0 hβ1 hab hM₂v hu_tri hs_tri
      (hΦsymm_snd (v + w)) (hΦsymm_fst (v + w))
    exact h.trans_eq (by ring)
  have hs_le : ‖(Φ.symm w).1‖ ≤ (2 * M₂ / (1 - α * β)) * ‖v + w‖ := by
    have h := cone_coord_bound hα0 hα1 hba hM₂v hs_tri hu_tri
      (hΦsymm_fst (v + w)) (hΦsymm_snd (v + w))
    exact h.trans_eq (by rw [mul_comm β α]; ring)
  have hinv_eq : (discreteConeSep Φ α β)⁻¹ = M₁ * (2 * M₂ / (1 - α * β)) := by
    rw [discreteConeSep_def, inv_div]
    ring
  rw [hinv_eq]
  refine ⟨hv_norm.trans ((mul_le_mul_of_nonneg_left hu_le hM₁_pos.le).trans_eq ?_),
    hw_norm.trans ((mul_le_mul_of_nonneg_left hs_le hM₁_pos.le).trans_eq ?_)⟩
  · ring
  · ring

/-- Alekseev's discrete cone-field splitting theorem in explicit form: the canonical families
`Dynamics.discreteConeUnstable hT` and `Dynamics.discreteConeStable hT` form a bi-infinite
hyperbolic subspace splitting with rate `μ` and separation `Dynamics.discreteConeSep Φ α β`. -/
theorem isHyperbolicSubspaceSplitting_discreteCone
    [FiniteDimensional ℝ Es] [FiniteDimensional ℝ Eu]
    {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)} {α β μ : ℝ}
    (hT : HasDiscreteConeField Φ T α β μ) :
    IsHyperbolicSubspaceSplitting T (discreteConeUnstable hT) (discreteConeStable hT)
      μ (discreteConeSep Φ α β) := by
  obtain ⟨hmapU, hconeU, hdimU, hbwdU⟩ := discreteConeUnstable_spec hT
  obtain ⟨hmapS, hconeS, hdimS, hfwdS⟩ := discreteConeStable_spec hT
  -- Step 1: Uniform projection and unit-vector separation bounds from cone containment.
  have hδ : 0 < discreteConeSep Φ α β :=
    discreteConeSep_pos Φ hT.alpha_pos hT.alpha_lt_one hT.beta_lt_one
  have hproj : ∀ i v w, v ∈ discreteConeUnstable hT i → w ∈ discreteConeStable hT i →
      ‖v‖ ≤ (discreteConeSep Φ α β)⁻¹ * ‖v + w‖ ∧
        ‖w‖ ≤ (discreteConeSep Φ α β)⁻¹ * ‖v + w‖ := fun i v w hv hw ↦
    cone_proj_bounds Φ hT.alpha_pos hT.alpha_lt_one hT.beta_pos hT.beta_lt_one
      (hconeU i v hv) (hconeS i w hw)
  have hsep : ∀ i v w, v ∈ discreteConeUnstable hT i → ‖v‖ = 1 →
      w ∈ discreteConeStable hT i → ‖w‖ = 1 → discreteConeSep Φ α β ≤ ‖v - w‖ := by
    intro i v w hv hv1 hw _
    have hp := (hproj i v (-w) hv ((discreteConeStable hT i).neg_mem hw)).1
    rw [hv1, ← sub_eq_add_neg, one_le_inv_mul₀ hδ] at hp
    exact hp
  -- Step 2: Algebraic complementarity via disjointness and dimension counting.
  have hcompl : ∀ i, IsCompl (discreteConeUnstable hT i) (discreteConeStable hT i) := by
    intro i
    have hdisj : Disjoint (discreteConeUnstable hT i) (discreteConeStable hT i) := by
      rw [Submodule.disjoint_def]
      intro v hvU hvS
      have hp := (hproj i v (-v) hvU ((discreteConeStable hT i).neg_mem hvS)).1
      rw [add_neg_cancel, norm_zero, mul_zero] at hp
      exact norm_le_zero_iff.mp hp
    have hfinV : FiniteDimensional ℝ V := Module.Finite.equiv Φ.toLinearEquiv
    have hsup_dim : Module.finrank ℝ (discreteConeUnstable hT i ⊔ discreteConeStable hT i :
        Submodule ℝ V) = Module.finrank ℝ V := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq
        (discreteConeUnstable hT i) (discreteConeStable hT i)
      rw [hdisj.eq_bot, finrank_bot, add_zero, hdimU i, hdimS i, add_comm] at hsum
      exact hsum.trans
        ((Module.finrank_prod (R := ℝ) (M := Es) (M' := Eu)).symm.trans Φ.toLinearEquiv.finrank_eq)
    exact ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq hsup_dim)⟩
  exact ⟨hcompl, hmapU, hmapS, hbwdU, hfwdS, hδ, hsep, hproj⟩

/-- **Alekseev's Discrete Bi-Infinite Cone-Field Splitting Theorem**: if `T : ℤ → (V ≃L[ℝ] V)`
admits an invariant `(α, β, μ)`-cone field with respect to `Φ : (Es × Eu) ≃L[ℝ] V`, then there exist
`δ > 0` and bi-infinite `T`-invariant complementary submodule families `EuSub, EsSub : ℤ →
Submodule ℝ V` forming a hyperbolic subspace splitting with rate `μ` and separation `δ`, with
`EuSub i` contained in the `α`-unstable cone and `EsSub i` contained in the `β`-stable cone. -/
theorem exists_isHyperbolicSubspaceSplitting_of_hasDiscreteConeField
    [FiniteDimensional ℝ Es] [FiniteDimensional ℝ Eu]
    {Φ : (Es × Eu) ≃L[ℝ] V} {T : ℤ → (V ≃L[ℝ] V)} {α β μ : ℝ}
    (hT : HasDiscreteConeField Φ T α β μ) :
    ∃ δ > 0, ∃ EuSub EsSub : ℤ → Submodule ℝ V,
      IsHyperbolicSubspaceSplitting T EuSub EsSub μ δ ∧
      (∀ i v, v ∈ EuSub i → ‖(Φ.symm v).1‖ ≤ α * ‖(Φ.symm v).2‖) ∧
      (∀ i v, v ∈ EsSub i → ‖(Φ.symm v).2‖ ≤ β * ‖(Φ.symm v).1‖) :=
  ⟨discreteConeSep Φ α β,
    discreteConeSep_pos Φ hT.alpha_pos hT.alpha_lt_one hT.beta_lt_one,
    discreteConeUnstable hT, discreteConeStable hT,
    isHyperbolicSubspaceSplitting_discreteCone hT,
    (discreteConeUnstable_spec hT).2.1, (discreteConeStable_spec hT).2.1⟩

end SplittingTheorem

section ConjugacyTransfer

private lemma cocycleFwd_conj {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : ℤ → (V ≃L[ℝ] V)) (S : ℤ → (W ≃L[ℝ] W)) (L : ℤ → (V ≃L[ℝ] W))
    (hconj : ∀ i, S i = (L i).symm.trans ((T i).trans (L (i + 1))))
    (m : ℤ) (n : ℕ) (w : W) :
    cocycleFwd S m n w = L (m + n) (cocycleFwd T m n ((L m).symm w)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cocycleFwd_succ, ih, hconj (m + n)]
    simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [← cocycleFwd_succ]
    congr 2; push_cast; ring

private lemma cocycleFwd_conj_symm {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : ℤ → (V ≃L[ℝ] V)) (S : ℤ → (W ≃L[ℝ] W)) (L : ℤ → (V ≃L[ℝ] W))
    (hconj : ∀ i, S i = (L i).symm.trans ((T i).trans (L (i + 1))))
    (m : ℤ) (n : ℕ) (w : W) :
    (cocycleFwd S m n).symm w = L m ((cocycleFwd T m n).symm ((L (m + n)).symm w)) := by
  apply (cocycleFwd S m n).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, cocycleFwd_conj T S L hconj,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

private lemma conj_norm_bound {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L₁ L₂ : V ≃L[ℝ] W} {C₁ C₂ r : ℝ} (hC₁ : 0 ≤ C₁) (hr : 0 ≤ r)
    (hL₁ : ‖(L₁ : V →L[ℝ] W)‖ ≤ C₁) (hL₂ : ‖(L₂.symm : W →L[ℝ] V)‖ ≤ C₂)
    {y x : V} (hyx : ‖y‖ ≤ r * ‖x‖) :
    ‖L₁ y‖ ≤ (C₁ * C₂) * r * ‖L₂ x‖ := by
  have h1 : ‖L₁ y‖ ≤ C₁ * ‖y‖ :=
    ((L₁ : V →L[ℝ] W).le_opNorm y).trans (mul_le_mul_of_nonneg_right hL₁ (norm_nonneg y))
  have h3 : ‖x‖ ≤ C₂ * ‖L₂ x‖ := by
    have hx_eq : x = L₂.symm (L₂ x) := (L₂.symm_apply_apply x).symm
    conv_lhs => rw [hx_eq]
    exact ((L₂.symm : W →L[ℝ] V).le_opNorm (L₂ x)).trans
      (mul_le_mul_of_nonneg_right hL₂ (norm_nonneg _))
  calc ‖L₁ y‖
      ≤ C₁ * (r * ‖x‖) := h1.trans (mul_le_mul_of_nonneg_left hyx hC₁)
    _ ≤ C₁ * (r * (C₂ * ‖L₂ x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hr) hC₁
    _ = (C₁ * C₂) * r * ‖L₂ x‖ := by ring

private lemma zpow_neg_nonneg_of_step_bound {V : Type*} [NormedAddCommGroup V]
    {μ : ℝ} {u y : V} (hu0 : u ≠ 0) (hstep : ‖y‖ ≤ μ ^ (-(1 : ℤ)) * ‖u‖) (n : ℕ) :
    0 ≤ μ ^ (-(n : ℤ)) := by
  have hnonneg : 0 ≤ μ ^ (-(1 : ℤ)) * ‖u‖ := (norm_nonneg y).trans hstep
  have hinv_nn : 0 ≤ μ⁻¹ := by
    simpa using nonneg_of_mul_nonneg_left hnonneg (norm_pos_iff.mpr hu0)
  exact zpow_nonneg (inv_nonneg.mp hinv_nn) _

/-- Transport of a bi-infinite hyperbolic subspace splitting `IsHyperbolicSubspaceSplitting T Eu Es
μ δ` along a uniformly bounded bi-infinite family of continuous linear equivalences
`L : ℤ → (V ≃L[ℝ] W)` conjugating `T` to `S`. -/
theorem IsHyperbolicSubspaceSplitting.conj
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T : ℤ → (V ≃L[ℝ] V)} {Eu Es : ℤ → Submodule ℝ V} {μ δ : ℝ}
    (h : IsHyperbolicSubspaceSplitting T Eu Es μ δ)
    {S : ℤ → (W ≃L[ℝ] W)} {L : ℤ → (V ≃L[ℝ] W)}
    (hconj : ∀ i, S i = (L i).symm.trans ((T i).trans (L (i + 1))))
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hL : ∀ i, ‖(L i : V →L[ℝ] W)‖ ≤ C₁)
    (hLsymm : ∀ i, ‖((L i).symm : W →L[ℝ] V)‖ ≤ C₂) :
    (∀ i, IsCompl (Submodule.map (L i : V →ₗ[ℝ] W) (Eu i))
      (Submodule.map (L i : V →ₗ[ℝ] W) (Es i))) ∧
    (∀ i, Submodule.map (S i : W →ₗ[ℝ] W) (Submodule.map (L i : V →ₗ[ℝ] W) (Eu i)) =
      Submodule.map (L (i + 1) : V →ₗ[ℝ] W) (Eu (i + 1))) ∧
    (∀ i, Submodule.map (S i : W →ₗ[ℝ] W) (Submodule.map (L i : V →ₗ[ℝ] W) (Es i)) =
      Submodule.map (L (i + 1) : V →ₗ[ℝ] W) (Es (i + 1))) ∧
    (∀ i (n : ℕ) v, v ∈ Submodule.map (L i : V →ₗ[ℝ] W) (Eu i) →
      ‖(cocycleFwd S (i - n) n).symm v‖ ≤ (C₁ * C₂) * μ ^ (- (n : ℤ)) * ‖v‖) ∧
    (∀ i (n : ℕ) v, v ∈ Submodule.map (L i : V →ₗ[ℝ] W) (Es i) →
      ‖cocycleFwd S i n v‖ ≤ (C₁ * C₂) * μ ^ (- (n : ℤ)) * ‖v‖) ∧
    (∀ i v w, v ∈ Submodule.map (L i : V →ₗ[ℝ] W) (Eu i) → ‖v‖ = 1 →
      w ∈ Submodule.map (L i : V →ₗ[ℝ] W) (Es i) → ‖w‖ = 1 → δ / (C₁ * C₂) ≤ ‖v - w‖) ∧
    (∀ i v w, v ∈ Submodule.map (L i : V →ₗ[ℝ] W) (Eu i) →
      w ∈ Submodule.map (L i : V →ₗ[ℝ] W) (Es i) →
      ‖v‖ ≤ (C₁ * C₂) * δ⁻¹ * ‖v + w‖ ∧ ‖w‖ ≤ (C₁ * C₂) * δ⁻¹ * ‖v + w‖) := by
  -- Step 1: Algebraic complementarity transfers across each isomorphism `L i`.
  have hcompl : ∀ i, IsCompl (Submodule.map (L i : V →ₗ[ℝ] W) (Eu i))
      (Submodule.map (L i : V →ₗ[ℝ] W) (Es i)) := by
    intro i
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    · rintro w ⟨u, hu, rfl⟩ ⟨s, hs, heq⟩
      have hus : u = s := (L i).injective heq.symm
      have hu0 : u = 0 := Submodule.disjoint_def.mp (h.isCompl i).disjoint u hu (hus ▸ hs)
      simp [hu0]
    · intro w _
      obtain ⟨u, hu, s, hs, hus⟩ := Submodule.mem_sup.mp
        ((h.isCompl i).sup_eq_top ▸ Submodule.mem_top (x := (L i).symm w))
      have hw : w = L i u + L i s := by
        rw [← map_add, hus, ContinuousLinearEquiv.apply_symm_apply]
      rw [hw]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hu) (Submodule.mem_map_of_mem hs)
  -- Step 2: Forward invariance of pushed-forward subspace families under `S`.
  have hmap_sub : ∀ (M : ℤ → Submodule ℝ V)
      (hM : ∀ i, Submodule.map (T i : V →ₗ[ℝ] V) (M i) = M (i + 1)) (i : ℤ),
      Submodule.map (S i : W →ₗ[ℝ] W) (Submodule.map (L i : V →ₗ[ℝ] W) (M i)) =
        Submodule.map (L (i + 1) : V →ₗ[ℝ] W) (M (i + 1)) := by
    intro M hM i
    rw [← hM i]
    ext w
    simp only [Submodule.mem_map, hconj i]
    exact ⟨by rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨T i u, ⟨u, hu, rfl⟩, by simp⟩,
      by rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨L i u, ⟨u, hu, rfl⟩, by simp⟩⟩
  -- Step 3: Exponential contraction bounds on pushed-forward unstable and stable subspaces.
  have hbwd : ∀ i (n : ℕ) v, v ∈ Submodule.map (L i : V →ₗ[ℝ] W) (Eu i) →
      ‖(cocycleFwd S (i - n) n).symm v‖ ≤ (C₁ * C₂) * μ ^ (- (n : ℤ)) * ‖v‖ := by
    rintro i n v ⟨u, hu, rfl⟩
    change ‖(cocycleFwd S (i - n) n).symm (L i u)‖ ≤
      (C₁ * C₂) * μ ^ (- (n : ℤ)) * ‖L i u‖
    rw [cocycleFwd_conj_symm T S L hconj, sub_add_cancel, ContinuousLinearEquiv.symm_apply_apply]
    by_cases hu0 : u = 0
    · subst hu0
      simp
    · exact conj_norm_bound hC₁.le
        (zpow_neg_nonneg_of_step_bound hu0 (h.bwd_contract_unstable i 1 u hu) n)
        (hL (i - n)) (hLsymm i) (h.bwd_contract_unstable i n u hu)
  have hfwd : ∀ i (n : ℕ) v, v ∈ Submodule.map (L i : V →ₗ[ℝ] W) (Es i) →
      ‖cocycleFwd S i n v‖ ≤ (C₁ * C₂) * μ ^ (- (n : ℤ)) * ‖v‖ := by
    rintro i n v ⟨u, hu, rfl⟩
    change ‖cocycleFwd S i n (L i u)‖ ≤ (C₁ * C₂) * μ ^ (- (n : ℤ)) * ‖L i u‖
    rw [cocycleFwd_conj T S L hconj, ContinuousLinearEquiv.symm_apply_apply]
    by_cases hu0 : u = 0
    · subst hu0
      simp
    · exact conj_norm_bound hC₁.le
        (zpow_neg_nonneg_of_step_bound hu0 (h.fwd_contract_stable i 1 u hu) n)
        (hL (i + n)) (hLsymm i) (h.fwd_contract_stable i n u hu)
  -- Step 4: Uniform projection and unit-vector separation bounds.
  have hproj : ∀ i v w, v ∈ Submodule.map (L i : V →ₗ[ℝ] W) (Eu i) →
      w ∈ Submodule.map (L i : V →ₗ[ℝ] W) (Es i) →
      ‖v‖ ≤ (C₁ * C₂) * δ⁻¹ * ‖v + w‖ ∧ ‖w‖ ≤ (C₁ * C₂) * δ⁻¹ * ‖v + w‖ := by
    rintro i v w ⟨u, hu, rfl⟩ ⟨s, hs, rfl⟩
    change ‖L i u‖ ≤ (C₁ * C₂) * δ⁻¹ * ‖L i u + L i s‖ ∧
      ‖L i s‖ ≤ (C₁ * C₂) * δ⁻¹ * ‖L i u + L i s‖
    obtain ⟨hpu, hps⟩ := h.proj_bound i u s hu hs
    have hδ_inv_nn : 0 ≤ δ⁻¹ := inv_nonneg.mpr h.delta_pos.le
    refine ⟨?_, ?_⟩
    · simpa only [map_add] using conj_norm_bound hC₁.le hδ_inv_nn (hL i) (hLsymm i) hpu
    · simpa only [map_add] using conj_norm_bound hC₁.le hδ_inv_nn (hL i) (hLsymm i) hps
  have hsep : ∀ i v w, v ∈ Submodule.map (L i : V →ₗ[ℝ] W) (Eu i) → ‖v‖ = 1 →
      w ∈ Submodule.map (L i : V →ₗ[ℝ] W) (Es i) → ‖w‖ = 1 → δ / (C₁ * C₂) ≤ ‖v - w‖ := by
    intro i v w hv hv1 hw _
    have hp := (hproj i v (-w) hv ((Submodule.map (L i : V →ₗ[ℝ] W) (Es i)).neg_mem hw)).1
    have hδ' : 0 < δ / (C₁ * C₂) := div_pos h.delta_pos (mul_pos hC₁ hC₂)
    have hinv : (δ / (C₁ * C₂))⁻¹ = (C₁ * C₂) * δ⁻¹ := by rw [inv_div]; ring
    rw [hv1, ← sub_eq_add_neg, ← hinv, one_le_inv_mul₀ hδ'] at hp
    exact hp
  exact ⟨hcompl, hmap_sub Eu h.map_unstable, hmap_sub Es h.map_stable, hbwd, hfwd, hsep, hproj⟩

end ConjugacyTransfer

section Witnesses

/-- Nonautonomous shear-perturbed hyperbolic continuous linear automorphism on `ℝ × ℝ` at step
`i : ℤ`, mapping `(x, y) ↦ (2⁻¹ * x, 2 * y + (1 / 4) * Real.sin i * x)`. -/
@[expose] noncomputable def shearHyperbolicCLE (i : ℤ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (2⁻¹ * p.1, 2 * p.2 + (1 / 4) * Real.sin i * p.1)
  invFun q := (2 * q.1, 2⁻¹ * q.2 - (1 / 4) * Real.sin i * q.1)
  left_inv p := by ext <;> ring
  right_inv q := by ext <;> ring
  map_add' p₁ p₂ := by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c p := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Evaluation of `Dynamics.shearHyperbolicCLE`. -/
@[simp]
lemma shearHyperbolicCLE_apply (i : ℤ) (p : ℝ × ℝ) :
    shearHyperbolicCLE i p = (2⁻¹ * p.1, 2 * p.2 + (1 / 4) * Real.sin i * p.1) := rfl

/-- Inverse evaluation of `Dynamics.shearHyperbolicCLE`. -/
@[simp]
lemma shearHyperbolicCLE_symm_apply (i : ℤ) (q : ℝ × ℝ) :
    (shearHyperbolicCLE i).symm q = (2 * q.1, 2⁻¹ * q.2 - (1 / 4) * Real.sin i * q.1) := rfl

private lemma shearHyperbolicCLE_snd_lower (i : ℤ) {p : ℝ × ℝ} (hp : |p.1| ≤ 1 / 2 * |p.2|) :
    (15 / 8 : ℝ) * |p.2| ≤ |2 * p.2 + (1 / 4) * Real.sin i * p.1| := by
  have hsin : |Real.sin i| ≤ 1 := Real.abs_sin_le_one i
  have h1 : 2 * |p.2| - |(1 / 4) * Real.sin i * p.1| ≤
      |2 * p.2 + (1 / 4) * Real.sin i * p.1| := by
    simpa [abs_mul] using abs_sub_abs_le_abs_sub (2 * p.2) (-((1 / 4) * Real.sin i * p.1))
  have h2 : |(1 / 4) * Real.sin i * p.1| ≤ (1 / 8 : ℝ) * |p.2| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    nlinarith [abs_nonneg p.1, abs_nonneg p.2]
  linarith

/-- The nonautonomous shear-perturbed cocycle `Dynamics.shearHyperbolicCLE` satisfies
`Dynamics.HasDiscreteConeField` with `α = 1 / 2`, `β = 1 / 2`, and `μ = 3 / 2`. -/
theorem hasDiscreteConeField_shearHyperbolicCLE :
    HasDiscreteConeField (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))
      shearHyperbolicCLE (1 / 2) (1 / 2) (3 / 2) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun i p hp ↦ ?_, fun i q hq ↦ ?_, fun i p hp ↦ ?_, fun i q hq ↦ ?_⟩
  · simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
      shearHyperbolicCLE_apply, Real.norm_eq_abs] at hp ⊢
    have htri := shearHyperbolicCLE_snd_lower i hp
    have hfst : |2⁻¹ * p.1| ≤ (1 / 4 : ℝ) * |p.2| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      linarith
    linarith [abs_nonneg p.2]
  · simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
      Real.norm_eq_abs, shearHyperbolicCLE_symm_apply] at hq ⊢
    have hsin : |Real.sin i| ≤ 1 := Real.abs_sin_le_one i
    have hsnd : |2⁻¹ * q.2 - (1 / 4) * Real.sin i * q.1| ≤ (1 / 2 : ℝ) * |q.1| := by
      have h1 : |2⁻¹ * q.2 - (1 / 4) * Real.sin i * q.1| ≤
          |2⁻¹ * q.2| + |(1 / 4) * Real.sin i * q.1| := abs_sub _ _
      have h2 : |2⁻¹ * q.2| ≤ (1 / 4 : ℝ) * |q.1| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
        linarith
      have h3 : |(1 / 4) * Real.sin i * q.1| ≤ (1 / 4 : ℝ) * |q.1| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        nlinarith [abs_nonneg q.1]
      linarith
    have hfst : (1 / 2 : ℝ) * |2 * q.1| = |q.1| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    linarith [abs_nonneg q.1]
  · simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
      Real.norm_eq_abs] at hp
    have hp_norm : ‖p‖ = |p.2| := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_eq_right (by linarith [abs_nonneg p.2])
    have hsnd : (3 / 2 : ℝ) * |p.2| ≤ |2 * p.2 + (1 / 4) * Real.sin i * p.1| := by
      linarith [shearHyperbolicCLE_snd_lower i hp, abs_nonneg p.2]
    rw [hp_norm]
    exact hsnd.trans (by simp [Prod.norm_def])
  · simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
      Real.norm_eq_abs] at hq
    have hq_norm : ‖q‖ = |q.1| := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_eq_left (by linarith [abs_nonneg q.1])
    have hfst : (3 / 2 : ℝ) * |q.1| ≤ |2 * q.1| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg q.1]
    rw [hq_norm]
    exact hfst.trans (by simp [Prod.norm_def])

/-- `[Nontrivial]` positive witness on `ℝ × ℝ`: `Dynamics.shearHyperbolicCLE` admits a bi-infinite
hyperbolic subspace splitting with nontrivial 1-dimensional subspaces `Eu i ≠ ⊥` and `Es i ≠ ⊥`,
and non-constant stable subspaces `∃ i, Es i ≠ Es 0`. -/
theorem exists_nontrivial_discreteConeSplitting :
    ∃ (T : ℤ → ((ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))) (δ : ℝ) (EuSub EsSub : ℤ → Submodule ℝ (ℝ × ℝ)),
      0 < δ ∧
      IsHyperbolicSubspaceSplitting T EuSub EsSub (3 / 2) δ ∧
      (∀ i, EuSub i ≠ ⊥ ∧ EsSub i ≠ ⊥) ∧
      (∃ i, EsSub i ≠ EsSub 0) := by
  have hT := hasDiscreteConeField_shearHyperbolicCLE
  refine ⟨shearHyperbolicCLE, discreteConeSep _ (1 / 2) (1 / 2),
    discreteConeUnstable hT, discreteConeStable hT,
    discreteConeSep_pos _ (by norm_num) (by norm_num) (by norm_num),
    isHyperbolicSubspaceSplitting_discreteCone hT, fun i ↦ ⟨?_, ?_⟩, ?_⟩
  -- Step 1: Both subspace families are 1-dimensional, hence nonzero at every step `i`.
  · intro hbot
    have hdim := (discreteConeUnstable_spec hT).2.2.1 i
    rw [hbot, finrank_bot, Module.finrank_self] at hdim
    exact one_ne_zero hdim.symm
  · intro hbot
    have hdim := (discreteConeStable_spec hT).2.2.1 i
    rw [hbot, finrank_bot, Module.finrank_self] at hdim
    exact one_ne_zero hdim.symm
  -- Step 2: A constant stable line would be a common eigenspace of `T 0` and `T 1`.
  · by_contra hconst
    push Not at hconst
    have hdim0 : Module.finrank ℝ (discreteConeStable hT 0) = 1 := by
      simpa using (discreteConeStable_spec hT).2.2.1 0
    have hne0 : discreteConeStable hT 0 ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hdim0; exact one_ne_zero hdim0.symm
    obtain ⟨w, hw0_mem, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne0
    have hcone0 := (discreteConeStable_spec hT).2.1 0 w hw0_mem
    simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
      Real.norm_eq_abs] at hcone0
    have hw_fst : w.1 ≠ 0 :=
      fun hf ↦ hw0 (Prod.ext hf (abs_nonpos_iff.mp (by simpa [hf] using hcone0)))
    have hsub : discreteConeStable hT 0 ≤ Submodule.span ℝ {w} :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw0_mem))
        (by rw [finrank_span_singleton hw0, hdim0])).ge
    have hmap0 : shearHyperbolicCLE 0 w ∈ discreteConeStable hT 0 := by
      rw [← hconst 1, show (1 : ℤ) = 0 + 1 from rfl, ← (discreteConeStable_spec hT).1 0]
      exact Submodule.mem_map_of_mem hw0_mem
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp (hsub hmap0)
    have hc₀1 : c₀ * w.1 = 2⁻¹ * w.1 := by simpa [smul_eq_mul] using congrArg Prod.fst hc₀
    have hc₀_eq : c₀ = 2⁻¹ := mul_right_cancel₀ hw_fst hc₀1
    have hc₀2 : c₀ * w.2 = 2 * w.2 := by
      simpa [smul_eq_mul, Real.sin_zero] using congrArg Prod.snd hc₀
    rw [hc₀_eq] at hc₀2
    have hw_snd : w.2 = 0 := by linarith
    have hmap1 : shearHyperbolicCLE 1 w ∈ discreteConeStable hT 0 := by
      rw [← hconst 2, show (2 : ℤ) = 1 + 1 from rfl, ← (discreteConeStable_spec hT).1 1, hconst 1]
      exact Submodule.mem_map_of_mem hw0_mem
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (hsub hmap1)
    have hc₁2 : c₁ * w.2 = 2 * w.2 + (1 / 4) * Real.sin 1 * w.1 := by
      simpa [smul_eq_mul] using congrArg Prod.snd hc₁
    rw [hw_snd, mul_zero, mul_zero, zero_add] at hc₁2
    have hsin1 : (5 / 6 : ℝ) < Real.sin 1 := by
      have hcube := Real.sin_gt_sub_cube zero_lt_one
      norm_num at hcube
      exact hcube
    have hprod0 : (1 / 4) * Real.sin 1 * w.1 = 0 := hc₁2.symm
    rcases mul_eq_zero.mp hprod0 with h14 | hw1
    · linarith
    · exact hw_fst hw1

/-- Sharpness witness for `μ = 1`: for any `Φ : (Es × Eu) ≃L[ℝ] V` and `α, β : ℝ`, the identity
cocycle `fun _ ↦ ContinuousLinearEquiv.refl ℝ V` fails `Dynamics.HasDiscreteConeField` at
`μ = 1`. -/
theorem not_hasDiscreteConeField_refl
    {Es Eu V : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Φ : (Es × Eu) ≃L[ℝ] V) (α β : ℝ) :
    ¬ HasDiscreteConeField Φ (fun _ ↦ ContinuousLinearEquiv.refl ℝ V) α β 1 :=
  fun h ↦ lt_irrefl 1 h.one_lt_mu

/-- Sharpness witness for `μ = 1`: on any nontrivial real normed space `V`, the identity cocycle
`fun _ ↦ ContinuousLinearEquiv.refl ℝ V` admits no `Dynamics.IsHyperbolicSubspaceSplitting` for
any rate `μ > 1` and any `δ : ℝ` (even though it preserves all cones and satisfies `1 * ‖v‖ ≤
‖T i v‖` at `μ = 1`). -/
theorem not_isHyperbolicSubspaceSplitting_refl
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    (EuSub EsSub : ℤ → Submodule ℝ V) {μ : ℝ} (hμ : 1 < μ) (δ : ℝ) :
    ¬ IsHyperbolicSubspaceSplitting (fun _ ↦ ContinuousLinearEquiv.refl ℝ V) EuSub EsSub μ δ := by
  intro h
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨u, hu, s, hs, hus⟩ := Submodule.mem_sup.mp
    ((h.isCompl 0).sup_eq_top ▸ Submodule.mem_top (x := v₀))
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  have hinv_lt : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ
  by_cases hu0 : u = 0
  · have hs0 : s ≠ 0 := fun hs0 ↦ hv₀ (by rw [← hus, hu0, hs0, add_zero])
    have hhs : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have hcon := h.fwd_contract_stable 0 1 s hs
    simp only [cocycleFwd_succ, cocycleFwd_zero, ContinuousLinearEquiv.refl_apply, Nat.cast_one,
      zpow_neg_one] at hcon
    linarith [mul_lt_of_lt_one_left hhs hinv_lt]
  · have hhu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hcon := h.bwd_contract_unstable 0 1 u hu
    simp only [cocycleFwd_symm_succ, cocycleFwd_zero, ContinuousLinearEquiv.refl_symm,
      ContinuousLinearEquiv.refl_apply, Nat.cast_one, zpow_neg_one] at hcon
    linarith [mul_lt_of_lt_one_left hhu hinv_lt]

/-- At `μ = 1`, the identity cocycle `fun _ ↦ ContinuousLinearEquiv.refl ℝ V` satisfies both
cone-invariance conditions and both non-strict norm bounds `1 * ‖v‖ ≤ ‖T i v‖` and
`1 * ‖v‖ ≤ ‖(T i).symm v‖` for all `α, β : ℝ`. -/
theorem refl_satisfies_unit_cone_bounds
    {Es Eu V : Type*} [NormedAddCommGroup Es] [NormedSpace ℝ Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Φ : (Es × Eu) ≃L[ℝ] V) (α β : ℝ) :
    (∀ (_ : ℤ) (v : V), ‖(Φ.symm v).1‖ ≤ α * ‖(Φ.symm v).2‖ →
      ‖(Φ.symm (ContinuousLinearEquiv.refl ℝ V v)).1‖ ≤
        α * ‖(Φ.symm (ContinuousLinearEquiv.refl ℝ V v)).2‖) ∧
    (∀ (_ : ℤ) (v : V), ‖(Φ.symm v).2‖ ≤ β * ‖(Φ.symm v).1‖ →
      ‖(Φ.symm ((ContinuousLinearEquiv.refl ℝ V).symm v)).2‖ ≤
        β * ‖(Φ.symm ((ContinuousLinearEquiv.refl ℝ V).symm v)).1‖) ∧
    (∀ (_ : ℤ) (v : V), ‖(Φ.symm v).1‖ ≤ α * ‖(Φ.symm v).2‖ →
      1 * ‖v‖ ≤ ‖ContinuousLinearEquiv.refl ℝ V v‖) ∧
    (∀ (_ : ℤ) (v : V), ‖(Φ.symm v).2‖ ≤ β * ‖(Φ.symm v).1‖ →
      1 * ‖v‖ ≤ ‖(ContinuousLinearEquiv.refl ℝ V).symm v‖) :=
  ⟨fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ v _ ↦ by simp, fun _ v _ ↦ by simp⟩

end Witnesses

end Dynamics
