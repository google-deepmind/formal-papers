/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.FenchelRockafellar

import PaperLib.Analysis.Variational.Ekeland
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Approximate Subdifferentials and the Brøndsted–Rockafellar Theorem

At boundary points of the effective domain where exact subgradients fail to exist (such as `0` for
`TauCeti.negSqrtRay`), approximate `ε`-subgradients (`ε > 0`) remain nonempty for every proper
lower semicontinuous convex functional on a real locally convex space. On a real Banach space,
Brøndsted and Rockafellar proved via Ekeland's variational principle and Moreau–Rockafellar
subdifferential calculus that every `ε`-subgradient can be simultaneously approximated within
primal radius `λ` and dual operator-norm radius `ε / λ` by an exact subgradient, forcing the
effective domain of the exact subdifferential `∂f` to be norm-dense in `dom(f)`.

## Main declarations

* `TauCeti.epsSubdifferential`: approximate `ε`-subdifferential `∂_{B, ε} f(x)` on any real dual
  pair `(E, F, B)`, with `TauCeti.epsSubdifferential_def`, `TauCeti.mem_epsSubdifferential_iff`,
  `TauCeti.mem_epsSubdifferential_coe_iff`, `TauCeti.mem_epsSubdifferential_ite_iff`, and
  `TauCeti.mem_epsSubdifferential_add_affine_iff`.
* `TauCeti.epsSubdifferential_zero`, `TauCeti.epsSubdifferential_eq_empty_of_neg`,
  `TauCeti.epsSubdifferential_mono`, `TauCeti.subdifferential_subset_epsSubdifferential`,
  `TauCeti.forall_pos_mem_epsSubdifferential_iff`, `TauCeti.iInter_pos_epsSubdifferential`:
  exactness at `ε = 0`, emptiness for `ε < 0`, monotonicity, and intersection recovery
  `⋂_{ε > 0} ∂_{B, ε} f(x) = ∂_B f(x)`.
* `TauCeti.mem_epsSubdifferential_iff_add_fenchelConjugate_le`,
  `TauCeti.mem_epsSubdifferential_iff_toReal_add_toReal_fenchelConjugate_le`,
  `TauCeti.mem_epsSubdifferential_fenchelConjugate_of_mem`,
  `TauCeti.mem_epsSubdifferential_fenchelConjugate_iff`: Fenchel–Young `ε`-slack characterization
  and primal–dual reciprocity for `0 ≤ ε`.
* `TauCeti.convex_epsSubdifferential`, `TauCeti.isClosed_epsSubdifferential`,
  `TauCeti.zero_mem_epsSubdifferential_iff`: convexity, weak closedness, and approximate global
  minimizer characterization `0 ∈ ∂_{B, ε} f(x) ↔ f(x) ∈ ℝ ∧ f(x) - ε ≤ ⨅ z, f z`.
* `TauCeti.nonempty_epsSubdifferential_of_pos`,
  `TauCeti.nonempty_epsSubdifferential_innerₗ_of_pos`: nonemptiness of `∂_ε f(x)` for `ε > 0` on
  real locally convex topological vector spaces and real Hilbert spaces.
* `TauCeti.brondsted_rockafellar`, `TauCeti.brondsted_rockafellar_sqrt`,
  `TauCeti.exists_mem_subdifferential_norm_sub_le`, `TauCeti.subset_closure_dom_subdifferential`,
  `TauCeti.closure_dom_subdifferential_eq`, `TauCeti.brondsted_rockafellar_innerₗ`,
  `TauCeti.brondsted_rockafellar_innerₗ_sqrt`,
  `TauCeti.exists_mem_subdifferential_innerₗ_norm_sub_le`,
  `TauCeti.subset_closure_dom_subdifferential_innerₗ`,
  `TauCeti.closure_dom_subdifferential_innerₗ_eq`: two-parameter and `√ε` Brøndsted–Rockafellar
  theorems and norm density of `dom(∂f)` in `dom(f)` on Banach and Hilbert spaces.
* `TauCeti.mem_epsSubdifferential_negSqrtRay_zero_iff`,
  `TauCeti.subdifferential_empty_and_epsSubdifferential_negSqrtRay_zero`,
  `TauCeti.exists_proper_norm_epsSubdifferential_witness`: boundary separation and `[Nontrivial E]`
  witnesses.

## References

* M. Marques Alves, *Variants of the A-HPE and large-step A-HPE algorithms for strongly convex
  problems with applications to accelerated high-order tensor methods*, arXiv:2102.02045 (2021)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set Topology
open scoped Pointwise RealInnerProductSpace

namespace TauCeti

/-! ### Private normed-space helper -/
section PrivateHelpers

private theorem opNorm_le_of_mem_subdifferential_mul_norm_sub {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) {x_star : E}
    {η : StrongDual ℝ E}
    (hη : η ∈ subdifferential (topDualPairing ℝ E).flip
      (fun z : E ↦ ((c * ‖z - x_star‖ : ℝ) : EReal)) x_star) :
    ‖η‖ ≤ c := by
  have hsub := (mem_subdifferential_coe_iff (topDualPairing ℝ E).flip
    (fun z : E ↦ c * ‖z - x_star‖)).1 hη
  refine ContinuousLinearMap.opNorm_le_bound η hc fun v ↦ ?_
  have h1 := hsub (x_star + v)
  have h2 := hsub (x_star - v)
  simp only [sub_self, norm_zero, mul_zero, zero_add, add_sub_cancel_left,
    LinearMap.flip_apply, topDualPairing_apply, sub_sub_cancel_left, map_neg, norm_neg,
    LinearMap.neg_apply] at h1 h2
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, h1⟩

end PrivateHelpers

/-! ### Approximate `ε`-subdifferentials on a real dual pair -/
section EpsSubdifferential

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The *approximate `ε`-subdifferential* `∂_{B, ε} f(x)` of `f : E → EReal` at `x : E` with
tolerance `ε : ℝ` and pairing `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`: the set of `y : F` such that `f x` is
finite and `f x + (B (x' - x) y - ε) ≤ f x'` for every `x' : E`. -/
def epsSubdifferential (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (ε : ℝ) (x : E) : Set F :=
  {y : F | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ x' : E, f x + ((B (x' - x) y - ε : ℝ) : EReal) ≤ f x'}

/-- The defining set-comprehension formula for `TauCeti.epsSubdifferential`. -/
theorem epsSubdifferential_def (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : E → EReal) (ε : ℝ) (x : E) :
    epsSubdifferential B f ε x =
      {y : F | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ x' : E, f x + ((B (x' - x) y - ε : ℝ) : EReal) ≤ f x'} :=
  (rfl)

variable (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} {ε ε₁ ε₂ : ℝ} {x : E} {y : F}

/-- Membership in `TauCeti.epsSubdifferential B f ε x`. -/
@[simp, grind =]
theorem mem_epsSubdifferential_iff :
    y ∈ epsSubdifferential B f ε x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ x' : E, f x + ((B (x' - x) y - ε : ℝ) : EReal) ≤ f x' :=
  (Iff.rfl)

/-- If `f` admits an `ε`-subgradient at `x`, then `f x ≠ ⊥`. -/
theorem ne_bot_of_mem_epsSubdifferential (h : y ∈ epsSubdifferential B f ε x) : f x ≠ ⊥ := h.1

/-- If `f` admits an `ε`-subgradient at `x`, then `f x ≠ ⊤`. -/
theorem ne_top_of_mem_epsSubdifferential (h : y ∈ epsSubdifferential B f ε x) : f x ≠ ⊤ := h.2.1

/-- The `ε`-subgradient minorant inequality `f x + (B (x' - x) y - ε) ≤ f x'`. -/
theorem add_sub_le_of_mem_epsSubdifferential (h : y ∈ epsSubdifferential B f ε x) (x' : E) :
    f x + ((B (x' - x) y - ε : ℝ) : EReal) ≤ f x' :=
  h.2.2 x'

/-- Any functional admitting an `ε`-subgradient somewhere never takes the value `⊥`. -/
theorem apply_ne_bot_of_mem_epsSubdifferential (h : y ∈ epsSubdifferential B f ε x) (x' : E) :
    f x' ≠ ⊥ := by
  intro hx'
  have hle := add_sub_le_of_mem_epsSubdifferential B h x'
  rw [hx', le_bot_iff, EReal.add_eq_bot_iff] at hle
  exact hle.elim h.1 (EReal.coe_ne_bot _)

/-- `∂_{B, ε} f(x)` is empty whenever `f x = ⊥`. -/
theorem epsSubdifferential_eq_empty_of_eq_bot (h : f x = ⊥) :
    epsSubdifferential B f ε x = ∅ :=
  eq_empty_of_forall_notMem fun _ hy ↦ hy.1 h

/-- `∂_{B, ε} f(x)` is empty whenever `f x = ⊤`. -/
theorem epsSubdifferential_eq_empty_of_eq_top (h : f x = ⊤) :
    epsSubdifferential B f ε x = ∅ :=
  eq_empty_of_forall_notMem fun _ hy ↦ hy.2.1 h

/-- For a real-valued function `u : E → ℝ`, membership in `∂_{B, ε} u(x)` reduces to the real
`ε`-subgradient inequality `∀ x', u x + B (x' - x) y - ε ≤ u x'`. -/
theorem mem_epsSubdifferential_coe_iff (u : E → ℝ) :
    y ∈ epsSubdifferential B (fun z ↦ (u z : EReal)) ε x ↔
      ∀ x' : E, u x + B (x' - x) y - ε ≤ u x' := by
  simp only [mem_epsSubdifferential_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, ← EReal.coe_add, EReal.coe_le_coe_iff, add_sub_assoc]

/-- For a real function `u` extended by `⊤` outside `Ω`, `y ∈ ∂_{B, ε} f(x)` at `x ∈ Ω` holds iff
`u x + B (x' - x) y - ε ≤ u x'` for every `x' ∈ Ω`. -/
theorem mem_epsSubdifferential_ite_iff {Ω : Set E} [DecidablePred (· ∈ Ω)] {u : E → ℝ}
    (hx : x ∈ Ω) :
    y ∈ epsSubdifferential B (fun z ↦ if z ∈ Ω then (u z : EReal) else ⊤) ε x ↔
      ∀ x' ∈ Ω, u x + B (x' - x) y - ε ≤ u x' := by
  simp only [mem_epsSubdifferential_iff, hx, ↓reduceIte, ne_eq, EReal.coe_ne_bot,
    EReal.coe_ne_top, not_false_eq_true, true_and]
  refine ⟨fun h x' hx' ↦ by
    simpa only [hx', ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff, add_sub_assoc] using h x',
    fun h x' ↦ ?_⟩
  by_cases hx' : x' ∈ Ω
  · simpa only [hx', ↓reduceIte, ← EReal.coe_add, EReal.coe_le_coe_iff, add_sub_assoc]
      using h x' hx'
  · simp [hx']

/-- If `∀ x', f x' ≠ ⊥` and `f x ≠ ⊤`, membership in `∂_{B, ε} f(x)` is equivalent to the real
inequality `(f x).toReal + B (x' - x) y - ε ≤ (f x').toReal` across `{x' | f x' ≠ ⊤}`. -/
theorem mem_epsSubdifferential_iff_forall_toReal_add_sub_le (hbot : ∀ x', f x' ≠ ⊥)
    (hx : f x ≠ ⊤) :
    y ∈ epsSubdifferential B f ε x ↔
      ∀ x' : E, f x' ≠ ⊤ → (f x).toReal + B (x' - x) y - ε ≤ (f x').toReal := by
  have key (x' : E) (hx' : f x' ≠ ⊤) :
      (f x + ((B (x' - x) y - ε : ℝ) : EReal) ≤ f x' ↔
        (f x).toReal + B (x' - x) y - ε ≤ (f x').toReal) := by
    conv_lhs => rw [← EReal.coe_toReal hx (hbot x), ← EReal.coe_toReal hx' (hbot x')]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, add_sub_assoc]
  rw [mem_epsSubdifferential_iff]
  refine ⟨fun h x' hx' ↦ (key x' hx').1 (h.2.2 x'), fun h ↦ ⟨hbot x, hx, fun x' ↦ ?_⟩⟩
  rcases eq_or_ne (f x') ⊤ with hx' | hx'
  · rw [hx']; exact le_top
  · exact (key x' hx').2 (h x' hx')

/-- Real-representative `ε`-subgradient inequality on the effective domain. -/
theorem toReal_add_sub_le_toReal_of_mem_epsSubdifferential
    (h : y ∈ epsSubdifferential B f ε x) {x' : E} (hx' : f x' ≠ ⊤) :
    (f x).toReal + B (x' - x) y - ε ≤ (f x').toReal :=
  (mem_epsSubdifferential_iff_forall_toReal_add_sub_le B
    (apply_ne_bot_of_mem_epsSubdifferential B h) h.2.1).1 h x' hx'

/-! ### Calculus, monotonicity, intersection recovery, and Fenchel–Young `ε`-slack -/

/-- At `ε = 0`, `TauCeti.epsSubdifferential` coincides with `TauCeti.subdifferential`. -/
@[simp]
theorem epsSubdifferential_zero (f : E → EReal) (x : E) :
    epsSubdifferential B f 0 x = subdifferential B f x := by
  ext z; simp [mem_epsSubdifferential_iff, mem_subdifferential_iff]

/-- Any `ε`-subgradient forces `0 ≤ ε`. -/
theorem nonneg_of_mem_epsSubdifferential (h : y ∈ epsSubdifferential B f ε x) : 0 ≤ ε := by
  have hself := toReal_add_sub_le_toReal_of_mem_epsSubdifferential B h h.2.1
  simp only [sub_self, map_zero, LinearMap.zero_apply, add_zero] at hself
  linarith

/-- For `ε < 0`, `∂_{B, ε} f(x)` is empty. -/
theorem epsSubdifferential_eq_empty_of_neg (hε : ε < 0) (f : E → EReal) (x : E) :
    epsSubdifferential B f ε x = ∅ :=
  eq_empty_of_forall_notMem fun _ hy ↦ (not_le_of_gt hε) (nonneg_of_mem_epsSubdifferential B hy)

/-- `∂_{B, ε} f(x)` is monotone in the tolerance `ε`. -/
@[gcongr]
theorem epsSubdifferential_mono (hε : ε₁ ≤ ε₂) :
    epsSubdifferential B f ε₁ x ⊆ epsSubdifferential B f ε₂ x := by
  intro z hz
  refine ⟨hz.1, hz.2.1, fun x' ↦ le_trans (add_le_add le_rfl ?_) (hz.2.2 x')⟩
  exact EReal.coe_le_coe_iff.2 (by linarith)

/-- For `0 ≤ ε`, every exact subgradient is an `ε`-subgradient (`∂_B f(x) ⊆ ∂_{B, ε} f(x)`). -/
theorem subdifferential_subset_epsSubdifferential (hε : 0 ≤ ε) :
    subdifferential B f x ⊆ epsSubdifferential B f ε x := by
  rw [← epsSubdifferential_zero B f x]; exact epsSubdifferential_mono B hε

/-- A dual element belongs to `∂_{B, ε} f(x)` for every `ε > 0` if and only if it belongs to the
exact subdifferential `∂_B f(x)`. -/
theorem forall_pos_mem_epsSubdifferential_iff :
    (∀ δ : ℝ, 0 < δ → y ∈ epsSubdifferential B f δ x) ↔ y ∈ subdifferential B f x := by
  refine ⟨fun h ↦ ?_, fun h δ hδ ↦ subdifferential_subset_epsSubdifferential B hδ.le h⟩
  obtain ⟨hbot, htop, -⟩ := h 1 one_pos
  have hf_bot := apply_ne_bot_of_mem_epsSubdifferential B (h 1 one_pos)
  refine (mem_subdifferential_iff_forall_toReal_add_le B hf_bot htop).2 fun x' hx' ↦ ?_
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hδ' := toReal_add_sub_le_toReal_of_mem_epsSubdifferential B (h δ hδ) hx'
  linarith

/-- **Intersection recovery of the exact subdifferential**:
`⋂_{ε > 0} ∂_{B, ε} f(x) = ∂_B f(x)`. -/
theorem iInter_pos_epsSubdifferential (f : E → EReal) (x : E) :
    (⋂ ε : {ε : ℝ // 0 < ε}, epsSubdifferential B f ε.val x) = subdifferential B f x := by
  ext z; simp only [mem_iInter, Subtype.forall]
  exact forall_pos_mem_epsSubdifferential_iff B

/-- When `f x = r` is real, `y ∈ ∂_{B, ε} f(x)` iff `B x' y - f x' ≤ B x y - r + ε` for all `x'`. -/
theorem mem_epsSubdifferential_iff_forall_sub_le {r : ℝ} (hr : f x = r) :
    y ∈ epsSubdifferential B f ε x ↔
      ∀ x' : E, (B x' y : EReal) - f x' ≤ ((B x y - r + ε : ℝ) : EReal) := by
  rw [mem_epsSubdifferential_iff, hr]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and]
  refine forall_congr' fun x' ↦ ?_
  rw [EReal.coe_sub_le_comm, ← EReal.coe_add, ← EReal.coe_sub, map_sub, LinearMap.sub_apply]
  have hid : r + (B x' y - B x y - ε) = B x' y - (B x y - r + ε) := by ring
  rw [hid]

/-- Any `ε`-subgradient `y ∈ ∂_{B, ε} f(x)` lies in the effective domain of `f⋆` (`f⋆ y ≠ ⊤`). -/
theorem fenchelConjugate_ne_top_of_mem_epsSubdifferential (h : y ∈ epsSubdifferential B f ε x) :
    fenchelConjugate B f y ≠ ⊤ := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal h.2.1 h.1).symm⟩
  exact ne_top_of_le_ne_top (EReal.coe_ne_top (B x y - r + ε))
    (fenchelConjugate_le B ((mem_epsSubdifferential_iff_forall_sub_le B hr).1 h))

/-- **Fenchel–Young `ε`-slack characterization**: `y ∈ ∂_{B, ε} f(x)` if and only if `f x` is
finite and `f x + f⋆ y ≤ B x y + ε` (which automatically forces `0 ≤ ε`). -/
theorem mem_epsSubdifferential_iff_add_fenchelConjugate_le :
    y ∈ epsSubdifferential B f ε x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ f x + fenchelConjugate B f y ≤ ((B x y + ε : ℝ) : EReal) := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal h.2.1 h.1).symm⟩
    have hconj : fenchelConjugate B f y ≤ ((B x y - r + ε : ℝ) : EReal) :=
      fenchelConjugate_le B ((mem_epsSubdifferential_iff_forall_sub_le B hr).1 h)
    refine ⟨h.1, h.2.1, ?_⟩
    rw [hr]
    calc (r : EReal) + fenchelConjugate B f y
        ≤ (r : EReal) + ((B x y - r + ε : ℝ) : EReal) := add_le_add le_rfl hconj
      _ = ((B x y + ε : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
  · rintro ⟨hbot, htop, hfy⟩
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
    have hfb := fenchelConjugate_ne_bot B htop y
    have hft : fenchelConjugate B f y ≠ ⊤ := fun ht ↦
      EReal.coe_ne_top (B x y + ε) (top_le_iff.1 ((EReal.add_top_of_ne_bot hbot ▸ ht ▸ hfy)))
    obtain ⟨s, hs⟩ : ∃ s : ℝ, fenchelConjugate B f y = s :=
      ⟨(fenchelConjugate B f y).toReal, (EReal.coe_toReal hft hfb).symm⟩
    rw [hr, hs, ← EReal.coe_add, EReal.coe_le_coe_iff] at hfy
    refine (mem_epsSubdifferential_iff_forall_sub_le B hr).2 fun x' ↦ ?_
    refine (sub_le_fenchelConjugate B f x' y).trans ?_
    rw [hs, EReal.coe_le_coe_iff]; linarith

/-- Real-representative Fenchel–Young `ε`-slack characterization: `y ∈ ∂_{B, ε} f(x)` iff `f x` and
`f⋆ y` are finite and `(f x).toReal + (f⋆ y).toReal ≤ B x y + ε`. -/
theorem mem_epsSubdifferential_iff_toReal_add_toReal_fenchelConjugate_le :
    y ∈ epsSubdifferential B f ε x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ fenchelConjugate B f y ≠ ⊤ ∧
        (f x).toReal + (fenchelConjugate B f y).toReal ≤ B x y + ε := by
  constructor
  · intro h
    have hft := fenchelConjugate_ne_top_of_mem_epsSubdifferential B h
    have hfb := fenchelConjugate_ne_bot B h.2.1 y
    have hfy := ((mem_epsSubdifferential_iff_add_fenchelConjugate_le B).1 h).2.2
    rw [← EReal.coe_toReal h.2.1 h.1, ← EReal.coe_toReal hft hfb,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hfy
    exact ⟨h.1, h.2.1, hft, hfy⟩
  · rintro ⟨hbot, htop, hft, hreal⟩
    have hfb := fenchelConjugate_ne_bot B htop y
    refine (mem_epsSubdifferential_iff_add_fenchelConjugate_le B).2 ⟨hbot, htop, ?_⟩
    rw [← EReal.coe_toReal htop hbot, ← EReal.coe_toReal hft hfb,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hreal

/-! ### Convexity, weak closedness, and approximate global minimizers -/

/-- Where `f x = r` is real, `∂_{B, ε} f(x)` is an intersection of affine half-space constraints. -/
theorem epsSubdifferential_eq_iInter {r : ℝ} (hr : f x = r) :
    epsSubdifferential B f ε x =
      ⋂ x' : E, {y : F | ((r + (B (x' - x) y - ε) : ℝ) : EReal) ≤ f x'} := by
  ext z
  simp only [mem_epsSubdifferential_iff, hr, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, mem_iInter, mem_ofPred_eq, EReal.coe_add]

/-- For every `ε : ℝ`, `∂_{B, ε} f(x)` is convex in `F`. -/
theorem convex_epsSubdifferential (f : E → EReal) (ε : ℝ) (x : E) :
    Convex ℝ (epsSubdifferential B f ε x) := by
  rcases eq_or_ne (f x) ⊥ with hbot | hbot
  · rw [epsSubdifferential_eq_empty_of_eq_bot B hbot]; exact convex_empty
  rcases eq_or_ne (f x) ⊤ with htop | htop
  · rw [epsSubdifferential_eq_empty_of_eq_top B htop]; exact convex_empty
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
  rw [epsSubdifferential_eq_iInter B hr]
  refine convex_iInter fun x' ↦ ?_
  generalize f x' = w
  induction w with
  | bot => simp only [le_bot_iff, EReal.coe_ne_bot, ofPred_false]; exact convex_empty
  | coe s =>
    have heq : {y : F | ((r + (B (x' - x) y - ε) : ℝ) : EReal) ≤ (s : EReal)} =
        {y : F | B (x' - x) y ≤ s - r + ε} := by
      ext y; simp only [mem_ofPred_eq, EReal.coe_le_coe_iff]; constructor <;> intro h <;> linarith
    rw [heq]; exact convex_halfSpace_le (B (x' - x)).isLinear (s - r + ε)
  | top => simp only [le_top, ofPred_true]; exact convex_univ

/-- `∂_{B, ε} f(x)` is closed in `F` for every topology making each `y ↦ B z y` continuous. -/
theorem isClosed_epsSubdifferential [TopologicalSpace F] (hB : ∀ z : E, Continuous (B z))
    (f : E → EReal) (ε : ℝ) (x : E) : IsClosed (epsSubdifferential B f ε x) := by
  rcases eq_or_ne (f x) ⊥ with hbot | hbot
  · rw [epsSubdifferential_eq_empty_of_eq_bot B hbot]; exact isClosed_empty
  rcases eq_or_ne (f x) ⊤ with htop | htop
  · rw [epsSubdifferential_eq_empty_of_eq_top B htop]; exact isClosed_empty
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
  rw [epsSubdifferential_eq_iInter B hr]
  exact isClosed_iInter fun x' ↦ isClosed_le
    (continuous_coe_real_ereal.comp (continuous_const.add ((hB _).sub continuous_const)))
    continuous_const

/-- **Approximate global minimizer characterization**: `0 ∈ ∂_{B, ε} f(x)` holds if and only if
`f x` is finite and `f x - ε ≤ ⨅ z : E, f z` (which automatically forces `0 ≤ ε`). -/
theorem zero_mem_epsSubdifferential_iff :
    (0 : F) ∈ epsSubdifferential B f ε x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ f x - (ε : EReal) ≤ ⨅ z : E, f z := by
  rw [mem_epsSubdifferential_iff, le_iInf_iff]
  simp only [map_zero, zero_sub, EReal.coe_neg, ← sub_eq_add_neg]

/-- For a proper functional `f`, `0 ∈ ∂_{B, ε} f(x)` iff `f x ≠ ⊤` and `f x - ε ≤ ⨅ z, f z`. -/
theorem zero_mem_epsSubdifferential_iff_isProper (hf : IsProper f) :
    (0 : F) ∈ epsSubdifferential B f ε x ↔ f x ≠ ⊤ ∧ f x - (ε : EReal) ≤ ⨅ z : E, f z := by
  rw [zero_mem_epsSubdifferential_iff]; exact and_iff_right (hf.ne_bot x)

end EpsSubdifferential

/-! ### Affine shifts and conjugate `ε`-subgradient reciprocity -/
section AffineAndReciprocity

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {f : E → EReal} {ε : ℝ} {x : E} {y : F}

/-- Adding the affine function `z ↦ B z q + c` shifts `∂_{B, ε} f(x)` by `q`. -/
theorem mem_epsSubdifferential_add_affine_iff (q : F) (c : ℝ) :
    y ∈ epsSubdifferential B (fun z ↦ f z + ((B z q + c : ℝ) : EReal)) ε x ↔
      y - q ∈ epsSubdifferential B f ε x := by
  rcases eq_or_ne (f x) ⊥ with hbot | hbot
  · simp [hbot]
  rcases eq_or_ne (f x) ⊤ with htop | htop
  · simp [htop]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, f x = r := ⟨(f x).toReal, (EReal.coe_toReal htop hbot).symm⟩
  simp only [mem_epsSubdifferential_iff, hr, ← EReal.coe_add, ne_eq, EReal.coe_ne_bot,
    EReal.coe_ne_top, not_false_eq_true, true_and]
  refine forall_congr' fun x' ↦ ?_
  generalize f x' = w
  induction w with
  | bot => simp only [EReal.bot_add, le_bot_iff, EReal.coe_ne_bot]
  | top => simp only [EReal.top_add_coe, le_top]
  | coe s =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    simp only [map_sub, LinearMap.sub_apply]
    constructor <;> intro h <;> linarith

/-- **Conjugate `ε`-subgradient reciprocity**: if `y ∈ ∂_{B, ε} f(x)`, then
`x ∈ ∂_{B.flip, ε} (f⋆)(y)` (noting `y ∈ ∂_{B, ε} f(x)` already implies `0 ≤ ε`). -/
theorem mem_epsSubdifferential_fenchelConjugate_of_mem
    (h : y ∈ epsSubdifferential B f ε x) :
    x ∈ epsSubdifferential B.flip (fenchelConjugate B f) ε y := by
  have hy_bot : fenchelConjugate B f y ≠ ⊥ := fenchelConjugate_ne_bot B h.2.1 y
  have hy_top : fenchelConjugate B f y ≠ ⊤ := fenchelConjugate_ne_top_of_mem_epsSubdifferential B h
  have hfy := ((mem_epsSubdifferential_iff_add_fenchelConjugate_le B).1 h).2.2
  refine (mem_epsSubdifferential_iff_add_fenchelConjugate_le B.flip).2 ⟨hy_bot, hy_top, ?_⟩
  rw [LinearMap.flip_apply]
  calc fenchelConjugate B f y + fenchelConjugate B.flip (fenchelConjugate B f) x
      ≤ fenchelConjugate B f y + f x :=
        add_le_add le_rfl (fenchelConjugate_flip_fenchelConjugate_le B f x)
    _ = f x + fenchelConjugate B f y := add_comm _ _
    _ ≤ ((B x y + ε : ℝ) : EReal) := hfy

/-- **Two-way conjugate `ε`-subgradient reciprocity** at any point where `f⋆⋆ x = f x`:
`x ∈ ∂_{B.flip, ε} (f⋆)(y) ↔ y ∈ ∂_{B, ε} f(x)`. -/
theorem mem_epsSubdifferential_fenchelConjugate_iff
    (hx : fenchelConjugate B.flip (fenchelConjugate B f) x = f x) :
    x ∈ epsSubdifferential B.flip (fenchelConjugate B f) ε y ↔
      y ∈ epsSubdifferential B f ε x := by
  refine ⟨fun h ↦ ?_, mem_epsSubdifferential_fenchelConjugate_of_mem B⟩
  have h' := mem_epsSubdifferential_fenchelConjugate_of_mem B.flip h
  have hflip : B.flip.flip = B := rfl
  rw [hflip] at h'
  rcases eq_or_ne (f x) ⊥ with hbot | hbot
  · exfalso; rw [← hx] at hbot; exact h'.1 hbot
  rcases eq_or_ne (f x) ⊤ with htop | htop
  · exfalso; rw [← hx] at htop; exact h'.2.1 htop
  refine ⟨hbot, htop, fun x' ↦ ?_⟩
  have hx' := h'.2.2 x'
  rw [hx] at hx'
  exact hx'.trans (fenchelConjugate_flip_fenchelConjugate_le B f x')

end AffineAndReciprocity

/-! ### Nonemptiness of `∂_ε f(x)` (`ε > 0`) on locally convex spaces -/
section LocallyConvexNonempty

/-- **Nonemptiness of `∂_ε f(x)` on a real locally convex space.** If `f : E → EReal` has convex
real epigraph, is lower semicontinuous, never takes `⊥`, and `f x ≠ ⊤`, then for every `ε > 0`
the approximate subdifferential `epsSubdifferential (topDualPairing ℝ E).flip f ε x` is nonempty. -/
theorem nonempty_epsSubdifferential_of_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {f : E → EReal} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ z : E, f z ≠ ⊥) {x : E} (hx : f x ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    (epsSubdifferential (topDualPairing ℝ E).flip f ε x).Nonempty := by
  set r : ℝ := (f x).toReal
  have hfx_eq : f x = (r : EReal) := (EReal.coe_toReal hx (hbot x)).symm
  have hlt : ((r - ε : ℝ) : EReal) < f x := by rw [hfx_eq, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨ℓ, c, hle, heq_x⟩ := exists_affine_le_of_lt hf hlsc hbot hlt
  refine ⟨ℓ, hbot x, hx, fun x' ↦ ?_⟩
  rw [hfx_eq, ← EReal.coe_add, LinearMap.flip_apply, topDualPairing_apply, map_sub]
  have hlin : r + (ℓ x' - ℓ x - ε) = ℓ x' + c := by linarith
  rw [hlin]; exact hle x'

/-- **Hilbert-space `ε`-subdifferential translation** via `InnerProductSpace.toDual`. -/
theorem mem_epsSubdifferential_topDualPairing_toDual_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal} {ε : ℝ} {x y : H} :
    InnerProductSpace.toDual ℝ H y ∈ epsSubdifferential (topDualPairing ℝ H).flip f ε x ↔
      y ∈ epsSubdifferential (innerₗ H) f ε x := by
  simp [mem_epsSubdifferential_iff, LinearMap.flip_apply, topDualPairing_apply,
    InnerProductSpace.toDual_apply_apply, innerₗ_apply_apply, real_inner_comm]

/-- **Nonemptiness of `∂_ε f(x)` (`ε > 0`) on a real Hilbert space** for `innerₗ H`. -/
theorem nonempty_epsSubdifferential_innerₗ_of_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hlsc : LowerSemicontinuous f)
    (hbot : ∀ z : H, f z ≠ ⊥) {x : H} (hx : f x ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    (epsSubdifferential (innerₗ H) f ε x).Nonempty := by
  obtain ⟨ℓ, hℓ⟩ := nonempty_epsSubdifferential_of_pos hf hlsc hbot hx hε
  refine ⟨(InnerProductSpace.toDual ℝ H).symm ℓ, ?_⟩
  rw [← mem_epsSubdifferential_topDualPairing_toDual_iff,
    (InnerProductSpace.toDual ℝ H).apply_symm_apply]
  exact hℓ

end LocallyConvexNonempty

/-! ### The Brøndsted–Rockafellar theorem and effective-domain density on Banach spaces -/
section BrondstedRockafellarBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Two-parameter Brøndsted–Rockafellar theorem on a real Banach space.** Let `f : E → EReal` be
proper, lower semicontinuous, and have convex real epigraph. For every `ε > 0`, every `lam > 0`,
every `x₀ : E`, and every `ℓ₀ ∈ ∂_ε f(x₀)`, there exist `x_star : E` with `f x_star ≠ ⊤` and an
exact subgradient `ℓ_star ∈ ∂f(x_star)` satisfying `‖x_star - x₀‖ ≤ lam`,
`‖ℓ_star - ℓ₀‖ ≤ ε / lam`, and `|(f x_star).toReal - (f x₀).toReal| ≤ ε + lam * ‖ℓ₀‖`. -/
theorem brondsted_rockafellar {f : E → EReal} (hf_prop : IsProper f)
    (hlsc : LowerSemicontinuous f) (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) {x₀ : E} {ℓ₀ : StrongDual ℝ E}
    (hℓ₀ : ℓ₀ ∈ epsSubdifferential (topDualPairing ℝ E).flip f ε x₀) :
    ∃ (x_star : E) (ℓ_star : StrongDual ℝ E),
      f x_star ≠ ⊤ ∧
      ℓ_star ∈ subdifferential (topDualPairing ℝ E).flip f x_star ∧
      ‖x_star - x₀‖ ≤ lam ∧
      ‖ℓ_star - ℓ₀‖ ≤ ε / lam ∧
      |(f x_star).toReal - (f x₀).toReal| ≤ ε + lam * ‖ℓ₀‖ := by
  have hfx₀_bot : f x₀ ≠ ⊥ := hℓ₀.1
  have hfx₀_top : f x₀ ≠ ⊤ := hℓ₀.2.1
  have hf_bot : ∀ z, f z ≠ ⊥ := hf_prop.ne_bot
  let h : E → EReal := fun z ↦ f z - (ℓ₀ z : EReal)
  have hh_bot (z : E) : h z ≠ ⊥ := by
    simpa only [h, sub_eq_add_neg, ← EReal.coe_neg, ne_eq, EReal.add_eq_bot_iff,
      EReal.coe_ne_bot, or_false] using hf_bot z
  have hhx₀_top : h x₀ ≠ ⊤ := by
    simpa only [h, sub_eq_add_neg, ← EReal.coe_neg] using
      EReal.add_ne_top hfx₀_top (EReal.coe_ne_top _)
  have hh_prop : IsProper h := isProper_iff.2 ⟨hh_bot, x₀, hhx₀_top⟩
  have hh_lsc : LowerSemicontinuous h := by
    simpa only [h, Function.comp_apply, Pi.neg_apply, EReal.coe_neg, ← sub_eq_add_neg] using
      hlsc.add' (continuous_coe_real_ereal.comp ℓ₀.continuous.neg).lowerSemicontinuous
        fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2} := (convex_epigraph_sub_dual_iff f ℓ₀).2 hf
  set fx₀ : ℝ := (f x₀).toReal
  have hfx₀_coe : f x₀ = (fx₀ : EReal) := (EReal.coe_toReal hfx₀_top hfx₀_bot).symm
  set r₀ : ℝ := fx₀ - ℓ₀ x₀
  have hhx₀_eq : h x₀ = (r₀ : EReal) := by
    change f x₀ - (ℓ₀ x₀ : EReal) = ((fx₀ - ℓ₀ x₀ : ℝ) : EReal)
    rw [hfx₀_coe, EReal.coe_sub]
  have hh_lower (z : E) : ((r₀ - ε : ℝ) : EReal) ≤ h z := by
    rcases eq_or_ne (f z) ⊤ with hfz | hfz
    · simp [h, hfz]
    · have hsub := toReal_add_sub_le_toReal_of_mem_epsSubdifferential
        (topDualPairing ℝ E).flip hℓ₀ hfz
      rw [LinearMap.flip_apply, topDualPairing_apply, map_sub] at hsub
      set fz_val : ℝ := (f z).toReal
      have hfz_coe : f z = (fz_val : EReal) := (EReal.coe_toReal hfz (hf_bot z)).symm
      change ((r₀ - ε : ℝ) : EReal) ≤ f z - (ℓ₀ z : EReal)
      rw [hfz_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  let C : Set E := {z : E | h z ≤ (r₀ : EReal)}
  have hC_closed : IsClosed C := hh_lsc.isClosed_preimage (r₀ : EReal)
  have hx₀C : x₀ ∈ C := by simp [C, hhx₀_eq]
  let φ : E → ℝ := fun z ↦ (h z).toReal
  have hφ_eq_on {z : E} (hz : z ∈ C) : (φ z : EReal) = h z :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top r₀) hz) (hh_bot z)
  have hφx₀ : φ x₀ = r₀ := EReal.coe_eq_coe_iff.1 ((hφ_eq_on hx₀C).trans hhx₀_eq)
  have hφ_lower_on {z : E} (hz : z ∈ C) : r₀ - ε ≤ φ z := by
    have h1 := hh_lower z; rwa [← hφ_eq_on hz, EReal.coe_le_coe_iff] at h1
  have hφ_bdd : BddBelow (φ '' C) := ⟨r₀ - ε, by rintro _ ⟨z, hz, rfl⟩; exact hφ_lower_on hz⟩
  have hφ_min : φ x₀ ≤ sInf (φ '' C) + ε := by
    have hle : r₀ - ε ≤ sInf (φ '' C) :=
      le_csInf ⟨φ x₀, mem_image_of_mem φ hx₀C⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hφ_lower_on hz)
    linarith [hφx₀]
  have hφ_lsc : LowerSemicontinuousOn φ C := by
    rw [lowerSemicontinuousOn_iff_preimage_Iic]; intro b
    refine ⟨h ⁻¹' Iic (b : EReal), hh_lsc.isClosed_preimage (b : EReal), ?_⟩
    ext z; simp only [mem_inter_iff, mem_preimage, mem_Iic]
    refine ⟨fun ⟨hzC, hzb⟩ ↦ ⟨hzC, ?_⟩, fun ⟨hzC, hzb⟩ ↦ ⟨hzC, ?_⟩⟩
    · rw [← hφ_eq_on hzC, EReal.coe_le_coe_iff]; exact hzb
    · rwa [← hφ_eq_on hzC, EReal.coe_le_coe_iff] at hzb
  have hslope : 0 < ε / lam := div_pos hε hlam
  obtain ⟨x_star, hx_starC, hle_ek, hdist_ek, hstrict_ek⟩ :=
    ekeland_on_isClosed hC_closed hφ_lsc hφ_bdd hε hlam hx₀C hφ_min
  have hfx_star_top : f x_star ≠ ⊤ := fun ht ↦
    EReal.coe_ne_top r₀ (top_le_iff.1 ((show h x_star = ⊤ by simp [h, ht]) ▸ hx_starC))
  have hhx_star_top : h x_star ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r₀) hx_starC
  have hnorm_sub : ‖x_star - x₀‖ ≤ lam := by simpa only [dist_eq_norm] using hdist_ek
  let p : E → ℝ := fun z ↦ (ε / lam) * ‖z - x_star‖
  have hmin_all (z : E) : h x_star + (p x_star : EReal) ≤ h z + (p z : EReal) := by
    have hp0 : p x_star = 0 := by simp [p]
    rw [hp0, EReal.coe_zero, add_zero]
    by_cases hzC : z ∈ C
    · rw [← hφ_eq_on hx_starC, ← hφ_eq_on hzC, ← EReal.coe_add, EReal.coe_le_coe_iff]
      rcases eq_or_ne z x_star with rfl | hzx
      · simp [p]
      · simpa only [p, dist_eq_norm] using (hstrict_ek z hzC hzx).le
    · have hp_nonneg : (0 : EReal) ≤ (p z : EReal) :=
        EReal.coe_nonneg.2 (mul_nonneg hslope.le (norm_nonneg _))
      exact (hx_starC.trans (not_le.1 hzC).le).trans
        ((add_zero (h z)).symm.trans_le (add_le_add le_rfl hp_nonneg))
  have hzero_mem : (0 : StrongDual ℝ E) ∈
      subdifferential (topDualPairing ℝ E).flip (fun z ↦ h z + (p z : EReal)) x_star :=
    (mem_subdifferential_iff (topDualPairing ℝ E).flip).2
      ⟨(EReal.add_ne_bot_iff).2 ⟨hh_bot x_star, EReal.coe_ne_bot _⟩,
        EReal.add_ne_top hhx_star_top (EReal.coe_ne_top _),
        fun z ↦ by simpa only [map_zero, EReal.coe_zero, add_zero] using hmin_all z⟩
  have hp_conv : ConvexOn ℝ univ p := by
    simpa only [p, smul_eq_mul, dist_eq_norm] using (convexOn_univ_dist x_star).smul hslope.le
  have hsum_eq := subdifferential_add_coe_of_continuous hh_prop hh_conv hp_conv
    (continuous_const.mul (continuous_id.sub continuous_const).norm) x_star
  rw [hsum_eq] at hzero_mem
  obtain ⟨η₁, hη₁, η₂, hη₂, hη_sum⟩ := Set.mem_add.1 hzero_mem
  have hη₂_norm : ‖η₂‖ ≤ ε / lam := opNorm_le_of_mem_subdifferential_mul_norm_sub hslope.le hη₂
  set ℓ_star : StrongDual ℝ E := ℓ₀ - η₂
  have hℓ_star_eq : ℓ_star = η₁ + ℓ₀ := by
    simp [ℓ_star, eq_neg_of_add_eq_zero_left hη_sum, sub_eq_add_neg, add_comm]
  have hℓ_star_mem : ℓ_star ∈ subdifferential (topDualPairing ℝ E).flip f x_star :=
    hℓ_star_eq ▸ mem_subdifferential_sub_dual_iff.1 hη₁
  have hφ_bounds : |φ x_star - φ x₀| ≤ ε := by
    rw [abs_le]
    exact ⟨by linarith [hφ_lower_on hx_starC, hφx₀],
      by nlinarith [hle_ek, hslope.le, @dist_nonneg _ _ x_star x₀]⟩
  set fx_star : ℝ := (f x_star).toReal
  have hfx_star_coe : f x_star = (fx_star : EReal) :=
    (EReal.coe_toReal hfx_star_top (hf_bot x_star)).symm
  have hval_diff : fx_star - fx₀ = (φ x_star - φ x₀) + ℓ₀ (x_star - x₀) := by
    have h1 : (φ x_star : EReal) = f x_star - (ℓ₀ x_star : EReal) := hφ_eq_on hx_starC
    rw [hfx_star_coe, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at h1
    rw [h1, hφx₀, map_sub]; ring
  have hval_bound : |fx_star - fx₀| ≤ ε + lam * ‖ℓ₀‖ := by
    rw [hval_diff]
    calc |(φ x_star - φ x₀) + ℓ₀ (x_star - x₀)|
        ≤ |φ x_star - φ x₀| + |ℓ₀ (x_star - x₀)| := abs_add_le _ _
      _ ≤ ε + ‖ℓ₀‖ * ‖x_star - x₀‖ := add_le_add hφ_bounds (ℓ₀.le_opNorm (x_star - x₀))
      _ ≤ ε + ‖ℓ₀‖ * lam :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm_sub (norm_nonneg ℓ₀))
      _ = ε + lam * ‖ℓ₀‖ := by ring
  exact ⟨x_star, ℓ_star, hfx_star_top, hℓ_star_mem, hnorm_sub,
    by simpa [ℓ_star] using hη₂_norm, hval_bound⟩

/-- **Balanced `√ε` Brøndsted–Rockafellar theorem.** Taking `lam = Real.sqrt ε` (`ε > 0`) yields
simultaneous primal and dual approximations `‖x_star - x₀‖ ≤ √ε` and `‖ℓ_star - ℓ₀‖ ≤ √ε`. -/
theorem brondsted_rockafellar_sqrt {f : E → EReal} (hf_prop : IsProper f)
    (hlsc : LowerSemicontinuous f) (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {ε : ℝ} (hε : 0 < ε) {x₀ : E} {ℓ₀ : StrongDual ℝ E}
    (hℓ₀ : ℓ₀ ∈ epsSubdifferential (topDualPairing ℝ E).flip f ε x₀) :
    ∃ (x_star : E) (ℓ_star : StrongDual ℝ E),
      f x_star ≠ ⊤ ∧
      ℓ_star ∈ subdifferential (topDualPairing ℝ E).flip f x_star ∧
      ‖x_star - x₀‖ ≤ Real.sqrt ε ∧
      ‖ℓ_star - ℓ₀‖ ≤ Real.sqrt ε ∧
      |(f x_star).toReal - (f x₀).toReal| ≤ ε + Real.sqrt ε * ‖ℓ₀‖ := by
  obtain ⟨x_star, ℓ_star, hdom, hsub, hprim, hdual, hval⟩ :=
    brondsted_rockafellar hf_prop hlsc hf hε (Real.sqrt_pos.2 hε) hℓ₀
  rw [Real.div_sqrt] at hdual
  exact ⟨x_star, ℓ_star, hdom, hsub, hprim, hdual, hval⟩

/-- **Quantitative norm density of `dom(∂f)` in `dom(f)` on a Banach space**: every `x₀` with
`f x₀ ≠ ⊤` lies within norm distance `δ > 0` of a point `x_star` admitting an exact subgradient. -/
theorem exists_mem_subdifferential_norm_sub_le {f : E → EReal} (hf_prop : IsProper f)
    (hlsc : LowerSemicontinuous f) (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {x₀ : E} (hx₀ : f x₀ ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x_star : E) (ℓ_star : StrongDual ℝ E),
      f x_star ≠ ⊤ ∧
      ℓ_star ∈ subdifferential (topDualPairing ℝ E).flip f x_star ∧
      ‖x_star - x₀‖ ≤ δ := by
  have hε : 0 < δ ^ 2 := sq_pos_of_pos hδ
  obtain ⟨ℓ₀, hℓ₀⟩ := nonempty_epsSubdifferential_of_pos hf hlsc hf_prop.ne_bot hx₀ hε
  obtain ⟨x_star, ℓ_star, hdom, hsub, hprim, -, -⟩ :=
    brondsted_rockafellar hf_prop hlsc hf hε hδ hℓ₀
  exact ⟨x_star, ℓ_star, hdom, hsub, hprim⟩

/-- **Effective-domain density of the exact subdifferential**: on a real Banach space, for every
proper lower semicontinuous `f : E → EReal` with convex real epigraph, `{x | f x ≠ ⊤}` is contained
in the norm closure of `{x | (∂f(x)).Nonempty}`. -/
theorem subset_closure_dom_subdifferential {f : E → EReal} (hf_prop : IsProper f)
    (hlsc : LowerSemicontinuous f) (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    {x : E | f x ≠ ⊤} ⊆
      closure {x : E | (subdifferential (topDualPairing ℝ E).flip f x).Nonempty} := by
  intro x₀ hx₀
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨x_star, ℓ_star, -, hsub, hnorm⟩ :=
    exists_mem_subdifferential_norm_sub_le hf_prop hlsc hf hx₀ (half_pos hδ)
  refine ⟨x_star, ⟨ℓ_star, hsub⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]; linarith

/-- The norm closures of `dom(∂f)` and `dom(f)` coincide on any real Banach space. -/
theorem closure_dom_subdifferential_eq {f : E → EReal} (hf_prop : IsProper f)
    (hlsc : LowerSemicontinuous f) (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) :
    closure {x : E | (subdifferential (topDualPairing ℝ E).flip f x).Nonempty} =
      closure {x : E | f x ≠ ⊤} := by
  refine Subset.antisymm (closure_mono ?_)
    (closure_minimal (subset_closure_dom_subdifferential hf_prop hlsc hf) isClosed_closure)
  rintro x ⟨ℓ, hℓ⟩
  exact ne_top_of_mem_subdifferential (topDualPairing ℝ E).flip hℓ

end BrondstedRockafellarBanach

/-! ### Hilbert-space specializations (`innerₗ H`) -/
section BrondstedRockafellarHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Two-parameter Brøndsted–Rockafellar theorem on a real Hilbert space** (`innerₗ H`). -/
theorem brondsted_rockafellar_innerₗ {f : H → EReal} (hf_prop : IsProper f)
    (hlsc : LowerSemicontinuous f) (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) {x₀ y₀ : H}
    (hy₀ : y₀ ∈ epsSubdifferential (innerₗ H) f ε x₀) :
    ∃ (x_star y_star : H),
      f x_star ≠ ⊤ ∧
      y_star ∈ subdifferential (innerₗ H) f x_star ∧
      ‖x_star - x₀‖ ≤ lam ∧
      ‖y_star - y₀‖ ≤ ε / lam ∧
      |(f x_star).toReal - (f x₀).toReal| ≤ ε + lam * ‖y₀‖ := by
  have hℓ₀ : InnerProductSpace.toDual ℝ H y₀ ∈
      epsSubdifferential (topDualPairing ℝ H).flip f ε x₀ :=
    mem_epsSubdifferential_topDualPairing_toDual_iff.2 hy₀
  obtain ⟨x_star, ℓ_star, hdom, hsub, hprim, hdual, hval⟩ :=
    brondsted_rockafellar hf_prop hlsc hf hε hlam hℓ₀
  set y_star : H := (InnerProductSpace.toDual ℝ H).symm ℓ_star
  have hℓ_eq : ℓ_star = InnerProductSpace.toDual ℝ H y_star :=
    ((InnerProductSpace.toDual ℝ H).apply_symm_apply ℓ_star).symm
  have hy_star : y_star ∈ subdifferential (innerₗ H) f x_star :=
    mem_subdifferential_topDualPairing_toDual_iff.1 (hℓ_eq ▸ hsub)
  have hdual_y : ‖y_star - y₀‖ ≤ ε / lam := by
    have hiso : ‖ℓ_star - InnerProductSpace.toDual ℝ H y₀‖ = ‖y_star - y₀‖ := by
      rw [hℓ_eq, ← map_sub, LinearIsometryEquiv.norm_map]
    rwa [← hiso]
  have hval_y : |(f x_star).toReal - (f x₀).toReal| ≤ ε + lam * ‖y₀‖ := by
    rwa [LinearIsometryEquiv.norm_map] at hval
  exact ⟨x_star, y_star, hdom, hy_star, hprim, hdual_y, hval_y⟩

/-- **Balanced `√ε` Brøndsted–Rockafellar theorem on a real Hilbert space** (`innerₗ H`). -/
theorem brondsted_rockafellar_innerₗ_sqrt {f : H → EReal} (hf_prop : IsProper f)
    (hlsc : LowerSemicontinuous f) (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    {ε : ℝ} (hε : 0 < ε) {x₀ y₀ : H}
    (hy₀ : y₀ ∈ epsSubdifferential (innerₗ H) f ε x₀) :
    ∃ (x_star y_star : H),
      f x_star ≠ ⊤ ∧
      y_star ∈ subdifferential (innerₗ H) f x_star ∧
      ‖x_star - x₀‖ ≤ Real.sqrt ε ∧
      ‖y_star - y₀‖ ≤ Real.sqrt ε ∧
      |(f x_star).toReal - (f x₀).toReal| ≤ ε + Real.sqrt ε * ‖y₀‖ := by
  obtain ⟨x_star, y_star, hdom, hsub, hprim, hdual, hval⟩ :=
    brondsted_rockafellar_innerₗ hf_prop hlsc hf hε (Real.sqrt_pos.2 hε) hy₀
  rw [Real.div_sqrt] at hdual
  exact ⟨x_star, y_star, hdom, hsub, hprim, hdual, hval⟩

/-- **Quantitative norm density of `dom(∂f)` in `dom(f)` on a real Hilbert space** (`innerₗ H`). -/
theorem exists_mem_subdifferential_innerₗ_norm_sub_le {f : H → EReal} (hf_prop : IsProper f)
    (hlsc : LowerSemicontinuous f) (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    {x₀ : H} (hx₀ : f x₀ ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x_star y_star : H),
      f x_star ≠ ⊤ ∧
      y_star ∈ subdifferential (innerₗ H) f x_star ∧
      ‖x_star - x₀‖ ≤ δ := by
  obtain ⟨x_star, ℓ_star, hdom, hsub, hnorm⟩ :=
    exists_mem_subdifferential_norm_sub_le hf_prop hlsc hf hx₀ hδ
  refine ⟨x_star, (InnerProductSpace.toDual ℝ H).symm ℓ_star, hdom, ?_, hnorm⟩
  rw [← mem_subdifferential_topDualPairing_toDual_iff,
    (InnerProductSpace.toDual ℝ H).apply_symm_apply]
  exact hsub

/-- Inclusion `{x | f x ≠ ⊤} ⊆ closure {x | (∂_{innerₗ H} f(x)).Nonempty}` on a Hilbert space. -/
theorem subset_closure_dom_subdifferential_innerₗ {f : H → EReal} (hf_prop : IsProper f)
    (hlsc : LowerSemicontinuous f) (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) :
    {x : H | f x ≠ ⊤} ⊆
      closure {x : H | (subdifferential (innerₗ H) f x).Nonempty} := by
  intro x₀ hx₀
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨x_star, y_star, -, hsub, hnorm⟩ :=
    exists_mem_subdifferential_innerₗ_norm_sub_le hf_prop hlsc hf hx₀ (half_pos hδ)
  refine ⟨x_star, ⟨y_star, hsub⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]; linarith

/-- Equality `closure {x | (∂_{innerₗ H} f(x)).Nonempty} = closure {x | f x ≠ ⊤}` on a Hilbert
space. -/
theorem closure_dom_subdifferential_innerₗ_eq {f : H → EReal} (hf_prop : IsProper f)
    (hlsc : LowerSemicontinuous f) (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) :
    closure {x : H | (subdifferential (innerₗ H) f x).Nonempty} =
      closure {x : H | f x ≠ ⊤} := by
  refine Subset.antisymm (closure_mono ?_)
    (closure_minimal (subset_closure_dom_subdifferential_innerₗ hf_prop hlsc hf) isClosed_closure)
  rintro x ⟨y, hy⟩
  exact ne_top_of_mem_subdifferential (innerₗ H) hy

end BrondstedRockafellarHilbert

/-! ### Explicit boundary separation and nontrivial witnesses -/
section Witnesses

/-- **Exact characterization of `∂_ε (negSqrtRay)(0)` (`ε > 0`)**: while `∂(negSqrtRay)(0) = ∅`,
for every `ε > 0` a functional `ℓ : StrongDual ℝ ℝ` lies in `∂_ε (negSqrtRay)(0)` if and only if
`ℓ 1 ≤ -(4 * ε)⁻¹`. -/
theorem mem_epsSubdifferential_negSqrtRay_zero_iff {ε : ℝ} (hε : 0 < ε) (ℓ : StrongDual ℝ ℝ) :
    ℓ ∈ epsSubdifferential (topDualPairing ℝ ℝ).flip negSqrtRay ε 0 ↔
      ℓ 1 ≤ -(4 * ε)⁻¹ := by
  have hℓ_apply (x : ℝ) : ℓ x = x * ℓ 1 := by
    conv_lhs => rw [show x = x • (1 : ℝ) by simp, map_smul, smul_eq_mul]
  rw [mem_epsSubdifferential_iff]
  simp only [negSqrtRay_of_nonneg le_rfl, Real.sqrt_zero, neg_zero, EReal.coe_zero, ne_eq,
    EReal.zero_ne_bot, not_false_eq_true, EReal.zero_ne_top, zero_add, LinearMap.flip_apply,
    topDualPairing_apply, sub_zero, true_and]
  constructor
  · intro h
    set x : ℝ := (2 * ε) ^ 2
    have htest := h x
    rw [negSqrtRay_of_nonneg (sq_nonneg _), hℓ_apply x, EReal.coe_le_coe_iff,
      Real.sqrt_sq (by positivity : 0 ≤ 2 * ε)] at htest
    have h4 : 0 < 4 * ε ^ 2 := by positivity
    have hmul : (4 * ε ^ 2) * ℓ 1 ≤ -ε := by
      simpa only [x, show (2 * ε) ^ 2 = 4 * ε ^ 2 by ring] using
        (show x * ℓ 1 ≤ -ε by linarith)
    have hdiv := (le_div_iff₀' h4).2 hmul
    have hsimp : -ε / (4 * ε ^ 2) = -(4 * ε)⁻¹ := by field_simp [hε.ne']
    rwa [hsimp] at hdiv
  · intro hle x
    by_cases hx : 0 ≤ x
    · rw [negSqrtRay_of_nonneg hx, hℓ_apply x, EReal.coe_le_coe_iff]
      have hsq : 0 ≤ (Real.sqrt x - 2 * ε) ^ 2 := sq_nonneg _
      have hquad : -(4 * ε)⁻¹ * x ≤ -Real.sqrt x + ε := by
        have h4 : 0 < 4 * ε := by positivity
        have hid : (-Real.sqrt x + ε) - (-(4 * ε)⁻¹ * x) =
            (4 * ε)⁻¹ * (Real.sqrt x - 2 * ε) ^ 2 := by
          have h1 : (Real.sqrt x - 2 * ε) ^ 2 = Real.sqrt x ^ 2 - 4 * ε * Real.sqrt x + 4 * ε ^ 2 :=
            by ring
          rw [h1, Real.sq_sqrt hx]; field_simp [h4.ne']; ring
        have hnn : 0 ≤ (4 * ε)⁻¹ * (Real.sqrt x - 2 * ε) ^ 2 := by positivity
        linarith
      have hmul : x * ℓ 1 ≤ x * -(4 * ε)⁻¹ := mul_le_mul_of_nonneg_left hle hx
      linarith
    · rw [negSqrtRay_of_neg (not_le.1 hx)]; exact le_top

/-- **Boundary separation witness on `ℝ` (`negSqrtRay` at `0`)**: `negSqrtRay` has empty exact
subdifferential at `0`, yet for every `ε > 0` admits the explicit approximate subgradient
`(-(4 * ε)⁻¹) • ContinuousLinearMap.id ℝ ℝ` while `ContinuousLinearMap.id ℝ ℝ` lies outside
`∂_ε (negSqrtRay)(0)`. -/
theorem subdifferential_empty_and_epsSubdifferential_negSqrtRay_zero {ε : ℝ} (hε : 0 < ε) :
    subdifferential (topDualPairing ℝ ℝ).flip negSqrtRay 0 = ∅ ∧
      (-(4 * ε)⁻¹) • ContinuousLinearMap.id ℝ ℝ ∈
        epsSubdifferential (topDualPairing ℝ ℝ).flip negSqrtRay ε 0 ∧
      ContinuousLinearMap.id ℝ ℝ ∉
        epsSubdifferential (topDualPairing ℝ ℝ).flip negSqrtRay ε 0 := by
  refine ⟨subdifferential_negSqrtRay_zero, ?_, ?_⟩
  · rw [mem_epsSubdifferential_negSqrtRay_zero_iff hε]; simp
  · rw [mem_epsSubdifferential_negSqrtRay_zero_iff hε]
    simp only [ContinuousLinearMap.id_apply, not_le]
    have : 0 < (4 * ε)⁻¹ := by positivity
    linarith

/-- **Nontrivial normed-space positive and negative witness** for `TauCeti.epsSubdifferential`: on
any nontrivial real normed space `E`, the norm functional `z ↦ (‖z‖ : EReal)` is proper, `0` belongs
to `∂_1 (‖·‖)(0)`, and there exists `ℓ : StrongDual ℝ E` outside `∂_1 (‖·‖)(0)`. -/
theorem exists_proper_norm_epsSubdifferential_witness (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    IsProper (fun z : E ↦ ((‖z‖ : ℝ) : EReal)) ∧
      (0 : StrongDual ℝ E) ∈
        epsSubdifferential (topDualPairing ℝ E).flip (fun z : E ↦ ((‖z‖ : ℝ) : EReal)) 1 0 ∧
      ∃ ℓ : StrongDual ℝ E, ℓ ∉
        epsSubdifferential (topDualPairing ℝ E).flip (fun z : E ↦ ((‖z‖ : ℝ) : EReal)) 1 0 := by
  refine ⟨isProper_coe (fun z : E ↦ ‖z‖), ?_, ?_⟩
  · rw [mem_epsSubdifferential_coe_iff]
    intro x'
    simp only [norm_zero, sub_zero, map_zero, zero_add, zero_sub]
    linarith [norm_nonneg x']
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨φ, u, hφv, hφ0⟩ := geometric_hahn_banach_point_closed
      (convex_singleton (0 : E)) isClosed_singleton (Set.mem_singleton_iff.not.2 hv)
    have hu0 : u < 0 := by simpa only [map_zero] using hφ0 0 (Set.mem_singleton 0)
    have hφv_neg : φ v < 0 := hφv.trans hu0
    set t : ℝ := (‖v‖ + 2) / (-φ v)
    refine ⟨(-t) • φ, ?_⟩
    rw [mem_epsSubdifferential_coe_iff]
    push Not
    refine ⟨v, ?_⟩
    simp only [norm_zero, zero_add, sub_zero, LinearMap.flip_apply, topDualPairing_apply,
      smul_apply, smul_eq_mul]
    have hmul : -t * φ v = ‖v‖ + 2 := by
      simp only [t]; field_simp [hφv_neg.ne]
    linarith

end Witnesses

end TauCeti

end
end
