module

public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Deligne's Monodromy Weight Filtration for Nilpotent Module Endomorphisms

This module develops Deligne's monodromy weight filtration for nilpotent endomorphisms of left
modules over an arbitrary associative unital ring `R` (without commutativity, characteristic, or
finite-dimensionality assumptions):
1. **Weight-graded shift maps and monodromy weight filtrations**: `LinearMap.filtrationGraded`,
   `LinearMap.filtrationGradedStepMap`, `LinearMap.monodromyGradedMap`,
   `LinearMap.monodromyPrimitiveMap`, and `LinearMap.IsMonodromyWeightFiltration`.
2. **Deligne's existence and uniqueness theorem**: `IsMonodromyWeightFiltration.isNilpotent`,
   `LinearMap.existsUnique_isMonodromyWeightFiltration` (proved inductively via the subquotient
   `ker (N ^ (m + 1)) ⧸ range (N ^ (m + 1))`), `LinearMap.monodromyWeightFiltration`, boundary
   identities for `N ^ d = 0`, and closed forms for `N = 0` and `N ^ 2 = 0`.
3. **Intertwining, direct sums, and commutant stability**: transport along intertwining `R`-linear
   equivalences, compatibility with `prodMap`, stability under every commuting endomorphism
   `Commute T N` via shear equivalences on `V × V`, and `[Nontrivial]` witnesses on `ℤ × ℤ`.

## Main declarations

* `LinearMap.filtrationGraded`, `LinearMap.filtrationGradedStepMap`, `LinearMap.monodromyGradedMap`,
  `LinearMap.monodromyPrimitiveMap`, `LinearMap.IsMonodromyWeightFiltration`,
  `LinearMap.IsMonodromyWeightFiltration.monodromyGradedEquiv`,
  `LinearMap.existsUnique_isMonodromyWeightFiltration`, `LinearMap.monodromyWeightFiltration`,
  `LinearMap.monodromyWeightFiltration_of_sq_eq_zero`, `LinearMap.monodromyWeightOrderHom`,
  `LinearMap.ker_le_monodromyWeightFiltration`, `LinearMap.ker_le_monodromyWeightFiltration_self`,
  `LinearMap.monodromyWeightFiltration_map_equiv`, `LinearMap.monodromyWeightFiltration_prodMap`,
  `LinearMap.monodromyWeightFiltration_map_le_of_commute`,
  `LinearMap.exists_isMonodromyWeightFiltration_intProd`.
-/

public section

universe u v w

namespace LinearMap

/-! ### 1. Weight-graded shift maps and monodromy weight filtrations -/

section Defs
variable {R : Type u} {V : Type v} [Ring R] [AddCommGroup V] [Module R V]

private theorem pow_succ_apply' (N : V →ₗ[R] V) (r : ℕ) (x : V) :
    (N ^ (r + 1)) x = N ((N ^ r) x) := by rw [pow_succ', mul_apply_eq_comp]

private theorem pow_succ_apply (N : V →ₗ[R] V) (r : ℕ) (x : V) :
    (N ^ (r + 1)) x = (N ^ r) (N x) := by rw [pow_succ, mul_apply_eq_comp]

/-- The `k`-th associated graded module $\mathrm{gr}^W_k V = W_k / (W_{k - 1} \cap W_k)$. -/
abbrev filtrationGraded (W : ℤ → Submodule R V) (k : ℤ) : Type v :=
  W k ⧸ (W (k - 1)).submoduleOf (W k)

/-- Iterates of a `(-2)`-filtered endomorphism `N : V →ₗ[R] V` map `W k` into `W (k - 2 * r)`. -/
theorem pow_apply_mem_filtration {W : ℤ → Submodule R V} {N : V →ₗ[R] V}
    (hN : ∀ k : ℤ, ∀ x ∈ W k, N x ∈ W (k - 2)) :
    ∀ (r : ℕ) (k : ℤ) {x : V}, x ∈ W k → (N ^ r) x ∈ W (k - 2 * (r : ℤ))
  | 0, _, _, hx => by simpa using hx
  | r + 1, k, _, hx => by
    rw [pow_succ_apply', show k - 2 * ((r + 1 : ℕ) : ℤ) = k - 2 * (r : ℤ) - 2 by push_cast; ring]
    exact hN _ _ (pow_apply_mem_filtration hN r k hx)

/-- `N ^ r` maps `W (w + r)` into `W (w - r)` for any `(-2)`-filtered endomorphism `N`. -/
theorem pow_apply_mem_filtration_sub {W : ℤ → Submodule R V} {N : V →ₗ[R] V}
    (hN : ∀ k : ℤ, ∀ x ∈ W k, N x ∈ W (k - 2)) (w : ℤ) (r : ℕ) {x : V}
    (hx : x ∈ W (w + (r : ℤ))) : (N ^ r) x ∈ W (w - (r : ℤ)) := by
  have h := pow_apply_mem_filtration hN r (w + (r : ℤ)) hx
  rwa [show w + (r : ℤ) - 2 * (r : ℤ) = w - (r : ℤ) by omega] at h

section GradedMaps
variable (W : ℤ → Submodule R V) (N : V →ₗ[R] V) (hN : ∀ k : ℤ, ∀ x ∈ W k, N x ∈ W (k - 2))

/-- The single-step graded map $\mathrm{gr}^W_k V \to \mathrm{gr}^W_{k - 2} V$ induced by `N`. -/
def filtrationGradedStepMap (k : ℤ) : filtrationGraded W k →ₗ[R] filtrationGraded W (k - 2) :=
  Submodule.mapQ _ _ (N.restrict fun x hx ↦ hN k x hx) fun x hx ↦ by
    change N x.val ∈ W (k - 2 - 1); rw [show k - 2 - 1 =
      k - 1 - 2 by omega]; exact hN (k - 1) x.val hx

theorem filtrationGradedStepMap_def (k : ℤ) :
    filtrationGradedStepMap W N hN k =
      Submodule.mapQ _ _ (N.restrict fun x hx ↦ hN k x hx) (fun x hx ↦ by
        change N x.val ∈ W (k - 2 - 1); rw [show k - 2 - 1 = k - 1 - 2 by omega]
        exact hN (k - 1) x.val hx) := (rfl)

@[simp, grind =] theorem filtrationGradedStepMap_mk (k : ℤ) (x : W k) :
    filtrationGradedStepMap W N hN k (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨N x, hN k x x.property⟩ := (rfl)

/-- Reflection map $\mathrm{gr}^W_{w + r} V \to \mathrm{gr}^W_{w - r} V$ induced by `N ^ r`. -/
def monodromyGradedMap (w : ℤ) (r : ℕ) :
    filtrationGraded W (w + (r : ℤ)) →ₗ[R] filtrationGraded W (w - (r : ℤ)) :=
  Submodule.mapQ _ _ ((N ^ r).restrict fun _ hx ↦ pow_apply_mem_filtration_sub hN w r hx)
    fun x hx ↦ by
      have h := pow_apply_mem_filtration hN r (w + (r : ℤ) - 1) hx
      change (N ^ r) x.val ∈ W (w - (r : ℤ) - 1)
      rwa [show w + (r : ℤ) - 1 - 2 * (r : ℤ) = w - (r : ℤ) - 1 by omega] at h

theorem monodromyGradedMap_def (w : ℤ) (r : ℕ) :
    monodromyGradedMap W N hN w r =
      Submodule.mapQ _ _ ((N ^ r).restrict fun _ hx ↦ pow_apply_mem_filtration_sub hN w r hx)
        (fun x hx ↦ by
          have h := pow_apply_mem_filtration hN r (w + (r : ℤ) - 1) hx
          change (N ^ r) x.val ∈ W (w - (r : ℤ) - 1)
          rwa [show w + (r : ℤ) - 1 - 2 * (r : ℤ) = w - (r : ℤ) - 1 by omega] at h) := (rfl)

@[simp, grind =] theorem monodromyGradedMap_mk (w : ℤ) (r : ℕ) (x : W (w + (r : ℤ))) :
    monodromyGradedMap W N hN w r (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(N ^ r) x, pow_apply_mem_filtration_sub hN w r x.property⟩ := (rfl)

@[simp, grind =] theorem monodromyGradedMap_zero (w : ℤ) :
    monodromyGradedMap W N hN w 0 = LinearMap.id := by ext x; rfl

/-- The `(r + 1)`-st iterate map $\mathrm{gr}^W_{w + r} V \to \mathrm{gr}^W_{w - r - 2} V$. -/
def monodromyPrimitiveMap (w : ℤ) (r : ℕ) :
    filtrationGraded W (w + (r : ℤ)) →ₗ[R] filtrationGraded W (w - (r : ℤ) - 2) :=
  filtrationGradedStepMap W N hN (w - (r : ℤ)) ∘ₗ monodromyGradedMap W N hN w r

theorem monodromyPrimitiveMap_def (w : ℤ) (r : ℕ) :
    monodromyPrimitiveMap W N hN w r =
      filtrationGradedStepMap W N hN (w - (r : ℤ)) ∘ₗ monodromyGradedMap W N hN w r := (rfl)

@[simp, grind =] theorem monodromyPrimitiveMap_mk (w : ℤ) (r : ℕ) (x : W (w + (r : ℤ))) :
    monodromyPrimitiveMap W N hN w r (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(N ^ (r + 1)) x, by
        have h := pow_apply_mem_filtration hN (r + 1) (w + (r : ℤ)) x.property
        rwa [show w + (r : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) = w - (r : ℤ) - 2 by push_cast; ring]
          at h⟩ := by
  rw [monodromyPrimitiveMap_def, comp_apply, monodromyGradedMap_mk, filtrationGradedStepMap_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (pow_succ_apply' N r x.val).symm)
end GradedMaps

/-- Elementwise criterion for injectivity of `monodromyGradedMap W N hN w r`. -/
theorem injective_monodromyGradedMap_iff {W : ℤ → Submodule R V} {N : V →ₗ[R] V}
    (hN : ∀ k : ℤ, ∀ x ∈ W k, N x ∈ W (k - 2)) (w : ℤ) (r : ℕ) :
    Function.Injective (monodromyGradedMap W N hN w r) ↔
      ∀ x ∈ W (w + (r : ℤ)), (N ^ r) x ∈ W (w - (r : ℤ) - 1) → x ∈ W (w + (r : ℤ) - 1) := by
  rw [← ker_eq_bot, Submodule.eq_bot_iff]; refine ⟨fun h x hx hNx ↦ ?_, fun h q hq ↦ ?_⟩
  · have h0 := h (Submodule.Quotient.mk ⟨x, hx⟩)
      (by rw [mem_ker, monodromyGradedMap_mk, Submodule.Quotient.mk_eq_zero]; exact hNx)
    rwa [Submodule.Quotient.mk_eq_zero] at h0
  · induction q using Submodule.Quotient.induction_on with | _ x =>
      rw [mem_ker, monodromyGradedMap_mk, Submodule.Quotient.mk_eq_zero] at hq
      exact (Submodule.Quotient.mk_eq_zero _).mpr (h x.val x.property hq)

/-- Elementwise criterion for surjectivity of `monodromyGradedMap W N hN w r`. -/
theorem surjective_monodromyGradedMap_iff {W : ℤ → Submodule R V} {N : V →ₗ[R] V}
    (hN : ∀ k : ℤ, ∀ x ∈ W k, N x ∈ W (k - 2)) (w : ℤ) (r : ℕ) :
    Function.Surjective (monodromyGradedMap W N hN w r) ↔
      ∀ y ∈ W (w - (r : ℤ)), ∃ x ∈ W (w + (r : ℤ)), (N ^ r) x - y ∈ W (w - (r : ℤ) - 1) := by
  refine ⟨fun h y hy ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨q, hq⟩ := h (Submodule.Quotient.mk ⟨y, hy⟩)
    induction q using Submodule.Quotient.induction_on with | _ x =>
      rw [monodromyGradedMap_mk, Submodule.Quotient.eq] at hq; exact ⟨x.val, x.property, hq⟩
  · induction q using Submodule.Quotient.induction_on with | _ y =>
      obtain ⟨x, hx, hxy⟩ := h y.val y.property
      exact ⟨Submodule.Quotient.mk ⟨x, hx⟩,
        by rw [monodromyGradedMap_mk, Submodule.Quotient.eq]; exact hxy⟩

/-- Elementwise criterion for bijectivity of `monodromyGradedMap W N hN w r`. -/
theorem bijective_monodromyGradedMap_iff {W : ℤ → Submodule R V} {N : V →ₗ[R] V}
    (hN : ∀ k : ℤ, ∀ x ∈ W k, N x ∈ W (k - 2)) (w : ℤ) (r : ℕ) :
    Function.Bijective (monodromyGradedMap W N hN w r) ↔
      (∀ x ∈ W (w + (r : ℤ)), (N ^ r) x ∈ W (w - (r : ℤ) - 1) → x ∈ W (w + (r : ℤ) - 1)) ∧
        ∀ y ∈ W (w - (r : ℤ)), ∃ x ∈ W (w + (r : ℤ)), (N ^ r) x - y ∈ W (w - (r : ℤ) - 1) :=
  and_congr (injective_monodromyGradedMap_iff hN w r) (surjective_monodromyGradedMap_iff hN w r)

/-- **Deligne's monodromy weight filtration predicate** on `W : ℤ → Submodule R V` at `w : ℤ`. -/
structure IsMonodromyWeightFiltration (N : V →ₗ[R] V) (w : ℤ) (W : ℤ → Submodule R V) : Prop where
  /-- The filtration `W` is increasing. -/
  monotone : Monotone W
  /-- The filtration `W` is exhaustive: `W b = ⊤` for some `b : ℤ`. -/
  exists_top : ∃ b : ℤ, W b = ⊤
  /-- The filtration `W` is separated: `W a = ⊥` for some `a : ℤ`. -/
  exists_bot : ∃ a : ℤ, W a = ⊥
  /-- The endomorphism `N` maps every step `W k` into `W (k - 2)`. -/
  map_mem : ∀ k : ℤ, ∀ x ∈ W k, N x ∈ W (k - 2)
  /-- Every `r`-th iterate reflection map on `gr^W` around `w` is bijective. -/
  bijective_graded : ∀ r : ℕ, Function.Bijective (monodromyGradedMap W N map_mem w r)

/-- Submodule-image form of `map_mem`: `N` maps every step `W k` into `W (k - 2)`. -/
theorem IsMonodromyWeightFiltration.map_le {N : V →ₗ[R] V} {w : ℤ} {W : ℤ → Submodule R V}
    (hW : IsMonodromyWeightFiltration N w W) (k : ℤ) : (W k).map N ≤ W (k - 2) :=
  Submodule.map_le_iff_le_comap.mpr (hW.map_mem k)

/-- Unpacked characterization of `IsMonodromyWeightFiltration N w W`. -/
@[simp, grind =] theorem isMonodromyWeightFiltration_iff (N : V →ₗ[R] V) (w : ℤ)
    (W : ℤ → Submodule R V) :
    IsMonodromyWeightFiltration N w W ↔
      Monotone W ∧ (∃ b : ℤ, W b = ⊤) ∧ (∃ a : ℤ, W a = ⊥) ∧
        ∃ hN : ∀ k : ℤ, ∀ x ∈ W k, N x ∈ W (k - 2),
          ∀ r : ℕ, Function.Bijective (monodromyGradedMap W N hN w r) :=
  ⟨fun h ↦ ⟨h.monotone, h.exists_top, h.exists_bot, h.map_mem, h.bijective_graded⟩,
    fun ⟨hm, ht, hb, hN, hbij⟩ ↦ ⟨hm, ht, hb, hN, hbij⟩⟩

/-- Bundled `R`-linear equivalence $\mathrm{gr}^W_{w + r} V \simeq_R \mathrm{gr}^W_{w - r} V$. -/
noncomputable def IsMonodromyWeightFiltration.monodromyGradedEquiv {N : V →ₗ[R] V} {w : ℤ}
    {W : ℤ → Submodule R V} (hW : IsMonodromyWeightFiltration N w W) (r : ℕ) :
    filtrationGraded W (w + (r : ℤ)) ≃ₗ[R] filtrationGraded W (w - (r : ℤ)) :=
  LinearEquiv.ofBijective (monodromyGradedMap W N hW.map_mem w r) (hW.bijective_graded r)

theorem IsMonodromyWeightFiltration.monodromyGradedEquiv_def {N : V →ₗ[R] V} {w : ℤ}
    {W : ℤ → Submodule R V} (hW : IsMonodromyWeightFiltration N w W) (r : ℕ) :
    hW.monodromyGradedEquiv r =
      LinearEquiv.ofBijective (monodromyGradedMap W N hW.map_mem w r) (hW.bijective_graded r) :=
  (rfl)

@[simp, grind =] theorem IsMonodromyWeightFiltration.monodromyGradedEquiv_toLinearMap
    {N : V →ₗ[R] V} {w : ℤ} {W : ℤ → Submodule R V} (hW : IsMonodromyWeightFiltration N w W)
    (r : ℕ) : (hW.monodromyGradedEquiv r).toLinearMap = monodromyGradedMap W N hW.map_mem w r := by
  ext x; rfl

@[simp, grind =] theorem IsMonodromyWeightFiltration.monodromyGradedEquiv_apply {N : V →ₗ[R] V}
    {w : ℤ} {W : ℤ → Submodule R V} (hW : IsMonodromyWeightFiltration N w W) (r : ℕ)
    (q : filtrationGraded W (w + (r : ℤ))) :
    hW.monodromyGradedEquiv r q = monodromyGradedMap W N hW.map_mem w r q := (rfl)

private theorem isMonodromyWeightFiltration_shift_mp {N : V →ₗ[R] V} {w s : ℤ}
    {W : ℤ → Submodule R V} (h : IsMonodromyWeightFiltration N (w + s) W) :
    IsMonodromyWeightFiltration N w (fun k ↦ W (k + s)) := by
  have hmap : ∀ k : ℤ, ∀ x ∈ W (k + s), N x ∈ W (k - 2 + s) := fun k x hx ↦ by
    rw [show k - 2 + s = k + s - 2 by omega]; exact h.map_mem (k + s) x hx
  refine ⟨fun _ _ hjk ↦ h.monotone (by omega),
    let ⟨b, hb⟩ := h.exists_top; ⟨b - s, by simpa only [sub_add_cancel] using hb⟩,
    let ⟨a, ha⟩ := h.exists_bot; ⟨a - s, by simpa only [sub_add_cancel] using ha⟩, hmap, fun r ↦ ?_⟩
  have hbij := (bijective_monodromyGradedMap_iff h.map_mem (w + s) r).mp (h.bijective_graded r)
  rw [bijective_monodromyGradedMap_iff]; refine ⟨fun x hx hNx ↦ ?_, fun y hy ↦ ?_⟩
  · simpa only [show w + s + (r : ℤ) - 1 = w + (r : ℤ) - 1 + s by omega] using hbij.1 x
      (by rwa [show w + s + (r : ℤ) = w + (r : ℤ) + s by omega])
      (by rwa [show w + s - (r : ℤ) - 1 = w - (r : ℤ) - 1 + s by omega])
  · obtain ⟨x, hx, hxy⟩ := hbij.2 y (by rwa [show w + s - (r : ℤ) = w - (r : ℤ) + s by omega])
    exact ⟨x, by rwa [show w + (r : ℤ) + s = w + s + (r : ℤ) by omega],
      by rwa [show w - (r : ℤ) - 1 + s = w + s - (r : ℤ) - 1 by omega]⟩

/-- Shifting the center of `IsMonodromyWeightFiltration` by `s : ℤ` shifts filtration indices. -/
theorem isMonodromyWeightFiltration_add_iff (N : V →ₗ[R] V) (w s : ℤ) (W : ℤ → Submodule R V) :
    IsMonodromyWeightFiltration N (w + s) W ↔
      IsMonodromyWeightFiltration N w (fun k ↦ W (k + s)) := by
  refine ⟨isMonodromyWeightFiltration_shift_mp, fun h ↦ ?_⟩
  have h' : IsMonodromyWeightFiltration N ((w + s) + -s) (fun k ↦ W (k + s)) := by
    simpa only [add_neg_cancel_right] using h
  simpa only [neg_add_cancel_right] using isMonodromyWeightFiltration_shift_mp h'

/-- Center-shift reduction of `IsMonodromyWeightFiltration` from arbitrary center `w : ℤ` to `0`. -/
theorem isMonodromyWeightFiltration_iff_zero (N : V →ₗ[R] V) (w : ℤ) (W : ℤ → Submodule R V) :
    IsMonodromyWeightFiltration N w W ↔ IsMonodromyWeightFiltration N 0 (fun k ↦ W (k + w)) := by
  simpa only [zero_add] using isMonodromyWeightFiltration_add_iff N 0 w W
end Defs

/-! ### 2. Deligne's existence and uniqueness theorem over arbitrary rings -/

section ExistenceUniqueness
variable {R : Type u} {V : Type v} [Ring R] [AddCommGroup V] [Module R V]

/-- Every endomorphism `N : V →ₗ[R] V` admitting a monodromy weight filtration is nilpotent. -/
theorem IsMonodromyWeightFiltration.isNilpotent {N : V →ₗ[R] V} {w : ℤ} {W : ℤ → Submodule R V}
    (hW : IsMonodromyWeightFiltration N w W) : IsNilpotent N := by
  obtain ⟨b, hb⟩ := hW.exists_top; obtain ⟨a, ha⟩ := hW.exists_bot
  refine ⟨(b - a).toNat + 1, ext fun x ↦ ?_⟩
  have hbot : (N ^ ((b - a).toNat + 1)) x ∈ (⊥ : Submodule R V) :=
    ha ▸ hW.monotone (by omega) (pow_apply_mem_filtration hW.map_mem ((b - a).toNat + 1) b
      (hb.symm ▸ Submodule.mem_top (x := x)))
  simpa only [Submodule.mem_bot, LinearMap.zero_apply] using hbot

private theorem pow_eq_zero_of_le {N : V →ₗ[R] V} {d r : ℕ} (hd : N ^ d = 0) (hdr : d ≤ r) :
    N ^ r = 0 := by rw [← Nat.add_sub_of_le hdr, pow_add, hd, zero_mul]

private theorem IsMonodromyWeightFiltration.zero_eq_bot_of_pow_eq_zero {N : V →ₗ[R] V}
    {W : ℤ → Submodule R V} (hW : IsMonodromyWeightFiltration N 0 W) {d : ℕ} (hd : N ^ d = 0)
    {k : ℤ} (hk : k ≤ -(d : ℤ)) : W k = ⊥ := by
  have hstep : ∀ m : ℕ, W (-(d : ℤ)) ≤ W (-(d : ℤ) - (m : ℤ)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      refine ih.trans fun y hy ↦ ?_
      obtain ⟨_, -, hxy⟩ := ((surjective_monodromyGradedMap_iff hW.map_mem 0 (d + m)).mp
        (hW.bijective_graded (d + m)).2) y
        (by rwa [show (0 : ℤ) - ((d + m : ℕ) : ℤ) = -(d : ℤ) - (m : ℤ) by omega])
      rw [pow_eq_zero_of_le hd (Nat.le_add_right d m), LinearMap.zero_apply, zero_sub y,
        neg_mem_iff] at hxy
      rwa [show (0 : ℤ) - ((d + m : ℕ) : ℤ) - 1 = -(d : ℤ) - ((m + 1 : ℕ) : ℤ) by omega] at hxy
  obtain ⟨a, ha⟩ := hW.exists_bot
  exact eq_bot_mono ((hW.monotone hk).trans
    ((hstep (-(d : ℤ) - a).toNat).trans (hW.monotone (by omega)))) ha

private theorem IsMonodromyWeightFiltration.zero_eq_top_of_pow_eq_zero {N : V →ₗ[R] V}
    {W : ℤ → Submodule R V} (hW : IsMonodromyWeightFiltration N 0 W) {d : ℕ} (hd : N ^ d = 0)
    {k : ℤ} (hk : (d : ℤ) - 1 ≤ k) : W k = ⊤ := by
  have hstep : ∀ m : ℕ, W ((d : ℤ) - 1 + (m : ℤ)) ≤ W ((d : ℤ) - 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      refine le_trans (fun x hx ↦ ?_) ih
      have hx' := ((injective_monodromyGradedMap_iff hW.map_mem 0 (d + m)).mp
        (hW.bijective_graded (d + m)).1) x
        (by rwa [show (0 : ℤ) + ((d + m : ℕ) : ℤ) = (d : ℤ) - 1 + ((m + 1 : ℕ) : ℤ) by omega])
        (by rw [pow_eq_zero_of_le hd (Nat.le_add_right d m), LinearMap.zero_apply]
            exact Submodule.zero_mem _)
      rwa [show (0 : ℤ) + ((d + m : ℕ) : ℤ) - 1 = (d : ℤ) - 1 + (m : ℤ) by omega] at hx'
  obtain ⟨b, hb⟩ := hW.exists_top
  exact eq_top_mono (((hW.monotone (by omega)).trans
    (hstep (b - ((d : ℤ) - 1)).toNat)).trans (hW.monotone hk)) hb

private theorem IsMonodromyWeightFiltration.zero_one_sub_eq_range {N : V →ₗ[R] V}
    {W : ℤ → Submodule R V} (hW : IsMonodromyWeightFiltration N 0 W) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : N ^ d = 0) : W (1 - (d : ℤ)) = range (N ^ (d - 1)) := by
  have hcast : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Nat.cast_sub hd1
  have htop := hW.zero_eq_top_of_pow_eq_zero hd le_rfl
  have hbot := hW.zero_eq_bot_of_pow_eq_zero hd le_rfl
  refine le_antisymm (fun y hy ↦ ?_) ?_
  · obtain ⟨x, -, hxy⟩ := ((surjective_monodromyGradedMap_iff hW.map_mem 0 (d - 1)).mp
      (hW.bijective_graded (d - 1)).2) y
      (by rwa [show (0 : ℤ) - ((d - 1 : ℕ) : ℤ) = 1 - d by omega])
    rw [show (0 : ℤ) - ((d - 1 : ℕ) : ℤ) - 1 = -(d : ℤ) by omega, hbot, Submodule.mem_bot,
      sub_eq_zero] at hxy; exact ⟨x, hxy⟩
  · rintro _ ⟨x, rfl⟩
    simpa only [hcast, show (d : ℤ) - 1 - 2 * ((d : ℤ) - 1) = 1 - (d : ℤ) by ring] using
      pow_apply_mem_filtration hW.map_mem (d - 1) ((d : ℤ) - 1)
        (htop.symm ▸ Submodule.mem_top (x := x))

private theorem IsMonodromyWeightFiltration.zero_sub_two_eq_ker {N : V →ₗ[R] V}
    {W : ℤ → Submodule R V} (hW : IsMonodromyWeightFiltration N 0 W) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : N ^ d = 0) : W ((d : ℤ) - 2) = ker (N ^ (d - 1)) := by
  have hcast : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Nat.cast_sub hd1
  have htop := hW.zero_eq_top_of_pow_eq_zero hd le_rfl
  have hbot := hW.zero_eq_bot_of_pow_eq_zero hd le_rfl
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · have hmem := pow_apply_mem_filtration hW.map_mem (d - 1) ((d : ℤ) - 2) hx
    rwa [hcast, show (d : ℤ) - 2 - 2 * ((d : ℤ) - 1) = -(d : ℤ) by ring, hbot, Submodule.mem_bot,
      ← mem_ker] at hmem
  · simpa only [show (0 : ℤ) + ((d - 1 : ℕ) : ℤ) - 1 = (d : ℤ) - 2 by omega] using
      ((injective_monodromyGradedMap_iff hW.map_mem 0 (d - 1)).mp (hW.bijective_graded (d - 1)).1)
        x (by rw [zero_add, hcast, htop]; exact Submodule.mem_top)
        (by rw [mem_ker.mp hx]; exact Submodule.zero_mem _)

private abbrev rangeInKer (N : V →ₗ[R] V) (m : ℕ) : Submodule R (ker (N ^ (m + 1))) :=
  (range (N ^ (m + 1))).submoduleOf (ker (N ^ (m + 1)))

private abbrev subquotientCarrier (N : V →ₗ[R] V) (m : ℕ) : Type v :=
  ker (N ^ (m + 1)) ⧸ rangeInKer N m

private theorem apply_eq_zero_of_mem_range_pow {N : V →ₗ[R] V} {m : ℕ} (hd : N ^ (m + 2) = 0)
    {y : V} (hy : y ∈ range (N ^ (m + 1))) : N y = 0 := by
  obtain ⟨x, rfl⟩ := hy; rw [← pow_succ_apply', hd, LinearMap.zero_apply]

private theorem apply_mem_ker_pow {N : V →ₗ[R] V} {m : ℕ} (hd : N ^ (m + 2) = 0) (x : V) :
    N x ∈ ker (N ^ (m + 1)) := by rw [mem_ker, ← pow_succ_apply, hd, LinearMap.zero_apply]

private theorem pow_apply_mem_ker_pow {N : V →ₗ[R] V} {m : ℕ} (hd : N ^ (m + 2) = 0) :
    ∀ (r : ℕ) {x : V}, x ∈ ker (N ^ (m + 1)) → (N ^ r) x ∈ ker (N ^ (m + 1))
  | 0, _, hx => by simpa only [pow_zero, one_apply_eq_self] using hx
  | r + 1, x, _ => by rw [pow_succ_apply']; exact apply_mem_ker_pow hd ((N ^ r) x)

private def subquotientEndo {N : V →ₗ[R] V} {m : ℕ} (hd : N ^ (m + 2) = 0) :
    subquotientCarrier N m →ₗ[R] subquotientCarrier N m :=
  Submodule.mapQ _ _ (N.restrict fun x _ ↦ apply_mem_ker_pow hd x) fun x hx ↦ by
    have h0 : N x.val = 0 := apply_eq_zero_of_mem_range_pow hd hx
    change N x.val ∈ range (N ^ (m + 1)); rw [h0]; exact Submodule.zero_mem _

private theorem subquotientEndo_pow_mk {N : V →ₗ[R] V} {m : ℕ} (hd : N ^ (m + 2) = 0) :
    ∀ (r : ℕ) (x : ker (N ^ (m + 1))), ((subquotientEndo hd) ^ r) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(N ^ r) x.val, pow_apply_mem_ker_pow hd r x.property⟩
  | 0, _ => rfl
  | r + 1, x => by
    rw [pow_succ_apply', subquotientEndo_pow_mk hd r x, subquotientEndo, Submodule.mapQ_apply]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (pow_succ_apply' N r x.val).symm)

private theorem subquotientEndo_pow_eq_zero {N : V →ₗ[R] V} {m : ℕ} (hd : N ^ (m + 2) = 0) :
    (subquotientEndo hd) ^ (m + 1) = 0 := by
  ext x; change ((subquotientEndo hd) ^ (m + 1)) (Submodule.Quotient.mk x) = 0
  rw [subquotientEndo_pow_mk hd (m + 1) x, Submodule.Quotient.mk_eq_zero]; exact ⟨x.val, rfl⟩

private def liftSubquotientStep {N : V →ₗ[R] V} {m : ℕ}
    (S : Submodule R (subquotientCarrier N m)) : Submodule R V :=
  (S.comap (rangeInKer N m).mkQ).map (ker (N ^ (m + 1))).subtype

private theorem mem_liftSubquotientStep_iff {N : V →ₗ[R] V} {m : ℕ}
    (S : Submodule R (subquotientCarrier N m)) (x : V) :
    x ∈ liftSubquotientStep S ↔
      ∃ hx : x ∈ ker (N ^ (m + 1)), Submodule.Quotient.mk ⟨x, hx⟩ ∈ S :=
  ⟨fun ⟨⟨_, hy⟩, hmem, rfl⟩ ↦ ⟨hy, hmem⟩, fun ⟨hx, hmem⟩ ↦ ⟨⟨x, hx⟩, hmem, rfl⟩⟩

private def projSubquotientStep {N : V →ₗ[R] V} {m : ℕ} (U : Submodule R V) :
    Submodule R (subquotientCarrier N m) :=
  (U.submoduleOf (ker (N ^ (m + 1)))).map (rangeInKer N m).mkQ

private theorem projSubquotientStep_mono {N : V →ₗ[R] V} {m : ℕ} {U₁ U₂ : Submodule R V}
    (h : U₁ ≤ U₂) :
    projSubquotientStep (N := N) (m := m) U₁ ≤ projSubquotientStep (N := N) (m := m) U₂ :=
  Submodule.map_mono (Submodule.comap_mono h)

private theorem lift_projSubquotientStep {N : V →ₗ[R] V} {m : ℕ} {U : Submodule R V}
    (hA : range (N ^ (m + 1)) ≤ U) (hB : U ≤ ker (N ^ (m + 1))) :
    liftSubquotientStep (projSubquotientStep (N := N) (m := m) U) = U := by
  ext x; rw [mem_liftSubquotientStep_iff]
  refine ⟨fun ⟨_, ⟨u, hu, hmk⟩⟩ ↦ ?_, fun hx ↦ ⟨hB hx, ⟨⟨x, hB hx⟩, hx, rfl⟩⟩⟩
  rw [Submodule.mkQ_apply, Submodule.Quotient.eq] at hmk
  exact (show u.val - (u.val - x) = x by abel) ▸ U.sub_mem hu (hA hmk)

private def liftSubquotientFiltration {N : V →ₗ[R] V} {m : ℕ}
    (W' : ℤ → Submodule R (subquotientCarrier N m)) (k : ℤ) : Submodule R V :=
  if k ≤ -((m + 2 : ℕ) : ℤ) then ⊥
  else if ((m + 2 : ℕ) : ℤ) - 1 ≤ k then ⊤ else liftSubquotientStep (W' k)

private theorem liftSubquotientFiltration_of_le_neg {N : V →ₗ[R] V} {m : ℕ}
    {W' : ℤ → Submodule R (subquotientCarrier N m)} {k : ℤ} (hk : k ≤ -((m + 2 : ℕ) : ℤ)) :
    liftSubquotientFiltration W' k = ⊥ := by rw [liftSubquotientFiltration]; split_ifs; rfl

private theorem liftSubquotientFiltration_of_ge_top {N : V →ₗ[R] V} {m : ℕ}
    {W' : ℤ → Submodule R (subquotientCarrier N m)} {k : ℤ} (hk : ((m + 2 : ℕ) : ℤ) - 1 ≤ k) :
    liftSubquotientFiltration W' k = ⊤ := by
  rw [liftSubquotientFiltration]; split_ifs <;> first | rfl | omega

private theorem liftSubquotientFiltration_of_mid {N : V →ₗ[R] V} {m : ℕ}
    {W' : ℤ → Submodule R (subquotientCarrier N m)} {k : ℤ}
    (hk₁ : 1 - ((m + 2 : ℕ) : ℤ) ≤ k) (hk₂ : k ≤ ((m + 2 : ℕ) : ℤ) - 2) :
    liftSubquotientFiltration W' k = liftSubquotientStep (W' k) := by
  rw [liftSubquotientFiltration]; split_ifs <;> first | rfl | omega

private theorem bijective_mid_iff {N : V →ₗ[R] V} {m : ℕ} (hd : N ^ (m + 2) = 0)
    {W : ℤ → Submodule R V} {W' : ℤ → Submodule R (subquotientCarrier N m)}
    (hN : ∀ k : ℤ, ∀ x ∈ W k, N x ∈ W (k - 2))
    (hN' : ∀ k : ℤ, ∀ q ∈ W' k, subquotientEndo hd q ∈ W' (k - 2)) {r : ℕ} (hr1 : 1 ≤ r)
    (hrm : r ≤ m) (hmid : ∀ k : ℤ, 1 - ((m + 2 : ℕ) : ℤ) ≤ k → k ≤ ((m + 2 : ℕ) : ℤ) - 2 →
      W k = liftSubquotientStep (W' k)) :
    Function.Bijective (monodromyGradedMap W N hN 0 r) ↔
      Function.Bijective (monodromyGradedMap W' (subquotientEndo hd) hN' 0 r) := by
  have hmem : ∀ {k : ℤ} {x : V}, 1 - ((m + 2 : ℕ) : ℤ) ≤ k → k ≤ ((m + 2 : ℕ) : ℤ) - 2 →
      (x ∈ W k ↔ ∃ hx : x ∈ ker (N ^ (m + 1)), Submodule.Quotient.mk ⟨x, hx⟩ ∈ W' k) :=
    fun hk₁ hk₂ ↦ by rw [hmid _ hk₁ hk₂, mem_liftSubquotientStep_iff]
  rw [bijective_monodromyGradedMap_iff, bijective_monodromyGradedMap_iff]
  refine ⟨fun ⟨hinj, hsurj⟩ ↦ ⟨fun q hq hNq ↦ ?_, fun q hq ↦ ?_⟩,
    fun ⟨hinj', hsurj'⟩ ↦ ⟨fun x hx hNx ↦ ?_, fun y hy ↦ ?_⟩⟩
  · induction q using Submodule.Quotient.induction_on with | _ u =>
      rw [subquotientEndo_pow_mk hd r u] at hNq
      exact ((hmem (by omega) (by omega)).mp (hinj u.val
        ((hmem (by omega) (by omega)).mpr ⟨u.property, hq⟩)
        ((hmem (by omega) (by omega)).mpr ⟨_, hNq⟩))).2
  · induction q using Submodule.Quotient.induction_on with | _ y =>
      obtain ⟨x, hxW, hxyW⟩ := hsurj y.val ((hmem (by omega) (by omega)).mpr ⟨y.property, hq⟩)
      rw [hmem (by omega) (by omega)] at hxW hxyW
      exact ⟨Submodule.Quotient.mk ⟨x, hxW.1⟩, hxW.2,
        by rw [subquotientEndo_pow_mk hd r ⟨x, hxW.1⟩]; exact hxyW.2⟩
  · rw [hmem (by omega) (by omega)] at hx hNx ⊢
    exact ⟨hx.1, hinj' (Submodule.Quotient.mk ⟨x, hx.1⟩) hx.2
      (by rw [subquotientEndo_pow_mk hd r ⟨x, hx.1⟩]; exact hNx.2)⟩
  · rw [hmem (by omega) (by omega)] at hy
    obtain ⟨q, hqW', hqdiff⟩ := hsurj' (Submodule.Quotient.mk ⟨y, hy.1⟩) hy.2
    induction q using Submodule.Quotient.induction_on with | _ u =>
      rw [subquotientEndo_pow_mk hd r u] at hqdiff
      exact ⟨u.val, (hmem (by omega) (by omega)).mpr ⟨u.property, hqW'⟩,
        (hmem (by omega) (by omega)).mpr
        ⟨Submodule.sub_mem _ (pow_apply_mem_ker_pow hd r u.property) hy.1, hqdiff⟩⟩

private theorem liftSubquotientFiltration_map_mem {N : V →ₗ[R] V} {m : ℕ} (hd : N ^ (m + 2) = 0)
    {W' : ℤ → Submodule R (subquotientCarrier N m)}
    (hW' : IsMonodromyWeightFiltration (subquotientEndo hd) 0 W')
    (hmono : Monotone (liftSubquotientFiltration W')) (k : ℤ) {x : V}
    (hx : x ∈ liftSubquotientFiltration W' k) : N x ∈ liftSubquotientFiltration W' (k - 2) := by
  have hd' : (subquotientEndo hd) ^ (m + 1) = 0 := subquotientEndo_pow_eq_zero hd
  by_cases hk_hi : ((m + 2 : ℕ) : ℤ) + 1 ≤ k
  · rw [liftSubquotientFiltration_of_ge_top (by omega)]; exact Submodule.mem_top
  · by_cases hk_top : ((m + 2 : ℕ) : ℤ) - 1 ≤ k
    · rw [liftSubquotientFiltration_of_mid (by omega) (by omega), mem_liftSubquotientStep_iff]
      refine ⟨apply_mem_ker_pow hd x, hW'.monotone (show ((m + 1 : ℕ) : ℤ) - 2 ≤ k - 2 by omega) ?_⟩
      rw [hW'.zero_sub_two_eq_ker (by omega : 1 ≤ m + 1) hd', mem_ker,
        subquotientEndo_pow_mk hd (m + 1 - 1), Submodule.Quotient.mk_eq_zero]
      change (N ^ m) (N x) ∈ range (N ^ (m + 1)); rw [← pow_succ_apply]; exact ⟨x, rfl⟩
    · by_cases hk_lo : k ≤ 2 - ((m + 2 : ℕ) : ℤ)
      · have hx' := hmono hk_lo hx
        rw [show (2 : ℤ) - ((m + 2 : ℕ) : ℤ) = 1 - ((m + 1 : ℕ) : ℤ) by omega,
          liftSubquotientFiltration_of_mid (by omega) (by omega),
          hW'.zero_one_sub_eq_range (by omega : 1 ≤ m + 1) hd', mem_liftSubquotientStep_iff] at hx'
        obtain ⟨hxB, q, hq⟩ := hx'
        induction q using Submodule.Quotient.induction_on with | _ u =>
          change ((subquotientEndo hd) ^ m) (Submodule.Quotient.mk u) =
            Submodule.Quotient.mk ⟨x, hxB⟩ at hq
          rw [subquotientEndo_pow_mk hd m u, Submodule.Quotient.eq] at hq
          have hu0 : N ((N ^ m) u.val) = 0 := by rw [← pow_succ_apply']; exact mem_ker.mp u.property
          have hdiff0 : N ((N ^ m) u.val - x) = 0 := apply_eq_zero_of_mem_range_pow hd hq
          rw [show x = (N ^ m) u.val - ((N ^ m) u.val - x) by abel, map_sub, hu0, hdiff0, sub_zero]
          exact Submodule.zero_mem _
      · rw [liftSubquotientFiltration_of_mid (by omega) (by omega), mem_liftSubquotientStep_iff]
          at hx ⊢
        exact ⟨apply_mem_ker_pow hd x, hW'.map_mem k _ hx.2⟩

private theorem bijective_of_eq_top_of_eq_bot {M : Type*} [AddCommGroup M] [Module R M]
    {U : ℤ → Submodule R M} {f : M →ₗ[R] M} (hf : ∀ k : ℤ, ∀ x ∈ U k, f x ∈ U (k - 2)) {r : ℕ}
    (htop : U (0 + (r : ℤ) - 1) = ⊤) (hbot : U (0 - (r : ℤ)) = ⊥) :
    Function.Bijective (monodromyGradedMap U f hf 0 r) := by
  rw [bijective_monodromyGradedMap_iff]; refine ⟨fun _ _ _ ↦ by rw [htop]; trivial, fun y hy ↦ ?_⟩
  rw [hbot, Submodule.mem_bot] at hy; subst hy; exact ⟨0, Submodule.zero_mem _, by simp⟩

private theorem isMonodromyWeightFiltration_liftSubquotientFiltration {N : V →ₗ[R] V} {m : ℕ}
    (hd : N ^ (m + 2) = 0) {W' : ℤ → Submodule R (subquotientCarrier N m)}
    (hW' : IsMonodromyWeightFiltration (subquotientEndo hd) 0 W') :
    IsMonodromyWeightFiltration N 0 (liftSubquotientFiltration W') := by
  have hd' : (subquotientEndo hd) ^ (m + 1) = 0 := subquotientEndo_pow_eq_zero hd
  have hA_eq : liftSubquotientFiltration W' (1 - ((m + 2 : ℕ) : ℤ)) = range (N ^ (m + 1)) := by
    rw [liftSubquotientFiltration_of_mid le_rfl (by omega),
      hW'.zero_eq_bot_of_pow_eq_zero hd' (by omega)]
    ext x; rw [mem_liftSubquotientStep_iff]
    refine ⟨fun ⟨_, h0⟩ ↦ by rwa [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at h0, ?_⟩
    rintro ⟨y, rfl⟩
    refine ⟨?_, by rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]; exact ⟨y, rfl⟩⟩
    rw [mem_ker, ← mul_apply_eq_comp, ← pow_add,
      pow_eq_zero_of_le hd (by omega : m + 2 ≤ m + 1 + (m + 1)), LinearMap.zero_apply]
  have hB_eq : liftSubquotientFiltration W' (((m + 2 : ℕ) : ℤ) - 2) = ker (N ^ (m + 1)) := by
    rw [liftSubquotientFiltration_of_mid (by omega) le_rfl,
      hW'.zero_eq_top_of_pow_eq_zero hd' (by omega)]
    ext x; rw [mem_liftSubquotientStep_iff]
    exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, Submodule.mem_top⟩⟩
  have hmono : Monotone (liftSubquotientFiltration W') := fun j k hjk ↦ by
    by_cases hj : j ≤ -((m + 2 : ℕ) : ℤ)
    · rw [liftSubquotientFiltration_of_le_neg hj]; exact bot_le
    · by_cases hk : ((m + 2 : ℕ) : ℤ) - 1 ≤ k
      · rw [liftSubquotientFiltration_of_ge_top hk]; exact le_top
      · rw [liftSubquotientFiltration_of_mid (by omega) (by omega),
          liftSubquotientFiltration_of_mid (by omega) (by omega)]
        exact Submodule.map_mono (Submodule.comap_mono (hW'.monotone hjk))
  refine ⟨hmono, ⟨((m + 2 : ℕ) : ℤ) - 1, liftSubquotientFiltration_of_ge_top le_rfl⟩,
    ⟨-((m + 2 : ℕ) : ℤ), liftSubquotientFiltration_of_le_neg le_rfl⟩,
    fun k _ hx ↦ liftSubquotientFiltration_map_mem hd hW' hmono k hx, fun r ↦ ?_⟩
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [monodromyGradedMap_zero]; exact Function.bijective_id
  · rcases le_or_gt (m + 2) r with hdr | hdr
    · exact bijective_of_eq_top_of_eq_bot _ (liftSubquotientFiltration_of_ge_top (by omega))
        (liftSubquotientFiltration_of_le_neg (by omega))
    · rcases eq_or_ne r (m + 1) with rfl | hrm1
      · rw [bijective_monodromyGradedMap_iff]; refine ⟨fun x _ hNx ↦ ?_, fun y hy ↦ ?_⟩
        · rw [show (0 : ℤ) - ((m + 1 : ℕ) : ℤ) - 1 = -((m + 2 : ℕ) : ℤ) by omega,
            liftSubquotientFiltration_of_le_neg le_rfl, Submodule.mem_bot] at hNx
          rwa [show (0 : ℤ) + ((m + 1 : ℕ) : ℤ) - 1 = ((m + 2 : ℕ) : ℤ) - 2 by omega, hB_eq,
            mem_ker]
        · rw [show (0 : ℤ) - ((m + 1 : ℕ) : ℤ) = 1 - ((m + 2 : ℕ) : ℤ) by omega, hA_eq] at hy
          obtain ⟨x, rfl⟩ := hy
          exact ⟨x, by rw [liftSubquotientFiltration_of_ge_top (by omega)]; trivial,
            by rw [sub_self]; exact Submodule.zero_mem _⟩
      · exact (bijective_mid_iff hd _ hW'.map_mem (by omega) (by omega)
          fun _ hk1 hk2 ↦ liftSubquotientFiltration_of_mid hk1 hk2).mpr (hW'.bijective_graded r)

private theorem isMonodromyWeightFiltration_projSubquotientStep {N : V →ₗ[R] V} {m : ℕ}
    (hd : N ^ (m + 2) = 0) {W : ℤ → Submodule R V} (hW : IsMonodromyWeightFiltration N 0 W) :
    liftSubquotientFiltration (fun k ↦ projSubquotientStep (N := N) (m := m) (W k)) = W ∧
      IsMonodromyWeightFiltration (subquotientEndo hd) 0
        (fun k ↦ projSubquotientStep (N := N) (m := m) (W k)) := by
  have hlift : liftSubquotientFiltration (fun k ↦ projSubquotientStep (N := N) (m := m) (W k)) =
      W := funext fun k ↦ by
    by_cases hk_lo : k ≤ -((m + 2 : ℕ) : ℤ)
    · rw [liftSubquotientFiltration_of_le_neg hk_lo, hW.zero_eq_bot_of_pow_eq_zero hd hk_lo]
    · by_cases hk_hi : ((m + 2 : ℕ) : ℤ) - 1 ≤ k
      · rw [liftSubquotientFiltration_of_ge_top hk_hi, hW.zero_eq_top_of_pow_eq_zero hd hk_hi]
      · rw [liftSubquotientFiltration_of_mid (by omega) (by omega)]
        exact lift_projSubquotientStep
          (hW.zero_one_sub_eq_range (by omega : 1 ≤ m + 2) hd ▸ hW.monotone (by omega))
          (hW.zero_sub_two_eq_ker (by omega : 1 ≤ m + 2) hd ▸ hW.monotone (by omega))
  have htop' : projSubquotientStep (N := N) (m := m) (W (((m + 2 : ℕ) : ℤ) - 2)) = ⊤ := by
    have hB := hW.zero_sub_two_eq_ker (by omega : 1 ≤ m + 2) hd
    rw [show m + 2 - 1 = m + 1 by omega] at hB
    rw [projSubquotientStep, hB, Submodule.submoduleOf_self, Submodule.map_top, Submodule.range_mkQ]
  have hbot' : projSubquotientStep (N := N) (m := m) (W (1 - ((m + 2 : ℕ) : ℤ))) = ⊥ := by
    have hA := hW.zero_one_sub_eq_range (by omega : 1 ≤ m + 2) hd
    rw [show m + 2 - 1 = m + 1 by omega] at hA; rw [projSubquotientStep, hA, Submodule.mkQ_map_self]
  have hmap' : ∀ k : ℤ, ∀ q ∈ projSubquotientStep (N := N) (m := m) (W k),
      subquotientEndo hd q ∈ projSubquotientStep (N := N) (m := m) (W (k - 2)) := by
    rintro k _ ⟨u, hu, rfl⟩; exact ⟨⟨N u.val, apply_mem_ker_pow hd u.val⟩, hW.map_mem k u.val hu,
      rfl⟩
  refine ⟨hlift, fun _ _ hjk ↦ projSubquotientStep_mono (hW.monotone hjk),
    ⟨((m + 2 : ℕ) : ℤ) - 2, htop'⟩, ⟨1 - ((m + 2 : ℕ) : ℤ), hbot'⟩, hmap', fun r ↦ ?_⟩
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [monodromyGradedMap_zero]; exact Function.bijective_id
  · rcases le_or_gt (m + 1) r with hm1r | hm1r
    · exact bijective_of_eq_top_of_eq_bot hmap'
        (eq_top_mono (projSubquotientStep_mono (hW.monotone (by omega))) htop')
        (eq_bot_mono (projSubquotientStep_mono (hW.monotone (by omega))) hbot')
    · exact (bijective_mid_iff hd hW.map_mem hmap' (by omega) (by omega)
        fun k hk1 hk2 ↦ (congrFun hlift k).symm.trans
          (liftSubquotientFiltration_of_mid hk1 hk2)).mp (hW.bijective_graded r)

private theorem isMonodromyWeightFiltration_zero_ite {N : V →ₗ[R] V} (hN1 : N ^ 1 = 0) :
    IsMonodromyWeightFiltration N 0 (fun k ↦ if 0 ≤ k then (⊤ : Submodule R V) else ⊥) := by
  have hN0 : N = 0 := by simpa only [pow_one] using hN1
  refine ⟨fun j k hjk ↦ by by_cases hj : 0 ≤ j <;> simp [hj, fun h : 0 ≤ j ↦ h.trans hjk],
    ⟨0, by simp⟩, ⟨-1, by simp⟩,
    fun _ _ _ ↦ by rw [hN0, LinearMap.zero_apply]; exact Submodule.zero_mem _, fun r ↦ ?_⟩
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [monodromyGradedMap_zero]; exact Function.bijective_id
  · exact bijective_of_eq_top_of_eq_bot _ (by simp [hr0]) (by simp [hr0])

private theorem existsUnique_zero_of_pow_eq_zero :
    ∀ (m : ℕ) {W_mod : Type v} [AddCommGroup W_mod] [Module R W_mod] (N : W_mod →ₗ[R] W_mod),
      N ^ (m + 1) = 0 → ∃! W : ℤ → Submodule R W_mod, IsMonodromyWeightFiltration N 0 W
  | 0, _, _, _, N, hN1 => by
    refine ⟨fun k ↦ if 0 ≤ k then ⊤ else ⊥, isMonodromyWeightFiltration_zero_ite hN1, fun W hW ↦ ?_⟩
    funext k; by_cases hk : 0 ≤ k <;> simp only [hk, ↓reduceIte]
    · exact hW.zero_eq_top_of_pow_eq_zero hN1 (by omega)
    · exact hW.zero_eq_bot_of_pow_eq_zero hN1 (by omega)
  | m + 1, _, _, _, N, hd => by
    obtain ⟨W', hW', huniq'⟩ :=
      existsUnique_zero_of_pow_eq_zero m (subquotientEndo hd) (subquotientEndo_pow_eq_zero hd)
    refine ⟨liftSubquotientFiltration W',
      isMonodromyWeightFiltration_liftSubquotientFiltration hd hW', fun W hW ↦ ?_⟩
    obtain ⟨hlift, hproj⟩ := isMonodromyWeightFiltration_projSubquotientStep hd hW
    rw [← hlift, huniq' _ hproj]

/-- **Deligne's Existence and Uniqueness Theorem**: every nilpotent `N : V →ₗ[R] V` over any ring
`R` and center `w : ℤ` admits a unique monodromy weight filtration `W : ℤ → Submodule R V`. -/
theorem existsUnique_isMonodromyWeightFiltration (N : V →ₗ[R] V) (hN : IsNilpotent N) (w : ℤ) :
    ∃! W : ℤ → Submodule R V, IsMonodromyWeightFiltration N w W := by
  obtain ⟨d, hd⟩ := hN
  have hd_pos : N ^ (max d 1 - 1 + 1) = 0 := by
    rw [Nat.sub_add_cancel (le_max_right d 1)]; exact pow_eq_zero_of_le hd (le_max_left d 1)
  obtain ⟨W₀, hW₀, huniq₀⟩ := existsUnique_zero_of_pow_eq_zero (max d 1 - 1) N hd_pos
  refine ⟨fun k ↦ W₀ (k - w), (isMonodromyWeightFiltration_iff_zero N w _).mpr
    (by simpa only [add_sub_cancel_right] using hW₀), fun W hW ↦ ?_⟩
  have hW_shift := huniq₀ _ ((isMonodromyWeightFiltration_iff_zero N w W).mp hW)
  funext k; simpa only [sub_add_cancel] using congrFun hW_shift (k - w)

/-- **Deligne's monodromy weight filtration** $W(N, w)$ of a nilpotent `N : V →ₗ[R] V` at `w`. -/
noncomputable def monodromyWeightFiltration (N : V →ₗ[R] V) (hN : IsNilpotent N) (w : ℤ) :
    ℤ → Submodule R V := (existsUnique_isMonodromyWeightFiltration N hN w).choose

theorem monodromyWeightFiltration_def (N : V →ₗ[R] V) (hN : IsNilpotent N) (w : ℤ) :
    monodromyWeightFiltration N hN w =
      (existsUnique_isMonodromyWeightFiltration N hN w).choose := (rfl)

/-- `monodromyWeightFiltration N hN w` satisfies `IsMonodromyWeightFiltration N w`. -/
theorem isMonodromyWeightFiltration_monodromyWeightFiltration (N : V →ₗ[R] V) (hN : IsNilpotent N)
    (w : ℤ) : IsMonodromyWeightFiltration N w (monodromyWeightFiltration N hN w) :=
  (existsUnique_isMonodromyWeightFiltration N hN w).choose_spec.1

/-- **Existence characterization**: `N` admits an admissible monodromy weight filtration centered
at `w` if and only if `N` is nilpotent. -/
theorem exists_isMonodromyWeightFiltration_iff (N : V →ₗ[R] V) (w : ℤ) :
    (∃ W : ℤ → Submodule R V, IsMonodromyWeightFiltration N w W) ↔ IsNilpotent N :=
  ⟨fun ⟨_, hW⟩ ↦ hW.isNilpotent,
    fun hN ↦ ⟨monodromyWeightFiltration N hN w,
      isMonodromyWeightFiltration_monodromyWeightFiltration N hN w⟩⟩

/-- Uniqueness: any `W` satisfying `IsMonodromyWeightFiltration N w W` equals $W(N, w)$. -/
theorem IsMonodromyWeightFiltration.eq_monodromyWeightFiltration {N : V →ₗ[R] V} {w : ℤ}
    {W : ℤ → Submodule R V} (hW : IsMonodromyWeightFiltration N w W) (hN : IsNilpotent N) :
    W = monodromyWeightFiltration N hN w :=
  (existsUnique_isMonodromyWeightFiltration N hN w).choose_spec.2 W hW

/-- At most one filtration satisfies `IsMonodromyWeightFiltration N w`. -/
theorem IsMonodromyWeightFiltration.unique {N : V →ₗ[R] V} {w : ℤ} {W₁ W₂ : ℤ → Submodule R V}
    (hW₁ : IsMonodromyWeightFiltration N w W₁) (hW₂ : IsMonodromyWeightFiltration N w W₂) :
    W₁ = W₂ :=
  (hW₁.eq_monodromyWeightFiltration hW₁.isNilpotent).trans
    (hW₂.eq_monodromyWeightFiltration hW₁.isNilpotent).symm

/-- Deligne's monodromy weight filtration `monodromyWeightFiltration N hN w` is increasing. -/
theorem monodromyWeightFiltration_monotone (N : V →ₗ[R] V) (hN : IsNilpotent N) (w : ℤ) :
    Monotone (monodromyWeightFiltration N hN w) :=
  (isMonodromyWeightFiltration_monodromyWeightFiltration N hN w).monotone

/-- Deligne's monodromy weight filtration `monodromyWeightFiltration N hN w` is exhaustive. -/
theorem monodromyWeightFiltration_exists_top (N : V →ₗ[R] V) (hN : IsNilpotent N) (w : ℤ) :
    ∃ b : ℤ, monodromyWeightFiltration N hN w b = ⊤ :=
  (isMonodromyWeightFiltration_monodromyWeightFiltration N hN w).exists_top

/-- Deligne's monodromy weight filtration `monodromyWeightFiltration N hN w` is separated. -/
theorem monodromyWeightFiltration_exists_bot (N : V →ₗ[R] V) (hN : IsNilpotent N) (w : ℤ) :
    ∃ a : ℤ, monodromyWeightFiltration N hN w a = ⊥ :=
  (isMonodromyWeightFiltration_monodromyWeightFiltration N hN w).exists_bot

/-- `N` maps every step `monodromyWeightFiltration N hN w k` into step `k - 2`. -/
theorem monodromyWeightFiltration_map_mem (N : V →ₗ[R] V) (hN : IsNilpotent N) (w k : ℤ) {x : V}
    (hx : x ∈ monodromyWeightFiltration N hN w k) :
    N x ∈ monodromyWeightFiltration N hN w (k - 2) :=
  (isMonodromyWeightFiltration_monodromyWeightFiltration N hN w).map_mem k x hx

/-- Center-shift identity: $W(N, w)_k = W(N, 0)_{k - w}$. -/
theorem monodromyWeightFiltration_apply_eq_zero_sub (N : V →ₗ[R] V) (hN : IsNilpotent N)
    (w k : ℤ) : monodromyWeightFiltration N hN w k = monodromyWeightFiltration N hN 0 (k - w) := by
  have hshift : IsMonodromyWeightFiltration N w
      (fun j ↦ monodromyWeightFiltration N hN 0 (j - w)) :=
    (isMonodromyWeightFiltration_iff_zero N w _).mpr
      (by simpa only [add_sub_cancel_right] using
        isMonodromyWeightFiltration_monodromyWeightFiltration N hN 0)
  exact (congrFun (hshift.eq_monodromyWeightFiltration hN) k).symm

/-- Simultaneous center-and-index shift invariance of `monodromyWeightFiltration`. -/
@[simp, grind =] theorem monodromyWeightFiltration_add_apply_add (N : V →ₗ[R] V)
    (hN : IsNilpotent N) (w s k : ℤ) :
    monodromyWeightFiltration N hN (w + s) (k + s) = monodromyWeightFiltration N hN w k := by
  rw [monodromyWeightFiltration_apply_eq_zero_sub N hN (w + s) (k + s),
    monodromyWeightFiltration_apply_eq_zero_sub N hN w k, show k + s - (w + s) = k - w by omega]

/-- Closed form of `monodromyWeightFiltration` for `N = 0`: a single jump at `w`. -/
@[simp, grind =] theorem monodromyWeightFiltration_zero (w k : ℤ) :
    monodromyWeightFiltration (0 : V →ₗ[R] V) IsNilpotent.zero w k = if w ≤ k then ⊤ else ⊥ := by
  have h0 := (isMonodromyWeightFiltration_zero_ite
    (pow_one (0 : V →ₗ[R] V))).eq_monodromyWeightFiltration IsNilpotent.zero
  rw [monodromyWeightFiltration_apply_eq_zero_sub, ← h0]; simp only [sub_nonneg]

section NilpotentBoundaries
variable {N : V →ₗ[R] V} (hN : IsNilpotent N)

/-- When `N ^ d = 0`, `monodromyWeightFiltration N hN w k = ⊥` for all `k ≤ w - d`. -/
theorem monodromyWeightFiltration_eq_bot_of_pow_eq_zero {d : ℕ} (hd : N ^ d = 0) (w : ℤ) {k : ℤ}
    (hk : k ≤ w - (d : ℤ)) : monodromyWeightFiltration N hN w k = ⊥ := by
  rw [monodromyWeightFiltration_apply_eq_zero_sub]
  exact (isMonodromyWeightFiltration_monodromyWeightFiltration N hN 0).zero_eq_bot_of_pow_eq_zero
    hd (by omega)

/-- Lower boundary identity: when `N ^ d = 0`, $W(N, w)_{w - d} = \bot$. -/
theorem monodromyWeightFiltration_sub_eq_bot {d : ℕ} (hd : N ^ d = 0) (w : ℤ) :
    monodromyWeightFiltration N hN w (w - (d : ℤ)) = ⊥ :=
  monodromyWeightFiltration_eq_bot_of_pow_eq_zero hN hd w le_rfl

/-- When `N ^ d = 0`, `monodromyWeightFiltration N hN w k = ⊤` for all `w + d - 1 ≤ k`. -/
theorem monodromyWeightFiltration_eq_top_of_pow_eq_zero {d : ℕ} (hd : N ^ d = 0) (w : ℤ) {k : ℤ}
    (hk : w + (d : ℤ) - 1 ≤ k) : monodromyWeightFiltration N hN w k = ⊤ := by
  rw [monodromyWeightFiltration_apply_eq_zero_sub]
  exact (isMonodromyWeightFiltration_monodromyWeightFiltration N hN 0).zero_eq_top_of_pow_eq_zero
    hd (by omega)

/-- Upper boundary identity: when `N ^ d = 0`, $W(N, w)_{w + d - 1} = \top$. -/
theorem monodromyWeightFiltration_add_sub_one_eq_top {d : ℕ} (hd : N ^ d = 0) (w : ℤ) :
    monodromyWeightFiltration N hN w (w + (d : ℤ) - 1) = ⊤ :=
  monodromyWeightFiltration_eq_top_of_pow_eq_zero hN hd w le_rfl

/-- First nontrivial step: for `1 ≤ d` and `N ^ d = 0`, $W_{w + 1 - d} = \mathrm{im}(N^{d - 1})$. -/
theorem monodromyWeightFiltration_add_one_sub_eq_range {d : ℕ} (hd1 : 1 ≤ d) (hd : N ^ d = 0)
    (w : ℤ) : monodromyWeightFiltration N hN w (w + 1 - (d : ℤ)) = range (N ^ (d - 1)) := by
  rw [monodromyWeightFiltration_apply_eq_zero_sub, show w + 1 - (d : ℤ) - w = 1 - (d : ℤ) by omega]
  exact (isMonodromyWeightFiltration_monodromyWeightFiltration N hN 0).zero_one_sub_eq_range hd1 hd

/-- Last nontrivial step: for `1 ≤ d` and `N ^ d = 0`, $W_{w + d - 2} = \ker(N^{d - 1})$. -/
theorem monodromyWeightFiltration_add_sub_two_eq_ker {d : ℕ} (hd1 : 1 ≤ d) (hd : N ^ d = 0)
    (w : ℤ) : monodromyWeightFiltration N hN w (w + (d : ℤ) - 2) = ker (N ^ (d - 1)) := by
  rw [monodromyWeightFiltration_apply_eq_zero_sub, show w + (d : ℤ) - 2 - w = (d : ℤ) - 2 by omega]
  exact (isMonodromyWeightFiltration_monodromyWeightFiltration N hN 0).zero_sub_two_eq_ker hd1 hd

/-- **Complete 4-case closed form of `monodromyWeightFiltration` when `N ^ 2 = 0`**. -/
theorem monodromyWeightFiltration_of_sq_eq_zero (hN2 : N ^ 2 = 0) (w k : ℤ) :
    monodromyWeightFiltration N hN w k =
      if k ≤ w - 2 then ⊥ else if k = w - 1 then range N else if k = w then ker N else ⊤ := by
  by_cases hk1 : k ≤ w - 2
  · simp only [hk1, ↓reduceIte]; exact monodromyWeightFiltration_eq_bot_of_pow_eq_zero hN hN2 w hk1
  · by_cases hk2 : k = w - 1
    · subst k; simp only [show ¬ w - 1 ≤ w - 2 by omega, ↓reduceIte]
      have h := monodromyWeightFiltration_add_one_sub_eq_range hN (by decide : 1 ≤ 2) hN2 w
      rwa [show w + 1 - ((2 : ℕ) : ℤ) = w - 1 by omega, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h
    · by_cases hk3 : k = w
      · subst k; simp only [show ¬ w ≤ w - 2 by omega, show ¬ w = w - 1 by omega, ↓reduceIte]
        have h := monodromyWeightFiltration_add_sub_two_eq_ker hN (by decide : 1 ≤ 2) hN2 w
        rwa [show w + ((2 : ℕ) : ℤ) - 2 = w by omega, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h
      · simp only [hk1, hk2, hk3, ↓reduceIte]
        exact monodromyWeightFiltration_eq_top_of_pow_eq_zero hN hN2 w (by omega)
end NilpotentBoundaries

/-- Order-homomorphism packaging `LinearMap.monodromyWeightFiltration N hN w` as a monotone
map `ℤ →o Submodule R V`. -/
@[expose] noncomputable def monodromyWeightOrderHom (N : V →ₗ[R] V) (hN : IsNilpotent N)
    (w : ℤ) : ℤ →o Submodule R V where
  toFun := monodromyWeightFiltration N hN w
  monotone' := monodromyWeightFiltration_monotone N hN w

/-- Evaluation of `LinearMap.monodromyWeightOrderHom` at index `k`. -/
@[simp, grind =]
theorem monodromyWeightOrderHom_apply (N : V →ₗ[R] V) (hN : IsNilpotent N) (w k : ℤ) :
    monodromyWeightOrderHom N hN w k = monodromyWeightFiltration N hN w k := rfl

/-- Over any ring `R`, `LinearMap.ker N` lies in step `W w` of any monodromy weight
filtration `W` centered at `w`. -/
theorem ker_le_monodromyWeightFiltration {N : V →ₗ[R] V} {w : ℤ} {W : ℤ → Submodule R V}
    (hW : IsMonodromyWeightFiltration N w W) : ker N ≤ W w := by
  intro x hx
  obtain ⟨b, hb⟩ := hW.exists_top
  have hstep : ∀ m : ℕ, x ∈ W (w + (m : ℤ)) → x ∈ W w := fun m ↦ by
    induction m with
    | zero => exact fun hm ↦ by simpa only [Nat.cast_zero, add_zero] using hm
    | succ m ih =>
      intro hm
      have hNx : (N ^ (m + 1)) x = 0 := by rw [pow_succ_apply, mem_ker.mp hx, map_zero]
      have hx' := ((injective_monodromyGradedMap_iff hW.map_mem w (m + 1)).mp
        (hW.bijective_graded (m + 1)).1) x hm (by rw [hNx]; exact Submodule.zero_mem _)
      exact ih (by rwa [show w + ((m + 1 : ℕ) : ℤ) - 1 = w + (m : ℤ) by omega] at hx')
  exact hstep (b - w).toNat (hW.monotone (by omega) (hb.symm ▸ Submodule.mem_top))

/-- Over any ring `R`, `LinearMap.ker N` lies in step `w` of
`LinearMap.monodromyWeightFiltration N hN w`. -/
theorem ker_le_monodromyWeightFiltration_self (N : V →ₗ[R] V) (hN : IsNilpotent N) (w : ℤ) :
    ker N ≤ monodromyWeightFiltration N hN w w :=
  ker_le_monodromyWeightFiltration (isMonodromyWeightFiltration_monodromyWeightFiltration N hN w)
end ExistenceUniqueness

/-! ### 3a–3b. Intertwining linear equivalences, direct sums, and commutant stability -/

section Equivariance
variable {R : Type u} {V : Type v} {V₂ : Type w}
variable [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup V₂] [Module R V₂]

private theorem equiv_apply_pow {N₁ : V →ₗ[R] V} {N₂ : V₂ →ₗ[R] V₂} (e : V ≃ₗ[R] V₂)
    (he : e.toLinearMap ∘ₗ N₁ = N₂ ∘ₗ e.toLinearMap) :
    ∀ (r : ℕ) (x : V), e ((N₁ ^ r) x) = (N₂ ^ r) (e x)
  | 0, _ => by simp only [pow_zero, one_apply_eq_self]
  | r + 1, x => by
    rw [pow_succ_apply', pow_succ_apply', ← equiv_apply_pow e he r x]; exact DFunLike.congr_fun he _

/-- Transport of `IsMonodromyWeightFiltration` along an intertwining `R`-linear equivalence. -/
theorem IsMonodromyWeightFiltration.map_equiv {N₁ : V →ₗ[R] V} {N₂ : V₂ →ₗ[R] V₂} {w : ℤ}
    {W₁ : ℤ → Submodule R V} (hW : IsMonodromyWeightFiltration N₁ w W₁) (e : V ≃ₗ[R] V₂)
    (he : e.toLinearMap ∘ₗ N₁ = N₂ ∘ₗ e.toLinearMap) :
    IsMonodromyWeightFiltration N₂ w (fun k ↦ (W₁ k).map e.toLinearMap) := by
  have hmap : ∀ k : ℤ, ∀ y ∈ (W₁ k).map e.toLinearMap, N₂ y ∈ (W₁ (k - 2)).map e.toLinearMap := by
    rintro k _ ⟨x, hx, rfl⟩; exact ⟨N₁ x, hW.map_mem k x hx, DFunLike.congr_fun he x⟩
  refine ⟨fun _ _ hjk ↦ Submodule.map_mono (hW.monotone hjk),
    let ⟨b, hb⟩ := hW.exists_top; ⟨b, by rw [hb, Submodule.map_top, LinearEquiv.range]⟩,
    let ⟨a, ha⟩ := hW.exists_bot; ⟨a, by rw [ha, Submodule.map_bot]⟩, hmap, fun r ↦ ?_⟩
  have hbij := (bijective_monodromyGradedMap_iff hW.map_mem w r).mp (hW.bijective_graded r)
  rw [bijective_monodromyGradedMap_iff]; refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, hze⟩
    exact ⟨x, hbij.1 x hx (e.injective ((equiv_apply_pow e he r x).trans hze.symm) ▸ hz), rfl⟩
  · rintro _ ⟨y, hy, rfl⟩; obtain ⟨x, hx, hxy⟩ := hbij.2 y hy
    exact ⟨e x, ⟨x, hx, rfl⟩, ⟨(N₁ ^ r) x - y, hxy, by simp [equiv_apply_pow e he r x]⟩⟩

/-- **Linear equivalence intertwining** for `monodromyWeightFiltration`. -/
theorem monodromyWeightFiltration_map_equiv {N₁ : V →ₗ[R] V} {N₂ : V₂ →ₗ[R] V₂}
    (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂) (e : V ≃ₗ[R] V₂)
    (he : e.toLinearMap ∘ₗ N₁ = N₂ ∘ₗ e.toLinearMap) (w k : ℤ) :
    (monodromyWeightFiltration N₁ hN₁ w k).map e.toLinearMap =
      monodromyWeightFiltration N₂ hN₂ w k :=
  congrFun (((isMonodromyWeightFiltration_monodromyWeightFiltration N₁ hN₁ w).map_equiv e
    he).eq_monodromyWeightFiltration hN₂) k

private theorem prodMap_pow_apply (N₁ : V →ₗ[R] V) (N₂ : V₂ →ₗ[R] V₂) :
    ∀ (r : ℕ) (p : V × V₂), ((N₁.prodMap N₂) ^ r) p = ((N₁ ^ r) p.1, (N₂ ^ r) p.2)
  | 0, _ => by simp only [pow_zero, one_apply_eq_self]
  | r + 1, p => by rw [pow_succ_apply', prodMap_pow_apply N₁ N₂ r p, prodMap_apply,
      ← pow_succ_apply', ← pow_succ_apply']

/-- Product of two monodromy weight filtrations at a common center `w`. -/
theorem IsMonodromyWeightFiltration.prodMap {N₁ : V →ₗ[R] V} {N₂ : V₂ →ₗ[R] V₂} {w : ℤ}
    {W₁ : ℤ → Submodule R V} {W₂ : ℤ → Submodule R V₂}
    (hW₁ : IsMonodromyWeightFiltration N₁ w W₁) (hW₂ : IsMonodromyWeightFiltration N₂ w W₂) :
    IsMonodromyWeightFiltration (N₁.prodMap N₂) w (fun k ↦ (W₁ k).prod (W₂ k)) := by
  have hmap : ∀ k : ℤ, ∀ p ∈ (W₁ k).prod (W₂ k),
      N₁.prodMap N₂ p ∈ (W₁ (k - 2)).prod (W₂ (k - 2)) :=
    fun k p hp ↦ ⟨hW₁.map_mem k p.1 hp.1, hW₂.map_mem k p.2 hp.2⟩
  refine ⟨fun _ _ hjk ↦ Submodule.prod_mono (hW₁.monotone hjk) (hW₂.monotone hjk), ?_, ?_, hmap,
    fun r ↦ ?_⟩
  · obtain ⟨b₁, hb₁⟩ := hW₁.exists_top; obtain ⟨b₂, hb₂⟩ := hW₂.exists_top
    exact ⟨max b₁ b₂, by rw [eq_top_mono (hW₁.monotone (le_max_left _ _)) hb₁,
      eq_top_mono (hW₂.monotone (le_max_right _ _)) hb₂, Submodule.prod_top]⟩
  · obtain ⟨a₁, ha₁⟩ := hW₁.exists_bot; obtain ⟨a₂, ha₂⟩ := hW₂.exists_bot
    exact ⟨min a₁ a₂, by rw [eq_bot_mono (hW₁.monotone (min_le_left _ _)) ha₁,
      eq_bot_mono (hW₂.monotone (min_le_right _ _)) ha₂, Submodule.prod_bot]⟩
  · rw [bijective_monodromyGradedMap_iff]
    have hb₁ := (bijective_monodromyGradedMap_iff hW₁.map_mem w r).mp (hW₁.bijective_graded r)
    have hb₂ := (bijective_monodromyGradedMap_iff hW₂.map_mem w r).mp (hW₂.bijective_graded r)
    refine ⟨fun p hp hNp ↦ ?_, fun q hq ↦ ?_⟩
    · rw [prodMap_pow_apply] at hNp; exact ⟨hb₁.1 p.1 hp.1 hNp.1, hb₂.1 p.2 hp.2 hNp.2⟩
    · obtain ⟨x₁, hx₁, hy₁⟩ := hb₁.2 q.1 hq.1; obtain ⟨x₂, hx₂, hy₂⟩ := hb₂.2 q.2 hq.2
      exact ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, by rw [prodMap_pow_apply]; exact ⟨hy₁, hy₂⟩⟩

/-- Compatibility of `monodromyWeightFiltration` with direct sums `N₁.prodMap N₂`. -/
theorem monodromyWeightFiltration_prodMap {N₁ : V →ₗ[R] V} {N₂ : V₂ →ₗ[R] V₂}
    (hN₁ : IsNilpotent N₁) (hN₂ : IsNilpotent N₂) (hN₁₂ : IsNilpotent (N₁.prodMap N₂)) (w k : ℤ) :
    monodromyWeightFiltration (N₁.prodMap N₂) hN₁₂ w k =
      (monodromyWeightFiltration N₁ hN₁ w k).prod (monodromyWeightFiltration N₂ hN₂ w k) :=
  (congrFun (((isMonodromyWeightFiltration_monodromyWeightFiltration N₁ hN₁ w).prodMap
    (isMonodromyWeightFiltration_monodromyWeightFiltration N₂ hN₂ w)).eq_monodromyWeightFiltration
      hN₁₂) k).symm

private def shearEquiv (T : V →ₗ[R] V) : (V × V) ≃ₗ[R] (V × V) where
  toFun p := (p.1, p.2 + T p.1)
  invFun p := (p.1, p.2 - T p.1)
  left_inv p := Prod.ext rfl (add_sub_cancel_right p.2 (T p.1))
  right_inv p := Prod.ext rfl (sub_add_cancel p.2 (T p.1))
  map_add' p q := Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
  map_smul' c p := Prod.ext rfl (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add,
    RingHom.id_apply])

/-- **Commutant stability (composition form)**: `T ∘ₗ N = N ∘ₗ T` stabilizes $W(N, w)_k$. -/
theorem monodromyWeightFiltration_map_le_of_comp_eq {N T : V →ₗ[R] V} (hN : IsNilpotent N)
    (hTN : T ∘ₗ N = N ∘ₗ T) (w k : ℤ) :
    (monodromyWeightFiltration N hN w k).map T ≤ monodromyWeightFiltration N hN w k := by
  obtain ⟨d, hd⟩ := hN
  have hNN : IsNilpotent (N.prodMap N) := ⟨d, ext fun p ↦ by rw [prodMap_pow_apply, hd]; rfl⟩
  have hshear : (shearEquiv T).toLinearMap ∘ₗ N.prodMap N =
      N.prodMap N ∘ₗ (shearEquiv T).toLinearMap := ext fun p ↦ Prod.ext rfl <| by
    have hc : T (N p.1) = N (T p.1) := DFunLike.congr_fun hTN p.1
    change N p.2 + T (N p.1) = N (p.2 + T p.1); rw [map_add, hc]
  have heq := monodromyWeightFiltration_map_equiv hNN hNN (shearEquiv T) hshear w k
  rw [monodromyWeightFiltration_prodMap ⟨d, hd⟩ ⟨d, hd⟩ hNN w k] at heq
  rintro _ ⟨x, hx, rfl⟩
  have hmem : (x, (0 : V) + T x) ∈
      (monodromyWeightFiltration N ⟨d, hd⟩ w k).prod (monodromyWeightFiltration N ⟨d, hd⟩ w k) :=
    heq ▸ ⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, rfl⟩
  have h2 := (Submodule.mem_prod.mp hmem).2; rwa [zero_add] at h2

/-- **Commutant stability**: every `T : V →ₗ[R] V` with `Commute T N` stabilizes $W(N, w)_k$. -/
theorem monodromyWeightFiltration_map_le_of_commute {N T : V →ₗ[R] V} (hN : IsNilpotent N)
    (hTN : Commute T N) (w k : ℤ) :
    (monodromyWeightFiltration N hN w k).map T ≤ monodromyWeightFiltration N hN w k :=
  monodromyWeightFiltration_map_le_of_comp_eq hN
    (ext fun x ↦ by simpa only [comp_apply, ← mul_apply_eq_comp] using DFunLike.congr_fun hTN x) w k
end Equivariance

/-- Non-vacuity and non-tautology witnesses for `IsMonodromyWeightFiltration` on `ℤ × ℤ`. -/
theorem exists_isMonodromyWeightFiltration_intProd :
    Nontrivial (ℤ × ℤ) ∧
      (∃ (N : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) (W : ℤ → Submodule ℤ (ℤ × ℤ)),
        N ≠ 0 ∧ IsMonodromyWeightFiltration N 1 W) ∧
      ∃ (N : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) (W : ℤ → Submodule ℤ (ℤ × ℤ)),
        Monotone W ∧ (∃ b, W b = ⊤) ∧ (∃ a, W a = ⊥) ∧ (∀ k, ∀ x ∈ W k, N x ∈ W (k - 2)) ∧
        ¬ IsMonodromyWeightFiltration N 1 W := by
  let N : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) := (LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ)
  have hN0 : N ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst (DFunLike.congr_fun h (0, 1)))
  have hN2 : N ^ 2 = 0 := ext fun _ ↦ by simp [N, sq]
  have hNil : IsNilpotent N := ⟨2, hN2⟩
  refine ⟨inferInstance, ⟨N, monodromyWeightFiltration N hNil 1, hN0,
    isMonodromyWeightFiltration_monodromyWeightFiltration N hNil 1⟩,
    ⟨N, monodromyWeightFiltration N hNil 0, monodromyWeightFiltration_monotone N hNil 0,
      monodromyWeightFiltration_exists_top N hNil 0, monodromyWeightFiltration_exists_bot N hNil 0,
      fun k _ hx ↦ monodromyWeightFiltration_map_mem N hNil 0 k hx, fun hbad ↦ ?_⟩⟩
  have heq := congrFun (hbad.eq_monodromyWeightFiltration hNil) 1
  rw [monodromyWeightFiltration_of_sq_eq_zero hNil hN2 0 1,
    monodromyWeightFiltration_of_sq_eq_zero hNil hN2 1 1] at heq
  split_ifs at heq <;> try omega
  have hmem : ((0 : ℤ), (1 : ℤ)) ∈ ker N := heq ▸ Submodule.mem_top
  exact one_ne_zero (congrArg Prod.fst (mem_ker.mp hmem))

end LinearMap
