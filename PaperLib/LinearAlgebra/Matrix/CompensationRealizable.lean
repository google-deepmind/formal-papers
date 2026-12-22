/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.GuoCompensation

import Mathlib.Data.Rat.Cast.Order

/-!
# Borobia–Moro–Soto `C`-Realizability and NIEP Soundness

This module develops ordered Perron roots over linearly ordered rings (`Matrix.IsOrderedPerronRoot`)
and the Borobia–Moro–Soto `C`-realizability calculus (`Matrix.CRealizableStep`,
`Matrix.IsCRealizable`) generated from `n` zero singletons `{0}` under multiset union, Brauer's
Perron shift, and Guo's compensation operations, together with order-preserving ring functoriality,
positive scalar homogeneity, nonnegative inverse eigenvalue problem (NIEP) soundness over `ℝ`,
low-dimensional realizability witnesses, and the Borobia–Canogar integer homogeneous descent
conjecture (`Matrix.CompensationIntegerDescentConjecture`). All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.IsOrderedPerronRoot`: predicate expressing that `r : α` belongs to `Λ : Multiset α` and
  dominates `|x|` for every `x ∈ Λ`.
* `Matrix.CRealizableStep`: single-step transition relation on `Multiset (Multiset α)` combining
  multiset join, Brauer's Perron-root shift, and Guo's positive/negative compensation shifts.
* `Matrix.IsCRealizable`: inductive `C`-realizability predicate on `Multiset α` defined via
  reachability of `{Λ}` from `Λ.card` copies of `{0}` under `CRealizableStep`.
* `Matrix.CompensationIntegerDescentConjecture`: open conjecture asserting that `IsCRealizable` on
  `Multiset ℤ` descends along positive integer scalar multiplication `Λ.map (m * ·)`.

## Main results

* **Ordered Perron roots**: `Matrix.isOrderedPerronRoot_def`, `Matrix.isOrderedPerronRoot_iff`,
  `Matrix.not_isOrderedPerronRoot_zero`, `Matrix.IsOrderedPerronRoot.ne_zero_multiset`,
  `Matrix.IsOrderedPerronRoot.unique`, `Matrix.IsOrderedPerronRoot.nonneg`,
  `Matrix.isOrderedPerronRoot_cons_self_iff`, `Matrix.isOrderedPerronRoot_singleton_zero`,
  `Matrix.IsOrderedPerronRoot.perron_shift`, `Matrix.IsOrderedPerronRoot.guo_shift`,
  `Matrix.IsOrderedPerronRoot.smul_pos`, `Matrix.isOrderedPerronRoot_map_mul_pos_iff`,
  `Matrix.isOrderedPerronRoot_map_iff_of_strictMono`,
  `Matrix.IsOrderedPerronRoot.map_of_strictMono`.
* **Complex Perron-root bridge**: `Matrix.isPerronRootMultiset_map_ofReal_iff`,
  `Matrix.isPerronRootMultiset_map_ratCast_iff`, `Matrix.isPerronRootMultiset_map_intCast_iff`.
* **Combinatorial closure and structural induction**: `Matrix.isCRealizable_def`,
  `Matrix.CRealizableStep.add_right`, `Matrix.CRealizableStep.reflTransGen_add_right`,
  `Matrix.not_isCRealizable_zero`, `Matrix.isCRealizable_singleton_zero`,
  `Matrix.IsCRealizable.ne_zero`, `Matrix.IsCRealizable.of_reflTransGen`,
  `Matrix.IsCRealizable.add`, `Matrix.IsCRealizable.perron_shift`,
  `Matrix.IsCRealizable.guo_add`, `Matrix.IsCRealizable.guo_sub`,
  `Matrix.IsCRealizable.induction_on`.
* **Functoriality, homogeneity, NIEP soundness, and witnesses**:
  `Matrix.IsCRealizable.map_of_strictMono`, `Matrix.IsCRealizable.smul_pos`,
  `Matrix.isCRealizable_map_mul_pos_iff`, `Matrix.IsCRealizable.isNonnegSpectrumRealizable`,
  `Matrix.IsCRealizable.exists_isOrderedPerronRoot`, `Matrix.IsCRealizable.sum_nonneg`,
  `Matrix.isCRealizable_two_neg_two`, `Matrix.isCRealizable_three_neg_one_neg_one`,
  `Matrix.not_isCRealizable_neg_two_one`, `Matrix.isCRealizable_singleton_iff`.
* **Integer homogeneous descent equivalences**:
  `Matrix.compensationIntegerDescentConjecture_def`,
  `Matrix.compensationIntegerDescentConjecture_iff`, `Matrix.isCRealizable_map_mul_pos_int_iff`.

## References

* A. Borobia, J. Moro, and R. L. Soto, *Negativity compensation in the nonnegative inverse
  eigenvalue problem*, Linear Algebra Appl. 393 (2004), 73–89, doi:10.1016/j.laa.2003.10.023.
* A. Borobia, R. Canogar, J. Moro, and R. L. Soto, *A unified view on compensation criteria in the
  real nonnegative inverse eigenvalue problem*, Linear Algebra Appl. 428 (2008), no. 11–12,
  2574–2584, doi:10.1016/j.laa.2007.11.031.
* W. Guo, *Eigenvalues of nonnegative matrices*, Linear Algebra Appl. 266 (1997), 261–270,
  doi:10.1016/S0024-3795(96)00007-9.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Classics in
  Applied Mathematics 9, SIAM, Philadelphia, 1994, doi:10.1137/1.9781611971262.
* Alberto Borobia, Roberto Canogar, *A simplification of the C-realizability criterion for the
  Nonnegative Inverse Eigenvalue Problem for integers*, arXiv:2401.07857 (2024) (source licensed
  under CC BY 4.0).

## Tags

nonnegative inverse eigenvalue problem, NIEP, C-realizability, Perron root, compensation
-/

public section

namespace Matrix

/-! ### 1. Ordered Perron Roots over Linearly Ordered Rings -/

section OrderedPerronRoot

/-- `r : α` is the ordered Perron root of `Λ : Multiset α` over a linearly ordered ring `α` if
`r ∈ Λ` and `|x| ≤ r` for all `x ∈ Λ`. -/
@[expose] def IsOrderedPerronRoot {α : Type*} [Ring α] [LinearOrder α]
    (Λ : Multiset α) (r : α) : Prop :=
  r ∈ Λ ∧ ∀ x ∈ Λ, |x| ≤ r

/-- Definitional unfolding of `Matrix.IsOrderedPerronRoot`. -/
theorem isOrderedPerronRoot_def {α : Type*} [Ring α] [LinearOrder α] (Λ : Multiset α) (r : α) :
    IsOrderedPerronRoot Λ r ↔ r ∈ Λ ∧ ∀ x ∈ Λ, |x| ≤ r :=
  Iff.rfl

/-- Characterization of `Matrix.IsOrderedPerronRoot` by membership and absolute-value dominance. -/
@[grind =]
theorem isOrderedPerronRoot_iff {α : Type*} [Ring α] [LinearOrder α] {Λ : Multiset α} {r : α} :
    IsOrderedPerronRoot Λ r ↔ r ∈ Λ ∧ ∀ x ∈ Λ, |x| ≤ r :=
  Iff.rfl

/-- The empty multiset admits no ordered Perron root. -/
@[simp]
theorem not_isOrderedPerronRoot_zero {α : Type*} [Ring α] [LinearOrder α] (r : α) :
    ¬ IsOrderedPerronRoot 0 r := by
  simp [isOrderedPerronRoot_def]

/-- Any multiset admitting an ordered Perron root is nonempty (`Λ ≠ 0`). -/
theorem IsOrderedPerronRoot.ne_zero_multiset {α : Type*} [Ring α] [LinearOrder α]
    {Λ : Multiset α} {r : α} (h : IsOrderedPerronRoot Λ r) : Λ ≠ 0 :=
  Multiset.ne_zero_iff_exists_mem.mpr ⟨r, h.1⟩

/-- The ordered Perron root of a multiset `Λ` is unique whenever it exists. -/
theorem IsOrderedPerronRoot.unique {α : Type*} [Ring α] [LinearOrder α]
    {Λ : Multiset α} {r₁ r₂ : α}
    (h₁ : IsOrderedPerronRoot Λ r₁) (h₂ : IsOrderedPerronRoot Λ r₂) : r₁ = r₂ :=
  le_antisymm ((le_abs_self r₁).trans (h₂.2 r₁ h₁.1)) ((le_abs_self r₂).trans (h₁.2 r₂ h₂.1))

section StrictOrderedCommRing
variable {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]

/-- Any ordered Perron root `r` of a multiset over a strict ordered commutative ring satisfies
`0 ≤ r`. -/
theorem IsOrderedPerronRoot.nonneg {Λ : Multiset α} {r : α} (h : IsOrderedPerronRoot Λ r) :
    0 ≤ r :=
  (abs_nonneg r).trans (h.2 r h.1)

/-- `r` is the ordered Perron root of `r ::ₘ Δ` if and only if `0 ≤ r` and `|x| ≤ r` for all
`x ∈ Δ`. -/
@[grind =]
theorem isOrderedPerronRoot_cons_self_iff {Δ : Multiset α} {r : α} :
    IsOrderedPerronRoot (r ::ₘ Δ) r ↔ 0 ≤ r ∧ ∀ x ∈ Δ, |x| ≤ r := by
  refine ⟨fun h ↦ ⟨h.nonneg, fun x hx ↦ h.2 x (Multiset.mem_cons_of_mem hx)⟩,
    fun ⟨hr, hΔ⟩ ↦ ⟨Multiset.mem_cons_self r Δ, fun x hx ↦ ?_⟩⟩
  rcases Multiset.mem_cons.mp hx with rfl | hxΔ
  · rw [abs_of_nonneg hr]
  · exact hΔ x hxΔ

/-- `0` is the ordered Perron root of `{0}`. -/
@[simp]
theorem isOrderedPerronRoot_singleton_zero :
    IsOrderedPerronRoot ({(0 : α)} : Multiset α) 0 := by
  simp [isOrderedPerronRoot_def]

/-- Increasing the ordered Perron root `r` of `r ::ₘ Δ` by `ε > 0` yields a multiset with ordered
Perron root `r + ε`. -/
theorem IsOrderedPerronRoot.perron_shift {Δ : Multiset α} {r ε : α}
    (hr : IsOrderedPerronRoot (r ::ₘ Δ) r) (hε : 0 < ε) :
    IsOrderedPerronRoot ((r + ε) ::ₘ Δ) (r + ε) := by
  rw [isOrderedPerronRoot_cons_self_iff] at hr ⊢
  exact ⟨add_nonneg hr.1 hε.le, fun x hx ↦ (hr.2 x hx).trans (lt_add_of_pos_right r hε).le⟩

/-- Applying Guo's compensation shift `(r, a) ↦ (r + ε, a ± ε)` with `ε > 0` preserves ordered
Perron dominance at `r + ε`. -/
theorem IsOrderedPerronRoot.guo_shift {Δ : Multiset α} {r a ε δ : α}
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (hε : 0 < ε) (hδ : δ = ε ∨ δ = -ε) :
    IsOrderedPerronRoot ((r + ε) ::ₘ (a + δ) ::ₘ Δ) (r + ε) := by
  rw [isOrderedPerronRoot_cons_self_iff] at hr ⊢
  refine ⟨add_nonneg hr.1 hε.le, fun x hx ↦ ?_⟩
  rcases Multiset.mem_cons.mp hx with rfl | hxΔ
  · have hδ_abs : |δ| = ε := by rcases hδ with rfl | rfl <;> simp [abs_of_pos hε]
    exact (abs_add_le a δ).trans (hδ_abs ▸ add_le_add (hr.2 a (Multiset.mem_cons_self a Δ)) le_rfl)
  · exact (hr.2 x (Multiset.mem_cons_of_mem hxΔ)).trans (lt_add_of_pos_right r hε).le

/-- Positive scalar multiplication preserves ordered Perron roots. -/
theorem IsOrderedPerronRoot.smul_pos {Λ : Multiset α} {r c : α} (hc : 0 < c)
    (h : IsOrderedPerronRoot Λ r) : IsOrderedPerronRoot (Λ.map (c * ·)) (c * r) := by
  refine ⟨Multiset.mem_map_of_mem (c * ·) h.1, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
  rw [abs_mul, abs_of_pos hc]
  exact mul_le_mul_of_nonneg_left (h.2 x hx) hc.le

/-- Positive scalar multiplication preserves and reflects ordered Perron roots. -/
@[simp, grind =]
theorem isOrderedPerronRoot_map_mul_pos_iff {Λ : Multiset α} {r c : α} (hc : 0 < c) :
    IsOrderedPerronRoot (Λ.map (c * ·)) (c * r) ↔ IsOrderedPerronRoot Λ r := by
  refine ⟨fun h ↦ ?_, IsOrderedPerronRoot.smul_pos hc⟩
  obtain ⟨x₀, hx₀, hcx⟩ := Multiset.mem_map.mp h.1
  obtain rfl : x₀ = r := mul_left_cancel₀ hc.ne' hcx
  refine ⟨hx₀, fun x hx ↦ ?_⟩
  have hle := h.2 (c * x) (Multiset.mem_map_of_mem (c * ·) hx)
  rw [abs_mul, abs_of_pos hc] at hle
  exact le_of_mul_le_mul_left hle hc

end StrictOrderedCommRing

private lemma map_abs_of_strictMono
    {α β : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    [CommRing β] [LinearOrder β] [IsStrictOrderedRing β]
    {f : α →+* β} (hf : StrictMono f) (a : α) : |f a| = f |a| := by
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg (by simpa only [map_zero] using hf.monotone ha), abs_of_nonneg ha]
  · rw [abs_of_neg (by simpa only [map_zero] using hf ha), abs_of_neg ha, map_neg]

/-- Strictly monotone ring homomorphisms preserve and reflect ordered Perron roots. -/
@[simp, grind =]
theorem isOrderedPerronRoot_map_iff_of_strictMono
    {α β : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    [CommRing β] [LinearOrder β] [IsStrictOrderedRing β]
    {f : α →+* β} (hf : StrictMono f) {Λ : Multiset α} {r : α} :
    IsOrderedPerronRoot (Λ.map f) (f r) ↔ IsOrderedPerronRoot Λ r := by
  refine ⟨fun ⟨hmem, hle⟩ ↦ ?_, fun ⟨hmem, hle⟩ ↦ ?_⟩
  · obtain ⟨x₀, hx₀, hfx⟩ := Multiset.mem_map.mp hmem
    obtain rfl : x₀ = r := hf.injective hfx
    exact ⟨hx₀, fun x hx ↦ hf.le_iff_le.mp <|
      (map_abs_of_strictMono hf x) ▸ hle (f x) (Multiset.mem_map_of_mem f hx)⟩
  · refine ⟨Multiset.mem_map_of_mem f hmem, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    rw [map_abs_of_strictMono hf x]
    exact hf.monotone (hle x hx)

/-- Strictly monotone ring homomorphisms preserve ordered Perron roots. -/
theorem IsOrderedPerronRoot.map_of_strictMono
    {α β : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    [CommRing β] [LinearOrder β] [IsStrictOrderedRing β]
    {f : α →+* β} (hf : StrictMono f) {Λ : Multiset α} {r : α}
    (h : IsOrderedPerronRoot Λ r) : IsOrderedPerronRoot (Λ.map f) (f r) :=
  (isOrderedPerronRoot_map_iff_of_strictMono hf).mpr h

/-- Over `ℝ`, complex Perron-root dominance of `Λ.map Complex.ofReal` at `r` coincides with
`IsOrderedPerronRoot Λ r`. -/
@[simp, grind =]
theorem isPerronRootMultiset_map_ofReal_iff {Λ : Multiset ℝ} {r : ℝ} :
    IsPerronRootMultiset (Λ.map Complex.ofReal) r ↔ IsOrderedPerronRoot Λ r := by
  rw [isPerronRootMultiset_iff, isOrderedPerronRoot_def]
  refine ⟨fun ⟨hmem, hle⟩ ↦ ?_, fun ⟨hmem, hle⟩ ↦ ?_⟩
  · obtain ⟨x₀, hx₀, hx_eq⟩ := Multiset.mem_map.mp hmem
    obtain rfl := Complex.ofReal_injective hx_eq
    exact ⟨hx₀, fun x hx ↦ by
      simpa [Complex.norm_real, Real.norm_eq_abs] using
        hle (x : ℂ) (Multiset.mem_map_of_mem Complex.ofReal hx)⟩
  · refine ⟨Multiset.mem_map_of_mem Complex.ofReal hmem, fun μ hμ ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hμ
    simpa [Complex.norm_real, Real.norm_eq_abs] using hle x hx

/-- Over `ℚ`, complex Perron-root dominance under `ℚ ↪ ℂ` coincides with `IsOrderedPerronRoot`
over `ℚ`. -/
@[simp, grind =]
theorem isPerronRootMultiset_map_ratCast_iff {Λ : Multiset ℚ} {r : ℚ} :
    IsPerronRootMultiset (Λ.map fun q : ℚ ↦ (q : ℂ)) (r : ℝ) ↔ IsOrderedPerronRoot Λ r := by
  rw [show (Λ.map fun q : ℚ ↦ (q : ℂ)) = (Λ.map (Rat.castHom ℝ)).map Complex.ofReal by
    simp [Multiset.map_map], isPerronRootMultiset_map_ofReal_iff]
  exact isOrderedPerronRoot_map_iff_of_strictMono (f := Rat.castHom ℝ) fun _ _ h ↦ by
    simpa using (Rat.cast_lt (K := ℝ)).mpr h

/-- Over `ℤ`, complex Perron-root dominance under `ℤ ↪ ℂ` coincides with `IsOrderedPerronRoot`
over `ℤ`. -/
@[simp, grind =]
theorem isPerronRootMultiset_map_intCast_iff {Λ : Multiset ℤ} {r : ℤ} :
    IsPerronRootMultiset (Λ.map fun z : ℤ ↦ (z : ℂ)) (r : ℝ) ↔ IsOrderedPerronRoot Λ r := by
  rw [show (Λ.map fun z : ℤ ↦ (z : ℂ)) = (Λ.map (Int.castRingHom ℝ)).map Complex.ofReal by
    simp [Multiset.map_map], isPerronRootMultiset_map_ofReal_iff]
  exact isOrderedPerronRoot_map_iff_of_strictMono (f := Int.castRingHom ℝ) fun _ _ h ↦ by
    simpa using (Int.cast_lt (R := ℝ)).mpr h

end OrderedPerronRoot

/-! ### 2. Borobia–Moro–Soto `C`-Realizability Calculus -/

section CRealizableDef
variable {α : Type*} [Ring α] [LinearOrder α]

/-- Unpartitioned Borobia–Moro–Soto `C`-realizability step on finite collections of multisets
over `α`: joining two multisets, Brauer Perron-root shift, and Guo positive/negative compensation.
-/
inductive CRealizableStep : Multiset (Multiset α) → Multiset (Multiset α) → Prop
  | join (Γ₁ Γ₂ : Multiset α) (R : Multiset (Multiset α)) :
      CRealizableStep (Γ₁ ::ₘ Γ₂ ::ₘ R) ((Γ₁ + Γ₂) ::ₘ R)
  | perron_shift {r ε : α} {Δ : Multiset α} (R : Multiset (Multiset α))
      (hr : IsOrderedPerronRoot (r ::ₘ Δ) r) (hε : 0 < ε) :
      CRealizableStep ((r ::ₘ Δ) ::ₘ R) (((r + ε) ::ₘ Δ) ::ₘ R)
  | guo_add {r a ε : α} {Δ : Multiset α} (R : Multiset (Multiset α))
      (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (hε : 0 < ε) :
      CRealizableStep ((r ::ₘ a ::ₘ Δ) ::ₘ R) (((r + ε) ::ₘ (a + ε) ::ₘ Δ) ::ₘ R)
  | guo_sub {r a ε : α} {Δ : Multiset α} (R : Multiset (Multiset α))
      (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (hε : 0 < ε) :
      CRealizableStep ((r ::ₘ a ::ₘ Δ) ::ₘ R) (((r + ε) ::ₘ (a - ε) ::ₘ Δ) ::ₘ R)

/-- Unpartitioned Borobia–Moro–Soto `C`-realizability of `Λ : Multiset α`: the singleton
collection `{Λ}` is reachable from `Λ.card` copies of `{0}` via `CRealizableStep`. -/
@[expose] def IsCRealizable (Λ : Multiset α) : Prop :=
  Relation.ReflTransGen CRealizableStep (Multiset.replicate Λ.card {0}) {Λ}

/-- Definitional unfolding of `Matrix.IsCRealizable`. -/
theorem isCRealizable_def (Λ : Multiset α) :
    IsCRealizable Λ ↔
      Relation.ReflTransGen CRealizableStep (Multiset.replicate Λ.card {0}) {Λ} :=
  Iff.rfl

/-- Single-step context extension on the right for `CRealizableStep`. -/
theorem CRealizableStep.add_right {F F' : Multiset (Multiset α)} (S : Multiset (Multiset α))
    (h : CRealizableStep F F') : CRealizableStep (F + S) (F' + S) := by
  rcases h with ⟨Γ₁, Γ₂, R⟩ | ⟨R, hr, hε⟩ | ⟨R, hr, hε⟩ | ⟨R, hr, hε⟩
  · simpa [Multiset.cons_add] using CRealizableStep.join Γ₁ Γ₂ (R + S)
  · simpa [Multiset.cons_add] using CRealizableStep.perron_shift (R + S) hr hε
  · simpa [Multiset.cons_add] using CRealizableStep.guo_add (R + S) hr hε
  · simpa [Multiset.cons_add] using CRealizableStep.guo_sub (R + S) hr hε

/-- Reflexive-transitive context extension on the right for `CRealizableStep`. -/
theorem CRealizableStep.reflTransGen_add_right {F F' : Multiset (Multiset α)}
    (S : Multiset (Multiset α)) (h : Relation.ReflTransGen CRealizableStep F F') :
    Relation.ReflTransGen CRealizableStep (F + S) (F' + S) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (hs.add_right S)

private lemma cRealizableStep_sum_card {F F' : Multiset (Multiset α)}
    (h : CRealizableStep F F') : (F.map Multiset.card).sum = (F'.map Multiset.card).sum := by
  cases h <;> simp [add_assoc]

private lemma reflTransGen_sum_card {F F' : Multiset (Multiset α)}
    (h : Relation.ReflTransGen CRealizableStep F F') :
    (F.map Multiset.card).sum = (F'.map Multiset.card).sum := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (cRealizableStep_sum_card hs)

private lemma ne_zero_of_cRealizableStep {F F' : Multiset (Multiset α)}
    (h : CRealizableStep F F') : F ≠ 0 := by
  cases h <;> exact Multiset.cons_ne_zero

/-- The empty multiset is not `C`-realizable. -/
@[simp]
theorem not_isCRealizable_zero : ¬ IsCRealizable (0 : Multiset α) := by
  rw [isCRealizable_def]
  intro h
  have h0 : Multiset.replicate (0 : Multiset α).card ({(0 : α)} : Multiset α) = 0 := by simp
  rw [h0] at h
  rcases Relation.ReflTransGen.cases_head h with heq | ⟨_, hstep, _⟩
  · exact Multiset.singleton_ne_zero (0 : Multiset α) heq.symm
  · exact ne_zero_of_cRealizableStep hstep rfl

/-- The singleton `{0}` is `C`-realizable. -/
@[simp]
theorem isCRealizable_singleton_zero : IsCRealizable ({(0 : α)} : Multiset α) := by
  rw [isCRealizable_def]
  simpa using Relation.ReflTransGen.refl

/-- Any `C`-realizable multiset is nonempty (`Λ ≠ 0`). -/
theorem IsCRealizable.ne_zero {Λ : Multiset α} (h : IsCRealizable Λ) : Λ ≠ 0 := by
  rintro rfl
  exact not_isCRealizable_zero h

/-- Any `C`-realizable derivation from `m` copies of `{0}` to `{Λ}` satisfies `m = Λ.card` and
yields `IsCRealizable Λ`. -/
theorem IsCRealizable.of_reflTransGen {m : ℕ} {Λ : Multiset α}
    (h : Relation.ReflTransGen CRealizableStep (Multiset.replicate m {(0 : α)}) {Λ}) :
    m = Λ.card ∧ IsCRealizable Λ := by
  have hm : m = Λ.card := by simpa using reflTransGen_sum_card h
  subst hm
  exact ⟨rfl, (isCRealizable_def Λ).mpr h⟩

/-- Multiset union closure of `IsCRealizable`. -/
theorem IsCRealizable.add {Λ₁ Λ₂ : Multiset α}
    (h₁ : IsCRealizable Λ₁) (h₂ : IsCRealizable Λ₂) : IsCRealizable (Λ₁ + Λ₂) := by
  rw [isCRealizable_def] at h₁ h₂ ⊢
  rw [Multiset.card_add, Multiset.replicate_add]
  have s1 := CRealizableStep.reflTransGen_add_right (Multiset.replicate Λ₂.card {(0 : α)}) h₁
  have s2 : Relation.ReflTransGen CRealizableStep
      ({Λ₁} + Multiset.replicate Λ₂.card {(0 : α)}) ({Λ₂} + {Λ₁}) := by
    rw [add_comm ({Λ₁} : Multiset (Multiset α))]
    exact CRealizableStep.reflTransGen_add_right {Λ₁} h₂
  have s3 : CRealizableStep ({Λ₂} + {Λ₁}) {Λ₁ + Λ₂} := by
    rw [add_comm ({Λ₂} : Multiset (Multiset α)), Multiset.singleton_add]
    exact CRealizableStep.join Λ₁ Λ₂ 0
  exact .tail (s1.trans s2) s3

/-- Closure of `IsCRealizable` under Brauer's Perron-root shift. -/
theorem IsCRealizable.perron_shift {r ε : α} {Δ : Multiset α}
    (hΛ : IsCRealizable (r ::ₘ Δ)) (hr : IsOrderedPerronRoot (r ::ₘ Δ) r) (hε : 0 < ε) :
    IsCRealizable ((r + ε) ::ₘ Δ) := by
  rw [isCRealizable_def] at hΛ ⊢
  simpa using Relation.ReflTransGen.tail hΛ (CRealizableStep.perron_shift 0 hr hε)

/-- Closure of `IsCRealizable` under Guo's positive compensation shift. -/
theorem IsCRealizable.guo_add {r a ε : α} {Δ : Multiset α}
    (hΛ : IsCRealizable (r ::ₘ a ::ₘ Δ))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (hε : 0 < ε) :
    IsCRealizable ((r + ε) ::ₘ (a + ε) ::ₘ Δ) := by
  rw [isCRealizable_def] at hΛ ⊢
  simpa using Relation.ReflTransGen.tail hΛ (CRealizableStep.guo_add 0 hr hε)

/-- Closure of `IsCRealizable` under Guo's negative compensation shift. -/
theorem IsCRealizable.guo_sub {r a ε : α} {Δ : Multiset α}
    (hΛ : IsCRealizable (r ::ₘ a ::ₘ Δ))
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (hε : 0 < ε) :
    IsCRealizable ((r + ε) ::ₘ (a - ε) ::ₘ Δ) := by
  rw [isCRealizable_def] at hΛ ⊢
  simpa using Relation.ReflTransGen.tail hΛ (CRealizableStep.guo_sub 0 hr hε)

private lemma cRealizableStep_mem_invariant {P : Multiset α → Prop} {n : ℕ}
    {F : Multiset (Multiset α)}
    (hderiv : Relation.ReflTransGen CRealizableStep (Multiset.replicate n {(0 : α)}) F)
    (hzero : P {(0 : α)})
    (hstep : ∀ {F₁ F₂}, (∀ Γ ∈ F₁, P Γ) → CRealizableStep F₁ F₂ → ∀ Γ ∈ F₂, P Γ) :
    ∀ Γ ∈ F, P Γ := by
  induction hderiv with
  | refl => intro Γ hΓ; rw [Multiset.eq_of_mem_replicate hΓ]; exact hzero
  | tail _ hs ih => exact hstep ih hs

omit [Ring α] [LinearOrder α] in
private lemma inv_join {Q : Multiset α → Prop} {Γ₁ Γ₂ : Multiset α} {R : Multiset (Multiset α)}
    (ih : ∀ M ∈ Γ₁ ::ₘ Γ₂ ::ₘ R, Q M) (hjoin : Q Γ₁ → Q Γ₂ → Q (Γ₁ + Γ₂)) :
    ∀ M ∈ (Γ₁ + Γ₂) ::ₘ R, Q M := fun M hM ↦ by
  rcases Multiset.mem_cons.mp hM with rfl | hR
  · exact hjoin (ih Γ₁ (Multiset.mem_cons_self _ _))
      (ih Γ₂ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  · exact ih M (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hR))

omit [Ring α] [LinearOrder α] in
private lemma inv_cons {Q : Multiset α → Prop} {Γ Γ' : Multiset α} {R : Multiset (Multiset α)}
    (ih : ∀ M ∈ Γ ::ₘ R, Q M) (hq' : Q Γ → Q Γ') : ∀ M ∈ Γ' ::ₘ R, Q M := fun M hM ↦ by
  rcases Multiset.mem_cons.mp hM with rfl | hR
  · exact hq' (ih Γ (Multiset.mem_cons_self _ _))
  · exact ih M (Multiset.mem_cons_of_mem hR)

/-- Structural induction principle for `IsCRealizable Λ`: every `C`-realizable multiset belongs to
the smallest predicate containing `{0}` and closed under `join`, `perron_shift`, `guo_add`, and
`guo_sub`. -/
theorem IsCRealizable.induction_on {P : Multiset α → Prop} {Λ : Multiset α}
    (hΛ : IsCRealizable Λ) (hzero : P {(0 : α)})
    (hjoin : ∀ {Γ₁ Γ₂ : Multiset α},
      IsCRealizable Γ₁ → IsCRealizable Γ₂ → P Γ₁ → P Γ₂ → P (Γ₁ + Γ₂))
    (hperron : ∀ {r ε : α} {Δ : Multiset α}, IsCRealizable (r ::ₘ Δ) →
      IsOrderedPerronRoot (r ::ₘ Δ) r → 0 < ε → P (r ::ₘ Δ) → P ((r + ε) ::ₘ Δ))
    (hadd : ∀ {r a ε : α} {Δ : Multiset α}, IsCRealizable (r ::ₘ a ::ₘ Δ) →
      IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r → 0 < ε →
      P (r ::ₘ a ::ₘ Δ) → P ((r + ε) ::ₘ (a + ε) ::ₘ Δ))
    (hsub : ∀ {r a ε : α} {Δ : Multiset α}, IsCRealizable (r ::ₘ a ::ₘ Δ) →
      IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r → 0 < ε →
      P (r ::ₘ a ::ₘ Δ) → P ((r + ε) ::ₘ (a - ε) ::ₘ Δ)) : P Λ := by
  have hall := cRealizableStep_mem_invariant ((isCRealizable_def Λ).mp hΛ)
    (P := fun Γ ↦ IsCRealizable Γ ∧ P Γ) ⟨isCRealizable_singleton_zero, hzero⟩
    fun ih hs ↦ by
      rcases hs with ⟨_, _, _⟩ | ⟨_, hr, hε⟩ | ⟨_, hr, hε⟩ | ⟨_, hr, hε⟩
      · exact inv_join ih fun q₁ q₂ ↦ ⟨q₁.1.add q₂.1, hjoin q₁.1 q₂.1 q₁.2 q₂.2⟩
      · exact inv_cons ih fun q ↦ ⟨q.1.perron_shift hr hε, hperron q.1 hr hε q.2⟩
      · exact inv_cons ih fun q ↦ ⟨q.1.guo_add hr hε, hadd q.1 hr hε q.2⟩
      · exact inv_cons ih fun q ↦ ⟨q.1.guo_sub hr hε, hsub q.1 hr hε q.2⟩
  exact (hall Λ (Multiset.mem_singleton_self Λ)).2

end CRealizableDef

/-! ### 3. Functoriality, Positive Scalar Homogeneity, NIEP Soundness, and Witnesses -/

section FunctorialityAndSoundness

/-- Strictly monotone ring homomorphisms push forward `IsCRealizable`. -/
theorem IsCRealizable.map_of_strictMono
    {α β : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    [CommRing β] [LinearOrder β] [IsStrictOrderedRing β]
    {f : α →+* β} (hf : StrictMono f) {Λ : Multiset α} (h : IsCRealizable Λ) :
    IsCRealizable (Λ.map f) :=
  h.induction_on (P := fun Γ ↦ IsCRealizable (Γ.map f))
    (by simp [map_zero])
    (fun _ _ h₁' h₂' ↦ by rw [Multiset.map_add]; exact h₁'.add h₂')
    (fun _ hr hε h' ↦ by
      rw [Multiset.map_cons] at h' ⊢
      rw [map_add]
      exact h'.perron_shift (by simpa using hr.map_of_strictMono hf)
        (by simpa only [map_zero] using hf hε))
    (fun _ hr hε h' ↦ by
      rw [Multiset.map_cons, Multiset.map_cons] at h' ⊢
      rw [map_add, map_add]
      exact h'.guo_add (by simpa using hr.map_of_strictMono hf)
        (by simpa only [map_zero] using hf hε))
    (fun _ hr hε h' ↦ by
      rw [Multiset.map_cons, Multiset.map_cons] at h' ⊢
      rw [map_add, map_sub]
      exact h'.guo_sub (by simpa using hr.map_of_strictMono hf)
        (by simpa only [map_zero] using hf hε))

/-- Positive scalar multiplication preserves `IsCRealizable`. -/
theorem IsCRealizable.smul_pos {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    {c : α} (hc : 0 < c) {Λ : Multiset α} (h : IsCRealizable Λ) :
    IsCRealizable (Λ.map (c * ·)) :=
  h.induction_on (P := fun Γ ↦ IsCRealizable (Γ.map (c * ·)))
    (by simp [mul_zero])
    (fun _ _ h₁' h₂' ↦ by rw [Multiset.map_add]; exact h₁'.add h₂')
    (fun _ hr hε h' ↦ by
      rw [Multiset.map_cons] at h' ⊢
      rw [mul_add]
      exact h'.perron_shift (by simpa using hr.smul_pos hc) (mul_pos hc hε))
    (fun _ hr hε h' ↦ by
      rw [Multiset.map_cons, Multiset.map_cons] at h' ⊢
      rw [mul_add, mul_add]
      exact h'.guo_add (by simpa using hr.smul_pos hc) (mul_pos hc hε))
    (fun _ hr hε h' ↦ by
      rw [Multiset.map_cons, Multiset.map_cons] at h' ⊢
      rw [mul_add, mul_sub]
      exact h'.guo_sub (by simpa using hr.smul_pos hc) (mul_pos hc hε))

/-- Over a linearly ordered field `K`, positive scalar multiplication preserves and reflects
`IsCRealizable`. -/
@[simp]
theorem isCRealizable_map_mul_pos_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {c : K} (hc : 0 < c) {Λ : Multiset K} :
    IsCRealizable (Λ.map (c * ·)) ↔ IsCRealizable Λ := by
  refine ⟨fun h ↦ ?_, IsCRealizable.smul_pos hc⟩
  have h' := h.smul_pos (inv_pos.mpr hc)
  rwa [Multiset.map_map,
    show ((c⁻¹ * ·) ∘ (c * ·)) = id from funext fun x ↦ inv_mul_cancel_left₀ hc.ne' x,
    Multiset.map_id] at h'

/-- **NIEP soundness of Borobia–Moro–Soto `C`-realizability**: every `C`-realizable real
multiset is the spectrum of an entrywise nonnegative real matrix. -/
theorem IsCRealizable.isNonnegSpectrumRealizable {Λ : Multiset ℝ} (h : IsCRealizable Λ) :
    IsNonnegSpectrumRealizable (Λ.map Complex.ofReal) :=
  h.induction_on (P := fun Γ ↦ IsNonnegSpectrumRealizable (Γ.map Complex.ofReal))
    (by simpa using isNonnegSpectrumRealizable_singleton_of_nonneg (le_rfl : (0 : ℝ) ≤ 0))
    (fun _ _ h₁' h₂' ↦ by rw [Multiset.map_add]; exact h₁'.add h₂')
    (fun _ hr hε h' ↦ by
      rw [Multiset.map_cons] at h' ⊢
      exact h'.perron_shift (by simpa using isPerronRootMultiset_map_ofReal_iff.mpr hr) hε)
    (fun _ hr hε h' ↦ by
      rw [Multiset.map_cons, Multiset.map_cons] at h' ⊢
      exact h'.guo_add (by simpa using isPerronRootMultiset_map_ofReal_iff.mpr hr) hε)
    (fun _ hr hε h' ↦ by
      rw [Multiset.map_cons, Multiset.map_cons] at h' ⊢
      exact h'.guo_sub (by simpa using isPerronRootMultiset_map_ofReal_iff.mpr hr) hε)

/-- Every `C`-realizable multiset admits an ordered Perron root. -/
theorem IsCRealizable.exists_isOrderedPerronRoot
    {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    {Λ : Multiset α} (h : IsCRealizable Λ) : ∃ r : α, IsOrderedPerronRoot Λ r :=
  h.induction_on (P := fun Γ ↦ ∃ r : α, IsOrderedPerronRoot Γ r)
    ⟨0, isOrderedPerronRoot_singleton_zero⟩
    (fun _ _ ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ ↦ by
      rcases le_total r₁ r₂ with hle | hle
      · refine ⟨r₂, Multiset.mem_add.mpr (Or.inr hr₂.1), fun x hx ↦ ?_⟩
        rcases Multiset.mem_add.mp hx with hx₁ | hx₂
        exacts [(hr₁.2 x hx₁).trans hle, hr₂.2 x hx₂]
      · refine ⟨r₁, Multiset.mem_add.mpr (Or.inl hr₁.1), fun x hx ↦ ?_⟩
        rcases Multiset.mem_add.mp hx with hx₁ | hx₂
        exacts [hr₁.2 x hx₁, (hr₂.2 x hx₂).trans hle])
    (fun _ hr hε _ ↦ ⟨_, hr.perron_shift hε⟩)
    (fun _ hr hε _ ↦ ⟨_, hr.guo_shift hε (Or.inl rfl)⟩)
    (fun _ hr hε _ ↦ ⟨_, by rw [sub_eq_add_neg]; exact hr.guo_shift hε (Or.inr rfl)⟩)

/-- Every `C`-realizable multiset has nonnegative sum. -/
theorem IsCRealizable.sum_nonneg
    {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    {Λ : Multiset α} (h : IsCRealizable Λ) : 0 ≤ Λ.sum :=
  h.induction_on (P := fun Γ ↦ 0 ≤ Γ.sum)
    (by simp)
    (fun _ _ h₁' h₂' ↦ by rw [Multiset.sum_add]; exact add_nonneg h₁' h₂')
    (fun _ _ hε h' ↦ by
      rw [Multiset.sum_cons] at h' ⊢
      rw [add_right_comm]
      exact add_nonneg h' hε.le)
    (fun _ _ hε h' ↦ by
      rw [Multiset.sum_cons, Multiset.sum_cons] at h' ⊢
      have heq : ∀ r a ε s : α, (r + ε) + ((a + ε) + s) = (r + (a + s)) + (ε + ε) := by
        intro r a ε s
        abel
      rw [heq]
      exact add_nonneg h' (add_pos hε hε).le)
    (fun _ _ _ h' ↦ by
      rw [Multiset.sum_cons, Multiset.sum_cons] at h' ⊢
      have heq : ∀ r a ε s : α, (r + ε) + ((a - ε) + s) = r + (a + s) := by
        intro r a ε s
        abel
      rwa [heq])

private lemma ordered_zero_pair_realizable
    {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] :
    IsCRealizable ((0 : α) ::ₘ (0 : α) ::ₘ 0) ∧
      IsOrderedPerronRoot ((0 : α) ::ₘ (0 : α) ::ₘ 0) 0 := by
  refine ⟨?_, ?_⟩
  · simpa using isCRealizable_singleton_zero.add isCRealizable_singleton_zero
  · rw [isOrderedPerronRoot_cons_self_iff]
    exact ⟨le_rfl, fun x hx ↦ by rw [Multiset.mem_singleton.mp hx, abs_zero]⟩

/-- Concrete `C`-realizability witness `{2, -2}`. -/
theorem isCRealizable_two_neg_two
    {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] :
    IsCRealizable {(2 : α), (-2 : α)} := by
  simpa using (ordered_zero_pair_realizable (α := α)).1.guo_sub
    (ordered_zero_pair_realizable (α := α)).2 (two_pos : (0 : α) < 2)

/-- Concrete `C`-realizability witness `{3, -1, -1}`. -/
theorem isCRealizable_three_neg_one_neg_one
    {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] :
    IsCRealizable {(3 : α), (-1 : α), (-1 : α)} := by
  have h1 := (ordered_zero_pair_realizable (α := α)).1.guo_sub
    (ordered_zero_pair_realizable (α := α)).2 (zero_lt_one : (0 : α) < 1)
  have h10 : IsCRealizable ((1 : α) ::ₘ (0 : α) ::ₘ {(-1 : α)}) := by
    have hjoin := h1.add isCRealizable_singleton_zero
    have heq : (((0 + 1 : α) ::ₘ (0 - 1 : α) ::ₘ 0) + {(0 : α)}) =
        ((1 : α) ::ₘ (0 : α) ::ₘ {(-1 : α)}) := by
      simp only [zero_add, zero_sub, Multiset.cons_add]
      exact congrArg ((1 : α) ::ₘ ·) (Multiset.cons_swap (-1 : α) 0 0)
    rwa [heq] at hjoin
  have hr10 : IsOrderedPerronRoot ((1 : α) ::ₘ (0 : α) ::ₘ {(-1 : α)}) 1 := by
    rw [isOrderedPerronRoot_cons_self_iff]
    refine ⟨zero_le_one, fun x hx ↦ ?_⟩
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · simp [zero_le_one]
    · rw [Multiset.mem_singleton.mp hx', abs_neg, abs_one]
  have h2 := h10.guo_sub hr10 (zero_lt_one : (0 : α) < 1)
  have h2eq : ((1 + 1 : α) ::ₘ (0 - 1 : α) ::ₘ {(-1 : α)}) =
      ((2 : α) ::ₘ (-1 : α) ::ₘ {(-1 : α)}) := by
    simp only [one_add_one_eq_two, zero_sub]
  rw [h2eq] at h2
  have hr2 : IsOrderedPerronRoot ((2 : α) ::ₘ (-1 : α) ::ₘ {(-1 : α)}) 2 := by
    rw [isOrderedPerronRoot_cons_self_iff]
    refine ⟨two_pos.le, fun x hx ↦ ?_⟩
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · rw [abs_neg, abs_one]
      exact one_le_two
    · rw [Multiset.mem_singleton.mp hx', abs_neg, abs_one]
      exact one_le_two
  have h3 := h2.perron_shift hr2 (zero_lt_one : (0 : α) < 1)
  simpa [show (2 : α) + 1 = 3 by ring] using h3

/-- Trace sharpness counterexample: `{-2, 1}` is not `C`-realizable. -/
theorem not_isCRealizable_neg_two_one
    {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] :
    ¬ IsCRealizable {(-2 : α), (1 : α)} := by
  intro h
  have hsum : (0 : α) ≤ ({(-2 : α), (1 : α)} : Multiset α).sum := h.sum_nonneg
  have heq : ({(-2 : α), (1 : α)} : Multiset α).sum = -1 := by
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    ring
  rw [heq] at hsum
  exact (neg_lt_zero.mpr (zero_lt_one : (0 : α) < 1)).not_ge hsum

/-- A singleton multiset `{a}` over a strict ordered commutative ring is `C`-realizable if and
only if `0 ≤ a`. -/
@[simp]
theorem isCRealizable_singleton_iff
    {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α] {a : α} :
    IsCRealizable ({a} : Multiset α) ↔ 0 ≤ a := by
  refine ⟨fun h ↦ by simpa using h.sum_nonneg, fun ha ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | hpos
  · exact isCRealizable_singleton_zero
  · simpa using isCRealizable_singleton_zero.perron_shift isOrderedPerronRoot_singleton_zero hpos

/-- **Borobia–Canogar integer homogeneous descent conjecture.** Asserts that for every positive
integer `m > 0` and integer multiset `Λ : Multiset ℤ`, if the scaled multiset `Λ.map (m * ·)` is
Borobia–Moro–Soto `C`-realizable over `ℤ`, then `Λ` itself is `C`-realizable over `ℤ`. -/
@[expose] def CompensationIntegerDescentConjecture : Prop :=
  ∀ ⦃m : ℤ⦄, 0 < m → ∀ ⦃Λ : Multiset ℤ⦄, IsCRealizable (Λ.map (m * ·)) → IsCRealizable Λ

/-- Definitional unfolding of `Matrix.CompensationIntegerDescentConjecture`. -/
theorem compensationIntegerDescentConjecture_def :
    CompensationIntegerDescentConjecture ↔
      ∀ ⦃m : ℤ⦄, 0 < m → ∀ ⦃Λ : Multiset ℤ⦄, IsCRealizable (Λ.map (m * ·)) → IsCRealizable Λ :=
  Iff.rfl

/-- Characterization of `Matrix.CompensationIntegerDescentConjecture` as universal positive
integer scalar descent for `IsCRealizable` over `ℤ`. -/
theorem compensationIntegerDescentConjecture_iff :
    CompensationIntegerDescentConjecture ↔
      ∀ ⦃m : ℤ⦄, 0 < m → ∀ ⦃Λ : Multiset ℤ⦄, IsCRealizable (Λ.map (m * ·)) → IsCRealizable Λ :=
  Iff.rfl

/-- Under `CompensationIntegerDescentConjecture`, positive integer scalar multiplication is a
two-way invariant of `IsCRealizable` over `ℤ`. -/
theorem isCRealizable_map_mul_pos_int_iff (hConj : CompensationIntegerDescentConjecture)
    {m : ℤ} (hm : 0 < m) {Λ : Multiset ℤ} :
    IsCRealizable (Λ.map (m * ·)) ↔ IsCRealizable Λ :=
  ⟨fun h ↦ hConj hm h, IsCRealizable.smul_pos hm⟩

end FunctorialityAndSoundness

end Matrix
