/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.Defs
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM07.S11b
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.ArcInPath
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Surface.DiscMerge
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Graph Minors VII, Section 11: Proof of (11.2)

This file proves Graph Minors VII, (11.2) (`nonNullHomotopicOArc_in_curve`, pages 249–250):
if `S` is a surface and `φ : C(Circle, S)` is non-null-homotopic in `S`, then `range φ` contains
a non-null-homotopic `O`-arc `F`.
-/

@[expose] public section

namespace PaperLib.GraphMinor.GM07

open Set Function Topology Metric unitInterval
open PaperLib.GraphMinor.Surface PaperLib.GraphMinor.GM11

universe u

variable {S : Type u} [TopologicalSpace S]

/-! ## Subpaths and Unit-Square Homotopy Criterion for `Circle` -/

/-- Every `w : Circle` is of the form `Circle.exp (2 * Real.pi * u.1)` for some `u :
unitInterval`. -/
theorem exists_unitInterval_exp (w : Circle) :
    ∃ u : unitInterval, Circle.exp (2 * Real.pi * (u : ℝ)) = w := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let θ : ℝ := toIcoMod h2pi 0 (Complex.arg w)
  have hθ0 : 0 ≤ θ := (toIcoMod_mem_Ico h2pi 0 (Complex.arg w)).1
  have hθ1 : θ ≤ 2 * Real.pi := by linarith [(toIcoMod_mem_Ico h2pi 0 (Complex.arg w)).2]
  let u : unitInterval := ⟨θ / (2 * Real.pi), div_nonneg hθ0 h2pi.le, (div_le_one h2pi).mpr hθ1⟩
  refine ⟨u, ?_⟩
  have hmul : 2 * Real.pi * (u : ℝ) = θ := mul_div_cancel₀ θ h2pi.ne'
  rw [hmul]
  have h1 : θ = Complex.arg w - toIcoDiv h2pi 0 (Complex.arg w) • (2 * Real.pi) := rfl
  have h2 : Circle.exp θ = Circle.exp (Complex.arg w) := by
    rw [h1, zsmul_eq_mul]
    exact Circle.exp_eq_exp.mpr ⟨-toIcoDiv h2pi 0 (Complex.arg w), by push_cast; ring⟩
  exact h2.trans (Circle.exp_arg w)

/-- Criterion for `ClosedCurvesHomotopicIn Z φ₀ φ₁` via a homotopy `H : C(unitInterval ×
unitInterval, S)`
satisfying `H (1, s) = H (0, s)`. -/
theorem closedCurvesHomotopicIn_of_unitInterval {Z : Set S} {φ₀ φ₁ : C(Circle, S)}
    (H : C(unitInterval × unitInterval, S))
    (hHZ : ∀ p, H p ∈ Z)
    (hper : ∀ s : unitInterval, H (1, s) = H (0, s))
    (h0 : ∀ u : unitInterval, H (u, 0) = φ₀ (Circle.exp (2 * Real.pi * (u : ℝ))))
    (h1 : ∀ u : unitInterval, H (u, 1) = φ₁ (Circle.exp (2 * Real.pi * (u : ℝ)))) :
    ClosedCurvesHomotopicIn Z φ₀ φ₁ := by
  let Ψ := concatLoopParam one_pos (fun _ : Fin 1 => H) (fun _ s => hper s)
  have hΨ_exp : ∀ (u : unitInterval) (s : unitInterval),
      Ψ (Circle.exp (2 * Real.pi * (u : ℝ)), s) = H (u, s) := by
    intro u s
    have h := concatLoopParam_exp one_pos (fun _ : Fin 1 => H) (fun _ r => hper r) (u : ℝ) s
    simp only [Nat.cast_one, div_one] at h
    rw [h]
    have h2 := chainFun_int_add one_pos (fun _ : Fin 1 => H) (fun _ r => hper r) 0 u s
    simp only [Int.cast_zero, zero_add] at h2
    exact h2
  refine ⟨Ψ, ?_, fun w => ?_, fun w => ?_⟩
  · rintro ⟨w, s⟩
    obtain ⟨u, rfl⟩ := exists_unitInterval_exp w
    rw [hΨ_exp]
    exact hHZ (u, s)
  · obtain ⟨u, rfl⟩ := exists_unitInterval_exp w
    rw [hΨ_exp, h0]
  · obtain ⟨u, rfl⟩ := exists_unitInterval_exp w
    rw [hΨ_exp, h1]

/-- Transitivity of `ClosedCurvesHomotopicIn Z`. -/
theorem closedCurvesHomotopicIn_trans' {Z : Set S} {φ₀ φ₁ φ₂ : C(Circle, S)}
    (h₁ : ClosedCurvesHomotopicIn Z φ₀ φ₁) (h₂ : ClosedCurvesHomotopicIn Z φ₁ φ₂) :
    ClosedCurvesHomotopicIn Z φ₀ φ₂ := by
  obtain ⟨ψ₁, hψ₁Z, hψ₁0, hψ₁1⟩ := h₁
  obtain ⟨ψ₂, hψ₂Z, hψ₂0, hψ₂1⟩ := h₂
  let t₁ : Circle × unitInterval → Circle × unitInterval :=
    fun p => (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ)))
  let t₂ : Circle × unitInterval → Circle × unitInterval :=
    fun p => (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1))
  have ht₁_cont : Continuous t₁ :=
    continuous_fst.prodMk (continuous_projIcc.comp (continuous_const.mul
      (continuous_subtypeVal.comp continuous_snd)))
  have ht₂_cont : Continuous t₂ :=
    continuous_fst.prodMk (continuous_projIcc.comp
      ((continuous_const.mul (continuous_subtypeVal.comp continuous_snd)).sub continuous_const))
  let f₁ : Circle × unitInterval → S := ψ₁ ∘ t₁
  let f₂ : Circle × unitInterval → S := ψ₂ ∘ t₂
  have hf₁_cont : Continuous f₁ := ψ₁.continuous.comp ht₁_cont
  have hf₂_cont : Continuous f₂ := ψ₂.continuous.comp ht₂_cont
  let Ψ_fun : Circle × unitInterval → S :=
    fun p => if (p.2 : ℝ) ≤ 1 / 2 then f₁ p else f₂ p
  have hΨ_cont : Continuous Ψ_fun := by
    refine Continuous.if_le hf₁_cont hf₂_cont
      (continuous_subtypeVal.comp continuous_snd) continuous_const ?_
    intro p hp
    have hp1 : projIcc 0 1 zero_le_one (2 * (p.2 : ℝ)) = 1 := by rw [hp]; ext; simp
    have hp0 : projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1) = 0 := by rw [hp]; ext; simp
    change ψ₁ (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ))) =
      ψ₂ (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1))
    rw [hp1, hp0, hψ₁1 p.1, hψ₂0 p.1]
  refine ⟨⟨Ψ_fun, hΨ_cont⟩, fun p => ?_, fun z => ?_, fun z => ?_⟩
  · dsimp [Ψ_fun]; split_ifs
    · exact hψ₁Z (t₁ p)
    · exact hψ₂Z (t₂ p)
  · have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    have hp0 : projIcc 0 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0 := by
      ext; change max (0 : ℝ) (min 1 (2 * 0)) = 0; norm_num
    change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then f₁ (z, 0) else f₂ (z, 0)) = φ₀ z
    simp only [hle, ↓reduceIte]
    change ψ₁ (z, projIcc 0 1 zero_le_one (2 * ((0 : unitInterval) : ℝ))) = φ₀ z
    rw [hp0, hψ₁0 z]
  · have hnot : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
    have hp1 : projIcc 0 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
      ext; change max (0 : ℝ) (min 1 (2 * 1 - 1)) = 1; norm_num
    change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then f₁ (z, 1) else f₂ (z, 1)) = φ₂ z
    simp only [hnot, ↓reduceIte]
    change ψ₂ (z, projIcc 0 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1)) = φ₂ z
    rw [hp1, hψ₂1 z]

/-- Symmetry of `ClosedCurvesHomotopicIn Z`. -/
theorem ClosedCurvesHomotopicIn.symm {Z : Set S} {φ₀ φ₁ : C(Circle, S)}
    (h : ClosedCurvesHomotopicIn Z φ₀ φ₁) : ClosedCurvesHomotopicIn Z φ₁ φ₀ := by
  obtain ⟨Ψ, hΨZ, hΨ0, hΨ1⟩ := h
  refine ⟨Ψ.comp ⟨fun p => (p.1, unitInterval.symm p.2),
    continuous_fst.prodMk (continuous_symm.comp continuous_snd)⟩,
    fun p => hΨZ _, fun x => ?_, fun x => ?_⟩
  · change Ψ (x, unitInterval.symm 0) = φ₁ x
    have h0 : unitInterval.symm 0 = 1 := by ext; simp
    rw [h0, hΨ1]
  · change Ψ (x, unitInterval.symm 1) = φ₀ x
    have h1 : unitInterval.symm 1 = 0 := by ext; simp
    rw [h1, hΨ0]

/-- If `ClosedCurvesHomotopicIn Z φ₀ φ₁` and `ClosedCurveIsNullHomotopicIn Z φ₁`, then
`ClosedCurveIsNullHomotopicIn Z φ₀`. -/
theorem closedCurveIsNullHomotopicIn_of_homotopic {Z : Set S} {φ₀ φ₁ : C(Circle, S)}
    (hhom : ClosedCurvesHomotopicIn Z φ₀ φ₁) (hnull : ClosedCurveIsNullHomotopicIn Z φ₁) :
    ClosedCurveIsNullHomotopicIn Z φ₀ := by
  obtain ⟨c, hc, hc_hom⟩ := hnull
  exact ⟨c, hc, closedCurvesHomotopicIn_trans' hhom hc_hom⟩

/-- The linear subpath of `γ : C(unitInterval, S)` from `s` to `t` (`u ↦ γ ((1 - u) * s + u *
t)`). -/
noncomputable def subPathSeg (γ : C(unitInterval, S)) (s t : unitInterval) : C(unitInterval, S) :=
  ⟨fun u => γ ⟨(1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ),
    by nlinarith [u.property.1, u.property.2, s.property.1, t.property.1],
    by nlinarith [u.property.1, u.property.2, s.property.2, t.property.2]⟩, by fun_prop⟩

@[simp]
theorem subPathSeg_zero (γ : C(unitInterval, S)) (s t : unitInterval) :
    subPathSeg γ s t 0 = γ s := by
  dsimp [subPathSeg]
  congr 1
  ext
  change (1 - (0 : ℝ)) * (s : ℝ) + (0 : ℝ) * (t : ℝ) = (s : ℝ)
  ring

@[simp]
theorem subPathSeg_one (γ : C(unitInterval, S)) (s t : unitInterval) :
    subPathSeg γ s t 1 = γ t := by
  dsimp [subPathSeg]
  congr 1
  ext
  change (1 - (1 : ℝ)) * (s : ℝ) + (1 : ℝ) * (t : ℝ) = (t : ℝ)
  ring

theorem subPathSeg_self (γ : C(unitInterval, S)) (a u : unitInterval) :
    subPathSeg γ a a u = γ a := by
  dsimp [subPathSeg]
  congr 1
  ext
  change (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (a : ℝ) = (a : ℝ)
  ring

theorem range_subPathSeg_subset (γ : C(unitInterval, S)) (s t : unitInterval) :
    range (subPathSeg γ s t) ⊆ range γ := by
  rintro _ ⟨u, rfl⟩
  exact mem_range_self _

theorem injective_subPathSeg {γ : C(unitInterval, S)} (hγ : Injective γ)
    {s t : unitInterval} (hst : (s : ℝ) < (t : ℝ)) :
    Injective (subPathSeg γ s t) := by
  intro u₁ u₂ heq
  have h1 := Subtype.ext_iff.mp (hγ heq)
  dsimp at h1
  ext
  nlinarith

/-! ## Periodic Chain Function `chainReal` and Operations on `concatLoop` -/

/-- The `n`-periodic continuous function `ℝ → S` associated to `γ : Fin n → C(unitInterval, S)`. -/
noncomputable def chainReal {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S)) (x : ℝ) : S :=
  chainFun (P := Unit) hn (fun i => (γ i).comp ⟨Prod.fst, continuous_fst⟩) (x, ())

theorem continuous_chainReal {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0) :
    Continuous (chainReal hn γ) :=
  (continuous_chainFun (P := Unit) hn (fun i => (γ i).comp ⟨Prod.fst, continuous_fst⟩)
    (fun i _ => hmatch i)).comp (continuous_id.prodMk continuous_const)

theorem chainReal_add_nat {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S)) (x : ℝ) :
    chainReal hn γ (x + (n : ℝ)) = chainReal hn γ x :=
  chainFun_add_nat (P := Unit) hn (fun i => (γ i).comp ⟨Prod.fst, continuous_fst⟩) x ()

theorem chainReal_int_add {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0) (k : ℤ) (t : unitInterval) :
    chainReal hn γ ((k : ℝ) + (t : ℝ)) = γ (intModFin hn k) t :=
  chainFun_int_add (P := Unit) hn (fun i => (γ i).comp ⟨Prod.fst, continuous_fst⟩)
    (fun i _ => hmatch i) k t ()

theorem chainReal_nat_add {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0) (i : Fin n) (t : unitInterval) :
    chainReal hn γ ((i.val : ℝ) + (t : ℝ)) = γ i t := by
  have h := chainReal_int_add hn γ hmatch (i.val : ℤ) t
  simp only [Int.cast_natCast] at h
  rw [intModFin_nat hn i] at h
  exact h

theorem concatLoop_exp_mul {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0) (x : ℝ) :
    concatLoop hn γ hmatch (Circle.exp (2 * Real.pi * x)) = chainReal hn γ (x * (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : 2 * Real.pi * x = 2 * Real.pi * (x * (n : ℝ)) / (n : ℝ) := by field_simp
  rw [h1]
  exact concatLoopParam_exp (P := Unit) hn (fun i => (γ i).comp ⟨Prod.fst, continuous_fst⟩)
    (fun i _ => hmatch i) (x * (n : ℝ)) ()

/-- Cyclic rotation of a chain `γ : Fin n → C(unitInterval, S)` by `k : ℕ` steps. -/
def rotateChain {n : ℕ} (hn : 0 < n) (k : ℕ) (γ : Fin n → C(unitInterval, S)) (i : Fin n) :
    C(unitInterval, S) :=
  γ ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩

theorem rotateChain_match {n : ℕ} (hn : 0 < n) (k : ℕ) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0) (i : Fin n) :
    rotateChain hn k γ i 1 = rotateChain hn k γ (finNext hn i) 0 := by
  dsimp [rotateChain]
  rw [hmatch]
  have hfin : finNext hn ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ =
      ⟨((finNext hn i).val + k) % n, Nat.mod_lt _ hn⟩ := by
    ext
    dsimp [finNext]
    rw [Nat.mod_add_mod, Nat.mod_add_mod, show i.val + k + 1 = i.val + 1 + k by omega]
  rw [hfin]

theorem chainReal_rotateChain {n : ℕ} (hn : 0 < n) (k : ℕ) (γ : Fin n → C(unitInterval, S))
    (x : ℝ) :
    chainReal hn (rotateChain hn k γ) x = chainReal hn γ (x + (k : ℝ)) := by
  dsimp [chainReal, chainFun, rotateChain]
  have hfl : ⌊x + (k : ℤ)⌋ = ⌊x⌋ + (k : ℤ) := Int.floor_add_intCast x k
  have hfr : unitFract (x + (k : ℤ)) = unitFract x := Subtype.ext (Int.fract_add_intCast x k)
  have hcast : x + (k : ℝ) = x + ((k : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, hfl, hfr]
  have hmod : (⟨((intModFin hn ⌊x⌋).val + k) % n, Nat.mod_lt _ hn⟩ : Fin n) =
      intModFin hn (⌊x⌋ + (k : ℤ)) := by
    ext
    dsimp [intModFin]
    have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
    have hnn1 : 0 ≤ ⌊x⌋ % (n : ℤ) := Int.emod_nonneg ⌊x⌋ hnZ.ne'
    have h1 : (⌊x⌋ + (k : ℤ)) % (n : ℤ) = (⌊x⌋ % (n : ℤ) + (k : ℤ)) % (n : ℤ) := by
      rw [Int.add_emod (⌊x⌋ % (n : ℤ)) (k : ℤ), Int.emod_emod, ← Int.add_emod]
    have h2 : ⌊x⌋ % (n : ℤ) + (k : ℤ) = (((⌊x⌋ % (n : ℤ)).toNat + k : ℕ) : ℤ) := by omega
    rw [h1, h2, ← Int.natCast_emod, Int.toNat_natCast]
  rw [hmod]

/-- Rotating a chain `γ` by `k` steps produces a homotopic `concatLoop`. -/
theorem concatLoop_rotateChain_homotopic {n : ℕ} (hn : 0 < n) (k : ℕ)
    (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0) :
    ClosedCurvesHomotopicIn univ (concatLoop hn γ hmatch)
      (concatLoop hn (rotateChain hn k γ) (rotateChain_match hn k γ hmatch)) := by
  let H : C(unitInterval × unitInterval, S) :=
    ⟨fun p => chainReal hn γ ((p.1 : ℝ) * (n : ℝ) + (p.2 : ℝ) * (k : ℝ)),
      (continuous_chainReal hn γ hmatch).comp (by fun_prop)⟩
  refine closedCurvesHomotopicIn_of_unitInterval H (fun _ => mem_univ _)
    (fun s => ?_) (fun u => ?_) (fun u => ?_)
  · change chainReal hn γ (1 * (n : ℝ) + (s : ℝ) * (k : ℝ)) =
      chainReal hn γ (0 * (n : ℝ) + (s : ℝ) * (k : ℝ))
    rw [one_mul, zero_mul, zero_add, add_comm (n : ℝ), chainReal_add_nat]
  · change chainReal hn γ ((u : ℝ) * (n : ℝ) + 0 * (k : ℝ)) = _
    rw [zero_mul, add_zero, concatLoop_exp_mul]
  · change chainReal hn γ ((u : ℝ) * (n : ℝ) + 1 * (k : ℝ)) = _
    rw [one_mul, concatLoop_exp_mul, chainReal_rotateChain]

/-- The first `n - 1` pieces of a chain `γ : Fin n → C(unitInterval, S)`. -/
def dropLastChain {n : ℕ} (γ : Fin n → C(unitInterval, S)) (i : Fin (n - 1)) :
    C(unitInterval, S) :=
  γ ⟨i.val, by omega⟩

theorem dropLastChain_match {n : ℕ} (hn2 : 2 ≤ n)
    (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext (by omega) i) 0)
    (hconst : ∀ t : unitInterval, γ ⟨n - 1, by omega⟩ t = γ ⟨0, by omega⟩ 0)
    (i : Fin (n - 1)) :
    dropLastChain γ i 1 = dropLastChain γ (finNext (by omega : 0 < n - 1) i) 0 := by
  dsimp [dropLastChain, finNext]
  by_cases hlast : i.val + 1 = n - 1
  · simp only [hlast, Nat.mod_self]
    have hi := hmatch ⟨i.val, by omega⟩
    dsimp [finNext] at hi
    have hmod : (i.val + 1) % n = n - 1 := by
      rw [hlast]
      exact Nat.mod_eq_of_lt (by omega)
    have hi' : γ ⟨i.val, by omega⟩ 1 = γ ⟨n - 1, by omega⟩ 0 := by
      simpa [hmod] using hi
    exact hi'.trans (hconst 0)
  · have hlt : i.val + 1 < n - 1 := by omega
    have hmod1 : (i.val + 1) % (n - 1) = i.val + 1 := Nat.mod_eq_of_lt hlt
    have hmod2 : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hi := hmatch ⟨i.val, by omega⟩
    dsimp [finNext] at hi
    simpa [hmod1, hmod2] using hi

/-- Dropping the last piece of a chain when it is constant gives a homotopic `concatLoop` of `n - 1`
pieces. -/
theorem concatLoop_drop_last_const {n : ℕ} (hn2 : 2 ≤ n)
    (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext (by omega) i) 0)
    (hconst : ∀ t : unitInterval, γ ⟨n - 1, by omega⟩ t = γ ⟨0, by omega⟩ 0) :
    ClosedCurvesHomotopicIn univ (concatLoop (by omega) γ hmatch)
      (concatLoop (by omega : 0 < n - 1) (dropLastChain γ)
        (dropLastChain_match hn2 γ hmatch hconst)) := by
  have hn : 0 < n := by omega
  have hn' : 0 < n - 1 := by omega
  let γ' := dropLastChain γ
  let hmatch' := dropLastChain_match hn2 γ hmatch hconst
  let H : C(unitInterval × unitInterval, S) :=
    ⟨fun p => chainReal hn γ ((p.1 : ℝ) * ((1 - (p.2 : ℝ)) * (n : ℝ) +
        (p.2 : ℝ) * ((n - 1 : ℕ) : ℝ))),
      (continuous_chainReal hn γ hmatch).comp (by fun_prop)⟩
  refine closedCurvesHomotopicIn_of_unitInterval H (fun _ => mem_univ _)
    (fun s => ?_) (fun u => ?_) (fun u => ?_)
  · change chainReal hn γ (1 * ((1 - (s : ℝ)) * (n : ℝ) + (s : ℝ) * ((n - 1 : ℕ) : ℝ))) =
      chainReal hn γ (0 * ((1 - (s : ℝ)) * (n : ℝ) + (s : ℝ) * ((n - 1 : ℕ) : ℝ)))
    rw [one_mul, zero_mul]
    let t : unitInterval := unitInterval.symm s
    have ht : (t : ℝ) = 1 - (s : ℝ) := rfl
    have h_eq : (1 - (s : ℝ)) * (n : ℝ) + (s : ℝ) * ((n - 1 : ℕ) : ℝ) =
        ((n - 1 : ℕ) : ℝ) + (t : ℝ) := by
      have hn_eq : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
      rw [hn_eq, ht]
      ring
    have h0 : chainReal hn γ 0 = γ ⟨0, hn⟩ 0 := by
      have := chainReal_nat_add hn γ hmatch ⟨0, hn⟩ 0
      simpa using this
    rw [h_eq, chainReal_nat_add hn γ hmatch ⟨n - 1, by omega⟩ t, h0]
    exact hconst t
  · change chainReal hn γ ((u : ℝ) * ((1 - 0) * (n : ℝ) + 0 * ((n - 1 : ℕ) : ℝ))) = _
    rw [sub_zero, one_mul, zero_mul, add_zero, concatLoop_exp_mul]
  · change chainReal hn γ ((u : ℝ) * ((1 - 1) * (n : ℝ) + 1 * ((n - 1 : ℕ) : ℝ))) = _
    rw [sub_self, zero_mul, one_mul, zero_add, concatLoop_exp_mul]
    by_cases hu1 : (u : ℝ) = 1
    · rw [hu1, one_mul]
      have h1 : chainReal hn γ (((n - 1 : ℕ) : ℝ) + ((0 : unitInterval) : ℝ)) =
          γ ⟨n - 1, by omega⟩ 0 := chainReal_nat_add hn γ hmatch ⟨n - 1, by omega⟩ 0
      simp only [Set.Icc.coe_zero, add_zero] at h1
      have h2 : chainReal hn' γ' ((0 : ℝ) + ((n - 1 : ℕ) : ℝ)) = chainReal hn' γ' 0 :=
        chainReal_add_nat hn' γ' 0
      have h3 : chainReal hn' γ' ((((⟨0, hn'⟩ : Fin (n - 1)).val : ℝ)) + ((0 : unitInterval) : ℝ)) =
          γ' ⟨0, hn'⟩ 0 :=
        chainReal_nat_add hn' γ' hmatch' ⟨0, hn'⟩ 0
      simp only [Nat.cast_zero, Set.Icc.coe_zero, add_zero, zero_add] at h2 h3
      rw [h1, hconst 0, h2, h3]
      rfl
    · have hu_lt : (u : ℝ) < 1 := lt_of_le_of_ne u.property.2 hu1
      let y : ℝ := (u : ℝ) * ((n - 1 : ℕ) : ℝ)
      have hy0 : 0 ≤ y := mul_nonneg u.property.1 (by positivity)
      have hnm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn'
      have hy_lt : y < ((n - 1 : ℕ) : ℝ) := by
        simpa [y] using mul_lt_of_lt_one_left hnm_pos hu_lt
      have hfl_nn : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
      have hfl_lt : ⌊y⌋ < ((n - 1 : ℕ) : ℤ) := by
        rw [Int.floor_lt]
        exact_mod_cast hy_lt
      let k : ℕ := ⌊y⌋.toNat
      have hk_lt : k < n - 1 := by omega
      have hk_eq : (k : ℝ) + (unitFract y : ℝ) = y := by
        have hfl_eq : (k : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg hfl_nn
        change ((k : ℤ) : ℝ) + Int.fract y = y
        rw [hfl_eq, Int.floor_add_fract]
      change chainReal hn γ y = chainReal hn' γ' y
      rw [← hk_eq, chainReal_nat_add hn γ hmatch ⟨k, by omega⟩ (unitFract y),
        chainReal_nat_add hn' γ' hmatch' ⟨k, hk_lt⟩ (unitFract y)]
      rfl

/-! ## Contracting a Null-Homotopic Loop to a Constant Path Rel Endpoints -/

/-- Any closed curve `L : C(Circle, S)` turned into a path `unitInterval → S` (`t ↦ L (Circle.exp
(2 * Real.pi * t))`). -/
noncomputable def loopToPath (L : C(Circle, S)) : C(unitInterval, S) :=
  curvePiece one_pos L ⟨0, one_pos⟩

@[simp]
theorem loopToPath_zero (L : C(Circle, S)) : loopToPath L 0 = L 1 := by
  dsimp [loopToPath, curvePiece]
  simp

@[simp]
theorem loopToPath_one (L : C(Circle, S)) : loopToPath L 1 = L 1 := by
  dsimp [loopToPath, curvePiece]
  simp [Circle.exp_two_pi]

theorem loopToPath_apply (L : C(Circle, S)) (t : unitInterval) :
    loopToPath L t = L (Circle.exp (2 * Real.pi * (t : ℝ))) := by
  dsimp [loopToPath, curvePiece]
  simp

/-- If `L : C(Circle, S)` is null-homotopic in `univ`, then `loopToPath L` is path-homotopic in
`univ` relative to `{0, 1}` to the constant path `ContinuousMap.const unitInterval (L 1)`. -/
theorem pathsHomotopicRelIn_const_of_nullHomotopic {L : C(Circle, S)}
    (hnull : ClosedCurveIsNullHomotopicIn univ L) :
    PathsHomotopicRelIn univ (loopToPath L) (ContinuousMap.const unitInterval (L 1)) := by
  obtain ⟨c, _, Ψ, _, hΨ0, hΨ1⟩ := hnull
  let β : C(unitInterval, S) := ⟨fun s => Ψ (1, s), Ψ.continuous.comp
      (continuous_const.prodMk continuous_id)⟩
  have hβ0 : β 0 = L 1 := hΨ0 1
  have hβ1 : β 1 = c := hΨ1 1
  -- Homotopy 1: reparameterize `loopToPath L` to stay at `L 1` on `[0, 1/3]` and `[2/3, 1]`.
  have hL0 : (ContinuousMap.const unitInterval (L 1)) 1 = loopToPath L 0 :=
    (loopToPath_zero L).symm
  have hL1 : (ContinuousMap.const unitInterval (L 1)) 1 = loopToPath L 1 :=
    (loopToPath_one L).symm
  let H₁ : C(unitInterval × unitInterval, S) :=
    reparamHomotopy (ContinuousMap.const unitInterval (L 1)) (loopToPath L)
      (ContinuousMap.const unitInterval (L 1)) hL0 hL1
  -- Homotopy 2: deform the middle `[1/3, 2/3]` via `Ψ` while whiskering on `[0, 1/3]` and `[2/3,
  -- 1]` by `β`.
  let g₁ : unitInterval × unitInterval → S := fun p =>
    β (projIcc 0 1 zero_le_one ((p.2 : ℝ) * (3 * (p.1 : ℝ))))
  let g₂ : unitInterval × unitInterval → S := fun p =>
    Ψ (Circle.exp (2 * Real.pi * (projIcc 0 1 zero_le_one (3 * (p.1 : ℝ) - 1) : ℝ)), p.2)
  let g₃ : unitInterval × unitInterval → S := fun p =>
    β (projIcc 0 1 zero_le_one ((p.2 : ℝ) * (3 * (1 - (p.1 : ℝ)))))
  have hg₁ : Continuous g₁ := by fun_prop
  have hg₂ : Continuous g₂ := by fun_prop
  have hg₃ : Continuous g₃ := by fun_prop
  let g₁₂ : unitInterval × unitInterval → S :=
    fun p => if (p.1 : ℝ) ≤ 1 / 3 then g₁ p else g₂ p
  have hg₁₂ : Continuous g₁₂ := by
    refine Continuous.if_le hg₁ hg₂ (continuous_subtypeVal.comp continuous_fst) continuous_const ?_
    intro p hp
    have hp_s : projIcc 0 1 zero_le_one ((p.2 : ℝ) * (3 * (p.1 : ℝ))) = p.2 := by
      rw [hp, show (p.2 : ℝ) * (3 * (1 / 3 : ℝ)) = (p.2 : ℝ) by ring]
      exact projIcc_of_mem zero_le_one p.2.property
    have hp0 : projIcc 0 1 zero_le_one (3 * (p.1 : ℝ) - 1) = 0 := by
      rw [hp]; ext; simp
    change β _ = Ψ _
    rw [hp_s, hp0]
    simp [β]
  let g_all : unitInterval × unitInterval → S :=
    fun p => if (p.1 : ℝ) ≤ 2 / 3 then g₁₂ p else g₃ p
  have hg_all : Continuous g_all := by
    refine Continuous.if_le hg₁₂ hg₃ (continuous_subtypeVal.comp continuous_fst) continuous_const
        ?_
    intro p hp
    have hnot : ¬ ((p.1 : ℝ) ≤ 1 / 3) := by linarith
    have hp1 : projIcc 0 1 zero_le_one (3 * (p.1 : ℝ) - 1) = 1 := by
      rw [hp]; ext; change max (0 : ℝ) (min 1 (3 * (2 / 3) - 1)) = 1; norm_num
    have hp_s : projIcc 0 1 zero_le_one ((p.2 : ℝ) * (3 * (1 - (p.1 : ℝ)))) = p.2 := by
      rw [hp, show (p.2 : ℝ) * (3 * (1 - (2 / 3 : ℝ))) = (p.2 : ℝ) by ring]
      exact projIcc_of_mem zero_le_one p.2.property
    dsimp [g₁₂]
    simp only [hnot, ↓reduceIte]
    change Ψ _ = β _
    rw [hp1, hp_s]
    simp [β, Circle.exp_two_pi]
  let H₂ : C(unitInterval × unitInterval, S) := ⟨g_all, hg_all⟩
  -- Homotopy 3: contract the `β`-loop back to `β 0 = L 1`.
  let H₃ : C(unitInterval × unitInterval, S) :=
    ⟨fun p => β (projIcc 0 1 zero_le_one
      ((1 - (p.2 : ℝ)) * min (3 * (p.1 : ℝ)) (3 * (1 - (p.1 : ℝ))))), by fun_prop⟩
  have h12 : ∀ t : unitInterval, H₁ (t, 1) = H₂ (t, 0) := by
    intro t
    dsimp [H₁]
    rw [reparamHomotopy_one]
    simp only [whiskerHomotopy, H₂, g_all, g₁₂, g₁, g₂, g₃,
      ContinuousMap.coe_mk, ContinuousMap.const_apply]
    split_ifs with h23 h13
    · have h0 : projIcc 0 1 zero_le_one (((0 : unitInterval) : ℝ) * (3 * (t : ℝ))) = 0 := by
        rw [Icc.coe_zero, zero_mul]
        exact projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
      rw [h0, hβ0]
    · rw [hΨ0, loopToPath_apply]
    · have h0 : projIcc 0 1 zero_le_one (((0 : unitInterval) : ℝ) * (3 * (1 - (t : ℝ)))) = 0 := by
        rw [Icc.coe_zero, zero_mul]
        exact projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
      rw [h0, hβ0]
  have h23_match : ∀ t : unitInterval, H₂ (t, 1) = H₃ (t, 0) := by
    intro t
    dsimp [H₂, H₃, g_all, g₁₂, g₁, g₂, g₃]
    simp only [sub_zero, one_mul]
    split_ifs with h23 h13
    · have hmin : min (3 * (t : ℝ)) (3 * (1 - (t : ℝ))) = 3 * (t : ℝ) :=
        min_eq_left (by linarith)
      rw [hmin]
    · have hge1 : 1 ≤ min (3 * (t : ℝ)) (3 * (1 - (t : ℝ))) :=
        le_min (by linarith) (by linarith)
      rw [projIcc_of_right_le zero_le_one hge1, hΨ1]
      exact hβ1.symm
    · have hmin : min (3 * (t : ℝ)) (3 * (1 - (t : ℝ))) = 3 * (1 - (t : ℝ)) :=
        min_eq_right (by linarith)
      rw [hmin]
  let s₁ : unitInterval × unitInterval → unitInterval × unitInterval :=
    fun p => (p.1, projIcc 0 1 zero_le_one (3 * (p.2 : ℝ)))
  let s₂ : unitInterval × unitInterval → unitInterval × unitInterval :=
    fun p => (p.1, projIcc 0 1 zero_le_one (3 * (p.2 : ℝ) - 1))
  let s₃ : unitInterval × unitInterval → unitInterval × unitInterval :=
    fun p => (p.1, projIcc 0 1 zero_le_one (3 * (p.2 : ℝ) - 2))
  let F₁₂ : unitInterval × unitInterval → S :=
    fun p => if (p.2 : ℝ) ≤ 1 / 3 then H₁ (s₁ p) else H₂ (s₂ p)
  have hF₁₂ : Continuous F₁₂ := by
    refine Continuous.if_le (by fun_prop) (by fun_prop)
      (continuous_subtypeVal.comp continuous_snd) continuous_const ?_
    intro p hp
    have hp1 : projIcc 0 1 zero_le_one (3 * (p.2 : ℝ)) = 1 := by
      rw [hp]; ext; change max (0 : ℝ) (min 1 (3 * (1 / 3))) = 1; norm_num
    have hp0 : projIcc 0 1 zero_le_one (3 * (p.2 : ℝ) - 1) = 0 := by
      rw [hp]; ext; simp
    change H₁ (p.1, _) = H₂ (p.1, _)
    rw [hp1, hp0, h12]
  let F_all : unitInterval × unitInterval → S :=
    fun p => if (p.2 : ℝ) ≤ 2 / 3 then F₁₂ p else H₃ (s₃ p)
  have hF_all : Continuous F_all := by
    refine Continuous.if_le hF₁₂ (by fun_prop)
      (continuous_subtypeVal.comp continuous_snd) continuous_const ?_
    intro p hp
    have hnot : ¬ ((p.2 : ℝ) ≤ 1 / 3) := by linarith
    have hp1 : projIcc 0 1 zero_le_one (3 * (p.2 : ℝ) - 1) = 1 := by
      rw [hp]; ext; change max (0 : ℝ) (min 1 (3 * (2 / 3) - 1)) = 1; norm_num
    have hp0 : projIcc 0 1 zero_le_one (3 * (p.2 : ℝ) - 2) = 0 := by
      rw [hp]; ext; change max (0 : ℝ) (min 1 (3 * (2 / 3) - 2)) = 0; norm_num
    dsimp [F₁₂]
    simp only [hnot, ↓reduceIte]
    change H₂ (p.1, _) = H₃ (p.1, _)
    rw [hp1, hp0, h23_match]
  refine ⟨⟨F_all, hF_all⟩, fun _ => mem_univ _, fun t => ?_, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · dsimp [F_all, F₁₂, s₁, H₁]
    split_ifs with h1 h2
    · have hp0 : projIcc 0 1 zero_le_one (3 * (0 : ℝ)) = 0 := by
        rw [mul_zero]; exact projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
      rw [hp0]
      exact reparamHomotopy_zero _ _ _ _ _ t
    · norm_num at h2
    · norm_num at h1
  · dsimp [F_all, s₃]
    split_ifs with h1
    · norm_num at h1
    · have hp1 : projIcc 0 1 zero_le_one (3 * (1 : ℝ) - 2) = 1 := by
        ext; change max (0 : ℝ) (min 1 (3 * 1 - 2)) = 1; norm_num
      rw [hp1]
      dsimp [H₃]
      simp only [sub_self, zero_mul]
      have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = 0 :=
        projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
      rw [h0, hβ0]
  · dsimp [F_all, F₁₂, s₁, s₂, s₃, H₁]
    split_ifs with h1 h2
    · exact reparamHomotopy_left _ _ _ _ _ _
    · dsimp [H₂, g_all, g₁₂, g₁]
      split_ifs with h3 h4
      · simp only [mul_zero]
        have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = 0 :=
          projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
        rw [h0, hβ0, loopToPath_zero]
      · norm_num at h4
      · norm_num at h3
    · dsimp [H₃]
      have harg : (1 - (projIcc 0 1 zero_le_one (3 * (s : ℝ) - 2) : ℝ)) *
          min (3 * 0) (3 * (1 - 0)) = 0 := by norm_num
      have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = 0 :=
        projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
      rw [harg, h0, hβ0, loopToPath_zero]
  · dsimp [F_all, F₁₂, s₁, s₂, s₃, H₁]
    split_ifs with h1 h2
    · exact reparamHomotopy_right _ _ _ _ _ _
    · dsimp [H₂, g_all, g₃]
      split_ifs with h3
      · norm_num at h3
      · simp only [sub_self, mul_zero]
        have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = 0 :=
          projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
        rw [h0, hβ0, loopToPath_one]
    · dsimp [H₃]
      have harg : (1 - (projIcc 0 1 zero_le_one (3 * (s : ℝ) - 2) : ℝ)) *
          min (3 * 1) (3 * (1 - 1)) = 0 := by norm_num
      have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = 0 :=
        projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
      rw [harg, h0, hβ0, loopToPath_one]

/-! ## Splitting a Loop at a Non-Adjacent Self-Intersection -/

/-- First sub-chain when splitting `γ` at `γ ⟨0, hn⟩ s = γ j t`. -/
noncomputable def splitChain₁ {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (j : Fin n) (s t : unitInterval) (k : Fin (j.val + 1)) : C(unitInterval, S) :=
  if k.val = 0 then subPathSeg (γ ⟨0, hn⟩) s 1
  else if hkj : k.val < j.val then γ ⟨k.val, Nat.lt_trans hkj j.isLt⟩
  else subPathSeg (γ j) 0 t

/-- Second sub-chain when splitting `γ` at `γ ⟨0, hn⟩ s = γ j t`. -/
noncomputable def splitChain₂ {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (j : Fin n) (s t : unitInterval) (k : Fin (n - j.val + 1)) : C(unitInterval, S) :=
  if k.val = 0 then subPathSeg (γ j) t 1
  else if hkn : k.val < n - j.val then γ ⟨j.val + k.val, by omega⟩
  else subPathSeg (γ ⟨0, hn⟩) 0 s

theorem splitChain₁_match {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0)
    (j : Fin n) (hj1 : 2 ≤ j.val) (s t : unitInterval) (heq : γ ⟨0, hn⟩ s = γ j t)
    (k : Fin (j.val + 1)) :
    splitChain₁ hn γ j s t k 1 =
      splitChain₁ hn γ j s t (finNext (by omega : 0 < j.val + 1) k) 0 := by
  have ha : 0 < j.val + 1 := by omega
  by_cases hk0 : k.val = 0
  · have hfn : finNext ha k = ⟨1, by omega⟩ := by
      ext; dsimp [finNext]; rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
    rw [hfn]
    dsimp [splitChain₁]
    simp only [hk0, ↓reduceIte, ↓reduceDIte, show 1 < j.val by omega, subPathSeg_one]
    have h0 := hmatch ⟨0, hn⟩
    have hfn0 : finNext hn ⟨0, hn⟩ = ⟨1, by omega⟩ := by
      ext; dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
    rwa [hfn0] at h0
  · by_cases hkj : k.val < j.val
    · by_cases hk_last : k.val + 1 = j.val
      · have hfn : finNext ha k = ⟨j.val, by omega⟩ := by
          ext; dsimp [finNext]; rw [hk_last]; exact Nat.mod_eq_of_lt (by omega)
        rw [hfn]
        dsimp [splitChain₁]
        simp only [hk0, hkj, ↓reduceIte, ↓reduceDIte, show j.val ≠ 0 by omega, lt_irrefl,
            subPathSeg_zero]
        have hk_m := hmatch ⟨k.val, by omega⟩
        have hfn_n : finNext hn ⟨k.val, by omega⟩ = j := by
          ext; dsimp [finNext]; rw [hk_last]; exact Nat.mod_eq_of_lt j.isLt
        rwa [hfn_n] at hk_m
      · have hlt' : k.val + 1 < j.val := by omega
        have hfn : finNext ha k = ⟨k.val + 1, by omega⟩ := by
          ext; dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
        rw [hfn]
        dsimp [splitChain₁]
        simp only [hk0, hkj, ↓reduceIte, ↓reduceDIte, hlt']
        have hk_m := hmatch ⟨k.val, by omega⟩
        have hfn_n : finNext hn ⟨k.val, by omega⟩ = ⟨k.val + 1, by omega⟩ := by
          ext; dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
        rwa [hfn_n] at hk_m
    · have hk_eq : k.val = j.val := by omega
      have hfn : finNext ha k = ⟨0, ha⟩ := by
        ext; dsimp [finNext]; rw [hk_eq, Nat.mod_self]
      rw [hfn]
      dsimp [splitChain₁]
      simp only [hk0, hkj, ↓reduceIte, ↓reduceDIte, subPathSeg_one, subPathSeg_zero]
      exact heq.symm

theorem splitChain₂_match {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0)
    (j : Fin n) (hj2 : j.val + 2 ≤ n) (s t : unitInterval) (heq : γ ⟨0, hn⟩ s = γ j t)
    (k : Fin (n - j.val + 1)) :
    splitChain₂ hn γ j s t k 1 =
      splitChain₂ hn γ j s t (finNext (by omega : 0 < n - j.val + 1) k) 0 := by
  have hb : 0 < n - j.val + 1 := by omega
  by_cases hk0 : k.val = 0
  · have hfn : finNext hb k = ⟨1, by omega⟩ := by
      ext; dsimp [finNext]; rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
    rw [hfn]
    dsimp [splitChain₂]
    simp only [hk0, ↓reduceIte, ↓reduceDIte, show 1 < n - j.val by omega, subPathSeg_one]
    have hj_m := hmatch j
    have hfn_n : finNext hn j = ⟨j.val + 1, by omega⟩ := by
      ext; dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
    rwa [hfn_n] at hj_m
  · by_cases hkn : k.val < n - j.val
    · by_cases hk_last : k.val + 1 = n - j.val
      · have hfn : finNext hb k = ⟨n - j.val, by omega⟩ := by
          ext; dsimp [finNext]; rw [hk_last]; exact Nat.mod_eq_of_lt (by omega)
        rw [hfn]
        dsimp [splitChain₂]
        simp only [hk0, hkn, ↓reduceIte, ↓reduceDIte, show n - j.val ≠ 0 by omega, lt_irrefl,
            subPathSeg_zero]
        have hk_m := hmatch ⟨j.val + k.val, by omega⟩
        have hfn_n : finNext hn ⟨j.val + k.val, by omega⟩ = ⟨0, hn⟩ := by
          ext; dsimp [finNext]; rw [show j.val + k.val + 1 = n by omega, Nat.mod_self]
        rwa [hfn_n] at hk_m
      · have hlt' : k.val + 1 < n - j.val := by omega
        have hfn : finNext hb k = ⟨k.val + 1, by omega⟩ := by
          ext; dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
        rw [hfn]
        dsimp [splitChain₂]
        simp only [hk0, hkn, ↓reduceIte, ↓reduceDIte, hlt']
        have hk_m := hmatch ⟨j.val + k.val, by omega⟩
        have hfn_n : finNext hn ⟨j.val + k.val, by omega⟩ = ⟨j.val + (k.val + 1), by omega⟩ := by
          ext; dsimp [finNext]
          rw [show j.val + k.val + 1 = j.val + (k.val + 1) by omega]
          exact Nat.mod_eq_of_lt (by omega)
        rwa [hfn_n] at hk_m
    · have hk_eq : k.val = n - j.val := by omega
      have hfn : finNext hb k = ⟨0, hb⟩ := by
        ext; dsimp [finNext]; rw [hk_eq, Nat.mod_self]
      rw [hfn]
      dsimp [splitChain₂]
      simp only [hk0, hkn, ↓reduceIte, ↓reduceDIte, subPathSeg_one, subPathSeg_zero]
      exact heq

/-- If `γ : Fin n → C(unitInterval, S)` has `γ ⟨0, hn⟩ s = γ j t` with `2 ≤ j.1` and `j.1 + 2 ≤ n`,
and both resulting sub-loops of `< n` pieces are null-homotopic in `univ`, then `concatLoop hn γ`
is null-homotopic in `univ`. -/
theorem nullHomotopic_of_split_nonadjacent {n : ℕ} (hn : 0 < n)
    (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0)
    (j : Fin n) (hj1 : 2 ≤ j.val) (hj2 : j.val + 2 ≤ n)
    (s t : unitInterval) (heq : γ ⟨0, hn⟩ s = γ j t)
    (hnull₁ : ClosedCurveIsNullHomotopicIn univ
      (concatLoop (by omega : 0 < j.val + 1) (splitChain₁ hn γ j s t)
        (splitChain₁_match hn γ hmatch j hj1 s t heq)))
    (hnull₂ : ClosedCurveIsNullHomotopicIn univ
      (concatLoop (by omega : 0 < n - j.val + 1) (splitChain₂ hn γ j s t)
        (splitChain₂_match hn γ hmatch j hj2 s t heq))) :
    ClosedCurveIsNullHomotopicIn univ (concatLoop hn γ hmatch) := by
  have ha : 0 < j.val + 1 := by omega
  have hb : 0 < n - j.val + 1 := by omega
  let γ₁ := splitChain₁ hn γ j s t
  let γ₂ := splitChain₂ hn γ j s t
  let hmatch₁ := splitChain₁_match hn γ hmatch j hj1 s t heq
  let hmatch₂ := splitChain₂_match hn γ hmatch j hj2 s t heq
  let L₁ := concatLoop ha γ₁ hmatch₁
  let L₂ := concatLoop hb γ₂ hmatch₂
  let p₀ : S := γ ⟨0, hn⟩ s
  have hL₁_1 : L₁ 1 = p₀ := by
    have h := concatLoop_exp_piece ha γ₁ hmatch₁ ⟨0, ha⟩ 0
    simp only [Nat.cast_zero, Set.Icc.coe_zero, add_zero, mul_zero, zero_div, Circle.exp_zero] at h
    rw [h]
    dsimp [γ₁, splitChain₁]
    simp [p₀]
  have hL₂_1 : L₂ 1 = p₀ := by
    have h := concatLoop_exp_piece hb γ₂ hmatch₂ ⟨0, hb⟩ 0
    simp only [Nat.cast_zero, Set.Icc.coe_zero, add_zero, mul_zero, zero_div, Circle.exp_zero] at h
    rw [h]
    dsimp [γ₂, splitChain₂]
    simp [p₀, heq]
  have htwo : 0 < 2 := by omega
  let δ : Fin 2 → C(unitInterval, S) := fun i => if i.val = 0 then loopToPath L₁ else loopToPath L₂
  have hmatch_δ : ∀ i : Fin 2, δ i 1 = δ (finNext htwo i) 0 := by
    intro i
    dsimp [δ, finNext]
    split_ifs <;> simp [hL₁_1, hL₂_1]
  obtain ⟨H₁, _, hH₁0, hH₁1, hH₁s0, hH₁s1⟩ := pathsHomotopicRelIn_const_of_nullHomotopic hnull₁
  obtain ⟨H₂, _, hH₂0, hH₂1, hH₂s0, hH₂s1⟩ := pathsHomotopicRelIn_const_of_nullHomotopic hnull₂
  let δ_const : Fin 2 → C(unitInterval, S) := fun _ => ContinuousMap.const unitInterval p₀
  have hmatch_const : ∀ i : Fin 2, δ_const i 1 = δ_const (finNext htwo i) 0 := fun _ => rfl
  let H_δ : Fin 2 → C(unitInterval × unitInterval, S) := fun i => if i.val = 0 then H₁ else H₂
  have hhom_const : ClosedCurvesHomotopicIn univ
      (concatLoop htwo δ hmatch_δ) (concatLoop htwo δ_const hmatch_const) := by
    refine concatLoop_homotopic htwo δ δ_const hmatch_δ hmatch_const H_δ
      (fun _ _ => mem_univ _) (fun i r => ?_) (fun i r => ?_) (fun i r => ?_)
    · dsimp [H_δ, δ]; split_ifs
      · exact hH₁0 r
      · exact hH₂0 r
    · dsimp [H_δ, δ_const]; split_ifs
      · rw [hH₁1 r]
        exact hL₁_1
      · rw [hH₂1 r]
        exact hL₂_1
    · by_cases hi0 : i.val = 0
      · have hfn : finNext htwo i = ⟨1, by omega⟩ := by
          ext; dsimp [finNext]; rw [hi0]
        rw [hfn]
        dsimp [H_δ]
        simp only [hi0, ↓reduceIte]
        rw [hH₁s1 r, hH₂s0 r, loopToPath_one, loopToPath_zero, hL₁_1, hL₂_1]
      · have hi1 : i.val = 1 := by omega
        have hfn : finNext htwo i = ⟨0, htwo⟩ := by
          ext; dsimp [finNext]; rw [hi1]
        rw [hfn]
        dsimp [H_δ]
        simp only [hi0, ↓reduceIte]
        rw [hH₂s1 r, hH₁s0 r, loopToPath_one, loopToPath_zero, hL₂_1, hL₁_1]
  have hδ_const_eq : concatLoop htwo δ_const hmatch_const = ContinuousMap.const Circle p₀ := by
    ext w
    obtain ⟨u, rfl⟩ := exists_unitInterval_exp w
    rw [concatLoop_exp_mul]
    dsimp [chainReal, chainFun, δ_const]
  have hδ_null : ClosedCurveIsNullHomotopicIn univ (concatLoop htwo δ hmatch_δ) := by
    refine ⟨p₀, mem_univ p₀, ?_⟩
    rwa [← hδ_const_eq]
  -- Now show `concatLoop hn γ hmatch` is homotopic to `concatLoop htwo δ hmatch_δ`.
  let u₁ : ℝ → ℝ := fun y =>
    if y ≤ 1 then (1 - y) * (s : ℝ) + y
    else if y ≤ (j.val : ℝ) then y
    else (j.val : ℝ) + (y - (j.val : ℝ)) * (t : ℝ)
  let u₂ : ℝ → ℝ := fun y =>
    if y ≤ 1 then (j.val : ℝ) + (1 - y) * (t : ℝ) + y
    else if y ≤ ((n - j.val : ℕ) : ℝ) then (j.val : ℝ) + y
    else (n : ℝ) + (y - ((n - j.val : ℕ) : ℝ)) * (s : ℝ)
  have hu₁_cont : Continuous u₁ := by
    refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le continuous_id (by fun_prop) continuous_id continuous_const
        (fun y hy => by rw [hy]; ring)
    · intro y hy
      rw [hy]
      have h1j : (1 : ℝ) ≤ (j.val : ℝ) := by
        have : (2 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj1
        linarith
      simp only [h1j, ↓reduceIte]
      ring
  have hu₂_cont : Continuous u₂ := by
    refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
          (fun y hy => by
        rw [hy]
        have : (j.val : ℝ) + ((n - j.val : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le (by omega : j.val ≤ n)
        nlinarith)
    · intro y hy
      rw [hy]
      have h1n : (1 : ℝ) ≤ ((n - j.val : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ ((n - j.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - j.val)
        linarith
      simp only [h1n, ↓reduceIte]
      ring
  have hu₁_left : ∀ y : ℝ, y ≤ 1 → u₁ y = (1 - y) * (s : ℝ) + y := by
    intro y hy; dsimp [u₁]; split_ifs; rfl
  have hu₁_mid : ∀ y : ℝ, 1 ≤ y → y ≤ (j.val : ℝ) → u₁ y = y := by
    intro y hy1 hyj; dsimp [u₁]; split_ifs with h1
    · have : y = 1 := le_antisymm h1 hy1
      rw [this]; ring
    · rfl
  have hu₁_right : ∀ y : ℝ, (j.val : ℝ) ≤ y → u₁ y = (j.val : ℝ) + (y - (j.val : ℝ)) * (t : ℝ) := by
    intro y hy
    have hj2_real : (2 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj1
    have hnot1 : ¬ (y ≤ 1) := by linarith
    dsimp [u₁]
    simp only [hnot1, ↓reduceIte]
    split_ifs with h2
    · have : y = (j.val : ℝ) := le_antisymm h2 hy
      rw [this]; ring
    · rfl
  have hu₂_left : ∀ y : ℝ, y ≤ 1 → u₂ y = (j.val : ℝ) + (1 - y) * (t : ℝ) + y := by
    intro y hy; dsimp [u₂]; split_ifs; rfl
  have hu₂_mid : ∀ y : ℝ, 1 ≤ y → y ≤ ((n - j.val : ℕ) : ℝ) → u₂ y = (j.val : ℝ) + y := by
    intro y hy1 hyn; dsimp [u₂]; split_ifs with h1
    · have : y = 1 := le_antisymm h1 hy1
      rw [this]; ring
    · rfl
  have hu₂_right : ∀ y : ℝ, ((n - j.val : ℕ) : ℝ) ≤ y →
      u₂ y = (n : ℝ) + (y - ((n - j.val : ℕ) : ℝ)) * (s : ℝ) := by
    intro y hy
    have h2 : (2 : ℝ) ≤ ((n - j.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - j.val)
    have hnot1 : ¬ (y ≤ 1) := by linarith
    have hsum : (j.val : ℝ) + ((n - j.val : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (by omega : j.val ≤ n)
    dsimp [u₂]
    simp only [hnot1, ↓reduceIte]
    split_ifs with h_le
    · have : y = ((n - j.val : ℕ) : ℝ) := le_antisymm h_le hy
      rw [this]; linarith
    · rfl
  have hf_u₁ : ∀ (k : Fin (j.val + 1)) (r : unitInterval),
      chainReal hn γ (u₁ ((k.val : ℝ) + (r : ℝ))) = γ₁ k r := by
    intro k r
    dsimp [γ₁, splitChain₁]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte, Nat.cast_zero, zero_add]
      rw [hu₁_left (r : ℝ) r.property.2]
      let v : unitInterval := ⟨(1 - (r : ℝ)) * (s : ℝ) + (r : ℝ) * 1,
        by nlinarith [r.property.1, r.property.2, s.property.1], by nlinarith [r.property.1,
            r.property.2, s.property.2]⟩
      have hv : (1 - (r : ℝ)) * (s : ℝ) + (r : ℝ) = ((0 : ℕ) : ℝ) + (v : ℝ) := by
        dsimp [v]; ring
      rw [hv, chainReal_nat_add hn γ hmatch ⟨0, hn⟩ v]
      rfl
    · by_cases hkj : k.val < j.val
      · simp only [hk0, hkj, ↓reduceIte, ↓reduceDIte]
        have hk1 : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.val)
        have hkj' : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by
            exact_mod_cast (by omega : k.val + 1 ≤ j.val)
        rw [hu₁_mid ((k.val : ℝ) +
            (r : ℝ)) (by linarith [r.property.1]) (by linarith [r.property.2]),
          chainReal_nat_add hn γ hmatch ⟨k.val, by omega⟩ r]
      · have hk_eq : k.val = j.val := by omega
        simp only [hk0, hkj, ↓reduceIte, ↓reduceDIte]
        rw [hk_eq, hu₁_right ((j.val : ℝ) + (r : ℝ)) (by linarith [r.property.1])]
        let v : unitInterval := ⟨(1 - (r : ℝ)) * 0 + (r : ℝ) * (t : ℝ),
          by nlinarith [r.property.1, r.property.2, t.property.1], by nlinarith [r.property.1,
              r.property.2, t.property.2]⟩
        have hv : (j.val : ℝ) + ((j.val : ℝ) + (r : ℝ) - (j.val : ℝ)) * (t : ℝ) =
            (j.val : ℝ) + (v : ℝ) := by dsimp [v]; ring
        rw [hv, chainReal_nat_add hn γ hmatch j v]
        rfl
  have hf_u₂ : ∀ (k : Fin (n - j.val + 1)) (r : unitInterval),
      chainReal hn γ (u₂ ((k.val : ℝ) + (r : ℝ))) = γ₂ k r := by
    intro k r
    dsimp [γ₂, splitChain₂]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte, Nat.cast_zero, zero_add]
      rw [hu₂_left (r : ℝ) r.property.2]
      let v : unitInterval := ⟨(1 - (r : ℝ)) * (t : ℝ) + (r : ℝ) * 1,
        by nlinarith [r.property.1, r.property.2, t.property.1], by nlinarith [r.property.1,
            r.property.2, t.property.2]⟩
      have hv : (j.val : ℝ) + (1 - (r : ℝ)) * (t : ℝ) + (r : ℝ) = (j.val : ℝ) + (v : ℝ) := by
        dsimp [v]; ring
      rw [hv, chainReal_nat_add hn γ hmatch j v]
      rfl
    · by_cases hkn : k.val < n - j.val
      · simp only [hk0, hkn, ↓reduceIte, ↓reduceDIte]
        have hk1 : (1 : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.val)
        have hkn' : (k.val : ℝ) + 1 ≤ ((n - j.val : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k.val + 1 ≤ n - j.val)
        rw [hu₂_mid ((k.val : ℝ) +
            (r : ℝ)) (by linarith [r.property.1]) (by linarith [r.property.2])]
        have hsum : (j.val : ℝ) + ((k.val : ℝ) + (r : ℝ)) =
            (((j.val + k.val : ℕ) : ℝ) + (r : ℝ)) := by
          push_cast; ring
        rw [hsum, chainReal_nat_add hn γ hmatch ⟨j.val + k.val, by omega⟩ r]
      · have hk_eq : k.val = n - j.val := by omega
        simp only [hk0, hkn, ↓reduceIte, ↓reduceDIte]
        rw [hk_eq, hu₂_right (((n - j.val : ℕ) : ℝ) + (r : ℝ)) (by linarith [r.property.1])]
        let v : unitInterval := ⟨(1 - (r : ℝ)) * 0 + (r : ℝ) * (s : ℝ),
          by nlinarith [r.property.1, r.property.2, s.property.1], by nlinarith [r.property.1,
              r.property.2, s.property.2]⟩
        have hv : (n : ℝ) + (((n - j.val : ℕ) : ℝ) + (r : ℝ) - ((n - j.val : ℕ) : ℝ)) * (s : ℝ) =
            (((0 : ℕ) : ℝ) + (v : ℝ)) + (n : ℝ) := by dsimp [v]; ring
        rw [hv, chainReal_add_nat, chainReal_nat_add hn γ hmatch ⟨0, hn⟩ v]
        rfl
  have hf_u₁_all : ∀ τ : unitInterval,
      chainReal hn γ (u₁ ((τ : ℝ) * ((j.val + 1 : ℕ) : ℝ))) = loopToPath L₁ τ := by
    intro τ
    rw [loopToPath_apply, concatLoop_exp_mul]
    by_cases hτ1 : (τ : ℝ) = 1
    · rw [hτ1, one_mul]
      have h1 : ((j.val + 1 : ℕ) : ℝ) = (j.val : ℝ) + ((1 : unitInterval) : ℝ) := by
        simp
      have h2 : chainReal ha γ₁ ((0 : ℝ) + ((j.val + 1 : ℕ) : ℝ)) = chainReal ha γ₁ 0 :=
        chainReal_add_nat ha γ₁ 0
      have h3 : chainReal ha γ₁ ((((⟨0, ha⟩ : Fin (j.val + 1)).val : ℝ)) +
          ((0 : unitInterval) : ℝ)) =
          γ₁ ⟨0, ha⟩ 0 :=
        chainReal_nat_add ha γ₁ hmatch₁ ⟨0, ha⟩ 0
      simp only [Nat.cast_zero, Set.Icc.coe_zero, add_zero, zero_add] at h2 h3
      have hfn : finNext ha ⟨j.val, by omega⟩ = ⟨0, ha⟩ := by
        ext; dsimp [finNext]; rw [Nat.mod_self]
      rw [h1, hf_u₁ ⟨j.val, by omega⟩ 1, ← h1, h2, h3, hmatch₁ ⟨j.val, by omega⟩, hfn]
    · have hτ_lt : (τ : ℝ) < 1 := lt_of_le_of_ne τ.property.2 hτ1
      let y : ℝ := (τ : ℝ) * ((j.val + 1 : ℕ) : ℝ)
      have hy0 : 0 ≤ y := mul_nonneg τ.property.1 (by positivity)
      have ha_pos : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast ha
      have hy_lt : y < ((j.val + 1 : ℕ) : ℝ) := by
        simpa [y] using mul_lt_of_lt_one_left ha_pos hτ_lt
      have hfl_nn : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
      have hfl_lt : ⌊y⌋ < ((j.val + 1 : ℕ) : ℤ) := by rw [Int.floor_lt]; exact_mod_cast hy_lt
      let k : ℕ := ⌊y⌋.toNat
      have hk_lt : k < j.val + 1 := by omega
      have hk_eq : (k : ℝ) + (unitFract y : ℝ) = y := by
        have hfl_eq : (k : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg hfl_nn
        change ((k : ℤ) : ℝ) + Int.fract y = y
        rw [hfl_eq, Int.floor_add_fract]
      change chainReal hn γ (u₁ y) = chainReal ha γ₁ y
      rw [← hk_eq, hf_u₁ ⟨k, hk_lt⟩ (unitFract y),
        chainReal_nat_add ha γ₁ hmatch₁ ⟨k, hk_lt⟩ (unitFract y)]
  have hf_u₂_all : ∀ τ : unitInterval,
      chainReal hn γ (u₂ ((τ : ℝ) * ((n - j.val + 1 : ℕ) : ℝ))) = loopToPath L₂ τ := by
    intro τ
    rw [loopToPath_apply, concatLoop_exp_mul]
    by_cases hτ1 : (τ : ℝ) = 1
    · rw [hτ1, one_mul]
      have h1 : ((n - j.val + 1 : ℕ) : ℝ) = ((n - j.val : ℕ) : ℝ) + ((1 : unitInterval) : ℝ) := by
        simp
      have h2 : chainReal hb γ₂ ((0 : ℝ) + ((n - j.val + 1 : ℕ) : ℝ)) = chainReal hb γ₂ 0 :=
        chainReal_add_nat hb γ₂ 0
      have h3 : chainReal hb γ₂ ((((⟨0, hb⟩ : Fin (n - j.val + 1)).val : ℝ)) +
          ((0 : unitInterval) : ℝ))
          =
          γ₂ ⟨0, hb⟩ 0 :=
        chainReal_nat_add hb γ₂ hmatch₂ ⟨0, hb⟩ 0
      simp only [Nat.cast_zero, Set.Icc.coe_zero, add_zero, zero_add] at h2 h3
      have hfn : finNext hb ⟨n - j.val, by omega⟩ = ⟨0, hb⟩ := by
        ext; dsimp [finNext]; rw [Nat.mod_self]
      rw [h1, hf_u₂ ⟨n - j.val, by omega⟩ 1, ← h1, h2, h3, hmatch₂ ⟨n - j.val, by omega⟩, hfn]
    · have hτ_lt : (τ : ℝ) < 1 := lt_of_le_of_ne τ.property.2 hτ1
      let y : ℝ := (τ : ℝ) * ((n - j.val + 1 : ℕ) : ℝ)
      have hy0 : 0 ≤ y := mul_nonneg τ.property.1 (by positivity)
      have hb_pos : (0 : ℝ) < ((n - j.val + 1 : ℕ) : ℝ) := by exact_mod_cast hb
      have hy_lt : y < ((n - j.val + 1 : ℕ) : ℝ) := by
        simpa [y] using mul_lt_of_lt_one_left hb_pos hτ_lt
      have hfl_nn : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
      have hfl_lt : ⌊y⌋ < ((n - j.val + 1 : ℕ) : ℤ) := by rw [Int.floor_lt]; exact_mod_cast hy_lt
      let k : ℕ := ⌊y⌋.toNat
      have hk_lt : k < n - j.val + 1 := by omega
      have hk_eq : (k : ℝ) + (unitFract y : ℝ) = y := by
        have hfl_eq : (k : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg hfl_nn
        change ((k : ℤ) : ℝ) + Int.fract y = y
        rw [hfl_eq, Int.floor_add_fract]
      change chainReal hn γ (u₂ y) = chainReal hb γ₂ y
      rw [← hk_eq, hf_u₂ ⟨k, hk_lt⟩ (unitFract y),
        chainReal_nat_add hb γ₂ hmatch₂ ⟨k, hk_lt⟩ (unitFract y)]
  let β_map : ℝ → ℝ := fun x =>
    if x ≤ 1 / 2 then u₁ (2 * x * ((j.val + 1 : ℕ) : ℝ))
    else u₂ ((2 * x - 1) * ((n - j.val + 1 : ℕ) : ℝ))
  have hβ_cont : Continuous β_map := by
    refine Continuous.if_le (hu₁_cont.comp (by fun_prop)) (hu₂_cont.comp (by fun_prop))
      continuous_id continuous_const ?_
    intro x hx
    rw [hx]
    have h1 : (2 : ℝ) * (1 / 2) * ((j.val + 1 : ℕ) : ℝ) = (j.val : ℝ) + 1 := by push_cast; ring
    have h2 : ((2 : ℝ) * (1 / 2) - 1) * ((n - j.val + 1 : ℕ) : ℝ) = 0 := by ring
    rw [h1, h2, hu₁_right ((j.val : ℝ) + 1) (by linarith), hu₂_left 0 zero_le_one]
    ring
  let H_reparam : C(unitInterval × unitInterval, S) :=
    ⟨fun p => chainReal hn γ ((1 - (p.2 : ℝ)) * ((p.1 : ℝ) * (n : ℝ)) +
        (p.2 : ℝ) * β_map (p.1 : ℝ)),
      (continuous_chainReal hn γ hmatch).comp (by fun_prop)⟩
  have hhom_reparam : ClosedCurvesHomotopicIn univ
      (concatLoop hn γ hmatch) (concatLoop htwo δ hmatch_δ) := by
    refine closedCurvesHomotopicIn_of_unitInterval H_reparam (fun _ => mem_univ _)
      (fun r => ?_) (fun u => ?_) (fun u => ?_)
    · change chainReal hn γ ((1 - (r : ℝ)) * (1 * (n : ℝ)) + (r : ℝ) * β_map 1) =
        chainReal hn γ ((1 - (r : ℝ)) * (0 * (n : ℝ)) + (r : ℝ) * β_map 0)
      have hβ0 : β_map 0 = (s : ℝ) := by
        dsimp [β_map]
        have h0_le : (0 : ℝ) ≤ 1 / 2 := by norm_num
        simp only [h0_le, ↓reduceIte, mul_zero, zero_mul]
        rw [hu₁_left 0 zero_le_one]
        ring
      have hβ1 : β_map 1 = (n : ℝ) + (s : ℝ) := by
        dsimp [β_map]
        have hnot : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
        simp only [hnot, ↓reduceIte]
        have h1 : (2 * (1 : ℝ) - 1) * ((n - j.val + 1 : ℕ) : ℝ) = ((n - j.val : ℕ) : ℝ) + 1 := by
          push_cast; ring
        rw [h1, hu₂_right (((n - j.val : ℕ) : ℝ) + 1) (by linarith)]
        ring
      rw [hβ0, hβ1,
        show (1 - (r : ℝ)) * (1 * (n : ℝ)) + (r : ℝ) * ((n : ℝ) + (s : ℝ)) =
          ((1 - (r : ℝ)) * (0 * (n : ℝ)) + (r : ℝ) * (s : ℝ)) + (n : ℝ) by ring,
        chainReal_add_nat]
    · change chainReal hn γ ((1 - 0) * ((u : ℝ) * (n : ℝ)) + 0 * β_map (u : ℝ)) = _
      rw [sub_zero, one_mul, zero_mul, add_zero, concatLoop_exp_mul]
    · change chainReal hn γ ((1 - 1) * ((u : ℝ) * (n : ℝ)) + 1 * β_map (u : ℝ)) = _
      rw [sub_self, zero_mul, one_mul, zero_add, concatLoop_exp_mul]
      dsimp [β_map]
      split_ifs with hu
      · let τ : unitInterval := ⟨2 * (u : ℝ), by linarith [u.property.1], by linarith⟩
        have h1 : 2 * (u : ℝ) * ((j.val + 1 : ℕ) : ℝ) = (τ : ℝ) * ((j.val + 1 : ℕ) : ℝ) := rfl
        have h2 : (u : ℝ) * (2 : ℝ) = ((0 : ℕ) : ℝ) + (τ : ℝ) := by dsimp [τ]; ring
        rw [h1, hf_u₁_all τ, h2, chainReal_nat_add htwo δ hmatch_δ ⟨0, htwo⟩ τ]
        rfl
      · have hgt : 1 / 2 < (u : ℝ) := not_le.mp hu
        let τ : unitInterval := ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.property.2]⟩
        have h1 : (2 * (u : ℝ) - 1) * ((n - j.val + 1 : ℕ) : ℝ) =
            (τ : ℝ) * ((n - j.val + 1 : ℕ) : ℝ) := rfl
        have h2 : (u : ℝ) * (2 : ℝ) = ((1 : ℕ) : ℝ) + (τ : ℝ) := by dsimp [τ]; ring
        rw [h1, hf_u₂_all τ, h2, chainReal_nat_add htwo δ hmatch_δ ⟨1, by omega⟩ τ]
        rfl
  exact closedCurveIsNullHomotopicIn_of_homotopic hhom_reparam hδ_null

/-! ## Proof of (11.2): Non-Null-Homotopic `O`-Arc in a Non-Null-Homotopic Closed Curve -/

end PaperLib.GraphMinor.GM07
end
