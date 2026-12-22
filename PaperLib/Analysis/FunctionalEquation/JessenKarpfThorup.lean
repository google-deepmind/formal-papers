/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FunctionalEquation.ConeHom

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.RingTheory.Smooth.Field

/-!
# Jessen–Karpf–Thorup Functional Equations on Positive Cones

This module develops the homological and differential-algebraic theory of **Jessen–Karpf–Thorup
functional equations** on the open positive orthant `Real.openPosOrthant ι` without any
regularity assumptions:

1. **Symmetric 2-cocycles on cones (`Real.IsSymmetricCocycleOn`)**: every symmetric real-valued
   2-cocycle on `Real.openPosOrthant ι` is the Cauchy difference `φ u + φ v - φ (u + v)` of a
   map `φ : (ι → ℝ) → ℝ`, proved by forming the abelian extension monoid on
   `({0} ∪ openPosOrthant ι) × ℝ`, passing to `Algebra.GrothendieckAddGroup`, and splitting the
   kernel embedding via divisibility of `ℝ` over `ℤ`.
2. **1D Jessen–Karpf–Thorup theorem (`Real.exists_log_addMonoidHom_of_cauchyDiff_homog`)**: every
   function `g : ℝ → ℝ` whose Cauchy difference on `(0, ∞)` is positively homogeneous of degree `1`
   decomposes on `(0, ∞)` as `g x = x * l x + a x` for a logarithmic map `l` on `(0, ∞)` and an
   additive homomorphism `a : ℝ →+ ℝ`. The proof establishes `Algebra.FormallySmooth ℚ ℝ` via
   transcendence bases and lifts `ℝ →ₐ[ℚ] (ℝ × ℝ) ⧸ I` across a square-zero extension twisted by
   the multiplicative Hochschild cocycle `Δ x y = f (x * y) - x * f y - y * f x`.
3. **Vector Jessen–Karpf–Thorup theorem
   (`Real.exists_isLogarithmicOn_eq_of_isSymmetricCocycleOn_proj`)**: on a finite open positive
   orthant `Real.openPosOrthant ι` with distinguished coordinate `i₀ : ι`, every symmetric
   2-cocycle `G` satisfying the coordinate-`i₀` homogeneity `G (t * u) (t * v) = t i₀ * G u v`
   has the form `G u v = u i₀ * l u + v i₀ * l v - (u i₀ + v i₀) * l (u + v)` for a logarithmic
   map `l` on `Real.openPosOrthant ι`.

## Main declarations

- `Real.IsSymmetricCocycleOn`, `Real.isSymmetricCocycleOn_def`, `Real.isSymmetricCocycleOn_iff`,
  `Real.isSymmetricCocycleOn_congr`, `Real.isSymmetricCocycleOn_cauchyDiff`: symmetric
  2-cocycles on subsets of `ι → ℝ`, with congruence and coboundary lemmas.
- `Real.isSymmetricCocycleOn_zero`, `Real.isSymmetricCocycleOn_shannon`,
  `Real.not_isSymmetricCocycleOn_sub_openPosOrthant`,
  `Real.not_isSymmetricCocycleOn_add_sq_openPosOrthant`: positive and negative witnesses.
- `Real.exists_cauchyDiff_of_isSymmetricCocycleOn_openPosOrthant`: triviality of symmetric
  2-cocycles on `Real.openPosOrthant ι`.
- `Real.exists_log_addMonoidHom_of_cauchyDiff_homog`: 1D Jessen–Karpf–Thorup representation
  theorem on `(0, ∞)`.
- `Real.exists_isLogarithmicOn_eq_of_isSymmetricCocycleOn_proj`,
  `Real.isSymmetricCocycleOn_proj_of_isLogarithmicOn`, `Real.isSymmetricCocycleOn_proj_iff`,
  `Real.exists_nontrivial_isSymmetricCocycleOn_proj_fin2`,
  `Real.exists_isSymmetricCocycleOn_not_proj_fin2`:
  vector Jessen–Karpf–Thorup characterization on `Real.openPosOrthant ι`, non-vacuity, and
  sharpness witnesses on `Fin 2`.

## References

* Eszter Gselmann, *On the modified entropy equation*, arXiv:1307.0655 (2013) (source licensed
  under CC BY 3.0).
-/

@[expose] public section

namespace Real

section SymmetricCocycles

/-- A two-variable function `G : (ι → ℝ) → (ι → ℝ) → ℝ` is a **symmetric 2-cocycle** on
`I : Set (ι → ℝ)` if `G u v = G v u` and `G u v + G (u + v) w = G u (v + w) + G v w` for all
`u, v, w ∈ I`. -/
def IsSymmetricCocycleOn {ι : Type*} (I : Set (ι → ℝ)) (G : (ι → ℝ) → (ι → ℝ) → ℝ) : Prop :=
  (∀ ⦃u v : ι → ℝ⦄, u ∈ I → v ∈ I → G u v = G v u) ∧
    (∀ ⦃u v w : ι → ℝ⦄, u ∈ I → v ∈ I → w ∈ I → G u v + G (u + v) w = G u (v + w) + G v w)

/-- Definitional equality for `Real.IsSymmetricCocycleOn`. -/
theorem isSymmetricCocycleOn_def {ι : Type*} (I : Set (ι → ℝ))
    (G : (ι → ℝ) → (ι → ℝ) → ℝ) :
    IsSymmetricCocycleOn I G =
      ((∀ ⦃u v : ι → ℝ⦄, u ∈ I → v ∈ I → G u v = G v u) ∧
        (∀ ⦃u v w : ι → ℝ⦄, u ∈ I → v ∈ I → w ∈ I →
          G u v + G (u + v) w = G u (v + w) + G v w)) :=
  rfl

/-- Characterization of `Real.IsSymmetricCocycleOn` by symmetry and the 2-cocycle identity. -/
@[simp, grind =]
theorem isSymmetricCocycleOn_iff {ι : Type*} {I : Set (ι → ℝ)}
    {G : (ι → ℝ) → (ι → ℝ) → ℝ} :
    IsSymmetricCocycleOn I G ↔
      (∀ ⦃u v : ι → ℝ⦄, u ∈ I → v ∈ I → G u v = G v u) ∧
        (∀ ⦃u v w : ι → ℝ⦄, u ∈ I → v ∈ I → w ∈ I →
          G u v + G (u + v) w = G u (v + w) + G v w) :=
  Iff.rfl

/-- Congruence for `Real.IsSymmetricCocycleOn` on a subset `I` closed under addition. -/
theorem isSymmetricCocycleOn_congr {ι : Type*} {I : Set (ι → ℝ)}
    (hI : ∀ ⦃u v : ι → ℝ⦄, u ∈ I → v ∈ I → u + v ∈ I)
    {G₁ G₂ : (ι → ℝ) → (ι → ℝ) → ℝ}
    (h : ∀ u ∈ I, ∀ v ∈ I, G₁ u v = G₂ u v) :
    IsSymmetricCocycleOn I G₁ ↔ IsSymmetricCocycleOn I G₂ := by
  refine ⟨fun h1 ↦ ⟨fun u v hu hv ↦ ?_, fun u v w hu hv hw ↦ ?_⟩,
    fun h2 ↦ ⟨fun u v hu hv ↦ ?_, fun u v w hu hv hw ↦ ?_⟩⟩
  · rw [← h u hu v hv, ← h v hv u hu]; exact h1.1 hu hv
  · rw [← h u hu v hv, ← h (u + v) (hI hu hv) w hw, ← h u hu (v + w) (hI hv hw), ← h v hv w hw]
    exact h1.2 hu hv hw
  · rw [h u hu v hv, h v hv u hu]; exact h2.1 hu hv
  · rw [h u hu v hv, h (u + v) (hI hu hv) w hw, h u hu (v + w) (hI hv hw), h v hv w hw]
    exact h2.2 hu hv hw

/-- Every Cauchy difference `(u, v) ↦ φ u + φ v - φ (u + v)` is a symmetric 2-cocycle on any
subset `I : Set (ι → ℝ)`. -/
theorem isSymmetricCocycleOn_cauchyDiff {ι : Type*} (I : Set (ι → ℝ)) (φ : (ι → ℝ) → ℝ) :
    IsSymmetricCocycleOn I (fun u v ↦ φ u + φ v - φ (u + v)) := by
  refine ⟨fun u v _ _ ↦ ?_, fun u v w _ _ _ ↦ ?_⟩
  · dsimp only; rw [add_comm u v]; ring
  · dsimp only; rw [add_assoc]; ring

/-- Positive witness: the zero function is a symmetric 2-cocycle on every subset `I`. -/
theorem isSymmetricCocycleOn_zero {ι : Type*} (I : Set (ι → ℝ)) :
    IsSymmetricCocycleOn I (fun _ _ ↦ 0) :=
  ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ by ring⟩

/-- Positive witness: the Shannon entropy difference
`(u, v) ↦ (u i + v i) * Real.log (u i + v i) - u i * Real.log (u i) - v i * Real.log (v i)`
is a symmetric 2-cocycle on every subset `I`. -/
theorem isSymmetricCocycleOn_shannon {ι : Type*} (I : Set (ι → ℝ)) (i : ι) :
    IsSymmetricCocycleOn I
      (fun u v ↦ (u i + v i) * Real.log (u i + v i) - u i * Real.log (u i) -
        v i * Real.log (v i)) := by
  refine ⟨fun u v _ _ ↦ by dsimp only; rw [add_comm]; ring, fun u v w _ _ _ ↦ ?_⟩
  dsimp only [Pi.add_apply]; rw [add_assoc]; ring

/-- Negative witness: `(u, v) ↦ u i - v i` is not a symmetric 2-cocycle on
`Real.openPosOrthant ι`. -/
theorem not_isSymmetricCocycleOn_sub_openPosOrthant {ι : Type*} (i : ι) :
    ¬ IsSymmetricCocycleOn (openPosOrthant ι) (fun u v ↦ u i - v i) := by
  intro h
  have h1 : (1 : ι → ℝ) ∈ openPosOrthant ι := one_mem_openPosOrthant ι
  have h2 : (2 : ι → ℝ) ∈ openPosOrthant ι := fun _ ↦ two_pos
  have heq := h.1 h1 h2
  simp only [Pi.ofNat_apply] at heq
  linarith

/-- Negative witness: `(u, v) ↦ (u i + v i) ^ 2` is symmetric yet fails the 2-cocycle identity on
`Real.openPosOrthant ι`. -/
theorem not_isSymmetricCocycleOn_add_sq_openPosOrthant {ι : Type*} (i : ι) :
    (∀ u v : ι → ℝ, (u i + v i) ^ 2 = (v i + u i) ^ 2) ∧
      ¬ IsSymmetricCocycleOn (openPosOrthant ι) (fun u v ↦ (u i + v i) ^ 2) := by
  refine ⟨fun u v ↦ by ring, fun h ↦ ?_⟩
  have h1 : (1 : ι → ℝ) ∈ openPosOrthant ι := one_mem_openPosOrthant ι
  have h2 : (2 : ι → ℝ) ∈ openPosOrthant ι := fun _ ↦ two_pos
  have h3 : (3 : ι → ℝ) ∈ openPosOrthant ι := fun _ ↦ by norm_num
  have heq := h.2 h1 h2 h3
  simp only [Pi.add_apply, Pi.ofNat_apply] at heq
  norm_num at heq

private structure ConeAddExt (ι : Type*) where
  vec : ι → ℝ
  mem : vec = 0 ∨ vec ∈ openPosOrthant ι
  val : ℝ

private lemma coneAddExt_ext {ι : Type*} {a b : ConeAddExt ι}
    (hv : a.vec = b.vec) (hr : a.val = b.val) : a = b := by
  cases a; cases b; cases hv; cases hr; rfl

private noncomputable def coneG₀ {ι : Type*} (G : (ι → ℝ) → (ι → ℝ) → ℝ)
    (x y : ι → ℝ) : ℝ := by
  classical exact if x = 0 ∨ y = 0 then 0 else G x y

private lemma coneG₀_zl {ι : Type*} (G : (ι → ℝ) → (ι → ℝ) → ℝ) (y : ι → ℝ) :
    coneG₀ G 0 y = 0 := by
  classical dsimp only [coneG₀]; split_ifs <;> simp_all

private lemma coneG₀_zr {ι : Type*} (G : (ι → ℝ) → (ι → ℝ) → ℝ) (x : ι → ℝ) :
    coneG₀ G x 0 = 0 := by
  classical dsimp only [coneG₀]; split_ifs <;> simp_all

private lemma coneG₀_pos {ι : Type*} [Nonempty ι] (G : (ι → ℝ) → (ι → ℝ) → ℝ)
    {x y : ι → ℝ} (hx : x ∈ openPosOrthant ι) (hy : y ∈ openPosOrthant ι) :
    coneG₀ G x y = G x y := by
  classical
  have hx0 : x ≠ 0 := fun h ↦ zero_notMem_openPosOrthant ι (h ▸ hx)
  have hy0 : y ≠ 0 := fun h ↦ zero_notMem_openPosOrthant ι (h ▸ hy)
  dsimp only [coneG₀]
  split_ifs with h
  · exact absurd h (not_or.mpr ⟨hx0, hy0⟩)
  · rfl

private lemma coneG₀_comm {ι : Type*} [Nonempty ι] {G : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hG : IsSymmetricCocycleOn (openPosOrthant ι) G) {x y : ι → ℝ}
    (hx : x = 0 ∨ x ∈ openPosOrthant ι) (hy : y = 0 ∨ y ∈ openPosOrthant ι) :
    coneG₀ G x y = coneG₀ G y x := by
  rcases hx with rfl | hx'
  · rw [coneG₀_zl, coneG₀_zr]
  · rcases hy with rfl | hy'
    · rw [coneG₀_zr, coneG₀_zl]
    · rw [coneG₀_pos G hx' hy', coneG₀_pos G hy' hx', hG.1 hx' hy']

private lemma coneG₀_assoc {ι : Type*} [Nonempty ι] {G : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hG : IsSymmetricCocycleOn (openPosOrthant ι) G) {x y z : ι → ℝ}
    (hx : x = 0 ∨ x ∈ openPosOrthant ι) (hy : y = 0 ∨ y ∈ openPosOrthant ι)
    (hz : z = 0 ∨ z ∈ openPosOrthant ι) :
    coneG₀ G x y + coneG₀ G (x + y) z = coneG₀ G x (y + z) + coneG₀ G y z := by
  rcases hx with rfl | hx'
  · rw [coneG₀_zl, zero_add, zero_add, coneG₀_zl, zero_add]
  · rcases hy with rfl | hy'
    · rw [coneG₀_zr, zero_add, add_zero, zero_add, coneG₀_zl, add_zero]
    · rcases hz with rfl | hz'
      · rw [coneG₀_zr, add_zero, add_zero, coneG₀_zr, add_zero]
      · have hxy' := add_mem_openPosOrthant hx' hy'
        have hyz' := add_mem_openPosOrthant hy' hz'
        rw [coneG₀_pos G hx' hy', coneG₀_pos G hxy' hz',
          coneG₀_pos G hx' hyz', coneG₀_pos G hy' hz']
        exact hG.2 hx' hy' hz'

private lemma cone_mem_add {ι : Type*} {x y : ι → ℝ}
    (hx : x = 0 ∨ x ∈ openPosOrthant ι) (hy : y = 0 ∨ y ∈ openPosOrthant ι) :
    x + y = 0 ∨ x + y ∈ openPosOrthant ι := by
  rcases hx with rfl | hx'
  · simpa only [zero_add] using hy
  · rcases hy with rfl | hy'
    · simpa only [add_zero] using Or.inr hx'
    · exact Or.inr (add_mem_openPosOrthant hx' hy')

/-- Every symmetric 2-cocycle `G` on `Real.openPosOrthant ι` is the Cauchy difference
`φ u + φ v - φ (u + v)` of a function `φ : (ι → ℝ) → ℝ`. -/
theorem exists_cauchyDiff_of_isSymmetricCocycleOn_openPosOrthant {ι : Type*}
    {G : (ι → ℝ) → (ι → ℝ) → ℝ} (hG : IsSymmetricCocycleOn (openPosOrthant ι) G) :
    ∃ φ : (ι → ℝ) → ℝ, ∀ u ∈ openPosOrthant ι, ∀ v ∈ openPosOrthant ι,
      G u v = φ u + φ v - φ (u + v) := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · refine ⟨fun _ ↦ G 0 0, fun u _ v _ ↦ ?_⟩
    have hu : u = 0 := funext fun i ↦ hEmpty.elim i
    have hv : v = 0 := funext fun i ↦ hEmpty.elim i
    rw [hu, hv, zero_add]
    ring
  · let instZero : Zero (ConeAddExt ι) := ⟨⟨0, Or.inl rfl, 0⟩⟩
    let instAdd : Add (ConeAddExt ι) :=
      ⟨fun a b ↦ ⟨a.vec + b.vec, cone_mem_add a.mem b.mem, a.val + b.val + coneG₀ G a.vec b.vec⟩⟩
    let instACM : AddCommMonoid (ConeAddExt ι) :=
      { add_assoc := fun a b c ↦ coneAddExt_ext (add_assoc a.vec b.vec c.vec) (by
          have ha := coneG₀_assoc hG a.mem b.mem c.mem
          change a.val + b.val + coneG₀ G a.vec b.vec + c.val +
              coneG₀ G (a.vec + b.vec) c.vec =
            a.val + (b.val + c.val + coneG₀ G b.vec c.vec) + coneG₀ G a.vec (b.vec + c.vec)
          linarith)
        zero_add := fun a ↦ coneAddExt_ext (zero_add a.vec) (by
          change 0 + a.val + coneG₀ G 0 a.vec = a.val
          rw [coneG₀_zl, zero_add, add_zero])
        add_zero := fun a ↦ coneAddExt_ext (add_zero a.vec) (by
          change a.val + 0 + coneG₀ G a.vec 0 = a.val
          rw [coneG₀_zr, add_zero, add_zero])
        nsmul := nsmulRec
        nsmul_zero := fun _ ↦ rfl
        nsmul_succ := fun _ _ ↦ rfl
        add_comm := fun a b ↦ coneAddExt_ext (add_comm a.vec b.vec) (by
          have hc := coneG₀_comm hG a.mem b.mem
          change a.val + b.val + coneG₀ G a.vec b.vec = b.val + a.val + coneG₀ G b.vec a.vec
          linarith) }
    let instCancel : IsCancelAdd (ConeAddExt ι) :=
      { add_left_cancel := fun a b c h ↦ by
          have hvec := add_left_cancel (congrArg ConeAddExt.vec h)
          have hr : a.val + b.val + coneG₀ G a.vec b.vec =
              a.val + c.val + coneG₀ G a.vec c.vec := congrArg ConeAddExt.val h
          rw [hvec] at hr
          exact coneAddExt_ext hvec (by linarith)
        add_right_cancel := fun a b c h ↦ by
          dsimp only at h
          rw [add_comm b a, add_comm c a] at h
          have hvec := add_left_cancel (congrArg ConeAddExt.vec h)
          have hr : a.val + b.val + coneG₀ G a.vec b.vec =
              a.val + c.val + coneG₀ G a.vec c.vec := congrArg ConeAddExt.val h
          rw [hvec] at hr
          exact coneAddExt_ext hvec (by linarith) }
    let j : ℝ →+ Algebra.GrothendieckAddGroup (ConeAddExt ι) :=
      { toFun := fun r ↦ Algebra.GrothendieckAddGroup.of ⟨0, Or.inl rfl, r⟩
        map_zero' := map_zero Algebra.GrothendieckAddGroup.of
        map_add' := fun r₁ r₂ ↦ by
          rw [← map_add (Algebra.GrothendieckAddGroup.of (M := ConeAddExt ι))]
          congr 1; refine coneAddExt_ext (add_zero 0).symm ?_
          change r₁ + r₂ = r₁ + r₂ + coneG₀ G 0 0; rw [coneG₀_zl, add_zero] }
    have hj_inj : Function.Injective j := fun r₁ r₂ h ↦
      congrArg ConeAddExt.val (Algebra.GrothendieckAddGroup.of_injective h)
    obtain ⟨σ, hσ⟩ := (Module.Baer.of_isDivisibleBy ℝ).extension_property_addMonoidHom
      j hj_inj (AddMonoidHom.id ℝ)
    let φ : (ι → ℝ) → ℝ := fun x ↦
      if hx : x ∈ openPosOrthant ι then
        σ (Algebra.GrothendieckAddGroup.of ⟨x, Or.inr hx, 0⟩)
      else 0
    refine ⟨φ, fun u hu v hv ↦ ?_⟩
    have huv : u + v ∈ openPosOrthant ι := add_mem_openPosOrthant hu hv
    have hsum : (⟨u, Or.inr hu, 0⟩ : ConeAddExt ι) + ⟨v, Or.inr hv, 0⟩ =
        ⟨u + v, Or.inr huv, 0⟩ + ⟨0, Or.inl rfl, G u v⟩ := by
      refine coneAddExt_ext (add_zero (u + v)).symm ?_
      change 0 + 0 + coneG₀ G u v = 0 + G u v + coneG₀ G (u + v) 0
      rw [coneG₀_pos G hu hv, coneG₀_zr]; ring
    have hσsum := congrArg (fun x ↦ σ (Algebra.GrothendieckAddGroup.of x)) hsum
    rw [map_add, map_add, map_add, map_add] at hσsum
    have hσG : σ (Algebra.GrothendieckAddGroup.of ⟨0, Or.inl rfl, G u v⟩) = G u v :=
      DFunLike.congr_fun hσ (G u v)
    have hφu : φ u = σ (Algebra.GrothendieckAddGroup.of ⟨u, Or.inr hu, 0⟩) := by
      dsimp only [φ]; split_ifs; rfl
    have hφv : φ v = σ (Algebra.GrothendieckAddGroup.of ⟨v, Or.inr hv, 0⟩) := by
      dsimp only [φ]; split_ifs; rfl
    have hφuv : φ (u + v) = σ (Algebra.GrothendieckAddGroup.of ⟨u + v, Or.inr huv, 0⟩) := by
      dsimp only [φ]; split_ifs; rfl
    linarith

end SymmetricCocycles

section OneDimJKT

private instance instFormallySmoothRatReal : Algebra.FormallySmooth ℚ ℝ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hchar : CharZero (IntermediateField.adjoin ℚ (Set.range ((↑) : s → ℝ))) :=
    charZero_of_injective_algebraMap
      (algebraMap ℚ (IntermediateField.adjoin ℚ (Set.range ((↑) : s → ℝ)))).injective
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin ℚ (Set.range ((↑) : s → ℝ))) ℝ :=
    have : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ((↑) : s → ℝ))) ℝ :=
      hs.isAlgebraic_field
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1

private class IsDerivCocycle (Δ : ℝ → ℝ → ℝ) : Prop where
  symm : ∀ x y : ℝ, Δ x y = Δ y x
  add_left : ∀ x y z : ℝ, Δ (x + y) z = Δ x z + Δ y z
  one_left : ∀ y : ℝ, Δ 1 y = 0
  cocycle : ∀ x y z : ℝ, z * Δ x y + Δ (x * y) z = x * Δ y z + Δ x (y * z)

private lemma isDerivCocycle_add_right {Δ : ℝ → ℝ → ℝ} [IsDerivCocycle Δ] (x y z : ℝ) :
    Δ x (y + z) = Δ x y + Δ x z := by
  rw [IsDerivCocycle.symm (Δ := Δ) x (y + z), IsDerivCocycle.add_left (Δ := Δ),
    IsDerivCocycle.symm (Δ := Δ) y x, IsDerivCocycle.symm (Δ := Δ) z x]

private lemma isDerivCocycle_zero_left {Δ : ℝ → ℝ → ℝ} [IsDerivCocycle Δ] (y : ℝ) :
    Δ 0 y = 0 := by
  have h := IsDerivCocycle.add_left (Δ := Δ) 0 0 y
  rw [zero_add] at h; linarith

private lemma isDerivCocycle_zero_right {Δ : ℝ → ℝ → ℝ} [IsDerivCocycle Δ] (x : ℝ) :
    Δ x 0 = 0 := by
  rw [IsDerivCocycle.symm (Δ := Δ) x 0]; exact isDerivCocycle_zero_left x

private lemma isDerivCocycle_rat_left {Δ : ℝ → ℝ → ℝ} [IsDerivCocycle Δ] (q : ℚ) (y : ℝ) :
    Δ (q : ℝ) y = 0 := by
  let φ : ℝ →+ ℝ :=
    { toFun := fun x ↦ Δ x y
      map_zero' := isDerivCocycle_zero_left y
      map_add' := fun a b ↦ IsDerivCocycle.add_left a b y }
  have hnat : ∀ n : ℕ, φ (n : ℝ) = n * φ 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [map_add, ih]; ring
  have hint : ∀ z : ℤ, φ (z : ℝ) = z * φ 1 := fun z ↦ by
    rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · exact_mod_cast hnat n
    · have h0 : φ (-(n : ℝ)) + φ (n : ℝ) = 0 := by
        rw [← map_add, neg_add_cancel, map_zero]
      push_cast
      linarith [hnat n]
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
  have hqden : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by exact_mod_cast Rat.mul_den_eq_num q
  have hq : (q.den : ℝ) * φ (q : ℝ) = φ (q.num : ℝ) := by
    have hmul : φ ((q.den : ℕ) • (q : ℝ)) = q.den • φ (q : ℝ) := map_nsmul φ q.den (q : ℝ)
    rw [nsmul_eq_mul, nsmul_eq_mul, mul_comm (q.den : ℝ) (q : ℝ), hqden] at hmul
    exact hmul.symm
  rw [hint q.num] at hq
  have h1 : φ 1 = 0 := IsDerivCocycle.one_left y
  rw [h1, mul_zero] at hq
  exact mul_eq_zero.mp hq |>.resolve_left hden

private structure TwistedRing (Δ : ℝ → ℝ → ℝ) where
  fst : ℝ
  snd : ℝ

private lemma twistedRing_ext {Δ : ℝ → ℝ → ℝ} {p q : TwistedRing Δ}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := by
  cases p; cases q; cases h1; cases h2; rfl

private instance instZeroTwistedRing (Δ : ℝ → ℝ → ℝ) : Zero (TwistedRing Δ) := ⟨⟨0, 0⟩⟩

private instance instOneTwistedRing (Δ : ℝ → ℝ → ℝ) : One (TwistedRing Δ) := ⟨⟨1, 0⟩⟩

private instance instAddTwistedRing (Δ : ℝ → ℝ → ℝ) : Add (TwistedRing Δ) :=
  ⟨fun p q ↦ ⟨p.fst + q.fst, p.snd + q.snd⟩⟩

private instance instNegTwistedRing (Δ : ℝ → ℝ → ℝ) : Neg (TwistedRing Δ) :=
  ⟨fun p ↦ ⟨-p.fst, -p.snd⟩⟩

private instance instMulTwistedRing (Δ : ℝ → ℝ → ℝ) : Mul (TwistedRing Δ) :=
  ⟨fun p q ↦ ⟨p.fst * q.fst, p.fst * q.snd + q.fst * p.snd + Δ p.fst q.fst⟩⟩

private instance instCommRingTwistedRing (Δ : ℝ → ℝ → ℝ) [IsDerivCocycle Δ] :
    CommRing (TwistedRing Δ) where
  add_assoc p q r := twistedRing_ext (add_assoc p.fst q.fst r.fst)
    (add_assoc p.snd q.snd r.snd)
  zero_add p := twistedRing_ext (zero_add p.fst) (zero_add p.snd)
  add_zero p := twistedRing_ext (add_zero p.fst) (add_zero p.snd)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel p := twistedRing_ext (neg_add_cancel p.fst) (neg_add_cancel p.snd)
  add_comm p q := twistedRing_ext (add_comm p.fst q.fst) (add_comm p.snd q.snd)
  left_distrib p q r := twistedRing_ext (left_distrib p.fst q.fst r.fst) (by
    change p.fst * (q.snd + r.snd) + (q.fst + r.fst) * p.snd + Δ p.fst (q.fst + r.fst) =
      (p.fst * q.snd + q.fst * p.snd + Δ p.fst q.fst) +
        (p.fst * r.snd + r.fst * p.snd + Δ p.fst r.fst)
    rw [isDerivCocycle_add_right (Δ := Δ)]; ring)
  right_distrib p q r := twistedRing_ext (right_distrib p.fst q.fst r.fst) (by
    change (p.fst + q.fst) * r.snd + r.fst * (p.snd + q.snd) + Δ (p.fst + q.fst) r.fst =
      (p.fst * r.snd + r.fst * p.snd + Δ p.fst r.fst) +
        (q.fst * r.snd + r.fst * q.snd + Δ q.fst r.fst)
    rw [IsDerivCocycle.add_left (Δ := Δ)]; ring)
  zero_mul p := twistedRing_ext (zero_mul p.fst) (by
    change 0 * p.snd + p.fst * 0 + Δ 0 p.fst = 0
    rw [isDerivCocycle_zero_left (Δ := Δ)]; ring)
  mul_zero p := twistedRing_ext (mul_zero p.fst) (by
    change p.fst * 0 + 0 * p.snd + Δ p.fst 0 = 0
    rw [isDerivCocycle_zero_right (Δ := Δ)]; ring)
  mul_assoc p q r := twistedRing_ext (mul_assoc p.fst q.fst r.fst) (by
    change p.fst * q.fst * r.snd + r.fst * (p.fst * q.snd + q.fst * p.snd + Δ p.fst q.fst) +
        Δ (p.fst * q.fst) r.fst =
      p.fst * (q.fst * r.snd + r.fst * q.snd + Δ q.fst r.fst) + q.fst * r.fst * p.snd +
        Δ p.fst (q.fst * r.fst)
    have hc := IsDerivCocycle.cocycle (Δ := Δ) p.fst q.fst r.fst; linarith)
  one_mul p := twistedRing_ext (one_mul p.fst) (by
    change 1 * p.snd + p.fst * 0 + Δ 1 p.fst = p.snd
    rw [IsDerivCocycle.one_left (Δ := Δ)]; ring)
  mul_one p := twistedRing_ext (mul_one p.fst) (by
    change p.fst * 0 + 1 * p.snd + Δ p.fst 1 = p.snd
    rw [IsDerivCocycle.symm (Δ := Δ), IsDerivCocycle.one_left (Δ := Δ)]; ring)
  mul_comm p q := twistedRing_ext (mul_comm p.fst q.fst) (by
    change p.fst * q.snd + q.fst * p.snd + Δ p.fst q.fst =
      q.fst * p.snd + p.fst * q.snd + Δ q.fst p.fst
    rw [IsDerivCocycle.symm (Δ := Δ)]; ring)

private def twistedAlgebraMap (Δ : ℝ → ℝ → ℝ) [IsDerivCocycle Δ] :
    ℚ →+* TwistedRing Δ where
  toFun q := ⟨(q : ℝ), 0⟩
  map_one' := twistedRing_ext Rat.cast_one rfl
  map_mul' q₁ q₂ := twistedRing_ext (Rat.cast_mul q₁ q₂) (by
    change (0 : ℝ) = (q₁ : ℝ) * 0 + (q₂ : ℝ) * 0 + Δ (q₁ : ℝ) (q₂ : ℝ)
    rw [isDerivCocycle_rat_left (Δ := Δ)]
    ring)
  map_zero' := twistedRing_ext Rat.cast_zero rfl
  map_add' q₁ q₂ := twistedRing_ext (Rat.cast_add q₁ q₂) (add_zero 0).symm

private instance instAlgebraRatTwistedRing (Δ : ℝ → ℝ → ℝ) [IsDerivCocycle Δ] :
    Algebra ℚ (TwistedRing Δ) :=
  (twistedAlgebraMap Δ).toAlgebra

private lemma exists_addMonoidHom_coboundary_of_isDerivCocycle {Δ : ℝ → ℝ → ℝ}
    [IsDerivCocycle Δ] :
    ∃ a : ℝ →+ ℝ, ∀ x y : ℝ, Δ x y = a (x * y) - x * a y - y * a x := by
  let I : Ideal (TwistedRing Δ) :=
    { carrier := {p | p.fst = 0}
      zero_mem' := rfl
      add_mem' := fun {p q} hp hq ↦ by
        change p.fst + q.fst = 0
        rw [Set.mem_ofPred_eq] at hp hq
        rw [hp, hq, add_zero]
      smul_mem' := fun c {p} hp ↦ by
        change c.fst * p.fst = 0
        rw [Set.mem_ofPred_eq] at hp
        rw [hp, mul_zero] }
  have hI2 : I ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    intro p hp q hq
    rw [Ideal.mem_bot]
    change p.fst = 0 at hp
    change q.fst = 0 at hq
    refine twistedRing_ext (by change p.fst * q.fst = 0; rw [hp, zero_mul]) (by
      change p.fst * q.snd + q.fst * p.snd + Δ p.fst q.fst = 0
      rw [hp, hq, isDerivCocycle_zero_left (Δ := Δ)]
      ring)
  have hnil : IsNilpotent I := ⟨2, hI2⟩
  let g : ℝ →ₐ[ℚ] TwistedRing Δ ⧸ I :=
    { toFun := fun x ↦ Ideal.Quotient.mk I ⟨x, 0⟩
      map_one' := rfl
      map_mul' := fun x y ↦ by
        rw [← map_mul, Ideal.Quotient.eq]
        change (⟨x * y, 0⟩ - ⟨x, 0⟩ * ⟨y, 0⟩ : TwistedRing Δ).fst = 0
        change x * y - x * y = 0; ring
      map_zero' := rfl
      map_add' := fun x y ↦ by
        rw [← map_add, Ideal.Quotient.eq]
        change (⟨x + y, 0⟩ - (⟨x, 0⟩ + ⟨y, 0⟩) : TwistedRing Δ).fst = 0
        change x + y - (x + y) = 0; ring
      commutes' := fun q ↦ rfl }
  obtain ⟨s, hs⟩ := Algebra.FormallySmooth.exists_lift I hnil g
  have hfst : ∀ x : ℝ, (s x).fst = x := fun x ↦ by
    have hq := DFunLike.congr_fun hs x
    change Ideal.Quotient.mk I (s x) = Ideal.Quotient.mk I ⟨x, 0⟩ at hq
    rw [Ideal.Quotient.eq] at hq
    change (s x).fst - x = 0 at hq
    linarith
  let a : ℝ →+ ℝ :=
    { toFun := fun x ↦ (s x).snd
      map_zero' := congrArg TwistedRing.snd (map_zero s)
      map_add' := fun x y ↦ congrArg TwistedRing.snd (map_add s x y) }
  refine ⟨a, fun x y ↦ ?_⟩
  have hms := congrArg TwistedRing.snd (map_mul s x y)
  change a (x * y) = (s x).fst * (s y).snd + (s y).fst * (s x).snd +
    Δ (s x).fst (s y).fst at hms
  rw [hfst x, hfst y] at hms
  change a (x * y) = x * a y + y * a x + Δ x y at hms
  linarith

private lemma odd_ext_cauchyDiff_homog {f : ℝ → ℝ}
    (hf : ∀ ⦃t x y : ℝ⦄, 0 < t → 0 < x → 0 < y →
      f (t * x + t * y) - f (t * x) - f (t * y) = t * (f (x + y) - f x - f y))
    (hf0 : f 0 = 0) (hf_neg : ∀ x : ℝ, f (-x) = -f x) (t x y : ℝ) :
    f (t * x + t * y) - f (t * x) - f (t * y) = t * (f (x + y) - f x - f y) := by
  let C : ℝ → ℝ → ℝ := fun a b ↦ f (a + b) - f a - f b
  have hC_neg : ∀ a b : ℝ, C (-a) (-b) = -C a b := fun a b ↦ by
    dsimp only [C]; rw [← neg_add, hf_neg (a + b), hf_neg a, hf_neg b]; ring
  have hC_comm : ∀ a b : ℝ, C a b = C b a := fun a b ↦ by
    dsimp only [C]; rw [add_comm]; ring
  have hC_zl : ∀ b : ℝ, C 0 b = 0 := fun b ↦ by
    dsimp only [C]; rw [zero_add, hf0]; ring
  have hC_zr : ∀ a : ℝ, C a 0 = 0 := fun a ↦ by rw [hC_comm, hC_zl]
  have hC_neg_add : ∀ a b : ℝ, C a b = -C (a + b) (-b) := fun a b ↦ by
    dsimp only [C]; rw [add_neg_cancel_right, hf_neg b]; ring
  have hC_pos_add : ∀ {t a b : ℝ}, 0 < t → 0 < a + b → C (t * a) (t * b) = t * C a b := by
    intro t a b ht hab
    rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
    · rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
      · linarith
      · rw [mul_zero, hC_zr, hC_zr, mul_zero]
      · rw [hC_comm (t * a) (t * b), hC_comm a b,
          hC_neg_add (t * b) (t * a), hC_neg_add b a]
        have h1 : t * b + t * a = t * (b + a) := by ring
        have h2 : -(t * a) = t * (-a) := by ring
        dsimp only [C] at *
        rw [h1, h2, hf ht (by linarith) (by linarith)]; ring
    · rw [mul_zero, hC_zl, hC_zl, mul_zero]
    · rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
      · rw [hC_neg_add (t * a) (t * b), hC_neg_add a b]
        have h1 : t * a + t * b = t * (a + b) := by ring
        have h2 : -(t * b) = t * (-b) := by ring
        dsimp only [C] at *
        rw [h1, h2, hf ht hab (by linarith)]; ring
      · rw [mul_zero, hC_zr, hC_zr, mul_zero]
      · exact hf ht ha_pos hb_pos
  have hC_pos : ∀ {t a b : ℝ}, 0 < t → C (t * a) (t * b) = t * C a b := by
    intro t a b ht
    rcases lt_trichotomy (a + b) 0 with hneg | hzero | hpos
    · have h1 := hC_pos_add ht (show 0 < (-a) + (-b) by linarith)
      rw [show t * (-a) = -(t * a) by ring, show t * (-b) = -(t * b) by ring,
        hC_neg, hC_neg] at h1
      linarith
    · have hb : b = -a := by linarith
      subst hb
      dsimp only [C]
      rw [show t * a + t * (-a) = 0 by ring, show a + -a = 0 by ring,
        show t * (-a) = -(t * a) by ring, hf0, hf_neg, hf_neg]; ring
    · exact hC_pos_add ht hpos
  change C (t * x) (t * y) = t * C x y
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have h1 := hC_pos (show 0 < -t by linarith) (a := x) (b := y)
    rw [show (-t) * x = -(t * x) by ring, show (-t) * y = -(t * y) by ring, hC_neg] at h1
    linarith
  · rw [zero_mul, zero_mul, hC_zl, zero_mul]
  · exact hC_pos ht_pos

/-- **1D Jessen–Karpf–Thorup Theorem**: if `g : ℝ → ℝ` has a Cauchy difference on `(0, ∞)` that
is positively homogeneous of degree `1`, then there exist `l : ℝ → ℝ` satisfying
`l (x * y) = l x + l y` for all `0 < x, y` and an additive homomorphism `a : ℝ →+ ℝ` such that
`g x = x * l x + a x` for all `x > 0`. -/
theorem exists_log_addMonoidHom_of_cauchyDiff_homog {g : ℝ → ℝ}
    (hg : ∀ ⦃t x y : ℝ⦄, 0 < t → 0 < x → 0 < y →
      g (t * x + t * y) - g (t * x) - g (t * y) = t * (g (x + y) - g x - g y)) :
    ∃ (l : ℝ → ℝ) (a : ℝ →+ ℝ),
      (∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → l (x * y) = l x + l y) ∧
      ∀ x : ℝ, 0 < x → g x = x * l x + a x := by
  let g₀ : ℝ → ℝ := fun x ↦ g x - g 1 * x
  have hg₀_homog : ∀ ⦃t x y : ℝ⦄, 0 < t → 0 < x → 0 < y →
      g₀ (t * x + t * y) - g₀ (t * x) - g₀ (t * y) = t * (g₀ (x + y) - g₀ x - g₀ y) := by
    intro t x y ht hx hy
    have h := hg ht hx hy
    dsimp only [g₀]; linarith
  have hg₀_one : g₀ 1 = 0 := by dsimp only [g₀]; ring
  let f : ℝ → ℝ := fun x ↦ if 0 < x then g₀ x else if x < 0 then -g₀ (-x) else 0
  have hf_pos : ∀ {x : ℝ}, 0 < x → f x = g₀ x := fun {x} hx ↦ by
    dsimp only [f]; split_ifs; rfl
  have hf_lt : ∀ {x : ℝ}, x < 0 → f x = -g₀ (-x) := fun {x} hx ↦ by
    dsimp only [f]; split_ifs <;> first | rfl | linarith
  have hf0 : f 0 = 0 := by dsimp only [f]; split_ifs <;> linarith
  have hf_neg : ∀ x : ℝ, f (-x) = -f x := fun x ↦ by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [hf_lt hx, hf_pos (neg_pos.mpr hx), neg_neg]
    · rw [neg_zero, hf0, neg_zero]
    · rw [hf_lt (neg_neg_of_pos hx), hf_pos hx, neg_neg]
  have hf_homog : ∀ t x y : ℝ,
      f (t * x + t * y) - f (t * x) - f (t * y) = t * (f (x + y) - f x - f y) :=
    odd_ext_cauchyDiff_homog (fun t x y ht hx hy ↦ by
      rw [hf_pos (add_pos (mul_pos ht hx) (mul_pos ht hy)), hf_pos (mul_pos ht hx),
        hf_pos (mul_pos ht hy), hf_pos (add_pos hx hy), hf_pos hx, hf_pos hy]
      exact hg₀_homog ht hx hy) hf0 hf_neg
  let Δ : ℝ → ℝ → ℝ := fun x y ↦ f (x * y) - x * f y - y * f x
  have hΔ : IsDerivCocycle Δ :=
    { symm := fun x y ↦ by dsimp only [Δ]; rw [mul_comm x y]; ring
      add_left := fun x y z ↦ by
        dsimp only [Δ]
        have h1 := hf_homog z x y
        rw [mul_comm z x, mul_comm z y] at h1
        rw [add_mul]; linarith
      one_left := fun y ↦ by
        dsimp only [Δ]; rw [one_mul, hf_pos zero_lt_one, hg₀_one]; ring
      cocycle := fun x y z ↦ by dsimp only [Δ]; rw [mul_assoc]; ring }
  obtain ⟨a₀, ha₀⟩ := exists_addMonoidHom_coboundary_of_isDerivCocycle (Δ := Δ)
  let l : ℝ → ℝ := fun x ↦ (f x - a₀ x) / x
  let a : ℝ →+ ℝ :=
    { toFun := fun x ↦ a₀ x + g 1 * x
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [map_add]; ring }
  refine ⟨l, a, fun x y hx hy ↦ ?_, fun x hx ↦ ?_⟩
  · have hxy := ha₀ x y; dsimp only [Δ] at hxy
    have hmul : (f (x * y) - a₀ (x * y)) = x * (f y - a₀ y) + y * (f x - a₀ x) := by linarith
    dsimp only [l]; have hx0 := hx.ne'; have hy0 := hy.ne'
    rw [hmul]; field_simp [hx0, hy0]; ring
  · have hx0 := hx.ne'
    dsimp only [l, a, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hf_pos hx]; dsimp only [g₀]; field_simp [hx0]; ring

end OneDimJKT

section VectorJKT

private noncomputable def posShiftVec {ι : Type*} (v : ι → ℝ) : ι → ℝ :=
  fun i ↦ max 0 (-v i) + 1

private lemma posShiftVec_mem {ι : Type*} (v : ι → ℝ) : posShiftVec v ∈ openPosOrthant ι :=
  fun i ↦ by dsimp only [posShiftVec]; linarith [le_max_left (0 : ℝ) (-v i)]

private lemma add_posShiftVec_mem {ι : Type*} (v : ι → ℝ) :
    v + posShiftVec v ∈ openPosOrthant ι :=
  fun i ↦ by
    change 0 < v i + (max 0 (-v i) + 1)
    linarith [le_max_right (0 : ℝ) (-v i)]

private noncomputable def addExtOfOpenPosOrthant {ι : Type*} (F : (ι → ℝ) → ℝ)
    (hF : ∀ ⦃u v : ι → ℝ⦄, u ∈ openPosOrthant ι → v ∈ openPosOrthant ι →
      F (u + v) = F u + F v) :
    (ι → ℝ) →+ ℝ where
  toFun v := F (v + posShiftVec v) - F (posShiftVec v)
  map_zero' := by rw [zero_add, sub_self]
  map_add' u v := by
    have hwell : ∀ w c : ι → ℝ, c ∈ openPosOrthant ι → w + c ∈ openPosOrthant ι →
        F (w + posShiftVec w) - F (posShiftVec w) = F (w + c) - F c := by
      intro w c hc hwc
      have h1 := hF (add_posShiftVec_mem w) hc
      have h2 := hF hwc (posShiftVec_mem w)
      rw [show w + posShiftVec w + c = w + c + posShiftVec w by ring] at h1
      linarith
    have hsum : u + v + (posShiftVec u + posShiftVec v) ∈ openPosOrthant ι := by
      rw [show u + v + (posShiftVec u + posShiftVec v) =
        (u + posShiftVec u) + (v + posShiftVec v) by ring]
      exact add_mem_openPosOrthant (add_posShiftVec_mem u) (add_posShiftVec_mem v)
    rw [hwell (u + v) (posShiftVec u + posShiftVec v)
        (add_mem_openPosOrthant (posShiftVec_mem u) (posShiftVec_mem v)) hsum,
      show u + v + (posShiftVec u + posShiftVec v) =
        (u + posShiftVec u) + (v + posShiftVec v) by ring,
      hF (add_posShiftVec_mem u) (add_posShiftVec_mem v),
      hF (posShiftVec_mem u) (posShiftVec_mem v)]
    ring

private lemma addExtOfOpenPosOrthant_apply_mem {ι : Type*} {F : (ι → ℝ) → ℝ}
    (hF : ∀ ⦃u v : ι → ℝ⦄, u ∈ openPosOrthant ι → v ∈ openPosOrthant ι →
      F (u + v) = F u + F v)
    {u : ι → ℝ} (hu : u ∈ openPosOrthant ι) :
    addExtOfOpenPosOrthant F hF u = F u := by
  have h1 : F (u + posShiftVec u) = F u + F (posShiftVec u) :=
    hF hu (posShiftVec_mem u)
  change F (u + posShiftVec u) - F (posShiftVec u) = F u
  linarith

private lemma eqOn_of_eqOn_openPosOrthant {ι : Type*} (f g : (ι → ℝ) →+ ℝ)
    (h : ∀ x ∈ openPosOrthant ι, f x = g x) (v : ι → ℝ) : f v = g v := by
  have h1 := h (v + posShiftVec v) (add_posShiftVec_mem v)
  have h2 := h (posShiftVec v) (posShiftVec_mem v)
  rw [map_add, map_add] at h1
  linarith

private lemma proj_cocycle_scale_add {ι : Type*} (i₀ : ι) {G : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hHom : ∀ ⦃t u v : ι → ℝ⦄, t ∈ openPosOrthant ι → u ∈ openPosOrthant ι →
      v ∈ openPosOrthant ι → G (t * u) (t * v) = t i₀ * G u v)
    {ψ : (ι → ℝ) → ℝ}
    (hψ : ∀ u ∈ openPosOrthant ι, ∀ v ∈ openPosOrthant ι, G u v = ψ u + ψ v - ψ (u + v))
    {t : ι → ℝ} (ht : t ∈ openPosOrthant ι) ⦃u v : ι → ℝ⦄
    (hu : u ∈ openPosOrthant ι) (hv : v ∈ openPosOrthant ι) :
    ψ (t * (u + v)) - t i₀ * ψ (u + v) =
      (ψ (t * u) - t i₀ * ψ u) + (ψ (t * v) - t i₀ * ψ v) := by
  have h1 := hψ (t * u) (mul_mem_openPosOrthant ht hu) (t * v) (mul_mem_openPosOrthant ht hv)
  have h2 := hψ u hu v hv
  have h3 := hHom ht hu hv
  rw [h1, h2] at h3
  rw [mul_add]
  linarith

private lemma addExt_scale_cocycle {ι : Type*} (i₀ : ι) {ψ : (ι → ℝ) → ℝ}
    (B : ∀ t : ι → ℝ, t ∈ openPosOrthant ι → (ι → ℝ) →+ ℝ)
    (hB : ∀ (t : ι → ℝ) (ht : t ∈ openPosOrthant ι) (x : ι → ℝ), x ∈ openPosOrthant ι →
      B t ht x = ψ (t * x) - t i₀ * ψ x)
    {s t : ι → ℝ} (hs : s ∈ openPosOrthant ι) (ht : t ∈ openPosOrthant ι) (x : ι → ℝ) :
    B s hs (t * x) + s i₀ * B t ht x = B t ht (s * x) + t i₀ * B s hs x := by
  let f₁ : (ι → ℝ) →+ ℝ :=
    { toFun := fun y ↦ B s hs (t * y) + s i₀ * B t ht y
      map_zero' := by simp [mul_zero]
      map_add' := fun y z ↦ by simp only [mul_add, map_add]; ring }
  let f₂ : (ι → ℝ) →+ ℝ :=
    { toFun := fun y ↦ B t ht (s * y) + t i₀ * B s hs y
      map_zero' := by simp [mul_zero]
      map_add' := fun y z ↦ by simp only [mul_add, map_add]; ring }
  refine eqOn_of_eqOn_openPosOrthant f₁ f₂ (fun y hy ↦ ?_) x
  dsimp only [f₁, f₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [hB s hs (t * y) (mul_mem_openPosOrthant ht hy), hB t ht y hy,
    hB t ht (s * y) (mul_mem_openPosOrthant hs hy), hB s hs y hy,
    ← mul_assoc s t y, ← mul_assoc t s y, mul_comm s t]
  ring

private lemma eq_single_add_sum_erase {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (x : ι → ℝ) :
    x = Pi.single (M := fun _ ↦ ℝ) i₀ (x i₀) +
      ∑ j ∈ Finset.univ.erase i₀, Pi.single (M := fun _ ↦ ℝ) j (x j) := by
  ext k
  rw [Pi.add_apply, Finset.sum_apply, Finset.add_sum_erase Finset.univ
    (fun j ↦ Pi.single (M := fun _ ↦ ℝ) j (x j) k) (Finset.mem_univ i₀)]
  symm
  rw [Finset.sum_eq_single k]
  · exact Pi.single_eq_same (M := fun _ ↦ ℝ) k (x k)
  · intro j _ hjk; exact Pi.single_eq_of_ne (M := fun _ ↦ ℝ) hjk.symm (x j)
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma tUnit_mul_single_eq {ι : Type*} [DecidableEq ι] (j : ι) (r : ℝ) :
    Function.update (1 : ι → ℝ) j 2 * Pi.single (M := fun _ ↦ ℝ) j r =
      Pi.single (M := fun _ ↦ ℝ) j r + Pi.single (M := fun _ ↦ ℝ) j r := by
  rw [← Pi.single_add, ← two_mul]
  ext k; by_cases hkj : k = j <;> simp [hkj]

/-- Converse to the **Vector Jessen–Karpf–Thorup Theorem**: for any `i₀ : ι` and any
`l : (ι → ℝ) → ℝ` logarithmic on `Real.openPosOrthant ι`, the function
`(u, v) ↦ u i₀ * l u + v i₀ * l v - (u i₀ + v i₀) * l (u + v)` is a symmetric 2-cocycle on
`Real.openPosOrthant ι` satisfying the coordinate-`i₀` homogeneity
`G (t * u) (t * v) = t i₀ * G u v`. -/
theorem isSymmetricCocycleOn_proj_of_isLogarithmicOn {ι : Type*} (i₀ : ι)
    {l : (ι → ℝ) → ℝ} (hl : IsLogarithmicOn (openPosOrthant ι) l) :
    IsSymmetricCocycleOn (openPosOrthant ι)
        (fun u v ↦ u i₀ * l u + v i₀ * l v - (u i₀ + v i₀) * l (u + v)) ∧
      ∀ ⦃t u v : ι → ℝ⦄, t ∈ openPosOrthant ι → u ∈ openPosOrthant ι →
        v ∈ openPosOrthant ι →
        (t * u) i₀ * l (t * u) + (t * v) i₀ * l (t * v) -
            ((t * u) i₀ + (t * v) i₀) * l (t * u + t * v) =
          t i₀ * (u i₀ * l u + v i₀ * l v - (u i₀ + v i₀) * l (u + v)) := by
  refine ⟨?_, fun t u v ht hu hv ↦ ?_⟩
  · have hc := isSymmetricCocycleOn_cauchyDiff (openPosOrthant ι) (fun x ↦ x i₀ * l x)
    simpa only [Pi.add_apply] using hc
  · have hm := isLogarithmicOn_openPosOrthant_iff.mp hl
    have huv := add_mem_openPosOrthant hu hv
    rw [← mul_add t u v, hm ht hu, hm ht hv, hm ht huv]
    simp only [Pi.mul_apply]
    ring

/-- **Vector Jessen–Karpf–Thorup Theorem**: for finite `ι` and `i₀ : ι`, if
`G : (ι → ℝ) → (ι → ℝ) → ℝ` is a symmetric 2-cocycle on `Real.openPosOrthant ι` satisfying
`G (t * u) (t * v) = t i₀ * G u v` for all `t, u, v ∈ Real.openPosOrthant ι`, then there exists
`l : (ι → ℝ) → ℝ` logarithmic on `Real.openPosOrthant ι` such that
`G u v = u i₀ * l u + v i₀ * l v - (u i₀ + v i₀) * l (u + v)` for all
`u, v ∈ Real.openPosOrthant ι`. -/
theorem exists_isLogarithmicOn_eq_of_isSymmetricCocycleOn_proj {ι : Type*} [Finite ι] (i₀ : ι)
    {G : (ι → ℝ) → (ι → ℝ) → ℝ}
    (hG : IsSymmetricCocycleOn (openPosOrthant ι) G)
    (hHom : ∀ ⦃t u v : ι → ℝ⦄, t ∈ openPosOrthant ι → u ∈ openPosOrthant ι →
      v ∈ openPosOrthant ι → G (t * u) (t * v) = t i₀ * G u v) :
    ∃ l : (ι → ℝ) → ℝ, IsLogarithmicOn (openPosOrthant ι) l ∧
      ∀ u ∈ openPosOrthant ι, ∀ v ∈ openPosOrthant ι,
        G u v = u i₀ * l u + v i₀ * l v - (u i₀ + v i₀) * l (u + v) := by
  classical
  let _instFintype : Fintype ι := Fintype.ofFinite ι
  obtain ⟨φ, hφ⟩ := exists_cauchyDiff_of_isSymmetricCocycleOn_openPosOrthant hG
  let B : ∀ t : ι → ℝ, t ∈ openPosOrthant ι → (ι → ℝ) →+ ℝ := fun t ht ↦
    addExtOfOpenPosOrthant (fun x ↦ φ (t * x) - t i₀ * φ x)
      (proj_cocycle_scale_add i₀ hHom hφ ht)
  let tUnit : ι → ι → ℝ := fun j ↦ Function.update (1 : ι → ℝ) j 2
  have htUnit_mem : ∀ j : ι, tUnit j ∈ openPosOrthant ι := fun j k ↦ by
    by_cases hkj : k = j <;> simp [tUnit, hkj]
  let C : (ι → ℝ) →+ ℝ :=
    { toFun := fun x ↦
        (φ 1 - ∑ j ∈ Finset.univ.erase i₀,
          B (tUnit j) (htUnit_mem j) (Pi.single (M := fun _ ↦ ℝ) j 1)) * x i₀ +
          ∑ j ∈ Finset.univ.erase i₀,
            B (tUnit j) (htUnit_mem j) (Pi.single (M := fun _ ↦ ℝ) j (x j))
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, Pi.single_add, map_add, Finset.sum_add_distrib]
        ring }
  let hatφ : (ι → ℝ) → ℝ := fun x ↦ φ x - C x
  have hhatφ : ∀ u ∈ openPosOrthant ι, ∀ v ∈ openPosOrthant ι,
      G u v = hatφ u + hatφ v - hatφ (u + v) := fun u hu v hv ↦ by
    have h1 := hφ u hu v hv
    have hC : C (u + v) = C u + C v := map_add C u v
    dsimp only [hatφ]; linarith
  have hhatφ_one : hatφ 1 = 0 := by
    dsimp only [hatφ, C, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp only [Pi.one_apply, mul_one]; ring
  let hatB : ∀ t : ι → ℝ, t ∈ openPosOrthant ι → (ι → ℝ) →+ ℝ := fun t ht ↦
    addExtOfOpenPosOrthant (fun x ↦ hatφ (t * x) - t i₀ * hatφ x)
      (proj_cocycle_scale_add i₀ hHom hhatφ ht)
  have hhatB_apply : ∀ (t : ι → ℝ) (ht : t ∈ openPosOrthant ι) (x : ι → ℝ)
      (hx : x ∈ openPosOrthant ι), hatB t ht x = hatφ (t * x) - t i₀ * hatφ x :=
    fun t ht x hx ↦ addExtOfOpenPosOrthant_apply_mem _ hx
  have hhatB_tUnit_single : ∀ j ∈ Finset.univ.erase i₀, ∀ r : ℝ,
      hatB (tUnit j) (htUnit_mem j) (Pi.single j r) = 0 := by
    intro j hj r
    have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    let g₂ : (ι → ℝ) →+ ℝ :=
      { toFun := fun x ↦ B (tUnit j) (htUnit_mem j) x - (C (tUnit j * x) - (tUnit j i₀) * C x)
        map_zero' := by simp [mul_zero]
        map_add' := fun x y ↦ by simp only [mul_add, map_add]; ring }
    have heq : ∀ x ∈ openPosOrthant ι, hatB (tUnit j) (htUnit_mem j) x = g₂ x := fun x hx ↦ by
      dsimp only [g₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [hhatB_apply (tUnit j) (htUnit_mem j) x hx, addExtOfOpenPosOrthant_apply_mem _ hx]
      dsimp only [hatφ]; ring
    have hsingle := eqOn_of_eqOn_openPosOrthant (hatB (tUnit j) (htUnit_mem j)) g₂ heq
      (Pi.single (M := fun _ ↦ ℝ) j r)
    dsimp only [g₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hsingle
    have htji₀ : tUnit j i₀ = 1 := by simp [tUnit, hji.symm]
    have hC_single : ∀ s : ℝ, C (Pi.single (M := fun _ ↦ ℝ) j s) =
        B (tUnit j) (htUnit_mem j) (Pi.single (M := fun _ ↦ ℝ) j s) := fun s ↦ by
      dsimp only [C, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Pi.single_eq_of_ne hji.symm, mul_zero, zero_add, Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]
      · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, Pi.single_zero, map_zero]
      · intro hj'; exact absurd hj hj'
    have hmul_single : tUnit j * Pi.single (M := fun _ ↦ ℝ) j r =
        Pi.single (M := fun _ ↦ ℝ) j (2 * r) := by
      ext k; by_cases hkj : k = j <;> simp [tUnit, hkj]
    rw [hsingle, hmul_single, hC_single (2 * r), hC_single r, htji₀, one_mul,
      show Pi.single (M := fun _ ↦ ℝ) j (2 * r) =
        Pi.single (M := fun _ ↦ ℝ) j r + Pi.single (M := fun _ ↦ ℝ) j r by
        rw [← Pi.single_add, two_mul], map_add]
    ring
  have hhatB_eq_single : ∀ (t : ι → ℝ) (ht : t ∈ openPosOrthant ι) (x : ι → ℝ),
      hatB t ht x = hatB t ht (Pi.single (M := fun _ ↦ ℝ) i₀ (x i₀)) := by
    intro t ht x
    have hsingle_zero : ∀ (j : ι), j ≠ i₀ → ∀ r : ℝ,
        hatB t ht (Pi.single (M := fun _ ↦ ℝ) j r) = 0 := by
      intro j hji r
      have hj : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
      have hc := addExt_scale_cocycle i₀ hatB hhatB_apply (htUnit_mem j) ht
        (Pi.single (M := fun _ ↦ ℝ) j r)
      have hmul1 : t * Pi.single (M := fun _ ↦ ℝ) j r =
          Pi.single (M := fun _ ↦ ℝ) j (t j * r) := by
        ext k; by_cases hkj : k = j <;> simp [hkj]
      have htji₀ : tUnit j i₀ = 1 := by simp [tUnit, hji.symm]
      rw [hmul1, tUnit_mul_single_eq j r, hhatB_tUnit_single j hj (t j * r),
        hhatB_tUnit_single j hj r, htji₀, one_mul, zero_add, mul_zero, add_zero, map_add] at hc
      linarith
    conv_lhs => rw [eq_single_add_sum_erase i₀ x]
    rw [map_add, map_sum, Finset.sum_eq_zero (fun j hj ↦
      hsingle_zero j (Finset.mem_erase.mp hj).1 (x j)), add_zero]
  have hhatφ_split : ∀ (t z : ι → ℝ), t ∈ openPosOrthant ι → z ∈ openPosOrthant ι → z i₀ = 1 →
      hatφ (t * z) = hatφ t + t i₀ * hatφ z := by
    intro t z ht hz hzi₀
    have h1 := hhatB_apply t ht z hz; have h2 := hhatB_apply t ht 1 (one_mem_openPosOrthant ι)
    have h12 : hatB t ht z = hatB t ht 1 := by
      rw [hhatB_eq_single t ht z, hhatB_eq_single t ht 1, hzi₀, Pi.one_apply]
    rw [mul_one, hhatφ_one, mul_zero, sub_zero] at h2; linarith
  let d : ℝ → ι → ℝ := fun s _ ↦ s
  have hd_mem : ∀ {s : ℝ}, 0 < s → d s ∈ openPosOrthant ι := fun {s} hs _ ↦ hs
  let gDiag : ℝ → ℝ := fun s ↦ hatφ (d s)
  have hgDiag_homog : ∀ ⦃t x y : ℝ⦄, 0 < t → 0 < x → 0 < y →
      gDiag (t * x + t * y) - gDiag (t * x) - gDiag (t * y) =
        t * (gDiag (x + y) - gDiag x - gDiag y) := by
    intro t x y ht hx hy
    have hdt := hd_mem ht; have hdx := hd_mem hx; have hdy := hd_mem hy
    have h1 := hhatφ (d t * d x) (mul_mem_openPosOrthant hdt hdx)
      (d t * d y) (mul_mem_openPosOrthant hdt hdy)
    have h2 := hhatφ (d x) hdx (d y) hdy; have h3 := hHom hdt hdx hdy
    dsimp only [gDiag]
    change hatφ (d t * d x + d t * d y) - hatφ (d t * d x) - hatφ (d t * d y) =
      t * (hatφ (d x + d y) - hatφ (d x) - hatφ (d y))
    have hdt0 : (d t) i₀ = t := rfl; rw [hdt0, h1, h2] at h3; linarith
  obtain ⟨l₀, a₀, hl₀, hgDiag⟩ := exists_log_addMonoidHom_of_cauchyDiff_homog hgDiag_homog
  let Lproj : (ι → ℝ) → ℝ := fun x ↦ hatφ (x / d (x i₀))
  have hLproj_log : ∀ ⦃x y : ι → ℝ⦄, x ∈ openPosOrthant ι → y ∈ openPosOrthant ι →
      Lproj (x * y) = Lproj x + Lproj y := by
    intro x y hx hy
    let zx := x / d (x i₀); let zy := y / d (y i₀)
    have hzx_mem : zx ∈ openPosOrthant ι := div_mem_openPosOrthant hx (hd_mem (hx i₀))
    have hzy_mem : zy ∈ openPosOrthant ι := div_mem_openPosOrthant hy (hd_mem (hy i₀))
    have hzx0 : zx i₀ = 1 := div_self (hx i₀).ne'; have hzy0 : zy i₀ = 1 := div_self (hy i₀).ne'
    have hmul_eq : (x * y) / d ((x * y) i₀) = zx * zy := by
      ext k; simp only [zx, zy, d, Pi.div_apply, Pi.mul_apply]; ring
    dsimp only [Lproj]
    rw [hmul_eq, hhatφ_split zx zy hzx_mem hzy_mem hzy0, hzx0, one_mul]
  let l : (ι → ℝ) → ℝ := fun x ↦ l₀ (x i₀) + Lproj x
  have hl_log : IsLogarithmicOn (openPosOrthant ι) l := by
    rw [isLogarithmicOn_openPosOrthant_iff]; intro x y hx hy
    dsimp only [l]; rw [Pi.mul_apply, hl₀ (hx i₀) (hy i₀), hLproj_log hx hy]; ring
  have hhatφ_eq : ∀ x ∈ openPosOrthant ι, hatφ x = x i₀ * l x + a₀ (x i₀) := by
    intro x hx
    let zx := x / d (x i₀)
    have hzx_mem : zx ∈ openPosOrthant ι := div_mem_openPosOrthant hx (hd_mem (hx i₀))
    have hzx0 : zx i₀ = 1 := div_self (hx i₀).ne'
    have hx_mul : x = d (x i₀) * zx := by
      ext k; simp only [zx, d, Pi.mul_apply, Pi.div_apply]
      exact (mul_div_cancel₀ (x k) (hx i₀).ne').symm
    have hs := hhatφ_split (d (x i₀)) zx (hd_mem (hx i₀)) hzx_mem hzx0
    rw [← hx_mul] at hs
    have hdiag := hgDiag (x i₀) (hx i₀); dsimp only [gDiag] at hdiag; dsimp only [l, Lproj]
    change hatφ x = hatφ (d (x i₀)) + x i₀ * hatφ zx at hs; rw [hs, hdiag]; ring
  refine ⟨l, hl_log, fun u hu v hv ↦ ?_⟩
  rw [hhatφ u hu v hv, hhatφ_eq u hu, hhatφ_eq v hv,
    hhatφ_eq (u + v) (add_mem_openPosOrthant hu hv), Pi.add_apply, map_add]
  ring

/-- Complete characterization of coordinate-`i₀` homogeneous symmetric 2-cocycles on
`Real.openPosOrthant ι` for finite `ι`. -/
theorem isSymmetricCocycleOn_proj_iff {ι : Type*} [Finite ι] (i₀ : ι)
    {G : (ι → ℝ) → (ι → ℝ) → ℝ} :
    (IsSymmetricCocycleOn (openPosOrthant ι) G ∧
        ∀ ⦃t u v : ι → ℝ⦄, t ∈ openPosOrthant ι → u ∈ openPosOrthant ι →
          v ∈ openPosOrthant ι → G (t * u) (t * v) = t i₀ * G u v) ↔
      ∃ l : (ι → ℝ) → ℝ, IsLogarithmicOn (openPosOrthant ι) l ∧
        ∀ u ∈ openPosOrthant ι, ∀ v ∈ openPosOrthant ι,
          G u v = u i₀ * l u + v i₀ * l v - (u i₀ + v i₀) * l (u + v) := by
  constructor
  · rintro ⟨hG, hHom⟩
    exact exists_isLogarithmicOn_eq_of_isSymmetricCocycleOn_proj i₀ hG hHom
  · rintro ⟨l, hl, heq⟩
    obtain ⟨hC, hH⟩ := isSymmetricCocycleOn_proj_of_isLogarithmicOn i₀ hl
    have hcongr := (isSymmetricCocycleOn_congr (fun _ _ hx hy ↦ add_mem_openPosOrthant hx hy)
      (fun u hu v hv ↦ heq u hu v hv)).mpr hC
    refine ⟨hcongr, fun t u v ht hu hv ↦ ?_⟩
    rw [heq (t * u) (mul_mem_openPosOrthant ht hu) (t * v) (mul_mem_openPosOrthant ht hv),
      heq u hu v hv]
    exact hH ht hu hv

/-- Non-vacuity witness on `Fin 2`: `G u v = u 0 * log (u 1) + v 0 * log (v 1) -
(u 0 + v 0) * log (u 1 + v 1)` is a nontrivial symmetric 2-cocycle on `Real.openPosOrthant (Fin 2)`
satisfying coordinate-`0` homogeneity `G (t * u) (t * v) = t 0 * G u v`. -/
theorem exists_nontrivial_isSymmetricCocycleOn_proj_fin2 :
    ∃ G : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ,
      IsSymmetricCocycleOn (openPosOrthant (Fin 2)) G ∧
        (∀ ⦃t u v : Fin 2 → ℝ⦄, t ∈ openPosOrthant (Fin 2) → u ∈ openPosOrthant (Fin 2) →
          v ∈ openPosOrthant (Fin 2) → G (t * u) (t * v) = t 0 * G u v) ∧
        ∃ u ∈ openPosOrthant (Fin 2), ∃ v ∈ openPosOrthant (Fin 2), G u v ≠ 0 := by
  let l : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.log (x 1)
  have hl : IsLogarithmicOn (openPosOrthant (Fin 2)) l := isLogarithmicOn_log_coord _ 1
  obtain ⟨hC, hH⟩ := isSymmetricCocycleOn_proj_of_isLogarithmicOn (0 : Fin 2) hl
  refine ⟨_, hC, hH, 1, one_mem_openPosOrthant (Fin 2), 1, one_mem_openPosOrthant (Fin 2), ?_⟩
  simp only [l, Pi.one_apply, Pi.add_apply, Real.log_one, mul_zero, add_zero, zero_sub]
  norm_num

/-- Sharpness witness on `Fin 2`: the Shannon entropy difference in coordinate `1` is a symmetric
2-cocycle on `Real.openPosOrthant (Fin 2)` that fails coordinate-`0` homogeneity and admits no
representation of the form `u 0 * l u + v 0 * l v - (u 0 + v 0) * l (u + v)` with `l`
logarithmic on `Real.openPosOrthant (Fin 2)`. -/
theorem exists_isSymmetricCocycleOn_not_proj_fin2 :
    ∃ G : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ,
      IsSymmetricCocycleOn (openPosOrthant (Fin 2)) G ∧
        ¬ (∀ ⦃t u v : Fin 2 → ℝ⦄, t ∈ openPosOrthant (Fin 2) → u ∈ openPosOrthant (Fin 2) →
          v ∈ openPosOrthant (Fin 2) → G (t * u) (t * v) = t 0 * G u v) ∧
        ¬ ∃ l : (Fin 2 → ℝ) → ℝ, IsLogarithmicOn (openPosOrthant (Fin 2)) l ∧
          ∀ u ∈ openPosOrthant (Fin 2), ∀ v ∈ openPosOrthant (Fin 2),
            G u v = u 0 * l u + v 0 * l v - (u 0 + v 0) * l (u + v) := by
  let G : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun u v ↦
    (u 1 + v 1) * Real.log (u 1 + v 1) - u 1 * Real.log (u 1) - v 1 * Real.log (v 1)
  have hG := isSymmetricCocycleOn_shannon (openPosOrthant (Fin 2)) 1
  have hnot_hom : ¬ ∀ ⦃t u v : Fin 2 → ℝ⦄, t ∈ openPosOrthant (Fin 2) →
      u ∈ openPosOrthant (Fin 2) → v ∈ openPosOrthant (Fin 2) →
      G (t * u) (t * v) = t 0 * G u v := by
    intro h
    let t : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    have ht : t ∈ openPosOrthant (Fin 2) := fun i ↦ by fin_cases i <;> norm_num [t]
    have heq := h ht (one_mem_openPosOrthant (Fin 2)) (one_mem_openPosOrthant (Fin 2))
    have ht0 : t 0 = 1 := by simp [t]
    have ht1 : t 1 = 2 := by simp [t]
    simp only [G, Pi.one_apply, mul_one, ht0, ht1] at heq
    norm_num at heq
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]; ring
    have hlog2 : Real.log 2 > 0 := Real.log_pos (by norm_num)
    linarith
  refine ⟨G, hG, hnot_hom, fun ⟨l, hl, heq⟩ ↦ hnot_hom ?_⟩
  exact ((isSymmetricCocycleOn_proj_iff (0 : Fin 2)).mpr ⟨l, hl, heq⟩).2

end VectorJKT

end Real
