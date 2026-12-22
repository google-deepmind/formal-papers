/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicCube
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicProjection
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicGraded
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicRing
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Quotient-Sumset and Graded Quotient Dimension Bounds for Kunrui Yu's Theorem

This module builds the bridge between lattice geometry (`YuPadicCube`, `YuPadicSlice`,
`YuPadicProjection`) and the graded coordinate ring (`YuPadicRing`, `YuPadicGraded`) for the
multiplicity estimate:

1. `algSublattice_of_prime`: the algebraic torus sublattice `Λ₁(P) ≤ Λ₀` is saturated.
2. `trdeg_split_coordX`: decomposition `d₀ = d_T + δ_X` with `δ_X ∈ {0, 1}` and an explicit
   polynomial in `P` witnessing `δ_X = 0` for `YuPadicOrbit`.
3. `exists_quotientPiece_lower_bound_transc` (Cases 1 & 2, Prékopa–Leindler cube-slice ratio) and
   `exists_quotientPiece_lower_bound_alg` (Cases 3 & 4, Vaaler cube-slicing + Korkine–Zolotarev
   projection basis): sharp lower bounds on `finrank k (quotientPiece (homogenizeIdeal P) m)` over
   `weightedBox h Λ₀ U` with zero `ω_r / ω_{d_T}` or factorial loss.
-/

public section

open BigOperators MeasureTheory Metric Set
open scoped Matrix

namespace NumberField.YuPadic

section QuotientSumsetAndGradedBounds

variable {k : Type*} [Field k] {n : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}

/-- Helper: every element of `IntermediateField.adjoin E Z` is algebraic over the subalgebra
`Algebra.adjoin E Z'` inside `IntermediateField.adjoin E Z`. -/
private theorem isAlgebraic_intermediateField_adjoin_over_adjoin
    {E κ : Type*} [Field E] [Field κ] [Algebra E κ] (Z : Set κ) :
    let F := IntermediateField.adjoin E Z
    let Z' : Set F := { y | (y : κ) ∈ Z }
    Algebra.IsAlgebraic (Algebra.adjoin E Z') F := by
  intro F Z'
  let A := Algebra.adjoin E Z'
  let S_rat : IntermediateField E κ :=
    { carrier := { z | ∃ p q : A, q ≠ 0 ∧ (q.val : κ) * z = (p.val : κ) }
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := fun {z₁ z₂} ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩ ↦
        ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, by
          simp only [Subalgebra.coe_mul, Subalgebra.coe_add]
          change ((q₁.val : κ) * (q₂.val : κ)) * (z₁ + z₂) =
            (p₁.val : κ) * (q₂.val : κ) + (p₂.val : κ) * (q₁.val : κ)
          linear_combination (q₂.val : κ) * h₁ + (q₁.val : κ) * h₂⟩
      mul_mem' := fun {z₁ z₂} ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩ ↦
        ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by
          change ((q₁.val : κ) * (q₂.val : κ)) * (z₁ * z₂) = (p₁.val : κ) * (p₂.val : κ)
          calc ((q₁.val : κ) * (q₂.val : κ)) * (z₁ * z₂)
              = ((q₁.val : κ) * z₁) * ((q₂.val : κ) * z₂) := by ring
            _ = (p₁.val : κ) * (p₂.val : κ) := by rw [h₁, h₂]⟩
      inv_mem' := fun {z} ⟨p, q, hq, h⟩ ↦ by
        by_cases hp : p = 0
        · have hz0 : z = 0 := by
            have hq' : (q.val : κ) ≠ 0 := fun h0 ↦ hq (Subtype.ext (Subtype.ext h0))
            have hp0 : (p.val : κ) = 0 := by rw [hp]; rfl
            rw [hp0] at h
            exact (mul_eq_zero.mp h).resolve_left hq'
          rw [hz0, inv_zero]
          exact ⟨0, 1, one_ne_zero, by simp⟩
        · refine ⟨q, p, hp, ?_⟩
          have hp' : (p.val : κ) ≠ 0 := fun h0 ↦ hp (Subtype.ext (Subtype.ext h0))
          have hz0 : z ≠ 0 := fun h0 ↦ hp' (by rw [← h, h0, mul_zero])
          rw [← h, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
      algebraMap_mem' := fun c ↦ ⟨algebraMap E A c, 1, one_ne_zero, by
        change (1 : κ) * algebraMap E κ c = algebraMap E κ c
        rw [one_mul]⟩ }
  have hle : F ≤ S_rat := IntermediateField.adjoin_le_iff.mpr fun z hz ↦
    ⟨⟨⟨z, IntermediateField.subset_adjoin E Z hz⟩, Algebra.subset_adjoin hz⟩, 1, one_ne_zero,
      by simp⟩
  refine ⟨fun y ↦ ?_⟩
  rcases hle y.property with ⟨p, q, hq, hpq⟩
  refine ⟨Polynomial.C q * Polynomial.X - Polynomial.C p, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun f : Polynomial A ↦ f.coeff 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      mul_one, Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at h1
    exact hq h1
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    apply Subtype.ext
    change (q.val : κ) * (y : κ) - (p.val : κ) = 0
    exact sub_eq_zero.mpr hpq

private noncomputable abbrev resFieldHom (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime] :
    YuCoordRing k Λ₀ →ₐ[k] P.ResidueField :=
  (IsScalarTower.toAlgHom k (YuCoordRing k Λ₀ ⧸ P) P.ResidueField).comp (Ideal.Quotient.mkₐ k P)

private theorem mem_of_resFieldHom_eq_zero {P : Ideal (YuCoordRing k Λ₀)} [P.IsPrime]
    {f : YuCoordRing k Λ₀} (hf : resFieldHom P f = 0) : f ∈ P :=
  Ideal.Quotient.eq_zero_iff_mem.mp
    ((map_eq_zero_iff _ (IsFractionRing.injective (YuCoordRing k Λ₀ ⧸ P) P.ResidueField)).mp hf)

private theorem resFieldHom_eq_zero_of_mem {P : Ideal (YuCoordRing k Λ₀)} [P.IsPrime]
    {f : YuCoordRing k Λ₀} (hf : f ∈ P) : resFieldHom P f = 0 := by
  change algebraMap (YuCoordRing k Λ₀ ⧸ P) P.ResidueField (Ideal.Quotient.mk P f) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]

private theorem one_le_natDegree_of_aeval_eq_zero {E κ : Type*} [Field E] [Field κ] [Algebra E κ]
    {f : Polynomial E} {x : κ} (hf0 : f ≠ 0) (heval : Polynomial.aeval x f = 0) :
    1 ≤ f.natDegree := by
  by_contra hlt
  have hfc := Polynomial.eq_C_of_natDegree_eq_zero (show f.natDegree = 0 by omega)
  rw [hfc, Polynomial.aeval_C] at heval
  exact hf0 (by rw [hfc, (map_eq_zero_iff (algebraMap E κ) (RingHom.injective _)).mp heval,
    map_zero])

private theorem isAlgebraic_of_pow_mem {E κ : Type*} [Field E] [Field κ] [Algebra E κ]
    (F : IntermediateField E κ) {z : κ} {m : ℕ} (hm : m ≠ 0) (hz : z ^ m ∈ F) :
    IsAlgebraic F z := by
  refine ⟨Polynomial.X ^ m - Polynomial.C ⟨z ^ m, hz⟩, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun f : Polynomial F ↦ f.coeff m) h0
    simp [Polynomial.coeff_C, hm] at h1
  · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_self (z ^ m)

private noncomputable abbrev torusSubfield (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime] :
    IntermediateField k P.ResidueField :=
  IntermediateField.adjoin k (Set.range fun x : Λ₀ ↦ resFieldHom P (coordExp x))

private theorem isAlgebraic_of_eq_top {E κ : Type*} [Field E] [Field κ] [Algebra E κ]
    {F : IntermediateField E κ} (hF : F = ⊤) : Algebra.IsAlgebraic F κ := by
  refine ⟨fun y ↦ ?_⟩
  have hy : y ∈ F := by rw [hF]; trivial
  exact ⟨Polynomial.X - Polynomial.C ⟨y, hy⟩, Polynomial.X_sub_C_ne_zero _, by simp⟩

/-- Helper: if `κ` is algebraic over `IntermediateField.adjoin E Z`, then `κ` is algebraic over
the subalgebra `Algebra.adjoin E Z`. -/
private theorem isAlgebraic_adjoin_of_intermediateField
    {E κ : Type*} [Field E] [Field κ] [Algebra E κ] (Z : Set κ)
    [Algebra.IsAlgebraic (IntermediateField.adjoin E Z) κ] :
    Algebra.IsAlgebraic (Algebra.adjoin E Z) κ := by
  let F := IntermediateField.adjoin E Z
  let A' := Algebra.adjoin E { y : F | (y : κ) ∈ Z }
  let _ : Algebra.IsAlgebraic A' F := isAlgebraic_intermediateField_adjoin_over_adjoin Z
  let φ : A' →ₐ[E] κ := (IntermediateField.val F).comp A'.val
  let _ : Algebra A' κ := φ.toRingHom.toAlgebra
  have hA'κ : Algebra.IsAlgebraic A' κ :=
    @Algebra.IsAlgebraic.trans A' F κ _ _ _ _ _ _
      (IsScalarTower.of_algebraMap_eq fun _ ↦ rfl) _ _ _
  have hle : A' ≤ (Algebra.adjoin E Z).comap (IntermediateField.val F) :=
    Algebra.adjoin_le fun _ hy ↦ Algebra.subset_adjoin hy
  let eA : A' →ₐ[E] Algebra.adjoin E Z :=
      AlgHom.codRestrict φ (Algebra.adjoin E Z) fun z ↦ hle z.property
  refine ⟨fun y ↦ ?_⟩
  rcases hA'κ.isAlgebraic y with ⟨p, hp0, hpeval⟩
  refine ⟨p.map eA.toRingHom, ?_, ?_⟩
  · intro h0
    apply hp0; refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
    have hj := congrArg (fun f : Polynomial (Algebra.adjoin E Z) ↦ f.coeff j) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hj
    have hj' : (eA (p.coeff j) : κ) = 0 := congrArg Subtype.val hj
    rw [Polynomial.coeff_zero]
    exact Subtype.ext (Subtype.ext hj')
  · have hval : Polynomial.aeval y (p.map eA.toRingHom) = Polynomial.aeval y p := by
      simp only [Polynomial.aeval_def, Polynomial.eval₂_map]
      rfl
    rw [hval, hpeval]

/-- Helper: `π (coordExp (c • x)) = π (coordExp x) ^ c` in `P.ResidueField`. -/
private theorem map_coordExp_zsmul (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    (c : ℤ) (x : Λ₀) :
    resFieldHom P (coordExp (c • x)) = (resFieldHom P (coordExp x)) ^ c := by
  let π := resFieldHom P
  rw [coordExp_zsmul]
  cases c with
  | ofNat m =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, coe_coordExpUnit,
      map_pow]
  | negSucc m =>
    have hmul : π ((coordExpUnit x ^ Int.negSucc m : (YuCoordRing k Λ₀)ˣ) : _) *
        (π (coordExp x)) ^ (m + 1) = 1 := by
      rw [← map_pow, ← map_mul]
      have hu : ((coordExpUnit x ^ Int.negSucc m : (YuCoordRing k Λ₀)ˣ) : YuCoordRing k Λ₀) *
          (coordExp x) ^ (m + 1) = 1 := by
        have : (coordExp x : YuCoordRing k Λ₀) ^ (m + 1) =
            ((coordExpUnit x ^ ((m + 1 : ℕ) : ℤ) : (YuCoordRing k Λ₀)ˣ) : _) := by
          rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_coordExpUnit]
        rw [this, ← Units.val_mul, ← zpow_add]
        have h0 : Int.negSucc m + ((m + 1 : ℕ) : ℤ) = 0 := by omega
        rw [h0, zpow_zero, Units.val_one]
      rw [hu, map_one]
    exact (eq_inv_of_mul_eq_one_left hmul).trans (zpow_negSucc (π (coordExp x)) m).symm

/-- The algebraic torus sublattice `Λ₁(P) = { x ∈ Λ₀ : e^x mod P is algebraic over k }`
of a prime ideal `P ⊆ YuCoordRing k Λ₀` is a saturated submodule of `Λ₀`. -/
theorem algSublattice_of_prime (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime] :
    let π : YuCoordRing k Λ₀ →ₐ[k] P.ResidueField :=
      (IsScalarTower.toAlgHom k (YuCoordRing k Λ₀ ⧸ P) P.ResidueField).comp
        (Ideal.Quotient.mkₐ k P)
    ∃ Λ₁ : Submodule ℤ (Fin n → ℤ),
      Λ₁ ≤ Λ₀ ∧
      (∀ x : Λ₀, x.val ∈ Λ₁ ↔ IsAlgebraic k (π (coordExp x))) ∧
      (∀ x ∈ Λ₀, ∀ m : ℤ, m ≠ 0 → m • x ∈ Λ₁ → x ∈ Λ₁) := by
  let π := resFieldHom P
  let Λ₁ : Submodule ℤ (Fin n → ℤ) :=
    { carrier := { x | ∃ hx : x ∈ Λ₀, IsAlgebraic k (π (coordExp ⟨x, hx⟩)) }
      zero_mem' := ⟨Λ₀.zero_mem, by
        have : (⟨0, Λ₀.zero_mem⟩ : Λ₀) = 0 := rfl
        rw [this, coordExp_zero, map_one]
        exact isAlgebraic_one⟩
      add_mem' := fun {x y} ⟨hx, hax⟩ ⟨hy, hay⟩ ↦ ⟨Λ₀.add_mem hx hy, by
        have : (⟨x + y, Λ₀.add_mem hx hy⟩ : Λ₀) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [this, coordExp_add, map_mul]
        exact hax.mul hay⟩
      smul_mem' := fun c {x} ⟨hx, hax⟩ ↦ ⟨Λ₀.smul_mem c hx, by
        have hsub : (⟨c • x, Λ₀.smul_mem c hx⟩ : Λ₀) = c • ⟨x, hx⟩ := rfl
        rw [hsub, map_coordExp_zsmul P c ⟨x, hx⟩]
        cases c with
        | ofNat m =>
          rw [Int.ofNat_eq_natCast, zpow_natCast]
          exact hax.pow m
        | negSucc m =>
          rw [zpow_negSucc]
          exact (hax.pow (m + 1)).inv⟩ }
  refine ⟨Λ₁, fun _ h ↦ h.1, fun x ↦ ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨x.property, ha⟩⟩, ?_⟩
  intro x hx m hm ⟨_, hma⟩
  refine ⟨hx, ?_⟩
  have hsub : (⟨m • x, Λ₀.smul_mem m hx⟩ : Λ₀) = m • ⟨x, hx⟩ := rfl
  rw [hsub, map_coordExp_zsmul P m ⟨x, hx⟩] at hma
  have hpow_alg : IsAlgebraic k (π (coordExp ⟨x, hx⟩) ^ m.natAbs) := by
    by_cases hm0 : 0 ≤ m
    · have : m = (m.natAbs : ℤ) := (Int.natAbs_of_nonneg hm0).symm
      rw [this, zpow_natCast] at hma
      exact hma
    · have hneg : m = -((m.natAbs : ℤ)) := by omega
      rw [hneg, zpow_neg, zpow_natCast] at hma
      have hma' := hma.inv
      rwa [inv_inv] at hma'
  rcases hpow_alg with ⟨f, hf0, hfeval⟩
  refine ⟨f.comp (Polynomial.X ^ m.natAbs), ?_, ?_⟩
  · intro hcomp0
    have hnat_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
    have hdeg_pos : 0 < (Polynomial.X ^ m.natAbs : Polynomial k).natDegree := by
      rw [Polynomial.natDegree_X_pow]; exact hnat_pos
    have h0 := Polynomial.comp_eq_zero_iff.mp hcomp0
    rcases h0 with rfl | ⟨_, hdeg0⟩
    · exact hf0 rfl
    · have hnd : (Polynomial.X ^ m.natAbs : Polynomial k).natDegree = 0 := by
        rw [hdeg0, Polynomial.natDegree_C]
      exact Nat.ne_of_gt hdeg_pos hnd
  · rw [Polynomial.aeval_comp, map_pow, Polynomial.aeval_X]
    exact hfeval

/-- Helper: clearing denominators of an algebraic relation for `π coordX` over `κT` produces
`F ∈ P` with `1 ≤ F.natDegree` and `C F.leadingCoeff ∉ P`. -/
private theorem exists_poly_of_isAlgebraic_coordX (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    (halg : IsAlgebraic (torusSubfield P) (resFieldHom P coordX)) :
    ∃ F ∈ P, 1 ≤ F.natDegree ∧ Polynomial.C F.leadingCoeff ∉ P := by
  let B := YuCoordRing k Λ₀; let κ := P.ResidueField
  let π := resFieldHom P; let κT := torusSubfield P
  have h1not : Polynomial.C (1 : AddMonoidAlgebra k Λ₀) ∉ P := fun h1 ↦
    P.ne_top_iff_one.mp Ideal.IsPrime.ne_top' (by simpa using h1)
  have hmem_κT : ∀ u : κT, ∃ a b : AddMonoidAlgebra k Λ₀,
      Polynomial.C b ∉ P ∧ π (Polynomial.C b) * (u : κ) = π (Polynomial.C a) := fun u ↦ by
    let S_frac : IntermediateField k κ :=
      { carrier := { z | ∃ a b : AddMonoidAlgebra k Λ₀,
          Polynomial.C b ∉ P ∧ π (Polynomial.C b) * z = π (Polynomial.C a) }
        zero_mem' := ⟨0, 1, h1not, by simp⟩
        one_mem' := ⟨1, 1, h1not, by simp⟩
        add_mem' := fun {z₁ z₂} ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩ ↦
          ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, fun h ↦ by
            rw [map_mul] at h; exact (Ideal.IsPrime.mem_or_mem inferInstance h).elim hb₁ hb₂, by
            simp only [map_mul, map_add, mul_add]
            calc π (Polynomial.C b₁) * π (Polynomial.C b₂) * z₁ +
                  π (Polynomial.C b₁) * π (Polynomial.C b₂) * z₂
                = π (Polynomial.C b₂) * (π (Polynomial.C b₁) * z₁) +
                  π (Polynomial.C b₁) * (π (Polynomial.C b₂) * z₂) := by ring
              _ = π (Polynomial.C b₂) * π (Polynomial.C a₁) +
                  π (Polynomial.C b₁) * π (Polynomial.C a₂) := by rw [h₁, h₂]
              _ = π (Polynomial.C a₁) * π (Polynomial.C b₂) +
                  π (Polynomial.C a₂) * π (Polynomial.C b₁) := by ring⟩
        mul_mem' := fun {z₁ z₂} ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩ ↦
          ⟨a₁ * a₂, b₁ * b₂, fun h ↦ by
            rw [map_mul] at h; exact (Ideal.IsPrime.mem_or_mem inferInstance h).elim hb₁ hb₂, by
            simp only [map_mul]
            calc π (Polynomial.C b₁) * π (Polynomial.C b₂) * (z₁ * z₂)
                = (π (Polynomial.C b₁) * z₁) * (π (Polynomial.C b₂) * z₂) := by ring
              _ = π (Polynomial.C a₁) * π (Polynomial.C a₂) := by rw [h₁, h₂]⟩
        inv_mem' := fun {z} ⟨a, b, hb, h⟩ ↦ by
          by_cases ha : Polynomial.C a ∈ P
          · have hz0 : z = 0 := by
              have hbne : π (Polynomial.C b) ≠ 0 := fun h0 ↦ hb (mem_of_resFieldHom_eq_zero h0)
              rw [resFieldHom_eq_zero_of_mem ha] at h
              exact (mul_eq_zero.mp h).resolve_left hbne
            rw [hz0, inv_zero]; exact ⟨0, 1, h1not, by simp⟩
          · refine ⟨b, a, ha, ?_⟩
            have hane : π (Polynomial.C a) ≠ 0 := fun h0 ↦ ha (mem_of_resFieldHom_eq_zero h0)
            have hz_ne : z ≠ 0 := fun hz0 ↦ hane (by rw [← h, hz0, mul_zero])
            rw [← h, mul_assoc, mul_inv_cancel₀ hz_ne, mul_one]
        algebraMap_mem' := fun c ↦ ⟨algebraMap k _ c, 1, h1not, by
          simp only [map_one, one_mul]; exact (π.commutes c).symm⟩ }
    have hle : κT ≤ S_frac := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨x, rfl⟩
      exact ⟨AddMonoidAlgebra.single x 1, 1, h1not, by
        rw [map_one, map_one, one_mul]; rfl⟩)
    exact hle u.property
  rcases halg with ⟨f, hf0, hfeval⟩
  choose ac bc hbc_not hbc_eq using fun i : Fin (f.natDegree + 1) ↦ hmem_κT (f.coeff i.val)
  let D : AddMonoidAlgebra k Λ₀ := ∏ i : Fin (f.natDegree + 1), bc i
  have hD_not : Polynomial.C D ∉ P := by
    intro hmem
    obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp (by simpa [D, map_prod] using hmem)
    exact hbc_not i hi
  let F : Polynomial (AddMonoidAlgebra k Λ₀) := ∑ i : Fin (f.natDegree + 1),
    Polynomial.C (ac i * ∏ j ∈ Finset.univ.erase i, bc j) * Polynomial.X ^ i.val
  have hF_eval : π F = π (Polynomial.C D) * Polynomial.aeval (π coordX) f := by
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    simp only [F, map_sum, map_mul, map_pow]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hD_split : D = bc i * ∏ j ∈ Finset.univ.erase i, bc j :=
      (Finset.mul_prod_erase Finset.univ bc (Finset.mem_univ i)).symm
    rw [hD_split, map_mul, map_mul]
    have hcoef : π (Polynomial.C (bc i)) * (f.coeff i.val : κ) = π (Polynomial.C (ac i)) := hbc_eq i
    change π (Polynomial.C (ac i)) * π (Polynomial.C (∏ j ∈ Finset.univ.erase i, bc j)) *
        π coordX ^ i.val =
      π (Polynomial.C (bc i)) * π (Polynomial.C (∏ j ∈ Finset.univ.erase i, bc j)) *
        ((f.coeff i.val : κ) * π coordX ^ i.val)
    rw [← hcoef]; ring
  have hFP : F ∈ P := mem_of_resFieldHom_eq_zero (by rw [hF_eval, hfeval, mul_zero])
  have hf_deg1 : 1 ≤ f.natDegree := one_le_natDegree_of_aeval_eq_zero hf0 hfeval
  have hF_coeff : ∀ j : ℕ, F.coeff j =
      if hj : j < f.natDegree + 1 then
        ac ⟨j, hj⟩ * ∏ l ∈ Finset.univ.erase (⟨j, hj⟩ : Fin _), bc l
      else 0 := fun j ↦ by
    dsimp only [F]
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ i : Fin (f.natDegree + 1),
        (Polynomial.C (ac i * ∏ l ∈ Finset.univ.erase i, bc l) * Polynomial.X ^ i.val).coeff j =
          if j = i.val then ac i * ∏ l ∈ Finset.univ.erase i, bc l else 0 := fun i ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    split_ifs with hj
    · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin _)]
      · simp
      · intro i _ hne; exact ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext heq.symm) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    · exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ i.isLt) hj
  have hF_top_not : Polynomial.C (F.coeff f.natDegree) ∉ P := by
    have hlt : f.natDegree < f.natDegree + 1 := Nat.lt_succ_self _
    rw [hF_coeff f.natDegree]
    simp only [hlt, ↓reduceDIte]
    intro hmem
    have h0 := resFieldHom_eq_zero_of_mem hmem
    have hprod_eq : π (Polynomial.C (ac ⟨f.natDegree, hlt⟩ *
          ∏ l ∈ Finset.univ.erase (⟨f.natDegree, hlt⟩ : Fin _), bc l)) =
        π (Polynomial.C D) * (f.leadingCoeff : κ) := by
      have hD_split : D = bc ⟨f.natDegree, hlt⟩ *
          ∏ l ∈ Finset.univ.erase (⟨f.natDegree, hlt⟩ : Fin _), bc l :=
        (Finset.mul_prod_erase Finset.univ bc (Finset.mem_univ _)).symm
      rw [hD_split, map_mul, map_mul, map_mul, map_mul]
      have hcoef := hbc_eq ⟨f.natDegree, hlt⟩
      change π (Polynomial.C (bc ⟨f.natDegree, hlt⟩)) * (f.leadingCoeff : κ) =
        π (Polynomial.C (ac ⟨f.natDegree, hlt⟩)) at hcoef
      rw [← hcoef]; ring
    rw [hprod_eq, mul_eq_zero] at h0
    rcases h0 with hD0 | hlc0
    · exact hD_not (mem_of_resFieldHom_eq_zero hD0)
    · exact (Polynomial.leadingCoeff_ne_zero.mpr hf0) (Subtype.ext hlc0)
  have hF_deg : F.natDegree = f.natDegree := by
    refine le_antisymm ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
      rw [hF_coeff j, dite_eq_right_iff.mpr fun h ↦ (by omega)]
    · refine Polynomial.le_natDegree_of_ne_zero fun h0 ↦ hF_top_not ?_
      rw [h0, map_zero]; exact P.zero_mem
  exact ⟨F, hFP, hF_deg ▸ hf_deg1, by rw [Polynomial.leadingCoeff, hF_deg]; exact hF_top_not⟩

/-- Decomposition of `trdeg_k κ(P)` into torus transcendence degree `d_T` and `δ_X ∈ {0, 1}`,
plus extraction of an explicit polynomial in `P` witnessing `δ_X = 0` for `YuPadicOrbit`. -/
theorem trdeg_split_coordX (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime] :
    let π : YuCoordRing k Λ₀ →ₐ[k] P.ResidueField :=
      (IsScalarTower.toAlgHom k (YuCoordRing k Λ₀ ⧸ P) P.ResidueField).comp
        (Ideal.Quotient.mkₐ k P)
    let κT : IntermediateField k P.ResidueField :=
      IntermediateField.adjoin k (Set.range fun x : Λ₀ ↦ π (coordExp x))
    let d₀ := (Algebra.trdeg k P.ResidueField).toNat
    let dT := (Algebra.trdeg k κT).toNat
    (Algebra.trdeg k P.ResidueField < Cardinal.aleph0) ∧
    (Transcendental κT (π coordX) ∧ d₀ = dT + 1 ∨
      IsAlgebraic κT (π coordX) ∧ d₀ = dT ∧
        ∃ F ∈ P, 1 ≤ F.natDegree ∧ Polynomial.C F.leadingCoeff ∉ P) := by
  classical
  let B := YuCoordRing k Λ₀; let κ := P.ResidueField
  let π := resFieldHom P; let κT := torusSubfield P
  let _ : Algebra.FiniteType k B := finiteType_yuCoordRing
  let _ : Algebra.FiniteType k (B ⧸ P) := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ k P) Ideal.Quotient.mk_surjective
  have htr_fin : Algebra.trdeg k κ < Cardinal.aleph0 := by
    have _ : Algebra.IsAlgebraic (B ⧸ P) κ := ⟨fun z ↦ by
      obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (B ⧸ P)) z
      refine ⟨Polynomial.C b.val * Polynomial.X - Polynomial.C a, ?_, ?_⟩
      · intro h0
        have h1 := congrArg (fun p : Polynomial (B ⧸ P) ↦ p.coeff 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C, one_ne_zero, ↓reduceIte, mul_one, sub_zero,
          Polynomial.coeff_zero] at h1
        exact nonZeroDivisors.ne_zero b.property h1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        rw [mul_comm, hz, sub_self]⟩
    have _ : FaithfulSMul k (B ⧸ P) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k (B ⧸ P)).injective
    have _ : FaithfulSMul (B ⧸ P) κ :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (IsFractionRing.injective _ _)
    have hadd := trdeg_add_eq k (B ⧸ P) (A := κ)
    rw [trdeg_eq_zero (R := B ⧸ P) (A := κ), add_zero] at hadd
    rw [← hadd]
    exact trdeg_lt_aleph0_of_finiteType
  have hκ_gen : IntermediateField.adjoin κT ({π coordX} : Set κ) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hrange_mem : ∀ f : B, π f ∈ IntermediateField.adjoin κT ({π coordX} : Set κ) := fun f ↦ by
      rw [eq_sum_coordMon f, map_sum]
      refine sum_mem fun ℓ _ ↦ ?_
      rw [map_sum]
      refine sum_mem fun x _ ↦ ?_
      rw [map_smul, Algebra.smul_def, ← coordX_pow_mul_coordExp, map_mul, map_pow]
      refine mul_mem (IntermediateField.algebraMap_mem _ (algebraMap k κT _))
        (mul_mem (pow_mem (IntermediateField.subset_adjoin κT _ rfl) _)
          (IntermediateField.algebraMap_mem _
            (⟨π (coordExp x), IntermediateField.subset_adjoin k _ ⟨x, rfl⟩⟩ : κT)))
    obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors (B ⧸ P)) z
    rcases Ideal.Quotient.mk_surjective a with ⟨fa, rfl⟩
    rcases Ideal.Quotient.mk_surjective b.val with ⟨fb, hfb⟩
    have hfb_ne : π fb ≠ 0 := by
      have hb0 : b.val ≠ 0 := nonZeroDivisors.ne_zero b.property
      rw [← hfb] at hb0
      exact fun h0 ↦ hb0 ((map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ P) κ)).mp h0)
    have hz_eq : z = π fa / π fb := by
      rw [eq_div_iff hfb_ne]
      change z * algebraMap (B ⧸ P) κ (Ideal.Quotient.mk P fb) =
        algebraMap (B ⧸ P) κ (Ideal.Quotient.mk P fa)
      rwa [hfb]
    rw [hz_eq]
    exact div_mem (hrange_mem fa) (hrange_mem fb)
  have _ : FaithfulSMul k κT :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k κT).injective
  have _ : FaithfulSMul κT κ :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap κT κ).injective
  have hadd := trdeg_add_eq k κT (A := κ)
  have htrT_fin : Algebra.trdeg k κT < Cardinal.aleph0 :=
    lt_of_le_of_lt (hadd ▸ le_self_add) htr_fin
  refine ⟨htr_fin, ?_⟩
  by_cases halg : IsAlgebraic κT (π coordX)
  · right
    have htr_rel : Algebra.trdeg κT κ = 0 := by
      have hκ_alg : Algebra.IsAlgebraic κT κ := by
        let _ : Algebra.IsAlgebraic κT (IntermediateField.adjoin κT ({π coordX} : Set κ)) :=
          IntermediateField.isAlgebraic_adjoin (by rintro _ rfl; exact halg.isIntegral)
        exact ((IntermediateField.equivOfEq hκ_gen).trans IntermediateField.topEquiv).isAlgebraic
      exact trdeg_eq_zero (R := κT) (A := κ)
    rw [htr_rel, add_zero] at hadd
    exact ⟨halg, congrArg Cardinal.toNat hadd.symm, exists_poly_of_isAlgebraic_coordX P halg⟩
  · left
    have htr_X : Transcendental κT (π coordX) := halg
    have hind : AlgebraicIndependent κT (fun _ : PUnit ↦ π coordX) :=
      algebraicIndependent_unique_type_iff.mpr htr_X
    have htb : IsTranscendenceBasis κT (fun _ : PUnit ↦ π coordX) := by
      have hset : Set.range (fun _ : PUnit ↦ π coordX) = ({π coordX} : Set κ) := by
        ext z; simp
      let _ : Algebra.IsAlgebraic (IntermediateField.adjoin κT ({π coordX} : Set κ)) κ :=
        isAlgebraic_of_eq_top hκ_gen
      have halgA := isAlgebraic_adjoin_of_intermediateField (E := κT) ({π coordX} : Set κ)
      rw [← hset] at halgA
      exact isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hind, halgA⟩
    have htr1 : Algebra.trdeg κT κ = 1 := by
      rw [← htb.cardinalMk_eq_trdeg]; simp
    rw [htr1] at hadd
    refine ⟨htr_X, ?_⟩
    have h2 : (Algebra.trdeg k κ).toNat = (Algebra.trdeg k κT + 1).toNat := by rw [← hadd]
    have h1 : (1 : Cardinal).toNat = 1 := by simp
    rw [h2, Cardinal.toNat_add htrT_fin (by simp), h1]

/-- Multiplicity factor from the `coordX` variable in the graded quotient dimension lower bound:
`m * (L₀ - 1) + 1` when `π coordX` is transcendental over the torus residue field `κT`, and `1`
when it is algebraic. -/
noncomputable def coordXFactor (L₀ : ℕ) (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    (m : ℕ) : ℕ := by
  classical
  exact if Transcendental (torusSubfield P) (resFieldHom P coordX) then m * (L₀ - 1) + 1 else 1

private theorem resFieldHom_eq_algebraMap {P : Ideal (YuCoordRing k Λ₀)} [P.IsPrime]
    (f : YuCoordRing k Λ₀) :
    resFieldHom P f = algebraMap (YuCoordRing k Λ₀) P.ResidueField f := by
  simp only [resFieldHom, AlgHom.coe_comp, IsScalarTower.coe_toAlgHom',
    Ideal.Quotient.mkₐ_eq_mk, Function.comp_apply, Ideal.algebraMap_quotient_residueField_mk]

private theorem torusSubfield_eq {P : Ideal (YuCoordRing k Λ₀)} [P.IsPrime] :
    torusSubfield P = IntermediateField.adjoin k (Set.range fun x : Λ₀ ↦
      algebraMap (YuCoordRing k Λ₀) P.ResidueField (coordExp x)) := by
  simp only [torusSubfield, resFieldHom_eq_algebraMap]

@[simp]
theorem coordXFactor_of_transc {L₀ : ℕ} {P : Ideal (YuCoordRing k Λ₀)} [P.IsPrime]
    (htr : Transcendental
      (IntermediateField.adjoin k (Set.range fun x : Λ₀ ↦
        algebraMap (YuCoordRing k Λ₀) P.ResidueField (coordExp x)))
      (algebraMap (YuCoordRing k Λ₀) P.ResidueField coordX)) (m : ℕ) :
    coordXFactor L₀ P m = m * (L₀ - 1) + 1 := by
  classical
  have htr' : Transcendental (torusSubfield P) (resFieldHom P coordX) := by
    rw [torusSubfield_eq, resFieldHom_eq_algebraMap]; exact htr
  simpa only [coordXFactor] using ite_eq_left_iff.mpr fun h ↦ absurd htr' h

@[simp]
theorem coordXFactor_of_alg {L₀ : ℕ} {P : Ideal (YuCoordRing k Λ₀)} [P.IsPrime]
    (halg : IsAlgebraic
      (IntermediateField.adjoin k (Set.range fun x : Λ₀ ↦
        algebraMap (YuCoordRing k Λ₀) P.ResidueField (coordExp x)))
      (algebraMap (YuCoordRing k Λ₀) P.ResidueField coordX)) (m : ℕ) :
    coordXFactor L₀ P m = 1 := by
  classical
  have halg' : IsAlgebraic (torusSubfield P) (resFieldHom P coordX) := by
    rw [torusSubfield_eq, resFieldHom_eq_algebraMap]; exact halg
  have hnot : ¬ Transcendental (torusSubfield P) (resFieldHom P coordX) := fun h ↦ h halg'
  simpa only [coordXFactor] using ite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- Dimension of the degree-`m` homogeneous piece of the graded quotient by `homogenizeIdeal P`. -/
noncomputable abbrev yuQuotientPieceDim (L₀ : ℕ) (Ω : Set (Fin n → ℤ))
    (P : Ideal (YuCoordRing k Λ₀)) (m : ℕ) : ℕ :=
  Module.finrank k (TauCeti.GradedAlgebra.quotientPiece
    (TauCeti.coeffSubalgebra.grade (fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j))
    (homogenizeIdeal (L₀ := L₀) (Ω := Ω) P) m)

/-- Helper: any `k`-linearly independent family in `yuDegOneSubmodule ^ m` modulo `P` yields
a lower bound on `yuQuotientPieceDim L₀ Ω P m`. -/
private theorem finrank_quotientPiece_ge_of_linearIndependent
    {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {Ω : Set (Fin n → ℤ)} (hΩΛ : Ω ⊆ (Λ₀ : Set (Fin n → ℤ)))
    (hΩfin : Ω.Finite) (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime] (m : ℕ)
    {ι : Type*} [Fintype ι] (f : ι → YuCoordRing k Λ₀)
    (hf_mem : ∀ i, f i ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m)
    (hf_li : LinearIndependent k (fun i : ι ↦ resFieldHom P (f i))) :
    Fintype.card ι ≤ yuQuotientPieceDim L₀ Ω P m := by
  classical
  let 𝒜 := TauCeti.coeffSubalgebra.grade (fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j)
  let Phom := homogenizeIdeal (L₀ := L₀) (Ω := Ω) P
  let _ : Module.Finite k ↥(yuDegOneSubmodule k Λ₀ L₀ Ω ^ m) := by
    rw [yuDegOneSubmodule_pow_eq_span hL₀ hΩΛ m]
    have hsum_fin : (sumset m Ω).Finite := by
      have hpi : (Set.pi Set.univ (fun _ : Fin m ↦ Ω)).Finite := Set.Finite.pi fun _ ↦ hΩfin
      refine (hpi.image fun g ↦ ∑ i : Fin m, g i).subset ?_
      intro y hy; rcases mem_sumset.mp hy with ⟨g, hg, rfl⟩
      exact ⟨g, fun i _ ↦ hg i, rfl⟩
    have hgen_fin : ({f : YuCoordRing k Λ₀ | ∃ ℓ ≤ m * (L₀ - 1),
        ∃ x : Λ₀, x.val ∈ sumset m Ω ∧ f = coordMon ℓ x}).Finite := by
      have hprod : (Set.Iic (m * (L₀ - 1)) ×ˢ (Subtype.val ⁻¹' sumset m Ω : Set Λ₀)).Finite :=
        (Set.finite_Iic _).prod (hsum_fin.preimage Subtype.val_injective.injOn)
      refine (hprod.image fun p ↦ coordMon p.1 p.2).subset ?_
      rintro f ⟨ℓ, hℓ, x, hx, rfl⟩
      exact ⟨(ℓ, x), ⟨hℓ, hx⟩, rfl⟩
    exact Module.Finite.iff_fg.mpr (Submodule.fg_span hgen_fin)
  let _ : Module.Finite k (𝒜 m) :=
    Module.Finite.equiv
      (TauCeti.coeffSubalgebra.gradeEquiv (fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j) m)
  let v : ι → TauCeti.GradedAlgebra.quotientPiece 𝒜 Phom m := fun i ↦
    ⟨Ideal.Quotient.mk Phom (yuGradedMonomial (L₀ := L₀) (Ω := Ω) m (f i) (hf_mem i)),
      TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 Phom
        (TauCeti.coeffSubalgebra.monomial_mem_grade (M := fun j ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ j)
          m (f i) (hf_mem i))⟩
  have hv_li : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : Ideal.Quotient.mkₐ k Phom
        (∑ i : ι, c i • yuGradedMonomial (L₀ := L₀) (Ω := Ω) m (f i) (hf_mem i)) = 0 := by
      have h0' := congrArg Subtype.val hc
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, v] at h0'
      have h0 : ∑ i : ι, c i • Ideal.Quotient.mkₐ k Phom
          (yuGradedMonomial (L₀ := L₀) (Ω := Ω) m (f i) (hf_mem i)) = 0 := h0'
      rw [map_sum]
      exact (Finset.sum_congr rfl fun i _ ↦
        (Ideal.Quotient.mkₐ k Phom).toLinearMap.map_smul (c i) _).trans h0
    have hmemP : ∑ i : ι, c i • f i ∈ P := by
      have hmem := (mem_homogenizeIdeal (J := P)).mp (Ideal.Quotient.eq_zero_iff_mem.mp hval) m
      have hcoeff : ((∑ i : ι, c i • yuGradedMonomial (L₀ := L₀) (Ω := Ω) m (f i) (hf_mem i) :
            YuGradedRing k Λ₀ L₀ Ω) : Polynomial (YuCoordRing k Λ₀)).coeff m =
          ∑ i : ι, c i • f i := by
        change ((YuGradedRing k Λ₀ L₀ Ω).val
            (∑ i : ι, c i • yuGradedMonomial (L₀ := L₀) (Ω := Ω) m (f i) (hf_mem i))).coeff m = _
        rw [map_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, AddMonoidAlgebra.coeff_smul_apply]
        change c i • ((yuGradedMonomial (L₀ := L₀) (Ω := Ω) m (f i) (hf_mem i) :
          YuGradedRing k Λ₀ L₀ Ω) : Polynomial (YuCoordRing k Λ₀)).coeff m = _
        rw [coe_yuGradedMonomial, Polynomial.coeff_monomial_apply]
        simp
      rwa [hcoeff] at hmem
    have hπ0 : ∑ i : ι, c i • resFieldHom P (f i) = 0 := by
      simp_rw [← map_smul]; rw [← map_sum]
      exact resFieldHom_eq_zero_of_mem hmemP
    exact Fintype.linearIndependent_iff.mp hf_li c hπ0
  exact hv_li.fintype_card_le_finrank

/-- Helper: algebraic independence of `{π(e^{v_i}) : i ∈ ι}` over `k` implies `k`-linear
independence of `{π(e^x)}` over any transversal of `Λ₁` in `N ≤ Λ₁ ⊔ span {v_i : i ∈ ι}`! -/
private theorem linearIndependent_coordExp_of_algIndep
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    {Λ₁ N : Submodule ℤ (Fin n → ℤ)} (hNΛ₀ : N ≤ Λ₀)
    (hΛ₁_alg : ∀ x : Λ₀, x.val ∈ Λ₁ → IsAlgebraic k (resFieldHom P (coordExp x)))
    {ι : Type*} [Finite ι] (v : ι → Λ₀)
    (hv_ind : AlgebraicIndependent k (fun i : ι ↦ resFieldHom P (coordExp (v i))))
    (hN_span : N ≤ Λ₁ ⊔ Submodule.span ℤ (Set.range fun i : ι ↦ (v i : Fin n → ℤ)))
    {α : Type*} [Finite α] (s : α → N)
    (hs_inj : Function.Injective (fun a ↦ Submodule.mkQ Λ₁ (s a).val)) :
    LinearIndependent k (fun a : α ↦
      ((IsScalarTower.toAlgHom k (YuCoordRing k Λ₀ ⧸ P) P.ResidueField).comp
        (Ideal.Quotient.mkₐ k P)) (coordExp ⟨(s a).val, hNΛ₀ (s a).property⟩)) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite α
  let π := resFieldHom P
  let Kbar : IntermediateField k P.ResidueField :=
    IntermediateField.adjoin k { z : P.ResidueField | IsAlgebraic k z }
  let _ : Algebra.IsAlgebraic k Kbar :=
    IntermediateField.isAlgebraic_adjoin fun _ hz ↦ hz.isIntegral
  have hv_ind_Kbar : AlgebraicIndependent Kbar (fun i : ι ↦ π (coordExp (v i))) :=
    hv_ind.extendScalars Kbar
  have hpi_ne : ∀ x : Λ₀, π (coordExp x) ≠ 0 := fun x ↦ by
    have hmul : π (coordExp x) * π (coordExp (-x)) = 1 := by
      rw [← map_mul, coordExp_mul_neg, map_one]
    exact left_ne_zero_of_mul_eq_one hmul
  -- Decompose each `s a ∈ N ≤ Λ₁ ⊔ span {v_i}` as `y a + ∑ i, m a i • v i`.
  have hdecomp : ∀ a : α, ∃ (y : Λ₀) (m : ι → ℤ),
      y.val ∈ Λ₁ ∧ (s a).val = y.val + ∑ i : ι, m i • (v i).val := fun a ↦ by
    rcases Submodule.mem_sup.mp (hN_span (s a).property) with ⟨y, hy, z, hz, hyz⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hz
    rcases hz with ⟨m, rfl⟩
    have hyΛ₀ : y ∈ Λ₀ := by
      have hy_eq : y = (s a).val - ∑ i : ι, m i • (v i).val := eq_sub_of_add_eq hyz
      rw [hy_eq]
      exact Λ₀.sub_mem (hNΛ₀ (s a).property) (Λ₀.sum_mem fun i _ ↦ Λ₀.smul_mem _ (v i).property)
    exact ⟨⟨y, hyΛ₀⟩, m, hy, hyz.symm⟩
  choose y m hy_mem hm_eq using hdecomp
  have hm_inj : Function.Injective m := fun a₁ a₂ hm ↦ hs_inj (by
    dsimp only
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hsub : (s a₁).val - (s a₂).val = (y a₁).val - (y a₂).val := by
      rw [hm_eq a₁, hm_eq a₂, hm]; abel
    rw [hsub]
    exact Λ₁.sub_mem (hy_mem a₁) (hy_mem a₂))
  let M : ι → ℕ := fun i ↦ ∑ a : α, (m a i).natAbs
  let d : α → (ι →₀ ℕ) := fun a ↦
    Finsupp.equivFunOnFinite.symm fun i ↦ (m a i + (M i : ℤ)).toNat
  have hd_cast : ∀ (a : α) (i : ι), ((d a i : ℕ) : ℤ) = m a i + (M i : ℤ) := fun a i ↦ by
    have hle : (m a i).natAbs ≤ M i :=
      Finset.single_le_sum (f := fun a ↦ (m a i).natAbs) (fun _ _ ↦ Nat.zero_le _) (by simp)
    have hnn : 0 ≤ m a i + (M i : ℤ) := by omega
    simpa [d] using Int.toNat_of_nonneg hnn
  have hd_inj : Function.Injective d := fun a₁ a₂ hd ↦ hm_inj (funext fun i ↦ by
    have h1 := congrArg (fun f : ι →₀ ℕ ↦ ((f i : ℕ) : ℤ)) hd
    rw [hd_cast a₁ i, hd_cast a₂ i] at h1
    omega)
  rw [Fintype.linearIndependent_iff]
  intro c hc a₀
  let u : α → Kbar := fun a ↦
    ⟨π (coordExp (y a)), IntermediateField.subset_adjoin k _ (hΛ₁_alg (y a) (hy_mem a))⟩
  have hu_ne : ∀ a : α, u a ≠ 0 := fun a h0 ↦ hpi_ne (y a) (congrArg Subtype.val h0)
  let poly : MvPolynomial ι Kbar :=
    ∑ a : α, MvPolynomial.monomial (d a) (algebraMap k Kbar (c a) * u a)
  have hpoly_eval : MvPolynomial.aeval (fun i : ι ↦ π (coordExp (v i))) poly = 0 := by
    have hprod_mul : (∏ i : ι, π (coordExp (v i)) ^ M i) *
        (∑ a : α, c a • π (coordExp ⟨(s a).val, hNΛ₀ (s a).property⟩)) = 0 := by
      rw [hc, mul_zero]
    rw [Finset.mul_sum] at hprod_mul
    rw [← hprod_mul]
    simp only [poly, map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsa : (⟨(s a).val, hNΛ₀ (s a).property⟩ : Λ₀) = y a + ∑ i : ι, m a i • v i := by
      apply Subtype.ext
      simpa [Submodule.coe_sum, SetLike.val_smul] using hm_eq a
    have hexp_a : π (coordExp ⟨(s a).val, hNΛ₀ (s a).property⟩) =
        (u a : P.ResidueField) * ∏ i : ι, (π (coordExp (v i))) ^ (m a i) := by
      rw [hsa, coordExp_add, map_mul]
      congr 1
      have hsum_exp : ∀ (t : Finset ι),
          π (coordExp (∑ i ∈ t, m a i • v i)) = ∏ i ∈ t, (π (coordExp (v i))) ^ (m a i) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp [coordExp_zero]
        | insert i t hi ih =>
          rw [Finset.sum_insert hi, coordExp_add, map_mul, Finset.prod_insert hi, ih,
            map_coordExp_zsmul]
      exact hsum_exp Finset.univ
    have hpow_shift : (∏ i : ι, π (coordExp (v i)) ^ M i) *
          (∏ i : ι, (π (coordExp (v i))) ^ (m a i)) =
        ∏ i : ι, π (coordExp (v i)) ^ (d a i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← zpow_natCast (π (coordExp (v i))) (M i), ← zpow_add₀ (hpi_ne (v i)),
        add_comm, ← hd_cast a i, zpow_natCast]
    have hfinprod : (d a).prod (fun i e ↦ π (coordExp (v i)) ^ e) =
        ∏ i : ι, π (coordExp (v i)) ^ (d a i) := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    rw [hfinprod, ← hpow_shift, hexp_a, Algebra.smul_def, map_mul]
    change (algebraMap k P.ResidueField (c a) * (u a : P.ResidueField)) * _ = _
    ring
  have hpoly0 : poly = 0 :=
    (algebraicIndependent_iff_injective_aeval.mp hv_ind_Kbar) (by rw [hpoly_eval, map_zero])
  have hcoeff0 := congrArg (fun p : MvPolynomial ι Kbar ↦ p.coeff (d a₀)) hpoly0
  simp only [poly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hcoeff0
  rw [Finset.sum_eq_single a₀] at hcoeff0
  · simp only [↓reduceIte] at hcoeff0
    have hcK : algebraMap k Kbar (c a₀) = 0 := (mul_eq_zero.mp hcoeff0).resolve_right (hu_ne a₀)
    exact (map_eq_zero_iff _ (algebraMap k Kbar).injective).mp hcK
  · intro a _ hne
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (hd_inj heq) hne.symm
  · intro h; exact absurd (Finset.mem_univ a₀) h

/-- Helper: if `π coordX` is transcendental over `κT` and `{π(e^{x a})}` is `k`-linearly
independent, then `{π(coordMon ℓ (x a)) : ℓ < M, a ∈ α}` is `k`-linearly independent! -/
private theorem linearIndependent_coordMon_of_transc_coordX
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    (htr : Transcendental (torusSubfield P) (resFieldHom P coordX))
    (M : ℕ) {α : Type*} [Finite α] (f : α → Λ₀)
    (hli : LinearIndependent k (fun a : α ↦ resFieldHom P (coordExp (f a)))) :
    LinearIndependent k (fun p : Fin M × α ↦ resFieldHom P (coordMon p.1.val (f p.2))) := by
  classical
  let _ := Fintype.ofFinite α
  let π := resFieldHom P
  let κT := torusSubfield P
  rw [Fintype.linearIndependent_iff]
  intro c hc ⟨ℓ₀, a₀⟩
  let g : Fin M → κT := fun ℓ ↦
    ⟨∑ a : α, c (ℓ, a) • π (coordExp (f a)),
      sum_mem fun a _ ↦ Subalgebra.smul_mem κT.toSubalgebra
        (IntermediateField.subset_adjoin k _ ⟨f a, rfl⟩) _⟩
  let q : Polynomial κT := ∑ ℓ : Fin M, Polynomial.C (g ℓ) * Polynomial.X ^ ℓ.val
  have hq_eval : Polynomial.aeval (π coordX) q = 0 := by
    simp only [q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    rw [← hc, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    change (∑ a : α, c (ℓ, a) • π (coordExp (f a))) * π coordX ^ ℓ.val = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← coordX_pow_mul_coordExp, map_mul, map_pow, smul_mul_assoc, mul_comm]
  have hq0 : q = 0 := by
    by_contra hne
    exact htr ⟨q, hne, hq_eval⟩
  have hcoeff0 := congrArg (fun p : Polynomial κT ↦ p.coeff ℓ₀.val) hq0
  simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hcoeff0
  rw [Finset.sum_eq_single ℓ₀] at hcoeff0
  · simp only [↓reduceIte] at hcoeff0
    have hval0 : ∑ a : α, c (ℓ₀, a) • π (coordExp (f a)) = 0 := congrArg Subtype.val hcoeff0
    exact Fintype.linearIndependent_iff.mp hli (fun a ↦ c (ℓ₀, a)) hval0 a₀
  · intro ℓ _ hne
    exact ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext heq.symm) hne
  · intro h; exact absurd (Finset.mem_univ ℓ₀) h

/-- Helper: lower-bound `yuQuotientPieceDim L₀ Ω P m` by `coordXFactor L₀ P m` times the
cardinality of `mkQ Λ₁ '' (N ∩ sumset m Ω)` for any finite `Ω ⊆ Λ₀`. -/
private theorem finrank_quotientPiece_ge_coordX_mul_ncard
    {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {Ω : Set (Fin n → ℤ)}
    (hΩΛ : Ω ⊆ (Λ₀ : Set (Fin n → ℤ))) (hΩfin : Ω.Finite)
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    {Λ₁ N : Submodule ℤ (Fin n → ℤ)} (hNΛ₀ : N ≤ Λ₀)
    (hΛ₁_alg : ∀ x : Λ₀, x.val ∈ Λ₁ → IsAlgebraic k (resFieldHom P (coordExp x)))
    {ι : Type*} [Finite ι] (v : ι → Λ₀)
    (hv_ind : AlgebraicIndependent k (fun i : ι ↦ resFieldHom P (coordExp (v i))))
    (hN_span : N ≤ Λ₁ ⊔ Submodule.span ℤ (Set.range fun i : ι ↦ (v i : Fin n → ℤ)))
    (m : ℕ) (hS_fin : (sumset m Ω).Finite) :
    (coordXFactor L₀ P m : ℝ) *
        ((Submodule.mkQ Λ₁ '' ((N : Set (Fin n → ℤ)) ∩ sumset m Ω)).ncard : ℝ) ≤
      (yuQuotientPieceDim L₀ Ω P m : ℝ) := by
  classical
  let π := resFieldHom P
  let κT := torusSubfield P
  let Squot : Set ((Fin n → ℤ) ⧸ Λ₁) :=
    Submodule.mkQ Λ₁ '' ((N : Set (Fin n → ℤ)) ∩ sumset m Ω)
  have hSquot_fin : Squot.Finite := (hS_fin.inter_of_right _).image _
  let _ : Fintype Squot := hSquot_fin.fintype
  have hpick : ∀ q : Squot, ∃ x : N, x.val ∈ sumset m Ω ∧ Submodule.mkQ Λ₁ x.val = q.val :=
      fun q ↦ by
    rcases q.property with ⟨x, ⟨hxN, hxS⟩, hxq⟩
    exact ⟨⟨x, hxN⟩, hxS, hxq⟩
  choose s hs_sum hs_mkQ using hpick
  have hs_inj : Function.Injective (fun q : Squot ↦ Submodule.mkQ Λ₁ (s q).val) :=
    fun q₁ q₂ h ↦ Subtype.ext (by dsimp only at h; rw [← hs_mkQ q₁, ← hs_mkQ q₂, h])
  have hli_exp := linearIndependent_coordExp_of_algIndep P hNΛ₀ hΛ₁_alg v hv_ind hN_span s hs_inj
  have hcard_eq : Fintype.card Squot = Squot.ncard := by
    rw [Set.ncard_eq_toFinset_card _ hSquot_fin]
    exact (Set.toFinset_card Squot).symm
  have hmem_deg : ∀ (ℓ : ℕ), ℓ ≤ m * (L₀ - 1) → ∀ q : Squot,
      coordMon ℓ ⟨(s q).val, hNΛ₀ (s q).property⟩ ∈ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m :=
          fun ℓ hℓ q ↦ by
    rw [yuDegOneSubmodule_pow_eq_span hL₀ hΩΛ m]
    exact Submodule.subset_span ⟨ℓ, hℓ, ⟨(s q).val, hNΛ₀ (s q).property⟩, hs_sum q, rfl⟩
  by_cases htr : Transcendental κT (π coordX)
  · have hcf : coordXFactor L₀ P m = m * (L₀ - 1) + 1 := by
      simpa only [coordXFactor] using ite_eq_left_iff.mpr fun h ↦ absurd htr h
    rw [hcf]
    have hli_mon := linearIndependent_coordMon_of_transc_coordX P htr (m * (L₀ - 1) + 1)
      (fun q : Squot ↦ ⟨(s q).val, hNΛ₀ (s q).property⟩) hli_exp
    have hdim := finrank_quotientPiece_ge_of_linearIndependent hL₀ hΩΛ hΩfin P m
      (fun p : Fin (m * (L₀ - 1) +
          1) × Squot ↦ coordMon p.1.val ⟨(s p.2).val, hNΛ₀ (s p.2).property⟩)
      (fun p ↦ hmem_deg p.1.val (Nat.lt_succ_iff.mp p.1.isLt) p.2) hli_mon
    rw [Fintype.card_prod, Fintype.card_fin, hcard_eq] at hdim
    have hmul : ((m * (L₀ - 1) + 1 : ℕ) : ℝ) * (Squot.ncard : ℝ) =
        (((m * (L₀ - 1) + 1) * Squot.ncard : ℕ) : ℝ) := by push_cast; ring
    rw [hmul]
    exact Nat.cast_le.mpr hdim
  · have hcf : coordXFactor L₀ P m = 1 := by
      simpa only [coordXFactor] using ite_eq_right_iff.mpr fun h ↦ absurd h htr
    rw [hcf, Nat.cast_one, one_mul]
    have hdim := finrank_quotientPiece_ge_of_linearIndependent hL₀ hΩΛ hΩfin P m
      (fun q : Squot ↦ coordExp ⟨(s q).val, hNΛ₀ (s q).property⟩)
      (fun q ↦ by
        have h0 : coordExp (k := k) ⟨(s q).val, hNΛ₀ (s q).property⟩ =
            coordMon (k := k) 0 ⟨(s q).val, hNΛ₀ (s q).property⟩ := by
          rw [← coordX_pow_mul_coordExp, pow_zero, one_mul]
        rw [h0]
        exact hmem_deg 0 (Nat.zero_le _) q)
      hli_exp
    rw [hcard_eq] at hdim
    exact Nat.cast_le.mpr hdim

private theorem isAlgebraic_torusSubfield_over_adjoin (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    {S : Finset (Fin n)} {D : ℤ} (hD : D ≠ 0) (u : S → Λ₀)
    (hdecomp : ∀ x : Λ₀, D • (x : Fin n → ℤ) = ∑ s : S, (x : Fin n → ℤ) s.val • (u s : Fin n → ℤ)) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (fun s : S ↦
      (⟨resFieldHom P (coordExp (u s)),
        IntermediateField.subset_adjoin k _ ⟨u s, rfl⟩⟩ : torusSubfield P))))
      (torusSubfield P) := by
  let π := resFieldHom P; let κT := torusSubfield P
  let zu : S → κT := fun s ↦ ⟨π (coordExp (u s)), IntermediateField.subset_adjoin k _ ⟨u s, rfl⟩⟩
  let Fu' : IntermediateField k κT := IntermediateField.adjoin k (Set.range zu)
  have hgen_alg : ∀ x : Λ₀, IsAlgebraic Fu'
      (⟨π (coordExp x), IntermediateField.subset_adjoin k _ ⟨x, rfl⟩⟩ : κT) := fun x ↦ by
    set z : κT := ⟨π (coordExp x), IntermediateField.subset_adjoin k _ ⟨x, rfl⟩⟩
    have hDx : D • x = ∑ s : S, (x : Fin n → ℤ) s.val • u s := by
      apply Subtype.ext; simpa [Submodule.coe_sum, SetLike.val_smul] using hdecomp x
    have hpow_mem : z ^ D ∈ Fu' := by
      have hEq : (π (coordExp x)) ^ D =
          ∏ s : S, (π (coordExp (u s))) ^ ((x : Fin n → ℤ) s.val) := by
        rw [← map_coordExp_zsmul P D x, hDx]
        have hsum : ∀ t : Finset S,
            π (coordExp (∑ s ∈ t, (x : Fin n → ℤ) s.val • u s)) =
              ∏ s ∈ t, (π (coordExp (u s))) ^ ((x : Fin n → ℤ) s.val) := fun t ↦ by
          induction t using Finset.induction_on with
          | empty => simp [coordExp_zero]
          | insert s t hs ih =>
            rw [Finset.sum_insert hs, coordExp_add, map_mul, Finset.prod_insert hs, ih,
              map_coordExp_zsmul]
        exact hsum Finset.univ
      have hval : z ^ D = ∏ s : S, (zu s) ^ ((x : Fin n → ℤ) s.val) := by
        apply Subtype.ext
        change (IntermediateField.val κT) (z ^ D) =
          (IntermediateField.val κT) (∏ s : S, (zu s) ^ ((x : Fin n → ℤ) s.val))
        rw [map_zpow₀, map_prod]
        simpa only [map_zpow₀, IntermediateField.coe_val, z, zu] using hEq
      rw [hval]
      exact prod_mem fun s _ ↦
        zpow_mem (IntermediateField.subset_adjoin k (Set.range zu) ⟨s, rfl⟩) _
    have hnat_mem : z ^ D.natAbs ∈ Fu' := by
      by_cases hD0 : 0 ≤ D
      · have : D = (D.natAbs : ℤ) := (Int.natAbs_of_nonneg hD0).symm
        rw [this, zpow_natCast] at hpow_mem; exact hpow_mem
      · have hneg : D = -((D.natAbs : ℤ)) := by omega
        rw [hneg, zpow_neg, zpow_natCast] at hpow_mem
        have hinv := inv_mem hpow_mem; rwa [inv_inv] at hinv
    exact isAlgebraic_of_pow_mem Fu' (Int.natAbs_ne_zero.mpr hD) hnat_mem
  have hκT_eq : IntermediateField.adjoin Fu'
      (Set.range fun x : Λ₀ ↦
        (⟨π (coordExp x), IntermediateField.subset_adjoin k _ ⟨x, rfl⟩⟩ : κT)) = ⊤ := by
    rw [eq_top_iff]; intro y _
    let S_im : IntermediateField k P.ResidueField :=
      (IntermediateField.adjoin Fu' (Set.range fun x : Λ₀ ↦
        (⟨π (coordExp x), IntermediateField.subset_adjoin k _ ⟨x, rfl⟩⟩ : κT))).restrictScalars k
        |>.map (IntermediateField.val κT)
    have hle_im : κT ≤ S_im := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨π (coordExp x), IntermediateField.subset_adjoin k _ ⟨x, rfl⟩⟩,
        IntermediateField.subset_adjoin Fu' _ ⟨x, rfl⟩, rfl⟩)
    rcases hle_im y.property with ⟨z, hz, hzy⟩
    have : y = z := Subtype.ext hzy.symm
    rwa [this]
  let _ : Algebra.IsAlgebraic Fu' (IntermediateField.adjoin Fu' (Set.range fun x : Λ₀ ↦
      (⟨π (coordExp x), IntermediateField.subset_adjoin k _ ⟨x, rfl⟩⟩ : κT))) :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨x, rfl⟩; exact (hgen_alg x).isIntegral)
  let _ : Algebra.IsAlgebraic Fu' κT :=
    ((IntermediateField.equivOfEq hκT_eq).trans IntermediateField.topEquiv).isAlgebraic
  exact isAlgebraic_adjoin_of_intermediateField (E := k) (Set.range zu)

/-- **Graded Quotient Lower Bound — Coordinate-Slice Case (Cases 1 & 2)**:
for any prime `P ⊆ YuCoordRing k Λ₀` with torus transcendence degree `d_T = trdeg_k κT`,
we have `d_T ≤ r = finrank ℤ Λ₀` and for all large `m`:
`M_X(m) * (cubeSliceVol h Λ₀ / V_{Λ₀}) * ((1 - ε) m U - C)^{d_T} * (δ / 2)^{r - d_T}` is at most
`yuQuotientPieceDim L₀ (weightedBox h Λ₀ U) P m`, where `M_X(m) = m * (L₀ - 1) + 1` if `π coordX`
is transcendental over `κT` and `1` otherwise. -/
theorem exists_quotientPiece_lower_bound_transc
    {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (hh : ∀ j, δ ≤ h j)
    {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {U ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hr₀ : 0 < Module.finrank ℤ Λ₀)
    (hcov : (Module.finrank ℤ Λ₀ : ℝ) ^ 2 *
        ((2 : ℝ) ^ Module.finrank ℤ Λ₀ / unitBallVol (Module.finrank ℤ Λ₀)) *
        latCovolume h Λ₀ / δ ^ (Module.finrank ℤ Λ₀ - 1) ≤ ε * U)
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime] :
    let π : YuCoordRing k Λ₀ →ₐ[k] P.ResidueField :=
      (IsScalarTower.toAlgHom k (YuCoordRing k Λ₀ ⧸ P) P.ResidueField).comp
        (Ideal.Quotient.mkₐ k P)
    let κT : IntermediateField k P.ResidueField :=
      IntermediateField.adjoin k (Set.range fun x : Λ₀ ↦ π (coordExp x))
    let r := Module.finrank ℤ Λ₀
    let dT := (Algebra.trdeg k κT).toNat
    dT ≤ r ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → C ≤ (1 - ε) * (m : ℝ) * U →
      (coordXFactor L₀ P m : ℝ) * ((cubeSliceVol h Λ₀ / latCovolume h Λ₀) *
          ((1 - ε) * (m : ℝ) * U - C) ^ dT * (δ / 2) ^ (r - dT)) ≤
        (yuQuotientPieceDim L₀ (weightedBox h Λ₀ U) P m : ℝ) := by
  classical
  have hhpos : ∀ j, 0 < h j := fun j ↦ lt_of_lt_of_le hδ (hh j)
  let π := resFieldHom P
  let κT := torusSubfield P
  set r := Module.finrank ℤ Λ₀
  set dT := (Algebra.trdeg k κT).toNat
  have _ : FaithfulSMul k κT :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k κT).injective
  have _ : FaithfulSMul κT P.ResidueField :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap κT P.ResidueField).injective
  have htrT_fin : Algebra.trdeg k κT < Cardinal.aleph0 := by
    have h1 := (trdeg_split_coordX P).1
    have hadd := trdeg_add_eq k κT (A := P.ResidueField)
    exact lt_of_le_of_lt (hadd ▸ le_self_add) h1
  obtain ⟨S, D, u, hScard, hD, hu, hdecomp, _⟩ := exists_coord_injective_subset Λ₀
  let zu : S → κT := fun s ↦ ⟨π (coordExp (u s)), IntermediateField.subset_adjoin k _ ⟨u s, rfl⟩⟩
  let _ : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range zu)) κT :=
    isAlgebraic_torusSubfield_over_adjoin P hD u hdecomp
  obtain ⟨t, ht_sub, htb⟩ := exists_isTranscendenceBasis_subset (R := k) (A := κT) (Set.range zu)
  have ht_fin : t.Finite := (Set.finite_range zu).subset ht_sub
  let _ : Fintype t := ht_fin.fintype
  have ht_card : Fintype.card t = dT := by
    have h1 := htb.cardinalMk_eq_trdeg
    have h2 : (Fintype.card t : Cardinal) = Algebra.trdeg k κT := by
      simpa [Cardinal.mk_fintype] using h1
    have h3 := congrArg Cardinal.toNat h2
    simpa [dT] using h3
  have hpick_s : ∀ y : t, ∃ s : S, zu s = y.val := fun y ↦ ht_sub y.property
  choose idx hidx using hpick_s
  have hidx_inj : Function.Injective idx := fun y₁ y₂ h ↦ Subtype.ext (by
    rw [← hidx y₁, ← hidx y₂, h])
  let I : Finset (Fin n) := Finset.univ.image (fun y : t ↦ (idx y).val)
  have hIS : I ⊆ S := fun j hj ↦ by
    rcases Finset.mem_image.mp hj with ⟨y, _, rfl⟩
    exact (idx y).property
  have hI_card : I.card = dT := by
    rw [Finset.card_image_of_injective _ (fun y₁ y₂ h ↦ hidx_inj (Subtype.ext h)),
      Finset.card_univ, ht_card]
  have hdT_le : dT ≤ r := by
    dsimp only [r]
    rw [← hI_card, ← hScard]
    exact Finset.card_le_card hIS
  refine ⟨hdT_le, ?_⟩
  obtain ⟨hle_M, _, hrk_M, hu_mem, _⟩ :=
    latCovolume_coordSlice_mul_le hhpos Λ₀ hScard hD hu hIS
  let J := S \ I
  let M_J : Submodule ℤ (Fin n → ℤ) :=
    { carrier := { x | x ∈ Λ₀ ∧ ∀ j ∈ J, x j = 0 }
      add_mem' := fun hx hy ↦ ⟨Λ₀.add_mem hx.1 hy.1, fun j hj ↦ by simp [hx.2 j hj, hy.2 j hj]⟩
      zero_mem' := ⟨Λ₀.zero_mem, fun _ _ ↦ rfl⟩
      smul_mem' := fun c _ hx ↦ ⟨Λ₀.smul_mem c hx.1, fun j hj ↦ by simp [hx.2 j hj]⟩ }
  let b : Module.Basis (Fin dT) ℤ M_J :=
    (Module.Free.chooseBasis ℤ M_J).reindex (Fintype.equivFinOfCardEq (by
      rw [← Module.finrank_eq_card_basis (Module.Free.chooseBasis ℤ M_J), hrk_M, hI_card]))
  let zb : Fin dT → P.ResidueField := fun j ↦ π (coordExp ⟨(b j).val, hle_M (b j).property⟩)
  let Fb : IntermediateField k P.ResidueField := IntermediateField.adjoin k (Set.range zb)
  have huI_mem_Fb : ∀ y : t, (y.val : P.ResidueField) ∈ Fb := fun y ↦ by
    have hidxI : (idx y).val ∈ I := Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩
    have hu_in_M : (u (idx y) : Fin n → ℤ) ∈ M_J := by
      have := hu_mem ⟨(idx y).val, hidxI⟩
      convert this using 2
    let uM : M_J := ⟨(u (idx y)).val, hu_in_M⟩
    have hrepr : u (idx y) = ∑ j : Fin dT, b.repr uM j • ⟨(b j).val, hle_M (b j).property⟩ := by
      apply Subtype.ext
      have hs := (congrArg Subtype.val (b.sum_repr uM)).symm
      rw [Submodule.coe_sum] at hs ⊢; exact hs
    have hy_eq : (y.val : P.ResidueField) = π (coordExp (u (idx y))) :=
      (congrArg Subtype.val (hidx y)).symm
    rw [hy_eq, hrepr]
    have hsum : ∀ s' : Finset (Fin dT),
        π (coordExp (∑ j ∈ s', b.repr uM j • (⟨(b j).val, hle_M (b j).property⟩ : Λ₀))) ∈ Fb := by
      intro s'
      induction s' using Finset.induction_on with
      | empty => simp [coordExp_zero]
      | insert j s' hj ih =>
        rw [Finset.sum_insert hj, coordExp_add, map_mul, map_coordExp_zsmul]
        exact mul_mem (zpow_mem (IntermediateField.subset_adjoin k (Set.range zb) ⟨j, rfl⟩) _) ih
    exact hsum Finset.univ
  have hind_t_Fb : AlgebraicIndependent k (fun y : t ↦ (⟨y.val.val, huI_mem_Fb y⟩ : Fb)) := by
    have h1 : AlgebraicIndependent k ((IntermediateField.val κT) ∘ ((↑) : t → κT)) :=
      htb.1.map' (f := IntermediateField.val κT) (IntermediateField.val κT).injective
    exact AlgebraicIndependent.of_comp (IntermediateField.val Fb) h1
  have _ : FaithfulSMul k Fb :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k Fb).injective
  have htr_Fb_ge : (dT : Cardinal) ≤ Algebra.trdeg k Fb := by
    have h1 := hind_t_Fb.cardinalMk_le_trdeg
    simpa [Cardinal.mk_fintype, ht_card] using h1
  let zb' : Fin dT → Fb := fun j ↦ ⟨zb j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩
  let _ : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range zb')) Fb := by
    have h1 := isAlgebraic_intermediateField_adjoin_over_adjoin (E := k) (Set.range zb)
    dsimp only at h1
    have hset : { y : Fb | (y : P.ResidueField) ∈ Set.range zb } = Set.range zb' := by
      ext y; constructor
      · rintro ⟨j, hj⟩; exact ⟨j, Subtype.ext hj⟩
      · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
    rwa [hset] at h1
  have htb_b : IsTranscendenceBasis k zb' :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k zb'
      (by simpa [Cardinal.mk_fintype] using htr_Fb_ge)
  have hzb_ind : AlgebraicIndependent k zb :=
    htb_b.1.map' (f := IntermediateField.val Fb) (IntermediateField.val Fb).injective
  have hbot_alg : ∀ x : Λ₀, x.val ∈ (⊥ : Submodule ℤ (Fin n → ℤ)) →
      IsAlgebraic k (π (coordExp x)) := fun x hx ↦ by
    rw [Submodule.mem_bot] at hx
    have hx0 : x = 0 := Subtype.ext hx
    rw [hx0, coordExp_zero, map_one]; exact isAlgebraic_one
  have hM_span : M_J ≤ ⊥ ⊔ Submodule.span ℤ
      (Set.range fun j : Fin dT ↦ ((⟨(b j).val, hle_M (b j).property⟩ : Λ₀) : Fin n → ℤ)) := by
    intro x hx; rw [bot_sup_eq]
    have hx_eq : x = ∑ j : Fin dT, b.repr ⟨x, hx⟩ j • (b j : Fin n → ℤ) := by
      have hs := (congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)).symm
      rw [Submodule.coe_sum] at hs; exact hs
    rw [hx_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hJ_card : J.card = r - dT := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hIS, hScard, hI_card]
  have hM_rk : Module.finrank ℤ M_J + J.card = Module.finrank ℤ Λ₀ := by
    have hrk' : Module.finrank ℤ M_J = dT := hI_card ▸ hrk_M
    change Module.finrank ℤ M_J + J.card = r
    rw [hrk', hJ_card]
    omega
  have hratio := cubeSliceVol_slice_ratio_delta hδ hh Λ₀ J M_J rfl hM_rk
  rw [hJ_card] at hratio
  obtain ⟨C, hC_nn, hC⟩ := inter_sumset_box_ncard_ge hδ hh hle_M hr₀ hε0 hε1 hcov
  have hΩΛ : weightedBox h Λ₀ U ⊆ (Λ₀ : Set (Fin n → ℤ)) := fun _ hx ↦ (mem_weightedBox.mp hx).1
  have hΩfin : (weightedBox h Λ₀ U).Finite := finite_weightedBox hhpos Λ₀ U
  refine ⟨C, hC_nn, fun m hm hCm ↦ ?_⟩
  have hS_fin : (sumset m (weightedBox h Λ₀ U)).Finite :=
    (finite_weightedBox hhpos Λ₀ ((m : ℝ) * U)).subset (sumset_weightedBox_subset h Λ₀ U m)
  have hdim := finrank_quotientPiece_ge_coordX_mul_ncard hL₀ hΩΛ hΩfin P hle_M hbot_alg
    (fun j ↦ ⟨(b j).val, hle_M (b j).property⟩) hzb_ind hM_span m hS_fin
  have hcard := hC m hm hCm
  rw [hrk_M, hI_card] at hcard
  have hsub : 0 ≤ (1 - ε) * (m : ℝ) * U - C := sub_nonneg.mpr hCm
  have hstep : (cubeSliceVol h Λ₀ / latCovolume h Λ₀) * ((1 - ε) * (m : ℝ) * U - C) ^ dT *
      (δ / 2) ^ (r - dT) ≤
      ((Submodule.mkQ (⊥ : Submodule ℤ (Fin n → ℤ)) ''
        ((M_J : Set (Fin n → ℤ)) ∩ sumset m (weightedBox h Λ₀ U))).ncard : ℝ) := by
    refine le_trans ?_ hcard
    calc (cubeSliceVol h Λ₀ / latCovolume h Λ₀) * ((1 - ε) * (m : ℝ) * U - C) ^ dT *
            (δ / 2) ^ (r - dT)
        = ((δ / 2) ^ (r - dT) * (cubeSliceVol h Λ₀ / latCovolume h Λ₀)) *
            ((1 - ε) * (m : ℝ) * U - C) ^ dT := by ring
      _ ≤ (cubeSliceVol h M_J / latCovolume h M_J) * ((1 - ε) * (m : ℝ) * U - C) ^ dT :=
            mul_le_mul_of_nonneg_right hratio (pow_nonneg hsub _)
      _ = cubeSliceVol h M_J * ((1 - ε) * (m : ℝ) * U - C) ^ dT / latCovolume h M_J := by ring
  exact (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)).trans hdim

/-- Helper: given `Λ₀ = Λ₁ ⊔ span {v_i : i : Fin r'}` where `Λ₁` is the algebraic torus
sublattice of `P`, extract a subset `I : Finset (Fin r')` of size `d_T = trdeg_k κT` such that
`{π(e^{v i}) : i ∈ I}` is algebraically independent over `k`. -/
private theorem exists_kz_algIndep_subset
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    {Λ₁ : Submodule ℤ (Fin n → ℤ)} (hΛ₁_le : Λ₁ ≤ Λ₀)
    (hΛ₁_iff : ∀ x : Λ₀, x.val ∈ Λ₁ ↔ IsAlgebraic k (resFieldHom P (coordExp x)))
    {r' : ℕ} (v : Fin r' → Λ₀)
    (hspan_v : Λ₀ = Λ₁ ⊔ Submodule.span ℤ (Set.range fun i : Fin r' ↦ (v i : Fin n → ℤ))) :
    ∃ I : Finset (Fin r'), I.card = (Algebra.trdeg k (torusSubfield P)).toNat ∧
      AlgebraicIndependent k (fun i : I ↦ resFieldHom P (coordExp (v i.val))) := by
  classical
  let π := resFieldHom P
  let κT := torusSubfield P
  set dT := (Algebra.trdeg k κT).toNat
  let KbarT : IntermediateField k κT := IntermediateField.adjoin k { z : κT | IsAlgebraic k z }
  let _ : Algebra.IsAlgebraic k KbarT :=
    IntermediateField.isAlgebraic_adjoin fun _ hz ↦ hz.isIntegral
  let zv : Fin r' → κT := fun i ↦
    ⟨π (coordExp (v i)), IntermediateField.subset_adjoin k _ ⟨v i, rfl⟩⟩
  have hκT_gen_zv : IntermediateField.adjoin KbarT (Set.range zv) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    let S_im : IntermediateField k P.ResidueField :=
      (IntermediateField.adjoin KbarT (Set.range zv)).restrictScalars k
        |>.map (IntermediateField.val κT)
    have hle_im : κT ≤ S_im := IntermediateField.adjoin_le_iff.mpr (by
      rintro _ ⟨x, rfl⟩
      have hx_mem : x.val ∈ Λ₁ ⊔ Submodule.span ℤ (Set.range fun i : Fin r' ↦ (v i : Fin n →
          ℤ)) := by
        rw [← hspan_v]; exact x.property
      rcases Submodule.mem_sup.mp hx_mem with ⟨a, ha, b, hb, hab⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hb
      rcases hb with ⟨m, rfl⟩
      have haΛ₀ : a ∈ Λ₀ := hΛ₁_le ha
      have hx_eq : x = ⟨a, haΛ₀⟩ + ∑ i : Fin r', m i • v i := by
        apply Subtype.ext
        simpa [Submodule.coe_sum, SetLike.val_smul] using hab.symm
      have ha_alg : IsAlgebraic k
          (⟨π (coordExp ⟨a, haΛ₀⟩),
            IntermediateField.subset_adjoin k _ ⟨⟨a, haΛ₀⟩, rfl⟩⟩ : κT) := by
        rcases (hΛ₁_iff ⟨a, haΛ₀⟩).mp ha with ⟨p, hp0, hpeval⟩
        refine ⟨p, hp0, Subtype.ext ?_⟩
        change (IntermediateField.val κT) (Polynomial.aeval _ p) = 0
        rw [← Polynomial.aeval_algHom_apply]; exact hpeval
      have ha_in : (⟨π (coordExp ⟨a, haΛ₀⟩), IntermediateField.subset_adjoin k _
          ⟨⟨a, haΛ₀⟩, rfl⟩⟩ : κT) ∈ IntermediateField.adjoin KbarT (Set.range zv) :=
        IntermediateField.algebraMap_mem _
          (⟨⟨π (coordExp ⟨a, haΛ₀⟩), IntermediateField.subset_adjoin k _ ⟨⟨a, haΛ₀⟩, rfl⟩⟩,
            IntermediateField.subset_adjoin k _ ha_alg⟩ : KbarT)
      have hb_in : ∀ t : Finset (Fin r'),
          (⟨π (coordExp (∑ i ∈ t, m i • v i)),
            IntermediateField.subset_adjoin k _ ⟨_, rfl⟩⟩ : κT) ∈
            IntermediateField.adjoin KbarT (Set.range zv) := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          have h1 : (⟨π (coordExp (∑ i ∈ (∅ : Finset (Fin r')), m i • v i)),
              IntermediateField.subset_adjoin k _ ⟨_, rfl⟩⟩ : κT) = 1 :=
            Subtype.ext (by simp [coordExp_zero])
          rw [h1]; exact one_mem _
        | insert i t hi ih =>
          have hmul_val : π (coordExp (∑ j ∈ insert i t, m j • v j)) =
              (π (coordExp (v i))) ^ (m i) * π (coordExp (∑ j ∈ t, m j • v j)) := by
            rw [Finset.sum_insert hi, coordExp_add, map_mul, map_coordExp_zsmul]
          have hmul : (⟨π (coordExp (∑ j ∈ insert i t, m j • v j)),
                IntermediateField.subset_adjoin k _ ⟨_, rfl⟩⟩ : κT) =
              (zv i) ^ (m i) * ⟨π (coordExp (∑ j ∈ t, m j • v j)),
                IntermediateField.subset_adjoin k _ ⟨_, rfl⟩⟩ := by
            apply Subtype.ext
            change π (coordExp (∑ j ∈ insert i t, m j • v j)) =
              (IntermediateField.val κT) ((zv i) ^ (m i)) * π (coordExp (∑ j ∈ t, m j • v j))
            rw [map_zpow₀]; exact hmul_val
          rw [hmul]
          exact mul_mem
            (zpow_mem (IntermediateField.subset_adjoin KbarT (Set.range zv) ⟨i, rfl⟩) _) ih
      refine ⟨⟨π (coordExp x), IntermediateField.subset_adjoin k _ ⟨x, rfl⟩⟩, ?_, rfl⟩
      have hmul_x_val : π (coordExp x) =
          π (coordExp ⟨a, haΛ₀⟩) * π (coordExp (∑ i : Fin r', m i • v i)) := by
        rw [hx_eq, coordExp_add, map_mul]
      have hmul_x : (⟨π (coordExp x), IntermediateField.subset_adjoin k _ ⟨x, rfl⟩⟩ : κT) =
          ⟨π (coordExp ⟨a, haΛ₀⟩), IntermediateField.subset_adjoin k _ ⟨⟨a, haΛ₀⟩, rfl⟩⟩ *
          ⟨π (coordExp (∑ i : Fin r', m i • v i)),
            IntermediateField.subset_adjoin k _ ⟨_, rfl⟩⟩ :=
        Subtype.ext hmul_x_val
      rw [hmul_x]
      exact mul_mem ha_in (hb_in Finset.univ))
    rcases hle_im y.property with ⟨z, hz, hzy⟩
    have : y = z := Subtype.ext hzy.symm
    rwa [this]
  let _ : Algebra.IsAlgebraic (IntermediateField.adjoin KbarT (Set.range zv)) κT :=
    isAlgebraic_of_eq_top hκT_gen_zv
  let _ : Algebra.IsAlgebraic (Algebra.adjoin KbarT (Set.range zv)) κT :=
    isAlgebraic_adjoin_of_intermediateField (E := KbarT) (Set.range zv)
  have _ : FaithfulSMul k κT :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k κT).injective
  have _ : FaithfulSMul k KbarT :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k KbarT).injective
  have _ : FaithfulSMul KbarT κT :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap KbarT κT).injective
  obtain ⟨t, ht_sub, htb⟩ :=
    exists_isTranscendenceBasis_subset (R := KbarT) (A := κT) (Set.range zv)
  have ht_fin : t.Finite := (Set.finite_range zv).subset ht_sub
  let _ : Fintype t := ht_fin.fintype
  have htr_Kbar : Algebra.trdeg KbarT κT = Algebra.trdeg k κT := by
    have hadd := trdeg_add_eq k KbarT (A := κT)
    rw [trdeg_eq_zero (R := k) (A := KbarT), zero_add] at hadd
    exact hadd
  have ht_card : Fintype.card t = dT := by
    have h1 := htb.cardinalMk_eq_trdeg
    rw [htr_Kbar] at h1
    have h2 := congrArg Cardinal.toNat (by simpa [Cardinal.mk_fintype] using h1)
    simpa [dT] using h2
  have hpick_i : ∀ y : t, ∃ i : Fin r', zv i = y.val := fun y ↦ ht_sub y.property
  choose idx hidx using hpick_i
  have hidx_inj : Function.Injective idx := fun y₁ y₂ h ↦ Subtype.ext (by
    rw [← hidx y₁, ← hidx y₂, h])
  let I : Finset (Fin r') := Finset.univ.image idx
  have hI_card : I.card = dT := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, ht_card]
  refine ⟨I, hI_card, ?_⟩
  have hmap : ∀ i : I, ∃ y : t, idx y = i.val := fun i ↦ by
    rcases Finset.mem_image.mp i.property with ⟨y, _, hy⟩
    exact ⟨y, hy⟩
  choose g hg using hmap
  have hg_inj : Function.Injective g := fun i₁ i₂ h ↦ Subtype.ext (by
    rw [← hg i₁, ← hg i₂, h])
  have hind_t_k : AlgebraicIndependent k ((↑) : t → κT) :=
    htb.1.restrictScalars (algebraMap k KbarT).injective
  have hcomp : (fun i : I ↦ π (coordExp (v i.val))) =
      (IntermediateField.val κT) ∘ ((↑) : t → κT) ∘ g := by
    ext i
    simp only [Function.comp_apply]
    have hval := congrArg Subtype.val (hidx (g i))
    rw [hg i] at hval
    exact hval
  rw [hcomp]
  exact (hind_t_k.comp g hg_inj).map' (f := IntermediateField.val κT)
    (IntermediateField.val κT).injective

/-- **Graded Quotient Lower Bound — Korkine–Zolotarev Optimal-Sublattice Case (Cases 3 & 4)**:
if `Λ₀` is `A`-optimal among sublattices containing nonzero `c ∈ Λ₀` and `π(e^c)` is algebraic
over `k`, then `r' := r - finrank ℤ Λ₁(P) ≤ r - 1`, `d_T ≤ r'`, and for all large `m`:
`M_X(m) * 2^{d_T} * ((1 - ε) m U - C)^{d_T} * (A / max 1 r')^{d_T}` is at most
`yuQuotientPieceDim L₀ (weightedBox h Λ₀ U) P m`. -/
theorem exists_quotientPiece_lower_bound_alg
    {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (hh : ∀ j, δ ≤ h j)
    {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {U ε A : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hA : 0 < A)
    (hr₀ : 0 < Module.finrank ℤ Λ₀)
    (hcov : (Module.finrank ℤ Λ₀ : ℝ) ^ 2 *
        ((2 : ℝ) ^ Module.finrank ℤ Λ₀ / unitBallVol (Module.finrank ℤ Λ₀)) *
        latCovolume h Λ₀ / δ ^ (Module.finrank ℤ Λ₀ - 1) ≤ ε * U)
    (c : Λ₀) (hc0 : c ≠ 0)
    (hopt : ∀ K : Submodule ℤ (Fin n → ℤ), K ≤ Λ₀ → c.val ∈ K →
      A ^ (Module.finrank ℤ Λ₀ - Module.finrank ℤ K) * latCovolume h Λ₀ ≤ latCovolume h K)
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    (hcalg : IsAlgebraic k
      (((IsScalarTower.toAlgHom k (YuCoordRing k Λ₀ ⧸ P) P.ResidueField).comp
        (Ideal.Quotient.mkₐ k P)) (coordExp c))) :
    let π : YuCoordRing k Λ₀ →ₐ[k] P.ResidueField :=
      (IsScalarTower.toAlgHom k (YuCoordRing k Λ₀ ⧸ P) P.ResidueField).comp
        (Ideal.Quotient.mkₐ k P)
    let κT : IntermediateField k P.ResidueField :=
      IntermediateField.adjoin k (Set.range fun x : Λ₀ ↦ π (coordExp x))
    let r := Module.finrank ℤ Λ₀
    let dT := (Algebra.trdeg k κT).toNat
    ∃ r' : ℕ, r' ≤ r - 1 ∧ dT ≤ r' ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m → C ≤ (1 - ε) * (m : ℝ) * U →
      (coordXFactor L₀ P m : ℝ) * ((2 : ℝ) ^ dT * ((1 - ε) * (m : ℝ) * U - C) ^ dT *
          (A / (max 1 r' : ℝ)) ^ dT) ≤
        (yuQuotientPieceDim L₀ (weightedBox h Λ₀ U) P m : ℝ) := by
  classical
  have hhpos : ∀ j, 0 < h j := fun j ↦ lt_of_lt_of_le hδ (hh j)
  set r := Module.finrank ℤ Λ₀
  set dT := (Algebra.trdeg k (torusSubfield P)).toNat
  obtain ⟨Λ₁, hΛ₁_le, hΛ₁_iff, hΛ₁_sat⟩ := algSublattice_of_prime P
  have hc_mem : c.val ∈ Λ₁ := (hΛ₁_iff c).mpr hcalg
  have hΛ₁_pos : 0 < Module.finrank ℤ Λ₁ := by
    have hli : LinearIndependent ℤ (fun _ : Unit ↦ (⟨c.val, hc_mem⟩ : Λ₁)) := by
      rw [Fintype.linearIndependent_iff]; intro a ha _
      have hv : a () • c.val = 0 := by simpa using congrArg Subtype.val ha
      exact (smul_eq_zero.mp hv).resolve_right fun h0 ↦ hc0 (Subtype.ext h0)
    have h1 := hli.fintype_card_le_finrank
    simp only [Fintype.card_unique] at h1; omega
  set r' := r - Module.finrank ℤ Λ₁
  have hopt_Λ₁ : ∀ K : Submodule ℤ (Fin n → ℤ), Λ₁ ≤ K → K ≤ Λ₀ →
      A ^ (Module.finrank ℤ Λ₀ - Module.finrank ℤ K) * latCovolume h Λ₀ ≤ latCovolume h K :=
    fun K hΛK hKΛ₀ ↦ hopt K hKΛ₀ (hΛK hc_mem)
  obtain ⟨v, hspan_v, _, hN_prop⟩ :=
    PaperLib.NumberField.YuPadic.exists_kz_basis_of_optimal_sublattice
      hhpos hΛ₁_le hΛ₁_sat hA hopt_Λ₁
  obtain ⟨I, hI_card, hvI_ind⟩ := exists_kz_algIndep_subset P hΛ₁_le hΛ₁_iff v hspan_v
  change I.card = dT at hI_card
  have hdT_le_r' : dT ≤ r' := by rw [← hI_card]; simpa using Finset.card_le_univ I
  refine ⟨r', by omega, hdT_le_r', ?_⟩
  obtain ⟨hΛ₁N, hNΛ₀, _, hrk_N, hcov_N⟩ := hN_prop I
  let N : Submodule ℤ (Fin n → ℤ) :=
    Λ₁ ⊔ Submodule.span ℤ (Set.range fun i : I ↦ (v i.val : Fin n → ℤ))
  change Module.finrank ℤ N = Module.finrank ℤ Λ₁ + I.card at hrk_N
  change latCovolume h N ≤ latCovolume h Λ₁ * ((r' : ℝ) / A) ^ I.card at hcov_N
  obtain ⟨C, hC_nn, hC⟩ := quotient_inter_sumset_box_two_pow_ncard_ge hδ hh hΛ₁N hNΛ₀
    (fun x hx m hm hmx ↦ hΛ₁_sat x (hNΛ₀ hx) m hm hmx) hr₀ hε0 hε1 hcov
  have hΩΛ : weightedBox h Λ₀ U ⊆ (Λ₀ : Set (Fin n → ℤ)) := fun _ hx ↦ (mem_weightedBox.mp hx).1
  have hΩfin : (weightedBox h Λ₀ U).Finite := finite_weightedBox hhpos Λ₀ U
  refine ⟨C, hC_nn, fun m hm hCm ↦ ?_⟩
  have hS_fin : (sumset m (weightedBox h Λ₀ U)).Finite :=
    (finite_weightedBox hhpos Λ₀ ((m : ℝ) * U)).subset (sumset_weightedBox_subset h Λ₀ U m)
  have hdim := finrank_quotientPiece_ge_coordX_mul_ncard hL₀ hΩΛ hΩfin P hNΛ₀
    (fun x hx ↦ (hΛ₁_iff x).mp hx) (fun i : I ↦ v i.val) hvI_ind le_rfl m hS_fin
  have hcard := hC m hm hCm
  rw [show Module.finrank ℤ N - Module.finrank ℤ Λ₁ = dT by omega] at hcard
  have hcov_ratio : (A / (max 1 r' : ℝ)) ^ dT ≤ latCovolume h Λ₁ / latCovolume h N := by
    by_cases hd0 : dT = 0
    · rw [hd0, pow_zero]
      rw [show I.card = 0 by omega, pow_zero, mul_one] at hcov_N
      exact (one_le_div (latCovolume_pos hhpos N)).mpr hcov_N
    · have hr'_pos : 0 < r' := by omega
      rw [max_eq_right (show (1 : ℝ) ≤ r' by exact_mod_cast hr'_pos),
        le_div_iff₀ (latCovolume_pos hhpos N)]
      rw [hI_card] at hcov_N
      have hr'_ne : (r' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr'_pos.ne'
      have hprod : (A / (r' : ℝ)) ^ dT * ((r' : ℝ) / A) ^ dT = 1 := by
        rw [← mul_pow, show (A / (r' : ℝ)) * ((r' : ℝ) / A) = 1 by field_simp [hA.ne', hr'_ne],
          one_pow]
      calc (A / (r' : ℝ)) ^ dT * latCovolume h N
          ≤ (A / (r' : ℝ)) ^ dT * (latCovolume h Λ₁ * ((r' : ℝ) / A) ^ dT) := by gcongr
        _ = latCovolume h Λ₁ * ((A / (r' : ℝ)) ^ dT * ((r' : ℝ) / A) ^ dT) := by ring
        _ = latCovolume h Λ₁ := by rw [hprod, mul_one]
  have hsub := sub_nonneg.mpr hCm
  have hstep : (2 : ℝ) ^ dT * ((1 - ε) * (m : ℝ) * U - C) ^ dT * (A / (max 1 r' : ℝ)) ^ dT ≤
      ((Submodule.mkQ Λ₁ ''
        ((N : Set (Fin n → ℤ)) ∩ sumset m (weightedBox h Λ₀ U))).ncard : ℝ) :=
    (by gcongr : _ ≤ (2 : ℝ) ^ dT * ((1 - ε) * (m : ℝ) * U - C) ^ dT *
      (latCovolume h Λ₁ / latCovolume h N)).trans hcard
  exact (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)).trans hdim

end QuotientSumsetAndGradedBounds

end NumberField.YuPadic
