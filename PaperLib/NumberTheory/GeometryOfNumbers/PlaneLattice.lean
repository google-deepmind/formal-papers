module

public import PaperLib.NumberTheory.GeometryOfNumbers.Parallelepiped
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Data.Int.GCD

/-!
# Rank-2 Integer Plane Lattices in `ℝ³` and Cross-Product Covolume

This module constructs rank-`2` integer plane lattices inside two-dimensional linear subspaces of
`EuclideanSpace ℝ (Fin 3)`, builds their explicit Bézout `ℤ`-bases, proves the cross-product
covolume identity for arbitrary rank-`2` lattices in `ℝ³`, and derives the closed covolume formula
`ZLattice.covolume (ZLattice.planeIntLattice a b c) = √(a² + b² + c²) / gcd(a, b, c)`.

## Main declarations

- `ZLattice.planeSubmodule`, `ZLattice.planeSubmodule_def`, `ZLattice.mem_planeSubmodule_iff`,
  `ZLattice.finrank_planeSubmodule`, `ZLattice.fact_finrank_planeSubmodule`,
  `ZLattice.ne_zero_of_finrank_planeSubmodule_eq_two`.
- `ZLattice.planeIntLattice`, `ZLattice.planeIntLattice_def`, `ZLattice.mem_planeIntLattice_iff`,
  `ZLattice.planeIntLatticeBasis`, `ZLattice.coe_planeIntLatticeBasis_zero_of_ne`,
  `ZLattice.coe_planeIntLatticeBasis_one_of_ne`, `ZLattice.coe_planeIntLatticeBasis_of_zero`,
  `ZLattice.isZLattice_planeIntLattice`.
- `ZLattice.covolume_eq_norm_cross`, `ZLattice.covolume_planeIntLattice`.

## References

* Max Aldrich, Daniel Gulbrandsen, Clara Keddy, *Enumerating Integral Points on Triangles in
  $\mathbb{R}^3$*, arXiv:2610.20899 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set Submodule Module MeasureTheory
open scoped Pointwise Matrix

namespace ZLattice

section PlaneLattice

/-- The linear subspace `{v ∈ ℝ³ | a v₀ + b v₁ + c v₂ = 0}` defined by integer coefficients
`(a, b, c)`. -/
noncomputable def planeSubmodule (a b c : ℤ) : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {v | (a : ℝ) * v 0 + (b : ℝ) * v 1 + (c : ℝ) * v 2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hu hv ⊢
    linear_combination hu + hv
  smul_mem' := by
    intro r v hv
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hv ⊢
    linear_combination r * hv

/-- Definitional unfolding of `ZLattice.planeSubmodule`. -/
theorem planeSubmodule_def (a b c : ℤ) :
    (planeSubmodule a b c : Set (EuclideanSpace ℝ (Fin 3))) =
      {v | (a : ℝ) * v 0 + (b : ℝ) * v 1 + (c : ℝ) * v 2 = 0} := by rfl

/-- Membership characterization for `ZLattice.planeSubmodule`. -/
@[simp, grind =]
theorem mem_planeSubmodule_iff {a b c : ℤ} {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ planeSubmodule a b c ↔ (a : ℝ) * v 0 + (b : ℝ) * v 1 + (c : ℝ) * v 2 = 0 := by
  rfl

/-- Whenever `(a, b, c) ≠ (0, 0, 0)`, the plane `ZLattice.planeSubmodule a b c` has real
dimension `2`. -/
theorem finrank_planeSubmodule {a b c : ℤ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Module.finrank ℝ (planeSubmodule a b c) = 2 := by
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (a : ℝ) * v 0 + (b : ℝ) * v 1 + (c : ℝ) * v 2
      map_add' := fun u v ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun r v ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hker : planeSubmodule a b c = LinearMap.ker L := by
    ext v; rfl
  have hsurj : Function.Surjective L := by
    intro r
    rcases hne with ha | hb | hc
    · refine ⟨(r / (a : ℝ)) • !₂[1, 0, 0], ?_⟩
      have ha' : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
      simp [L, ha']
    · refine ⟨(r / (b : ℝ)) • !₂[0, 1, 0], ?_⟩
      have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
      simp [L, hb']
    · refine ⟨(r / (c : ℝ)) • !₂[0, 0, 1], ?_⟩
      have hc' : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
      simp [L, hc']
  have hrk := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self,
    finrank_euclideanSpace_fin, ← hker] at hrk
  omega

/-- Convenience `Fact` witness for `Module.finrank ℝ (planeSubmodule a b c) = 2` from
`a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0`. -/
theorem fact_finrank_planeSubmodule {a b c : ℤ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Fact (Module.finrank ℝ (planeSubmodule a b c) = 2) :=
  ⟨finrank_planeSubmodule hne⟩

/-- `Fact` instance giving `Module.finrank ℝ (planeSubmodule a b c) = 2` whenever `NeZero c` holds
(for instance on `planeSubmodule 0 0 1`). -/
instance instFactFinrankPlaneSubmoduleOfNeZeroThird {a b c : ℤ} [NeZero c] :
    Fact (Module.finrank ℝ (planeSubmodule a b c) = 2) :=
  fact_finrank_planeSubmodule (Or.inr (Or.inr (NeZero.ne c)))

/-- Conversely, if `planeSubmodule a b c` has real dimension `2`, then `(a, b, c) ≠ (0, 0, 0)`. -/
theorem ne_zero_of_finrank_planeSubmodule_eq_two {a b c : ℤ}
    (h : Module.finrank ℝ (planeSubmodule a b c) = 2) : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
  by_contra h0
  push Not at h0
  obtain ⟨rfl, rfl, rfl⟩ := h0
  have htop : planeSubmodule 0 0 0 = ⊤ := by
    ext v; simp [mem_planeSubmodule_iff]
  rw [htop, finrank_top, finrank_euclideanSpace_fin] at h
  omega

/-- The integer lattice `V ∩ ℤ³` inside `planeSubmodule a b c`, viewed as a `ℤ`-submodule of
`planeSubmodule a b c`. -/
noncomputable def planeIntLattice (a b c : ℤ) : Submodule ℤ (planeSubmodule a b c) :=
  Submodule.comap ((planeSubmodule a b c).subtype.restrictScalars ℤ)
    (PaperLib.EuclideanLattice.stdIntLattice 3)

/-- Definitional unfolding of `ZLattice.planeIntLattice`. -/
theorem planeIntLattice_def (a b c : ℤ) :
    planeIntLattice a b c =
      Submodule.comap ((planeSubmodule a b c).subtype.restrictScalars ℤ)
        (PaperLib.EuclideanLattice.stdIntLattice 3) := by rfl

/-- Membership characterization for `ZLattice.planeIntLattice`. -/
@[simp, grind =]
theorem mem_planeIntLattice_iff {a b c : ℤ} {v : planeSubmodule a b c} :
    v ∈ planeIntLattice a b c ↔
      (v : EuclideanSpace ℝ (Fin 3)) ∈ PaperLib.EuclideanLattice.stdIntLattice 3 := by
  rfl

/-- `ZLattice.planeIntLattice a b c` is discrete in `planeSubmodule a b c`. -/
instance instDiscreteTopologyPlaneIntLattice (a b c : ℤ) :
    DiscreteTopology (planeIntLattice a b c) :=
  ZLattice.comap_discreteTopology ℝ (PaperLib.EuclideanLattice.stdIntLattice 3)
    continuous_subtypeVal (planeSubmodule a b c).injective_subtype

private def planeBezoutVecInt (a b c : ℤ) : Fin 2 → Fin 3 → ℤ :=
  if a ≠ 0 ∨ b ≠ 0 then
    let d : ℤ := (Int.gcd a b : ℤ)
    let g : ℤ := (Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) : ℤ)
    let a' : ℤ := a / g
    let b' : ℤ := b / g
    let c' : ℤ := c / g
    let s : ℤ := Int.gcdA a' b'
    let t : ℤ := Int.gcdB a' b'
    let d' : ℤ := (Int.gcd a' b' : ℤ)
    ![![b / d, -(a / d), 0], ![c' * s, c' * t, -d']]
  else
    ![![1, 0, 0], ![0, 1, 0]]

private lemma planeBezoutVecInt_mem {a b c : ℤ} (i : Fin 2) :
    AlgebraicGeometry.intToEuclidean 3 (planeBezoutVecInt a b c i) ∈ planeSubmodule a b c := by
  rw [mem_planeSubmodule_iff]
  simp only [AlgebraicGeometry.intToEuclidean_apply, planeBezoutVecInt]
  split_ifs with hab
  · set d : ℤ := (Int.gcd a b : ℤ)
    set g : ℤ := (Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) : ℤ)
    set a' : ℤ := a / g
    set b' : ℤ := b / g
    set c' : ℤ := c / g
    set s : ℤ := Int.gcdA a' b'
    set t : ℤ := Int.gcdB a' b'
    set d' : ℤ := (Int.gcd a' b' : ℤ)
    have hga : g * a' = a := Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
    have hgb : g * b' = b := Int.mul_ediv_cancel'
      (Int.ofNat_dvd_left.mpr ((Nat.gcd_dvd_right a.natAbs _).trans (Nat.gcd_dvd_left _ _)))
    have hgc : g * c' = c := Int.mul_ediv_cancel'
      (Int.ofNat_dvd_left.mpr ((Nat.gcd_dvd_right a.natAbs _).trans (Nat.gcd_dvd_right _ _)))
    have hda : d * (a / d) = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
    have hdb : d * (b / d) = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
    have hbez : a' * s + b' * t = d' := (Int.gcd_eq_gcd_ab a' b').symm
    fin_cases i
    · have hid : a * (b / d) + b * (-(a / d)) = 0 := by
        linear_combination (b / d) * hda.symm - (a / d) * hdb.symm
      have hid_r : (a : ℝ) * ((b / d : ℤ) : ℝ) + (b : ℝ) * ((-(a / d) : ℤ) : ℝ) = 0 := by
        exact_mod_cast hid
      simpa using hid_r
    · have hid : a * (c' * s) + b * (c' * t) + c * (-d') = 0 := by
        linear_combination (c' * s) * hga.symm + (c' * t) * hgb.symm - d' * hgc.symm +
          (g * c') * hbez
      have hid_r : (a : ℝ) * ((c' * s : ℤ) : ℝ) + (b : ℝ) * ((c' * t : ℤ) : ℝ) +
          (c : ℝ) * ((-d' : ℤ) : ℝ) = 0 := by
        exact_mod_cast hid
      simpa using hid_r
  · push Not at hab
    fin_cases i <;> simp [hab.1, hab.2]

private lemma planeBezoutVecInt_basis_aux {a b c : ℤ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    LinearIndependent ℤ (fun i ↦ AlgebraicGeometry.intToEuclidean 3 (planeBezoutVecInt a b c i)) ∧
      (∀ z : Fin 3 → ℤ, a * z 0 + b * z 1 + c * z 2 = 0 →
        ∃ k₀ k₁ : ℤ, z = k₀ • planeBezoutVecInt a b c 0 + k₁ • planeBezoutVecInt a b c 1) := by
  by_cases hab : a ≠ 0 ∨ b ≠ 0
  · set d : ℤ := (Int.gcd a b : ℤ)
    set g : ℤ := (Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) : ℤ)
    set a' : ℤ := a / g
    set b' : ℤ := b / g
    set c' : ℤ := c / g
    set s : ℤ := Int.gcdA a' b'
    set t : ℤ := Int.gcdB a' b'
    set d' : ℤ := (Int.gcd a' b' : ℤ)
    have hgN_pos : 0 < Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) := by
      have hg0 : Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) ≠ 0 := fun h0 ↦ by
        rcases Nat.gcd_eq_zero_iff.mp h0 with ⟨ha0, hbc0⟩
        rcases Nat.gcd_eq_zero_iff.mp hbc0 with ⟨hb0, hc0⟩
        rcases hne with ha | hb | hc
        · exact ha (Int.natAbs_eq_zero.mp ha0)
        · exact hb (Int.natAbs_eq_zero.mp hb0)
        · exact hc (Int.natAbs_eq_zero.mp hc0)
      exact Nat.pos_of_ne_zero hg0
    have hg_pos : 0 < g := Nat.cast_pos.mpr hgN_pos
    have hdN_pos : 0 < Int.gcd a b := by
      have hd0 : Int.gcd a b ≠ 0 := fun h0 ↦ by
        rcases Int.gcd_eq_zero_iff.mp h0 with ⟨ha0, hb0⟩
        exact hab.elim (· ha0) (· hb0)
      exact Nat.pos_of_ne_zero hd0
    have hd_pos : 0 < d := Nat.cast_pos.mpr hdN_pos
    have hga : g * a' = a := Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
    have hgb : g * b' = b := Int.mul_ediv_cancel'
      (Int.ofNat_dvd_left.mpr ((Nat.gcd_dvd_right a.natAbs _).trans (Nat.gcd_dvd_left _ _)))
    have hgc : g * c' = c := Int.mul_ediv_cancel'
      (Int.ofNat_dvd_left.mpr ((Nat.gcd_dvd_right a.natAbs _).trans (Nat.gcd_dvd_right _ _)))
    have hda : d * (a / d) = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
    have hdb : d * (b / d) = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
    have hd'_pos : 0 < d' := by
      have hd'0 : Int.gcd a' b' ≠ 0 := fun h0 ↦ by
        rcases Int.gcd_eq_zero_iff.mp h0 with ⟨ha'0, hb'0⟩
        rw [ha'0, mul_zero] at hga
        rw [hb'0, mul_zero] at hgb
        exact hab.elim (· hga.symm) (· hgb.symm)
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd'0)
    have hbez : a' * s + b' * t = d' := (Int.gcd_eq_gcd_ab a' b').symm
    have hcop_d'c' : Int.gcd d' c' = 1 := by
      set u : ℕ := Int.gcd d' c'
      have hu_a' : (u : ℤ) ∣ a' :=
        (Int.gcd_dvd_left d' c').trans (Int.gcd_dvd_left a' b')
      have hu_b' : (u : ℤ) ∣ b' :=
        (Int.gcd_dvd_left d' c').trans (Int.gcd_dvd_right a' b')
      have hu_c' : (u : ℤ) ∣ c' := Int.gcd_dvd_right d' c'
      have ha_u : g * (u : ℤ) ∣ a := hga ▸ mul_dvd_mul_left g hu_a'
      have hb_u : g * (u : ℤ) ∣ b := hgb ▸ mul_dvd_mul_left g hu_b'
      have hc_u : g * (u : ℤ) ∣ c := hgc ▸ mul_dvd_mul_left g hu_c'
      have hnat : g.natAbs * u ∣ g.natAbs := Nat.dvd_gcd
        (Int.natCast_dvd.mp (by simpa [Int.natAbs_of_nonneg hg_pos.le] using ha_u))
        (Nat.dvd_gcd
          (Int.natCast_dvd.mp (by simpa [Int.natAbs_of_nonneg hg_pos.le] using hb_u))
          (Int.natCast_dvd.mp (by simpa [Int.natAbs_of_nonneg hg_pos.le] using hc_u)))
      obtain ⟨m, hm⟩ := hnat
      have hu1 : u * m = 1 := Nat.eq_of_mul_eq_mul_left hgN_pos (by
        have hgabs : g.natAbs = Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) :=
          Int.natAbs_natCast _
        rw [← hgabs, ← mul_assoc, mul_one]
        exact hm.symm)
      exact Nat.dvd_one.mp ⟨m, hu1.symm⟩
    set a₁ : ℤ := a / d
    set b₁ : ℤ := b / d
    have hcop_a₁b₁ : Int.gcd a₁ b₁ = 1 := by
      set u : ℕ := Int.gcd a₁ b₁
      have ha_u : d * (u : ℤ) ∣ a := hda ▸ mul_dvd_mul_left d (Int.gcd_dvd_left a₁ b₁)
      have hb_u : d * (u : ℤ) ∣ b := hdb ▸ mul_dvd_mul_left d (Int.gcd_dvd_right a₁ b₁)
      have hnat : d.natAbs * u ∣ d.natAbs := Nat.dvd_gcd
        (Int.natCast_dvd.mp (by simpa [Int.natAbs_of_nonneg hd_pos.le] using ha_u))
        (Int.natCast_dvd.mp (by simpa [Int.natAbs_of_nonneg hd_pos.le] using hb_u))
      obtain ⟨m, hm⟩ := hnat
      have hu1 : u * m = 1 := Nat.eq_of_mul_eq_mul_left hdN_pos (by
        have hdabs : d.natAbs = Int.gcd a b := Int.natAbs_natCast _
        rw [← hdabs, ← mul_assoc, mul_one]
        exact hm.symm)
      exact Nat.dvd_one.mp ⟨m, hu1.symm⟩
    set s₁ : ℤ := Int.gcdA a₁ b₁
    set t₁ : ℤ := Int.gcdB a₁ b₁
    have hbez₁ : a₁ * s₁ + b₁ * t₁ = 1 := by
      have := (Int.gcd_eq_gcd_ab a₁ b₁).symm
      rwa [hcop_a₁b₁, Nat.cast_one] at this
    refine ⟨?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro f hf
      have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) hf
      simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        AlgebraicGeometry.intToEuclidean_apply, planeBezoutVecInt, hab, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zsmul_eq_mul,
        Int.cast_zero, mul_zero, zero_add, Int.cast_neg, Int.cast_natCast, mul_neg,
        neg_eq_zero] at h2
      have hf1 : f 1 = 0 := by
        have hd'_r : (d' : ℝ) ≠ 0 := by exact_mod_cast hd'_pos.ne'
        have h2' : ((f 1 : ℤ) : ℝ) * (d' : ℝ) = 0 := by
          dsimp only [d', a', b', g]
          simpa using h2
        exact_mod_cast (mul_eq_zero.mp h2').resolve_right hd'_r
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) hf
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) hf
      simp only [Fin.sum_univ_two, PiLp.smul_apply, PiLp.zero_apply,
        AlgebraicGeometry.intToEuclidean_apply, planeBezoutVecInt, hab, ↓reduceIte,
        hf1, zero_smul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        zsmul_eq_mul] at h0 h1
      have h0z : f 0 * b₁ = 0 := Int.cast_injective (α := ℝ) (by push_cast; exact h0)
      have h1z : f 0 * a₁ = 0 := by
        simp only [Int.cast_neg, mul_neg, neg_eq_zero] at h1
        exact Int.cast_injective (α := ℝ) (by push_cast; exact h1)
      have hf0 : f 0 = 0 := by
        calc f 0 = f 0 * (a₁ * s₁ + b₁ * t₁) := by rw [hbez₁, mul_one]
          _ = (f 0 * a₁) * s₁ + (f 0 * b₁) * t₁ := by ring
          _ = 0 := by rw [h1z, h0z]; ring
      intro i; fin_cases i <;> assumption
    · intro z hz
      have hz' : a' * z 0 + b' * z 1 + c' * z 2 = 0 := by
        have hmul : g * (a' * z 0 + b' * z 1 + c' * z 2) = 0 := by
          linear_combination (z 0) * hga + (z 1) * hgb + (z 2) * hgc + hz
        exact (mul_eq_zero.mp hmul).resolve_left hg_pos.ne'
      have hd'_dvd_cz : d' ∣ c' * z 2 := by
        refine ⟨-(a' / d' * z 0 + b' / d' * z 1), ?_⟩
        have hda' : d' * (a' / d') = a' := Int.mul_ediv_cancel' (Int.gcd_dvd_left a' b')
        have hdb' : d' * (b' / d') = b' := Int.mul_ediv_cancel' (Int.gcd_dvd_right a' b')
        linear_combination hz' + (z 0) * hda' + (z 1) * hdb'
      have hd'_dvd_z : d' ∣ z 2 := by
        have hcop_is : IsCoprime d' c' := Int.isCoprime_iff_gcd_eq_one.mpr hcop_d'c'
        exact hcop_is.dvd_of_dvd_mul_left hd'_dvd_cz
      obtain ⟨m, hm⟩ := hd'_dvd_z
      let k₁ : ℤ := -m
      let x' : ℤ := z 0 - k₁ * (c' * s)
      let y' : ℤ := z 1 - k₁ * (c' * t)
      have hxy' : a * x' + b * y' = 0 := by
        have hbase : a * (c' * s) + b * (c' * t) + c * (-d') = 0 := by
          linear_combination (c' * s) * hga.symm + (c' * t) * hgb.symm - d' * hgc.symm +
            (g * c') * hbez
        have hz2 : z 2 = k₁ * (-d') := by rw [hm]; dsimp [k₁]; ring
        linear_combination hz - k₁ * hbase + c * (hz2.symm)
      have hxy₁ : a₁ * x' + b₁ * y' = 0 := by
        have hmul : d * (a₁ * x' + b₁ * y') = 0 := by
          linear_combination x' * hda + y' * hdb + hxy'
        exact (mul_eq_zero.mp hmul).resolve_left hd_pos.ne'
      let k₀ : ℤ := t₁ * x' - s₁ * y'
      refine ⟨k₀, k₁, funext fun j ↦ ?_⟩
      simp only [planeBezoutVecInt, hab, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fin_cases j
      · change z 0 = k₀ * b₁ + k₁ * (c' * s)
        calc z 0 = x' + k₁ * (c' * s) := by dsimp [x']; ring
          _ = (a₁ * s₁ + b₁ * t₁) * x' - s₁ * (a₁ * x' + b₁ * y') + k₁ * (c' * s) := by
            rw [hbez₁, hxy₁]; ring
          _ = k₀ * b₁ + k₁ * (c' * s) := by dsimp [k₀]; ring
      · change z 1 = k₀ * (-a₁) + k₁ * (c' * t)
        calc z 1 = y' + k₁ * (c' * t) := by dsimp [y']; ring
          _ = (a₁ * s₁ + b₁ * t₁) * y' - t₁ * (a₁ * x' + b₁ * y') + k₁ * (c' * t) := by
            rw [hbez₁, hxy₁]; ring
          _ = k₀ * (-a₁) + k₁ * (c' * t) := by dsimp [k₀]; ring
      · change z 2 = k₀ * 0 + k₁ * (-d')
        rw [hm]; dsimp [k₁]; ring
  · push Not at hab
    have hnot : ¬ (a ≠ 0 ∨ b ≠ 0) := by tauto
    refine ⟨?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro f hf
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) hf
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) hf
      simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
        AlgebraicGeometry.intToEuclidean_apply, planeBezoutVecInt, hnot, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, zsmul_eq_mul,
        Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero, zero_add] at h0 h1
      have hf0 : f 0 = 0 := Int.cast_injective (α := ℝ) (by simpa using h0)
      have hf1 : f 1 = 0 := Int.cast_injective (α := ℝ) (by simpa using h1)
      intro i; fin_cases i <;> assumption
    · intro z hz
      have hc : c ≠ 0 :=
        (hne.resolve_left (not_not.mpr hab.1)).resolve_left (not_not.mpr hab.2)
      have hz2 : z 2 = 0 := (mul_eq_zero.mp (by simpa [hab.1, hab.2] using hz)).resolve_left hc
      refine ⟨z 0, z 1, funext fun j ↦ ?_⟩
      simp only [planeBezoutVecInt, hnot, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases j <;> simp [hz2]

/-- Explicit Bézout `ℤ`-basis of `ZLattice.planeIntLattice a b c` whenever `a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0`.
When `a ≠ 0 ∨ b ≠ 0`, the basis vectors are `⟨b / gcd a b, -(a / gcd a b), 0⟩` and
`⟨(c / g) * s, (c / g) * t, -gcd (a / g) (b / g)⟩` where `g = gcd(a, b, c)` and
`(a / g) * s + (b / g) * t = gcd(a / g, b / g)`. When `a = 0 ∧ b = 0`, the basis vectors are the
standard horizontal unit vectors `e₀` and `e₁`. -/
noncomputable def planeIntLatticeBasis (a b c : ℤ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Basis (Fin 2) ℤ (planeIntLattice a b c) := by
  let v : Fin 2 → planeIntLattice a b c := fun i ↦
    ⟨⟨AlgebraicGeometry.intToEuclidean 3 (planeBezoutVecInt a b c i),
      planeBezoutVecInt_mem i⟩,
      by simp [PaperLib.EuclideanLattice.mem_stdIntLattice_iff]⟩
  have haux := planeBezoutVecInt_basis_aux hne
  have hli : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    apply Fintype.linearIndependent_iff.mp haux.1 f
    exact congrArg (fun x : planeIntLattice a b c ↦ ((x : planeSubmodule a b c) :
      EuclideanSpace ℝ (Fin 3))) hf
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro ⟨⟨x, hx_plane⟩, hx_int⟩ _
    rw [mem_planeIntLattice_iff, ← SetLike.mem_coe,
      EuclideanLattice.coe_stdIntLattice_eq_range_intToEuclidean] at hx_int
    obtain ⟨z, hz⟩ := hx_int
    have hzx : AlgebraicGeometry.intToEuclidean 3 z = x := hz
    have hz_plane : a * z 0 + b * z 1 + c * z 2 = 0 := by
      rw [mem_planeSubmodule_iff, ← hzx] at hx_plane
      simp only [AlgebraicGeometry.intToEuclidean_apply] at hx_plane
      exact_mod_cast hx_plane
    obtain ⟨k₀, k₁, hzk⟩ := haux.2 z hz_plane
    have hcomb : (⟨⟨x, hx_plane⟩, hx_int⟩ : planeIntLattice a b c) = k₀ • v 0 + k₁ • v 1 := by
      ext j
      have hj := congrFun hzk j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
      have hjr : (x j : ℝ) = ((k₀ * planeBezoutVecInt a b c 0 j +
          k₁ * planeBezoutVecInt a b c 1 j : ℤ) : ℝ) := by
        rw [← hzx, AlgebraicGeometry.intToEuclidean_apply, hj]
      simpa [v] using hjr
    rw [hcomb]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  exact Basis.mk hli hspan

/-- Explicit coordinates of `planeIntLatticeBasis a b c hne 0` when `a ≠ 0 ∨ b ≠ 0`. -/
theorem coe_planeIntLatticeBasis_zero_of_ne {a b c : ℤ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    ((planeIntLatticeBasis a b c hne 0 : planeSubmodule a b c) : EuclideanSpace ℝ (Fin 3)) =
      AlgebraicGeometry.intToEuclidean 3 ![b / (Int.gcd a b : ℤ), -(a / (Int.gcd a b : ℤ)), 0] := by
  simp [planeIntLatticeBasis, planeBezoutVecInt, hab]

/-- Explicit coordinates of `planeIntLatticeBasis a b c hne 1` when `a ≠ 0 ∨ b ≠ 0`. -/
theorem coe_planeIntLatticeBasis_one_of_ne {a b c : ℤ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    ((planeIntLatticeBasis a b c hne 1 : planeSubmodule a b c) : EuclideanSpace ℝ (Fin 3)) =
      let g : ℤ := (Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) : ℤ)
      AlgebraicGeometry.intToEuclidean 3
        ![(c / g) * Int.gcdA (a / g) (b / g), (c / g) * Int.gcdB (a / g) (b / g),
          -(Int.gcd (a / g) (b / g) : ℤ)] := by
  simp [planeIntLatticeBasis, planeBezoutVecInt, hab]

/-- Explicit coordinates of `planeIntLatticeBasis 0 0 c hne` when `a = 0 ∧ b = 0`. -/
theorem coe_planeIntLatticeBasis_of_zero {c : ℤ} (hne : (0 : ℤ) ≠ 0 ∨ (0 : ℤ) ≠ 0 ∨ c ≠ 0) :
    ((planeIntLatticeBasis 0 0 c hne 0 : planeSubmodule 0 0 c) : EuclideanSpace ℝ (Fin 3)) =
        AlgebraicGeometry.intToEuclidean 3 ![1, 0, 0] ∧
      ((planeIntLatticeBasis 0 0 c hne 1 : planeSubmodule 0 0 c) : EuclideanSpace ℝ (Fin 3)) =
        AlgebraicGeometry.intToEuclidean 3 ![0, 1, 0] := by
  simp [planeIntLatticeBasis, planeBezoutVecInt]

/-- Whenever `(a, b, c) ≠ (0, 0, 0)`, `ZLattice.planeIntLattice a b c` is a full `ℤ`-lattice in
`ZLattice.planeSubmodule a b c`. -/
theorem isZLattice_planeIntLattice {a b c : ℤ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    IsZLattice ℝ (planeIntLattice a b c) := by
  let bℤ := planeIntLatticeBasis a b c hne
  have htop : Submodule.span ℝ (planeIntLattice a b c : Set (planeSubmodule a b c)) = ⊤ := by
    refine eq_top_iff.mpr (fun x _ ↦ ?_)
    have hli : LinearIndependent ℝ (fun i ↦ (bℤ i : planeSubmodule a b c)) := by
      have h1 : LinearIndependent ℝ
          (fun i ↦ AlgebraicGeometry.intToEuclidean 3 (planeBezoutVecInt a b c i)) := by
        rw [Fintype.linearIndependent_iff]
        intro f hf
        by_cases hab : a ≠ 0 ∨ b ≠ 0
        · set g : ℤ := (Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) : ℤ)
          set a' : ℤ := a / g; set b' : ℤ := b / g
          set d' : ℤ := (Int.gcd a' b' : ℤ)
          have hg_pos : 0 < g := by
            have hg0 : Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) ≠ 0 := fun h0 ↦ by
              rcases Nat.gcd_eq_zero_iff.mp h0 with ⟨ha0, hbc0⟩
              rcases Nat.gcd_eq_zero_iff.mp hbc0 with ⟨hb0, hc0⟩
              rcases hne with ha | hb | hc
              · exact ha (Int.natAbs_eq_zero.mp ha0)
              · exact hb (Int.natAbs_eq_zero.mp hb0)
              · exact hc (Int.natAbs_eq_zero.mp hc0)
            exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hg0)
          have hd'_pos : 0 < d' := by
            have hga : g * a' = a :=
              Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
            have hgb : g * b' = b := Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr
              ((Nat.gcd_dvd_right a.natAbs _).trans (Nat.gcd_dvd_left _ _)))
            have hd'0 : Int.gcd a' b' ≠ 0 := fun h0 ↦ by
              rcases Int.gcd_eq_zero_iff.mp h0 with ⟨ha'0, hb'0⟩
              rw [ha'0, mul_zero] at hga; rw [hb'0, mul_zero] at hgb
              exact hab.elim (· hga.symm) (· hgb.symm)
            exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd'0)
          have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 2) hf
          simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
            AlgebraicGeometry.intToEuclidean_apply, planeBezoutVecInt, hab, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul,
            Int.cast_zero, mul_zero, zero_add, Int.cast_neg, Int.cast_natCast, mul_neg,
            neg_eq_zero] at h2
          have hf1 : f 1 = 0 := by
            have hd'_r : (d' : ℝ) ≠ 0 := by exact_mod_cast hd'_pos.ne'
            have h2' : f 1 * (d' : ℝ) = 0 := by
              dsimp only [d', a', b', g]
              simpa using h2
            exact (mul_eq_zero.mp h2').resolve_right hd'_r
          have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) hf
          have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) hf
          simp only [Fin.sum_univ_two, PiLp.smul_apply, PiLp.zero_apply,
            AlgebraicGeometry.intToEuclidean_apply, planeBezoutVecInt, hab, ↓reduceIte,
            hf1, zero_smul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
            smul_eq_mul] at h0 h1
          set d : ℤ := (Int.gcd a b : ℤ)
          have hd_pos : 0 < d := by
            have hd0 : Int.gcd a b ≠ 0 := fun h0 ↦ by
              rcases Int.gcd_eq_zero_iff.mp h0 with ⟨ha0, hb0⟩
              exact hab.elim (· ha0) (· hb0)
            exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
          have hda : d * (a / d) = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
          have hdb : d * (b / d) = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
          have hv1_ne : ((b / d : ℤ) : ℝ) ≠ 0 ∨ ((-(a / d) : ℤ) : ℝ) ≠ 0 := by
            by_contra hboth
            push Not at hboth
            have hb_z : b / d = 0 := Int.cast_injective (α := ℝ) (by simpa using hboth.1)
            have ha_z : a / d = 0 := Int.cast_injective (α := ℝ) (by simpa using hboth.2)
            rw [hb_z, mul_zero] at hdb
            rw [ha_z, mul_zero] at hda
            exact hab.elim (· hda.symm) (· hdb.symm)
          have hf0 : f 0 = 0 := by
            rcases hv1_ne with hne0 | hne1
            · exact (mul_eq_zero.mp h0).resolve_right hne0
            · exact (mul_eq_zero.mp h1).resolve_right hne1
          intro i; fin_cases i <;> assumption
        · push Not at hab
          have hnot : ¬ (a ≠ 0 ∨ b ≠ 0) := by tauto
          have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) hf
          have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) hf
          simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
            AlgebraicGeometry.intToEuclidean_apply, planeBezoutVecInt, hnot, ↓reduceIte,
            smul_eq_mul] at h0 h1
          have hf0 : f 0 = 0 := by simpa using h0
          have hf1 : f 1 = 0 := by simpa using h1
          intro i; fin_cases i <;> assumption
      refine LinearIndependent.of_comp (planeSubmodule a b c).subtype ?_
      simpa [Function.comp_def, bℤ, planeIntLatticeBasis] using h1
    have hfin := finrank_planeSubmodule hne
    have hsp : Submodule.span ℝ (Set.range (fun i ↦ (bℤ i : planeSubmodule a b c))) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans (by simp [hfin]))
    have hx_top : x ∈ Submodule.span ℝ (Set.range (fun i ↦ (bℤ i : planeSubmodule a b c))) :=
      hsp.symm ▸ Submodule.mem_top
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ (bℤ i).property) hx_top
  exact ⟨htop⟩

/-- `IsZLattice ℝ` instance for `ZLattice.planeIntLattice a b c` whenever `NeZero c` holds
(for instance on `planeIntLattice 0 0 1`). -/
instance instIsZLatticePlaneIntLatticeOfNeZeroThird {a b c : ℤ} [NeZero c] :
    IsZLattice ℝ (planeIntLattice a b c) :=
  isZLattice_planeIntLattice (Or.inr (Or.inr (NeZero.ne c)))

/-- **Cross-product covolume formula**: for any rank-`2` full `ℤ`-lattice `Λ` inside a subspace
`V ≤ EuclideanSpace ℝ (Fin 3)` and any `ℤ`-basis `b : Basis (Fin 2) ℤ Λ`, the covolume of `Λ`
equals the Euclidean norm of the cross product `((b 0 : V) : ℝ³) × ((b 1 : V) : ℝ³)`. -/
theorem covolume_eq_norm_cross {V : Submodule ℝ (EuclideanSpace ℝ (Fin 3))}
    (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (b : Basis (Fin 2) ℤ Λ) :
    ZLattice.covolume Λ =
      ‖WithLp.toLp 2 (((b 0 : V) : EuclideanSpace ℝ (Fin 3)).ofLp ⨯₃
        ((b 1 : V) : EuclideanSpace ℝ (Fin 3)).ofLp)‖ := by
  let u : EuclideanSpace ℝ (Fin 3) := (b 0 : V)
  let v : EuclideanSpace ℝ (Fin 3) := (b 1 : V)
  have hsq : ZLattice.covolume Λ ^ 2 = ‖WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)‖ ^ 2 := by
    rw [ZLattice.covolume_sq_eq_det_gram Λ b, Matrix.det_fin_two]
    simp only [Matrix.gram_apply]
    have h_inner_eq : ∀ x y : V,
        @inner ℝ V _ x y = ((x : EuclideanSpace ℝ (Fin 3)).ofLp) ⬝ᵥ
          ((y : EuclideanSpace ℝ (Fin 3)).ofLp) := fun x y ↦ by
      change inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) = _
      rw [PiLp.inner_apply, dotProduct]
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
      ring
    rw [h_inner_eq (b 0) (b 0), h_inner_eq (b 1) (b 1), h_inner_eq (b 0) (b 1),
      h_inner_eq (b 1) (b 0)]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    have hnorm_dot :
        (∑ i : Fin 3, @inner ℝ ℝ _ ((WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)) i)
          ((WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)) i)) =
          (u.ofLp ⨯₃ v.ofLp) ⬝ᵥ (u.ofLp ⨯₃ v.ofLp) := by
      rw [dotProduct]
      simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    rw [hnorm_dot, cross_dot_cross]
  have hpos : 0 ≤ ZLattice.covolume Λ := (ZLattice.covolume_pos Λ volume).le
  have hnorm : 0 ≤ ‖WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)‖ := norm_nonneg _
  exact (sq_eq_sq₀ hpos hnorm).mp hsq

/-- **Covolume of a rank-`2` integer plane lattice in `ℝ³`**: for `(a, b, c) ≠ (0, 0, 0)`,
`covolume (planeIntLattice a b c) = √(a² + b² + c²) / gcd(a, b, c)`. -/
theorem covolume_planeIntLattice {a b c : ℤ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ZLattice.covolume (planeIntLattice a b c) =
      Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2) /
        (Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs) : ℝ) := by
  have : IsZLattice ℝ (planeIntLattice a b c) := isZLattice_planeIntLattice hne
  let bℤ := planeIntLatticeBasis a b c hne
  rw [covolume_eq_norm_cross (planeIntLattice a b c) bℤ]
  set gN : ℕ := Nat.gcd a.natAbs (Nat.gcd b.natAbs c.natAbs)
  have hgN_pos : 0 < gN := by
    by_contra h0
    have hgz : gN = 0 := by omega
    rcases Nat.gcd_eq_zero_iff.mp hgz with ⟨ha0, hbc0⟩
    rcases Nat.gcd_eq_zero_iff.mp hbc0 with ⟨hb0, hc0⟩
    rcases hne with ha | hb | hc
    · exact ha (Int.natAbs_eq_zero.mp ha0)
    · exact hb (Int.natAbs_eq_zero.mp hb0)
    · exact hc (Int.natAbs_eq_zero.mp hc0)
  have hg_pos : (0 : ℝ) < (gN : ℝ) := by exact_mod_cast hgN_pos
  by_cases hab : a ≠ 0 ∨ b ≠ 0
  · have hcross : ((bℤ 0 : planeSubmodule a b c) : EuclideanSpace ℝ (Fin 3)).ofLp ⨯₃
        ((bℤ 1 : planeSubmodule a b c) : EuclideanSpace ℝ (Fin 3)).ofLp =
        ![(a : ℝ) / (gN : ℝ), (b : ℝ) / (gN : ℝ), (c : ℝ) / (gN : ℝ)] := by
      rw [show bℤ = planeIntLatticeBasis a b c hne from rfl,
        coe_planeIntLatticeBasis_zero_of_ne hne hab,
        coe_planeIntLatticeBasis_one_of_ne hne hab]
      set g : ℤ := (gN : ℤ)
      set d : ℤ := (Int.gcd a b : ℤ)
      set a' : ℤ := a / g; set b' : ℤ := b / g; set c' : ℤ := c / g
      set d' : ℤ := (Int.gcd a' b' : ℤ)
      set s : ℤ := Int.gcdA a' b'; set t : ℤ := Int.gcdB a' b'
      have hga : g * a' = a := Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
      have hgb : g * b' = b := Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr
        ((Nat.gcd_dvd_right a.natAbs _).trans (Nat.gcd_dvd_left _ _)))
      have hgc : g * c' = c := Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr
        ((Nat.gcd_dvd_right a.natAbs _).trans (Nat.gcd_dvd_right _ _)))
      have hda : d * (a / d) = a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
      have hdb : d * (b / d) = b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
      have hg_gcd : g * d' = d := by
        have h1 : g.natAbs * Int.gcd a' b' = Int.gcd (g * a') (g * b') := by
          simpa [Int.gcd, Int.natAbs_mul] using
            (Nat.gcd_mul_left g.natAbs a'.natAbs b'.natAbs).symm
        rw [hga, hgb] at h1
        have h1z : ((g.natAbs * Int.gcd a' b' : ℕ) : ℤ) = (Int.gcd a b : ℤ) :=
          congrArg (Nat.cast (R := ℤ)) h1
        simpa [g, d', d, Int.natAbs_natCast] using h1z
      have hbez : a' * s + b' * t = d' := (Int.gcd_eq_gcd_ab a' b').symm
      have hg_ne : g ≠ 0 := Int.natCast_ne_zero.mpr hgN_pos.ne'
      have ha_div : (a / d) * d' = a' := by
        have hmul : g * ((a / d) * d') = g * a' := by
          calc g * ((a / d) * d') = (g * d') * (a / d) := by ring
            _ = d * (a / d) := by rw [hg_gcd]
            _ = a := hda
            _ = g * a' := hga.symm
        exact mul_left_cancel₀ hg_ne hmul
      have hb_div : (b / d) * d' = b' := by
        have hmul : g * ((b / d) * d') = g * b' := by
          calc g * ((b / d) * d') = (g * d') * (b / d) := by ring
            _ = d * (b / d) := by rw [hg_gcd]
            _ = b := hdb
            _ = g * b' := hgb.symm
        exact mul_left_cancel₀ hg_ne hmul
      have hbez_div : (b / d) * (c' * t) - (-(a / d)) * (c' * s) = c' := by
        have hd'_pos : 0 < d' := by
          have hd'0 : Int.gcd a' b' ≠ 0 := fun h0 ↦ by
            rcases Int.gcd_eq_zero_iff.mp h0 with ⟨ha'0, hb'0⟩
            rw [ha'0, mul_zero] at hga; rw [hb'0, mul_zero] at hgb
            exact hab.elim (· hga.symm) (· hgb.symm)
          exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd'0)
        have hmul : d' * ((b / d) * (c' * t) - (-(a / d)) * (c' * s)) = d' * c' := by
          calc d' * ((b / d) * (c' * t) - (-(a / d)) * (c' * s))
              = c' * (((a / d) * d') * s + ((b / d) * d') * t) := by ring
            _ = c' * (a' * s + b' * t) := by rw [ha_div, hb_div]
            _ = c' * d' := by rw [hbez]
            _ = d' * c' := mul_comm _ _
        exact mul_left_cancel₀ hd'_pos.ne' hmul
      ext j
      simp only [cross_apply, AlgebraicGeometry.intToEuclidean_def]
      have ha'_r : (a' : ℝ) = (a : ℝ) / (gN : ℝ) := by
        have hga_r : (gN : ℝ) * (a' : ℝ) = (a : ℝ) := by exact_mod_cast hga
        exact eq_div_of_mul_eq hg_pos.ne' (by linarith)
      have hb'_r : (b' : ℝ) = (b : ℝ) / (gN : ℝ) := by
        have hgb_r : (gN : ℝ) * (b' : ℝ) = (b : ℝ) := by exact_mod_cast hgb
        exact eq_div_of_mul_eq hg_pos.ne' (by linarith)
      have hc'_r : (c' : ℝ) = (c : ℝ) / (gN : ℝ) := by
        have hgc_r : (gN : ℝ) * (c' : ℝ) = (c : ℝ) := by exact_mod_cast hgc
        exact eq_div_of_mul_eq hg_pos.ne' (by linarith)
      fin_cases j
      · have h0r : ((-(a / d) * -d' : ℤ) : ℝ) = (a' : ℝ) := by
          exact_mod_cast (by linear_combination ha_div : -(a / d) * -d' = a')
        dsimp only [a', b', d, d', g] at h0r ⊢
        simpa [← ha'_r] using h0r
      · have h1r : (-((b / d) * -d') : ℤ) = b' := by linear_combination hb_div
        have h1r' : ((-((b / d) * -d') : ℤ) : ℝ) = (b' : ℝ) := by exact_mod_cast h1r
        dsimp only [a', b', d, d', g] at h1r' ⊢
        simpa [← hb'_r] using h1r'
      · have h2r : (((b / d) * (c' * t) - (-(a / d)) * (c' * s) : ℤ) : ℝ) = (c' : ℝ) := by
          exact_mod_cast hbez_div
        dsimp only [a', b', c', d, g, s, t] at h2r ⊢
        simpa [← hc'_r] using h2r
    rw [hcross, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs]
    have hsum : ((a : ℝ) / (gN : ℝ)) ^ 2 + ((b : ℝ) / (gN : ℝ)) ^ 2 +
        ((c : ℝ) / (gN : ℝ)) ^ 2 =
        ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2) / (gN : ℝ) ^ 2 := by ring
    rw [hsum, Real.sqrt_div (by positivity), Real.sqrt_sq hg_pos.le]
  · push Not at hab
    obtain ⟨rfl, rfl⟩ := hab
    obtain ⟨h0, h1⟩ := coe_planeIntLatticeBasis_of_zero hne
    have hcross : ((bℤ 0 : planeSubmodule 0 0 c) : EuclideanSpace ℝ (Fin 3)).ofLp ⨯₃
        ((bℤ 1 : planeSubmodule 0 0 c) : EuclideanSpace ℝ (Fin 3)).ofLp =
        ![(0 : ℝ), 0, 1] := by
      rw [show bℤ = planeIntLatticeBasis 0 0 c hne from rfl, h0, h1]
      ext j
      simp only [cross_apply, AlgebraicGeometry.intToEuclidean_def]
      fin_cases j <;> simp
    rw [hcross, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, zero_add, Int.cast_zero]
    norm_num [gN]
    rw [Real.sqrt_sq_eq_abs, div_self (abs_pos.mpr (Int.cast_ne_zero.mpr
      (hne.resolve_left (by simp) |>.resolve_left (by simp)))).ne']

end PlaneLattice

end ZLattice
