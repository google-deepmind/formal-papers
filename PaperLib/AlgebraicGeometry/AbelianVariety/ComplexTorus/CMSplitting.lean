/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Basic
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Isogeny
public import Mathlib.Data.List.TFAE

import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Quadratic Lattice Splitting and Complex Tori of Maximal Endomorphism Rank

This module proves the elementary Borevich–Shafarevich direct-sum decomposition for finitely
generated full-rank `ℤ`-lattices in finite-dimensional vector spaces over quadratic extensions of
`ℚ`, computes homomorphism and endomorphism `ℤ`-ranks for `Fin k`-indexed products and powers of
complex tori, characterizes positive-dimensional complex tori attaining Shimizu's upper bound
`finrank ℤ X.End = 2 * X.dim ^ 2` via complex-multiplication elliptic curves, and provides concrete
`2`-dimensional positive and negative upper-half-plane witnesses under standard Lean axioms.

## Main declarations

- `PaperLib.AlgebraicGeometry.ComplexTorus.quadraticMultiplier`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.mem_quadraticMultiplier_iff`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.exists_quadratic_lattice_inv_sum_eq_one`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.exists_quadratic_lattice_directSum`: multiplier orders,
  four-term invertibility of rank-`2` `ℤ`-lattices over their multiplier orders, and direct-sum
  decomposition of full `ℤ`-lattices over quadratic extensions of `ℚ`.
- `PaperLib.AlgebraicGeometry.ComplexTorus.finrank_hom_finPi_right`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finrank_hom_finPi_left`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finrank_end_finPi`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finrank_end_pow`: homomorphism and endomorphism rank
  formulas for finite products and powers of complex tori.
- `PaperLib.AlgebraicGeometry.ComplexTorus.maximalEndomorphismRank_tfae`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finrank_end_eq_two_mul_dim_sq_iff_areIsogenous_pow`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finrank_end_eq_two_mul_dim_sq_iff_iso_finPi`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.exists_cm_areIsogenous_pow_iff_iso_finPi`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.AreIsogenous.finrank_end_eq_two_mul_dim_sq_iff`:
  equivalence of maximal endomorphism rank, isogeny to a power of a CM elliptic curve, and
  isomorphism to a product of pairwise isogenous CM elliptic curves.
- `PaperLib.AlgebraicGeometry.ComplexTorus.finrank_end_pow_two_ofUpperHalfPlane_I`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finrank_end_ofUpperHalfPlane_cbrt_two_mul_I`,
  `PaperLib.AlgebraicGeometry.ComplexTorus.finrank_end_pow_two_ofUpperHalfPlane_cbrt_two_mul_I`:
  concrete `2`-dimensional CM (`finrank = 8`) and non-CM (`finrank = 4`) upper-half-plane witnesses.

## References

* Robert Auffarth, Jorge Duque Franco, *On the Picard number and the extension degree of period
  matrices of complex tori*, arXiv:2503.21642 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Module Set Topology
open scoped TensorProduct

universe u v

namespace PaperLib.AlgebraicGeometry

namespace ComplexTorus

/-! ### 1. Elementary Borevich–Shafarevich splitting of quadratic lattices -/

private lemma basis_repr_sum_smul {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Fintype ι] (b : Module.Basis ι R M) (c : ι → R) (i : ι) :
    b.repr (∑ j : ι, c j • b j) i = c i := by
  classical
  change FunLike.evalLinearMap R _ i (b.repr (∑ j : ι, c j • b j)) = c i
  rw [map_sum, map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

private lemma submodule_basis_sum_repr {R W ι : Type*} [Ring R] [AddCommGroup W] [Module R W]
    {M : Submodule R W} [Fintype ι] (bM : Module.Basis ι R M) {w : W} (hw : w ∈ M) :
    w = ∑ i : ι, bM.repr ⟨w, hw⟩ i • (bM i : W) := by
  have h := congrArg Subtype.val (bM.sum_repr ⟨w, hw⟩).symm
  rwa [Submodule.coe_sum] at h

private lemma exists_pos_nat_smul_mem_of_mem_span_rat {W : Type*} [AddCommGroup W] [Module ℚ W]
    (M : Submodule ℤ W) {w : W} (hw : w ∈ Submodule.span ℚ (M : Set W)) :
    ∃ N : ℕ, 0 < N ∧ N • w ∈ M := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact ⟨1, Nat.one_pos, by simpa using hx⟩
  | zero => exact ⟨1, Nat.one_pos, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨N₁, hN₁, hxM⟩ := ihx; obtain ⟨N₂, hN₂, hyM⟩ := ihy
    refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, ?_⟩
    rw [nsmul_add, mul_comm N₁ N₂, mul_nsmul', mul_comm N₂ N₁, mul_nsmul']
    exact M.add_mem (M.nsmul_mem hxM N₂) (M.nsmul_mem hyM N₁)
  | smul q x _ ih =>
    obtain ⟨N₁, hN₁, hxM⟩ := ih
    refine ⟨q.den * N₁, Nat.mul_pos q.den_pos hN₁, ?_⟩
    have hq : (q.den : ℚ) * q = (q.num : ℚ) := by rw [mul_comm, Rat.mul_den_eq_num]
    have hsmul : (q.den * N₁) • (q • x) = q.num • (N₁ • x) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
        smul_smul, smul_smul]
      congr 1; push_cast
      calc (q.den : ℚ) * N₁ * q = ((q.den : ℚ) * q) * N₁ := by ring
        _ = q.num * N₁ := by rw [hq]
    rw [hsmul]; exact M.smul_mem q.num hxM

private lemma exists_pos_nat_smul_mem_of_span_rat_top {W : Type*} [AddCommGroup W] [Module ℚ W]
    (M : Submodule ℤ W) (hM : Submodule.span ℚ (M : Set W) = ⊤) (w : W) :
    ∃ N : ℕ, 0 < N ∧ N • w ∈ M :=
  exists_pos_nat_smul_mem_of_mem_span_rat M (hM ▸ Submodule.mem_top)

private lemma module_free_of_submodule_rat_space {W : Type*} [AddCommGroup W] [Module ℚ W]
    (M : Submodule ℤ W) [Module.Finite ℤ M] : Module.Free ℤ M := by
  have _ : IsTorsionFree ℤ M := isTorsionFree_iff_smul_eq_zero.mpr fun z m hzm ↦ by
    have hW : (z : ℚ) • (m : W) = 0 := by
      rw [Int.cast_smul_eq_zsmul]; exact congrArg Subtype.val hzm
    exact (smul_eq_zero.mp hW).imp Int.cast_eq_zero.mp fun hm0 ↦ Subtype.ext hm0
  exact Module.free_of_finite_type_torsion_free'

private def ratBasisOfIntBasis {W : Type*} [AddCommGroup W] [Module ℚ W] (M : Submodule ℤ W)
    (hM : Submodule.span ℚ (M : Set W) = ⊤) {ι : Type*} [Fintype ι] (bM : Module.Basis ι ℤ M) :
    Module.Basis ι ℚ W := by
  classical
  refine Module.Basis.mk (v := fun i ↦ (bM i : W)) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    let D : ℕ := ∏ j : ι, (c j).den
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun j _ ↦ (c j).den_pos).ne'
    have hmul_int : ∀ j : ι, ∃ z : ℤ, (D : ℚ) * c j = z := fun j ↦ by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun m ↦ (c m).den) (Finset.mem_univ j)
      refine ⟨(c j).num * (k : ℤ), ?_⟩
      dsimp only [D]; rw [hk]; push_cast
      rw [show ((c j).den : ℚ) * k * c j = k * (c j * (c j).den) by ring, Rat.mul_den_eq_num]; ring
    choose z hz using hmul_int
    have hsumZ : (∑ j : ι, z j • bM j) = 0 := Subtype.ext <| by
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      calc (∑ j : ι, ((z j • bM j : M) : W))
          = ∑ j : ι, ((D : ℚ) * c j) • (bM j : W) := Finset.sum_congr rfl fun j _ ↦ by
              rw [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℚ, hz j]
        _ = (D : ℚ) • ∑ j : ι, c j • (bM j : W) := by simp_rw [mul_smul, ← Finset.smul_sum]
        _ = 0 := by rw [hc, smul_zero]
    intro i
    have hzi : z i = 0 := (Fintype.linearIndependent_iff.mp bM.linearIndependent) z hsumZ i
    exact (mul_eq_zero.mp (by rw [hz i, hzi, Int.cast_zero] : (D : ℚ) * c i = 0)).resolve_left hD_ne
  · rw [← hM, Submodule.span_le]
    intro w hw; rw [submodule_basis_sum_repr bM hw]
    exact sum_mem fun i _ ↦ by
      rw [← Int.cast_smul_eq_zsmul ℚ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

@[simp]
private lemma ratBasisOfIntBasis_apply {W : Type*} [AddCommGroup W] [Module ℚ W]
    (M : Submodule ℤ W) (hM : Submodule.span ℚ (M : Set W) = ⊤) {ι : Type*} [Fintype ι]
    (bM : Module.Basis ι ℤ M) (i : ι) :
    ratBasisOfIntBasis M hM bM i = (bM i : W) := by simp [ratBasisOfIntBasis]

private lemma mem_iff_ratBasisOfIntBasis_repr_int {W : Type*} [AddCommGroup W] [Module ℚ W]
    (M : Submodule ℤ W) (hM : Submodule.span ℚ (M : Set W) = ⊤) {ι : Type*} [Fintype ι]
    (bM : Module.Basis ι ℤ M) (w : W) :
    w ∈ M ↔ ∀ i : ι, ∃ z : ℤ, (ratBasisOfIntBasis M hM bM).repr w i = z := by
  let bQ := ratBasisOfIntBasis M hM bM
  refine ⟨fun hw i ↦ ?_, fun hz ↦ ?_⟩
  · let c : ι → ℤ := fun j ↦ bM.repr ⟨w, hw⟩ j
    have hm : w = ∑ j : ι, (c j : ℚ) • bQ j := (submodule_basis_sum_repr bM hw).trans <|
      Finset.sum_congr rfl fun j _ ↦ by rw [Int.cast_smul_eq_zsmul, ratBasisOfIntBasis_apply]
    refine ⟨c i, ?_⟩; change bQ.repr w i = _; conv_lhs => rw [hm]
    exact basis_repr_sum_smul bQ _ i
  · choose z hzi using hz
    have hw : w = ∑ j : ι, z j • (bM j : W) := by
      conv_lhs => rw [← bQ.sum_repr w]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [hzi j, Int.cast_smul_eq_zsmul, ratBasisOfIntBasis_apply]
    rw [hw]; exact sum_mem fun j _ ↦ M.smul_mem (z j) (bM j).property

/-- The **multiplier order** `{ α ∈ K | ∀ x ∈ L, α * x ∈ L }` of a `ℤ`-submodule `L` in a field
`K`. -/
def quadraticMultiplier (K : Type*) [Field K] (L : Submodule ℤ K) : Subring K where
  carrier := { α : K | ∀ x ∈ L, α * x ∈ L }
  mul_mem' {α β} hα hβ x hx := by rw [mul_assoc]; exact hα (β * x) (hβ x hx)
  one_mem' x hx := by simpa using hx
  add_mem' {α β} hα hβ x hx := by rw [add_mul]; exact L.add_mem (hα x hx) (hβ x hx)
  zero_mem' x _ := by simp
  neg_mem' {α} hα x hx := by rw [neg_mul]; exact L.neg_mem (hα x hx)

/-- Membership in `quadraticMultiplier K L` holds iff multiplication preserves `L`. -/
@[grind =]
theorem mem_quadraticMultiplier_iff {K : Type*} [Field K] {L : Submodule ℤ K} {α : K} :
    α ∈ quadraticMultiplier K L ↔ ∀ x ∈ L, α * x ∈ L := Iff.rfl

private lemma bezout_three {a b c : ℤ} (h : Int.gcd (Int.gcd a b) c = 1) :
    ∃ u v w : ℤ, u * a + v * b + w * c = 1 := by
  let g₁ : ℤ := Int.gcd a b
  have hg₁ : g₁ = a * Int.gcdA a b + b * Int.gcdB a b := Int.gcd_eq_gcd_ab a b
  have hg₂ : (Int.gcd g₁ c : ℤ) = g₁ * Int.gcdA g₁ c + c * Int.gcdB g₁ c := Int.gcd_eq_gcd_ab g₁ c
  have hcast : (Int.gcd g₁ c : ℤ) = 1 := by exact_mod_cast (show Int.gcd g₁ c = 1 by simpa using h)
  exact ⟨Int.gcdA a b * Int.gcdA g₁ c, Int.gcdB a b * Int.gcdA g₁ c, Int.gcdB g₁ c, by
    linear_combination -hg₁ * Int.gcdA g₁ c - hg₂ + hcast⟩

private lemma bezout_prime_of_not_dvd {w : ℤ} {p : ℕ} (hp : p.Prime) (hndvd : ¬ ((p : ℤ) ∣ w)) :
    ∃ u v : ℤ, u * w + (p : ℤ) * v = 1 := by
  have hcop : Int.gcd w (p : ℤ) = 1 := by
    by_contra hne1
    have hdvd_p : Int.gcd w (p : ℤ) ∣ p := by exact_mod_cast Int.gcd_dvd_right w (p : ℤ)
    rcases hp.eq_one_or_self_of_dvd _ hdvd_p with h1 | hp_eq
    · exact hne1 h1
    · exact hndvd (by rw [← hp_eq]; exact Int.gcd_dvd_left w (p : ℤ))
  have hbez := Int.gcd_eq_gcd_ab w (p : ℤ)
  rw [hcop, Nat.cast_one] at hbez
  exact ⟨Int.gcdA w (p : ℤ), Int.gcdB w (p : ℤ), by linarith⟩

private def ratBasisOneTau {K : Type*} [Field K] [CharZero K] (hK : Module.finrank ℚ K = 2)
    {τ : K} (hτ : ∀ q : ℚ, (q : K) ≠ τ) : Module.Basis (Fin 2) ℚ K := by
  have _ : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
  refine basisOfLinearIndependentOfCardEqFinrank (b := ![1, τ]) ?_ (by simp [hK])
  rw [Fintype.linearIndependent_iff]; intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
  by_cases hc1 : c 1 = 0
  · have hc0 : c 0 = 0 := by
      rwa [hc1, zero_smul, add_zero, Rat.smul_one_eq_cast, Rat.cast_eq_zero] at hc
    intro i; fin_cases i <;> assumption
  · exfalso
    have hc1K : (c 1 : K) ≠ 0 := Rat.cast_ne_zero.mpr hc1
    have hlin : (c 0 : K) + (c 1 : K) * τ = 0 := by simpa [Rat.smul_def] using hc
    exact hτ (-(c 0 / c 1))
      (by push_cast; rw [← neg_div, div_eq_iff hc1K]; linear_combination -hlin)

@[simp]
private lemma ratBasisOneTau_zero {K : Type*} [Field K] [CharZero K] (hK : Module.finrank ℚ K = 2)
    {τ : K} (hτ : ∀ q : ℚ, (q : K) ≠ τ) : ratBasisOneTau hK hτ 0 = 1 := by simp [ratBasisOneTau]

@[simp]
private lemma ratBasisOneTau_one {K : Type*} [Field K] [CharZero K] (hK : Module.finrank ℚ K = 2)
    {τ : K} (hτ : ∀ q : ℚ, (q : K) ≠ τ) : ratBasisOneTau hK hτ 1 = τ := by simp [ratBasisOneTau]

private lemma span_rat_eq_top_of_ne_zero_mul {K : Type*} [Field K] [CharZero K]
    (hK : Module.finrank ℚ K = 2) {η : K} (hη_irr : ∀ q : ℚ, (q : K) ≠ η) {I : Submodule ℤ K}
    {z₀ : K} (hz₀ : z₀ ∈ I) (hz₀_ne : z₀ ≠ 0) (hηz : η * z₀ ∈ I) :
    Submodule.span ℚ (I : Set K) = ⊤ := by
  have _ : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
  let bη := ratBasisOneTau hK hη_irr
  have hli : LinearIndependent ℚ ![z₀, η * z₀] := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    rw [Fin.sum_univ_two] at hc
    have hfac : (c 0 • (1 : K) + c 1 • η) * z₀ = 0 := by
      simpa [Rat.smul_def, add_mul, mul_assoc] using hc
    exact (Fintype.linearIndependent_iff.mp bη.linearIndependent) c
      (by simpa [Fin.sum_univ_two, bη] using (mul_eq_zero.mp hfac).resolve_right hz₀_ne)
  let bz := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hK])
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx := (bz.sum_repr x).symm; rw [Fin.sum_univ_two] at hx; rw [hx]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simpa [bz] using hz₀)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simpa [bz] using hηz)))

private lemma exists_prim_quad_eq_zero {K : Type*} [Field K] [CharZero K]
    (hK : Module.finrank ℚ K = 2) {τ : K} (hτ : ∀ q : ℚ, (q : K) ≠ τ) :
    ∃ a b c : ℤ, 0 < a ∧ Int.gcd (Int.gcd a b) c = 1 ∧
      (a : K) * τ ^ 2 + (b : K) * τ + (c : K) = 0 := by
  let bτ := ratBasisOneTau hK hτ
  let r₀ : ℚ := bτ.repr (τ ^ 2) 0; let r₁ : ℚ := bτ.repr (τ ^ 2) 1
  have hsq : τ ^ 2 = (r₀ : K) + (r₁ : K) * τ := by
    have h := (bτ.sum_repr (τ ^ 2)).symm
    rw [Fin.sum_univ_two, ratBasisOneTau_zero, ratBasisOneTau_one] at h
    simpa [r₀, r₁, Rat.smul_def] using h
  let D : ℕ := r₀.den * r₁.den
  have hD_pos : 0 < (D : ℤ) := by exact_mod_cast Nat.mul_pos r₀.den_pos r₁.den_pos
  let A₀ : ℤ := D; let B₀ : ℤ := -(r₁.num * (r₀.den : ℤ)); let C₀ : ℤ := -(r₀.num * (r₁.den : ℤ))
  have hEq₀ : (A₀ : K) * τ ^ 2 + (B₀ : K) * τ + (C₀ : K) = 0 := by
    have hr₁ : (A₀ : K) * (r₁ : K) = -(B₀ : K) := by
      exact_mod_cast (show (A₀ : ℚ) * r₁ = -B₀ by
        dsimp [A₀, B₀, D]; push_cast
        rw [show (r₀.den : ℚ) * r₁.den * r₁ = r₀.den * (r₁ * r₁.den) by ring, Rat.mul_den_eq_num]
        ring)
    have hr₀ : (A₀ : K) * (r₀ : K) = -(C₀ : K) := by
      exact_mod_cast (show (A₀ : ℚ) * r₀ = -C₀ by
        dsimp [A₀, C₀, D]; push_cast
        rw [show (r₀.den : ℚ) * r₁.den * r₀ = r₁.den * (r₀ * r₀.den) by ring, Rat.mul_den_eq_num]
        ring)
    rw [hsq]; linear_combination hr₀ + hr₁ * τ
  let g : ℕ := Int.gcd (Int.gcd A₀ B₀) C₀
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ by
    have hg1 : (Int.gcd A₀ B₀ : ℤ) = 0 := by exact_mod_cast (Int.gcd_eq_zero_iff.mp hg0).1
    have hA0 : A₀ = 0 := (Int.gcd_eq_zero_iff.mp (by exact_mod_cast hg1)).1; omega
  obtain ⟨a, ha⟩ := Int.dvd_trans (Int.gcd_dvd_left (Int.gcd A₀ B₀) C₀) (Int.gcd_dvd_left A₀ B₀)
  obtain ⟨b, hb⟩ := Int.dvd_trans (Int.gcd_dvd_left (Int.gcd A₀ B₀) C₀) (Int.gcd_dvd_right A₀ B₀)
  obtain ⟨c, hc⟩ := Int.gcd_dvd_right (Int.gcd A₀ B₀) C₀
  have ha_pos : 0 < a := by
    have hgZ_pos : 0 < (g : ℤ) := by exact_mod_cast hg_pos
    nlinarith [hD_pos, ha]
  have hgcd1 : Int.gcd (Int.gcd a b) c = 1 := by
    let d : ℕ := Int.gcd (Int.gcd a b) c
    have hdA : ((g * d : ℕ) : ℤ) ∣ A₀ := Nat.cast_mul (α := ℤ) g d ▸
      ha ▸ mul_dvd_mul_left _ (Int.dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left a b))
    have hdB : ((g * d : ℕ) : ℤ) ∣ B₀ := Nat.cast_mul (α := ℤ) g d ▸
      hb ▸ mul_dvd_mul_left _ (Int.dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right a b))
    have hdC : ((g * d : ℕ) : ℤ) ∣ C₀ :=
      Nat.cast_mul (α := ℤ) g d ▸ hc ▸ mul_dvd_mul_left _ (Int.gcd_dvd_right _ _)
    obtain ⟨k, hk⟩ := Int.dvd_gcd (Int.ofNat_dvd.mpr (Int.dvd_gcd hdA hdB)) hdC
    exact Nat.eq_one_of_mul_eq_one_right (Nat.eq_of_mul_eq_mul_left hg_pos (by linarith))
  refine ⟨a, b, c, ha_pos, hgcd1, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hg_pos.ne') ?_⟩
  have haK : (A₀ : K) = (g : K) * (a : K) := by exact_mod_cast ha
  have hbK : (B₀ : K) = (g : K) * (b : K) := by exact_mod_cast hb
  have hcK : (C₀ : K) = (g : K) * (c : K) := by exact_mod_cast hc
  rw [mul_zero]; rw [haK, hbK, hcK] at hEq₀; linear_combination hEq₀

private lemma quadraticMultiplier_basis_and_inv {K : Type*} [Field K] [CharZero K]
    (hK : Module.finrank ℚ K = 2) (L : Submodule ℤ K) [Module.Finite ℤ L]
    (hL : Submodule.span ℚ (L : Set K) = ⊤) :
    (∃ (ω : K) (t n : ℤ), (∀ q : ℚ, (q : K) ≠ ω) ∧ ω ^ 2 = (t : K) * ω - (n : K) ∧
      ∀ x : K, x ∈ quadraticMultiplier K L ↔ ∃ r s : ℤ, x = (r : K) + (s : K) * ω) ∧
    (∃ (x y : Fin 4 → K),
      (∀ k, x k ∈ L ∧ ∀ z ∈ L, y k * z ∈ quadraticMultiplier K L) ∧ ∑ k, y k * x k = 1) := by
  have _ : Module.Free ℤ L := module_free_of_submodule_rat_space L
  have _ : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
  let b₀ := Module.Free.chooseBasis ℤ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = 2 := by
    rw [← Module.finrank_eq_card_basis (ratBasisOfIntBasis L hL b₀), hK]
  let bL : Module.Basis (Fin 2) ℤ L := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  let bQ : Module.Basis (Fin 2) ℚ K := ratBasisOfIntBasis L hL bL
  let α : K := bL 0; let β : K := bL 1
  have hα_mem : α ∈ L := (bL 0).property; have hβ_mem : β ∈ L := (bL 1).property
  have hL_mem : ∀ z : K, z ∈ L ↔ ∃ m n : ℤ, z = (m : K) * α + (n : K) * β := fun z ↦
    ⟨fun hz ↦ ⟨bL.repr ⟨z, hz⟩ 0, bL.repr ⟨z, hz⟩ 1, by
      have hrepr := submodule_basis_sum_repr bL hz; rw [Fin.sum_univ_two] at hrepr
      simpa [α, β, zsmul_eq_mul] using hrepr⟩,
     fun ⟨m, n, h⟩ ↦ h ▸ by
      simpa [zsmul_eq_mul] using L.add_mem (L.smul_mem m hα_mem) (L.smul_mem n hβ_mem)⟩
  have hα_ne : α ≠ 0 := fun h0 ↦ (bQ.linearIndependent.ne_zero 0) (by simpa [bQ, α] using h0)
  let τ : K := β / α
  have hβ_eq : β = α * τ := by dsimp [τ]; rw [mul_div_cancel₀ _ hα_ne]
  have hτ_irr : ∀ q : ℚ, (q : K) ≠ τ := fun q hq ↦ by
    have hdep : (-q) • bQ 0 + (1 : ℚ) • bQ 1 = 0 := by
      rw [ratBasisOfIntBasis_apply, ratBasisOfIntBasis_apply]
      change (-q : ℚ) • α + (1 : ℚ) • β = 0
      simp only [one_smul, neg_smul, Rat.smul_def]; rw [hβ_eq, ← hq]; ring
    have h1 := (Fintype.linearIndependent_iff.mp bQ.linearIndependent) ![-q, 1]
      (by simpa [Fin.sum_univ_two] using hdep) 1
    norm_num at h1
  obtain ⟨a, b, c, ha_pos, hgcd, hquad⟩ := exists_prim_quad_eq_zero hK hτ_irr
  have ha_ne : (a : K) ≠ 0 := Int.cast_ne_zero.mpr ha_pos.ne'
  let ω : K := (a : K) * τ
  have hω_irr : ∀ q : ℚ, (q : K) ≠ ω := fun q hq ↦
    hτ_irr (q / a) (by push_cast; rw [div_eq_iff ha_ne, mul_comm]; exact hq)
  have hω_sq : ω ^ 2 = ((-b : ℤ) : K) * ω - ((a * c : ℤ) : K) := by
    dsimp [ω]; push_cast; linear_combination (a : K) * hquad
  have hO_iff : ∀ x : K, x ∈ quadraticMultiplier K L ↔ ∃ r s : ℤ, x = (r : K) + (s : K) * ω := by
    refine fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨m, n', hxα⟩ := (hL_mem (x * α)).mp (hx α hα_mem)
      have hx_eq : x = (m : K) + (n' : K) * τ := mul_right_cancel₀ hα_ne (by rw [hxα, hβ_eq]; ring)
      obtain ⟨u₀, v₀, hxβ⟩ := (hL_mem (x * β)).mp (hx β hβ_mem)
      have hxτ_eq : ((m : K) + (n' : K) * τ) * τ = (u₀ : K) + (v₀ : K) * τ :=
        mul_right_cancel₀ hα_ne (by
          rw [show ((m : K) + (n' : K) * τ) * τ * α = x * β by rw [← hx_eq, hβ_eq]; ring,
            hxβ, hβ_eq]; ring)
      have hτ2 : τ ^ 2 = (-(c : K) / (a : K)) + (-(b : K) / (a : K)) * τ := by
        rw [div_mul_eq_mul_div, ← add_div, eq_div_iff ha_ne]; linear_combination hquad
      let bτ := ratBasisOneTau hK hτ_irr
      have hlin : ((-(n' * c : ℤ) / (a : ℚ) - u₀ : ℚ) : K) +
          (((m - v₀ : ℤ) - (n' * b : ℤ) / (a : ℚ) : ℚ) : K) * τ = 0 := by
        push_cast; linear_combination hxτ_eq - (n' : K) * hτ2
      have hli := (Fintype.linearIndependent_iff.mp bτ.linearIndependent)
        ![-(n' * c : ℤ) / (a : ℚ) - u₀, (m - v₀ : ℤ) - (n' * b : ℤ) / (a : ℚ)]
        (by simpa [Fin.sum_univ_two, bτ, Rat.smul_def] using hlin)
      have hc0 := hli 0; have hc1 := hli 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc0 hc1
      have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha_pos.ne'
      have hdvd_c : a ∣ n' * c := ⟨-u₀, by
        exact_mod_cast (show ((n' * c : ℤ) : ℚ) = (a : ℚ) * (-u₀ : ℤ) by
          field_simp [haQ] at hc0; push_cast at hc0 ⊢; linarith)⟩
      have hdvd_b : a ∣ n' * b := ⟨m - v₀, by
        exact_mod_cast (show ((n' * b : ℤ) : ℚ) = (a : ℚ) * (m - v₀ : ℤ) by
          field_simp [haQ] at hc1; push_cast at hc1 ⊢; linarith)⟩
      obtain ⟨u₁, v₁, w₁, hbez⟩ := bezout_three hgcd
      have hdvd_n' : a ∣ n' := by
        rw [show n' = u₁ * (n' * a) + v₁ * (n' * b) + w₁ * (n' * c) by
          linear_combination -n' * hbez]
        exact dvd_add (dvd_add ⟨u₁ * n', by ring⟩ (hdvd_b.mul_left v₁)) (hdvd_c.mul_left w₁)
      obtain ⟨s, rfl⟩ := hdvd_n'
      exact ⟨m, s, by dsimp [ω]; rw [hx_eq]; push_cast; ring⟩
    · rintro ⟨r, s, rfl⟩ z hz
      obtain ⟨m, n, rfl⟩ := (hL_mem z).mp hz
      refine (hL_mem _).mpr ⟨r * m - s * n * c, r * n + s * m * a - s * n * b, ?_⟩
      change ((r : K) + (s : K) * ((a : K) * τ)) * ((m : K) * α + (n : K) * β) = _
      rw [hβ_eq]; push_cast; linear_combination (s : K) * (n : K) * α * hquad
  refine ⟨⟨ω, -b, a * c, hω_irr, hω_sq, hO_iff⟩, ?_⟩
  let y₁ : K := (a : K) / α; let y₂ : K := (-(b : K) - ω) / α
  have hy₁ : ∀ z ∈ L, y₁ * z ∈ quadraticMultiplier K L := fun z hz ↦ by
    obtain ⟨m, n, rfl⟩ := (hL_mem z).mp hz
    refine (hO_iff _).mpr ⟨a * m, n, ?_⟩
    change ((a : K) / α) * ((m : K) * α + (n : K) * β) = (↑(a * m) : K) + (n : K) * ((a : K) * τ)
    rw [hβ_eq]; field_simp [hα_ne]; push_cast; ring
  have hy₂ : ∀ z ∈ L, y₂ * z ∈ quadraticMultiplier K L := fun z hz ↦ by
    obtain ⟨m, n, rfl⟩ := (hL_mem z).mp hz
    refine (hO_iff _).mpr ⟨-b * m + c * n, -m, ?_⟩
    change ((-(b : K) - (a : K) * τ) / α) * ((m : K) * α + (n : K) * β) =
      (↑(-b * m + c * n) : K) + (↑(-m) : K) * ((a : K) * τ)
    rw [hβ_eq]; field_simp [hα_ne]; push_cast; linear_combination -(n : K) * hquad
  have hmul_int (m : ℤ) {y : K} (hy : ∀ z ∈ L, y * z ∈ quadraticMultiplier K L) :
      ∀ z ∈ L, ((m : K) * y) * z ∈ quadraticMultiplier K L := fun z hz ↦
    mul_assoc (m : K) y z ▸
      (quadraticMultiplier K L).mul_mem ((hO_iff m).mpr ⟨m, 0, by simp⟩) (hy z hz)
  obtain ⟨u, v, w, hbez⟩ := bezout_three hgcd
  let xVec : Fin 4 → K := ![α, β, α, β]
  let yVec : Fin 4 → K := ![(u : K) * y₁, ((-v : ℤ) : K) * y₁, ((-v : ℤ) : K) * y₂, (w : K) * y₂]
  refine ⟨xVec, yVec, fun k ↦ ?_, ?_⟩
  · fin_cases k
    exacts [⟨hα_mem, hmul_int u hy₁⟩, ⟨hβ_mem, hmul_int (-v) hy₁⟩,
      ⟨hα_mem, hmul_int (-v) hy₂⟩, ⟨hβ_mem, hmul_int w hy₂⟩]
  · rw [Fin.sum_univ_four]
    simp only [xVec, yVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Int.cast_neg]
    have h1 : y₁ * α = (a : K) := div_mul_cancel₀ _ hα_ne
    have h2 : y₁ * β = ω := by
      change ((a : K) / α) * β = (a : K) * τ; rw [hβ_eq]; field_simp [hα_ne]
    have h3 : y₂ * α = -(b : K) - ω := div_mul_cancel₀ _ hα_ne
    have h4 : y₂ * β = (c : K) := by
      change ((-(b : K) - (a : K) * τ) / α) * β = (c : K)
      rw [hβ_eq]; field_simp [hα_ne]; linear_combination -hquad
    have hbezK : (u : K) * (a : K) + (v : K) * (b : K) + (w : K) * (c : K) = 1 := by
      exact_mod_cast hbez
    linear_combination (u : K) * h1 - (v : K) * h2 - (v : K) * h3 + (w : K) * h4 + hbezK

/-- **Invertibility of rank-`2` quadratic lattices over their multiplier orders**: for any finitely
generated `ℤ`-submodule `L` spanning a quadratic extension `K / ℚ` over `ℚ`, there exist finitely
many elements `x_k ∈ L` and dual elements `y_k ∈ K` multiplying `L` into `quadraticMultiplier K L`
such that `∑ k, y_k * x_k = 1`. -/
theorem exists_quadratic_lattice_inv_sum_eq_one {K : Type*} [Field K] [CharZero K]
    (hK : Module.finrank ℚ K = 2) (L : Submodule ℤ K) [Module.Finite ℤ L]
    (hL : Submodule.span ℚ (L : Set K) = ⊤) :
    ∃ (s : ℕ) (x y : Fin s → K),
      (∀ k, x k ∈ L ∧ ∀ z ∈ L, y k * z ∈ quadraticMultiplier K L) ∧ ∑ k, y k * x k = 1 :=
  let ⟨x, y, hxy, hsum⟩ := (quadraticMultiplier_basis_and_inv hK L hL).2
  ⟨4, x, y, hxy, hsum⟩

private lemma exists_monic_quad_of_mem_quadraticMultiplier {K : Type*} [Field K] [CharZero K]
    (hK : Module.finrank ℚ K = 2) (L : Submodule ℤ K) [Module.Finite ℤ L]
    (hL : Submodule.span ℚ (L : Set K) = ⊤) {ξ : K} (hξ : ξ ∈ quadraticMultiplier K L) :
    ∃ T N : ℤ, ξ ^ 2 - (T : K) * ξ + (N : K) = 0 := by
  obtain ⟨ω, t, n, _, hω_sq, hO_iff⟩ := (quadraticMultiplier_basis_and_inv hK L hL).1
  obtain ⟨r, s, rfl⟩ := (hO_iff ξ).mp hξ
  refine ⟨2 * r + s * t, r ^ 2 + r * s * t + s ^ 2 * n, ?_⟩
  push_cast; linear_combination (s : K) ^ 2 * hω_sq

private lemma rat_eq_int_of_monic_quad {q : ℚ} {T N : ℤ}
    (hq : q ^ 2 - (T : ℚ) * q + (N : ℚ) = 0) : ∃ z : ℤ, q = z := by
  have hmul : (q.den : ℚ) ^ 2 * (q ^ 2 - (T : ℚ) * q + (N : ℚ)) = 0 := by rw [hq, mul_zero]
  have hnum : (q.den : ℚ) * q = q.num := by rw [mul_comm, Rat.mul_den_eq_num]
  have hZ_rat : ((q.num ^ 2 - T * q.num * (q.den : ℤ) + N * (q.den : ℤ) ^ 2 : ℤ) : ℚ) = 0 := by
    push_cast
    linear_combination hmul - ((q.den : ℚ) * q + q.num - (T : ℚ) * (q.den : ℚ)) * hnum
  have hZ : q.num ^ 2 - T * q.num * (q.den : ℤ) + N * (q.den : ℤ) ^ 2 = 0 := by
    exact_mod_cast hZ_rat
  have hdvdZ : (q.den : ℤ) ∣ q.num ^ 2 := ⟨T * q.num - N * q.den, by linear_combination hZ⟩
  have hdvdN : q.den ∣ q.num.natAbs ^ 2 := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvdZ
  have hden1 : q.den = 1 := Nat.eq_one_of_dvd_coprimes (q.reduced.symm.pow_right 2) dvd_rfl hdvdN
  exact ⟨q.num, by rw [← q.num_div_den, hden1]; simp⟩

private lemma quadraticMultiplier_eq_of_no_prime_obstruction {K : Type*} [Field K] [CharZero K]
    (hK : Module.finrank ℚ K = 2) {R I₁ : Submodule ℤ K} [Module.Finite ℤ R]
    {η : K} {t n : ℤ} (hη_irr : ∀ q : ℚ, (q : K) ≠ η)
    (hη_sq : η ^ 2 = (t : K) * η - (n : K))
    (hR_iff : ∀ x : K, x ∈ R ↔ ∃ r s : ℤ, x = (r : K) + (s : K) * η)
    (hI_le : I₁ ≤ R) (hI_ne : ∃ z ∈ I₁, z ≠ 0)
    (hI_mul : ∀ r ∈ R, ∀ z ∈ I₁, r * z ∈ I₁)
    (hno_bad : ∀ (p : ℕ) (c : Fin p), p.Prime →
      (p : ℤ) ∣ (2 * (c : ℤ) + t) → (p : ℤ) ^ 2 ∣ ((c : ℤ) ^ 2 + t * (c : ℤ) + n) →
      ∃ z ∈ I₁, (((c : K) + η) / (p : K)) * z ∉ R) :
    ∀ x : K, x ∈ quadraticMultiplier K I₁ ↔ x ∈ R := by
  have _ : Module.Finite ℤ I₁ := Module.Finite.of_injective (Submodule.inclusion hI_le)
    (Submodule.inclusion_injective hI_le)
  have hη_mem : η ∈ R := (hR_iff η).mpr ⟨0, 1, by simp⟩
  have h1_mem : (1 : K) ∈ R := (hR_iff 1).mpr ⟨1, 0, by simp⟩
  let bη := ratBasisOneTau hK hη_irr
  have hR_span : Submodule.span ℚ (R : Set K) = ⊤ :=
    span_rat_eq_top_of_ne_zero_mul hK hη_irr h1_mem one_ne_zero (by simpa using hη_mem)
  obtain ⟨z₀, hz₀, hz₀_ne⟩ := hI_ne
  have hI_span : Submodule.span ℚ (I₁ : Set K) = ⊤ :=
    span_rat_eq_top_of_ne_zero_mul hK hη_irr hz₀ hz₀_ne (hI_mul η hη_mem z₀ hz₀)
  have hR_sub_O : ∀ r ∈ R, r ∈ quadraticMultiplier K I₁ := fun r hr z hz ↦ hI_mul r hr z hz
  refine fun β ↦ ⟨fun hβ ↦ ?_, hR_sub_O β⟩
  by_contra hβ_not; classical
  have hex_d : ∃ d : ℕ, 0 < d ∧ (d : K) * β ∈ R := by
    obtain ⟨N, hN, hN_mem⟩ := exists_pos_nat_smul_mem_of_span_rat_top R hR_span β
    exact ⟨N, hN, by simpa [nsmul_eq_mul] using hN_mem⟩
  let d : ℕ := Nat.find hex_d
  have hd_spec : 0 < d ∧ (d : K) * β ∈ R := Nat.find_spec hex_d
  have hd_ge2 : 2 ≤ d := by
    have hd_ne1 : d ≠ 1 := fun h1 ↦ hβ_not (by simpa [h1] using hd_spec.2)
    have hd_pos := hd_spec.1; omega
  let p : ℕ := d.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, hdq⟩ := Nat.minFac_dvd d
  have hq_pos : 0 < q := by by_contra hq0; simp [Nat.eq_zero_of_not_pos hq0] at hdq; omega
  have hq_lt : q < d := by have := hp_prime.one_lt; nlinarith
  let ξ : K := (q : K) * β
  have hξ_not_R : ξ ∉ R := fun hξR ↦ Nat.find_min hex_d hq_lt ⟨hq_pos, hξR⟩
  have hξ_O : ξ ∈ quadraticMultiplier K I₁ :=
    (quadraticMultiplier K I₁).mul_mem (hR_sub_O _ ((hR_iff q).mpr ⟨q, 0, by simp⟩)) hβ
  have hpξ_mem : (p : K) * ξ ∈ R := by
    rw [show (p : K) * ξ = (d : K) * β by dsimp [ξ]; rw [hdq]; push_cast; ring]; exact hd_spec.2
  obtain ⟨u', v', hpξ_eq⟩ := (hR_iff ((p : K) * ξ)).mp hpξ_mem
  have hpK_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have hp_not_dvd_v : ¬ ((p : ℤ) ∣ v') := by
    rintro ⟨b', rfl⟩
    have hdiff_O : ξ - (b' : K) * η ∈ quadraticMultiplier K I₁ :=
      (quadraticMultiplier K I₁).sub_mem hξ_O (hR_sub_O _ ((hR_iff _).mpr ⟨0, b', by simp⟩))
    have hdiff_eq : ξ - (b' : K) * η = ((u' : ℚ) / (p : ℚ) : K) := by
      push_cast at hpξ_eq ⊢; rw [eq_div_iff hpK_ne]; linear_combination hpξ_eq
    obtain ⟨T₀, N₀, hmonic⟩ := exists_monic_quad_of_mem_quadraticMultiplier hK I₁ hI_span hdiff_O
    rw [hdiff_eq] at hmonic
    obtain ⟨a', ha'⟩ := rat_eq_int_of_monic_quad (by exact_mod_cast hmonic)
    exact hξ_not_R <| (hR_iff ξ).mpr ⟨a', b', by
      have ha'K : ((u' : ℚ) / (p : ℚ) : K) = (a' : K) := by exact_mod_cast ha'
      linear_combination hdiff_eq + ha'K⟩
  obtain ⟨inv_v, k_p, hbez_pv⟩ := bezout_prime_of_not_dvd hp_prime hp_not_dvd_v
  let c_int : ℤ := (inv_v * u') % (p : ℤ); let q_int : ℤ := (inv_v * u') / (p : ℤ)
  have hpZ_pos : 0 < (p : ℤ) := by exact_mod_cast hp_prime.pos
  have hc_nonneg : 0 ≤ c_int := Int.emod_nonneg _ hpZ_pos.ne'
  have hc_lt : c_int < (p : ℤ) := Int.emod_lt_of_pos _ hpZ_pos
  let c : Fin p := ⟨c_int.toNat, by omega⟩
  have hdiv_mod : inv_v * u' = (p : ℤ) * q_int + (c : ℤ) := by
    rw [show (c : ℤ) = c_int from Int.toNat_of_nonneg hc_nonneg]
    exact (Int.mul_ediv_add_emod (inv_v * u') (p : ℤ)).symm
  let ξ_p : K := ((c : K) + η) / (p : K)
  have hξ_p_eq : ξ_p = (inv_v : K) * ξ - (q_int : K) + (k_p : K) * η := by
    change ((c : K) + η) / (p : K) = (inv_v : K) * ξ - (q_int : K) + (k_p : K) * η
    rw [div_eq_iff hpK_ne]
    have hdivK : (inv_v : K) * (u' : K) = (p : K) * (q_int : K) + (c : K) := by
      exact_mod_cast hdiv_mod
    have hbezK : (inv_v : K) * (v' : K) + (p : K) * (k_p : K) = 1 := by exact_mod_cast hbez_pv
    dsimp only [ξ] at hpξ_eq ⊢; linear_combination -(inv_v : K) * hpξ_eq - hdivK - hbezK * η
  have hξ_p_O : ξ_p ∈ quadraticMultiplier K I₁ := hξ_p_eq ▸
    (quadraticMultiplier K I₁).add_mem
      ((quadraticMultiplier K I₁).sub_mem
        ((quadraticMultiplier K I₁).mul_mem
          (hR_sub_O _ ((hR_iff _).mpr ⟨inv_v, 0, by simp⟩)) hξ_O)
        (hR_sub_O _ ((hR_iff _).mpr ⟨q_int, 0, by simp⟩)))
      (hR_sub_O _ ((hR_iff _).mpr ⟨0, k_p, by simp⟩))
  obtain ⟨T_c, N_c, hquad_c⟩ := exists_monic_quad_of_mem_quadraticMultiplier hK I₁ hI_span hξ_p_O
  have hpξp : (p : K) * ξ_p = (c : K) + η := mul_div_cancel₀ _ hpK_ne
  let A_int : ℤ := n - (c : ℤ) ^ 2 + (p : ℤ) * T_c * (c : ℤ) - (p : ℤ) ^ 2 * N_c
  let B_int : ℤ := (p : ℤ) * T_c - (2 * (c : ℤ) + t)
  have hrel_K : (A_int : K) + (B_int : K) * η = 0 := by
    dsimp [A_int, B_int]; push_cast
    linear_combination hη_sq - (p : K) ^ 2 * hquad_c +
      ((p : K) * ξ_p + (c : K) + η - (p : K) * (T_c : K)) * hpξp
  have hli_c := (Fintype.linearIndependent_iff.mp bη.linearIndependent) ![A_int, B_int]
    (by simpa [Fin.sum_univ_two, bη, Rat.smul_def] using hrel_K)
  have hB0 : B_int = 0 := by simpa using hli_c 1
  have hA0 : A_int = 0 := by simpa using hli_c 0
  have hp_T_eq : (p : ℤ) * T_c = 2 * (c : ℤ) + t := by dsimp [B_int] at hB0; linarith
  have hdvd2 : (p : ℤ) ^ 2 ∣ ((c : ℤ) ^ 2 + t * (c : ℤ) + n) :=
    ⟨N_c, by dsimp [A_int] at hA0; linear_combination hA0 - (c : ℤ) * hp_T_eq⟩
  obtain ⟨z₁, hz₁, hz₁_not_R⟩ := hno_bad p c hp_prime ⟨T_c, hp_T_eq.symm⟩ hdvd2
  exact hz₁_not_R (hI_le (hξ_p_O z₁ hz₁))

private lemma exists_splitting_functional_and_vector {K : Type*} [Field K] [CharZero K]
    (hK : Module.finrank ℚ K = 2) {W : Type*} [AddCommGroup W] [Module ℚ W] [Module K W]
    [IsScalarTower ℚ K W] [FiniteDimensional K W] (hg : 1 ≤ Module.finrank K W)
    (M : Submodule ℤ W) [Module.Finite ℤ M] (hM : Submodule.span ℚ (M : Set W) = ⊤) :
    ∃ (Φ : W →ₗ[K] K) (I₁ : Submodule ℤ K) (v₀ : W),
      Module.Finite ℤ I₁ ∧ Submodule.span ℚ (I₁ : Set K) = ⊤ ∧
      Φ v₀ = 1 ∧ (∀ m ∈ M, Φ m ∈ I₁) ∧ (∀ x ∈ I₁, x • v₀ ∈ M) := by
  classical
  have _ : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (by omega)
  have _ : FiniteDimensional ℚ W := FiniteDimensional.trans ℚ K W
  have _ : Module.Free ℤ M := module_free_of_submodule_rat_space M
  let bM := Module.Free.chooseBasis ℤ M; let bQ := ratBasisOfIntBasis M hM bM
  have hcard_pos : 0 < Fintype.card (Module.Free.ChooseBasisIndex ℤ M) := by
    rw [← Module.finrank_eq_card_basis bQ, ← Module.finrank_mul_finrank ℚ K W, hK]; omega
  have _ : Nonempty (Module.Free.ChooseBasisIndex ℤ M) := Fintype.card_pos_iff.mp hcard_pos
  let i₀ : Module.Free.ChooseBasisIndex ℤ M := Classical.arbitrary _
  let R : Submodule ℤ K :=
    { carrier := { α : K | ∀ m ∈ M, α • m ∈ M }, zero_mem' := fun _ _ ↦ by simp,
      add_mem' := fun hα hβ m hm ↦ by rw [add_smul]; exact M.add_mem (hα m hm) (hβ m hm),
      smul_mem' := fun z {α} hα m hm ↦ by rw [smul_assoc]; exact M.smul_mem z (hα m hm) }
  have h1_R : (1 : K) ∈ R := fun _ hm ↦ by simpa using hm
  have hR_mul : ∀ α ∈ R, ∀ β ∈ R, α * β ∈ R := fun _ hα _ hβ m hm ↦ by
    rw [mul_smul]; exact hα _ (hβ m hm)
  have hR_span : Submodule.span ℚ (R : Set K) = ⊤ := eq_top_iff.mpr fun α _ ↦ by
    choose N_of hN_pos hN_mem using
      fun i ↦ exists_pos_nat_smul_mem_of_span_rat_top M hM (α • (bM i : W))
    let D : ℕ := ∏ i, N_of i
    have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ hN_pos i
    have hDα_R : (D : K) * α ∈ R := by
      have hbasis_mem : ∀ i, ((D : K) * α) • (bM i : W) ∈ M := fun i ↦ by
        obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem N_of (Finset.mem_univ i)
        rw [mul_smul, Nat.cast_smul_eq_nsmul]; dsimp only [D]
        rw [hk, mul_comm (N_of i) k, mul_nsmul']; exact M.nsmul_mem (hN_mem i) k
      intro m hm; rw [submodule_basis_sum_repr bM hm, Finset.smul_sum]
      exact sum_mem fun i _ ↦ by rw [smul_comm]; exact M.smul_mem _ (hbasis_mem i)
    rw [show α = (D : ℚ)⁻¹ • ((D : K) * α) by
      rw [Rat.smul_def]; push_cast; rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hD_pos.ne')]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hDα_R)
  have hm₀_ne : (bM i₀ : W) ≠ 0 :=
    ratBasisOfIntBasis_apply M hM bM i₀ ▸ bQ.linearIndependent.ne_zero i₀
  let evalM₀ : R →ₗ[ℤ] M :=
    { toFun α := ⟨α.val • (bM i₀ : W), α.property _ (bM i₀).property⟩,
      map_add' α β := Subtype.ext (add_smul α.val β.val _),
      map_smul' z α := Subtype.ext (smul_assoc z α.val (bM i₀ : W)) }
  have _ : Module.Finite ℤ R := Module.Finite.of_injective evalM₀ <|
    (injective_iff_map_eq_zero evalM₀).mpr fun α hα ↦
      Subtype.ext ((smul_eq_zero.mp (congrArg Subtype.val hα)).resolve_right hm₀_ne)
  have hO_R : ∀ x : K, x ∈ quadraticMultiplier K R ↔ x ∈ R :=
    fun x ↦ ⟨fun hx ↦ by simpa using hx 1 h1_R, fun hx _ hr ↦ hR_mul x hx _ hr⟩
  obtain ⟨η, t, n, hη_irr, hη_sq, hO_R_iff⟩ := (quadraticMultiplier_basis_and_inv hK R hR_span).1
  have hR_iff : ∀ x : K, x ∈ R ↔ ∃ r s : ℤ, x = (r : K) + (s : K) * η :=
    fun x ↦ (hO_R x).symm.trans (hO_R_iff x)
  have hη_R : η ∈ R := (hR_iff η).mpr ⟨0, 1, by simp⟩
  let bη := ratBasisOneTau hK hη_irr
  let H : Submodule ℤ (W →ₗ[K] K) :=
    { carrier := { Φ : W →ₗ[K] K | ∀ m ∈ M, Φ m ∈ R }, zero_mem' := fun _ _ ↦ R.zero_mem,
      add_mem' := fun h₁ h₂ m hm ↦ R.add_mem (h₁ m hm) (h₂ m hm),
      smul_mem' := fun z {Φ} hΦ m hm ↦ R.smul_mem z (hΦ m hm) }
  let liftCoord (i : Module.Free.ChooseBasisIndex ℤ M) : W →ₗ[K] K :=
    let Li : W →ₗ[ℚ] ℚ := (FunLike.evalLinearMap ℚ _ i).comp bQ.repr.toLinearMap
    have hη_comm : ∀ w : W,
        (((Li (η • (η • w)) - (t : ℚ) * Li (η • w) : ℚ) : K) + (Li (η • w) : ℚ) • η) =
          η * (((Li (η • w) - (t : ℚ) * Li w : ℚ) : K) + (Li w : ℚ) • η) := fun w ↦ by
      have hη2w : η • (η • w) = (t : ℚ) • (η • w) - (n : ℚ) • w := by
        rw [← mul_smul, ← sq, hη_sq, sub_smul, mul_smul,
          show (t : K) • (η • w) = (t : ℚ) • (η • w) by
            rw [← algebraMap_smul K (t : ℚ) (η • w)]; simp,
          show (n : K) • w = (n : ℚ) • w by rw [← algebraMap_smul K (n : ℚ) w]; simp]
      rw [hη2w, map_sub, Li.map_smul, Li.map_smul, smul_eq_mul, smul_eq_mul]
      simp only [Rat.smul_def]; push_cast; linear_combination -(Li w : K) * hη_sq
    { toFun w := ((Li (η • w) - (t : ℚ) * Li w : ℚ) : K) + (Li w : ℚ) • η
      map_add' w₁ w₂ := by simp [smul_add, map_add, add_smul]; ring
      map_smul' α w := by
        have hα := (bη.sum_repr α).symm
        rw [Fin.sum_univ_two, ratBasisOneTau_zero, ratBasisOneTau_one] at hα
        set q₀ : ℚ := bη.repr α 0; set q₁ : ℚ := bη.repr α 1
        have hαw : α • w = q₀ • w + q₁ • (η • w) := by
          conv_lhs => rw [hα]; rw [add_smul, smul_assoc, one_smul, smul_assoc]
        have hηαw : η • (α • w) = q₀ • (η • w) + q₁ • (η • (η • w)) := by
          rw [hαw, smul_add, smul_comm η q₀, smul_comm η q₁]
        simp only [RingHom.id_apply]
        rw [hηαw, hαw, map_add, Li.map_smul, Li.map_smul, map_add, Li.map_smul, Li.map_smul]
        have hc := hη_comm w; conv_rhs => rw [hα]
        simp only [smul_eq_mul, Rat.smul_def] at hc ⊢; push_cast at hc ⊢
        linear_combination (q₁ : K) * hc }
  have hlift_H : ∀ i, liftCoord i ∈ H := fun i m hm ↦ by
    obtain ⟨z₀, hz₀⟩ := (mem_iff_ratBasisOfIntBasis_repr_int M hM bM m).mp hm i
    obtain ⟨z₁, hz₁⟩ := (mem_iff_ratBasisOfIntBasis_repr_int M hM bM (η • m)).mp (hη_R m hm) i
    refine (hR_iff _).mpr ⟨z₁ - t * z₀, z₀, ?_⟩
    change ((bQ.repr (η • m) i - (t : ℚ) * bQ.repr m i : ℚ) : K) + (bQ.repr m i : ℚ) • η = _
    rw [hz₀, hz₁, Rat.smul_def]; push_cast; ring
  have hlift_repr1 : ∀ (i : Module.Free.ChooseBasisIndex ℤ M) (w : W),
      bη.repr (liftCoord i w) 1 = bQ.repr w i := fun i w ↦ by
    rw [show liftCoord i w =
      (bQ.repr (η • w) i - (t : ℚ) * bQ.repr w i) • bη 0 + bQ.repr w i • bη 1 by
        simp [liftCoord, bη, Rat.smul_def],
      map_add, bη.repr.map_smul, bη.repr.map_smul, bη.repr_self, bη.repr_self]; simp
  have hmem_R_of_dual : ∀ β : K, (∀ Φ ∈ H, ∀ m ∈ M, β * Φ m ∈ R) → β ∈ R := fun β hβ m hm ↦
    (mem_iff_ratBasisOfIntBasis_repr_int M hM bM (β • m)).mpr fun i ↦ by
      obtain ⟨r, s, hrs⟩ := (hR_iff (β * liftCoord i m)).mp (hβ _ (hlift_H i) m hm)
      refine ⟨s, ?_⟩; rw [← hlift_repr1 i (β • m), map_smul, smul_eq_mul, hrs]
      rw [show (r : K) + (s : K) * η = (r : ℚ) • bη 0 + (s : ℚ) • bη 1 by simp [bη, Rat.smul_def],
        map_add, bη.repr.map_smul, bη.repr.map_smul, bη.repr_self, bη.repr_self]; simp
  let T_id : Submodule ℤ K := Submodule.span ℤ { x : K | ∃ Φ ∈ H, ∃ m ∈ M, x = Φ m }
  have hT_le : T_id ≤ R := Submodule.span_le.mpr <| by rintro _ ⟨Φ, hΦ, m, hm, rfl⟩; exact hΦ m hm
  have _ : Module.Finite ℤ T_id := Module.Finite.of_injective (Submodule.inclusion hT_le)
    (Submodule.inclusion_injective hT_le)
  have hT_mul : ∀ r ∈ R, ∀ x ∈ T_id, r * x ∈ T_id := fun r hr x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨Φ, hΦ, m, hm, rfl⟩ := hy
      exact Submodule.subset_span ⟨Φ, hΦ, r • m, hr m hm, by simp [smul_eq_mul]⟩
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact T_id.add_mem ih₁ ih₂
    | smul z y _ ih =>
      rw [zsmul_eq_mul, ← mul_assoc, mul_comm r (z : K), mul_assoc, ← zsmul_eq_mul]
      exact T_id.smul_mem z ih
  have hx₀_ne : liftCoord i₀ (bM i₀ : W) ≠ 0 := fun h0 ↦ by
    have h1 := hlift_repr1 i₀ (bM i₀ : W)
    rw [h0, map_zero, zero_apply, ← ratBasisOfIntBasis_apply M hM bM i₀] at h1
    have hself : bQ.repr (bQ i₀) i₀ = 1 := by simp [bQ.repr_self]
    linarith
  have hx₀_T : liftCoord i₀ (bM i₀ : W) ∈ T_id :=
    Submodule.subset_span ⟨liftCoord i₀, hlift_H i₀, (bM i₀ : W), (bM i₀).property, rfl⟩
  have hT_span : Submodule.span ℚ (T_id : Set K) = ⊤ :=
    span_rat_eq_top_of_ne_zero_mul hK hη_irr hx₀_T hx₀_ne (hT_mul η hη_R _ hx₀_T)
  obtain ⟨_, xT, yT, hxyT, hsumT⟩ := exists_quadratic_lattice_inv_sum_eq_one hK T_id hT_span
  have hT_eq_R : T_id = R := by
    have h1_T : (1 : K) ∈ T_id := hsumT ▸ sum_mem fun k _ ↦
      hT_mul (yT k) (hmem_R_of_dual (yT k) fun Φ hΦ m hm ↦ hmem_R_of_dual _ fun Ψ hΨ u hu ↦
        hT_le (((hxyT k).2 (Φ m) (Submodule.subset_span ⟨Φ, hΦ, m, hm, rfl⟩)) (Ψ u)
          (Submodule.subset_span ⟨Ψ, hΨ, u, hu, rfl⟩))) (xT k) (hxyT k).1
    exact le_antisymm hT_le fun r hr ↦ by simpa using hT_mul r hr 1 h1_T
  let Δ : ℤ := t ^ 2 - 4 * n
  have hΔ_ne : Δ ≠ 0 := fun hΔ0 ↦ by
    have hΔK : ((t ^ 2 - 4 * n : ℤ) : K) = 0 := by exact_mod_cast hΔ0
    have h2η : 2 * η - (t : K) = 0 :=
      sq_eq_zero_iff.mp (by push_cast at hΔK; linear_combination 4 * hη_sq + hΔK)
    exact hη_irr ((t : ℚ) / 2)
      (by push_cast; rw [div_eq_iff (by norm_num : (2 : K) ≠ 0)]; linear_combination -h2η)
  let BadPair (p : ℕ) (c : Fin p) : Prop :=
    p.Prime ∧ (p : ℤ) ∣ (2 * (c : ℤ) + t) ∧ (p : ℤ) ^ 2 ∣ ((c : ℤ) ^ 2 + t * (c : ℤ) + n)
  have hBad_mem_factors : ∀ (p : ℕ) (c : Fin p), BadPair p c → p ∈ Δ.natAbs.primeFactors := by
    rintro p c ⟨hp, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    refine Nat.mem_primeFactors.mpr ⟨hp, Int.ofNat_dvd_left.mp ?_, Int.natAbs_ne_zero.mpr hΔ_ne⟩
    have hid : Δ = (2 * (c : ℤ) + t) ^ 2 - 4 * ((c : ℤ) ^ 2 + t * (c : ℤ) + n) := by
      dsimp [Δ]; ring
    exact ⟨(p : ℤ) * (k₁ ^ 2 - 4 * k₂), by rw [hid, hk₁, hk₂]; ring⟩
  have hBad_unique : ∀ (p : ℕ) (c₁ c₂ : Fin p), BadPair p c₁ → BadPair p c₂ → c₁ = c₂ := by
    rintro p c₁ c₂ ⟨hp, _, hd2_1⟩ ⟨_, hd1_2, hd2_2⟩
    have hp_dvd_p2 : (p : ℤ) ∣ (p : ℤ) ^ 2 := ⟨p, sq (p : ℤ)⟩
    have hd_sq : (p : ℤ) ∣ ((c₁ : ℤ) - (c₂ : ℤ)) ^ 2 := by
      rw [show ((c₁ : ℤ) - (c₂ : ℤ)) ^ 2 =
        (((c₁ : ℤ) ^ 2 + t * c₁ + n) - ((c₂ : ℤ) ^ 2 + t * c₂ + n)) -
          (c₁ - c₂) * (2 * c₂ + t) by ring]
      exact dvd_sub (dvd_sub (dvd_trans hp_dvd_p2 hd2_1) (dvd_trans hp_dvd_p2 hd2_2))
        (hd1_2.mul_left _)
    have hd_nat : p ∣ ((c₁ : ℤ) - (c₂ : ℤ)).natAbs :=
      hp.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hd_sq)
    obtain ⟨k, hk⟩ := Int.ofNat_dvd_left.mpr hd_nat
    have hlt1 : (c₁ : ℤ) - (c₂ : ℤ) < (p : ℤ) := by omega
    have hlt2 : -(p : ℤ) < (c₁ : ℤ) - (c₂ : ℤ) := by omega
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; ext; omega
  let maxIdeal (p : ℕ) (c : Fin p) : Submodule ℤ K :=
    { carrier := { r : K | r ∈ R ∧ (((c : K) + η) / (p : K)) * r ∈ R },
      zero_mem' := ⟨R.zero_mem, by simp⟩,
      add_mem' := fun h₁ h₂ ↦ ⟨R.add_mem h₁.1 h₂.1, by rw [mul_add]; exact R.add_mem h₁.2 h₂.2⟩,
      smul_mem' := fun z {r} hr ↦ ⟨R.smul_mem z hr.1, by
        rw [zsmul_eq_mul, ← mul_assoc, mul_comm _ (z : K), mul_assoc, ← zsmul_eq_mul]
        exact R.smul_mem z hr.2⟩ }
  have h1_not_maxIdeal : ∀ (p : ℕ) (c : Fin p), p.Prime → (1 : K) ∉ maxIdeal p c := by
    intro p c hp h1m; obtain ⟨r, s, hrs⟩ := (hR_iff _).mp h1m.2
    have hmul1 : (((c : K) + η) / (p : K)) * 1 = (c : K) / (p : K) + (1 / (p : K)) * η := by ring
    have hlin : (((c : ℚ) / (p : ℚ) - r : ℚ) : K) + (((1 : ℚ) / (p : ℚ) - s : ℚ) : K) * η = 0 := by
      push_cast; linear_combination hrs - hmul1
    have hs1 := (Fintype.linearIndependent_iff.mp bη.linearIndependent)
      ![(c : ℚ) / p - r, (1 : ℚ) / p - s]
      (by simpa [Fin.sum_univ_two, bη, Rat.smul_def] using hlin) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hs1
    have hpQ_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hps : (1 : ℤ) = (p : ℤ) * s := by
      exact_mod_cast (show (1 : ℚ) = (p : ℚ) * s by field_simp [hpQ_ne] at hs1; linarith)
    have hp_ge2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have hs_pos : 0 < s := by nlinarith
    nlinarith
  have hp_smul_mem_maxIdeal : ∀ (p : ℕ) (c : Fin p), p.Prime → ∀ r ∈ R,
      (p : ℤ) • r ∈ maxIdeal p c := fun p c hp r hr ↦
    ⟨R.smul_mem (p : ℤ) hr, by
      rw [zsmul_eq_mul, Int.cast_natCast, ← mul_assoc,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
      exact hR_mul _ ((hR_iff _).mpr ⟨c, 1, by simp⟩) r hr⟩
  have hsmul_not_maxIdeal : ∀ (p : ℕ) (c : Fin p) (w : ℤ) (r : K), p.Prime →
      ¬ ((p : ℤ) ∣ w) → r ∈ R → r ∉ maxIdeal p c → w • r ∉ maxIdeal p c := by
    intro p c w r hp hndvd hr hr_not hwr_mem
    obtain ⟨u, v, hbez⟩ := bezout_prime_of_not_dvd hp hndvd
    have hsum := (maxIdeal p c).add_mem (mul_smul u w r ▸ (maxIdeal p c).smul_mem u hwr_mem)
      (mul_smul (p : ℤ) v r ▸ hp_smul_mem_maxIdeal p c hp (v • r) (R.smul_mem v hr))
    rw [← add_smul, hbez, one_smul] at hsum; exact hr_not hsum
  let P : Finset ℕ := Δ.natAbs.primeFactors.filter fun p ↦ ∃ c : Fin p, BadPair p c
  have hex_good_Φ : ∃ Φ ∈ H, (∃ m ∈ M, Φ m ≠ 0) ∧
      ∀ (p : ℕ) (c : Fin p), BadPair p c → ∃ m ∈ M, (((c : K) + η) / (p : K)) * Φ m ∉ R := by
    by_cases hP : P.Nonempty
    · have hex_p : ∀ p : ℕ, p ∈ P → ∃ (c : Fin p) (ψ : W →ₗ[K] K) (m : W),
          BadPair p c ∧ ψ ∈ H ∧ m ∈ M ∧ ψ m ∉ maxIdeal p c := fun p hpP ↦ by
        obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hpP).2; by_contra hall; push Not at hall
        have hsub : R ≤ maxIdeal p c := hT_eq_R ▸ Submodule.span_le.mpr
          (by rintro _ ⟨ψ, hψ, m, hm, rfl⟩; exact hall c ψ m hc hψ hm)
        exact h1_not_maxIdeal p c hc.1 (hsub h1_R)
      let c_of (p : ℕ) (hpP : p ∈ P) : Fin p := (hex_p p hpP).choose
      let ψ_of (p : ℕ) (hpP : p ∈ P) : W →ₗ[K] K := (hex_p p hpP).choose_spec.choose
      let m_of (p : ℕ) (hpP : p ∈ P) : W := (hex_p p hpP).choose_spec.choose_spec.choose
      have hspec_of : ∀ (p : ℕ) (hpP : p ∈ P), BadPair p (c_of p hpP) ∧ ψ_of p hpP ∈ H ∧
          m_of p hpP ∈ M ∧ ψ_of p hpP (m_of p hpP) ∉ maxIdeal p (c_of p hpP) :=
        fun p hpP ↦ (hex_p p hpP).choose_spec.choose_spec.choose_spec
      let wt (p : ℕ) : ℤ := ∏ q ∈ P.erase p, (q : ℤ)
      let Φ : W →ₗ[K] K := ∑ p ∈ P.attach, wt p.val • ψ_of p.val p.property
      have hΦ_H : Φ ∈ H := sum_mem fun p _ ↦ H.smul_mem (wt p.val) (hspec_of p.val p.property).2.1
      have hΦ_not_max : ∀ (p : ℕ) (hpP : p ∈ P),
          Φ (m_of p hpP) ∉ maxIdeal p (c_of p hpP) := fun p hpP ↦ by
        have hBp := (hspec_of p hpP).1
        have hndvd_wt : ¬ ((p : ℤ) ∣ wt p) := fun hdvd ↦ by
          have hdvdN : p ∣ ∏ q ∈ P.erase p, q := Int.ofNat_dvd.mp (by simpa [wt] using hdvd)
          obtain ⟨q, hq_mem, hp_dvd_q⟩ := Prime.exists_mem_finset_dvd hBp.1.prime hdvdN
          have hq_prime : q.Prime := (Nat.mem_primeFactors.mp
            (Finset.mem_filter.mp (Finset.mem_erase.mp hq_mem).2).1).1
          exact (hq_prime.eq_one_or_self_of_dvd p hp_dvd_q).elim hBp.1.ne_one fun heq ↦
            (Finset.mem_erase.mp hq_mem).1 heq.symm
        have hmain_not := hsmul_not_maxIdeal p (c_of p hpP) (wt p) (ψ_of p hpP (m_of p hpP))
          hBp.1 hndvd_wt ((hspec_of p hpP).2.1 _ (hspec_of p hpP).2.2.1) (hspec_of p hpP).2.2.2
        have hΦ_eval : Φ (m_of p hpP) = wt p • ψ_of p hpP (m_of p hpP) +
            ∑ q ∈ P.attach.erase ⟨p, hpP⟩, wt q.val • ψ_of q.val q.property (m_of p hpP) := by
          dsimp [Φ]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_attach P ⟨p, hpP⟩), LinearMap.add_apply,
            LinearMap.smul_apply, LinearMap.sum_apply]; simp only [LinearMap.smul_apply]
        have hrest_mem : (∑ q ∈ P.attach.erase ⟨p, hpP⟩,
            wt q.val • ψ_of q.val q.property (m_of p hpP)) ∈ maxIdeal p (c_of p hpP) :=
          sum_mem fun q hq_er ↦ by
            have hq_ne : q.val ≠ p := fun heq ↦ (Finset.mem_erase.mp hq_er).1 (Subtype.ext heq)
            obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun r : ℕ ↦ (r : ℤ))
              (Finset.mem_erase.mpr ⟨hq_ne.symm, hpP⟩)
            rw [show wt q.val = (p : ℤ) * k from hk, mul_smul]
            exact hp_smul_mem_maxIdeal p (c_of p hpP) hBp.1 _
              (R.smul_mem k ((hspec_of q.val q.property).2.1 _ (hspec_of p hpP).2.2.1))
        intro hΦ_in
        have hsub := (maxIdeal p (c_of p hpP)).sub_mem hΦ_in hrest_mem
        rw [hΦ_eval, add_sub_cancel_right] at hsub; exact hmain_not hsub
      obtain ⟨p₀, hp₀P⟩ := hP
      refine ⟨Φ, hΦ_H, ⟨m_of p₀ hp₀P, (hspec_of p₀ hp₀P).2.2.1, fun h0 ↦
        hΦ_not_max p₀ hp₀P (h0 ▸ (maxIdeal p₀ (c_of p₀ hp₀P)).zero_mem)⟩, fun p c hBad ↦ ?_⟩
      have hpP : p ∈ P := Finset.mem_filter.mpr ⟨hBad_mem_factors p c hBad, ⟨c, hBad⟩⟩
      have hc_eq := hBad_unique p c (c_of p hpP) hBad (hspec_of p hpP).1; subst hc_eq
      exact ⟨m_of p hpP, (hspec_of p hpP).2.2.1, fun hmul_in ↦
        hΦ_not_max p hpP ⟨hΦ_H _ (hspec_of p hpP).2.2.1, hmul_in⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hP
      refine ⟨liftCoord i₀, hlift_H i₀, ⟨(bM i₀ : W), (bM i₀).property, hx₀_ne⟩, fun p c hBad ↦
        absurd (hP ▸ Finset.mem_filter.mpr ⟨hBad_mem_factors p c hBad, ⟨c, hBad⟩⟩)
          (Finset.notMem_empty p)⟩
  obtain ⟨Φ, hΦ_H, ⟨m_nz, hm_nz, hΦ_nz⟩, hΦ_no_bad⟩ := hex_good_Φ
  let I₁ : Submodule ℤ K := M.map (Φ.restrictScalars ℤ)
  have hI₁_le : I₁ ≤ R := by rintro _ ⟨m, hm, rfl⟩; exact hΦ_H m hm
  have _ : Module.Finite ℤ I₁ := Module.Finite.of_injective (Submodule.inclusion hI₁_le)
    (Submodule.inclusion_injective hI₁_le)
  have hI₁_mul : ∀ r ∈ R, ∀ z ∈ I₁, r * z ∈ I₁ := by
    rintro r hr _ ⟨m, hm, rfl⟩; exact ⟨r • m, hr m hm, by simp [smul_eq_mul]⟩
  have hI₁_span : Submodule.span ℚ (I₁ : Set K) = ⊤ :=
    span_rat_eq_top_of_ne_zero_mul hK hη_irr ⟨m_nz, hm_nz, rfl⟩ hΦ_nz
      (hI₁_mul η hη_R _ ⟨m_nz, hm_nz, rfl⟩)
  have hO_I₁ : ∀ x : K, x ∈ quadraticMultiplier K I₁ ↔ x ∈ R :=
    quadraticMultiplier_eq_of_no_prime_obstruction hK hη_irr hη_sq hR_iff hI₁_le
      ⟨Φ m_nz, ⟨m_nz, hm_nz, rfl⟩, hΦ_nz⟩ hI₁_mul fun p c hp hd1 hd2 ↦ by
        obtain ⟨m, hm, hnot⟩ := hΦ_no_bad p c ⟨hp, hd1, hd2⟩; exact ⟨Φ m, ⟨m, hm, rfl⟩, hnot⟩
  obtain ⟨xI, yI, hxyI, hsumI⟩ := (quadraticMultiplier_basis_and_inv hK I₁ hI₁_span).2
  choose mVec hmVec_M hmVec_Φ using fun k : Fin 4 ↦ (hxyI k).1
  have hmVec_Φ' : ∀ k : Fin 4, Φ (mVec k) = xI k := hmVec_Φ
  let v₀ : W := ∑ k : Fin 4, yI k • mVec k
  refine ⟨Φ, I₁, v₀, inferInstance, hI₁_span,
    (map_sum Φ _ _).trans <| (Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul, hmVec_Φ' k, smul_eq_mul]).trans hsumI,
    fun m hm ↦ ⟨m, hm, rfl⟩, fun x hx ↦ ?_⟩
  dsimp [v₀]; rw [Finset.smul_sum]; exact sum_mem fun k _ ↦ by
    rw [← mul_smul, mul_comm]; exact ((hO_I₁ _).mp ((hxyI k).2 x hx)) (mVec k) (hmVec_M k)

private lemma exists_quadratic_lattice_directSum_aux {K : Type*} [Field K] [CharZero K]
    (hK : Module.finrank ℚ K = 2) :
    ∀ (n : ℕ) {W : Type*} [AddCommGroup W] [Module ℚ W] [Module K W] [IsScalarTower ℚ K W]
      [FiniteDimensional K W], Module.finrank K W = n →
      ∀ (M : Submodule ℤ W) [Module.Finite ℤ M], Submodule.span ℚ (M : Set W) = ⊤ →
      ∃ (v : Module.Basis (Fin n) K W) (I : Fin n → Submodule ℤ K),
        (∀ i, Module.Finite ℤ (I i) ∧ Submodule.span ℚ (I i : Set K) = ⊤) ∧
        ∀ m : W, m ∈ M ↔ ∀ i, v.repr m i ∈ I i
  | 0, W, _, _, _, _, _, hn, M, _, _ => by
    have _ : Subsingleton W := finrank_zero_iff.mp hn
    let v : Module.Basis (Fin 0) K W := Module.Basis.ofEquivFun
      { toFun _ := Fin.elim0, invFun _ := 0, left_inv _ := Subsingleton.elim _ _,
        right_inv _ := funext fun i ↦ Fin.elim0 i, map_add' _ _ := funext fun i ↦ Fin.elim0 i,
        map_smul' _ _ := funext fun i ↦ Fin.elim0 i }
    refine ⟨v, Fin.elim0, fun i ↦ Fin.elim0 i, fun m ↦ ?_⟩
    rw [Subsingleton.elim m 0]; exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ M.zero_mem⟩
  | k + 1, W, _, _, _, _, _, hn, M, _, hM => by
    obtain ⟨Φ, I₁, v₀, hI₁_fin, hI₁_span, hΦv₀, hΦM, hv₀M⟩ :=
      exists_splitting_functional_and_vector hK (by omega) M hM
    let W' : Submodule K W := LinearMap.ker Φ
    have _ : Module ℚ W' := Submodule.module' W'
    have _ : IsScalarTower ℚ K W' := Submodule.isScalarTower W'
    have hfinrank_W' : Module.finrank K W' = k := by
      have hsurj : LinearMap.range Φ = ⊤ := eq_top_iff.mpr fun x _ ↦
        ⟨x • v₀, by rw [map_smul, hΦv₀, smul_eq_mul, mul_one]⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker Φ
      rw [hsurj, finrank_top, Module.finrank_self K, hn] at hrn; dsimp only [W']; omega
    let M' : Submodule ℤ W' := M.comap (W'.subtype.restrictScalars ℤ)
    let inclM' : M' →ₗ[ℤ] M :=
      { toFun x := ⟨x.val.val, x.property⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    have _ : Module.Finite ℤ M' := Module.Finite.of_injective inclM' fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : M ↦ (z : W)) h))
    let projW' : W →ₗ[K] W' :=
      { toFun w := ⟨w - (Φ w) • v₀, by
          change Φ (w - (Φ w) • v₀) = 0
          rw [map_sub, map_smul, hΦv₀, smul_eq_mul, mul_one, sub_self]⟩
        map_add' w₁ w₂ := Subtype.ext (by
          change w₁ + w₂ - Φ (w₁ + w₂) • v₀ = (w₁ - Φ w₁ • v₀) + (w₂ - Φ w₂ • v₀)
          rw [map_add, add_smul]; abel)
        map_smul' c w := Subtype.ext (by
          change c • w - Φ (c • w) • v₀ = c • (w - Φ w • v₀)
          rw [map_smul, smul_sub, smul_eq_mul, mul_smul]) }
    have hproj_M : ∀ m ∈ M, projW' m ∈ M' := fun m hm ↦ M.sub_mem hm (hv₀M (Φ m) (hΦM m hm))
    have hM'_span : Submodule.span ℚ (M' : Set W') = ⊤ := eq_top_iff.mpr fun w' _ ↦ by
      rw [← show projW' (w' : W) = w' from Subtype.ext (by
        change (w' : W) - Φ (w' : W) • v₀ = (w' : W)
        rw [show Φ (w' : W) = 0 from w'.property, zero_smul, sub_zero])]
      have hmap : Submodule.map (projW'.restrictScalars ℚ) (Submodule.span ℚ (M : Set W)) ≤
          Submodule.span ℚ (M' : Set W') := by
        rw [Submodule.map_span]
        exact Submodule.span_mono (by rintro _ ⟨m, hm, rfl⟩; exact hproj_M m hm)
      exact hmap (Submodule.mem_map_of_mem (hM ▸ Submodule.mem_top))
    obtain ⟨v', I', hI'_props, hM'_iff⟩ :=
      exists_quadratic_lattice_directSum_aux hK k hfinrank_W' M' hM'_span
    let equivFun : W ≃ₗ[K] (Fin (k + 1) → K) :=
      { toFun w := Fin.cons (Φ w) (fun j ↦ v'.repr (projW' w) j)
        invFun c := c 0 • v₀ + (v'.repr.symm (Finsupp.equivFunOnFinite.symm (Fin.tail c)) : W')
        left_inv w := by
          simp only [Fin.cons_zero, Fin.tail_cons]
          rw [show (fun j ↦ v'.repr (projW' w) j) =
              Finsupp.equivFunOnFinite (v'.repr (projW' w)) from rfl,
            Finsupp.equivFunOnFinite.symm_apply_apply, v'.repr.symm_apply_apply]
          change Φ w • v₀ + (w - Φ w • v₀) = w; abel
        right_inv c := by
          ext i; let u' : W' := v'.repr.symm (Finsupp.equivFunOnFinite.symm (Fin.tail c))
          have hΦ_inv : Φ (c 0 • v₀ + (u' : W)) = c 0 := by
            rw [map_add, map_smul, hΦv₀, show Φ (u' : W) = 0 from u'.property, smul_eq_mul, mul_one,
              add_zero]
          have hproj_inv : projW' (c 0 • v₀ + (u' : W)) = u' := Subtype.ext (by
            change (c 0 • v₀ + (u' : W)) - Φ (c 0 • v₀ + (u' : W)) • v₀ = (u' : W)
            rw [hΦ_inv, add_sub_cancel_left])
          refine Fin.cases hΦ_inv (fun j ↦ ?_) i
          change v'.repr (projW' (c 0 • v₀ + (u' : W))) j = c j.succ
          rw [hproj_inv, v'.repr.apply_symm_apply]; rfl
        map_add' w₁ w₂ := by ext i; refine Fin.cases (by simp) (fun _ ↦ by simp [map_add]) i
        map_smul' c w := by ext i; refine Fin.cases (by simp) (fun _ ↦ by simp [map_smul]) i }
    let v : Module.Basis (Fin (k + 1)) K W := Module.Basis.ofEquivFun equivFun
    let I : Fin (k + 1) → Submodule ℤ K := Fin.cons I₁ I'
    have hv0 : ∀ w : W, v.repr w 0 = Φ w := fun _ ↦ by simp [v, Module.Basis.ofEquivFun, equivFun]
    have hvs : ∀ (w : W) (j : Fin k), v.repr w j.succ = v'.repr (projW' w) j :=
      fun _ _ ↦ by simp [v, Module.Basis.ofEquivFun, equivFun]
    refine ⟨v, I, fun i ↦ Fin.cases ⟨hI₁_fin, hI₁_span⟩ hI'_props i, fun m ↦
      ⟨fun hm i ↦ Fin.cases (by rw [hv0]; exact hΦM m hm)
        (fun j ↦ by rw [hvs]; exact (hM'_iff (projW' m)).mp (hproj_M m hm) j) i, fun hc ↦ ?_⟩⟩
    rw [show m = (projW' m : W) + (Φ m) • v₀ by change m = (m - Φ m • v₀) + Φ m • v₀; abel]
    exact M.add_mem ((hM'_iff _).mpr fun j ↦ by simpa [hvs, I] using hc j.succ)
      (hv₀M (Φ m) (by simpa [hv0, I] using hc 0))

/-- **Borevich–Shafarevich direct-sum decomposition of quadratic lattices**: let `K / ℚ` be a
quadratic field extension (`finrank ℚ K = 2`), let `W` be a finite-dimensional `K`-vector space,
and let `M ⊆ W` be a finitely generated `ℤ`-submodule spanning `W` over `ℚ`. Then there exist a
`K`-basis `v` of `W` and rank-`2` `ℤ`-lattices `I i ⊆ K` such that
`m ∈ M ↔ ∀ i, v.repr m i ∈ I i`. -/
theorem exists_quadratic_lattice_directSum {K : Type*} [Field K] [CharZero K]
    (hK : Module.finrank ℚ K = 2) {W : Type*} [AddCommGroup W] [Module ℚ W] [Module K W]
    [IsScalarTower ℚ K W] [FiniteDimensional K W] (M : Submodule ℤ W) [Module.Finite ℤ M]
    (hM : Submodule.span ℚ (M : Set W) = ⊤) :
    ∃ (v : Module.Basis (Fin (Module.finrank K W)) K W)
      (I : Fin (Module.finrank K W) → Submodule ℤ K),
      (∀ i, Module.Finite ℤ (I i) ∧ Submodule.span ℚ (I i : Set K) = ⊤) ∧
      ∀ m : W, m ∈ M ↔ ∀ i, v.repr m i ∈ I i :=
  exists_quadratic_lattice_directSum_aux hK (Module.finrank K W) rfl M hM

/-! ### 2. Homomorphism and endomorphism ranks of finite products and powers -/

/-- Homomorphism `ℤ`-rank into a `Fin k`-indexed product of complex tori. -/
theorem finrank_hom_finPi_right {k : ℕ} (Z : ComplexTorus.{v}) (Y : Fin k → ComplexTorus.{u}) :
    Module.finrank ℤ (Z.Hom (finPi Y)) = ∑ i : Fin k, Module.finrank ℤ (Z.Hom (Y i)) := by
  rw [(homFinPiRightEquiv Z Y).toIntLinearEquiv.finrank_eq, Module.finrank_pi_fintype ℤ]

/-- Homomorphism `ℤ`-rank out of a `Fin k`-indexed product of complex tori. -/
theorem finrank_hom_finPi_left {k : ℕ} (X : Fin k → ComplexTorus.{u}) (Z : ComplexTorus.{v}) :
    Module.finrank ℤ ((finPi X).Hom Z) = ∑ i : Fin k, Module.finrank ℤ ((X i).Hom Z) := by
  rw [(homFinPiLeftEquiv X Z).toIntLinearEquiv.finrank_eq, Module.finrank_pi_fintype ℤ]

/-- Endomorphism `ℤ`-rank of a `Fin k`-indexed product of complex tori. -/
theorem finrank_end_finPi {k : ℕ} (X : Fin k → ComplexTorus.{u}) :
    Module.finrank ℤ (finPi X).End =
      ∑ i : Fin k, ∑ j : Fin k, Module.finrank ℤ ((X i).Hom (X j)) := by
  rw [finrank_hom_finPi_left]
  exact Finset.sum_congr rfl fun i _ ↦ finrank_hom_finPi_right (X i) X

/-- Endomorphism `ℤ`-rank of the `k`-fold power `X.pow k`:
`finrank ℤ (X.pow k).End = k ^ 2 * finrank ℤ X.End`. -/
@[simp]
theorem finrank_end_pow (X : ComplexTorus.{u}) (k : ℕ) :
    Module.finrank ℤ (X.pow k).End = k ^ 2 * Module.finrank ℤ X.End := by
  change Module.finrank ℤ (finPi fun _ : Fin k ↦ X).End = _
  rw [finrank_end_finPi]; simp [sq, mul_assoc]

/-! ### 3. Splitting of complex tori of maximal endomorphism rank -/

private def ratLattice (X : ComplexTorus.{u}) : Submodule ℚ X.space :=
  Submodule.span ℚ (X.lattice : Set X.space)

private lemma finiteDimensional_and_finrank_ratLattice (X : ComplexTorus.{u}) :
    FiniteDimensional ℚ (ratLattice X) ∧ Module.finrank ℚ (ratLattice X) = 2 * X.dim := by
  let bZ := Module.Free.chooseBasis ℤ X.lattice
  let bR := bZ.ofZLatticeBasis ℝ X.lattice
  let vQ : Module.Free.ChooseBasisIndex ℤ X.lattice → ratLattice X :=
    fun j ↦ ⟨(bZ j : X.space), Submodule.subset_span (bZ j).property⟩
  have hli : LinearIndependent ℚ vQ := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
    have hcR : (∑ m, (c m : ℝ) • bR m) = 0 := by
      have hval : (∑ m, c m • (bZ m : X.space)) = 0 := by
        have h1 := congrArg Subtype.val hc; rwa [Submodule.coe_sum, ZeroMemClass.coe_zero] at h1
      refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans hval
      rw [bZ.ofZLatticeBasis_apply ℝ X.lattice m, ← algebraMap_smul ℝ (c m) (bZ m : X.space)]; rfl
    exact Rat.cast_eq_zero.mp ((Fintype.linearIndependent_iff.mp bR.linearIndependent) _ hcR j)
  have hspan : ⊤ ≤ Submodule.span ℚ (Set.range vQ) := fun u _ ↦ by
    have hsub : (X.lattice : Set X.space) ⊆
        Submodule.map (ratLattice X).subtype (Submodule.span ℚ (Set.range vQ)) := fun x hx ↦ by
      let c := bZ.repr ⟨x, hx⟩
      refine ⟨∑ j, (c j : ℚ) • vQ j,
        sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
      rw [map_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (submodule_basis_sum_repr bZ hx).symm
      change (c j : ℚ) • (bZ j : X.space) = c j • (bZ j : X.space); rw [Int.cast_smul_eq_zsmul]
    obtain ⟨w, hw, hw_eq⟩ := Submodule.span_le.mpr hsub u.property
    exact Subtype.ext hw_eq ▸ hw
  let bQ := Module.Basis.mk hli hspan
  exact ⟨Module.Finite.of_basis bQ, by
    rw [Module.finrank_eq_card_basis bQ, ← Module.finrank_eq_card_basis bZ, X.finrank_lattice]⟩

private lemma ratEndAnalyticAlgHom_mem_ratLattice (X : ComplexTorus.{u}) (φ : X.RatEnd)
    {v : X.space} (hv : v ∈ ratLattice X) : ratEndAnalyticAlgHom X φ v ∈ ratLattice X := by
  obtain ⟨n, f, hn, hnf⟩ := exists_nat_smul_eq_toRatHom φ
  have hf_mem : f.analyticRep v ∈ ratLattice X := by
    induction hv using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (analyticRep_mem_lattice f hx)
    | zero => simp
    | add _ _ _ _ ihx ihy => rw [map_add]; exact (ratLattice X).add_mem ihx ihy
    | smul q x _ ih =>
      rw [← algebraMap_smul ℂ q x, map_smul, algebraMap_smul]; exact (ratLattice X).smul_mem q ih
  have hn_eq : (n : ℚ) • (ratEndAnalyticAlgHom X φ v) = f.analyticRep v := by
    rw [ratEndAnalyticAlgHom_eq_ratAnalyticRep, ← LinearMap.smul_apply, ← map_smul, hnf,
      ratAnalyticRep_toRatHom]
  have hinv := (ratLattice X).smul_mem (n : ℚ)⁻¹ (hn_eq ▸ hf_mem)
  rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul] at hinv

private lemma exists_endomorphism_on_latticeComplexBasis {X : ComplexTorus.{u}}
    (hrank : Module.finrank ℤ X.End = 2 * X.dim ^ 2)
    (u : Fin X.dim → X.space) (hu : ∀ i, u i ∈ ratLattice X) :
    ∃ A : X.space →ₗ[ℂ] X.space, (∀ v ∈ ratLattice X, A v ∈ ratLattice X) ∧
      ∀ i : Fin X.dim, A (X.latticeComplexBasis i) = u i := by
  have ⟨hFD, hfr_lat⟩ := finiteDimensional_and_finrank_ratLattice X
  let b := X.latticeComplexBasis
  let evalMap : X.RatEnd →ₗ[ℚ] (Fin X.dim → ratLattice X) :=
    { toFun φ i := ⟨ratEndAnalyticAlgHom X φ (b i),
        ratEndAnalyticAlgHom_mem_ratLattice X φ
          (Submodule.subset_span (X.latticeComplexBasis_mem i))⟩
      map_add' _ _ := funext fun _ ↦ Subtype.ext (by simp)
      map_smul' _ _ := funext fun _ ↦ Subtype.ext (by simp) }
  have hinj : Injective evalMap := (injective_iff_map_eq_zero evalMap).mpr fun φ hφ ↦
    ratEndAnalyticAlgHom_injective X <|
      (b.ext fun i ↦ congrArg Subtype.val (congrFun hφ i)).trans (map_zero _).symm
  have hfr_eq : Module.finrank ℚ X.RatEnd = Module.finrank ℚ (Fin X.dim → ratLattice X) := by
    rw [X.finrank_ratEnd, hrank, Module.finrank_pi_fintype ℚ]; simp [hfr_lat, sq, mul_left_comm]
  obtain ⟨φ, hφ⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_eq).mp hinj
    fun i ↦ ⟨u i, hu i⟩
  exact ⟨ratEndAnalyticAlgHom X φ, fun _ hv ↦ ratEndAnalyticAlgHom_mem_ratLattice X φ hv,
    fun i ↦ congrArg Subtype.val (congrFun hφ i)⟩

private lemma exists_quadratic_subfield_of_maximal_rank {X : ComplexTorus.{u}} (hX : 1 ≤ X.dim)
    (hrank : Module.finrank ℤ X.End = 2 * X.dim ^ 2) :
    ∃ K : Subfield ℂ, Module.finrank ℚ K = 2 ∧ (∃ α : K, (α : ℂ).im ≠ 0) ∧
      ∀ v : X.space, v ∈ ratLattice X ↔ ∀ j : Fin X.dim, X.latticeComplexBasis.repr v j ∈ K := by
  classical
  have ⟨hFD_lat, hfr_lat⟩ := finiteDimensional_and_finrank_ratLattice X
  let b := X.latticeComplexBasis; let i₀ : Fin X.dim := ⟨0, hX⟩
  have hb_mem : ∀ j : Fin X.dim, b j ∈ ratLattice X :=
    fun j ↦ Submodule.subset_span (X.latticeComplexBasis_mem j)
  let S : Set ℂ := { α : ℂ | α • b i₀ ∈ ratLattice X }
  have hS_indep : ∀ (j : Fin X.dim) (α : ℂ), α • b j ∈ ratLattice X ↔ α ∈ S := by
    suffices ∀ (j k : Fin X.dim) (α : ℂ), α • b j ∈ ratLattice X → α • b k ∈ ratLattice X from
      fun j α ↦ ⟨this j i₀ α, this i₀ j α⟩
    intro j k α hα
    obtain ⟨A, hA_lat, hA_b⟩ := exists_endomorphism_on_latticeComplexBasis hrank
      (fun m ↦ if m = j then b k else 0) (fun _ ↦ by split_ifs; exacts [hb_mem k, zero_mem _])
    rw [← show A (b j) = b k by simpa using hA_b j, ← LinearMap.map_smul]; exact hA_lat _ hα
  have hrat_iff : ∀ v : X.space, v ∈ ratLattice X ↔ ∀ j : Fin X.dim, b.repr v j ∈ S := fun v ↦
    ⟨fun hv j ↦ by
      obtain ⟨Pj, hPj_lat, hPj_b⟩ := exists_endomorphism_on_latticeComplexBasis hrank
        (fun m ↦ if m = j then b j else 0) (fun _ ↦ by split_ifs; exacts [hb_mem j, zero_mem _])
      have hPjv : Pj v = b.repr v j • b j := by
        conv_lhs => rw [← b.sum_repr v]
        rw [map_sum, Finset.sum_eq_single j]
        · rw [LinearMap.map_smul]; dsimp only [b]; simp [hPj_b j]; rfl
        · intro m _ hmj; rw [LinearMap.map_smul]; dsimp only [b]; simp [hPj_b m, hmj]
        · intro hmem; exact absurd (Finset.mem_univ j) hmem
      exact (hS_indep j _).mp (hPjv ▸ hPj_lat v hv),
     fun hc ↦ by rw [← b.sum_repr v]; exact sum_mem fun j _ ↦ (hS_indep j _).mpr (hc j)⟩
  let S_rat : Submodule ℚ ℂ :=
    { carrier := S, zero_mem' := by change (0 : ℂ) • b i₀ ∈ ratLattice X; simp,
      add_mem' := fun {α β} h₁ h₂ ↦ by
        change (α + β) • b i₀ ∈ ratLattice X; rw [add_smul]; exact add_mem h₁ h₂,
      smul_mem' := fun q {α} hα ↦ by
        change (q • α) • b i₀ ∈ ratLattice X
        rw [Algebra.smul_def, mul_smul, algebraMap_smul]; exact (ratLattice X).smul_mem q hα }
  let eLat : ratLattice X ≃ₗ[ℚ] (Fin X.dim → S_rat) :=
    { toFun v j := ⟨b.repr v.val j, (hrat_iff v.val).mp v.property j⟩
      invFun c := ⟨∑ j, (c j : ℂ) • b j,
        (hrat_iff _).mpr fun j ↦ by rw [basis_repr_sum_smul]; exact (c j).property⟩
      left_inv v := Subtype.ext (b.sum_repr v.val)
      right_inv c := funext fun j ↦ Subtype.ext (basis_repr_sum_smul b (fun m ↦ (c m : ℂ)) j)
      map_add' _ _ := funext fun _ ↦ Subtype.ext (by simp)
      map_smul' q v := funext fun j ↦ Subtype.ext (by
        change b.repr (q • v.val) j = q • b.repr v.val j
        rw [← algebraMap_smul ℂ q v.val, map_smul, smul_apply]; simp [Algebra.smul_def]) }
  have _ : FiniteDimensional ℚ (Fin X.dim → S_rat) := Module.Finite.equiv eLat
  have _ : FiniteDimensional ℚ S_rat :=
    Module.Finite.of_surjective (LinearMap.proj i₀ : (Fin X.dim → S_rat) →ₗ[ℚ] S_rat)
      fun s ↦ ⟨fun _ ↦ s, rfl⟩
  have hfr_S : Module.finrank ℚ S_rat = 2 := by
    have h1 := eLat.finrank_eq
    rw [hfr_lat, Module.finrank_pi_fintype ℚ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at h1; nlinarith
  have h1_S : (1 : ℂ) ∈ S := by change (1 : ℂ) • b i₀ ∈ ratLattice X; simpa using hb_mem i₀
  have hmul_S : ∀ {α β : ℂ}, α ∈ S → β ∈ S → α * β ∈ S := fun {α β} hα hβ ↦ by
    obtain ⟨Aα, hAα_lat, hAα_b⟩ := exists_endomorphism_on_latticeComplexBasis hrank
      (fun m ↦ if m = i₀ then α • b i₀ else 0) (fun _ ↦ by split_ifs; exacts [hα, zero_mem _])
    change (α * β) • b i₀ ∈ ratLattice X
    rw [mul_comm, mul_smul, ← show Aα (b i₀) = α • b i₀ by simpa using hAα_b i₀,
      ← LinearMap.map_smul]; exact hAα_lat _ hβ
  let S_ring : Subring ℂ :=
    { carrier := S, mul_mem' := hmul_S, one_mem' := h1_S, add_mem' := S_rat.add_mem,
      zero_mem' := S_rat.zero_mem, neg_mem' := S_rat.neg_mem }
  have hinv_S : ∀ α ∈ S_ring, α⁻¹ ∈ S_ring := fun α hα ↦ by
    by_cases hα0 : α = 0
    · subst hα0; simp [S_ring.zero_mem]
    · let mulL : S_rat →ₗ[ℚ] S_rat :=
        { toFun x := ⟨α * x.val, hmul_S hα x.property⟩, map_add' x y :=
            Subtype.ext (mul_add α x.val y.val),
          map_smul' q x := Subtype.ext (by
            change α * (q • x.val) = q • (α * x.val); rw [mul_smul_comm]) }
      obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp fun _ _ h ↦
        Subtype.ext (mul_left_cancel₀ hα0 (congrArg Subtype.val h)) : Surjective mulL) ⟨1, h1_S⟩
      exact (eq_inv_of_mul_eq_one_right (congrArg Subtype.val hy)) ▸ y.property
  let K : Subfield ℂ := S_ring.toSubfield hinv_S
  let eKS : K ≃ₗ[ℚ] S_rat :=
    { toFun x := ⟨x.val, x.property⟩, invFun x := ⟨x.val, x.property⟩, left_inv _ :=
        rfl, right_inv _ := rfl,
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hK_im : ∃ α : K, (α : ℂ).im ≠ 0 := by
    by_contra hall_re; push Not at hall_re
    let spanMap : (Fin X.dim → ℝ) →ₗ[ℝ] X.space :=
      { toFun c := ∑ j : Fin X.dim, c j • b j,
        map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib],
        map_smul' r c := by simp [Finset.smul_sum, mul_smul] }
    have hlat_sub : (X.lattice : Set X.space) ⊆ LinearMap.range spanMap := fun v hv ↦ by
      refine ⟨fun j ↦ (b.repr v j).re, ?_⟩
      change (∑ j : Fin X.dim, (b.repr v j).re • b j) = v; conv_rhs => rw [← b.sum_repr v]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have him0 : (b.repr v j).im = 0 :=
        hall_re ⟨b.repr v j, (hrat_iff v).mp (Submodule.subset_span hv) j⟩
      rw [← Complex.coe_smul, show ((b.repr v j).re : ℂ) = b.repr v j by
        apply Complex.ext <;> simp [him0]]
    have htop_le : (⊤ : Submodule ℝ X.space) ≤ LinearMap.range spanMap := by
      rw [← IsZLattice.span_top (K := ℝ) (L := X.lattice)]; exact Submodule.span_le.mpr hlat_sub
    have hfr_top : Module.finrank ℝ X.space ≤ Module.finrank ℝ (Fin X.dim → ℝ) :=
      finrank_top (R := ℝ) (M := X.space).symm.le.trans <|
        (Submodule.finrank_mono htop_le).trans (LinearMap.finrank_range_le spanMap)
    rw [X.finrank_real_space, Module.finrank_pi_fintype ℝ] at hfr_top
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hfr_top; omega
  exact ⟨K, eKS.finrank_eq.trans hfr_S, hK_im, hrat_iff⟩

private lemma exists_complexBasis_directSum_of_maximal_rank {X : ComplexTorus.{u}}
    (hX : 1 ≤ X.dim) (hrank : Module.finrank ℤ X.End = 2 * X.dim ^ 2) :
    ∃ (K : Subfield ℂ) (wC : Module.Basis (Fin X.dim) ℂ X.space) (I : Fin X.dim → Submodule ℤ K),
      (∃ α : K, (α : ℂ).im ≠ 0) ∧
      (∀ i, Module.Finite ℤ (I i) ∧ Submodule.span ℚ (I i : Set K) = ⊤) ∧
      ∀ v : X.space, v ∈ X.lattice ↔
        ∀ i, wC.repr v i ∈ (I i).map K.subtype.toIntLinearMap := by
  classical
  obtain ⟨K, hfr_K, hK_im, hrat_iff⟩ := exists_quadratic_subfield_of_maximal_rank hX hrank
  let b := X.latticeComplexBasis
  have hK_smul : ∀ (c : K) {v : X.space}, v ∈ ratLattice X → (c : ℂ) • v ∈ ratLattice X :=
    fun c _ hv ↦ (hrat_iff _).mpr fun j ↦ by
      rw [map_smul, smul_apply, smul_eq_mul]; exact K.mul_mem c.property
          ((hrat_iff _).mp hv j)
  let _ : SMul K (ratLattice X) := ⟨fun c v ↦ ⟨(c : ℂ) • v.val, hK_smul c v.property⟩⟩
  let _ : Module K (ratLattice X) :=
    { one_smul := fun v ↦ Subtype.ext (one_smul ℂ v.val)
      mul_smul := fun c₁ c₂ v ↦ Subtype.ext (mul_smul (c₁ : ℂ) (c₂ : ℂ) v.val)
      smul_zero := fun c ↦ Subtype.ext (smul_zero (c : ℂ))
      smul_add := fun c v₁ v₂ ↦ Subtype.ext (smul_add (c : ℂ) v₁.val v₂.val)
      add_smul := fun c₁ c₂ v ↦ Subtype.ext (add_smul (c₁ : ℂ) (c₂ : ℂ) v.val)
      zero_smul := fun v ↦ Subtype.ext (zero_smul ℂ v.val) }
  have _ : IsScalarTower ℚ K (ratLattice X) := ⟨fun q c v ↦ Subtype.ext (by
    change (((q • c : K) : ℂ)) • v.val = q • ((c : ℂ) • v.val)
    rw [show ((q • c : K) : ℂ) = (q : ℂ) * c by simp [Rat.smul_def], mul_smul,
      ← algebraMap_smul ℂ q]; rfl)⟩
  let bK : Module.Basis (Fin X.dim) K (ratLattice X) := Module.Basis.ofEquivFun
    { toFun v j := ⟨b.repr v.val j, (hrat_iff v.val).mp v.property j⟩
      invFun c := ⟨∑ j, (c j : ℂ) • b j,
        (hrat_iff _).mpr fun j ↦ by rw [basis_repr_sum_smul]; exact (c j).property⟩
      left_inv v := Subtype.ext (b.sum_repr v.val)
      right_inv c := funext fun j ↦ Subtype.ext (basis_repr_sum_smul b (fun m ↦ (c m : ℂ)) j)
      map_add' _ _ := funext fun _ ↦ Subtype.ext (by simp)
      map_smul' c v := funext fun j ↦ Subtype.ext (by
        change b.repr ((c : ℂ) • v.val) j = (c : ℂ) * b.repr v.val j
        rw [map_smul, smul_apply, smul_eq_mul]) }
  have _ : FiniteDimensional K (ratLattice X) := Module.Finite.of_basis bK
  have hfr_K_lat : Module.finrank K (ratLattice X) = X.dim := by
    simpa using Module.finrank_eq_card_basis bK
  let M : Submodule ℤ (ratLattice X) := X.lattice.comap ((ratLattice X).subtype.restrictScalars ℤ)
  let eMLat : M ≃ₗ[ℤ] X.lattice :=
    { toFun x := ⟨x.val.val, x.property⟩, invFun y :=
        ⟨⟨y.val, Submodule.subset_span y.property⟩, y.property⟩,
      left_inv _ := rfl, right_inv _ := rfl, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have _ : Module.Finite ℤ M := Module.Finite.equiv eMLat.symm
  have hM_span : Submodule.span ℚ (M : Set (ratLattice X)) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    have hsub : (X.lattice : Set X.space) ⊆
        Submodule.map (ratLattice X).subtype (Submodule.span ℚ (M : Set (ratLattice X))) :=
      fun x hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, Submodule.subset_span hx, rfl⟩
    obtain ⟨w, hw, hw_eq⟩ := Submodule.span_le.mpr hsub v.property; exact Subtype.ext hw_eq ▸ hw
  obtain ⟨wK₀, I₀, hI₀_props, hM_iff₀⟩ := exists_quadratic_lattice_directSum hfr_K M hM_span
  let wK : Module.Basis (Fin X.dim) K (ratLattice X) := wK₀.reindex (finCongr hfr_K_lat)
  let I : Fin X.dim → Submodule ℤ K := fun i ↦ I₀ ((finCongr hfr_K_lat).symm i)
  have hM_iff : ∀ v : ratLattice X, v ∈ M ↔ ∀ i : Fin X.dim, wK.repr v i ∈ I i := fun v ↦
    (hM_iff₀ v).trans ⟨fun h i ↦ by simpa [wK, I] using h ((finCongr hfr_K_lat).symm i),
      fun h j ↦ by simpa [wK, I] using h (finCongr hfr_K_lat j)⟩
  let wVec : Fin X.dim → X.space := fun i ↦ (wK i : X.space)
  have hwVec_span : ⊤ ≤ Submodule.span ℂ (Set.range wVec) := by
    rw [← b.span_eq, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    let bj : ratLattice X := ⟨b j, Submodule.subset_span (X.latticeComplexBasis_mem j)⟩
    have hbj : b j = ∑ i : Fin X.dim, ((wK.repr bj i : K) : ℂ) • wVec i := by
      have h := congrArg Subtype.val (wK.sum_repr bj).symm; rwa [Submodule.coe_sum] at h
    rw [hbj]; exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let wC : Module.Basis (Fin X.dim) ℂ X.space :=
    basisOfTopLeSpanOfCardEqFinrank wVec hwVec_span (by rw [Fintype.card_fin, dim_def])
  have hwC_apply : ∀ i : Fin X.dim, wC i = (wK i : X.space) := fun i ↦ by
    simp [wC, coe_basisOfTopLeSpanOfCardEqFinrank, wVec]
  refine ⟨K, wC, I, hK_im, fun i ↦ hI₀_props _, fun v ↦ ⟨fun hv i ↦ ?_, fun hJ ↦ ?_⟩⟩
  · let vQ : ratLattice X := ⟨v, Submodule.subset_span hv⟩
    have hv_sum : v = ∑ m : Fin X.dim, ((wK.repr vQ m : K) : ℂ) • wC m := by
      have h := congrArg Subtype.val (wK.sum_repr vQ).symm; rw [Submodule.coe_sum] at h
      exact h.trans (Finset.sum_congr rfl fun m _ ↦ by rw [hwC_apply]; rfl)
    have hcoord : wC.repr v i = ((wK.repr vQ i : K) : ℂ) := by
      conv_lhs => rw [hv_sum]; exact basis_repr_sum_smul wC _ i
    exact hcoord ▸ ⟨wK.repr vQ i, (hM_iff vQ).mp hv i, rfl⟩
  · choose c hc_I hc_eq using hJ
    let vQ : ratLattice X := ∑ i : Fin X.dim, c i • wK i
    have hvQ_val : (vQ : X.space) = v := by
      have h1 : (vQ : X.space) = ∑ i : Fin X.dim, ((c i : K) : ℂ) • wC i := by
        dsimp only [vQ]; rw [Submodule.coe_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hwC_apply]; rfl
      rw [h1]; conv_rhs => rw [← wC.sum_repr v]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [show ((c i : K) : ℂ) = wC.repr v i from hc_eq i]
    exact hvQ_val ▸ (hM_iff vQ).mpr fun i ↦ by rw [basis_repr_sum_smul]; exact hc_I i

private lemma exists_iso_finPi_cm_of_maximal_rank {X : ComplexTorus.{u}} (hX : 1 ≤ X.dim)
    (hrank : Module.finrank ℤ X.End = 2 * X.dim ^ 2) :
    ∃ E : Fin X.dim → ComplexTorus.{u},
      (∀ i, (E i).HasComplexMultiplication) ∧ (∀ i j, (E i).AreIsogenous (E j)) ∧
      Nonempty (X.Iso (finPi E)) := by
  classical
  obtain ⟨K, wC, I, ⟨α₀, hα₀_im⟩, hI_props, hlat_iff⟩ :=
    exists_complexBasis_directSum_of_maximal_rank hX hrank
  let J : Fin X.dim → Submodule ℤ ℂ := fun i ↦ (I i).map K.subtype.toIntLinearMap
  have hJ_span_R : ∀ i : Fin X.dim, Submodule.span ℝ (J i : Set ℂ) = ⊤ := fun i ↦ by
    obtain ⟨N₁, hN₁_pos, hN₁⟩ := exists_pos_nat_smul_mem_of_span_rat_top (I i) (hI_props i).2 1
    obtain ⟨N₂, hN₂_pos, hN₂⟩ := exists_pos_nat_smul_mem_of_span_rat_top (I i) (hI_props i).2 α₀
    have h1_span : (1 : ℂ) ∈ Submodule.span ℝ (J i : Set ℂ) := by
      have hsm := Submodule.smul_mem (Submodule.span ℝ (J i : Set ℂ)) (N₁ : ℝ)⁻¹
        (Submodule.subset_span (show ((N₁ : ℝ) : ℂ) ∈ J i from ⟨N₁ • (1 : K), hN₁, by simp⟩))
      rwa [Complex.real_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN₁_pos.ne'), Complex.ofReal_one] at hsm
    have hα_span : (α₀ : ℂ) ∈ Submodule.span ℝ (J i : Set ℂ) := by
      have hsm := Submodule.smul_mem (Submodule.span ℝ (J i : Set ℂ)) (N₂ : ℝ)⁻¹
        (Submodule.subset_span (show (N₂ : ℝ) • (α₀ : ℂ) ∈ J i from
          ⟨N₂ • α₀, hN₂, by simp [Complex.real_smul]⟩))
      rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN₂_pos.ne'), one_smul] at hsm
    let bUHP := upperHalfPlaneBasis (α₀ : ℂ) hα₀_im
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hz := (bUHP.sum_repr z).symm
    rw [Fin.sum_univ_two, upperHalfPlaneBasis_zero, upperHalfPlaneBasis_one] at hz; rw [hz]
    exact add_mem (Submodule.smul_mem _ _ hα_span) (Submodule.smul_mem _ _ h1_span)
  let W : Fin X.dim → Submodule ℂ X.space := fun i ↦ Submodule.span ℂ {wC i}
  let eW : ∀ i : Fin X.dim, ℂ ≃ₗ[ℂ] W i :=
    fun i ↦ LinearEquiv.toSpanNonzeroSingleton ℂ X.space (wC i) (wC.ne_zero i)
  have heW_sub : ∀ (i : Fin X.dim) (z : ℂ), (W i).subtype (eW i z) = z • wC i := fun _ _ ↦ rfl
  have heW_mem_lat : ∀ (i : Fin X.dim) (z : ℂ), (W i).subtype (eW i z) ∈ X.lattice ↔ z ∈ J i :=
    fun i z ↦ by
      rw [heW_sub, hlat_iff]; refine ⟨fun h ↦ ?_, fun hz j ↦ ?_⟩
      · have hi := h i
        rwa [map_smul, wC.repr_self, smul_apply, Finsupp.single_eq_same, smul_eq_mul,
          mul_one] at hi
      · rw [map_smul, wC.repr_self, smul_apply, smul_eq_mul]
        by_cases hji : j = i
        · subst hji; rwa [Finsupp.single_eq_same, mul_one]
        · rw [Finsupp.single_eq_of_ne hji, mul_zero]; exact (J j).zero_mem
  have hW_sub : ∀ i : Fin X.dim, X.IsSubtorusSubspace (W i) := fun i ↦ by
    rw [isSubtorusSubspace_iff]
    refine le_antisymm (Submodule.span_le.mpr Set.inter_subset_left) fun v hv ↦ ?_
    let z : ℂ := (eW i).symm ⟨v, hv⟩
    have hv_eq : v = z • wC i := (congrArg Subtype.val ((eW i).apply_symm_apply ⟨v, hv⟩)).symm
    let smulMap : ℂ →ₗ[ℝ] X.space :=
      { toFun c := c • wC i, map_add' c₁ c₂ := add_smul c₁ c₂ _,
        map_smul' r c := by simp [Complex.real_smul, mul_smul] }
    have hmap : Submodule.map smulMap (Submodule.span ℝ (J i : Set ℂ)) ≤
        Submodule.span ℝ ((W i : Set X.space) ∩ X.lattice) := by
      rw [Submodule.map_span]; refine Submodule.span_mono ?_
      rintro _ ⟨c, hcJ, rfl⟩
      exact ⟨Submodule.smul_mem (W i) c (Submodule.mem_span_singleton_self (wC i)),
        (heW_mem_lat i c).mpr hcJ⟩
    rw [hv_eq]; exact hmap (Submodule.mem_map_of_mem (hJ_span_R i ▸ Submodule.mem_top))
  let E : Fin X.dim → ComplexTorus.{u} := fun i ↦ X.subtorus (W i) (hW_sub i)
  have hE_ell : ∀ i : Fin X.dim, (E i).IsEllipticCurve := fun i ↦ by
    rw [isEllipticCurve_iff, dim_subtorus, ← (eW i).finrank_eq, Module.finrank_self ℂ]
  let isoSpace : X.space ≃ₗ[ℂ] (finPi E).space :=
    { toFun v i := eW i (wC.repr v i)
      invFun u := ∑ i : Fin X.dim, (W i).subtype (u i)
      left_inv v := wC.sum_repr v
      right_inv u := funext fun i ↦ by
        let z : Fin X.dim → ℂ := fun j ↦ (eW j).symm (u j)
        have hsum_eq : (∑ j : Fin X.dim, (W j).subtype (u j)) = ∑ j, z j • wC j :=
          Finset.sum_congr rfl fun j _ ↦
            (congrArg (W j).subtype ((eW j).apply_symm_apply (u j))).symm
        change eW i (wC.repr (∑ j : Fin X.dim, (W j).subtype (u j)) i) = u i
        rw [hsum_eq, basis_repr_sum_smul]; exact (eW i).apply_symm_apply (u i)
      map_add' v₁ v₂ := funext fun i ↦ by
        change eW i (wC.repr (v₁ + v₂) i) = eW i (wC.repr v₁ i) + eW i (wC.repr v₂ i)
        rw [map_add, add_apply, map_add]
      map_smul' c v := funext fun i ↦ by
        change eW i (wC.repr (c • v) i) = c • eW i (wC.repr v i)
        rw [map_smul, smul_apply, map_smul] }
  have hiso_fwd : ∀ v ∈ X.lattice, isoSpace v ∈ (finPi E).lattice := fun v hv i _ ↦
    (heW_mem_lat i _).mpr ((hlat_iff v).mp hv i)
  have hiso_bwd : ∀ u ∈ (finPi E).lattice, isoSpace.symm u ∈ X.lattice := fun u hu ↦ by
    refine (hlat_iff _).mpr fun i ↦ ?_
    let z : Fin X.dim → ℂ := fun j ↦ (eW j).symm (u j)
    have hsum_eq : isoSpace.symm u = ∑ j : Fin X.dim, z j • wC j := by
      change (∑ j : Fin X.dim, (W j).subtype (u j)) = ∑ j, z j • wC j
      exact Finset.sum_congr rfl fun j _ ↦ (congrArg (W j).subtype ((eW j).apply_symm_apply _)).symm
    rw [hsum_eq, basis_repr_sum_smul]
    have hui : (W i).subtype (u i) ∈ X.lattice := hu i trivial
    exact (heW_mem_lat i (z i)).mp (by rwa [(eW i).apply_symm_apply (u i)])
  let eIso : X.Iso (finPi E) := Iso.ofAnalyticEquiv isoSpace hiso_fwd hiso_bwd
  have hisog_pair : ∀ i j : Fin X.dim, (E i).AreIsogenous (E j) := fun i j ↦ by
    have ⟨hIi_fin, _⟩ := hI_props i
    have _ : Module.Free ℤ (I i) := module_free_of_submodule_rat_space (I i)
    let bIi := Module.Free.chooseBasis ℤ (I i)
    choose N_of hN_pos hN_mem using fun m ↦
      exists_pos_nat_smul_mem_of_span_rat_top (I j) (hI_props j).2 (bIi m : K)
    let N : ℕ := ∏ m, N_of m
    have hN_all_pos : 0 < N := Finset.prod_pos fun m _ ↦ hN_pos m
    have hN_Ij : ∀ α ∈ I i, N • α ∈ I j := fun α hα ↦ by
      rw [submodule_basis_sum_repr bIi hα, Finset.smul_sum]; refine sum_mem fun m _ ↦ ?_
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem N_of (Finset.mem_univ m)
      dsimp only [N]; rw [smul_comm, hk, mul_comm (N_of m) k, mul_nsmul']
      exact (I j).smul_mem _ ((I j).nsmul_mem (hN_mem m) k)
    let eij : (E i).space ≃ₗ[ℂ] (E j).space := (eW i).symm.trans (eW j)
    let Lij : (E i).space →ₗ[ℂ] (E j).space := (N : ℂ) • eij.toLinearMap
    have hLij_lat : ∀ u ∈ (E i).lattice, Lij u ∈ (E j).lattice := fun u hu ↦ by
      obtain ⟨α, hα, hα_eq⟩ := (heW_mem_lat i _).mp (by rwa [(eW i).apply_symm_apply u])
      have hN_in : (N : ℂ) * (eW i).symm u ∈ J j :=
        ⟨N • α, hN_Ij α hα, by rw [← hα_eq]; simp [nsmul_eq_mul]⟩
      have hval : (Lij u : W j) = eW j ((N : ℂ) * (eW i).symm u) := by
        change (N : ℂ) • eW j ((eW i).symm u) = _; rw [← map_smul, smul_eq_mul]
      change (W j).subtype (Lij u) ∈ X.lattice; rw [hval]; exact (heW_mem_lat j _).mpr hN_in
    let fij : (E i).Hom (E j) := Hom.ofAnalytic Lij hLij_lat
    refine ⟨fij, (fij.isIsogeny_iff_bijective_analyticRep).mpr ?_⟩
    rw [show fij.analyticRep = Lij from analyticRep_ofAnalytic _ _]
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_all_pos.ne'
    refine ⟨fun u₁ u₂ h ↦ eij.injective (smul_right_injective _ hNC h),
      fun v ↦ ⟨(N : ℂ)⁻¹ • eij.symm v, ?_⟩⟩
    change (N : ℂ) • eij ((N : ℂ)⁻¹ • eij.symm v) = v
    rw [map_smul, eij.apply_symm_apply, smul_smul, mul_inv_cancel₀ hNC, one_smul]
  have hE_CM : ∀ i : Fin X.dim, (E i).HasComplexMultiplication := fun i ↦ by
    refine ⟨hE_ell i, ?_⟩
    have hfr_pow : Module.finrank ℤ X.End = Module.finrank ℤ ((E i).pow X.dim).End :=
      (eIso.areIsogenous.trans (AreIsogenous.finPi fun j ↦ hisog_pair j i)).finrank_end_eq
    rw [hrank, finrank_end_pow] at hfr_pow
    have hg2_pos : 0 < X.dim ^ 2 := by positivity
    nlinarith
  exact ⟨E, hE_CM, hisog_pair, ⟨eIso⟩⟩

/-- **Characterization of complex tori of maximal endomorphism rank**: for any complex torus `X` of
dimension `1 ≤ X.dim`, the following are equivalent:
1. `Module.finrank ℤ X.End = 2 * X.dim ^ 2` (attaining Shimizu's upper bound);
2. `X` is isogenous to the `X.dim`-fold power `E.pow X.dim` of an elliptic curve `E` with complex
   multiplication;
3. `X` is isomorphic to a product `finPi E` of `X.dim` pairwise isogenous elliptic curves `E i`
   with complex multiplication. -/
theorem maximalEndomorphismRank_tfae {X : ComplexTorus.{u}} (hX : 1 ≤ X.dim) :
    List.TFAE
      [Module.finrank ℤ X.End = 2 * X.dim ^ 2,
       (∃ E : ComplexTorus.{u}, E.HasComplexMultiplication ∧ X.AreIsogenous (E.pow X.dim)),
       (∃ E : Fin X.dim → ComplexTorus.{u}, (∀ i, (E i).HasComplexMultiplication) ∧
         (∀ i j, (E i).AreIsogenous (E j)) ∧ Nonempty (X.Iso (finPi E)))] := by
  tfae_have 1 → 3 := exists_iso_finPi_cm_of_maximal_rank hX
  tfae_have 3 → 2
  | ⟨E, hCM, hisog, ⟨eIso⟩⟩ =>
    ⟨E ⟨0, hX⟩, hCM ⟨0, hX⟩,
      eIso.areIsogenous.trans (AreIsogenous.finPi fun i ↦ hisog i ⟨0, hX⟩)⟩
  tfae_have 2 → 1
  | ⟨E, hCM, hisog⟩ => by rw [hisog.finrank_end_eq, finrank_end_pow, hCM.2, mul_comm]
  tfae_finish

/-- A positive-dimensional complex torus `X` has `finrank ℤ X.End = 2 * X.dim ^ 2` if and only if
`X` is isogenous to `E.pow X.dim` for some elliptic curve `E` with complex multiplication. -/
theorem finrank_end_eq_two_mul_dim_sq_iff_areIsogenous_pow {X : ComplexTorus.{u}}
    (hX : 1 ≤ X.dim) :
    Module.finrank ℤ X.End = 2 * X.dim ^ 2 ↔
      ∃ E : ComplexTorus.{u}, E.HasComplexMultiplication ∧ X.AreIsogenous (E.pow X.dim) :=
  (maximalEndomorphismRank_tfae hX).out 1 2

/-- A positive-dimensional complex torus `X` has `finrank ℤ X.End = 2 * X.dim ^ 2` if and only if
`X` is isomorphic to a product `finPi E` of `X.dim` pairwise isogenous elliptic curves `E i` with
complex multiplication. -/
theorem finrank_end_eq_two_mul_dim_sq_iff_iso_finPi {X : ComplexTorus.{u}} (hX : 1 ≤ X.dim) :
    Module.finrank ℤ X.End = 2 * X.dim ^ 2 ↔
      ∃ E : Fin X.dim → ComplexTorus.{u},
        (∀ i, (E i).HasComplexMultiplication) ∧
        (∀ i j, (E i).AreIsogenous (E j)) ∧
        Nonempty (X.Iso (finPi E)) :=
  (maximalEndomorphismRank_tfae hX).out 1 3

/-- A positive-dimensional complex torus `X` is isogenous to `E.pow X.dim` for a CM elliptic curve
`E` if and only if `X` is isomorphic to a product of `X.dim` pairwise isogenous CM elliptic
curves. -/
theorem exists_cm_areIsogenous_pow_iff_iso_finPi {X : ComplexTorus.{u}} (hX : 1 ≤ X.dim) :
    (∃ E : ComplexTorus.{u}, E.HasComplexMultiplication ∧ X.AreIsogenous (E.pow X.dim)) ↔
      (∃ E : Fin X.dim → ComplexTorus.{u},
        (∀ i, (E i).HasComplexMultiplication) ∧
        (∀ i j, (E i).AreIsogenous (E j)) ∧
        Nonempty (X.Iso (finPi E))) :=
  (maximalEndomorphismRank_tfae hX).out 2 3

/-- Isogeny invariance of attaining Shimizu's maximal endomorphism rank `2 * dim ^ 2`. -/
theorem AreIsogenous.finrank_end_eq_two_mul_dim_sq_iff {X Y : ComplexTorus.{u}}
    (h : X.AreIsogenous Y) :
    Module.finrank ℤ X.End = 2 * X.dim ^ 2 ↔ Module.finrank ℤ Y.End = 2 * Y.dim ^ 2 := by
  rw [h.finrank_end_eq, h.dim_eq]

/-! ### 4. Concrete `2`-dimensional CM and non-CM upper-half-plane benchmarks -/

/-- **Positive maximal-rank witness in dimension `2`**: the square `(E_i)^2` of the Gaussian
elliptic curve `E_i = ℂ / (ℤ i + ℤ)` has `finrank ℤ End = 8 = 2 * 2 ^ 2`. -/
theorem finrank_end_pow_two_ofUpperHalfPlane_I :
    Module.finrank ℤ ((ofUpperHalfPlane Complex.I (by simp)).pow 2).End = 8 := by
  rw [finrank_end_pow, hasComplexMultiplication_ofUpperHalfPlane_I.2]; norm_num

/-- The elliptic curve `ℂ / (ℤ · 2^(1/3) i + ℤ)` has `finrank ℤ End = 1`. -/
theorem finrank_end_ofUpperHalfPlane_cbrt_two_mul_I :
    have hτ : ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I).im ≠ 0 := by simp
    Module.finrank ℤ
      (ofUpperHalfPlane ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I) hτ).End = 1 := by
  intro hτ
  let E := ofUpperHalfPlane ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I) hτ
  have hE : E.IsEllipticCurve := isEllipticCurve_ofUpperHalfPlane _ hτ
  have hle : Module.finrank ℤ E.End ≤ 2 := hE.finrank_end_le_two
  have hge : 1 ≤ Module.finrank ℤ E.End := hE.one_le_finrank_end
  have hne : Module.finrank ℤ E.End ≠ 2 := fun h2 ↦
    not_hasComplexMultiplication_ofUpperHalfPlane_cbrt_two_mul_I ⟨hE, h2⟩
  dsimp only [E] at hle hge hne; omega

/-- **Negative non-maximal-rank witness in dimension `2`**: for `τ = 2^(1/3) i`, the `2`-dimensional
product `(E_τ)^2` has `finrank ℤ End = 4 < 8 = 2 * 2 ^ 2`. -/
theorem finrank_end_pow_two_ofUpperHalfPlane_cbrt_two_mul_I :
    have hτ : ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I).im ≠ 0 := by simp
    Module.finrank ℤ
      ((ofUpperHalfPlane ((((2 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.I) hτ).pow 2).End = 4 := by
  intro hτ
  rw [finrank_end_pow, finrank_end_ofUpperHalfPlane_cbrt_two_mul_I]; norm_num

end ComplexTorus

end PaperLib.AlgebraicGeometry
