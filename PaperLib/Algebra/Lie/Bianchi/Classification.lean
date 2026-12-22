module

public import PaperLib.Algebra.Lie.Bianchi.Equivalences
public import PaperLib.Algebra.Lie.Bianchi.NonIsomorphism

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bianchi--Behr Classification Theorem for 3-Dimensional Real Lie Algebras

This module proves the exhaustive Bianchi--Behr classification of 3-dimensional real Lie algebras:
existence of a real Lie algebra isomorphism onto a Bianchi--Behr algebra for every 3-dimensional
real Lie algebra (`LieAlgebra.exists_bianchiType_lieEquiv`) and uniqueness of the Bianchi--Behr
type (`LieAlgebra.existsUnique_bianchiType_lieEquiv`).

## Main declarations

* `LieAlgebra.exists_bianchiType_lieEquiv`: every 3-dimensional real Lie algebra `L` is isomorphic
  as a real Lie algebra to `BianchiAlgebra T` for some `T : BianchiType`.
* `LieAlgebra.existsUnique_bianchiType_lieEquiv`: every 3-dimensional real Lie algebra `L` is
  isomorphic as a real Lie algebra to `BianchiAlgebra T` for a unique `T : BianchiType`.

## References

* Robbert W. Scholtens, Marcello Seri, Holger Waalkens, Rien van de Weygaert, *Fundamental
  Cosmic Anisotropy and its Ramifications I: Killing vector fields and constructing their
  metric*, arXiv:2408.04938 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace LieAlgebra

open Matrix

private lemma lie_mem_derivedSeries_one {L : Type*} [LieRing L] [LieAlgebra ℝ L] (x y : L) :
    ⁅x, y⁆ ∈ LieAlgebra.derivedSeries ℝ L 1 := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie trivial trivial

private lemma derived_le_span_singleton {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (v₀ : L) (hbr : ∀ x y : L, ⁅x, y⁆ ∈ Submodule.span ℝ {v₀}) :
    (LieAlgebra.derivedSeries ℝ L 1).toSubmodule ≤ Submodule.span ℝ {v₀} := by
  intro z hz
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ ↦ Submodule.add_mem _) (fun r _ _ ↦ Submodule.smul_mem _ r) hz
  rintro _ ⟨x, -, y, -, rfl⟩
  exact hbr x y

/-! ### Exhaustive classification (`exists_bianchiType_lieEquiv`) -/

private lemma lie_eq_of_basis_three {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin 3) ℝ L) (u₀ u₁ u₂ : L)
    (hb0 : b 0 = u₀) (hb1 : b 1 = u₁) (hb2 : b 2 = u₂) (x y : L) :
    ⁅x, y⁆ = (b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0) • ⁅u₀, u₁⁆ +
      (b.repr x 1 * b.repr y 2 - b.repr x 2 * b.repr y 1) • ⁅u₁, u₂⁆ +
      (b.repr x 2 * b.repr y 0 - b.repr x 0 * b.repr y 2) • ⁅u₂, u₀⁆ := by
  have hx : x = b.repr x 0 • u₀ + b.repr x 1 • u₁ + b.repr x 2 • u₂ := by
    have hs := b.sum_repr x; rw [Fin.sum_univ_three] at hs; simpa [hb0, hb1, hb2] using hs.symm
  have hy : y = b.repr y 0 • u₀ + b.repr y 1 • u₁ + b.repr y 2 • u₂ := by
    have hs := b.sum_repr y; rw [Fin.sum_univ_three] at hs; simpa [hb0, hb1, hb2] using hs.symm
  have h10 : ⁅u₁, u₀⁆ = -⁅u₀, u₁⁆ := (lie_skew u₁ u₀).symm
  have h21 : ⁅u₂, u₁⁆ = -⁅u₁, u₂⁆ := (lie_skew u₂ u₁).symm
  have h02 : ⁅u₀, u₂⁆ = -⁅u₂, u₀⁆ := (lie_skew u₀ u₂).symm
  conv_lhs => rw [hx, hy]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h10, h21, h02]
  module

private lemma linearIndependent_of_cols {L : Type*} [AddCommGroup L] [Module ℝ L]
    (b : Module.Basis (Fin 3) ℝ L) (u₀ u₁ u₂ : L) (C : Matrix (Fin 3) (Fin 3) ℝ) (hC : C.det ≠ 0)
    (hu0 : u₀ = C 0 0 • b 0 + C 1 0 • b 1 + C 2 0 • b 2)
    (hu1 : u₁ = C 0 1 • b 0 + C 1 1 • b 1 + C 2 1 • b 2)
    (hu2 : u₂ = C 0 2 • b 0 + C 1 2 • b 1 + C 2 2 • b 2) :
    LinearIndependent ℝ ![u₀, u₁, u₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hv0 : C *ᵥ g = 0 := by
    ext r
    have hr := congrArg (fun x ↦ b.repr x r) hg
    simp only [map_smul, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, hu0, hu1, hu2, map_add, b.repr_self,
      FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.single_apply,
      smul_eq_mul, map_zero, FunLike.coe_zero, Pi.zero_apply] at hr
    fin_cases r <;>
      · simp at hr
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        linear_combination hr
  have hinv : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C (Ne.isUnit hC)
  have hg0 : g = 0 := by
    calc g = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ g := (Matrix.one_mulVec g).symm
      _ = (C⁻¹ * C) *ᵥ g := by rw [hinv]
      _ = C⁻¹ *ᵥ (C *ᵥ g) := (Matrix.mulVec_mulVec g C⁻¹ C).symm
      _ = C⁻¹ *ᵥ 0 := by rw [hv0]
      _ = 0 := Matrix.mulVec_zero C⁻¹
  rw [hg0, Pi.zero_apply]

private noncomputable def lieEquivBianchiLieOfVectors {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (hdim : Module.finrank ℝ L = 3) (p : BianchiParams)
    (hp : p.a * p.n₁ = 0) (u₀ u₁ u₂ : L) (hli : LinearIndependent ℝ ![u₀, u₁, u₂])
    (h01 : ⁅u₀, u₁⁆ = p.n₃ • u₂ - p.a • u₁)
    (h12 : ⁅u₁, u₂⁆ = p.n₁ • u₀)
    (h20 : ⁅u₂, u₀⁆ = p.n₂ • u₁ + p.a • u₂) :
    L ≃ₗ⁅ℝ⁆ BianchiLie p hp :=
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hb0 : b 0 = u₀ := coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim]) ▸ rfl
  have hb1 : b 1 = u₁ := coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim]) ▸ rfl
  have hb2 : b 2 = u₂ := coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim]) ▸ rfl
  { toFun := fun x ↦ ⟨b.repr x 0, b.repr x 1, b.repr x 2⟩
    invFun y := y.x₁ • u₀ + y.x₂ • u₁ + y.x₃ • u₂
    left_inv := fun x ↦ by
      have hs := b.sum_repr x; rw [Fin.sum_univ_three] at hs; simpa [b] using hs
    right_inv := fun y ↦ by rw [← hb0, ← hb1, ← hb2]; ext <;> simp
    map_add' := fun x y ↦ by ext <;> simp
    map_smul' := fun r x ↦ by ext <;> simp
    map_lie' := fun {x y} ↦ by
      rw [lie_eq_of_basis_three b u₀ u₁ u₂ hb0 hb1 hb2 x y, h01, h12, h20, ← hb0, ← hb1, ← hb2]
      ext <;> (simp; ring) }

private noncomputable def lieEquivTable2OfBrackets {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (hdim : Module.finrank ℝ L = 3) (S : BianchiTable2Type)
    (u₀ u₁ u₂ : L) (hli : LinearIndependent ℝ ![u₀, u₁, u₂]) (c01 c12 c20 : Fin 3 → ℝ)
    (h01 : ⁅u₀, u₁⁆ = c01 0 • u₀ + c01 1 • u₁ + c01 2 • u₂)
    (h12 : ⁅u₁, u₂⁆ = c12 0 • u₀ + c12 1 • u₁ + c12 2 • u₂)
    (h20 : ⁅u₂, u₀⁆ = c20 0 • u₀ + c20 1 • u₁ + c20 2 • u₂)
    (hbr : ∀ a b : BianchiTable2Algebra S, ⁅a, b⁆ =
      ⟨(a.x₁ * b.x₂ - a.x₂ * b.x₁) * c01 0 + (a.x₂ * b.x₃ - a.x₃ * b.x₂) * c12 0 +
         (a.x₃ * b.x₁ - a.x₁ * b.x₃) * c20 0,
       (a.x₁ * b.x₂ - a.x₂ * b.x₁) * c01 1 + (a.x₂ * b.x₃ - a.x₃ * b.x₂) * c12 1 +
         (a.x₃ * b.x₁ - a.x₁ * b.x₃) * c20 1,
       (a.x₁ * b.x₂ - a.x₂ * b.x₁) * c01 2 + (a.x₂ * b.x₃ - a.x₃ * b.x₂) * c12 2 +
         (a.x₃ * b.x₁ - a.x₁ * b.x₃) * c20 2⟩) :
    L ≃ₗ⁅ℝ⁆ BianchiTable2Algebra S :=
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hb0 : b 0 = u₀ := coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim]) ▸ rfl
  have hb1 : b 1 = u₁ := coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim]) ▸ rfl
  have hb2 : b 2 = u₂ := coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim]) ▸ rfl
  { toFun := fun x ↦ ⟨b.repr x 0, b.repr x 1, b.repr x 2⟩
    invFun y := y.x₁ • u₀ + y.x₂ • u₁ + y.x₃ • u₂
    left_inv := fun x ↦ by
      have hs := b.sum_repr x; rw [Fin.sum_univ_three] at hs; simpa [b] using hs
    right_inv := fun y ↦ by rw [← hb0, ← hb1, ← hb2]; ext <;> simp
    map_add' := fun x y ↦ by ext <;> simp
    map_smul' := fun r x ↦ by ext <;> simp
    map_lie' := fun {x y} ↦ by
      rw [lie_eq_of_basis_three b u₀ u₁ u₂ hb0 hb1 hb2 x y, h01, h12, h20, ← hb0, ← hb1, ← hb2,
        hbr]
      ext <;> simp }

private lemma exists_bianchiType_of_derivedDim_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Module.Finite ℝ L] (hdim : Module.finrank ℝ L = 3)
    (h0 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 0) :
    ∃ T : BianchiType, Nonempty (L ≃ₗ⁅ℝ⁆ BianchiAlgebra T) := by
  have hsub : Subsingleton (LieAlgebra.derivedSeries ℝ L 1) :=
    Module.finrank_zero_iff.mp h0
  have hbot : LieAlgebra.derivedSeries ℝ L 1 = ⊥ :=
    eq_bot_iff.mpr fun x hx ↦ Subtype.ext_iff.mp (Subsingleton.elim (⟨x, hx⟩ :
      LieAlgebra.derivedSeries ℝ L 1) 0)
  have hlie : ∀ x y : L, ⁅x, y⁆ = 0 := fun x y ↦ by
    have hmem := lie_mem_derivedSeries_one x y
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact hmem
  let b := Module.finBasisOfFinrankEq ℝ L hdim
  exact ⟨.I, ⟨lieEquivBianchiLieOfVectors hdim BianchiType.I.params BianchiType.I.jacobi
    (b 0) (b 1) (b 2)
    (by convert b.linearIndependent; ext i; fin_cases i <;> rfl)
    (by simp [hlie]) (by simp [hlie]) (by simp [hlie])⟩⟩

private lemma exists_bianchiType_of_derivedDim_one {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Module.Finite ℝ L] (hdim : Module.finrank ℝ L = 3)
    (h1 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 1) :
    ∃ T : BianchiType, Nonempty (L ≃ₗ⁅ℝ⁆ BianchiAlgebra T) := by
  let D := (LieAlgebra.derivedSeries ℝ L 1).toSubmodule
  obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl D
  have hC : Module.finrank ℝ C = 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + Module.finrank ℝ C =
      Module.finrank ℝ L at hsum
    omega
  let bD := Module.finBasisOfFinrankEq ℝ D h1
  let bC := Module.finBasisOfFinrankEq ℝ C hC
  let f₁ : L := (bD 0 : L)
  let f₂ : L := (bC 0 : L)
  let f₃ : L := (bC 1 : L)
  have hf_li : LinearIndependent ℝ ![f₁, f₂, f₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmemD : g 0 • f₁ ∈ D := Submodule.smul_mem D (g 0) (bD 0).property
    have hmemC : g 1 • f₂ + g 2 • f₃ ∈ C :=
      add_mem (Submodule.smul_mem C (g 1) (bC 0).property) (Submodule.smul_mem C (g 2)
          (bC 1).property)
    have heq : g 0 • f₁ = -(g 1 • f₂ + g 2 • f₃) := eq_neg_of_add_eq_zero_left (by
      simpa [Fin.sum_univ_three, add_assoc] using hg)
    have h0D : g 0 • f₁ = 0 :=
      Submodule.disjoint_def.mp hcompl.disjoint _ hmemD (heq ▸ neg_mem hmemC)
    have h0' : g 0 • bD 0 = 0 := Subtype.ext h0D
    have hg0 : g 0 = 0 := (smul_eq_zero.mp h0').resolve_right (bD.ne_zero 0)
    have h12C : g 1 • bC 0 + g 2 • bC 1 = 0 := Subtype.ext (neg_eq_zero.mp (heq.symm.trans h0D))
    have h12' : ∑ i : Fin 2, ![g 1, g 2] i • bC i = 0 := by simpa [Fin.sum_univ_two] using h12C
    have hg1 : g 1 = 0 := Fintype.linearIndependent_iff.mp bC.linearIndependent ![g 1, g 2] h12' 0
    have hg2 : g 2 = 0 := Fintype.linearIndependent_iff.mp bC.linearIndependent ![g 1, g 2] h12' 1
    intro i; fin_cases i <;> assumption
  let b := basisOfLinearIndependentOfCardEqFinrank hf_li (by simp [hdim])
  have hb0 : b 0 = f₁ := coe_basisOfLinearIndependentOfCardEqFinrank hf_li (by simp [hdim]) ▸ rfl
  have hb1 : b 1 = f₂ := coe_basisOfLinearIndependentOfCardEqFinrank hf_li (by simp [hdim]) ▸ rfl
  have hb2 : b 2 = f₃ := coe_basisOfLinearIndependentOfCardEqFinrank hf_li (by simp [hdim]) ▸ rfl
  have hcoord : ∀ x y : L, ∃ c : ℝ, ⁅x, y⁆ = c • f₁ := fun x y ↦ by
    have hmem : ⁅x, y⁆ ∈ D := lie_mem_derivedSeries_one x y
    refine ⟨bD.repr ⟨⁅x, y⁆, hmem⟩ 0, ?_⟩
    have hs := bD.sum_repr ⟨⁅x, y⁆, hmem⟩
    rw [Fin.sum_univ_one] at hs
    exact (congrArg Subtype.val hs).symm
  obtain ⟨α, h12⟩ := hcoord f₁ f₂
  obtain ⟨β, h13⟩ := hcoord f₁ f₃
  obtain ⟨γ, h23⟩ := hcoord f₂ f₃
  by_cases hab : α = 0 ∧ β = 0
  · obtain ⟨rfl, rfl⟩ := hab
    have hγ : γ ≠ 0 := by
      rintro rfl
      have h20 : ⁅f₃, f₁⁆ = 0 := by rw [← lie_skew f₃ f₁, h13]; simp
      have hzero : ∀ x y : L, ⁅x, y⁆ = 0 := fun x y ↦ by
        rw [lie_eq_of_basis_three b f₁ f₂ f₃ hb0 hb1 hb2 x y, h12, h23, h20]; simp
      have hbot : D = ⊥ := eq_bot_iff.mpr fun z hz ↦ by
        dsimp [D] at hz
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
        refine Submodule.span_induction (p := fun w _ ↦ w = 0) ?_ rfl ?_ ?_ hz
        · rintro _ ⟨a, -, c, -, rfl⟩; exact hzero a c
        · rintro x y _ _ hx hy; simp [hx, hy]
        · rintro r x _ hx; simp [hx]
      have h0' : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 0 := by
        change Module.finrank ℝ D = 0; rw [hbot]; simp
      exact absurd (h1.symm.trans h0') one_ne_zero
    have hli' : LinearIndependent ℝ ![γ • f₁, f₂, f₃] :=
      linearIndependent_of_cols b (γ • f₁) f₂ f₃ !![γ, 0, 0; 0, 1, 0; 0, 0, 1]
        (by simp [Matrix.det_fin_three, hγ])
        (by simp [hb0]) (by simp [hb1]) (by simp [hb2])
    have h20' : ⁅f₃, γ • f₁⁆ = (0 : ℝ) • f₂ + (0 : ℝ) • f₃ := by
      have h31 : ⁅f₃, f₁⁆ = 0 := by rw [← lie_skew f₃ f₁, h13]; simp
      rw [lie_smul, h31]; simp
    exact ⟨.II, ⟨lieEquivBianchiLieOfVectors hdim BianchiType.II.params BianchiType.II.jacobi
      (γ • f₁) f₂ f₃ hli' (by simp [smul_lie, h12]) (by simp [h23]) h20'⟩⟩
  · have hcase : ∃ (g₂ g₃ : L) (α' β' : ℝ), α' ≠ 0 ∧ ⁅f₁, g₂⁆ = α' • f₁ ∧ ⁅f₁, g₃⁆ = β' • f₁ ∧
        ((g₂ = f₂ ∧ g₃ = f₃) ∨ (g₂ = f₃ ∧ g₃ = f₂)) := by
      by_cases hα : α = 0
      · exact ⟨f₃, f₂, β, α, fun h ↦ hab ⟨hα, h⟩, h13, h12, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨f₂, f₃, α, β, hα, h12, h13, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨g₂, g₃, α', β', hα', hg₂, hg₃, hswap⟩ := hcase
    let u₃ : L := α'⁻¹ • g₂
    have hu₃ : ⁅f₁, u₃⁆ = f₁ := by
      simp [u₃, lie_smul, hg₂, smul_smul, inv_mul_cancel₀ hα']
    let w : L := g₃ - β' • u₃
    have hw : ⁅f₁, w⁆ = 0 := by simp [w, lie_sub, lie_smul, hg₃, hu₃]
    obtain ⟨δ, hw₃⟩ := hcoord w u₃
    let u₂ : L := w - δ • f₁
    have h01' : ⁅f₁, u₂⁆ = 0 := by simp [u₂, lie_sub, lie_smul, hw, lie_self]
    have h12' : ⁅u₂, u₃⁆ = 0 := by simp [u₂, sub_lie, smul_lie, hw₃, hu₃]
    have h20' : ⁅u₃, f₁⁆ = -f₁ := by rw [← lie_skew u₃ f₁, hu₃]
    have hli' : LinearIndependent ℝ ![f₁, u₂, u₃] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hbr := congrArg (fun z ↦ ⁅f₁, z⁆) hc
      have h0 : ![f₁, u₂, u₃] (0 : Fin 3) = f₁ := rfl
      have h1 : ![f₁, u₂, u₃] (1 : Fin 3) = u₂ := rfl
      have h2 : ![f₁, u₂, u₃] (2 : Fin 3) = u₃ := rfl
      simp only [Fin.sum_univ_three, h0, h1, h2, lie_add, lie_smul, lie_self, lie_zero, h01', hu₃,
        smul_zero, add_zero, zero_add] at hbr
      have hc2 : c 2 = 0 := (smul_eq_zero.mp hbr).resolve_right
        (fun hf1 ↦ bD.ne_zero 0 (Subtype.ext hf1))
      rw [Fin.sum_univ_three, hc2, zero_smul, add_zero] at hc
      have hmemD : (c 0 - c 1 * δ) • f₁ ∈ D := Submodule.smul_mem D _ (bD 0).property
      have hwC : w ∈ C := by
        have hu₃C : u₃ ∈ C := by
          rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            [exact Submodule.smul_mem C _ (bC 0).property; exact Submodule.smul_mem C _
                (bC 1).property]
        rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          [exact sub_mem (bC 1).property (Submodule.smul_mem C _ hu₃C);
           exact sub_mem (bC 0).property (Submodule.smul_mem C _ hu₃C)]
      have hmemC : c 1 • w ∈ C := Submodule.smul_mem C _ hwC
      have heq : c 1 • w = -((c 0 - c 1 * δ) • f₁) := by
        apply eq_neg_of_add_eq_zero_left
        calc c 1 • w + (c 0 - c 1 * δ) • f₁
            = c 0 • f₁ + c 1 • (w - δ • f₁) := by module
          _ = 0 := hc
      have h1w : c 1 • w = 0 :=
        Submodule.disjoint_def.mp hcompl.disjoint _ (heq ▸ neg_mem hmemD) hmemC
      have hw_ne : w ≠ 0 := by
        intro hw0
        rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h0' : ∑ i : Fin 2, ![-(β' * α'⁻¹), 1] i • bC i = 0 := Subtype.ext (by
            simpa [Fin.sum_univ_two, w, u₃, sub_eq_add_neg, smul_smul, add_comm] using hw0)
          exact one_ne_zero
            (Fintype.linearIndependent_iff.mp bC.linearIndependent ![-(β' * α'⁻¹), 1] h0' 1)
        · have h0' : ∑ i : Fin 2, ![1, -(β' * α'⁻¹)] i • bC i = 0 := Subtype.ext (by
            simpa [Fin.sum_univ_two, w, u₃, sub_eq_add_neg, smul_smul] using hw0)
          exact one_ne_zero
            (Fintype.linearIndependent_iff.mp bC.linearIndependent ![1, -(β' * α'⁻¹)] h0' 0)
      have hc1 : c 1 = 0 := (smul_eq_zero.mp h1w).resolve_right hw_ne
      rw [hc1, zero_smul, add_zero] at hc
      have hc0 : c 0 = 0 :=
        (smul_eq_zero.mp hc).resolve_right (fun hf1 ↦ bD.ne_zero 0 (Subtype.ext hf1))
      intro i; fin_cases i <;> assumption
    have eIII : L ≃ₗ⁅ℝ⁆ BianchiTable2Algebra .III :=
      lieEquivTable2OfBrackets hdim .III f₁ u₂ u₃ hli' ![0, 0, 0] ![0, 0, 0] ![-1, 0, 0]
        (by simp [h01']) (by simp [h12']) (by simp [h20'])
        (fun a b ↦ by ext <;> simp [Bracket.bracket])
    obtain ⟨T, ⟨eT⟩⟩ := exists_bianchiType_lieEquiv_table2 .III
    exact ⟨T, ⟨eIII.trans eT⟩⟩

private lemma exists_bianchiType_of_derivedDim_two {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Module.Finite ℝ L] (hdim : Module.finrank ℝ L = 3)
    (h2 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 2) :
    ∃ T : BianchiType, Nonempty (L ≃ₗ⁅ℝ⁆ BianchiAlgebra T) := by
  let D := (LieAlgebra.derivedSeries ℝ L 1).toSubmodule
  have hD2 : Module.finrank ℝ D = 2 := h2
  obtain ⟨C, hcompl⟩ := Submodule.exists_isCompl D
  have hC : Module.finrank ℝ C = 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
    change Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) + Module.finrank ℝ C =
      Module.finrank ℝ L at hsum
    omega
  let bD := Module.finBasisOfFinrankEq ℝ D hD2
  let bC := Module.finBasisOfFinrankEq ℝ C hC
  let f₁ : L := (bD 0 : L)
  let f₂ : L := (bD 1 : L)
  let f₃ : L := (bC 0 : L)
  have hf_li : LinearIndependent ℝ ![f₁, f₂, f₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmemD : g 0 • f₁ + g 1 • f₂ ∈ D :=
      add_mem (Submodule.smul_mem D (g 0) (bD 0).property) (Submodule.smul_mem D (g 1)
          (bD 1).property)
    have hmemC : g 2 • f₃ ∈ C := Submodule.smul_mem C (g 2) (bC 0).property
    have heq : g 0 • f₁ + g 1 • f₂ = -(g 2 • f₃) := eq_neg_of_add_eq_zero_left (by
      simpa [Fin.sum_univ_three, add_assoc] using hg)
    have h0D : g 0 • f₁ + g 1 • f₂ = 0 :=
      Submodule.disjoint_def.mp hcompl.disjoint _ hmemD (heq ▸ neg_mem hmemC)
    have h01D : g 0 • bD 0 + g 1 • bD 1 = 0 := Subtype.ext h0D
    have h01' : ∑ i : Fin 2, ![g 0, g 1] i • bD i = 0 := by simpa [Fin.sum_univ_two] using h01D
    have hg0 : g 0 = 0 := Fintype.linearIndependent_iff.mp bD.linearIndependent ![g 0, g 1] h01' 0
    have hg1 : g 1 = 0 := Fintype.linearIndependent_iff.mp bD.linearIndependent ![g 0, g 1] h01' 1
    have h2' : g 2 • bC 0 = 0 := Subtype.ext (neg_eq_zero.mp (heq.symm.trans h0D))
    have hg2 : g 2 = 0 := (smul_eq_zero.mp h2').resolve_right (bC.ne_zero 0)
    intro i; fin_cases i <;> assumption
  let b := basisOfLinearIndependentOfCardEqFinrank hf_li (by simp [hdim])
  have hb0 : b 0 = f₁ := coe_basisOfLinearIndependentOfCardEqFinrank hf_li (by simp [hdim]) ▸ rfl
  have hb1 : b 1 = f₂ := coe_basisOfLinearIndependentOfCardEqFinrank hf_li (by simp [hdim]) ▸ rfl
  have hb2 : b 2 = f₃ := coe_basisOfLinearIndependentOfCardEqFinrank hf_li (by simp [hdim]) ▸ rfl
  have hcoord : ∀ x y : L, ∃ c₁ c₂ : ℝ, ⁅x, y⁆ = c₁ • f₁ + c₂ • f₂ := fun x y ↦ by
    have hmem : ⁅x, y⁆ ∈ D := lie_mem_derivedSeries_one x y
    refine ⟨bD.repr ⟨⁅x, y⁆, hmem⟩ 0, bD.repr ⟨⁅x, y⁆, hmem⟩ 1, ?_⟩
    have hs := bD.sum_repr ⟨⁅x, y⁆, hmem⟩
    rw [Fin.sum_univ_two] at hs
    exact (congrArg Subtype.val hs).symm
  have hf12 : ⁅f₁, f₂⁆ = 0 := by
    by_contra hnz
    let w : L := ⁅f₁, f₂⁆
    have hwD : w ∈ D := lie_mem_derivedSeries_one f₁ f₂
    obtain ⟨w₁, w₂, hw_eq⟩ := hcoord f₁ f₂
    have hw12 : ⁅f₁, f₂⁆ = w₁ • f₁ + w₂ • f₂ := hw_eq
    have hw12_ne : w₁ ≠ 0 ∨ w₂ ≠ 0 := by
      by_contra h0; push Not at h0
      exact hnz (by simpa [h0.1, h0.2] using hw12)
    have hu_ex : ∃ uD : D, LinearIndependent ℝ ![⟨w, hwD⟩, uD] ∧
        ∃ κ : ℝ, κ ≠ 0 ∧ ⁅w, uD.val⁆ = κ • w := by
      have hwu_br : ∀ x₁ x₂ y₁ y₂ : ℝ,
          ⁅x₁ • f₁ + x₂ • f₂, y₁ • f₁ + y₂ • f₂⁆ = (x₁ * y₂ - x₂ * y₁) • w := by
        intro x₁ x₂ y₁ y₂
        have h21 : ⁅f₂, f₁⁆ = -w := (lie_skew f₂ f₁).symm
        calc ⁅x₁ • f₁ + x₂ • f₂, y₁ • f₁ + y₂ • f₂⁆
            = (x₁ * y₂) • ⁅f₁, f₂⁆ + (x₂ * y₁) • ⁅f₂, f₁⁆ := by
                simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self]; module
          _ = (x₁ * y₂ - x₂ * y₁) • w := by rw [h21]; module
      by_cases hw1 : w₁ ≠ 0
      · refine ⟨bD 1, ?_, w₁, hw1, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro g hg
          have hval : g 0 • w + g 1 • f₂ = 0 := by
            simpa [Fin.sum_univ_two, f₂] using congrArg Subtype.val hg
          have hsum : (g 0 * w₁) • bD 0 + (g 0 * w₂ + g 1) • bD 1 = 0 := Subtype.ext (by
            calc (g 0 * w₁) • f₁ + (g 0 * w₂ + g 1) • f₂
                = g 0 • (w₁ • f₁ + w₂ • f₂) + g 1 • f₂ := by module
              _ = g 0 • w + g 1 • f₂ := by rw [← hw12]
              _ = 0 := hval)
          have hc := Fintype.linearIndependent_iff.mp bD.linearIndependent
            ![g 0 * w₁, g 0 * w₂ + g 1] (by simpa [Fin.sum_univ_two] using hsum)
          have hg0 : g 0 = 0 := (mul_eq_zero.mp (hc 0)).resolve_right hw1
          have hg1 : g 1 = 0 := by simpa [hg0] using hc 1
          intro i; fin_cases i <;> assumption
        · change ⁅w, f₂⁆ = w₁ • w
          calc ⁅w, f₂⁆ = ⁅⁅f₁, f₂⁆, f₂⁆ := rfl
            _ = ⁅w₁ • f₁ + w₂ • f₂, (0 : ℝ) • f₁ + (1 : ℝ) • f₂⁆ := by rw [hw12]; simp
            _ = (w₁ * 1 - w₂ * 0) • w := hwu_br w₁ w₂ 0 1
            _ = w₁ • w := by simp
      · push Not at hw1
        have hw2 : w₂ ≠ 0 := hw12_ne.resolve_left (not_not.mpr hw1)
        refine ⟨bD 0, ?_, -w₂, neg_ne_zero.mpr hw2, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro g hg
          have hval : g 0 • w + g 1 • f₁ = 0 := by
            simpa [Fin.sum_univ_two, f₁] using congrArg Subtype.val hg
          have hsum : (g 0 * w₁ + g 1) • bD 0 + (g 0 * w₂) • bD 1 = 0 := Subtype.ext (by
            calc (g 0 * w₁ + g 1) • f₁ + (g 0 * w₂) • f₂
                = g 0 • (w₁ • f₁ + w₂ • f₂) + g 1 • f₁ := by module
              _ = g 0 • w + g 1 • f₁ := by rw [← hw12]
              _ = 0 := hval)
          have hc := Fintype.linearIndependent_iff.mp bD.linearIndependent
            ![g 0 * w₁ + g 1, g 0 * w₂] (by simpa [Fin.sum_univ_two] using hsum)
          have hg0 : g 0 = 0 := (mul_eq_zero.mp (hc 1)).resolve_right hw2
          have hg1 : g 1 = 0 := by simpa [hg0] using hc 0
          intro i; fin_cases i <;> assumption
        · change ⁅w, f₁⁆ = (-w₂) • w
          calc ⁅w, f₁⁆ = ⁅⁅f₁, f₂⁆, f₁⁆ := rfl
            _ = ⁅w₁ • f₁ + w₂ • f₂, (1 : ℝ) • f₁ + (0 : ℝ) • f₂⁆ := by rw [hw12]; simp
            _ = (w₁ * 0 - w₂ * 1) • w := hwu_br w₁ w₂ 1 0
            _ = (-w₂) • w := by simp
    obtain ⟨uD, huD_li, κ, hκ, hwu⟩ := hu_ex
    let b2 := basisOfLinearIndependentOfCardEqFinrank huD_li (by simp [hD2])
    have hb2_0 : b2 0 = ⟨w, hwD⟩ :=
      coe_basisOfLinearIndependentOfCardEqFinrank huD_li (by simp [hD2]) ▸ rfl
    have hb2_1 : b2 1 = uD :=
      coe_basisOfLinearIndependentOfCardEqFinrank huD_li (by simp [hD2]) ▸ rfl
    let u : L := uD.val
    have hD_coord : ∀ z : L, z ∈ D → ∃ p q : ℝ, z = p • w + q • u := fun z hz ↦ by
      refine ⟨b2.repr ⟨z, hz⟩ 0, b2.repr ⟨z, hz⟩ 1, ?_⟩
      have hs := b2.sum_repr ⟨z, hz⟩
      rw [Fin.sum_univ_two, hb2_0, hb2_1] at hs
      exact (congrArg Subtype.val hs).symm
    obtain ⟨p, q, h3w⟩ := hD_coord ⁅f₃, w⁆ (lie_mem_derivedSeries_one f₃ w)
    obtain ⟨r, s, h3u⟩ := hD_coord ⁅f₃, u⁆ (lie_mem_derivedSeries_one f₃ u)
    have hjac : ⁅f₃, ⁅w, u⁆⁆ = ⁅⁅f₃, w⁆, u⁆ + ⁅w, ⁅f₃, u⁆⁆ := leibniz_lie f₃ w u
    have h1' : ⁅f₃, ⁅w, u⁆⁆ = (κ * p) • w + (κ * q) • u := by
      rw [hwu, lie_smul, h3w]; module
    have h2' : ⁅⁅f₃, w⁆, u⁆ + ⁅w, ⁅f₃, u⁆⁆ = (κ * (p + s)) • w := by
      rw [h3w, h3u]
      dsimp [u]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hwu]
      module
    have hjac_eq : (κ * p) • w + (κ * q) • u = (κ * (p + s)) • w :=
      h1'.symm.trans (hjac.trans h2')
    have hwu_li : LinearIndependent ℝ ![w, u] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg' : ∑ i : Fin 2, g i • ![⟨w, hwD⟩, uD] i = 0 := Subtype.ext (by
        simpa [Fin.sum_univ_two] using hg)
      exact Fintype.linearIndependent_iff.mp huD_li g hg'
    have hsum0 : (-(κ * s)) • w + (κ * q) • u = 0 := by
      calc (-(κ * s)) • w + (κ * q) • u
          = ((κ * p) • w + (κ * q) • u) - (κ * (p + s)) • w := by module
        _ = 0 := sub_eq_zero.mpr hjac_eq
    have hcoeff := Fintype.linearIndependent_iff.mp hwu_li ![-(κ * s), κ * q] (by
      simpa [Fin.sum_univ_two] using hsum0)
    have hq0 : q = 0 := (mul_eq_zero.mp (by simpa using hcoeff 1)).resolve_left hκ
    have hs0 : s = 0 := neg_eq_zero.mp ((mul_eq_zero.mp (by simpa using hcoeff 0)).resolve_left hκ)
    obtain ⟨a₁, b₁, hf1_eq⟩ := hD_coord f₁ (bD 0).property
    obtain ⟨a₂, b₂, hf2_eq⟩ := hD_coord f₂ (bD 1).property
    have h31 : ⁅f₃, f₁⁆ = (a₁ * p + b₁ * r) • w := by
      rw [hf1_eq, lie_add, lie_smul, lie_smul, h3w, h3u, hq0, hs0]; module
    have h32 : ⁅f₃, f₂⁆ = (a₂ * p + b₂ * r) • w := by
      rw [hf2_eq, lie_add, lie_smul, lie_smul, h3w, h3u, hq0, hs0]; module
    have hspan_w : D ≤ Submodule.span ℝ {w} := by
      refine derived_le_span_singleton w fun x y ↦ ?_
      have h23' : ⁅f₂, f₃⁆ = -⁅f₃, f₂⁆ := (lie_skew f₂ f₃).symm
      rw [lie_eq_of_basis_three b f₁ f₂ f₃ hb0 hb1 hb2 x y, h23', h32, h31]
      change (b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0) • w +
        (b.repr x 1 * b.repr y 2 - b.repr x 2 * b.repr y 1) • -((a₂ * p + b₂ * r) • w) +
        (b.repr x 2 * b.repr y 0 - b.repr x 0 * b.repr y 2) • ((a₁ * p + b₁ * r) • w) ∈
        Submodule.span ℝ {w}
      have hw_mem : w ∈ Submodule.span ℝ {w} := Submodule.mem_span_singleton_self w
      rw [smul_neg, smul_smul, smul_smul]
      exact add_mem (add_mem (Submodule.smul_mem _ _ hw_mem)
        (neg_mem (Submodule.smul_mem _ _ hw_mem))) (Submodule.smul_mem _ _ hw_mem)
    have hle1 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) ≤ 1 := by
      change Module.finrank ℝ D ≤ 1
      exact (Submodule.finrank_mono hspan_w).trans
        ((finrank_span_le_card ({w} : Set L)).trans (by simp))
    omega
  obtain ⟨a, c, h13⟩ := hcoord f₁ f₃
  obtain ⟨b', d, h23⟩ := hcoord f₂ f₃
  have hdet : a * d - b' * c ≠ 0 := by
    intro h0
    have hspan1 : ∃ v₀ : L, D ≤ Submodule.span ℝ {v₀} := by
      by_cases hac : a = 0 ∧ c = 0
      · obtain ⟨rfl, rfl⟩ := hac
        refine ⟨b' • f₁ + d • f₂, derived_le_span_singleton (b' • f₁ + d • f₂) fun x y ↦ ?_⟩
        have h20 : ⁅f₃, f₁⁆ = 0 := by rw [← lie_skew f₃ f₁, h13]; simp
        rw [lie_eq_of_basis_three b f₁ f₂ f₃ hb0 hb1 hb2 x y, hf12, h23, h20]
        simp only [smul_zero, add_zero, zero_add]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · refine ⟨a • f₁ + c • f₂, derived_le_span_singleton (a • f₁ + c • f₂) fun x y ↦ ?_⟩
        have h23_eq : b' • f₁ + d • f₂ = (if a ≠ 0 then b' / a else d / c) • (a • f₁ + c • f₂) := by
          split_ifs with ha
          · have hb' : b' / a * a = b' := div_mul_cancel₀ b' ha
            have hd' : b' / a * c = d := by field_simp [ha]; linarith
            rw [smul_add, smul_smul, smul_smul, hb', hd']
          · push Not at ha
            have hc : c ≠ 0 := fun hc0 ↦ hac ⟨ha, hc0⟩
            have hb0' : b' = 0 := by
              rw [ha, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h0
              exact h0.resolve_right hc
            have hd' : d / c * c = d := div_mul_cancel₀ d hc
            rw [ha, hb0']
            simp only [zero_smul, zero_add, smul_smul, hd']
        have h20 : ⁅f₃, f₁⁆ = (-1 : ℝ) • (a • f₁ + c • f₂) := by
          rw [← lie_skew f₃ f₁, h13, neg_one_smul]
        rw [lie_eq_of_basis_three b f₁ f₂ f₃ hb0 hb1 hb2 x y, hf12, h23, h23_eq, h20]
        simp only [smul_zero, zero_add, smul_smul]
        exact add_mem
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (a • f₁ + c • f₂)))
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (a • f₁ + c • f₂)))
    obtain ⟨v₀, hv₀⟩ := hspan1
    have hle1 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) ≤ 1 := by
      change Module.finrank ℝ D ≤ 1
      exact (Submodule.finrank_mono hv₀).trans
        ((finrank_span_le_card ({v₀} : Set L)).trans (by simp))
    omega
  let Δ : ℝ := (a - d) ^ 2 + 4 * b' * c
  rcases lt_trichotomy Δ 0 with hΔ_neg | hΔ_zero | hΔ_pos
  · -- Elliptic case: Δ < 0
    have hdet_pos : 0 < a * d - b' * c := by
      have : 4 * (a * d - b' * c) = (a + d) ^ 2 - Δ := by dsimp [Δ]; ring
      nlinarith [sq_nonneg (a + d)]
    let s : ℝ := Real.sqrt (a * d - b' * c)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hdet_pos
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hssq : s ^ 2 = a * d - b' * c := Real.sq_sqrt (le_of_lt hdet_pos)
    let a' := a / s
    let b'' := b' / s
    let c' := c / s
    let d' := d / s
    let lam := a' + d'
    have hdet' : a' * d' - b'' * c' = 1 := by
      calc a' * d' - b'' * c'
          = (a * d - b' * c) / s ^ 2 := by dsimp [a', b'', c', d']; ring
        _ = s ^ 2 / s ^ 2 := by rw [hssq]
        _ = 1 := div_self (pow_ne_zero 2 hs_ne)
    have hlam_sq : lam ^ 2 < 4 := by
      have h1' : (lam ^ 2 - 4) * s ^ 2 = Δ := by
        calc (lam ^ 2 - 4) * s ^ 2
            = ((a + d) / s) ^ 2 * s ^ 2 - 4 * s ^ 2 := by dsimp [lam, a', d']; ring
          _ = (a + d) ^ 2 - 4 * s ^ 2 := by field_simp [hs_ne]
          _ = (a + d) ^ 2 - 4 * (a * d - b' * c) := by rw [hssq]
          _ = Δ := by dsimp [Δ]; ring
      have hs2_pos : 0 < s ^ 2 := sq_pos_of_ne_zero hs_ne
      nlinarith
    have hc' : c' ≠ 0 := by
      intro hc0
      have had1 : a' * d' = 1 := by simpa [hc0] using hdet'
      have hlam2 : lam ^ 2 = (a' - d') ^ 2 + 4 := by dsimp [lam]; linear_combination 4 * had1
      nlinarith [sq_nonneg (a' - d')]
    let f₃' := s⁻¹ • f₃
    let v₁ := f₁
    let v₂ := a' • f₁ + c' • f₂
    have h01' : ⁅v₁, v₂⁆ = 0 := by simp [v₁, v₂, lie_add, lie_smul, lie_self, hf12]
    have h12' : ⁅v₂, f₃'⁆ = (-1 : ℝ) • v₁ + lam • v₂ := by
      calc ⁅v₂, f₃'⁆
          = (a' * s⁻¹) • ⁅f₁, f₃⁆ + (c' * s⁻¹) • ⁅f₂, f₃⁆ := by
              dsimp [v₂, f₃']; simp only [add_lie, smul_lie, lie_smul]; module
        _ = (a' ^ 2 + b'' * c') • f₁ + (a' * c' + c' * d') • f₂ := by
              rw [h13, h23]
              have ha1 : a' * s⁻¹ * a = a' ^ 2 := by dsimp [a']; ring
              have hb1 : c' * s⁻¹ * b' = b'' * c' := by dsimp [b'', c']; ring
              have hc1 : a' * s⁻¹ * c = a' * c' := by dsimp [a', c']; ring
              have hd1 : c' * s⁻¹ * d = c' * d' := by dsimp [c', d']; ring
              rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
                ha1, hb1, hc1, hd1]
              module
        _ = (-1 + (a' + d') * a') • f₁ + ((a' + d') * c') • f₂ := by
              have had_eq : a' ^ 2 + b'' * c' = -1 + (a' + d') * a' := by linear_combination -hdet'
              have hcd_eq : a' * c' + c' * d' = (a' + d') * c' := by ring
              rw [had_eq, hcd_eq]
        _ = (-1 : ℝ) • v₁ + lam • v₂ := by dsimp [v₁, v₂, lam]; module
    have h20' : ⁅f₃', v₁⁆ = -v₂ := by
      rw [← lie_skew f₃' v₁]
      simp only [v₁, v₂, f₃', lie_smul, h13]
      have ha1 : s⁻¹ * a = a' := by dsimp [a']; ring
      have hc1 : s⁻¹ * c = c' := by dsimp [c']; ring
      rw [smul_add, smul_smul, smul_smul, ha1, hc1, neg_add]
    have hli' : LinearIndependent ℝ ![v₁, v₂, f₃'] :=
      linearIndependent_of_cols b v₁ v₂ f₃' !![1, a', 0; 0, c', 0; 0, 0, s⁻¹]
        (by simp [Matrix.det_fin_three, hc', inv_ne_zero hs_ne])
        (by simp [v₁, hb0]) (by simp [v₂, hb0, hb1]) (by simp [f₃', hb2])
    have eVII : L ≃ₗ⁅ℝ⁆ BianchiTable2Algebra (.VII lam hlam_sq) :=
      lieEquivTable2OfBrackets hdim (.VII lam hlam_sq) v₁ v₂ f₃' hli'
        ![0, 0, 0] ![-1, lam, 0] ![0, -1, 0]
        (by simp [h01']) (by simp [h12']) (by simp [h20'])
        (fun a b ↦ by ext <;> simp [Bracket.bracket]; ring)
    obtain ⟨T, ⟨eT⟩⟩ := exists_bianchiType_lieEquiv_table2 (.VII lam hlam_sq)
    exact ⟨T, ⟨eVII.trans eT⟩⟩
  · -- Parabolic case: Δ = 0
    let μ := (a + d) / 2
    have hμsq : μ ^ 2 = a * d - b' * c := by
      calc μ ^ 2
          = ((a - d) ^ 2 + 4 * b' * c) / 4 + (a * d - b' * c) := by dsimp [μ]; ring
        _ = Δ / 4 + (a * d - b' * c) := rfl
        _ = a * d - b' * c := by rw [hΔ_zero]; ring
    have hμ : μ ≠ 0 := fun h0 ↦ hdet (by rw [h0, zero_pow two_ne_zero] at hμsq; exact hμsq.symm)
    have had_ne : a + d ≠ 0 := fun h ↦ hμ (by dsimp [μ]; rw [h]; ring)
    let f₃' := μ⁻¹ • f₃
    let a' := a / μ
    let b'' := b' / μ
    let c' := c / μ
    let d' := d / μ
    have had2 : a' + d' = 2 := by
      calc a' + d' = (a + d) / μ := by dsimp [a', d']; ring
        _ = (a + d) / ((a + d) / 2) := rfl
        _ = 2 := by field_simp [had_ne]
    have hnil : (a' - 1) ^ 2 + b'' * c' = 0 := by
      have h1' : ((a' - 1) ^ 2 + b'' * c') * μ ^ 2 = 0 := by
        calc ((a' - 1) ^ 2 + b'' * c') * μ ^ 2
            = (a - μ) ^ 2 + b' * c := by dsimp [a', b'', c']; field_simp [hμ]
          _ = Δ / 4 := by dsimp [μ, Δ]; ring
          _ = 0 := by rw [hΔ_zero]; ring
      exact (mul_eq_zero.mp h1').resolve_right (pow_ne_zero 2 hμ)
    have h13' : ⁅f₁, f₃'⁆ = a' • f₁ + c' • f₂ := by
      simp [f₃', lie_smul, h13, smul_add, smul_smul, a', c', div_eq_inv_mul]
    have h23' : ⁅f₂, f₃'⁆ = b'' • f₁ + d' • f₂ := by
      simp [f₃', lie_smul, h23, smul_add, smul_smul, b'', d', div_eq_inv_mul]
    by_cases hscal : a' = 1 ∧ b'' = 0 ∧ c' = 0 ∧ d' = 1
    · obtain ⟨ha1, hb0', hc0', hd1⟩ := hscal
      have hli' : LinearIndependent ℝ ![f₁, f₂, f₃'] :=
        linearIndependent_of_cols b f₁ f₂ f₃' !![1, 0, 0; 0, 1, 0; 0, 0, μ⁻¹]
          (by simp [Matrix.det_fin_three, inv_ne_zero hμ])
          (by simp [hb0]) (by simp [hb1]) (by simp [f₃', hb2])
      have h20V : ⁅f₃', f₁⁆ = -f₁ := by rw [← lie_skew f₃' f₁]; simp [h13', ha1, hc0']
      have eV : L ≃ₗ⁅ℝ⁆ BianchiTable2Algebra .V :=
        lieEquivTable2OfBrackets hdim .V f₁ f₂ f₃' hli' ![0, 0, 0] ![0, 1, 0] ![-1, 0, 0]
          (by simp [hf12]) (by simp [h23', hb0', hd1]) (by simp [h20V])
          (fun a b ↦ by ext <;> simp [Bracket.bracket])
      obtain ⟨T, ⟨eT⟩⟩ := exists_bianchiType_lieEquiv_table2 .V
      exact ⟨T, ⟨eV.trans eT⟩⟩
    · have hchoice : ∃ (v₁ v₂ : L) (p₁ q₁ p₂ q₂ : ℝ), p₁ * q₂ - p₂ * q₁ ≠ 0 ∧
          v₁ = p₁ • f₁ + q₁ • f₂ ∧ v₂ = p₂ • f₁ + q₂ • f₂ ∧
          ⁅v₁, f₃'⁆ = v₁ ∧ ⁅v₂, f₃'⁆ = v₁ + v₂ := by
        by_cases hc0' : c' = 0
        · have ha1 : a' = 1 := by
            rw [hc0', mul_zero, add_zero, sq_eq_zero_iff] at hnil
            exact sub_eq_zero.mp hnil
          have hd1 : d' = 1 := by linarith
          have hb0' : b'' ≠ 0 := fun hb0'' ↦ hscal ⟨ha1, hb0'', hc0', hd1⟩
          refine ⟨b'' • f₁, f₂, b'', 0, 0, 1, by simp [hb0'], by simp, by simp, ?_, ?_⟩
          · simp [smul_lie, h13', ha1, hc0']
          · simp [h23', hd1]
        · refine ⟨(a' - 1) • f₁ + c' • f₂, f₁, a' - 1, c', 1, 0, by simp [hc0'], rfl, by simp,
            ?_, ?_⟩
          · simp only [add_lie, smul_lie, h13', h23']
            have h11 : (a' - 1) * a' + c' * b'' = a' - 1 := by linear_combination hnil
            have h12_eq : (a' - 1) * c' + c' * d' = c' := by
              calc (a' - 1) * c' + c' * d' = c' * (a' + d' - 1) := by ring
                _ = c' * (2 - 1) := by rw [had2]
                _ = c' := by ring
            calc (a' - 1) • (a' • f₁ + c' • f₂) + c' • (b'' • f₁ + d' • f₂)
                = ((a' - 1) * a' + c' * b'') • f₁ + ((a' - 1) * c' + c' * d') • f₂ := by module
              _ = (a' - 1) • f₁ + c' • f₂ := by rw [h11, h12_eq]
          · simp [h13']; module
      obtain ⟨v₁, v₂, p₁, q₁, p₂, q₂, hpq, hv₁, hv₂, h13IV, h23IV⟩ := hchoice
      have h01IV : ⁅v₁, v₂⁆ = 0 := by
        have h21 : ⁅f₂, f₁⁆ = 0 := by rw [← lie_skew f₂ f₁, hf12, neg_zero]
        rw [hv₁, hv₂]
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hf12, h21]
        module
      have h20IV : ⁅f₃', v₁⁆ = -v₁ := by rw [← lie_skew f₃' v₁, h13IV]
      have hli' : LinearIndependent ℝ ![v₁, v₂, f₃'] := by
        refine linearIndependent_of_cols b v₁ v₂ f₃' !![p₁, p₂, 0; q₁, q₂, 0; 0, 0, μ⁻¹] ?_
          (by simp [hv₁, hb0, hb1]) (by simp [hv₂, hb0, hb1]) (by simp [f₃', hb2])
        simp only [Matrix.det_fin_three]
        simpa [sub_mul, mul_comm q₁ p₂] using mul_ne_zero hpq (inv_ne_zero hμ)
      have eIV : L ≃ₗ⁅ℝ⁆ BianchiTable2Algebra .IV :=
        lieEquivTable2OfBrackets hdim .IV v₁ v₂ f₃' hli' ![0, 0, 0] ![1, 1, 0] ![-1, 0, 0]
          (by simp [h01IV]) (by simp [h23IV]) (by simp [h20IV])
          (fun a b ↦ by ext <;> simp [Bracket.bracket]; ring)
      obtain ⟨T, ⟨eT⟩⟩ := exists_bianchiType_lieEquiv_table2 .IV
      exact ⟨T, ⟨eIV.trans eT⟩⟩
  · -- Hyperbolic case: 0 < Δ
    let r := Real.sqrt Δ
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hΔ_pos
    have hrsq : r ^ 2 = (a - d) ^ 2 + 4 * b' * c := Real.sq_sqrt (le_of_lt hΔ_pos)
    let lam₁ := (a + d + r) / 2
    let lam₂ := (a + d - r) / 2
    have hlam₁₂ : lam₁ * lam₂ = a * d - b' * c := by
      dsimp [lam₁, lam₂]
      linear_combination -hrsq / 4
    have hlam₁ : lam₁ ≠ 0 := fun h ↦ hdet (by rw [← hlam₁₂, h, zero_mul])
    have hlam₂ : lam₂ ≠ 0 := fun h ↦ hdet (by rw [← hlam₁₂, h, mul_zero])
    have hlam_ne : lam₂ / lam₁ ≠ 1 := by
      intro h1
      have : lam₂ = lam₁ := (div_eq_one_iff_eq hlam₁).mp h1
      dsimp [lam₁, lam₂] at this
      linarith
    have hlam_ne0 : lam₂ / lam₁ ≠ 0 := div_ne_zero hlam₂ hlam₁
    have heig : ∀ lam : ℝ, lam ^ 2 - (a + d) * lam + (a * d - b' * c) = 0 →
        ∃ (p q : ℝ), (p ≠ 0 ∨ q ≠ 0) ∧ ⁅p • f₁ + q • f₂, f₃⁆ = lam • (p • f₁ + q • f₂) := by
      intro lam hquad
      by_cases hb0' : b' ≠ 0
      · refine ⟨b', lam - a, Or.inl hb0', ?_⟩
        simp only [add_lie, smul_lie, h13, h23]
        have hc_eq : b' * c + (lam - a) * d = lam * (lam - a) := by linear_combination -hquad
        calc b' • (a • f₁ + c • f₂) + (lam - a) • (b' • f₁ + d • f₂)
            = (lam * b') • f₁ + (b' * c + (lam - a) * d) • f₂ := by module
          _ = lam • (b' • f₁ + (lam - a) • f₂) := by rw [hc_eq]; module
      · push Not at hb0'
        have had_ne' : a ≠ d := by
          intro had_eq
          have hrsq0 : r ^ 2 = 0 := by simpa [hb0', had_eq] using hrsq
          exact (ne_of_gt hr_pos) (sq_eq_zero_iff.mp hrsq0)
        have hlam_ad : lam = a ∨ lam = d := by
          have hfac : (lam - a) * (lam - d) = lam ^ 2 - (a + d) * lam + (a * d - b' * c) := by
            rw [hb0']; ring
          rw [hquad] at hfac
          rcases mul_eq_zero.mp hfac with h | h <;> [exact Or.inl (sub_eq_zero.mp h);
            exact Or.inr (sub_eq_zero.mp h)]
        rcases hlam_ad with rfl | rfl
        · refine ⟨lam - d, c, Or.inl (sub_ne_zero.mpr had_ne'), ?_⟩
          simp only [add_lie, smul_lie, h13, h23, hb0']
          module
        · refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
          simp [h23, hb0']
    have hq1 : lam₁ ^ 2 - (a + d) * lam₁ + (a * d - b' * c) = 0 := by
      dsimp [lam₁]; linear_combination hrsq / 4
    have hq2 : lam₂ ^ 2 - (a + d) * lam₂ + (a * d - b' * c) = 0 := by
      dsimp [lam₂]; linear_combination hrsq / 4
    obtain ⟨p₁, q₁, hpq1, hv₁⟩ := heig lam₁ hq1
    obtain ⟨p₂, q₂, hpq2, hv₂⟩ := heig lam₂ hq2
    let v₁ := p₁ • f₁ + q₁ • f₂
    let v₂ := p₂ • f₁ + q₂ • f₂
    have hpq : p₁ * q₂ - p₂ * q₁ ≠ 0 := by
      intro hdet12
      have hv1_ne : v₁ ≠ 0 := fun hv0 ↦ by
        have hc := Fintype.linearIndependent_iff.mp bD.linearIndependent ![p₁, q₁]
          (Subtype.ext (by simpa [Fin.sum_univ_two] using hv0))
        rcases hpq1 with hp1 | hq1' <;> [exact hp1 (hc 0); exact hq1' (hc 1)]
      have hv2_ne : v₂ ≠ 0 := fun hv0 ↦ by
        have hc := Fintype.linearIndependent_iff.mp bD.linearIndependent ![p₂, q₂]
          (Subtype.ext (by simpa [Fin.sum_univ_two] using hv0))
        rcases hpq2 with hp2 | hq2' <;> [exact hp2 (hc 0); exact hq2' (hc 1)]
      have hcomb : p₂ • v₁ - p₁ • v₂ = (p₂ * q₁ - p₁ * q₂) • f₂ := by dsimp [v₁, v₂]; module
      have hcomb2 : q₂ • v₁ - q₁ • v₂ = (p₁ * q₂ - p₂ * q₁) • f₁ := by dsimp [v₁, v₂]; module
      rw [show p₂ * q₁ - p₁ * q₂ = -(p₁ * q₂ - p₂ * q₁) by ring, hdet12, neg_zero, zero_smul]
        at hcomb
      rw [hdet12, zero_smul] at hcomb2
      have heq_rel : p₂ • v₁ = p₁ • v₂ ∧ q₂ • v₁ = q₁ • v₂ :=
        ⟨sub_eq_zero.mp hcomb, sub_eq_zero.mp hcomb2⟩
      have hbr1 : p₂ • ⁅v₁, f₃⁆ = p₁ • ⁅v₂, f₃⁆ := by rw [← smul_lie, ← smul_lie, heq_rel.1]
      rw [hv₁, hv₂, smul_comm p₂ lam₁ v₁, smul_comm p₁ lam₂ v₂, heq_rel.1] at hbr1
      have hbr2 : q₂ • ⁅v₁, f₃⁆ = q₁ • ⁅v₂, f₃⁆ := by rw [← smul_lie, ← smul_lie, heq_rel.2]
      rw [hv₁, hv₂, smul_comm q₂ lam₁ v₁, smul_comm q₁ lam₂ v₂, heq_rel.2] at hbr2
      have hlam12_ne : lam₁ - lam₂ ≠ 0 := by dsimp [lam₁, lam₂]; linarith
      rcases hpq1 with hp1 | hq1'
      · have hzero : ((lam₁ - lam₂) * p₁) • v₂ = 0 := by
          calc ((lam₁ - lam₂) * p₁) • v₂
              = lam₁ • (p₁ • v₂) - lam₂ • (p₁ • v₂) := by module
            _ = 0 := sub_eq_zero.mpr hbr1
        rcases smul_eq_zero.mp hzero with hc0 | hv0
        · exact hlam12_ne ((mul_eq_zero.mp hc0).resolve_right hp1)
        · exact hv2_ne hv0
      · have hzero : ((lam₁ - lam₂) * q₁) • v₂ = 0 := by
          calc ((lam₁ - lam₂) * q₁) • v₂
              = lam₁ • (q₁ • v₂) - lam₂ • (q₁ • v₂) := by module
            _ = 0 := sub_eq_zero.mpr hbr2
        rcases smul_eq_zero.mp hzero with hc0 | hv0
        · exact hlam12_ne ((mul_eq_zero.mp hc0).resolve_right hq1')
        · exact hv2_ne hv0
    let f₃' := lam₁⁻¹ • f₃
    have h01VI : ⁅v₁, v₂⁆ = 0 := by
      have h21 : ⁅f₂, f₁⁆ = 0 := by rw [← lie_skew f₂ f₁, hf12, neg_zero]
      dsimp [v₁, v₂]
      simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hf12, h21]
      module
    have h12VI : ⁅v₂, f₃'⁆ = (lam₂ / lam₁) • v₂ := by
      dsimp [f₃']; rw [lie_smul, hv₂, smul_smul, div_eq_inv_mul]
    have h20VI : ⁅f₃', v₁⁆ = -v₁ := by
      dsimp [f₃']
      rw [← lie_skew f₃' v₁, lie_smul, hv₁, smul_smul, inv_mul_cancel₀ hlam₁, one_smul]
    have hli' : LinearIndependent ℝ ![v₁, v₂, f₃'] := by
      refine linearIndependent_of_cols b v₁ v₂ f₃' !![p₁, p₂, 0; q₁, q₂, 0; 0, 0, lam₁⁻¹] ?_
        (by simp [v₁, hb0, hb1]) (by simp [v₂, hb0, hb1]) (by simp [f₃', hb2])
      simp only [Matrix.det_fin_three]
      simpa [sub_mul, mul_comm q₁ p₂] using mul_ne_zero hpq (inv_ne_zero hlam₁)
    have eVI : L ≃ₗ⁅ℝ⁆ BianchiTable2Algebra (.VI (lam₂ / lam₁) hlam_ne0 hlam_ne) :=
      lieEquivTable2OfBrackets hdim (.VI (lam₂ / lam₁) hlam_ne0 hlam_ne) v₁ v₂ f₃' hli'
        ![0, 0, 0] ![0, lam₂ / lam₁, 0] ![-1, 0, 0]
        (by simp [h01VI]) (by simp [h12VI]) (by simp [h20VI])
        (fun a b ↦ by ext <;> simp [Bracket.bracket]; ring)
    obtain ⟨T, ⟨eT⟩⟩ := exists_bianchiType_lieEquiv_table2 (.VI (lam₂ / lam₁) hlam_ne0 hlam_ne)
    exact ⟨T, ⟨eVI.trans eT⟩⟩

private lemma exists_bianchiType_of_signedDiag {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (hdim : Module.finrank ℝ L = 3)
    (u₀ u₁ u₂ : L) (hli : LinearIndependent ℝ ![u₀, u₁, u₂])
    (s₀ s₁ s₂ : ℝ) (hs₀ : s₀ = -1 ∨ s₀ = 1) (hs₁ : s₁ = -1 ∨ s₁ = 1) (hs₂ : s₂ = -1 ∨ s₂ = 1)
    (h01 : ⁅u₀, u₁⁆ = s₂ • u₂) (h12 : ⁅u₁, u₂⁆ = s₀ • u₀) (h20 : ⁅u₂, u₀⁆ = s₁ • u₁) :
    ∃ T : BianchiType, Nonempty (L ≃ₗ⁅ℝ⁆ BianchiAlgebra T) := by
  let bu := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hbu0 : bu 0 = u₀ := coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim]) ▸ rfl
  have hbu1 : bu 1 = u₁ := coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim]) ▸ rfl
  have hbu2 : bu 2 = u₂ := coe_basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim]) ▸ rfl
  have hli_neg : LinearIndependent ℝ ![-u₀, -u₁, -u₂] :=
    linearIndependent_of_cols bu (-u₀) (-u₁) (-u₂) !![-1, 0, 0; 0, -1, 0; 0, 0, -1]
      (by norm_num [Matrix.det_fin_three]) (by simp [hbu0]) (by simp [hbu1]) (by simp [hbu2])
  have hli_cyc1 : LinearIndependent ℝ ![u₁, u₂, u₀] :=
    linearIndependent_of_cols bu u₁ u₂ u₀ !![0, 0, 1; 1, 0, 0; 0, 1, 0]
      (by norm_num [Matrix.det_fin_three]) (by simp [hbu1]) (by simp [hbu2]) (by simp [hbu0])
  have hli_cyc2 : LinearIndependent ℝ ![u₂, u₀, u₁] :=
    linearIndependent_of_cols bu u₂ u₀ u₁ !![0, 1, 0; 0, 0, 1; 1, 0, 0]
      (by norm_num [Matrix.det_fin_three]) (by simp [hbu2]) (by simp [hbu0]) (by simp [hbu1])
  have hli_neg_cyc1 : LinearIndependent ℝ ![-u₁, -u₂, -u₀] :=
    linearIndependent_of_cols bu (-u₁) (-u₂) (-u₀) !![0, 0, -1; -1, 0, 0; 0, -1, 0]
      (by norm_num [Matrix.det_fin_three]) (by simp [hbu1]) (by simp [hbu2]) (by simp [hbu0])
  have hli_neg_cyc2 : LinearIndependent ℝ ![-u₂, -u₀, -u₁] :=
    linearIndependent_of_cols bu (-u₂) (-u₀) (-u₁) !![0, -1, 0; 0, 0, -1; -1, 0, 0]
      (by norm_num [Matrix.det_fin_three]) (by simp [hbu2]) (by simp [hbu0]) (by simp [hbu1])
  rcases hs₀ with hw0 | hw0 <;> rcases hs₁ with hw1 | hw1 <;> rcases hs₂ with hw2 | hw2
  · exact ⟨.IX, ⟨lieEquivBianchiLieOfVectors hdim BianchiType.IX.params BianchiType.IX.jacobi
      (-u₀) (-u₁) (-u₂) hli_neg (by simp [h01, hw2]) (by simp [h12, hw0])
      (by simp [h20, hw1])⟩⟩
  · exact ⟨.VIII, ⟨lieEquivBianchiLieOfVectors hdim BianchiType.VIII.params
      BianchiType.VIII.jacobi (-u₂) (-u₀) (-u₁) hli_neg_cyc2 (by simp [h20, hw1])
      (by simp [h01, hw2]) (by simp [h12, hw0])⟩⟩
  · exact ⟨.VIII, ⟨lieEquivBianchiLieOfVectors hdim BianchiType.VIII.params
      BianchiType.VIII.jacobi (-u₁) (-u₂) (-u₀) hli_neg_cyc1 (by simp [h12, hw0])
      (by simp [h20, hw1]) (by simp [h01, hw2])⟩⟩
  · exact ⟨.VIII, ⟨lieEquivBianchiLieOfVectors hdim BianchiType.VIII.params
      BianchiType.VIII.jacobi u₀ u₁ u₂ hli (by simp [h01, hw2]) (by simp [h12, hw0])
      (by simp [h20, hw1])⟩⟩
  · exact ⟨.VIII, ⟨lieEquivBianchiLieOfVectors hdim BianchiType.VIII.params
      BianchiType.VIII.jacobi (-u₀) (-u₁) (-u₂) hli_neg (by simp [h01, hw2])
      (by simp [h12, hw0]) (by simp [h20, hw1])⟩⟩
  · exact ⟨.VIII, ⟨lieEquivBianchiLieOfVectors hdim BianchiType.VIII.params
      BianchiType.VIII.jacobi u₁ u₂ u₀ hli_cyc1 (by simp [h12, hw0]) (by simp [h20, hw1])
      (by simp [h01, hw2])⟩⟩
  · exact ⟨.VIII, ⟨lieEquivBianchiLieOfVectors hdim BianchiType.VIII.params
      BianchiType.VIII.jacobi u₂ u₀ u₁ hli_cyc2 (by simp [h20, hw1]) (by simp [h01, hw2])
      (by simp [h12, hw0])⟩⟩
  · exact ⟨.IX, ⟨lieEquivBianchiLieOfVectors hdim BianchiType.IX.params BianchiType.IX.jacobi
      u₀ u₁ u₂ hli (by simp [h01, hw2]) (by simp [h12, hw0]) (by simp [h20, hw1])⟩⟩

private lemma exists_orthBasis_of_symmMatrix (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.IsSymm) :
    ∃ (wdiag : Fin 3 → ℝ) (p : Fin 3 → Fin 3 → ℝ),
      (∀ i : Fin 3, wdiag i = -1 ∨ wdiag i = 0 ∨ wdiag i = 1) ∧
      (∀ i j : Fin 3, ∑ r : Fin 3, ∑ c : Fin 3, p i r * S r c * p j c =
        if i = j then wdiag i else 0) ∧
      (Matrix.of fun i j : Fin 3 ↦ p j i).det ≠ 0 := by
  let Q : QuadraticForm ℝ (Fin 3 → ℝ) := (Matrix.toBilin' S).toQuadraticMap
  obtain ⟨wdiag_raw, hwdiag_raw, ⟨iso⟩⟩ :=
    QuadraticForm.equivalent_one_zero_neg_one_weighted_sum_squared Q
  let σ : Fin 3 ≃ Fin (Module.finrank ℝ (Fin 3 → ℝ)) :=
    (finCongr (by simp : Module.finrank ℝ (Fin 3 → ℝ) = 3)).symm
  let wdiag : Fin 3 → ℝ := fun i ↦ wdiag_raw (σ i)
  have hwdiag : ∀ i : Fin 3, wdiag i = -1 ∨ wdiag i = 0 ∨ wdiag i = 1 := fun i ↦ hwdiag_raw (σ i)
  let e := iso.toLinearEquiv
  let unitVec : Fin 3 → (Fin (Module.finrank ℝ (Fin 3 → ℝ)) → ℝ) := fun j ↦ Pi.single (σ j) 1
  let p : Fin 3 → (Fin 3 → ℝ) := fun j ↦ e.symm (unitVec j)
  have hQ_pol : ∀ x y : Fin 3 → ℝ,
      Q (x + y) - Q x - Q y = 2 * ∑ i : Fin 3, ∑ j : Fin 3, x i * S i j * y j := fun x y ↦ by
    simp only [Q, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply,
      Fin.sum_univ_three, Pi.add_apply, hS.apply 1 0, hS.apply 2 0, hS.apply 2 1]
    ring
  have hW_pol : ∀ u₁ u₂ : Fin (Module.finrank ℝ (Fin 3 → ℝ)) → ℝ,
      (QuadraticMap.weightedSumSquares ℝ wdiag_raw) (u₁ + u₂) -
        (QuadraticMap.weightedSumSquares ℝ wdiag_raw) u₁ -
        (QuadraticMap.weightedSumSquares ℝ wdiag_raw) u₂ =
        2 * ∑ k : Fin 3, wdiag k * u₁ (σ k) * u₂ (σ k) := fun u₁ u₂ ↦ by
    simp only [QuadraticMap.weightedSumSquares_apply, Pi.add_apply, smul_eq_mul]
    have hsum : ∀ f : Fin (Module.finrank ℝ (Fin 3 → ℝ)) → ℝ,
        ∑ i, f i = f (σ 0) + f (σ 1) + f (σ 2) := fun f ↦ by
      rw [← Fintype.sum_equiv σ (fun k ↦ f (σ k)) f (fun _ ↦ rfl), Fin.sum_univ_three]
    rw [hsum, hsum, hsum, Fin.sum_univ_three]; dsimp [wdiag]; ring
  have hp_orth : ∀ i j : Fin 3,
      ∑ r : Fin 3, ∑ c : Fin 3, p i r * S r c * p j c = if i = j then wdiag i else 0 := fun i j ↦ by
    have h1 := hQ_pol (p i) (p j)
    have hQ_unit : ∀ k : Fin 3, Q (p k) = QuadraticMap.weightedSumSquares ℝ wdiag_raw (unitVec k) :=
      fun k ↦ (iso.map_app (p k)).symm.trans (by simp [p, e])
    have hmap : e (p i + p j) = unitVec i + unitVec j := by simp [p, map_add]
    have hQij :
        Q (p i + p j) = QuadraticMap.weightedSumSquares ℝ wdiag_raw (unitVec i + unitVec j) :=
      (iso.map_app (p i + p j)).symm.trans (by rw [← hmap]; rfl)
    rw [hQij, hQ_unit i, hQ_unit j, hW_pol] at h1
    fin_cases i <;> fin_cases j <;>
      simp [unitVec, Fin.sum_univ_three, Pi.single_apply, σ.apply_eq_iff_eq] at h1 ⊢ <;> linarith
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j ↦ p j i)
  let Pinv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i k ↦ e (Pi.single k (1 : ℝ)) (σ i))
  have hPinv : Pinv * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    have hpj : p j 0 • (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) +
        p j 1 • (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) +
        p j 2 • (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) = p j := by
      ext k; fin_cases k <;> simp
    have he := congrArg (fun z ↦ e z (σ i)) hpj
    simp only [map_add, map_smul, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at he
    have hep : e (p j) (σ i) = unitVec j (σ i) := by simp [p]
    rw [hep] at he
    fin_cases i <;> fin_cases j <;>
      simpa [Pinv, P, unitVec, Matrix.one_apply, σ.apply_eq_iff_eq, mul_comm] using he
  have hPdet : P.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hPinv
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  exact ⟨wdiag, p, hwdiag, hp_orth, hPdet⟩

private lemma cofactor_mul_transpose (P Qmat : Matrix (Fin 3) (Fin 3) ℝ) (hPdet : P.det ≠ 0)
    (hPtQ : Pᵀ * Qmat = P.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    Qmat * Pᵀ = P.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hunit : IsUnit Pᵀ.det := by simpa using Ne.isUnit hPdet
  let R : Matrix (Fin 3) (Fin 3) ℝ := (P.det)⁻¹ • Qmat
  have hPtR : Pᵀ * R = 1 := by
    rw [Matrix.mul_smul, hPtQ, smul_smul, inv_mul_cancel₀ hPdet, one_smul]
  have hR_eq : R = (Pᵀ)⁻¹ := by
    rw [← Matrix.one_mul R, ← Matrix.nonsing_inv_mul (Pᵀ) hunit, Matrix.mul_assoc, hPtR,
      Matrix.mul_one]
  have hRPt : R * Pᵀ = 1 := by rw [hR_eq, Matrix.nonsing_inv_mul (Pᵀ) hunit]
  calc Qmat * Pᵀ = P.det • (R * Pᵀ) := by
        dsimp [R]; rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hPdet, one_smul]
    _ = P.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rw [hRPt]

private lemma exists_bianchiType_of_derivedDim_three {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Module.Finite ℝ L] (hdim : Module.finrank ℝ L = 3)
    (h3 : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) = 3) :
    ∃ T : BianchiType, Nonempty (L ≃ₗ⁅ℝ⁆ BianchiAlgebra T) := by
  have htop : (LieAlgebra.derivedSeries ℝ L 1).toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (h3.trans hdim.symm)
  let v := Module.finBasisOfFinrankEq ℝ L hdim
  let w : Fin 3 → L := ![⁅v 1, v 2⁆, ⁅v 2, v 0⁆, ⁅v 0, v 1⁆]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j ↦ v.repr (w j) i)
  have hw_eq : ∀ j : Fin 3, w j = M 0 j • v 0 + M 1 j • v 1 + M 2 j • v 2 := fun j ↦ by
    have hs := v.sum_repr (w j); rw [Fin.sum_univ_three] at hs; simpa [M] using hs.symm
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j ↦ (M i j + M j i) / 2)
  let a : Fin 3 → ℝ :=
    ![(M 2 1 - M 1 2) / 2, (M 0 2 - M 2 0) / 2, (M 1 0 - M 0 1) / 2]
  obtain ⟨wdiag, p, hwdiag, hp_orth, hPdet⟩ :=
    exists_orthBasis_of_symmMatrix S (by ext i j; simp [S, add_comm])
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j ↦ p j i)
  let q : Fin 3 → (Fin 3 → ℝ) := ![p 1 ⨯₃ p 2, p 2 ⨯₃ p 0, p 0 ⨯₃ p 1]
  let u : Fin 3 → L := fun j ↦ q j 0 • v 0 + q j 1 • v 1 + q j 2 • v 2
  have hPQ : ∀ k j : Fin 3, p k ⬝ᵥ q j = if k = j then P.det else 0 := fun k j ↦ by
    fin_cases k <;> fin_cases j <;>
      simp [q, dotProduct, cross_apply, Fin.sum_univ_three, P, Matrix.det_fin_three] <;> ring
  let Qmat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j ↦ q j i)
  have hPtQ : Pᵀ * Qmat = P.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext k j
    simp only [P, Qmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one,
      mul_zero]
    simpa [dotProduct, Fin.sum_univ_three, P] using hPQ k j
  have hQPt : Qmat * Pᵀ = P.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    cofactor_mul_transpose P Qmat hPdet hPtQ
  have hQPt_entry : ∀ r c : Fin 3,
      q 0 r * p 0 c + q 1 r * p 1 c + q 2 r * p 2 c = if r = c then P.det else 0 := fun r c ↦ by
    have h := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A r c) hQPt
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Qmat, P, smul_eq_mul, Matrix.one_apply,
      mul_ite, mul_one, mul_zero] using h
  have hu_repr_coord : ∀ k r : Fin 3, v.repr (u k) r = q k r := fun k r ↦ by
    fin_cases k <;> fin_cases r <;> simp [u, v.repr_self]
  have hu_repr : ∀ z : L,
      z = ((p 0 ⬝ᵥ fun i ↦ v.repr z i) / P.det) • u 0 +
          ((p 1 ⬝ᵥ fun i ↦ v.repr z i) / P.det) • u 1 +
          ((p 2 ⬝ᵥ fun i ↦ v.repr z i) / P.det) • u 2 := fun z ↦ by
    have hd : ∀ s : ℝ, s / P.det * P.det = s := fun s ↦ div_mul_cancel₀ s hPdet
    have hcoord_eq (r : Fin 3) (a₀ a₁ a₂ : ℝ)
        (h0 : q 0 r * p 0 0 + q 1 r * p 1 0 + q 2 r * p 2 0 = a₀ * P.det)
        (h1 : q 0 r * p 0 1 + q 1 r * p 1 1 + q 2 r * p 2 1 = a₁ * P.det)
        (h2 : q 0 r * p 0 2 + q 1 r * p 1 2 + q 2 r * p 2 2 = a₂ * P.det) :
        ((p 0 ⬝ᵥ fun i ↦ v.repr z i) / P.det) * q 0 r +
          ((p 1 ⬝ᵥ fun i ↦ v.repr z i) / P.det) * q 1 r +
          ((p 2 ⬝ᵥ fun i ↦ v.repr z i) / P.det) * q 2 r =
          a₀ * v.repr z 0 + a₁ * v.repr z 1 + a₂ * v.repr z 2 := by
      apply mul_right_cancel₀ hPdet
      calc
        (((p 0 ⬝ᵥ fun i ↦ v.repr z i) / P.det) * q 0 r +
            ((p 1 ⬝ᵥ fun i ↦ v.repr z i) / P.det) * q 1 r +
            ((p 2 ⬝ᵥ fun i ↦ v.repr z i) / P.det) * q 2 r) * P.det
          = ((p 0 ⬝ᵥ fun i ↦ v.repr z i) / P.det * P.det) * q 0 r +
              ((p 1 ⬝ᵥ fun i ↦ v.repr z i) / P.det * P.det) * q 1 r +
              ((p 2 ⬝ᵥ fun i ↦ v.repr z i) / P.det * P.det) * q 2 r := by ring
        _ = (p 0 ⬝ᵥ fun i ↦ v.repr z i) * q 0 r +
              (p 1 ⬝ᵥ fun i ↦ v.repr z i) * q 1 r +
              (p 2 ⬝ᵥ fun i ↦ v.repr z i) * q 2 r := by rw [hd, hd, hd]
        _ = (a₀ * v.repr z 0 + a₁ * v.repr z 1 + a₂ * v.repr z 2) * P.det := by
              simp only [dotProduct, Fin.sum_univ_three]
              linear_combination v.repr z 0 * h0 + v.repr z 1 * h1 + v.repr z 2 * h2
    apply v.repr.injective
    ext r
    simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hu_repr_coord]
    fin_cases r
    · simpa using (hcoord_eq 0 1 0 0 (by simpa using hQPt_entry 0 0)
        (by simpa using hQPt_entry 0 1) (by simpa using hQPt_entry 0 2)).symm
    · simpa using (hcoord_eq 1 0 1 0 (by simpa using hQPt_entry 1 0)
        (by simpa using hQPt_entry 1 1) (by simpa using hQPt_entry 1 2)).symm
    · simpa using (hcoord_eq 2 0 0 1 (by simpa using hQPt_entry 2 0)
        (by simpa using hQPt_entry 2 1) (by simpa using hQPt_entry 2 2)).symm
  have hcross_u : ∀ (x y : Fin 3 → ℝ),
      ⁅x 0 • v 0 + x 1 • v 1 + x 2 • v 2, y 0 • v 0 + y 1 • v 1 + y 2 • v 2⁆ =
        (M *ᵥ (x ⨯₃ y)) 0 • v 0 + (M *ᵥ (x ⨯₃ y)) 1 • v 1 + (M *ᵥ (x ⨯₃ y)) 2 • v 2 := fun x y ↦ by
    have h21 : ⁅v 2, v 1⁆ = -w 0 := (lie_skew (v 2) (v 1)).symm
    have h02 : ⁅v 0, v 2⁆ = -w 1 := (lie_skew (v 0) (v 2)).symm
    have h10 : ⁅v 1, v 0⁆ = -w 2 := (lie_skew (v 1) (v 0)).symm
    have hw0' : ⁅v 1, v 2⁆ = w 0 := rfl
    have hw1' : ⁅v 2, v 0⁆ = w 1 := rfl
    have hw2' : ⁅v 0, v 1⁆ = w 2 := rfl
    have hc0 : (x ⨯₃ y) 0 = x 1 * y 2 - x 2 * y 1 := by simp [cross_apply]
    have hc1 : (x ⨯₃ y) 1 = x 2 * y 0 - x 0 * y 2 := by simp [cross_apply]
    have hc2 : (x ⨯₃ y) 2 = x 0 * y 1 - x 1 * y 0 := by simp [cross_apply]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hw0', hw1', hw2', h21, h02, h10,
      hw_eq 0, hw_eq 1, hw_eq 2, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc0, hc1, hc2]
    module
  have hqq : ∀ j k : Fin 3,
      p k ⬝ᵥ (M *ᵥ (q ((j + 1) % 3) ⨯₃ q ((j + 2) % 3))) =
        P.det * ((if k = j then wdiag k else 0) + p k ⬝ᵥ (a ⨯₃ p j)) := fun j k ↦ by
    have hq_cross : q ((j + 1) % 3) ⨯₃ q ((j + 2) % 3) = P.det • p j := by
      fin_cases j <;> ext r <;> fin_cases r <;>
        simp [q, cross_apply, P, Matrix.det_fin_three] <;> ring
    rw [hq_cross, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    congr 1
    have ha0 : a 0 = (M 2 1 - M 1 2) / 2 := rfl
    have ha1 : a 1 = (M 0 2 - M 2 0) / 2 := rfl
    have ha2 : a 2 = (M 1 0 - M 0 1) / 2 := rfl
    have hc0 : (a ⨯₃ p j) 0 = a 1 * p j 2 - a 2 * p j 1 := by simp [cross_apply]
    have hc1 : (a ⨯₃ p j) 1 = a 2 * p j 0 - a 0 * p j 2 := by simp [cross_apply]
    have hc2 : (a ⨯₃ p j) 2 = a 0 * p j 1 - a 1 * p j 0 := by simp [cross_apply]
    have hM_split : p k ⬝ᵥ (M *ᵥ p j) =
        (∑ r : Fin 3, ∑ c : Fin 3, p k r * S r c * p j c) + p k ⬝ᵥ (a ⨯₃ p j) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, S, Matrix.of_apply, hc0, hc1, hc2,
        ha0, ha1, ha2]
      ring
    rw [hM_split, hp_orth k j]
  let a' : Fin 3 → ℝ := fun j ↦ a ⬝ᵥ q j
  have hbr_u : ∀ j : Fin 3,
      ⁅u ((j + 1) % 3), u ((j + 2) % 3)⁆ =
        ((if (0 : Fin 3) = j then wdiag 0 else 0) + p 0 ⬝ᵥ (a ⨯₃ p j)) • u 0 +
        ((if (1 : Fin 3) = j then wdiag 1 else 0) + p 1 ⬝ᵥ (a ⨯₃ p j)) • u 1 +
        ((if (2 : Fin 3) = j then wdiag 2 else 0) + p 2 ⬝ᵥ (a ⨯₃ p j)) • u 2 := fun j ↦ by
    have hbr := hcross_u (q ((j + 1) % 3)) (q ((j + 2) % 3))
    have hrepr : (fun i ↦ v.repr ⁅u ((j + 1) % 3), u ((j + 2) % 3)⁆ i) =
        M *ᵥ (q ((j + 1) % 3) ⨯₃ q ((j + 2) % 3)) := by
      ext i; rw [hbr]; fin_cases i <;> simp [v.repr_self]
    have hsum := hu_repr ⁅u ((j + 1) % 3), u ((j + 2) % 3)⁆
    rw [hrepr, hqq j 0, hqq j 1, hqq j 2] at hsum
    have hd0 : ∀ x : ℝ, P.det * x / P.det = x := fun x ↦ mul_div_cancel_left₀ x hPdet
    rw [hd0, hd0, hd0] at hsum
    exact hsum
  have h12_u : ⁅u 1, u 2⁆ = wdiag 0 • u 0 + a' 2 • u 1 - a' 1 • u 2 := by
    have h0 := hbr_u 0
    have ht : p 0 ⬝ᵥ (a ⨯₃ p 0) = 0 ∧ p 1 ⬝ᵥ (a ⨯₃ p 0) = a' 2 ∧ p 2 ⬝ᵥ (a ⨯₃ p 0) = -a' 1 := by
      simp only [a', q, dotProduct, cross_apply, Fin.sum_univ_three, Matrix.head_cons,
        Matrix.tail_cons, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      refine ⟨by ring, by ring, by ring⟩
    rw [show ((0 : Fin 3) + 1) % 3 = 1 from rfl, show ((0 : Fin 3) + 2) % 3 = 2 from rfl,
      ht.1, ht.2.1, ht.2.2] at h0
    simp only [↓reduceIte, Fin.reduceEq, add_zero, zero_add] at h0
    rw [h0]; module
  have h20_u : ⁅u 2, u 0⁆ = -a' 2 • u 0 + wdiag 1 • u 1 + a' 0 • u 2 := by
    have h1 := hbr_u 1
    have ht : p 0 ⬝ᵥ (a ⨯₃ p 1) = -a' 2 ∧ p 1 ⬝ᵥ (a ⨯₃ p 1) = 0 ∧ p 2 ⬝ᵥ (a ⨯₃ p 1) = a' 0 := by
      simp only [a', q, dotProduct, cross_apply, Fin.sum_univ_three, Matrix.head_cons,
        Matrix.tail_cons, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      refine ⟨by ring, by ring, by ring⟩
    rw [show ((1 : Fin 3) + 1) % 3 = 2 from rfl, show ((1 : Fin 3) + 2) % 3 = 0 from rfl,
      ht.1, ht.2.1, ht.2.2] at h1
    simp only [Fin.reduceEq, ↓reduceIte, zero_add, add_zero] at h1
    exact h1
  have h01_u : ⁅u 0, u 1⁆ = a' 1 • u 0 - a' 0 • u 1 + wdiag 2 • u 2 := by
    have h2 := hbr_u 2
    have ht : p 0 ⬝ᵥ (a ⨯₃ p 2) = a' 1 ∧ p 1 ⬝ᵥ (a ⨯₃ p 2) = -a' 0 ∧ p 2 ⬝ᵥ (a ⨯₃ p 2) = 0 := by
      simp only [a', q, dotProduct, cross_apply, Fin.sum_univ_three, Matrix.head_cons,
        Matrix.tail_cons, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      refine ⟨by ring, by ring, by ring⟩
    rw [show ((2 : Fin 3) + 1) % 3 = 0 from rfl, show ((2 : Fin 3) + 2) % 3 = 1 from rfl,
      ht.1, ht.2.1, ht.2.2] at h2
    simp only [Fin.reduceEq, ↓reduceIte, zero_add, add_zero] at h2
    rw [h2]; module
  have hQdet : Qmat.det ≠ 0 := fun hq0 ↦ by
    have hdet_eq := congrArg Matrix.det hPtQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, hq0, mul_zero] at hdet_eq
    exact pow_ne_zero 3 hPdet (by linear_combination -hdet_eq)
  have hu_li : LinearIndependent ℝ ![u 0, u 1, u 2] :=
    linearIndependent_of_cols v (u 0) (u 1) (u 2) Qmat hQdet
      (by simp [u, Qmat]) (by simp [u, Qmat]) (by simp [u, Qmat])
  let bu := basisOfLinearIndependentOfCardEqFinrank hu_li (by simp [hdim])
  have hbu0 : bu 0 = u 0 := coe_basisOfLinearIndependentOfCardEqFinrank hu_li (by simp [hdim]) ▸ rfl
  have hbu1 : bu 1 = u 1 := coe_basisOfLinearIndependentOfCardEqFinrank hu_li (by simp [hdim]) ▸ rfl
  have hbu2 : bu 2 = u 2 := coe_basisOfLinearIndependentOfCardEqFinrank hu_li (by simp [hdim]) ▸ rfl
  have hjac : ⁅u 0, ⁅u 1, u 2⁆⁆ + ⁅u 1, ⁅u 2, u 0⁆⁆ + ⁅u 2, ⁅u 0, u 1⁆⁆ = 0 := by
    rw [leibniz_lie (u 0) (u 1) (u 2), ← lie_skew (u 0) (u 2), lie_neg,
      ← lie_skew (u 0) (u 1), neg_lie, lie_neg, ← lie_skew (u 2) ⁅u 1, u 0⁆]
    abel
  have hjac_u :
      (2 * wdiag 0 * a' 0) • u 0 + (2 * wdiag 1 * a' 1) • u 1 + (2 * wdiag 2 * a' 2) • u 2 = 0 := by
    have h10_u : ⁅u 1, u 0⁆ = -(a' 1 • u 0 - a' 0 • u 1 + wdiag 2 • u 2) := by
      rw [← lie_skew (u 1) (u 0), h01_u]
    have h21_u : ⁅u 2, u 1⁆ = -(wdiag 0 • u 0 + a' 2 • u 1 - a' 1 • u 2) := by
      rw [← lie_skew (u 2) (u 1), h12_u]
    have h02_u : ⁅u 0, u 2⁆ = -(-a' 2 • u 0 + wdiag 1 • u 1 + a' 0 • u 2) := by
      rw [← lie_skew (u 0) (u 2), h20_u]
    calc (2 * wdiag 0 * a' 0) • u 0 + (2 * wdiag 1 * a' 1) • u 1 + (2 * wdiag 2 * a' 2) • u 2
        = ⁅u 0, wdiag 0 • u 0 + a' 2 • u 1 - a' 1 • u 2⁆ +
            ⁅u 1, -a' 2 • u 0 + wdiag 1 • u 1 + a' 0 • u 2⁆ +
            ⁅u 2, a' 1 • u 0 - a' 0 • u 1 + wdiag 2 • u 2⁆ := by
          simp only [lie_add, lie_sub, lie_smul, lie_self, h01_u, h02_u, h10_u, h12_u, h20_u, h21_u]
          module
      _ = 0 := by rw [← h12_u, ← h20_u, ← h01_u]; exact hjac
  have hwa : wdiag 0 * a' 0 = 0 ∧ wdiag 1 * a' 1 = 0 ∧ wdiag 2 * a' 2 = 0 := by
    have h0' := congrArg (fun z ↦ bu.repr z 0) hjac_u
    have h1' := congrArg (fun z ↦ bu.repr z 1) hjac_u
    have h2' := congrArg (fun z ↦ bu.repr z 2) hjac_u
    rw [← hbu0, ← hbu1, ← hbu2] at h0' h1' h2'
    simp only [map_add, map_smul, bu.repr_self, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, map_zero, FunLike.coe_zero,
      Pi.zero_apply] at h0' h1' h2'
    simp only [↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero, zero_add] at h0' h1' h2'
    exact ⟨mul_eq_zero.mpr ((mul_eq_zero.mp h0').imp (fun h ↦ (mul_eq_zero.mp h).resolve_left
        two_ne_zero) id),
      mul_eq_zero.mpr ((mul_eq_zero.mp h1').imp (fun h ↦ (mul_eq_zero.mp h).resolve_left
        two_ne_zero) id),
      mul_eq_zero.mpr ((mul_eq_zero.mp h2').imp (fun h ↦ (mul_eq_zero.mp h).resolve_left
        two_ne_zero) id)⟩
  have hw_nz : wdiag 0 ≠ 0 ∧ wdiag 1 ≠ 0 ∧ wdiag 2 ≠ 0 := by
    let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => wdiag 0 | 0, 1 => -a' 2  | 0, 2 => a' 1
      | 1, 0 => a' 2    | 1, 1 => wdiag 1 | 1, 2 => -a' 0
      | 2, 0 => -a' 1   | 2, 1 => a' 0    | 2, 2 => wdiag 2)
    have hNdet : N.det = wdiag 0 * wdiag 1 * wdiag 2 := by
      simp only [N, Matrix.det_fin_three, Matrix.of_apply]
      linear_combination (a' 0) * hwa.1 + (a' 1) * hwa.2.1 + (a' 2) * hwa.2.2
    have hN_ne : N.det ≠ 0 := fun h0 ↦ by
      obtain ⟨c, hc0, hcN⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := Nᵀ)).mpr
        (by rw [Matrix.det_transpose]; exact h0)
      let φ : L →ₗ[ℝ] ℝ := c 0 • bu.coord 0 + c 1 • bu.coord 1 + c 2 • bu.coord 2
      have hφ_bu : ∀ i : Fin 3, φ (bu i) = c i := fun i ↦ by
        fin_cases i <;> simp [φ, Module.Basis.coord_apply, Module.Basis.repr_self]
      have hφ_br : ∀ x y : L, φ ⁅x, y⁆ = 0 := fun x y ↦ by
        have hcol0 : (Nᵀ *ᵥ c) 0 = 0 := congrFun hcN 0
        have hcol1 : (Nᵀ *ᵥ c) 1 = 0 := congrFun hcN 1
        have hcol2 : (Nᵀ *ᵥ c) 2 = 0 := congrFun hcN 2
        simp only [N, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three,
          Matrix.of_apply] at hcol0 hcol1 hcol2
        have hφ12 : φ ⁅u 1, u 2⁆ = 0 := by
          rw [h12_u, ← hbu0, ← hbu1, ← hbu2]
          simp only [map_add, map_sub, map_smul, hφ_bu, smul_eq_mul]; linarith
        have hφ20 : φ ⁅u 2, u 0⁆ = 0 := by
          rw [h20_u, ← hbu0, ← hbu1, ← hbu2]
          simp only [map_add, map_smul, hφ_bu, smul_eq_mul]; linarith
        have hφ01 : φ ⁅u 0, u 1⁆ = 0 := by
          rw [h01_u, ← hbu0, ← hbu1, ← hbu2]
          simp only [map_add, map_sub, map_smul, hφ_bu, smul_eq_mul]; linarith
        rw [lie_eq_of_basis_three bu (u 0) (u 1) (u 2) hbu0 hbu1 hbu2 x y]
        simp only [map_add, map_smul, hφ01, hφ12, hφ20, smul_zero, add_zero]
      have hφ_all : ∀ z : L, φ z = 0 := fun z ↦ by
        have hz : z ∈ (LieAlgebra.derivedSeries ℝ L 1).toSubmodule := htop ▸ Submodule.mem_top
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
        refine Submodule.span_induction (p := fun y _ ↦ φ y = 0) ?_ (map_zero φ) ?_ ?_ hz
        · rintro _ ⟨a₁, -, b₁, -, rfl⟩; exact hφ_br a₁ b₁
        · rintro x₁ y₁ _ _ hx₁ hy₁; rw [map_add, hx₁, hy₁, add_zero]
        · rintro r x₁ _ hx₁; rw [map_smul, hx₁, smul_zero]
      exact hc0 (funext fun i ↦ by have hi := hφ_all (bu i); rwa [hφ_bu] at hi)
    rw [hNdet] at hN_ne
    exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hN_ne),
      right_ne_zero_of_mul (left_ne_zero_of_mul hN_ne), right_ne_zero_of_mul hN_ne⟩
  have ha0 : a' 0 = 0 := (mul_eq_zero.mp hwa.1).resolve_left hw_nz.1
  have ha1 : a' 1 = 0 := (mul_eq_zero.mp hwa.2.1).resolve_left hw_nz.2.1
  have ha2 : a' 2 = 0 := (mul_eq_zero.mp hwa.2.2).resolve_left hw_nz.2.2
  rw [ha1, ha2, zero_smul, zero_smul, add_zero, sub_zero] at h12_u
  rw [ha2, ha0, neg_zero, zero_smul, zero_smul, zero_add, add_zero] at h20_u
  rw [ha1, ha0, zero_smul, zero_smul, sub_zero, zero_add] at h01_u
  have hsign : ∀ i : Fin 3, wdiag i = -1 ∨ wdiag i = 1 := fun i ↦ by
    fin_cases i
    · rcases hwdiag 0 with h | h | h; exacts [Or.inl h, absurd h hw_nz.1, Or.inr h]
    · rcases hwdiag 1 with h | h | h; exacts [Or.inl h, absurd h hw_nz.2.1, Or.inr h]
    · rcases hwdiag 2 with h | h | h; exacts [Or.inl h, absurd h hw_nz.2.2, Or.inr h]
  exact exists_bianchiType_of_signedDiag hdim (u 0) (u 1) (u 2) hu_li
    (wdiag 0) (wdiag 1) (wdiag 2) (hsign 0) (hsign 1) (hsign 2) h01_u h12_u h20_u

/-- **Bianchi--Behr classification (existence)**: every 3-dimensional real Lie algebra `L` is
isomorphic as a real Lie algebra to `BianchiAlgebra T` for some Bianchi--Behr type `T`. -/
theorem exists_bianchiType_lieEquiv (L : Type*) [LieRing L] [LieAlgebra ℝ L]
    [Module.Finite ℝ L] (hdim : Module.finrank ℝ L = 3) :
    ∃ T : BianchiType, Nonempty (L ≃ₗ⁅ℝ⁆ BianchiAlgebra T) := by
  have hk_le : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) ≤ 3 :=
    hdim ▸ Submodule.finrank_le (LieAlgebra.derivedSeries ℝ L 1).toSubmodule
  rcases hk : Module.finrank ℝ (LieAlgebra.derivedSeries ℝ L 1) with _ | _ | _ | _ | _
  · exact exists_bianchiType_of_derivedDim_zero hdim hk
  · exact exists_bianchiType_of_derivedDim_one hdim hk
  · exact exists_bianchiType_of_derivedDim_two hdim hk
  · exact exists_bianchiType_of_derivedDim_three hdim hk
  · omega

/-- **Bianchi--Behr classification (existence and uniqueness)**: every 3-dimensional real Lie
algebra `L` is isomorphic as a real Lie algebra to `BianchiAlgebra T` for a unique Bianchi--Behr
type `T`. -/
theorem existsUnique_bianchiType_lieEquiv (L : Type*) [LieRing L] [LieAlgebra ℝ L]
    [Module.Finite ℝ L] (hdim : Module.finrank ℝ L = 3) :
    ∃! T : BianchiType, Nonempty (L ≃ₗ⁅ℝ⁆ BianchiAlgebra T) := by
  obtain ⟨T, ⟨φ⟩⟩ := exists_bianchiType_lieEquiv L hdim
  refine ⟨T, ⟨φ⟩, fun T' ⟨ψ⟩ ↦ ?_⟩
  by_contra hne
  exact (isEmpty_lieEquiv_of_ne (Ne.symm hne)).false (φ.symm.trans ψ)

end LieAlgebra
