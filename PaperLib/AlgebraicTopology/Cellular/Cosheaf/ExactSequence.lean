/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Cellular.Cosheaf.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Short Exact Sequences of Cellular Cosheaves and Six-Term Homology Sequence

This module develops short exact sequences `0 → K → L → Q → 0` of cellular cosheaves over a
simple graph `G : SimpleGraph V` and constructs the induced six-term long exact sequence in
cosheaf homology:

`0 → H_1(K) → H_1(L) → H_1(Q) → H_0(K) → H_0(L) → H_0(Q) → 0`.

## Main definitions

* `PaperLib.SimpleGraph.CellularCosheaf.IsShortExact`: predicate asserting that a pair of cosheaf
  morphisms `φ : Hom K L` and `π : Hom L Q` is short exact at every vertex and edge stalk.
* `PaperLib.SimpleGraph.CellularCosheaf.IsShortExact.connectingHom`: the `R`-linear connecting
  homomorphism `ϑ : Q.H1 orient →ₗ[R] K.H0 orient` constructed via the snake/zig-zag diagram
  chase.

## Main results

* `PaperLib.SimpleGraph.CellularCosheaf.IsShortExact.connectingHom_apply_of_lift`: lift
  characterization of the connecting homomorphism.
* `PaperLib.SimpleGraph.CellularCosheaf.IsShortExact.h1Map_injective`,
  `PaperLib.SimpleGraph.CellularCosheaf.IsShortExact.range_h1Map_eq_ker`,
  `PaperLib.SimpleGraph.CellularCosheaf.IsShortExact.range_h1Map_pi_eq_ker_connectingHom`,
  `PaperLib.SimpleGraph.CellularCosheaf.IsShortExact.range_connectingHom_eq_ker_h0Map`,
  `PaperLib.SimpleGraph.CellularCosheaf.IsShortExact.range_h0Map_eq_ker`,
  `PaperLib.SimpleGraph.CellularCosheaf.IsShortExact.h0Map_surjective`: all six exactness
  conditions of the cosheaf homology long exact sequence.
* `PaperLib.SimpleGraph.CellularCosheaf.IsShortExact.alternating_finrank_eq_zero`: alternating
  Euler characteristic sum of homology dimensions over a field.
* `PaperLib.SimpleGraph.CellularCosheaf.exists_nontrivial_cellularCosheaf_shortExact`: concrete
  example exhibiting a nontrivial connecting homomorphism `ϑ` over `K_2`.

## References

* J. Curry, *Sheaves, Cosheaves and Applications*, PhD thesis, University of Pennsylvania (2014),
  DOI:10.48550/arXiv.1303.3255.
* Z. Cooperband, R. Ghrist, J. Hansen, *A Cosheaf Theory of Reciprocal Figures: Planar and Higher
  Genus Graphic Statics* (2023), DOI:10.48550/arXiv.2311.12946.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press (1994),
  DOI:10.1017/CBO9781139644136, ISBN 0-521-43500-5.
* Zoe Cooperband, Allan McRobie, Cameron Millar, Bernd Schulze, *Homology of Moment Frames*,
  arXiv:2404.07184 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph.CellularCosheaf

universe u v w

section ShortExact

variable {V : Type u} {G : SimpleGraph V} {R : Type v} [CommRing R]

/-- A pair of cellular cosheaf morphisms `K --φ--> L --π--> Q` is short exact if it is short
exact at every edge stalk and every vertex stalk. -/
structure IsShortExact {K L Q : CellularCosheaf G R} (φ : Hom K L) (π : Hom L Q) : Prop where
  /-- Stalkwise injectivity of `φ` on edges. -/
  onEdge_injective : ∀ e : G.edgeSet, Function.Injective (φ.onEdge e)
  /-- Stalkwise surjectivity of `π` on edges. -/
  onEdge_surjective : ∀ e : G.edgeSet, Function.Surjective (π.onEdge e)
  /-- Middle exactness `im(φ_e) = ker(π_e)` at every edge. -/
  onEdge_exact : ∀ e : G.edgeSet, LinearMap.range (φ.onEdge e) = LinearMap.ker (π.onEdge e)
  /-- Stalkwise injectivity of `φ` on vertices. -/
  onVertex_injective : ∀ v : V, Function.Injective (φ.onVertex v)
  /-- Stalkwise surjectivity of `π` on vertices. -/
  onVertex_surjective : ∀ v : V, Function.Surjective (π.onVertex v)
  /-- Middle exactness `im(φ_v) = ker(π_v)` at every vertex. -/
  onVertex_exact : ∀ v : V, LinearMap.range (φ.onVertex v) = LinearMap.ker (π.onVertex v)

namespace IsShortExact

variable {K L Q : CellularCosheaf G R} {φ : Hom K L} {π : Hom L Q}

theorem chain1Map_injective (hse : IsShortExact φ π) : Function.Injective φ.chain1Map := by
  intro w₁ w₂ h
  ext e
  have he := congr_fun h e
  simp only [Hom.chain1Map_apply] at he
  exact hse.onEdge_injective e he

theorem chain1Map_surjective (hse : IsShortExact φ π) : Function.Surjective π.chain1Map := by
  intro z
  choose y hy using fun e ↦ hse.onEdge_surjective e (z e)
  refine ⟨y, funext fun e ↦ ?_⟩
  rw [Hom.chain1Map_apply, hy e]

theorem range_chain1Map_eq_ker (hse : IsShortExact φ π) :
    LinearMap.range φ.chain1Map = LinearMap.ker π.chain1Map := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker, funext_iff, Hom.chain1Map_apply, Pi.zero_apply]
  constructor
  · rintro ⟨w, hw⟩ e
    have hmem : φ.onEdge e (w e) ∈ LinearMap.range (φ.onEdge e) := LinearMap.mem_range_self _ _
    rw [hse.onEdge_exact e, LinearMap.mem_ker] at hmem
    rw [← hw e, hmem]
  · intro hy
    have hex : ∀ e : G.edgeSet, ∃ w_e : K.edgeStalk e, φ.onEdge e w_e = y e := by
      intro e
      have hmem : y e ∈ LinearMap.ker (π.onEdge e) := LinearMap.mem_ker.mpr (hy e)
      rw [← hse.onEdge_exact e, LinearMap.mem_range] at hmem
      exact hmem
    choose w hw using hex
    exact ⟨w, hw⟩

theorem chain0Map_injective (hse : IsShortExact φ π) : Function.Injective φ.chain0Map := by
  intro f₁ f₂ h
  ext v
  have hv := congr_fun h v
  simp only [Hom.chain0Map_apply] at hv
  exact hse.onVertex_injective v hv

theorem chain0Map_surjective (hse : IsShortExact φ π) : Function.Surjective π.chain0Map := by
  intro g
  choose f hf using fun v ↦ hse.onVertex_surjective v (g v)
  refine ⟨f, funext fun v ↦ ?_⟩
  rw [Hom.chain0Map_apply, hf v]

theorem range_chain0Map_eq_ker (hse : IsShortExact φ π) :
    LinearMap.range φ.chain0Map = LinearMap.ker π.chain0Map := by
  ext f
  simp only [LinearMap.mem_range, LinearMap.mem_ker, funext_iff, Hom.chain0Map_apply, Pi.zero_apply]
  constructor
  · rintro ⟨x, hx⟩ v
    have hmem : φ.onVertex v (x v) ∈ LinearMap.range (φ.onVertex v) := LinearMap.mem_range_self _ _
    rw [hse.onVertex_exact v, LinearMap.mem_ker] at hmem
    rw [← hx v, hmem]
  · intro hf
    have hex : ∀ v : V, ∃ x_v : K.vertexStalk v, φ.onVertex v x_v = f v := by
      intro v
      have hmem : f v ∈ LinearMap.ker (π.onVertex v) := LinearMap.mem_ker.mpr (hf v)
      rw [← hse.onVertex_exact v, LinearMap.mem_range] at hmem
      exact hmem
    choose x hx using hex
    exact ⟨x, hx⟩

section HomologySequence

variable [Fintype G.edgeSet]

theorem exists_lift_boundary (hse : IsShortExact φ π) (orient : G.EdgeOrientation)
    (z : Q.H1 orient) :
    ∃ x : K.Chain0, ∃ y : L.Chain1,
      π.chain1Map y = z.val ∧ φ.chain0Map x = L.boundary orient y := by
  obtain ⟨y, hy⟩ := hse.chain1Map_surjective z.val
  have hbd_ker : L.boundary orient y ∈ LinearMap.ker π.chain0Map := by
    rw [LinearMap.mem_ker]
    have hcomm := LinearMap.congr_fun (π.boundary_comp_chain1Map orient) y
    simp only [LinearMap.comp_apply, hy, (Q.mem_h1_iff orient z.val).mp z.property] at hcomm
    exact hcomm.symm
  rw [← hse.range_chain0Map_eq_ker, LinearMap.mem_range] at hbd_ker
  obtain ⟨x, hx⟩ := hbd_ker
  exact ⟨x, y, hy, hx⟩

private lemma connectingHom_well_defined (hse : IsShortExact φ π) (orient : G.EdgeOrientation)
    {z : Q.H1 orient} {x₁ x₂ : K.Chain0} {y₁ y₂ : L.Chain1}
    (hy₁ : π.chain1Map y₁ = z.val) (hx₁ : φ.chain0Map x₁ = L.boundary orient y₁)
    (hy₂ : π.chain1Map y₂ = z.val) (hx₂ : φ.chain0Map x₂ = L.boundary orient y₂) :
    (Submodule.Quotient.mk x₁ : K.H0 orient) = Submodule.Quotient.mk x₂ := by
  rw [Submodule.Quotient.eq]
  have hy_ker : y₁ - y₂ ∈ LinearMap.ker π.chain1Map := by
    rw [LinearMap.mem_ker, map_sub, hy₁, hy₂, sub_self]
  rw [← hse.range_chain1Map_eq_ker, LinearMap.mem_range] at hy_ker
  obtain ⟨w, hw⟩ := hy_ker
  refine ⟨w, ?_⟩
  apply hse.chain0Map_injective
  have hcomm := LinearMap.congr_fun (φ.boundary_comp_chain1Map orient) w
  simp only [LinearMap.comp_apply, hw, map_sub] at hcomm
  rw [map_sub, hx₁, hx₂, hcomm]

/-- The connecting homomorphism `ϑ : H_1(Q) →ₗ[R] H_0(K)` induced by a short exact sequence of
cellular cosheaves `0 → K → L → Q → 0`. -/
noncomputable def connectingHom (hse : IsShortExact φ π) (orient : G.EdgeOrientation) :
    Q.H1 orient →ₗ[R] K.H0 orient where
  toFun z := Submodule.Quotient.mk (exists_lift_boundary hse orient z).choose
  map_add' z₁ z₂ := by
    obtain ⟨y₁, hy₁, hx₁⟩ := (exists_lift_boundary hse orient z₁).choose_spec
    obtain ⟨y₂, hy₂, hx₂⟩ := (exists_lift_boundary hse orient z₂).choose_spec
    obtain ⟨y₁₂, hy₁₂, hx₁₂⟩ := (exists_lift_boundary hse orient (z₁ + z₂)).choose_spec
    refine connectingHom_well_defined hse orient hy₁₂ hx₁₂
      (y₂ := y₁ + y₂) (x₂ := (exists_lift_boundary hse orient z₁).choose +
        (exists_lift_boundary hse orient z₂).choose) ?_ ?_
    · rw [map_add, hy₁, hy₂]; rfl
    · rw [map_add, hx₁, hx₂, map_add]
  map_smul' r z := by
    obtain ⟨y, hy, hx⟩ := (exists_lift_boundary hse orient z).choose_spec
    obtain ⟨yr, hyr, hxr⟩ := (exists_lift_boundary hse orient (r • z)).choose_spec
    refine connectingHom_well_defined hse orient hyr hxr
      (y₂ := r • y) (x₂ := r • (exists_lift_boundary hse orient z).choose) ?_ ?_
    · rw [map_smul, hy]; rfl
    · rw [map_smul, hx, map_smul]

/-- Characterization of `connectingHom` via any `1`-chain lift `y` with `π(y) = z` and `0`-chain
preimage `x` with `φ(x) = ∂_L(y)`. -/
theorem connectingHom_apply_of_lift (hse : IsShortExact φ π) (orient : G.EdgeOrientation)
    {z : Q.H1 orient} {y : L.Chain1} {x : K.Chain0}
    (hy : π.chain1Map y = z.val) (hx : φ.chain0Map x = L.boundary orient y) :
    hse.connectingHom orient z = Submodule.Quotient.mk x := by
  obtain ⟨y₀, hy₀, hx₀⟩ := (exists_lift_boundary hse orient z).choose_spec
  exact connectingHom_well_defined hse orient hy₀ hx₀ hy hx

/-- Exactness at `H_1(K)`: `φ_* : H_1(K) → H_1(L)` is injective. -/
theorem h1Map_injective (hse : IsShortExact φ π) (orient : G.EdgeOrientation) :
    Function.Injective (φ.h1Map orient) := by
  intro w₁ w₂ h
  ext e
  have h1 : φ.chain1Map w₁.val = φ.chain1Map w₂.val := by
    simpa only [Hom.coe_h1Map_apply] using congr_arg Subtype.val h
  exact congr_fun (hse.chain1Map_injective h1) e

/-- Exactness at `H_1(L)`: `im(φ_* : H_1(K) → H_1(L)) = ker(π_* : H_1(L) → H_1(Q))`. -/
theorem range_h1Map_eq_ker (hse : IsShortExact φ π) (orient : G.EdgeOrientation) :
    LinearMap.range (φ.h1Map orient) = LinearMap.ker (π.h1Map orient) := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker, Subtype.ext_iff, Hom.coe_h1Map_apply,
    ZeroMemClass.coe_zero]
  constructor
  · rintro ⟨w, hw⟩
    have hmem : φ.chain1Map w.val ∈ LinearMap.range φ.chain1Map := LinearMap.mem_range_self _ _
    rw [hse.range_chain1Map_eq_ker, LinearMap.mem_ker] at hmem
    rw [← hw, hmem]
  · intro hy
    have hmem : y.val ∈ LinearMap.ker π.chain1Map := LinearMap.mem_ker.mpr hy
    rw [← hse.range_chain1Map_eq_ker, LinearMap.mem_range] at hmem
    obtain ⟨w, hw⟩ := hmem
    refine ⟨⟨w, ?_⟩, hw⟩
    rw [K.mem_h1_iff]
    apply hse.chain0Map_injective
    have hcomm := LinearMap.congr_fun (φ.boundary_comp_chain1Map orient) w
    simp only [LinearMap.comp_apply, hw, (L.mem_h1_iff orient y.val).mp y.property] at hcomm
    rw [map_zero]
    exact hcomm.symm

/-- Exactness at `H_1(Q)`: `im(π_* : H_1(L) → H_1(Q)) = ker(ϑ : H_1(Q) → H_0(K))`. -/
theorem range_h1Map_pi_eq_ker_connectingHom (hse : IsShortExact φ π)
    (orient : G.EdgeOrientation) :
    LinearMap.range (π.h1Map orient) = LinearMap.ker (hse.connectingHom orient) := by
  ext z
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    rw [hse.connectingHom_apply_of_lift orient (y := y.val) (x := 0)
      (Hom.coe_h1Map_apply π orient y).symm
      (by simp [(L.mem_h1_iff orient y.val).mp y.property])]
    exact Submodule.Quotient.mk_zero _
  · intro hz
    obtain ⟨x, y, hy, hx⟩ := exists_lift_boundary hse orient z
    rw [hse.connectingHom_apply_of_lift orient hy hx, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range] at hz
    obtain ⟨w, hw⟩ := hz
    refine ⟨⟨y - φ.chain1Map w, ?_⟩, ?_⟩
    · rw [L.mem_h1_iff, map_sub, ← hx, ← hw]
      have hcomm := LinearMap.congr_fun (φ.boundary_comp_chain1Map orient) w
      simp only [LinearMap.comp_apply] at hcomm
      rw [hcomm, sub_self]
    · ext e
      have hker : φ.chain1Map w ∈ LinearMap.ker π.chain1Map := by
        rw [← hse.range_chain1Map_eq_ker]
        exact LinearMap.mem_range_self _ _
      simp only [Hom.coe_h1Map_apply, map_sub, LinearMap.mem_ker.mp hker, sub_zero]
      exact congr_fun hy e

/-- Exactness at `H_0(K)`: `im(ϑ : H_1(Q) → H_0(K)) = ker(φ_* : H_0(K) → H_0(L))`. -/
theorem range_connectingHom_eq_ker_h0Map (hse : IsShortExact φ π)
    (orient : G.EdgeOrientation) :
    LinearMap.range (hse.connectingHom orient) = LinearMap.ker (φ.h0Map orient) := by
  ext u
  induction u using Submodule.Quotient.induction_on with
  | H x =>
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Hom.h0Map_mk, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨x', y, hy, hx'⟩ := exists_lift_boundary hse orient z
      rw [hse.connectingHom_apply_of_lift orient hy hx', Submodule.Quotient.eq,
        LinearMap.mem_range] at hz
      obtain ⟨w, hw⟩ := hz
      refine ⟨y - φ.chain1Map w, ?_⟩
      have hcomm := LinearMap.congr_fun (φ.boundary_comp_chain1Map orient) w
      simp only [LinearMap.comp_apply] at hcomm
      rw [map_sub, ← hx', hcomm, ← map_sub, hw, sub_sub_cancel]
    · rintro ⟨y, hy⟩
      have hzy : π.chain1Map y ∈ Q.H1 orient := by
        rw [Q.mem_h1_iff]
        have hcomm := LinearMap.congr_fun (π.boundary_comp_chain1Map orient) y
        simp only [LinearMap.comp_apply, hy] at hcomm
        have hker : φ.chain0Map x ∈ LinearMap.ker π.chain0Map := by
          rw [← hse.range_chain0Map_eq_ker]
          exact LinearMap.mem_range_self _ _
        rw [LinearMap.mem_ker.mp hker] at hcomm
        exact hcomm
      refine ⟨⟨π.chain1Map y, hzy⟩, ?_⟩
      exact hse.connectingHom_apply_of_lift orient rfl hy.symm

/-- Exactness at `H_0(L)`: `im(φ_* : H_0(K) → H_0(L)) = ker(π_* : H_0(L) → H_0(Q))`. -/
theorem range_h0Map_eq_ker (hse : IsShortExact φ π) (orient : G.EdgeOrientation) :
    LinearMap.range (φ.h0Map orient) = LinearMap.ker (π.h0Map orient) := by
  ext u
  induction u using Submodule.Quotient.induction_on with
  | H f =>
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Hom.h0Map_mk, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨v, hv⟩
      induction v using Submodule.Quotient.induction_on with
      | H x =>
        rw [Hom.h0Map_mk, Submodule.Quotient.eq, LinearMap.mem_range] at hv
        obtain ⟨y, hy⟩ := hv
        have hcomm := LinearMap.congr_fun (π.boundary_comp_chain1Map orient) y
        simp only [LinearMap.comp_apply, hy, map_sub] at hcomm
        have hker : φ.chain0Map x ∈ LinearMap.ker π.chain0Map := by
          rw [← hse.range_chain0Map_eq_ker]
          exact LinearMap.mem_range_self _ _
        rw [LinearMap.mem_ker.mp hker, zero_sub] at hcomm
        refine ⟨π.chain1Map (-y), ?_⟩
        rw [map_neg, map_neg, hcomm, neg_neg]
    · rintro ⟨z, hz⟩
      obtain ⟨y, hy⟩ := hse.chain1Map_surjective z
      have hcomm := LinearMap.congr_fun (π.boundary_comp_chain1Map orient) y
      simp only [LinearMap.comp_apply, hy, hz] at hcomm
      have hker : f - L.boundary orient y ∈ LinearMap.ker π.chain0Map := by
        rw [LinearMap.mem_ker, map_sub, hcomm, sub_self]
      rw [← hse.range_chain0Map_eq_ker, LinearMap.mem_range] at hker
      obtain ⟨x, hx⟩ := hker
      refine ⟨Submodule.Quotient.mk x, ?_⟩
      rw [Hom.h0Map_mk, Submodule.Quotient.eq, LinearMap.mem_range]
      refine ⟨-y, ?_⟩
      rw [map_neg, hx]
      abel

/-- Exactness at `H_0(Q)`: `π_* : H_0(L) → H_0(Q)` is surjective. -/
theorem h0Map_surjective (hse : IsShortExact φ π) (orient : G.EdgeOrientation) :
    Function.Surjective (π.h0Map orient) := by
  intro u
  induction u using Submodule.Quotient.induction_on with
  | H g =>
    obtain ⟨f, hf⟩ := hse.chain0Map_surjective g
    refine ⟨Submodule.Quotient.mk f, ?_⟩
    rw [Hom.h0Map_mk, hf]

/-- Over a field `F`, the alternating sum of dimensions of the six homology spaces in the long
exact sequence of `0 → K → L → Q → 0` equals zero. -/
theorem alternating_finrank_eq_zero {F : Type v} [Field F]
    {K L Q : CellularCosheaf G F} {φ : Hom K L} {π : Hom L Q}
    (hse : IsShortExact φ π) (orient : G.EdgeOrientation)
    [Module.Finite F (K.H1 orient)] [Module.Finite F (L.H1 orient)]
    [Module.Finite F (Q.H1 orient)] [Module.Finite F (K.H0 orient)]
    [Module.Finite F (L.H0 orient)] :
    (Module.finrank F (K.H1 orient) : ℤ) - (Module.finrank F (L.H1 orient) : ℤ) +
        (Module.finrank F (Q.H1 orient) : ℤ) - (Module.finrank F (K.H0 orient) : ℤ) +
        (Module.finrank F (L.H0 orient) : ℤ) - (Module.finrank F (Q.H0 orient) : ℤ) = 0 := by
  have rk1 := LinearMap.finrank_range_add_finrank_ker (φ.h1Map orient)
  have rk2 := LinearMap.finrank_range_add_finrank_ker (π.h1Map orient)
  have rk3 := LinearMap.finrank_range_add_finrank_ker (hse.connectingHom orient)
  have rk4 := LinearMap.finrank_range_add_finrank_ker (φ.h0Map orient)
  have rk5 := LinearMap.finrank_range_add_finrank_ker (π.h0Map orient)
  have hker1 : LinearMap.ker (φ.h1Map orient) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (hse.h1Map_injective orient)
  have hker2 : LinearMap.ker (π.h1Map orient) = LinearMap.range (φ.h1Map orient) :=
    (hse.range_h1Map_eq_ker orient).symm
  have hker3 : LinearMap.ker (hse.connectingHom orient) = LinearMap.range (π.h1Map orient) :=
    (hse.range_h1Map_pi_eq_ker_connectingHom orient).symm
  have hker4 : LinearMap.ker (φ.h0Map orient) = LinearMap.range (hse.connectingHom orient) :=
    (hse.range_connectingHom_eq_ker_h0Map orient).symm
  have hker5 : LinearMap.ker (π.h0Map orient) = LinearMap.range (φ.h0Map orient) :=
    (hse.range_h0Map_eq_ker orient).symm
  have hsurj : LinearMap.range (π.h0Map orient) = ⊤ :=
    LinearMap.range_eq_top.mpr (hse.h0Map_surjective orient)
  rw [hker1, finrank_bot, add_zero] at rk1
  rw [hker2] at rk2
  rw [hker3] at rk3
  rw [hker4] at rk4
  rw [hker5] at rk5
  rw [hsurj, finrank_top] at rk5
  omega

end HomologySequence

end IsShortExact

/-! ### Example with Nontrivial Connecting Homomorphism on `K_2` -/

section Example

/-- Example over `K_2` with coefficients in `ℝ`: there exists a short exact sequence of cellular
cosheaves `0 → K → L → Q → 0` with `H_1(Q)` and `H_0(K)` nontrivial and a nonzero connecting
homomorphism `ϑ : H_1(Q) →ₗ[ℝ] H_0(K)`. -/
theorem exists_nontrivial_cellularCosheaf_shortExact :
    ∃ (K L Q : CellularCosheaf.{0, 0, 0} (⊤ : SimpleGraph (Fin 2)) ℝ)
      (φ : Hom K L) (π : Hom L Q)
      (orient : (⊤ : SimpleGraph (Fin 2)).EdgeOrientation)
      (hse : IsShortExact φ π),
      Nontrivial (Q.H1 orient) ∧
        Nontrivial (K.H0 orient) ∧
        hse.connectingHom orient ≠ 0 := by
  let G := (⊤ : SimpleGraph (Fin 2))
  let orient := G.defaultOrientation
  let witnessSubCosheaf : CellularCosheaf.{0, 0, 0} G ℝ :=
    { vertexStalk := fun _ ↦ ℝ
      edgeStalk := fun _ ↦ PUnit
      extendMap := fun _ _ _ ↦ 0 }
  let witnessTotalCosheaf : CellularCosheaf.{0, 0, 0} G ℝ :=
    { vertexStalk := fun _ ↦ ℝ
      edgeStalk := fun _ ↦ ℝ
      extendMap := fun _ _ _ ↦ LinearMap.id }
  let witnessQuotientCosheaf : CellularCosheaf.{0, 0, 0} G ℝ :=
    { vertexStalk := fun _ ↦ PUnit
      edgeStalk := fun _ ↦ ℝ
      extendMap := fun _ _ _ ↦ 0 }
  let witnessInclusion : Hom witnessSubCosheaf witnessTotalCosheaf :=
    { onEdge := fun _ ↦ 0
      onVertex := fun _ ↦ LinearMap.id
      comm_extend := fun _ _ _ _ ↦ by simp [witnessTotalCosheaf, witnessSubCosheaf] }
  let witnessProjection : Hom witnessTotalCosheaf witnessQuotientCosheaf :=
    { onEdge := fun _ ↦ LinearMap.id
      onVertex := fun _ ↦ 0
      comm_extend := fun _ _ _ _ ↦ by simp [witnessQuotientCosheaf, witnessTotalCosheaf] }
  have hse : IsShortExact witnessInclusion witnessProjection :=
    { onEdge_injective := fun _ _ _ _ ↦ rfl
      onEdge_surjective := fun _ x ↦ ⟨x, rfl⟩
      onEdge_exact := fun _ ↦ by
        ext x
        simp [witnessInclusion, witnessProjection]
      onVertex_injective := fun _ _ _ h ↦ h
      onVertex_surjective := fun _ _ ↦ ⟨0, rfl⟩
      onVertex_exact := fun _ ↦ by
        ext x
        simp [witnessInclusion, witnessProjection] }
  refine ⟨witnessSubCosheaf, witnessTotalCosheaf, witnessQuotientCosheaf,
    witnessInclusion, witnessProjection, orient, hse, ?_, ?_, ?_⟩
  · refine ⟨⟨0, ?_⟩, ⟨fun _ ↦ (1 : ℝ), ?_⟩, ?_⟩
    · rw [witnessQuotientCosheaf.mem_h1_iff]; rfl
    · rw [witnessQuotientCosheaf.mem_h1_iff]; rfl
    · intro h
      have h0 := congr_fun (congr_arg Subtype.val h) ⟨s(0, 1), by decide⟩
      simp at h0
  · refine ⟨Submodule.Quotient.mk 0, Submodule.Quotient.mk (fun _ ↦ (1 : ℝ)), ?_⟩
    intro h
    rw [Submodule.Quotient.eq] at h
    rcases h with ⟨w, hw⟩
    have h0 := congr_fun hw 0
    have hw0 : ∀ e, w e = 0 := fun _ ↦ rfl
    simp [CellularCosheaf.boundary_apply, hw0] at h0
  · intro hzero
    let e₀ : G.edgeSet := ⟨s(0, 1), by decide⟩
    let z : witnessQuotientCosheaf.H1 orient :=
      ⟨fun _ ↦ (1 : ℝ), by rw [witnessQuotientCosheaf.mem_h1_iff]; rfl⟩
    let y : witnessTotalCosheaf.Chain1 := fun _ ↦ (1 : ℝ)
    let x : witnessSubCosheaf.Chain0 := witnessTotalCosheaf.boundary orient y
    have hval := LinearMap.congr_fun hzero z
    rw [hse.connectingHom_apply_of_lift orient (y := y) (x := x)
      (by ext e; simp [witnessProjection, z, y])
      (by ext v; simp [witnessInclusion, x])] at hval
    simp only [LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at hval
    rcases hval with ⟨w, hw⟩
    have h0 := congr_fun hw (orient.dst e₀)
    have hbd0 : (witnessSubCosheaf.boundary orient w) (orient.dst e₀) = 0 := by
      have hw0 : ∀ e, w e = 0 := fun _ ↦ rfl
      simp [CellularCosheaf.boundary_apply, hw0]
    have huniv : (Finset.univ : Finset G.edgeSet) = {e₀} := by
      ext e
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ i j =>
        fin_cases i <;> fin_cases j
        · exact absurd hs (by decide)
        · simp [e₀]
        · simp [e₀, Sym2.eq_swap]
        · exact absurd hs (by decide)
    have hx0 : x (orient.dst e₀) = 1 := by
      simp [x, witnessTotalCosheaf, CellularCosheaf.boundary_apply, huniv,
        CellularCosheaf.edgeContribution_dst, y]
    rw [hbd0, hx0] at h0
    norm_num at h0

end Example

end ShortExact

end PaperLib.SimpleGraph.CellularCosheaf
