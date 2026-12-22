module

public import PaperLib.Geometry.Toric.ReflexivePolytope.SpanningFan
public import Mathlib.Analysis.Convex.Intrinsic

import TauCeti.Analysis.Convex.Exposed

/-!
# Batyrev's Stringy Hodge Invariants and Mirror Symmetry

This module defines lattice-point and relative-interior lattice-point counts, introduces Batyrev's
stringy Hodge invariants $h^{1, 1}(Z_\Delta)$ and $h^{d-2, 1}(Z_\Delta)$ for reflexive lattice
polytopes in arbitrary rank $d$, proves Batyrev's mirror duality and lattice-equivalence
invariance, develops the Calabi–Yau four-fold ($d = 5$) Batyrev–Dais invariants $h^{1, 2}$,
$h^{2, 2}$, and $\chi$, constructs the unimodular lattice-equivalence quotient
`ReflexivePolytopeClass` with its polar involution, and records the five-dimensional
$h^{1, 1} = 1$ classification conjecture `BerglundHeH11OneConjecture`.

## Main declarations

- `Toric.BatyrevHodge.finite_preimage_lattice_of_isBounded`,
`Toric.BatyrevHodge.latticePointCount`, `Toric.BatyrevHodge.interiorLatticePointCount`,
`Toric.BatyrevHodge.latticePointCount_congr`, `Toric.BatyrevHodge.interiorLatticePointCount_congr`,
`Toric.BatyrevHodge.latticePointCount_primalReflexive_eq_one_add_boundary`.
- `Toric.BatyrevHodge.batyrevH11`, `Toric.BatyrevHodge.batyrevHDual1`,
  `Toric.BatyrevHodge.batyrevH11_polar`, `Toric.BatyrevHodge.batyrevHDual1_polar`,
  `Toric.BatyrevHodge.batyrevH11_congr`, `Toric.BatyrevHodge.batyrevHDual1_congr`,
  `Toric.BatyrevHodge.batyrevH11_eq_of_rank_le_one`, `Toric.BatyrevHodge.batyrevH11_eq_sum`,
  `Toric.BatyrevHodge.batyrevHDual1_eq_sum`.
- `Toric.BatyrevHodge.batyrevH12Fourfold`, `Toric.BatyrevHodge.batyrevH12Fourfold_eq_sum`,
`Toric.BatyrevHodge.batyrevH12Fourfold_congr`, `Toric.BatyrevHodge.batyrevH12Fourfold_polar`,
`Toric.BatyrevHodge.batyrevH22Fourfold`, `Toric.BatyrevHodge.batyrevH22Fourfold_congr`,
`Toric.BatyrevHodge.batyrevH22Fourfold_polar`, `Toric.BatyrevHodge.batyrevEulerFourfold`,
`Toric.BatyrevHodge.batyrevEulerFourfold_congr`, `Toric.BatyrevHodge.batyrevEulerFourfold_polar`.
- `Toric.BatyrevHodge.IsLatticeEquivReflexive`, `Toric.BatyrevHodge.reflexivePolytopeSetoid`,
  `Toric.BatyrevHodge.ReflexivePolytopeClass`, `Toric.BatyrevHodge.batyrevH11Class`,
  `Toric.BatyrevHodge.batyrevH11Class_mk`, `Toric.BatyrevHodge.batyrevHDual1Class`,
  `Toric.BatyrevHodge.batyrevHDual1Class_mk`,
  `Toric.BatyrevHodge.polarReflexivePolytopeClassEquiv`,
  `Toric.BatyrevHodge.BerglundHeH11OneConjecture`,
  `Toric.BatyrevHodge.berglundHeH11OneConjecture_def`,
  `Toric.BatyrevHodge.berglundHeH11OneConjecture_iff`,
  `Toric.BatyrevHodge.BerglundHeH11OneConjecture.ncard_batyrevHDual1Class_eq_fifteen`.
## References
- Per Berglund, Yang-Hui He, Elli Heyes, Edward Hirst, Vishnu Jejjala, et al., *New
  Calabi-Yau Manifolds from Genetic Algorithms*, arXiv:2306.06159 (2023) (CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise

namespace Toric.BatyrevHodge

open Toric.Duality
open TauCeti (inclusionInDoubleDualEquiv)
open TauCeti.Toric hiding dualFace mem_dualFace dualFace_empty primalFace mem_primalFace
  finite_isExposed_latticePolytope isExposed_dualFace isExposed_primalFace
  dualFace_primalFace primalFace_dualFace affineDim_add_affineDim_dualFace_add_one

/-! ### 1. Lattice-point counting and unique interior lattice point -/

section LatticePointCount

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}

/-- Every bounded subset of `V` contains only finitely many lattice points `i n`. -/
theorem finite_preimage_lattice_of_isBounded (hi : IsIntegralLattice i) {S : Set V}
    (hS : Bornology.IsBounded S) : {n : N | i n ∈ S}.Finite := by
  classical
  let _ := hi.free; let _ := hi.finite; let _ := hi.finiteDimensional
  let b := Module.Free.chooseBasis ℤ N
  let φ : Module.Free.ChooseBasisIndex ℤ N → StrongDual ℝ V :=
    fun j ↦ dualCharacter hi (b.coord j).toAddMonoidHom
  obtain ⟨R, _, hR⟩ := hS.exists_pos_norm_le
  let M : ℕ := Finset.univ.sup (fun j ↦ ⌈‖φ j‖ * R⌉₊)
  let K : ℤ := (M : ℤ)
  have hbound : ∀ n : N, i n ∈ S → ∀ j, (b.repr n) j ∈ Icc (-K) K := fun n hn j ↦ by
    have hval : ((b.repr n) j : ℝ) = φ j (i n) := by simp [φ, Module.Basis.coord_apply]
    have habs : |φ j (i n)| ≤ ‖φ j‖ * R :=
      (Real.norm_eq_abs _).symm.trans_le <| ((φ j).le_opNorm (i n)).trans <|
        mul_le_mul_of_nonneg_left (hR (i n) hn) (norm_nonneg _)
    have hceil : ‖φ j‖ * R ≤ (M : ℝ) := (Nat.le_ceil _).trans <| by
      exact_mod_cast Finset.le_sup (f := fun k ↦ ⌈‖φ k‖ * R⌉₊) (Finset.mem_univ j)
    have habs_int : |(b.repr n) j| ≤ K := by
      have : ((|(b.repr n) j| : ℤ) : ℝ) ≤ (K : ℝ) := by
        push_cast; rw [hval]; exact habs.trans hceil
      exact_mod_cast this
    exact abs_le.mp habs_int
  have hbox_fin : (Set.univ.pi fun _ : Module.Free.ChooseBasisIndex ℤ N ↦ Icc (-K) K).Finite :=
    Set.Finite.pi fun _ ↦ Set.finite_Icc (-K) K
  have hinj : Function.Injective (fun n : N ↦ fun j ↦ (b.repr n) j) := fun n₁ n₂ h ↦
    b.repr.injective (Finsupp.ext fun j ↦ congrFun h j)
  refine (hbox_fin.subset ?_).of_finite_image hinj.injOn
  rintro _ ⟨n, hn, rfl⟩ j _; exact hbound n hn j

end LatticePointCount

section LatticePointCountDefs

/-- The number of lattice points `n : N` with `i n ∈ S`. -/
noncomputable def latticePointCount {N V : Type*} [AddZeroClass N] [AddZeroClass V]
    (i : N →+ V) (S : Set V) : ℕ := Set.ncard {n : N | i n ∈ S}

/-- Definitional unfolding of `latticePointCount`. -/
theorem latticePointCount_def {N V : Type*} [AddZeroClass N] [AddZeroClass V]
    (i : N →+ V) (S : Set V) : latticePointCount i S = Set.ncard {n : N | i n ∈ S} := rfl

/-- The number of lattice points `n : N` in the relative interior `intrinsicInterior ℝ S`. -/
noncomputable def interiorLatticePointCount {N V : Type*} [AddZeroClass N] [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] (i : N →+ V) (S : Set V) : ℕ :=
  latticePointCount i (intrinsicInterior ℝ S)

/-- Definitional unfolding of `interiorLatticePointCount`. -/
theorem interiorLatticePointCount_def {N V : Type*} [AddZeroClass N] [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] (i : N →+ V) (S : Set V) :
    interiorLatticePointCount i S = latticePointCount i (intrinsicInterior ℝ S) := rfl

@[simp]
theorem latticePointCount_empty {N V : Type*} [AddZeroClass N] [AddZeroClass V] (i : N →+ V) :
    latticePointCount i (∅ : Set V) = 0 := by simp [latticePointCount_def]

@[simp]
theorem interiorLatticePointCount_empty {N V : Type*} [AddZeroClass N] [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] (i : N →+ V) :
    interiorLatticePointCount i (∅ : Set V) = 0 := by simp [interiorLatticePointCount_def]

end LatticePointCountDefs

section LatticePointCountProps

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}

theorem latticePointCount_congr {N₁ V₁ N₂ V₂ : Type*} [AddCommGroup N₁]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [AddCommGroup N₂] [NormedAddCommGroup V₂]
    [NormedSpace ℝ V₂] {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂}
    (f : N₁ ≃+ N₂) (e : V₁ ≃ₗ[ℝ] V₂) (hfe : ∀ n, e (i₁ n) = i₂ (f n)) (S : Set V₁) :
    latticePointCount i₂ (e '' S) = latticePointCount i₁ S := by
  rw [latticePointCount_def, latticePointCount_def]
  have himg : {n₂ : N₂ | i₂ n₂ ∈ e '' S} = f '' {n₁ : N₁ | i₁ n₁ ∈ S} := by
    ext n₂; simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun ⟨v₁, hv₁, hv_eq⟩ ↦ ⟨f.symm n₂, ?_, f.apply_symm_apply n₂⟩,
      fun ⟨n₁, hn₁, hn_eq⟩ ↦ ⟨i₁ n₁, hn₁, hn_eq ▸ hfe n₁⟩⟩
    exact (e.injective (show e (i₁ (f.symm n₂)) = e v₁ by
      rw [hfe, f.apply_symm_apply, hv_eq])).symm ▸ hv₁
  rw [himg, Set.ncard_image_of_injective _ f.injective]

theorem interiorLatticePointCount_congr {N₁ V₁ N₂ V₂ : Type*} [AddCommGroup N₁]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [AddCommGroup N₂] [NormedAddCommGroup V₂]
    [NormedSpace ℝ V₂] {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂}
    (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂)
    (f : N₁ ≃+ N₂) (e : V₁ ≃ₗ[ℝ] V₂) (hfe : ∀ n, e (i₁ n) = i₂ (f n)) (S : Set V₁) :
    interiorLatticePointCount i₂ (e '' S) = interiorLatticePointCount i₁ S := by
  let _ := hi₁.finiteDimensional; let _ := hi₂.finiteDimensional
  rw [interiorLatticePointCount_def, interiorLatticePointCount_def]
  let eA : V₁ ≃ᴬ[ℝ] V₂ :=
    { e.toAffineEquiv with
      continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }
  rw [show intrinsicInterior ℝ (e '' S) = e '' intrinsicInterior ℝ S from
    eA.intrinsicInterior_image S, latticePointCount_congr f e hfe]

@[simp]
theorem latticePointCount_singleton_zero (hi : IsIntegralLattice i) :
    latticePointCount i ({0} : Set V) = 1 := by
  rw [latticePointCount_def, show {n : N | i n ∈ ({0} : Set V)} = {0} from by
    ext n; simp only [mem_ofPred_eq, mem_singleton_iff]; rw [← map_zero i, hi.injective.eq_iff],
    Set.ncard_singleton]

@[simp]
theorem interiorLatticePointCount_singleton {y : V} :
    interiorLatticePointCount i ({y} : Set V) = latticePointCount i ({y} : Set V) := by
  rw [interiorLatticePointCount_def, intrinsicInterior_singleton]

theorem interiorLatticePointCount_singleton_zero (hi : IsIntegralLattice i) :
    interiorLatticePointCount i ({0} : Set V) = 1 := by
  rw [interiorLatticePointCount_singleton, latticePointCount_singleton_zero hi]

/-- For a primal reflexive polytope `P`, `0` is the unique interior lattice point and
`latticePointCount i P = 1 + latticePointCount i (P \ interior P)`. -/
theorem latticePointCount_primalReflexive_eq_one_add_boundary (hi : IsIntegralLattice i)
    {P : Set V} (hP : IsPrimalReflexivePolytope hi P) :
    latticePointCount i P = 1 + latticePointCount i (P \ interior P) := by
  rw [latticePointCount_def, latticePointCount_def]
  have hfin := finite_preimage_lattice_of_isBounded hi hP.isBounded
  have hpart : {n : N | i n ∈ P} = {0} ∪ {n : N | i n ∈ P \ interior P} := by
    ext n; simp only [mem_ofPred_eq, mem_union, mem_singleton_iff, Set.mem_sdiff]
    refine ⟨fun hnP ↦ ?_, ?_⟩
    · by_cases hn0 : n = 0
      · exact Or.inl hn0
      · exact Or.inr ⟨hnP, fun h_int ↦ hn0 <|
          hP.polar.lattice_mem_interior_dualPolar_iff.mp (hP.dualPolar_primalPolar.symm ▸ h_int)⟩
    · rintro (rfl | ⟨hnP, _⟩)
      · simpa using hP.zero_mem
      · exact hnP
  have hdisj : Disjoint ({0} : Set N) {n : N | i n ∈ P \ interior P} := by
    rw [Set.disjoint_left]; rintro _ rfl ⟨_, hnot⟩; exact hnot (by simpa using hP.zero_mem_interior)
  rw [hpart, Set.ncard_union_eq hdisj (Set.finite_singleton 0) (hfin.subset fun _ h ↦ h.1),
    Set.ncard_singleton]

end LatticePointCountProps

/-! ### 2. Batyrev's stringy Hodge invariants and mirror duality -/

section BatyrevHodge

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}

/-- **Batyrev's Stringy Hodge Invariant $h^{1, 1}(Z_\Delta)$**: for a reflexive polytope
`Δ ⊆ StrongDual ℝ V` in rank `d = latticeRank i` with polar `P = dualPolar Δ`,
`h^{1, 1}(Z_Δ) = ℓ(P) - d - 1 - ∑_{codim Γ = 1} ℓ*(Γ) + ∑_{codim Θ = 2} ℓ*(Θ) · ℓ*(Θ*)`. -/
noncomputable def batyrevH11 (hi : IsIntegralLattice i) (Δ : Set (StrongDual ℝ V)) : ℤ :=
  let d := latticeRank i
  let P := dualPolar Δ
  (latticePointCount i P : ℤ) - (d : ℤ) - 1
    - ∑' Γ : {G : Set V // IsExposed ℝ P G ∧ G.Nonempty ∧ affineDim G + 1 = d},
        (interiorLatticePointCount i Γ.val : ℤ)
    + ∑' Θ : {G : Set V // IsExposed ℝ P G ∧ G.Nonempty ∧ affineDim G + 2 = d},
        (interiorLatticePointCount i Θ.val : ℤ) *
          (interiorLatticePointCount (dualCharacter hi) (primalFace Δ Θ.val) : ℤ)

/-- **Batyrev's Stringy Hodge Invariant $h^{d-2, 1}(Z_\Delta)$**: for a reflexive polytope
`Δ ⊆ StrongDual ℝ V` in rank `d = latticeRank i` with polar `P = dualPolar Δ`,
`h^{d-2, 1}(Z_Δ) = ℓ(Δ) - d - 1 - ∑_{codim F = 1} ℓ*(F) + ∑_{codim E = 2} ℓ*(E) · ℓ*(E*)`. -/
noncomputable def batyrevHDual1 (hi : IsIntegralLattice i) (Δ : Set (StrongDual ℝ V)) : ℤ :=
  let d := latticeRank i
  let P := dualPolar Δ
  (latticePointCount (dualCharacter hi) Δ : ℤ) - (d : ℤ) - 1
    - ∑' F : {F : Set (StrongDual ℝ V) // IsExposed ℝ Δ F ∧ F.Nonempty ∧ affineDim F + 1 = d},
        (interiorLatticePointCount (dualCharacter hi) F.val : ℤ)
    + ∑' E : {F : Set (StrongDual ℝ V) // IsExposed ℝ Δ F ∧ F.Nonempty ∧ affineDim F + 2 = d},
        (interiorLatticePointCount (dualCharacter hi) E.val : ℤ) *
          (interiorLatticePointCount i (dualFace P E.val) : ℤ)

private theorem affineDim_image_linearEquiv {W₁ W₂ : Type*} [NormedAddCommGroup W₁]
    [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    (e : W₁ ≃ₗ[ℝ] W₂) (S : Set W₁) : affineDim (e '' S) = affineDim S := by
  rw [affineDim_def, affineDim_def]
  have hvec : vectorSpan ℝ (e '' S) = (vectorSpan ℝ S).map e.toLinearMap := by
    rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
    congr 1; ext v; simp only [mem_image, Set.mem_vsub]
    exact ⟨fun ⟨_, ⟨x₁, h₁, rfl⟩, _, ⟨x₂, h₂, rfl⟩, hv⟩ ↦
        ⟨x₁ - x₂, ⟨x₁, h₁, x₂, h₂, rfl⟩, hv ▸ map_sub e x₁ x₂⟩,
      fun ⟨_, ⟨x₁, h₁, x₂, h₂, rfl⟩, hv⟩ ↦
        ⟨e x₁, ⟨x₁, h₁, rfl⟩, e x₂, ⟨x₂, h₂, rfl⟩, hv ▸ (map_sub e x₁ x₂).symm⟩⟩
  rw [hvec]; exact (e.submoduleMap (vectorSpan ℝ S)).finrank_eq.symm

private noncomputable def exposedFaceEquivOfCLE {W₁ W₂ : Type*} [NormedAddCommGroup W₁]
    [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    (eC : W₁ ≃L[ℝ] W₂) {A₁ : Set W₁} {A₂ : Set W₂} (hA : eC '' A₁ = A₂)
    {d₁ d₂ : ℕ} (hd : d₁ = d₂) (k : ℕ) :
    {G₁ : Set W₁ // IsExposed ℝ A₁ G₁ ∧ G₁.Nonempty ∧ affineDim G₁ + k = d₁} ≃
      {G₂ : Set W₂ // IsExposed ℝ A₂ G₂ ∧ G₂.Nonempty ∧ affineDim G₂ + k = d₂} :=
  let eA : W₁ ≃ᴬ[ℝ] W₂ :=
    { eC.toLinearEquiv.toAffineEquiv with
      continuous_toFun := eC.continuous, continuous_invFun := eC.symm.continuous }
  { toFun := fun G₁ ↦ ⟨eC '' G₁.val, hA ▸ G₁.property.1.image_continuousAffineEquiv eA,
      G₁.property.2.1.image _,
      by have : affineDim (eC '' G₁.val) = affineDim G₁.val :=
           affineDim_image_linearEquiv eC.toLinearEquiv G₁.val
         have := G₁.property.2.2; omega⟩
    invFun := fun G₂ ↦ ⟨eC.symm '' G₂.val, by
      have h1 : eA.symm '' A₂ = A₁ := by
        rw [← hA]; ext x; simp only [mem_image]
        exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ (eC.symm_apply_apply y ▸ h) ▸ hy,
          fun hx ↦ ⟨eC x, ⟨x, hx, rfl⟩, eC.symm_apply_apply x⟩⟩
      exact h1 ▸ G₂.property.1.image_continuousAffineEquiv eA.symm, G₂.property.2.1.image _,
      by have : affineDim (eC.symm '' G₂.val) = affineDim G₂.val :=
           affineDim_image_linearEquiv eC.symm.toLinearEquiv G₂.val
         have := G₂.property.2.2; omega⟩
    left_inv := fun _ ↦ Subtype.ext (by ext x; simp)
    right_inv := fun _ ↦ Subtype.ext (by ext y; simp) }

@[instance_reducible]
private noncomputable def fintypeExposedSub {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : Set W} (hfin : {G : Set W | IsExposed ℝ A G}.Finite) (d k : ℕ) :
    Fintype {G : Set W // IsExposed ℝ A G ∧ G.Nonempty ∧ affineDim G + k = d} := by
  classical
  have := Finite.of_injective
    (fun G : {G : Set W // IsExposed ℝ A G ∧ G.Nonempty ∧ affineDim G + k = d} ↦
      (⟨G.val, hfin.mem_toFinset.mpr G.property.1⟩ : hfin.toFinset))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun x : hfin.toFinset ↦ x.val) h))
  exact Fintype.ofFinite _

private theorem dualPolar_inclusionInDoubleDualEquiv_image (hi : IsIntegralLattice i)
    {Δ : Set (StrongDual ℝ V)} (hΔ : IsReflexivePolytope hi Δ) :
    dualPolar (let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ) =
      Δ := by
  let _ := hi.finiteDimensional
  have : dualPolar (inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ) = primalPolar (dualPolar Δ) := by
    ext x; simp [mem_dualPolar, mem_primalPolar]
  rwa [hΔ.primalPolar_dualPolar] at this

/-- **Batyrev Mirror Symmetry (`h^{1, 1}(Z_{Δ°}) = h^{d-2, 1}(Z_Δ)`)**: passing to the canonical
polar reflexive polytope `Δ° = inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ` exchanges
`batyrevH11` and `batyrevHDual1`. -/
theorem batyrevH11_polar (hi : IsIntegralLattice i) {Δ : Set (StrongDual ℝ V)}
    (hΔ : IsReflexivePolytope hi Δ) :
    batyrevH11 (isIntegralLattice_dualCharacter hi)
      (let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ) =
      batyrevHDual1 hi Δ := by
  let _ := hi.finiteDimensional; let hi' := isIntegralLattice_dualCharacter hi
  let hi'' := isIntegralLattice_dualCharacter hi'; let eB := inclusionInDoubleDualEquiv ℝ V
  let Δ' : Set (StrongDual ℝ (StrongDual ℝ V)) := eB '' dualPolar Δ
  have hpol' : dualPolar Δ' = Δ := dualPolar_inclusionInDoubleDualEquiv_image hi hΔ
  have hrank : latticeRank (dualCharacter hi) = latticeRank i := latticeRank_dualCharacter hi
  have hcount_Δ : latticePointCount (dualCharacter hi) (dualPolar Δ') =
      latticePointCount (dualCharacter hi) Δ := by rw [hpol']
  let mapFace : ∀ k : ℕ,
      {F : Set (StrongDual ℝ V) // IsExposed ℝ Δ F ∧ F.Nonempty ∧ affineDim F + k = latticeRank i} ≃
      {G : Set (StrongDual ℝ V) // IsExposed ℝ (dualPolar Δ') G ∧ G.Nonempty ∧
          affineDim G + k = latticeRank (dualCharacter hi)} := fun k ↦
    { toFun := fun F ↦ ⟨F.val, hpol'.symm ▸ F.property.1, F.property.2.1, hrank.symm ▸
        F.property.2.2⟩
      invFun := fun G ↦ ⟨G.val, hpol' ▸ G.property.1, G.property.2.1, hrank ▸ G.property.2.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  dsimp only [batyrevH11, batyrevHDual1]
  change (latticePointCount (dualCharacter hi) (dualPolar Δ') : ℤ) -
      (latticeRank (dualCharacter hi) : ℤ) - 1 - _ + _ =
    (latticePointCount (dualCharacter hi) Δ : ℤ) - (latticeRank i : ℤ) - 1 - _ + _
  rw [← (mapFace 1).tsum_eq, ← (mapFace 2).tsum_eq, hcount_Δ,
    show (latticeRank (dualCharacter hi) : ℤ) = (latticeRank i : ℤ) from congrArg Nat.cast hrank]
  congr 1
  refine tsum_congr fun E ↦ ?_
  change _ * (interiorLatticePointCount (dualCharacter hi') (primalFace Δ' E.val) : ℤ) = _
  congr 2
  have hdual_img : primalFace Δ' E.val =
      eB.toLinearEquiv '' dualFace (dualPolar Δ) E.val := by
    ext f; simp only [Δ', mem_primalFace, mem_image, mem_dualFace,
      ContinuousLinearEquiv.coe_toLinearEquiv]
    exact ⟨fun ⟨⟨y, hp, hf⟩, h⟩ ↦ ⟨y, ⟨hp, fun x hx ↦ by simpa [← hf, eB] using h x hx⟩, hf⟩,
      fun ⟨y, ⟨hp, h⟩, hf⟩ ↦ ⟨⟨y, hp, hf⟩, fun x hx ↦ by simpa [← hf, eB] using h x hx⟩⟩
  rw [hdual_img, interiorLatticePointCount_congr hi hi'' (evalEquivInt hi)
    eB.toLinearEquiv (fun n ↦ inclusionInDoubleDualEquiv_comp_lattice hi n)]

/-- **Batyrev Mirror Symmetry (`h^{d-2, 1}(Z_{Δ°}) = h^{1, 1}(Z_Δ)`)**: passing to the canonical
polar reflexive polytope `Δ° = inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ` also sends
`batyrevHDual1` to `batyrevH11`. -/
theorem batyrevHDual1_polar (hi : IsIntegralLattice i) {Δ : Set (StrongDual ℝ V)}
    (hΔ : IsReflexivePolytope hi Δ) :
    batyrevHDual1 (isIntegralLattice_dualCharacter hi)
      (let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ) =
      batyrevH11 hi Δ := by
  let _ := hi.finiteDimensional; let hi' := isIntegralLattice_dualCharacter hi
  let hi'' := isIntegralLattice_dualCharacter hi'
  let eC : V ≃L[ℝ] StrongDual ℝ (StrongDual ℝ V) := inclusionInDoubleDualEquiv ℝ V
  let e : V ≃ₗ[ℝ] StrongDual ℝ (StrongDual ℝ V) := eC.toLinearEquiv
  have hfe : ∀ n : N, e (i n) = dualCharacter hi' (evalEquivInt hi n) :=
    inclusionInDoubleDualEquiv_comp_lattice hi
  let Δ' : Set (StrongDual ℝ (StrongDual ℝ V)) := eC '' dualPolar Δ
  have hpol' : dualPolar Δ' = Δ := dualPolar_inclusionInDoubleDualEquiv_image hi hΔ
  have hrank : latticeRank (dualCharacter hi) = latticeRank i := latticeRank_dualCharacter hi
  have hcount_P : latticePointCount (dualCharacter hi') Δ' = latticePointCount i (dualPolar Δ) :=
    latticePointCount_congr (evalEquivInt hi) e hfe (dualPolar Δ)
  have hΔ'_img : eC '' dualPolar Δ = Δ' := rfl
  have h1 : ∀ x₁ x₂ y₁ y₂ : ℤ, x₁ = x₂ → y₁ = y₂ →
      (latticePointCount (dualCharacter hi') Δ' : ℤ) - (latticeRank (dualCharacter hi) : ℤ) - 1 -
        x₁ + y₁ =
      (latticePointCount i (dualPolar Δ) : ℤ) - (latticeRank i : ℤ) - 1 - x₂ + y₂ := by
    intro _ _ _ _ hx hy; rw [hcount_P, hrank, hx, hy]
  dsimp only [batyrevH11, batyrevHDual1]
  refine h1 _ _ _ _ ?_ ?_
  · rw [← (exposedFaceEquivOfCLE eC hΔ'_img hrank.symm 1).tsum_eq]
    exact tsum_congr fun Γ ↦
      congrArg Nat.cast (interiorLatticePointCount_congr hi hi'' (evalEquivInt hi) e hfe Γ.val)
  · rw [← (exposedFaceEquivOfCLE eC hΔ'_img hrank.symm 2).tsum_eq]
    refine tsum_congr fun Θ ↦ ?_
    have h1' : interiorLatticePointCount (dualCharacter hi') (eC '' Θ.val) =
        interiorLatticePointCount i Θ.val :=
      interiorLatticePointCount_congr hi hi'' (evalEquivInt hi) e hfe Θ.val
    have hdual_eq : dualFace (dualPolar Δ') (eC '' Θ.val) = primalFace Δ Θ.val := by
      rw [hpol']; ext x
      exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun y hy ↦ by simpa [e, eC] using h (e y) ⟨y, hy, rfl⟩⟩,
        fun ⟨hx, h⟩ ↦ ⟨hx, by rintro _ ⟨y, hy, rfl⟩; simpa [e, eC] using h y hy⟩⟩
    change (interiorLatticePointCount (dualCharacter hi') (eC '' Θ.val) : ℤ) *
        (interiorLatticePointCount (dualCharacter hi) (dualFace (dualPolar Δ')
            (eC '' Θ.val)) : ℤ) = _
    rw [h1', hdual_eq]

/-- In rank `d ≤ 1`, the codimension-2 correction sum in `batyrevH11` vanishes identically. -/
theorem batyrevH11_eq_of_rank_le_one (hi : IsIntegralLattice i)
    (Δ : Set (StrongDual ℝ V)) (hd : latticeRank i ≤ 1) :
    batyrevH11 hi Δ =
      (latticePointCount i (dualPolar Δ) : ℤ) - (latticeRank i : ℤ) - 1 -
        ∑' Γ : {G : Set V //
            IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 1 = latticeRank i},
          (interiorLatticePointCount i Γ.val : ℤ) := by
  have hempty : IsEmpty {G : Set V //
      IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 2 = latticeRank i} :=
    ⟨fun G ↦ by omega⟩
  change _ + ∑' _ : {G : Set V //
      IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 2 = latticeRank i}, _ = _
  rw [tsum_eq_sum (s := ∅) (fun x _ ↦ False.elim (hempty.false x)), Finset.sum_empty, add_zero]

/-- Finite-sum form of `batyrevH11` for any reflexive polytope `Δ`. -/
theorem batyrevH11_eq_sum (hi : IsIntegralLattice i) {Δ : Set (StrongDual ℝ V)}
    (hΔ : IsReflexivePolytope hi Δ) :
    ∃ (facets : Finset {G : Set V //
        IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 1 = latticeRank i})
      (codim2 : Finset {G : Set V //
        IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 2 = latticeRank i}),
      (∀ Γ, Γ ∈ facets) ∧ (∀ Θ, Θ ∈ codim2) ∧
      batyrevH11 hi Δ =
        (latticePointCount i (dualPolar Δ) : ℤ) - (latticeRank i : ℤ) - 1
          - ∑ Γ ∈ facets, (interiorLatticePointCount i Γ.val : ℤ)
          + ∑ Θ ∈ codim2,
              (interiorLatticePointCount i Θ.val : ℤ) *
                (interiorLatticePointCount (dualCharacter hi) (primalFace Δ Θ.val) : ℤ) := by
  obtain ⟨S, hS⟩ := hΔ.isLatticePolytope_dualPolar
  have hfin := hS ▸ finite_isExposed_latticePolytope i S
  let _ := fintypeExposedSub hfin (latticeRank i) 1
  let _ := fintypeExposedSub hfin (latticeRank i) 2
  refine ⟨Finset.univ, Finset.univ, fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _, ?_⟩
  change _ - ∑' Γ, _ + ∑' Θ, _ = _ - ∑ Γ ∈ Finset.univ, _ + ∑ Θ ∈ Finset.univ, _
  rw [tsum_eq_sum (fun _ h ↦ absurd (Finset.mem_univ _) h),
    tsum_eq_sum (fun _ h ↦ absurd (Finset.mem_univ _) h)]

/-- Finite-sum form of `batyrevHDual1` for any reflexive polytope `Δ`. -/
theorem batyrevHDual1_eq_sum (hi : IsIntegralLattice i) {Δ : Set (StrongDual ℝ V)}
    (hΔ : IsReflexivePolytope hi Δ) :
    ∃ (facets : Finset {F : Set (StrongDual ℝ V) //
        IsExposed ℝ Δ F ∧ F.Nonempty ∧ affineDim F + 1 = latticeRank i})
      (codim2 : Finset {F : Set (StrongDual ℝ V) //
        IsExposed ℝ Δ F ∧ F.Nonempty ∧ affineDim F + 2 = latticeRank i}),
      (∀ F, F ∈ facets) ∧ (∀ E, E ∈ codim2) ∧
      batyrevHDual1 hi Δ =
        (latticePointCount (dualCharacter hi) Δ : ℤ) - (latticeRank i : ℤ) - 1
          - ∑ F ∈ facets, (interiorLatticePointCount (dualCharacter hi) F.val : ℤ)
          + ∑ E ∈ codim2,
              (interiorLatticePointCount (dualCharacter hi) E.val : ℤ) *
                (interiorLatticePointCount i (dualFace (dualPolar Δ) E.val) : ℤ) := by
  obtain ⟨T, hT⟩ := hΔ.isLatticePolytope
  have hfin := hT ▸ finite_isExposed_latticePolytope (dualCharacter hi) T
  let _ := fintypeExposedSub hfin (latticeRank i) 1
  let _ := fintypeExposedSub hfin (latticeRank i) 2
  refine ⟨Finset.univ, Finset.univ, fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _, ?_⟩
  change _ - ∑' F, _ + ∑' E, _ = _ - ∑ F ∈ Finset.univ, _ + ∑ E ∈ Finset.univ, _
  rw [tsum_eq_sum (fun _ h ↦ absurd (Finset.mem_univ _) h),
    tsum_eq_sum (fun _ h ↦ absurd (Finset.mem_univ _) h)]

@[simp]
theorem batyrevH11_of_rank_zero (hi : IsIntegralLattice i) (Δ : Set (StrongDual ℝ V))
    (hd : latticeRank i = 0) :
    batyrevH11 hi Δ = (latticePointCount i (dualPolar Δ) : ℤ) - 1 := by
  dsimp only [batyrevH11]
  have h1 : IsEmpty {G : Set V //
      IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 1 = latticeRank i} :=
    ⟨fun G ↦ by have := G.property.2.2; omega⟩
  have h2 : IsEmpty {G : Set V //
      IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 2 = latticeRank i} :=
    ⟨fun G ↦ by have := G.property.2.2; omega⟩
  rw [tsum_empty, tsum_empty, hd]; ring

@[simp]
theorem batyrevHDual1_of_rank_zero (hi : IsIntegralLattice i) (Δ : Set (StrongDual ℝ V))
    (hd : latticeRank i = 0) :
    batyrevHDual1 hi Δ = (latticePointCount (dualCharacter hi) Δ : ℤ) - 1 := by
  dsimp only [batyrevHDual1]
  have h1 : IsEmpty {F : Set (StrongDual ℝ V) //
      IsExposed ℝ Δ F ∧ F.Nonempty ∧ affineDim F + 1 = latticeRank i} :=
    ⟨fun F ↦ by have := F.property.2.2; omega⟩
  have h2 : IsEmpty {F : Set (StrongDual ℝ V) //
      IsExposed ℝ Δ F ∧ F.Nonempty ∧ affineDim F + 2 = latticeRank i} :=
    ⟨fun F ↦ by have := F.property.2.2; omega⟩
  rw [tsum_empty, tsum_empty, hd]; ring

end BatyrevHodge

section LatticeCongr

variable {N₁ V₁ N₂ V₂ : Type*} [AddCommGroup N₁] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [AddCommGroup N₂] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]

private noncomputable def dualEquivOfCLE (eC : V₁ ≃L[ℝ] V₂) :
    StrongDual ℝ V₂ ≃L[ℝ] StrongDual ℝ V₁ :=
  { toFun := fun x ↦ x.comp eC.toContinuousLinearMap
    invFun := fun x ↦ x.comp eC.symm.toContinuousLinearMap
    map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp
    left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp
    continuous_toFun :=
      (ContinuousLinearMap.compL ℝ V₁ V₂ ℝ).flip eC.toContinuousLinearMap |>.continuous
    continuous_invFun :=
      (ContinuousLinearMap.compL ℝ V₂ V₁ ℝ).flip eC.symm.toContinuousLinearMap |>.continuous }

private def dualCharEquiv (f : N₁ ≃+ N₂) : (N₂ →+ ℤ) ≃+ (N₁ →+ ℤ) :=
  { toFun := fun m ↦ m.comp f.toAddMonoidHom, invFun := fun m ↦ m.comp f.symm.toAddMonoidHom
    left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp
    map_add' := fun _ _ ↦ by ext; simp }

private theorem dualEquivOfCLE_dualCharacter {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂}
    (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂) (f : N₁ ≃+ N₂)
    (eC : V₁ ≃L[ℝ] V₂) (hfe : ∀ n, eC (i₁ n) = i₂ (f n)) (m : N₂ →+ ℤ) :
    dualEquivOfCLE eC (dualCharacter hi₂ m) = dualCharacter hi₁ (dualCharEquiv f m) := by
  ext v; refine LinearMap.congr_fun (hi₁.isBaseChange.algHom_ext _ _ fun n ↦ ?_) v
  change (dualCharacter hi₂ m) (eC (i₁ n)) = (dualCharacter hi₁ (dualCharEquiv f m)) (i₁ n)
  rw [hfe n, dualCharacter_apply_lattice, dualCharacter_apply_lattice]; rfl

private theorem image_dualPolar_dualEquivOfCLE (eC : V₁ ≃L[ℝ] V₂)
    (Δ₂ : Set (StrongDual ℝ V₂)) :
    eC '' dualPolar (dualEquivOfCLE eC '' Δ₂) = dualPolar Δ₂ := by
  ext y₂; simp only [mem_image, mem_dualPolar, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine ⟨fun ⟨_, hy₁, h⟩ x₂ hx₂ ↦ h ▸ hy₁ x₂ hx₂, fun hy₂ ↦ ⟨eC.symm y₂, fun x₂ hx₂ ↦ ?_,
    eC.apply_symm_apply y₂⟩⟩
  change -1 ≤ x₂ (eC (eC.symm y₂)); rw [eC.apply_symm_apply]; exact hy₂ x₂ hx₂

private theorem primalFace_image_dualEquivOfCLE (eC : V₁ ≃L[ℝ] V₂)
    (Δ₂ : Set (StrongDual ℝ V₂)) (G₁ : Set V₁) :
    primalFace (dualEquivOfCLE eC '' Δ₂) G₁ = dualEquivOfCLE eC '' primalFace Δ₂ (eC '' G₁) := by
  ext x₁; simp only [mem_primalFace, mem_image]
  constructor
  · rintro ⟨⟨x₂, hx₂, rfl⟩, hf⟩
    exact ⟨x₂, ⟨hx₂, by rintro _ ⟨y₁, hy₁, rfl⟩; exact hf y₁ hy₁⟩, rfl⟩
  · rintro ⟨x₂, ⟨hx₂, hf⟩, rfl⟩
    exact ⟨⟨x₂, hx₂, rfl⟩, fun y₁ hy₁ ↦ hf (eC y₁) ⟨y₁, hy₁, rfl⟩⟩

private theorem dualFace_image_dualEquivOfCLE (eC : V₁ ≃L[ℝ] V₂)
    (Δ₂ : Set (StrongDual ℝ V₂)) (F₂ : Set (StrongDual ℝ V₂)) :
    eC '' dualFace (dualPolar (dualEquivOfCLE eC '' Δ₂)) (dualEquivOfCLE eC '' F₂) =
      dualFace (dualPolar Δ₂) F₂ := by
  ext y₂; simp only [mem_image, mem_dualFace]
  refine ⟨fun ⟨y₁, ⟨hy₁, hf⟩, hy⟩ ↦ ⟨hy ▸ (image_dualPolar_dualEquivOfCLE eC Δ₂ ▸ ⟨y₁, hy₁, rfl⟩),
      fun x₂ hx₂ ↦ hy ▸ hf (dualEquivOfCLE eC x₂) ⟨x₂, hx₂, rfl⟩⟩,
    fun ⟨hy₂, hf⟩ ↦ ⟨eC.symm y₂, ⟨?_, ?_⟩, eC.apply_symm_apply y₂⟩⟩
  · rw [← image_dualPolar_dualEquivOfCLE eC Δ₂] at hy₂
    obtain ⟨y₁, hy₁, h⟩ := hy₂; simpa [← h] using hy₁
  · rintro _ ⟨x₂, hx₂, rfl⟩
    change x₂ (eC (eC.symm y₂)) = -1; rw [eC.apply_symm_apply]; exact hf x₂ hx₂

private theorem pullback_set_eq_image_dualEquivOfCLE [FiniteDimensional ℝ V₁]
    (e : V₁ ≃ₗ[ℝ] V₂) (Δ₂ : Set (StrongDual ℝ V₂)) :
    {x₁ : StrongDual ℝ V₁ | ∃ x₂ ∈ Δ₂, ∀ v₁ : V₁, x₁ v₁ = x₂ (e v₁)} =
      dualEquivOfCLE e.toContinuousLinearEquiv '' Δ₂ := by
  ext x₁; simp only [mem_ofPred_eq, mem_image]
  exact ⟨fun ⟨x₂, hx₂, h⟩ ↦ ⟨x₂, hx₂, by ext v₁; exact (h v₁).symm⟩,
    fun ⟨x₂, hx₂, h⟩ ↦ ⟨x₂, hx₂, fun v₁ ↦ by rw [← h]; rfl⟩⟩

private theorem tsum_primalFace_congr {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂}
    (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂) (f : N₁ ≃+ N₂)
    (e : V₁ ≃ₗ[ℝ] V₂) (hfe : ∀ n, e (i₁ n) = i₂ (f n)) (Δ₂ : Set (StrongDual ℝ V₂)) (k : ℕ) :
    let _ := hi₁.finiteDimensional; let _ := hi₂.finiteDimensional
    let eDual := dualEquivOfCLE e.toContinuousLinearEquiv
    (∑' Θ : {G : Set V₂ //
        IsExposed ℝ (dualPolar Δ₂) G ∧ G.Nonempty ∧ affineDim G + k = latticeRank i₂},
        (interiorLatticePointCount i₂ Θ.val : ℤ) *
          (interiorLatticePointCount (dualCharacter hi₂) (primalFace Δ₂ Θ.val) : ℤ)) =
      ∑' Θ : {G : Set V₁ //
          IsExposed ℝ (dualPolar (eDual '' Δ₂)) G ∧ G.Nonempty ∧
            affineDim G + k = latticeRank i₁},
        (interiorLatticePointCount i₁ Θ.val : ℤ) *
          (interiorLatticePointCount (dualCharacter hi₁)
            (primalFace (eDual '' Δ₂) Θ.val) : ℤ) := by
  let _ := hi₁.finiteDimensional; let _ := hi₂.finiteDimensional
  let eC : V₁ ≃L[ℝ] V₂ := e.toContinuousLinearEquiv
  have hinter := dualEquivOfCLE_dualCharacter hi₁ hi₂ f eC hfe
  have hrank : latticeRank i₁ = latticeRank i₂ := by
    rw [latticeRank_def, latticeRank_def, hi₁.finrank_eq, hi₂.finrank_eq, e.finrank_eq]
  rw [← (exposedFaceEquivOfCLE eC (image_dualPolar_dualEquivOfCLE eC Δ₂) hrank k).tsum_eq]
  refine tsum_congr fun Θ ↦ ?_
  have h1 : interiorLatticePointCount i₂ (eC '' Θ.val) = interiorLatticePointCount i₁ Θ.val :=
    interiorLatticePointCount_congr hi₁ hi₂ f e hfe Θ.val
  have h2 : interiorLatticePointCount (dualCharacter hi₁)
        (primalFace (dualEquivOfCLE eC '' Δ₂) Θ.val) =
      interiorLatticePointCount (dualCharacter hi₂) (primalFace Δ₂ (eC '' Θ.val)) := by
    rw [primalFace_image_dualEquivOfCLE eC Δ₂ Θ.val]
    exact interiorLatticePointCount_congr (isIntegralLattice_dualCharacter hi₂)
      (isIntegralLattice_dualCharacter hi₁) (dualCharEquiv f)
      (dualEquivOfCLE eC).toLinearEquiv hinter _
  change (interiorLatticePointCount i₂ (eC '' Θ.val) : ℤ) *
      (interiorLatticePointCount (dualCharacter hi₂) (primalFace Δ₂ (eC '' Θ.val)) : ℤ) = _
  rw [h1, h2]

/-- **Lattice-Equivalence Invariance of `batyrevH11`**: `batyrevH11` is invariant under any
integral lattice isomorphism `(f : N₁ ≃+ N₂, e : V₁ ≃ₗ[ℝ] V₂)`. -/
theorem batyrevH11_congr {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂}
    (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂) (f : N₁ ≃+ N₂)
    (e : V₁ ≃ₗ[ℝ] V₂) (hfe : ∀ n, e (i₁ n) = i₂ (f n)) (Δ₂ : Set (StrongDual ℝ V₂)) :
    batyrevH11 hi₂ Δ₂ =
      batyrevH11 hi₁ {x₁ : StrongDual ℝ V₁ | ∃ x₂ ∈ Δ₂, ∀ v₁ : V₁, x₁ v₁ = x₂ (e v₁)} := by
  let _ := hi₁.finiteDimensional; let _ := hi₂.finiteDimensional
  let eC : V₁ ≃L[ℝ] V₂ := e.toContinuousLinearEquiv
  rw [pullback_set_eq_image_dualEquivOfCLE e Δ₂]
  have hrank : latticeRank i₁ = latticeRank i₂ := by
    rw [latticeRank_def, latticeRank_def, hi₁.finrank_eq, hi₂.finrank_eq, e.finrank_eq]
  have hpol := image_dualPolar_dualEquivOfCLE eC Δ₂
  have hcount : latticePointCount i₂ (dualPolar Δ₂) =
      latticePointCount i₁ (dualPolar (dualEquivOfCLE eC '' Δ₂)) := by
    rw [← hpol]; exact latticePointCount_congr f e hfe _
  dsimp only [batyrevH11]
  rw [← (exposedFaceEquivOfCLE eC hpol hrank 1).tsum_eq,
    tsum_primalFace_congr hi₁ hi₂ f e hfe Δ₂ 2, hcount,
    show (latticeRank i₂ : ℤ) = (latticeRank i₁ : ℤ) from congrArg Nat.cast hrank.symm]
  congr 1; congr 1
  exact tsum_congr fun Γ ↦
    congrArg Nat.cast (interiorLatticePointCount_congr hi₁ hi₂ f e hfe Γ.val)

/-- **Lattice-Equivalence Invariance of `batyrevHDual1`**: `batyrevHDual1` is invariant under any
integral lattice isomorphism `(f : N₁ ≃+ N₂, e : V₁ ≃ₗ[ℝ] V₂)`. -/
theorem batyrevHDual1_congr {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂}
    (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂) (f : N₁ ≃+ N₂)
    (e : V₁ ≃ₗ[ℝ] V₂) (hfe : ∀ n, e (i₁ n) = i₂ (f n)) (Δ₂ : Set (StrongDual ℝ V₂)) :
    batyrevHDual1 hi₂ Δ₂ =
      batyrevHDual1 hi₁ {x₁ : StrongDual ℝ V₁ | ∃ x₂ ∈ Δ₂, ∀ v₁ : V₁, x₁ v₁ = x₂ (e v₁)} := by
  let _ := hi₁.finiteDimensional; let _ := hi₂.finiteDimensional
  let eC : V₁ ≃L[ℝ] V₂ := e.toContinuousLinearEquiv
  let eDual := dualEquivOfCLE eC
  have hinter := dualEquivOfCLE_dualCharacter hi₁ hi₂ f eC hfe
  rw [pullback_set_eq_image_dualEquivOfCLE e Δ₂]
  have hrank : latticeRank i₂ = latticeRank i₁ := by
    rw [latticeRank_def, latticeRank_def, hi₁.finrank_eq, hi₂.finrank_eq, e.finrank_eq]
  have hcount : latticePointCount (dualCharacter hi₁) (eDual '' Δ₂) =
      latticePointCount (dualCharacter hi₂) Δ₂ :=
    latticePointCount_congr (dualCharEquiv f) eDual.toLinearEquiv hinter Δ₂
  dsimp only [batyrevHDual1]
  rw [← (exposedFaceEquivOfCLE eDual rfl hrank 1).tsum_eq,
    ← (exposedFaceEquivOfCLE eDual rfl hrank 2).tsum_eq, hcount,
    show (latticeRank i₂ : ℤ) = (latticeRank i₁ : ℤ) from congrArg Nat.cast hrank]
  congr 1
  · congr 1
    exact tsum_congr fun F ↦
      (congrArg Nat.cast (interiorLatticePointCount_congr (isIntegralLattice_dualCharacter hi₂)
        (isIntegralLattice_dualCharacter hi₁)
        (dualCharEquiv f) eDual.toLinearEquiv hinter F.val)).symm
  refine tsum_congr fun E ↦ ?_
  have h1 : interiorLatticePointCount (dualCharacter hi₁) (eDual '' E.val) =
      interiorLatticePointCount (dualCharacter hi₂) E.val :=
    interiorLatticePointCount_congr (isIntegralLattice_dualCharacter hi₂)
      (isIntegralLattice_dualCharacter hi₁) (dualCharEquiv f) eDual.toLinearEquiv hinter E.val
  have h2 : interiorLatticePointCount i₂ (dualFace (dualPolar Δ₂) E.val) =
      interiorLatticePointCount i₁ (dualFace (dualPolar (eDual '' Δ₂)) (eDual '' E.val)) := by
    rw [← dualFace_image_dualEquivOfCLE eC Δ₂ E.val]
    exact interiorLatticePointCount_congr hi₁ hi₂ f e hfe _
  change _ = (interiorLatticePointCount (dualCharacter hi₁) (eDual '' E.val) : ℤ) *
      (interiorLatticePointCount i₁ (dualFace (dualPolar (eDual '' Δ₂)) (eDual '' E.val)) : ℤ)
  rw [h1, h2]

end LatticeCongr

/-! ### 3. Calabi–Yau four-fold (`d = 5`) stringy Hodge invariants -/

section BatyrevFourfold

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}

/-- **Batyrev–Dais Stringy Hodge Invariant $h^{1, 2}(Z_\Delta)$ for Calabi–Yau Four-Folds**:
`h^{1, 2}(Z_Δ) = ∑_{codim Θ = 3} ℓ*(Θ) · ℓ*(Θ*)`. -/
noncomputable def batyrevH12Fourfold (hi : IsIntegralLattice i) (Δ : Set (StrongDual ℝ V)) : ℤ :=
  ∑' Θ : {G : Set V //
      IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 3 = latticeRank i},
    (interiorLatticePointCount i Θ.val : ℤ) *
      (interiorLatticePointCount (dualCharacter hi) (primalFace Δ Θ.val) : ℤ)

/-- Definitional unfolding of `batyrevH12Fourfold`. -/
theorem batyrevH12Fourfold_def (hi : IsIntegralLattice i) (Δ : Set (StrongDual ℝ V)) :
    batyrevH12Fourfold hi Δ =
      ∑' Θ : {G : Set V //
          IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 3 = latticeRank i},
        (interiorLatticePointCount i Θ.val : ℤ) *
          (interiorLatticePointCount (dualCharacter hi) (primalFace Δ Θ.val) : ℤ) := rfl

/-- Finite-sum form of `batyrevH12Fourfold` for any reflexive polytope `Δ`. -/
theorem batyrevH12Fourfold_eq_sum (hi : IsIntegralLattice i) {Δ : Set (StrongDual ℝ V)}
    (hΔ : IsReflexivePolytope hi Δ) :
    ∃ (codim3 : Finset {G : Set V //
        IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 3 = latticeRank i}),
      (∀ Θ, Θ ∈ codim3) ∧
      batyrevH12Fourfold hi Δ =
        ∑ Θ ∈ codim3,
          (interiorLatticePointCount i Θ.val : ℤ) *
            (interiorLatticePointCount (dualCharacter hi) (primalFace Δ Θ.val) : ℤ) := by
  obtain ⟨S, hS⟩ := hΔ.isLatticePolytope_dualPolar
  let _ := fintypeExposedSub (hS ▸ finite_isExposed_latticePolytope i S) (latticeRank i) 3
  refine ⟨Finset.univ, fun _ ↦ Finset.mem_univ _, ?_⟩
  rw [batyrevH12Fourfold_def, tsum_eq_sum (fun _ h ↦ absurd (Finset.mem_univ _) h)]

/-- **Polar Mirror Invariance of $h^{1, 2}$ in Rank $5$**: passing to the canonical polar
`Δ° = inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ` leaves `batyrevH12Fourfold` invariant. -/
theorem batyrevH12Fourfold_polar (hi : IsIntegralLattice i) {Δ : Set (StrongDual ℝ V)}
    (hΔ : IsReflexivePolytope hi Δ) (hd : latticeRank i = 5) :
    batyrevH12Fourfold (isIntegralLattice_dualCharacter hi)
      (let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ) =
      batyrevH12Fourfold hi Δ := by
  let _ := hi.finiteDimensional; let hi' := isIntegralLattice_dualCharacter hi
  let hi'' := isIntegralLattice_dualCharacter hi'; let eB := inclusionInDoubleDualEquiv ℝ V
  let e : V ≃ₗ[ℝ] StrongDual ℝ (StrongDual ℝ V) := eB.toLinearEquiv
  let Δ' : Set (StrongDual ℝ (StrongDual ℝ V)) := eB '' dualPolar Δ
  have hpol' : dualPolar Δ' = Δ := dualPolar_inclusionInDoubleDualEquiv_image hi hΔ
  have hrank : latticeRank (dualCharacter hi) = latticeRank i := latticeRank_dualCharacter hi
  have hΔ_dim : affineDim Δ = 5 := by rw [hΔ.affineDim_eq, hd]
  have hP_dim : affineDim (dualPolar Δ) = 5 := by rw [hΔ.polar.affineDim_eq, hd]
  let faceBijection :
      {G : Set V // IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 3 = latticeRank i} ≃
      {F : Set (StrongDual ℝ V) // IsExposed ℝ (dualPolar Δ') F ∧ F.Nonempty ∧
          affineDim F + 3 = latticeRank (dualCharacter hi)} :=
    { toFun := fun G ↦
        let F := primalFace Δ G.val
        have hF_exp : IsExposed ℝ Δ F := isExposed_primalFace hΔ G.property.1
        have hF_ne : F.Nonempty := by
          by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
          have hG_eq : G.val = dualPolar Δ := by
            rw [← dualFace_primalFace hΔ G.property.1]; change dualFace (dualPolar Δ) F = _
            rw [hemp, dualFace_empty]
          have := G.property.2.2; rw [hG_eq, hP_dim, hd] at this; omega
        have hF_prop : F ≠ Δ := fun hEq ↦ by
          obtain ⟨y, hy⟩ := G.property.2.1
          have hy' : y ∈ dualFace (dualPolar Δ) F := (dualFace_primalFace hΔ G.property.1).symm ▸ hy
          have := hy'.2 0 (hEq ▸ hΔ.zero_mem); simp at this
        have hdim := (affineDim_add_affineDim_dualFace_add_one hΔ hF_exp hF_ne hF_prop).2.2
        have hdual_eq : dualFace (dualPolar Δ) F = G.val := dualFace_primalFace hΔ G.property.1
        ⟨F, hpol'.symm ▸ hF_exp, hF_ne, by
          rw [hdual_eq] at hdim; have := G.property.2.2; rw [hrank]; omega⟩
      invFun := fun F ↦
        have hF_exp : IsExposed ℝ Δ F.val := hpol' ▸ F.property.1
        have hF_prop : F.val ≠ Δ := fun hEq ↦ by
          have := F.property.2.2; rw [hEq, hΔ_dim, hrank, hd] at this; omega
        have hdual := affineDim_add_affineDim_dualFace_add_one hΔ hF_exp F.property.2.1 hF_prop
        ⟨dualFace (dualPolar Δ) F.val, isExposed_dualFace hΔ hF_exp, hdual.1, by
          have := F.property.2.2; have := hdual.2.2; omega⟩
      left_inv := fun G ↦ Subtype.ext (dualFace_primalFace hΔ G.property.1)
      right_inv := fun F ↦ Subtype.ext (primalFace_dualFace hΔ (hpol' ▸ F.property.1)) }
  rw [batyrevH12Fourfold_def, batyrevH12Fourfold_def, ← faceBijection.tsum_eq]
  refine tsum_congr fun G ↦ ?_
  have hdual_img : primalFace Δ' (primalFace Δ G.val) = e '' G.val := by
    have h1 : primalFace Δ' (primalFace Δ G.val) =
        e '' dualFace (dualPolar Δ) (primalFace Δ G.val) := by
      ext f; simp only [Δ', e, mem_primalFace, mem_image, mem_dualFace,
        ContinuousLinearEquiv.coe_toLinearEquiv]
      exact ⟨fun ⟨⟨y, hp, hf⟩, h⟩ ↦ ⟨y, ⟨hp, fun x hx ↦ by simpa [← hf, eB] using h x hx⟩, hf⟩,
        fun ⟨y, ⟨hp, h⟩, hf⟩ ↦ ⟨⟨y, hp, hf⟩, fun x hx ↦ by simpa [← hf, eB] using h x hx⟩⟩
    rw [h1, dualFace_primalFace hΔ G.property.1]
  change (interiorLatticePointCount (dualCharacter hi) (primalFace Δ G.val) : ℤ) *
      (interiorLatticePointCount (dualCharacter hi') (primalFace Δ' (primalFace Δ G.val)) : ℤ) = _
  rw [hdual_img, interiorLatticePointCount_congr hi hi'' (evalEquivInt hi) e
    (inclusionInDoubleDualEquiv_comp_lattice hi) G.val, mul_comm]

/-- **Batyrev–Dais Stringy Hodge Invariant $h^{2, 2}(Z_\Delta)$** for Calabi–Yau four-folds:
`44 + 4 h^{1, 1} - 2 h^{1, 2} + 4 h^{3, 1}`. -/
noncomputable def batyrevH22Fourfold (hi : IsIntegralLattice i) (Δ : Set (StrongDual ℝ V)) : ℤ :=
  44 + 4 * batyrevH11 hi Δ - 2 * batyrevH12Fourfold hi Δ + 4 * batyrevHDual1 hi Δ

/-- Definitional unfolding of `batyrevH22Fourfold`. -/
theorem batyrevH22Fourfold_def (hi : IsIntegralLattice i) (Δ : Set (StrongDual ℝ V)) :
    batyrevH22Fourfold hi Δ =
      44 + 4 * batyrevH11 hi Δ - 2 * batyrevH12Fourfold hi Δ + 4 * batyrevHDual1 hi Δ := rfl

/-- **Polar Mirror Invariance of $h^{2, 2}$ in Rank $5$**. -/
theorem batyrevH22Fourfold_polar (hi : IsIntegralLattice i) {Δ : Set (StrongDual ℝ V)}
    (hΔ : IsReflexivePolytope hi Δ) (hd : latticeRank i = 5) :
    batyrevH22Fourfold (isIntegralLattice_dualCharacter hi)
      (let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ) =
      batyrevH22Fourfold hi Δ := by
  rw [batyrevH22Fourfold_def, batyrevH22Fourfold_def,
    batyrevH11_polar hi hΔ, batyrevH12Fourfold_polar hi hΔ hd, batyrevHDual1_polar hi hΔ]; ring

/-- **Stringy Topological Euler Characteristic $\chi(Z_\Delta)$** for Calabi–Yau four-folds:
`48 + 6 h^{1, 1} - 6 h^{1, 2} + 6 h^{3, 1}`. -/
noncomputable def batyrevEulerFourfold (hi : IsIntegralLattice i)
    (Δ : Set (StrongDual ℝ V)) : ℤ :=
  48 + 6 * batyrevH11 hi Δ - 6 * batyrevH12Fourfold hi Δ + 6 * batyrevHDual1 hi Δ

/-- Definitional unfolding of `batyrevEulerFourfold`. -/
theorem batyrevEulerFourfold_def (hi : IsIntegralLattice i) (Δ : Set (StrongDual ℝ V)) :
    batyrevEulerFourfold hi Δ =
      48 + 6 * batyrevH11 hi Δ - 6 * batyrevH12Fourfold hi Δ + 6 * batyrevHDual1 hi Δ := rfl

/-- **Polar Mirror Invariance of $\chi$ in Rank $5$**. -/
theorem batyrevEulerFourfold_polar (hi : IsIntegralLattice i) {Δ : Set (StrongDual ℝ V)}
    (hΔ : IsReflexivePolytope hi Δ) (hd : latticeRank i = 5) :
    batyrevEulerFourfold (isIntegralLattice_dualCharacter hi)
      (let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ) =
      batyrevEulerFourfold hi Δ := by
  rw [batyrevEulerFourfold_def, batyrevEulerFourfold_def,
    batyrevH11_polar hi hΔ, batyrevH12Fourfold_polar hi hΔ hd, batyrevHDual1_polar hi hΔ]; ring

end BatyrevFourfold

section BatyrevFourfoldCongr

variable {N₁ V₁ N₂ V₂ : Type*} [AddCommGroup N₁] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [AddCommGroup N₂] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]

/-- Lattice-equivalence invariance of `batyrevH12Fourfold`. -/
theorem batyrevH12Fourfold_congr {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂}
    (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂) (f : N₁ ≃+ N₂)
    (e : V₁ ≃ₗ[ℝ] V₂) (hfe : ∀ n, e (i₁ n) = i₂ (f n)) (Δ₂ : Set (StrongDual ℝ V₂)) :
    batyrevH12Fourfold hi₂ Δ₂ =
      batyrevH12Fourfold hi₁
        {x₁ : StrongDual ℝ V₁ | ∃ x₂ ∈ Δ₂, ∀ v₁ : V₁, x₁ v₁ = x₂ (e v₁)} := by
  let _ := hi₁.finiteDimensional; let _ := hi₂.finiteDimensional
  rw [pullback_set_eq_image_dualEquivOfCLE e Δ₂, batyrevH12Fourfold_def, batyrevH12Fourfold_def]
  exact tsum_primalFace_congr hi₁ hi₂ f e hfe Δ₂ 3

/-- Lattice-equivalence invariance of `batyrevH22Fourfold`. -/
theorem batyrevH22Fourfold_congr {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂}
    (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂) (f : N₁ ≃+ N₂)
    (e : V₁ ≃ₗ[ℝ] V₂) (hfe : ∀ n, e (i₁ n) = i₂ (f n)) (Δ₂ : Set (StrongDual ℝ V₂)) :
    batyrevH22Fourfold hi₂ Δ₂ =
      batyrevH22Fourfold hi₁
        {x₁ : StrongDual ℝ V₁ | ∃ x₂ ∈ Δ₂, ∀ v₁ : V₁, x₁ v₁ = x₂ (e v₁)} := by
  rw [batyrevH22Fourfold_def, batyrevH22Fourfold_def, batyrevH11_congr hi₁ hi₂ f e hfe Δ₂,
    batyrevH12Fourfold_congr hi₁ hi₂ f e hfe Δ₂, batyrevHDual1_congr hi₁ hi₂ f e hfe Δ₂]

/-- Lattice-equivalence invariance of `batyrevEulerFourfold`. -/
theorem batyrevEulerFourfold_congr {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂}
    (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂) (f : N₁ ≃+ N₂)
    (e : V₁ ≃ₗ[ℝ] V₂) (hfe : ∀ n, e (i₁ n) = i₂ (f n)) (Δ₂ : Set (StrongDual ℝ V₂)) :
    batyrevEulerFourfold hi₂ Δ₂ =
      batyrevEulerFourfold hi₁
        {x₁ : StrongDual ℝ V₁ | ∃ x₂ ∈ Δ₂, ∀ v₁ : V₁, x₁ v₁ = x₂ (e v₁)} := by
  rw [batyrevEulerFourfold_def, batyrevEulerFourfold_def, batyrevH11_congr hi₁ hi₂ f e hfe Δ₂,
    batyrevH12Fourfold_congr hi₁ hi₂ f e hfe Δ₂, batyrevHDual1_congr hi₁ hi₂ f e hfe Δ₂]

end BatyrevFourfoldCongr

/-! ### 4. Lattice-equivalence classes of reflexive polytopes -/

section ReflexivePolytopeEquiv

variable {N₁ V₁ N₂ V₂ N₃ V₃ : Type*} [AddCommGroup N₁] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [AddCommGroup N₂] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [AddCommGroup N₃]
  [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]

/-- **Integral Lattice Equivalence of Dual-Space Polytopes**: `Δ₁ ⊆ StrongDual ℝ V₁` and
`Δ₂ ⊆ StrongDual ℝ V₂` are lattice-equivalent if a compatible `(f : N₁ ≃+ N₂, e : V₁ ≃ₗ[ℝ] V₂)`
pulls back `Δ₂` to `Δ₁`. -/
def IsLatticeEquivReflexive (i₁ : N₁ →+ V₁) (Δ₁ : Set (StrongDual ℝ V₁))
    (i₂ : N₂ →+ V₂) (Δ₂ : Set (StrongDual ℝ V₂)) : Prop :=
  ∃ (f : N₁ ≃+ N₂) (e : V₁ ≃ₗ[ℝ] V₂),
    (∀ n, e (i₁ n) = i₂ (f n)) ∧
      Δ₁ = {x₁ : StrongDual ℝ V₁ | ∃ x₂ ∈ Δ₂, ∀ v₁ : V₁, x₁ v₁ = x₂ (e v₁)}

/-- Definitional unfolding of `IsLatticeEquivReflexive`. -/
theorem isLatticeEquivReflexive_def (i₁ : N₁ →+ V₁) (Δ₁ : Set (StrongDual ℝ V₁))
    (i₂ : N₂ →+ V₂) (Δ₂ : Set (StrongDual ℝ V₂)) :
    IsLatticeEquivReflexive i₁ Δ₁ i₂ Δ₂ =
      (∃ (f : N₁ ≃+ N₂) (e : V₁ ≃ₗ[ℝ] V₂),
        (∀ n, e (i₁ n) = i₂ (f n)) ∧
          Δ₁ = {x₁ : StrongDual ℝ V₁ | ∃ x₂ ∈ Δ₂, ∀ v₁ : V₁, x₁ v₁ = x₂ (e v₁)}) := rfl

/-- Equivalence characterization of `IsLatticeEquivReflexive`. -/
theorem isLatticeEquivReflexive_iff (i₁ : N₁ →+ V₁) (Δ₁ : Set (StrongDual ℝ V₁))
    (i₂ : N₂ →+ V₂) (Δ₂ : Set (StrongDual ℝ V₂)) :
    IsLatticeEquivReflexive i₁ Δ₁ i₂ Δ₂ ↔
      ∃ (f : N₁ ≃+ N₂) (e : V₁ ≃ₗ[ℝ] V₂),
        (∀ n, e (i₁ n) = i₂ (f n)) ∧
          Δ₁ = {x₁ : StrongDual ℝ V₁ | ∃ x₂ ∈ Δ₂, ∀ v₁ : V₁, x₁ v₁ = x₂ (e v₁)} := Iff.rfl

/-- Reflexivity of `IsLatticeEquivReflexive`. -/
@[simp]
theorem IsLatticeEquivReflexive.refl (i₁ : N₁ →+ V₁) (Δ₁ : Set (StrongDual ℝ V₁)) :
    IsLatticeEquivReflexive i₁ Δ₁ i₁ Δ₁ := by
  refine ⟨AddEquiv.refl N₁, LinearEquiv.refl ℝ V₁, fun _ ↦ rfl, ?_⟩
  ext x; simp only [mem_ofPred_eq, LinearEquiv.refl_apply]
  exact ⟨fun hx ↦ ⟨x, hx, fun _ ↦ rfl⟩, fun ⟨x', hx', h⟩ ↦ (ContinuousLinearMap.ext h) ▸ hx'⟩

/-- Symmetry of `IsLatticeEquivReflexive` in finite dimension. -/
theorem IsLatticeEquivReflexive.symm [FiniteDimensional ℝ V₁]
    {i₁ : N₁ →+ V₁} {Δ₁ : Set (StrongDual ℝ V₁)} {i₂ : N₂ →+ V₂} {Δ₂ : Set (StrongDual ℝ V₂)}
    (h : IsLatticeEquivReflexive i₁ Δ₁ i₂ Δ₂) :
    IsLatticeEquivReflexive i₂ Δ₂ i₁ Δ₁ := by
  obtain ⟨f, e, hfe, hΔ⟩ := h
  refine ⟨f.symm, e.symm,
    fun n₂ ↦ e.injective (by rw [e.apply_symm_apply, hfe, f.apply_symm_apply]), ?_⟩
  ext x₂; simp only [mem_ofPred_eq]
  refine ⟨fun hx₂ ↦ ⟨⟨x₂.toLinearMap.comp e.toLinearMap,
      x₂.continuous.comp e.toLinearMap.continuous_of_finiteDimensional⟩,
      hΔ ▸ ⟨x₂, hx₂, fun _ ↦ rfl⟩, fun v₂ ↦ by
        change x₂ v₂ = x₂ (e (e.symm v₂)); rw [e.apply_symm_apply]⟩,
    fun ⟨x₁, hx₁, hx⟩ ↦ ?_⟩
  rw [hΔ] at hx₁; obtain ⟨x₂', hx₂', hx'⟩ := hx₁
  rwa [show x₂ = x₂' from ContinuousLinearMap.ext fun v₂ ↦ by rw [hx, hx', e.apply_symm_apply]]

/-- Transitivity of `IsLatticeEquivReflexive` in finite dimension. -/
theorem IsLatticeEquivReflexive.trans [FiniteDimensional ℝ V₂]
    {i₁ : N₁ →+ V₁} {Δ₁ : Set (StrongDual ℝ V₁)} {i₂ : N₂ →+ V₂} {Δ₂ : Set (StrongDual ℝ V₂)}
    {i₃ : N₃ →+ V₃} {Δ₃ : Set (StrongDual ℝ V₃)}
    (h₁₂ : IsLatticeEquivReflexive i₁ Δ₁ i₂ Δ₂) (h₂₃ : IsLatticeEquivReflexive i₂ Δ₂ i₃ Δ₃) :
    IsLatticeEquivReflexive i₁ Δ₁ i₃ Δ₃ := by
  obtain ⟨f₁, e₁, hfe₁, hΔ₁⟩ := h₁₂; obtain ⟨f₂, e₂, hfe₂, hΔ₂⟩ := h₂₃
  refine ⟨f₁.trans f₂, e₁.trans e₂, fun n₁ ↦ by
    change e₂ (e₁ (i₁ n₁)) = i₃ (f₂ (f₁ n₁)); rw [hfe₁, hfe₂], ?_⟩
  ext x₁; simp only [mem_ofPred_eq, LinearEquiv.trans_apply]
  refine ⟨fun hx₁ ↦ ?_, fun ⟨x₃, hx₃, hx13⟩ ↦ hΔ₁ ▸
    ⟨⟨x₃.toLinearMap.comp e₂.toLinearMap,
      x₃.continuous.comp e₂.toLinearMap.continuous_of_finiteDimensional⟩,
      hΔ₂ ▸ ⟨x₃, hx₃, fun _ ↦ rfl⟩, hx13⟩⟩
  rw [hΔ₁] at hx₁; obtain ⟨x₂, hx₂, hx12⟩ := hx₁
  rw [hΔ₂] at hx₂; obtain ⟨x₃, hx₃, hx23⟩ := hx₂
  exact ⟨x₃, hx₃, fun v₁ ↦ (hx12 v₁).trans (hx23 (e₁ v₁))⟩

end ReflexivePolytopeEquiv

section ReflexivePolytopeQuotient

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}

/-- The setoid of reflexive lattice polytopes for `(N, V, i)` under unimodular isomorphism. -/
def reflexivePolytopeSetoid (hi : IsIntegralLattice i) :
    Setoid {Δ : Set (StrongDual ℝ V) // IsReflexivePolytope hi Δ} where
  r Δ₁ Δ₂ := IsLatticeEquivReflexive i Δ₁.val i Δ₂.val
  iseqv := let _ := hi.finiteDimensional
    ⟨fun Δ ↦ IsLatticeEquivReflexive.refl i Δ.val, fun h ↦ h.symm, fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃⟩

/-- Unimodular lattice-equivalence classes of reflexive lattice polytopes for `(N, V, i)`. -/
def ReflexivePolytopeClass (hi : IsIntegralLattice i) : Type _ :=
  Quotient (reflexivePolytopeSetoid hi)

/-- The well-defined Batyrev Hodge number `h^{1, 1}` on `ReflexivePolytopeClass`. -/
noncomputable def batyrevH11Class (hi : IsIntegralLattice i) : ReflexivePolytopeClass hi → ℤ :=
  Quotient.lift (fun Δ ↦ batyrevH11 hi Δ.val) fun _ _ ⟨f, e, hfe, hΔ⟩ ↦
    (hΔ ▸ (batyrevH11_congr hi hi f e hfe _)).symm

/-- Evaluation of `batyrevH11Class` on the class of a concrete reflexive polytope. -/
@[simp]
theorem batyrevH11Class_mk (hi : IsIntegralLattice i)
    (Δ : {Δ : Set (StrongDual ℝ V) // IsReflexivePolytope hi Δ}) :
    batyrevH11Class hi (Quotient.mk (reflexivePolytopeSetoid hi) Δ) = batyrevH11 hi Δ.val := rfl

/-- The well-defined mirror Batyrev Hodge number `h^{d-2, 1}` on `ReflexivePolytopeClass`. -/
noncomputable def batyrevHDual1Class (hi : IsIntegralLattice i) : ReflexivePolytopeClass hi → ℤ :=
  Quotient.lift (fun Δ ↦ batyrevHDual1 hi Δ.val) fun _ _ ⟨f, e, hfe, hΔ⟩ ↦
    (hΔ ▸ (batyrevHDual1_congr hi hi f e hfe _)).symm

/-- Evaluation of `batyrevHDual1Class` on the class of a concrete reflexive polytope. -/
@[simp]
theorem batyrevHDual1Class_mk (hi : IsIntegralLattice i)
    (Δ : {Δ : Set (StrongDual ℝ V) // IsReflexivePolytope hi Δ}) :
    batyrevHDual1Class hi (Quotient.mk (reflexivePolytopeSetoid hi) Δ) =
      batyrevHDual1 hi Δ.val := rfl

end ReflexivePolytopeQuotient

end Toric.BatyrevHodge

end

public section

open Set Filter Topology
open scoped Pointwise

namespace Toric.BatyrevHodge

open Toric.Duality
open TauCeti (inclusionInDoubleDualEquiv)
open TauCeti.Toric hiding dualFace mem_dualFace dualFace_empty primalFace mem_primalFace
  finite_isExposed_latticePolytope isExposed_dualFace isExposed_primalFace
  dualFace_primalFace primalFace_dualFace affineDim_add_affineDim_dualFace_add_one

section PolarClassAndConjecture

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}

private theorem isReflexivePolytope_inclusionInDoubleDualEquiv_dualPolar
    (hi : IsIntegralLattice i) {Δ : Set (StrongDual ℝ V)} (hΔ : IsReflexivePolytope hi Δ) :
    IsReflexivePolytope (isIntegralLattice_dualCharacter hi)
      (let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ) :=
  (isReflexivePolytope_inclusionInDoubleDualEquiv_iff hi (dualPolar Δ)).mpr hΔ.polar

private theorem isLatticeEquivReflexive_inclusionInDoubleDualEquiv_dualPolar
    (hi : IsIntegralLattice i) {Δ₁ Δ₂ : Set (StrongDual ℝ V)}
    (h : IsLatticeEquivReflexive i Δ₁ i Δ₂) :
    IsLatticeEquivReflexive (dualCharacter hi)
      (let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ₁)
      (dualCharacter hi)
      (let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ₂) := by
  let _ := hi.finiteDimensional; obtain ⟨f, e, hfe, hΔ⟩ := h
  let eB := inclusionInDoubleDualEquiv ℝ V
  let eDual : StrongDual ℝ V ≃ₗ[ℝ] StrongDual ℝ V :=
    { toFun := fun φ ↦ ⟨φ.toLinearMap.comp e.symm.toLinearMap,
        φ.continuous.comp e.symm.toLinearMap.continuous_of_finiteDimensional⟩
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp
      invFun := fun ψ ↦ ⟨ψ.toLinearMap.comp e.toLinearMap,
        ψ.continuous.comp e.toLinearMap.continuous_of_finiteDimensional⟩
      left_inv := fun φ ↦ by ext v; change φ (e.symm (e v)) = φ v; rw [e.symm_apply_apply]
      right_inv := fun ψ ↦ by ext v; change ψ (e (e.symm v)) = ψ v; rw [e.apply_symm_apply] }
  let fDual : (N →+ ℤ) ≃+ (N →+ ℤ) :=
    { toFun := fun m ↦ m.comp f.symm.toAddMonoidHom, invFun := fun m ↦ m.comp f.toAddMonoidHom
      left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp
      map_add' := fun _ _ ↦ by ext; simp }
  refine ⟨fDual, eDual, fun m ↦ ?_, ?_⟩
  · ext v; refine LinearMap.congr_fun (hi.isBaseChange.algHom_ext _ _ fun n ↦ ?_) v
    change (dualCharacter hi m) (e.symm (i n)) = (dualCharacter hi (fDual m)) (i n)
    rw [show e.symm (i n) = i (f.symm n) from
      e.injective (by rw [e.apply_symm_apply, hfe, f.apply_symm_apply]),
      dualCharacter_apply_lattice, dualCharacter_apply_lattice]; rfl
  · ext g; simp only [mem_image, mem_dualPolar, mem_ofPred_eq]
    refine ⟨fun ⟨y₁, hy₁, hg⟩ ↦ hg ▸ ⟨eB (e y₁), ⟨e y₁, fun x₂ hx₂ ↦ by
        simpa [eDual] using hy₁ (eDual.symm x₂) (hΔ ▸ ⟨x₂, hx₂, fun _ ↦ rfl⟩), rfl⟩,
        fun φ ↦ by
          simp only [eB, TauCeti.inclusionInDoubleDualEquiv_apply, NormedSpace.dual_def]
          change φ y₁ = φ (e.symm (e y₁)); rw [e.symm_apply_apply]⟩,
      fun ⟨_, ⟨y₂, hy₂, rfl⟩, hg⟩ ↦ ⟨e.symm y₂, fun x₁ hx₁ ↦ ?_, by
        ext φ; rw [hg φ]
        simp only [TauCeti.inclusionInDoubleDualEquiv_apply, NormedSpace.dual_def]; rfl⟩⟩
    rw [hΔ] at hx₁; obtain ⟨x₂, hx₂, hx12⟩ := hx₁
    rw [show x₁ (e.symm y₂) = x₂ y₂ by rw [hx12, e.apply_symm_apply]]; exact hy₂ x₂ hx₂

private theorem dualPolar_dualPolar_eq_symm_image (hi : IsIntegralLattice i)
    {Δ' : Set (StrongDual ℝ (StrongDual ℝ V))}
    (hΔ' : IsReflexivePolytope (isIntegralLattice_dualCharacter hi) Δ') :
    dualPolar (dualPolar Δ') =
      (let _ := hi.finiteDimensional; (inclusionInDoubleDualEquiv ℝ V).symm '' Δ') := by
  let _ := hi.finiteDimensional; let eB := inclusionInDoubleDualEquiv ℝ V
  have h1 : dualPolar (dualPolar Δ') = eB.symm '' primalPolar (dualPolar Δ') := by
    ext v; simp only [mem_dualPolar, mem_image, mem_primalPolar]
    exact ⟨fun hv ↦ ⟨eB v, fun φ hφ ↦ by simpa [eB] using hv φ hφ, eB.symm_apply_apply v⟩,
      fun ⟨g, hg, hv⟩ φ hφ ↦ by rw [← hv]; simpa [eB] using hg φ hφ⟩
  rwa [hΔ'.primalPolar_dualPolar] at h1

private theorem isReflexivePolytope_dualPolar_of_bidual (hi : IsIntegralLattice i)
    {Δ' : Set (StrongDual ℝ (StrongDual ℝ V))}
    (hΔ' : IsReflexivePolytope (isIntegralLattice_dualCharacter hi) Δ') :
    IsReflexivePolytope hi (dualPolar Δ') := by
  classical
  let _ := hi.finiteDimensional; let eB := inclusionInDoubleDualEquiv ℝ V
  refine ⟨hΔ'.isLatticePolytope_dualPolar, hΔ'.zero_mem_interior_dualPolar, ?_⟩
  rw [dualPolar_dualPolar_eq_symm_image hi hΔ']
  obtain ⟨S', hS'⟩ := hΔ'.isLatticePolytope
  refine ⟨S'.image (evalEquivInt hi).symm, ?_⟩
  rw [hS', latticePolytope_def, latticePolytope_def, Finset.coe_image, Set.image_image]
  let eSymm : StrongDual ℝ (StrongDual ℝ V) ≃ₗ[ℝ] V := eB.symm.toLinearEquiv
  change eSymm.toLinearMap '' _ = _; rw [eSymm.toLinearMap.image_convexHull, Set.image_image]
  congr 1; ext μ
  simp only [mem_image, LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv, eSymm]
  refine exists_congr fun m ↦ and_congr_right fun _ ↦ ?_
  have hcomp := inclusionInDoubleDualEquiv_comp_lattice hi ((evalEquivInt hi).symm m)
  rw [(evalEquivInt hi).apply_symm_apply] at hcomp
  exact ⟨fun h ↦ h ▸ eB.injective (by rw [eB.apply_symm_apply, hcomp]),
    fun h ↦ by rw [← h, ← hcomp, eB.symm_apply_apply]⟩

private theorem isLatticeEquivReflexive_of_polar_image_equiv (hi : IsIntegralLattice i)
    {Δ₁ Δ₂ : Set (StrongDual ℝ V)} (h₁ : IsReflexivePolytope hi Δ₁)
    (h₂ : IsReflexivePolytope hi Δ₂)
    (h : IsLatticeEquivReflexive (dualCharacter hi)
      (let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ₁)
      (dualCharacter hi)
      (let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ₂)) :
    IsLatticeEquivReflexive i Δ₁ i Δ₂ := by
  let _ := hi.finiteDimensional; let hi' := isIntegralLattice_dualCharacter hi
  let eB := inclusionInDoubleDualEquiv ℝ V
  obtain ⟨f', e', hfe', hΔ'⟩ := h
  let f : N ≃+ N :=
    { toFun := fun n ↦ (evalEquivInt hi).symm (((evalEquivInt hi) n).comp f'.symm.toAddMonoidHom)
      invFun := fun n ↦ (evalEquivInt hi).symm (((evalEquivInt hi) n).comp f'.toAddMonoidHom)
      left_inv := fun _ ↦ (evalEquivInt hi).injective (by ext; simp [evalEquivInt_apply])
      right_inv := fun _ ↦ (evalEquivInt hi).injective (by ext; simp [evalEquivInt_apply])
      map_add' := fun _ _ ↦ (evalEquivInt hi).injective (by ext; simp [evalEquivInt_apply]) }
  let e : V ≃ₗ[ℝ] V :=
    { toFun := fun v ↦ eB.symm
        ⟨(eB v).toLinearMap.comp e'.symm.toLinearMap,
          (eB v).continuous.comp e'.symm.toLinearMap.continuous_of_finiteDimensional⟩
      map_add' := fun _ _ ↦ eB.injective (by ext; simp)
      map_smul' := fun _ _ ↦ eB.injective (by ext; simp)
      invFun := fun v ↦ eB.symm
        ⟨(eB v).toLinearMap.comp e'.toLinearMap,
          (eB v).continuous.comp e'.toLinearMap.continuous_of_finiteDimensional⟩
      left_inv := fun v ↦ eB.injective <| by
        ext ψ; simp only [ContinuousLinearEquiv.apply_symm_apply]
        change (eB v) (e'.symm (e' ψ)) = _; rw [e'.symm_apply_apply]
      right_inv := fun v ↦ eB.injective <| by
        ext ψ; simp only [ContinuousLinearEquiv.apply_symm_apply]
        change (eB v) (e' (e'.symm ψ)) = _; rw [e'.apply_symm_apply] }
  have he_eval : ∀ (v : V) (ψ : StrongDual ℝ V), ψ (e v) = (e'.symm ψ) v := fun v ψ ↦ by
    have h1 : (eB (e v)) ψ = (e'.symm ψ) v := by simp [e, eB]
    simpa [eB] using h1
  refine ⟨f, e, fun n ↦ eB.injective <| by
    ext ψ; refine LinearMap.congr_fun (hi'.isBaseChange.algHom_ext _ _ fun m ↦ ?_) ψ
    change (eB (e (i n))) (dualCharacter hi m) = (eB (i (f n))) (dualCharacter hi m)
    have hm : e'.symm (dualCharacter hi m) = dualCharacter hi (f'.symm m) :=
      e'.injective (by rw [e'.apply_symm_apply, hfe', f'.apply_symm_apply])
    rw [show (eB (e (i n))) (dualCharacter hi m) = (e'.symm (dualCharacter hi m)) (i n) by
        simp [e, eB],
      hm, show (eB (i (f n))) (dualCharacter hi m) = (dualCharacter hi m) (i (f n)) by simp [eB],
      dualCharacter_apply_lattice, dualCharacter_apply_lattice]
    have hfn : evalEquivInt hi (f n) = ((evalEquivInt hi) n).comp f'.symm.toAddMonoidHom := by
      simp [f]
    simpa [evalEquivInt_apply] using (congrArg (fun μ : (N →+ ℤ) →+ ℤ ↦ μ m) hfn).symm, ?_⟩
  rw [← dualPolar_inclusionInDoubleDualEquiv_image hi h₁,
    ← dualPolar_inclusionInDoubleDualEquiv_image hi h₂]
  ext x₁; simp only [mem_dualPolar, mem_ofPred_eq]
  refine ⟨fun hx₁ ↦ ⟨e' x₁, fun g₂ hg₂ ↦ hx₁ ⟨g₂.toLinearMap.comp e'.toLinearMap,
      g₂.continuous.comp e'.toLinearMap.continuous_of_finiteDimensional⟩
      (hΔ' ▸ ⟨g₂, hg₂, fun _ ↦ rfl⟩),
      fun v₁ ↦ by rw [he_eval v₁ (e' x₁), e'.symm_apply_apply]⟩,
    fun ⟨x₂, hx₂, hx12⟩ g₁ hg₁ ↦ ?_⟩
  rw [hΔ'] at hg₁; obtain ⟨g₂, hg₂, hg12⟩ := hg₁
  have hx_eq : e' x₁ = x₂ := e'.symm.injective <| by
    rw [e'.symm_apply_apply]; ext v₁; exact (hx12 v₁).trans (he_eval v₁ x₂)
  rw [hg12 x₁, hx_eq]; exact hx₂ g₂ hg₂

/-- **Polar Mirror Involution on `ReflexivePolytopeClass`**: sending `[Δ]` to the class of its
polar `[inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ]` gives a bijection between unimodular
equivalence classes of reflexive polytopes in `(N, V, i)` and in
`(N →+ ℤ, StrongDual ℝ V, dualCharacter hi)`. -/
noncomputable def polarReflexivePolytopeClassEquiv (hi : IsIntegralLattice i) :
    ReflexivePolytopeClass hi ≃ ReflexivePolytopeClass (isIntegralLattice_dualCharacter hi) :=
  Equiv.ofBijective
    (Quotient.lift
      (fun Δ ↦ Quotient.mk (reflexivePolytopeSetoid (isIntegralLattice_dualCharacter hi))
        ⟨let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ.val,
          isReflexivePolytope_inclusionInDoubleDualEquiv_dualPolar hi Δ.property⟩)
      (fun _ _ h ↦ Quotient.sound
        (isLatticeEquivReflexive_inclusionInDoubleDualEquiv_dualPolar hi h)))
    ⟨Quotient.ind₂ fun Δ₁ Δ₂ h ↦ Quotient.sound <|
      isLatticeEquivReflexive_of_polar_image_equiv hi Δ₁.property Δ₂.property (Quotient.exact h),
     Quotient.ind fun Δ' ↦ by
      let _ := hi.finiteDimensional; let eB := inclusionInDoubleDualEquiv ℝ V
      refine ⟨Quotient.mk (reflexivePolytopeSetoid hi)
        ⟨dualPolar Δ'.val, isReflexivePolytope_dualPolar_of_bidual hi Δ'.property⟩,
        Quotient.sound ?_⟩
      have heq : eB '' dualPolar (dualPolar Δ'.val) = Δ'.val := by
        rw [dualPolar_dualPolar_eq_symm_image hi Δ'.property]; ext g; simp only [mem_image]
        exact ⟨fun ⟨_, ⟨g', hg', rfl⟩, h⟩ ↦ by rwa [← h, eB.apply_symm_apply],
          fun hg ↦ ⟨eB.symm g, ⟨g, hg, rfl⟩, eB.apply_symm_apply g⟩⟩
      change IsLatticeEquivReflexive (dualCharacter hi)
        (eB '' dualPolar (dualPolar Δ'.val)) (dualCharacter hi) Δ'.val
      rw [heq]; exact IsLatticeEquivReflexive.refl (dualCharacter hi) Δ'.val⟩

/-- `polarReflexivePolytopeClassEquiv` intertwines `batyrevH11Class` on the dual lattice with
`batyrevHDual1Class` on the primal lattice. -/
@[simp]
theorem batyrevH11Class_polarReflexivePolytopeClassEquiv (hi : IsIntegralLattice i)
    (c : ReflexivePolytopeClass hi) :
    batyrevH11Class (isIntegralLattice_dualCharacter hi)
      (polarReflexivePolytopeClassEquiv hi c) = batyrevHDual1Class hi c :=
  Quotient.inductionOn c fun Δ ↦ batyrevH11_polar hi Δ.property

end PolarClassAndConjecture

/-! ### 5. Five-dimensional $h^{1, 1} = 1$ classification conjecture -/

section BerglundHeConjecture

/-- **Berglund–He–Heyes–Hirst–Jejjala–Lukas Conjecture** (*Physics Letters B* **850** (2024),
138504): in any integral lattice `(N, V, i)` of rank `5`, there are finitely many, and precisely
`15`, unimodular lattice-equivalence classes of five-dimensional reflexive polytopes whose
associated four-dimensional Calabi–Yau hypersurface has Batyrev stringy Hodge number
`h^{1, 1} = 1`. -/
def BerglundHeH11OneConjecture : Prop :=
  ∀ {N V : Type} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : N →+ V} (hi : IsIntegralLattice i), latticeRank i = 5 →
    {c : ReflexivePolytopeClass hi | batyrevH11Class hi c = 1}.Finite ∧
      Set.ncard {c : ReflexivePolytopeClass hi | batyrevH11Class hi c = 1} = 15

/-- Definitional unfolding of `BerglundHeH11OneConjecture`. -/
theorem berglundHeH11OneConjecture_def :
    BerglundHeH11OneConjecture =
      (∀ {N V : Type} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
        {i : N →+ V} (hi : IsIntegralLattice i), latticeRank i = 5 →
        {c : ReflexivePolytopeClass hi | batyrevH11Class hi c = 1}.Finite ∧
          Set.ncard {c : ReflexivePolytopeClass hi | batyrevH11Class hi c = 1} = 15) := by rfl

/-- Unfolding equivalence for `BerglundHeH11OneConjecture`. -/
@[simp]
theorem berglundHeH11OneConjecture_iff :
    BerglundHeH11OneConjecture ↔
      ∀ {N V : Type} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
        {i : N →+ V} (hi : IsIntegralLattice i), latticeRank i = 5 →
        {c : ReflexivePolytopeClass hi | batyrevH11Class hi c = 1}.Finite ∧
          Set.ncard {c : ReflexivePolytopeClass hi | batyrevH11Class hi c = 1} = 15 := by rfl

/-- Under `BerglundHeH11OneConjecture`, mirror symmetry implies that in any rank-`5` integral
lattice `(N, V, i)`, there are also finitely many, and precisely `15`, unimodular equivalence
classes of five-dimensional reflexive polytopes with mirror Batyrev Hodge number
`h^{3, 1} = batyrevHDual1Class hi c = 1`. -/
theorem BerglundHeH11OneConjecture.ncard_batyrevHDual1Class_eq_fifteen
    (hConj : BerglundHeH11OneConjecture) {N V : Type} [AddCommGroup N] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {i : N →+ V} (hi : IsIntegralLattice i) (hd : latticeRank i = 5) :
    {c : ReflexivePolytopeClass hi | batyrevHDual1Class hi c = 1}.Finite ∧
      Set.ncard {c : ReflexivePolytopeClass hi | batyrevHDual1Class hi c = 1} = 15 := by
  obtain ⟨hfin, hcard⟩ :=
    hConj (isIntegralLattice_dualCharacter hi) (by rw [latticeRank_dualCharacter hi, hd])
  let eqv := polarReflexivePolytopeClassEquiv hi
  have himg : eqv '' {c : ReflexivePolytopeClass hi | batyrevHDual1Class hi c = 1} =
      {c' : ReflexivePolytopeClass (isIntegralLattice_dualCharacter hi) |
        batyrevH11Class (isIntegralLattice_dualCharacter hi) c' = 1} := by
    ext c'; simp only [mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨c, hc, hEq⟩ ↦ by rw [← hEq, batyrevH11Class_polarReflexivePolytopeClassEquiv, hc],
      fun hc' ↦ ⟨eqv.symm c', ?_, eqv.apply_symm_apply c'⟩⟩
    have h1 := batyrevH11Class_polarReflexivePolytopeClassEquiv hi (eqv.symm c')
    rw [eqv.apply_symm_apply] at h1; exact h1.symm.trans hc'
  exact ⟨(himg ▸ hfin).of_finite_image eqv.injective.injOn,
    by rw [← Set.ncard_image_of_injective _ eqv.injective, himg, hcard]⟩

end BerglundHeConjecture

end Toric.BatyrevHodge

end

@[expose] public section

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.Toric

section CompatShimsDefs

variable {N V : Type*} [AddZeroClass N]

/-- Compatibility alias for `Toric.BatyrevHodge.latticePointCount`. -/
noncomputable abbrev latticePointCount [AddZeroClass V] (i : N →+ V) (S : Set V) : ℕ :=
  Toric.BatyrevHodge.latticePointCount i S

theorem latticePointCount_def [AddZeroClass V] (i : N →+ V) (S : Set V) :
    latticePointCount i S = Set.ncard {n : N | i n ∈ S} :=
  Toric.BatyrevHodge.latticePointCount_def i S

/-- Compatibility alias for `Toric.BatyrevHodge.interiorLatticePointCount`. -/
noncomputable abbrev interiorLatticePointCount [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (i : N →+ V) (S : Set V) : ℕ := Toric.BatyrevHodge.interiorLatticePointCount i S

theorem interiorLatticePointCount_def [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (i : N →+ V) (S : Set V) :
    interiorLatticePointCount i S = latticePointCount i (intrinsicInterior ℝ S) :=
  Toric.BatyrevHodge.interiorLatticePointCount_def i S

theorem latticePointCount_empty [AddZeroClass V] (i : N →+ V) :
    latticePointCount i (∅ : Set V) = 0 := Toric.BatyrevHodge.latticePointCount_empty i

theorem interiorLatticePointCount_empty [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (i : N →+ V) : interiorLatticePointCount i (∅ : Set V) = 0 :=
  Toric.BatyrevHodge.interiorLatticePointCount_empty i

end CompatShimsDefs

section CompatShims

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}

theorem interiorLatticePointCount_singleton {y : V} :
    interiorLatticePointCount i ({y} : Set V) = latticePointCount i ({y} : Set V) :=
  Toric.BatyrevHodge.interiorLatticePointCount_singleton

section CompatShimsHi
variable (hi : IsIntegralLattice i)
include hi

theorem finite_preimage_lattice_of_isBounded {S : Set V} (hS : Bornology.IsBounded S) :
    {n : N | i n ∈ S}.Finite := Toric.BatyrevHodge.finite_preimage_lattice_of_isBounded hi hS

theorem latticePointCount_singleton_zero : latticePointCount i ({0} : Set V) = 1 :=
  Toric.BatyrevHodge.latticePointCount_singleton_zero hi

theorem interiorLatticePointCount_singleton_zero :
    interiorLatticePointCount i ({0} : Set V) = 1 :=
  Toric.BatyrevHodge.interiorLatticePointCount_singleton_zero hi

theorem latticePointCount_primalReflexive_eq_one_add_boundary {P : Set V}
    (hP : IsPrimalReflexivePolytope hi P) :
    latticePointCount i P = 1 + latticePointCount i (P \ interior P) :=
  Toric.BatyrevHodge.latticePointCount_primalReflexive_eq_one_add_boundary hi hP
section CompatShimsDelta
variable (Δ : Set (StrongDual ℝ V))
/-- Compatibility alias for `Toric.BatyrevHodge.batyrevH11`. -/
noncomputable abbrev batyrevH11 : ℤ := Toric.BatyrevHodge.batyrevH11 hi Δ

/-- Compatibility alias for `Toric.BatyrevHodge.batyrevHDual1`. -/
noncomputable abbrev batyrevHDual1 : ℤ := Toric.BatyrevHodge.batyrevHDual1 hi Δ

theorem batyrevH11_eq_of_rank_le_one (hd : latticeRank i ≤ 1) :
    batyrevH11 hi Δ = (latticePointCount i (dualPolar Δ) : ℤ) - (latticeRank i : ℤ) - 1 -
      ∑' Γ : {G : Set V //
          IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 1 = latticeRank i},
        (interiorLatticePointCount i Γ.val : ℤ) :=
  Toric.BatyrevHodge.batyrevH11_eq_of_rank_le_one hi Δ hd

theorem batyrevH11_of_rank_zero (hd : latticeRank i = 0) :
    batyrevH11 hi Δ = (latticePointCount i (dualPolar Δ) : ℤ) - 1 :=
  Toric.BatyrevHodge.batyrevH11_of_rank_zero hi Δ hd

theorem batyrevHDual1_of_rank_zero (hd : latticeRank i = 0) :
    batyrevHDual1 hi Δ = (latticePointCount (dualCharacter hi) Δ : ℤ) - 1 :=
  Toric.BatyrevHodge.batyrevHDual1_of_rank_zero hi Δ hd

/-- Compatibility alias for `Toric.BatyrevHodge.batyrevH12Fourfold`. -/
noncomputable abbrev batyrevH12Fourfold : ℤ := Toric.BatyrevHodge.batyrevH12Fourfold hi Δ

theorem batyrevH12Fourfold_def : batyrevH12Fourfold hi Δ =
    ∑' Θ : {G : Set V //
        IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 3 = latticeRank i},
      (interiorLatticePointCount i Θ.val : ℤ) *
        (interiorLatticePointCount (dualCharacter hi) (primalFace Δ Θ.val) : ℤ) :=
  Toric.BatyrevHodge.batyrevH12Fourfold_def hi Δ

/-- Compatibility alias for `Toric.BatyrevHodge.batyrevH22Fourfold`. -/
noncomputable abbrev batyrevH22Fourfold : ℤ := Toric.BatyrevHodge.batyrevH22Fourfold hi Δ

theorem batyrevH22Fourfold_def : batyrevH22Fourfold hi Δ =
    44 + 4 * batyrevH11 hi Δ - 2 * batyrevH12Fourfold hi Δ + 4 * batyrevHDual1 hi Δ :=
  Toric.BatyrevHodge.batyrevH22Fourfold_def hi Δ

/-- Compatibility alias for `Toric.BatyrevHodge.batyrevEulerFourfold`. -/
noncomputable abbrev batyrevEulerFourfold : ℤ := Toric.BatyrevHodge.batyrevEulerFourfold hi Δ

theorem batyrevEulerFourfold_def : batyrevEulerFourfold hi Δ =
    48 + 6 * batyrevH11 hi Δ - 6 * batyrevH12Fourfold hi Δ + 6 * batyrevHDual1 hi Δ :=
  Toric.BatyrevHodge.batyrevEulerFourfold_def hi Δ
end CompatShimsDelta
/-- Compatibility alias for `Toric.BatyrevHodge.reflexivePolytopeSetoid`. -/
abbrev reflexivePolytopeSetoid : Setoid {Δ : Set (StrongDual ℝ V) // IsReflexivePolytope hi Δ} :=
  Toric.BatyrevHodge.reflexivePolytopeSetoid hi

/-- Compatibility alias for `Toric.BatyrevHodge.ReflexivePolytopeClass`. -/
abbrev ReflexivePolytopeClass : Type _ := Toric.BatyrevHodge.ReflexivePolytopeClass hi

/-- Compatibility alias for `Toric.BatyrevHodge.batyrevH11Class`. -/
noncomputable abbrev batyrevH11Class : ReflexivePolytopeClass hi → ℤ :=
  Toric.BatyrevHodge.batyrevH11Class hi

theorem batyrevH11Class_mk (Δ : {Δ : Set (StrongDual ℝ V) // IsReflexivePolytope hi Δ}) :
    batyrevH11Class hi (Quotient.mk (reflexivePolytopeSetoid hi) Δ) = batyrevH11 hi Δ.val :=
  Toric.BatyrevHodge.batyrevH11Class_mk hi Δ

/-- Compatibility alias for `Toric.BatyrevHodge.batyrevHDual1Class`. -/
noncomputable abbrev batyrevHDual1Class : ReflexivePolytopeClass hi → ℤ :=
  Toric.BatyrevHodge.batyrevHDual1Class hi

theorem batyrevHDual1Class_mk (Δ : {Δ : Set (StrongDual ℝ V) // IsReflexivePolytope hi Δ}) :
    batyrevHDual1Class hi (Quotient.mk (reflexivePolytopeSetoid hi) Δ) = batyrevHDual1 hi Δ.val :=
  Toric.BatyrevHodge.batyrevHDual1Class_mk hi Δ

/-- Compatibility alias for `Toric.BatyrevHodge.polarReflexivePolytopeClassEquiv`. -/
noncomputable abbrev polarReflexivePolytopeClassEquiv :
    ReflexivePolytopeClass hi ≃ ReflexivePolytopeClass (isIntegralLattice_dualCharacter hi) :=
  Toric.BatyrevHodge.polarReflexivePolytopeClassEquiv hi

theorem batyrevH11Class_polarReflexivePolytopeClassEquiv (c : ReflexivePolytopeClass hi) :
    batyrevH11Class (isIntegralLattice_dualCharacter hi) (polarReflexivePolytopeClassEquiv hi c) =
      batyrevHDual1Class hi c :=
  Toric.BatyrevHodge.batyrevH11Class_polarReflexivePolytopeClassEquiv hi c
section CompatShimsRefl
variable {Δ : Set (StrongDual ℝ V)} (hΔ : IsReflexivePolytope hi Δ)
include hΔ
theorem batyrevH11_polar : batyrevH11 (isIntegralLattice_dualCharacter hi)
    (let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ) =
    batyrevHDual1 hi Δ :=
  Toric.BatyrevHodge.batyrevH11_polar hi hΔ

theorem batyrevHDual1_polar : batyrevHDual1 (isIntegralLattice_dualCharacter hi)
    (let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ) =
    batyrevH11 hi Δ :=
  Toric.BatyrevHodge.batyrevHDual1_polar hi hΔ

theorem batyrevH11_eq_sum : ∃ (facets : Finset {G : Set V //
      IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 1 = latticeRank i})
    (codim2 : Finset {G : Set V //
      IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 2 = latticeRank i}),
    (∀ Γ, Γ ∈ facets) ∧ (∀ Θ, Θ ∈ codim2) ∧
    batyrevH11 hi Δ = (latticePointCount i (dualPolar Δ) : ℤ) - (latticeRank i : ℤ) - 1
      - ∑ Γ ∈ facets, (interiorLatticePointCount i Γ.val : ℤ)
      + ∑ Θ ∈ codim2, (interiorLatticePointCount i Θ.val : ℤ) *
          (interiorLatticePointCount (dualCharacter hi) (primalFace Δ Θ.val) : ℤ) :=
  Toric.BatyrevHodge.batyrevH11_eq_sum hi hΔ

theorem batyrevHDual1_eq_sum : ∃ (facets : Finset {F : Set (StrongDual ℝ V) //
      IsExposed ℝ Δ F ∧ F.Nonempty ∧ affineDim F + 1 = latticeRank i})
    (codim2 : Finset {F : Set (StrongDual ℝ V) //
      IsExposed ℝ Δ F ∧ F.Nonempty ∧ affineDim F + 2 = latticeRank i}),
    (∀ F, F ∈ facets) ∧ (∀ E, E ∈ codim2) ∧
    batyrevHDual1 hi Δ = (latticePointCount (dualCharacter hi) Δ : ℤ) - (latticeRank i : ℤ) - 1
      - ∑ F ∈ facets, (interiorLatticePointCount (dualCharacter hi) F.val : ℤ)
      + ∑ E ∈ codim2, (interiorLatticePointCount (dualCharacter hi) E.val : ℤ) *
          (interiorLatticePointCount i (dualFace (dualPolar Δ) E.val) : ℤ) :=
  Toric.BatyrevHodge.batyrevHDual1_eq_sum hi hΔ

theorem batyrevH12Fourfold_eq_sum : ∃ (codim3 : Finset {G : Set V //
      IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 3 = latticeRank i}),
    (∀ Θ, Θ ∈ codim3) ∧ batyrevH12Fourfold hi Δ =
      ∑ Θ ∈ codim3, (interiorLatticePointCount i Θ.val : ℤ) *
        (interiorLatticePointCount (dualCharacter hi) (primalFace Δ Θ.val) : ℤ) :=
  Toric.BatyrevHodge.batyrevH12Fourfold_eq_sum hi hΔ
section CompatShimsPolar5
variable (hd : latticeRank i = 5)
include hd
theorem batyrevH12Fourfold_polar : batyrevH12Fourfold (isIntegralLattice_dualCharacter hi)
    (let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ) =
    batyrevH12Fourfold hi Δ :=
  Toric.BatyrevHodge.batyrevH12Fourfold_polar hi hΔ hd

theorem batyrevH22Fourfold_polar : batyrevH22Fourfold (isIntegralLattice_dualCharacter hi)
    (let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ) =
    batyrevH22Fourfold hi Δ :=
  Toric.BatyrevHodge.batyrevH22Fourfold_polar hi hΔ hd

theorem batyrevEulerFourfold_polar : batyrevEulerFourfold (isIntegralLattice_dualCharacter hi)
    (let _ := hi.finiteDimensional; inclusionInDoubleDualEquiv ℝ V '' dualPolar Δ) =
    batyrevEulerFourfold hi Δ :=
  Toric.BatyrevHodge.batyrevEulerFourfold_polar hi hΔ hd
end CompatShimsPolar5
end CompatShimsRefl
end CompatShimsHi
end CompatShims

section CompatShimsCongr
variable {N₁ V₁ N₂ V₂ : Type*} [AddCommGroup N₁] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [AddCommGroup N₂] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂}

theorem latticePointCount_congr (f : N₁ ≃+ N₂) (e : V₁ ≃ₗ[ℝ] V₂)
    (hfe : ∀ n, e (i₁ n) = i₂ (f n)) (S : Set V₁) :
    latticePointCount i₂ (e '' S) = latticePointCount i₁ S :=
  Toric.BatyrevHodge.latticePointCount_congr f e hfe S

theorem interiorLatticePointCount_congr (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂)
    (f : N₁ ≃+ N₂) (e : V₁ ≃ₗ[ℝ] V₂) (hfe : ∀ n, e (i₁ n) = i₂ (f n)) (S : Set V₁) :
    interiorLatticePointCount i₂ (e '' S) = interiorLatticePointCount i₁ S :=
  Toric.BatyrevHodge.interiorLatticePointCount_congr hi₁ hi₂ f e hfe S
section BatyrevCongrShims
variable (hi₁ : IsIntegralLattice i₁) (hi₂ : IsIntegralLattice i₂)
  (f : N₁ ≃+ N₂) (e : V₁ ≃ₗ[ℝ] V₂) (hfe : ∀ n, e (i₁ n) = i₂ (f n)) (Δ₂ : Set (StrongDual ℝ V₂))
include hi₁ hi₂ f e hfe Δ₂
theorem batyrevH11_congr : batyrevH11 hi₂ Δ₂ =
    batyrevH11 hi₁ {x₁ : StrongDual ℝ V₁ | ∃ x₂ ∈ Δ₂, ∀ v₁ : V₁, x₁ v₁ = x₂ (e v₁)} :=
  Toric.BatyrevHodge.batyrevH11_congr hi₁ hi₂ f e hfe Δ₂

theorem batyrevHDual1_congr : batyrevHDual1 hi₂ Δ₂ =
    batyrevHDual1 hi₁ {x₁ : StrongDual ℝ V₁ | ∃ x₂ ∈ Δ₂, ∀ v₁ : V₁, x₁ v₁ = x₂ (e v₁)} :=
  Toric.BatyrevHodge.batyrevHDual1_congr hi₁ hi₂ f e hfe Δ₂

theorem batyrevH12Fourfold_congr : batyrevH12Fourfold hi₂ Δ₂ =
    batyrevH12Fourfold hi₁ {x₁ : StrongDual ℝ V₁ | ∃ x₂ ∈ Δ₂, ∀ v₁ : V₁, x₁ v₁ = x₂ (e v₁)} :=
  Toric.BatyrevHodge.batyrevH12Fourfold_congr hi₁ hi₂ f e hfe Δ₂

theorem batyrevH22Fourfold_congr : batyrevH22Fourfold hi₂ Δ₂ =
    batyrevH22Fourfold hi₁ {x₁ : StrongDual ℝ V₁ | ∃ x₂ ∈ Δ₂, ∀ v₁ : V₁, x₁ v₁ = x₂ (e v₁)} :=
  Toric.BatyrevHodge.batyrevH22Fourfold_congr hi₁ hi₂ f e hfe Δ₂

theorem batyrevEulerFourfold_congr : batyrevEulerFourfold hi₂ Δ₂ =
    batyrevEulerFourfold hi₁ {x₁ : StrongDual ℝ V₁ | ∃ x₂ ∈ Δ₂, ∀ v₁ : V₁, x₁ v₁ = x₂ (e v₁)} :=
  Toric.BatyrevHodge.batyrevEulerFourfold_congr hi₁ hi₂ f e hfe Δ₂
end BatyrevCongrShims
end CompatShimsCongr

section CompatShimsEquiv
variable {N₁ V₁ N₂ V₂ N₃ V₃ : Type*} [AddCommGroup N₁] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
  [AddCommGroup N₂] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [AddCommGroup N₃]
  [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
section CompatShimsEquivArgs
variable (i₁ : N₁ →+ V₁) (Δ₁ : Set (StrongDual ℝ V₁)) (i₂ : N₂ →+ V₂) (Δ₂ : Set (StrongDual ℝ V₂))
/-- Compatibility alias for `Toric.BatyrevHodge.IsLatticeEquivReflexive`. -/
abbrev IsLatticeEquivReflexive : Prop := Toric.BatyrevHodge.IsLatticeEquivReflexive i₁ Δ₁ i₂ Δ₂

theorem isLatticeEquivReflexive_def : IsLatticeEquivReflexive i₁ Δ₁ i₂ Δ₂ =
    (∃ (f : N₁ ≃+ N₂) (e : V₁ ≃ₗ[ℝ] V₂), (∀ n, e (i₁ n) = i₂ (f n)) ∧
      Δ₁ = {x₁ : StrongDual ℝ V₁ | ∃ x₂ ∈ Δ₂, ∀ v₁ : V₁, x₁ v₁ = x₂ (e v₁)}) :=
  Toric.BatyrevHodge.isLatticeEquivReflexive_def i₁ Δ₁ i₂ Δ₂

theorem isLatticeEquivReflexive_iff : IsLatticeEquivReflexive i₁ Δ₁ i₂ Δ₂ ↔
    ∃ (f : N₁ ≃+ N₂) (e : V₁ ≃ₗ[ℝ] V₂), (∀ n, e (i₁ n) = i₂ (f n)) ∧
      Δ₁ = {x₁ : StrongDual ℝ V₁ | ∃ x₂ ∈ Δ₂, ∀ v₁ : V₁, x₁ v₁ = x₂ (e v₁)} :=
  Toric.BatyrevHodge.isLatticeEquivReflexive_iff i₁ Δ₁ i₂ Δ₂
end CompatShimsEquivArgs
theorem IsLatticeEquivReflexive.refl (i₁ : N₁ →+ V₁) (Δ₁ : Set (StrongDual ℝ V₁)) :
    IsLatticeEquivReflexive i₁ Δ₁ i₁ Δ₁ := Toric.BatyrevHodge.IsLatticeEquivReflexive.refl i₁ Δ₁

theorem IsLatticeEquivReflexive.symm [FiniteDimensional ℝ V₁]
    {i₁ : N₁ →+ V₁} {Δ₁ : Set (StrongDual ℝ V₁)} {i₂ : N₂ →+ V₂} {Δ₂ : Set (StrongDual ℝ V₂)}
    (h : IsLatticeEquivReflexive i₁ Δ₁ i₂ Δ₂) : IsLatticeEquivReflexive i₂ Δ₂ i₁ Δ₁ :=
  Toric.BatyrevHodge.IsLatticeEquivReflexive.symm h

theorem IsLatticeEquivReflexive.trans [FiniteDimensional ℝ V₂]
    {i₁ : N₁ →+ V₁} {Δ₁ : Set (StrongDual ℝ V₁)} {i₂ : N₂ →+ V₂} {Δ₂ : Set (StrongDual ℝ V₂)}
    {i₃ : N₃ →+ V₃} {Δ₃ : Set (StrongDual ℝ V₃)}
    (h₁₂ : IsLatticeEquivReflexive i₁ Δ₁ i₂ Δ₂) (h₂₃ : IsLatticeEquivReflexive i₂ Δ₂ i₃ Δ₃) :
    IsLatticeEquivReflexive i₁ Δ₁ i₃ Δ₃ := Toric.BatyrevHodge.IsLatticeEquivReflexive.trans h₁₂ h₂₃
end CompatShimsEquiv

section CompatShimsConjecture
/-- Compatibility alias for `Toric.BatyrevHodge.BerglundHeH11OneConjecture`. -/
abbrev BerglundHeH11OneConjecture : Prop := Toric.BatyrevHodge.BerglundHeH11OneConjecture

theorem berglundHeH11OneConjecture_def : BerglundHeH11OneConjecture =
    (∀ {N V : Type} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}
      (hi : IsIntegralLattice i), latticeRank i = 5 →
      {c : ReflexivePolytopeClass hi | batyrevH11Class hi c = 1}.Finite ∧
        Set.ncard {c : ReflexivePolytopeClass hi | batyrevH11Class hi c = 1} = 15) :=
  Toric.BatyrevHodge.berglundHeH11OneConjecture_def

theorem berglundHeH11OneConjecture_iff : BerglundHeH11OneConjecture ↔
    ∀ {N V : Type} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}
      (hi : IsIntegralLattice i), latticeRank i = 5 →
      {c : ReflexivePolytopeClass hi | batyrevH11Class hi c = 1}.Finite ∧
        Set.ncard {c : ReflexivePolytopeClass hi | batyrevH11Class hi c = 1} = 15 :=
  Toric.BatyrevHodge.berglundHeH11OneConjecture_iff

theorem BerglundHeH11OneConjecture.ncard_batyrevHDual1Class_eq_fifteen
    (hConj : BerglundHeH11OneConjecture) {N V : Type} [AddCommGroup N] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {i : N →+ V} (hi : IsIntegralLattice i) (hd : latticeRank i = 5) :
    {c : ReflexivePolytopeClass hi | batyrevHDual1Class hi c = 1}.Finite ∧
      Set.ncard {c : ReflexivePolytopeClass hi | batyrevHDual1Class hi c = 1} = 15 :=
  Toric.BatyrevHodge.BerglundHeH11OneConjecture.ncard_batyrevHDual1Class_eq_fifteen hConj hi hd
end CompatShimsConjecture

end TauCeti.Toric

end
