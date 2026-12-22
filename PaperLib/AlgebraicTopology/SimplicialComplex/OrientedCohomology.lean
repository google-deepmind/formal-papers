module

public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedHomology
public import TauCeti.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Order-Free Oriented Simplicial Cohomology, Components, and Universal Coefficients

Order-free oriented simplicial cochains and cohomology with coefficients in an arbitrary abelian
group `G` for any `PreAbstractSimplicialComplex α`, together with contiguity invariance, the
edge-path component identification of zeroth homology, dimensional vanishing, free and
finite-generation
structure, the free-homology Universal Coefficient isomorphism, and finite free `ℤ`-self-duality,
proved under standard Lean axioms.

## Main declarations

- `PreAbstractSimplicialComplex.OrientedCochain`,
  `PreAbstractSimplicialComplex.orientedCoboundary`,
  `PreAbstractSimplicialComplex.orientedCoboundary_comp_orientedCoboundary`,
  `PreAbstractSimplicialComplex.OrientedInCoboundary`,
  `PreAbstractSimplicialComplex.orientedInCoboundary`,
  `PreAbstractSimplicialComplex.OrientedCohomology`,
  `PreAbstractSimplicialComplex.orientedCochainMap`,
  `PreAbstractSimplicialComplex.orientedCohomologyMap`.
- `PreAbstractSimplicialComplex.AreContiguous.orientedCohomologyMap_eq`,
  `PreAbstractSimplicialComplex.SameContiguityClass.orientedCohomologyMap_eq`,
  `PreAbstractSimplicialComplex.IsCone.subsingleton_orientedCohomology_succ`.
- `PreAbstractSimplicialComplex.EdgePathRel`,
  `PreAbstractSimplicialComplex.SimplicialComponents`,
  `PreAbstractSimplicialComplex.componentSubcomplex`,
  `PreAbstractSimplicialComplex.SimplicialMap.componentsMap`,
  `PreAbstractSimplicialComplex.IsConnectedComplex`,
  `PreAbstractSimplicialComplex.orientedHomologyZeroEquiv`,
  `PreAbstractSimplicialComplex.IsConnectedComplex.orientedHomologyZeroEquiv`.
- `PreAbstractSimplicialComplex.subsingleton_oriented_of_card_le`,
  `PreAbstractSimplicialComplex.instModuleFreeOrientedChainInt`,
  `PreAbstractSimplicialComplex.instFiniteOrderedSimplex`,
  `PreAbstractSimplicialComplex.instModuleFiniteOrientedChainInt`,
  `PreAbstractSimplicialComplex.instModuleFiniteOrientedHomologyInt`,
  `PreAbstractSimplicialComplex.instFiniteSimplicialComponents`,
  `PreAbstractSimplicialComplex.finrank_orientedHomology_zero`,
  `PreAbstractSimplicialComplex.moduleFree_orientedHomology_zero`,
  `PreAbstractSimplicialComplex.moduleFree_orientedHomology_of_card_le_two`.
- `PreAbstractSimplicialComplex.kroneckerMap`,
  `PreAbstractSimplicialComplex.kroneckerMap_surjective`,
  `PreAbstractSimplicialComplex.kroneckerEquivZero`,
  `PreAbstractSimplicialComplex.kroneckerEquivSucc`,
  `PreAbstractSimplicialComplex.kroneckerEquivOfFree`,
  `PreAbstractSimplicialComplex.orientedHomologyEquivOrientedCohomologyOfFree`,
  `PreAbstractSimplicialComplex.orientedHomologyEquivOrientedCohomologyZero`,
  `PreAbstractSimplicialComplex.orientedHomologyEquivOrientedCohomologyOfCardLeTwo`.
- `PreAbstractSimplicialComplex.subsingleton_orientedCohomology_bot_fin_three`,
  `PreAbstractSimplicialComplex.subsingleton_orientedCohomology_top_fin_three_succ`,
  `PreAbstractSimplicialComplex.nontrivial_orientedCohomology_hollowTriangle_fin_three_one`,
  `PreAbstractSimplicialComplex.finrank_orientedHomology_zero_bot_asc_fin_three`.

## References

* Yuto Nakajima, Takayuki Watanabe, *On the topology of the limit sets of non-autonomous
  iterated function systems*, arXiv:2510.23255 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u v w z

namespace PreAbstractSimplicialComplex

/-! ### 1. Oriented simplicial cochains, cohomology, and contravariant functoriality -/

section Cohomology
variable {α : Type u} {β : Type v} {γ : Type z}

/-- The `q`-th oriented simplicial cochain group `C^q(K; G) = \mathrm{Hom}_{\mathbb{Z}}(C_q(K;
\mathbb{Z}), G)` of `K` with coefficients in `G`. -/
abbrev OrientedCochain (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]
    (q : ℕ) : Type (max u w) :=
  K.OrientedChain ℤ q →ₗ[ℤ] G

/-- The oriented simplicial coboundary homomorphism `δ^q : C^q(K; G) → C^{q+1}(K; G)`. -/
def orientedCoboundary (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]
    (q : ℕ) : K.OrientedCochain G q →ₗ[ℤ] K.OrientedCochain G (q + 1) where
  toFun φ := φ.comp (K.orientedBoundary ℤ q)
  map_add' φ ψ := by ext c; simp
  map_smul' n φ := by ext c; simp

theorem orientedCoboundary_def (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]
    (q : ℕ) :
    K.orientedCoboundary G q =
      { toFun := fun φ ↦ φ.comp (K.orientedBoundary ℤ q)
        map_add' := fun φ ψ ↦ by ext c; simp
        map_smul' := fun n φ ↦ by ext c; simp } := by
  rfl

@[simp, grind =] theorem orientedCoboundary_apply (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] {q : ℕ} (φ : K.OrientedCochain G q)
    (c : K.OrientedChain ℤ (q + 1)) :
    K.orientedCoboundary G q φ c = φ (K.orientedBoundary ℤ q c) := by
  rfl

/-- The composition `δ^{q+1} ∘ δ^q` of consecutive oriented coboundaries vanishes. -/
@[simp, grind =] theorem orientedCoboundary_comp_orientedCoboundary
    (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G] (q : ℕ) :
    (K.orientedCoboundary G (q + 1)).comp (K.orientedCoboundary G q) = 0 := by
  apply LinearMap.ext; intro φ; apply LinearMap.ext; intro c
  simp

@[simp] theorem orientedCoboundary_apply_orientedCoboundary (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] {q : ℕ} (φ : K.OrientedCochain G q) :
    K.orientedCoboundary G (q + 1) (K.orientedCoboundary G q φ) = 0 :=
  LinearMap.congr_fun (K.orientedCoboundary_comp_orientedCoboundary G q) φ

/-- Source module family for the incoming oriented coboundary in degree `q`. -/
abbrev OrientedInCoboundary (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G] :
    ℕ → Type (max u w)
  | 0 => PUnit.{max u w + 1}
  | r + 1 => K.OrientedCochain G r

/-- Additive group structure on `K.OrientedInCoboundary G q`. -/
instance instAddCommGroupOrientedInCoboundary (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] : (q : ℕ) → AddCommGroup (K.OrientedInCoboundary G q)
  | 0 => inferInstance
  | _ + 1 => inferInstance

/-- `ℤ`-module structure on `K.OrientedInCoboundary G q`. -/
instance instModuleIntOrientedInCoboundary (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] : (q : ℕ) → Module ℤ (K.OrientedInCoboundary G q)
  | 0 => inferInstance
  | _ + 1 => inferInstance

/-- Incoming oriented coboundary `δ_q^{\mathrm{in}}`: `0` at `0`, `δ^r` at `r + 1`. -/
def orientedInCoboundary (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G] :
    (q : ℕ) → K.OrientedInCoboundary G q →ₗ[ℤ] K.OrientedCochain G q
  | 0 => 0
  | r + 1 => K.orientedCoboundary G r

theorem orientedInCoboundary_def (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]
    (q : ℕ) :
    K.orientedInCoboundary G q = match q with | 0 => 0 | r + 1 => K.orientedCoboundary G r := by
  rfl

@[simp, grind =] theorem orientedInCoboundary_zero (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] : K.orientedInCoboundary G 0 = 0 := by
  rfl

@[simp, grind =] theorem orientedInCoboundary_succ (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] (r : ℕ) :
    K.orientedInCoboundary G (r + 1) = K.orientedCoboundary G r := by
  rfl

@[simp, grind =] theorem orientedCoboundary_comp_orientedInCoboundary
    (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G] :
    (q : ℕ) → (K.orientedCoboundary G q).comp (K.orientedInCoboundary G q) = 0
  | 0 => by apply LinearMap.ext; intro; simp
  | r + 1 => K.orientedCoboundary_comp_orientedCoboundary G r

/-- Every coboundary in degree `q` is a `q`-cocycle. -/
theorem range_orientedInCoboundary_le_ker_orientedCoboundary
    (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G] (q : ℕ) :
    LinearMap.range (K.orientedInCoboundary G q) ≤ LinearMap.ker (K.orientedCoboundary G q) :=
  LinearMap.range_le_ker_iff.mpr (K.orientedCoboundary_comp_orientedInCoboundary G q)

/-- The `q`-th oriented simplicial cohomology group `H^q(K; G)` of `K` with coefficients in `G`. -/
abbrev OrientedCohomology (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]
    (q : ℕ) : Type (max u w) :=
  LinearMap.ker (K.orientedCoboundary G q) ⧸
    (LinearMap.range (K.orientedInCoboundary G q)).comap
      (LinearMap.ker (K.orientedCoboundary G q)).subtype

/-- Induced cochain homomorphism `f^# : C^q(L; G) → C^q(K; G)` of a simplicial map `f : K → L`. -/
def orientedCochainMap [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (f : SimplicialMap K L) (G : Type w) [AddCommGroup G]
    (q : ℕ) : L.OrientedCochain G q →ₗ[ℤ] K.OrientedCochain G q where
  toFun φ := φ.comp (orientedChainMap f ℤ q)
  map_add' φ ψ := by apply LinearMap.ext; intro c; simp
  map_smul' n φ := by apply LinearMap.ext; intro c; simp

theorem orientedCochainMap_def [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (f : SimplicialMap K L) (G : Type w) [AddCommGroup G]
    (q : ℕ) :
    orientedCochainMap f G q =
      { toFun := fun φ ↦ φ.comp (orientedChainMap f ℤ q)
        map_add' := fun φ ψ ↦ by apply LinearMap.ext; intro c; simp
        map_smul' := fun n φ ↦ by apply LinearMap.ext; intro c; simp } := by
  rfl

@[simp, grind =] theorem orientedCochainMap_apply [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) (G : Type w) [AddCommGroup G] {q : ℕ} (φ : L.OrientedCochain G q)
    (c : K.OrientedChain ℤ q) :
    orientedCochainMap f G q φ c = φ (orientedChainMap f ℤ q c) := by
  rfl

/-- Cochain maps commute with `orientedCoboundary`. -/
theorem orientedCoboundary_comp_orientedCochainMap [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) (G : Type w) [AddCommGroup G] (q : ℕ) :
    (K.orientedCoboundary G q).comp (orientedCochainMap f G q) =
      (orientedCochainMap f G (q + 1)).comp (L.orientedCoboundary G q) := by
  apply LinearMap.ext; intro φ; apply LinearMap.ext; intro c
  have hc := LinearMap.congr_fun (orientedBoundary_comp_orientedChainMap f ℤ q) c
  simp only [LinearMap.comp_apply, orientedCoboundary_apply, orientedCochainMap_apply] at hc ⊢
  rw [hc]

/-- Simplicial cochain maps preserve cocycles. -/
theorem map_mem_ker_orientedCoboundary [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (f : SimplicialMap K L) (G : Type w) [AddCommGroup G]
    {q : ℕ} {φ : L.OrientedCochain G q} (hφ : φ ∈ LinearMap.ker (L.orientedCoboundary G q)) :
    orientedCochainMap f G q φ ∈ LinearMap.ker (K.orientedCoboundary G q) := by
  rw [LinearMap.mem_ker] at hφ ⊢
  have h := LinearMap.congr_fun (orientedCoboundary_comp_orientedCochainMap f G q) φ
  simpa [hφ] using h

@[simp] theorem orientedCochainMap_id [DecidableEq α] (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    orientedCochainMap (SimplicialMap.id K) G q = LinearMap.id := by
  apply LinearMap.ext; intro φ; apply LinearMap.ext; intro c
  simp

/-- Contravariant functoriality of `orientedCochainMap` under composition of simplicial maps. -/
theorem orientedCochainMap_comp [DecidableEq β] [DecidableEq γ]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {P : PreAbstractSimplicialComplex γ} (g : SimplicialMap L P) (f : SimplicialMap K L)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    orientedCochainMap (g.comp f) G q =
      (orientedCochainMap f G q).comp (orientedCochainMap g G q) := by
  apply LinearMap.ext; intro φ; apply LinearMap.ext; intro c
  simp [orientedChainMap_comp]

@[simp] theorem orientedCochainMap_const_succ [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (v : β) (hv : ({v} : Finset β) ∈ L) (G : Type w) [AddCommGroup G] (q : ℕ) :
    orientedCochainMap (SimplicialMap.const K L v hv) G (q + 1) = 0 := by
  apply LinearMap.ext; intro φ; apply LinearMap.ext; intro c
  simp

/-- Induced contravariant homomorphism `f^* : H^q(L; G) → H^q(K; G)` on oriented cohomology. -/
def orientedCohomologyMap [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (f : SimplicialMap K L) (G : Type w) [AddCommGroup G]
    (q : ℕ) : L.OrientedCohomology G q →ₗ[ℤ] K.OrientedCohomology G q :=
  Submodule.mapQ _ _
    ((orientedCochainMap f G q).restrict (p := LinearMap.ker (L.orientedCoboundary G q))
      (q := LinearMap.ker (K.orientedCoboundary G q)) fun _ hφ ↦
        map_mem_ker_orientedCoboundary f G hφ)
    (fun ⟨φ, _⟩ hφb ↦ by
      rcases LinearMap.mem_range.mp hφb with ⟨ψ, hψ⟩
      simp only [Submodule.mem_comap, LinearMap.mem_range, LinearMap.restrict_apply,
        Submodule.coe_subtype] at hψ ⊢
      cases q with
      | zero =>
        refine ⟨0, ?_⟩
        rw [orientedInCoboundary_zero, LinearMap.zero_apply] at hψ
        simp [← hψ]
      | succ r =>
        refine ⟨orientedCochainMap f G r ψ, ?_⟩
        have hcomm := LinearMap.congr_fun (orientedCoboundary_comp_orientedCochainMap f G r) ψ
        simp only [LinearMap.comp_apply] at hcomm
        change K.orientedCoboundary G r (orientedCochainMap f G r ψ) =
          orientedCochainMap f G (r + 1) φ
        rw [hcomm, ← hψ, orientedInCoboundary_succ])

@[simp] theorem orientedCohomologyMap_mk [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (f : SimplicialMap K L) (G : Type w) [AddCommGroup G]
    (q : ℕ) (φ : LinearMap.ker (L.orientedCoboundary G q)) :
    orientedCohomologyMap f G q (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk ⟨orientedCochainMap f G q φ.val,
        map_mem_ker_orientedCoboundary f G φ.property⟩ := by
  rfl

@[simp] theorem orientedCohomologyMap_id [DecidableEq α] (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    orientedCohomologyMap (SimplicialMap.id K) G q = LinearMap.id := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext; rintro ⟨φ, hφ⟩; simp

/-- Contravariant functoriality of `orientedCohomologyMap` under composition of simplicial maps. -/
theorem orientedCohomologyMap_comp [DecidableEq β] [DecidableEq γ]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {P : PreAbstractSimplicialComplex γ} (g : SimplicialMap L P) (f : SimplicialMap K L)
    (G : Type w) [AddCommGroup G] (q : ℕ) :
    orientedCohomologyMap (g.comp f) G q =
      (orientedCohomologyMap f G q).comp (orientedCohomologyMap g G q) := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext; rintro ⟨φ, hφ⟩; simp [orientedCochainMap_comp]

@[simp] theorem orientedCohomologyMap_const_succ [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β)
    (v : β) (hv : ({v} : Finset β) ∈ L) (G : Type w) [AddCommGroup G] (q : ℕ) :
    orientedCohomologyMap (SimplicialMap.const K L v hv) G (q + 1) = 0 := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext; rintro ⟨φ, hφ⟩
  change orientedCohomologyMap (SimplicialMap.const K L v hv) G (q + 1)
    (Submodule.Quotient.mk ⟨φ, hφ⟩) = 0
  rw [orientedCohomologyMap_mk]
  simp
end Cohomology

/-! ### 2. Simplicial contiguity invariance and cone acyclicity in cohomology -/

section ContiguityCohomology
variable {α : Type u} {β : Type v}

/-- Contiguous simplicial maps induce identical homomorphisms on `OrientedCohomology`. -/
theorem AreContiguous.orientedCohomologyMap_eq [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {f₁ f₂ : SimplicialMap K L} (hfg : AreContiguous f₁ f₂) (G : Type w) [AddCommGroup G]
    (q : ℕ) : orientedCohomologyMap f₁ G q = orientedCohomologyMap f₂ G q := by
  obtain ⟨P, hP0, hP⟩ := hfg.exists_chainHomotopy ℤ
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  rintro ⟨φ, hφ⟩
  change orientedCohomologyMap f₁ G q (Submodule.Quotient.mk ⟨φ, hφ⟩) =
    orientedCohomologyMap f₂ G q (Submodule.Quotient.mk ⟨φ, hφ⟩)
  rw [orientedCohomologyMap_mk, orientedCohomologyMap_mk, ← sub_eq_zero,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    LinearMap.mem_range]
  cases q with
  | zero =>
    refine ⟨PUnit.unit, ?_⟩
    rw [orientedInCoboundary_zero, LinearMap.zero_apply]
    apply LinearMap.ext; intro c
    have h0 := LinearMap.congr_fun hP0 c
    simp only [LinearMap.comp_apply, LinearMap.sub_apply] at h0
    have hφ0 : L.orientedCoboundary G 0 φ (P 0 c) = 0 := by
      rw [LinearMap.mem_ker.mp hφ, LinearMap.zero_apply]
    rw [orientedCoboundary_apply] at hφ0
    change 0 = orientedCochainMap f₁ G 0 φ c - orientedCochainMap f₂ G 0 φ c
    simp only [orientedCochainMap_apply]
    have hsub : orientedChainMap f₁ ℤ 0 c - orientedChainMap f₂ ℤ 0 c =
        -(L.orientedBoundary ℤ 0 (P 0 c)) := by rw [← neg_sub, h0]
    rw [← map_sub, hsub, map_neg, hφ0, neg_zero]
  | succ m =>
    refine ⟨-(φ.comp (P m)), ?_⟩
    apply LinearMap.ext; intro c
    have hm := LinearMap.congr_fun (hP m) c
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply] at hm
    have hφm : L.orientedCoboundary G (m + 1) φ (P (m + 1) c) = 0 := by
      rw [LinearMap.mem_ker.mp hφ, LinearMap.zero_apply]
    rw [orientedCoboundary_apply] at hφm
    change -(φ (P m (K.orientedBoundary ℤ m c))) =
      orientedCochainMap f₁ G (m + 1) φ c - orientedCochainMap f₂ G (m + 1) φ c
    simp only [orientedCochainMap_apply]
    have hsum : φ (orientedChainMap f₂ ℤ (m + 1) c) - φ (orientedChainMap f₁ ℤ (m + 1) c) =
        φ (P m (K.orientedBoundary ℤ m c)) := by
      rw [← map_sub, ← hm, map_add, hφm, zero_add]
    rw [← hsum, neg_sub]

/-- Maps in the same contiguity class induce identical homomorphisms on `OrientedCohomology`. -/
theorem SameContiguityClass.orientedCohomologyMap_eq [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {f₁ f₂ : SimplicialMap K L} (hfg : SameContiguityClass f₁ f₂) (G : Type w) [AddCommGroup G]
    (q : ℕ) : orientedCohomologyMap f₁ G q = orientedCohomologyMap f₂ G q := by
  induction hfg with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hbc.orientedCohomologyMap_eq G q)

/-- Positive-degree oriented cohomology of any cone vanishes. -/
theorem IsCone.subsingleton_orientedCohomology_succ [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} {v : α} (hK : K.IsCone v) (G : Type w) [AddCommGroup G]
    (q : ℕ) : Subsingleton (K.OrientedCohomology G (q + 1)) := by
  refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
  have hc := (AreContiguous.of_isCone hK (SimplicialMap.id K)).orientedCohomologyMap_eq G (q + 1)
  rw [orientedCohomologyMap_id, orientedCohomologyMap_const_succ] at hc
  exact LinearMap.congr_fun hc x
end ContiguityCohomology

/-! ### 3. Edge-path connected components and zeroth oriented homology -/

section ComponentsAndZeroHomology
variable {α : Type u} {β : Type v} {γ : Type z}

/-- Edge-path equivalence relation on active vertices `K.vertices`: the reflexive-transitive
closure of `{u.1, v.1} ∈ K`. -/
def EdgePathRel (K : PreAbstractSimplicialComplex α) : K.vertices → K.vertices → Prop := by
  classical
  exact Relation.ReflTransGen fun u v ↦ ({u.val, v.val} : Finset α) ∈ K

theorem edgePathRel_def [DecidableEq α] (K : PreAbstractSimplicialComplex α) :
    K.EdgePathRel =
        Relation.ReflTransGen fun u v : K.vertices ↦ ({u.val, v.val} : Finset α) ∈ K := by
  funext u v
  apply propext
  dsimp only [EdgePathRel]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail (by convert hbc)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail (by convert hbc)

theorem edgePathRel_refl {K : PreAbstractSimplicialComplex α} (u : K.vertices) :
    K.EdgePathRel u u :=
  Relation.ReflTransGen.refl

theorem edgePathRel_symm {K : PreAbstractSimplicialComplex α} {u v : K.vertices}
    (h : K.EdgePathRel u v) : K.EdgePathRel v u := by
  dsimp only [EdgePathRel] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head
      (by classical simpa [Finset.pair_comm] using hbc) ih

theorem edgePathRel_trans {K : PreAbstractSimplicialComplex α} {u v w : K.vertices}
    (h₁ : K.EdgePathRel u v) (h₂ : K.EdgePathRel v w) : K.EdgePathRel u w :=
  Relation.ReflTransGen.trans h₁ h₂

/-- `EdgePathRel K` is an equivalence relation on `K.vertices`. -/
theorem edgePathRel_equivalence (K : PreAbstractSimplicialComplex α) :
    Equivalence K.EdgePathRel :=
  ⟨edgePathRel_refl, edgePathRel_symm, edgePathRel_trans⟩

/-- Two active vertices lying in a common simplex of `K` are edge-path related. -/
theorem edgePathRel_of_mem_face {K : PreAbstractSimplicialComplex α} {σ : Finset α}
    (hσ : σ ∈ K) {u v : K.vertices} (hu : u.val ∈ σ) (hv : v.val ∈ σ) :
    K.EdgePathRel u v := by
  classical
  refine Relation.ReflTransGen.single ((K.isRelLowerSet_faces hσ).2 ?_ ⟨u.val, by simp⟩)
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hu
  · rw [Finset.mem_singleton.mp hx]; exact hv

theorem edgePathRel_pair [DecidableEq α] {K : PreAbstractSimplicialComplex α} {u v : K.vertices}
    (h : ({u.val, v.val} : Finset α) ∈ K) : K.EdgePathRel u v :=
  edgePathRel_of_mem_face h (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

/-- Equivalence of `EdgePathRel` with `Relation.ReflTransGen K.Adj` on active vertices. -/
theorem edgePathRel_iff_adj [DecidableEq α] {K : PreAbstractSimplicialComplex α}
    {u v : K.vertices} :
    K.EdgePathRel u v ↔ Relation.ReflTransGen K.Adj u.val v.val := by
  rw [K.edgePathRel_def]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail hbc
  · intro h
    have hmem : ∀ (b : α), Relation.ReflTransGen K.Adj u.val b → ∀ (hb : b ∈ K.vertices),
        Relation.ReflTransGen (fun x y : K.vertices ↦ ({x.val, y.val} : Finset α) ∈ K)
          u ⟨b, hb⟩ := by
      intro b hab
      induction hab with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail y z _ hyz ih =>
        intro hb
        exact (ih hyz.left_mem_vertices).tail hyz
    exact hmem v.val h v.property

/-- The set `π_0(K)` of edge-path connected components of `K`. -/
abbrev SimplicialComponents (K : PreAbstractSimplicialComplex α) : Type u :=
  Quot K.EdgePathRel

@[simp] theorem simplicialComponents_mk_eq_iff {K : PreAbstractSimplicialComplex α}
    {u v : K.vertices} :
    Quot.mk K.EdgePathRel u = Quot.mk K.EdgePathRel v ↔ K.EdgePathRel u v := by
  have h : Relation.EqvGen K.EdgePathRel u v ↔ K.EdgePathRel u v :=
    (edgePathRel_equivalence K).eqvGen_iff
  exact ⟨fun hq ↦ h.mp (Quot.eqvGen_exact hq), fun he ↦ Quot.eqvGen_sound (h.mpr he)⟩

/-- Any two active vertices in a common simplex define the same component in `π_0(K)`. -/
theorem component_eq_of_mem_face {K : PreAbstractSimplicialComplex α} {σ : Finset α}
    (hσ : σ ∈ K) {u v : K.vertices} (hu : u.val ∈ σ) (hv : v.val ∈ σ) :
    Quot.mk K.EdgePathRel u = Quot.mk K.EdgePathRel v :=
  simplicialComponents_mk_eq_iff.mpr (edgePathRel_of_mem_face hσ hu hv)

/-- The connected-component subcomplex of `K` corresponding to `c : K.SimplicialComponents`. -/
def componentSubcomplex (K : PreAbstractSimplicialComplex α)
    (c : K.SimplicialComponents) : PreAbstractSimplicialComplex α where
  faces := {σ | ∃ hσ : σ ∈ K, ∀ (v : α) (hv : v ∈ σ),
    Quot.mk K.EdgePathRel ⟨v, mem_vertices_of_mem hσ hv⟩ = c}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, hc⟩
    refine ⟨(K.isRelLowerSet_faces hσ).1, fun τ hτ hne ↦
      ⟨(K.isRelLowerSet_faces hσ).2 hτ hne, fun v hv ↦ hc v (hτ hv)⟩⟩

theorem mem_componentSubcomplex {K : PreAbstractSimplicialComplex α}
    {c : K.SimplicialComponents} {σ : Finset α} :
    σ ∈ K.componentSubcomplex c ↔ ∃ hσ : σ ∈ K, ∀ (v : α) (hv : v ∈ σ),
      Quot.mk K.EdgePathRel ⟨v, mem_vertices_of_mem hσ hv⟩ = c := by
  rfl

theorem mem_componentSubcomplex_of_mem {K : PreAbstractSimplicialComplex α}
    {c : K.SimplicialComponents} {σ : Finset α} (hσ : σ ∈ K) {v : α} (hv : v ∈ σ)
    (hc : Quot.mk K.EdgePathRel ⟨v, mem_vertices_of_mem hσ hv⟩ = c) :
    σ ∈ K.componentSubcomplex c :=
  ⟨hσ, fun _ hw ↦ (component_eq_of_mem_face hσ hw hv).trans hc⟩

theorem componentSubcomplex_le (K : PreAbstractSimplicialComplex α)
    (c : K.SimplicialComponents) : K.componentSubcomplex c ≤ K :=
  fun _ h ↦ h.1

theorem mem_vertices_componentSubcomplex {K : PreAbstractSimplicialComplex α}
    {c : K.SimplicialComponents} {v : α} :
    v ∈ (K.componentSubcomplex c).vertices ↔
      ∃ hv : v ∈ K.vertices, Quot.mk K.EdgePathRel ⟨v, hv⟩ = c := by
  constructor
  · rintro ⟨hv, hmem⟩
    exact ⟨hv, hmem v (Finset.mem_singleton_self v)⟩
  · rintro ⟨hv, hc⟩
    exact mem_componentSubcomplex_of_mem hv (Finset.mem_singleton_self v) hc

/-- Every simplex of `K` belongs to a unique connected-component subcomplex. -/
theorem existsUnique_mem_componentSubcomplex {K : PreAbstractSimplicialComplex α} {σ : Finset α}
    (hσ : σ ∈ K) : ∃! c : K.SimplicialComponents, σ ∈ K.componentSubcomplex c := by
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  refine ⟨Quot.mk K.EdgePathRel ⟨v, mem_vertices_of_mem hσ hv⟩,
    mem_componentSubcomplex_of_mem hσ hv rfl, fun c' hc' ↦ ?_⟩
  exact (hc'.2 v hv).symm

/-- Distinct connected-component subcomplexes have disjoint face sets. -/
theorem componentSubcomplex_inf_eq_bot {K : PreAbstractSimplicialComplex α}
    {c₁ c₂ : K.SimplicialComponents} (hne : c₁ ≠ c₂) :
    K.componentSubcomplex c₁ ⊓ K.componentSubcomplex c₂ = ⊥ := by
  refine le_antisymm (fun σ hσ ↦ ?_) bot_le
  change σ ∈ K.componentSubcomplex c₁ ⊓ K.componentSubcomplex c₂ at hσ
  rw [mem_inf] at hσ
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ.1.1).1
  exact False.elim (hne ((hσ.1.2 v hv).symm.trans (hσ.2.2 v hv)))

theorem SimplicialMap.map_edgePathRel [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (f : SimplicialMap K L) {u v : K.vertices}
    (h : K.EdgePathRel u v) :
    L.EdgePathRel ⟨f u.val, f.map_mem_vertices u.property⟩ ⟨f v.val, f.map_mem_vertices
        v.property⟩ := by
  dsimp only [EdgePathRel] at h
  induction h with
  | refl => exact edgePathRel_refl _
  | @tail b c _ hbc ih =>
    refine ih.trans (edgePathRel_pair ?_)
    classical
    simpa [Finset.image_insert, Finset.image_singleton] using f.map_face hbc

/-- Functorial map `π_0(f) : π_0(K) → π_0(L)` induced by a simplicial map `f : K → L`. -/
def SimplicialMap.componentsMap [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} (f : SimplicialMap K L) :
    K.SimplicialComponents → L.SimplicialComponents :=
  Quot.lift (fun u ↦ Quot.mk L.EdgePathRel ⟨f u.val, f.map_mem_vertices u.property⟩)
    fun _ _ h ↦ Quot.sound (f.map_edgePathRel h)

@[simp] theorem SimplicialMap.componentsMap_mk [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) (u : K.vertices) :
    f.componentsMap (Quot.mk K.EdgePathRel u) =
      Quot.mk L.EdgePathRel ⟨f u.val, f.map_mem_vertices u.property⟩ := by
  rfl

@[simp] theorem SimplicialMap.componentsMap_id [DecidableEq α]
    (K : PreAbstractSimplicialComplex α) :
    (SimplicialMap.id K).componentsMap = _root_.id := by
  funext c
  rcases Quot.exists_rep c with ⟨u, rfl⟩
  simp only [SimplicialMap.componentsMap_mk, _root_.id]
  congr 1; apply Subtype.ext; simp

/-- Functoriality of `SimplicialMap.componentsMap` under composition. -/
theorem SimplicialMap.componentsMap_comp [DecidableEq β] [DecidableEq γ]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {P : PreAbstractSimplicialComplex γ} (g : SimplicialMap L P) (f : SimplicialMap K L) :
    (g.comp f).componentsMap = g.componentsMap ∘ f.componentsMap := by
  funext c
  rcases Quot.exists_rep c with ⟨u, rfl⟩
  simp only [Function.comp_apply, SimplicialMap.componentsMap_mk]
  congr 1; apply Subtype.ext; simp

/-- A pre-abstract simplicial complex is edge-path connected when it has at least one active
vertex and a single edge-path connected component. -/
def IsConnectedComplex (K : PreAbstractSimplicialComplex α) : Prop :=
  Nonempty K.vertices ∧ Subsingleton K.SimplicialComponents

theorem isConnectedComplex_iff (K : PreAbstractSimplicialComplex α) :
    K.IsConnectedComplex ↔ Nonempty K.vertices ∧ Subsingleton K.SimplicialComponents := by
  rfl

/-- Equivalence between `IsConnectedComplex` and `IsConnected`. -/
theorem isConnectedComplex_iff_isConnected [DecidableEq α] (K : PreAbstractSimplicialComplex α) :
    K.IsConnectedComplex ↔ K.IsConnected := by
  rw [isConnectedComplex_iff, isConnected_iff]
  constructor
  · rintro ⟨⟨u, hu⟩, hsub⟩
    refine ⟨⟨u, hu⟩, fun x hx y hy ↦ ?_⟩
    exact edgePathRel_iff_adj.mp (simplicialComponents_mk_eq_iff.mp
      (@Subsingleton.elim _ hsub (Quot.mk K.EdgePathRel ⟨x, hx⟩) (Quot.mk K.EdgePathRel ⟨y, hy⟩)))
  · rintro ⟨hne, hadj⟩
    refine ⟨Set.Nonempty.to_subtype hne, ⟨fun c₁ c₂ ↦ ?_⟩⟩
    rcases Quot.exists_rep c₁ with ⟨u, rfl⟩
    rcases Quot.exists_rep c₂ with ⟨v, rfl⟩
    exact simplicialComponents_mk_eq_iff.mpr (edgePathRel_iff_adj.mpr
        (hadj u.val u.property v.val v.property))

/-- Every simplicial cone is connected. -/
theorem IsCone.isConnectedComplex [DecidableEq α] {K : PreAbstractSimplicialComplex α} {v : α}
    (h : K.IsCone v) : K.IsConnectedComplex :=
  (K.isConnectedComplex_iff_isConnected).mpr h.isConnected

/-- Every connected-component subcomplex `K.componentSubcomplex c` is connected. -/
theorem isConnectedComplex_componentSubcomplex (K : PreAbstractSimplicialComplex α)
    (c : K.SimplicialComponents) : (K.componentSubcomplex c).IsConnectedComplex := by
  let Lc := K.componentSubcomplex c
  rcases Quot.exists_rep c with ⟨u₀, hc₀⟩
  refine ⟨⟨⟨u₀.val, mem_vertices_componentSubcomplex.mpr ⟨u₀.property, hc₀⟩⟩⟩, ⟨fun a b ↦ ?_⟩⟩
  rcases Quot.exists_rep a with ⟨u, rfl⟩
  rcases Quot.exists_rep b with ⟨v, rfl⟩
  apply simplicialComponents_mk_eq_iff.mpr
  have hu := mem_vertices_componentSubcomplex.mp u.property
  have hv := mem_vertices_componentSubcomplex.mp v.property
  have hrel : K.EdgePathRel ⟨u.val, hu.1⟩ ⟨v.val, hv.1⟩ :=
    simplicialComponents_mk_eq_iff.mp (hu.2.trans hv.2.symm)
  classical
  rw [K.edgePathRel_def] at hrel
  rw [Lc.edgePathRel_def]
  have hc_step : ∀ (y : K.vertices),
      Relation.ReflTransGen (fun p q : K.vertices ↦ ({p.val, q.val} : Finset α) ∈ K)
        ⟨u.val, hu.1⟩ y →
      ∀ (hy : Quot.mk K.EdgePathRel y = c),
      Relation.ReflTransGen
        (fun p q : Lc.vertices ↦ ({p.val, q.val} : Finset α) ∈ Lc)
        u ⟨y.val, mem_vertices_componentSubcomplex.mpr ⟨y.property, hy⟩⟩ := by
    intro y hxy
    induction hxy with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail p q _ hpq ih =>
      intro hy
      have hp_comp : Quot.mk K.EdgePathRel p = c :=
        (simplicialComponents_mk_eq_iff.mpr (edgePathRel_pair hpq)).trans hy
      refine (ih hp_comp).tail ?_
      exact mem_componentSubcomplex_of_mem hpq (Finset.mem_insert_self p.val {q.val}) hp_comp
  exact hc_step ⟨v.val, hv.1⟩ hrel hv.2

private def chainZeroToComponents (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] : K.OrientedChain G 0 →ₗ[ℤ] (K.SimplicialComponents →₀ G) :=
  liftOrientedChain
    (fun s ↦ AddMonoidHom.mk'
      (fun g ↦ Finsupp.single (Quot.mk K.EdgePathRel ⟨s 0, s.apply_mem_vertices 0⟩) g)
      fun a b ↦ by simp [Finsupp.single_add])
    (fun s σ g ↦ by
      have hσ : σ = 1 := Equiv.ext fun i ↦ Subsingleton.elim (α := Fin 1) (σ i) i
      subst hσ
      simp)

private theorem chainZeroToComponents_comp_boundary (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] :
    (chainZeroToComponents K G).comp (K.orientedBoundary G 0) = 0 := by
  refine orientedChain_ext fun e g ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, orientedBoundary_orientedSimplexChain,
    Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    map_add, map_neg]
  simp only [chainZeroToComponents, liftOrientedChain_apply, AddMonoidHom.mk'_apply]
  have hf0_mem : (e.face 0) 0 ∈ e.faceFinset := by
    rw [OrderedSimplex.face_apply]; exact e.mem_faceFinset.mpr ⟨_, rfl⟩
  have hf1_mem : (e.face 1) 0 ∈ e.faceFinset := by
    rw [OrderedSimplex.face_apply]; exact e.mem_faceFinset.mpr ⟨_, rfl⟩
  have hrel : Quot.mk K.EdgePathRel ⟨(e.face 0) 0, (e.face 0).apply_mem_vertices 0⟩ =
      Quot.mk K.EdgePathRel ⟨(e.face 1) 0, (e.face 1).apply_mem_vertices 0⟩ :=
    component_eq_of_mem_face e.faceFinset_mem hf0_mem hf1_mem
  rw [hrel, add_neg_cancel]

private def homologyZeroToComponents (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] : K.OrientedHomology G 0 →ₗ[ℤ] (K.SimplicialComponents →₀ G) :=
  Submodule.liftQ _ ((chainZeroToComponents K G).comp
    (LinearMap.ker (K.orientedOutBoundary G 0)).subtype)
    (fun ⟨_, _⟩ hxb ↦ by
      rcases LinearMap.mem_range.mp (Submodule.mem_comap.mp hxb) with ⟨y, hy⟩
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, ← hy]
      exact LinearMap.congr_fun (chainZeroToComponents_comp_boundary K G) y)

private def vertexToHomologyZero (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] (u : K.vertices) : G →ₗ[ℤ] K.OrientedHomology G 0 where
  toFun g := Submodule.Quotient.mk
    ⟨K.orientedSimplexChain G (OrderedSimplex.ofVertex u) g, LinearMap.mem_ker.mpr rfl⟩
  map_add' a b := by
    simp only [orientedSimplexChain_add]
    rfl
  map_smul' n g := by
    simp only [RingHom.id_apply, orientedSimplexChain_zsmul]
    rfl

private theorem vertexToHomologyZero_eq_of_edgeStep (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] {u v : K.vertices}
    (huv : by classical exact ({u.val, v.val} : Finset α) ∈ K) :
    vertexToHomologyZero K G u = vertexToHomologyZero K G v := by
  classical
  ext g
  by_cases heq : u.val = v.val
  · have hsub : u = v := Subtype.ext heq
    subst hsub
    rfl
  · let fn : Fin 2 → α := fun i ↦ if (i : ℕ) = 0 then u.val else v.val
    have hfn_inj : Function.Injective fn := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [fn]
    let e : K.OrderedSimplex 1 :=
      { toFun := fn
        injective' := hfn_inj
        map_univ_mem' := by
          have himg : Finset.univ.map ⟨fn, hfn_inj⟩ = ({u.val, v.val} : Finset α) := by
            ext x
            simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
              Fin.exists_fin_two, fn, Fin.val_zero, ite_true, Fin.val_one, Finset.mem_insert,
              Finset.mem_singleton]
            have h10 : ¬ (1 : ℕ) = 0 := by decide
            simp only [h10, ite_false]
            tauto
          exact himg ▸ huv }
    have hf0 : e.face 0 = OrderedSimplex.ofVertex v := by
      ext i; fin_cases i; simp [e, fn]
    have hf1 : e.face 1 = OrderedSimplex.ofVertex u := by
      ext i; fin_cases i; simp [e, fn]
    have hbd : K.orientedBoundary G 0 (K.orientedSimplexChain G e g) =
        K.orientedSimplexChain G (OrderedSimplex.ofVertex v) g -
          K.orientedSimplexChain G (OrderedSimplex.ofVertex u) g := by
      rw [orientedBoundary_orientedSimplexChain, Fin.sum_univ_two, Fin.val_zero, pow_zero,
        one_smul, Fin.val_one, pow_one, neg_one_smul, hf0, hf1, sub_eq_add_neg]
    dsimp only [vertexToHomologyZero, LinearMap.coe_mk, AddHom.coe_mk]
    symm
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, LinearMap.mem_range]
    exact ⟨K.orientedSimplexChain G e g, hbd⟩

private theorem vertexToHomologyZero_eq_of_edgePathRel (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] {u v : K.vertices} (h : K.EdgePathRel u v) :
    vertexToHomologyZero K G u = vertexToHomologyZero K G v := by
  dsimp only [EdgePathRel] at h
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (vertexToHomologyZero_eq_of_edgeStep K G hbc)

private def componentsToHomologyZero (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] : (K.SimplicialComponents →₀ G) →ₗ[ℤ] K.OrientedHomology G 0 :=
  Finsupp.lsum ℤ (Quot.lift (vertexToHomologyZero K G)
    fun _ _ h ↦ vertexToHomologyZero_eq_of_edgePathRel K G h)

/-- Canonical `ℤ`-linear isomorphism `H_0(K; G) ≃ₗ[ℤ] (π_0(K) →₀ G)`. -/
def orientedHomologyZeroEquiv (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] : K.OrientedHomology G 0 ≃ₗ[ℤ] (K.SimplicialComponents →₀ G) :=
  LinearEquiv.ofLinearMap
    (homologyZeroToComponents K G)
    (componentsToHomologyZero K G)
    (Finsupp.lhom_ext fun c g ↦ by
      rcases Quot.exists_rep c with ⟨u, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply, componentsToHomologyZero,
        Finsupp.lsum_single, vertexToHomologyZero, LinearMap.coe_mk, AddHom.coe_mk,
        homologyZeroToComponents, Submodule.liftQ_apply, Submodule.coe_subtype,
        chainZeroToComponents, liftOrientedChain_apply, AddMonoidHom.mk'_apply,
        OrderedSimplex.ofVertex_apply])
    (by
      apply Submodule.linearMap_qext
      let q₀ : K.OrientedChain G 0 →ₗ[ℤ] K.OrientedHomology G 0 :=
        { toFun := fun x ↦ Submodule.Quotient.mk ⟨x, LinearMap.mem_ker.mpr rfl⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hchain : (componentsToHomologyZero K G).comp (chainZeroToComponents K G) = q₀ := by
        refine orientedChain_ext fun s g ↦ ?_
        have hs : OrderedSimplex.ofVertex ⟨s 0, s.apply_mem_vertices 0⟩ = s := by
          ext i; fin_cases i; simp
        simp only [LinearMap.comp_apply, chainZeroToComponents, liftOrientedChain_apply,
          AddMonoidHom.mk'_apply, componentsToHomologyZero, Finsupp.lsum_single,
          vertexToHomologyZero, LinearMap.coe_mk, AddHom.coe_mk, hs]
        rfl
      apply LinearMap.ext
      rintro ⟨z, hz⟩
      exact LinearMap.congr_fun hchain z)

theorem orientedHomologyZeroEquiv_mk_orientedSimplexChain
    (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]
    (s : K.OrderedSimplex 0) (g : G) :
    K.orientedHomologyZeroEquiv G
        (Submodule.Quotient.mk ⟨K.orientedSimplexChain G s g, LinearMap.mem_ker.mpr rfl⟩) =
      Finsupp.single (Quot.mk K.EdgePathRel ⟨s 0, s.apply_mem_vertices 0⟩) g := by
  change homologyZeroToComponents K G
    (Submodule.Quotient.mk ⟨K.orientedSimplexChain G s g, LinearMap.mem_ker.mpr rfl⟩) = _
  simp [homologyZeroToComponents, chainZeroToComponents]

theorem orientedHomologyZeroEquiv_symm_single (K : PreAbstractSimplicialComplex α)
    (G : Type w) [AddCommGroup G] (u : K.vertices) (g : G) :
    (K.orientedHomologyZeroEquiv G).symm (Finsupp.single (Quot.mk K.EdgePathRel u) g) =
      Submodule.Quotient.mk
        ⟨K.orientedSimplexChain G (OrderedSimplex.ofVertex u) g, LinearMap.mem_ker.mpr rfl⟩ := by
  change componentsToHomologyZero K G (Finsupp.single (Quot.mk K.EdgePathRel u) g) = _
  simp [componentsToHomologyZero, vertexToHomologyZero]

/-- Naturality of `orientedHomologyZeroEquiv` under simplicial maps. -/
theorem orientedHomologyZeroEquiv_comp_orientedHomologyMap [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) (G : Type w) [AddCommGroup G] :
    (L.orientedHomologyZeroEquiv G).toLinearMap.comp (orientedHomologyMap f G 0) =
      (Finsupp.lmapDomain G ℤ f.componentsMap).comp
        (K.orientedHomologyZeroEquiv G).toLinearMap := by
  apply LinearMap.ext
  intro x
  rw [← (K.orientedHomologyZeroEquiv G).symm_apply_apply x]
  generalize K.orientedHomologyZeroEquiv G x = y
  induction y using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single c g =>
    rcases Quot.exists_rep c with ⟨u, rfl⟩
    change L.orientedHomologyZeroEquiv G
        (orientedHomologyMap f G 0
          ((K.orientedHomologyZeroEquiv G).symm (Finsupp.single (Quot.mk K.EdgePathRel u) g))) =
      Finsupp.mapDomain f.componentsMap
        (K.orientedHomologyZeroEquiv G
          ((K.orientedHomologyZeroEquiv G).symm (Finsupp.single (Quot.mk K.EdgePathRel u) g)))
    rw [K.orientedHomologyZeroEquiv_symm_single G u g,
      K.orientedHomologyZeroEquiv_mk_orientedSimplexChain G (OrderedSimplex.ofVertex u) g]
    have hu_of : (⟨(OrderedSimplex.ofVertex u) 0,
        (OrderedSimplex.ofVertex u).apply_mem_vertices 0⟩ : K.vertices) = u := by
      apply Subtype.ext; simp
    rw [hu_of, Finsupp.mapDomain_single (f := f.componentsMap), SimplicialMap.componentsMap_mk,
      orientedHomologyMap_mk, orientedChainMap_orientedSimplexChain]
    let fu : L.OrderedSimplex 0 := OrderedSimplex.ofVertex ⟨f u.val, f.map_mem_vertices u.property⟩
    have hfu : f ∘ (OrderedSimplex.ofVertex u : K.OrderedSimplex 0) = fu := by
      ext i; fin_cases i; simp [fu]
    have hmk : (⟨L.orientedTupleChain G (f ∘ OrderedSimplex.ofVertex u) g,
        map_mem_ker_orientedOutBoundary f G
          (x := K.orientedSimplexChain G (OrderedSimplex.ofVertex u) g)
          (LinearMap.mem_ker.mpr rfl)⟩ :
          LinearMap.ker (L.orientedOutBoundary G 0)) =
        ⟨L.orientedSimplexChain G fu g, LinearMap.mem_ker.mpr rfl⟩ := by
      apply Subtype.ext
      rw [hfu, orientedTupleChain_coe_orderedSimplex]
    rw [hmk, L.orientedHomologyZeroEquiv_mk_orientedSimplexChain]
    congr 2; apply Subtype.ext; simp [fu]

theorem orientedHomologyZeroEquiv_orientedHomologyMap [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) (G : Type w) [AddCommGroup G] (x : K.OrientedHomology G 0) :
    L.orientedHomologyZeroEquiv G (orientedHomologyMap f G 0 x) =
      Finsupp.mapDomain f.componentsMap (K.orientedHomologyZeroEquiv G x) :=
  LinearMap.congr_fun (orientedHomologyZeroEquiv_comp_orientedHomologyMap f G) x

/-- For a connected complex `K`, `H_0(K; G) ≃ₗ[ℤ] G` via augmentation of vertex coefficients. -/
def IsConnectedComplex.orientedHomologyZeroEquiv {K : PreAbstractSimplicialComplex α}
    (hK : K.IsConnectedComplex) (G : Type w) [AddCommGroup G] :
    K.OrientedHomology G 0 ≃ₗ[ℤ] G :=
  let c₀ : K.SimplicialComponents := Quot.mk K.EdgePathRel (Classical.choice hK.1)
  let _ : Subsingleton K.SimplicialComponents := hK.2
  (K.orientedHomologyZeroEquiv G).trans
    { toFun := fun φ ↦ φ c₀
      invFun := fun g ↦ Finsupp.single c₀ g
      left_inv := fun φ ↦ by
        ext c
        rw [Subsingleton.elim c c₀, Finsupp.single_eq_same]
      right_inv := fun g ↦ Finsupp.single_eq_same
      map_add' := fun φ ψ ↦ add_apply φ ψ c₀
      map_smul' := fun n φ ↦ smul_apply φ n c₀ }

theorem IsConnectedComplex.orientedHomologyZeroEquiv_mk_orientedSimplexChain
    {K : PreAbstractSimplicialComplex α} (hK : K.IsConnectedComplex) (G : Type w)
    [AddCommGroup G] (s : K.OrderedSimplex 0) (g : G) :
    hK.orientedHomologyZeroEquiv G
        (Submodule.Quotient.mk ⟨K.orientedSimplexChain G s g, LinearMap.mem_ker.mpr rfl⟩) =
      g := by
  let c₀ : K.SimplicialComponents := Quot.mk K.EdgePathRel (Classical.choice hK.1)
  change (K.orientedHomologyZeroEquiv G
    (Submodule.Quotient.mk ⟨K.orientedSimplexChain G s g, LinearMap.mem_ker.mpr rfl⟩)) c₀ = g
  rw [K.orientedHomologyZeroEquiv_mk_orientedSimplexChain]
  have _ : Subsingleton K.SimplicialComponents := hK.2
  rw [Subsingleton.elim (Quot.mk K.EdgePathRel ⟨s 0, s.apply_mem_vertices 0⟩) c₀,
    Finsupp.single_eq_same]
end ComponentsAndZeroHomology

/-! ### 4. Dimensional vanishing, freeness, finite generation, and rank API -/

section VanishingFreenessAndRank
variable {α : Type u}

/-- If every face of `K` has cardinality at most `q`, then `K` has no ordered `q`-simplices. -/
theorem isEmpty_orderedSimplex_of_card_le {K : PreAbstractSimplicialComplex α} {q : ℕ}
    (hdim : ∀ σ ∈ K, σ.card ≤ q) : IsEmpty (K.OrderedSimplex q) :=
  ⟨fun s ↦ by
    have hc := hdim s.faceFinset s.faceFinset_mem
    rw [s.card_faceFinset] at hc
    omega⟩

/-- If every face of `K` has cardinality at most `q`, then `C_q(K; G) = 0`. -/
theorem subsingleton_orientedChain_of_card_le {K : PreAbstractSimplicialComplex α}
    (G : Type w) [AddCommGroup G] {q : ℕ} (hdim : ∀ σ ∈ K, σ.card ≤ q) :
    Subsingleton (K.OrientedChain G q) := by
  have _ : IsEmpty (K.OrderedSimplex q) := isEmpty_orderedSimplex_of_card_le hdim
  exact (Submodule.mkQ_surjective _).subsingleton

/-- If every face of `K` has cardinality at most `q`, then `H_q(K; G) = 0`. -/
theorem subsingleton_orientedHomology_of_card_le {K : PreAbstractSimplicialComplex α}
    (G : Type w) [AddCommGroup G] {q : ℕ} (hdim : ∀ σ ∈ K, σ.card ≤ q) :
    Subsingleton (K.OrientedHomology G q) := by
  have _ : Subsingleton (K.OrientedChain G q) := subsingleton_orientedChain_of_card_le G hdim
  exact (Submodule.mkQ_surjective _).subsingleton

/-- If every face of `K` has cardinality at most `q`, then `H^q(K; G) = 0`. -/
theorem subsingleton_orientedCohomology_of_card_le {K : PreAbstractSimplicialComplex α}
    (G : Type w) [AddCommGroup G] {q : ℕ} (hdim : ∀ σ ∈ K, σ.card ≤ q) :
    Subsingleton (K.OrientedCohomology G q) := by
  have _ : Subsingleton (K.OrientedChain ℤ q) := subsingleton_orientedChain_of_card_le ℤ hdim
  have _ : Subsingleton (K.OrientedCochain G q) :=
    ⟨fun φ ψ ↦ LinearMap.ext fun c ↦ by rw [Subsingleton.elim c 0, map_zero, map_zero]⟩
  exact (Submodule.mkQ_surjective _).subsingleton

/-- Dimensional vanishing in chains, homology, and cohomology simultaneously. -/
theorem subsingleton_oriented_of_card_le {K : PreAbstractSimplicialComplex α}
    (G : Type w) [AddCommGroup G] {q : ℕ} (hdim : ∀ σ ∈ K, σ.card ≤ q) :
    Subsingleton (K.OrientedChain G q) ∧ Subsingleton (K.OrientedHomology G q) ∧
      Subsingleton (K.OrientedCohomology G q) :=
  ⟨subsingleton_orientedChain_of_card_le G hdim, subsingleton_orientedHomology_of_card_le G hdim,
    subsingleton_orientedCohomology_of_card_le G hdim⟩

/-- Integral oriented simplicial chain groups `C_q(K; ℤ)` are free `ℤ`-modules. -/
instance instModuleFreeOrientedChainInt (K : PreAbstractSimplicialComplex α) (q : ℕ) :
    Module.Free ℤ (K.OrientedChain ℤ q) := by
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  exact Module.Free.of_equiv' inferInstance (K.orientedChainEquivFaceCell ℤ q).symm

/-- On a complex with finitely many active vertices, `K.OrderedSimplex q` is finite. -/
instance instFiniteOrderedSimplex (K : PreAbstractSimplicialComplex α) [Finite K.vertices]
    (q : ℕ) : Finite (K.OrderedSimplex q) :=
  Finite.of_injective (fun s (i : Fin (q + 1)) ↦ (⟨s i, s.apply_mem_vertices i⟩ : K.vertices))
    fun _ _ h ↦ OrderedSimplex.ext fun i ↦ congrArg Subtype.val (congrFun h i)

/-- On a complex with finitely many active vertices, `C_q(K; ℤ)` is finitely generated. -/
instance instModuleFiniteOrientedChainInt (K : PreAbstractSimplicialComplex α) [Finite K.vertices]
    (q : ℕ) : Module.Finite ℤ (K.OrientedChain ℤ q) :=
  Module.Finite.of_surjective (Submodule.mkQ (K.orientRel ℤ q)) (Submodule.mkQ_surjective _)

/-- On a complex with finitely many active vertices, `H_q(K; ℤ)` is finitely generated. -/
instance instModuleFiniteOrientedHomologyInt (K : PreAbstractSimplicialComplex α)
    [Finite K.vertices] (q : ℕ) : Module.Finite ℤ (K.OrientedHomology ℤ q) :=
  have _ : IsNoetherian ℤ (K.OrientedChain ℤ q) :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ _
  Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)

/-- On a complex with finitely many active vertices, `π_0(K)` is finite. -/
instance instFiniteSimplicialComponents (K : PreAbstractSimplicialComplex α) [Finite K.vertices] :
    Finite K.SimplicialComponents :=
  Finite.of_surjective (Quot.mk K.EdgePathRel) Quot.mk_surjective

/-- For `K` with finitely many active vertices, `rank H_0(K; ℤ) = |π_0(K)|`. -/
theorem finrank_orientedHomology_zero (K : PreAbstractSimplicialComplex α) [Finite K.vertices] :
    Module.finrank ℤ (K.OrientedHomology ℤ 0) = Nat.card K.SimplicialComponents := by
  let _ := Fintype.ofFinite K.SimplicialComponents
  rw [(K.orientedHomologyZeroEquiv ℤ).finrank_eq, Module.finrank_finsupp_self,
    Nat.card_eq_fintype_card]

theorem finrank_orientedHomology_zero_fintype (K : PreAbstractSimplicialComplex α)
    [Fintype K.SimplicialComponents] :
    Module.finrank ℤ (K.OrientedHomology ℤ 0) = Fintype.card K.SimplicialComponents := by
  rw [(K.orientedHomologyZeroEquiv ℤ).finrank_eq, Module.finrank_finsupp_self]

/-- Zeroth integral oriented homology `H_0(K; ℤ)` is always a free `ℤ`-module. -/
theorem moduleFree_orientedHomology_zero (K : PreAbstractSimplicialComplex α) :
    Module.Free ℤ (K.OrientedHomology ℤ 0) :=
  Module.Free.of_equiv' inferInstance (K.orientedHomologyZeroEquiv ℤ).symm

/-- First integral oriented homology `H_1(K; ℤ)` is free for at-most-1-dimensional complexes. -/
theorem moduleFree_orientedHomology_one_of_card_le_two {K : PreAbstractSimplicialComplex α}
    (hdim : ∀ σ ∈ K, σ.card ≤ 2) : Module.Free ℤ (K.OrientedHomology ℤ 1) := by
  have _ : Subsingleton (K.OrientedChain ℤ 2) := subsingleton_orientedChain_of_card_le ℤ hdim
  have hrange : (LinearMap.range (K.orientedBoundary ℤ 1)).comap
      (LinearMap.ker (K.orientedOutBoundary ℤ 1)).subtype = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨z, hz⟩ hmem
    rcases LinearMap.mem_range.mp (Submodule.mem_comap.mp hmem) with ⟨y, hy⟩
    have hy0 : y = 0 := Subsingleton.elim y 0
    subst hy0
    apply Subtype.ext
    simpa using hy.symm
  have _ : Module.Free ℤ (LinearMap.ker (K.orientedOutBoundary ℤ 1)) :=
    Submodule.free_of_isPrincipalIdealRing _
  exact Module.Free.of_equiv' inferInstance (Submodule.quotEquivOfEqBot _ hrange).symm

/-- Every integral oriented homology group `H_q(K; ℤ)` of an at-most-1-dimensional complex is
a free `ℤ`-module. -/
theorem moduleFree_orientedHomology_of_card_le_two {K : PreAbstractSimplicialComplex α}
    (hdim : ∀ σ ∈ K, σ.card ≤ 2) : ∀ q : ℕ, Module.Free ℤ (K.OrientedHomology ℤ q)
  | 0 => moduleFree_orientedHomology_zero K
  | 1 => moduleFree_orientedHomology_one_of_card_le_two hdim
  | q + 2 => by
    have _ : Subsingleton (K.OrientedHomology ℤ (q + 2)) :=
      subsingleton_orientedHomology_of_card_le ℤ fun σ hσ ↦ (hdim σ hσ).trans (by omega)
    exact inferInstance
end VanishingFreenessAndRank

/-! ### 5. Universal Coefficient Theorem for free homology and self-duality -/

section UniversalCoefficients
variable {α : Type u} {β : Type v}

private def kroneckerCocycleMap (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] (q : ℕ) :
    LinearMap.ker (K.orientedCoboundary G q) →ₗ[ℤ] (K.OrientedHomology ℤ q →ₗ[ℤ] G) where
  toFun φ := Submodule.liftQ _ (φ.val.domRestrict (LinearMap.ker (K.orientedOutBoundary ℤ q)))
    (fun ⟨z, _⟩ hzb ↦ by
      rcases LinearMap.mem_range.mp (Submodule.mem_comap.mp hzb) with ⟨y, hy⟩
      simp only [Submodule.coe_subtype] at hy
      simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply]
      rw [← hy, ← K.orientedCoboundary_apply]
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp φ.property) y)
  map_add' φ ψ := by
    apply Submodule.linearMap_qext
    apply LinearMap.ext; rintro ⟨z, hz⟩; rfl
  map_smul' n φ := by
    apply Submodule.linearMap_qext
    apply LinearMap.ext; rintro ⟨z, hz⟩; rfl

/-- The Kronecker pairing `κ_q : H^q(K; G) → \mathrm{Hom}_{\mathbb{Z}}(H_q(K; \mathbb{Z}), G)`. -/
def kroneckerMap (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]
    (q : ℕ) : K.OrientedCohomology G q →ₗ[ℤ] (K.OrientedHomology ℤ q →ₗ[ℤ] G) :=
  Submodule.liftQ _ (kroneckerCocycleMap K G q)
    (fun ⟨φ, _⟩ hφb ↦ by
      rcases LinearMap.mem_range.mp (Submodule.mem_comap.mp hφb) with ⟨ψ, hψ⟩
      simp only [Submodule.coe_subtype] at hψ
      rw [LinearMap.mem_ker]
      apply Submodule.linearMap_qext
      apply LinearMap.ext
      rintro ⟨z, hz⟩
      change φ z = 0
      cases q with
      | zero =>
        rw [orientedInCoboundary_zero, LinearMap.zero_apply] at hψ
        rw [← hψ, LinearMap.zero_apply]
      | succ r =>
        rw [orientedInCoboundary_succ] at hψ
        rw [orientedOutBoundary_succ] at hz
        have hz' : K.orientedBoundary ℤ r z = 0 := LinearMap.mem_ker.mp hz
        rw [← hψ, orientedCoboundary_apply, hz', map_zero])

@[simp] theorem kroneckerMap_mk (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] (q : ℕ) (φ : LinearMap.ker (K.orientedCoboundary G q))
    (z : LinearMap.ker (K.orientedOutBoundary ℤ q)) :
    K.kroneckerMap G q (Submodule.Quotient.mk φ) (Submodule.Quotient.mk z) = φ.val z.val := by
  rfl

/-- Naturality of the Kronecker pairing under simplicial maps. -/
theorem kroneckerMap_orientedCohomologyMap [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) (G : Type w) [AddCommGroup G] (q : ℕ)
    (x : L.OrientedCohomology G q) (y : K.OrientedHomology ℤ q) :
    K.kroneckerMap G q (orientedCohomologyMap f G q x) y =
      L.kroneckerMap G q x (orientedHomologyMap f ℤ q y) := by
  rcases Submodule.Quotient.mk_surjective _ x with ⟨φ, rfl⟩
  rcases Submodule.Quotient.mk_surjective _ y with ⟨z, rfl⟩
  rw [orientedCohomologyMap_mk, orientedHomologyMap_mk, kroneckerMap_mk, kroneckerMap_mk]
  rfl

theorem kroneckerMap_comp_orientedCohomologyMap [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) (G : Type w) [AddCommGroup G] (q : ℕ) :
    (K.kroneckerMap G q).comp (orientedCohomologyMap f G q) =
      (LinearMap.lcomp ℤ G (orientedHomologyMap f ℤ q)).comp (L.kroneckerMap G q) := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
  exact kroneckerMap_orientedCohomologyMap f G q x y

private theorem exists_retraction_ker_orientedOutBoundary
    (K : PreAbstractSimplicialComplex α) (q : ℕ) :
    ∃ ρ : K.OrientedChain ℤ q →ₗ[ℤ] LinearMap.ker (K.orientedOutBoundary ℤ q),
      ρ.comp (LinearMap.ker (K.orientedOutBoundary ℤ q)).subtype = LinearMap.id := by
  cases q with
  | zero =>
    refine ⟨{ toFun := fun c ↦ ⟨c, LinearMap.mem_ker.mpr rfl⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }, by apply LinearMap.ext; intro; rfl⟩
  | succ r =>
    let B := LinearMap.range (K.orientedBoundary ℤ r)
    have _ : Module.Free ℤ B := Submodule.free_of_isPrincipalIdealRing B
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective
      (K.orientedBoundary ℤ r).rangeRestrict (LinearMap.range_rangeRestrict _)
    have hs_eval : ∀ b : B, K.orientedBoundary ℤ r (s b) = b.val := fun b ↦
      congrArg Subtype.val (LinearMap.congr_fun hs b)
    refine ⟨{ toFun := fun c ↦ ⟨c - s ((K.orientedBoundary ℤ r).rangeRestrict c), by
                rw [LinearMap.mem_ker, orientedOutBoundary_succ, map_sub,
                  hs_eval ((K.orientedBoundary ℤ r).rangeRestrict c)]
                exact sub_self _⟩
              map_add' := fun a b ↦ Subtype.ext (by simp [map_add]; abel)
              map_smul' := fun n a ↦ Subtype.ext (by simp [map_smul, smul_sub]) }, ?_⟩
    apply LinearMap.ext; rintro ⟨z, hz⟩
    rw [orientedOutBoundary_succ] at hz
    have hz' : K.orientedBoundary ℤ r z = 0 := LinearMap.mem_ker.mp hz
    have hrr : (K.orientedBoundary ℤ r).rangeRestrict z = 0 := Subtype.ext hz'
    simp [hrr]

/-- The Kronecker pairing `κ_q : H^q(K; G) → \mathrm{Hom}_{\mathbb{Z}}(H_q(K; \mathbb{Z}), G)`
is surjective in every degree `q`. -/
theorem kroneckerMap_surjective (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] (q : ℕ) : Function.Surjective (K.kroneckerMap G q) := by
  intro α
  obtain ⟨ρ, hρ⟩ := exists_retraction_ker_orientedOutBoundary K q
  let π : LinearMap.ker (K.orientedOutBoundary ℤ q) →ₗ[ℤ] K.OrientedHomology ℤ q :=
    Submodule.mkQ _
  let φ : K.OrientedCochain G q := α.comp (π.comp ρ)
  have hφ : φ ∈ LinearMap.ker (K.orientedCoboundary G q) := by
    rw [LinearMap.mem_ker]
    apply LinearMap.ext; intro y
    have hyZ : K.orientedBoundary ℤ q y ∈ LinearMap.ker (K.orientedOutBoundary ℤ q) :=
      K.orientedBoundary_le_ker_orientedOutBoundary ℤ q ⟨y, rfl⟩
    have hρy : ρ (K.orientedBoundary ℤ q y) = ⟨K.orientedBoundary ℤ q y, hyZ⟩ :=
      LinearMap.congr_fun hρ ⟨K.orientedBoundary ℤ q y, hyZ⟩
    have hπy : π ⟨K.orientedBoundary ℤ q y, hyZ⟩ = 0 := by
      dsimp only [π]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact ⟨y, rfl⟩
    simp only [orientedCoboundary_apply, LinearMap.zero_apply, φ, LinearMap.comp_apply, hρy,
      hπy, map_zero]
  refine ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, ?_⟩
  apply Submodule.linearMap_qext
  apply LinearMap.ext; rintro ⟨z, hz⟩
  have hρz : ρ z = ⟨z, hz⟩ := LinearMap.congr_fun hρ ⟨z, hz⟩
  change φ z = α (Submodule.Quotient.mk ⟨z, hz⟩)
  simp only [φ, LinearMap.comp_apply, hρz]
  rfl

private theorem kroneckerMap_injective_zero (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] : Function.Injective (K.kroneckerMap G 0) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases Submodule.Quotient.mk_surjective _ x with ⟨φ, rfl⟩
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range]
  refine ⟨PUnit.unit, ?_⟩
  rw [orientedInCoboundary_zero, LinearMap.zero_apply]
  apply LinearMap.ext; intro c
  exact (LinearMap.congr_fun hx
    (Submodule.Quotient.mk ⟨c, LinearMap.mem_ker.mpr rfl⟩)).symm

private theorem kroneckerMap_injective_succ (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] (r : ℕ) [Module.Free ℤ (K.OrientedHomology ℤ r)] :
    Function.Injective (K.kroneckerMap G (r + 1)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases Submodule.Quotient.mk_surjective _ x with ⟨φ, rfl⟩
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range,
    orientedInCoboundary_succ]
  let Zr := LinearMap.ker (K.orientedOutBoundary ℤ r)
  let Br := LinearMap.range (K.orientedBoundary ℤ r)
  have _ : Module.Free ℤ Br := Submodule.free_of_isPrincipalIdealRing Br
  obtain ⟨sB, hsB⟩ := LinearMap.exists_rightInverse_of_surjective
    (K.orientedBoundary ℤ r).rangeRestrict (LinearMap.range_rangeRestrict _)
  have hsB_eval : ∀ b : Br, K.orientedBoundary ℤ r (sB b) = b.val := fun b ↦
    congrArg Subtype.val (LinearMap.congr_fun hsB b)
  let πr : Zr →ₗ[ℤ] K.OrientedHomology ℤ r := Submodule.mkQ _
  obtain ⟨t, ht⟩ := LinearMap.exists_rightInverse_of_surjective πr
    (Submodule.range_mkQ _)
  let pB : Zr →ₗ[ℤ] Br :=
    { toFun := fun z ↦
        ⟨(z - t (πr z)).val, by
          have ht_eval : πr (t (πr z)) = πr z := LinearMap.congr_fun ht (πr z)
          have hker : z - t (πr z) ∈ LinearMap.ker πr := by
            rw [LinearMap.mem_ker, map_sub, ht_eval, sub_self]
          rw [Submodule.ker_mkQ] at hker
          exact Submodule.mem_comap.mp hker⟩
      map_add' := fun a b ↦ Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun n a ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
  have hpB_eval : ∀ b : Br,
      pB ⟨b.val, K.orientedBoundary_le_ker_orientedOutBoundary ℤ r b.property⟩ = b := fun b ↦ by
    apply Subtype.ext
    have hπb : πr ⟨b.val, K.orientedBoundary_le_ker_orientedOutBoundary ℤ r b.property⟩ = 0 := by
      dsimp only [πr]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact b.property
    simp [pB, hπb]
  obtain ⟨ρr, hρr⟩ := exists_retraction_ker_orientedOutBoundary K r
  refine ⟨φ.val.comp (sB.comp (pB.comp ρr)), ?_⟩
  apply LinearMap.ext; intro y
  let b : Br := (K.orientedBoundary ℤ r).rangeRestrict y
  have hy_sub : y - sB b ∈ LinearMap.ker (K.orientedOutBoundary ℤ (r + 1)) := by
    rw [LinearMap.mem_ker, orientedOutBoundary_succ, map_sub, hsB_eval b]
    exact sub_self _
  have hφ_sub : φ.val (y - sB b) = 0 :=
    LinearMap.congr_fun hx (Submodule.Quotient.mk ⟨y - sB b, hy_sub⟩)
  have hρ_b : ρr (K.orientedBoundary ℤ r y) =
      ⟨b.val, K.orientedBoundary_le_ker_orientedOutBoundary ℤ r b.property⟩ :=
    LinearMap.congr_fun hρr ⟨b.val, K.orientedBoundary_le_ker_orientedOutBoundary ℤ r b.property⟩
  change φ.val (sB (pB (ρr (K.orientedBoundary ℤ r y)))) = φ.val y
  rw [hρ_b, hpB_eval b]
  rw [map_sub] at hφ_sub
  exact (eq_of_sub_eq_zero hφ_sub).symm

theorem kroneckerMap_bijective_zero (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] : Function.Bijective (K.kroneckerMap G 0) :=
  ⟨kroneckerMap_injective_zero K G, K.kroneckerMap_surjective G 0⟩

theorem kroneckerMap_bijective_succ (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] (r : ℕ) [Module.Free ℤ (K.OrientedHomology ℤ r)] :
    Function.Bijective (K.kroneckerMap G (r + 1)) :=
  ⟨kroneckerMap_injective_succ K G r, K.kroneckerMap_surjective G (r + 1)⟩

/-- Universal Coefficient isomorphism in degree `0`: `H^0(K; G) ≃ₗ[ℤ] Hom(H_0(K; ℤ), G)`. -/
def kroneckerEquivZero (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G] :
    K.OrientedCohomology G 0 ≃ₗ[ℤ] (K.OrientedHomology ℤ 0 →ₗ[ℤ] G) :=
  LinearEquiv.ofBijective (K.kroneckerMap G 0) (K.kroneckerMap_bijective_zero G)

theorem kroneckerEquivZero_apply (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] (x : K.OrientedCohomology G 0) :
    K.kroneckerEquivZero G x = K.kroneckerMap G 0 x := by
  rfl

/-- Universal Coefficient isomorphism in degree `r + 1` when `H_r(K; ℤ)` is free. -/
def kroneckerEquivSucc (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]
    (r : ℕ) [Module.Free ℤ (K.OrientedHomology ℤ r)] :
    K.OrientedCohomology G (r + 1) ≃ₗ[ℤ] (K.OrientedHomology ℤ (r + 1) →ₗ[ℤ] G) :=
  LinearEquiv.ofBijective (K.kroneckerMap G (r + 1)) (K.kroneckerMap_bijective_succ G r)

theorem kroneckerEquivSucc_apply (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] (r : ℕ) [Module.Free ℤ (K.OrientedHomology ℤ r)]
    (x : K.OrientedCohomology G (r + 1)) :
    K.kroneckerEquivSucc G r x = K.kroneckerMap G (r + 1) x := by
  rfl

/-- Universal Coefficient isomorphism `H^q(K; G) ≃ₗ[ℤ] Hom(H_q(K; ℤ), G)` when `q = 0` or
`q = r + 1` with `H_r(K; ℤ)` free. -/
def kroneckerEquivOfFree (K : PreAbstractSimplicialComplex α) (G : Type w) [AddCommGroup G]
    (q : ℕ) (hq : ∀ r, q = r + 1 → Module.Free ℤ (K.OrientedHomology ℤ r)) :
    K.OrientedCohomology G q ≃ₗ[ℤ] (K.OrientedHomology ℤ q →ₗ[ℤ] G) :=
  LinearEquiv.ofBijective (K.kroneckerMap G q)
    (match q with
    | 0 => K.kroneckerMap_bijective_zero G
    | r + 1 =>
      let _ : Module.Free ℤ (K.OrientedHomology ℤ r) := hq r rfl
      K.kroneckerMap_bijective_succ G r)

@[simp] theorem kroneckerEquivOfFree_apply (K : PreAbstractSimplicialComplex α) (G : Type w)
    [AddCommGroup G] (q : ℕ) (hq : ∀ r, q = r + 1 → Module.Free ℤ (K.OrientedHomology ℤ r))
    (x : K.OrientedCohomology G q) :
    K.kroneckerEquivOfFree G q hq x = K.kroneckerMap G q x := by
  rfl

/-- Finite free `ℤ`-self-duality in degree `0`: `H_0(K; ℤ) ≃ₗ[ℤ] H^0(K; ℤ)`. -/
def orientedHomologyEquivOrientedCohomologyZero (K : PreAbstractSimplicialComplex α)
    [Finite K.vertices] : K.OrientedHomology ℤ 0 ≃ₗ[ℤ] K.OrientedCohomology ℤ 0 :=
  have _ : Module.Free ℤ (K.OrientedHomology ℤ 0) := moduleFree_orientedHomology_zero K
  (Module.Free.chooseBasis ℤ (K.OrientedHomology ℤ 0)).toDualEquiv.trans
    (K.kroneckerEquivZero ℤ).symm

/-- Finite free `ℤ`-self-duality `H_q(K; ℤ) ≃ₗ[ℤ] H^q(K; ℤ)` when `K` has finitely many active
vertices, `H_q(K; ℤ)` is free, and (for `q = r + 1`) `H_r(K; ℤ)` is free. -/
def orientedHomologyEquivOrientedCohomologyOfFree (K : PreAbstractSimplicialComplex α)
    [Finite K.vertices] (q : ℕ) [Module.Free ℤ (K.OrientedHomology ℤ q)]
    (hq : ∀ r, q = r + 1 → Module.Free ℤ (K.OrientedHomology ℤ r)) :
    K.OrientedHomology ℤ q ≃ₗ[ℤ] K.OrientedCohomology ℤ q :=
  (Module.Free.chooseBasis ℤ (K.OrientedHomology ℤ q)).toDualEquiv.trans
    (K.kroneckerEquivOfFree ℤ q hq).symm

/-- Finite free `ℤ`-self-duality in all degrees for at-most-1-dimensional finite complexes. -/
def orientedHomologyEquivOrientedCohomologyOfCardLeTwo (K : PreAbstractSimplicialComplex α)
    [Finite K.vertices] (hdim : ∀ σ ∈ K, σ.card ≤ 2) (q : ℕ) :
    K.OrientedHomology ℤ q ≃ₗ[ℤ] K.OrientedCohomology ℤ q :=
  have _ : Module.Free ℤ (K.OrientedHomology ℤ q) :=
    moduleFree_orientedHomology_of_card_le_two hdim q
  K.orientedHomologyEquivOrientedCohomologyOfFree q fun r _ ↦
    moduleFree_orientedHomology_of_card_le_two hdim r
end UniversalCoefficients

/-! ### 6. Concrete `Fin 3` cohomology and rank witnesses -/

section FinThreeWitnesses

/-- The empty precomplex `⊥` on `Fin 3` has trivial oriented cohomology in every degree. -/
theorem subsingleton_orientedCohomology_bot_fin_three (G : Type w) [AddCommGroup G] (q : ℕ) :
    Subsingleton ((⊥ : PreAbstractSimplicialComplex (Fin 3)).OrientedCohomology G q) :=
  subsingleton_orientedCohomology_of_card_le G fun _ h ↦ False.elim h

/-- The filled triangle `⊤` on `Fin 3` has trivial positive-degree oriented cohomology. -/
theorem subsingleton_orientedCohomology_top_fin_three_succ (G : Type w) [AddCommGroup G] (q : ℕ) :
    Subsingleton
      ((⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex.OrientedCohomology
        G (q + 1)) := by
  have hcone : (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex.IsCone 0 :=
    ⟨by simp [TauCeti.AbstractSimplicialComplex.mem_top_iff],
      fun _ _ ↦ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty _ _)⟩
  exact hcone.subsingleton_orientedCohomology_succ G q

/-- The hollow triangle `AbstractSimplicialComplex.standardSuccSimplexBoundary 1` on `Fin 3` has
nontrivial `H^1(-; ℤ)`. -/
theorem nontrivial_orientedCohomology_hollowTriangle_fin_three_one :
    Nontrivial
      ((AbstractSimplicialComplex.standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex
        |>.OrientedCohomology ℤ 1) := by
  let K :=
    (AbstractSimplicialComplex.standardSuccSimplexBoundary 1).toPreAbstractSimplicialComplex
  have hdim : ∀ σ ∈ K, σ.card ≤ 2 := by
    intro σ hσ
    have hlt := Finset.card_lt_card
      (AbstractSimplicialComplex.mem_standardSuccSimplexBoundary_iff.mp hσ).2
    rw [Finset.card_fin] at hlt
    omega
  have _ : Nontrivial (K.OrientedHomology ℤ 1) :=
    nontrivial_orientedHomology_hollowTriangle_fin_three_one
  exact (K.orientedHomologyEquivOrientedCohomologyOfCardLeTwo hdim 1).toEquiv.symm.nontrivial

/-- The discrete `3`-vertex complex on `Fin 3` satisfies `Module.finrank ℤ H_0(-; ℤ) = 3`. -/
theorem finrank_orientedHomology_zero_bot_asc_fin_three :
    Module.finrank ℤ
      ((⊥ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex.OrientedHomology
        ℤ 0) = 3 := by
  let K := (⊥ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex
  rw [K.finrank_orientedHomology_zero]
  have hv : ∀ x : Fin 3, x ∈ K.vertices := fun x ↦
    TauCeti.AbstractSimplicialComplex.mem_bot.mpr ⟨x, rfl⟩
  let f : Fin 3 → K.SimplicialComponents := fun x ↦ Quot.mk K.EdgePathRel ⟨x, hv x⟩
  have hrel_eq : ∀ u v : K.vertices, K.EdgePathRel u v → u.val = v.val := by
    intro u v huv
    rw [K.edgePathRel_def] at huv
    induction huv with
    | refl => rfl
    | @tail y z _ hyz ih =>
      rw [ih]
      obtain ⟨w, hw⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hyz
      have h1 : y.val ∈ ({w} : Finset (Fin 3)) := hw ▸ Finset.mem_insert_self y.val {z.val}
      have h2 : z.val ∈ ({w} : Finset (Fin 3)) :=
        hw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z.val)
      exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      exact hrel_eq ⟨a, hv a⟩ ⟨b, hv b⟩ (simplicialComponents_mk_eq_iff.mp hab)
    · intro c
      rcases Quot.exists_rep c with ⟨u, rfl⟩
      exact ⟨u.val, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij).symm, Nat.card_eq_fintype_card, Fintype.card_fin]
end FinThreeWitnesses

end PreAbstractSimplicialComplex
