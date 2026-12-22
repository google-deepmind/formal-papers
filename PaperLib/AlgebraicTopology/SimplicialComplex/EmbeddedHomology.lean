/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Ordered Precomplex Chains, Infimum and Supremum Subcomplexes, and Embedded Homology

This module develops ordered simplicial chain complexes and simplicial homology on
`PreAbstractSimplicialComplex`, together with the Bressan–Li–Ren–Wu theory of infimum and supremum
sub-chain complexes and embedded homology over arbitrary associative unital rings. All definitions
and theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PreAbstractSimplicialComplex.OrderedCell`, `PreAbstractSimplicialComplex.OrderedCell.toTopCell`,
  `PreAbstractSimplicialComplex.OrderedCell.face`, `PreAbstractSimplicialComplex.OrderedChain`,
  `PreAbstractSimplicialComplex.OrderedPrevCell`, `PreAbstractSimplicialComplex.OrderedPrevChain`,
  `PreAbstractSimplicialComplex.OrderedChain.toTopChain`,
  `PreAbstractSimplicialComplex.OrderedChain.boundaryCell`,
  `PreAbstractSimplicialComplex.OrderedChain.boundary`,
  `PreAbstractSimplicialComplex.OrderedChain.outBoundary`: ordered `n`-cells, codimension-one
  deleted-vertex faces, ordered chain modules, and alternating boundary maps on simplicial
  precomplexes.
- `PreAbstractSimplicialComplex.SimplicialMap.toTop`,
  `PreAbstractSimplicialComplex.OrderedChain.map`,
  `PreAbstractSimplicialComplex.SimplicialHomology`,
  `PreAbstractSimplicialComplex.simplicialHomologyMap`,
  `PreAbstractSimplicialComplex.abstractSimplicialHomologyEquiv`: functorial chain and homology
  maps on simplicial precomplexes and canonical identification with `AbstractSimplicialComplex`
  homology.
- `PreAbstractSimplicialComplex.IsSubchainComplex`,
  `PreAbstractSimplicialComplex.infChainSubmodule`,
  `PreAbstractSimplicialComplex.supChainSubmodule`,
  `PreAbstractSimplicialComplex.SubchainCycles`,
  `PreAbstractSimplicialComplex.SubchainBoundaries`,
  `PreAbstractSimplicialComplex.SubchainHomology`,
  `PreAbstractSimplicialComplex.subchainInclusionHomologyMap`,
  `PreAbstractSimplicialComplex.InfHomology`, `PreAbstractSimplicialComplex.SupHomology`,
  `PreAbstractSimplicialComplex.EmbeddedHomology`,
  `PreAbstractSimplicialComplex.infToSupHomologyEquiv`,
  `PreAbstractSimplicialComplex.subchainSimplicialHomologyMap`,
  `PreAbstractSimplicialComplex.embeddedHomologyMap`,
  `PreAbstractSimplicialComplex.supHomologyMap`, `PreAbstractSimplicialComplex.subchainTopEquiv`,
  `PreAbstractSimplicialComplex.embeddedHomologyTopEquiv`: sub-chain complexes, infimum and
  supremum subcomplexes, subchain homology, embedded homology, and canonical top-submodule
  identifications.

## Main results

- `PreAbstractSimplicialComplex.OrderedChain.boundary_boundary`,
  `PreAbstractSimplicialComplex.OrderedChain.outBoundary_comp_boundary`: square-zero identities for
  the ordered precomplex boundary.
- `PreAbstractSimplicialComplex.OrderedChain.toTopChain_map`,
  `PreAbstractSimplicialComplex.OrderedChain.map_id`,
  `PreAbstractSimplicialComplex.OrderedChain.map_comp`,
  `PreAbstractSimplicialComplex.OrderedChain.boundary_comp_map`,
  `PreAbstractSimplicialComplex.OrderedChain.map_inclusion_injective`,
  `PreAbstractSimplicialComplex.OrderedChain.support_map_single_subset`,
  `PreAbstractSimplicialComplex.simplicialHomologyMap_id`,
  `PreAbstractSimplicialComplex.simplicialHomologyMap_comp`,
  `PreAbstractSimplicialComplex.subsingleton_simplicialHomology_bot`: functoriality, chain-inclusion
  injectivity, support containment, and void-complex vanishing for precomplex homology.
- `PreAbstractSimplicialComplex.isSubchainComplex_infChainSubmodule`,
  `PreAbstractSimplicialComplex.infChainSubmodule_zero`,
  `PreAbstractSimplicialComplex.infChainSubmodule_succ`,
  `PreAbstractSimplicialComplex.isSubchainComplex_supChainSubmodule`,
  `PreAbstractSimplicialComplex.supChainSubmodule_eq`: extremality and explicit degreewise
  formulas for `infChainSubmodule` and `supChainSubmodule`.
- `PreAbstractSimplicialComplex.bijective_subchainInclusionHomologyMap_inf_sup`,
  `PreAbstractSimplicialComplex.infToSupHomologyEquiv_toLinearMap`,
  `PreAbstractSimplicialComplex.map_infChainSubmodule_le`,
  `PreAbstractSimplicialComplex.map_supChainSubmodule_le`,
  `PreAbstractSimplicialComplex.embeddedHomologyMap_id`,
  `PreAbstractSimplicialComplex.embeddedHomologyMap_comp`,
  `PreAbstractSimplicialComplex.infToSupHomologyEquiv_comp_embeddedHomologyMap`: the
  Bressan–Li–Ren–Wu canonical homology isomorphism `H_n(Inf_*(D)) ≃ₗ[R] H_n(Sup_*(D))` and its
  naturality under simplicial maps.

## References

* S. Bressan, J. Li, S. Ren, and J. Wu, *The embedded homology of hypergraphs and applications*,
  Asian Journal of Mathematics **23** (2019), no. 3, 479–500, `doi:10.4310/ajm.2019.v23.n3.a6`.
* [A. Hatcher, *Algebraic topology*][hatcher02], Cambridge University Press, 2002, Chapter 2,
  Section 2.1, ISBN 0-521-79540-0.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994, `doi:10.1017/cbo9781139644136`.
* Shiquan Ren, Chong Wang, Chengyuan Wu, Jie Wu, *On The Discrete Morse Functions for
  Hypergraphs*, arXiv:2108.02384 (2021) (source licensed under CC BY 4.0).

## Tags

simplicial precomplex, ordered chain complex, embedded homology, infimum subcomplex,
supremum subcomplex
-/

public section

noncomputable section

universe u u₁ u₂ u₃ v

namespace PreAbstractSimplicialComplex

/-! ### 1. Ordered cells and chain complexes on `PreAbstractSimplicialComplex` -/

section OrderedCell

variable {V : Type u}

/-- Bundled `n`-dimensional cells of a precomplex `K`: faces `σ ∈ K` of cardinality `n + 1`. -/
abbrev OrderedCell (K : PreAbstractSimplicialComplex V) (n : ℕ) : Type u :=
  {σ : TauCeti.SetLike.Face K // σ.val.card = n + 1}

namespace OrderedCell

/-- Two `n`-cells of `K` with the same underlying vertex set are equal. -/
@[ext] theorem ext {K : PreAbstractSimplicialComplex V} {n : ℕ} {c d : K.OrderedCell n}
    (h : c.val.val = d.val.val) : c = d :=
  Subtype.ext (Subtype.ext h)

/-- Canonical embedding of `n`-cells of `K` into `RealizationCell` of `⊤`. -/
@[expose] def toTopCell {K : PreAbstractSimplicialComplex V} {n : ℕ} (c : K.OrderedCell n) :
    AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex V) n :=
  ⟨⟨c.val.val, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
      (K.isRelLowerSet_faces c.val.property).1⟩, c.property⟩

/-- Definitional equation for `PreAbstractSimplicialComplex.OrderedCell.toTopCell`. -/
theorem toTopCell_def {K : PreAbstractSimplicialComplex V} {n : ℕ} (c : K.OrderedCell n) :
    c.toTopCell =
      ⟨⟨c.val.val, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
          (K.isRelLowerSet_faces c.val.property).1⟩,
        c.property⟩ :=
  rfl

/-- `OrderedCell.toTopCell` preserves the underlying finite vertex set. -/
@[simp, grind =] theorem toTopCell_val {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (c : K.OrderedCell n) : c.toTopCell.val.val = c.val.val :=
  rfl

/-- `OrderedCell.toTopCell` is injective in every dimension `n`. -/
theorem toTopCell_injective {K : PreAbstractSimplicialComplex V} {n : ℕ} :
    Function.Injective (toTopCell (K := K) (n := n)) :=
  fun _ _ h ↦ ext (congrArg (fun d ↦ d.val.val) h)

/-- The void precomplex `⊥` has no `n`-cells in any dimension `n`. -/
@[expose] instance instIsEmptyBot {n : ℕ} :
    IsEmpty ((⊥ : PreAbstractSimplicialComplex V).OrderedCell n) :=
  ⟨fun c ↦ c.val.property⟩

section LinearOrder

variable [LinearOrder V] {K : PreAbstractSimplicialComplex V} {n : ℕ}

/-- The `j`-th codimension-one face of an `(n + 1)`-cell `c` of `K` in increasing vertex order. -/
@[expose] def face (c : K.OrderedCell (n + 1)) (j : Fin (n + 2)) : K.OrderedCell n :=
  ⟨⟨(c.toTopCell.face j).val.val,
    (K.isRelLowerSet_faces c.val.property).2 (c.toTopCell.face_val_subset j)
      (Finset.card_pos.mp ((c.toTopCell.face j).property.trans_gt (Nat.zero_lt_succ n)))⟩,
    (c.toTopCell.face j).property⟩

/-- Definitional equation for `PreAbstractSimplicialComplex.OrderedCell.face`. -/
theorem face_def (c : K.OrderedCell (n + 1)) (j : Fin (n + 2)) :
    c.face j =
      ⟨⟨(c.toTopCell.face j).val.val,
        (K.isRelLowerSet_faces c.val.property).2 (c.toTopCell.face_val_subset j)
          (Finset.card_pos.mp ((c.toTopCell.face j).property.trans_gt (Nat.zero_lt_succ n)))⟩,
        (c.toTopCell.face j).property⟩ :=
  rfl

/-- Underlying vertex set of the `j`-th codimension-one face of `c`. -/
@[simp, grind =] theorem face_val (c : K.OrderedCell (n + 1)) (j : Fin (n + 2)) :
    (c.face j).val.val = c.val.val.erase (c.toTopCell.vertexEmbedding j) :=
  c.toTopCell.face_val j

/-- `OrderedCell.toTopCell` commutes with taking the `j`-th codimension-one face. -/
@[simp, grind =] theorem toTopCell_face (c : K.OrderedCell (n + 1)) (j : Fin (n + 2)) :
    (c.face j).toTopCell = c.toTopCell.face j :=
  AbstractSimplicialComplex.RealizationCell.ext rfl

/-- The codimension-one faces `c.face j` of an `(n + 1)`-cell `c` are pairwise distinct. -/
theorem face_injective (c : K.OrderedCell (n + 1)) : Function.Injective c.face :=
  fun _ _ h ↦ c.toTopCell.face_injective
    ((toTopCell_face c _).symm.trans ((congrArg toTopCell h).trans (toTopCell_face c _)))

end LinearOrder

end OrderedCell

/-- Ordered simplicial `n`-chains on a precomplex `K` with coefficients in `R`. -/
abbrev OrderedChain (K : PreAbstractSimplicialComplex V) (R : Type v) [Semiring R] (n : ℕ) :
    Type (max u v) :=
  K.OrderedCell n →₀ R

/-- Cell index family for the target of the outgoing ordered boundary in degree `n`. -/
@[expose] def OrderedPrevCell (K : PreAbstractSimplicialComplex V) : ℕ → Type u
  | 0 => PEmpty.{u + 1}
  | n + 1 => K.OrderedCell n

/-- Target module family for the outgoing ordered boundary on `K` in degree `n`. -/
abbrev OrderedPrevChain (K : PreAbstractSimplicialComplex V) (R : Type v) [Semiring R] (n : ℕ) :
    Type (max u v) :=
  K.OrderedPrevCell n →₀ R

end OrderedCell

namespace SimplicialMap

section ToTop

variable {V : Type u₁} {W : Type u₂} [DecidableEq W]
  {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}

/-- Extension of `φ : SimplicialMap K L` to the ambient full complexes `⊤ → ⊤`. -/
@[expose] def toTop (φ : SimplicialMap K L) :
    SimplicialMap (⊤ : AbstractSimplicialComplex V).toPreAbstractSimplicialComplex
      (⊤ : AbstractSimplicialComplex W).toPreAbstractSimplicialComplex where
  toFun := φ
  map_face' _ hσ := TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
    (Finset.image_nonempty.mpr (TauCeti.AbstractSimplicialComplex.mem_top_iff.mp hσ))

/-- Underlying vertex function of `φ.toTop`. -/
@[simp, grind =] theorem coe_toTop (φ : SimplicialMap K L) : ⇑φ.toTop = ⇑φ := rfl

/-- Pointwise evaluation of `φ.toTop`. -/
@[simp, grind =] theorem toTop_apply (φ : SimplicialMap K L) (v : V) : φ.toTop v = φ v := rfl

end ToTop

/-- Extending `SimplicialMap.id K` to `⊤` yields `SimplicialMap.id` on `⊤`. -/
@[simp] theorem toTop_id {V : Type u₁} [DecidableEq V] (K : PreAbstractSimplicialComplex V) :
    (SimplicialMap.id K).toTop =
      SimplicialMap.id (⊤ : AbstractSimplicialComplex V).toPreAbstractSimplicialComplex :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- Extending a composite simplicial map to `⊤` agrees with composing the extensions. -/
@[simp] theorem toTop_comp {V : Type u₁} {W : Type u₂} {U : Type u₃} [DecidableEq W] [DecidableEq U]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {P : PreAbstractSimplicialComplex U} (ψ : SimplicialMap L P) (φ : SimplicialMap K L) :
    (ψ.comp φ).toTop = ψ.toTop.comp φ.toTop :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- Extending a subcomplex inclusion `h : K ≤ K'` to `⊤` yields `SimplicialMap.id` on `⊤`. -/
@[simp] theorem toTop_inclusion {V : Type u₁} [DecidableEq V]
    {K K' : PreAbstractSimplicialComplex V} (h : K ≤ K') :
    (SimplicialMap.inclusion h).toTop =
      SimplicialMap.id (⊤ : AbstractSimplicialComplex V).toPreAbstractSimplicialComplex :=
  DFunLike.ext _ _ fun _ ↦ by simp

end SimplicialMap

namespace OrderedChain

section Semiring

variable {V : Type u} {K : PreAbstractSimplicialComplex V} {R : Type v} [Semiring R] {n : ℕ}

/-- Canonical `R`-linear embedding of `K.OrderedChain R n` into chains on `⊤`. -/
@[expose] def toTopChain :
    K.OrderedChain R n →ₗ[R]
      TauCeti.OrderedSimplicialChain (⊤ : AbstractSimplicialComplex V) R n :=
  Finsupp.lmapDomain R R OrderedCell.toTopCell

/-- Definitional equation for `PreAbstractSimplicialComplex.OrderedChain.toTopChain`. -/
theorem toTopChain_def :
    (toTopChain (K := K) (R := R) (n := n)) = Finsupp.lmapDomain R R OrderedCell.toTopCell :=
  rfl

/-- `toTopChain` is injective in every degree `n`. -/
theorem toTopChain_injective : Function.Injective (toTopChain (K := K) (R := R) (n := n)) :=
  Finsupp.mapDomain_injective OrderedCell.toTopCell_injective

/-- Action of `toTopChain` on a basis chain `Finsupp.single c r`. -/
@[simp, grind =] theorem toTopChain_single (c : K.OrderedCell n) (r : R) :
    toTopChain (Finsupp.single c r) = Finsupp.single c.toTopCell r :=
  Finsupp.mapDomain_single

/-- Coefficient of `c.toTopCell` in `toTopChain x`. -/
@[simp, grind =] theorem toTopChain_apply_toTopCell (x : K.OrderedChain R n)
    (c : K.OrderedCell n) : toTopChain x c.toTopCell = x c :=
  Finsupp.mapDomain_apply_of_injective OrderedCell.toTopCell_injective x c

end Semiring

section Boundary

variable {V : Type u} [LinearOrder V] (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R]

/-- Alternating boundary of a single `(n + 1)`-cell `c` of `K` with coefficients in `R`. -/
@[expose] def boundaryCell {n : ℕ} (c : K.OrderedCell (n + 1)) : K.OrderedChain R n :=
  ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • Finsupp.single (c.face j) 1

/-- Definitional equation for `PreAbstractSimplicialComplex.OrderedChain.boundaryCell`. -/
theorem boundaryCell_def {n : ℕ} (c : K.OrderedCell (n + 1)) :
    boundaryCell K R c = ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • Finsupp.single (c.face j) 1 :=
  rfl

/-- Alternating ordered simplicial boundary `∂_n : C_{n + 1}(K; R) →ₗ[R] C_n(K; R)`. -/
@[expose] def boundary (n : ℕ) : K.OrderedChain R (n + 1) →ₗ[R] K.OrderedChain R n :=
  Finsupp.linearCombination R (boundaryCell K R)

/-- Definitional equation for `PreAbstractSimplicialComplex.OrderedChain.boundary`. -/
theorem boundary_def (n : ℕ) : boundary K R n = Finsupp.linearCombination R (boundaryCell K R) :=
  rfl

/-- Action of `OrderedChain.boundary` on a scalar multiple of a single `(n + 1)`-cell. -/
@[simp, grind =] theorem boundary_single {n : ℕ} (c : K.OrderedCell (n + 1)) (r : R) :
    boundary K R n (Finsupp.single c r) =
      ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • Finsupp.single (c.face j) r := by
  have hc : ∀ j : ℕ, r * (-1 : R) ^ j = (-1 : R) ^ j * r := fun j ↦
    ((Commute.neg_one_right r).pow_right j).eq
  simp only [boundary_def, Finsupp.linearCombination_single, boundaryCell_def, Finset.smul_sum,
    Finsupp.smul_single, smul_eq_mul, mul_one, hc]

/-- `toTopChain` intertwines `OrderedChain.boundary` with `OrderedSimplicialChain.boundary`. -/
@[simp, grind =] theorem toTopChain_boundary {n : ℕ} (x : K.OrderedChain R (n + 1)) :
    toTopChain (boundary K R n x) = TauCeti.OrderedSimplicialChain.boundary R n (toTopChain x) := by
  have h : (toTopChain : K.OrderedChain R n →ₗ[R] _).comp (boundary K R n) =
      (TauCeti.OrderedSimplicialChain.boundary R n).comp toTopChain := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, boundary_single, toTopChain_single,
      TauCeti.OrderedSimplicialChain.boundary_single, map_sum, map_smul, OrderedCell.toTopCell_face]
  exact DFunLike.congr_fun h x

/-- Nilpotency `∂_n ∘ ∂_{n + 1} = 0` of the ordered simplicial boundary on `K`. -/
@[simp, grind =] theorem boundary_boundary (n : ℕ) :
    (boundary K R n).comp (boundary K R (n + 1)) = 0 := by
  refine LinearMap.ext fun x ↦ toTopChain_injective ?_
  rw [LinearMap.comp_apply, toTopChain_boundary, toTopChain_boundary, LinearMap.zero_apply,
    map_zero]
  exact DFunLike.congr_fun (TauCeti.OrderedSimplicialChain.boundary_boundary R n) (toTopChain x)

/-- Applying `OrderedChain.boundary` twice to any `(n + 2)`-chain yields `0`. -/
@[simp, grind =] theorem boundary_boundary_apply {n : ℕ} (x : K.OrderedChain R (n + 2)) :
    boundary K R n (boundary K R (n + 1) x) = 0 :=
  DFunLike.congr_fun (boundary_boundary K R n) x

/-- Outgoing ordered boundary `∂_n^{\mathrm{out}}` on `K`: `0` at `0` and `boundary K R m` at
`m + 1`. -/
@[expose] def outBoundary : (n : ℕ) → K.OrderedChain R n →ₗ[R] K.OrderedPrevChain R n
  | 0 => 0
  | m + 1 => boundary K R m

/-- Definitional equation for `PreAbstractSimplicialComplex.OrderedChain.outBoundary`. -/
theorem outBoundary_def (n : ℕ) :
    outBoundary K R n = match n with | 0 => 0 | m + 1 => boundary K R m :=
  rfl

/-- In degree `0`, `OrderedChain.outBoundary K R 0` vanishes. -/
@[simp, grind =] theorem outBoundary_zero : outBoundary K R 0 = 0 := rfl

/-- In degree `n + 1`, `OrderedChain.outBoundary` coincides with `OrderedChain.boundary K R n`. -/
@[simp, grind =] theorem outBoundary_succ (n : ℕ) :
    outBoundary K R (n + 1) = boundary K R n :=
  rfl

/-- `outBoundary` composed with `boundary` vanishes in every degree `n`. -/
@[simp, grind =] theorem outBoundary_comp_boundary :
    (n : ℕ) → (outBoundary K R n).comp (boundary K R n) = 0
  | 0 => rfl
  | n + 1 => boundary_boundary K R n

/-- Pointwise vanishing of `outBoundary` on `boundary`. -/
@[simp, grind =] theorem outBoundary_boundary_apply {n : ℕ} (x : K.OrderedChain R (n + 1)) :
    outBoundary K R n (boundary K R n x) = 0 :=
  DFunLike.congr_fun (outBoundary_comp_boundary K R n) x

/-- Every `n`-boundary of `K` lies in the kernel of `outBoundary K R n`. -/
theorem boundary_le_ker_outBoundary (n : ℕ) :
    LinearMap.range (boundary K R n) ≤ LinearMap.ker (outBoundary K R n) :=
  LinearMap.range_le_ker_iff.mpr (outBoundary_comp_boundary K R n)

end Boundary

section Map

variable {V : Type u₁} {W : Type u₂} {U : Type u₃} [LinearOrder V] [LinearOrder W] [LinearOrder U]
variable {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
variable {P : PreAbstractSimplicialComplex U} (R : Type v) [Ring R]

/-- Functorial `R`-linear chain map `C_n(K; R) →ₗ[R] C_n(L; R)` induced by `φ : SimplicialMap K L`.
-/
@[expose] def map (φ : SimplicialMap K L) (n : ℕ) :
    K.OrderedChain R n →ₗ[R] L.OrderedChain R n :=
  (Finsupp.lcomapDomain OrderedCell.toTopCell OrderedCell.toTopCell_injective).comp
    ((TauCeti.OrderedSimplicialChain.map R φ.toTop n).comp toTopChain)

/-- Definitional equation for `PreAbstractSimplicialComplex.OrderedChain.map`. -/
theorem map_def (φ : SimplicialMap K L) (n : ℕ) :
    map R φ n =
      (Finsupp.lcomapDomain OrderedCell.toTopCell OrderedCell.toTopCell_injective).comp
        ((TauCeti.OrderedSimplicialChain.map R φ.toTop n).comp toTopChain) :=
  rfl

private theorem image_eq_of_mem_support_tupleChain_comp (φ : SimplicialMap K L) {n : ℕ}
    (c : K.OrderedCell n)
    {d : AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex W) n}
    (hd : d ∈ (TauCeti.OrderedSimplicialChain.tupleChain
      (K := (⊤ : AbstractSimplicialComplex W)) R (φ ∘ c.toTopCell.vertexEmbedding)).support) :
    d.val.val = c.val.val.image φ := by
  let g : Fin (n + 1) → W := φ ∘ c.toTopCell.vertexEmbedding
  have hd_ne : TauCeti.OrderedSimplicialChain.tupleChain
      (K := (⊤ : AbstractSimplicialComplex W)) R g d ≠ 0 := Finsupp.mem_support_iff.mp hd
  by_cases hinj : Function.Injective g
  · have himg : Finset.univ.image g = c.val.val.image φ := by
      rw [← Finset.image_image, c.toTopCell.image_vertexEmbedding, OrderedCell.toTopCell_val]
    have hgTop : Finset.univ.image g ∈ (⊤ : AbstractSimplicialComplex W) :=
      himg ▸ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
        (L.isRelLowerSet_faces (φ.map_face c.val.property)).1
    obtain ⟨d₀, σ, hgd₀⟩ :=
      AbstractSimplicialComplex.RealizationCell.exists_eq_vertexEmbedding_comp hinj hgTop
    rw [hgd₀, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp] at hd_ne
    have hdd₀ : d = d₀ := by
      by_contra hne
      exact hd_ne (by simp [Units.smul_def, Ne.symm hne])
    subst hdd₀
    have hσ : Finset.univ.image (⇑σ) = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦
      Finset.mem_image.mpr ⟨σ.symm i, Finset.mem_univ _, σ.apply_symm_apply i⟩
    rw [← himg, hgd₀, ← Finset.image_image, hσ, d.image_vertexEmbedding]
  · exact (hd_ne (by
      rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj]; rfl)).elim

/-- `toTopChain` intertwines `OrderedChain.map` with `TauCeti.OrderedSimplicialChain.map`. -/
@[simp, grind =] theorem toTopChain_map (φ : SimplicialMap K L) (n : ℕ) (x : K.OrderedChain R n) :
    toTopChain (map R φ n x) = TauCeti.OrderedSimplicialChain.map R φ.toTop n (toTopChain x) := by
  have h : (toTopChain : L.OrderedChain R n →ₗ[R] _).comp (map R φ n) =
      (TauCeti.OrderedSimplicialChain.map R φ.toTop n).comp toTopChain := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, map_def, toTopChain_def,
      Finsupp.lmapDomain_apply, Finsupp.lcomapDomain_apply, Finsupp.mapDomain_single,
      TauCeti.OrderedSimplicialChain.map_single, one_smul]
    refine Finsupp.mapDomain_comapDomain OrderedCell.toTopCell OrderedCell.toTopCell_injective _
      fun d hd ↦ ?_
    have hd_eq := image_eq_of_mem_support_tupleChain_comp R φ c (Finset.mem_coe.mp hd)
    exact ⟨⟨⟨d.val.val, hd_eq ▸ φ.map_face c.val.property⟩, d.property⟩,
      AbstractSimplicialComplex.RealizationCell.ext rfl⟩
  exact DFunLike.congr_fun h x

/-- Every cell in the support of `OrderedChain.map R φ n (Finsupp.single c r)` has vertex set
`c.1.1.image φ`. -/
theorem support_map_single_subset (φ : SimplicialMap K L) {n : ℕ}
    (c : K.OrderedCell n) (r : R) {d : L.OrderedCell n}
    (hd : d ∈ (map R φ n (Finsupp.single c r)).support) : d.val.val = c.val.val.image φ := by
  have hne : toTopChain (map R φ n (Finsupp.single c r)) d.toTopCell ≠ 0 := by
    rw [toTopChain_apply_toTopCell]; exact Finsupp.mem_support_iff.mp hd
  rw [toTopChain_map, toTopChain_single, TauCeti.OrderedSimplicialChain.map_single,
    smul_apply, smul_eq_mul] at hne
  exact image_eq_of_mem_support_tupleChain_comp R φ c
    (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne))

/-- The identity simplicial map induces the identity linear map on ordered chains. -/
@[simp, grind =] theorem map_id (K : PreAbstractSimplicialComplex V) (n : ℕ) :
    map R (SimplicialMap.id K) n = LinearMap.id := by
  refine LinearMap.ext fun x ↦ toTopChain_injective ?_
  rw [toTopChain_map, SimplicialMap.toTop_id, TauCeti.OrderedSimplicialChain.map_id,
    LinearMap.id_apply, LinearMap.id_apply]

/-- Functoriality of `OrderedChain.map` under composition of simplicial maps. -/
theorem map_comp (ψ : SimplicialMap L P) (φ : SimplicialMap K L) (n : ℕ) :
    map R (ψ.comp φ) n = (map R ψ n).comp (map R φ n) := by
  refine LinearMap.ext fun x ↦ toTopChain_injective ?_
  rw [LinearMap.comp_apply, toTopChain_map, toTopChain_map, toTopChain_map,
    SimplicialMap.toTop_comp, TauCeti.OrderedSimplicialChain.map_comp, LinearMap.comp_apply]

/-- Pointwise functoriality of `OrderedChain.map` under composition of simplicial maps. -/
@[simp, grind =] theorem map_comp_apply (ψ : SimplicialMap L P) (φ : SimplicialMap K L)
    (n : ℕ) (x : K.OrderedChain R n) : map R (ψ.comp φ) n x = map R ψ n (map R φ n x) :=
  DFunLike.congr_fun (map_comp R ψ φ n) x

/-- `OrderedChain.map` commutes with the alternating simplicial boundary `boundary`. -/
theorem boundary_comp_map (φ : SimplicialMap K L) (n : ℕ) :
    (boundary L R n).comp (map R φ (n + 1)) = (map R φ n).comp (boundary K R n) := by
  refine LinearMap.ext fun x ↦ toTopChain_injective ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, toTopChain_boundary, toTopChain_map,
    toTopChain_map, toTopChain_boundary]
  exact DFunLike.congr_fun (TauCeti.OrderedSimplicialChain.boundary_comp_map φ.toTop n)
    (toTopChain x)

/-- Pointwise commutation of `OrderedChain.map` with `OrderedChain.boundary`. -/
@[simp, grind =] theorem boundary_map_apply (φ : SimplicialMap K L) (n : ℕ)
    (x : K.OrderedChain R (n + 1)) :
    boundary L R n (map R φ (n + 1) x) = map R φ n (boundary K R n x) :=
  DFunLike.congr_fun (boundary_comp_map R φ n) x

/-- Subcomplex inclusion `h : K ≤ K'` induces an injective chain map in every degree `n`. -/
theorem map_inclusion_injective {K K' : PreAbstractSimplicialComplex V}
    (h : K ≤ K') (n : ℕ) : Function.Injective (map R (SimplicialMap.inclusion h) n) := by
  intro x y hxy; apply toTopChain_injective
  have hx := toTopChain_map R (SimplicialMap.inclusion h) n x
  have hy := toTopChain_map R (SimplicialMap.inclusion h) n y
  rw [hxy, SimplicialMap.toTop_inclusion, TauCeti.OrderedSimplicialChain.map_id,
    LinearMap.id_apply] at hx
  rw [SimplicialMap.toTop_inclusion, TauCeti.OrderedSimplicialChain.map_id,
    LinearMap.id_apply] at hy
  exact hx.symm.trans hy

end Map

end OrderedChain

/-! ### 2. Simplicial homology of `PreAbstractSimplicialComplex` -/

section SimplicialHomology

/-- Concrete `n`-th simplicial homology module
`H_n(K; R) = \ker ∂_n^{\mathrm{out}} / \mathrm{im} ∂_n` of a simplicial precomplex `K` over `R`. -/
abbrev SimplicialHomology {V : Type u} [LinearOrder V] (K : PreAbstractSimplicialComplex V)
    (R : Type v) [Ring R] (n : ℕ) : Type (max u v) :=
  LinearMap.ker (OrderedChain.outBoundary K R n) ⧸
    (LinearMap.range (OrderedChain.boundary K R n)).comap
      (LinearMap.ker (OrderedChain.outBoundary K R n)).subtype

/-- Functorial `R`-linear map `H_n(K; R) →ₗ[R] H_n(L; R)` induced by `φ : SimplicialMap K L`. -/
@[expose] def simplicialHomologyMap {V : Type u₁} {W : Type u₂} [LinearOrder V] [LinearOrder W]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (R : Type v) [Ring R] (φ : SimplicialMap K L) (n : ℕ) :
    K.SimplicialHomology R n →ₗ[R] L.SimplicialHomology R n :=
  Submodule.mapQ _ _
    (((OrderedChain.map R φ n).comp
      (LinearMap.ker (OrderedChain.outBoundary K R n)).subtype).codRestrict
      (LinearMap.ker (OrderedChain.outBoundary L R n)) fun z ↦ by
        cases n with
        | zero => exact LinearMap.mem_ker.mpr rfl
        | succ m =>
          have hz : OrderedChain.boundary K R m z.val = 0 := LinearMap.mem_ker.mp z.property
          exact LinearMap.mem_ker.mpr (by
            change OrderedChain.boundary L R m (OrderedChain.map R φ (m + 1) z.val) = 0
            rw [OrderedChain.boundary_map_apply, hz, map_zero]))
    (by
      rintro ⟨z, hz⟩ ⟨w, rfl⟩; refine ⟨OrderedChain.map R φ (n + 1) w, ?_⟩
      change OrderedChain.boundary L R n (OrderedChain.map R φ (n + 1) w) =
        OrderedChain.map R φ n (OrderedChain.boundary K R n w)
      exact OrderedChain.boundary_map_apply R φ n w)

/-- The identity simplicial map induces the identity on `SimplicialHomology`. -/
@[simp] theorem simplicialHomologyMap_id {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R] (n : ℕ) :
    simplicialHomologyMap R (SimplicialMap.id K) n = LinearMap.id := by
  refine LinearMap.ext fun q ↦ ?_; rcases Submodule.Quotient.mk_surjective _ q with ⟨z, rfl⟩
  rw [simplicialHomologyMap, Submodule.mapQ_apply, LinearMap.id_apply]
  congr 1; apply Subtype.ext; simp

/-- Composition of simplicial maps induces the composite map on `SimplicialHomology`. -/
theorem simplicialHomologyMap_comp {V : Type u₁} {W : Type u₂} {U : Type u₃}
    [LinearOrder V] [LinearOrder W] [LinearOrder U]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {P : PreAbstractSimplicialComplex U}
    (R : Type v) [Ring R] (ψ : SimplicialMap L P) (φ : SimplicialMap K L) (n : ℕ) :
    simplicialHomologyMap R (ψ.comp φ) n =
      (simplicialHomologyMap R ψ n).comp (simplicialHomologyMap R φ n) := by
  refine LinearMap.ext fun q ↦ ?_; rcases Submodule.Quotient.mk_surjective _ q with ⟨z, rfl⟩
  rw [simplicialHomologyMap, simplicialHomologyMap, simplicialHomologyMap, LinearMap.comp_apply,
    Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.mapQ_apply]
  congr 1; exact Subtype.ext (OrderedChain.map_comp_apply R ψ φ n z.val)

/-- The simplicial homology of the void precomplex `⊥` vanishes in every degree `n`. -/
theorem subsingleton_simplicialHomology_bot {V : Type u} [LinearOrder V]
    (R : Type v) [Ring R] (n : ℕ) :
    Subsingleton ((⊥ : PreAbstractSimplicialComplex V).SimplicialHomology R n) :=
  inferInstance

/-- Canonical `R`-linear isomorphism identifying the precomplex simplicial homology of
`A.toPreAbstractSimplicialComplex` with `A.SimplicialHomology R n`. -/
@[expose] def abstractSimplicialHomologyEquiv {V : Type u} [LinearOrder V]
    (A : AbstractSimplicialComplex V) (R : Type v) [Ring R] (n : ℕ) :
    A.toPreAbstractSimplicialComplex.SimplicialHomology R n ≃ₗ[R] A.SimplicialHomology R n := by
  let cellEqv (k : ℕ) : A.toPreAbstractSimplicialComplex.OrderedCell k ≃ A.RealizationCell k :=
    ⟨fun c ↦ ⟨⟨c.val.val, c.val.property⟩, c.property⟩, fun c ↦ ⟨⟨c.val.val, c.val.property⟩,
        c.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hface : ∀ {k : ℕ} (c : A.toPreAbstractSimplicialComplex.OrderedCell (k + 1))
      (j : Fin (k + 2)), cellEqv k (c.face j) = (cellEqv (k + 1) c).face j := fun c j ↦ by
    have hve : ⇑c.toTopCell.vertexEmbedding = ⇑(cellEqv _ c).vertexEmbedding := by
      apply (c.toTopCell.strictMono_vertexEmbedding.range_inj_of_wellFoundedLT
        (cellEqv _ c).strictMono_vertexEmbedding).mp
      have himg : Finset.univ.image c.toTopCell.vertexEmbedding =
          Finset.univ.image (cellEqv _ c).vertexEmbedding := by
        rw [c.toTopCell.image_vertexEmbedding, (cellEqv _ c).image_vertexEmbedding]; rfl
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
        congrArg (fun s : Finset V ↦ (s : Set V)) himg
    apply AbstractSimplicialComplex.RealizationCell.ext
    change (c.face j).val.val = ((cellEqv _ c).face j).val.val
    rw [OrderedCell.face_val, AbstractSimplicialComplex.RealizationCell.face_val, hve]; rfl
  let eC (k : ℕ) : A.toPreAbstractSimplicialComplex.OrderedChain R k ≃ₗ[R]
      TauCeti.OrderedSimplicialChain A R k := Finsupp.domLCongr (cellEqv k)
  have hbdy : ∀ (k : ℕ) (x : A.toPreAbstractSimplicialComplex.OrderedChain R (k + 1)),
      eC k (OrderedChain.boundary A.toPreAbstractSimplicialComplex R k x) =
        TauCeti.OrderedSimplicialChain.boundary R k (eC (k + 1) x) := fun k x ↦ by
    have h : (eC k).toLinearMap.comp (OrderedChain.boundary _ R k) =
        (TauCeti.OrderedSimplicialChain.boundary R k).comp (eC (k + 1)).toLinearMap := by
      refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
      simp only [eC, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lsingle_apply,
        OrderedChain.boundary_single, Finsupp.domLCongr_single,
        TauCeti.OrderedSimplicialChain.boundary_single, map_sum, map_smul, hface]
    exact DFunLike.congr_fun h x
  have hker : ∀ (k : ℕ) (z : A.toPreAbstractSimplicialComplex.OrderedChain R k),
      z ∈ LinearMap.ker (OrderedChain.outBoundary A.toPreAbstractSimplicialComplex R k) ↔
        eC k z ∈ LinearMap.ker (A.orderedOutBoundary R k)
    | 0, _ => by simp
    | m + 1, z => by
      change OrderedChain.boundary _ R m z = 0 ↔ TauCeti.OrderedSimplicialChain.boundary R m _ = 0
      rw [← hbdy m z]
      exact ⟨fun hz ↦ by rw [hz, map_zero], fun hz ↦ (eC m).injective (by rw [hz, map_zero])⟩
  let eKer : LinearMap.ker (OrderedChain.outBoundary A.toPreAbstractSimplicialComplex R n) ≃ₗ[R]
      LinearMap.ker (A.orderedOutBoundary R n) :=
    { toFun := fun z ↦ ⟨eC n z.val, (hker n z.val).mp z.property⟩
      invFun := fun z ↦
        ⟨(eC n).symm z.val, (hker n _).mpr (by rw [(eC n).apply_symm_apply]; exact z.property)⟩
      left_inv := fun z ↦ Subtype.ext ((eC n).symm_apply_apply z.val)
      right_inv := fun z ↦ Subtype.ext ((eC n).apply_symm_apply z.val)
      map_add' := fun _ _ ↦ Subtype.ext (map_add (eC n) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul (eC n) _ _) }
  refine Submodule.Quotient.equiv _ _ eKer ?_; ext ⟨y, hy⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
    eKer, LinearMap.coe_mk, AddHom.coe_mk]
  refine ⟨fun ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩ ↦
      ⟨eC (n + 1) w, (hbdy n w).symm.trans ((congrArg (eC n) hw).trans (congrArg Subtype.val hxy))⟩,
    ?_⟩
  rintro ⟨u, rfl⟩; let w := (eC (n + 1)).symm u
  refine ⟨⟨_, OrderedChain.boundary_le_ker_outBoundary _ R n ⟨w, rfl⟩⟩, ⟨w, rfl⟩, Subtype.ext ?_⟩
  change eC n (OrderedChain.boundary _ R n w) = TauCeti.OrderedSimplicialChain.boundary R n u
  rw [hbdy n w, (eC (n + 1)).apply_symm_apply]

end SimplicialHomology

/-! ### 3. Infimum and supremum sub-chain complexes (Bressan–Li–Ren–Wu) -/

section InfSupSubchain

variable {V : Type u} [LinearOrder V] {R : Type v} [Ring R]
variable (K : PreAbstractSimplicialComplex V) (D : ∀ n : ℕ, Submodule R (K.OrderedChain R n))

/-- A degreewise submodule family `C` of `K.OrderedChain R` is a sub-chain complex if it is closed
under `OrderedChain.boundary` in every degree `n`. -/
@[expose] def IsSubchainComplex (C : ∀ n : ℕ, Submodule R (K.OrderedChain R n)) : Prop :=
  ∀ n : ℕ, ∀ x ∈ C (n + 1), OrderedChain.boundary K R n x ∈ C n

/-- Definitional characterization of `PreAbstractSimplicialComplex.IsSubchainComplex`. -/
theorem isSubchainComplex_def (C : ∀ n : ℕ, Submodule R (K.OrderedChain R n)) :
    K.IsSubchainComplex C ↔ ∀ n : ℕ, ∀ x ∈ C (n + 1), OrderedChain.boundary K R n x ∈ C n :=
  Iff.rfl

/-- The bottom submodule family `fun _ ↦ ⊥` is a sub-chain complex of `K.OrderedChain R`. -/
@[simp] theorem isSubchainComplex_bot :
    K.IsSubchainComplex (fun n ↦ (⊥ : Submodule R (K.OrderedChain R n))) := by
  intro n x hx; rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]

/-- The top submodule family `fun _ ↦ ⊤` is a sub-chain complex of `K.OrderedChain R`. -/
@[simp] theorem isSubchainComplex_top :
    K.IsSubchainComplex (fun n ↦ (⊤ : Submodule R (K.OrderedChain R n))) :=
  fun _ _ _ ↦ Submodule.mem_top

/-- Arbitrary suprema of sub-chain complexes form a sub-chain complex. -/
theorem isSubchainComplex_iSup {K : PreAbstractSimplicialComplex V} {ι : Sort*}
    {C : ι → ∀ n : ℕ, Submodule R (K.OrderedChain R n)} (hC : ∀ i, K.IsSubchainComplex (C i)) :
    K.IsSubchainComplex (fun n ↦ ⨆ i, C i n) := fun n ↦
  show ⨆ i, C i (n + 1) ≤ (⨆ i, C i n).comap (OrderedChain.boundary K R n) from
    iSup_le fun i x hx ↦ Submodule.mem_iSup_of_mem i (hC i n x hx)

/-- Arbitrary infima of sub-chain complexes form a sub-chain complex. -/
theorem isSubchainComplex_iInf {K : PreAbstractSimplicialComplex V} {ι : Sort*}
    {C : ι → ∀ n : ℕ, Submodule R (K.OrderedChain R n)} (hC : ∀ i, K.IsSubchainComplex (C i)) :
    K.IsSubchainComplex (fun n ↦ ⨅ i, C i n) := by
  intro n x hx; dsimp only at hx ⊢; rw [Submodule.mem_iInf] at hx ⊢
  exact fun i ↦ hC i n x (hx i)

/-- Bressan–Li–Ren–Wu infimum chain complex `\mathrm{Inf}_*(D)`: the largest sub-chain complex of
`K.OrderedChain R` contained degreewise in `D`. -/
@[expose] def infChainSubmodule (n : ℕ) : Submodule R (K.OrderedChain R n) :=
  ⨆ (C : ∀ k, Submodule R (K.OrderedChain R k)) (_ : K.IsSubchainComplex C)
    (_ : ∀ k, C k ≤ D k), C n

/-- Definitional equation for `PreAbstractSimplicialComplex.infChainSubmodule`. -/
theorem infChainSubmodule_def (n : ℕ) :
    K.infChainSubmodule D n =
      ⨆ (C : ∀ k, Submodule R (K.OrderedChain R k)) (_ : K.IsSubchainComplex C)
        (_ : ∀ k, C k ≤ D k), C n :=
  rfl

/-- `K.infChainSubmodule D` is a sub-chain complex of `K.OrderedChain R`. -/
theorem isSubchainComplex_infChainSubmodule : K.IsSubchainComplex (K.infChainSubmodule D) :=
  isSubchainComplex_iSup fun _ ↦ isSubchainComplex_iSup fun hC ↦ isSubchainComplex_iSup fun _ ↦ hC

/-- `K.infChainSubmodule D` is contained degreewise in `D`. -/
theorem infChainSubmodule_le (n : ℕ) : K.infChainSubmodule D n ≤ D n :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hCD ↦ hCD n

/-- Maximality of `K.infChainSubmodule D` among sub-chain complexes contained degreewise in `D`. -/
theorem le_infChainSubmodule_of_isSubchainComplex {K : PreAbstractSimplicialComplex V}
    {C D : ∀ n : ℕ, Submodule R (K.OrderedChain R n)}
    (hC : K.IsSubchainComplex C) (hCD : ∀ k, C k ≤ D k) (n : ℕ) :
    C n ≤ K.infChainSubmodule D n :=
  le_iSup_of_le C (le_iSup_of_le hC (le_iSup_of_le hCD le_rfl))

private def infExplicit : (n : ℕ) → Submodule R (K.OrderedChain R n)
  | 0 => D 0
  | n + 1 => D (n + 1) ⊓ (D n).comap (OrderedChain.boundary K R n)

private theorem isSubchainComplex_infExplicit : K.IsSubchainComplex (infExplicit K D)
  | 0, _, hx => hx.2
  | m + 1, x, hx => ⟨hx.2, by
      change OrderedChain.boundary K R m (OrderedChain.boundary K R (m + 1) x) ∈ D m
      rw [OrderedChain.boundary_boundary_apply]; exact Submodule.zero_mem (D m)⟩

private theorem infExplicit_le : ∀ k : ℕ, infExplicit K D k ≤ D k
  | 0 => le_rfl
  | _ + 1 => inf_le_left

/-- In degree `0`, `K.infChainSubmodule D 0` coincides with `D 0`. -/
@[simp, grind =] theorem infChainSubmodule_zero : K.infChainSubmodule D 0 = D 0 :=
  le_antisymm (K.infChainSubmodule_le D 0)
    (K.le_infChainSubmodule_of_isSubchainComplex (isSubchainComplex_infExplicit K D)
      (infExplicit_le K D) 0)

/-- Explicit degree-`(n + 1)` formula `\mathrm{Inf}_{n + 1}(D) = D_{n + 1} \cap ∂_n^{-1}(D_n)`. -/
@[simp, grind =] theorem infChainSubmodule_succ (n : ℕ) :
    K.infChainSubmodule D (n + 1) = D (n + 1) ⊓ (D n).comap (OrderedChain.boundary K R n) :=
  le_antisymm
    (iSup_le fun _ ↦ iSup_le fun hC ↦ iSup_le fun hCD ↦
      le_inf (hCD (n + 1)) fun x hx ↦ hCD n (hC n x hx))
    (K.le_infChainSubmodule_of_isSubchainComplex (isSubchainComplex_infExplicit K D)
      (infExplicit_le K D) (n + 1))

/-- Bressan–Li–Ren–Wu supremum chain complex `\mathrm{Sup}_*(D)`: the smallest sub-chain complex
of `K.OrderedChain R` containing `D` degreewise. -/
@[expose] def supChainSubmodule (n : ℕ) : Submodule R (K.OrderedChain R n) :=
  ⨅ (C : ∀ k, Submodule R (K.OrderedChain R k)) (_ : K.IsSubchainComplex C)
    (_ : ∀ k, D k ≤ C k), C n

/-- Definitional equation for `PreAbstractSimplicialComplex.supChainSubmodule`. -/
theorem supChainSubmodule_def (n : ℕ) :
    K.supChainSubmodule D n =
      ⨅ (C : ∀ k, Submodule R (K.OrderedChain R k)) (_ : K.IsSubchainComplex C)
        (_ : ∀ k, D k ≤ C k), C n :=
  rfl

/-- `K.supChainSubmodule D` is a sub-chain complex of `K.OrderedChain R`. -/
theorem isSubchainComplex_supChainSubmodule : K.IsSubchainComplex (K.supChainSubmodule D) :=
  isSubchainComplex_iInf fun _ ↦ isSubchainComplex_iInf fun hC ↦ isSubchainComplex_iInf fun _ ↦ hC

/-- `D` is contained degreewise in `K.supChainSubmodule D`. -/
theorem le_supChainSubmodule (n : ℕ) : D n ≤ K.supChainSubmodule D n :=
  le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hDC ↦ hDC n

/-- Minimality of `K.supChainSubmodule D` among sub-chain complexes containing `D` degreewise. -/
theorem supChainSubmodule_le_of_isSubchainComplex {K : PreAbstractSimplicialComplex V}
    {D C : ∀ n : ℕ, Submodule R (K.OrderedChain R n)}
    (hC : K.IsSubchainComplex C) (hDC : ∀ k, D k ≤ C k) (n : ℕ) :
    K.supChainSubmodule D n ≤ C n :=
  iInf_le_of_le C (iInf_le_of_le hC (iInf_le_of_le hDC le_rfl))

/-- Canonical inclusion `\mathrm{Inf}_n(D) ≤ \mathrm{Sup}_n(D)` in every degree `n`. -/
theorem infChainSubmodule_le_supChainSubmodule (n : ℕ) :
    K.infChainSubmodule D n ≤ K.supChainSubmodule D n :=
  (K.infChainSubmodule_le D n).trans (K.le_supChainSubmodule D n)

/-- Explicit degree-`n` formula `\mathrm{Sup}_n(D) = D_n + ∂_n(D_{n + 1})`. -/
@[simp, grind =] theorem supChainSubmodule_eq (n : ℕ) :
    K.supChainSubmodule D n = D n ⊔ (D (n + 1)).map (OrderedChain.boundary K R n) := by
  let S : ∀ k : ℕ, Submodule R (K.OrderedChain R k) := fun k ↦
    D k ⊔ (D (k + 1)).map (OrderedChain.boundary K R k)
  have hS : K.IsSubchainComplex S := fun k ↦ by
    change S (k + 1) ≤ (S k).comap (OrderedChain.boundary K R k)
    refine sup_le (fun x hx ↦ Submodule.mem_sup_right (Submodule.mem_map_of_mem hx)) ?_
    rintro _ ⟨w, -, rfl⟩
    change OrderedChain.boundary K R k (OrderedChain.boundary K R (k + 1) w) ∈ S k
    rw [OrderedChain.boundary_boundary_apply]; exact Submodule.zero_mem (S k)
  refine le_antisymm (K.supChainSubmodule_le_of_isSubchainComplex hS (fun _ ↦ le_sup_left) n) ?_
  refine le_iInf fun C ↦ le_iInf fun hC ↦ le_iInf fun hDC ↦ sup_le (hDC n) ?_
  rintro _ ⟨w, hw, rfl⟩; exact hC n w (hDC (n + 1) hw)

/-- The infimum sub-chain complex of `fun _ ↦ ⊤` is `⊤` in every degree. -/
@[simp] theorem infChainSubmodule_top (n : ℕ) :
    K.infChainSubmodule (fun k ↦ (⊤ : Submodule R (K.OrderedChain R k))) n = ⊤ :=
  eq_top_iff.mpr
    (K.le_infChainSubmodule_of_isSubchainComplex K.isSubchainComplex_top (fun _ ↦ le_rfl) n)

/-- The supremum sub-chain complex of `fun _ ↦ ⊤` is `⊤` in every degree. -/
theorem supChainSubmodule_top (n : ℕ) :
    K.supChainSubmodule (fun k ↦ (⊤ : Submodule R (K.OrderedChain R k))) n = ⊤ :=
  eq_top_iff.mpr (K.le_supChainSubmodule (fun k ↦ (⊤ : Submodule R (K.OrderedChain R k))) n)

end InfSupSubchain

/-! ### 4. Subchain homology, Bressan–Li–Ren–Wu isomorphism, and embedded homology -/

section SubchainHomologySingle

variable {V : Type u} [LinearOrder V] {R : Type v} [Ring R]
variable (K : PreAbstractSimplicialComplex V) (C D : ∀ n : ℕ, Submodule R (K.OrderedChain R n))

/-- Degree-`n` cycles `Z_n(C) = C_n \cap \ker ∂_n^{\mathrm{out}}` of a chain submodule family `C`.
-/
@[expose] def SubchainCycles (n : ℕ) : Submodule R (K.OrderedChain R n) :=
  C n ⊓ LinearMap.ker (OrderedChain.outBoundary K R n)

/-- Definitional equation for `PreAbstractSimplicialComplex.SubchainCycles`. -/
theorem subchainCycles_def (n : ℕ) :
    K.SubchainCycles C n = C n ⊓ LinearMap.ker (OrderedChain.outBoundary K R n) :=
  rfl

/-- Membership characterization for `SubchainCycles`. -/
@[simp, grind =] theorem mem_subchainCycles_iff {K : PreAbstractSimplicialComplex V}
    {C : ∀ n : ℕ, Submodule R (K.OrderedChain R n)} {n : ℕ} {z : K.OrderedChain R n} :
    z ∈ K.SubchainCycles C n ↔ z ∈ C n ∧ OrderedChain.outBoundary K R n z = 0 :=
  Iff.rfl

/-- Degree-`n` boundaries `B_n(C) = ∂_n(C_{n + 1})` of a chain submodule family `C` on `K`. -/
@[expose] def SubchainBoundaries (n : ℕ) : Submodule R (K.OrderedChain R n) :=
  (C (n + 1)).map (OrderedChain.boundary K R n)

/-- Definitional equation for `PreAbstractSimplicialComplex.SubchainBoundaries`. -/
theorem subchainBoundaries_def (n : ℕ) :
    K.SubchainBoundaries C n = (C (n + 1)).map (OrderedChain.boundary K R n) :=
  rfl

/-- Membership characterization for `SubchainBoundaries`. -/
@[simp, grind =] theorem mem_subchainBoundaries_iff {K : PreAbstractSimplicialComplex V}
    {C : ∀ n : ℕ, Submodule R (K.OrderedChain R n)} {n : ℕ} {b : K.OrderedChain R n} :
    b ∈ K.SubchainBoundaries C n ↔ ∃ w ∈ C (n + 1), OrderedChain.boundary K R n w = b :=
  Submodule.mem_map

/-- When `C` is a sub-chain complex, every `n`-boundary in `B_n(C)` is an `n`-cycle in `Z_n(C)`. -/
theorem subchainBoundaries_le_subchainCycles {K : PreAbstractSimplicialComplex V}
    {C : ∀ n : ℕ, Submodule R (K.OrderedChain R n)} (hC : K.IsSubchainComplex C) (n : ℕ) :
    K.SubchainBoundaries C n ≤ K.SubchainCycles C n := by
  rintro _ ⟨w, hw, rfl⟩; exact ⟨hC n w hw, OrderedChain.outBoundary_boundary_apply K R w⟩

/-- Concrete degree-`n` homology `H_n(C) = Z_n(C) / (B_n(C) \cap Z_n(C))` of `C` on `K`. -/
abbrev SubchainHomology (n : ℕ) : Type (max u v) :=
  K.SubchainCycles C n ⧸ (K.SubchainBoundaries C n).comap (K.SubchainCycles C n).subtype

/-- Homology map `H_n(C₁) →ₗ[R] H_n(C₂)` induced by a degreewise inclusion `h : ∀ n, C₁ n ≤ C₂ n`.
-/
@[expose] def subchainInclusionHomologyMap {K : PreAbstractSimplicialComplex V}
    {C₁ C₂ : ∀ n : ℕ, Submodule R (K.OrderedChain R n)} (h : ∀ n : ℕ, C₁ n ≤ C₂ n) (n : ℕ) :
    K.SubchainHomology C₁ n →ₗ[R] K.SubchainHomology C₂ n :=
  Submodule.mapQ _ _ (Submodule.inclusion fun _ hz ↦ ⟨h n hz.1, hz.2⟩)
    (fun _ hw ↦ Submodule.map_mono (h (n + 1)) hw)

/-- Action of `subchainInclusionHomologyMap` on homology classes. -/
@[simp, grind =] theorem subchainInclusionHomologyMap_mk {K : PreAbstractSimplicialComplex V}
    {C₁ C₂ : ∀ n : ℕ, Submodule R (K.OrderedChain R n)}
    (h : ∀ n : ℕ, C₁ n ≤ C₂ n) (n : ℕ) (z : K.SubchainCycles C₁ n) :
    subchainInclusionHomologyMap h n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨z.val, ⟨h n z.property.1, z.property.2⟩⟩ :=
  rfl

/-- Reflexive inclusion `C ≤ C` induces the identity on `SubchainHomology`. -/
@[simp] theorem subchainInclusionHomologyMap_refl {K : PreAbstractSimplicialComplex V}
    (C : ∀ n : ℕ, Submodule R (K.OrderedChain R n)) (n : ℕ) :
    subchainInclusionHomologyMap (fun k ↦ le_refl (C k)) n = LinearMap.id :=
  LinearMap.ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

/-- Transitive inclusions compose functorially under `subchainInclusionHomologyMap`. -/
theorem subchainInclusionHomologyMap_trans {K : PreAbstractSimplicialComplex V}
    {C₁ C₂ C₃ : ∀ n : ℕ, Submodule R (K.OrderedChain R n)}
    (h₁₂ : ∀ k : ℕ, C₁ k ≤ C₂ k) (h₂₃ : ∀ k : ℕ, C₂ k ≤ C₃ k) (n : ℕ) :
    subchainInclusionHomologyMap (fun k ↦ (h₁₂ k).trans (h₂₃ k)) n =
      (subchainInclusionHomologyMap h₂₃ n).comp (subchainInclusionHomologyMap h₁₂ n) :=
  LinearMap.ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

/-- Homology `H_n(\mathrm{Inf}_*(D))` of the infimum sub-chain complex associated to `D`. -/
abbrev InfHomology (n : ℕ) : Type (max u v) := K.SubchainHomology (K.infChainSubmodule D) n

/-- Homology `H_n(\mathrm{Sup}_*(D))` of the supremum sub-chain complex associated to `D`. -/
abbrev SupHomology (n : ℕ) : Type (max u v) := K.SubchainHomology (K.supChainSubmodule D) n

/-- Bressan–Li–Ren–Wu `n`-th embedded homology `H_n(D) := H_n(\mathrm{Inf}_*(D))` of `D` on `K`. -/
abbrev EmbeddedHomology (n : ℕ) : Type (max u v) := K.InfHomology D n

private theorem mem_subchainCycles_infChainSubmodule :
    ∀ {n : ℕ} {d : K.OrderedChain R n}, d ∈ D n →
      d ∈ LinearMap.ker (OrderedChain.outBoundary K R n) →
        d ∈ K.SubchainCycles (K.infChainSubmodule D) n
  | 0, _, hd, hker => ⟨(K.infChainSubmodule_zero D).symm ▸ hd, hker⟩
  | m + 1, d, hd, hker => ⟨(K.infChainSubmodule_succ D m).symm ▸ ⟨hd, by
      have hz0 : OrderedChain.boundary K R m d = 0 := hker
      change OrderedChain.boundary K R m d ∈ D m; rw [hz0]; exact Submodule.zero_mem (D m)⟩, hker⟩

/-- **Bressan–Li–Ren–Wu canonical inclusion theorem**: for every degreewise submodule family `D` of
`K.OrderedChain R`, `\mathrm{Inf}_*(D) ↪ \mathrm{Sup}_*(D)` induces a bijection on homology. -/
theorem bijective_subchainInclusionHomologyMap_inf_sup (n : ℕ) :
    Function.Bijective
      (subchainInclusionHomologyMap (K.infChainSubmodule_le_supChainSubmodule D) n) := by
  constructor
  · -- Step 1: Injectivity — any `z ∈ Z_n(Inf_*(D))` bounding in `Sup_*(D)` bounds in `Inf_*(D)`.
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq; rcases Submodule.Quotient.mk_surjective _ q with ⟨z, rfl⟩
    rw [LinearMap.mem_ker, subchainInclusionHomologyMap_mk, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap, Submodule.coe_subtype, subchainBoundaries_def, supChainSubmodule_eq,
      Submodule.map_sup] at hq
    obtain ⟨b₁, ⟨w, hwD, rfl⟩, _, ⟨_, ⟨u, -, rfl⟩, rfl⟩, hzb⟩ := Submodule.mem_sup.mp hq
    rw [OrderedChain.boundary_boundary_apply, add_zero] at hzb
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    refine Submodule.mem_map.mpr ⟨w, ?_, hzb⟩
    rw [infChainSubmodule_succ]
    refine ⟨hwD, ?_⟩
    change OrderedChain.boundary K R n w ∈ D n
    rw [hzb]; exact K.infChainSubmodule_le D n z.property.1
  · -- Step 2: Surjectivity — split `w = d + ∂v ∈ D_n + ∂D_{n+1}` and lift `[d]`.
    intro q; rcases Submodule.Quotient.mk_surjective _ q with ⟨w, rfl⟩
    have hwS : w.val ∈ K.supChainSubmodule D n := w.property.1
    rw [supChainSubmodule_eq] at hwS
    obtain ⟨d, hd, _, ⟨v, hv, rfl⟩, hdv⟩ := Submodule.mem_sup.mp hwS
    have hdKer : d ∈ LinearMap.ker (OrderedChain.outBoundary K R n) := by
      have hsub := sub_mem w.property.2 (OrderedChain.boundary_le_ker_outBoundary K R n ⟨v, rfl⟩)
      rwa [← hdv, add_sub_cancel_right] at hsub
    refine ⟨Submodule.Quotient.mk ⟨d, mem_subchainCycles_infChainSubmodule K D hd hdKer⟩, ?_⟩
    rw [subchainInclusionHomologyMap_mk, Submodule.Quotient.eq, Submodule.mem_comap,
      Submodule.coe_subtype]
    refine Submodule.mem_map.mpr ⟨-v, K.le_supChainSubmodule D (n + 1) (neg_mem hv), ?_⟩
    change OrderedChain.boundary K R n (-v) = d - w.val
    rw [map_neg, ← hdv, sub_add_cancel_left]

/-- **Bressan–Li–Ren–Wu canonical homology isomorphism**
`H_n(\mathrm{Inf}_*(D)) ≃ₗ[R] H_n(\mathrm{Sup}_*(D))` induced by `\mathrm{Inf}_*(D) ↪
\mathrm{Sup}_*(D)`. -/
@[expose] def infToSupHomologyEquiv (n : ℕ) : K.InfHomology D n ≃ₗ[R] K.SupHomology D n :=
  LinearEquiv.ofBijective
    (subchainInclusionHomologyMap (K.infChainSubmodule_le_supChainSubmodule D) n)
    (K.bijective_subchainInclusionHomologyMap_inf_sup D n)

/-- Underlying linear map of `infToSupHomologyEquiv`. -/
@[simp] theorem infToSupHomologyEquiv_toLinearMap (n : ℕ) :
    (K.infToSupHomologyEquiv D n).toLinearMap =
      subchainInclusionHomologyMap (K.infChainSubmodule_le_supChainSubmodule D) n :=
  rfl

end SubchainHomologySingle

section SubchainHomologyFunctoriality

variable {V : Type u₁} {W : Type u₂} {U : Type u₃} [LinearOrder V] [LinearOrder W] [LinearOrder U]
variable {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
variable {P : PreAbstractSimplicialComplex U} {R : Type v} [Ring R]
variable {C_K D_K : ∀ n : ℕ, Submodule R (K.OrderedChain R n)}
variable {C_L D_L : ∀ n : ℕ, Submodule R (L.OrderedChain R n)}
variable {C_P D_P : ∀ n : ℕ, Submodule R (P.OrderedChain R n)}

/-- Functorial `R`-linear map `H_n(C_K) →ₗ[R] H_n(C_L)` induced by `φ : SimplicialMap K L`
carrying `C_K` into `C_L` degreewise. -/
@[expose] def subchainSimplicialHomologyMap (φ : SimplicialMap K L)
    (hφ : ∀ n : ℕ, (C_K n).map (OrderedChain.map R φ n) ≤ C_L n) (n : ℕ) :
    K.SubchainHomology C_K n →ₗ[R] L.SubchainHomology C_L n :=
  Submodule.mapQ _ _
    (((OrderedChain.map R φ n).comp (K.SubchainCycles C_K n).subtype).codRestrict
      (L.SubchainCycles C_L n) fun z ↦ ⟨hφ n (Submodule.mem_map_of_mem z.property.1), by
        cases n with
        | zero => rfl
        | succ m =>
          have hz : OrderedChain.boundary K R m z.val = 0 := z.property.2
          change OrderedChain.boundary L R m (OrderedChain.map R φ (m + 1) z.val) = 0
          rw [OrderedChain.boundary_map_apply, hz, map_zero]⟩)
    (by
      rintro ⟨z, hz⟩ ⟨w, hw, rfl⟩
      refine ⟨OrderedChain.map R φ (n + 1) w, hφ (n + 1) (Submodule.mem_map_of_mem hw), ?_⟩
      change OrderedChain.boundary L R n (OrderedChain.map R φ (n + 1) w) =
        OrderedChain.map R φ n (OrderedChain.boundary K R n w)
      exact OrderedChain.boundary_map_apply R φ n w)

/-- `SimplicialMap.id K` induces the identity map on `SubchainHomology`. -/
@[simp] theorem subchainSimplicialHomologyMap_id {C : ∀ n : ℕ, Submodule R (K.OrderedChain R n)}
    (h : ∀ n : ℕ, (C n).map (OrderedChain.map R (SimplicialMap.id K) n) ≤ C n) (n : ℕ) :
    subchainSimplicialHomologyMap (SimplicialMap.id K) h n = LinearMap.id := by
  refine LinearMap.ext fun q ↦ ?_; rcases Submodule.Quotient.mk_surjective _ q with ⟨z, rfl⟩
  rw [subchainSimplicialHomologyMap, Submodule.mapQ_apply, LinearMap.id_apply]
  congr 1; apply Subtype.ext; simp

/-- Composition of simplicial maps induces the composite map on `SubchainHomology`. -/
theorem subchainSimplicialHomologyMap_comp (ψ : SimplicialMap L P) (φ : SimplicialMap K L)
    (hψ : ∀ n : ℕ, (C_L n).map (OrderedChain.map R ψ n) ≤ C_P n)
    (hφ : ∀ n : ℕ, (C_K n).map (OrderedChain.map R φ n) ≤ C_L n)
    (hψφ : ∀ n : ℕ, (C_K n).map (OrderedChain.map R (ψ.comp φ) n) ≤ C_P n) (n : ℕ) :
    subchainSimplicialHomologyMap (ψ.comp φ) hψφ n =
      (subchainSimplicialHomologyMap ψ hψ n).comp (subchainSimplicialHomologyMap φ hφ n) := by
  refine LinearMap.ext fun q ↦ ?_; rcases Submodule.Quotient.mk_surjective _ q with ⟨z, rfl⟩
  rw [subchainSimplicialHomologyMap, subchainSimplicialHomologyMap, subchainSimplicialHomologyMap,
    LinearMap.comp_apply, Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.mapQ_apply]
  congr 1; exact Subtype.ext (OrderedChain.map_comp_apply R ψ φ n z.val)

/-- Naturality between `subchainInclusionHomologyMap` and `subchainSimplicialHomologyMap`. -/
theorem subchainInclusionHomologyMap_comp_subchainSimplicialHomologyMap
    {C_K₁ C_K₂ : ∀ n : ℕ, Submodule R (K.OrderedChain R n)}
    {C_L₁ C_L₂ : ∀ n : ℕ, Submodule R (L.OrderedChain R n)}
    (hK : ∀ k : ℕ, C_K₁ k ≤ C_K₂ k) (hL : ∀ k : ℕ, C_L₁ k ≤ C_L₂ k) (φ : SimplicialMap K L)
    (hφ₁ : ∀ k : ℕ, (C_K₁ k).map (OrderedChain.map R φ k) ≤ C_L₁ k)
    (hφ₂ : ∀ k : ℕ, (C_K₂ k).map (OrderedChain.map R φ k) ≤ C_L₂ k) (n : ℕ) :
    (subchainInclusionHomologyMap hL n).comp (subchainSimplicialHomologyMap φ hφ₁ n) =
      (subchainSimplicialHomologyMap φ hφ₂ n).comp (subchainInclusionHomologyMap hK n) :=
  LinearMap.ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

/-- A simplicial map carrying `D_K` into `D_L` carries `infChainSubmodule D_K` into
`infChainSubmodule D_L`. -/
theorem map_infChainSubmodule_le (φ : SimplicialMap K L)
    (hφ : ∀ n : ℕ, (D_K n).map (OrderedChain.map R φ n) ≤ D_L n) :
    ∀ n : ℕ, (K.infChainSubmodule D_K n).map (OrderedChain.map R φ n) ≤ L.infChainSubmodule D_L n
  | 0 => by rw [infChainSubmodule_zero, infChainSubmodule_zero]; exact hφ 0
  | m + 1 => by
    rw [infChainSubmodule_succ, infChainSubmodule_succ]
    rintro _ ⟨x, ⟨hxD, hxBdy⟩, rfl⟩
    refine ⟨hφ (m + 1) (Submodule.mem_map_of_mem hxD), ?_⟩
    change OrderedChain.boundary L R m (OrderedChain.map R φ (m + 1) x) ∈ D_L m
    rw [OrderedChain.boundary_map_apply]; exact hφ m (Submodule.mem_map_of_mem hxBdy)

/-- A simplicial map carrying `D_K` into `D_L` carries `supChainSubmodule D_K` into
`supChainSubmodule D_L`. -/
theorem map_supChainSubmodule_le (φ : SimplicialMap K L)
    (hφ : ∀ n : ℕ, (D_K n).map (OrderedChain.map R φ n) ≤ D_L n) (n : ℕ) :
    (K.supChainSubmodule D_K n).map (OrderedChain.map R φ n) ≤ L.supChainSubmodule D_L n := by
  rw [supChainSubmodule_eq, supChainSubmodule_eq, Submodule.map_sup]
  refine sup_le ((hφ n).trans le_sup_left) ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rw [← OrderedChain.boundary_map_apply]
  exact Submodule.mem_sup_right
    (Submodule.mem_map_of_mem (hφ (n + 1) (Submodule.mem_map_of_mem hw)))

/-- Functorial `R`-linear map on `EmbeddedHomology` induced by `φ : SimplicialMap K L`. -/
@[expose] def embeddedHomologyMap (φ : SimplicialMap K L)
    (hφ : ∀ n : ℕ, (D_K n).map (OrderedChain.map R φ n) ≤ D_L n) (n : ℕ) :
    K.EmbeddedHomology D_K n →ₗ[R] L.EmbeddedHomology D_L n :=
  subchainSimplicialHomologyMap φ (map_infChainSubmodule_le φ hφ) n

/-- Functorial `R`-linear map on `SupHomology` induced by `φ : SimplicialMap K L`. -/
@[expose] def supHomologyMap (φ : SimplicialMap K L)
    (hφ : ∀ n : ℕ, (D_K n).map (OrderedChain.map R φ n) ≤ D_L n) (n : ℕ) :
    K.SupHomology D_K n →ₗ[R] L.SupHomology D_L n :=
  subchainSimplicialHomologyMap φ (map_supChainSubmodule_le φ hφ) n

/-- `SimplicialMap.id K` induces the identity map on `EmbeddedHomology`. -/
@[simp] theorem embeddedHomologyMap_id {D : ∀ n : ℕ, Submodule R (K.OrderedChain R n)}
    (h : ∀ n : ℕ, (D n).map (OrderedChain.map R (SimplicialMap.id K) n) ≤ D n) (n : ℕ) :
    embeddedHomologyMap (SimplicialMap.id K) h n = LinearMap.id :=
  subchainSimplicialHomologyMap_id _ n

/-- Composition of simplicial maps induces the composite map on `EmbeddedHomology`. -/
theorem embeddedHomologyMap_comp (ψ : SimplicialMap L P) (φ : SimplicialMap K L)
    (hψ : ∀ n : ℕ, (D_L n).map (OrderedChain.map R ψ n) ≤ D_P n)
    (hφ : ∀ n : ℕ, (D_K n).map (OrderedChain.map R φ n) ≤ D_L n)
    (hψφ : ∀ n : ℕ, (D_K n).map (OrderedChain.map R (ψ.comp φ) n) ≤ D_P n) (n : ℕ) :
    embeddedHomologyMap (ψ.comp φ) hψφ n =
      (embeddedHomologyMap ψ hψ n).comp (embeddedHomologyMap φ hφ n) :=
  subchainSimplicialHomologyMap_comp ψ φ _ _ _ n

/-- Naturality of `infToSupHomologyEquiv` with respect to simplicial maps carrying `D_K` into
`D_L`. -/
theorem infToSupHomologyEquiv_comp_embeddedHomologyMap (φ : SimplicialMap K L)
    (hφ : ∀ n : ℕ, (D_K n).map (OrderedChain.map R φ n) ≤ D_L n) (n : ℕ) :
    (L.infToSupHomologyEquiv D_L n).toLinearMap.comp (embeddedHomologyMap φ hφ n) =
      (supHomologyMap φ hφ n).comp (K.infToSupHomologyEquiv D_K n).toLinearMap :=
  subchainInclusionHomologyMap_comp_subchainSimplicialHomologyMap
    (K.infChainSubmodule_le_supChainSubmodule D_K)
    (L.infChainSubmodule_le_supChainSubmodule D_L) φ
    (map_infChainSubmodule_le φ hφ) (map_supChainSubmodule_le φ hφ) n

end SubchainHomologyFunctoriality

section TopEquivs

variable {V : Type u} [LinearOrder V] (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R]

/-- Canonical `R`-linear isomorphism identifying the subchain homology of `fun _ ↦ ⊤` with
`K.SimplicialHomology R n`. -/
@[expose] def subchainTopEquiv (n : ℕ) :
    K.SubchainHomology (fun k ↦ (⊤ : Submodule R (K.OrderedChain R k))) n ≃ₗ[R]
      K.SimplicialHomology R n := by
  let eCyc : K.SubchainCycles (fun k ↦ (⊤ : Submodule R (K.OrderedChain R k))) n ≃ₗ[R]
      LinearMap.ker (OrderedChain.outBoundary K R n) :=
    { toFun := fun z ↦ ⟨z.val, z.property.2⟩, invFun :=
        fun z ↦ ⟨z.val, Submodule.mem_top, z.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine Submodule.Quotient.equiv _ _ eCyc ?_; ext ⟨y, hy⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    subchainBoundaries_def, Submodule.map_top, eCyc, LinearMap.coe_mk, AddHom.coe_mk]
  refine ⟨fun ⟨⟨x, _⟩, hx, hxy⟩ ↦ ?_, fun hyB ↦ ⟨⟨y, Submodule.mem_top, hy⟩, hyB, rfl⟩⟩
  have hxy' : x = y := congrArg Subtype.val hxy; exact hxy' ▸ hx

/-- Canonical `R`-linear isomorphism identifying the embedded homology of `fun _ ↦ ⊤` with
`K.SimplicialHomology R n`. -/
@[expose] def embeddedHomologyTopEquiv (n : ℕ) :
    K.EmbeddedHomology (fun k ↦ (⊤ : Submodule R (K.OrderedChain R k))) n ≃ₗ[R]
      K.SimplicialHomology R n := by
  let tf : ∀ m : ℕ, Submodule R (K.OrderedChain R m) := fun _ ↦ ⊤
  have h₁ : ∀ k : ℕ, K.infChainSubmodule tf k ≤ tf k := fun _ ↦ _root_.le_top
  have h₂ : ∀ k : ℕ, tf k ≤ K.infChainSubmodule tf k := fun k ↦ (K.infChainSubmodule_top k).ge
  refine (LinearEquiv.ofBijective (subchainInclusionHomologyMap h₁ n) ?_).trans
    (K.subchainTopEquiv R n)
  refine Function.bijective_iff_has_inverse.mpr ⟨subchainInclusionHomologyMap h₂ n,
    fun x ↦ by simpa [LinearMap.comp_apply] using
      (DFunLike.congr_fun (subchainInclusionHomologyMap_trans h₁ h₂ n) x).symm,
    fun x ↦ by simpa [LinearMap.comp_apply] using
      (DFunLike.congr_fun (subchainInclusionHomologyMap_trans h₂ h₁ n) x).symm⟩

end TopEquivs

end PreAbstractSimplicialComplex
