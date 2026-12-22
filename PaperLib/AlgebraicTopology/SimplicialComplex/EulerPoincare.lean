module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.DehnSommerville

/-!
# Simplicial Homology, Betti Numbers, and the Simplicial Euler–Poincaré Formula

Ordered simplicial homology and Betti numbers over arbitrary division rings, the linear isomorphism
between categorical chain-complex homology and concrete cycle-over-boundary quotients, chain-module
dimension formulas, the bounded and `finsum` simplicial Euler–Poincaré alternating Betti formulas,
and hollow-triangle versus filled-triangle Betti-number witnesses on `Fin 3`.

## Main declarations

- `AbstractSimplicialComplex.OrderedPrevCell`, `AbstractSimplicialComplex.OrderedPrevChain`,
  `AbstractSimplicialComplex.orderedOutBoundary`,
  `AbstractSimplicialComplex.orderedOutBoundary_comp_boundary`,
  `AbstractSimplicialComplex.boundary_le_ker_orderedOutBoundary`.
- `AbstractSimplicialComplex.SimplicialHomology`,
  `AbstractSimplicialComplex.orderedSimplicialChainComplexHomologyEquiv`,
  `AbstractSimplicialComplex.bettiNumber`,
  `AbstractSimplicialComplex.finrank_orderedSimplicialChainComplex_homology`.
- `AbstractSimplicialComplex.finrank_orderedSimplicialChain`,
  `AbstractSimplicialComplex.bettiNumber_eq_zero_of_bound`,
  `AbstractSimplicialComplex.eulerChar_eq_sum_bettiNumber`,
  `AbstractSimplicialComplex.eulerChar_eq_finsum_bettiNumber`.
- `AbstractSimplicialComplex.bettiNumber_standardSuccSimplexBoundary_one_zero`,
  `AbstractSimplicialComplex.bettiNumber_standardSuccSimplexBoundary_one_one`,
  `AbstractSimplicialComplex.bettiNumber_top_fin_three_zero`,
  `AbstractSimplicialComplex.bettiNumber_top_fin_three_one`,
  `AbstractSimplicialComplex.exists_bettiNumber_one_pos_fin_three`,
  `AbstractSimplicialComplex.exists_bettiNumber_one_eq_zero_fin_three`.

## References

* Sebastian Pardo G., Gabriel A. Silva, *A category theory approach using preradicals to model
  information flows in networks*, arXiv:2012.02886 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace AbstractSimplicialComplex

/-! ### 1. Ordered outgoing boundaries, concrete simplicial homology, and Betti numbers -/

section OrderedPrevChain

variable {ι : Type u}

/-- Cell index family for the target of the outgoing ordered boundary in degree `n`: empty in
degree `0` and `K.RealizationCell (n - 1)` in positive degrees. -/
def OrderedPrevCell (K : AbstractSimplicialComplex ι) : ℕ → Type u
  | 0 => PEmpty.{u + 1}
  | n + 1 => K.RealizationCell n

/-- Target module family for the outgoing ordered boundary in degree `n`: `0` in degree `0`
and `TauCeti.OrderedSimplicialChain K R (n - 1)` in positive degrees. -/
abbrev OrderedPrevChain (K : AbstractSimplicialComplex ι) (R : Type v) [Semiring R] (n : ℕ) :
    Type (max u v) :=
  K.OrderedPrevCell n →₀ R

end OrderedPrevChain

section SimplicialHomology

/-- Outgoing ordered chain boundary `∂_n^{\mathrm{out}}` in degree `n`: `0` for `n = 0` and the
ordered simplicial boundary `∂_{n - 1}` for `n ≥ 1`. -/
def orderedOutBoundary {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] :
    (n : ℕ) → TauCeti.OrderedSimplicialChain K R n →ₗ[R] K.OrderedPrevChain R n
  | 0 => 0
  | n + 1 => TauCeti.OrderedSimplicialChain.boundary R n

/-- Definitional equation for `AbstractSimplicialComplex.orderedOutBoundary`. -/
theorem orderedOutBoundary_def {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (n : ℕ) :
    K.orderedOutBoundary R n =
      match n with
      | 0 => 0
      | m + 1 => TauCeti.OrderedSimplicialChain.boundary R m :=
  rfl

/-- In degree `0`, the outgoing ordered boundary `K.orderedOutBoundary R 0` is zero. -/
@[simp, grind =]
theorem orderedOutBoundary_zero {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] :
    K.orderedOutBoundary R 0 = 0 :=
  rfl

/-- In degree `n + 1`, the outgoing ordered boundary coincides with
`TauCeti.OrderedSimplicialChain.boundary R n`. -/
@[simp, grind =]
theorem orderedOutBoundary_succ {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (n : ℕ) :
    K.orderedOutBoundary R (n + 1) = TauCeti.OrderedSimplicialChain.boundary R n :=
  rfl

variable {ι : Type u} [LinearOrder ι]

/-- The outgoing boundary composed with the incoming boundary vanishes in every degree `n`. -/
@[simp, grind =]
theorem orderedOutBoundary_comp_boundary (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] :
    (n : ℕ) → (K.orderedOutBoundary R n).comp (TauCeti.OrderedSimplicialChain.boundary R n) = 0
  | 0 => rfl
  | n + 1 => TauCeti.OrderedSimplicialChain.boundary_boundary R n

/-- Every `n`-boundary of `K` lies in the kernel of `K.orderedOutBoundary R n`. -/
theorem boundary_le_ker_orderedOutBoundary (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (n : ℕ) :
    LinearMap.range (TauCeti.OrderedSimplicialChain.boundary R n) ≤
      LinearMap.ker (K.orderedOutBoundary R n) :=
  LinearMap.range_le_ker_iff.mpr (K.orderedOutBoundary_comp_boundary R n)

/-- Concrete `n`-th simplicial homology module
`H_n(K; R) = \ker ∂_n^{\mathrm{out}} / \mathrm{im} ∂_n` of `K` over a ring `R`. -/
abbrev SimplicialHomology (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (n : ℕ) :
    Type (max u v) :=
  LinearMap.ker (K.orderedOutBoundary R n) ⧸
    (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary R n)).comap
      (LinearMap.ker (K.orderedOutBoundary R n)).subtype

private theorem d_apply_eq_boundary (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (n : ℕ) (w : (TauCeti.orderedSimplicialChainComplex K R).X (n + 1)) :
    (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) R n)).toLinearEquiv
      (((TauCeti.orderedSimplicialChainComplex K R).d (n + 1) n).hom w) =
    TauCeti.OrderedSimplicialChain.boundary R n
      ((eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) R (n + 1))).toLinearEquiv w) := by
  have hd : (TauCeti.orderedSimplicialChainComplex K R).d (n + 1) n ≫
      eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R n) =
    eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R (n + 1)) ≫
      ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary R n) := by
    simp [TauCeti.orderedSimplicialChainComplex_d]
  exact congr(($hd).hom w)

/-- Canonical `R`-linear isomorphism between the `n`-th categorical homology of
`TauCeti.orderedSimplicialChainComplex K R` and the concrete quotient `K.SimplicialHomology R n`. -/
def orderedSimplicialChainComplexHomologyEquiv (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] :
    (n : ℕ) → ((TauCeti.orderedSimplicialChainComplex K R).homology n : Type (max u v)) ≃ₗ[R]
      K.SimplicialHomology R n
  | 0 =>
    let C := TauCeti.orderedSimplicialChainComplex K R
    let S' := C.sc' 1 0 0
    let e0 : C.homology 0 ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' 1 0 0 (by simp) (by simp)) ≪≫ S'.moduleCatHomologyIso
    let eX0 := (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) R 0)).toLinearEquiv
    let eX1 := (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) R 1)).toLinearEquiv
    let fK : (S'.g.hom.ker : Type (max u v)) ≃ₗ[R] LinearMap.ker (K.orderedOutBoundary R 0) :=
      { toFun := fun x ↦ ⟨eX0 x.val, LinearMap.mem_ker.mpr rfl⟩
        invFun := fun y ↦ ⟨eX0.symm y.val, LinearMap.mem_ker.mpr (by
          have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
          change (C.d 0 0).hom (eX0.symm y.val) = 0
          rw [hd0]; rfl)⟩
        left_inv := fun x ↦ Subtype.ext (eX0.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (eX0.apply_symm_apply y.val)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eX0 _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX0 _ _) }
    e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        refine ⟨eX1 w, ?_⟩
        have hw' : (C.d 1 0).hom w = x := congrArg Subtype.val hw
        have hy' : eX0 x = y := congrArg Subtype.val hxy
        rw [← d_apply_eq_boundary K R 0 w, hw', hy']
      · rintro ⟨u, hu⟩
        refine ⟨⟨eX0.symm y, LinearMap.mem_ker.mpr (by
          have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
          change (C.d 0 0).hom (eX0.symm y) = 0
          rw [hd0]; rfl)⟩, ⟨eX1.symm u, Subtype.ext ?_⟩, Subtype.ext (eX0.apply_symm_apply y)⟩
        apply eX0.injective
        change eX0 ((C.d 1 0).hom (eX1.symm u)) = eX0 (eX0.symm y)
        rw [d_apply_eq_boundary K R 0 (eX1.symm u), eX1.apply_symm_apply,
          eX0.apply_symm_apply, hu]))
  | n + 1 =>
    let C := TauCeti.orderedSimplicialChainComplex K R
    let S' := C.sc' (n + 2) (n + 1) n
    let e0 : C.homology (n + 1) ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' (n + 2) (n + 1) n (by simp) (by simp)) ≪≫
        S'.moduleCatHomologyIso
    let eX0 := (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) R n)).toLinearEquiv
    let eX1 := (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) R (n + 1))).toLinearEquiv
    let eX2 := (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) R (n + 2))).toLinearEquiv
    let fK : (S'.g.hom.ker : Type (max u v)) ≃ₗ[R]
        LinearMap.ker (K.orderedOutBoundary R (n + 1)) :=
      { toFun := fun x ↦ ⟨eX1 x.val, LinearMap.mem_ker.mpr (by
          change TauCeti.OrderedSimplicialChain.boundary R n (eX1 x.val) = 0
          rw [← d_apply_eq_boundary K R n x.val]
          have hx : (C.d (n + 1) n).hom x.val = 0 := LinearMap.mem_ker.mp x.property
          rw [hx, map_zero])⟩
        invFun := fun y ↦ ⟨eX1.symm y.val, LinearMap.mem_ker.mpr (by
          apply eX0.injective
          change eX0 ((C.d (n + 1) n).hom (eX1.symm y.val)) = eX0 0
          rw [d_apply_eq_boundary K R n (eX1.symm y.val), eX1.apply_symm_apply, map_zero]
          exact LinearMap.mem_ker.mp y.property)⟩
        left_inv := fun x ↦ Subtype.ext (eX1.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (eX1.apply_symm_apply y.val)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eX1 _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul eX1 _ _) }
    e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        refine ⟨eX2 w, ?_⟩
        have hw' : (C.d (n + 2) (n + 1)).hom w = x := congrArg Subtype.val hw
        have hy' : eX1 x = y := congrArg Subtype.val hxy
        rw [← d_apply_eq_boundary K R (n + 1) w, hw', hy']
      · rintro ⟨u, hu⟩
        refine ⟨⟨eX1.symm y, LinearMap.mem_ker.mpr (by
          apply eX0.injective
          change eX0 ((C.d (n + 1) n).hom (eX1.symm y)) = eX0 0
          rw [d_apply_eq_boundary K R n (eX1.symm y), eX1.apply_symm_apply, map_zero]
          exact LinearMap.mem_ker.mp hy)⟩,
          ⟨eX2.symm u, Subtype.ext ?_⟩, Subtype.ext (eX1.apply_symm_apply y)⟩
        apply eX1.injective
        change eX1 ((C.d (n + 2) (n + 1)).hom (eX2.symm u)) = eX1 (eX1.symm y)
        rw [d_apply_eq_boundary K R (n + 1) (eX2.symm u), eX2.apply_symm_apply,
          eX1.apply_symm_apply, hu]))

/-- The `n`-th simplicial Betti number `β_n(K; 𝔽) = \dim_𝔽 H_n(K; 𝔽)` of an abstract simplicial
complex `K` over a division ring `𝔽` (taking value `0` when infinite-dimensional). -/
def bettiNumber (K : AbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) : ℕ :=
  Module.finrank 𝔽 (K.SimplicialHomology 𝔽 n)

/-- Definitional equation for `AbstractSimplicialComplex.bettiNumber`. -/
theorem bettiNumber_def (K : AbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    K.bettiNumber 𝔽 n = Module.finrank 𝔽 (K.SimplicialHomology 𝔽 n) :=
  rfl

/-- `K.bettiNumber 𝔽 n` coincides with `Module.finrank` of the `n`-th categorical homology of
`TauCeti.orderedSimplicialChainComplex K 𝔽`. -/
theorem finrank_orderedSimplicialChainComplex_homology (K : AbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    Module.finrank 𝔽 ((TauCeti.orderedSimplicialChainComplex K 𝔽).homology n) =
      K.bettiNumber 𝔽 n :=
  (K.orderedSimplicialChainComplexHomologyEquiv 𝔽 n).finrank_eq

end SimplicialHomology

/-! ### 2. The simplicial Euler–Poincaré theorem over division rings -/

section ChainDimension

variable {ι : Type u} {K : AbstractSimplicialComplex ι}

private theorem isEmpty_realizationCell_of_bound {d n : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d)
    (hn : d ≤ n) : IsEmpty (RealizationCell K n) :=
  ⟨fun c ↦ by have := hd c.val.val c.val.property; have := c.property; omega⟩

private theorem finite_faces_of_finite_face [Finite (TauCeti.SetLike.Face K)] : K.faces.Finite := by
  have himg : K.faces = Subtype.val '' (Set.univ : Set (TauCeti.SetLike.Face K)) := by
    ext σ
    exact ⟨fun hσ ↦ ⟨⟨σ, hσ⟩, trivial, rfl⟩, fun ⟨τ, _, hτ⟩ ↦ hτ ▸ τ.property⟩
  rw [himg]
  exact Set.finite_univ.image Subtype.val

/-- For `K` with finitely many faces, the dimension of `RealizationCell K n →₀ 𝔽` equals
`f_n(K)`. -/
theorem finrank_orderedSimplicialChain [Finite (TauCeti.SetLike.Face K)]
    (𝔽 : Type v) [DivisionRing 𝔽] (n : ℕ) :
    Module.finrank 𝔽 (K.RealizationCell n →₀ 𝔽) = K.faceCount n := by
  let := Fintype.ofFinite (RealizationCell K n)
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card,
    K.natCard_realizationCell_eq_faceCount]

end ChainDimension

section EulerPoincare

/-- If every face of `K` has cardinality at most `d`, then `β_n(K; 𝔽) = 0` for all `d ≤ n`. -/
theorem bettiNumber_eq_zero_of_bound {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (𝔽 : Type v) [DivisionRing 𝔽] {d n : ℕ}
    (hd : ∀ σ ∈ K, σ.card ≤ d) (hn : d ≤ n) :
    K.bettiNumber 𝔽 n = 0 := by
  have : IsEmpty (RealizationCell K n) := isEmpty_realizationCell_of_bound hd hn
  have : Subsingleton (TauCeti.OrderedSimplicialChain K 𝔽 n) := inferInstance
  have : Subsingleton (K.SimplicialHomology 𝔽 n) := inferInstance
  rw [bettiNumber_def]
  exact Module.finrank_zero_of_subsingleton

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  [Finite (TauCeti.SetLike.Face K)] (𝔽 : Type v) [DivisionRing 𝔽]

private theorem faceCount_eq_bettiNumber_add_finrank_ranges (n : ℕ) :
    K.faceCount n =
      K.bettiNumber 𝔽 n +
        Module.finrank 𝔽 (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n)) +
        Module.finrank 𝔽 (LinearMap.range (K.orderedOutBoundary 𝔽 n)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (K.orderedOutBoundary 𝔽 n)
  let Bsub : Submodule 𝔽 (LinearMap.ker (K.orderedOutBoundary 𝔽 n)) :=
    (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n)).comap
      (LinearMap.ker (K.orderedOutBoundary 𝔽 n)).subtype
  have h2 := Submodule.finrank_quotient_add_finrank Bsub
  have hmap : Bsub.map (LinearMap.ker (K.orderedOutBoundary 𝔽 n)).subtype =
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n) := by
    rw [Submodule.map_comap_subtype,
      inf_eq_right.mpr (K.boundary_le_ker_orderedOutBoundary 𝔽 n)]
  let eB : Bsub ≃ₗ[𝔽]
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n) :=
    (Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) Bsub).trans
      (LinearEquiv.ofEq _ _ hmap)
  have hquot : Module.finrank 𝔽 (LinearMap.ker (K.orderedOutBoundary 𝔽 n) ⧸ Bsub) =
      K.bettiNumber 𝔽 n := rfl
  have hB : Module.finrank 𝔽 Bsub =
      Module.finrank 𝔽
        (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n)) :=
    eB.finrank_eq
  rw [← finrank_orderedSimplicialChain (K := K) 𝔽 n, ← h1, ← h2, hquot, hB]
  omega

private theorem alternating_sum_telescope (r : ℕ → ℤ) :
    ∀ k : ℕ, ∑ n ∈ Finset.range k, (-1 : ℤ) ^ n * (r (n + 1) + r n) =
      r 0 - (-1 : ℤ) ^ k * r k
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, alternating_sum_telescope r m, pow_succ]
      ring

/-- Simplicial Euler–Poincaré formula (bounded sum): if `K` has finitely many faces of
cardinality at most `d`, then `χ(K) = ∑_{n = 0}^{d - 1} (-1)^n β_n(K; 𝔽)`. -/
theorem eulerChar_eq_sum_bettiNumber {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.eulerChar = ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (K.bettiNumber 𝔽 n : ℤ) := by
  have hK : K.faces.Finite := finite_faces_of_finite_face
  rw [K.eulerChar_eq_sum_faceCount hK hd]
  let r : ℕ → ℤ := fun n ↦
    (Module.finrank 𝔽 (LinearMap.range (K.orderedOutBoundary 𝔽 n)) : ℤ)
  have hr0 : r 0 = 0 := by
    dsimp only [r]
    rw [orderedOutBoundary_zero, LinearMap.range_zero, finrank_bot, Nat.cast_zero]
  have hrd : r d = 0 := by
    cases d with
    | zero => exact hr0
    | succ m =>
      have : IsEmpty (RealizationCell K (m + 1)) :=
        isEmpty_realizationCell_of_bound hd (Nat.le_refl _)
      have : Subsingleton (TauCeti.OrderedSimplicialChain K 𝔽 (m + 1)) := inferInstance
      have : Subsingleton (LinearMap.range (K.orderedOutBoundary 𝔽 (m + 1))) :=
        ⟨by
          rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
          exact Subtype.ext (congrArg (K.orderedOutBoundary 𝔽 (m + 1)) (Subsingleton.elim x y))⟩
      dsimp only [r]
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  have hstep : ∀ n : ℕ, (K.faceCount n : ℤ) = (K.bettiNumber 𝔽 n : ℤ) + r (n + 1) + r n := by
    intro n
    have hf := faceCount_eq_bettiNumber_add_finrank_ranges (K := K) 𝔽 n
    dsimp only [r]
    have hr1 : Module.finrank 𝔽 (LinearMap.range (K.orderedOutBoundary 𝔽 (n + 1))) =
        Module.finrank 𝔽
          (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 n)) := rfl
    rw [hr1, hf]
    push_cast
    ring
  calc
    ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (K.faceCount n : ℤ)
        = ∑ n ∈ Finset.range d,
            ((-1 : ℤ) ^ n * (K.bettiNumber 𝔽 n : ℤ) + (-1 : ℤ) ^ n * (r (n + 1) + r n)) :=
      Finset.sum_congr rfl fun n _ ↦ by rw [hstep n]; ring
    _ = (∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (K.bettiNumber 𝔽 n : ℤ)) +
          ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (r (n + 1) + r n) :=
      Finset.sum_add_distrib
    _ = ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (K.bettiNumber 𝔽 n : ℤ) := by
      rw [alternating_sum_telescope r d, hr0, hrd, mul_zero, sub_self, add_zero]

/-- Simplicial Euler–Poincaré formula (`finsum` form): for any abstract simplicial complex `K`
with finitely many faces and any division ring `𝔽`, `χ(K) = ∑ᶠ n : ℕ, (-1)^n β_n(K; 𝔽)`. -/
theorem eulerChar_eq_finsum_bettiNumber :
    K.eulerChar = ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (K.bettiNumber 𝔽 n : ℤ) := by
  have hK : K.faces.Finite := finite_faces_of_finite_face
  let d := hK.toFinset.sup Finset.card
  have hd : ∀ σ ∈ K, σ.card ≤ d := fun σ hσ ↦
    Finset.le_sup (f := Finset.card) (hK.mem_toFinset.mpr hσ)
  rw [K.eulerChar_eq_sum_bettiNumber 𝔽 hd,
    finsum_eq_sum_of_support_subset _ (s := Finset.range d)]
  intro n hn
  rw [Function.mem_support] at hn
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hnd
  exact hn (by rw [K.bettiNumber_eq_zero_of_bound 𝔽 hd (Nat.le_of_not_lt hnd),
    Nat.cast_zero, mul_zero])

end EulerPoincare

/-! ### 3. Circle versus disk Betti-number witnesses on `Fin 3` -/

section BettiWitnesses

private theorem bettiNumber_zero_eq_one_of_star {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι}
    (𝔽 : Type v) [DivisionRing 𝔽] (v₀ : ι)
    (hstar : ∀ w : ι, w ≠ v₀ → ({v₀, w} : Finset ι) ∈ K) :
    K.bettiNumber 𝔽 0 = 1 := by
  let ε : TauCeti.OrderedSimplicialChain K 𝔽 0 →ₗ[𝔽] 𝔽 :=
    Finsupp.linearCombination 𝔽 (fun _ ↦ (1 : 𝔽))
  have hker_out : LinearMap.ker (K.orderedOutBoundary 𝔽 0) = ⊤ := by
    ext x; simp
  have hrange : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 0) =
      LinearMap.ker ε := by
    apply le_antisymm
    · rw [LinearMap.range_le_ker_iff]
      exact TauCeti.OrderedSimplicialChain.augmentation_comp_boundary 𝔽
    · intro z hz
      rw [LinearMap.mem_ker] at hz
      have hdecomp : z = ε z • Finsupp.single (RealizationCell.vertex K v₀) 1 +
          ∑ c ∈ z.support, z c •
            (Finsupp.single c 1 - Finsupp.single (RealizationCell.vertex K v₀) 1) := by
        classical
        have hε : ε z = ∑ c ∈ z.support, z c := by
          simp [ε, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [hε, Finset.sum_smul]
        conv_lhs => rw [← z.sum_single]
        simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, Finsupp.smul_single,
          smul_eq_mul, mul_one]
        abel
      rw [hz, zero_smul, zero_add] at hdecomp
      rw [hdecomp]
      refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
      let w := c.vertexEmbedding 0
      rw [c.eq_vertex]
      change Finsupp.single (RealizationCell.vertex K w) 1 -
          Finsupp.single (RealizationCell.vertex K v₀) 1 ∈ _
      rcases lt_trichotomy w v₀ with hw | rfl | hw
      · have hmem : insert v₀ (RealizationCell.vertex K w).val.val ∈ K := by
          simpa [Finset.pair_comm] using hstar w hw.ne
        have hlt : ∀ u ∈ (RealizationCell.vertex K w).val.val, u < v₀ := by
          intro u hu
          rw [RealizationCell.vertex_val, Finset.mem_singleton] at hu
          exact hu ▸ hw
        let e : RealizationCell K 1 := (RealizationCell.vertex K w).cone v₀ hlt hmem
        refine ⟨-Finsupp.single e 1, ?_⟩
        rw [map_neg, TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two]
        have hf0 : e.face 0 = RealizationCell.vertex K v₀ :=
          RealizationCell.face_cone_zero _ v₀ hlt hmem
        have hf1 : e.face 1 = RealizationCell.vertex K w :=
          RealizationCell.face_cone_last _ v₀ hlt hmem
        rw [hf0, hf1]
        simp [sub_eq_add_neg, add_comm]
      · simp
      · have hmem : insert w (RealizationCell.vertex K v₀).val.val ∈ K := by
          simpa [Finset.pair_comm] using hstar w hw.ne'
        have hlt : ∀ u ∈ (RealizationCell.vertex K v₀).val.val, u < w := by
          intro u hu
          rw [RealizationCell.vertex_val, Finset.mem_singleton] at hu
          exact hu ▸ hw
        let e : RealizationCell K 1 := (RealizationCell.vertex K v₀).cone w hlt hmem
        refine ⟨Finsupp.single e 1, ?_⟩
        rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two]
        have hf0 : e.face 0 = RealizationCell.vertex K w :=
          RealizationCell.face_cone_zero _ w hlt hmem
        have hf1 : e.face 1 = RealizationCell.vertex K v₀ :=
          RealizationCell.face_cone_last _ w hlt hmem
        rw [hf0, hf1]
        simp [sub_eq_add_neg]
  have hsurj : Function.Surjective ε := fun a ↦
    ⟨Finsupp.single (RealizationCell.vertex K v₀) a, by simp [ε]⟩
  let eTop : (LinearMap.ker (K.orderedOutBoundary 𝔽 0) : Type (max u v)) ≃ₗ[𝔽]
      TauCeti.OrderedSimplicialChain K 𝔽 0 :=
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, hker_out ▸ Submodule.mem_top⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eHom : K.SimplicialHomology 𝔽 0 ≃ₗ[𝔽] 𝔽 :=
    (Submodule.Quotient.equiv _ (LinearMap.ker ε) eTop (by
      ext x
      rw [Submodule.mem_map, LinearMap.mem_ker]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩
        rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker] at hy
        exact hy
      · intro hx
        refine ⟨⟨x, hker_out ▸ Submodule.mem_top⟩, ?_, rfl⟩
        rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker]
        exact hx)).trans
      (ε.quotKerEquivOfSurjective hsurj)
  rw [bettiNumber_def, eHom.finrank_eq, Module.finrank_self]

/-- The hollow triangle `S¹₃ = standardSuccSimplexBoundary 1` on `Fin 3` has `β_0 = 1` over any
division ring `𝔽`. -/
@[simp, grind =]
theorem bettiNumber_standardSuccSimplexBoundary_one_zero (𝔽 : Type v) [DivisionRing 𝔽] :
    (standardSuccSimplexBoundary 1).bettiNumber 𝔽 0 = 1 := by
  refine bettiNumber_zero_eq_one_of_star 𝔽 (0 : Fin 3) fun w hw ↦ ?_
  rw [mem_standardSuccSimplexBoundary_iff]
  refine ⟨by simp, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩⟩
  have hcard := congrArg Finset.card h
  rw [Finset.card_pair hw.symm, Finset.card_fin] at hcard
  omega

/-- The hollow triangle `S¹₃ = standardSuccSimplexBoundary 1` on `Fin 3` has `β_1 = 1` over any
division ring `𝔽`. -/
@[simp, grind =]
theorem bettiNumber_standardSuccSimplexBoundary_one_one (𝔽 : Type v) [DivisionRing 𝔽] :
    (standardSuccSimplexBoundary 1).bettiNumber 𝔽 1 = 1 := by
  have hd : ∀ σ ∈ standardSuccSimplexBoundary 1, σ.card ≤ 2 := fun σ hσ ↦ by
    have hlt := Finset.card_lt_card (mem_standardSuccSimplexBoundary_iff.mp hσ).2
    rw [Finset.card_fin] at hlt
    omega
  have hchi : (standardSuccSimplexBoundary 1).eulerChar = 0 := by
    rw [← toPreAbstractSimplicialComplex_eulerChar,
      standardSuccSimplexBoundary_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.eulerChar_simplexBoundary (d := 2) (by simp)]
    norm_num
  have hep := (standardSuccSimplexBoundary 1).eulerChar_eq_sum_bettiNumber 𝔽 hd
  rw [hchi, Finset.sum_range_succ, Finset.sum_range_one,
    bettiNumber_standardSuccSimplexBoundary_one_zero 𝔽] at hep
  omega

/-- The filled triangle `Δ²₃ = ⊤` on `Fin 3` has `β_0 = 1` over any division ring `𝔽`. -/
@[simp, grind =]
theorem bettiNumber_top_fin_three_zero (𝔽 : Type v) [DivisionRing 𝔽] :
    (⊤ : AbstractSimplicialComplex (Fin 3)).bettiNumber 𝔽 0 = 1 :=
  bettiNumber_zero_eq_one_of_star 𝔽 (0 : Fin 3) fun _ _ ↦
    TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by simp)

private theorem bettiNumber_top_fin_three_two (𝔽 : Type v) [DivisionRing 𝔽] :
    (⊤ : AbstractSimplicialComplex (Fin 3)).bettiNumber 𝔽 2 = 0 := by
  let K : AbstractSimplicialComplex (Fin 3) := ⊤
  have hker : LinearMap.ker (K.orderedOutBoundary 𝔽 2) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hz' : TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 1 z = 0 := hz
    clear hz
    let τ : RealizationCell K 2 :=
      ⟨⟨Finset.univ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty⟩,
        by simp⟩
    have huniq : ∀ c : RealizationCell K 2, c = τ := fun c ↦
      RealizationCell.ext (Finset.eq_univ_of_card c.val.val c.property)
    have hz_eq : z = Finsupp.single τ (z τ) := by
      ext c
      rw [huniq c, Finsupp.single_eq_same]
    rw [hz_eq, TauCeti.OrderedSimplicialChain.boundary_single] at hz'
    have h0 := congrArg (fun f ↦ f (τ.face 0)) hz'
    rw [sum_apply, Finset.sum_eq_single 0] at h0
    · simp only [Fin.val_zero, pow_zero, one_smul, Finsupp.single_eq_same,
        FunLike.coe_zero, Pi.zero_apply] at h0
      rw [hz_eq, h0, Finsupp.single_zero]
      exact Submodule.zero_mem _
    · intro j _ hj0
      have hne : τ.face 0 ≠ τ.face j := fun h ↦ hj0 (τ.face_injective h.symm)
      simp [hne]
    · simp
  have : Subsingleton (LinearMap.ker (K.orderedOutBoundary 𝔽 2)) := by
    rw [hker]; infer_instance
  have : Subsingleton (K.SimplicialHomology 𝔽 2) := inferInstance
  rw [bettiNumber_def]
  exact Module.finrank_zero_of_subsingleton

/-- The filled triangle `Δ²₃ = ⊤` on `Fin 3` has `β_1 = 0` over any division ring `𝔽`. -/
@[simp, grind =]
theorem bettiNumber_top_fin_three_one (𝔽 : Type v) [DivisionRing 𝔽] :
    (⊤ : AbstractSimplicialComplex (Fin 3)).bettiNumber 𝔽 1 = 0 := by
  let K : AbstractSimplicialComplex (Fin 3) := ⊤
  have hd : ∀ σ ∈ K, σ.card ≤ 3 := fun σ _ ↦ by
    have := Finset.card_le_univ σ
    simpa using this
  have hchi : K.eulerChar = 1 := by
    rw [← toPreAbstractSimplicialComplex_eulerChar]
    have htop : K.toPreAbstractSimplicialComplex =
        PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin 3)) := by
      refine SetLike.ext fun σ ↦ ?_
      rw [mem_toPreAbstractSimplicialComplex, TauCeti.AbstractSimplicialComplex.mem_top_iff,
        PreAbstractSimplicialComplex.mem_simplex]
      exact ⟨fun h ↦ ⟨h, Finset.subset_univ σ⟩, fun h ↦ h.1⟩
    rw [htop]
    exact PreAbstractSimplicialComplex.eulerChar_simplex Finset.univ_nonempty
  have hep := K.eulerChar_eq_sum_bettiNumber 𝔽 hd
  rw [hchi, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    bettiNumber_top_fin_three_zero 𝔽, bettiNumber_top_fin_three_two 𝔽] at hep
  norm_num at hep
  omega

/-- Non-vacuity witness on `Fin 3`: there exists an abstract simplicial complex on `Fin 3` with
positive first Betti number over `𝔽` (namely `S¹₃`). -/
theorem exists_bettiNumber_one_pos_fin_three (𝔽 : Type v) [DivisionRing 𝔽] :
    ∃ K : AbstractSimplicialComplex (Fin 3), 0 < K.bettiNumber 𝔽 1 :=
  ⟨standardSuccSimplexBoundary 1, by simp⟩

/-- Non-tautology witness on `Fin 3`: there exists an abstract simplicial complex on `Fin 3` with
vanishing first Betti number over `𝔽` (namely `Δ²₃ = ⊤`). -/
theorem exists_bettiNumber_one_eq_zero_fin_three (𝔽 : Type v) [DivisionRing 𝔽] :
    ∃ K : AbstractSimplicialComplex (Fin 3), K.bettiNumber 𝔽 1 = 0 :=
  ⟨⊤, bettiNumber_top_fin_three_one 𝔽⟩

end BettiWitnesses

end AbstractSimplicialComplex
