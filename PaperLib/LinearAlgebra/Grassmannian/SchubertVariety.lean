module

public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import TauCeti.Data.Fin.StrictMono
public import TauCeti.LinearAlgebra.Basis.Flag
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import Mathlib.LinearAlgebra.Determinant

/-!
# Coordinate-Free Plücker Embedding, Schubert Cells, and Schubert Subvarieties

This module develops the coordinate-free Plücker embedding of the subspace Grassmannian
$\mathrm{Gr}_K(\ell, V)$ into $\mathbb{P}(\bigwedge^\ell V)$ over a field $K$, the coordinatewise
Bruhat partial order and Schubert dimension formula on $\mathrm{Fin}\,\ell \hookrightarrow_o
\mathrm{Fin}\,m$, the reduced-echelon Schubert cell decomposition relative to an ordered basis
$b : \mathrm{Basis}\,(\mathrm{Fin}\,m)\,K\,V$, and the theory of Schubert subvarieties as linear
sections of the Plücker-embedded Grassmannian under standard Lean axioms.

## Main declarations

* **Coordinate-free Plücker embedding**: `Grassmannian.pluckerEmbedding`,
  `Grassmannian.pluckerEmbedding_eq_mk_of_basis`, `Grassmannian.pluckerEmbedding_eq_mk_of_span`,
  `Grassmannian.pluckerEmbedding_injective`, `Grassmannian.pluckerEmbedding_map`,
  `Grassmannian.pluckerEmbedding_mapEquiv`, `Grassmannian.repr_exteriorPower_ιMulti_eq_plucker`.
* **Bruhat order and Schubert dimension**: `Grassmannian.schubertDim`,
  `Grassmannian.schubertDim_mono`, `Grassmannian.schubertDim_strictMono`,
  `Grassmannian.schubertDim_eq_sum_add_one_sub`, `Grassmannian.topSchubertIndex`,
  `Grassmannian.schubertDim_topSchubertIndex`.
* **Schubert cells and Plücker triangularity**: `Grassmannian.schubertCell`,
  `Grassmannian.schubertIndex`, `Grassmannian.disjoint_schubertCell`,
  `Grassmannian.iUnion_schubertCell`, `Grassmannian.mem_schubertCell_iff_finrank_inf_flag`,
  `Grassmannian.finrank_inf_flag_succ_of_mem_schubertCell`, `Grassmannian.schubertCellEquiv`,
  `Grassmannian.natCard_schubertCell`, `Grassmannian.repr_exteriorPower_flagEchelon_self`,
  `Grassmannian.repr_exteriorPower_flagEchelon_eq_zero_of_not_le`.
* **Schubert subvarieties and Plücker linear sections**: `Grassmannian.schubertSubvariety`,
  `Grassmannian.mem_schubertSubvariety_iff_finrank_inf_flag`,
  `Grassmannian.submodule_le_flag_of_mem_schubertSubvariety`,
  `Grassmannian.pluckerSchubertSubspace`, `Grassmannian.finrank_pluckerSchubertSubspace`,
  `Grassmannian.mem_pluckerSchubertSubspace_iff_repr_eq_zero`,
  `Grassmannian.mem_schubertSubvariety_iff_pluckerEmbedding`, `Grassmannian.coordSubspace`,
  `Grassmannian.eq_zero_on_pluckerSchubertSubspace_of_schubertSubvariety`,
  `Grassmannian.projectivizationSpan_pluckerEmbedding_schubertSubvariety`,
  `Grassmannian.natCard_schubertSubvariety`.
* **Concrete finite-field benchmarks**: `Grassmannian.schubertDivisorIndex24`,
  `Grassmannian.natCard_schubertSubvariety_schubertDivisorIndex24_zmod2`,
  `Grassmannian.coordSubspace_mem_schubertSubvariety_schubertDivisorIndex24_zmod2`,
  `Grassmannian.coordSubspace_top_notMem_schubertSubvariety_schubertDivisorIndex24_zmod2`.

## References

* V. Lakshmibai and J. Brown, *The Grassmannian Variety: Geometric and Representation-Theoretic
  Aspects*, Developments in Mathematics 42, Springer (2015).
* W. V. D. Hodge and D. Pedoe, *Methods of Algebraic Geometry*, Vol. II, Cambridge University
  Press (1952).
* S. R. Ghorpade and M. A. Tsfasman, *Schubert varieties, linear codes and enumerative
  combinatorics*, Finite Fields Appl. 11 (2005), 684–699.
* Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen, *Towards the characterization of minimum weight
  codewords of Schubert codes*, arXiv:2603.14247 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset LinearAlgebra.Projectivization

namespace Grassmannian

/-! ### 1. Coordinate-Free Plücker Embedding -/

section PluckerEmbedding

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

private theorem alternatingMap_apply_eq_det_smul {ℓ : ℕ} {W N : Type*} [AddCommGroup W]
    [Module K W] [AddCommGroup N] [Module K N] (b : Module.Basis (Fin ℓ) K W)
    (f : W [⋀^Fin ℓ]→ₗ[K] N) (u : Fin ℓ → W) : f u = b.det u • f b := by
  have hEq : f = b.det.smulRight (f b) := b.ext_alternating fun i hi ↦ by
    let σ : Equiv.Perm (Fin ℓ) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change f (b ∘ σ) = (b.det.smulRight (f b)) (b ∘ σ)
    simp [AlternatingMap.map_perm, Module.Basis.det_self]
  exact congr_fun (congr_arg DFunLike.coe hEq) u

private theorem linearIndependent_coe_basis {ℓ : ℕ} (L : Grassmannian K ℓ V)
    (bL : Module.Basis (Fin ℓ) K L.submodule) :
    LinearIndependent K (fun i : Fin ℓ ↦ (bL i : V)) :=
  bL.linearIndependent.map' L.submodule.subtype L.submodule.ker_subtype

private theorem span_range_coe_basis {ℓ : ℕ} (L : Grassmannian K ℓ V)
    (bL : Module.Basis (Fin ℓ) K L.submodule) :
    Submodule.span K (Set.range fun i : Fin ℓ ↦ (bL i : V)) = L.submodule := by
  have hrange : (Set.range fun i : Fin ℓ ↦ (bL i : V)) =
      L.submodule.subtype '' Set.range bL := by ext x; simp
  rw [hrange, ← Submodule.map_span, bL.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- For any basis `bL` of `L.submodule`, the exterior product of `bL i` in `⋀[K]^ℓ V` is
nonzero. -/
theorem ιMulti_basis_ne_zero {ℓ : ℕ} (L : Grassmannian K ℓ V)
    (bL : Module.Basis (Fin ℓ) K L.submodule) :
    exteriorPower.ιMulti K ℓ (fun i : Fin ℓ ↦ (bL i : V)) ≠ 0 :=
  (exteriorPower.ιMulti_ne_zero_iff _).mpr (linearIndependent_coe_basis L bL)

/-- The coordinate-free Plücker embedding `Gr_K(ℓ, V) → ℙ(⋀^ℓ V)` sending an `ℓ`-dimensional
subspace `L` with basis `(b_0, ..., b_{ℓ-1})` to `[b_0 ∧ ⋯ ∧ b_{ℓ-1}]`. -/
noncomputable def pluckerEmbedding {ℓ : ℕ} (L : Grassmannian K ℓ V) : ℙ K (⋀[K]^ℓ V) :=
  let bL := Module.finBasisOfFinrankEq K L.submodule L.finrank_submodule
  Projectivization.mk K (exteriorPower.ιMulti K ℓ (fun i ↦ (bL i : V)))
    (ιMulti_basis_ne_zero L bL)

/-- Definitional unfolding of `Grassmannian.pluckerEmbedding`. -/
theorem pluckerEmbedding_def {ℓ : ℕ} (L : Grassmannian K ℓ V) :
    pluckerEmbedding L =
      Projectivization.mk K
        (exteriorPower.ιMulti K ℓ
          (fun i ↦ (Module.finBasisOfFinrankEq K L.submodule L.finrank_submodule i : V)))
        (ιMulti_basis_ne_zero L
          (Module.finBasisOfFinrankEq K L.submodule L.finrank_submodule)) := by rfl

/-- Well-definedness of `Grassmannian.pluckerEmbedding` for an arbitrary `K`-basis `bL` of
`L.submodule`. -/
theorem pluckerEmbedding_eq_mk_of_basis {ℓ : ℕ} (L : Grassmannian K ℓ V)
    (bL : Module.Basis (Fin ℓ) K L.submodule) :
    pluckerEmbedding L =
      Projectivization.mk K (exteriorPower.ιMulti K ℓ (fun i ↦ (bL i : V)))
        (ιMulti_basis_ne_zero L bL) := by
  let b₀ := Module.finBasisOfFinrankEq K L.submodule L.finrank_submodule
  rw [pluckerEmbedding_def, Projectivization.mk_eq_mk_iff]
  have hsmul := alternatingMap_apply_eq_det_smul bL
    ((exteriorPower.ιMulti K ℓ).compLinearMap L.submodule.subtype) b₀
  obtain ⟨u, hu⟩ := bL.isUnit_det b₀
  exact ⟨u, by simpa [Units.smul_def, hu] using hsmul.symm⟩

/-- Well-definedness of `Grassmannian.pluckerEmbedding` for any linearly independent family
`v : Fin ℓ → V` spanning `L.submodule`. -/
theorem pluckerEmbedding_eq_mk_of_span {ℓ : ℕ} (L : Grassmannian K ℓ V) {v : Fin ℓ → V}
    (hv : LinearIndependent K v) (hspan : Submodule.span K (Set.range v) = L.submodule) :
    pluckerEmbedding L =
      Projectivization.mk K (exteriorPower.ιMulti K ℓ v)
        ((exteriorPower.ιMulti_ne_zero_iff v).mpr hv) := by
  let u : Fin ℓ → L.submodule := fun i ↦
    ⟨v i, hspan ▸ Submodule.subset_span (Set.mem_range_self i)⟩
  have hu_li : LinearIndependent K u := LinearIndependent.of_comp L.submodule.subtype hv
  have hu_top : ⊤ ≤ Submodule.span K (Set.range u) := by
    rintro ⟨x, hx⟩ -
    rw [← hspan] at hx
    have hmap : Submodule.span K (Set.range v) =
        (Submodule.span K (Set.range u)).map L.submodule.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rcases Submodule.mem_map.mp (hmap ▸ hx) with ⟨y, hy, hyEq⟩
    have hyx : y = ⟨x, hspan ▸ hx⟩ := Subtype.ext (by simpa using hyEq)
    exact hyx ▸ hy
  simpa [Module.Basis.coe_mk, u] using
    pluckerEmbedding_eq_mk_of_basis L (Module.Basis.mk hu_li hu_top)

/-- The coordinate-free Plücker embedding `Gr_K(ℓ, V) → ℙ(⋀^ℓ V)` is injective. -/
theorem pluckerEmbedding_injective {ℓ : ℕ} :
    Function.Injective (pluckerEmbedding (K := K) (ℓ := ℓ) (V := V)) := by
  intro L₁ L₂ hEq
  let b₁ := Module.finBasisOfFinrankEq K L₁.submodule L₁.finrank_submodule
  let b₂ := Module.finBasisOfFinrankEq K L₂.submodule L₂.finrank_submodule
  let v₁ : Fin ℓ → V := fun i ↦ (b₁ i : V)
  let v₂ : Fin ℓ → V := fun i ↦ (b₂ i : V)
  rw [pluckerEmbedding_def, pluckerEmbedding_def, Projectivization.mk_eq_mk_iff] at hEq
  rcases hEq with ⟨a, ha⟩
  have ha_coe : (exteriorPower.ιMulti K ℓ v₁ : ExteriorAlgebra K V) =
      (a : K) • (exteriorPower.ιMulti K ℓ v₂ : ExteriorAlgebra K V) := by
    simpa [Units.smul_def, v₁, v₂] using congr_arg Subtype.val ha.symm
  refine Grassmannian.ext (Submodule.ext fun w ↦ ?_)
  rw [← span_range_coe_basis L₁ b₁, ← span_range_coe_basis L₂ b₂,
    TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero
      (linearIndependent_coe_basis L₁ b₁),
    TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero
      (linearIndependent_coe_basis L₂ b₂)]
  change ExteriorAlgebra.ι K w * (exteriorPower.ιMulti K ℓ v₁ : ExteriorAlgebra K V) = 0 ↔
    ExteriorAlgebra.ι K w * (exteriorPower.ιMulti K ℓ v₂ : ExteriorAlgebra K V) = 0
  rw [ha_coe, mul_smul_comm, smul_eq_zero_iff_right a.ne_zero]

/-- Two points of `Gr_K(ℓ, V)` have equal Plücker embeddings if and only if they are equal. -/
@[simp, grind =]
theorem pluckerEmbedding_inj {ℓ : ℕ} {L₁ L₂ : Grassmannian K ℓ V} :
    pluckerEmbedding L₁ = pluckerEmbedding L₂ ↔ L₁ = L₂ :=
  pluckerEmbedding_injective.eq_iff

/-- Functoriality of `Grassmannian.pluckerEmbedding` along an injective linear map
`f : V →ₗ[K] W`. -/
@[simp]
theorem pluckerEmbedding_map {W : Type*} [AddCommGroup W] [Module K W] {ℓ : ℕ}
    (f : V →ₗ[K] W) (hf : Function.Injective f) (L : Grassmannian K ℓ V) :
    pluckerEmbedding (L.map f hf) =
      Projectivization.map (exteriorPower.map ℓ f) (exteriorPower.map_injective_field hf)
        (pluckerEmbedding L) := by
  let bL := Module.finBasisOfFinrankEq K L.submodule L.finrank_submodule
  let v : Fin ℓ → V := fun i ↦ (bL i : V)
  have hfv_li : LinearIndependent K (f ∘ v) :=
    (linearIndependent_coe_basis L bL).map' f (LinearMap.ker_eq_bot.mpr hf)
  have hfv_span : Submodule.span K (Set.range (f ∘ v)) = (L.map f hf).submodule := by
    rw [Set.range_comp, ← Submodule.map_span, span_range_coe_basis, map_submodule]
  rw [pluckerEmbedding_def L, Projectivization.map_mk,
    pluckerEmbedding_eq_mk_of_span (L.map f hf) hfv_li hfv_span]
  simp [exteriorPower.map_apply_ιMulti, v, bL]

/-- Equivariance of `Grassmannian.pluckerEmbedding` with respect to a linear equivalence
`e : V ≃ₗ[K] W`. -/
theorem pluckerEmbedding_mapEquiv {W : Type*} [AddCommGroup W] [Module K W] {ℓ : ℕ}
    (e : V ≃ₗ[K] W) (L : Grassmannian K ℓ V) :
    pluckerEmbedding (mapEquiv e L) =
      Projectivization.map (e.exteriorPower ℓ).toLinearMap (e.exteriorPower ℓ).injective
        (pluckerEmbedding L) := by
  rw [mapEquiv_apply, pluckerEmbedding_map]; congr 1

/-- Plücker coordinate formula with respect to an ordered basis `b : Module.Basis (Fin m) K V`. -/
theorem repr_exteriorPower_ιMulti_eq_plucker {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (v : Fin ℓ → V) (s : Set.powersetCard (Fin m) ℓ) :
    (b.exteriorPower ℓ).repr (exteriorPower.ιMulti K ℓ v) s =
      TauCeti.plucker (fun i j ↦ b.repr (v i) j) s := by
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
    TauCeti.plucker_apply]; rfl

end PluckerEmbedding

/-! ### 2. Coordinatewise Bruhat Order and Schubert Dimension -/

section SchubertDimension

/-- Coordinatewise Bruhat partial order on order embeddings `α ↪o β`: `f ≤ g ↔ ∀ i, f i ≤ g i`. -/
scoped instance instPartialOrderOrderEmbedding {α β : Type*} [Preorder α] [PartialOrder β] :
    PartialOrder (α ↪o β) :=
  PartialOrder.lift (DFunLike.coe : (α ↪o β) → α → β) DFunLike.coe_injective

/-- Decidable equality on order embeddings when function equality is decidable. -/
scoped instance instDecidableEqOrderEmbedding {α β : Type*} [LE α] [LE β]
    [DecidableEq (α → β)] : DecidableEq (α ↪o β) :=
  fun f g ↦ decidable_of_iff ((f : α → β) = g) DFunLike.coe_injective.eq_iff

/-- Decidable coordinatewise order on order embeddings out of a finite type. -/
scoped instance instDecidableLEOrderEmbedding {α β : Type*} [Preorder α] [PartialOrder β]
    [Fintype α] [DecidableLE β] : DecidableLE (α ↪o β) :=
  fun _ _ ↦ Fintype.decidableForallFintype

/-- Decidable strict Bruhat order on order embeddings out of a finite type. -/
scoped instance instDecidableLTOrderEmbedding {α β : Type*} [Preorder α] [PartialOrder β]
    [Fintype α] [DecidableLE β] : DecidableLT (α ↪o β) :=
  decidableLTOfDecidableLE

/-- Principal lower intervals `Finset.Iic α` in the Bruhat order on finite order embeddings. -/
scoped instance instLocallyFiniteOrderBotOrderEmbedding {α β : Type*}
    [Preorder α] [PartialOrder β] [Fintype (α ↪o β)] [DecidableLE (α ↪o β)] :
    LocallyFiniteOrderBot (α ↪o β) :=
  LocallyFiniteOrderBot.ofIic' (α ↪o β) (fun a ↦ Finset.univ.filter (· ≤ a)) fun _ _ ↦ by simp

/-- Finite intervals in the Bruhat order on finite order embeddings. -/
scoped instance instLocallyFiniteOrderOrderEmbedding {α β : Type*}
    [Preorder α] [PartialOrder β] [Fintype (α ↪o β)] [DecidableLE (α ↪o β)]
    [DecidableLT (α ↪o β)] : LocallyFiniteOrder (α ↪o β) :=
  Fintype.toLocallyFiniteOrder

/-- Coordinatewise characterization of the Bruhat order `α ≤ β` on `Fin ℓ ↪o Fin m`. -/
theorem orderEmbedding_le_iff {ℓ m : ℕ} {α β : Fin ℓ ↪o Fin m} :
    α ≤ β ↔ ∀ i : Fin ℓ, α i ≤ β i := Iff.rfl

/-- Coordinatewise characterization of strict Bruhat order `α < β` on `Fin ℓ ↪o Fin m`. -/
theorem orderEmbedding_lt_iff {ℓ m : ℕ} {α β : Fin ℓ ↪o Fin m} :
    α < β ↔ (∀ i : Fin ℓ, α i ≤ β i) ∧ ∃ i : Fin ℓ, α i < β i := Pi.lt_def

/-- Existence of an order embedding `Fin ℓ ↪o Fin m` implies `ℓ ≤ m`. -/
theorem le_of_orderEmbedding {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) : ℓ ≤ m := by
  simpa using Fintype.card_le_of_injective α α.injective

/-- Every strictly increasing index `α : Fin ℓ ↪o Fin m` satisfies `(i : ℕ) ≤ (α i : ℕ)`. -/
theorem val_le_orderEmbedding_apply {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) (i : Fin ℓ) :
    (i : ℕ) ≤ (α i : ℕ) := by
  cases ℓ with
  | zero => exact i.elim0
  | succ k =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hlt : (α j.castSucc : ℕ) < (α j.succ : ℕ) :=
        Fin.lt_def.mp (α.lt_iff_lt.mpr Fin.castSucc_lt_succ)
      have hsucc : (j.succ : ℕ) = (j : ℕ) + 1 := Fin.val_succ j
      have hcast : (j.castSucc : ℕ) = (j : ℕ) := Fin.val_castSucc j
      omega

/-- The Schubert dimension `δ(α) = ∑_{i=0}^{ℓ-1} (α_i - i)` of `α : Fin ℓ ↪o Fin m`. -/
def schubertDim {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) : ℕ :=
  ∑ i : Fin ℓ, ((α i : ℕ) - (i : ℕ))

/-- Definitional unfolding of `Grassmannian.schubertDim`. -/
theorem schubertDim_def {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) :
    schubertDim α = ∑ i : Fin ℓ, ((α i : ℕ) - (i : ℕ)) := by rfl

/-- At `ℓ = 0`, every Schubert index `α : Fin 0 ↪o Fin m` has Schubert dimension `0`. -/
@[simp, grind =]
theorem schubertDim_zero_left {m : ℕ} (α : Fin 0 ↪o Fin m) : schubertDim α = 0 := by
  simp [schubertDim_def]

/-- Monotonicity of `Grassmannian.schubertDim` with respect to the Bruhat order. -/
theorem schubertDim_mono {ℓ m : ℕ} {α β : Fin ℓ ↪o Fin m} (h : α ≤ β) :
    schubertDim α ≤ schubertDim β :=
  Finset.sum_le_sum fun i _ ↦ Nat.sub_le_sub_right (Fin.le_iff_val_le_val.mp (h i)) (i : ℕ)

/-- Strict monotonicity of `Grassmannian.schubertDim` along `α < β`. -/
theorem schubertDim_strictMono {ℓ m : ℕ} {α β : Fin ℓ ↪o Fin m} (h : α < β) :
    schubertDim α < schubertDim β := by
  rcases orderEmbedding_lt_iff.mp h with ⟨hle, j, hj⟩
  refine Finset.sum_lt_sum (fun i _ ↦
    Nat.sub_le_sub_right (Fin.le_iff_val_le_val.mp (hle i)) (i : ℕ)) ⟨j, Finset.mem_univ j, ?_⟩
  have hval : (j : ℕ) ≤ (α j : ℕ) := val_le_orderEmbedding_apply α j
  have hjval : (α j : ℕ) < (β j : ℕ) := Fin.lt_def.mp hj
  omega

private theorem sum_fin_val_add_one (ℓ : ℕ) :
    (∑ i : Fin ℓ, ((i : ℕ) + 1)) = ℓ * (ℓ + 1) / 2 := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
    have h3 : 2 * ((k + 1) * (k + 1 + 1) / 2) = (k + 1) * (k + 1 + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1)))
    have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    omega

/-- One-based Schubert dimension identity `δ(α) = (∑_{i=0}^{ℓ-1} (α_i + 1)) - ℓ(ℓ + 1)/2`. -/
theorem schubertDim_eq_sum_add_one_sub {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) :
    schubertDim α = (∑ i : Fin ℓ, ((α i : ℕ) + 1)) - ℓ * (ℓ + 1) / 2 := by
  refine Nat.eq_sub_of_add_eq ?_
  rw [← sum_fin_val_add_one ℓ, schubertDim_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (i : ℕ) ≤ (α i : ℕ) := val_le_orderEmbedding_apply α i
  omega

/-- The top Schubert index `(m - ℓ, m - ℓ + 1, ..., m - 1)` in `Fin ℓ ↪o Fin m` for `ℓ ≤ m`. -/
def topSchubertIndex {ℓ m : ℕ} (hℓm : ℓ ≤ m) : Fin ℓ ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun i : Fin ℓ ↦ ⟨m - ℓ + (i : ℕ), by omega⟩)
    (fun i j hij ↦ by simp only [Fin.lt_def] at hij ⊢; omega)

/-- Definitional unfolding of `Grassmannian.topSchubertIndex`. -/
theorem topSchubertIndex_def {ℓ m : ℕ} (hℓm : ℓ ≤ m) :
    topSchubertIndex hℓm =
      OrderEmbedding.ofStrictMono (fun i : Fin ℓ ↦ ⟨m - ℓ + (i : ℕ), by omega⟩)
        (fun i j hij ↦ by simp only [Fin.lt_def] at hij ⊢; omega) := by rfl

/-- Coordinate evaluation of `Grassmannian.topSchubertIndex`. -/
@[simp, grind =]
theorem topSchubertIndex_apply {ℓ m : ℕ} (hℓm : ℓ ≤ m) (i : Fin ℓ) :
    topSchubertIndex hℓm i = ⟨m - ℓ + (i : ℕ), by omega⟩ := by rfl

/-- Every `α : Fin ℓ ↪o Fin m` satisfies `α ≤ topSchubertIndex hℓm`. -/
theorem le_topSchubertIndex {ℓ m : ℕ} (hℓm : ℓ ≤ m) (α : Fin ℓ ↪o Fin m) :
    α ≤ topSchubertIndex hℓm := by
  intro i
  rw [Fin.le_iff_val_le_val, topSchubertIndex_apply]
  have hstrict : StrictMono (fun t : Fin ℓ ↦ (α t : ℕ)) :=
    fun a b hab ↦ Fin.lt_def.mp (α.lt_iff_lt.mpr hab)
  have hi_lt : (i : ℕ) < ℓ := i.isLt
  let lastIdx : Fin ℓ := ⟨ℓ - 1, by omega⟩
  have hle : i ≤ lastIdx := Fin.le_iff_val_le_val.mpr (by dsimp [lastIdx]; omega)
  have hstep := hstrict.add_sub_le_nat hle
  have hbound : (α lastIdx : ℕ) < m := (α lastIdx).isLt
  have hlast : (lastIdx : ℕ) = ℓ - 1 := rfl
  rw [hlast] at hstep
  change (α i : ℕ) ≤ m - ℓ + (i : ℕ); omega

/-- The Schubert dimension of `topSchubertIndex hℓm` equals `ℓ * (m - ℓ)`. -/
@[simp, grind =]
theorem schubertDim_topSchubertIndex {ℓ m : ℕ} (hℓm : ℓ ≤ m) :
    schubertDim (topSchubertIndex hℓm) = ℓ * (m - ℓ) := by simp [schubertDim_def]

/-- Every `α : Fin ℓ ↪o Fin m` satisfies `schubertDim α ≤ grassmannianDim ℓ m`. -/
theorem schubertDim_le_grassmannianDim {ℓ m : ℕ} (α : Fin ℓ ↪o Fin m) :
    schubertDim α ≤ grassmannianDim ℓ m := by
  have hℓm : ℓ ≤ m := le_of_orderEmbedding α
  rw [grassmannianDim_def, ← schubertDim_topSchubertIndex hℓm]
  exact schubertDim_mono (le_topSchubertIndex hℓm α)

end SchubertDimension

/-! ### 3. Schubert Cells and Plücker Triangularity -/

section SchubertCells

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

private theorem image_univ_orderEmbedding_inj {ℓ m : ℕ} {α β : Fin ℓ ↪o Fin m}
    (h : Finset.univ.image α = Finset.univ.image β) : α = β :=
  Set.powersetCard.ofFinEmbEquiv.injective <| Subtype.ext <| by
    simpa [Set.powersetCard.ofFinEmbEquiv_apply, Finset.map_eq_image] using h

/-- The Schubert cell `C_α(b) ⊆ Gr_K(ℓ, V)` of subspaces with flag pivot set `im(α)`. -/
def schubertCell {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    Set (Grassmannian K ℓ V) :=
  {L | b.flagPivots L.submodule = Finset.univ.image α}

/-- Definitional unfolding of `Grassmannian.schubertCell`. -/
theorem schubertCell_def {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    schubertCell b α = {L | b.flagPivots L.submodule = Finset.univ.image α} := by rfl

/-- Membership characterization of `Grassmannian.schubertCell`. -/
@[simp, grind =]
theorem mem_schubertCell_iff {ℓ m : ℕ} {b : Module.Basis (Fin m) K V} {α : Fin ℓ ↪o Fin m}
    {L : Grassmannian K ℓ V} :
    L ∈ schubertCell b α ↔ b.flagPivots L.submodule = Finset.univ.image α := Iff.rfl

/-- The unique Schubert index `α : Fin ℓ ↪o Fin m` enumerating `b.flagPivots L.submodule`. -/
noncomputable def schubertIndex {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (L : Grassmannian K ℓ V) : Fin ℓ ↪o Fin m :=
  (b.flagPivots L.submodule).orderEmbOfFin
    ((b.card_flagPivots L.submodule).trans L.finrank_submodule)

/-- Definitional unfolding of `Grassmannian.schubertIndex`. -/
theorem schubertIndex_def {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (L : Grassmannian K ℓ V) :
    schubertIndex b L =
      (b.flagPivots L.submodule).orderEmbOfFin
        ((b.card_flagPivots L.submodule).trans L.finrank_submodule) := by rfl

/-- Every `L ∈ Gr_K(ℓ, V)` belongs to `schubertCell b (schubertIndex b L)`. -/
theorem mem_schubertCell_schubertIndex {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (L : Grassmannian K ℓ V) : L ∈ schubertCell b (schubertIndex b L) := by
  rw [mem_schubertCell_iff, schubertIndex_def, ← Finset.coe_inj, Finset.coe_image,
    Finset.coe_univ, Set.image_univ, Finset.range_orderEmbOfFin]

/-- If `L ∈ schubertCell b α`, then `schubertIndex b L = α`. -/
theorem schubertIndex_eq_of_mem_schubertCell {ℓ m : ℕ} {b : Module.Basis (Fin m) K V}
    {α : Fin ℓ ↪o Fin m} {L : Grassmannian K ℓ V} (hL : L ∈ schubertCell b α) :
    schubertIndex b L = α :=
  image_univ_orderEmbedding_inj ((mem_schubertCell_schubertIndex b L).symm.trans hL)

/-- Distinct Schubert indices define disjoint Schubert cells. -/
theorem disjoint_schubertCell {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    {α β : Fin ℓ ↪o Fin m} (h : α ≠ β) : Disjoint (schubertCell b α) (schubertCell b β) :=
  Set.disjoint_left.mpr fun _ hα hβ ↦ h (image_univ_orderEmbedding_inj (hα.symm.trans hβ))

/-- `Gr_K(ℓ, V)` is the union of `schubertCell b α` over all `α : Fin ℓ ↪o Fin m`. -/
theorem iUnion_schubertCell {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) :
    (⋃ α : Fin ℓ ↪o Fin m, schubertCell b α) = Set.univ :=
  Set.eq_univ_of_forall fun L ↦
    Set.mem_iUnion.mpr ⟨schubertIndex b L, mem_schubertCell_schubertIndex b L⟩

/-- Flag-intersection characterization of `Grassmannian.schubertCell`. -/
theorem mem_schubertCell_iff_finrank_inf_flag {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (L : Grassmannian K ℓ V) :
    L ∈ schubertCell b α ↔
      ∀ j : Fin (m + 1), Module.finrank K ↥(L.submodule ⊓ b.flag j) =
        (Finset.univ.filter fun i : Fin ℓ ↦ (α i).castSucc < j).card :=
  b.flagPivots_eq_image_iff α.strictMono

/-- At each pivot step `(α i).succ`, `L ∈ schubertCell b α` meets `b.flag (α i).succ` in
dimension `(i : ℕ) + 1`. -/
theorem finrank_inf_flag_succ_of_mem_schubertCell {ℓ m : ℕ} {b : Module.Basis (Fin m) K V}
    {α : Fin ℓ ↪o Fin m} {L : Grassmannian K ℓ V} (hL : L ∈ schubertCell b α) (i : Fin ℓ) :
    Module.finrank K ↥(L.submodule ⊓ b.flag (α i).succ) = (i : ℕ) + 1 := by
  rw [(mem_schubertCell_iff_finrank_inf_flag b α L).mp hL ((α i).succ)]
  have hset : (Finset.univ.filter fun t : Fin ℓ ↦ (α t).castSucc < (α i).succ) =
      Finset.Iic i := by ext t; simp [Fin.castSucc_lt_succ_iff]
  rw [hset, Fin.card_Iic]

private def schubertCellSubtypeEquiv {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) :
    schubertCell b α ≃ {W : Submodule K V // b.flagPivots W = Finset.univ.image α} where
  toFun L := ⟨L.val.submodule, mem_schubertCell_iff.mp L.property⟩
  invFun W :=
    have : FiniteDimensional K V := Module.Finite.of_basis b
    have hcard : Module.finrank K W.val = ℓ := by
      rw [← b.card_flagPivots W.val, W.property, Finset.card_image_of_injective _ α.injective,
        Finset.card_univ, Fintype.card_fin]
    ⟨⟨W.val, inferInstance, hcard⟩, mem_schubertCell_iff.mpr W.property⟩
  left_inv _ := Subtype.ext (Grassmannian.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- Affine-space parametrization of `schubertCell b α` via `Module.Basis.flagCellEquiv`. -/
noncomputable def schubertCellEquiv {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) :
    schubertCell b α ≃ ((Finset.univ.image α).echelonFreeEntries → K) :=
  (schubertCellSubtypeEquiv b α).trans (b.flagCellEquiv (Finset.univ.image α))

/-- Definitional unfolding of `Grassmannian.schubertCellEquiv` on forward evaluation. -/
theorem schubertCellEquiv_def {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (L : schubertCell b α) :
    schubertCellEquiv b α L =
      b.flagCellEquiv (Finset.univ.image α)
        ⟨L.val.submodule, mem_schubertCell_iff.mp L.property⟩ := by
  rfl

/-- Forward evaluation of `Grassmannian.schubertCellEquiv` at a free-entry position `x`. -/
@[simp]
theorem schubertCellEquiv_apply {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (L : schubertCell b α) (x : (Finset.univ.image α).echelonFreeEntries) :
    schubertCellEquiv b α L x = b.repr (b.flagEchelon L.val.submodule x.val.1) x.val.2 := by
  rw [schubertCellEquiv_def, Module.Basis.flagCellEquiv_apply]

/-- Underlying submodule of `(schubertCellEquiv b α).symm a`. -/
@[simp]
theorem submodule_schubertCellEquiv_symm_apply {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (a : (Finset.univ.image α).echelonFreeEntries → K) :
    (((schubertCellEquiv b α).symm a : schubertCell b α) : Grassmannian K ℓ V).submodule =
      Submodule.span K (Set.range fun s : Finset.univ.image α ↦
        b.echelonRow (Finset.univ.image α) a s) := by
  change ((b.flagCellEquiv (Finset.univ.image α)).symm a : Submodule K V) = _
  exact b.coe_flagCellEquiv_symm_apply (Finset.univ.image α) a

/-- Over a finite field `K`, `Nat.card (schubertCell b α) = |K|^{δ(α)}`. -/
theorem natCard_schubertCell [Fintype K] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) :
    Nat.card (schubertCell b α) = Fintype.card K ^ schubertDim α := by
  rw [Nat.card_congr (schubertCellEquiv b α), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_coe, α.strictMono.card_echelonFreeEntries_image, schubertDim_def]

/-- Linear independence of the reduced echelon vectors `i ↦ b.flagEchelon L.submodule (γ i)` for
`L ∈ schubertCell b γ`. -/
theorem linearIndependent_flagEchelon_of_mem_schubertCell {ℓ m : ℕ}
    {b : Module.Basis (Fin m) K V} {γ : Fin ℓ ↪o Fin m} {L : Grassmannian K ℓ V}
    (hL : L ∈ schubertCell b γ) :
    LinearIndependent K (fun i : Fin ℓ ↦ b.flagEchelon L.submodule (γ i)) := by
  let f : Fin ℓ → b.flagPivots L.submodule := fun i ↦
    ⟨γ i, mem_schubertCell_iff.mp hL ▸ Finset.mem_image_of_mem γ (Finset.mem_univ i)⟩
  exact (b.linearIndependent_flagEchelon L.submodule).comp f fun _ _ h ↦
    γ.injective (congr_arg Subtype.val h)

/-- Span of the reduced echelon vectors `i ↦ b.flagEchelon L.submodule (γ i)` for
`L ∈ schubertCell b γ`. -/
theorem span_flagEchelon_of_mem_schubertCell {ℓ m : ℕ} {b : Module.Basis (Fin m) K V}
    {γ : Fin ℓ ↪o Fin m} {L : Grassmannian K ℓ V} (hL : L ∈ schubertCell b γ) :
    Submodule.span K (Set.range fun i : Fin ℓ ↦ b.flagEchelon L.submodule (γ i)) =
      L.submodule := by
  have hpiv := mem_schubertCell_iff.mp hL
  have hrange : (Set.range fun i : Fin ℓ ↦ b.flagEchelon L.submodule (γ i)) =
      Set.range fun p : b.flagPivots L.submodule ↦ b.flagEchelon L.submodule p := by
    ext x; simp only [Set.mem_range, Subtype.exists]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨γ i, hpiv ▸ Finset.mem_image_of_mem γ (Finset.mem_univ i), hi⟩, ?_⟩
    rintro ⟨j, hj, rfl⟩
    rcases Finset.mem_image.mp (hpiv ▸ hj) with ⟨i, -, rfl⟩
    exact ⟨i, rfl⟩
  rw [hrange, b.span_flagEchelon L.submodule]

/-- Diagonal Plücker normalization on `schubertCell b γ`: the `γ`-th Plücker coordinate of the
reduced echelon basis of `L ∈ schubertCell b γ` equals `1`. -/
theorem repr_exteriorPower_flagEchelon_self {ℓ m : ℕ} {b : Module.Basis (Fin m) K V}
    {γ : Fin ℓ ↪o Fin m} {L : Grassmannian K ℓ V} (hL : L ∈ schubertCell b γ) :
    (b.exteriorPower ℓ).repr
      (exteriorPower.ιMulti K ℓ (fun i ↦ b.flagEchelon L.submodule (γ i)))
      (Set.powersetCard.ofFinEmbEquiv γ) = 1 := by
  have hpiv := mem_schubertCell_iff.mp hL
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  simp only [Equiv.symm_apply_apply, Module.Basis.coord_apply]
  suffices (Matrix.of fun i j : Fin ℓ ↦
      b.repr (b.flagEchelon L.submodule (γ i)) (γ j)) = 1 by rw [this, Matrix.det_one]
  ext i j
  have hj : γ j ∈ b.flagPivots L.submodule := hpiv ▸ Finset.mem_image_of_mem γ (Finset.mem_univ j)
  rw [Matrix.of_apply, b.repr_flagEchelon (γ i) hj, Matrix.one_apply, Finsupp.single_apply]
  simp only [γ.eq_iff_eq]
  exact if_congr eq_comm rfl rfl

/-- Plücker triangularity on `schubertCell b γ`: for every `β : Fin ℓ ↪o Fin m` with `¬ β ≤ γ`,
the `β`-th Plücker coordinate of the reduced echelon basis of `L ∈ schubertCell b γ` vanishes. -/
theorem repr_exteriorPower_flagEchelon_eq_zero_of_not_le {ℓ m : ℕ}
    {b : Module.Basis (Fin m) K V} {β γ : Fin ℓ ↪o Fin m} {L : Grassmannian K ℓ V}
    (hL : L ∈ schubertCell b γ) (hβ : ¬ β ≤ γ) :
    (b.exteriorPower ℓ).repr
      (exteriorPower.ιMulti K ℓ (fun i ↦ b.flagEchelon L.submodule (γ i)))
      (Set.powersetCard.ofFinEmbEquiv β) = 0 := by
  have hpiv := mem_schubertCell_iff.mp hL
  rw [orderEmbedding_le_iff] at hβ; push Not at hβ; rcases hβ with ⟨r, hr⟩
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  simp only [Equiv.symm_apply_apply, Module.Basis.coord_apply]
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hex : ∃ j : Fin ℓ, r ≤ j ∧ σ j ≤ r := by
    by_contra! hall
    have hsub : (Finset.Ici r).image σ ⊆ Finset.Ioi r := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      exact Finset.mem_Ioi.mpr (hall j (Finset.mem_Ici.mp hj))
    have hcard_le : (Finset.Ici r).card ≤ (Finset.Ioi r).card := by
      rw [← Finset.card_image_of_injective _ σ.injective]; exact Finset.card_le_card hsub
    have hssub : Finset.Ioi r ⊂ Finset.Ici r :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.Ioi_subset_Ici_self, fun hEq ↦
        lt_irrefl r (Finset.mem_Ioi.mp (hEq ▸ Finset.mem_Ici.mpr le_rfl))⟩
    exact (Finset.card_lt_card hssub).not_ge hcard_le
  rcases hex with ⟨j, hjr, hσj⟩
  have hzero : b.repr (b.flagEchelon L.submodule (γ (σ j))) (β j) = 0 := by
    have hlt : γ (σ j) < β j := (γ.monotone hσj).trans_lt (hr.trans_le (β.monotone hjr))
    exact (b.mem_flag_iff_repr_eq_zero.mp
      (b.flagEchelon_mem_flag L.submodule (γ (σ j)))) (β j)
      (Fin.succ_le_castSucc_iff.mpr hlt)
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using hzero), smul_zero]

end SchubertCells

/-! ### 4. Schubert Subvarieties and Plücker Linear Sections -/

section SchubertSubvarieties

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- The Schubert subvariety `Ω_α(b) = ⋃_{β ≤ α} C_β(b) ⊆ Gr_K(ℓ, V)`. -/
def schubertSubvariety {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    Set (Grassmannian K ℓ V) :=
  ⋃ β ≤ α, schubertCell b β

/-- Definitional unfolding of `Grassmannian.schubertSubvariety`. -/
theorem schubertSubvariety_def {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    schubertSubvariety b α = ⋃ β ≤ α, schubertCell b β := by rfl

/-- Cell-union membership characterization of `Grassmannian.schubertSubvariety`. -/
theorem mem_schubertSubvariety_iff_exists_cell {ℓ m : ℕ} {b : Module.Basis (Fin m) K V}
    {α : Fin ℓ ↪o Fin m} {L : Grassmannian K ℓ V} :
    L ∈ schubertSubvariety b α ↔ ∃ β ≤ α, L ∈ schubertCell b β := by
  simp [schubertSubvariety_def]

/-- Pivot-set membership characterization of `Grassmannian.schubertSubvariety`. -/
@[simp, grind =]
theorem mem_schubertSubvariety_iff_flagPivots {ℓ m : ℕ} {b : Module.Basis (Fin m) K V}
    {α : Fin ℓ ↪o Fin m} {L : Grassmannian K ℓ V} :
    L ∈ schubertSubvariety b α ↔ ∃ β ≤ α, b.flagPivots L.submodule = Finset.univ.image β := by
  simp [mem_schubertSubvariety_iff_exists_cell]

/-- A subspace `L` belongs to `schubertSubvariety b α` if and only if `schubertIndex b L ≤ α`. -/
theorem mem_schubertSubvariety_iff_schubertIndex_le {ℓ m : ℕ} {b : Module.Basis (Fin m) K V}
    {α : Fin ℓ ↪o Fin m} {L : Grassmannian K ℓ V} :
    L ∈ schubertSubvariety b α ↔ schubertIndex b L ≤ α := by
  rw [mem_schubertSubvariety_iff_exists_cell]
  exact ⟨fun ⟨β, hβα, hL⟩ ↦ (schubertIndex_eq_of_mem_schubertCell hL).trans_le hβα,
    fun h ↦ ⟨schubertIndex b L, h, mem_schubertCell_schubertIndex b L⟩⟩

/-- Every Schubert cell `schubertCell b α` is contained in `schubertSubvariety b α`. -/
theorem schubertCell_subset_schubertSubvariety {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) : schubertCell b α ⊆ schubertSubvariety b α :=
  fun _ hL ↦ mem_schubertSubvariety_iff_exists_cell.mpr ⟨α, le_rfl, hL⟩

/-- Monotonicity of `Grassmannian.schubertSubvariety` in the Bruhat order. -/
theorem schubertSubvariety_mono {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    {α β : Fin ℓ ↪o Fin m} (h : α ≤ β) : schubertSubvariety b α ⊆ schubertSubvariety b β :=
  fun _ hL ↦ mem_schubertSubvariety_iff_schubertIndex_le.mpr
    ((mem_schubertSubvariety_iff_schubertIndex_le.mp hL).trans h)

/-- At `topSchubertIndex hℓm`, the Schubert subvariety is the entire Grassmannian. -/
@[simp]
theorem schubertSubvariety_top {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (hℓm : ℓ ≤ m) :
    schubertSubvariety b (topSchubertIndex hℓm) = Set.univ :=
  Set.eq_univ_of_forall fun L ↦
    mem_schubertSubvariety_iff_schubertIndex_le.mpr (le_topSchubertIndex hℓm (schubertIndex b L))

/-- Classical flag-dimension characterization of `Grassmannian.schubertSubvariety`:
`L ∈ Ω_α(b)` if and only if `dim_K(L ∩ F_{α_i + 1}) ≥ i + 1` for every `i ∈ Fin ℓ`. -/
theorem mem_schubertSubvariety_iff_finrank_inf_flag {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (L : Grassmannian K ℓ V) :
    L ∈ schubertSubvariety b α ↔
      ∀ i : Fin ℓ, (i : ℕ) + 1 ≤ Module.finrank K ↥(L.submodule ⊓ b.flag (α i).succ) := by
  let γ := schubertIndex b L
  have hcell : L ∈ schubertCell b γ := mem_schubertCell_schubertIndex b L
  rw [mem_schubertSubvariety_iff_schubertIndex_le]
  change γ ≤ α ↔ _
  constructor
  · intro hle i
    rw [(mem_schubertCell_iff_finrank_inf_flag b γ L).mp hcell ((α i).succ), ← Fin.card_Iic i]
    refine Finset.card_le_card fun t ht ↦ ?_
    rw [Finset.mem_Iic] at ht
    simpa [Fin.castSucc_lt_succ_iff] using (γ.monotone ht).trans (hle i)
  · intro hdim i
    by_contra! hlt
    have hsub : (Finset.univ.filter fun t : Fin ℓ ↦ (γ t).castSucc < (α i).succ) ⊆
        Finset.Iio i := fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_lt_succ_iff] at ht
      exact Finset.mem_Iio.mpr (γ.lt_iff_lt.mp (ht.trans_lt hlt))
    have hle_card : Module.finrank K ↥(L.submodule ⊓ b.flag (α i).succ) ≤ (i : ℕ) := by
      rw [(mem_schubertCell_iff_finrank_inf_flag b γ L).mp hcell ((α i).succ), ← Fin.card_Iio i]
      exact Finset.card_le_card hsub
    exact (hdim i).not_gt (Nat.lt_succ_of_le hle_card)

/-- Ambient flag truncation: for `0 < ℓ`, every `L ∈ schubertSubvariety b α` satisfies
`L.submodule ≤ b.flag (α_{ℓ-1} + 1)`. -/
theorem submodule_le_flag_of_mem_schubertSubvariety {ℓ m : ℕ} {b : Module.Basis (Fin m) K V}
    {α : Fin ℓ ↪o Fin m} {L : Grassmannian K ℓ V} (hℓ : 0 < ℓ)
    (hL : L ∈ schubertSubvariety b α) :
    L.submodule ≤ b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ := by
  let lastIdx : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
  have hdim := (mem_schubertSubvariety_iff_finrank_inf_flag b α L).mp hL lastIdx
  have hval : (lastIdx : ℕ) + 1 = Module.finrank K L.submodule := by
    rw [L.finrank_submodule]; change (ℓ - 1) + 1 = ℓ; omega
  rw [hval] at hdim
  exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left hdim)

/-- The Plücker linear subspace `W_α(b) ≤ ⋀^ℓ V` spanned by `(b.exteriorPower ℓ) (ofFinEmbEquiv β)`
for `β ≤ α`. -/
noncomputable def pluckerSchubertSubspace {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) : Submodule K (⋀[K]^ℓ V) :=
  Submodule.span K ((fun β ↦ b.exteriorPower ℓ (Set.powersetCard.ofFinEmbEquiv β)) ''
    {β : Fin ℓ ↪o Fin m | β ≤ α})

/-- Definitional unfolding of `Grassmannian.pluckerSchubertSubspace`. -/
theorem pluckerSchubertSubspace_def {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) :
    pluckerSchubertSubspace b α =
      Submodule.span K ((fun β ↦ b.exteriorPower ℓ (Set.powersetCard.ofFinEmbEquiv β)) ''
        {β : Fin ℓ ↪o Fin m | β ≤ α}) := by rfl

/-- The dimension of `pluckerSchubertSubspace b α` equals `(Finset.Iic α).card`. -/
theorem finrank_pluckerSchubertSubspace {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) :
    Module.finrank K (pluckerSchubertSubspace b α) = (Finset.Iic α).card := by
  let f : Finset.Iic α → ⋀[K]^ℓ V :=
    fun β ↦ b.exteriorPower ℓ (Set.powersetCard.ofFinEmbEquiv β.val)
  have hli : LinearIndependent K f :=
    (b.exteriorPower ℓ).linearIndependent.comp _
      (Set.powersetCard.ofFinEmbEquiv.injective.comp Subtype.val_injective)
  have himg : ((fun β ↦ b.exteriorPower ℓ (Set.powersetCard.ofFinEmbEquiv β)) ''
      {β : Fin ℓ ↪o Fin m | β ≤ α}) = Set.range f := by ext x; simp [f]
  rw [pluckerSchubertSubspace_def, himg, finrank_span_eq_card hli, Fintype.card_coe]

/-- Vanishing-coordinate characterization of `pluckerSchubertSubspace b α`. -/
theorem mem_pluckerSchubertSubspace_iff_repr_eq_zero {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (x : ⋀[K]^ℓ V) :
    x ∈ pluckerSchubertSubspace b α ↔
      ∀ β : Fin ℓ ↪o Fin m, ¬ β ≤ α →
        (b.exteriorPower ℓ).repr x (Set.powersetCard.ofFinEmbEquiv β) = 0 := by
  rw [pluckerSchubertSubspace_def, ← Set.image_image (b.exteriorPower ℓ)
    Set.powersetCard.ofFinEmbEquiv, (b.exteriorPower ℓ).mem_span_image]
  constructor
  · intro hsupp β hβ
    by_contra hne
    rcases hsupp (Finsupp.mem_support_iff.mpr hne) with ⟨γ, hγ, hEq⟩
    exact hβ (Set.powersetCard.ofFinEmbEquiv.injective hEq ▸ hγ)
  · intro hzero s hs
    let β := Set.powersetCard.ofFinEmbEquiv.symm s
    have hβs : Set.powersetCard.ofFinEmbEquiv β = s := Equiv.apply_symm_apply _ s
    refine ⟨β, ?_, hβs⟩
    by_contra hnot
    exact Finsupp.mem_support_iff.mp hs (hβs ▸ hzero β hnot)

/-- Plücker linear-section theorem: `L ∈ schubertSubvariety b α` if and only if
`pluckerEmbedding L ∈ (pluckerSchubertSubspace b α).projectivization`. -/
theorem mem_schubertSubvariety_iff_pluckerEmbedding {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (L : Grassmannian K ℓ V) :
    L ∈ schubertSubvariety b α ↔
      pluckerEmbedding L ∈ (pluckerSchubertSubspace b α).projectivization := by
  let γ := schubertIndex b L
  have hcell : L ∈ schubertCell b γ := mem_schubertCell_schubertIndex b L
  have hu_li := linearIndependent_flagEchelon_of_mem_schubertCell hcell
  have hu_span := span_flagEchelon_of_mem_schubertCell hcell
  rw [mem_schubertSubvariety_iff_schubertIndex_le,
    pluckerEmbedding_eq_mk_of_span L hu_li hu_span, Submodule.mk_mem_projectivization_iff,
    mem_pluckerSchubertSubspace_iff_repr_eq_zero]
  change γ ≤ α ↔ _
  exact ⟨fun hle β hβ ↦
    repr_exteriorPower_flagEchelon_eq_zero_of_not_le hcell (fun hβγ ↦ hβ (hβγ.trans hle)),
    fun hzero ↦ by
      by_contra hnot
      exact one_ne_zero ((repr_exteriorPower_flagEchelon_self hcell).symm.trans (hzero γ hnot))⟩

/-- The coordinate `ℓ`-plane spanned by `(b (γ 0), ..., b (γ (ℓ - 1)))` in `Gr_K(ℓ, V)`. -/
noncomputable def coordSubspace {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (γ : Fin ℓ ↪o Fin m) : Grassmannian K ℓ V :=
  ⟨Submodule.span K (Set.range fun i : Fin ℓ ↦ b (γ i)),
    FiniteDimensional.span_of_finite K (Set.finite_range _),
    (finrank_span_eq_card (b.linearIndependent.comp γ γ.injective)).trans (Fintype.card_fin ℓ)⟩

/-- Definitional unfolding of `Grassmannian.coordSubspace`. -/
theorem coordSubspace_def {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (γ : Fin ℓ ↪o Fin m) :
    coordSubspace b γ =
      ⟨Submodule.span K (Set.range fun i : Fin ℓ ↦ b (γ i)),
        FiniteDimensional.span_of_finite K (Set.finite_range _),
        (finrank_span_eq_card (b.linearIndependent.comp γ γ.injective)).trans
          (Fintype.card_fin ℓ)⟩ := by rfl

/-- Underlying submodule of `Grassmannian.coordSubspace`. -/
@[simp, grind =]
theorem coordSubspace_submodule {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (γ : Fin ℓ ↪o Fin m) :
    (coordSubspace b γ).submodule = Submodule.span K (Set.range fun i : Fin ℓ ↦ b (γ i)) := by
  rfl

/-- Each coordinate subspace `coordSubspace b γ` lies in `schubertCell b γ`. -/
theorem coordSubspace_mem_schubertCell {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (γ : Fin ℓ ↪o Fin m) : coordSubspace b γ ∈ schubertCell b γ := by
  rw [mem_schubertCell_iff, coordSubspace_submodule]
  have hrange : (Set.range fun i : Fin ℓ ↦ b (γ i)) =
      Set.range fun s : Finset.univ.image γ ↦ b s.val := by ext x; simp
  rw [hrange]
  exact b.flagPivots_span_eq (fun s ↦ b.self_mem_flag Fin.castSucc_lt_succ)
    (fun s t _ ↦ by simp [Module.Basis.repr_self])

private theorem pluckerEmbedding_coordSubspace {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (γ : Fin ℓ ↪o Fin m) :
    pluckerEmbedding (coordSubspace b γ) =
      Projectivization.mk K (b.exteriorPower ℓ (Set.powersetCard.ofFinEmbEquiv γ))
        ((b.exteriorPower ℓ).ne_zero _) := by
  have hli : LinearIndependent K (fun i : Fin ℓ ↦ b (γ i)) :=
    b.linearIndependent.comp γ γ.injective
  have hb : b.exteriorPower ℓ (Set.powersetCard.ofFinEmbEquiv γ) =
      exteriorPower.ιMulti K ℓ (fun i ↦ b (γ i)) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]; simp [Function.comp_def]
  rw [pluckerEmbedding_eq_mk_of_span (coordSubspace b γ) hli (coordSubspace_submodule b γ)]
  simp [hb]

/-- Linear non-degeneracy of `schubertSubvariety b α` in `ℙ(pluckerSchubertSubspace b α)`: any
linear form on `⋀^ℓ V` vanishing on `(pluckerEmbedding L).rep` for all `L ∈ schubertSubvariety b α`
vanishes on `pluckerSchubertSubspace b α`. -/
theorem eq_zero_on_pluckerSchubertSubspace_of_schubertSubvariety {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) {f : Module.Dual K (⋀[K]^ℓ V)}
    (hf : ∀ L ∈ schubertSubvariety b α, f (pluckerEmbedding L).rep = 0)
    {x : ⋀[K]^ℓ V} (hx : x ∈ pluckerSchubertSubspace b α) : f x = 0 := by
  suffices pluckerSchubertSubspace b α ≤ LinearMap.ker f from this hx
  rw [pluckerSchubertSubspace_def, Submodule.span_le]
  rintro _ ⟨γ, hγα, rfl⟩
  have hmem : coordSubspace b γ ∈ schubertSubvariety b α :=
    schubertSubvariety_mono b hγα
      (schubertCell_subset_schubertSubvariety b γ (coordSubspace_mem_schubertCell b γ))
  have hrep := hf (coordSubspace b γ) hmem
  rw [pluckerEmbedding_coordSubspace b γ] at hrep
  rcases Projectivization.exists_smul_eq_mk_rep K
      (b.exteriorPower ℓ (Set.powersetCard.ofFinEmbEquiv γ))
      ((b.exteriorPower ℓ).ne_zero _) with ⟨u, hu⟩
  rw [← hu, Units.smul_def, map_smul, smul_eq_mul, mul_eq_zero] at hrep
  exact LinearMap.mem_ker.mpr (hrep.resolve_left u.ne_zero)

/-- Projective-span formulation of non-degeneracy: `pluckerEmbedding '' schubertSubvariety b α`
spans `(pluckerSchubertSubspace b α).projectivization`. -/
theorem projectivizationSpan_pluckerEmbedding_schubertSubvariety {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    Projectivization.Subspace.span (pluckerEmbedding '' schubertSubvariety b α) =
      (pluckerSchubertSubspace b α).projectivization := by
  refine le_antisymm ?_ ?_
  · rw [Projectivization.Subspace.span_le_subspace_iff]
    rintro _ ⟨L, hL, rfl⟩
    exact (mem_schubertSubvariety_iff_pluckerEmbedding b α L).mp hL
  · rw [← Projectivization.Subspace.submodule.le_iff_le,
      Projectivization.Subspace.submodule.apply_symm_apply,
      pluckerSchubertSubspace_def, Submodule.span_le]
    rintro _ ⟨γ, hγα, rfl⟩
    rw [SetLike.mem_coe,
      Projectivization.Subspace.mem_submodule_iff _ ((b.exteriorPower ℓ).ne_zero _),
      ← pluckerEmbedding_coordSubspace b γ]
    refine Projectivization.Subspace.subset_span _ ⟨coordSubspace b γ, ?_, rfl⟩
    exact schubertSubvariety_mono b hγα
      (schubertCell_subset_schubertSubvariety b γ (coordSubspace_mem_schubertCell b γ))

/-- Over a finite field `K`, `Nat.card (schubertSubvariety b α) = ∑_{β ≤ α} |K|^{δ(β)}`. -/
theorem natCard_schubertSubvariety [Fintype K] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) :
    Nat.card (schubertSubvariety b α) = ∑ β ∈ Finset.Iic α, Fintype.card K ^ schubertDim β := by
  let e : schubertSubvariety b α ≃ Σ β : Finset.Iic α, schubertCell b β.val :=
    { toFun := fun L ↦
        ⟨⟨schubertIndex b L.val, Finset.mem_Iic.mpr
          (mem_schubertSubvariety_iff_schubertIndex_le.mp L.property)⟩,
          ⟨L.val, mem_schubertCell_schubertIndex b L.val⟩⟩
      invFun := fun p ↦
        ⟨p.2.val, schubertSubvariety_mono b (Finset.mem_Iic.mp p.1.property)
          (schubertCell_subset_schubertSubvariety b p.1.val p.2.property)⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨⟨β, hβ⟩, ⟨L, hL⟩⟩ ↦ by
        have hEq : schubertIndex b L = β := schubertIndex_eq_of_mem_schubertCell hL
        subst hEq; rfl }
  let : ∀ β : Fin ℓ ↪o Fin m, Fintype (schubertCell b β) :=
    fun β ↦ Fintype.ofEquiv _ (schubertCellEquiv b β).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_coe_sort (Finset.Iic α) (fun β ↦ Fintype.card (schubertCell b β))]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, natCard_schubertCell]

end SchubertSubvarieties

/-! ### 5. Concrete Finite-Field Benchmarks on $\mathrm{Gr}_{\mathbb{F}_2}(2, 4)$ -/

section ConcreteWitnesses

/-- The codimension-$1$ divisor Schubert index `(1, 3)` in `Fin 2 ↪o Fin 4`. -/
def schubertDivisorIndex24 : Fin 2 ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono ![1, 3] fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Definitional unfolding of `Grassmannian.schubertDivisorIndex24`. -/
theorem schubertDivisorIndex24_def :
    schubertDivisorIndex24 = OrderEmbedding.ofStrictMono ![1, 3] (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢) := by rfl

/-- Evaluation of `Grassmannian.schubertDivisorIndex24` at `0`. -/
@[simp, grind =]
theorem schubertDivisorIndex24_zero : schubertDivisorIndex24 0 = 1 := by rfl

/-- Evaluation of `Grassmannian.schubertDivisorIndex24` at `1`. -/
@[simp, grind =]
theorem schubertDivisorIndex24_one : schubertDivisorIndex24 1 = 3 := by rfl

/-- The divisor Schubert index `(1, 3)` in `Gr(2, 4)` has Schubert dimension `3`. -/
@[simp, grind =]
theorem schubertDim_schubertDivisorIndex24 : schubertDim schubertDivisorIndex24 = 3 := by
  rw [schubertDim_def, Fin.sum_univ_two]; simp

/-- Over `𝔽_2 = ZMod 2`, the divisor Schubert subvariety `Ω_{(1, 3)} ⊂ Gr_{𝔽_2}(2, 4)` has
cardinality `1 + 2 + 4 + 4 + 8 = 19`. -/
theorem natCard_schubertSubvariety_schubertDivisorIndex24_zmod2 :
    Nat.card (schubertSubvariety (Pi.basisFun (ZMod 2) (Fin 4)) schubertDivisorIndex24) = 19 := by
  rw [natCard_schubertSubvariety, ZMod.card]
  let mk24 (a b : Fin 4) (hab : a < b) : Fin 2 ↪o Fin 4 :=
    OrderEmbedding.ofStrictMono ![a, b] fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [hab] at hij ⊢
  let β01 := mk24 0 1 (by decide)
  let β02 := mk24 0 2 (by decide)
  let β03 := mk24 0 3 (by decide)
  let β12 := mk24 1 2 (by decide)
  have hIic : Finset.Iic schubertDivisorIndex24 =
      {β01, β02, β03, β12, schubertDivisorIndex24} := by
    ext γ
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_singleton, orderEmbedding_le_iff,
      Fin.forall_fin_two, schubertDivisorIndex24_zero, schubertDivisorIndex24_one]
    have hlt : γ 0 < γ 1 := γ.lt_iff_lt.mpr (by decide : (0 : Fin 2) < 1)
    have hext (δ : Fin 2 ↪o Fin 4) : γ = δ ↔ γ 0 = δ 0 ∧ γ 1 = δ 1 :=
      ⟨fun h ↦ ⟨congr_arg (· 0) h, congr_arg (· 1) h⟩,
        fun ⟨h0, h1⟩ ↦ DFunLike.ext _ _ fun i ↦ by fin_cases i <;> assumption⟩
    simp only [hext]
    revert hlt; generalize γ 0 = c0, γ 1 = c1
    fin_cases c0 <;> fin_cases c1 <;> decide
  rw [hIic]
  decide

/-- Positive membership witness on `Gr_{𝔽_2}(2, 4)`: `span(e_1, e_3) ∈ Ω_{(1, 3)}`. -/
theorem coordSubspace_mem_schubertSubvariety_schubertDivisorIndex24_zmod2 :
    coordSubspace (Pi.basisFun (ZMod 2) (Fin 4)) schubertDivisorIndex24 ∈
      schubertSubvariety (Pi.basisFun (ZMod 2) (Fin 4)) schubertDivisorIndex24 :=
  schubertCell_subset_schubertSubvariety _ _
    (coordSubspace_mem_schubertCell _ schubertDivisorIndex24)

/-- Negative non-membership witness on `Gr_{𝔽_2}(2, 4)`: `span(e_2, e_3) ∉ Ω_{(1, 3)}`. -/
theorem coordSubspace_top_notMem_schubertSubvariety_schubertDivisorIndex24_zmod2 :
    coordSubspace (Pi.basisFun (ZMod 2) (Fin 4)) (topSchubertIndex (by decide : 2 ≤ 4)) ∉
      schubertSubvariety (Pi.basisFun (ZMod 2) (Fin 4)) schubertDivisorIndex24 := by
  rw [mem_schubertSubvariety_iff_schubertIndex_le,
    schubertIndex_eq_of_mem_schubertCell (coordSubspace_mem_schubertCell _ _),
    orderEmbedding_le_iff]
  intro h; have h0 := h 0; simp at h0

end ConcreteWitnesses

end Grassmannian
