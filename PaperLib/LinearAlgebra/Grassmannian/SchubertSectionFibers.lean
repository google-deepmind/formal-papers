module

public import PaperLib.LinearAlgebra.Grassmannian.Decomposable
public import PaperLib.LinearAlgebra.Grassmannian.SchubertDecomposable
public import PaperLib.LinearAlgebra.Grassmannian.SchubertVariety

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Flag-Restriction, Affine Fiber Lift, and Counting Helpers for Schubert Sections

This module develops the coordinate-flag restriction, exterior-pairing descent, affine fiber
parametrization, and finite-field subspace counting infrastructure used to analyze hyperplane
sections of Schubert varieties in $\mathrm{Gr}_K(\ell, V)$, all under standard Lean axioms.

## Main declarations

* **Volume and exterior-pairing descent**: `Grassmannian.canonicalVolume`,
  `Grassmannian.canonicalVolume_def`, `Grassmannian.exists_wedgeAnnihilates_map_iff`,
  `Grassmannian.exists_decomposable_with_annihilator`.
* **Initial hyperplane flag and index reductions**:
  `Grassmannian.schubertIndex_eq_top_of_blockEnds_empty`,
  `Grassmannian.tail_val_of_gt_maxBlockEnd`, `Grassmannian.initFlagBasis`,
  `Grassmannian.initFlagBasis_def`, `Grassmannian.coe_initFlagBasis`,
  `Grassmannian.flag_initFlagBasis_map`, `Grassmannian.mem_initFlag_iff_repr_last_eq_zero`,
  `Grassmannian.hyperplaneProj`, `Grassmannian.hyperplaneProj_def`,
  `Grassmannian.coe_hyperplaneProj`, `Grassmannian.dropTailIndex`,
  `Grassmannian.dropTailIndex_def`, `Grassmannian.dropTailIndex_val_of_le`,
  `Grassmannian.dropTailIndex_val_of_not_le`, `Grassmannian.initIndex`,
  `Grassmannian.initIndex_def`, `Grassmannian.initIndex_val`,
  `Grassmannian.schubertDim_eq_dropTail_add`, `Grassmannian.schubertDim_eq_init_add`.
* **Schubert subvariety membership under hyperplane restriction**:
  `Grassmannian.mem_schubertSubvariety_iff_le_maxBlockEnd`,
  `Grassmannian.mem_schubertSubvariety_dropTail_iff`,
  `Grassmannian.mem_schubertSubvariety_init_iff`,
  `Grassmannian.mem_schubertSubvariety_dropTail_of_init_le`,
  `Grassmannian.mem_schubertSubvariety_iff_comap_init`.
* **Affine quotient fiber lift and linear hyperplane analysis**:
  `Grassmannian.fiberLift`, `Grassmannian.fiberLift_def`,
  `Grassmannian.fiberLift_submodule`, `Grassmannian.fiberLift_eq_of_sub_mem`,
  `Grassmannian.fiberLift_not_le_initFlag`, `Grassmannian.fiberLift_comap_initFlag`,
  `Grassmannian.fiberLiftEquiv`, `Grassmannian.fiberLiftEquiv_def`,
  `Grassmannian.fiberLiftEquiv_mk`, `Grassmannian.fiber_linear_analysis`.
* **Finite-field counting and containment fiber bounds**:
  `Grassmannian.natCard_module_eq_pow_finrank`, `Grassmannian.linearMap_surjective_of_ne_zero`,
  `Grassmannian.card_affine_ne_zero_of_ne_zero`, `Grassmannian.card_extensions_not_le_ker`,
  `Grassmannian.natCard_prod_subtype_eq_sum_left`,
  `Grassmannian.natCard_prod_subtype_eq_sum_right`, `Grassmannian.card_init_le_of_mem_dropTail`.

## References

* X. Xiang, *On the minimum distance conjecture for Schubert codes*, IEEE Trans. Inform.
  Theory 54 (2008), 486–488.
* S. R. Ghorpade and P. Singh, *Minimum distance and the minimum weight codewords of Schubert
  codes*, Finite Fields Appl. 49 (2018), 1–28.
* Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen, *Towards the characterization of minimum weight
  codewords of Schubert codes*, arXiv:2603.14247 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset LinearAlgebra.Projectivization

namespace Grassmannian

/-! ### 1. Volume Forms and Exterior-Pairing Descent -/

section ExteriorDescent

variable {K : Type*} [Field K]

/-- Canonical top-degree exterior volume isomorphism `⋀^(dim V) V ≃ₗ[K] K` induced by an
ordered basis `b : Module.Basis (Fin m) K V`. -/
noncomputable def canonicalVolume {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (b : Module.Basis (Fin m) K V) :
    ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K :=
  let bTop := b.exteriorPower (Module.finrank K V)
  let _inst : Module.Finite K ↥(⋀[K]^(Module.finrank K V) V) := Module.Finite.of_basis bTop
  have h1 : Module.finrank K (⋀[K]^(Module.finrank K V) V) = 1 := by
    have hfin : Module.finrank K V = m :=
      (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
    rw [Module.finrank_eq_card_basis bTop, Fintype.card_eq_one_iff]
    exact ⟨⟨Finset.univ, by simp [Set.powersetCard, hfin]⟩, fun s ↦ Subtype.ext
      (Finset.eq_univ_of_card s.val (by simp [Set.powersetCard, hfin]))⟩
  (Module.finBasisOfFinrankEq K _ h1).equivFun.trans (LinearEquiv.funUnique (Fin 1) K K)

/-- Definitional unfolding of `Grassmannian.canonicalVolume`. -/
theorem canonicalVolume_def {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (b : Module.Basis (Fin m) K V) :
    canonicalVolume b =
      (let bTop := b.exteriorPower (Module.finrank K V)
      let _inst : Module.Finite K ↥(⋀[K]^(Module.finrank K V) V) := Module.Finite.of_basis bTop
      have h1 : Module.finrank K (⋀[K]^(Module.finrank K V) V) = 1 := by
        have hfin : Module.finrank K V = m :=
          (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
        rw [Module.finrank_eq_card_basis bTop, Fintype.card_eq_one_iff]
        exact ⟨⟨Finset.univ, by simp [Set.powersetCard, hfin]⟩, fun s ↦ Subtype.ext
          (Finset.eq_univ_of_card s.val (by simp [Set.powersetCard, hfin]))⟩
      (Module.finBasisOfFinrankEq K _ h1).equivFun.trans (LinearEquiv.funUnique (Fin 1) K K)) := by
  rfl

/-- Descent of wedge annihilation along a subspace `U ≤ V`: any complementary `(m - ℓ)`-vector
`z` in `V` induces an `(r - ℓ)`-vector `zU` in `U` with identical wedge annihilation on
`ℓ`-planes lying in `U`. -/
theorem exists_wedgeAnnihilates_map_iff {V : Type*} [AddCommGroup V] [Module K V]
    {m r ℓ : ℕ} (b : Module.Basis (Fin m) K V) {U : Submodule K V}
    (bU : Module.Basis (Fin r) K U) (hℓr : ℓ ≤ r) (hℓm : ℓ ≤ m)
    (z : ⋀[K]^(m - ℓ) V) :
    ∃ zU : ⋀[K]^(r - ℓ) U, ∀ L' : Grassmannian K ℓ U,
      WedgeAnnihilates z (L'.map U.subtype U.injective_subtype) ↔ WedgeAnnihilates zU L' := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : FiniteDimensional K U := Module.Finite.of_basis bU
  have hfinV : Module.finrank K V = m :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
  have hfinU : Module.finrank K U = r :=
    (Module.finrank_eq_card_basis bU).trans (Fintype.card_fin r)
  let volV := canonicalVolume b; let volU := canonicalVolume bU
  have hpV : (m - ℓ) + ℓ = Module.finrank K V := by omega
  have hpU : (r - ℓ) + ℓ = Module.finrank K U := by omega
  let φU : Module.Dual K (⋀[K]^ℓ U) :=
    ((exteriorPower.wedgePairing volV hpV) z).comp (exteriorPower.map ℓ U.subtype)
  let zU : ⋀[K]^(r - ℓ) U := (exteriorPower.wedgePairing volU hpU).toPerfPair.symm φU
  have hzU : (exteriorPower.wedgePairing volU hpU) zU = φU :=
    LinearMap.apply_symm_toPerfPair_self (p := exteriorPower.wedgePairing volU hpU) φU
  refine ⟨zU, fun L' ↦ ?_⟩
  let bL' := Module.finBasisOfFinrankEq K L'.submodule L'.finrank_submodule
  let eL' : L'.submodule ≃ₗ[K] (L'.map U.subtype U.injective_subtype).submodule :=
    (L'.submodule.equivMapOfInjective U.subtype U.injective_subtype).trans
      (LinearEquiv.ofEq _ _ (L'.map_submodule U.subtype U.injective_subtype).symm)
  let bL : Module.Basis (Fin ℓ) K (L'.map U.subtype U.injective_subtype).submodule := bL'.map eL'
  have hbL : (L'.map U.subtype U.injective_subtype).submodule.subtype ∘ bL =
      U.subtype ∘ L'.submodule.subtype ∘ bL' := by ext i; rfl
  rw [wedgeAnnihilates_iff_wedgePairing_eq_zero_of_basis volV hpV bL,
    wedgeAnnihilates_iff_wedgePairing_eq_zero_of_basis volU hpU bL', hbL,
    show exteriorPower.ιMulti K ℓ (U.subtype ∘ L'.submodule.subtype ∘ bL') =
      exteriorPower.map ℓ U.subtype (exteriorPower.ιMulti K ℓ (L'.submodule.subtype ∘ bL')) from
      (exteriorPower.map_apply_ιMulti U.subtype _).symm]
  have heval := LinearMap.congr_fun hzU (exteriorPower.ιMulti K ℓ (L'.submodule.subtype ∘ bL'))
  dsimp only [φU, LinearMap.comp_apply] at heval; rw [heval]

/-- Realization of any `d`-dimensional subspace `W ≤ V` as the annihilator subspace of a
decomposable `d`-vector `z ∈ ⋀[K]^d V`. -/
theorem exists_decomposable_with_annihilator {V : Type*} [AddCommGroup V] [Module K V]
    {d : ℕ} (W : Submodule K V) [FiniteDimensional K W] (hW : Module.finrank K W = d) :
    ∃ z : ⋀[K]^d V, exteriorPower.IsDecomposable z ∧ exteriorPower.annihilatorSubspace z = W := by
  let bW := Module.finBasisOfFinrankEq K W hW
  let w : Fin d → V := W.subtype ∘ bW
  have hw_li : LinearIndependent K w := bW.linearIndependent.map' W.subtype W.ker_subtype
  refine ⟨exteriorPower.ιMulti K d w,
    exteriorPower.isDecomposable_ιMulti_of_linearIndependent hw_li, ?_⟩
  rw [exteriorPower.annihilatorSubspace_ιMulti_eq_span hw_li,
    show Set.range w = W.subtype '' Set.range bW from Set.range_comp _ _,
    ← Submodule.map_span, bW.span_eq, Submodule.map_top, Submodule.range_subtype]

end ExteriorDescent

/-! ### 2. Schubert Block Tails, Initial Hyperplane Flag, and Index Reductions -/

section FlagAndIndices

variable {K : Type*} [Field K]

private lemma val_eq_sub_add_of_no_gap {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1) (i : Fin ℓ)
    (hgap : ∀ j : Fin ℓ, i ≤ j → j < ⟨ℓ - 1, by omega⟩ → j ∉ schubertBlockEnds α) :
    (α i : ℕ) = m - ℓ + i.val := by
  have hsub := schubertBlockEnds_consecutive_sub α
    (a := i) (b := ⟨ℓ - 1, by omega⟩) (Fin.le_iff_val_le_val.mpr (by dsimp; omega)) hgap
    (j := (ℓ - 1) - i.val) (le_refl _)
  have hidx : (⟨(ℓ - 1) - ((ℓ - 1) - i.val), by omega⟩ : Fin ℓ) = i := by ext; dsimp; omega
  have hval := hsub.2; rw [hidx, hlast] at hval
  have hℓm : ℓ ≤ m := le_of_orderEmbedding α
  dsimp only at *; omega

/-- If `α : Fin ℓ ↪o Fin m` ends at `m - 1` and has no interior block-end gaps, then `α` is
the top Schubert index `topSchubertIndex`. -/
theorem schubertIndex_eq_top_of_blockEnds_empty {ℓ m : ℕ} (hℓ : 1 ≤ ℓ)
    (α : Fin ℓ ↪o Fin m) (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1)
    (hempty : schubertBlockEnds α = ∅) :
    α = topSchubertIndex (le_of_orderEmbedding α) := by
  ext i; rw [topSchubertIndex_apply]
  exact val_eq_sub_add_of_no_gap hℓ α hlast i fun j _ _ ↦ hempty ▸ Finset.notMem_empty j

/-- Every coordinate strictly beyond the maximum block end `k` of `α` lies in the terminal
consecutive block ending at `m - 1`, so `(α i : ℕ) = m - ℓ + i.1`. -/
theorem tail_val_of_gt_maxBlockEnd {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1)
    {k : Fin ℓ} (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k)
    {i : Fin ℓ} (hi : k < i) :
    (α i : ℕ) = m - ℓ + i.val :=
  val_eq_sub_add_of_no_gap hℓ α hlast i fun j hij _ hj ↦
    not_lt_of_ge (hk_max j hj) (lt_of_lt_of_le hi hij)

/-- The ordered basis `(b 0, ..., b (m - 2))` of the initial hyperplane `b.flag ⟨m - 1, _⟩`
when `1 ≤ m`. -/
noncomputable def initFlagBasis {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m) :
    Module.Basis (Fin (m - 1)) K ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩) := by
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩
  let v : Fin (m - 1) → H := fun j ↦
    ⟨b ⟨j.val, by omega⟩, b.self_mem_flag (Fin.lt_def.mpr (by dsimp; omega))⟩
  have hv_li : LinearIndependent K v := LinearIndependent.of_comp H.subtype
    (b.linearIndependent.comp (fun j : Fin (m - 1) ↦ ⟨j.val, by omega⟩)
      fun _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    rintro ⟨x, hx⟩ -
    have hmap : (Submodule.span K (Set.range v)).map H.subtype = H := by
      rw [Submodule.map_span, ← Set.range_comp]
      change Submodule.span K (Set.range fun j : Fin (m - 1) ↦ b ⟨j.val, by omega⟩) =
        b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩
      rw [Module.Basis.flag]; congr 1; ext y
      simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), hj⟩,
        fun ⟨i, hi, hix⟩ ↦ ⟨⟨i.val, Fin.lt_def.mp hi⟩, hix⟩⟩
    rcases Submodule.mem_map.mp (hmap.symm ▸ hx) with ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  exact Module.Basis.mk hv_li hv_span

/-- Definitional evaluation of `Grassmannian.initFlagBasis` inside `b.flag ⟨m - 1, _⟩`. -/
theorem initFlagBasis_def {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m) (j : Fin (m - 1)) :
    initFlagBasis b hm j =
      ⟨b ⟨j.val, by omega⟩, b.self_mem_flag (Fin.lt_def.mpr (by dsimp; omega))⟩ := by
  simp [initFlagBasis]

/-- Coercion of the `j`-th element of `Grassmannian.initFlagBasis` to the ambient space `V`. -/
@[simp, grind =]
theorem coe_initFlagBasis {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m) (j : Fin (m - 1)) :
    (initFlagBasis b hm j : V) = b ⟨j.val, by omega⟩ := by
  simp [initFlagBasis]

/-- Pushing forward a flag step of `initFlagBasis b hm` along the inclusion into `V` recovers
the corresponding flag step of `b`. -/
theorem flag_initFlagBasis_map {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m) (r : Fin m) :
    ((initFlagBasis b hm).flag ⟨r.val, by omega⟩).map
        (b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩).subtype =
      b.flag r.castSucc := by
  change (Submodule.span K ((initFlagBasis b hm) '' {i | i.castSucc < ⟨r.val, by omega⟩})).map _ =
    Submodule.span K (b '' {i | i.castSucc < r.castSucc})
  rw [Submodule.map_span, Set.image_image]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.coe_subtype, coe_initFlagBasis]
  refine ⟨fun ⟨j, hj, h⟩ ↦
      ⟨⟨j.val, by omega⟩, Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hj), h⟩,
    fun ⟨i, hi, h⟩ ↦ by
      have hilt : i.val < r.val := Fin.lt_def.mp hi
      exact ⟨⟨i.val, by omega⟩, Fin.lt_def.mpr (by dsimp; omega), h⟩⟩

/-- Membership in the codimension-one flag step `b.flag ⟨m - 1, _⟩` is equivalent to vanishing
of the terminal coordinate `b.repr x ⟨m - 1, _⟩`. -/
theorem mem_initFlag_iff_repr_last_eq_zero {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m) (x : V) :
    x ∈ b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩ ↔ b.repr x ⟨m - 1, by omega⟩ = 0 := by
  let last : Fin m := ⟨m - 1, by omega⟩
  have htop : x ∈ b.flag last.succ := by
    have : last.succ = Fin.last m := by ext; dsimp [last]; omega
    rw [this, b.flag_last]; trivial
  have hcast : (⟨m - 1, Nat.sub_lt_succ m 1⟩ : Fin (m + 1)) = last.castSucc := rfl
  rw [hcast]
  exact b.mem_flag_castSucc_iff_of_mem_flag_succ htop

/-- Linear projection from `V` onto the initial hyperplane `b.flag ⟨m - 1, _⟩` along the last
basis vector `b ⟨m - 1, _⟩`. -/
noncomputable def hyperplaneProj {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m) :
    V →ₗ[K] ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩) :=
  let last : Fin m := ⟨m - 1, by omega⟩
  LinearMap.codRestrict (b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)
    (LinearMap.id - (b.coord last).smulRight (b last)) fun x ↦ by
      rw [mem_initFlag_iff_repr_last_eq_zero b hm]; simp [last]

/-- Definitional unfolding of `Grassmannian.hyperplaneProj`. -/
theorem hyperplaneProj_def {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m) :
    hyperplaneProj b hm =
      LinearMap.codRestrict (b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)
        (LinearMap.id - (b.coord ⟨m - 1, by omega⟩).smulRight (b ⟨m - 1, by omega⟩))
        fun x ↦ by rw [mem_initFlag_iff_repr_last_eq_zero b hm]; simp := by
  rfl

/-- Coercion formula for `Grassmannian.hyperplaneProj` in the ambient space `V`. -/
@[simp, grind =]
theorem coe_hyperplaneProj {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m) (x : V) :
    (hyperplaneProj b hm x : V) = x - b.repr x ⟨m - 1, by omega⟩ • b ⟨m - 1, by omega⟩ := by
  rfl

/-- The reduced Schubert index `α' : Fin ℓ ↪o Fin (m - 1)` obtained by keeping coordinates `≤ k`
unchanged and shifting the terminal block (`> k`) down by `1`. -/
def dropTailIndex {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1)
    {k : Fin ℓ} (hk_mem : k ∈ schubertBlockEnds α)
    (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k) :
    Fin ℓ ↪o Fin (m - 1) :=
  have hk_gap := (mem_schubertBlockEnds_iff.mp hk_mem)
  have hℓm : ℓ ≤ m := le_of_orderEmbedding α
  OrderEmbedding.ofStrictMono
    (fun i ↦ if hi : i ≤ k then
        ⟨(α i : ℕ), by
          have h1 : (α i : ℕ) ≤ (α k : ℕ) := Fin.le_iff_val_le_val.mp (α.monotone hi)
          have h2 : (α k : ℕ) + 2 ≤ (α ⟨k.val + 1, hk_gap.1⟩ : ℕ) := hk_gap.2
          have h3 : (α ⟨k.val + 1, hk_gap.1⟩ : ℕ) < m := (α ⟨k.val + 1, hk_gap.1⟩).isLt
          omega⟩
      else
        ⟨(α i : ℕ) - 1, by
          have htail := tail_val_of_gt_maxBlockEnd hℓ α hlast hk_max (not_le.mp hi); omega⟩)
    (fun i j hij ↦ by
      dsimp only
      split_ifs with hi hj hj
      · exact Fin.lt_def.mpr (Fin.lt_def.mp (α.lt_iff_lt.mpr hij))
      · have h1 : (α i : ℕ) ≤ (α k : ℕ) := Fin.le_iff_val_le_val.mp (α.monotone hi)
        have h2 : (α k : ℕ) + 2 ≤ (α ⟨k.val + 1, hk_gap.1⟩ : ℕ) := hk_gap.2
        have h3 : (α ⟨k.val + 1, hk_gap.1⟩ : ℕ) ≤ (α j : ℕ) :=
          Fin.le_iff_val_le_val.mp (α.monotone (Fin.le_iff_val_le_val.mpr (by
            have : k.val < j.val := Fin.lt_def.mp (not_le.mp hj); dsimp; omega)))
        exact Fin.lt_def.mpr (by dsimp; omega)
      · exact absurd (hij.le.trans hj) hi
      · have hti := tail_val_of_gt_maxBlockEnd hℓ α hlast hk_max (not_le.mp hi)
        have htj := tail_val_of_gt_maxBlockEnd hℓ α hlast hk_max (not_le.mp hj)
        have hij' : i.val < j.val := Fin.lt_def.mp hij
        exact Fin.lt_def.mpr (by dsimp; omega))

/-- Coordinate evaluation of `Grassmannian.dropTailIndex` on indices `i ≤ k`. -/
theorem dropTailIndex_val_of_le {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1)
    {k : Fin ℓ} (hk_mem : k ∈ schubertBlockEnds α)
    (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k) {i : Fin ℓ} (hi : i ≤ k) :
    (dropTailIndex hℓ α hlast hk_mem hk_max i : ℕ) = (α i : ℕ) := by
  change (if h : i ≤ k then (⟨(α i : ℕ), _⟩ : Fin (m - 1)) else _).val = (α i : ℕ)
  split_ifs; rfl

/-- Coordinate evaluation of `Grassmannian.dropTailIndex` on indices `¬ i ≤ k`. -/
theorem dropTailIndex_val_of_not_le {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1)
    {k : Fin ℓ} (hk_mem : k ∈ schubertBlockEnds α)
    (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k) {i : Fin ℓ} (hi : ¬ i ≤ k) :
    (dropTailIndex hℓ α hlast hk_mem hk_max i : ℕ) = (α i : ℕ) - 1 := by
  change (if h : i ≤ k then _ else (⟨(α i : ℕ) - 1, _⟩ : Fin (m - 1))).val = (α i : ℕ) - 1
  split_ifs; rfl

/-- Definitional coordinate formula for `Grassmannian.dropTailIndex`. -/
theorem dropTailIndex_def {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1)
    {k : Fin ℓ} (hk_mem : k ∈ schubertBlockEnds α)
    (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k) (i : Fin ℓ) :
    (dropTailIndex hℓ α hlast hk_mem hk_max i : ℕ) =
      if i ≤ k then (α i : ℕ) else (α i : ℕ) - 1 := by
  by_cases hi : i ≤ k
  · simp [dropTailIndex_val_of_le hℓ α hlast hk_mem hk_max hi, hi]
  · simp [dropTailIndex_val_of_not_le hℓ α hlast hk_mem hk_max hi, hi]

/-- The initial Schubert index `Fin (ℓ - 1) ↪o Fin (m - 1)` formed by deleting the terminal
coordinate `(α ⟨ℓ - 1, _⟩ : ℕ) = m - 1`. -/
def initIndex {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1) :
    Fin (ℓ - 1) ↪o Fin (m - 1) :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨(α ⟨i.val, by omega⟩ : ℕ), by
      have hαlt : (α ⟨i.val, by omega⟩ : ℕ) < (α ⟨ℓ - 1, by omega⟩ : ℕ) :=
        Fin.lt_def.mp (α.lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega)))
      omega⟩)
    (fun i j hij ↦ Fin.lt_def.mpr (Fin.lt_def.mp (α.lt_iff_lt.mpr (Fin.lt_def.mpr (by
      simpa using Fin.lt_def.mp hij)))))

/-- Definitional coordinate formula for `Grassmannian.initIndex`. -/
theorem initIndex_def {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1) (i : Fin (ℓ - 1)) :
    (initIndex hℓ α hlast i : ℕ) = (α ⟨i.val, by omega⟩ : ℕ) := by
  rfl

/-- Coordinate evaluation of `Grassmannian.initIndex`. -/
@[simp, grind =]
theorem initIndex_val {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1) (i : Fin (ℓ - 1)) :
    (initIndex hℓ α hlast i : ℕ) = (α ⟨i.val, by omega⟩ : ℕ) := by
  rfl

/-- Schubert dimension relation between `α` and `dropTailIndex`. -/
theorem schubertDim_eq_dropTail_add {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1)
    {k : Fin ℓ} (hk_mem : k ∈ schubertBlockEnds α)
    (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k) :
    schubertDim α =
      schubertDim (dropTailIndex hℓ α hlast hk_mem hk_max) + (ℓ - (k.val + 1)) := by
  have hk_gap := mem_schubertBlockEnds_iff.mp hk_mem
  have hℓm : ℓ ≤ m := le_of_orderEmbedding α
  have hlt_m : ℓ < m := by
    have h1 := hk_gap.2
    have h2 : (α ⟨k.val + 1, hk_gap.1⟩ : ℕ) = m - ℓ + (k.val + 1) :=
      tail_val_of_gt_maxBlockEnd hℓ α hlast hk_max (Fin.lt_def.mpr (by dsimp; omega))
    have h3 : k.val ≤ (α k : ℕ) := val_le_orderEmbedding_apply α k
    omega
  rw [schubertDim_def, schubertDim_def]
  have hcard : (Finset.univ.filter fun i : Fin ℓ ↦ k < i).card = ℓ - (k.val + 1) := by
    rw [show (Finset.univ.filter fun i : Fin ℓ ↦ k < i) = Finset.Ioi k by ext i; simp, Fin.card_Ioi]
    omega
  rw [← hcard, Finset.card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin ℓ ↦ k < i), ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin ℓ ↦ k < i) (f := fun i ↦ ((dropTailIndex hℓ α hlast hk_mem hk_max) i : ℕ) - i.val)]
  have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ ¬ k < i), ((α i : ℕ) - i.val) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ ¬ k < i),
        ((dropTailIndex hℓ α hlast hk_mem hk_max i : ℕ) - i.val) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [dropTailIndex_val_of_le hℓ α hlast hk_mem hk_max (not_lt.mp (Finset.mem_filter.mp hi).2)]
  have hsum_gt : ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ k < i), ((α i : ℕ) - i.val) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ k < i),
        ((dropTailIndex hℓ α hlast hk_mem hk_max i : ℕ) - i.val) +
      ∑ _i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ k < i), 1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : k < i := (Finset.mem_filter.mp hi).2
    have htail := tail_val_of_gt_maxBlockEnd hℓ α hlast hk_max hik
    rw [dropTailIndex_val_of_not_le hℓ α hlast hk_mem hk_max (not_le.mpr hik)]; omega
  omega

/-- Schubert dimension relation between `α` and `initIndex`. -/
theorem schubertDim_eq_init_add {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1) :
    schubertDim α = schubertDim (initIndex hℓ α hlast) + (m - ℓ) := by
  have hℓm : ℓ ≤ m := le_of_orderEmbedding α
  rw [schubertDim_def, schubertDim_def]
  have hsplit : ∑ i : Fin ℓ, ((α i : ℕ) - i.val) =
      (∑ i : Fin (ℓ - 1), ((α ⟨i.val, by omega⟩ : ℕ) - i.val)) +
        ((α ⟨ℓ - 1, by omega⟩ : ℕ) - (ℓ - 1)) := by
    let e : Fin ℓ ≃ Fin ((ℓ - 1) + 1) := finCongr (by omega)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_castSucc]; congr 1
  rw [hsplit, hlast, show ∑ i : Fin (ℓ - 1), ((initIndex hℓ α hlast i : ℕ) - i.val) =
    ∑ i : Fin (ℓ - 1), ((α ⟨i.val, by omega⟩ : ℕ) - i.val) by simp only [initIndex_val]]
  omega

end FlagAndIndices

/-! ### 3. Schubert Subvariety Membership under Hyperplane Restriction -/

section SchubertRestriction

variable {K : Type*} [Field K]

private lemma finrank_inf_ge_of_sum_sub {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A B : Submodule K V) :
    Module.finrank K A + Module.finrank K B ≤
      Module.finrank K V + Module.finrank K ↥(A ⊓ B) := by
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hle : Module.finrank K ↥(A ⊔ B) ≤ Module.finrank K V := Submodule.finrank_le _
  omega

/-- Membership in `schubertSubvariety b α` only needs to be checked on indices `i ≤ k` up to the
maximum block end `k` when `α (ℓ - 1) = m - 1`. -/
theorem mem_schubertSubvariety_iff_le_maxBlockEnd {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1)
    {k : Fin ℓ} (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k)
    (L : Grassmannian K ℓ V) :
    L ∈ schubertSubvariety b α ↔
      ∀ i : Fin ℓ, i ≤ k → i.val + 1 ≤ Module.finrank K ↥(L.submodule ⊓ b.flag (α i).succ) := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hfinV : Module.finrank K V = m :=
    (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
  rw [mem_schubertSubvariety_iff_finrank_inf_flag]
  refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hik : i ≤ k
  · exact h i hik
  · have htail := tail_val_of_gt_maxBlockEnd hℓ α hlast hk_max (not_le.mp hik)
    have hge := finrank_inf_ge_of_sum_sub L.submodule (b.flag (α i).succ)
    rw [L.finrank_submodule, b.finrank_flag, hfinV] at hge
    have hℓm : ℓ ≤ m := le_of_orderEmbedding α
    dsimp only [Fin.val_succ] at hge
    omega

private lemma finrank_sup_span_singleton_of_notMem {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : Submodule K V) {v : V} (hv : v ∉ U) :
    Module.finrank K ↥(U ⊔ K ∙ v) = Module.finrank K U + 1 := by
  have hne : v ≠ 0 := fun h0 ↦ hv (h0 ▸ U.zero_mem)
  have hinf : U ⊓ (K ∙ v) = ⊥ := eq_bot_iff.mpr fun x ⟨hxU, hxV⟩ ↦ by
    rcases Submodule.mem_span_singleton.mp hxV with ⟨t, rfl⟩
    by_cases ht : t = 0
    · simp [ht]
    · exfalso; exact hv (by simpa [ht] using U.smul_mem t⁻¹ hxU)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq U (K ∙ v)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne] at hadd; exact hadd

private lemma flag_initFlagBasis_succ_map {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {k : Fin ℓ} (hk_mem : k ∈ schubertBlockEnds α) (hm : 1 ≤ m)
    {i : Fin ℓ} (hik : i ≤ k) {j : Fin (m - 1)} (hj : (j : ℕ) = (α i : ℕ)) :
    ((initFlagBasis b hm).flag j.succ).map (b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩).subtype =
      b.flag (α i).succ := by
  have hk_gap := mem_schubertBlockEnds_iff.mp hk_mem
  have hlt_m : (α i : ℕ) + 1 < m := by
    have := Fin.le_iff_val_le_val.mp (α.monotone hik)
    have := hk_gap.2; have := (α ⟨k.val + 1, hk_gap.1⟩).isLt; omega
  have hidx : j.succ = ⟨(α i : ℕ) + 1, by omega⟩ := by ext; simp [hj]
  rw [hidx]; exact flag_initFlagBasis_map b hm ⟨(α i : ℕ) + 1, hlt_m⟩

/-- An `ℓ`-plane `L''` inside the initial hyperplane belongs to `schubertSubvariety` for
`dropTailIndex` if and only if its pushforward to `V` belongs to `schubertSubvariety b α`. -/
theorem mem_schubertSubvariety_dropTail_iff {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1)
    {k : Fin ℓ} (hk_mem : k ∈ schubertBlockEnds α)
    (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k)
    (hm : 1 ≤ m) (L'' : Grassmannian K ℓ ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)) :
    L'' ∈ schubertSubvariety (initFlagBasis b hm) (dropTailIndex hℓ α hlast hk_mem hk_max) ↔
      L''.map (b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩).subtype (Submodule.injective_subtype _) ∈
        schubertSubvariety b α := by
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩
  let b' := initFlagBasis b hm
  let α' := dropTailIndex hℓ α hlast hk_mem hk_max
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : FiniteDimensional K H := Module.Finite.of_basis b'
  have hfinH : Module.finrank K H = m - 1 :=
    (Module.finrank_eq_card_basis b').trans (Fintype.card_fin (m - 1))
  rw [mem_schubertSubvariety_iff_finrank_inf_flag,
    mem_schubertSubvariety_iff_le_maxBlockEnd hℓ b α hlast hk_max]
  have hfin_eq : ∀ i : Fin ℓ, i ≤ k →
      Module.finrank K ↥(L''.submodule ⊓ b'.flag (α' i).succ) =
        Module.finrank K ↥((L''.map H.subtype H.injective_subtype).submodule ⊓
          b.flag (α i).succ) := fun i hik ↦ by
    have hflag := flag_initFlagBasis_succ_map b α hk_mem hm hik
      (dropTailIndex_val_of_le hℓ α hlast hk_mem hk_max hik)
    have hmap : (L''.map H.subtype H.injective_subtype).submodule ⊓ b.flag (α i).succ =
        (L''.submodule ⊓ b'.flag (α' i).succ).map H.subtype := by
      rw [map_submodule, ← hflag, Submodule.map_inf H.subtype H.injective_subtype]
    rw [hmap, ← LinearEquiv.finrank_eq
      ((L''.submodule ⊓ b'.flag (α' i).succ).equivMapOfInjective H.subtype H.injective_subtype)]
  refine ⟨fun h i hik ↦ (hfin_eq i hik) ▸ h i, fun h i ↦ ?_⟩
  by_cases hik : i ≤ k
  · rw [hfin_eq i hik]; exact h i hik
  · have htail := tail_val_of_gt_maxBlockEnd hℓ α hlast hk_max (not_le.mp hik)
    have hα'_val : (α' i : ℕ) = (α i : ℕ) - 1 :=
      dropTailIndex_val_of_not_le hℓ α hlast hk_mem hk_max hik
    have hge := finrank_inf_ge_of_sum_sub L''.submodule (b'.flag (α' i).succ)
    rw [L''.finrank_submodule, b'.finrank_flag, hfinH] at hge
    have hℓm : ℓ ≤ m := le_of_orderEmbedding α
    change i.val + 1 ≤ Module.finrank K ↥(L''.submodule ⊓ b'.flag (α' i).succ)
    dsimp only [Fin.val_succ] at hge; omega

/-- Membership of an `(ℓ - 1)`-plane `L'` inside the initial hyperplane in
`schubertSubvariety (initFlagBasis b hm) (initIndex hℓ α hlast)` reduces to indices `i.1 ≤ k.1`. -/
theorem mem_schubertSubvariety_init_iff {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1)
    {k : Fin ℓ} (_hk_mem : k ∈ schubertBlockEnds α)
    (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k)
    (hm : 1 ≤ m) (L' : Grassmannian K (ℓ - 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)) :
    L' ∈ schubertSubvariety (initFlagBasis b hm) (initIndex hℓ α hlast) ↔
      ∀ i : Fin (ℓ - 1), i.val ≤ k.val →
        i.val + 1 ≤ Module.finrank K
          ↥(L'.submodule ⊓ (initFlagBasis b hm).flag (initIndex hℓ α hlast i).succ) := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : FiniteDimensional K ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩) :=
    Module.Finite.of_basis (initFlagBasis b hm)
  have hfinH : Module.finrank K ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩) = m - 1 :=
    (Module.finrank_eq_card_basis (initFlagBasis b hm)).trans (Fintype.card_fin (m - 1))
  rw [mem_schubertSubvariety_iff_finrank_inf_flag]
  refine ⟨fun h i _ ↦ h i, fun h i ↦ ?_⟩
  by_cases hik : i.val ≤ k.val
  · exact h i hik
  · have htail := tail_val_of_gt_maxBlockEnd hℓ α hlast hk_max
      (Fin.lt_def.mpr (show k.val < (⟨i.val, by omega⟩ : Fin ℓ).val by dsimp; omega))
    have hge := finrank_inf_ge_of_sum_sub L'.submodule
      ((initFlagBasis b hm).flag (initIndex hℓ α hlast i).succ)
    rw [L'.finrank_submodule, (initFlagBasis b hm).finrank_flag, hfinH] at hge
    have hℓm : ℓ ≤ m := le_of_orderEmbedding α
    change i.val + 1 ≤ Module.finrank K
      ↥(L'.submodule ⊓ (initFlagBasis b hm).flag (initIndex hℓ α hlast i).succ)
    have hge' : (ℓ - 1) + (m - ℓ + i.val + 1) ≤
        (m - 1) + Module.finrank K
          ↥(L'.submodule ⊓ (initFlagBasis b hm).flag (initIndex hℓ α hlast i).succ) := by
      simpa [Fin.val_succ, initIndex_val, htail] using hge
    omega

/-- Any `ℓ`-plane `L''` in the initial hyperplane containing a plane `L'` from the `initIndex`
Schubert subvariety lies in the `dropTailIndex` Schubert subvariety. -/
theorem mem_schubertSubvariety_dropTail_of_init_le {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1)
    {k : Fin ℓ} (hk_mem : k ∈ schubertBlockEnds α)
    (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k)
    (hm : 1 ≤ m) {L' : Grassmannian K (ℓ - 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)}
    (hL' : L' ∈ schubertSubvariety (initFlagBasis b hm) (initIndex hℓ α hlast))
    {L'' : Grassmannian K ℓ ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)}
    (hle : L'.submodule ≤ L''.submodule) :
    L'' ∈ schubertSubvariety (initFlagBasis b hm) (dropTailIndex hℓ α hlast hk_mem hk_max) := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : FiniteDimensional K ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩) :=
    Module.Finite.of_basis (initFlagBasis b hm)
  have hk_gap := mem_schubertBlockEnds_iff.mp hk_mem
  rw [mem_schubertSubvariety_dropTail_iff hℓ b α hlast hk_mem hk_max hm,
    mem_schubertSubvariety_iff_le_maxBlockEnd hℓ b α hlast hk_max]
  intro i hik
  have hilt : i.val < ℓ - 1 := by
    have := Fin.le_iff_val_le_val.mp hik; have := hk_gap.1; omega
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩
  let b' := initFlagBasis b hm
  let αInit := initIndex hℓ α hlast
  let i' : Fin (ℓ - 1) := ⟨i.val, hilt⟩
  have h1 := (mem_schubertSubvariety_iff_finrank_inf_flag b' αInit L').mp hL' i'
  have hflag := flag_initFlagBasis_succ_map b α hk_mem hm hik
    (j := αInit i') (initIndex_val hℓ α hlast i')
  have hle_map : (L'.submodule ⊓ b'.flag (αInit i').succ).map H.subtype ≤
      (L''.map H.subtype H.injective_subtype).submodule ⊓ b.flag (α i).succ := by
    rw [map_submodule, ← hflag, Submodule.map_inf H.subtype H.injective_subtype]
    exact inf_le_inf_right _ (Submodule.map_mono hle)
  have hfin := LinearEquiv.finrank_eq
    ((L'.submodule ⊓ b'.flag (αInit i').succ).equivMapOfInjective H.subtype H.injective_subtype)
  exact h1.trans (hfin.symm ▸ Submodule.finrank_mono hle_map)

/-- For an `ℓ`-plane `L` in `V` whose intersection with the initial hyperplane is `L'`, `L` lies
in `schubertSubvariety b α` if and only if `L'` lies in `schubertSubvariety` for `initIndex`. -/
theorem mem_schubertSubvariety_iff_comap_init {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1)
    {k : Fin ℓ} (hk_mem : k ∈ schubertBlockEnds α)
    (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k)
    (hm : 1 ≤ m) {L : Grassmannian K ℓ V}
    (L' : Grassmannian K (ℓ - 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩))
    (hcomap : L.submodule.comap (b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩).subtype = L'.submodule) :
    L ∈ schubertSubvariety b α ↔
      L' ∈ schubertSubvariety (initFlagBasis b hm) (initIndex hℓ α hlast) := by
  have hk_gap := mem_schubertBlockEnds_iff.mp hk_mem
  rw [mem_schubertSubvariety_iff_le_maxBlockEnd hℓ b α hlast hk_max,
    mem_schubertSubvariety_init_iff hℓ b α hlast hk_mem hk_max hm]
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩
  let b' := initFlagBasis b hm
  let αInit := initIndex hℓ α hlast
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : FiniteDimensional K H := Module.Finite.of_basis b'
  have hfin_eq : ∀ (i : Fin ℓ) (hik : i ≤ k),
      Module.finrank K ↥(L.submodule ⊓ b.flag (α i).succ) =
        Module.finrank K ↥(L'.submodule ⊓ b'.flag (αInit ⟨i.val, by
          have := Fin.le_iff_val_le_val.mp hik; have := hk_gap.1; omega⟩).succ) := fun i hik ↦ by
    have hilt : i.val < ℓ - 1 := by
      have := Fin.le_iff_val_le_val.mp hik; have := hk_gap.1; omega
    have hflag := flag_initFlagBasis_succ_map b α hk_mem hm hik
      (j := αInit ⟨i.val, hilt⟩) (initIndex_val hℓ α hlast ⟨i.val, hilt⟩)
    have hle_H : b.flag (α i).succ ≤ H := by rw [← hflag]; rintro _ ⟨y, _, rfl⟩; exact y.property
    have hmapL' : L'.submodule.map H.subtype = L.submodule ⊓ H := by
      rw [← hcomap, Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
    have hinf_eq : (L'.submodule ⊓ b'.flag (αInit ⟨i.val, hilt⟩).succ).map H.subtype =
        L.submodule ⊓ b.flag (α i).succ := by
      rw [Submodule.map_inf H.subtype H.injective_subtype, hmapL', hflag, inf_assoc,
        inf_eq_right.mpr hle_H]
    rw [← hinf_eq, ← LinearEquiv.finrank_eq
      ((L'.submodule ⊓ b'.flag (αInit ⟨i.val, hilt⟩).succ).equivMapOfInjective
        H.subtype H.injective_subtype)]
  refine ⟨fun h i hik ↦ ?_, fun h i hik ↦ ?_⟩
  · have hi' : (⟨i.val, by omega⟩ : Fin ℓ) ≤ k := Fin.le_iff_val_le_val.mpr hik
    rw [← hfin_eq ⟨i.val, by omega⟩ hi']; exact h ⟨i.val, by omega⟩ hi'
  · have hilt : i.val < ℓ - 1 := by
      have := Fin.le_iff_val_le_val.mp hik; have := hk_gap.1; omega
    rw [hfin_eq i hik]; exact h ⟨i.val, hilt⟩ (Fin.le_iff_val_le_val.mp hik)

end SchubertRestriction

/-! ### 4. Affine Quotient Fiber Lift and Linear Hyperplane Analysis -/

section AffineFiber

variable {K : Type*} [Field K]

/-- The affine lift `L' ⊕ K · (b_{m-1} + c)` of an `(ℓ - 1)`-plane `L'` in the initial
hyperplane `b.flag ⟨m - 1, _⟩` by an offset `c` in the initial hyperplane. -/
noncomputable def fiberLift {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m)
    (L' : Grassmannian K (ℓ - 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩))
    (c : ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)) :
    Grassmannian K ℓ V := by
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩
  let e := b ⟨m - 1, by omega⟩
  have : FiniteDimensional K V := Module.Finite.of_basis b
  let S : Submodule K V := L'.submodule.map H.subtype ⊔ K ∙ (e + (c : V))
  have hnot : e + (c : V) ∉ L'.submodule.map H.subtype := by
    intro hmem
    have hH : e + (c : V) ∈ H := by
        rcases Submodule.mem_map.mp hmem with ⟨y, _, hy⟩; exact hy ▸ y.property
    have heH : e ∈ H := by have := H.sub_mem hH c.property; simpa using this
    have h0 := (mem_initFlag_iff_repr_last_eq_zero b hm e).mp heH; simp [e] at h0
  have hfin : Module.finrank K S = ℓ := by
    have hinf : L'.submodule.map H.subtype ⊓ (K ∙ (e + (c : V))) = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx.2 with ⟨t, rfl⟩
      by_cases ht : t = 0
      · simp [ht]
      · exact absurd (by simpa [ht] using (L'.submodule.map H.subtype).smul_mem t⁻¹ hx.1) hnot
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      (L'.submodule.map H.subtype) (K ∙ (e + (c : V)))
    have hne : e + (c : V) ≠ 0 := fun h0 ↦ hnot (h0 ▸ Submodule.zero_mem _)
    have hmap_fin : Module.finrank K ↥(L'.submodule.map H.subtype) = ℓ - 1 := by
      rw [← LinearEquiv.finrank_eq (L'.submodule.equivMapOfInjective H.subtype H.injective_subtype),
        L'.finrank_submodule]
    rw [hinf, finrank_bot, add_zero, hmap_fin, finrank_span_singleton hne] at hadd
    change Module.finrank K ↥(L'.submodule.map H.subtype ⊔ K ∙ (e + (c : V))) = ℓ; omega
  exact ⟨S, inferInstance, hfin⟩

/-- Definitional unfolding of the underlying submodule of `Grassmannian.fiberLift`. -/
theorem fiberLift_def {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m)
    (L' : Grassmannian K (ℓ - 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩))
    (c : ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)) :
    (fiberLift hℓ b hm L' c).submodule =
      L'.submodule.map (b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩).subtype ⊔
        K ∙ (b ⟨m - 1, by omega⟩ + (c : V)) := by
  rfl

/-- Underlying submodule of `Grassmannian.fiberLift`. -/
@[simp, grind =]
theorem fiberLift_submodule {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m)
    (L' : Grassmannian K (ℓ - 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩))
    (c : ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)) :
    (fiberLift hℓ b hm L' c).submodule =
      L'.submodule.map (b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩).subtype ⊔
        K ∙ (b ⟨m - 1, by omega⟩ + (c : V)) := by
  rfl

/-- `fiberLift` depends only on the coset of `c` modulo `L'.submodule`. -/
theorem fiberLift_eq_of_sub_mem {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m)
    (L' : Grassmannian K (ℓ - 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩))
    {c₁ c₂ : ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)} (hsub : c₁ - c₂ ∈ L'.submodule) :
    fiberLift hℓ b hm L' c₁ = fiberLift hℓ b hm L' c₂ := by
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩; let e := b ⟨m - 1, by omega⟩
  apply Grassmannian.ext; rw [fiberLift_submodule, fiberLift_submodule]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
  · rw [Submodule.span_singleton_le_iff_mem]
    rw [show e + (c₁ : V) = ((c₁ - c₂ : H) : V) + (e + (c₂ : V)) by
      simp only [Submodule.coe_sub]; abel]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hsub)
      (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    rw [show e + (c₂ : V) = (-((c₁ - c₂ : H) : V)) + (e + (c₁ : V)) by
      simp only [Submodule.coe_sub, neg_sub]; abel]
    exact Submodule.add_mem_sup (Submodule.neg_mem _ (Submodule.mem_map_of_mem hsub))
      (Submodule.mem_span_singleton_self _)

/-- Every affine lift `fiberLift hℓ b hm L' c` escapes the initial hyperplane
`b.flag ⟨m - 1, _⟩`. -/
theorem fiberLift_not_le_initFlag {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m)
    (L' : Grassmannian K (ℓ - 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩))
    (c : ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)) :
    ¬ (fiberLift hℓ b hm L' c).submodule ≤ b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩ := by
  intro hle
  have hmem : b ⟨m - 1, by omega⟩ + (c : V) ∈ b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩ :=
    hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have he : b ⟨m - 1, by omega⟩ ∈ b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩ := by
    have := (b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩).sub_mem hmem c.property
    rwa [add_sub_cancel_right] at this
  have h0 := (mem_initFlag_iff_repr_last_eq_zero b hm _).mp he; simp at h0

/-- The intersection of `fiberLift hℓ b hm L' c` with the initial hyperplane equals `L'`. -/
theorem fiberLift_comap_initFlag {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m)
    (L' : Grassmannian K (ℓ - 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩))
    (c : ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)) :
    (fiberLift hℓ b hm L' c).submodule.comap (b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩).subtype =
      L'.submodule := by
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩
  ext x; simp only [Submodule.mem_comap, Submodule.coe_subtype, fiberLift_submodule]
  refine ⟨fun hx ↦ ?_, fun hx ↦ Submodule.mem_sup_left (Submodule.mem_map_of_mem hx)⟩
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, huv⟩
  rcases Submodule.mem_map.mp hu with ⟨y, hy, rfl⟩
  rcases Submodule.mem_span_singleton.mp hv with ⟨t, rfl⟩
  have h0 := (mem_initFlag_iff_repr_last_eq_zero b hm (x : V)).mp x.property
  rw [← huv, map_add, map_smul, map_add] at h0
  have hy0 := (mem_initFlag_iff_repr_last_eq_zero b hm (y : V)).mp y.property
  have hc0 := (mem_initFlag_iff_repr_last_eq_zero b hm (c : V)).mp c.property
  simp only [Submodule.coe_subtype, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hy0, hc0, add_zero, zero_add, Module.Basis.repr_self,
    Finsupp.single_eq_same, mul_one] at h0
  rw [h0, zero_smul, add_zero] at huv; exact Subtype.ext huv ▸ hy

/-- Bijection between the quotient `H ⧸ L'.submodule` and the fiber of `ℓ`-planes in `V` not
contained in `H` whose intersection with `H` equals `L'`. -/
noncomputable def fiberLiftEquiv {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m)
    (L' : Grassmannian K (ℓ - 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)) :
    (↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩) ⧸ L'.submodule) ≃
      {L : Grassmannian K ℓ V //
        ¬ L.submodule ≤ b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩ ∧
        L.submodule.comap (b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩).subtype = L'.submodule} := by
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩; let e := b ⟨m - 1, by omega⟩
  let toF : (H ⧸ L'.submodule) →
      {L : Grassmannian K ℓ V // ¬ L.submodule ≤ H ∧ L.submodule.comap H.subtype = L'.submodule} :=
    fun q ↦ Quotient.liftOn' q
      (fun c ↦ ⟨fiberLift hℓ b hm L' c, fiberLift_not_le_initFlag hℓ b hm L' c,
        fiberLift_comap_initFlag hℓ b hm L' c⟩)
      (fun c₁ c₂ hrel ↦ Subtype.ext (fiberLift_eq_of_sub_mem hℓ b hm L'
        ((Submodule.quotientRel_def L'.submodule).mp hrel)))
  have hex : ∀ L : {L : Grassmannian K ℓ V //
      ¬ L.submodule ≤ H ∧ L.submodule.comap H.subtype = L'.submodule},
      ∃ v ∈ L.val.submodule, b.repr v ⟨m - 1, by omega⟩ = 1 := fun L ↦ by
    rcases Set.not_subset.mp L.property.1 with ⟨w, hwL, hwH⟩
    have hw0 : b.repr w ⟨m - 1, by omega⟩ ≠ 0 :=
      mt (mem_initFlag_iff_repr_last_eq_zero b hm w).mpr hwH
    exact ⟨(b.repr w ⟨m - 1, by omega⟩)⁻¹ • w, L.val.submodule.smul_mem _ hwL, by simp [hw0]⟩
  let invF : {L : Grassmannian K ℓ V //
      ¬ L.submodule ≤ H ∧ L.submodule.comap H.subtype = L'.submodule} → (H ⧸ L'.submodule) :=
    fun L ↦ Submodule.Quotient.mk (hyperplaneProj b hm (hex L).choose)
  refine ⟨toF, invF, fun q ↦ ?_, fun L ↦ ?_⟩
  · induction q using Submodule.Quotient.induction_on with | _ c =>
    dsimp only [invF]
    let L := toF (Submodule.Quotient.mk c)
    have hv := (hex L).choose_spec
    have hdiff : (hex L).choose - (e + (c : V)) ∈ (fiberLift hℓ b hm L' c).submodule :=
      (fiberLift hℓ b hm L' c).submodule.sub_mem hv.1
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have hdiff_H : (hex L).choose - (e + (c : V)) ∈ H := by
      rw [mem_initFlag_iff_repr_last_eq_zero b hm]
      simp only [map_sub, map_add, FunLike.coe_sub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply,
        hv.2, (mem_initFlag_iff_repr_last_eq_zero b hm c.val).mp c.property, e,
            Module.Basis.repr_self,
        Finsupp.single_eq_same, add_zero, sub_self]
    have hdiff_L' : hyperplaneProj b hm (hex L).choose - c ∈ L'.submodule := by
      have h1 : (⟨(hex L).choose - (e + (c : V)), hdiff_H⟩ : H) ∈ L'.submodule :=
        (SetLike.ext_iff.mp (fiberLift_comap_initFlag hℓ b hm L' c) _).mp hdiff
      convert h1 using 1; ext; simp only [Submodule.coe_sub, coe_hyperplaneProj, hv.2, one_smul]
      abel
    exact (Submodule.Quotient.eq L'.submodule).mpr hdiff_L'
  · apply Subtype.ext; apply Grassmannian.ext
    let v := (hex L).choose; have hv := (hex L).choose_spec
    change (fiberLift hℓ b hm L' (hyperplaneProj b hm v)).submodule = L.val.submodule
    have hv_eq : e + (hyperplaneProj b hm v : V) = v := by
      rw [coe_hyperplaneProj, hv.2, one_smul]; abel
    have hle : (fiberLift hℓ b hm L' (hyperplaneProj b hm v)).submodule ≤ L.val.submodule := by
      rw [fiberLift_submodule, hv_eq]
      refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hv.1)
      rintro _ ⟨y, hy, rfl⟩; exact (SetLike.ext_iff.mp L.property.2 y).mpr hy
    have : FiniteDimensional K V := Module.Finite.of_basis b
    exact Submodule.eq_of_le_of_finrank_eq hle
      (by rw [(fiberLift hℓ b hm L' (hyperplaneProj b hm v)).finrank_submodule,
        L.val.finrank_submodule])

/-- Definitional unfolding of the first projection of `Grassmannian.fiberLiftEquiv`. -/
theorem fiberLiftEquiv_def {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m)
    (L' : Grassmannian K (ℓ - 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩))
    (q : ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩) ⧸ L'.submodule) :
    (fiberLiftEquiv hℓ b hm L' q).val =
      Quotient.liftOn' q (fiberLift hℓ b hm L')
        (fun _ _ hrel ↦ fiberLift_eq_of_sub_mem hℓ b hm L'
          ((Submodule.quotientRel_def L'.submodule).mp hrel)) := by
  cases q using Submodule.Quotient.induction_on
  rfl

/-- Evaluation of `Grassmannian.fiberLiftEquiv` on a coset `Submodule.Quotient.mk c`. -/
@[simp, grind =]
theorem fiberLiftEquiv_mk {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (hm : 1 ≤ m)
    (L' : Grassmannian K (ℓ - 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩))
    (c : ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)) :
    (fiberLiftEquiv hℓ b hm L' (Submodule.Quotient.mk c)).val = fiberLift hℓ b hm L' c := by
  rfl

private lemma exists_basis_sup_singleton {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ' : ℕ} {U : Submodule K V} (bU : Module.Basis (Fin ℓ') K U) {w : V} (hw : w ∉ U) :
    ∃ bS : Module.Basis (Fin (ℓ' + 1)) K ↥(U ⊔ K ∙ w),
      (U ⊔ K ∙ w).subtype ∘ bS = Fin.append (U.subtype ∘ bU) ![w] := by
  let u : Fin ℓ' → V := U.subtype ∘ bU
  have hu_li : LinearIndependent K u := bU.linearIndependent.map' U.subtype U.ker_subtype
  have hspanU : Submodule.span K (Set.range u) = U := by
    rw [show Set.range u = U.subtype '' Set.range bU from Set.range_comp _ _,
      ← Submodule.map_span, bU.span_eq, Submodule.map_top, Submodule.range_subtype]
  let v : Fin (ℓ' + 1) → ↥(U ⊔ K ∙ w) :=
    Fin.append (fun i ↦ ⟨u i, Submodule.mem_sup_left (bU i).property⟩)
      ![⟨w, Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)⟩]
  have hv_coe : (U ⊔ K ∙ w).subtype ∘ v = Fin.append u ![w] := by
    ext i; refine Fin.addCases (fun _ ↦ by simp [v]) (fun j ↦ by fin_cases j; simp [v]) i
  have hv_li : LinearIndependent K v := by
    refine LinearIndependent.of_comp (U ⊔ K ∙ w).subtype ?_
    rw [hv_coe, Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_castSucc] at hc
    have hcast : ∀ j : Fin ℓ', Fin.append u ![w] j.castSucc = u j := Fin.append_left u ![w]
    have hlast : Fin.append u ![w] (Fin.last ℓ') = w := by
      rw [show Fin.last ℓ' = Fin.natAdd ℓ' (0 : Fin 1) by ext; simp, Fin.append_right]; rfl
    simp only [hcast, hlast] at hc
    have hc_last : c (Fin.last ℓ') = 0 := by
      by_contra h0; apply hw
      rw [show w = -(c (Fin.last ℓ'))⁻¹ • ∑ j : Fin ℓ', c j.castSucc • u j by
        rw [neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_right hc, inv_smul_smul₀ h0]]
      exact U.smul_mem _ (U.sum_mem fun j _ ↦ U.smul_mem _ (bU j).property)
    rw [hc_last, zero_smul, add_zero] at hc
    exact Fin.lastCases hc_last ((Fintype.linearIndependent_iff.mp hu_li) _ hc)
  have hv_span : ⊤ ≤ Submodule.span K (Set.range v) := by
    rintro ⟨x, hx⟩ -
    have hmap : (Submodule.span K (Set.range v)).map (U ⊔ K ∙ w).subtype = U ⊔ K ∙ w := by
      rw [Submodule.map_span, ← Set.range_comp, hv_coe]
      have hrange : Set.range (Fin.append u ![w]) = Set.range u ∪ {w} := by
        ext y; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
        refine ⟨fun ⟨i, hi⟩ ↦ Fin.addCases
            (fun j hj ↦ Or.inl ⟨j, by rwa [Fin.append_left] at hj⟩)
            (fun j hj ↦ Or.inr (by fin_cases j; rw [Fin.append_right] at hj; exact hj.symm))
            i hi, ?_⟩
        rintro (⟨j, rfl⟩ | rfl)
        · exact ⟨Fin.castAdd 1 j, Fin.append_left u ![w] j⟩
        · exact ⟨Fin.natAdd ℓ' 0, by rw [Fin.append_right]; rfl⟩
      rw [hrange, Submodule.span_union, hspanU]
    rcases Submodule.mem_map.mp (hmap.symm ▸ hx) with ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  exact ⟨Module.Basis.mk hv_li hv_span, by
    ext i; rw [Function.comp_apply, Module.Basis.coe_mk]; exact congr_fun hv_coe i⟩

/-- Linear fiber analysis of wedge annihilation for `z ∈ ⋀^(m - (ℓ' + 1)) V`: produces
`zInit ∈ ⋀^((m - 1) - ℓ') H` on the initial hyperplane `H` together with, for every `ℓ'`-plane
`L' ≤ H`, a linear functional `fBar` on `H ⧸ L'` and scalar `a : K` governing wedge annihilation
on both the affine lift fiber `fiberLift` and the extensions `L'' ≤ H` containing `L'`. -/
theorem fiber_linear_analysis {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ' m : ℕ} (hm : 1 ≤ m) (hℓm : ℓ' + 1 ≤ m) (b : Module.Basis (Fin m) K V)
    (z : ⋀[K]^(m - (ℓ' + 1)) V) :
    ∃ zInit : ⋀[K]^((m - 1) - ℓ') ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩),
      ∀ L' : Grassmannian K ℓ' ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩),
        ∃ (fBar : (↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩) ⧸ L'.submodule) →ₗ[K] K) (a : K),
          (∀ c : ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩),
            WedgeAnnihilates z (fiberLift (Nat.succ_pos ℓ') b hm L' c) ↔
              fBar (Submodule.Quotient.mk c) + a = 0) ∧
          (a = 0 ↔ WedgeAnnihilates zInit L') ∧
          (∀ L'' : Grassmannian K (ℓ' + 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩),
            L'.submodule ≤ L''.submodule →
              (WedgeAnnihilates z
                (L''.map (b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩).subtype
                  (Submodule.injective_subtype _)) ↔
                L''.submodule ≤ LinearMap.ker (fBar.comp L'.submodule.mkQ))) := by
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩
  let b' := initFlagBasis b hm
  let e := b ⟨m - 1, by omega⟩
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : FiniteDimensional K H := Module.Finite.of_basis b'
  have hfinV : Module.finrank K V = m := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin m)
  have hfinH : Module.finrank K H = m - 1 :=
    (Module.finrank_eq_card_basis b').trans (Fintype.card_fin (m - 1))
  let volV := canonicalVolume b; let volH := canonicalVolume b'
  have hpV : (m - (ℓ' + 1)) + (ℓ' + 1) = Module.finrank K V := by omega
  have hpH : ((m - 1) - ℓ') + ℓ' = Module.finrank K H := by omega
  let φInit : Module.Dual K (⋀[K]^ℓ' H) :=
    (((exteriorPower.wedgePairing volV hpV) z).comp
      ((exteriorPower.wedge K V ℓ' 1).flip ((exteriorPower.oneEquiv K V).symm e))).comp
      (exteriorPower.map ℓ' H.subtype)
  let zInit : ⋀[K]^((m - 1) - ℓ') H := (exteriorPower.wedgePairing volH hpH).toPerfPair.symm φInit
  have hzInit : (exteriorPower.wedgePairing volH hpH) zInit = φInit :=
    LinearMap.apply_symm_toPerfPair_self (p := exteriorPower.wedgePairing volH hpH) φInit
  refine ⟨zInit, fun L' ↦ ?_⟩
  let bL' := Module.finBasisOfFinrankEq K L'.submodule L'.finrank_submodule
  let uH : Fin ℓ' → H := L'.submodule.subtype ∘ bL'
  let uV : Fin ℓ' → V := H.subtype ∘ uH
  let ωL' : ⋀[K]^ℓ' V := exteriorPower.ιMulti K ℓ' uV
  let g : V →ₗ[K] ⋀[K]^(ℓ' + 1) V :=
    (exteriorPower.wedge K V ℓ' 1 ωL').comp (exteriorPower.oneEquiv K V).symm.toLinearMap
  let ψ : V →ₗ[K] K := ((exteriorPower.wedgePairing volV hpV) z).comp g
  let f : H →ₗ[K] K := ψ.comp H.subtype
  have hg_apply : ∀ w : V, g w = exteriorPower.ιMulti K (ℓ' + 1) (Fin.append uV ![w]) := fun w ↦ by
    change exteriorPower.wedge K V ℓ' 1 (exteriorPower.ιMulti K ℓ' uV)
      ((exteriorPower.oneEquiv K V).symm w) = _
    rw [exteriorPower.oneEquiv_symm_apply, exteriorPower.wedge_ιMulti]
    congr 1; funext i; refine Fin.addCases (fun _ ↦ by simp) (fun j ↦ by fin_cases j; simp) i
  have hker : L'.submodule ≤ LinearMap.ker f := by
    have hspan : Submodule.span K (Set.range uH) = L'.submodule := by
      rw [show Set.range uH = L'.submodule.subtype '' Set.range bL' from Set.range_comp _ _,
        ← Submodule.map_span, bL'.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [← hspan, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change (exteriorPower.wedgePairing volV hpV) z (g (uV j)) = 0
    rw [hg_apply, (exteriorPower.ιMulti K (ℓ' + 1)).map_eq_zero_of_eq _
      (i := Fin.castAdd 1 j) (j := Fin.natAdd ℓ' 0)
      (by rw [Fin.append_left, Fin.append_right]; rfl)
      (by intro h; have := congr_arg Fin.val h; dsimp at this; omega), map_zero]
  let fBar : (H ⧸ L'.submodule) →ₗ[K] K := L'.submodule.liftQ f hker
  let bL'_map := bL'.map (L'.submodule.equivMapOfInjective H.subtype H.injective_subtype)
  refine ⟨fBar, ψ e, ?_, ?_, ?_⟩
  · intro c
    let L := fiberLift (Nat.succ_pos ℓ') b hm L' c
    have hnot : e + (c : V) ∉ L'.submodule.map H.subtype := fun hmem ↦ by
      rcases Submodule.mem_map.mp hmem with ⟨y, _, hy⟩
      have hec : e + (c : V) ∈ H := by rw [← hy]; exact y.property
      have heH : e ∈ H := by have := H.sub_mem hec c.property; rwa [add_sub_cancel_right] at this
      have h0 := (mem_initFlag_iff_repr_last_eq_zero b hm e).mp heH; simp [e] at h0
    obtain ⟨bS, hbS⟩ := exists_basis_sup_singleton bL'_map hnot
    let bL : Module.Basis (Fin (ℓ' + 1)) K L.submodule :=
      bS.map (LinearEquiv.ofEq _ _ (fiberLift_submodule (Nat.succ_pos ℓ') b hm L' c).symm)
    rw [wedgeAnnihilates_iff_wedgePairing_eq_zero_of_basis volV hpV bL,
      show L.submodule.subtype ∘ bL = Fin.append uV ![e + (c : V)] from funext (congr_fun hbS),
      ← hg_apply, show (exteriorPower.wedgePairing volV hpV) z (g (e + (c : V))) =
        ψ (e + (c : V)) from rfl, map_add, add_comm]
    rfl
  · rw [wedgeAnnihilates_iff_wedgePairing_eq_zero_of_basis volH hpH bL']
    have heval := LinearMap.congr_fun hzInit (exteriorPower.ιMulti K ℓ' uH)
    have hmap : exteriorPower.map ℓ' H.subtype (exteriorPower.ιMulti K ℓ' uH) = ωL' :=
      exteriorPower.map_apply_ιMulti H.subtype uH
    rw [heval]; dsimp only [φInit, LinearMap.comp_apply, LinearMap.flip_apply]; rw [hmap]; rfl
  · intro L'' hle
    have hlt : L'.submodule < L''.submodule := lt_of_le_of_ne hle fun heq ↦ by
      have h1 := L'.finrank_submodule; have h2 := L''.finrank_submodule; rw [heq] at h1; omega
    obtain ⟨c, hcL'', hcL'⟩ := exists_mem_notMem_of_lt hlt
    have hsup : L'.submodule ⊔ K ∙ c = L''.submodule :=
      Submodule.sup_span_singleton_eq_of_le_of_finrank_eq hle hcL'' hcL'
        (by rw [L''.finrank_submodule, L'.finrank_submodule])
    have hker_iff : L''.submodule ≤ LinearMap.ker (fBar.comp L'.submodule.mkQ) ↔ f c = 0 := by
      rw [Submodule.liftQ_mkQ, ← hsup, sup_le_iff, Submodule.span_singleton_le_iff_mem,
        LinearMap.mem_ker]; exact and_iff_right hker
    rw [hker_iff]
    have hc_not : (c : V) ∉ L'.submodule.map H.subtype := fun hmem ↦ by
      rcases Submodule.mem_map.mp hmem with ⟨y, hy, hyc⟩; exact hcL' (Subtype.ext hyc ▸ hy)
    obtain ⟨bS, hbS⟩ := exists_basis_sup_singleton bL'_map hc_not
    have hsub_eq : (L''.map H.subtype H.injective_subtype).submodule =
        L'.submodule.map H.subtype ⊔ K ∙ (c : V) := by
      rw [map_submodule, ← hsup, Submodule.map_sup, Submodule.map_span, Set.image_singleton]; rfl
    let bL := bS.map (LinearEquiv.ofEq _ _ hsub_eq.symm)
    rw [wedgeAnnihilates_iff_wedgePairing_eq_zero_of_basis volV hpV bL,
      show (L''.map H.subtype H.injective_subtype).submodule.subtype ∘ bL =
        Fin.append uV ![(c : V)] from funext (congr_fun hbS),
      ← hg_apply]
    rfl

end AffineFiber

/-! ### 5. Finite-Field Counting and Containment Fiber Bounds -/

section FiberCounting

variable {K : Type*} [Field K]

/-- Cardinality of a finite-dimensional vector space `Q` over a finite field `K`. -/
theorem natCard_module_eq_pow_finrank [Fintype K] {Q : Type*} [AddCommGroup Q] [Module K Q]
    [FiniteDimensional K Q] :
    Nat.card Q = Fintype.card K ^ Module.finrank K Q := by
  let bQ := Module.finBasis K Q
  rw [Nat.card_congr bQ.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin]

/-- Any nonzero `K`-linear functional `φ : Q →ₗ[K] K` is surjective. -/
theorem linearMap_surjective_of_ne_zero {Q : Type*} [AddCommGroup Q] [Module K Q]
    {φ : Q →ₗ[K] K} (hφ : φ ≠ 0) : Function.Surjective φ := by
  have hex : ∃ q₁ : Q, φ q₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hφ (LinearMap.ext hall)
  rcases hex with ⟨q₁, hq₁⟩; intro y
  exact ⟨(y * (φ q₁)⁻¹) • q₁, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hq₁,
    mul_one]⟩

/-- Number of points in a finite-dimensional `K`-vector space `Q` where a nonzero affine functional
`q ↦ φ q + a` does not vanish. -/
theorem card_affine_ne_zero_of_ne_zero [Fintype K] {Q : Type*} [AddCommGroup Q]
    [Module K Q] [FiniteDimensional K Q] {φ : Q →ₗ[K] K} (hφ : φ ≠ 0) (a : K) :
    Nat.card {q : Q // φ q + a ≠ 0} =
      (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K Q - 1) := by
  have : Finite Q := Module.finite_of_finite K
  have hsurj := linearMap_surjective_of_ne_zero hφ
  obtain ⟨q₀, hq₀⟩ := hsurj (-a)
  have hker_equiv : {q : Q // φ q + a = 0} ≃ LinearMap.ker φ :=
    { toFun := fun q ↦ ⟨q.val - q₀, by
        rw [LinearMap.mem_ker, map_sub, hq₀, sub_neg_eq_add]; exact q.property⟩
      invFun := fun u ↦ ⟨u.val + q₀, by rw [map_add, LinearMap.mem_ker.mp u.property, zero_add, hq₀,
        neg_add_cancel]⟩
      left_inv := fun q ↦ Subtype.ext (sub_add_cancel q.val q₀)
      right_inv := fun u ↦ Subtype.ext (add_sub_cancel_right u.val q₀) }
  have hadd := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hadd
  have hcard_zero : Nat.card {q : Q // φ q + a = 0} =
      Fintype.card K ^ (Module.finrank K Q - 1) := by
    rw [Nat.card_congr hker_equiv, natCard_module_eq_pow_finrank (K := K),
      show Module.finrank K (LinearMap.ker φ) = Module.finrank K Q - 1 by omega]
  have hcomp : Nat.card {q : Q // φ q + a ≠ 0} = Nat.card Q - Nat.card {q : Q // φ q + a = 0} := by
    classical
    cases nonempty_fintype Q; simp only [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_compl (fun q : Q ↦ φ q + a = 0)
  rw [hcomp, natCard_module_eq_pow_finrank (K := K), hcard_zero, Nat.sub_mul, one_mul]
  congr 1
  conv_lhs =>
    rw [show Module.finrank K Q = (Module.finrank K Q - 1) + 1 by omega, pow_succ']

private lemma natCard_subtype_and_not_eq_sub {α : Type*} [Finite α] (P Q : α → Prop) :
    Nat.card {a : α // P a ∧ ¬ Q a} =
      Nat.card {a : α // P a} - Nat.card {a : α // P a ∧ Q a} := by
  classical
  cases nonempty_fintype α
  have e1 : {a : α // P a ∧ Q a} ≃ {x : {a : α // P a} // Q x.val} :=
    { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩, invFun :=
        fun x ↦ ⟨x.val.val, x.val.property, x.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have e2 : {a : α // P a ∧ ¬ Q a} ≃ {x : {a : α // P a} // ¬ Q x.val} :=
    { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩, invFun :=
        fun x ↦ ⟨x.val.val, x.val.property, x.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e1, Nat.card_congr e2]
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_compl (fun x : {a : α // P a} ↦ Q x.val)

/-- Number of `(ℓ' + 1)`-planes `L''` containing `L'` and not contained in `LinearMap.ker f`
for a nonzero functional `f : H →ₗ[K] K` vanishing on `L'`. -/
theorem card_extensions_not_le_ker [Fintype K] {H : Type*} [AddCommGroup H] [Module K H]
    [FiniteDimensional K H] {ℓ' : ℕ} (L' : Grassmannian K ℓ' H) {f : H →ₗ[K] K}
    (hf : f ≠ 0) (hker : L'.submodule ≤ LinearMap.ker f) :
    Nat.card {L'' : Grassmannian K (ℓ' + 1) H //
      L'.submodule ≤ L''.submodule ∧ ¬ L''.submodule ≤ LinearMap.ker f} =
      Fintype.card K ^ (Module.finrank K H - ℓ' - 1) := by
  have : Finite H := Module.finite_of_finite K
  have hadd := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr (linearMap_surjective_of_ne_zero hf), finrank_top,
    Module.finrank_self] at hadd
  have hℓ'_le : ℓ' ≤ Module.finrank K H - 1 := by
    have := Submodule.finrank_mono hker; rw [L'.finrank_submodule] at this; omega
  have hcount : ∀ {A : Submodule K H}, L'.submodule ≤ A →
      Nat.card {L'' : Grassmannian K (ℓ' + 1) H //
          L'.submodule ≤ L''.submodule ∧ L''.submodule ≤ A} =
        qBinom (Fintype.card K) (Module.finrank K A - ℓ') 1 := fun {A} hA ↦ by
    have e : {L'' : Grassmannian K (ℓ' + 1) H //
        L'.submodule ≤ L''.submodule ∧ L''.submodule ≤ A} ≃
        {S : Submodule K H // L'.submodule ≤ S ∧ S ≤ A ∧
          Module.finrank K S = Module.finrank K L'.submodule + 1} :=
      { toFun := fun x ↦ ⟨x.val.submodule, x.property.1, x.property.2, by
          rw [x.val.finrank_submodule, L'.finrank_submodule]⟩,
        invFun := fun S ↦ ⟨⟨S.val, inferInstance, by
          rw [S.property.2.2, L'.finrank_submodule]⟩, S.property.1, S.property.2.1⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Submodule.natCard_le_and_le_and_finrank_eq hA 1, L'.finrank_submodule,
      Nat.card_eq_fintype_card]
  have e0 : {L'' : Grassmannian K (ℓ' + 1) H //
        L'.submodule ≤ L''.submodule ∧ L''.submodule ≤ ⊤} ≃
      {L'' : Grassmannian K (ℓ' + 1) H // L'.submodule ≤ L''.submodule} :=
    { toFun := fun x ↦ ⟨x.val, x.property.1⟩, invFun := fun x ↦ ⟨x.val, x.property, le_top⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcomp : Nat.card {L'' : Grassmannian K (ℓ' + 1) H //
        L'.submodule ≤ L''.submodule ∧ ¬ L''.submodule ≤ LinearMap.ker f} =
      Nat.card {L'' : Grassmannian K (ℓ' + 1) H // L'.submodule ≤ L''.submodule ∧
        L''.submodule ≤ ⊤} -
      Nat.card {L'' : Grassmannian K (ℓ' + 1) H //
        L'.submodule ≤ L''.submodule ∧ L''.submodule ≤ LinearMap.ker f} := by
    rw [Nat.card_congr e0]
    exact natCard_subtype_and_not_eq_sub (fun L'' : Grassmannian K (ℓ' + 1) H ↦
      L'.submodule ≤ L''.submodule) (fun L'' ↦ L''.submodule ≤ LinearMap.ker f)
  rw [hcomp, hcount le_top, hcount hker, finrank_top,
    show Module.finrank K (LinearMap.ker f) - ℓ' = Module.finrank K H - ℓ' - 1 by omega,
    qBinom_one_right, qBinom_one_right]
  have hsub : Module.finrank K H - ℓ' = (Module.finrank K H - ℓ' - 1) + 1 := by omega
  conv_lhs => arg 1; rw [hsub, Finset.sum_range_succ]
  exact Nat.add_sub_cancel_left _ _

/-- Double-counting decomposition of `{p : α × β // R p.1 p.2}` summed over the first
coordinate. -/
theorem natCard_prod_subtype_eq_sum_left {α β : Type*} [Fintype α] [Finite β]
    (R : α → β → Prop) :
    Nat.card {p : α × β // R p.1 p.2} = ∑ a : α, Nat.card {b : β // R a b} := by
  classical
  cases nonempty_fintype β
  have e : {p : α × β // R p.1 p.2} ≃ Σ a : α, {b : β // R a b} :=
    { toFun := fun p ↦ ⟨p.val.1, ⟨p.val.2, p.property⟩⟩, invFun :=
        fun s ↦ ⟨(s.1, s.2.val), s.2.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ (Nat.card_eq_fintype_card).symm

/-- Double-counting decomposition of `{p : α × β // R p.1 p.2}` summed over the second
coordinate. -/
theorem natCard_prod_subtype_eq_sum_right {α β : Type*} [Finite α] [Fintype β]
    (R : α → β → Prop) :
    Nat.card {p : α × β // R p.1 p.2} = ∑ b : β, Nat.card {a : α // R a b} := by
  have e : {p : α × β // R p.1 p.2} ≃ {p : β × α // R p.2 p.1} :=
    { toFun := fun p ↦ ⟨(p.val.2, p.val.1), p.property⟩, invFun :=
        fun p ↦ ⟨(p.val.2, p.val.1), p.property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e]; exact natCard_prod_subtype_eq_sum_left (fun b a ↦ R a b)

private lemma exists_sub_chain_of_mem_dropTail {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1)
    {k : Fin ℓ} (hk_mem : k ∈ schubertBlockEnds α)
    (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k) (hm : 1 ≤ m)
    {L'' : Grassmannian K ℓ ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)}
    (hL'' : L'' ∈ schubertSubvariety (initFlagBasis b hm)
      (dropTailIndex hℓ α hlast hk_mem hk_max))
    (n : ℕ) (hn : n ≤ k.val + 1) :
    ∃ U : Submodule K ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩),
      U ≤ L''.submodule ∧ Module.finrank K U = n ∧
      (∀ _ : 0 < n, U ≤ (initFlagBasis b hm).flag
        (dropTailIndex hℓ α hlast hk_mem hk_max ⟨n - 1, by omega⟩).succ) ∧
      (∀ i : Fin ℓ, i.val < n → i.val + 1 ≤ Module.finrank K
        ↥(U ⊓ (initFlagBasis b hm).flag (dropTailIndex hℓ α hlast hk_mem hk_max i).succ)) := by
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩
  let b' := initFlagBasis b hm
  let α' := dropTailIndex hℓ α hlast hk_mem hk_max
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : FiniteDimensional K H := Module.Finite.of_basis b'
  have hk_lt : k.val + 1 < ℓ := (mem_schubertBlockEnds_iff.mp hk_mem).1
  induction n with
  | zero => exact ⟨⊥, bot_le, finrank_bot _ _, fun h ↦ by omega, fun _ h ↦ by omega⟩
  | succ n ih =>
    obtain ⟨U, hUL, hUfin, hUflag, hUmeet⟩ := ih (by omega)
    let j : Fin ℓ := ⟨n, by omega⟩
    let W := L''.submodule ⊓ b'.flag (α' j).succ
    have hUW : U ≤ W := le_inf hUL (by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact (Submodule.finrank_eq_zero.mp hUfin).le.trans bot_le
      · exact (hUflag hpos).trans (b'.flag_mono (Fin.succ_le_succ_iff.mpr
          (α'.monotone (Fin.le_iff_val_le_val.mpr (by dsimp [j]; omega))))))
    have hWfin : n + 1 ≤ Module.finrank K W :=
      (mem_schubertSubvariety_iff_finrank_inf_flag b' α' L'').mp hL'' j
    obtain ⟨v, hvW, hvU⟩ := exists_mem_notMem_of_lt
      (lt_of_le_of_ne hUW fun heq ↦ by rw [← heq, hUfin] at hWfin; omega)
    have hUv_fin : Module.finrank K ↥(U ⊔ K ∙ v) = n + 1 := by
      rw [finrank_sup_span_singleton_of_notMem U hvU, hUfin]
    refine ⟨U ⊔ K ∙ v, sup_le hUL (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hvW.1),
      hUv_fin, fun _ ↦ sup_le (hUW.trans inf_le_right)
        (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hvW.2), fun i hi ↦ ?_⟩
    by_cases hin : i.val < n
    · exact (hUmeet i hin).trans (Submodule.finrank_mono (inf_le_inf_right _ le_sup_left))
    · have hij : i = j := Fin.ext (by dsimp [j]; omega)
      have hleF : U ⊔ K ∙ v ≤ b'.flag (α' i).succ := by
        rw [hij]; exact sup_le (hUW.trans inf_le_right)
          (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hvW.2)
      rw [inf_eq_left.mpr hleF, hUv_fin]; omega

private lemma exists_extra_init_of_finrank_gt_succ {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1)
    {k : Fin ℓ} (hk_mem : k ∈ schubertBlockEnds α)
    (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k) (hm : 1 ≤ m)
    {L'' : Grassmannian K ℓ ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)}
    {Uk : Submodule K ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)}
    (hUkL : Uk ≤ L''.submodule)
    (hUkF : Uk ≤ (initFlagBasis b hm).flag (dropTailIndex hℓ α hlast hk_mem hk_max k).succ)
    (hUk_fin : Module.finrank K Uk = k.val)
    (hUk_meet : ∀ i : Fin ℓ, i.val < k.val → i.val + 1 ≤ Module.finrank K
      ↥(Uk ⊓ (initFlagBasis b hm).flag (dropTailIndex hℓ α hlast hk_mem hk_max i).succ))
    {uk : ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)}
    (hukWk : uk ∈ L''.submodule ⊓
      (initFlagBasis b hm).flag (dropTailIndex hℓ α hlast hk_mem hk_max k).succ)
    (hukUk : uk ∉ Uk)
    (hgt : k.val + 1 < Module.finrank K ↥(L''.submodule ⊓
      (initFlagBasis b hm).flag (dropTailIndex hℓ α hlast hk_mem hk_max k).succ)) :
    ∃ L'_extra : Grassmannian K (ℓ - 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩),
      L'_extra ∈ schubertSubvariety (initFlagBasis b hm) (initIndex hℓ α hlast) ∧
      L'_extra.submodule ≤ L''.submodule ∧ ¬ (Uk ⊔ K ∙ uk) ≤ L'_extra.submodule := by
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩
  let b' := initFlagBasis b hm
  let α' := dropTailIndex hℓ α hlast hk_mem hk_max
  let αInit := initIndex hℓ α hlast
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : FiniteDimensional K H := Module.Finite.of_basis b'
  have hk_lt : k.val + 1 < ℓ := (mem_schubertBlockEnds_iff.mp hk_mem).1
  let Wk := L''.submodule ⊓ b'.flag (α' k).succ
  let U : Submodule K H := Uk ⊔ K ∙ uk
  have hU_fin : Module.finrank K U = k.val + 1 := by
    rw [finrank_sup_span_singleton_of_notMem Uk hukUk, hUk_fin]
  have hUWk : U ≤ Wk :=
    sup_le (le_inf hUkL hUkF) (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hukWk)
  have hWk_gt : k.val + 1 < Module.finrank K Wk := hgt
  obtain ⟨v, hvWk, hvU⟩ := exists_mem_notMem_of_lt
    (lt_of_le_of_ne hUWk fun heq' ↦ by rw [← heq', hU_fin] at hWk_gt; exact Nat.lt_irrefl _ hWk_gt)
  let U' : Submodule K H := Uk ⊔ K ∙ v
  have hvUk : v ∉ Uk := fun h ↦ hvU (Submodule.mem_sup_left h)
  have hukU' : uk ∉ U' := fun hmem ↦ by
    rcases Submodule.mem_sup.mp hmem with ⟨x, hxUk, y, hyV, hxy⟩
    rcases Submodule.mem_span_singleton.mp hyV with ⟨t, rfl⟩
    by_cases ht : t = 0
    · rw [ht, zero_smul, add_zero] at hxy; exact hukUk (hxy ▸ hxUk)
    · apply hvU
      rw [show v = t⁻¹ • (uk - x) by rw [← hxy, add_sub_cancel_left, inv_smul_smul₀ ht]]
      exact U.smul_mem _ (U.sub_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left hxUk))
  have hU'_fin : Module.finrank K U' = k.val + 1 := by
    rw [finrank_sup_span_singleton_of_notMem Uk hvUk, hUk_fin]
  have hU'L : U' ≤ L''.submodule :=
    sup_le hUkL (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hvWk.1)
  let A : Submodule K L''.submodule := (U' ⊔ K ∙ uk).comap L''.submodule.subtype
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl A
  let L'_sub : Submodule K H := U' ⊔ C.map L''.submodule.subtype
  have hA_fin : Module.finrank K A = k.val + 2 := by
    have hmapA : A.map L''.submodule.subtype = U' ⊔ K ∙ uk := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr
        (sup_le hU'L (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hukWk.1))]
    rw [LinearEquiv.finrank_eq (A.equivMapOfInjective _ L''.submodule.injective_subtype), hmapA,
      finrank_sup_span_singleton_of_notMem U' hukU', hU'_fin]
  have hC_fin : Module.finrank K (C.map L''.submodule.subtype) = ℓ - (k.val + 2) := by
    rw [← LinearEquiv.finrank_eq (C.equivMapOfInjective _ L''.submodule.injective_subtype)]
    have hadd := Submodule.finrank_add_eq_of_isCompl hC
    rw [L''.finrank_submodule, hA_fin] at hadd; omega
  have hinf_L' : U' ⊓ C.map L''.submodule.subtype = ⊥ := eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦ by
    rcases Submodule.mem_map.mp hx2 with ⟨y, hyC, rfl⟩
    have : y ∈ A ⊓ C := ⟨Submodule.mem_sup_left hx1, hyC⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at this; simp [this]
  have hL'_fin : Module.finrank K L'_sub = ℓ - 1 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq U' (C.map L''.submodule.subtype)
    rw [hinf_L', finrank_bot, add_zero, hU'_fin, hC_fin] at hadd
    dsimp only [L'_sub]; omega
  let L'_extra : Grassmannian K (ℓ - 1) H := ⟨L'_sub, inferInstance, hL'_fin⟩
  have hL'_le : L'_extra.submodule ≤ L''.submodule :=
    sup_le hU'L (by rintro _ ⟨y, _, rfl⟩; exact y.property)
  have hL'_mem : L'_extra ∈ schubertSubvariety b' αInit := by
    rw [mem_schubertSubvariety_init_iff hℓ b α hlast hk_mem hk_max hm]
    intro i hik
    have hflag_eq : b'.flag (αInit i).succ = b'.flag (α' ⟨i.val, by omega⟩).succ := by
      congr 1; apply Fin.ext; dsimp only [Fin.val_succ]
      rw [dropTailIndex_val_of_le hℓ α hlast hk_mem hk_max (Fin.le_iff_val_le_val.mpr hik),
        initIndex_val]
    rw [hflag_eq]
    by_cases hilt : i.val < k.val
    · exact (hUk_meet ⟨i.val, by omega⟩ hilt).trans (Submodule.finrank_mono
        (inf_le_inf_right _ (le_sup_left.trans le_sup_left)))
    · have hik_eq : (⟨i.val, by omega⟩ : Fin ℓ) = k := Fin.ext (by dsimp; omega)
      rw [hik_eq]
      have hU'F : U' ≤ b'.flag (α' k).succ :=
        sup_le hUkF (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hvWk.2)
      have h1 : k.val + 1 ≤ Module.finrank K ↥(L'_extra.submodule ⊓ b'.flag (α' k).succ) := by
        rw [← hU'_fin]; exact Submodule.finrank_mono (le_inf le_sup_left hU'F)
      exact Nat.le_trans (by omega) h1
  have huk_not : uk ∉ L'_extra.submodule := fun hmem ↦ by
    rcases Submodule.mem_sup.mp hmem with ⟨x, hxU', y, hyC, hxy⟩
    rcases Submodule.mem_map.mp hyC with ⟨c, hcC, rfl⟩
    simp only [Submodule.coe_subtype] at hxy
    have hcA : c ∈ A := by
      change (c : H) ∈ U' ⊔ K ∙ uk
      rw [show (c : H) = uk - x by rw [← hxy, add_sub_cancel_left]]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left hxU')
    have hc0 : c = 0 := by
      have : c ∈ A ⊓ C := ⟨hcA, hcC⟩; rwa [hC.inf_eq_bot, Submodule.mem_bot] at this
    rw [hc0, ZeroMemClass.coe_zero, add_zero] at hxy; exact hukU' (hxy ▸ hxU')
  exact ⟨L'_extra, hL'_mem, hL'_le, fun hle ↦
    huk_not (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))⟩

/-- Lower bound and equality characterization for the number of `(ℓ - 1)`-planes `L'` in the
`initIndex` Schubert subvariety contained in a fixed `ℓ`-plane `L''` of the `dropTailIndex`
Schubert subvariety. -/
theorem card_init_le_of_mem_dropTail [Fintype K] {V : Type*} [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hlast : (α ⟨ℓ - 1, by omega⟩ : ℕ) = m - 1)
    {k : Fin ℓ} (hk_mem : k ∈ schubertBlockEnds α)
    (hk_max : ∀ j ∈ schubertBlockEnds α, j ≤ k) (hm : 1 ≤ m)
    {L'' : Grassmannian K ℓ ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩)}
    (hL'' : L'' ∈ schubertSubvariety (initFlagBasis b hm)
      (dropTailIndex hℓ α hlast hk_mem hk_max)) :
    qBinom (Fintype.card K) (ℓ - (k.val + 1)) 1 ≤
      Nat.card {L' : Grassmannian K (ℓ - 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩) //
        L' ∈ schubertSubvariety (initFlagBasis b hm) (initIndex hℓ α hlast) ∧
        L'.submodule ≤ L''.submodule} ∧
    (Nat.card {L' : Grassmannian K (ℓ - 1) ↥(b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩) //
        L' ∈ schubertSubvariety (initFlagBasis b hm) (initIndex hℓ α hlast) ∧
        L'.submodule ≤ L''.submodule} = qBinom (Fintype.card K) (ℓ - (k.val + 1)) 1 ↔
      Module.finrank K ↥(L''.submodule ⊓
        (initFlagBasis b hm).flag (dropTailIndex hℓ α hlast hk_mem hk_max k).succ) =
            k.val + 1) := by
  let H := b.flag ⟨m - 1, Nat.sub_lt_succ m 1⟩; let b' := initFlagBasis b hm
  let α' := dropTailIndex hℓ α hlast hk_mem hk_max; let αInit := initIndex hℓ α hlast
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : FiniteDimensional K H := Module.Finite.of_basis b'
  have : Finite H := Module.finite_of_finite K
  have hk_lt : k.val + 1 < ℓ := (mem_schubertBlockEnds_iff.mp hk_mem).1
  have hflag_eq : ∀ (i : Fin (ℓ - 1)) (hik : i.val ≤ k.val),
      b'.flag (αInit i).succ = b'.flag (α' ⟨i.val, by omega⟩).succ := fun i hik ↦ by
    congr 1; apply Fin.ext; dsimp only [Fin.val_succ]
    rw [dropTailIndex_val_of_le hℓ α hlast hk_mem hk_max (Fin.le_iff_val_le_val.mpr hik),
      initIndex_val]
  obtain ⟨Uk, hUkL, hUk_fin, hUk_flag, hUk_meet⟩ :=
    exists_sub_chain_of_mem_dropTail hℓ b α hlast hk_mem hk_max hm hL'' k.val (by omega)
  let Wk := L''.submodule ⊓ b'.flag (α' k).succ
  have hUkF : Uk ≤ b'.flag (α' k).succ := by
    rcases Nat.eq_zero_or_pos k.val with hk0 | hpos
    · exact (Submodule.finrank_eq_zero.mp (hk0 ▸ hUk_fin)).le.trans bot_le
    · exact (hUk_flag hpos).trans (b'.flag_mono (Fin.succ_le_succ_iff.mpr
        (α'.monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega)))))
  have hUkWk : Uk ≤ Wk := le_inf hUkL hUkF
  have hWk_ge : k.val + 1 ≤ Module.finrank K Wk :=
    (mem_schubertSubvariety_iff_finrank_inf_flag b' α' L'').mp hL'' k
  obtain ⟨uk, hukWk, hukUk⟩ := exists_mem_notMem_of_lt
    (lt_of_le_of_ne hUkWk fun heq ↦ by rw [← heq, hUk_fin] at hWk_ge; omega)
  let U : Submodule K H := Uk ⊔ K ∙ uk
  have hU_fin : Module.finrank K U = k.val + 1 := by
    rw [finrank_sup_span_singleton_of_notMem Uk hukUk, hUk_fin]
  have hUWk : U ≤ Wk := sup_le hUkWk (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hukWk)
  have hUL : U ≤ L''.submodule := hUWk.trans inf_le_left
  let S_all := {L' : Grassmannian K (ℓ - 1) H //
    L' ∈ schubertSubvariety b' αInit ∧ L'.submodule ≤ L''.submodule}
  let S_sub := {L' : Grassmannian K (ℓ - 1) H // U ≤ L'.submodule ∧ L'.submodule ≤ L''.submodule}
  have hsub_in : ∀ L' : Grassmannian K (ℓ - 1) H, U ≤ L'.submodule →
      L' ∈ schubertSubvariety b' αInit := fun L' hUL' ↦ by
    rw [mem_schubertSubvariety_init_iff hℓ b α hlast hk_mem hk_max hm]
    intro i hik; rw [hflag_eq i hik]
    by_cases hilt : i.val < k.val
    · exact (hUk_meet ⟨i.val, by omega⟩ hilt).trans
        (Submodule.finrank_mono (inf_le_inf_right _ (le_sup_left.trans hUL')))
    · have hik_eq : (⟨i.val, by omega⟩ : Fin ℓ) = k := Fin.ext (by dsimp; omega)
      rw [hik_eq]
      have h1 : k.val + 1 ≤ Module.finrank K ↥(L'.submodule ⊓ b'.flag (α' k).succ) := by
        rw [← hU_fin]; exact Submodule.finrank_mono (le_inf hUL' (hUWk.trans inf_le_right))
      exact Nat.le_trans (by omega) h1
  have hcard_sub : Nat.card S_sub = qBinom (Fintype.card K) (ℓ - (k.val + 1)) 1 := by
    have e : S_sub ≃ {S : Submodule K H // U ≤ S ∧ S ≤ L''.submodule ∧
        Module.finrank K S = Module.finrank K U + (ℓ - 1 - (k.val + 1))} :=
      { toFun := fun x ↦
          ⟨x.val.submodule, x.property.1, x.property.2,
            by rw [x.val.finrank_submodule, hU_fin]; omega⟩,
        invFun := fun S ↦
          ⟨⟨S.val, inferInstance, by rw [S.property.2.2, hU_fin]; omega⟩, S.property.1,
              S.property.2.1⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Submodule.natCard_le_and_le_and_finrank_eq hUL, L''.finrank_submodule,
      hU_fin, Nat.card_eq_fintype_card,
      show ℓ - 1 - (k.val + 1) = (ℓ - (k.val + 1)) - 1 by omega, qBinom_symm _ (by omega)]
  let emb : S_sub → S_all := fun x ↦ ⟨x.val, hsub_in x.val x.property.1, x.property.2⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (congr_arg (fun z : S_all ↦ z.val) h)
  refine ⟨by rw [← hcard_sub]; exact Nat.card_le_card_of_injective emb hemb_inj,
    ⟨fun heq ↦ ?_, fun hWk_eq ↦ ?_⟩⟩
  · by_contra hne
    have hgt : k.val + 1 < Module.finrank K Wk := lt_of_le_of_ne hWk_ge (Ne.symm hne)
    obtain ⟨L'_extra, hL'_mem, hL'_le, hnot_le⟩ := exists_extra_init_of_finrank_gt_succ
      hℓ b α hlast hk_mem hk_max hm hUkL hUkF hUk_fin hUk_meet hukWk hukUk hgt
    have hnot_surj : ¬ Function.Surjective emb := fun hsurj ↦ by
      obtain ⟨x, hx⟩ := hsurj ⟨L'_extra, hL'_mem, hL'_le⟩
      have hU_le : U ≤ L'_extra.submodule := by
        have : x.val = L'_extra :=
            congr_arg (fun z : S_all ↦ z.val) hx; rw [← this]; exact x.property.1
      exact hnot_le hU_le
    classical
    cases nonempty_fintype (Grassmannian K (ℓ - 1) H)
    have hcard_eq : Fintype.card S_sub = Fintype.card S_all := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_sub, heq]
    exact hnot_surj ((Fintype.bijective_iff_injective_and_card emb).mpr ⟨hemb_inj, hcard_eq⟩).2
  · have hU_eq : U = Wk := Submodule.eq_of_le_of_finrank_eq hUWk (by rw [hU_fin, hWk_eq])
    have hemb_surj : Function.Surjective emb := fun y ↦ by
      have hk_in : k.val < ℓ - 1 := by omega
      have hge := (mem_schubertSubvariety_init_iff hℓ b α hlast hk_mem hk_max hm y.val).mp
          y.property.1
        ⟨k.val, hk_in⟩ (le_refl _)
      rw [hflag_eq ⟨k.val, hk_in⟩ (le_refl _),
        show (⟨(⟨k.val, hk_in⟩ : Fin (ℓ - 1)).val, by omega⟩ : Fin ℓ) = k from Fin.ext rfl] at hge
      have hleW : y.val.submodule ⊓ b'.flag (α' k).succ ≤ Wk := inf_le_inf_right _ y.property.2
      have hWk_le : Module.finrank K Wk ≤ k.val + 1 := hWk_eq.le
      have hEqW : y.val.submodule ⊓ b'.flag (α' k).succ = Wk :=
        Submodule.eq_of_le_of_finrank_eq hleW
          (le_antisymm (Submodule.finrank_mono hleW) (hWk_le.trans hge))
      exact ⟨⟨y.val, hU_eq.le.trans (hEqW.symm.le.trans inf_le_left), y.property.2⟩, rfl⟩
    rw [← hcard_sub]; exact (Nat.card_congr (Equiv.ofBijective emb ⟨hemb_inj, hemb_surj⟩)).symm

end FiberCounting

end Grassmannian
