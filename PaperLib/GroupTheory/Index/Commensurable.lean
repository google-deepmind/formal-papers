module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.GroupTheory.Commensurable
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.Index.NSmul

/-!
# Commensurability Cocycle, Rational Index, Commensurator Character, and Torsion

Two subgroups `H` and `K` of a group `G` are commensurable (`Subgroup.Commensurable H K`) when their
intersection `H ⊓ K` has finite index in both `H` and `K`. Building on
`Mathlib.GroupTheory.Commensurable` and `TauCeti.GroupTheory.Index.NSmul`, this module develops the
quantitative index calculus of commensurable subgroups:

1. **Cross-multiplied relative-index cocycle in `ℕ`**: for commensurable pairs `(H, K)` and
   `(K, L)`, `[H: H ⊓ K] [K: K ⊓ L] [L: H ⊓ L] = [K: H ⊓ K] [L: K ⊓ L] [H: H ⊓ L]`.
2. **Normalized joins and normalizer containment**: commensurability is preserved by joining with a
   normal subgroup (hence by arbitrary joins in commutative groups), and `Subgroup.normalizer H`
   lies inside `Subgroup.Commensurable.commensurator H`.
3. **Rational commensurability index**: `Subgroup.commensurableIndex H K: ℚ` evaluates the
   generalized index `[H: K]_ℚ = [H: H ⊓ K] / [K: H ⊓ K]`, vanishing precisely when `H` and `K`
   are not commensurable and satisfying inversion, tower multiplicativity, finite-index ratio
   reduction, injective homomorphism and isomorphism invariance, and pointwise action invariance.
4. **Modular character of the commensurator**: `Subgroup.Commensurable.commensuratorIndexHom H`
   packages `g ↦ [g H g⁻¹: H]_ℚ` as a group homomorphism `commensurator H →* ℚˣ` into positive
   rationals, trivial on `Subgroup.normalizer H`, on finite subgroups, and on torsion elements, yet
   attaining `1 / 2` (and arbitrary positive rationals) on infinite-order dilations when `H` is
   infinite.
5. **Power-index and `n`-torsion invariance**: for commensurable subgroups `U` and `V` of a
   commutative group `G` and every `n: ℕ`, `[U: Uⁿ] · #V[n] = #U[n] · [V: Vⁿ]` unconditionally.

## Main declarations

* `Subgroup.Commensurable.relIndex_mul_relIndex_mul_relIndex`,
  `AddSubgroup.Commensurable.relIndex_mul_relIndex_mul_relIndex`: three-subgroup cross-multiplied
  relative-index cocycle in `ℕ`.
* `Subgroup.Commensurable.sup_right`, `AddSubgroup.Commensurable.sup_right`,
  `Subgroup.Commensurable.sup_left`, `AddSubgroup.Commensurable.sup_left`,
  `Subgroup.Commensurable.sup`, `AddSubgroup.Commensurable.sup`: closure of commensurability under
  joins with normal subgroups and under joins in commutative groups.
* `Subgroup.normalizer_le_commensurator`: containment `normalizer H ≤ commensurator H`.
* `Subgroup.commensurableIndex`, `AddSubgroup.commensurableIndex`: rational commensurability index
  `(K.relIndex H: ℚ) / (H.relIndex K: ℚ)`, together with `Subgroup.commensurableIndex_def`,
  `Subgroup.commensurableIndex_self`, `Subgroup.commensurableIndex_nonneg`,
  `Subgroup.commensurableIndex_pos_iff`, `Subgroup.commensurableIndex_eq_zero_iff`,
  `Subgroup.commensurableIndex_ne_zero_iff`, `Subgroup.commensurableIndex_of_ge`,
  `Subgroup.commensurableIndex_of_le`, `Subgroup.commensurableIndex_top_left`,
  `Subgroup.commensurableIndex_inv`,
  `Subgroup.Commensurable.commensurableIndex_mul_commensurableIndex`,
  `Subgroup.commensurableIndex_eq_div_index`, `Subgroup.commensurableIndex_map_of_injective`,
  `AddSubgroup.commensurableIndex_map_of_injective`, `Subgroup.commensurableIndex_map_equiv`,
  `AddSubgroup.commensurableIndex_map_equiv`, `Subgroup.commensurableIndex_pointwise_smul`, and
  `AddSubgroup.commensurableIndex_pointwise_smul`.
* `Subgroup.Commensurable.commensuratorIndexHom`: modular character `commensurator H →* ℚˣ`,
  together with `Subgroup.Commensurable.commensuratorIndexHom_def`,
  `Subgroup.Commensurable.coe_commensuratorIndexHom`,
  `Subgroup.Commensurable.commensuratorIndexHom_pos`,
  `Subgroup.Commensurable.commensuratorIndexHom_eq_one_iff`,
  `Subgroup.Commensurable.commensuratorIndexHom_eq_one_of_mem_normalizer`,
  `Subgroup.Commensurable.commensuratorIndexHom_eq_one_of_finite`, and
  `Subgroup.Commensurable.commensuratorIndexHom_eq_one_of_isOfFinOrder`.
* `Subgroup.Commensurable.index_range_pow_mul_card_ker`,
  `AddSubgroup.Commensurable.index_range_nsmul_mul_card_ker`: unconditional `n`-th power index and
  `n`-torsion invariance across commensurable subgroups of a commutative group.
* `AddSubgroup.int_commensurableIndex_three_halves_witness`,
  `AddSubgroup.int_prod_not_commensurable_witness`,
  `Subgroup.Commensurable.exists_commensuratorIndexHom_eq_half_witness`: `[Nontrivial]` positive,
  negative, and non-unimodular commensurator witnesses on `ℤ`, `ℤ × ℤ`, and `ℚ ⋊ ℚˣ`.

## Source correspondence

* — section overview and module organization.
* —
  `Subgroup.Commensurable.relIndex_mul_relIndex_mul_relIndex`,
  `AddSubgroup.Commensurable.relIndex_mul_relIndex_mul_relIndex`.
* —
  `Subgroup.Commensurable.sup_right`, `AddSubgroup.Commensurable.sup_right`,
  `Subgroup.Commensurable.sup_left`, `AddSubgroup.Commensurable.sup_left`,
  `Subgroup.Commensurable.sup`, `AddSubgroup.Commensurable.sup`,
  `Subgroup.normalizer_le_commensurator`.
* —
  `Subgroup.commensurableIndex`, `AddSubgroup.commensurableIndex`,
  `Subgroup.commensurableIndex_def`, `AddSubgroup.commensurableIndex_def`.
* —
  `Subgroup.commensurableIndex_self`, `Subgroup.commensurableIndex_nonneg`,
  `Subgroup.commensurableIndex_pos_iff`, `Subgroup.commensurableIndex_eq_zero_iff`,
  `Subgroup.commensurableIndex_ne_zero_iff`, `Subgroup.commensurableIndex_of_ge`,
  `Subgroup.commensurableIndex_of_le`, `Subgroup.commensurableIndex_top_left`,
  `Subgroup.commensurableIndex_inv`,
  `Subgroup.Commensurable.commensurableIndex_mul_commensurableIndex`,
  `Subgroup.commensurableIndex_eq_div_index`, `Subgroup.commensurableIndex_map_of_injective`,
  `AddSubgroup.commensurableIndex_map_of_injective`, `Subgroup.commensurableIndex_map_equiv`,
  `AddSubgroup.commensurableIndex_map_equiv`, `Subgroup.commensurableIndex_pointwise_smul`,
  `AddSubgroup.commensurableIndex_pointwise_smul`.
* —
  `Subgroup.Commensurable.commensuratorIndexHom`,
  `Subgroup.Commensurable.commensuratorIndexHom_def`,
  `Subgroup.Commensurable.coe_commensuratorIndexHom`.
* —
  `Subgroup.Commensurable.commensuratorIndexHom_pos`,
  `Subgroup.Commensurable.commensuratorIndexHom_eq_one_iff`,
  `Subgroup.Commensurable.commensuratorIndexHom_eq_one_of_mem_normalizer`,
  `Subgroup.Commensurable.commensuratorIndexHom_eq_one_of_finite`,
  `Subgroup.Commensurable.commensuratorIndexHom_eq_one_of_isOfFinOrder`.
* —
  `Subgroup.Commensurable.index_range_pow_mul_card_ker`,
  `AddSubgroup.Commensurable.index_range_nsmul_mul_card_ker`.
* —
  `Subgroup.Commensurable.exists_commensuratorIndexHom_eq_half_witness`.

## References

* Nir Lazarovich, *Finite index rigidity of hyperbolic groups*, arXiv:2302.04484 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

/-! ### Three-subgroup relative-index cocycle and normalized joins -/

section GroupCocycle

variable {G : Type*} [Group G]

namespace Subgroup.Commensurable

/-- For commensurable pairs `(H, K)` and `(K, L)` of subgroups of `G`, the cross-multiplied
relative-index cocycle `K.relIndex H * L.relIndex K * H.relIndex L =
H.relIndex K * K.relIndex L * L.relIndex H` holds in `ℕ`. -/
@[to_additive relIndex_mul_relIndex_mul_relIndex /-- For commensurable pairs `(H, K)` and `(K, L)`
of additive subgroups of `G`, the cross-multiplied relative-index cocycle
`K.relIndex H * L.relIndex K * H.relIndex L = H.relIndex K * K.relIndex L * L.relIndex H`
holds in `ℕ`. -/]
theorem relIndex_mul_relIndex_mul_relIndex {H K L : Subgroup G}
    (hHK : H.Commensurable K) (hKL : K.Commensurable L) :
    K.relIndex H * L.relIndex K * H.relIndex L =
      H.relIndex K * K.relIndex L * L.relIndex H := by
  have hH : L.relIndex (H ⊓ K) * K.relIndex H = K.relIndex (H ⊓ L) * L.relIndex H := by
    rw [inf_comm H K, relIndex_inf_mul_relIndex, inf_comm H L, relIndex_inf_mul_relIndex,
      inf_comm L K]
  have hK : H.relIndex (K ⊓ L) * L.relIndex K = L.relIndex (H ⊓ K) * H.relIndex K := by
    rw [inf_comm K L, relIndex_inf_mul_relIndex, relIndex_inf_mul_relIndex, inf_comm H L]
  have hL : K.relIndex (H ⊓ L) * H.relIndex L = H.relIndex (K ⊓ L) * K.relIndex L := by
    rw [relIndex_inf_mul_relIndex, relIndex_inf_mul_relIndex, inf_comm K H]
  have ha : L.relIndex (H ⊓ K) ≠ 0 := by
    have := hKL.2
    exact (isFiniteRelIndex_of_le_right L inf_le_right).relIndex_ne_zero
  have hb : H.relIndex (K ⊓ L) ≠ 0 := by
    have := hHK.1
    exact (isFiniteRelIndex_of_le_right H inf_le_left).relIndex_ne_zero
  have hc : K.relIndex (H ⊓ L) ≠ 0 := by
    have := hHK.2
    exact (isFiniteRelIndex_of_le_right K inf_le_left).relIndex_ne_zero
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ha hb) hc) ?_
  calc
    L.relIndex (H ⊓ K) * H.relIndex (K ⊓ L) * K.relIndex (H ⊓ L) *
        (K.relIndex H * L.relIndex K * H.relIndex L)
      = (L.relIndex (H ⊓ K) * K.relIndex H) * (H.relIndex (K ⊓ L) * L.relIndex K) *
          (K.relIndex (H ⊓ L) * H.relIndex L) := by ring
    _ = (K.relIndex (H ⊓ L) * L.relIndex H) * (L.relIndex (H ⊓ K) * H.relIndex K) *
          (H.relIndex (K ⊓ L) * K.relIndex L) := by rw [hH, hK, hL]
    _ = L.relIndex (H ⊓ K) * H.relIndex (K ⊓ L) * K.relIndex (H ⊓ L) *
          (H.relIndex K * K.relIndex L * L.relIndex H) := by ring

/-- Joining two commensurable subgroups on the right with a normal subgroup `N` preserves
commensurability. -/
@[to_additive /-- Joining two commensurable additive subgroups on the right with a normal additive
subgroup `N` preserves commensurability. -/]
theorem sup_right {H K : Subgroup G} (N : Subgroup G) [N.Normal] (h : H.Commensurable K) :
    (H ⊔ N).Commensurable (K ⊔ N) := by
  have h1 := (h.1.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N)
  have h2 := (h.2.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N)
  rw [comap_map_eq, comap_map_eq, QuotientGroup.ker_mk'] at h1 h2
  exact ⟨h1, h2⟩

/-- Joining two commensurable subgroups on the left with a normal subgroup `N` preserves
commensurability. -/
@[to_additive /-- Joining two commensurable additive subgroups on the left with a normal additive
subgroup `N` preserves commensurability. -/]
theorem sup_left {H K : Subgroup G} (N : Subgroup G) [N.Normal] (h : H.Commensurable K) :
    (N ⊔ H).Commensurable (N ⊔ K) := by
  simpa only [sup_comm] using h.sup_right N

end Subgroup.Commensurable

namespace Subgroup

private lemma conj_smul_eq_self_of_mem_normalizer {H : Subgroup G} {g : G}
    (hg : g ∈ normalizer H) : MulAut.conj g • H = H :=
  mem_normalizer_iff_map_conj_eq.mp hg

/-- The normalizer of a subgroup `H` is contained in its commensurator. -/
theorem normalizer_le_commensurator (H : Subgroup G) :
    normalizer H ≤ Commensurable.commensurator H := by
  intro g hg
  rw [Commensurable.commensurator_mem_iff, conj_smul_eq_self_of_mem_normalizer hg]

end Subgroup

end GroupCocycle

section CommGroupSup

variable {G : Type*} [CommGroup G]

namespace Subgroup.Commensurable

/-- In a commutative group, the join of two pairs of commensurable subgroups is commensurable. -/
@[to_additive /-- In a commutative additive group, the join of two pairs of commensurable additive
subgroups is commensurable. -/]
theorem sup {H₁ H₂ K₁ K₂ : Subgroup G}
    (hH : H₁.Commensurable H₂) (hK : K₁.Commensurable K₂) :
    (H₁ ⊔ K₁).Commensurable (H₂ ⊔ K₂) :=
  (hH.sup_right K₁).trans (hK.sup_left H₂)

end Subgroup.Commensurable

end CommGroupSup

/-! ### Rational commensurability index -/

section CommensurableIndex

variable {G : Type*} [Group G]

namespace Subgroup

/-- The rational commensurability index `[H : K]_ℚ := [H : H ⊓ K] / [K : H ⊓ K]` of two subgroups
`H` and `K` of `G`, equal to `(K.relIndex H : ℚ) / (H.relIndex K : ℚ)`. By Mathlib's totalization of
`relIndex` and rational division, this vanishes if and only if `H` and `K` are not commensurable. -/
@[to_additive /-- The rational commensurability index `[H : K]_ℚ := [H : H ⊓ K] / [K : H ⊓ K]` of
two additive subgroups `H` and `K` of `G`, equal to `(K.relIndex H : ℚ) / (H.relIndex K : ℚ)`. By
Mathlib's totalization of `relIndex` and rational division, this vanishes if and only if `H` and `K`
are not commensurable. -/]
noncomputable def commensurableIndex (H K : Subgroup G) : ℚ :=
  (K.relIndex H : ℚ) / (H.relIndex K : ℚ)

/-- Defining equation for `Subgroup.commensurableIndex` as the ratio of relative indices in `ℚ`. -/
@[to_additive /-- Defining equation for `AddSubgroup.commensurableIndex` as the ratio of relative
indices in `ℚ`. -/]
theorem commensurableIndex_def (H K : Subgroup G) :
    H.commensurableIndex K = (K.relIndex H : ℚ) / (H.relIndex K : ℚ) := by
  rfl

/-- The rational commensurability index of a subgroup with itself is `1`. -/
@[to_additive (attr := simp, grind =) /-- The rational commensurability index of an additive
subgroup with itself is `1`. -/]
theorem commensurableIndex_self (H : Subgroup G) : H.commensurableIndex H = 1 := by
  simp [commensurableIndex_def]

/-- The rational commensurability index of any two subgroups is nonnegative. -/
@[to_additive /-- The rational commensurability index of any two additive subgroups is
nonnegative. -/]
theorem commensurableIndex_nonneg (H K : Subgroup G) : 0 ≤ H.commensurableIndex K :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `H.commensurableIndex K` is strictly positive if and only if `H` and `K` are commensurable. -/
@[to_additive (attr := simp, grind =) /-- `H.commensurableIndex K` is strictly positive if and only
if `H` and `K` are commensurable. -/]
theorem commensurableIndex_pos_iff {H K : Subgroup G} :
    0 < H.commensurableIndex K ↔ H.Commensurable K := by
  rw [commensurableIndex_def, Commensurable, isFiniteRelIndex_iff_relIndex_ne_zero,
    isFiniteRelIndex_iff_relIndex_ne_zero]
  refine ⟨fun h ↦ ?_, fun ⟨hHK, hKH⟩ ↦
    div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hKH))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hHK))⟩
  have hne : (K.relIndex H : ℚ) / (H.relIndex K : ℚ) ≠ 0 := h.ne'
  rw [div_ne_zero_iff, Nat.cast_ne_zero, Nat.cast_ne_zero] at hne
  exact hne.symm

/-- `H.commensurableIndex K` vanishes if and only if `H` and `K` are not commensurable. -/
@[to_additive (attr := simp, grind =) /-- `H.commensurableIndex K` vanishes if and only if `H` and
`K` are not commensurable. -/]
theorem commensurableIndex_eq_zero_iff {H K : Subgroup G} :
    H.commensurableIndex K = 0 ↔ ¬ H.Commensurable K := by
  rw [← commensurableIndex_pos_iff]
  exact ⟨fun h ↦ by simp [h], fun h ↦ le_antisymm (not_lt.mp h) (commensurableIndex_nonneg H K)⟩

/-- `H.commensurableIndex K` is nonzero if and only if `H` and `K` are commensurable. -/
@[to_additive /-- `H.commensurableIndex K` is nonzero if and only if `H` and `K` are
commensurable. -/]
theorem commensurableIndex_ne_zero_iff {H K : Subgroup G} :
    H.commensurableIndex K ≠ 0 ↔ H.Commensurable K := by
  rw [ne_eq, commensurableIndex_eq_zero_iff, not_not]

/-- When `K ≤ H`, the rational commensurability index `H.commensurableIndex K` equals the cast of
the relative index `K.relIndex H = [H : K]`. -/
@[to_additive /-- When `K ≤ H`, the rational commensurability index `H.commensurableIndex K` equals
the cast of the relative index `K.relIndex H = [H : K]`. -/]
theorem commensurableIndex_of_ge {H K : Subgroup G} (h : K ≤ H) :
    H.commensurableIndex K = (K.relIndex H : ℚ) := by
  rw [commensurableIndex_def, relIndex_eq_one.mpr h, Nat.cast_one, div_one]

/-- When `H ≤ K`, the rational commensurability index `H.commensurableIndex K` equals the reciprocal
of `(H.relIndex K : ℚ)`. -/
@[to_additive /-- When `H ≤ K`, the rational commensurability index `H.commensurableIndex K` equals
the reciprocal of `(H.relIndex K : ℚ)`. -/]
theorem commensurableIndex_of_le {H K : Subgroup G} (h : H ≤ K) :
    H.commensurableIndex K = (H.relIndex K : ℚ)⁻¹ := by
  rw [commensurableIndex_def, relIndex_eq_one.mpr h, Nat.cast_one, one_div]

/-- The rational commensurability index of `⊤` over `K` is `(K.index : ℚ)`. -/
@[to_additive (attr := simp, grind =) /-- The rational commensurability index of `⊤` over `K` is
`(K.index : ℚ)`. -/]
theorem commensurableIndex_top_left (K : Subgroup G) :
    (⊤ : Subgroup G).commensurableIndex K = (K.index : ℚ) := by
  rw [commensurableIndex_of_ge le_top, relIndex_top_right]

/-- Inverting `H.commensurableIndex K` in `ℚ` swaps the two subgroup arguments unconditionally. -/
@[to_additive commensurableIndex_inv /-- Inverting `H.commensurableIndex K` in `ℚ` swaps the two
additive subgroup arguments unconditionally. -/]
theorem commensurableIndex_inv (H K : Subgroup G) :
    (H.commensurableIndex K)⁻¹ = K.commensurableIndex H :=
  inv_div (K.relIndex H : ℚ) (H.relIndex K : ℚ)

/-- Multiplicative cocycle law for the rational commensurability index across commensurable pairs
`(H, K)` and `(K, L)`. -/
@[to_additive commensurableIndex_mul_commensurableIndex /-- Multiplicative cocycle law for the
rational commensurability index across commensurable pairs `(H, K)` and `(K, L)` of additive
subgroups. -/]
theorem Commensurable.commensurableIndex_mul_commensurableIndex {H K L : Subgroup G}
    (hHK : H.Commensurable K) (hKL : K.Commensurable L) :
    H.commensurableIndex K * K.commensurableIndex L = H.commensurableIndex L := by
  have hHK_ne : (H.relIndex K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hHK.1.relIndex_ne_zero
  have hKL_ne : (K.relIndex L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hKL.1.relIndex_ne_zero
  have hHL_ne : (H.relIndex L : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hHK.trans hKL).1.relIndex_ne_zero
  rw [commensurableIndex_def, commensurableIndex_def, commensurableIndex_def, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hHK_ne hKL_ne) hHL_ne]
  norm_cast
  rw [hHK.relIndex_mul_relIndex_mul_relIndex hKL]
  ring

/-- For subgroups `H` and `K` of finite index in `G`, `H.commensurableIndex K` equals the ratio
`(K.index : ℚ) / (H.index : ℚ)`. -/
@[to_additive commensurableIndex_eq_div_index /-- For additive subgroups `H` and `K` of finite index
in `G`, `H.commensurableIndex K` equals the ratio `(K.index : ℚ) / (H.index : ℚ)`. -/]
theorem commensurableIndex_eq_div_index (H K : Subgroup G) [H.FiniteIndex] [K.FiniteIndex] :
    H.commensurableIndex K = (K.index : ℚ) / (H.index : ℚ) := by
  have hH : H.Commensurable ⊤ := Commensurable.top_right_iff.mpr inferInstance
  have hK : (⊤ : Subgroup G).Commensurable K := Commensurable.top_left_iff.mpr inferInstance
  rw [← hH.commensurableIndex_mul_commensurableIndex hK, ← commensurableIndex_inv ⊤ H,
    commensurableIndex_top_left, commensurableIndex_top_left, inv_mul_eq_div]

/-- Mapping two subgroups along an injective group homomorphism preserves `commensurableIndex`. -/
@[to_additive /-- Mapping two additive subgroups along an injective additive group homomorphism
preserves `AddSubgroup.commensurableIndex`. -/]
theorem commensurableIndex_map_of_injective {G' : Type*} [Group G'] {f : G →* G'}
    (hf : Function.Injective f) (H K : Subgroup G) :
    (H.map f).commensurableIndex (K.map f) = H.commensurableIndex K := by
  simp only [commensurableIndex_def, relIndex_map_map_of_injective _ _ hf]

/-- Group isomorphisms preserve `commensurableIndex`. -/
@[to_additive (attr := simp, grind =) /-- Additive group isomorphisms preserve
`AddSubgroup.commensurableIndex`. -/]
theorem commensurableIndex_map_equiv {G' : Type*} [Group G'] (e : G ≃* G') (H K : Subgroup G) :
    (H.map (e : G →* G')).commensurableIndex (K.map (e : G →* G')) = H.commensurableIndex K :=
  commensurableIndex_map_of_injective e.injective H K

/-- Pointwise action by a group of multiplicative automorphisms preserves `commensurableIndex`. -/
theorem commensurableIndex_pointwise_smul {Φ : Type*} [Group Φ] [MulDistribMulAction Φ G]
    (φ : Φ) (H K : Subgroup G) :
    (φ • H).commensurableIndex (φ • K) = H.commensurableIndex K := by
  simp only [commensurableIndex_def, relIndex_pointwise_smul]

end Subgroup

end CommensurableIndex

section AddPointwiseCommensurableIndex

variable {A Φ : Type*} [AddGroup A] [Group Φ] [DistribMulAction Φ A]

/-- Pointwise action by a group of additive automorphisms preserves
`AddSubgroup.commensurableIndex`. -/
theorem AddSubgroup.commensurableIndex_pointwise_smul (φ : Φ) (H K : AddSubgroup A) :
    (φ • H).commensurableIndex (φ • K) = H.commensurableIndex K := by
  simp only [AddSubgroup.commensurableIndex_def, AddSubgroup.relIndex_pointwise_smul]

end AddPointwiseCommensurableIndex

/-! ### Modular character of the commensurator -/

section CommensuratorIndexHom

variable {G : Type*} [Group G]

namespace Subgroup.Commensurable

/-- The modular character of the commensurator of `H`, sending `g ∈ commensurator H` to the nonzero
rational unit `[g H g⁻¹ : H]_ℚ = (MulAut.conj (g : G) • H).commensurableIndex H`. -/
noncomputable def commensuratorIndexHom (H : Subgroup G) : commensurator H →* ℚˣ where
  toFun g :=
    Units.mk0 ((MulAut.conj (g : G) • H).commensurableIndex H)
      (commensurableIndex_ne_zero_iff.mpr g.property)
  map_one' := by
    ext
    simp
  map_mul' g₁ g₂ := by
    ext
    simp only [Subgroup.coe_mul, map_mul, mul_smul, Units.val_mul, Units.val_mk0]
    have h₁ :
        (MulAut.conj (g₁ : G) • (MulAut.conj (g₂ : G) • H)).Commensurable
          (MulAut.conj (g₁ : G) • H) :=
      g₂.property.smul (MulAut.conj (g₁ : G))
    rw [← h₁.commensurableIndex_mul_commensurableIndex g₁.property,
      commensurableIndex_pointwise_smul, mul_comm]

/-- Defining equation for `Subgroup.Commensurable.commensuratorIndexHom`. -/
theorem commensuratorIndexHom_def (H : Subgroup G) (g : commensurator H) :
    commensuratorIndexHom H g =
      Units.mk0 ((MulAut.conj (g : G) • H).commensurableIndex H)
        (commensurableIndex_ne_zero_iff.mpr g.property) := by
  rfl

/-- Coercing `commensuratorIndexHom H g` from `ℚˣ` to `ℚ` yields
`(MulAut.conj (g : G) • H).commensurableIndex H`. -/
@[simp, grind =]
theorem coe_commensuratorIndexHom (H : Subgroup G) (g : commensurator H) :
    ((commensuratorIndexHom H g : ℚˣ) : ℚ) = (MulAut.conj (g : G) • H).commensurableIndex H := by
  rfl

/-- Every value of `commensuratorIndexHom H` is strictly positive in `ℚ`. -/
theorem commensuratorIndexHom_pos (H : Subgroup G) (g : commensurator H) :
    0 < ((commensuratorIndexHom H g : ℚˣ) : ℚ) := by
  rw [coe_commensuratorIndexHom, commensurableIndex_pos_iff]
  exact g.property

/-- `commensuratorIndexHom H g = 1` if and only if `H` and `g H g⁻¹` have equal relative indices in
each other. -/
theorem commensuratorIndexHom_eq_one_iff (H : Subgroup G) (g : commensurator H) :
    commensuratorIndexHom H g = 1 ↔
      H.relIndex (MulAut.conj (g : G) • H) = (MulAut.conj (g : G) • H).relIndex H := by
  have hne : ((MulAut.conj (g : G) • H).relIndex H : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr g.property.1.relIndex_ne_zero
  rw [Units.ext_iff, Units.val_one, coe_commensuratorIndexHom, commensurableIndex_def,
    div_eq_one_iff_eq hne, Nat.cast_inj]

/-- Elements of `Subgroup.normalizer H` lie in the kernel of `commensuratorIndexHom H`. -/
theorem commensuratorIndexHom_eq_one_of_mem_normalizer {H : Subgroup G} {g : commensurator H}
    (hg : (g : G) ∈ normalizer H) : commensuratorIndexHom H g = 1 := by
  ext
  simp [conj_smul_eq_self_of_mem_normalizer hg]

/-- If `H` is finite, its modular commensurator character `commensuratorIndexHom H` is trivial. -/
theorem commensuratorIndexHom_eq_one_of_finite (H : Subgroup G) [Finite H] (g : commensurator H) :
    commensuratorIndexHom H g = 1 := by
  rw [commensuratorIndexHom_eq_one_iff]
  set K : Subgroup G := MulAut.conj (g : G) • H
  have hfin : Finite ↥(H ⊓ K) :=
    Finite.of_injective (inclusion inf_le_left) (inclusion_injective inf_le_left)
  have hne : Nat.card ↥(H ⊓ K) ≠ 0 := Nat.card_pos.ne'
  have hcard : Nat.card K = Nat.card H :=
    (Nat.card_congr (H.equivSMul (MulAut.conj (g : G))).toEquiv).symm
  refine mul_right_cancel₀ hne ?_
  rw [relIndex_mul_card, hcard, ← relIndex_mul_card K H, inf_comm]

/-- Every element of finite order in `commensurator H` lies in the kernel of
`commensuratorIndexHom H`. -/
theorem commensuratorIndexHom_eq_one_of_isOfFinOrder {H : Subgroup G} {g : commensurator H}
    (hg : IsOfFinOrder g) : commensuratorIndexHom H g = 1 := by
  obtain ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  have hpow : ((commensuratorIndexHom H g : ℚˣ) : ℚ) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hgn, map_one, Units.val_one]
  ext
  exact (pow_left_inj₀ (commensuratorIndexHom_pos H g).le zero_le_one hn.ne').mp
    (by simpa using hpow)

end Subgroup.Commensurable

end CommensuratorIndexHom

/-! ### Unconditional power-index and `n`-torsion invariance -/

section PowTorsion

variable {G : Type*} [CommGroup G]

namespace Subgroup.Commensurable

@[to_additive]
private def subgroupOfEquivInf (U V : Subgroup G) : V.subgroupOf U ≃* ↥(U ⊓ V) where
  toFun x := ⟨((x : U) : G), ⟨(x : U).property, x.property⟩⟩
  invFun y := ⟨⟨(y : G), y.property.1⟩, y.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[to_additive index_range_nsmul_mul_card_ker_inf]
private lemma index_range_pow_mul_card_ker_inf {U V : Subgroup G}
    (hVU : V.IsFiniteRelIndex U) (n : ℕ) :
    (powMonoidHom (α := U) n).range.index *
        Nat.card (powMonoidHom (α := ↥(U ⊓ V)) n).ker =
      Nat.card (powMonoidHom (α := U) n).ker *
        (powMonoidHom (α := ↥(U ⊓ V)) n).range.index := by
  have : (V.subgroupOf U).FiniteIndex := ⟨hVU.relIndex_ne_zero⟩
  have h := Subgroup.index_range_pow_mul_card_ker (G := U) (V.subgroupOf U) n
  rwa [(subgroupOfEquivInf U V).card_ker_powMonoidHom n,
    (subgroupOfEquivInf U V).index_range_powMonoidHom n] at h

@[to_additive]
private lemma card_ker_pow_eq_zero_of_le {W U : Subgroup G} (hWU : W ≤ U) {n : ℕ}
    (hW : Nat.card (powMonoidHom (α := W) n).ker = 0) :
    Nat.card (powMonoidHom (α := U) n).ker = 0 := by
  have hInf : Infinite (powMonoidHom (α := W) n).ker :=
    (Nat.card_eq_zero.mp hW).resolve_left (not_isEmpty_of_nonempty _)
  let f : (powMonoidHom (α := W) n).ker → (powMonoidHom (α := U) n).ker := fun x ↦
    ⟨inclusion hWU x.val, by
      rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow,
        ← powMonoidHom_apply, MonoidHom.mem_ker.mp x.property, map_one]⟩
  have hf : Function.Injective f := fun x y hxy ↦
    Subtype.ext (inclusion_injective hWU (congrArg Subtype.val hxy))
  have : Infinite (powMonoidHom (α := U) n).ker := Infinite.of_injective f hf
  exact Nat.card_eq_zero_of_infinite

/-- For commensurable subgroups `U` and `V` of a commutative group `G` and any `n : ℕ`,
`[U : Uⁿ] · #V[n] = #U[n] · [V : Vⁿ]` holds unconditionally (with infinite indices and infinite
`n`-torsion cardinalities totalized to `0` in `ℕ`). -/
@[to_additive index_range_nsmul_mul_card_ker /-- For commensurable additive subgroups `U` and `V`
of a commutative additive group `G` and any `n : ℕ`, `[U : nU] · #V[n] = #U[n] · [V : nV]` holds
unconditionally (with infinite indices and infinite `n`-torsion cardinalities totalized to `0` in
`ℕ`). -/]
theorem index_range_pow_mul_card_ker {U V : Subgroup G} (hUV : U.Commensurable V) (n : ℕ) :
    (powMonoidHom (α := U) n).range.index * Nat.card (powMonoidHom (α := V) n).ker =
      Nat.card (powMonoidHom (α := U) n).ker * (powMonoidHom (α := V) n).range.index := by
  have hUW := index_range_pow_mul_card_ker_inf hUV.2 n
  have hVW := index_range_pow_mul_card_ker_inf hUV.1 n
  rw [inf_comm V U] at hVW
  set W : Subgroup G := U ⊓ V
  rcases eq_or_ne (Nat.card (powMonoidHom (α := W) n).ker) 0 with hkW | hkW
  · rw [card_ker_pow_eq_zero_of_le (inf_le_left : W ≤ U) hkW,
      card_ker_pow_eq_zero_of_le (inf_le_right : W ≤ V) hkW, mul_zero, zero_mul]
  · rcases eq_or_ne (powMonoidHom (α := W) n).range.index 0 with hiW | hiW
    · rw [hiW, mul_zero] at hUW hVW
      rw [(mul_eq_zero.mp hUW).resolve_right hkW, (mul_eq_zero.mp hVW).resolve_right hkW,
        zero_mul, mul_zero]
    · refine mul_right_cancel₀ hiW ?_
      calc
        (powMonoidHom (α := U) n).range.index * Nat.card (powMonoidHom (α := V) n).ker *
            (powMonoidHom (α := W) n).range.index
          = (powMonoidHom (α := U) n).range.index *
              (Nat.card (powMonoidHom (α := V) n).ker *
                (powMonoidHom (α := W) n).range.index) := by ring
        _ = (powMonoidHom (α := U) n).range.index *
              ((powMonoidHom (α := V) n).range.index *
                Nat.card (powMonoidHom (α := W) n).ker) := by rw [← hVW]
        _ = ((powMonoidHom (α := U) n).range.index *
              Nat.card (powMonoidHom (α := W) n).ker) *
              (powMonoidHom (α := V) n).range.index := by ring
        _ = (Nat.card (powMonoidHom (α := U) n).ker *
              (powMonoidHom (α := W) n).range.index) *
              (powMonoidHom (α := V) n).range.index := by rw [hUW]
        _ = Nat.card (powMonoidHom (α := U) n).ker *
              (powMonoidHom (α := V) n).range.index *
              (powMonoidHom (α := W) n).range.index := by ring

end Subgroup.Commensurable

end PowTorsion

/-! ### Authentic `[Nontrivial]` witnesses -/

section Witnesses

namespace AddSubgroup

private lemma index_zmultiples_nat (n : ℕ) : (zmultiples (n : ℤ)).index = n := by
  rw [index_eq_card, Nat.card_congr (Int.quotientZMultiplesNatEquivZMod n).toEquiv, Nat.card_zmod]

/-- Positive `[Nontrivial]` witness on `ℤ`: the subgroups `2ℤ` and `3ℤ` are commensurable with
rational commensurability index `[2ℤ : 3ℤ]_ℚ = 3 / 2`. -/
theorem int_commensurableIndex_three_halves_witness :
    Nontrivial ℤ ∧
      (zmultiples (2 : ℤ)).Commensurable (zmultiples (3 : ℤ)) ∧
      (zmultiples (2 : ℤ)).commensurableIndex (zmultiples (3 : ℤ)) = 3 / 2 := by
  have h2 : (zmultiples (2 : ℤ)).index = 2 := index_zmultiples_nat 2
  have h3 : (zmultiples (3 : ℤ)).index = 3 := index_zmultiples_nat 3
  have : (zmultiples (2 : ℤ)).FiniteIndex := ⟨by rw [h2]; decide⟩
  have : (zmultiples (3 : ℤ)).FiniteIndex := ⟨by rw [h3]; decide⟩
  have hidx : (zmultiples (2 : ℤ)).commensurableIndex (zmultiples (3 : ℤ)) = 3 / 2 := by
    rw [commensurableIndex_eq_div_index, h2, h3]
    norm_num
  refine ⟨inferInstance, ?_, hidx⟩
  rw [← commensurableIndex_pos_iff, hidx]
  norm_num

/-- Negative `[Nontrivial]` witness on `ℤ × ℤ`: the coordinate axes `ℤ × {0}` and `{0} × ℤ` are not
commensurable, and their rational commensurability index vanishes. -/
theorem int_prod_not_commensurable_witness :
    Nontrivial (ℤ × ℤ) ∧
      ¬ ((⊤ : AddSubgroup ℤ).prod (⊥ : AddSubgroup ℤ)).Commensurable
          ((⊥ : AddSubgroup ℤ).prod (⊤ : AddSubgroup ℤ)) ∧
      ((⊤ : AddSubgroup ℤ).prod (⊥ : AddSubgroup ℤ)).commensurableIndex
          ((⊥ : AddSubgroup ℤ).prod (⊤ : AddSubgroup ℤ)) = 0 := by
  set H : AddSubgroup (ℤ × ℤ) := (⊤ : AddSubgroup ℤ).prod (⊥ : AddSubgroup ℤ)
  set K : AddSubgroup (ℤ × ℤ) := (⊥ : AddSubgroup ℤ).prod (⊤ : AddSubgroup ℤ)
  have hinf : H ⊓ K = ⊥ := by
    ext ⟨a, b⟩
    simp [H, K, mem_prod, and_comm]
  have hInfH : Infinite H :=
    Infinite.of_injective (fun z : ℤ ↦ (⟨(z, 0), trivial, rfl⟩ : H)) fun _ _ h ↦
      (Prod.mk.inj (Subtype.mk.inj h)).1
  have hrel : K.relIndex H = 0 := by
    rw [← inf_relIndex_left, hinf, relIndex_bot_left]
    exact Nat.card_eq_zero_of_infinite
  have hnot : ¬ H.Commensurable K := fun h ↦ h.2.relIndex_ne_zero hrel
  exact ⟨inferInstance, hnot, commensurableIndex_eq_zero_iff.mpr hnot⟩

end AddSubgroup

namespace Subgroup.Commensurable

private def ratUnitsScale : ℚˣ →* MulAut (Multiplicative ℚ) :=
  (MulAutMultiplicative ℚ).symm.toMonoidHom.comp (DistribMulAction.toAddAut ℚˣ ℚ)

private lemma ratUnitsScale_ofAdd (u : ℚˣ) (q : ℚ) :
    ratUnitsScale u (Multiplicative.ofAdd q) = Multiplicative.ofAdd ((u : ℚ) * q) :=
  rfl

private abbrev RatAff : Type := (Multiplicative ℚ) ⋊[ratUnitsScale] ℚˣ

private def intInl : Multiplicative ℤ →* RatAff :=
  SemidirectProduct.inl.comp (AddMonoidHom.toMultiplicative (Int.castAddHom ℚ))

private lemma intInl_injective : Function.Injective intInl :=
  SemidirectProduct.inl_injective.comp fun _ _ h ↦
    Multiplicative.toAdd.injective (Int.cast_injective (congrArg Multiplicative.toAdd h))

private lemma intInl_ofAdd (z : ℤ) :
    intInl (Multiplicative.ofAdd z) = SemidirectProduct.inl (Multiplicative.ofAdd (z : ℚ)) :=
  rfl

private def ratAffZ : Subgroup RatAff :=
  ((⊤ : AddSubgroup ℤ).toSubgroup).map intInl

private def ratAffDilation {n : ℕ} (hn : n ≠ 0) : RatAff :=
  SemidirectProduct.inr (Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn))

private lemma conj_ratAffDilation_smul_ratAffZ {n : ℕ} (hn : n ≠ 0) :
    MulAut.conj (ratAffDilation hn) • ratAffZ =
      ((AddSubgroup.zmultiples (n : ℤ)).toSubgroup).map intInl := by
  set u : ℚˣ := Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn)
  have hcomp :
      (MulAut.conj (ratAffDilation hn)).toMonoidHom.comp intInl =
        intInl.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (n : ℤ))) := by
    apply MonoidHom.ext
    intro z
    change SemidirectProduct.inr u * intInl (Multiplicative.ofAdd (Multiplicative.toAdd z)) *
        (SemidirectProduct.inr u)⁻¹ =
      intInl (Multiplicative.ofAdd ((n : ℤ) * Multiplicative.toAdd z))
    rw [intInl_ofAdd, intInl_ofAdd, ← map_inv, ← SemidirectProduct.inl_aut, ratUnitsScale_ofAdd]
    simp [u]
  have htop :
      ((⊤ : AddSubgroup ℤ).toSubgroup).map
          (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (n : ℤ))) =
        (AddSubgroup.zmultiples (n : ℤ)).toSubgroup := by
    ext x
    change x ∈ Subgroup.map (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (n : ℤ))) ⊤ ↔
      Multiplicative.toAdd x ∈ AddSubgroup.zmultiples (n : ℤ)
    rw [Subgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun ⟨y, _, hy⟩ ↦
        ⟨Multiplicative.toAdd y, by simpa [mul_comm] using congrArg Multiplicative.toAdd hy⟩,
      fun ⟨k, hk⟩ ↦
        ⟨Multiplicative.ofAdd k, trivial,
          Multiplicative.toAdd.injective (by simpa [mul_comm] using hk)⟩⟩
  change ratAffZ.map (MulAut.conj (ratAffDilation hn)).toMonoidHom = _
  rw [ratAffZ, Subgroup.map_map, hcomp, ← Subgroup.map_map, htop]

private lemma relIndex_conj_ratAffDilation_ratAffZ {n : ℕ} (hn : n ≠ 0) :
    (MulAut.conj (ratAffDilation hn) • ratAffZ).relIndex ratAffZ = n := by
  rw [conj_ratAffDilation_smul_ratAffZ hn, ratAffZ,
    Subgroup.relIndex_map_map_of_injective _ _ intInl_injective]
  exact (Subgroup.relIndex_top_right _).trans (AddSubgroup.index_zmultiples_nat n)

private lemma conj_ratAffDilation_le_ratAffZ {n : ℕ} (hn : n ≠ 0) :
    MulAut.conj (ratAffDilation hn) • ratAffZ ≤ ratAffZ := by
  rw [conj_ratAffDilation_smul_ratAffZ hn]
  exact Subgroup.map_mono le_top

private lemma commensurableIndex_conj_ratAffDilation_ratAffZ {n : ℕ} (hn : n ≠ 0) :
    (MulAut.conj (ratAffDilation hn) • ratAffZ).commensurableIndex ratAffZ = (n : ℚ)⁻¹ := by
  rw [Subgroup.commensurableIndex_of_le (conj_ratAffDilation_le_ratAffZ hn),
    relIndex_conj_ratAffDilation_ratAffZ hn]

private def ratAffCommElem {n : ℕ} (hn : n ≠ 0) : commensurator ratAffZ :=
  ⟨ratAffDilation hn, by
    rw [commensurator_mem_iff, ← Subgroup.commensurableIndex_pos_iff,
      commensurableIndex_conj_ratAffDilation_ratAffZ hn]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))⟩

private lemma coe_commensuratorIndexHom_ratAffCommElem {n : ℕ} (hn : n ≠ 0) :
    ((commensuratorIndexHom ratAffZ (ratAffCommElem hn) : ℚˣ) : ℚ) = (n : ℚ)⁻¹ :=
  commensurableIndex_conj_ratAffDilation_ratAffZ hn

/-- Non-unimodular `[Nontrivial]` commensurator witness modeled on `ℚ ⋊ ℚˣ` with `H = ℤ ⋊ {1}`:
there exist a nontrivial group `G`, an infinite subgroup `H : Subgroup G`, and an infinite-order
element `g : commensurator H` outside `Subgroup.normalizer H` such that `g H g⁻¹ ≤ H` has relative
index `2` in `H`, `commensuratorIndexHom H g` evaluates to `1 / 2 ≠ 1`, and
`commensuratorIndexHom H` attains every strictly positive rational unit `q : ℚˣ` (`0 < (q : ℚ)`). -/
theorem exists_commensuratorIndexHom_eq_half_witness :
    ∃ (G : Type) (_ : Group G),
      Nontrivial G ∧
      ∃ (H : Subgroup G),
        Infinite H ∧
        (∃ g : commensurator H,
          ¬ IsOfFinOrder g ∧
          (g : G) ∉ Subgroup.normalizer H ∧
          MulAut.conj (g : G) • H ≤ H ∧
          (MulAut.conj (g : G) • H).relIndex H = 2 ∧
          ((commensuratorIndexHom H g : ℚˣ) : ℚ) = 1 / 2 ∧
          commensuratorIndexHom H g ≠ 1) ∧
        ∀ q : ℚˣ, 0 < (q : ℚ) → ∃ x : commensurator H, commensuratorIndexHom H x = q := by
  have h2 : (2 : ℕ) ≠ 0 := by decide
  have hNontriv : Nontrivial RatAff := ⟨1, ratAffDilation h2, fun h ↦ by
    have hr : ((1 : RatAff).right : ℚ) = ((ratAffDilation h2).right : ℚ) :=
      congrArg (fun x : RatAff ↦ (x.right : ℚ)) h
    simp [ratAffDilation] at hr⟩
  let g : commensurator ratAffZ := ratAffCommElem h2
  have hval : ((commensuratorIndexHom ratAffZ g : ℚˣ) : ℚ) = 1 / 2 := by
    rw [coe_commensuratorIndexHom_ratAffCommElem h2]
    norm_num
  have hne : commensuratorIndexHom ratAffZ g ≠ 1 := by
    intro h1
    have h1' : ((commensuratorIndexHom ratAffZ g : ℚˣ) : ℚ) = 1 := congrArg Units.val h1
    rw [hval] at h1'
    norm_num at h1'
  have hInfH : Infinite ratAffZ :=
    not_finite_iff_infinite.mp fun hfin ↦ hne (commensuratorIndexHom_eq_one_of_finite ratAffZ g)
  refine ⟨RatAff, inferInstance, hNontriv, ratAffZ, hInfH,
    ⟨g, fun hfo ↦ hne (commensuratorIndexHom_eq_one_of_isOfFinOrder hfo),
      fun hnorm ↦ hne (commensuratorIndexHom_eq_one_of_mem_normalizer hnorm),
      conj_ratAffDilation_le_ratAffZ h2, relIndex_conj_ratAffDilation_ratAffZ h2, hval, hne⟩,
    fun q hq ↦ ?_⟩
  have hnum : 0 < (q : ℚ).num := Rat.num_pos.mpr hq
  have ha : (q : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum.ne'
  have hb : (q : ℚ).den ≠ 0 := (q : ℚ).den_nz
  refine ⟨(ratAffCommElem ha)⁻¹ * ratAffCommElem hb, Units.ext ?_⟩
  rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    coe_commensuratorIndexHom_ratAffCommElem ha, coe_commensuratorIndexHom_ratAffCommElem hb,
    inv_inv, ← div_eq_mul_inv]
  have hcast : (((q : ℚ).num.natAbs : ℕ) : ℚ) = ((q : ℚ).num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
  rw [hcast, Rat.num_div_den]

end Subgroup.Commensurable

end Witnesses

end
