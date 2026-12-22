module

public import PaperLib.LinearAlgebra.ExteriorAlgebra.KunnethIntegration
public import Mathlib.Data.Fin.Rev
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import TauCeti.LinearAlgebra.ExteriorPower.Basis

import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Hyperpfaffians on Exterior Powers

Given a commutative ring `R`, an `R`-module `M`, natural numbers `L m : ℕ`, and an ordered basis
`b : Module.Basis (Fin (L * m)) R M`, this module develops the characteristic-free core theory of
the **hyperpfaffian** `exteriorPower.hyperpfaffian L m b ω : R` of an `L`-vector `ω : ⋀[R]^L M`.

The hyperpfaffian is defined directly over any commutative ring `R` without dividing by `m!` or `2`
via the recursive signed expansion `exteriorPower.hyperpfaffianCoeff L m c` over `L`-subsets
containing `0 : Fin (L * (m + 1))`, using `Set.powersetCard.sign` and complement order embeddings.
For every even positive degree `L`, it satisfies the divided-power top-integral identity
`(m.factorial : R) * hyperpfaffian L m b ω = b.topIntegral ((ω : ExteriorAlgebra R M) ^ m)` using
`Module.Basis.topIntegral` from `PaperLib.LinearAlgebra.ExteriorAlgebra.KunnethIntegration`.

Agreement with matrix Pfaffians, determinant equivariance, basis change, index reversal, and
decomposable-blade vanishing are developed in
`PaperLib.LinearAlgebra.ExteriorPower.HyperpfaffianEquivariance`; block-split complementary
projection and multinomial expansions are developed in
`PaperLib.LinearAlgebra.ExteriorPower.HyperpfaffianProjection`.

## Main declarations

* `Module.Basis.topIntegral_coe_topVector`, `Module.Basis.topIntegral_coe_eq_repr_univ`,
  `Module.Basis.topIntegral_one_of_isEmpty`, `Module.Basis.topIntegral_coe_ιMulti`,
  `Module.Basis.topIntegral_coe_eq_exteriorPowerTopEquiv`: bridges for `Module.Basis.topIntegral`.
* `exteriorPower.commute_coe_of_even`, `exteriorPower.coe_mem_center_of_even`: centrality of
  even-degree exterior powers inside `ExteriorAlgebra R M`.
* `exteriorPower.mapOrderEmb`, `exteriorPower.complOrderEmb`, `exteriorPower.blockSubset`,
  `exteriorPower.blockBasis`, `exteriorPower.prefixFinset`, `exteriorPower.suffixOrderEmb`,
  `exteriorPower.revSubsetEquiv`, `exteriorPower.sign_of_mem_iff_lt`: subset combinatorics for
  blocks, complements, prefixes, and reversal.
* `exteriorPower.hyperpfaffianCoeff`, `RingHom.map_hyperpfaffianCoeff`,
  `exteriorPower.hyperpfaffian`, `exteriorPower.topIntegral_basis_mul_pow_of_compl`,
  `exteriorPower.factorial_mul_hyperpfaffian`,
  `exteriorPower.hyperpfaffian_eq_inv_factorial_mul_topIntegral`,
  `exteriorPower.hyperpfaffian_eq_rat_inv_factorial_mul_topIntegral`: integral hyperpfaffian,
  complementary top-integral projection, and factorial top-integral comparison.
* `exteriorPower.odd_one_vector_sq_eq_zero`,
  `exteriorPower.zero_degree_topIntegral_sq_not_even`: parity and positivity sharpness witnesses.

## References

* Christopher D. Sinclair, Jonathan M. Wells, *Hyperpfaffian Correlations for Beta-Ensembles:
  Beta an Even Square Integer*, arXiv:2509.05487 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Top-Degree Integration Bridges -/

namespace Module.Basis

section TopIntegralBridges

variable {R M κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype κ] [LinearOrder κ]

private theorem orderEmbOfFin_univ_val {n m : ℕ}
    (h : (Finset.univ : Finset (Fin n)).card = m) (i : Fin m) :
    ((Finset.univ : Finset (Fin n)).orderEmbOfFin h i : ℕ) = i.val := by
  have hmn : m = n := by simpa using h.symm
  have hemb : (Finset.univ : Finset (Fin n)).orderEmbOfFin h =
      OrderEmbedding.ofStrictMono (fun j : Fin m ↦ ⟨j.val, by omega⟩) (fun _ _ hj ↦ hj) :=
    (Finset.orderEmbOfFin_unique' h fun _ ↦ Finset.mem_univ _).symm
  rw [hemb]; rfl

/-- Over a nontrivial commutative ring, `b.topIntegral` sends `b.topVector` to `1`. -/
@[grind =]
theorem topIntegral_coe_topVector [Nontrivial R] (b : Module.Basis κ R M) :
    b.topIntegral (b.topVector : _root_.ExteriorAlgebra R M) = 1 := by
  rw [b.coe_topVector, b.topIntegral_basis_univ]

/-- On top-degree exterior elements `x : ⋀[R]^(Fintype.card κ) M`, `b.topIntegral` coincides with
the `Finset.univ`-coordinate in `b.exteriorPower (Fintype.card κ)`. -/
theorem topIntegral_coe_eq_repr_univ (b : Module.Basis κ R M) (x : ⋀[R]^(Fintype.card κ) M) :
    b.topIntegral (x : _root_.ExteriorAlgebra R M) =
      (b.exteriorPower (Fintype.card κ)).repr x ⟨Finset.univ, Finset.card_univ⟩ := by
  conv_lhs => rw [← (b.exteriorPower (Fintype.card κ)).sum_repr x]
  rw [Submodule.coe_sum, map_sum,
    Finset.sum_eq_single (⟨Finset.univ, Finset.card_univ⟩ : Set.powersetCard κ (Fintype.card κ))]
  · rw [SetLike.val_smul, map_smul, ← _root_.ExteriorAlgebra.basis_eq_coe_basis,
      b.topIntegral_basis_univ, smul_eq_mul, mul_one]
  · intro s _ hs
    rw [SetLike.val_smul, map_smul, ← _root_.ExteriorAlgebra.basis_eq_coe_basis,
      b.topIntegral_basis_of_ne (fun h ↦ hs (Subtype.ext h)), smul_zero]
  · simp

/-- For an empty index type `κ`, `b.topIntegral 1 = 1`. -/
@[simp, grind =]
theorem topIntegral_one_of_isEmpty [IsEmpty κ] (b : Module.Basis κ R M) :
    b.topIntegral 1 = 1 := by
  have h1 : (1 : _root_.ExteriorAlgebra R M) = b.ExteriorAlgebra Finset.univ := by
    rw [Finset.univ_eq_empty,
      _root_.ExteriorAlgebra.basis_apply_ofCard (n := 0) b Finset.card_empty]
    simp [_root_.ExteriorAlgebra.ιMulti_family]
  rw [h1, b.topIntegral_basis_univ]

/-- For a `Fin n`-indexed basis `b` and `v : Fin n → M`,
`b.topIntegral (ιMulti R n v) = b.det v` on `⋀[R]^n M`. -/
theorem topIntegral_coe_ιMulti {n : ℕ} (b : Module.Basis (Fin n) R M) (v : Fin n → M) :
    b.topIntegral (_root_.exteriorPower.ιMulti R n v : _root_.ExteriorAlgebra R M) = b.det v := by
  rw [b.exteriorPower_ιMulti_eq_det_smul v, SetLike.val_smul, map_smul, smul_eq_mul]
  let u : Set.powersetCard (Fin n) n := ⟨Finset.univ, by simp⟩
  have huniv : (_root_.exteriorPower.ιMulti R n ⇑b : _root_.ExteriorAlgebra R M) =
      b.ExteriorAlgebra Finset.univ := by
    change (_root_.exteriorPower.ιMulti R n ⇑b : _root_.ExteriorAlgebra R M) =
      b.ExteriorAlgebra u.val
    rw [_root_.ExteriorAlgebra.basis_eq_coe_basis b u, _root_.exteriorPower.basis_apply,
      _root_.exteriorPower.ιMulti_family]
    congr 2; funext i
    exact congrArg b (Fin.ext (orderEmbOfFin_univ_val u.prop i).symm)
  rw [huniv, b.topIntegral_basis_univ, mul_one]

/-- For a `Fin n`-indexed basis `b` and `v : Fin n → M`,
`b.topIntegral (ExteriorAlgebra.ιMulti R n v) = b.det v`. -/
@[simp, grind =]
theorem topIntegral_ιMulti {n : ℕ} (b : Module.Basis (Fin n) R M) (v : Fin n → M) :
    b.topIntegral (_root_.ExteriorAlgebra.ιMulti R n v) = b.det v := by
  rw [← _root_.exteriorPower.ιMulti_apply_coe, b.topIntegral_coe_ιMulti]

/-- For a `Fin n`-indexed basis `b`, `b.topIntegral` on `⋀[R]^n M` agrees with
`b.exteriorPowerTopEquiv`. -/
theorem topIntegral_coe_eq_exteriorPowerTopEquiv {n : ℕ} (b : Module.Basis (Fin n) R M)
    (x : ⋀[R]^n M) :
    b.topIntegral (x : _root_.ExteriorAlgebra R M) = b.exteriorPowerTopEquiv x := by
  obtain ⟨r, rfl⟩ := b.exists_smul_ιMulti_eq x
  rw [SetLike.val_smul, map_smul, map_smul, b.topIntegral_coe_ιMulti,
    b.exteriorPowerTopEquiv_apply_ιMulti]

end TopIntegralBridges

end Module.Basis

/-! ### 2. Even-Degree Centrality and Ordered Subset Combinatorics -/

namespace exteriorPower

section EvenCentrality

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Every element of an even-degree exterior power `⋀[R]^L M` commutes with every element of
`ExteriorAlgebra R M`. -/
theorem commute_coe_of_even {L : ℕ} (hL : Even L) (ω : ⋀[R]^L M) (x : ExteriorAlgebra R M) :
    Commute (ω : ExteriorAlgebra R M) x := by
  have hgen : ∀ (v : Fin L → M) (y : ExteriorAlgebra R M),
      Commute (ExteriorAlgebra.ιMulti R L v) y := by
    intro v y
    induction y using ExteriorAlgebra.induction with
    | algebraMap r => exact (Algebra.commutes r _).symm
    | ι m =>
      change ExteriorAlgebra.ιMulti R L v * ExteriorAlgebra.ι R m =
        ExteriorAlgebra.ι R m * ExteriorAlgebra.ιMulti R L v
      have h1 : ExteriorAlgebra.ι R m = ExteriorAlgebra.ιMulti R 1 ![m] := by
        simp [ExteriorAlgebra.ιMulti_apply]
      rw [h1, TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul]
      obtain ⟨k, rfl⟩ := hL
      rw [(show Even (1 * (k + k)) from ⟨k, by ring⟩).neg_one_pow, one_smul]
    | add _ _ ih₁ ih₂ => exact ih₁.add_right ih₂
    | mul _ _ ih₁ ih₂ => exact ih₁.mul_right ih₂
  have hmem : ω ∈ Submodule.span R (Set.range (ιMulti R L)) := by rw [ιMulti_span]; trivial
  induction hmem using Submodule.span_induction with
  | mem _ hy => obtain ⟨v, rfl⟩ := hy; simpa [ιMulti_apply_coe] using hgen v x
  | zero => exact Commute.zero_left x
  | add _ _ _ _ ih₁ ih₂ => exact ih₁.add_left ih₂
  | smul r _ _ ih => exact ih.smul_left r

/-- Every element of an even-degree exterior power `⋀[R]^L M` lies in the center of
`ExteriorAlgebra R M`. -/
theorem coe_mem_center_of_even {L : ℕ} (hL : Even L) (ω : ⋀[R]^L M) :
    (ω : ExteriorAlgebra R M) ∈ Subalgebra.center R (ExteriorAlgebra R M) :=
  Subalgebra.mem_center_iff.mpr fun y ↦ (commute_coe_of_even hL ω y).symm

end EvenCentrality

section SubsetCombinatorics

/-- Push forward a fixed-cardinality subset along an order embedding `e : α ↪o β`. -/
def mapOrderEmb {α β : Type*} [LinearOrder α] [LinearOrder β] {k : ℕ}
    (e : α ↪o β) (s : Set.powersetCard α k) : Set.powersetCard β k :=
  ⟨s.val.map e.toEmbedding, by rw [Set.powersetCard.mem_iff, Finset.card_map, s.prop]⟩

/-- Underlying `Finset` of `exteriorPower.mapOrderEmb e s`. -/
@[simp, grind =]
theorem coe_mapOrderEmb {α β : Type*} [LinearOrder α] [LinearOrder β] {k : ℕ}
    (e : α ↪o β) (s : Set.powersetCard α k) :
    (mapOrderEmb e s : Finset β) = s.val.map e.toEmbedding := by rfl

/-- Membership characterization for `exteriorPower.mapOrderEmb`. -/
@[simp, grind =]
theorem mem_mapOrderEmb {α β : Type*} [LinearOrder α] [LinearOrder β] {k : ℕ}
    (e : α ↪o β) (s : Set.powersetCard α k) (b : β) :
    b ∈ mapOrderEmb e s ↔ ∃ a ∈ s, e a = b := by
  change b ∈ s.val.map e.toEmbedding ↔ ∃ a ∈ s.val, e a = b; simp

/-- The increasing enumeration of `mapOrderEmb e s` composes `e` with that of `s`. -/
@[simp, grind =]
theorem ofFinEmbEquiv_symm_mapOrderEmb {α β : Type*} [LinearOrder α] [LinearOrder β] {k : ℕ}
    (e : α ↪o β) (s : Set.powersetCard α k) :
    Set.powersetCard.ofFinEmbEquiv.symm (mapOrderEmb e s) =
      (Set.powersetCard.ofFinEmbEquiv.symm s).trans e := by
  apply Set.powersetCard.ofFinEmbEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext; ext b
  simp only [coe_mapOrderEmb, Finset.mem_map, RelEmbedding.coe_toEmbedding,
    Set.powersetCard.ofFinEmbEquiv_apply, Set.powersetCard.val_ofFinEmb, Finset.mem_univ,
    true_and, RelEmbedding.coe_trans]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s a).mpr ha
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Set.powersetCard.ofFinEmbEquiv.symm s i,
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨i, rfl⟩, rfl⟩

/-- `mapOrderEmb` is injective on `Set.powersetCard α k`. -/
theorem mapOrderEmb_injective {α β : Type*} [LinearOrder α] [LinearOrder β] {k : ℕ}
    (e : α ↪o β) : Function.Injective (mapOrderEmb (k := k) e) := fun _ _ h ↦
  Subtype.ext (Finset.map_injective e.toEmbedding (congrArg Subtype.val h))

/-- The strictly increasing enumeration `Fin (L * m) ↪o Fin (L * (m + 1))` of the complement of
`s : Set.powersetCard (Fin (L * (m + 1))) L`. -/
noncomputable def complOrderEmb (L m : ℕ) (s : Set.powersetCard (Fin (L * (m + 1))) L) :
    Fin (L * m) ↪o Fin (L * (m + 1)) :=
  Set.powersetCard.ofFinEmbEquiv.symm
    (Set.powersetCard.compl (Fintype.card_fin (L * (m + 1))).symm s)

/-- Definitional unfolding of `exteriorPower.complOrderEmb`. -/
theorem complOrderEmb_def (L m : ℕ) (s : Set.powersetCard (Fin (L * (m + 1))) L) :
    complOrderEmb L m s =
      Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.compl (Fintype.card_fin (L * (m + 1))).symm s) := by rfl

/-- An index lies in the range of `complOrderEmb L m s` iff it does not belong to `s`. -/
theorem mem_range_complOrderEmb_iff (L m : ℕ) (s : Set.powersetCard (Fin (L * (m + 1))) L)
    (i : Fin (L * (m + 1))) :
    i ∈ Set.range (complOrderEmb L m s) ↔ i ∉ s := by
  rw [complOrderEmb_def, Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem,
    Set.powersetCard.mem_compl]

private def blockOrderEmb (L m : ℕ) (r : Fin m) : Fin L ↪o Fin (L * m) :=
  OrderEmbedding.ofStrictMono
    (fun j ↦ ⟨L * r.val + j.val, calc
      L * r.val + j.val < L * r.val + L := Nat.add_lt_add_left j.isLt _
      _ = L * (r.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ L * m := Nat.mul_le_mul_left L (Nat.succ_le_of_lt r.isLt)⟩)
    (fun _ _ h ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h (L * r.val)))

/-- The `r`-th contiguous `L`-element block `{L * r, …, L * r + L - 1}` inside `Fin (L * m)`. -/
noncomputable def blockSubset (L m : ℕ) (r : Fin m) : Set.powersetCard (Fin (L * m)) L :=
  Set.powersetCard.ofFinEmbEquiv (blockOrderEmb L m r)

/-- Membership criterion for `exteriorPower.blockSubset L m r`. -/
theorem mem_blockSubset_iff (L m : ℕ) (r : Fin m) (i : Fin (L * m)) :
    i ∈ blockSubset L m r ↔ L * r.val ≤ i.val ∧ i.val < L * (r.val + 1) := by
  rw [blockSubset, Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨Nat.le_add_right _ _, by
      rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_lt_add_left j.isLt _⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨i.val - L * r.val, by rw [Nat.mul_add, Nat.mul_one] at hhi; omega⟩, Fin.ext ?_⟩
    change L * r.val + (i.val - L * r.val) = i.val; omega

/-- The `r`-th contiguous block basis `L`-vector `b_{L*r} ∧ ⋯ ∧ b_{L*r + L - 1}` in `⋀[R]^L M`. -/
noncomputable def blockBasis {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (L m : ℕ) (b : Module.Basis (Fin (L * m)) R M) (r : Fin m) : ⋀[R]^L M :=
  b.exteriorPower L (blockSubset L m r)

/-- Definitional unfolding of `exteriorPower.blockBasis`. -/
theorem blockBasis_def {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (L m : ℕ) (b : Module.Basis (Fin (L * m)) R M) (r : Fin m) :
    blockBasis L m b r = b.exteriorPower L (blockSubset L m r) := by rfl

/-- Distinct block indices yield distinct `blockSubset`s whenever `0 < L`. -/
theorem blockSubset_injective {L : ℕ} (hL0 : 0 < L) (m : ℕ) :
    Function.Injective (blockSubset L m) := by
  intro r₁ r₂ h
  have h0 : blockOrderEmb L m r₁ ⟨0, hL0⟩ ∈ blockSubset L m r₁ := by
    rw [blockSubset, Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range]; exact ⟨⟨0, hL0⟩, rfl⟩
  rw [h, mem_blockSubset_iff] at h0
  change L * r₂.val ≤ L * r₁.val + 0 ∧ L * r₁.val + 0 < L * (r₂.val + 1) at h0
  have h1 := Nat.le_of_mul_le_mul_left (by omega : L * r₂.val ≤ L * r₁.val) hL0
  have h2 := Nat.lt_of_mul_lt_mul_left (by omega : L * r₁.val < L * (r₂.val + 1))
  exact Fin.ext (by omega)

/-- The prefix index set `{i : Fin (L * (m₁ + m₂)) | i < L * m₁}` of cardinality `L * m₁`. -/
def prefixFinset (L m₁ m₂ : ℕ) : Finset (Fin (L * (m₁ + m₂))) :=
  Finset.univ.filter fun i ↦ (i : ℕ) < L * m₁

/-- Membership characterization for `exteriorPower.prefixFinset`. -/
@[simp, grind =]
theorem mem_prefixFinset_iff (L m₁ m₂ : ℕ) (i : Fin (L * (m₁ + m₂))) :
    i ∈ prefixFinset L m₁ m₂ ↔ (i : ℕ) < L * m₁ := by simp [prefixFinset]

/-- The suffix order embedding `Fin (L * m₂) ↪o Fin (L * (m₁ + m₂))` shifting by `L * m₁`. -/
def suffixOrderEmb (L m₁ m₂ : ℕ) : Fin (L * m₂) ↪o Fin (L * (m₁ + m₂)) :=
  OrderEmbedding.ofStrictMono
    (fun k ↦ ⟨L * m₁ + k.val, by rw [Nat.mul_add]; exact Nat.add_lt_add_left k.isLt (L * m₁)⟩)
    (fun _ _ h ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h (L * m₁)))

/-- Definitional value of `exteriorPower.suffixOrderEmb` on `k : Fin (L * m₂)`. -/
@[simp, grind =]
theorem val_suffixOrderEmb (L m₁ m₂ : ℕ) (k : Fin (L * m₂)) :
    (suffixOrderEmb L m₁ m₂ k : ℕ) = L * m₁ + k.val := by rfl

/-- An index lies in the range of `suffixOrderEmb L m₁ m₂` iff it is at least `L * m₁`. -/
theorem mem_range_suffixOrderEmb_iff (L m₁ m₂ : ℕ) (i : Fin (L * (m₁ + m₂))) :
    i ∈ Set.range (suffixOrderEmb L m₁ m₂) ↔ L * m₁ ≤ (i : ℕ) := by
  constructor
  · rintro ⟨k, rfl⟩; exact Nat.le_add_right _ _
  · intro hi
    have hlt : i.val < L * m₁ + L * m₂ := by simpa [Nat.mul_add] using i.isLt
    exact ⟨⟨i.val - L * m₁, by omega⟩, Fin.ext (by simp only [val_suffixOrderEmb]; omega)⟩

/-- Index-reversal involution on `L`-element subsets of `Fin N`, sending `s ↦ s.map Fin.revPerm`. -/
def revSubsetEquiv (N L : ℕ) : Set.powersetCard (Fin N) L ≃ Set.powersetCard (Fin N) L where
  toFun s := ⟨s.val.map Fin.revPerm.toEmbedding, by
    rw [Set.powersetCard.mem_iff, Finset.card_map, s.prop]⟩
  invFun s := ⟨s.val.map Fin.revPerm.toEmbedding, by
    rw [Set.powersetCard.mem_iff, Finset.card_map, s.prop]⟩
  left_inv s := Subtype.ext (by ext i; simp [Fin.revPerm])
  right_inv s := Subtype.ext (by ext i; simp [Fin.revPerm])

/-- Underlying `Finset` of `exteriorPower.revSubsetEquiv N L s`. -/
@[simp, grind =]
theorem coe_revSubsetEquiv (N L : ℕ) (s : Set.powersetCard (Fin N) L) :
    (revSubsetEquiv N L s : Finset (Fin N)) = s.val.map Fin.revPerm.toEmbedding := by rfl

/-- `revSubsetEquiv N L` is its own inverse. -/
@[simp, grind =]
theorem revSubsetEquiv_symm (N L : ℕ) : (revSubsetEquiv N L).symm = revSubsetEquiv N L := by rfl

/-- Involution property of `exteriorPower.revSubsetEquiv`. -/
@[simp, grind =]
theorem revSubsetEquiv_revSubsetEquiv (N L : ℕ) (s : Set.powersetCard (Fin N) L) :
    revSubsetEquiv N L (revSubsetEquiv N L s) = s := (revSubsetEquiv N L).left_inv s

private theorem orderEmbOfFin_univ_eq {n m : ℕ}
    (h : (Finset.univ : Finset (Fin n)).card = m) (i : Fin m) :
    ((Finset.univ : Finset (Fin n)).orderEmbOfFin h i : ℕ) = i.val := by
  have hmn : m = n := by simpa using h.symm
  have hemb : (Finset.univ : Finset (Fin n)).orderEmbOfFin h =
      OrderEmbedding.ofStrictMono (fun j : Fin m ↦ ⟨j.val, by omega⟩) (fun _ _ hj ↦ hj) :=
    (Finset.orderEmbOfFin_unique' h fun _ ↦ Finset.mem_univ _).symm
  rw [hemb]; rfl

/-- Any `k`-element subset `P` of `Fin n` (with `k + l = n`) consisting of the initial `k` indices
`{i : Fin n | (i : ℕ) < k}` has shuffle sign `Set.powersetCard.sign P = 1`. -/
theorem sign_of_mem_iff_lt {k l n : ℕ} (hkl : k + l = n)
    (P : Set.powersetCard (Fin n) k) (hP : ∀ i : Fin n, i ∈ P ↔ (i : ℕ) < k) :
    Set.powersetCard.sign P = 1 := by
  let Q : Set.powersetCard (Fin n) l :=
    Set.powersetCard.compl (by rw [Nat.add_comm, hkl, Fintype.card_fin]) P
  have hdisj : Disjoint P.val Q.val := by
    rw [Set.powersetCard.disjoint_iff_eq_compl (by rw [hkl, Fintype.card_fin])]
    ext i; simp [Q]
  rw [Set.powersetCard.sign_eq_permOfDisjoint_sign (by rw [hkl, Fintype.card_fin]) P Q hdisj]
  have hperm : Set.powersetCard.permOfDisjoint hdisj = 1 := by
    ext j
    have hj := congrArg Fin.val (Set.powersetCard.orderEmbOfFin_permOfDisjoint P Q hdisj j)
    have hdu : (Set.powersetCard.disjUnion hdisj).val = Finset.univ := by
      ext i
      simp only [Set.powersetCard.coe_disjUnion, Finset.mem_disjUnion, Finset.mem_univ, iff_true]
      exact (em (i ∈ P.val)).imp id fun hi ↦ by simpa [Q] using hi
    have hP_emb : P.val.orderEmbOfFin P.prop =
        OrderEmbedding.ofStrictMono (fun a : Fin k ↦ (⟨a.val, by omega⟩ : Fin n))
          (fun _ _ h ↦ h) :=
      (Finset.orderEmbOfFin_unique' P.prop fun a ↦ (hP ⟨a.val, by omega⟩).mpr a.isLt).symm
    have hQ_emb : Q.val.orderEmbOfFin Q.prop =
        OrderEmbedding.ofStrictMono (fun a : Fin l ↦ (⟨k + a.val, by omega⟩ : Fin n))
          (fun _ _ h ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h k)) := by
      symm
      refine Finset.orderEmbOfFin_unique' Q.prop fun a ↦ ?_
      change (⟨k + a.val, by omega⟩ : Fin n) ∈ Q
      rw [Set.powersetCard.mem_compl, hP]; simp
    have hLHS : ((Set.powersetCard.disjUnion hdisj).val.orderEmbOfFin
          (Set.powersetCard.disjUnion hdisj).prop
          (Set.powersetCard.permOfDisjoint hdisj j) : ℕ) =
          (Set.powersetCard.permOfDisjoint hdisj j : ℕ) := by
      have : ∀ (S : Finset (Fin n)) (_ : S = Finset.univ) (hc : S.card = k + l),
          (S.orderEmbOfFin hc (Set.powersetCard.permOfDisjoint hdisj j) : ℕ) =
            (Set.powersetCard.permOfDisjoint hdisj j : ℕ) := by
        rintro S rfl hc; exact orderEmbOfFin_univ_eq hc _
      exact this _ hdu _
    have hRHS : (Sum.elim (⇑(P.val.orderEmbOfFin P.prop)) (⇑(Q.val.orderEmbOfFin Q.prop))
          (finSumFinEquiv.symm j) : Fin n).val = j.val := by
      rw [hP_emb, hQ_emb]
      rcases h : finSumFinEquiv.symm j with a | b
      · have hj' : (j : ℕ) = a.val :=
          by simpa using congrArg Fin.val ((Equiv.symm_apply_eq _).mp h)
        rw [hj']; rfl
      · have hj' : (j : ℕ) = k + b.val :=
          by simpa using congrArg Fin.val ((Equiv.symm_apply_eq _).mp h)
        rw [hj']; rfl
    rw [hLHS, hRHS] at hj; exact hj
  rw [hperm, Equiv.Perm.sign_one]

end SubsetCombinatorics

/-! ### 3. Integral Hyperpfaffian Definition and Factorial Identity -/

section HyperpfaffianCore

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The characteristic-free recursive **coordinate hyperpfaffian** of degree `L` on `m` blocks for
a coefficient function `c : Set.powersetCard (Fin (L * m)) L → R`. -/
noncomputable def hyperpfaffianCoeff (L : ℕ) :
    (m : ℕ) → (Set.powersetCard (Fin (L * m)) L → R) → R
  | 0, _ => 1
  | m + 1, c =>
    if hL0 : 0 < L then
      ∑ s : Set.powersetCard (Fin (L * (m + 1))) L,
        if (⟨0, Nat.mul_pos hL0 (Nat.succ_pos m)⟩ : Fin (L * (m + 1))) ∈ s.val then
          (Set.powersetCard.sign s : ℤ) •
            (c s * hyperpfaffianCoeff L m (fun u ↦ c (mapOrderEmb (complOrderEmb L m s) u)))
        else 0
    else 0

/-- For `m = 0` blocks, `hyperpfaffianCoeff L 0 c = 1`. -/
@[simp, grind =]
theorem hyperpfaffianCoeff_zero (L : ℕ) (c : Set.powersetCard (Fin (L * 0)) L → R) :
    hyperpfaffianCoeff L 0 c = 1 := by rfl

/-- Recursive unfolding of `hyperpfaffianCoeff` for `m + 1` blocks. -/
theorem hyperpfaffianCoeff_succ (L m : ℕ) (c : Set.powersetCard (Fin (L * (m + 1))) L → R) :
    hyperpfaffianCoeff L (m + 1) c =
      if hL0 : 0 < L then
        ∑ s : Set.powersetCard (Fin (L * (m + 1))) L,
          if (⟨0, Nat.mul_pos hL0 (Nat.succ_pos m)⟩ : Fin (L * (m + 1))) ∈ s.val then
            (Set.powersetCard.sign s : ℤ) •
              (c s * hyperpfaffianCoeff L m (fun u ↦ c (mapOrderEmb (complOrderEmb L m s) u)))
          else 0
      else 0 := by rfl

/-- Recursive unfolding of `hyperpfaffianCoeff` for `m + 1` blocks when `0 < L`. -/
theorem hyperpfaffianCoeff_succ_of_pos {L : ℕ} (hL0 : 0 < L) (m : ℕ)
    (c : Set.powersetCard (Fin (L * (m + 1))) L → R) :
    hyperpfaffianCoeff L (m + 1) c =
      ∑ s : Set.powersetCard (Fin (L * (m + 1))) L,
        if (⟨0, Nat.mul_pos hL0 (Nat.succ_pos m)⟩ : Fin (L * (m + 1))) ∈ s.val then
          (Set.powersetCard.sign s : ℤ) •
            (c s * hyperpfaffianCoeff L m (fun u ↦ c (mapOrderEmb (complOrderEmb L m s) u)))
        else 0 := by
  rw [hyperpfaffianCoeff_succ, dite_eq_left hL0]

/-- When `L = 0` and `m ≥ 1`, `hyperpfaffianCoeff 0 (m + 1) c = 0`. -/
@[simp, grind =]
theorem hyperpfaffianCoeff_zero_deg_succ (m : ℕ)
    (c : Set.powersetCard (Fin (0 * (m + 1))) 0 → R) :
    hyperpfaffianCoeff 0 (m + 1) c = 0 := by
  rw [hyperpfaffianCoeff_succ]; simp

/-- Scalar homogeneity of `hyperpfaffianCoeff`. -/
@[simp]
theorem hyperpfaffianCoeff_smul (L : ℕ) :
    ∀ (m : ℕ) (a : R) (c : Set.powersetCard (Fin (L * m)) L → R),
      hyperpfaffianCoeff L m (fun s ↦ a * c s) = a ^ m * hyperpfaffianCoeff L m c
  | 0, _, _ => by simp
  | m + 1, a, c => by
    by_cases hL0 : 0 < L
    · rw [hyperpfaffianCoeff_succ_of_pos hL0, hyperpfaffianCoeff_succ_of_pos hL0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs
      · rw [hyperpfaffianCoeff_smul L m a, zsmul_eq_mul, zsmul_eq_mul, pow_succ]; ring
      · rw [mul_zero]
    · simp [hyperpfaffianCoeff_succ, hL0]

/-- The **characteristic-free hyperpfaffian** `exteriorPower.hyperpfaffian L m b ω : R` of an
`L`-vector `ω : ⋀[R]^L M` relative to an ordered basis `b : Module.Basis (Fin (L * m)) R M`. -/
noncomputable def hyperpfaffian (L m : ℕ) (b : Module.Basis (Fin (L * m)) R M)
    (ω : ⋀[R]^L M) : R :=
  hyperpfaffianCoeff L m (fun s ↦ (b.exteriorPower L).repr ω s)

/-- Definitional unfolding of `exteriorPower.hyperpfaffian` via `hyperpfaffianCoeff`. -/
theorem hyperpfaffian_def (L m : ℕ) (b : Module.Basis (Fin (L * m)) R M) (ω : ⋀[R]^L M) :
    hyperpfaffian L m b ω =
      hyperpfaffianCoeff L m (fun s ↦ (b.exteriorPower L).repr ω s) := by rfl

/-- For `m = 0` blocks, the hyperpfaffian is `1`. -/
@[simp, grind =]
theorem hyperpfaffian_zero_blocks (L : ℕ) (b : Module.Basis (Fin (L * 0)) R M) (ω : ⋀[R]^L M) :
    hyperpfaffian L 0 b ω = 1 := by rfl

/-- For `m + 1` blocks, the hyperpfaffian of `0 : ⋀[R]^L M` vanishes. -/
@[simp, grind =]
theorem hyperpfaffian_zero_succ (L m : ℕ) (b : Module.Basis (Fin (L * (m + 1))) R M) :
    hyperpfaffian L (m + 1) b 0 = 0 := by
  rw [hyperpfaffian_def, hyperpfaffianCoeff_succ]
  split_ifs with hL0
  · refine Finset.sum_eq_zero fun s _ ↦ by split_ifs <;> simp
  · rfl

/-- For `1 ≤ m`, the hyperpfaffian of `0 : ⋀[R]^L M` vanishes. -/
theorem hyperpfaffian_zero_of_pos {L m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin (L * m)) R M) :
    hyperpfaffian L m b 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact hyperpfaffian_zero_succ L k b

/-- Scalar homogeneity of `exteriorPower.hyperpfaffian`. -/
@[simp, grind =]
theorem hyperpfaffian_smul (L m : ℕ) (b : Module.Basis (Fin (L * m)) R M)
    (c : R) (ω : ⋀[R]^L M) :
    hyperpfaffian L m b (c • ω) = c ^ m * hyperpfaffian L m b ω := by
  rw [hyperpfaffian_def, hyperpfaffian_def]
  have hfun : (fun s ↦ (b.exteriorPower L).repr (c • ω) s) =
      fun s ↦ c * (b.exteriorPower L).repr ω s := funext fun s ↦ by simp [smul_eq_mul]
  rw [hfun, hyperpfaffianCoeff_smul]

/-- For `m = 1` block and `0 < L`, `hyperpfaffian L 1 b ω` equals `b.topIntegral ω`. -/
theorem hyperpfaffian_one_block {L : ℕ} (hL0 : 0 < L)
    (b : Module.Basis (Fin (L * 1)) R M) (ω : ⋀[R]^L M) :
    hyperpfaffian L 1 b ω = b.topIntegral (ω : ExteriorAlgebra R M) := by
  rw [hyperpfaffian_def, hyperpfaffianCoeff_succ_of_pos hL0]
  let u : Set.powersetCard (Fin (L * 1)) L := ⟨Finset.univ, by simp⟩
  have huniq : ∀ s : Set.powersetCard (Fin (L * 1)) L, s = u := fun s ↦
    Subtype.ext (Finset.eq_univ_of_card s.val (by rw [s.prop]; simp))
  rw [Finset.sum_eq_single u (fun s _ hs ↦ absurd (huniq s) hs) (by simp)]
  have hmem : (⟨0, Nat.mul_pos hL0 (Nat.succ_pos 0)⟩ : Fin (L * 1)) ∈ u.val := Finset.mem_univ _
  have hsign : Set.powersetCard.sign u = 1 :=
    sign_of_mem_iff_lt (l := 0) (by omega) u fun i ↦ by
      simp [u, show i.val < L by simpa using i.isLt]
  rw [ite_eq_left hmem, hyperpfaffianCoeff_zero, mul_one, hsign,
    Units.val_one, one_zsmul]
  conv_rhs => rw [← (b.exteriorPower L).sum_repr ω]
  rw [Submodule.coe_sum, map_sum,
    Finset.sum_eq_single u (fun s _ hs ↦ absurd (huniq s) hs) (by simp)]
  have htop : b.topIntegral (b.ExteriorAlgebra u.val) = 1 := b.topIntegral_basis_univ
  rw [SetLike.val_smul, map_smul, ← ExteriorAlgebra.basis_eq_coe_basis b u, htop, smul_eq_mul]
  exact (mul_one _).symm

end HyperpfaffianCore

end exteriorPower

namespace RingHom

/-- **Base-change naturality of `exteriorPower.hyperpfaffianCoeff`.** Every ring homomorphism
`φ : R →+* S` between commutative rings commutes with `hyperpfaffianCoeff`. -/
theorem map_hyperpfaffianCoeff {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (L : ℕ) :
    ∀ (m : ℕ) (c : Set.powersetCard (Fin (L * m)) L → R),
      φ (exteriorPower.hyperpfaffianCoeff L m c) =
        exteriorPower.hyperpfaffianCoeff L m (φ ∘ c)
  | 0, _ => by simp
  | m + 1, c => by
    by_cases hL0 : 0 < L
    · rw [exteriorPower.hyperpfaffianCoeff_succ_of_pos hL0,
        exteriorPower.hyperpfaffianCoeff_succ_of_pos hL0, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs
      · rw [map_zsmul, map_mul, map_hyperpfaffianCoeff φ L m]; rfl
      · exact map_zero φ
    · simp [exteriorPower.hyperpfaffianCoeff_succ, hL0]

end RingHom

namespace exteriorPower

section ComplementaryProjectionAndFactorial

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

private theorem basis_repr_sum_smul {N ι : Type*} [AddCommGroup N] [Module R N] [Fintype ι]
    (B : Module.Basis ι R N) (f : ι → R) (s : ι) :
    B.repr (∑ t : ι, f t • B t) s = f s := by
  classical
  rw [← Module.Basis.coord_apply, map_sum, Finset.sum_eq_single s]
  · simp [Module.Basis.coord_apply]
  · intro t _ ht
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      ite_eq_right ht.symm, smul_zero]
  · simp

private theorem exteriorAlgebra_map_basis_of_orderEmb {k n : ℕ}
    (b : Module.Basis (Fin n) R M) (b' : Module.Basis (Fin k) R M')
    (e : Fin k ↪o Fin n) (ι : M' →ₗ[R] M) (hι : ∀ j : Fin k, ι (b' j) = b (e j))
    (T : Finset (Fin k)) :
    ExteriorAlgebra.map ι (b'.ExteriorAlgebra T) = b.ExteriorAlgebra (T.map e.toEmbedding) := by
  let t : Set.powersetCard (Fin k) T.card := ⟨T, rfl⟩
  let t' : Set.powersetCard (Fin n) T.card := mapOrderEmb e t
  change ExteriorAlgebra.map ι (b'.ExteriorAlgebra t.val) = b.ExteriorAlgebra t'.val
  rw [ExteriorAlgebra.basis_eq_coe_basis b' t, ← coe_map ι, ExteriorAlgebra.basis_eq_coe_basis b t']
  congr 1
  rw [basis_apply, basis_apply, ιMulti_family, ιMulti_family, map_apply_ιMulti,
    ofFinEmbEquiv_symm_mapOrderEmb]
  congr 1; funext j; exact hι _

private theorem topIntegral_map_of_lt {k n : ℕ} (hkn : k < n)
    (b : Module.Basis (Fin n) R M) (b' : Module.Basis (Fin k) R M')
    (e : Fin k ↪o Fin n) (ι : M' →ₗ[R] M) (hι : ∀ j : Fin k, ι (b' j) = b (e j))
    (x : ExteriorAlgebra R M') :
    b.topIntegral (ExteriorAlgebra.map ι x) = 0 := by
  let L₁ : ExteriorAlgebra R M' →ₗ[R] R := b.topIntegral ∘ₗ (ExteriorAlgebra.map ι).toLinearMap
  change L₁ x = (0 : ExteriorAlgebra R M' →ₗ[R] R) x
  refine LinearMap.congr_fun (b'.ExteriorAlgebra.ext fun T ↦ ?_) x
  simp only [L₁, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.zero_apply,
    exteriorAlgebra_map_basis_of_orderEmb b b' e ι hι T]
  refine b.topIntegral_basis_of_ne fun huniv ↦ ?_
  have hc := congrArg Finset.card huniv
  have hle : T.card ≤ k := by simpa using Finset.card_le_univ T
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
  omega

private theorem topIntegral_basis_mul_map_of_compl {k l n : ℕ} (hkl : k + l = n)
    (b : Module.Basis (Fin n) R M) (b' : Module.Basis (Fin l) R M')
    (S : Set.powersetCard (Fin n) k) (e : Fin l ↪o Fin n)
    (he : ∀ i : Fin n, i ∈ Set.range e ↔ i ∉ S)
    (ι : M' →ₗ[R] M) (hι : ∀ j : Fin l, ι (b' j) = b (e j))
    (x : ExteriorAlgebra R M') :
    b.topIntegral (b.ExteriorAlgebra S.val * ExteriorAlgebra.map ι x) =
      (Set.powersetCard.sign S : ℤ) • b'.topIntegral x := by
  let L₁ : ExteriorAlgebra R M' →ₗ[R] R :=
    b.topIntegral ∘ₗ LinearMap.mulLeft R (b.ExteriorAlgebra S.val) ∘ₗ
      (ExteriorAlgebra.map ι).toLinearMap
  let L₂ : ExteriorAlgebra R M' →ₗ[R] R := (Set.powersetCard.sign S : ℤ) • b'.topIntegral
  change L₁ x = L₂ x
  refine LinearMap.congr_fun (b'.ExteriorAlgebra.ext fun T ↦ ?_) x
  simp only [L₁, L₂, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
    LinearMap.smul_apply, exteriorAlgebra_map_basis_of_orderEmb b b' e ι hι T]
  let t : Set.powersetCard (Fin n) T.card := ⟨T.map e.toEmbedding, by simp⟩
  have hdisj : Disjoint S.val t.val := Finset.disjoint_left.mpr fun i hiS hit ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hit; exact (he (e j)).mp ⟨j, rfl⟩ hiS
  change b.topIntegral (b.ExteriorAlgebra S.val * b.ExteriorAlgebra t.val) = _
  rw [ExteriorAlgebra.basis_mul_of_disjoint b S t hdisj, Units.smul_def, map_zsmul]
  by_cases hT : T = Finset.univ
  · subst hT
    have hdu : ((Set.powersetCard.disjUnion hdisj : Set.powersetCard (Fin n) _) :
          Finset (Fin n)) = Finset.univ := by
      ext i
      simp only [Set.powersetCard.coe_disjUnion, Finset.mem_disjUnion, Finset.mem_univ, iff_true]
      by_cases hi : i ∈ S.val
      · exact Or.inl hi
      · right; obtain ⟨j, rfl⟩ := (he i).mpr hi
        exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hsign : (Set.powersetCard.permOfDisjoint hdisj).sign = Set.powersetCard.sign S :=
      (Set.powersetCard.sign_eq_permOfDisjoint_sign
        (by rw [Finset.card_univ, Fintype.card_fin, hkl, Fintype.card_fin]) S t hdisj).symm
    rw [hdu, b.topIntegral_basis_univ, b'.topIntegral_basis_univ, hsign]
  · have hlt : T.card < l := lt_of_le_of_ne (by simpa using Finset.card_le_univ T)
      fun h ↦ hT (Finset.eq_univ_of_card T (by simpa using h))
    have hne : ((Set.powersetCard.disjUnion hdisj : Set.powersetCard (Fin n) _) :
          Finset (Fin n)) ≠ Finset.univ := fun huniv ↦ by
      have hc := congrArg Finset.card huniv
      simp only [Set.powersetCard.card_eq, Finset.card_univ, Fintype.card_fin] at hc; omega
    rw [b.topIntegral_basis_of_ne hne, b'.topIntegral_basis_of_ne hT, smul_zero, smul_zero]

private theorem mul_add_pow_eq_of_mul_eq_zero {A : Type*} [Ring A]
    {a x y : A} (hax : Commute a x) (hay : a * y = 0) :
    ∀ k : ℕ, a * (x + y) ^ k = a * x ^ k
  | 0 => by simp
  | k + 1 => by
    calc a * (x + y) ^ (k + 1) = (a * (x + y)) * (x + y) ^ k := by rw [pow_succ', mul_assoc]
      _ = (a * x) * (x + y) ^ k := by rw [mul_add, hay, add_zero]
      _ = x * (a * (x + y) ^ k) := by rw [hax.eq, mul_assoc]
      _ = x * (a * x ^ k) := by rw [mul_add_pow_eq_of_mul_eq_zero hax hay k]
      _ = a * x ^ (k + 1) := by rw [← mul_assoc, ← hax.eq, mul_assoc, ← pow_succ']

/-- **Complementary subset projection identity for top-degree exterior integration.** Given
`k + l = n`, an even degree `L`, bases `b : Module.Basis (Fin n) R M` and
`b' : Module.Basis (Fin l) R M'`, a `k`-subset `S : Set.powersetCard (Fin n) k` with complement
enumeration `e : Fin l ↪o Fin n`, and a linear projection `π : M →ₗ[R] M'` annihilating `b '' S`
and mapping `b (e j)` to `b' j`, multiplying by `b.ExteriorAlgebra S.val` inside `b.topIntegral`
projects `(γ : ExteriorAlgebra R M) ^ m` to `(map L π γ : ExteriorAlgebra R M') ^ m` with sign
`Set.powersetCard.sign S`. -/
theorem topIntegral_basis_mul_pow_of_compl {k l n L m : ℕ} (hkl : k + l = n) (hL : Even L)
    (b : Module.Basis (Fin n) R M) (b' : Module.Basis (Fin l) R M')
    (S : Set.powersetCard (Fin n) k) (e : Fin l ↪o Fin n)
    (he : ∀ i : Fin n, i ∈ Set.range e ↔ i ∉ S)
    (π : M →ₗ[R] M') (hπ₀ : ∀ i ∈ S.val, π (b i) = 0) (hπ₁ : ∀ j : Fin l, π (b (e j)) = b' j)
    (γ : ⋀[R]^L M) :
    b.topIntegral (b.ExteriorAlgebra S.val * (γ : ExteriorAlgebra R M) ^ m) =
      (Set.powersetCard.sign S : ℤ) • b'.topIntegral ((map L π γ : ExteriorAlgebra R M') ^ m) := by
  classical
  let ι : M' →ₗ[R] M := b'.constr R (fun j ↦ b (e j))
  have hι : ∀ j : Fin l, ι (b' j) = b (e j) := fun j ↦ b'.constr_basis _ _ j
  let γ_good : ⋀[R]^L M := map L ι (map L π γ)
  let γ_bad : ⋀[R]^L M := γ - γ_good
  have hbad_mul : b.ExteriorAlgebra S.val * (γ_bad : ExteriorAlgebra R M) = 0 := by
    have hbad_eq : γ_bad = ∑ t : Set.powersetCard (Fin n) L,
        (b.exteriorPower L).repr γ t •
          (b.exteriorPower L t - map L ι (map L π (b.exteriorPower L t))) := by
      simp only [γ_bad, γ_good]
      conv_lhs => rw [← (b.exteriorPower L).sum_repr γ]
      rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, map_smul, smul_sub]
    rw [hbad_eq, Submodule.coe_sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [SetLike.val_smul, mul_smul_comm]
    by_cases hdisj : Disjoint S.val t.val
    · have hfix : map L ι (map L π (b.exteriorPower L t)) = b.exteriorPower L t := by
        rw [basis_apply, ιMulti_family, map_apply_ιMulti, map_apply_ιMulti]
        congr 1; funext j
        have hmem : Set.powersetCard.ofFinEmbEquiv.symm t j ∈ t.val :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨j, rfl⟩
        obtain ⟨r, hr⟩ := (he (Set.powersetCard.ofFinEmbEquiv.symm t j)).mpr
          (Finset.disjoint_right.mp hdisj hmem)
        change ι (π (b (Set.powersetCard.ofFinEmbEquiv.symm t j))) =
          b (Set.powersetCard.ofFinEmbEquiv.symm t j)
        rw [← hr, hπ₁ r, hι r]
      rw [hfix, sub_self, ZeroMemClass.coe_zero, mul_zero, smul_zero]
    · obtain ⟨x, hxS, hxt⟩ := Finset.not_disjoint_iff.mp hdisj
      obtain ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t x).mpr hxt
      have hkill : map L π (b.exteriorPower L t) = 0 := by
        rw [basis_apply, ιMulti_family, map_apply_ιMulti]
        refine (ιMulti R L).map_coord_zero j ?_
        simp only [Function.comp_apply, hj]; exact hπ₀ x hxS
      rw [hkill, map_zero, sub_zero, ← ExteriorAlgebra.basis_eq_coe_basis b t,
        ExteriorAlgebra.basis_mul_of_not_disjoint b S t hdisj, smul_zero]
  have hcomm : Commute (b.ExteriorAlgebra S.val) (γ_good : ExteriorAlgebra R M) :=
    (commute_coe_of_even hL γ_good (b.ExteriorAlgebra S.val)).symm
  have hγ_eq : (γ : ExteriorAlgebra R M) =
      (γ_good : ExteriorAlgebra R M) + (γ_bad : ExteriorAlgebra R M) := by simp [γ_bad]
  rw [hγ_eq, mul_add_pow_eq_of_mul_eq_zero hcomm hbad_mul m,
    show (γ_good : ExteriorAlgebra R M) =
      ExteriorAlgebra.map ι ((map L π γ : ⋀[R]^L M') : ExteriorAlgebra R M') from coe_map ι _,
    ← map_pow]
  exact topIntegral_basis_mul_map_of_compl hkl b b' S e he ι hι _

private theorem repr_map_compl_proj {k l n L : ℕ}
    (b : Module.Basis (Fin n) R M) (b' : Module.Basis (Fin l) R M')
    (S : Set.powersetCard (Fin n) k) (e : Fin l ↪o Fin n)
    (he : ∀ i : Fin n, i ∈ Set.range e ↔ i ∉ S)
    (π : M →ₗ[R] M') (hπ₀ : ∀ i ∈ S.val, π (b i) = 0) (hπ₁ : ∀ j : Fin l, π (b (e j)) = b' j)
    (γ : ⋀[R]^L M) (u : Set.powersetCard (Fin l) L) :
    (b'.exteriorPower L).repr (map L π γ) u = (b.exteriorPower L).repr γ (mapOrderEmb e u) := by
  conv_lhs => rw [← (b.exteriorPower L).sum_repr γ]
  rw [← Module.Basis.coord_apply, map_sum, map_sum, Finset.sum_eq_single (mapOrderEmb e u)]
  · have hmap_u : map L π (b.exteriorPower L (mapOrderEmb e u)) = b'.exteriorPower L u := by
      rw [basis_apply, basis_apply, ιMulti_family, ιMulti_family, map_apply_ιMulti,
        ofFinEmbEquiv_symm_mapOrderEmb]
      congr 1; funext j; exact hπ₁ _
    rw [map_smul, map_smul, hmap_u, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro t _ ht
    by_cases hdisj : Disjoint S.val t.val
    · have hex : ∃ u' : Set.powersetCard (Fin l) L, mapOrderEmb e u' = t := by
        let S' : Finset (Fin l) :=
          t.val.preimage e.toEmbedding (Set.injOn_of_injective e.injective)
        have hmap' : S'.map e.toEmbedding = t.val := by
          ext x; simp only [S', Finset.mem_map, Finset.mem_preimage, RelEmbedding.coe_toEmbedding]
          exact ⟨fun ⟨j, hj, hje⟩ ↦ hje ▸ hj, fun hx ↦ by
            obtain ⟨j, rfl⟩ := (he x).mpr (Finset.disjoint_right.mp hdisj hx); exact ⟨j, hx, rfl⟩⟩
        exact ⟨⟨S', by
            rw [Set.powersetCard.mem_iff, ← Finset.card_map e.toEmbedding, hmap', t.prop]⟩,
          Subtype.ext hmap'⟩
      obtain ⟨u', rfl⟩ := hex
      have hu' : u' ≠ u := fun h ↦ ht (congrArg _ h)
      have hmap_u' : map L π (b.exteriorPower L (mapOrderEmb e u')) = b'.exteriorPower L u' := by
        rw [basis_apply, basis_apply, ιMulti_family, ιMulti_family, map_apply_ιMulti,
          ofFinEmbEquiv_symm_mapOrderEmb]
        congr 1; funext j; exact hπ₁ _
      rw [map_smul, map_smul, hmap_u', Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, ite_eq_right hu'.symm, smul_zero]
    · obtain ⟨x, hxS, hxt⟩ := Finset.not_disjoint_iff.mp hdisj
      obtain ⟨j, hj⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t x).mpr hxt
      have hkill : map L π (b.exteriorPower L t) = 0 := by
        rw [basis_apply, ιMulti_family, map_apply_ιMulti]
        refine (ιMulti R L).map_coord_zero j ?_
        simp only [Function.comp_apply, hj]; exact hπ₀ x hxS
      rw [map_smul, hkill, smul_zero, map_zero]
  · simp

private theorem topIntegral_map_basis_equiv {n : ℕ}
    (b : Module.Basis (Fin n) R M) (b' : Module.Basis (Fin n) R M')
    (e : M ≃ₗ[R] M') (he : ∀ i, e (b i) = b' i) (x : ExteriorAlgebra R M) :
    b'.topIntegral (ExteriorAlgebra.map e.toLinearMap x) = b.topIntegral x := by
  let L₁ : ExteriorAlgebra R M →ₗ[R] R :=
    b'.topIntegral ∘ₗ (ExteriorAlgebra.map e.toLinearMap).toLinearMap
  change L₁ x = b.topIntegral x
  refine LinearMap.congr_fun (b.ExteriorAlgebra.ext fun S ↦ ?_) x
  simp only [L₁, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  have hS : ExteriorAlgebra.map e.toLinearMap (b.ExteriorAlgebra S) = b'.ExteriorAlgebra S := by
    have h := exteriorAlgebra_map_basis_of_orderEmb b' b (OrderIso.refl (Fin n)).toOrderEmbedding
      e.toLinearMap he S
    have hmap : S.map (OrderIso.refl (Fin n)).toOrderEmbedding.toEmbedding = S := by ext y; simp
    rwa [hmap] at h
  rw [hS, b.topIntegral_basis, b'.topIntegral_basis]

private theorem factorial_mul_hyperpfaffian_pi {L : ℕ} (hL : Even L) (hL0 : 0 < L) :
    ∀ {m : ℕ} (ω : ⋀[R]^L (Fin (L * m) → R)),
      (m.factorial : R) * hyperpfaffian L m (Pi.basisFun R (Fin (L * m))) ω =
        (Pi.basisFun R (Fin (L * m))).topIntegral ((ω : ExteriorAlgebra R _) ^ m)
  | 0, _ => by
    have : IsEmpty (Fin (L * 0)) := ⟨fun i ↦ by have := i.isLt; simp at this⟩
    simp only [Nat.factorial_zero, Nat.cast_one, hyperpfaffian_zero_blocks, mul_one, pow_zero]
    exact ((Pi.basisFun R (Fin (L * 0))).topIntegral_one_of_isEmpty).symm
  | m + 1, ω => by
    classical
    let b := Pi.basisFun R (Fin (L * (m + 1)))
    let i₀ : Fin (L * (m + 1)) := ⟨0, Nat.mul_pos hL0 (Nat.succ_pos m)⟩
    let c : Set.powersetCard (Fin (L * (m + 1))) L → R := fun s ↦ (b.exteriorPower L).repr ω s
    let ω₀ : ⋀[R]^L (Fin (L * (m + 1)) → R) :=
      ∑ s, if i₀ ∈ s.val then c s • b.exteriorPower L s else 0
    let ω' : ⋀[R]^L (Fin (L * (m + 1)) → R) :=
      ∑ s, if i₀ ∈ s.val then 0 else c s • b.exteriorPower L s
    have hsplit : ω = ω₀ + ω' := by
      rw [← (b.exteriorPower L).sum_repr ω, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp [c]
    have hcomm : Commute (ω₀ : ExteriorAlgebra R (Fin (L * (m + 1)) → R))
        (ω' : ExteriorAlgebra R (Fin (L * (m + 1)) → R)) := commute_coe_of_even hL ω₀ _
    have hsq : (ω₀ : ExteriorAlgebra R (Fin (L * (m + 1)) → R)) ^ 2 = 0 := by
      rw [sq]; simp only [ω₀, Submodule.coe_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun s₁ _ ↦ Finset.sum_eq_zero fun s₂ _ ↦ ?_
      split_ifs with h₁ h₂
      · rw [SetLike.val_smul, SetLike.val_smul, smul_mul_smul_comm,
          ← ExteriorAlgebra.basis_eq_coe_basis b s₂, ← ExteriorAlgebra.basis_eq_coe_basis b s₁,
          ExteriorAlgebra.basis_mul_of_not_disjoint b s₂ s₁
            (Finset.not_disjoint_iff.mpr ⟨i₀, h₁, h₂⟩), smul_zero]
      · simp
      · simp
      · simp
    have hpow : (ω : ExteriorAlgebra R (Fin (L * (m + 1)) → R)) ^ (m + 1) =
        (ω' : ExteriorAlgebra R (Fin (L * (m + 1)) → R)) ^ (m + 1) +
          ((m + 1 : ℕ) : R) • ((ω₀ : ExteriorAlgebra R (Fin (L * (m + 1)) → R)) *
            (ω' : ExteriorAlgebra R (Fin (L * (m + 1)) → R)) ^ m) := by
      rw [hsplit, Submodule.coe_add, hcomm.add_pow, Finset.sum_range_succ']
      simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
      refine (add_comm _ _).trans (congrArg (_ + ·) ?_)
      rw [Finset.sum_range_succ']
      have htail : ∑ k ∈ Finset.range m,
          (ω₀ : ExteriorAlgebra R (Fin (L * (m + 1)) → R)) ^ (k + 1 + 1) *
            (ω' : ExteriorAlgebra R (Fin (L * (m + 1)) → R)) ^ (m + 1 - (k + 1 + 1)) *
            ((m + 1).choose (k + 1 + 1) : ExteriorAlgebra R (Fin (L * (m + 1)) → R)) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [show k + 1 + 1 = k + 2 from rfl, pow_add, hsq, mul_zero, zero_mul, zero_mul]
      rw [htail, zero_add]
      simp only [Nat.zero_add, pow_one, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
        Nat.choose_one_right, Algebra.smul_def, map_natCast]
      exact (Algebra.commutes ((m + 1 : ℕ) : R) _).symm
    have hvanish :
        b.topIntegral ((ω' : ExteriorAlgebra R (Fin (L * (m + 1)) → R)) ^ (m + 1)) = 0 := by
      let k := L * (m + 1) - 1
      have hkn : k < L * (m + 1) := Nat.sub_lt (Nat.mul_pos hL0 (Nat.succ_pos m)) Nat.one_pos
      let e_tail : Fin k ↪o Fin (L * (m + 1)) :=
        OrderEmbedding.ofStrictMono (fun j ↦ ⟨j.val + 1, by omega⟩)
          (fun _ _ h ↦ Nat.add_lt_add_right h 1)
      let b_tail := Pi.basisFun R (Fin k)
      let ι_tail : (Fin k → R) →ₗ[R] (Fin (L * (m + 1)) → R) :=
        b_tail.constr R (fun j ↦ b (e_tail j))
      let π_tail : (Fin (L * (m + 1)) → R) →ₗ[R] (Fin k → R) := LinearMap.funLeft R R e_tail
      have hω'_fact : ω' = map L ι_tail (map L π_tail ω') := by
        simp only [ω', map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs with hs
        · simp
        · rw [map_smul, map_smul]; congr 1
          rw [basis_apply, ιMulti_family, map_apply_ιMulti, map_apply_ιMulti]
          congr 1; funext r
          have hx : Set.powersetCard.ofFinEmbEquiv.symm s r ≠ i₀ := fun h ↦ hs (h ▸
            (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s _).mp ⟨r, rfl⟩)
          have hpos : 0 < (Set.powersetCard.ofFinEmbEquiv.symm s r : ℕ) :=
            Nat.pos_of_ne_zero (fun hv ↦ hx (Fin.ext hv))
          let j : Fin k := ⟨(Set.powersetCard.ofFinEmbEquiv.symm s r : ℕ) - 1, by
            have := (Set.powersetCard.ofFinEmbEquiv.symm s r).isLt; omega⟩
          have hj : e_tail j = Set.powersetCard.ofFinEmbEquiv.symm s r := Fin.ext (by
            change (Set.powersetCard.ofFinEmbEquiv.symm s r : ℕ) - 1 + 1 = _; omega)
          have hπj : π_tail (b (e_tail j)) = b_tail j := by
            ext q; simp only [π_tail, LinearMap.funLeft_apply, b, b_tail, Pi.basisFun_apply]
            by_cases hqj : q = j
            · subst hqj; simp
            · rw [Pi.single_eq_of_ne hqj, Pi.single_eq_of_ne (fun h ↦ hqj (e_tail.injective h))]
          simp only [Function.comp_apply, ← hj, hπj]
          exact (b_tail.constr_basis R (fun q ↦ b (e_tail q)) j).symm
      rw [hω'_fact, coe_map, ← map_pow]
      exact topIntegral_map_of_lt hkn b b_tail e_tail ι_tail (fun j ↦ b_tail.constr_basis _ _ j) _
    change (Nat.factorial (m + 1) : R) * hyperpfaffian L (m + 1) b ω = _
    rw [hpow, map_add, hvanish, zero_add, map_smul, smul_eq_mul,
      Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    congr 1
    rw [hyperpfaffian_def, hyperpfaffianCoeff_succ_of_pos hL0, Finset.mul_sum]
    simp only [ω₀, Submodule.coe_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hs
    · rw [SetLike.val_smul, smul_mul_assoc, map_smul, smul_eq_mul,
        ← ExteriorAlgebra.basis_eq_coe_basis b s]
      let e := complOrderEmb L m s
      let b' := Pi.basisFun R (Fin (L * m))
      let π : (Fin (L * (m + 1)) → R) →ₗ[R] (Fin (L * m) → R) := LinearMap.funLeft R R e
      have hπ₀ : ∀ x ∈ s.val, π (b x) = 0 := fun x hxs ↦ funext fun j ↦ by
        simp only [π, LinearMap.funLeft_apply, b, Pi.basisFun_apply, Pi.zero_apply]
        exact Pi.single_eq_of_ne (fun h ↦ (mem_range_complOrderEmb_iff L m s x).mp ⟨j, h⟩ hxs) 1
      have hπ₁ : ∀ j : Fin (L * m), π (b (e j)) = b' j := fun j ↦ funext fun q ↦ by
        simp only [π, LinearMap.funLeft_apply, b, b', Pi.basisFun_apply]
        by_cases hqj : q = j
        · subst hqj; simp
        · rw [Pi.single_eq_of_ne hqj, Pi.single_eq_of_ne (fun h ↦ hqj (e.injective h))]
      rw [topIntegral_basis_mul_pow_of_compl (by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm])
          hL b b' s e (mem_range_complOrderEmb_iff L m s) π hπ₀ hπ₁ ω',
        ← factorial_mul_hyperpfaffian_pi hL hL0 (map L π ω')]
      have hrepr : ∀ u, (b'.exteriorPower L).repr (map L π ω') u = c (mapOrderEmb e u) := by
        intro u
        rw [repr_map_compl_proj b b' s e (mem_range_complOrderEmb_iff L m s) π hπ₀ hπ₁ ω' u]
        have hnot0 : i₀ ∉ (mapOrderEmb e u).val := fun hmem ↦ by
          obtain ⟨j, _, hj⟩ := (mem_mapOrderEmb e u i₀).mp hmem
          exact (mem_range_complOrderEmb_iff L m s i₀).mp ⟨j, hj⟩ hs
        have hω'_repr : (b.exteriorPower L).repr ω' (mapOrderEmb e u) =
            if i₀ ∈ (mapOrderEmb e u).val then 0 else c (mapOrderEmb e u) := by
          have : ω' = ∑ t, (if i₀ ∈ t.val then (0 : R) else c t) • b.exteriorPower L t :=
            Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> simp
          rw [this, basis_repr_sum_smul (b.exteriorPower L)]
        rw [hω'_repr, ite_eq_right hnot0]
      rw [hyperpfaffian_def, show (fun u ↦ (b'.exteriorPower L).repr (map L π ω') u) =
        fun u ↦ c (mapOrderEmb e u) from funext hrepr, zsmul_eq_mul, zsmul_eq_mul]
      ring
    · simp

/-- **Characterizing factorial identity for the hyperpfaffian.** Over any commutative ring `R`,
for every even positive degree `L`, every `m : ℕ`, every basis `b : Module.Basis (Fin (L * m)) R M`,
and every `L`-vector `ω : ⋀[R]^L M`,
`(m.factorial : R) * hyperpfaffian L m b ω = b.topIntegral ((ω : ExteriorAlgebra R M) ^ m)`. -/
theorem factorial_mul_hyperpfaffian {L m : ℕ} (hL : Even L) (hL0 : 0 < L)
    (b : Module.Basis (Fin (L * m)) R M) (ω : ⋀[R]^L M) :
    (m.factorial : R) * hyperpfaffian L m b ω =
      b.topIntegral ((ω : ExteriorAlgebra R M) ^ m) := by
  let b' := Pi.basisFun R (Fin (L * m))
  let e : M ≃ₗ[R] (Fin (L * m) → R) := b.equivFun
  have he : ∀ i : Fin (L * m), e (b i) = b' i := fun i ↦ funext fun j ↦ by
    simp [e, b', Pi.basisFun_apply, Pi.single_apply, eq_comm]
  have hmap : ∀ t, map L e.toLinearMap (b.exteriorPower L t) = b'.exteriorPower L t := fun t ↦ by
    rw [basis_apply, basis_apply, ιMulti_family, ιMulti_family, map_apply_ιMulti]
    congr 1; funext j; exact he _
  have hrepr : ∀ s, (b'.exteriorPower L).repr (map L e.toLinearMap ω) s =
      (b.exteriorPower L).repr ω s := fun s ↦ by
    conv_lhs => rw [← (b.exteriorPower L).sum_repr ω, map_sum]
    simp_rw [map_smul, hmap]
    exact basis_repr_sum_smul (b'.exteriorPower L) _ s
  have hpf : hyperpfaffian L m b ω = hyperpfaffian L m b' (map L e.toLinearMap ω) := by
    rw [hyperpfaffian_def, hyperpfaffian_def]; congr 1; funext s; exact (hrepr s).symm
  rw [hpf, factorial_mul_hyperpfaffian_pi hL hL0 (map L e.toLinearMap ω), coe_map, ← map_pow,
    topIntegral_map_basis_equiv b b' e he]

/-- Over a characteristic-zero field `K`, `hyperpfaffian L m b ω` equals
`(m.factorial : K)⁻¹ * b.topIntegral ((ω : ExteriorAlgebra K N) ^ m)` for even positive `L`. -/
theorem hyperpfaffian_eq_inv_factorial_mul_topIntegral {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup N] [Module K N] {L m : ℕ} (hL : Even L) (hL0 : 0 < L)
    (b : Module.Basis (Fin (L * m)) K N) (ω : ⋀[K]^L N) :
    hyperpfaffian L m b ω =
      (m.factorial : K)⁻¹ * b.topIntegral ((ω : ExteriorAlgebra K N) ^ m) := by
  rw [← factorial_mul_hyperpfaffian hL hL0 b ω, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]

/-- Over a commutative `ℚ`-algebra `R`, `hyperpfaffian L m b ω` equals
`((m.factorial : ℚ)⁻¹) • b.topIntegral ((ω : ExteriorAlgebra R M) ^ m)` for even positive `L`. -/
theorem hyperpfaffian_eq_rat_inv_factorial_mul_topIntegral [Algebra ℚ R]
    {L m : ℕ} (hL : Even L) (hL0 : 0 < L)
    (b : Module.Basis (Fin (L * m)) R M) (ω : ⋀[R]^L M) :
    hyperpfaffian L m b ω =
      (m.factorial : ℚ)⁻¹ • b.topIntegral ((ω : ExteriorAlgebra R M) ^ m) := by
  rw [← factorial_mul_hyperpfaffian hL hL0 b ω, Algebra.smul_def, ← mul_assoc,
    show (m.factorial : R) = algebraMap ℚ R (m.factorial : ℚ) by simp, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one, one_mul]

end ComplementaryProjectionAndFactorial

/-! ### 4. Parity and Positivity Sharpness Counterexamples -/

section Sharpness

/-- **Sharpness of `Even L`.** In odd degree `L = 1`, every `1`-vector `ω : ⋀[ℤ]^1 (Fin 2 → ℤ)`
squares to `0` in `ExteriorAlgebra ℤ (Fin 2 → ℤ)`. -/
theorem odd_one_vector_sq_eq_zero (ω : ⋀[ℤ]^1 (Fin 2 → ℤ)) :
    (ω : ExteriorAlgebra ℤ (Fin 2 → ℤ)) ^ 2 = 0 := by
  have h1 : (ω : ExteriorAlgebra ℤ (Fin 2 → ℤ)) =
      ExteriorAlgebra.ι ℤ (ExteriorAlgebra.ιInv (ω : ExteriorAlgebra ℤ (Fin 2 → ℤ))) :=
    (TauCeti.ExteriorAlgebra.ι_ιInv_of_mem_exteriorPower_one ω.prop).symm
  rw [sq, h1, ExteriorAlgebra.ι_sq_zero]

/-- **Sharpness of `0 < L`.** When `L = 0` and `m = 2`, the unit `0`-vector
`(exteriorPower.zeroEquiv ℤ _).symm 1 ∈ ⋀[ℤ]^0 (Fin (0 * 2) → ℤ)` has square `1` with top integral
`1`, which is not divisible by `2! = 2` in `ℤ`. -/
theorem zero_degree_topIntegral_sq_not_even :
    ∃ ω : ⋀[ℤ]^0 (Fin (0 * 2) → ℤ),
      ¬ ∃ x : ℤ, (2 : ℤ) * x =
        (Pi.basisFun ℤ (Fin (0 * 2))).topIntegral ((ω : ExteriorAlgebra ℤ _) ^ 2) := by
  refine ⟨(zeroEquiv ℤ (Fin (0 * 2) → ℤ)).symm 1, ?_⟩
  rintro ⟨x, hx⟩
  have : IsEmpty (Fin (0 * 2)) := ⟨fun i ↦ by have := i.isLt; simp at this⟩
  have h1 : (((zeroEquiv ℤ (Fin (0 * 2) → ℤ)).symm 1 : ⋀[ℤ]^0 (Fin (0 * 2) → ℤ)) :
      ExteriorAlgebra ℤ (Fin (0 * 2) → ℤ)) = 1 := by simp [zeroEquiv_symm_apply]
  rw [h1, one_pow, (Pi.basisFun ℤ (Fin (0 * 2))).topIntegral_one_of_isEmpty] at hx
  omega

end Sharpness

end exteriorPower
