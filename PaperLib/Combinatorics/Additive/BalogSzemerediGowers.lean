module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Combinatorics.Additive.FreimanHom

import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Tactic.Linarith

/-!
# Difference-Convolution Energy Calculus, Popular Sumsets, and the Balog–Szemerédi–Gowers Theorem

While small doubling immediately implies large multiplicative or additive energy via Cauchy–Schwarz,
the global converse fails because adjoining generic elements preserves dense energy while inflating
the full sumset. The Balog–Szemerédi–Gowers theorem resolves this obstruction by passing to a dense
subset whose difference set and product set have polynomial doubling in the energy density.

Following Gowers and Sudakov–Szemerédi–Vu, this module develops:
1. Popular product sets `Finset.popularMulset` and popular sumsets `Finset.popularSumset` in
   arbitrary groups, together with their membership, monotonicity, nonpositive-threshold collapse,
   and nontrivial witnesses on `ℤ`.
2. The commutative difference-convolution energy calculus, inversion and translation invariance,
   Freiman `2`-isomorphism invariance of energy, and the energy Cauchy–Schwarz inequalities.
3. Popular-sumset cardinality bounds and popular-edge energy retention in arbitrary (not
   necessarily commutative) groups.
4. Deterministic dependent-choice selection of rich bipartite three-walks in dense finite bipartite
   graphs.
5. The asymmetric and symmetric polynomial Balog–Szemerédi–Gowers theorems in commutative groups
   with explicit constants `2 ^ 19 / c ^ 9` for `A' / A'` and `2 ^ 41 / c ^ 19` for `A' * A'`.

## Main declarations

* `Finset.popularMulset`, `Finset.popularSumset`: the `θ`-popular product set and `θ`-popular
  sumset of two finite subsets of a group (`Finset.popularMulset_def`,
  `Finset.mem_popularMulset_iff`, `Finset.popularMulset_subset_mul`, `Finset.popularMulset_anti`,
  `Finset.popularMulset_of_le_zero`).
* Difference-convolution energy calculus and symmetries:
  `Finset.mulEnergy_inv_left`, `Finset.mulEnergy_inv_right`, `Finset.mulEnergy_smul`,
  `Finset.mulEnergy_eq_sum_sq_convolution`, `Finset.mulEnergy_eq_sum_sq_convolution_inv`,
  `Finset.mulEnergy_eq_sum_sq_convolution_inv'`, `Finset.mulEnergy_eq_sum_convolution_inv_mul`,
  `IsMulFreimanIso.mulEnergy_eq`, `Finset.card_sq_mul_card_sq_le_card_div_mul_mulEnergy`,
  `Finset.card_sq_mul_card_sq_le_card_mul_inv_mul_mulEnergy`, and
  `Finset.mulEnergy_sq_le_mulEnergy_mul_mulEnergy` (plus additive counterparts).
* Popular retention in arbitrary groups:
  `Finset.sum_convolution`, `Finset.mul_card_popularMulset_le`,
  `Finset.mulEnergy_le_add_sum_popularMulset`, `Finset.sq_mul_card_popularMulset_sq_le`, and
  `Finset.div_two_mul_card_le_card_popularEdges` (plus additive counterparts).
* Dependent-choice bipartite three-walks:
  `Finset.exists_rich_three_walks_of_dense_bipartite`.
* Polynomial Balog–Szemerédi–Gowers theorems:
  `Finset.balog_szemeredi_gowers_div_and_mul`, `Finset.balog_szemeredi_gowers_sub_and_add`,
  `Finset.balog_szemeredi_gowers_self`, and `Finset.balog_szemeredi_gowers_self_add`.

## References

* Terence Tao, Van Vu, *Sum-avoiding sets in groups*, arXiv:1603.03068 (2016) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise Combinatorics.Additive

namespace Finset

/-! ### Popular Product Sets and Popular Sumsets -/

section PopularMulset

variable {G : Type*} [Group G] [DecidableEq G] {A B : Finset G} {θ θ₁ θ₂ : ℝ} {x : G}

/-- Given finite subsets `A` and `B` of a group `G` and a real threshold `θ : ℝ`, the `θ`-popular
product set `A.popularMulset B θ` consists of all `x ∈ A * B` whose convolution count
`(A.convolution B x : ℝ)` is at least `θ`. -/
@[to_additive popularSumset /-- Given finite subsets `A` and `B` of an additive group `G` and a
real threshold `θ : ℝ`, the `θ`-popular sumset `A.popularSumset B θ` consists of all `x ∈ A + B`
whose additive convolution count `(A.addConvolution B x : ℝ)` is at least `θ`. -/]
noncomputable def popularMulset (A B : Finset G) (θ : ℝ) : Finset G :=
  (A * B).filter fun x ↦ θ ≤ (A.convolution B x : ℝ)

/-- Definitional unfolding of `Finset.popularMulset`. -/
@[to_additive popularSumset_def /-- Definitional unfolding of `Finset.popularSumset`. -/]
lemma popularMulset_def (A B : Finset G) (θ : ℝ) :
    popularMulset A B θ = (A * B).filter fun x ↦ θ ≤ (A.convolution B x : ℝ) := rfl

/-- Membership characterization of `Finset.popularMulset`. -/
@[to_additive (attr := simp, grind =) mem_popularSumset_iff
/-- Membership characterization of `Finset.popularSumset`. -/]
lemma mem_popularMulset_iff :
    x ∈ popularMulset A B θ ↔ x ∈ A * B ∧ θ ≤ (A.convolution B x : ℝ) :=
  mem_filter

/-- Every `θ`-popular product element belongs to the full product set `A * B`. -/
@[to_additive popularSumset_subset_add
/-- Every `θ`-popular sum element belongs to the full sumset `A + B`. -/]
lemma popularMulset_subset_mul : popularMulset A B θ ⊆ A * B :=
  filter_subset _ _

/-- The `θ`-popular product set is antitone in the popularity threshold `θ`. -/
@[to_additive popularSumset_anti
/-- The `θ`-popular sumset is antitone in the popularity threshold `θ`. -/]
lemma popularMulset_anti (hθ : θ₁ ≤ θ₂) :
    popularMulset A B θ₂ ⊆ popularMulset A B θ₁ :=
  monotone_filter_right _ fun _ _ ↦ hθ.trans

/-- For any nonpositive threshold `θ ≤ 0`, the `θ`-popular product set equals `A * B`. -/
@[to_additive popularSumset_of_le_zero
/-- For any nonpositive threshold `θ ≤ 0`, the `θ`-popular sumset equals `A + B`. -/]
lemma popularMulset_of_le_zero (hθ : θ ≤ 0) :
    popularMulset A B θ = A * B :=
  filter_eq_self.2 fun _ _ ↦ hθ.trans (Nat.cast_nonneg _)

/-- When `0 < θ`, membership in `A.popularMulset B θ` is equivalent to `θ ≤ A.convolution B x`
without needing to assume `x ∈ A * B` separately. -/
@[to_additive mem_popularSumset_iff_of_pos
/-- When `0 < θ`, membership in `A.popularSumset B θ` is equivalent to `θ ≤ A.addConvolution B x`
without needing to assume `x ∈ A + B` separately. -/]
lemma mem_popularMulset_iff_of_pos (hθ : 0 < θ) :
    x ∈ popularMulset A B θ ↔ θ ≤ (A.convolution B x : ℝ) := by
  rw [mem_popularMulset_iff, and_iff_right_of_imp]
  intro hx
  rw [← convolution_pos, ← @Nat.cast_pos ℝ]
  exact hθ.trans_le hx

/-- The `θ`-popular product set with an empty left factor is empty. -/
@[to_additive (attr := simp) popularSumset_empty_left
/-- The `θ`-popular sumset with an empty left summand is empty. -/]
lemma popularMulset_empty_left (B : Finset G) (θ : ℝ) : popularMulset ∅ B θ = ∅ := by
  simp [popularMulset_def]

/-- The `θ`-popular product set with an empty right factor is empty. -/
@[to_additive (attr := simp) popularSumset_empty_right
/-- The `θ`-popular sumset with an empty right summand is empty. -/]
lemma popularMulset_empty_right (A : Finset G) (θ : ℝ) : popularMulset A ∅ θ = ∅ := by
  simp [popularMulset_def]

end PopularMulset

section PopularWitnesses

/-- Non-vacuity witness on `ℤ`: there exist finite subsets `A, B : Finset ℤ` and an element of
`A + B` belonging to the `2`-popular sumset `A.popularSumset B 2`. -/
theorem exists_mem_popularSumset_int :
    ∃ (A B : Finset ℤ) (x : ℤ), x ∈ popularSumset A B 2 := by
  refine ⟨{0, 1}, {0, 1}, 1, mem_popularSumset_iff.2 ⟨by decide, ?_⟩⟩
  have hconv : ({0, 1} : Finset ℤ).addConvolution {0, 1} 1 = 2 := by decide
  rw [hconv]
  norm_num

/-- Non-tautology witness on `ℤ`: there exist finite subsets `A, B : Finset ℤ` and a sum `x ∈ A + B`
that does not belong to the `2`-popular sumset `A.popularSumset B 2`. -/
theorem exists_notMem_popularSumset_int :
    ∃ (A B : Finset ℤ) (x : ℤ), x ∈ A + B ∧ x ∉ popularSumset A B 2 := by
  refine ⟨{0, 1}, {0, 1}, 0, by decide, ?_⟩
  rw [mem_popularSumset_iff, not_and]
  intro _
  have hconv : ({0, 1} : Finset ℤ).addConvolution {0, 1} 0 = 1 := by decide
  rw [hconv]
  norm_num

end PopularWitnesses

/-! ### Difference-Convolution Energy Calculus and Cauchy–Schwarz Inequalities -/

section EnergyGroup

variable {G : Type*} [Group G] [DecidableEq G]

/-- In any group, the multiplicative energy `Eₘ[A, B]` equals the sum of squared convolution counts
over `A * B`. -/
@[to_additive addEnergy_eq_sum_sq_addConvolution
/-- In any additive group, the additive energy `E[A, B]` equals the sum of squared additive
convolution counts over `A + B`. -/]
lemma mulEnergy_eq_sum_sq_convolution (A B : Finset G) :
    Eₘ[A, B] = ∑ x ∈ A * B, A.convolution B x ^ 2 :=
  mulEnergy_eq_sum_sq' A B

/-- In any group, the sum of convolution counts `(A.convolution B x)` over `A * B` equals
`#A * #B`. -/
@[to_additive sum_addConvolution
/-- In any additive group, the sum of additive convolution counts `(A.addConvolution B x)` over
`A + B` equals `#A * #B`. -/]
lemma sum_convolution (A B : Finset G) :
    ∑ x ∈ A * B, A.convolution B x = #A * #B := by
  simp only [convolution, sum_card_fiberwise_eq_card_filter]
  rw [filter_eq_self.2, card_product]
  intro p hp
  rw [mem_product] at hp
  exact mul_mem_mul hp.1 hp.2

end EnergyGroup

section EnergyCommGroup

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- In a commutative group, inverting the right factor preserves multiplicative energy:
`Eₘ[A, B⁻¹] = Eₘ[A, B]`. -/
@[to_additive (attr := simp)
/-- In a commutative additive group, negating the right term preserves additive energy:
`E[A, -B] = E[A, B]`. -/]
lemma mulEnergy_inv_right (A B : Finset G) : Eₘ[A, B⁻¹] = Eₘ[A, B] := by
  rw [mulEnergy, mulEnergy]
  refine card_equiv
    ((Equiv.refl (G × G)).prodCongr
      (((Equiv.inv G).prodCongr (Equiv.inv G)).trans (Equiv.prodComm G G))) ?_
  rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
  simp only [mem_filter, mem_product, mem_inv', Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id_eq, Equiv.coe_trans, Function.comp_apply, Equiv.inv_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk]
  refine and_congr (and_congr_right' (and_comm ..)) ?_
  rw [eq_mul_inv_iff_mul_eq, mul_right_comm, ← eq_mul_inv_iff_mul_eq,
    mul_inv_eq_iff_eq_mul, mul_right_comm, mul_comm a₂, mul_assoc,
    eq_inv_mul_iff_mul_eq, mul_comm]

/-- In a commutative group, inverting the left factor preserves multiplicative energy:
`Eₘ[A⁻¹, B] = Eₘ[A, B]`. -/
@[to_additive (attr := simp)
/-- In a commutative additive group, negating the left term preserves additive energy:
`E[-A, B] = E[A, B]`. -/]
lemma mulEnergy_inv_left (A B : Finset G) : Eₘ[A⁻¹, B] = Eₘ[A, B] := by
  rw [mulEnergy_comm, mulEnergy_inv_right, mulEnergy_comm]

/-- In a commutative group, translating `A` and `B` independently preserves multiplicative energy:
`Eₘ[x • A, y • B] = Eₘ[A, B]`. -/
@[to_additive (attr := simp)
/-- In a commutative additive group, translating `A` and `B` independently preserves additive
energy: `E[x +ᵥ A, y +ᵥ B] = E[A, B]`. -/]
lemma mulEnergy_smul (x y : G) (A B : Finset G) : Eₘ[x • A, y • B] = Eₘ[A, B] := by
  rw [mulEnergy, mulEnergy]
  refine card_equiv
    (((MulAction.toPerm x⁻¹).prodCongr (MulAction.toPerm x⁻¹)).prodCongr
      ((MulAction.toPerm y⁻¹).prodCongr (MulAction.toPerm y⁻¹))) ?_
  rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
  simp only [mem_filter, mem_product, Equiv.prodCongr_apply, Prod.map_apply,
    MulAction.toPerm_apply]
  have hx (z : G) : z ∈ x • A ↔ x⁻¹ • z ∈ A := by
    rw [← mem_coe, ← mem_coe, coe_smul_finset, Set.mem_smul_set_iff_inv_smul_mem]
  have hy (z : G) : z ∈ y • B ↔ y⁻¹ • z ∈ B := by
    rw [← mem_coe, ← mem_coe, coe_smul_finset, Set.mem_smul_set_iff_inv_smul_mem]
  rw [hx, hx, hy, hy]
  refine and_congr_right' ?_
  simp only [smul_eq_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc (x⁻¹ * a₁) * (y⁻¹ * b₁) = (x⁻¹ * y⁻¹) * (a₁ * b₁) := by ac_rfl
      _ = (x⁻¹ * y⁻¹) * (a₂ * b₂) := by rw [h]
      _ = (x⁻¹ * a₂) * (y⁻¹ * b₂) := by ac_rfl
  · have h' : (x⁻¹ * y⁻¹) * (a₁ * b₁) = (x⁻¹ * y⁻¹) * (a₂ * b₂) := by
      calc (x⁻¹ * y⁻¹) * (a₁ * b₁) = (x⁻¹ * a₁) * (y⁻¹ * b₁) := by ac_rfl
        _ = (x⁻¹ * a₂) * (y⁻¹ * b₂) := h
        _ = (x⁻¹ * y⁻¹) * (a₂ * b₂) := by ac_rfl
    exact mul_left_cancel h'

/-- Cross-difference convolution representation of multiplicative energy in a commutative group:
`Eₘ[A, B] = ∑ x ∈ A / B, A.convolution B⁻¹ x ^ 2`. -/
@[to_additive addEnergy_eq_sum_sq_addConvolution_neg
/-- Cross-difference convolution representation of additive energy in a commutative additive group:
`E[A, B] = ∑ x ∈ A - B, A.addConvolution (-B) x ^ 2`. -/]
lemma mulEnergy_eq_sum_sq_convolution_inv (A B : Finset G) :
    Eₘ[A, B] = ∑ x ∈ A / B, A.convolution B⁻¹ x ^ 2 := by
  rw [← mulEnergy_inv_right, div_eq_mul_inv, mulEnergy_eq_sum_sq_convolution]

/-- Cross-difference convolution representation of multiplicative energy summed over `A * B⁻¹`. -/
@[to_additive addEnergy_eq_sum_sq_addConvolution_neg'
/-- Cross-difference convolution representation of additive energy summed over `A + -B`. -/]
lemma mulEnergy_eq_sum_sq_convolution_inv' (A B : Finset G) :
    Eₘ[A, B] = ∑ x ∈ A * B⁻¹, A.convolution B⁻¹ x ^ 2 := by
  rw [← div_eq_mul_inv, mulEnergy_eq_sum_sq_convolution_inv]

/-- Inner-product difference-convolution representation of multiplicative energy in a commutative
group: `Eₘ[A, B] = ∑ d ∈ (A / A) ∩ (B / B), A.convolution A⁻¹ d * B.convolution B⁻¹ d`. -/
@[to_additive addEnergy_eq_sum_addConvolution_neg_mul
/-- Inner-product difference-convolution representation of additive energy in a commutative additive
group: `E[A, B] = ∑ d ∈ (A - A) ∩ (B - B), A.addConvolution (-A) d * B.addConvolution (-B) d`. -/]
lemma mulEnergy_eq_sum_convolution_inv_mul (A B : Finset G) :
    Eₘ[A, B] = ∑ d ∈ (A / A) ∩ (B / B), A.convolution A⁻¹ d * B.convolution B⁻¹ d := by
  have h1 : Eₘ[A, B] = #{p ∈ ((A ×ˢ A) ×ˢ (B ×ˢ B)) | p.1.1 / p.1.2 = p.2.2 / p.2.1} := by
    rw [mulEnergy]
    refine congr_arg card (filter_congr fun p _ ↦ ?_)
    rw [div_eq_div_iff_mul_eq_mul, mul_comm p.2.2]
  rw [h1]
  have h2 : ∑ d ∈ (A / A) ∩ (B / B), A.convolution A⁻¹ d * B.convolution B⁻¹ d =
      ∑ d ∈ (A / A) ∩ (B / B),
        #({ab ∈ A ×ˢ A | ab.1 / ab.2 = d} ×ˢ {cd ∈ B ×ˢ B | cd.2 / cd.1 = d}) := by
    refine sum_congr rfl fun d _ ↦ ?_
    have hB : #{cd ∈ B ×ˢ B | cd.1 / cd.2 = d} = #{cd ∈ B ×ˢ B | cd.2 / cd.1 = d} :=
      card_equiv (Equiv.prodComm G G) fun _ ↦ by
        simp only [mem_filter, mem_product, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
        exact and_congr_left' (and_comm ..)
    rw [card_product, ← card_div_eq, ← card_div_eq, hB]
  rw [h2, ← card_biUnion]
  · refine congr_arg card ?_
    ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
    simp only [mem_filter, mem_product, mem_biUnion]
    exact ⟨fun ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, h⟩ ↦
      ⟨a₁ / a₂, mem_inter.2 ⟨div_mem_div ha₁ ha₂, h ▸ div_mem_div hb₂ hb₁⟩,
        ⟨⟨ha₁, ha₂⟩, rfl⟩, ⟨hb₁, hb₂⟩, h.symm⟩,
      fun ⟨_, _, ⟨⟨ha₁, ha₂⟩, rfl⟩, ⟨hb₁, hb₂⟩, hd⟩ ↦ ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, hd.symm⟩⟩
  · intro d₁ _ d₂ _ hne
    simp only [Function.onFun, disjoint_left, mem_product, mem_filter]
    rintro ⟨_, _⟩ ⟨⟨_, rfl⟩, _⟩ ⟨⟨_, h⟩, _⟩
    exact hne h

/-- Cross-difference Cauchy–Schwarz lower bound on multiplicative energy in a commutative group:
`#A ^ 2 * #B ^ 2 ≤ #(A / B) * Eₘ[A, B]`. -/
@[to_additive card_sq_mul_card_sq_le_card_sub_mul_addEnergy
/-- Cross-difference Cauchy–Schwarz lower bound on additive energy in a commutative additive group:
`#A ^ 2 * #B ^ 2 ≤ #(A - B) * E[A, B]`. -/]
lemma card_sq_mul_card_sq_le_card_div_mul_mulEnergy (A B : Finset G) :
    #A ^ 2 * #B ^ 2 ≤ #(A / B) * Eₘ[A, B] := by
  simpa [div_eq_mul_inv] using le_card_mul_mul_mulEnergy A B⁻¹

/-- Cross-difference Cauchy–Schwarz lower bound on multiplicative energy written with `A * B⁻¹`. -/
@[to_additive card_sq_mul_card_sq_le_card_add_neg_mul_addEnergy
/-- Cross-difference Cauchy–Schwarz lower bound on additive energy written with `A + -B`. -/]
lemma card_sq_mul_card_sq_le_card_mul_inv_mul_mulEnergy (A B : Finset G) :
    #A ^ 2 * #B ^ 2 ≤ #(A * B⁻¹) * Eₘ[A, B] := by
  rw [← div_eq_mul_inv]
  exact card_sq_mul_card_sq_le_card_div_mul_mulEnergy A B

/-- Cauchy–Schwarz inequality between cross-energy and self-energies in a commutative group:
`Eₘ[A, B] ^ 2 ≤ Eₘ[A] * Eₘ[B]`. -/
@[to_additive addEnergy_sq_le_addEnergy_mul_addEnergy
/-- Cauchy–Schwarz inequality between cross-energy and self-energies in a commutative additive
group: `E[A, B] ^ 2 ≤ E[A] * E[B]`. -/]
lemma mulEnergy_sq_le_mulEnergy_mul_mulEnergy (A B : Finset G) :
    Eₘ[A, B] ^ 2 ≤ Eₘ[A] * Eₘ[B] := by
  calc Eₘ[A, B] ^ 2
      = (∑ d ∈ (A / A) ∩ (B / B), A.convolution A⁻¹ d * B.convolution B⁻¹ d) ^ 2 := by
        rw [mulEnergy_eq_sum_convolution_inv_mul]
    _ ≤ (∑ d ∈ (A / A) ∩ (B / B), A.convolution A⁻¹ d ^ 2) *
          ∑ d ∈ (A / A) ∩ (B / B), B.convolution B⁻¹ d ^ 2 :=
        sum_mul_sq_le_sq_mul_sq ((A / A) ∩ (B / B)) _ _
    _ ≤ (∑ d ∈ A / A, A.convolution A⁻¹ d ^ 2) * ∑ d ∈ B / B, B.convolution B⁻¹ d ^ 2 := by
        gcongr
        · exact inter_subset_left
        · exact inter_subset_right
    _ = Eₘ[A] * Eₘ[B] := by
        rw [← mulEnergy_eq_sum_sq_convolution_inv, ← mulEnergy_eq_sum_sq_convolution_inv]

end EnergyCommGroup

end Finset

section FreimanIso

variable {M N : Type*} [CommMonoid M] [DecidableEq M] [CommMonoid N] [DecidableEq N]
  {A : Finset M} {A' : Finset N} {f : M → N}

/-- Multiplicative energy is invariant under Freiman `2`-isomorphisms between finite subsets of
commutative monoids. -/
@[to_additive /-- Additive energy is invariant under additive Freiman `2`-isomorphisms between
finite subsets of additive commutative monoids. -/]
lemma IsMulFreimanIso.mulEnergy_eq (hf : IsMulFreimanIso 2 (A : Set M) (A' : Set N) f) :
    Eₘ[A] = Eₘ[A'] := by
  rw [Finset.mulEnergy, Finset.mulEnergy]
  refine Finset.card_bij (fun p _ ↦ ((f p.1.1, f p.1.2), (f p.2.1, f p.2.2))) ?_ ?_ ?_
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    obtain ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, h⟩ := hp
    exact ⟨⟨⟨hf.bijOn.mapsTo ha₁, hf.bijOn.mapsTo ha₂⟩,
      hf.bijOn.mapsTo hb₁, hf.bijOn.mapsTo hb₂⟩, (hf.mul_eq_mul ha₁ hb₁ ha₂ hb₂).2 h⟩
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hp₁ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_product, Prod.mk.injEq] at hp₁ hp₂ h
    exact Prod.ext
      (Prod.ext (hf.bijOn.injOn hp₁.1.1.1 hp₂.1.1.1 h.1.1)
        (hf.bijOn.injOn hp₁.1.1.2 hp₂.1.1.2 h.1.2))
      (Prod.ext (hf.bijOn.injOn hp₁.1.2.1 hp₂.1.2.1 h.2.1)
        (hf.bijOn.injOn hp₁.1.2.2 hp₂.1.2.2 h.2.2))
  · rintro ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨⟨ha₁', ha₂'⟩, hb₁', hb₂'⟩, h⟩ := hp
    obtain ⟨a₁, ha₁, rfl⟩ := hf.bijOn.surjOn ha₁'
    obtain ⟨a₂, ha₂, rfl⟩ := hf.bijOn.surjOn ha₂'
    obtain ⟨b₁, hb₁, rfl⟩ := hf.bijOn.surjOn hb₁'
    obtain ⟨b₂, hb₂, rfl⟩ := hf.bijOn.surjOn hb₂'
    refine ⟨((a₁, a₂), (b₁, b₂)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩, (hf.mul_eq_mul ha₁ hb₁ ha₂ hb₂).1 h⟩

end FreimanIso

namespace Finset

/-! ### Popular-Sumset Cardinality and Popular-Edge Retention in Arbitrary Groups -/

section PopularRetention

variable {G : Type*} [Group G] [DecidableEq G] {A B : Finset G}

/-- Markov cardinality bound for popular product sets in any group: for every real threshold
`θ : ℝ`, `θ * #(A.popularMulset B θ) ≤ #A * #B`. -/
@[to_additive mul_card_popularSumset_le
/-- Markov cardinality bound for popular sumsets in any additive group: for every real threshold
`θ : ℝ`, `θ * #(A.popularSumset B θ) ≤ #A * #B`. -/]
lemma mul_card_popularMulset_le (A B : Finset G) (θ : ℝ) :
    θ * #(popularMulset A B θ) ≤ (#A : ℝ) * #B := by
  calc θ * #(popularMulset A B θ)
      = ∑ _x ∈ popularMulset A B θ, θ := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ popularMulset A B θ, (A.convolution B x : ℝ) :=
        sum_le_sum fun _ hx ↦ (mem_popularMulset_iff.1 hx).2
    _ ≤ ∑ x ∈ A * B, (A.convolution B x : ℝ) :=
        sum_le_sum_of_subset_of_nonneg popularMulset_subset_mul fun _ _ _ ↦ Nat.cast_nonneg _
    _ = (#A : ℝ) * #B := by exact_mod_cast sum_convolution A B

/-- Popular energy-retention inequality in any group: for `0 ≤ θ`, the contribution of non-popular
products to `Eₘ[A, B]` is at most `θ * #A * #B`. -/
@[to_additive addEnergy_le_add_sum_popularSumset
/-- Popular energy-retention inequality in any additive group: for `0 ≤ θ`, the contribution of
non-popular sums to `E[A, B]` is at most `θ * #A * #B`. -/]
lemma mulEnergy_le_add_sum_popularMulset (A B : Finset G) {θ : ℝ} (hθ : 0 ≤ θ) :
    (Eₘ[A, B] : ℝ) ≤
      θ * #A * #B + ∑ x ∈ popularMulset A B θ, (A.convolution B x : ℝ) ^ 2 := by
  have hsplit : (Eₘ[A, B] : ℝ) =
      ∑ x ∈ (A * B) \ popularMulset A B θ, (A.convolution B x : ℝ) ^ 2 +
      ∑ x ∈ popularMulset A B θ, (A.convolution B x : ℝ) ^ 2 := by
    have hE : (Eₘ[A, B] : ℝ) = ∑ x ∈ A * B, (A.convolution B x : ℝ) ^ 2 := by
      exact_mod_cast mulEnergy_eq_sum_sq_convolution A B
    rw [hE, ← sum_sdiff popularMulset_subset_mul]
  rw [hsplit, add_le_add_iff_right]
  calc ∑ x ∈ (A * B) \ popularMulset A B θ, (A.convolution B x : ℝ) ^ 2
      ≤ ∑ x ∈ (A * B) \ popularMulset A B θ, θ * (A.convolution B x : ℝ) := by
        refine sum_le_sum fun x hx ↦ ?_
        rw [mem_sdiff, mem_popularMulset_iff, not_and, not_le] at hx
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hx.2 hx.1).le (Nat.cast_nonneg _)
    _ = θ * ∑ x ∈ (A * B) \ popularMulset A B θ, (A.convolution B x : ℝ) := by rw [mul_sum]
    _ ≤ θ * ∑ x ∈ A * B, (A.convolution B x : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hθ
        exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ Nat.cast_nonneg _
    _ = θ * #A * #B := by
        have hsum : ∑ x ∈ A * B, (A.convolution B x : ℝ) = (#A : ℝ) * #B := by
          exact_mod_cast sum_convolution A B
        rw [hsum, mul_assoc]

/-- Under dense multiplicative energy `c ^ 2 * #A ^ 3 * #B ^ 3 ≤ Eₘ[A, B] ^ 2` at the canonical
threshold `θ = Eₘ[A, B] / (2 * #A * #B)`, the popular product set satisfies
`c ^ 2 * #(A.popularMulset B θ) ^ 2 ≤ 4 * #A * #B`. -/
@[to_additive sq_mul_card_popularSumset_sq_le
/-- Under dense additive energy `c ^ 2 * #A ^ 3 * #B ^ 3 ≤ E[A, B] ^ 2` at the canonical
threshold `θ = E[A, B] / (2 * #A * #B)`, the popular sumset satisfies
`c ^ 2 * #(A.popularSumset B θ) ^ 2 ≤ 4 * #A * #B`. -/]
lemma sq_mul_card_popularMulset_sq_le (hA : A.Nonempty) (hB : B.Nonempty) {c : ℝ}
    (hE : c ^ 2 * (#A : ℝ) ^ 3 * (#B : ℝ) ^ 3 ≤ (Eₘ[A, B] : ℝ) ^ 2) :
    c ^ 2 * (#(popularMulset A B ((Eₘ[A, B] : ℝ) / (2 * #A * #B))) : ℝ) ^ 2 ≤
      4 * #A * #B := by
  set θ := (Eₘ[A, B] : ℝ) / (2 * #A * #B)
  set P := popularMulset A B θ
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hBpos : (0 : ℝ) < #B := Nat.cast_pos.2 hB.card_pos
  have hAB : (0 : ℝ) < 2 * #A * #B := by positivity
  have h0 : (Eₘ[A, B] : ℝ) / (2 * #A * #B) * #P ≤ (#A : ℝ) * #B :=
    mul_card_popularMulset_le A B θ
  rw [div_mul_eq_mul_div, div_le_iff₀ hAB] at h0
  have h1 : (Eₘ[A, B] : ℝ) * #P ≤ 2 * (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 := by linarith
  have h2 : (Eₘ[A, B] : ℝ) ^ 2 * (#P : ℝ) ^ 2 ≤ 4 * (#A : ℝ) ^ 4 * (#B : ℝ) ^ 4 := by
    have hsq := mul_self_le_mul_self (by positivity) h1
    linarith
  have h3 := (mul_le_mul_of_nonneg_right hE (sq_nonneg (#P : ℝ))).trans h2
  have hA3B3 : (0 : ℝ) < (#A : ℝ) ^ 3 * (#B : ℝ) ^ 3 := by positivity
  nlinarith

/-- Under dense multiplicative energy `c ^ 2 * #A ^ 3 * #B ^ 3 ≤ Eₘ[A, B] ^ 2` with `0 < c`, at
least `c / 2 * #A * #B` pairs `(a, b) ∈ A ×ˢ B` multiply into the canonical popular product set
`A.popularMulset B (Eₘ[A, B] / (2 * #A * #B))`. -/
@[to_additive div_two_mul_card_le_card_popularAddEdges
/-- Under dense additive energy `c ^ 2 * #A ^ 3 * #B ^ 3 ≤ E[A, B] ^ 2` with `0 < c`, at least
`c / 2 * #A * #B` pairs `(a, b) ∈ A ×ˢ B` sum into the canonical popular sumset
`A.popularSumset B (E[A, B] / (2 * #A * #B))`. -/]
lemma div_two_mul_card_le_card_popularEdges (hA : A.Nonempty) (hB : B.Nonempty) {c : ℝ}
    (hc : 0 < c) (hE : c ^ 2 * (#A : ℝ) ^ 3 * (#B : ℝ) ^ 3 ≤ (Eₘ[A, B] : ℝ) ^ 2) :
    c / 2 * #A * #B ≤
      #((A ×ˢ B).filter fun p ↦
        p.1 * p.2 ∈ popularMulset A B ((Eₘ[A, B] : ℝ) / (2 * #A * #B))) := by
  set θ := (Eₘ[A, B] : ℝ) / (2 * #A * #B)
  set P := popularMulset A B θ
  set E := (A ×ˢ B).filter fun p ↦ p.1 * p.2 ∈ P
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hBpos : (0 : ℝ) < #B := Nat.cast_pos.2 hB.card_pos
  have hret := mulEnergy_le_add_sum_popularMulset A B (by positivity : 0 ≤ θ)
  have hθAB : θ * #A * #B = (Eₘ[A, B] : ℝ) / 2 := by dsimp [θ]; field_simp
  have hsum_half : (Eₘ[A, B] : ℝ) / 2 ≤ ∑ x ∈ P, (A.convolution B x : ℝ) ^ 2 := by linarith
  have hE_card : #E = ∑ x ∈ P, A.convolution B x := by
    dsimp [E, convolution]
    rw [sum_card_fiberwise_eq_card_filter]
  have hsum_A : ∑ x ∈ P, A.convolution B x ^ 2 ≤ #A * #E := by
    rw [hE_card, mul_sum]
    exact sum_le_sum fun x _ ↦
      sq (A.convolution B x) ▸ Nat.mul_le_mul_right _ convolution_le_card_left
  have hsum_B : ∑ x ∈ P, A.convolution B x ^ 2 ≤ #B * #E := by
    rw [hE_card, mul_sum]
    exact sum_le_sum fun x _ ↦
      sq (A.convolution B x) ▸ Nat.mul_le_mul_right _ convolution_le_card_right
  have hcs_nat : (∑ x ∈ P, A.convolution B x ^ 2) ^ 2 ≤ #A * #B * #E ^ 2 :=
    calc (∑ x ∈ P, A.convolution B x ^ 2) ^ 2
        = (∑ x ∈ P, A.convolution B x ^ 2) * ∑ x ∈ P, A.convolution B x ^ 2 := sq _
      _ ≤ (#A * #E) * (#B * #E) := Nat.mul_le_mul hsum_A hsum_B
      _ = #A * #B * #E ^ 2 := by ring
  have hcs : (∑ x ∈ P, (A.convolution B x : ℝ) ^ 2) ^ 2 ≤ (#A : ℝ) * #B * (#E : ℝ) ^ 2 := by
    exact_mod_cast hcs_nat
  have h6 : (c / 2 * #A * #B) ^ 2 ≤ (#E : ℝ) ^ 2 := by
    have h4 : c ^ 2 * (#A : ℝ) ^ 3 * (#B : ℝ) ^ 3 ≤ 4 * (#A : ℝ) * #B * (#E : ℝ) ^ 2 := by
      have : (Eₘ[A, B] : ℝ) ^ 2 ≤ 4 * (∑ x ∈ P, (A.convolution B x : ℝ) ^ 2) ^ 2 := by nlinarith
      nlinarith
    have : (0 : ℝ) < 4 * #A * #B := by positivity
    nlinarith
  have hpos_lhs : 0 < c / 2 * #A * #B := mul_pos (mul_pos (half_pos hc) hApos) hBpos
  by_contra! hlt
  have : (#E : ℝ) ^ 2 < (c / 2 * #A * #B) ^ 2 := by nlinarith [(by positivity : (0 : ℝ) ≤ #E)]
  linarith

end PopularRetention

/-! ### Dependent-Choice Bipartite Three-Walk Selection -/

section BipartiteWalks

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private def bipN (B : Finset β) (E : Finset (α × β)) (a : α) : Finset β :=
  {b ∈ B | (a, b) ∈ E}

private def bipFiber (A : Finset α) (E : Finset (α × β)) (b : β) : Finset α :=
  {a ∈ A | (a, b) ∈ E}

private noncomputable def bipPoorPairs (A : Finset α) (B : Finset β) (E : Finset (α × β))
    (μ : ℝ) : Finset (α × α) :=
  {p ∈ A ×ˢ A | (#(bipN B E p.1 ∩ bipN B E p.2) : ℝ) < μ * #B}

private noncomputable def bipBadPairs (A : Finset α) (B : Finset β) (E : Finset (α × β))
    (μ : ℝ) (X : Finset α) : Finset (α × α) :=
  bipPoorPairs A B E μ ∩ (X ×ˢ X)

private lemma sum_card_bipFiber (A : Finset α) (B : Finset β) (E : Finset (α × β))
    (hE_sub : E ⊆ A ×ˢ B) :
    ∑ b ∈ B, #(bipFiber A E b) = #E := by
  have h1 : ∀ b ∈ B, #(bipFiber A E b) = #{p ∈ E | p.2 = b} := by
    intro b _
    dsimp [bipFiber]
    refine card_nbij' (fun a ↦ (a, b)) Prod.fst ?_ ?_ (fun _ _ ↦ rfl) ?_
    · intro a ha
      rw [mem_coe, mem_filter] at ha ⊢
      exact ⟨ha.2, rfl⟩
    · intro p hp
      rw [mem_coe, mem_filter] at hp ⊢
      exact ⟨(mem_product.1 (hE_sub hp.1)).1, hp.2 ▸ hp.1⟩
    · intro p hp
      rw [mem_coe, mem_filter] at hp
      exact Prod.ext rfl hp.2.symm
  rw [sum_congr rfl h1, sum_card_fiberwise_eq_card_filter, filter_eq_self.2]
  exact fun p hp ↦ (mem_product.1 (hE_sub hp)).2

private lemma sum_card_bipBadPairs_le (A : Finset α) (B : Finset β) (E : Finset (α × β))
    (μ : ℝ) (hμ : 0 ≤ μ) :
    ∑ b ∈ B, (#(bipBadPairs A B E μ (bipFiber A E b)) : ℝ) ≤ μ * (#A : ℝ) ^ 2 * #B := by
  set P := bipPoorPairs A B E μ
  have hdouble : ∑ b ∈ B, #(bipBadPairs A B E μ (bipFiber A E b)) =
      ∑ p ∈ P, #(bipN B E p.1 ∩ bipN B E p.2) := by
    have h1 : ∀ b ∈ B, #(bipBadPairs A B E μ (bipFiber A E b)) =
        #{p ∈ P | b ∈ bipN B E p.1 ∧ b ∈ bipN B E p.2} := by
      intro b hb
      congr 1
      ext ⟨a₁, a₂⟩
      simp only [bipBadPairs, bipFiber, bipN, mem_inter, mem_product, mem_filter]
      change ((a₁, a₂) ∈ P ∧ ((a₁ ∈ A ∧ (a₁, b) ∈ E) ∧ a₂ ∈ A ∧ (a₂, b) ∈ E)) ↔
        (a₁, a₂) ∈ P ∧ (b ∈ B ∧ (a₁, b) ∈ E) ∧ b ∈ B ∧ (a₂, b) ∈ E
      exact ⟨fun ⟨hp, ⟨_, h1⟩, _, h2⟩ ↦ ⟨hp, ⟨hb, h1⟩, hb, h2⟩,
        fun ⟨hp, ⟨_, h1⟩, _, h2⟩ ↦
          let hpA := mem_product.1 (mem_filter.1 hp).1
          ⟨hp, ⟨hpA.1, h1⟩, hpA.2, h2⟩⟩
    rw [sum_congr rfl h1]
    simp_rw [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [← sum_filter]
    congr 1
    ext b
    simp only [bipN, mem_filter, mem_inter]
    tauto
  calc ∑ b ∈ B, (#(bipBadPairs A B E μ (bipFiber A E b)) : ℝ)
      = ∑ p ∈ P, (#(bipN B E p.1 ∩ bipN B E p.2) : ℝ) := by exact_mod_cast hdouble
    _ ≤ ∑ _p ∈ P, μ * #B := sum_le_sum fun _ hp ↦ (mem_filter.1 hp).2.le
    _ = (#P : ℝ) * (μ * #B) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (#(A ×ˢ A) : ℝ) * (μ * #B) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_le_card (filter_subset _ _)
    _ = μ * (#A : ℝ) ^ 2 * #B := by rw [card_product, Nat.cast_mul]; ring

private lemma exists_good_bipFiber {A : Finset α} {B : Finset β} {E : Finset (α × β)} {δ : ℝ}
    (hE_sub : E ⊆ A ×ˢ B) (hB : B.Nonempty) (hδ : 0 < δ)
    (hE_card : δ * #A * #B ≤ #E) :
    ∃ X ⊆ A,
      δ ^ 2 / 2 * (#A : ℝ) ^ 2 ≤
        (#X : ℝ) ^ 2 - 8 * #(bipBadPairs A B E (δ ^ 2 / 16) X) := by
  set μ := δ ^ 2 / 16
  have hBpos : (0 : ℝ) < #B := Nat.cast_pos.2 hB.card_pos
  have hcs : δ ^ 2 * (#A : ℝ) ^ 2 * #B ≤ ∑ b ∈ B, (#(bipFiber A E b) : ℝ) ^ 2 := by
    have hsum : δ * #A * #B ≤ ∑ b ∈ B, (#(bipFiber A E b) : ℝ) := by
      have hfib : (∑ b ∈ B, (#(bipFiber A E b) : ℝ)) = #E := by
        exact_mod_cast sum_card_bipFiber A B E hE_sub
      linarith
    have hsq := mul_self_le_mul_self (by positivity) hsum
    have hcs0 := sum_mul_sq_le_sq_mul_sq B (fun _ ↦ (1 : ℝ)) (fun b ↦ (#(bipFiber A E b) : ℝ))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs0
    have : (δ * #A * #B) ^ 2 ≤ (#B : ℝ) * ∑ b ∈ B, (#(bipFiber A E b) : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hbad := sum_card_bipBadPairs_le A B E μ (by positivity)
  have hdiff : ∑ b ∈ B, (δ ^ 2 / 2 * (#A : ℝ) ^ 2) ≤
      ∑ b ∈ B, ((#(bipFiber A E b) : ℝ) ^ 2 -
        8 * #(bipBadPairs A B E μ (bipFiber A E b))) := by
    rw [sum_const, nsmul_eq_mul, sum_sub_distrib, ← mul_sum]
    dsimp [μ] at hbad ⊢
    linarith
  obtain ⟨b₀, _, hb₀_le⟩ := exists_le_of_sum_le hB hdiff
  exact ⟨bipFiber A E b₀, filter_subset _ _, hb₀_le⟩

private lemma card_bipBadPairs_eq_sum (A : Finset α) (B : Finset β) (E : Finset (α × β))
    (μ : ℝ) (X : Finset α) :
    ∑ a ∈ X, #({x ∈ X | (a, x) ∈ bipPoorPairs A B E μ}) =
      #(bipBadPairs A B E μ X) := by
  have h1 : ∀ a ∈ X, #({x ∈ X | (a, x) ∈ bipPoorPairs A B E μ}) =
      #{p ∈ bipBadPairs A B E μ X | p.1 = a} := by
    intro a ha
    refine card_nbij' (fun x ↦ (a, x)) Prod.snd ?_ ?_ (fun _ _ ↦ rfl) ?_
    · intro x hx
      rw [mem_coe, mem_filter] at hx ⊢
      exact ⟨mem_inter.2 ⟨hx.2, mem_product.2 ⟨ha, hx.1⟩⟩, rfl⟩
    · intro p hp
      rw [mem_coe, mem_filter] at hp ⊢
      have hp' := mem_inter.1 hp.1
      exact ⟨(mem_product.1 hp'.2).2, hp.2 ▸ hp'.1⟩
    · intro p hp
      rw [mem_coe, mem_filter] at hp
      exact Prod.ext hp.2.symm rfl
  rw [sum_congr rfl h1, sum_card_fiberwise_eq_card_filter, filter_eq_self.2]
  exact fun p hp ↦ (mem_product.1 (mem_inter.1 hp).2).1

/-- **Dependent-choice bipartite three-walk selection**. In any finite bipartite graph `E ⊆ A ×ˢ B`
with `A, B` nonempty and `#E ≥ δ * #A * #B` (`δ > 0`), there exist subsets `A' ⊆ X ⊆ A` with
`A'` nonempty, `#X ≥ δ / 2 * #A`, and `#A' ≥ δ / 4 * #A` such that for every `a₁, a₂ ∈ A'`, at
least `#X / 2` vertices `x ∈ X` share at least `δ ^ 2 / 16 * #B` common `E`-neighbors in `B` with
both `a₁` and `a₂`. -/
theorem exists_rich_three_walks_of_dense_bipartite {A : Finset α} {B : Finset β}
    {E : Finset (α × β)} {δ : ℝ} (hE_sub : E ⊆ A ×ˢ B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hδ : 0 < δ) (hE_card : δ * #A * #B ≤ #E) :
    ∃ A' X : Finset α,
      A' ⊆ X ∧ X ⊆ A ∧ A'.Nonempty ∧
      δ / 2 * #A ≤ #X ∧ δ / 4 * #A ≤ #A' ∧
      ∀ a₁ ∈ A', ∀ a₂ ∈ A',
        (#X : ℝ) / 2 ≤
          #({x ∈ X |
            δ ^ 2 / 16 * #B ≤ #({b ∈ B | (a₁, b) ∈ E} ∩ {b ∈ B | (x, b) ∈ E}) ∧
            δ ^ 2 / 16 * #B ≤ #({b ∈ B | (x, b) ∈ E} ∩ {b ∈ B | (a₂, b) ∈ E})}) := by
  set μ := δ ^ 2 / 16
  set P := bipPoorPairs A B E μ
  obtain ⟨X, hXA, hX_good⟩ := exists_good_bipFiber hE_sub hB hδ hE_card
  change δ ^ 2 / 2 * (#A : ℝ) ^ 2 ≤ (#X : ℝ) ^ 2 - 8 * #(bipBadPairs A B E μ X) at hX_good
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hX_sq : (δ / 2 * #A) ^ 2 < (#X : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ #(bipBadPairs A B E μ X) := Nat.cast_nonneg _
    have : (0 : ℝ) < δ ^ 2 * (#A : ℝ) ^ 2 := by positivity
    linarith
  have hX_card : δ / 2 * #A ≤ #X := by
    by_contra! hlt
    have : (#X : ℝ) ^ 2 < (δ / 2 * #A) ^ 2 := by nlinarith [(by positivity : (0 : ℝ) ≤ #X)]
    linarith
  have hXpos : (0 : ℝ) < #X := by linarith [(by positivity : 0 < δ / 2 * #A)]
  have hbad_lt : (#(bipBadPairs A B E μ X) : ℝ) < (#X : ℝ) ^ 2 / 8 := by
    have : (0 : ℝ) < δ ^ 2 / 2 * (#A : ℝ) ^ 2 := by positivity
    linarith
  set A' := {a ∈ X | (#({x ∈ X | (a, x) ∈ P}) : ℝ) < (#X : ℝ) / 4}
  have hA'X : A' ⊆ X := filter_subset _ _
  have hsdiff_le : (#X : ℝ) / 4 * #(X \ A') ≤ #(bipBadPairs A B E μ X) := by
    calc (#X : ℝ) / 4 * #(X \ A')
        = ∑ _a ∈ X \ A', (#X : ℝ) / 4 := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ X \ A', (#({x ∈ X | (a, x) ∈ P}) : ℝ) := by
          refine sum_le_sum fun a ha ↦ ?_
          rw [mem_sdiff, mem_filter, not_and, not_lt] at ha
          exact ha.2 ha.1
      _ ≤ ∑ a ∈ X, (#({x ∈ X | (a, x) ∈ P}) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ Nat.cast_nonneg _
      _ = #(bipBadPairs A B E μ X) := by exact_mod_cast card_bipBadPairs_eq_sum A B E μ X
  have hsdiff_lt : (#(X \ A') : ℝ) < (#X : ℝ) / 2 := by nlinarith
  have hA'_gt : (#X : ℝ) / 2 < #A' := by
    have : (#(X \ A') : ℝ) + #A' = #X := by exact_mod_cast card_sdiff_add_card_eq_card hA'X
    linarith
  have hA'_card : δ / 4 * #A ≤ #A' := by linarith
  have hA'_nonempty : A'.Nonempty := by rw [← card_pos, ← @Nat.cast_pos ℝ]; linarith
  refine ⟨A', X, hA'X, hXA, hA'_nonempty, hX_card, hA'_card, fun a₁ ha₁ a₂ ha₂ ↦ ?_⟩
  set U₁ := {x ∈ X | (a₁, x) ∈ P}
  set U₂ := {x ∈ X | (x, a₂) ∈ P}
  have hU₁ : (#U₁ : ℝ) < (#X : ℝ) / 4 := (mem_filter.1 ha₁).2
  have hU₂ : (#U₂ : ℝ) < (#X : ℝ) / 4 := by
    have hsymm : U₂ = {x ∈ X | (a₂, x) ∈ P} := by
      ext x
      simp only [U₂, P, bipPoorPairs, mem_filter, mem_product, inter_comm]
      tauto
    rw [hsymm]
    exact (mem_filter.1 ha₂).2
  have hunion : (#(U₁ ∪ U₂) : ℝ) < (#X : ℝ) / 2 := by
    have : (#(U₁ ∪ U₂) : ℝ) ≤ #U₁ + #U₂ := by exact_mod_cast card_union_le U₁ U₂
    linarith
  have hsub : X \ (U₁ ∪ U₂) ⊆
      {x ∈ X |
        δ ^ 2 / 16 * #B ≤ #({b ∈ B | (a₁, b) ∈ E} ∩ {b ∈ B | (x, b) ∈ E}) ∧
        δ ^ 2 / 16 * #B ≤ #({b ∈ B | (x, b) ∈ E} ∩ {b ∈ B | (a₂, b) ∈ E})} := by
    intro x hx
    rw [mem_sdiff, mem_union, not_or] at hx
    obtain ⟨hxX, hx₁, hx₂⟩ := hx
    rw [mem_filter]
    refine ⟨hxX, ?_, ?_⟩
    · rw [mem_filter, not_and] at hx₁
      have hnp := hx₁ hxX
      change (a₁, x) ∉ bipPoorPairs A B E μ at hnp
      rw [bipPoorPairs, mem_filter, mem_product, not_and, not_lt] at hnp
      exact hnp ⟨hXA (hA'X ha₁), hXA hxX⟩
    · rw [mem_filter, not_and] at hx₂
      have hnp := hx₂ hxX
      change (x, a₂) ∉ bipPoorPairs A B E μ at hnp
      rw [bipPoorPairs, mem_filter, mem_product, not_and, not_lt] at hnp
      exact hnp ⟨hXA hxX, hXA (hA'X ha₂)⟩
  have hcard_le : (#(X \ (U₁ ∪ U₂)) : ℝ) ≤
      #({x ∈ X |
        δ ^ 2 / 16 * #B ≤ #({b ∈ B | (a₁, b) ∈ E} ∩ {b ∈ B | (x, b) ∈ E}) ∧
        δ ^ 2 / 16 * #B ≤ #({b ∈ B | (x, b) ∈ E} ∩ {b ∈ B | (a₂, b) ∈ E})}) := by
    exact_mod_cast card_le_card hsub
  have hsdiff_union : (#X : ℝ) - #(U₁ ∪ U₂) ≤ #(X \ (U₁ ∪ U₂)) := by
    have hle : #X ≤ #(X \ (U₁ ∪ U₂)) + #(U₁ ∪ U₂) :=
      card_sdiff_add_card X (U₁ ∪ U₂) ▸ card_le_card subset_union_left
    have : (#X : ℝ) ≤ #(X \ (U₁ ∪ U₂)) + #(U₁ ∪ U₂) := by exact_mod_cast hle
    linarith
  linarith

end BipartiteWalks

/-! ### Polynomial Balog–Szemerédi–Gowers Theorem -/

section BalogSzemerediGowers

variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G}

@[to_additive]
private lemma card_div_mul_popular_four_le {A' X B P : Finset G} {μ : ℝ} (hμ : 0 ≤ μ)
    (hX : ∀ a₁ ∈ A', ∀ a₂ ∈ A',
      (#X : ℝ) / 2 ≤
        #({x ∈ X |
          μ * #B ≤ #({b ∈ B | a₁ * b ∈ P} ∩ {b ∈ B | x * b ∈ P}) ∧
          μ * #B ≤ #({b ∈ B | x * b ∈ P} ∩ {b ∈ B | a₂ * b ∈ P})})) :
    (#(A' / A') : ℝ) * ((#X : ℝ) / 2 * (μ * #B) ^ 2) ≤ (#P : ℝ) ^ 4 := by
  have hfiber : ∀ z ∈ A' / A',
      (#X : ℝ) / 2 * (μ * #B) ^ 2 ≤
        #({q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P) | q.1.1 / q.1.2 * (q.2.1 / q.2.2) = z}) := by
    intro z hz
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := mem_div.1 hz
    set X₀ := {x ∈ X |
      μ * #B ≤ #({b ∈ B | a₁ * b ∈ P} ∩ {b ∈ B | x * b ∈ P}) ∧
      μ * #B ≤ #({b ∈ B | x * b ∈ P} ∩ {b ∈ B | a₂ * b ∈ P})}
    set N₁ : G → Finset G := fun x ↦ {b ∈ B | a₁ * b ∈ P} ∩ {b ∈ B | x * b ∈ P}
    set N₂ : G → Finset G := fun x ↦ {b ∈ B | x * b ∈ P} ∩ {b ∈ B | a₂ * b ∈ P}
    set S := X₀.biUnion fun x ↦ ({x} : Finset G) ×ˢ (N₁ x ×ˢ N₂ x)
    have hS_card : (#X : ℝ) / 2 * (μ * #B) ^ 2 ≤ #S := by
      have hdisj : (X₀ : Set G).PairwiseDisjoint
          (fun x ↦ ({x} : Finset G) ×ˢ (N₁ x ×ˢ N₂ x)) := by
        intro x₁ _ x₂ _ hne
        simp only [Function.onFun, disjoint_left, mem_product, mem_singleton]
        rintro ⟨_, _, _⟩ ⟨rfl, _⟩ ⟨h, _⟩
        exact hne h
      have hcard_eq : (#S : ℝ) = ∑ x ∈ X₀, (#(N₁ x) : ℝ) * #(N₂ x) := by
        rw [card_biUnion hdisj, Nat.cast_sum]
        exact sum_congr rfl fun _ _ ↦ by simp [card_product]
      rw [hcard_eq]
      calc (#X : ℝ) / 2 * (μ * #B) ^ 2
          ≤ (#X₀ : ℝ) * (μ * #B) ^ 2 :=
            mul_le_mul_of_nonneg_right (hX a₁ ha₁ a₂ ha₂) (sq_nonneg _)
        _ = ∑ _x ∈ X₀, (μ * #B) ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ X₀, (#(N₁ x) : ℝ) * #(N₂ x) := by
            refine sum_le_sum fun x hx ↦ ?_
            have hx' := (mem_filter.1 hx).2
            exact sq (μ * #B) ▸ mul_le_mul hx'.1 hx'.2 (by positivity) (Nat.cast_nonneg _)
    have hinj : #S ≤ #({q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P) |
        q.1.1 / q.1.2 * (q.2.1 / q.2.2) = a₁ / a₂}) := by
      refine card_le_card_of_injOn
        (fun t ↦ ((a₁ * t.2.1, t.1 * t.2.1), (t.1 * t.2.2, a₂ * t.2.2))) ?_ ?_
      · rintro ⟨x, b₁, b₂⟩ ht
        rw [mem_coe, mem_biUnion] at ht
        obtain ⟨x', _, ht⟩ := ht
        rw [mem_product, mem_singleton, mem_product] at ht
        obtain ⟨rfl, hb₁, hb₂⟩ := ht
        have hb₁' := mem_inter.1 hb₁
        have hb₂' := mem_inter.1 hb₂
        rw [mem_coe, mem_filter, mem_product, mem_product, mem_product]
        refine ⟨⟨⟨(mem_filter.1 hb₁'.1).2, (mem_filter.1 hb₁'.2).2⟩,
          (mem_filter.1 hb₂'.1).2, (mem_filter.1 hb₂'.2).2⟩, ?_⟩
        rw [mul_div_mul_right_eq_div, mul_div_mul_right_eq_div, div_mul_div_cancel]
      · rintro ⟨x₁, b₁, b₂⟩ _ ⟨x₂, c₁, c₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        have hb₁ : b₁ = c₁ := mul_left_cancel h.1.1
        have hb₂ : b₂ = c₂ := mul_left_cancel h.2.2
        subst hb₁ hb₂
        have hx : x₁ = x₂ := mul_right_cancel h.1.2
        subst hx
        rfl
    exact hS_card.trans (by exact_mod_cast hinj)
  calc (#(A' / A') : ℝ) * ((#X : ℝ) / 2 * (μ * #B) ^ 2)
      = ∑ _z ∈ A' / A', (#X : ℝ) / 2 * (μ * #B) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ z ∈ A' / A',
          (#({q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P) | q.1.1 / q.1.2 * (q.2.1 / q.2.2) = z}) : ℝ) :=
        sum_le_sum hfiber
    _ = (#({q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P) |
          q.1.1 / q.1.2 * (q.2.1 / q.2.2) ∈ A' / A'}) : ℝ) := by
        exact_mod_cast sum_card_fiberwise_eq_card_filter ..
    _ ≤ (#((P ×ˢ P) ×ˢ (P ×ˢ P)) : ℝ) := by exact_mod_cast card_le_card (filter_subset _ _)
    _ = (#P : ℝ) ^ 4 := by simp only [card_product, Nat.cast_mul]; ring

/-- **Polynomial Balog–Szemerédi–Gowers theorem (asymmetric form)**. In a commutative group `G`, if
nonempty finite subsets `A, B ⊆ G` satisfy `Eₘ[A, B] ^ 2 ≥ c ^ 2 * #A ^ 3 * #B ^ 3` with `c > 0`,
then there exists a nonempty subset `A' ⊆ A` with `#A' ≥ c / 8 * #A`,
`#(A' / A') ≤ 2 ^ 19 / c ^ 9 * #A`, and `#(A' * A') ≤ 2 ^ 41 / c ^ 19 * #A`. -/
@[to_additive
/-- **Polynomial Balog–Szemerédi–Gowers theorem (asymmetric additive form)**. In a commutative
additive group `G`, if nonempty finite subsets `A, B ⊆ G` satisfy
`E[A, B] ^ 2 ≥ c ^ 2 * #A ^ 3 * #B ^ 3` with `c > 0`, then there exists a nonempty subset `A' ⊆ A`
with `#A' ≥ c / 8 * #A`, `#(A' - A') ≤ 2 ^ 19 / c ^ 9 * #A`, and
`#(A' + A') ≤ 2 ^ 41 / c ^ 19 * #A`. -/]
theorem balog_szemeredi_gowers_div_and_mul (hA : A.Nonempty) (hB : B.Nonempty) {c : ℝ}
    (hc : 0 < c) (hE : c ^ 2 * (#A : ℝ) ^ 3 * (#B : ℝ) ^ 3 ≤ (Eₘ[A, B] : ℝ) ^ 2) :
    ∃ A' ⊆ A,
      A'.Nonempty ∧
      c / 8 * #A ≤ #A' ∧
      (#(A' / A') : ℝ) ≤ 2 ^ 19 / c ^ 9 * #A ∧
      (#(A' * A') : ℝ) ≤ 2 ^ 41 / c ^ 19 * #A := by
  set θ := (Eₘ[A, B] : ℝ) / (2 * #A * #B)
  set P := popularMulset A B θ
  set E := (A ×ˢ B).filter fun p ↦ p.1 * p.2 ∈ P
  have hP_sq := sq_mul_card_popularMulset_sq_le hA hB hE
  have hE_card := div_two_mul_card_le_card_popularEdges hA hB hc hE
  obtain ⟨A', X, hA'X, hXA, hA'_ne, hX_card, hA'_card, hwalks⟩ :=
    exists_rich_three_walks_of_dense_bipartite (filter_subset _ _) hA hB (half_pos hc) hE_card
  have hA'A : A' ⊆ A := hA'X.trans hXA
  have hA'_card' : c / 8 * #A ≤ #A' := by linarith
  have hX_card' : c / 4 * #A ≤ #X := by linarith
  have hwalks' : ∀ a₁ ∈ A', ∀ a₂ ∈ A',
      (#X : ℝ) / 2 ≤
        #({x ∈ X |
          c ^ 2 / 64 * #B ≤ #({b ∈ B | a₁ * b ∈ P} ∩ {b ∈ B | x * b ∈ P}) ∧
          c ^ 2 / 64 * #B ≤ #({b ∈ B | x * b ∈ P} ∩ {b ∈ B | a₂ * b ∈ P})}) := by
    intro a₁ ha₁ a₂ ha₂
    have hw := hwalks a₁ ha₁ a₂ ha₂
    have hmu : (c / 2) ^ 2 / 16 = c ^ 2 / 64 := by ring
    have hN : ∀ u ∈ A, {b ∈ B | (u, b) ∈ E} = {b ∈ B | u * b ∈ P} := fun u hu ↦ by
      ext b
      simp only [E, mem_filter, mem_product]
      exact ⟨fun ⟨hb, _, hp⟩ ↦ ⟨hb, hp⟩, fun ⟨hb, hp⟩ ↦ ⟨hb, ⟨hu, hb⟩, hp⟩⟩
    have hset : {x ∈ X |
          (c / 2) ^ 2 / 16 * #B ≤ #({b ∈ B | (a₁, b) ∈ E} ∩ {b ∈ B | (x, b) ∈ E}) ∧
          (c / 2) ^ 2 / 16 * #B ≤ #({b ∈ B | (x, b) ∈ E} ∩ {b ∈ B | (a₂, b) ∈ E})} =
        {x ∈ X |
          c ^ 2 / 64 * #B ≤ #({b ∈ B | a₁ * b ∈ P} ∩ {b ∈ B | x * b ∈ P}) ∧
          c ^ 2 / 64 * #B ≤ #({b ∈ B | x * b ∈ P} ∩ {b ∈ B | a₂ * b ∈ P})} := by
      ext x
      rw [mem_filter, mem_filter]
      refine and_congr_right fun hxX ↦ ?_
      rw [hmu, hN a₁ (hA'A ha₁), hN x (hXA hxX), hN a₂ (hA'A ha₂)]
    rwa [← hset]
  have hfour := card_div_mul_popular_four_le (by positivity) hwalks'
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hBpos : (0 : ℝ) < #B := Nat.cast_pos.2 hB.card_pos
  have hdiv_bound : (#(A' / A') : ℝ) ≤ 2 ^ 19 / c ^ 9 * #A := by
    have hP4 : c ^ 4 * (#P : ℝ) ^ 4 ≤ 16 * (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 := by
      have hsq := mul_self_le_mul_self (by positivity) hP_sq
      linarith
    have hlow : c ^ 5 / 2 ^ 15 * #A * (#B : ℝ) ^ 2 ≤ (#X : ℝ) / 2 * (c ^ 2 / 64 * #B) ^ 2 :=
      calc c ^ 5 / 2 ^ 15 * #A * (#B : ℝ) ^ 2
          = (c / 4 * #A) / 2 * (c ^ 2 / 64 * #B) ^ 2 := by ring
        _ ≤ (#X : ℝ) / 2 * (c ^ 2 / 64 * #B) ^ 2 := by gcongr
    have h1 := (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg _)).trans hfour
    have h2 : (#(A' / A') : ℝ) * c ^ 9 * #A * (#B : ℝ) ^ 2 ≤
        2 ^ 19 * (#A : ℝ) ^ 2 * (#B : ℝ) ^ 2 := by
      have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c ^ 4 * 2 ^ 15)
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [(by positivity : (0 : ℝ) < #A * (#B : ℝ) ^ 2)]
  have hmul_bound : (#(A' * A') : ℝ) ≤ 2 ^ 41 / c ^ 19 * #A := by
    have hruzsa : (#(A' * A') : ℝ) * #A' ≤ (#(A' / A') : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast ruzsa_triangle_inequality_mul_div_div A' A' A'
    have hdiv_sq : (#(A' / A') : ℝ) ^ 2 ≤ (2 ^ 19 / c ^ 9 * #A) ^ 2 := by
      have hsq := mul_self_le_mul_self (Nat.cast_nonneg _) hdiv_bound
      linarith
    have h3 : (#(A' * A') : ℝ) * (c / 8 * #A) ≤ (2 ^ 19 / c ^ 9 * #A) ^ 2 :=
      (mul_le_mul_of_nonneg_left hA'_card' (Nat.cast_nonneg _)).trans (hruzsa.trans hdiv_sq)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h3' := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 8 * c ^ 18)
    have h4 : (8 * c ^ 18) * ((#(A' * A') : ℝ) * (c / 8 * #A)) =
        (#(A' * A') : ℝ) * c ^ 19 * #A := by ring
    have h5 : (8 * c ^ 18) * (2 ^ 19 / c ^ 9 * #A) ^ 2 = 2 ^ 41 * (#A : ℝ) ^ 2 := by
      field_simp; ring
    rw [h4, h5] at h3'
    nlinarith
  exact ⟨A', hA'A, hA'_ne, hA'_card', hdiv_bound, hmul_bound⟩

/-- **Polynomial Balog–Szemerédi–Gowers theorem (symmetric self-energy form)**. In a commutative
group `G`, if a nonempty finite subset `A ⊆ G` satisfies `Eₘ[A] ≥ c * #A ^ 3` with `c > 0`, then
there exists a nonempty subset `A' ⊆ A` with `#A' ≥ c / 8 * #A`,
`#(A' / A') ≤ 2 ^ 19 / c ^ 9 * #A`, and `#(A' * A') ≤ 2 ^ 41 / c ^ 19 * #A`. -/
@[to_additive balog_szemeredi_gowers_self_add
/-- **Polynomial Balog–Szemerédi–Gowers theorem (symmetric additive self-energy form)**. In a
commutative additive group `G`, if a nonempty finite subset `A ⊆ G` satisfies
`E[A] ≥ c * #A ^ 3` with `c > 0`, then there exists a nonempty subset `A' ⊆ A` with
`#A' ≥ c / 8 * #A`, `#(A' - A') ≤ 2 ^ 19 / c ^ 9 * #A`, and
`#(A' + A') ≤ 2 ^ 41 / c ^ 19 * #A`. -/]
theorem balog_szemeredi_gowers_self (hA : A.Nonempty) {c : ℝ}
    (hc : 0 < c) (hE : c * (#A : ℝ) ^ 3 ≤ Eₘ[A]) :
    ∃ A' ⊆ A,
      A'.Nonempty ∧
      c / 8 * #A ≤ #A' ∧
      (#(A' / A') : ℝ) ≤ 2 ^ 19 / c ^ 9 * #A ∧
      (#(A' * A') : ℝ) ≤ 2 ^ 41 / c ^ 19 * #A := by
  refine balog_szemeredi_gowers_div_and_mul hA hA hc ?_
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hsq := mul_self_le_mul_self (by positivity) hE
  linarith

end BalogSzemerediGowers

end Finset
