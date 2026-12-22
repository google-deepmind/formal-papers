module

public import PaperLib.GroupTheory.SubgroupGrowth.Defs
public import Mathlib.GroupTheory.Rank

import Mathlib.Data.ZMod.QuotientRing
import TauCeti.GroupTheory.Finiteness

/-!
# Marshall Hall's Theorem, Functoriality, and Two-Way Finite-Index Subgroup Transfer

Structural and quantitative subgroup growth theory on groups `G` built upon
`PaperLib.GroupTheory.SubgroupGrowth.Defs`: Marshall Hall's finiteness theorem and factorial
rank bounds, isomorphism equivalences on all four exact and cumulative slices, surjective
homomorphism pullback embeddings and monotonicity bounds, two-way quantitative finite-index
subgroup transfer via subgroup inclusion and partial left-coset lifts, and `[Nontrivial]` witnesses
on `Multiplicative ℤ` and `ℕ → Multiplicative (ZMod 2)`.

## Main declarations

- `Group.natCard_perm_fixed_eq_factorial_pred`, `Group.card_hom_perm_le_factorial_pow_rank`,
  `Group.exists_injective_subgroupsOfIndex_prod_perm_hom`, `Group.instHasFiniteSubgroupGrowthOfFG`,
  `Group.factorial_pred_mul_subgroupGrowth_le_card_hom`,
  `Group.factorial_pred_mul_subgroupGrowth_le_pow_rank`,
  `Group.subgroupGrowth_le_mul_factorial_pow_rank_sub_one`.
- `MulEquiv.subgroupsOfIndexEquiv`, `MulEquiv.subgroupsOfIndexLeEquiv`,
  `MulEquiv.normalSubgroupsOfIndexEquiv`, `MulEquiv.normalSubgroupsOfIndexLeEquiv`,
  `Group.subgroupGrowth_congr`, `Group.cumulSubgroupGrowth_congr`,
  `Group.normalSubgroupGrowth_congr`, `Group.cumulNormalSubgroupGrowth_congr`,
  `Group.hasFiniteSubgroupGrowth_congr`.
- `Group.comapSubgroupsOfIndexEmb`, `Group.comapSubgroupsOfIndexLeEmb`,
  `Group.comapNormalSubgroupsOfIndexEmb`, `Group.comapNormalSubgroupsOfIndexLeEmb`,
  `Group.HasFiniteSubgroupGrowth.of_surjective`, `Group.subgroupGrowth_le_of_surjective`,
  `Group.cumulSubgroupGrowth_le_of_surjective`, `Group.normalSubgroupGrowth_le_of_surjective`,
  `Group.cumulNormalSubgroupGrowth_le_of_surjective`.
- `Group.mapSubtypeSubgroupsOfIndexEmb`, `Group.mapSubtypeSubgroupsOfIndexLeEmb`,
  `Group.subgroupOf_mem_subgroupsOfIndexLe`, `Group.restrictSubgroupOfIndexLe`,
  `Group.partialCosetLift`, `Group.partialCosetLift_eq_none_iff`,
  `Group.partialCosetLift_eq_some_of_mem`, `Group.mul_mem_iff_partialCosetLift_eq_some`,
  `Group.finiteIndexSubgroupLiftCode`, `Group.injective_finiteIndexSubgroupLiftCode`,
  `Group.hasFiniteSubgroupGrowth_iff_of_finiteIndex`, `Group.subgroupGrowth_subgroup_le`,
  `Group.cumulSubgroupGrowth_subgroup_le`, `Group.cumulSubgroupGrowth_le_mul_pow_of_finiteIndex`.
- `Group.eq_zmultiples_of_index_eq`, `Group.subgroupsOfIndex_multiplicative_int`,
  `Group.normalSubgroupsOfIndex_multiplicative_int`, `Group.subgroupGrowth_multiplicative_int`,
  `Group.normalSubgroupGrowth_multiplicative_int`, `Group.cumulSubgroupGrowth_multiplicative_int`,
  `Group.cumulNormalSubgroupGrowth_multiplicative_int`,
  `Group.infinite_subgroupsOfIndex_two_pi_nat_zmod_two`,
  `Group.not_hasFiniteSubgroupGrowth_pi_nat_zmod_two`.
-/
public section

namespace Group

/-! ### Marshall Hall's Finiteness Theorem and Factorial Rank Bound -/

section MarshallHall
private def permFixedEquivPermCompl {n : ℕ} (x₀ : Fin n) :
    {σ : Equiv.Perm (Fin n) // σ x₀ = x₀} ≃ Equiv.Perm {x : Fin n // x ≠ x₀} where
  toFun σ :=
    { toFun := fun x ↦ ⟨σ.val x.val, fun h ↦ x.property (σ.val.injective (h.trans σ.property.symm))⟩
      invFun := fun x ↦ ⟨σ.val.symm x.val, fun h ↦
        x.property ((σ.val.apply_symm_apply x.val).symm.trans
          ((congrArg σ.val h).trans σ.property))⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun x ↦ by ext; simp }
  invFun τ :=
    ⟨{ toFun := fun x ↦ if hx : x = x₀ then x₀ else (τ ⟨x, hx⟩).val
       invFun := fun x ↦ if hx : x = x₀ then x₀ else (τ.symm ⟨x, hx⟩).val
       left_inv := fun x ↦ by by_cases hx : x = x₀ <;> simp [hx, (τ ⟨x, _⟩).property]
       right_inv := fun x ↦ by by_cases hx : x = x₀ <;> simp [hx, (τ.symm ⟨x, _⟩).property] },
     by simp⟩
  left_inv σ := by ext x; by_cases hx : x = x₀ <;> simp [hx, σ.property]
  right_inv τ := by ext x; simp [x.property]

/-- The point stabilizer of any `x₀ : Fin n` in `Equiv.Perm (Fin n)` has cardinality `(n - 1)!`. -/
theorem natCard_perm_fixed_eq_factorial_pred {n : ℕ} (x₀ : Fin n) :
    Nat.card {σ : Equiv.Perm (Fin n) // σ x₀ = x₀} = (n - 1).factorial := by
  rw [Nat.card_congr (permFixedEquivPermCompl x₀), Nat.card_eq_fintype_card, Fintype.card_perm]
  have : Unique {x : Fin n // x = x₀} := ⟨⟨⟨x₀, rfl⟩⟩, fun y ↦ Subtype.ext y.property⟩
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

private noncomputable def pointedQuotientEquivFin {G : Type*} [Group G] {n : ℕ} (hn : n ≠ 0)
    (H : ↥(subgroupsOfIndex G n)) : G ⧸ H.val ≃ Fin n :=
  have : H.val.FiniteIndex := finiteIndex_of_mem_subgroupsOfIndex hn H.property
  let e₀ : G ⧸ H.val ≃ Fin n := Finite.equivFinOfCardEq (mem_subgroupsOfIndex_iff.mp H.property)
  e₀.trans (Equiv.swap (e₀ ((1 : G) : G ⧸ H.val)) ⟨0, Nat.pos_of_ne_zero hn⟩)

private lemma pointedQuotientEquivFin_one {G : Type*} [Group G] {n : ℕ} (hn : n ≠ 0)
    (H : ↥(subgroupsOfIndex G n)) :
    pointedQuotientEquivFin hn H ((1 : G) : G ⧸ H.val) = ⟨0, Nat.pos_of_ne_zero hn⟩ := by
  simp [pointedQuotientEquivFin]

private noncomputable def marshallHallHom {G : Type*} [Group G] {n : ℕ} (hn : n ≠ 0)
    (p : ↥(subgroupsOfIndex G n) ×
      {σ : Equiv.Perm (Fin n) // σ ⟨0, Nat.pos_of_ne_zero hn⟩ = ⟨0, Nat.pos_of_ne_zero hn⟩}) :
    G →* Equiv.Perm (Fin n) :=
  let γ : G ⧸ p.1.val ≃ Fin n := (pointedQuotientEquivFin hn p.1).trans p.2.val
  { toFun := fun g ↦ γ.symm.trans ((MulAction.toPerm g).trans γ)
    map_one' := by ext y; simp [MulAction.toPerm_apply]
    map_mul' := fun g₁ g₂ ↦ by ext y; simp [MulAction.toPerm_apply, mul_smul] }

private lemma marshallHallHom_apply_basepoint {G : Type*} [Group G] {n : ℕ} (hn : n ≠ 0)
    (p : ↥(subgroupsOfIndex G n) ×
      {σ : Equiv.Perm (Fin n) // σ ⟨0, Nat.pos_of_ne_zero hn⟩ = ⟨0, Nat.pos_of_ne_zero hn⟩})
    (g : G) : marshallHallHom hn p g ⟨0, Nat.pos_of_ne_zero hn⟩ =
      p.2.val (pointedQuotientEquivFin hn p.1 (g : G ⧸ p.1.val)) := by
  let x₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let γ : G ⧸ p.1.val ≃ Fin n := (pointedQuotientEquivFin hn p.1).trans p.2.val
  have hγ1 : γ ((1 : G) : G ⧸ p.1.val) = x₀ := by
    change p.2.val (pointedQuotientEquivFin hn p.1 ((1 : G) : G ⧸ p.1.val)) = x₀
    rw [pointedQuotientEquivFin_one, p.2.property]
  have hsymm : γ.symm x₀ = ((1 : G) : G ⧸ p.1.val) := by rw [← hγ1, γ.symm_apply_apply]
  have hsmul : g • ((1 : G) : G ⧸ p.1.val) = (g : G ⧸ p.1.val) := by
    change ((g * 1 : G) : G ⧸ p.1.val) = (g : G ⧸ p.1.val); rw [mul_one]
  change γ (g • γ.symm x₀) = p.2.val (pointedQuotientEquivFin hn p.1 (g : G ⧸ p.1.val))
  rw [hsymm, hsmul]; rfl

/-- For any group `G` and `n ≠ 0`, `↥(subgroupsOfIndex G n) × {σ : Perm (Fin n) // σ x₀ = x₀}`
injects into `G →* Equiv.Perm (Fin n)` via pointed left coset actions. -/
theorem exists_injective_subgroupsOfIndex_prod_perm_hom (G : Type*) [Group G] {n : ℕ} (hn : n ≠ 0) :
    ∃ ι : ↥(subgroupsOfIndex G n) ×
        {σ : Equiv.Perm (Fin n) // σ ⟨0, Nat.pos_of_ne_zero hn⟩ = ⟨0, Nat.pos_of_ne_zero hn⟩} →
        (G →* Equiv.Perm (Fin n)), Function.Injective ι := by
  refine ⟨marshallHallHom hn, ?_⟩
  rintro ⟨H₁, σ₁⟩ ⟨H₂, σ₂⟩ hφ
  have hbase : ∀ g : G, σ₁.val (pointedQuotientEquivFin hn H₁ (g : G ⧸ H₁.val)) =
      σ₂.val (pointedQuotientEquivFin hn H₂ (g : G ⧸ H₂.val)) := fun g ↦ by
    rw [← marshallHallHom_apply_basepoint hn (H₁, σ₁) g,
      ← marshallHallHom_apply_basepoint hn (H₂, σ₂) g, hφ]
  have hmem : ∀ (H : ↥(subgroupsOfIndex G n)) (σ : Equiv.Perm (Fin n)),
      σ ⟨0, Nat.pos_of_ne_zero hn⟩ = ⟨0, Nat.pos_of_ne_zero hn⟩ → ∀ g : G,
      g ∈ H.val ↔ σ (pointedQuotientEquivFin hn H (g : G ⧸ H.val)) =
        ⟨0, Nat.pos_of_ne_zero hn⟩ := by
    intro H σ hσ g
    rw [← hσ, σ.injective.eq_iff, ← pointedQuotientEquivFin_one hn H,
      (pointedQuotientEquivFin hn H).injective.eq_iff, QuotientGroup.eq]; simp
  have hH : H₁ = H₂ := by
    ext g; rw [hmem H₁ σ₁.val σ₁.property g, hmem H₂ σ₂.val σ₂.property g, hbase g]
  subst hH; refine Prod.ext rfl (Subtype.ext (Equiv.ext fun y ↦ ?_))
  obtain ⟨q, rfl⟩ := (pointedQuotientEquivFin hn H₁).surjective y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact hbase g

/-- Marshall Hall's theorem: every finitely generated group has finite subgroup growth. -/
instance instHasFiniteSubgroupGrowthOfFG {G : Type*} [Group G] [Group.FG G] :
    HasFiniteSubgroupGrowth G where
  finite_subgroupsOfIndex {n} hn := by
    obtain ⟨ι, hι⟩ := exists_injective_subgroupsOfIndex_prod_perm_hom G hn
    exact Set.finite_coe_iff.mp
      (Finite.of_injective (fun H ↦ ι (H, ⟨1, rfl⟩)) fun _ _ h ↦ congrArg Prod.fst (hι h))

/-- Quantitative Marshall Hall inequality `(n - 1)! * a_n(G) ≤ |Hom(G, S_n)|`. -/
theorem factorial_pred_mul_subgroupGrowth_le_card_hom (G : Type*) [Group G] [Group.FG G] (n : ℕ) :
    (n - 1).factorial * subgroupGrowth G n ≤ Nat.card (G →* Equiv.Perm (Fin n)) := by
  by_cases hn : n = 0
  · simp [hn]
  · obtain ⟨ι, hι⟩ := exists_injective_subgroupsOfIndex_prod_perm_hom G hn
    rw [subgroupGrowth_of_ne_zero hn,
      ← natCard_perm_fixed_eq_factorial_pred (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n),
      mul_comm, ← Nat.card_prod]
    exact Nat.card_le_card_of_injective ι hι

/-- For a finitely generated group `G`, `|Hom(G, S_n)| ≤ (n!) ^ Group.rank G`. -/
theorem card_hom_perm_le_factorial_pow_rank (G : Type*) [Group G] [Group.FG G] (n : ℕ) :
    Nat.card (G →* Equiv.Perm (Fin n)) ≤ (n.factorial) ^ Group.rank G := by
  obtain ⟨S, hScard, hSgen⟩ := Group.rank_spec G
  have hres : Function.Injective (fun (φ : G →* Equiv.Perm (Fin n)) (s : ↥S) ↦ φ s.val) :=
    fun φ₁ φ₂ h ↦ by
      have htop : (⊤ : Subgroup G) ≤ MonoidHom.eqLocus φ₁ φ₂ := by
        rw [← hSgen, Subgroup.closure_le]; exact fun s hs ↦ congrFun h ⟨s, hs⟩
      exact MonoidHom.ext fun g ↦ htop (Subgroup.mem_top g)
  refine (Nat.card_le_card_of_injective _ hres).trans_eq ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_coe, hScard]

/-- Quantitative Marshall Hall inequality `(n - 1)! * a_n(G) ≤ (n!) ^ Group.rank G`. -/
theorem factorial_pred_mul_subgroupGrowth_le_pow_rank (G : Type*) [Group G] [Group.FG G] (n : ℕ) :
    (n - 1).factorial * subgroupGrowth G n ≤ (n.factorial) ^ Group.rank G :=
  (factorial_pred_mul_subgroupGrowth_le_card_hom G n).trans
    (card_hom_perm_le_factorial_pow_rank G n)

/-- Marshall Hall's subgroup growth rank bound: `a_n(G) ≤ n * (n!) ^ (Group.rank G - 1)`. -/
theorem subgroupGrowth_le_mul_factorial_pow_rank_sub_one (G : Type*) [Group G] [Group.FG G]
    [Nontrivial G] (n : ℕ) :
    subgroupGrowth G n ≤ n * (n.factorial) ^ (Group.rank G - 1) := by
  by_cases hn : n = 0
  · simp [hn]
  · have hrank : 0 < Group.rank G := Group.rank_pos G
    have hpow : (n.factorial) ^ Group.rank G =
        (n - 1).factorial * (n * (n.factorial) ^ (Group.rank G - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hrank, pow_succ']
      nth_rw 1 [← Nat.mul_factorial_pred hn]; ring
    have hle := factorial_pred_mul_subgroupGrowth_le_pow_rank G n
    rw [hpow] at hle; exact Nat.le_of_mul_le_mul_left hle (Nat.factorial_pos (n - 1))
end MarshallHall

/-! ### Isomorphism Invariance and Surjective Pullback -/

section IsomorphismInvariance
section Pair
variable {G H : Type*} [Group G] [Group H]

/-- A group isomorphism `e : G ≃* H` induces a bijection between the index-`n` subgroup slices. -/
def _root_.MulEquiv.subgroupsOfIndexEquiv (e : G ≃* H) (n : ℕ) :
    ↥(subgroupsOfIndex G n) ≃ ↥(subgroupsOfIndex H n) where
  toFun K := ⟨K.val.map (e : G →* H), by simp [mem_subgroupsOfIndex_iff.mp K.property]⟩
  invFun L := ⟨L.val.map (e.symm : H →* G), by simp [mem_subgroupsOfIndex_iff.mp L.property]⟩
  left_inv K := by ext x; simp [Subgroup.map_map]
  right_inv L := by ext y; simp [Subgroup.map_map]

/-- Definitional unfolding of `MulEquiv.subgroupsOfIndexEquiv`. -/
theorem _root_.MulEquiv.subgroupsOfIndexEquiv_def (e : G ≃* H) (n : ℕ) :
    e.subgroupsOfIndexEquiv n =
      { toFun := fun K ↦ ⟨K.val.map (e : G →* H), by simp [mem_subgroupsOfIndex_iff.mp K.property]⟩
        invFun := fun L ↦ ⟨L.val.map (e.symm : H →* G),
          by simp [mem_subgroupsOfIndex_iff.mp L.property]⟩
        left_inv := fun K ↦ by ext x; simp [Subgroup.map_map]
        right_inv := fun L ↦ by ext y; simp [Subgroup.map_map] } := by
  rw [MulEquiv.subgroupsOfIndexEquiv]

/-- Underlying subgroup image under `MulEquiv.subgroupsOfIndexEquiv`. -/
@[simp, grind =] theorem _root_.MulEquiv.subgroupsOfIndexEquiv_apply (e : G ≃* H) (n : ℕ)
    (K : ↥(subgroupsOfIndex G n)) :
    (e.subgroupsOfIndexEquiv n K : Subgroup H) = K.val.map (e : G →* H) := by rfl

/-- Underlying subgroup image under `(MulEquiv.subgroupsOfIndexEquiv e n).symm`. -/
@[simp, grind =] theorem _root_.MulEquiv.subgroupsOfIndexEquiv_symm_apply (e : G ≃* H) (n : ℕ)
    (L : ↥(subgroupsOfIndex H n)) :
    ((e.subgroupsOfIndexEquiv n).symm L : Subgroup G) = L.val.map (e.symm : H →* G) := by rfl

/-- Compatibility of `MulEquiv.subgroupsOfIndexEquiv` with inversion of group isomorphisms. -/
theorem _root_.MulEquiv.subgroupsOfIndexEquiv_symm (e : G ≃* H) (n : ℕ) :
    (e.subgroupsOfIndexEquiv n).symm = e.symm.subgroupsOfIndexEquiv n := by rfl

/-- A group isomorphism `e : G ≃* H` induces a bijection on cumulative subgroup slices up to `N`. -/
def _root_.MulEquiv.subgroupsOfIndexLeEquiv (e : G ≃* H) (N : ℕ) :
    ↥(subgroupsOfIndexLe G N) ≃ ↥(subgroupsOfIndexLe H N) where
  toFun K := ⟨K.val.map (e : G →* H), by simp [mem_subgroupsOfIndexLe_iff.mp K.property]⟩
  invFun L := ⟨L.val.map (e.symm : H →* G), by simp [mem_subgroupsOfIndexLe_iff.mp L.property]⟩
  left_inv K := by ext x; simp [Subgroup.map_map]
  right_inv L := by ext y; simp [Subgroup.map_map]

/-- Definitional unfolding of `MulEquiv.subgroupsOfIndexLeEquiv`. -/
theorem _root_.MulEquiv.subgroupsOfIndexLeEquiv_def (e : G ≃* H) (N : ℕ) :
    e.subgroupsOfIndexLeEquiv N =
      { toFun := fun K ↦ ⟨K.val.map (e : G →* H),
        by simp [mem_subgroupsOfIndexLe_iff.mp K.property]⟩
        invFun := fun L ↦ ⟨L.val.map (e.symm : H →* G),
          by simp [mem_subgroupsOfIndexLe_iff.mp L.property]⟩
        left_inv := fun K ↦ by ext x; simp [Subgroup.map_map]
        right_inv := fun L ↦ by ext y; simp [Subgroup.map_map] } := by
  rw [MulEquiv.subgroupsOfIndexLeEquiv]

/-- Underlying subgroup image under `MulEquiv.subgroupsOfIndexLeEquiv`. -/
@[simp, grind =] theorem _root_.MulEquiv.subgroupsOfIndexLeEquiv_apply (e : G ≃* H) (N : ℕ)
    (K : ↥(subgroupsOfIndexLe G N)) :
    (e.subgroupsOfIndexLeEquiv N K : Subgroup H) = K.val.map (e : G →* H) := by rfl

/-- Underlying subgroup image under `(MulEquiv.subgroupsOfIndexLeEquiv e N).symm`. -/
@[simp, grind =] theorem _root_.MulEquiv.subgroupsOfIndexLeEquiv_symm_apply (e : G ≃* H) (N : ℕ)
    (L : ↥(subgroupsOfIndexLe H N)) :
    ((e.subgroupsOfIndexLeEquiv N).symm L : Subgroup G) = L.val.map (e.symm : H →* G) := by rfl

/-- Compatibility of `MulEquiv.subgroupsOfIndexLeEquiv` with inversion of group isomorphisms. -/
theorem _root_.MulEquiv.subgroupsOfIndexLeEquiv_symm (e : G ≃* H) (N : ℕ) :
    (e.subgroupsOfIndexLeEquiv N).symm = e.symm.subgroupsOfIndexLeEquiv N := by rfl

/-- A group isomorphism `e : G ≃* H` induces a bijection on index-`n` normal subgroup slices. -/
def _root_.MulEquiv.normalSubgroupsOfIndexEquiv (e : G ≃* H) (n : ℕ) :
    ↥(normalSubgroupsOfIndex G n) ≃ ↥(normalSubgroupsOfIndex H n) where
  toFun K := ⟨K.val.map (e : G →* H), mem_normalSubgroupsOfIndex_iff.mpr
    ⟨(mem_normalSubgroupsOfIndex_iff.mp K.property).1.map _ e.surjective,
      by simp [(mem_normalSubgroupsOfIndex_iff.mp K.property).2]⟩⟩
  invFun L := ⟨L.val.map (e.symm : H →* G), mem_normalSubgroupsOfIndex_iff.mpr
    ⟨(mem_normalSubgroupsOfIndex_iff.mp L.property).1.map _ e.symm.surjective,
      by simp [(mem_normalSubgroupsOfIndex_iff.mp L.property).2]⟩⟩
  left_inv K := by ext x; simp [Subgroup.map_map]
  right_inv L := by ext y; simp [Subgroup.map_map]

/-- Definitional unfolding of `MulEquiv.normalSubgroupsOfIndexEquiv`. -/
theorem _root_.MulEquiv.normalSubgroupsOfIndexEquiv_def (e : G ≃* H) (n : ℕ) :
    e.normalSubgroupsOfIndexEquiv n =
      { toFun := fun K ↦ ⟨K.val.map (e : G →* H), mem_normalSubgroupsOfIndex_iff.mpr
          ⟨(mem_normalSubgroupsOfIndex_iff.mp K.property).1.map _ e.surjective,
            by simp [(mem_normalSubgroupsOfIndex_iff.mp K.property).2]⟩⟩
        invFun := fun L ↦ ⟨L.val.map (e.symm : H →* G), mem_normalSubgroupsOfIndex_iff.mpr
          ⟨(mem_normalSubgroupsOfIndex_iff.mp L.property).1.map _ e.symm.surjective,
            by simp [(mem_normalSubgroupsOfIndex_iff.mp L.property).2]⟩⟩
        left_inv := fun K ↦ by ext x; simp [Subgroup.map_map]
        right_inv := fun L ↦ by ext y; simp [Subgroup.map_map] } := by
  rw [MulEquiv.normalSubgroupsOfIndexEquiv]

/-- Underlying subgroup image under `MulEquiv.normalSubgroupsOfIndexEquiv`. -/
@[simp, grind =] theorem _root_.MulEquiv.normalSubgroupsOfIndexEquiv_apply (e : G ≃* H) (n : ℕ)
    (K : ↥(normalSubgroupsOfIndex G n)) :
    (e.normalSubgroupsOfIndexEquiv n K : Subgroup H) = K.val.map (e : G →* H) := by rfl

/-- Underlying subgroup image under `(MulEquiv.normalSubgroupsOfIndexEquiv e n).symm`. -/
@[simp, grind =] theorem _root_.MulEquiv.normalSubgroupsOfIndexEquiv_symm_apply (e : G ≃* H)
    (n : ℕ) (L : ↥(normalSubgroupsOfIndex H n)) :
    ((e.normalSubgroupsOfIndexEquiv n).symm L : Subgroup G) = L.val.map (e.symm : H →* G) := by rfl

/-- Compatibility of `MulEquiv.normalSubgroupsOfIndexEquiv` with inversion of group isomorphisms. -/
theorem _root_.MulEquiv.normalSubgroupsOfIndexEquiv_symm (e : G ≃* H) (n : ℕ) :
    (e.normalSubgroupsOfIndexEquiv n).symm = e.symm.normalSubgroupsOfIndexEquiv n := by rfl

/-- A group isomorphism `e : G ≃* H` induces a bijection on cumulative normal subgroup slices. -/
def _root_.MulEquiv.normalSubgroupsOfIndexLeEquiv (e : G ≃* H) (N : ℕ) :
    ↥(normalSubgroupsOfIndexLe G N) ≃ ↥(normalSubgroupsOfIndexLe H N) where
  toFun K := ⟨K.val.map (e : G →* H), mem_normalSubgroupsOfIndexLe_iff.mpr
    ⟨(mem_normalSubgroupsOfIndexLe_iff.mp K.property).1.map _ e.surjective,
      by simp [(mem_normalSubgroupsOfIndexLe_iff.mp K.property).2]⟩⟩
  invFun L := ⟨L.val.map (e.symm : H →* G), mem_normalSubgroupsOfIndexLe_iff.mpr
    ⟨(mem_normalSubgroupsOfIndexLe_iff.mp L.property).1.map _ e.symm.surjective,
      by simp [(mem_normalSubgroupsOfIndexLe_iff.mp L.property).2]⟩⟩
  left_inv K := by ext x; simp [Subgroup.map_map]
  right_inv L := by ext y; simp [Subgroup.map_map]

/-- Definitional unfolding of `MulEquiv.normalSubgroupsOfIndexLeEquiv`. -/
theorem _root_.MulEquiv.normalSubgroupsOfIndexLeEquiv_def (e : G ≃* H) (N : ℕ) :
    e.normalSubgroupsOfIndexLeEquiv N =
      { toFun := fun K ↦ ⟨K.val.map (e : G →* H), mem_normalSubgroupsOfIndexLe_iff.mpr
          ⟨(mem_normalSubgroupsOfIndexLe_iff.mp K.property).1.map _ e.surjective,
            by simp [(mem_normalSubgroupsOfIndexLe_iff.mp K.property).2]⟩⟩
        invFun := fun L ↦ ⟨L.val.map (e.symm : H →* G), mem_normalSubgroupsOfIndexLe_iff.mpr
          ⟨(mem_normalSubgroupsOfIndexLe_iff.mp L.property).1.map _ e.symm.surjective,
            by simp [(mem_normalSubgroupsOfIndexLe_iff.mp L.property).2]⟩⟩
        left_inv := fun K ↦ by ext x; simp [Subgroup.map_map]
        right_inv := fun L ↦ by ext y; simp [Subgroup.map_map] } := by
  rw [MulEquiv.normalSubgroupsOfIndexLeEquiv]

/-- Underlying subgroup image under `MulEquiv.normalSubgroupsOfIndexLeEquiv`. -/
@[simp, grind =] theorem _root_.MulEquiv.normalSubgroupsOfIndexLeEquiv_apply (e : G ≃* H) (N : ℕ)
    (K : ↥(normalSubgroupsOfIndexLe G N)) :
    (e.normalSubgroupsOfIndexLeEquiv N K : Subgroup H) = K.val.map (e : G →* H) := by rfl

/-- Underlying subgroup image under `(MulEquiv.normalSubgroupsOfIndexLeEquiv e N).symm`. -/
@[simp, grind =] theorem _root_.MulEquiv.normalSubgroupsOfIndexLeEquiv_symm_apply (e : G ≃* H)
    (N : ℕ) (L : ↥(normalSubgroupsOfIndexLe H N)) :
    ((e.normalSubgroupsOfIndexLeEquiv N).symm L : Subgroup G) = L.val.map (e.symm : H →* G) := by
      rfl

/-- Compatibility of `MulEquiv.normalSubgroupsOfIndexLeEquiv` with inversion of isomorphisms. -/
theorem _root_.MulEquiv.normalSubgroupsOfIndexLeEquiv_symm (e : G ≃* H) (N : ℕ) :
    (e.normalSubgroupsOfIndexLeEquiv N).symm = e.symm.normalSubgroupsOfIndexLeEquiv N := by rfl

/-- Isomorphic groups have identical subgroup growth at every index `n`. -/
theorem subgroupGrowth_congr (e : G ≃* H) (n : ℕ) : subgroupGrowth G n = subgroupGrowth H n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [subgroupGrowth_of_ne_zero hn, subgroupGrowth_of_ne_zero hn]
    exact Nat.card_congr (e.subgroupsOfIndexEquiv n)

/-- Isomorphic groups have identical cumulative subgroup growth at every cutoff `N`. -/
theorem cumulSubgroupGrowth_congr (e : G ≃* H) (N : ℕ) :
    cumulSubgroupGrowth G N = cumulSubgroupGrowth H N := by
  rw [cumulSubgroupGrowth_def, cumulSubgroupGrowth_def]
  exact Nat.card_congr (e.subgroupsOfIndexLeEquiv N)

/-- Isomorphic groups have identical normal subgroup growth at every index `n`. -/
theorem normalSubgroupGrowth_congr (e : G ≃* H) (n : ℕ) :
    normalSubgroupGrowth G n = normalSubgroupGrowth H n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [normalSubgroupGrowth_of_ne_zero hn, normalSubgroupGrowth_of_ne_zero hn]
    exact Nat.card_congr (e.normalSubgroupsOfIndexEquiv n)

/-- Isomorphic groups have identical cumulative normal subgroup growth at every cutoff `N`. -/
theorem cumulNormalSubgroupGrowth_congr (e : G ≃* H) (N : ℕ) :
    cumulNormalSubgroupGrowth G N = cumulNormalSubgroupGrowth H N := by
  rw [cumulNormalSubgroupGrowth_def, cumulNormalSubgroupGrowth_def]
  exact Nat.card_congr (e.normalSubgroupsOfIndexLeEquiv N)

/-- `HasFiniteSubgroupGrowth` is invariant under group isomorphism. -/
theorem hasFiniteSubgroupGrowth_congr (e : G ≃* H) :
    HasFiniteSubgroupGrowth G ↔ HasFiniteSubgroupGrowth H := by
  simp only [hasFiniteSubgroupGrowth_iff, ← Set.finite_coe_iff]
  exact ⟨fun h {n} hn ↦ have := h hn; Finite.of_equiv _ (e.subgroupsOfIndexEquiv n),
    fun h {n} hn ↦ have := h hn; Finite.of_equiv _ (e.symm.subgroupsOfIndexEquiv n)⟩
end Pair

/-- On the identity isomorphism `MulEquiv.refl G`, `subgroupsOfIndexEquiv` is `Equiv.refl`. -/
@[simp] theorem _root_.MulEquiv.subgroupsOfIndexEquiv_refl (G : Type*) [Group G] (n : ℕ) :
    (MulEquiv.refl G).subgroupsOfIndexEquiv n = Equiv.refl _ := by ext K x; simp

/-- Compatibility of `MulEquiv.subgroupsOfIndexEquiv` with composition of group isomorphisms. -/
theorem _root_.MulEquiv.subgroupsOfIndexEquiv_trans {G H K : Type*} [Group G] [Group H] [Group K]
    (e₁ : G ≃* H) (e₂ : H ≃* K) (n : ℕ) :
    (e₁.trans e₂).subgroupsOfIndexEquiv n =
      (e₁.subgroupsOfIndexEquiv n).trans (e₂.subgroupsOfIndexEquiv n) := by
  ext L x; simp [Subgroup.map_map]

/-- On the identity isomorphism `MulEquiv.refl G`, `subgroupsOfIndexLeEquiv` is `Equiv.refl`. -/
@[simp] theorem _root_.MulEquiv.subgroupsOfIndexLeEquiv_refl (G : Type*) [Group G] (N : ℕ) :
    (MulEquiv.refl G).subgroupsOfIndexLeEquiv N = Equiv.refl _ := by ext K x; simp

/-- Compatibility of `MulEquiv.subgroupsOfIndexLeEquiv` with composition of group isomorphisms. -/
theorem _root_.MulEquiv.subgroupsOfIndexLeEquiv_trans {G H K : Type*} [Group G] [Group H] [Group K]
    (e₁ : G ≃* H) (e₂ : H ≃* K) (N : ℕ) :
    (e₁.trans e₂).subgroupsOfIndexLeEquiv N =
      (e₁.subgroupsOfIndexLeEquiv N).trans (e₂.subgroupsOfIndexLeEquiv N) := by
  ext L x; simp [Subgroup.map_map]

/-- On `MulEquiv.refl G`, `normalSubgroupsOfIndexEquiv` is `Equiv.refl`. -/
@[simp] theorem _root_.MulEquiv.normalSubgroupsOfIndexEquiv_refl (G : Type*) [Group G] (n : ℕ) :
    (MulEquiv.refl G).normalSubgroupsOfIndexEquiv n = Equiv.refl _ := by ext K x; simp

/-- Compatibility of `MulEquiv.normalSubgroupsOfIndexEquiv` with composition of isomorphisms. -/
theorem _root_.MulEquiv.normalSubgroupsOfIndexEquiv_trans {G H K : Type*} [Group G] [Group H]
    [Group K] (e₁ : G ≃* H) (e₂ : H ≃* K) (n : ℕ) :
    (e₁.trans e₂).normalSubgroupsOfIndexEquiv n =
      (e₁.normalSubgroupsOfIndexEquiv n).trans (e₂.normalSubgroupsOfIndexEquiv n) := by
  ext L x; simp [Subgroup.map_map]

/-- On `MulEquiv.refl G`, `normalSubgroupsOfIndexLeEquiv` is `Equiv.refl`. -/
@[simp] theorem _root_.MulEquiv.normalSubgroupsOfIndexLeEquiv_refl (G : Type*) [Group G] (N : ℕ) :
    (MulEquiv.refl G).normalSubgroupsOfIndexLeEquiv N = Equiv.refl _ := by ext K x; simp

/-- Compatibility of `MulEquiv.normalSubgroupsOfIndexLeEquiv` with composition of isomorphisms. -/
theorem _root_.MulEquiv.normalSubgroupsOfIndexLeEquiv_trans {G H K : Type*} [Group G] [Group H]
    [Group K] (e₁ : G ≃* H) (e₂ : H ≃* K) (N : ℕ) :
    (e₁.trans e₂).normalSubgroupsOfIndexLeEquiv N =
      (e₁.normalSubgroupsOfIndexLeEquiv N).trans (e₂.normalSubgroupsOfIndexLeEquiv N) := by
  ext L x; simp [Subgroup.map_map]
end IsomorphismInvariance

section SurjectivePullback
variable {G Q : Type*} [Group G] [Group Q]

/-- Pullback along a surjective `f : G →* Q` embeds `subgroupsOfIndex Q n` into
`subgroupsOfIndex G n`. -/
def comapSubgroupsOfIndexEmb (f : G →* Q) (hf : Function.Surjective f) (n : ℕ) :
    ↥(subgroupsOfIndex Q n) ↪ ↥(subgroupsOfIndex G n) where
  toFun K := ⟨K.val.comap f, by
    simp [Subgroup.index_comap_of_surjective K.val hf, mem_subgroupsOfIndex_iff.mp K.property]⟩
  inj' _ _ h := Subtype.ext (Subgroup.comap_injective hf (congrArg Subtype.val h))

/-- Definitional unfolding of `Group.comapSubgroupsOfIndexEmb`. -/
theorem comapSubgroupsOfIndexEmb_def (f : G →* Q) (hf : Function.Surjective f) (n : ℕ) :
    comapSubgroupsOfIndexEmb f hf n =
      { toFun := fun K ↦ ⟨K.val.comap f, by
          simp [Subgroup.index_comap_of_surjective K.val hf,
            mem_subgroupsOfIndex_iff.mp K.property]⟩
        inj' := fun _ _ h ↦ Subtype.ext (Subgroup.comap_injective hf (congrArg Subtype.val h)) } :=
  by rw [comapSubgroupsOfIndexEmb]

/-- Underlying subgroup image under `Group.comapSubgroupsOfIndexEmb`. -/
@[simp, grind =] theorem coe_comapSubgroupsOfIndexEmb_apply (f : G →* Q)
    (hf : Function.Surjective f) (n : ℕ) (K : ↥(subgroupsOfIndex Q n)) :
    (comapSubgroupsOfIndexEmb f hf n K : Subgroup G) = K.val.comap f := by rfl

/-- Pullback along a surjective `f : G →* Q` embeds `subgroupsOfIndexLe Q N` into
`subgroupsOfIndexLe G N`. -/
def comapSubgroupsOfIndexLeEmb (f : G →* Q) (hf : Function.Surjective f) (N : ℕ) :
    ↥(subgroupsOfIndexLe Q N) ↪ ↥(subgroupsOfIndexLe G N) where
  toFun K := ⟨K.val.comap f, by
    simp [Subgroup.index_comap_of_surjective K.val hf, mem_subgroupsOfIndexLe_iff.mp K.property]⟩
  inj' _ _ h := Subtype.ext (Subgroup.comap_injective hf (congrArg Subtype.val h))

/-- Definitional unfolding of `Group.comapSubgroupsOfIndexLeEmb`. -/
theorem comapSubgroupsOfIndexLeEmb_def (f : G →* Q) (hf : Function.Surjective f) (N : ℕ) :
    comapSubgroupsOfIndexLeEmb f hf N =
      { toFun := fun K ↦ ⟨K.val.comap f, by
          simp [Subgroup.index_comap_of_surjective K.val hf,
            mem_subgroupsOfIndexLe_iff.mp K.property]⟩
        inj' := fun _ _ h ↦ Subtype.ext (Subgroup.comap_injective hf (congrArg Subtype.val h)) } :=
  by rw [comapSubgroupsOfIndexLeEmb]

/-- Underlying subgroup image under `Group.comapSubgroupsOfIndexLeEmb`. -/
@[simp, grind =] theorem coe_comapSubgroupsOfIndexLeEmb_apply (f : G →* Q)
    (hf : Function.Surjective f) (N : ℕ) (K : ↥(subgroupsOfIndexLe Q N)) :
    (comapSubgroupsOfIndexLeEmb f hf N K : Subgroup G) = K.val.comap f := by rfl

/-- Pullback along a surjective `f : G →* Q` embeds `normalSubgroupsOfIndex Q n` into
`normalSubgroupsOfIndex G n`. -/
def comapNormalSubgroupsOfIndexEmb (f : G →* Q) (hf : Function.Surjective f) (n : ℕ) :
    ↥(normalSubgroupsOfIndex Q n) ↪ ↥(normalSubgroupsOfIndex G n) where
  toFun K := ⟨K.val.comap f, mem_normalSubgroupsOfIndex_iff.mpr
    ⟨(mem_normalSubgroupsOfIndex_iff.mp K.property).1.comap f,
      by simpa [Subgroup.index_comap_of_surjective K.val hf] using
        (mem_normalSubgroupsOfIndex_iff.mp K.property).2⟩⟩
  inj' _ _ h := Subtype.ext (Subgroup.comap_injective hf (congrArg Subtype.val h))

/-- Definitional unfolding of `Group.comapNormalSubgroupsOfIndexEmb`. -/
theorem comapNormalSubgroupsOfIndexEmb_def (f : G →* Q) (hf : Function.Surjective f) (n : ℕ) :
    comapNormalSubgroupsOfIndexEmb f hf n =
      { toFun := fun K ↦ ⟨K.val.comap f, mem_normalSubgroupsOfIndex_iff.mpr
          ⟨(mem_normalSubgroupsOfIndex_iff.mp K.property).1.comap f,
            by simpa [Subgroup.index_comap_of_surjective K.val hf] using
              (mem_normalSubgroupsOfIndex_iff.mp K.property).2⟩⟩
        inj' := fun _ _ h ↦ Subtype.ext (Subgroup.comap_injective hf (congrArg Subtype.val h)) } :=
  by rw [comapNormalSubgroupsOfIndexEmb]

/-- Underlying subgroup image under `Group.comapNormalSubgroupsOfIndexEmb`. -/
@[simp, grind =] theorem coe_comapNormalSubgroupsOfIndexEmb_apply (f : G →* Q)
    (hf : Function.Surjective f) (n : ℕ) (K : ↥(normalSubgroupsOfIndex Q n)) :
    (comapNormalSubgroupsOfIndexEmb f hf n K : Subgroup G) = K.val.comap f := by rfl

/-- Pullback along a surjective `f : G →* Q` embeds `normalSubgroupsOfIndexLe Q N` into
`normalSubgroupsOfIndexLe G N`. -/
def comapNormalSubgroupsOfIndexLeEmb (f : G →* Q) (hf : Function.Surjective f) (N : ℕ) :
    ↥(normalSubgroupsOfIndexLe Q N) ↪ ↥(normalSubgroupsOfIndexLe G N) where
  toFun K := ⟨K.val.comap f, mem_normalSubgroupsOfIndexLe_iff.mpr
    ⟨(mem_normalSubgroupsOfIndexLe_iff.mp K.property).1.comap f,
      by simpa [Subgroup.index_comap_of_surjective K.val hf] using
        (mem_normalSubgroupsOfIndexLe_iff.mp K.property).2⟩⟩
  inj' _ _ h := Subtype.ext (Subgroup.comap_injective hf (congrArg Subtype.val h))

/-- Definitional unfolding of `Group.comapNormalSubgroupsOfIndexLeEmb`. -/
theorem comapNormalSubgroupsOfIndexLeEmb_def (f : G →* Q) (hf : Function.Surjective f) (N : ℕ) :
    comapNormalSubgroupsOfIndexLeEmb f hf N =
      { toFun := fun K ↦ ⟨K.val.comap f, mem_normalSubgroupsOfIndexLe_iff.mpr
          ⟨(mem_normalSubgroupsOfIndexLe_iff.mp K.property).1.comap f,
            by simpa [Subgroup.index_comap_of_surjective K.val hf] using
              (mem_normalSubgroupsOfIndexLe_iff.mp K.property).2⟩⟩
        inj' := fun _ _ h ↦ Subtype.ext (Subgroup.comap_injective hf (congrArg Subtype.val h)) } :=
  by rw [comapNormalSubgroupsOfIndexLeEmb]

/-- Underlying subgroup image under `Group.comapNormalSubgroupsOfIndexLeEmb`. -/
@[simp, grind =] theorem coe_comapNormalSubgroupsOfIndexLeEmb_apply (f : G →* Q)
    (hf : Function.Surjective f) (N : ℕ) (K : ↥(normalSubgroupsOfIndexLe Q N)) :
    (comapNormalSubgroupsOfIndexLeEmb f hf N K : Subgroup G) = K.val.comap f := by rfl

variable [HasFiniteSubgroupGrowth G]

/-- Every surjective homomorphic image of a group with finite subgroup growth has finite subgroup
growth. -/
theorem HasFiniteSubgroupGrowth.of_surjective (f : G →* Q) (hf : Function.Surjective f) :
    HasFiniteSubgroupGrowth Q where
  finite_subgroupsOfIndex {n} hn := by
    have : Finite ↥(subgroupsOfIndex G n) := HasFiniteSubgroupGrowth.finite_subgroupsOfIndex hn
    exact Set.finite_coe_iff.mp (Finite.of_injective _ (comapSubgroupsOfIndexEmb f hf n).injective)

/-- Subgroup growth is nonincreasing along surjective homomorphisms: `a_n(Q) ≤ a_n(G)`. -/
theorem subgroupGrowth_le_of_surjective (f : G →* Q) (hf : Function.Surjective f) (n : ℕ) :
    subgroupGrowth Q n ≤ subgroupGrowth G n := by
  by_cases hn : n = 0
  · simp [hn]
  · have : Finite ↥(subgroupsOfIndex G n) := HasFiniteSubgroupGrowth.finite_subgroupsOfIndex hn
    rw [subgroupGrowth_of_ne_zero hn, subgroupGrowth_of_ne_zero hn]
    exact Nat.card_le_card_of_injective _ (comapSubgroupsOfIndexEmb f hf n).injective

/-- Cumulative subgroup growth is nonincreasing along surjective homomorphisms. -/
theorem cumulSubgroupGrowth_le_of_surjective (f : G →* Q) (hf : Function.Surjective f) (N : ℕ) :
    cumulSubgroupGrowth Q N ≤ cumulSubgroupGrowth G N := by
  have : Finite ↥(subgroupsOfIndexLe G N) := HasFiniteSubgroupGrowth.finite_subgroupsOfIndexLe N
  rw [cumulSubgroupGrowth_def, cumulSubgroupGrowth_def]
  exact Nat.card_le_card_of_injective _ (comapSubgroupsOfIndexLeEmb f hf N).injective

/-- Normal subgroup growth is nonincreasing along surjective homomorphisms. -/
theorem normalSubgroupGrowth_le_of_surjective (f : G →* Q) (hf : Function.Surjective f) (n : ℕ) :
    normalSubgroupGrowth Q n ≤ normalSubgroupGrowth G n := by
  by_cases hn : n = 0
  · simp [hn]
  · have : Finite ↥(normalSubgroupsOfIndex G n) :=
      HasFiniteSubgroupGrowth.finite_normalSubgroupsOfIndex hn
    rw [normalSubgroupGrowth_of_ne_zero hn, normalSubgroupGrowth_of_ne_zero hn]
    exact Nat.card_le_card_of_injective _ (comapNormalSubgroupsOfIndexEmb f hf n).injective

/-- Cumulative normal subgroup growth is nonincreasing along surjective homomorphisms. -/
theorem cumulNormalSubgroupGrowth_le_of_surjective (f : G →* Q) (hf : Function.Surjective f)
    (N : ℕ) : cumulNormalSubgroupGrowth Q N ≤ cumulNormalSubgroupGrowth G N := by
  have : Finite ↥(normalSubgroupsOfIndexLe G N) :=
    HasFiniteSubgroupGrowth.finite_normalSubgroupsOfIndexLe N
  rw [cumulNormalSubgroupGrowth_def, cumulNormalSubgroupGrowth_def]
  exact Nat.card_le_card_of_injective _ (comapNormalSubgroupsOfIndexLeEmb f hf N).injective
end SurjectivePullback

/-! ### Quantitative Two-Way Bounds for Finite-Index Subgroups -/

section FiniteIndexTransfer
section UnconditionalTransfer
variable {G : Type*} [Group G]

/-- Subgroup inclusion along `H.subtype` embeds `subgroupsOfIndex H n` into
`subgroupsOfIndex G (H.index * n)`. -/
def mapSubtypeSubgroupsOfIndexEmb (H : Subgroup G) (n : ℕ) :
    ↥(subgroupsOfIndex H n) ↪ ↥(subgroupsOfIndex G (H.index * n)) where
  toFun L := ⟨L.val.map H.subtype, by
    simp [Subgroup.index_map_subtype, mem_subgroupsOfIndex_iff.mp L.property, mul_comm]⟩
  inj' _ _ h := Subtype.ext (Subgroup.map_injective H.subtype_injective (congrArg Subtype.val h))

/-- Definitional unfolding of `Group.mapSubtypeSubgroupsOfIndexEmb`. -/
theorem mapSubtypeSubgroupsOfIndexEmb_def (H : Subgroup G) (n : ℕ) :
    mapSubtypeSubgroupsOfIndexEmb H n =
      { toFun := fun L ↦ ⟨L.val.map H.subtype, by
          simp [Subgroup.index_map_subtype, mem_subgroupsOfIndex_iff.mp L.property, mul_comm]⟩
        inj' := fun _ _ h ↦
          Subtype.ext (Subgroup.map_injective H.subtype_injective (congrArg Subtype.val h)) } := by
  rw [mapSubtypeSubgroupsOfIndexEmb]

/-- Underlying subgroup image under `Group.mapSubtypeSubgroupsOfIndexEmb`. -/
@[simp, grind =] theorem coe_mapSubtypeSubgroupsOfIndexEmb_apply (H : Subgroup G) (n : ℕ)
    (L : ↥(subgroupsOfIndex H n)) :
    (mapSubtypeSubgroupsOfIndexEmb H n L : Subgroup G) = L.val.map H.subtype := by rfl

/-- For a finite-index subgroup `H ≤ G`, subgroup inclusion along `H.subtype` embeds
`subgroupsOfIndexLe H N` into `subgroupsOfIndexLe G (H.index * N)`. -/
def mapSubtypeSubgroupsOfIndexLeEmb (H : Subgroup G) [H.FiniteIndex] (N : ℕ) :
    ↥(subgroupsOfIndexLe H N) ↪ ↥(subgroupsOfIndexLe G (H.index * N)) where
  toFun L := ⟨L.val.map H.subtype, by
    have hpos : 1 ≤ H.index := Nat.one_le_iff_ne_zero.mpr Subgroup.index_ne_zero
    rw [mem_subgroupsOfIndexLe_iff, Subgroup.index_map_subtype, mul_comm]
    exact ⟨Nat.mul_le_mul hpos (mem_subgroupsOfIndexLe_iff.mp L.property).1,
      Nat.mul_le_mul_left H.index (mem_subgroupsOfIndexLe_iff.mp L.property).2⟩⟩
  inj' _ _ h := Subtype.ext (Subgroup.map_injective H.subtype_injective (congrArg Subtype.val h))

/-- Definitional unfolding of `Group.mapSubtypeSubgroupsOfIndexLeEmb`. -/
theorem mapSubtypeSubgroupsOfIndexLeEmb_def (H : Subgroup G) [H.FiniteIndex] (N : ℕ) :
    mapSubtypeSubgroupsOfIndexLeEmb H N =
      { toFun := fun L ↦ ⟨L.val.map H.subtype, by
          have hpos : 1 ≤ H.index := Nat.one_le_iff_ne_zero.mpr Subgroup.index_ne_zero
          rw [mem_subgroupsOfIndexLe_iff, Subgroup.index_map_subtype, mul_comm]
          exact ⟨Nat.mul_le_mul hpos (mem_subgroupsOfIndexLe_iff.mp L.property).1,
            Nat.mul_le_mul_left H.index (mem_subgroupsOfIndexLe_iff.mp L.property).2⟩⟩
        inj' := fun _ _ h ↦
          Subtype.ext (Subgroup.map_injective H.subtype_injective (congrArg Subtype.val h)) } := by
  rw [mapSubtypeSubgroupsOfIndexLeEmb]

/-- Underlying subgroup image under `Group.mapSubtypeSubgroupsOfIndexLeEmb`. -/
@[simp, grind =] theorem coe_mapSubtypeSubgroupsOfIndexLeEmb_apply (H : Subgroup G) [H.FiniteIndex]
    (N : ℕ) (L : ↥(subgroupsOfIndexLe H N)) :
    (mapSubtypeSubgroupsOfIndexLeEmb H N L : Subgroup G) = L.val.map H.subtype := by rfl

/-- Intersecting any `K ∈ subgroupsOfIndexLe G N` with `H : Subgroup G` gives a finite-index
subgroup `K.subgroupOf H ∈ subgroupsOfIndexLe H N`. -/
theorem subgroupOf_mem_subgroupsOfIndexLe {N : ℕ} {K : Subgroup G}
    (hK : K ∈ subgroupsOfIndexLe G N) (H : Subgroup G) :
    K.subgroupOf H ∈ subgroupsOfIndexLe H N := by
  have : K.FiniteIndex := finiteIndex_of_mem_subgroupsOfIndexLe hK
  have hpos : 1 ≤ (K.subgroupOf H).index := Nat.one_le_iff_ne_zero.mpr Subgroup.index_ne_zero
  have hrel := Subgroup.relIndex_le_of_le_right (H := K) (le_top : H ≤ ⊤)
    (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero)
  rw [Subgroup.relIndex_top_right] at hrel
  exact mem_subgroupsOfIndexLe_iff.mpr ⟨hpos, hrel.trans (mem_subgroupsOfIndexLe_iff.mp hK).2⟩

/-- Restriction `K ↦ K ∩ H` from `subgroupsOfIndexLe G N` to `subgroupsOfIndexLe H N`. -/
@[expose] def restrictSubgroupOfIndexLe (H : Subgroup G) {N : ℕ}
    (K : ↥(subgroupsOfIndexLe G N)) : ↥(subgroupsOfIndexLe H N) :=
  ⟨K.val.subgroupOf H, subgroupOf_mem_subgroupsOfIndexLe K.property H⟩

/-- Definitional unfolding of `Group.restrictSubgroupOfIndexLe`. -/
theorem restrictSubgroupOfIndexLe_def (H : Subgroup G) {N : ℕ} (K : ↥(subgroupsOfIndexLe G N)) :
    restrictSubgroupOfIndexLe H K =
      ⟨K.val.subgroupOf H, subgroupOf_mem_subgroupsOfIndexLe K.property H⟩ :=
  rfl

/-- Underlying subgroup of `Group.restrictSubgroupOfIndexLe H K` is `K.1.subgroupOf H`. -/
@[simp, grind =] theorem coe_restrictSubgroupOfIndexLe (H : Subgroup G) {N : ℕ}
    (K : ↥(subgroupsOfIndexLe G N)) :
    (restrictSubgroupOfIndexLe H K : Subgroup H) = K.val.subgroupOf H := rfl

/-- Given a left-coset transversal `t : G ⧸ H → G` (`∀ q, (t q : G ⧸ H) = q`) and `K : Subgroup G`,
the partial left-coset lift `G ⧸ H → Option (↥H ⧸ K.subgroupOf H)` sending `q` to `none` when
`K ∩ t(q)H = ∅` and to `some ((t q)⁻¹ * x : ↥H ⧸ K.subgroupOf H)` for `x ∈ K` with `(x : G ⧸ H) = q`
otherwise. -/
noncomputable def partialCosetLift (H : Subgroup G) (t : G ⧸ H → G)
    (ht : ∀ q : G ⧸ H, (t q : G ⧸ H) = q) (K : Subgroup G) (q : G ⧸ H) :
    Option (↥H ⧸ K.subgroupOf H) :=
  have := Classical.propDecidable (∃ x ∈ K, (x : G ⧸ H) = q)
  if h : ∃ x ∈ K, (x : G ⧸ H) = q then
    some ((⟨(t q)⁻¹ * h.choose,
      QuotientGroup.eq.mp ((ht q).trans h.choose_spec.2.symm)⟩ : ↥H) : ↥H ⧸ K.subgroupOf H)
  else none

/-- Definitional unfolding of `Group.partialCosetLift`. -/
theorem partialCosetLift_def (H : Subgroup G) (t : G ⧸ H → G)
    (ht : ∀ q : G ⧸ H, (t q : G ⧸ H) = q) (K : Subgroup G) (q : G ⧸ H) :
    partialCosetLift H t ht K q =
      (have := Classical.propDecidable (∃ x ∈ K, (x : G ⧸ H) = q)
       if h : ∃ x ∈ K, (x : G ⧸ H) = q then
         some ((⟨(t q)⁻¹ * h.choose,
           QuotientGroup.eq.mp ((ht q).trans h.choose_spec.2.symm)⟩ : ↥H) : ↥H ⧸ K.subgroupOf H)
       else none) := by
  rw [partialCosetLift]

/-- `partialCosetLift H t ht K q = none` iff no element `x ∈ K` projects to `q : G ⧸ H`. -/
@[simp, grind =] theorem partialCosetLift_eq_none_iff (H : Subgroup G) (t : G ⧸ H → G)
    (ht : ∀ q : G ⧸ H, (t q : G ⧸ H) = q) (K : Subgroup G) (q : G ⧸ H) :
    partialCosetLift H t ht K q = none ↔ ∀ x ∈ K, (x : G ⧸ H) ≠ q := by
  rw [partialCosetLift_def]; classical
  split_ifs with h
  · simp [h]
  · simpa using h

/-- `partialCosetLift H t ht K q = none` iff the left coset `t q * H` is disjoint from `K`. -/
theorem partialCosetLift_eq_none_iff_forall_mul_notMem (H : Subgroup G) (t : G ⧸ H → G)
    (ht : ∀ q : G ⧸ H, (t q : G ⧸ H) = q) (K : Subgroup G) (q : G ⧸ H) :
    partialCosetLift H t ht K q = none ↔ ∀ h : ↥H, t q * (h : G) ∉ K := by
  rw [partialCosetLift_eq_none_iff]
  refine ⟨fun hnone h hxK ↦ hnone (t q * (h : G)) hxK ?_, fun hdisj x hxK hxq ↦ ?_⟩
  · conv_rhs => rw [← ht q]
    rw [eq_comm, QuotientGroup.eq]; simp
  · exact hdisj ⟨(t q)⁻¹ * x, QuotientGroup.eq.mp ((ht q).trans hxq.symm)⟩ (by simpa using hxK)

/-- Representative-independence of `partialCosetLift`: for any `x ∈ K` with `(x : G ⧸ H) = q`,
`partialCosetLift H t ht K q` equals `some ((t q)⁻¹ * x : ↥H ⧸ K.subgroupOf H)`. -/
theorem partialCosetLift_eq_some_of_mem (H : Subgroup G) (t : G ⧸ H → G)
    (ht : ∀ q : G ⧸ H, (t q : G ⧸ H) = q) {K : Subgroup G} {q : G ⧸ H} {x : G}
    (hxK : x ∈ K) (hxq : (x : G ⧸ H) = q) :
    partialCosetLift H t ht K q =
      some ((⟨(t q)⁻¹ * x, QuotientGroup.eq.mp ((ht q).trans hxq.symm)⟩ : ↥H) :
        ↥H ⧸ K.subgroupOf H) := by
  rw [partialCosetLift_def]; classical
  split_ifs with hex
  · rw [Option.some.injEq, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have hmul : (((⟨(t q)⁻¹ * hex.choose,
        QuotientGroup.eq.mp ((ht q).trans hex.choose_spec.2.symm)⟩ : ↥H)⁻¹ *
        ⟨(t q)⁻¹ * x, QuotientGroup.eq.mp ((ht q).trans hxq.symm)⟩ : ↥H) : G) =
        hex.choose⁻¹ * x := by simp [mul_assoc]
    rw [hmul]; exact K.mul_mem (K.inv_mem hex.choose_spec.1) hxK
  · exact (hex ⟨x, hxK, hxq⟩).elim

/-- For `h : ↥H`, `t q * h ∈ K` iff `partialCosetLift H t ht K q = some (h : ↥H ⧸ K.subgroupOf H)`.
-/
theorem mul_mem_iff_partialCosetLift_eq_some (H : Subgroup G) (t : G ⧸ H → G)
    (ht : ∀ q : G ⧸ H, (t q : G ⧸ H) = q) (K : Subgroup G) (q : G ⧸ H) (h : ↥H) :
    t q * (h : G) ∈ K ↔
      partialCosetLift H t ht K q = some ((h : ↥H) : ↥H ⧸ K.subgroupOf H) := by
  refine ⟨fun hz ↦ ?_, fun hLift ↦ ?_⟩
  · have hzq : ((t q * (h : G) : G) : G ⧸ H) = q := by
      conv_rhs => rw [← ht q]
      rw [eq_comm, QuotientGroup.eq]; simp
    rw [partialCosetLift_eq_some_of_mem H t ht hz hzq, Option.some.injEq]
    exact congrArg QuotientGroup.mk (Subtype.ext (inv_mul_cancel_left (t q) (h : G)))
  · have hne : ¬ ∀ x ∈ K, (x : G ⧸ H) ≠ q := by
      rw [← partialCosetLift_eq_none_iff H t ht K q, hLift]; simp
    push Not at hne; obtain ⟨x, hxK, hxq⟩ := hne
    rw [partialCosetLift_eq_some_of_mem H t ht hxK hxq, Option.some.injEq, QuotientGroup.eq,
      Subgroup.mem_subgroupOf] at hLift
    have hxinv : x⁻¹ * (t q * (h : G)) ∈ K := by simpa [mul_assoc] using hLift
    simpa [mul_assoc] using K.mul_mem hxK hxinv

/-- Canonical dependent encoding `K ↦ ⟨K ∩ H, Φ_K⟩` of `K ∈ subgroupsOfIndexLe G N` into
`Σ L : ↥(subgroupsOfIndexLe H N), (G ⧸ H → Option (↥H ⧸ L.1))`. -/
@[expose] noncomputable def finiteIndexSubgroupLiftCode (H : Subgroup G) (t : G ⧸ H → G)
    (ht : ∀ q : G ⧸ H, (t q : G ⧸ H) = q) (N : ℕ) (K : ↥(subgroupsOfIndexLe G N)) :
    Σ L : ↥(subgroupsOfIndexLe H N), (G ⧸ H → Option (↥H ⧸ L.val)) :=
  ⟨restrictSubgroupOfIndexLe H K, partialCosetLift H t ht K.val⟩

/-- Definitional unfolding of `Group.finiteIndexSubgroupLiftCode`. -/
theorem finiteIndexSubgroupLiftCode_def (H : Subgroup G) (t : G ⧸ H → G)
    (ht : ∀ q : G ⧸ H, (t q : G ⧸ H) = q) (N : ℕ) (K : ↥(subgroupsOfIndexLe G N)) :
    finiteIndexSubgroupLiftCode H t ht N K =
      ⟨restrictSubgroupOfIndexLe H K, partialCosetLift H t ht K.val⟩ := rfl

/-- First projection of `Group.finiteIndexSubgroupLiftCode` is `restrictSubgroupOfIndexLe H K`. -/
@[simp, grind =] theorem finiteIndexSubgroupLiftCode_fst (H : Subgroup G) (t : G ⧸ H → G)
    (ht : ∀ q : G ⧸ H, (t q : G ⧸ H) = q) (N : ℕ) (K : ↥(subgroupsOfIndexLe G N)) :
    (finiteIndexSubgroupLiftCode H t ht N K).1 = restrictSubgroupOfIndexLe H K := rfl

/-- Second projection of `Group.finiteIndexSubgroupLiftCode` is `partialCosetLift H t ht K.1`. -/
@[simp, grind =] theorem finiteIndexSubgroupLiftCode_snd (H : Subgroup G) (t : G ⧸ H → G)
    (ht : ∀ q : G ⧸ H, (t q : G ⧸ H) = q) (N : ℕ) (K : ↥(subgroupsOfIndexLe G N)) :
    (finiteIndexSubgroupLiftCode H t ht N K).2 = partialCosetLift H t ht K.val := rfl

/-- The dependent coset-lift encoding `finiteIndexSubgroupLiftCode H t ht N` is injective. -/
theorem injective_finiteIndexSubgroupLiftCode (H : Subgroup G) (t : G ⧸ H → G)
    (ht : ∀ q : G ⧸ H, (t q : G ⧸ H) = q) (N : ℕ) :
    Function.Injective (finiteIndexSubgroupLiftCode H t ht N) := by
  intro K₁ K₂ hEq; ext g
  let q : G ⧸ H := g
  let h₀ : ↥H := ⟨(t q)⁻¹ * g, QuotientGroup.eq.mp (ht q)⟩
  have hg : t q * (h₀ : G) = g := mul_inv_cancel_left (t q) g
  rw [← hg, mul_mem_iff_partialCosetLift_eq_some H t ht K₁.val q h₀,
    mul_mem_iff_partialCosetLift_eq_some H t ht K₂.val q h₀]
  exact Eq.to_iff (congrArg
    (fun p : Σ L : ↥(subgroupsOfIndexLe H N), (G ⧸ H → Option (↥H ⧸ L.val)) ↦
      p.2 q = some ((h₀ : ↥H) : ↥H ⧸ p.1.val)) hEq)
end UnconditionalTransfer

section SubgroupBounds
private noncomputable def quotientSubgroupLeEmb {H : Type*} [Group H] {N : ℕ}
    (L : ↥(subgroupsOfIndexLe H N)) : H ⧸ L.val → Fin N :=
  have : L.val.FiniteIndex := finiteIndex_of_mem_subgroupsOfIndexLe L.property
  Fin.castLE (mem_subgroupsOfIndexLe_iff.mp L.property).2 ∘ Finite.equivFinOfCardEq rfl

private lemma injective_quotientSubgroupLeEmb {H : Type*} [Group H] {N : ℕ}
    (L : ↥(subgroupsOfIndexLe H N)) : Function.Injective (quotientSubgroupLeEmb L) :=
  have : L.val.FiniteIndex := finiteIndex_of_mem_subgroupsOfIndexLe L.property
  (Fin.castLE_injective (mem_subgroupsOfIndexLe_iff.mp L.property).2).comp
    (Finite.equivFinOfCardEq rfl).injective

variable {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex]

private lemma exists_injective_subgroupsOfIndexLe_cosetCode (N : ℕ) :
    ∃ Φ : ↥(subgroupsOfIndexLe G N) →
        ↥(subgroupsOfIndexLe H N) × (Fin H.index → Option (Fin N)),
      Function.Injective Φ := by
  obtain ⟨e⟩ : Nonempty (Fin H.index ≃ G ⧸ H) := ⟨(Finite.equivFinOfCardEq rfl).symm⟩
  choose t ht using QuotientGroup.mk_surjective (s := H)
  let flatten : (Σ L : ↥(subgroupsOfIndexLe H N), (G ⧸ H → Option (↥H ⧸ L.val))) →
      ↥(subgroupsOfIndexLe H N) × (Fin H.index → Option (Fin N)) :=
    fun p ↦ (p.1, fun i ↦ (p.2 (e i)).map (quotientSubgroupLeEmb p.1))
  have hflat : Function.Injective flatten := by
    rintro ⟨L₁, f₁⟩ ⟨L₂, f₂⟩ hEq
    have hL : L₁ = L₂ := congrArg Prod.fst hEq
    subst hL; refine Sigma.ext rfl (heq_of_eq (funext fun q ↦ ?_))
    obtain ⟨i, rfl⟩ := e.surjective q
    exact Option.map_injective (injective_quotientSubgroupLeEmb L₁)
      (congrFun (congrArg Prod.snd hEq) i)
  exact ⟨flatten ∘ finiteIndexSubgroupLiftCode H t ht N,
    hflat.comp (injective_finiteIndexSubgroupLiftCode H t ht N)⟩

/-- For finite-index `H ≤ G` under `HasFiniteSubgroupGrowth G`, `a_n(H) ≤ a_{[G:H] n}(G)`. -/
theorem subgroupGrowth_subgroup_le [HasFiniteSubgroupGrowth G] (n : ℕ) :
    subgroupGrowth H n ≤ subgroupGrowth G (H.index * n) := by
  by_cases hn : n = 0
  · simp [hn]
  · have hmul : H.index * n ≠ 0 := mul_ne_zero Subgroup.index_ne_zero hn
    have : Finite ↥(subgroupsOfIndex G (H.index * n)) :=
      HasFiniteSubgroupGrowth.finite_subgroupsOfIndex hmul
    rw [subgroupGrowth_of_ne_zero hn, subgroupGrowth_of_ne_zero hmul]
    exact Nat.card_le_card_of_injective _ (mapSubtypeSubgroupsOfIndexEmb H n).injective

/-- For finite-index `H ≤ G` under `HasFiniteSubgroupGrowth G`, `s_N(H) ≤ s_{[G:H] N}(G)`. -/
theorem cumulSubgroupGrowth_subgroup_le [HasFiniteSubgroupGrowth G] (N : ℕ) :
    cumulSubgroupGrowth H N ≤ cumulSubgroupGrowth G (H.index * N) := by
  have : Finite ↥(subgroupsOfIndexLe G (H.index * N)) :=
    HasFiniteSubgroupGrowth.finite_subgroupsOfIndexLe (H.index * N)
  rw [cumulSubgroupGrowth_def, cumulSubgroupGrowth_def]
  exact Nat.card_le_card_of_injective _ (mapSubtypeSubgroupsOfIndexLeEmb H N).injective

/-- For finite-index `H ≤ G`, `HasFiniteSubgroupGrowth G ↔ HasFiniteSubgroupGrowth H`. -/
theorem hasFiniteSubgroupGrowth_iff_of_finiteIndex :
    HasFiniteSubgroupGrowth G ↔ HasFiniteSubgroupGrowth H := by
  refine ⟨fun _ ↦ ⟨fun {n} hn ↦ ?_⟩, fun _ ↦ ?_⟩
  · have hmul : H.index * n ≠ 0 := mul_ne_zero Subgroup.index_ne_zero hn
    have : Finite ↥(subgroupsOfIndex G (H.index * n)) :=
      HasFiniteSubgroupGrowth.finite_subgroupsOfIndex hmul
    exact Set.finite_coe_iff.mp
      (Finite.of_injective _ (mapSubtypeSubgroupsOfIndexEmb H n).injective)
  · rw [hasFiniteSubgroupGrowth_iff_forall_subgroupsOfIndexLe]; intro N
    obtain ⟨Φ, hΦ⟩ := exists_injective_subgroupsOfIndexLe_cosetCode H N
    have : Finite ↥(subgroupsOfIndexLe H N) := HasFiniteSubgroupGrowth.finite_subgroupsOfIndexLe N
    exact Set.finite_coe_iff.mp (Finite.of_injective Φ hΦ)

/-- Quantitative upper bound `s_N(G) ≤ s_N(H) * (1 + N) ^ H.index` for finite-index `H ≤ G`. -/
theorem cumulSubgroupGrowth_le_mul_pow_of_finiteIndex [HasFiniteSubgroupGrowth H] (N : ℕ) :
    cumulSubgroupGrowth G N ≤ cumulSubgroupGrowth H N * (1 + N) ^ H.index := by
  obtain ⟨Φ, hΦ⟩ := exists_injective_subgroupsOfIndexLe_cosetCode H N
  have : Finite ↥(subgroupsOfIndexLe H N) := HasFiniteSubgroupGrowth.finite_subgroupsOfIndexLe N
  have hOpt : Nat.card (Option (Fin N)) = 1 + N := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin, add_comm]
  have hFin : Nat.card (Fin H.index) = H.index := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  calc
    cumulSubgroupGrowth G N
      ≤ Nat.card (↥(subgroupsOfIndexLe H N) × (Fin H.index → Option (Fin N))) := by
        rw [cumulSubgroupGrowth_def]; exact Nat.card_le_card_of_injective Φ hΦ
    _ = cumulSubgroupGrowth H N * (1 + N) ^ H.index := by
        rw [Nat.card_prod, ← cumulSubgroupGrowth_def, Nat.card_fun, hOpt, hFin]
end SubgroupBounds
end FiniteIndexTransfer

/-! ### Domain-Authentic `[Nontrivial]` Witnesses -/

section Witnesses

/-- Every additive subgroup `H : AddSubgroup ℤ` of index `n` equals `AddSubgroup.zmultiples n`. -/
theorem eq_zmultiples_of_index_eq {H : AddSubgroup ℤ} {n : ℕ} (h : H.index = n) :
    H = AddSubgroup.zmultiples (n : ℤ) := by
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := H)
  have hEq : H = AddSubgroup.zmultiples (g : ℤ) :=
    le_antisymm (fun x hx ↦ let ⟨k, hk⟩ := hg ⟨x, hx⟩
      AddSubgroup.mem_zmultiples_iff.mpr ⟨k, congrArg Subtype.val hk⟩)
      (AddSubgroup.zmultiples_le.mpr g.property)
  have hAbs : AddSubgroup.zmultiples (g : ℤ) = AddSubgroup.zmultiples ((g : ℤ).natAbs : ℤ) := by
    rcases Int.natAbs_eq (g : ℤ) with hpos | hneg
    · rw [← hpos]
    · conv_lhs => rw [hneg]
      exact AddSubgroup.zmultiples_neg
  have hH : H = AddSubgroup.zmultiples ((g : ℤ).natAbs : ℤ) := hEq.trans hAbs
  have hm : (g : ℤ).natAbs = n := by
    have hidx := h; rwa [hH, Int.index_zmultiples, Int.natAbs_natCast] at hidx
  rwa [hm] at hH

/-- The index-`n` subgroup slice of `Multiplicative ℤ` is the singleton corresponding to `nℤ`. -/
theorem subgroupsOfIndex_multiplicative_int (n : ℕ) :
    subgroupsOfIndex (Multiplicative ℤ) n =
      {Subgroup.toAddSubgroup'.symm (AddSubgroup.zmultiples (n : ℤ))} := by
  let H₀ : Subgroup (Multiplicative ℤ) :=
    Subgroup.toAddSubgroup'.symm (AddSubgroup.zmultiples (n : ℤ))
  have hidx : ∀ K : Subgroup (Multiplicative ℤ),
      (Subgroup.toAddSubgroup' K).index = K.index := fun _ ↦ rfl
  have hH₀ : H₀.index = n := by
    rw [← hidx H₀, Subgroup.toAddSubgroup'.apply_symm_apply, Int.index_zmultiples,
      Int.natAbs_natCast]
  ext K; simp only [mem_subgroupsOfIndex_iff, Set.mem_singleton_iff]
  refine ⟨fun hK ↦ ?_, fun hK ↦ hK ▸ hH₀⟩
  exact Subgroup.toAddSubgroup'.injective ((eq_zmultiples_of_index_eq ((hidx K).trans hK)).trans
    (Subgroup.toAddSubgroup'.apply_symm_apply _).symm)

/-- The index-`n` normal subgroup slice of `Multiplicative ℤ` is the singleton corresponding to
`nℤ`. -/
theorem normalSubgroupsOfIndex_multiplicative_int (n : ℕ) :
    normalSubgroupsOfIndex (Multiplicative ℤ) n =
      {Subgroup.toAddSubgroup'.symm (AddSubgroup.zmultiples (n : ℤ))} := by
  rw [normalSubgroupsOfIndex_eq_subgroupsOfIndex, subgroupsOfIndex_multiplicative_int]

/-- The infinite cyclic group `Multiplicative ℤ` has `subgroupGrowth (Multiplicative ℤ) n = 1` for
`n ≠ 0`. -/
theorem subgroupGrowth_multiplicative_int {n : ℕ} (hn : n ≠ 0) :
    subgroupGrowth (Multiplicative ℤ) n = 1 := by
  rw [subgroupGrowth_of_ne_zero hn, subgroupsOfIndex_multiplicative_int, Nat.card_coe_set_eq,
    Set.ncard_singleton]

/-- Normal subgroup growth of `Multiplicative ℤ` equals `1` at every positive index `n`. -/
theorem normalSubgroupGrowth_multiplicative_int {n : ℕ} (hn : n ≠ 0) :
    normalSubgroupGrowth (Multiplicative ℤ) n = 1 := by
  rw [normalSubgroupGrowth_eq_subgroupGrowth, subgroupGrowth_multiplicative_int hn]

/-- Cumulative subgroup growth of `Multiplicative ℤ` up to `N` equals `N`. -/
@[simp, grind =] theorem cumulSubgroupGrowth_multiplicative_int (N : ℕ) :
    cumulSubgroupGrowth (Multiplicative ℤ) N = N := by
  rw [cumulSubgroupGrowth_eq_sum_Icc]
  have hsum : ∀ k ∈ Finset.Icc 1 N, subgroupGrowth (Multiplicative ℤ) k = 1 := fun k hk ↦
    subgroupGrowth_multiplicative_int (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]; omega

/-- Cumulative normal subgroup growth of `Multiplicative ℤ` up to `N` equals `N`. -/
@[simp, grind =] theorem cumulNormalSubgroupGrowth_multiplicative_int (N : ℕ) :
    cumulNormalSubgroupGrowth (Multiplicative ℤ) N = N := by
  rw [cumulNormalSubgroupGrowth_eq_cumulSubgroupGrowth, cumulSubgroupGrowth_multiplicative_int]

/-- `ℕ → Multiplicative (ZMod 2)` has infinitely many subgroups of index `2`. -/
theorem infinite_subgroupsOfIndex_two_pi_nat_zmod_two :
    (subgroupsOfIndex (ℕ → Multiplicative (ZMod 2)) 2).Infinite := by
  let G := ℕ → Multiplicative (ZMod 2)
  let π : ℕ → (G →* Multiplicative (ZMod 2)) :=
    fun k ↦ Pi.evalMonoidHom (fun _ : ℕ ↦ Multiplicative (ZMod 2)) k
  have hmem : ∀ k : ℕ, (π k).ker ∈ subgroupsOfIndex G 2 := fun k ↦ by
    rw [mem_subgroupsOfIndex_iff, Subgroup.index_ker,
      MonoidHom.range_eq_top_of_surjective (π k) (Function.surjective_eval k), Subgroup.card_top]
    exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)
  have hinj : Function.Injective (fun k : ℕ ↦
      (⟨(π k).ker, hmem k⟩ : ↥(subgroupsOfIndex G 2))) := by
    intro i j hij; by_contra hne
    have hker : (π i).ker = (π j).ker := congrArg Subtype.val hij
    let v : G := Function.update (1 : G) i (Multiplicative.ofAdd (1 : ZMod 2))
    have hvj : v ∈ (π j).ker := by
      change Function.update (1 : G) i (Multiplicative.ofAdd (1 : ZMod 2)) j = 1
      rw [Function.update_of_ne (Ne.symm hne), Pi.one_apply]
    have hvi : v ∈ (π i).ker := hker.symm ▸ hvj
    change Function.update (1 : G) i (Multiplicative.ofAdd (1 : ZMod 2)) i = 1 at hvi
    rw [Function.update_self] at hvi
    exact one_ne_zero (Multiplicative.ofAdd.injective hvi)
  exact Set.infinite_coe_iff.mp (Infinite.of_injective _ hinj)

/-- `ℕ → Multiplicative (ZMod 2)` does not have finite subgroup growth. -/
theorem not_hasFiniteSubgroupGrowth_pi_nat_zmod_two :
    ¬ HasFiniteSubgroupGrowth (ℕ → Multiplicative (ZMod 2)) :=
  fun h ↦ infinite_subgroupsOfIndex_two_pi_nat_zmod_two (h.finite_subgroupsOfIndex two_ne_zero)

end Witnesses

end Group

end
