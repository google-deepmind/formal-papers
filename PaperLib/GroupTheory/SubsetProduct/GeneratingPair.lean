module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.Algebra.Group.Subgroup.Finite

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.FinCases

/-!
# Subset Generating Pairs, CLT Groups, and Subgroup Product Dichotomy

Finite group-theoretic infrastructure on subset generating pairs, square-root bounds for cyclic
and finite abelian groups, deterministic counting bounds for arbitrary finite groups, and the
subgroup product pigeonhole dichotomy for CLT groups:

1. **Subset generating pairs (`Subgroup.IsGeneratingPair` / `AddSubgroup.IsGeneratingPair`)**:
   `(S₁ : Set G) * (S₂ : Set G) = Set.univ`, inversion symmetry, isomorphism transport, and coset
   transversal constructions.
2. **Direct products**: closure of `IsGeneratingPair` under `Finset.product`.
3. **Cyclic groups `ZMod n`**: generating pairs of sizes `⌈√n⌉` and `≤ n / ⌈√n⌉ + 1` (giving
   `(s, s)` when `n = s ^ 2`) and `≤ 2 √n` for `2 ≤ n`.
4. **Odd prime-power products `ZMod (p ^ k) × ZMod (p ^ l)`**: base-`p` digit-splitting
   generating pairs of size `p ^ ((k + l) / 2)`.
5. **Arbitrary finite abelian groups**: `≤ 2 √|G|` generating pairs via primary decomposition.
6. **Arbitrary finite groups**: deterministic counting giving size `⌈√(|G| log |G|)⌉` for `1 < |G|`.
7. **Subgroup product dichotomy and CLT groups**: `(G₁ : Set G) * (H : Set G) = Set.univ ∨
   1 < Fintype.card ↥(G₁ ⊓ H)` when `|G| / |H| ≤ |G₁|`, `Group.IsCLT`, `CommGroup.isCLT`,
   subgroup complements, and `alternatingGroup (Fin 4)`.

## Main declarations

- `Subgroup.IsGeneratingPair`, `AddSubgroup.IsGeneratingPair`, `Subgroup.isGeneratingPair_def`,
  `AddSubgroup.isGeneratingPair_def`, `Subgroup.isGeneratingPair_iff_mul_eq_univ`,
  `AddSubgroup.isGeneratingPair_iff_add_eq_univ`, `Subgroup.IsGeneratingPair.symm_inv`,
  `AddSubgroup.IsGeneratingPair.symm_neg`, `Subgroup.IsGeneratingPair.map_mulEquiv`,
  `AddSubgroup.IsGeneratingPair.map_addEquiv`, `Subgroup.toFinset`, `AddSubgroup.toFinset`,
  `Subgroup.toFinset_def`, `AddSubgroup.toFinset_def`, `Subgroup.mem_toFinset`,
  `AddSubgroup.mem_toFinset`, `Subgroup.coe_toFinset`, `AddSubgroup.coe_toFinset`,
  `Subgroup.card_toFinset`, `AddSubgroup.card_toFinset`,
  `Subgroup.isGeneratingPair_cosetTransversal`, `AddSubgroup.isGeneratingPair_cosetTransversal`,
  `Subgroup.exists_cosetTransversal`, `AddSubgroup.exists_cosetTransversal`,
  `Subgroup.IsGeneratingPair.prod`, `AddSubgroup.IsGeneratingPair.prod`.
- `AddSubgroup.exists_isGeneratingPair_zmod`,
  `AddSubgroup.exists_isGeneratingPair_zmod_le_two_mul_sqrt`,
  `AddSubgroup.exists_isGeneratingPair_zmod_prime_pow_prod`,
  `AddSubgroup.exists_isGeneratingPair_finite_comm`, `Subgroup.exists_isGeneratingPair_finite_comm`.
- `Subgroup.exists_isGeneratingPair_finite`, `Subgroup.mul_eq_univ_or_card_inf_gt_one`,
  `Group.IsCLT`, `AddGroup.IsCLT`, `Group.isCLT_def`, `AddGroup.isCLT_def`,
  `CommGroup.isCLT`, `AddCommGroup.isCLT`, `Group.IsCLT.exists_subgroup_card_eq_div`,
  `Subgroup.IsComplement'.card_eq_div_and_inf_eq_bot`, `alternatingGroup.not_isCLT_fin_four`.

## References

* Ashwin Nayak, *Deterministic Algorithms for the Hidden Subgroup Problem*, arXiv:2104.14436
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Subset Generating Pairs & Coset Transversals -/

namespace Subgroup

/-- Two finite subsets `S₁, S₂` of `G` form a *generating pair* if every `g : G` factors as
`x * y` with `x ∈ S₁` and `y ∈ S₂`. -/
@[to_additive
  /-- Two finite subsets `S₁, S₂` of `G` form a *generating pair* if every `g : G` decomposes as
  `x + y` with `x ∈ S₁` and `y ∈ S₂`. -/]
def IsGeneratingPair {G : Type*} [Group G] (S₁ S₂ : Finset G) : Prop :=
  ∀ g : G, ∃ x ∈ S₁, ∃ y ∈ S₂, x * y = g

/-- Definitional characterization of `Subgroup.IsGeneratingPair`. -/
@[to_additive /-- Definitional characterization of `AddSubgroup.IsGeneratingPair`. -/]
theorem isGeneratingPair_def {G : Type*} [Group G] (S₁ S₂ : Finset G) :
    IsGeneratingPair S₁ S₂ ↔ ∀ g : G, ∃ x ∈ S₁, ∃ y ∈ S₂, x * y = g := Iff.rfl

/-- `(S₁, S₂)` is a generating pair iff `(S₁ : Set G) * (S₂ : Set G) = Set.univ`. -/
@[to_additive (attr := simp, grind =)
  /-- `(S₁, S₂)` is an additive generating pair iff `(S₁ : Set G) + (S₂ : Set G) = Set.univ`. -/]
theorem isGeneratingPair_iff_mul_eq_univ {G : Type*} [Group G] (S₁ S₂ : Finset G) :
    IsGeneratingPair S₁ S₂ ↔ (S₁ : Set G) * (S₂ : Set G) = Set.univ := by
  simp only [isGeneratingPair_def, Set.eq_univ_iff_forall, Set.mem_mul, Finset.mem_coe]

/-- Inversion symmetry for generating pairs. -/
@[to_additive /-- Negation symmetry for additive generating pairs. -/]
theorem IsGeneratingPair.symm_inv {G : Type*} [Group G] [DecidableEq G] {S₁ S₂ : Finset G}
    (h : IsGeneratingPair S₁ S₂) : IsGeneratingPair (S₂.image Inv.inv) (S₁.image Inv.inv) := by
  intro g; obtain ⟨x, hx, y, hy, hxy⟩ := h g⁻¹
  exact ⟨y⁻¹, Finset.mem_image_of_mem _ hy, x⁻¹, Finset.mem_image_of_mem _ hx,
    by rw [← mul_inv_rev, hxy, inv_inv]⟩

/-- Transporting a generating pair `(S₁, S₂)` along `e : G ≃* H`. -/
@[to_additive /-- Transporting an additive generating pair `(S₁, S₂)` along `e : G ≃+ H`. -/]
theorem IsGeneratingPair.map_mulEquiv {G H : Type*} [Group G] [Group H]
    {S₁ S₂ : Finset G} (h : IsGeneratingPair S₁ S₂) (e : G ≃* H) :
    IsGeneratingPair (S₁.map e.toEquiv.toEmbedding) (S₂.map e.toEquiv.toEmbedding) := by
  intro y; obtain ⟨x₁, hx₁, x₂, hx₂, hx⟩ := h (e.symm y)
  exact ⟨e x₁, Finset.mem_map.mpr ⟨x₁, hx₁, rfl⟩,
    e x₂, Finset.mem_map.mpr ⟨x₂, hx₂, rfl⟩, by rw [← map_mul, hx, e.apply_symm_apply]⟩

/-- Finite subset of elements of a subgroup `H` in a finite group `G`. -/
@[to_additive /-- Finite subset of elements of an additive subgroup `H` in `G`. -/]
noncomputable def toFinset {G : Type*} [Group G] [Fintype G] (H : Subgroup G) : Finset G :=
  @Set.toFinset G (H : Set G) (Fintype.ofFinite _)

/-- Definitional unfolding of `Subgroup.toFinset`. -/
@[to_additive /-- Definitional unfolding of `AddSubgroup.toFinset`. -/]
lemma toFinset_def {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    H.toFinset = @Set.toFinset G (H : Set G) (Fintype.ofFinite _) := rfl

/-- Membership in `H.toFinset` coincides with membership in `H`. -/
@[to_additive (attr := simp, grind =) /-- Membership in `H.toFinset` coincides with `H`. -/]
theorem mem_toFinset {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (g : G) :
    g ∈ H.toFinset ↔ g ∈ H := @Set.mem_toFinset G (H : Set G) (Fintype.ofFinite _) g

/-- Coercion of `H.toFinset` to `Set G` equals `(H : Set G)`. -/
@[to_additive (attr := simp) /-- Coercion of `H.toFinset` to `Set G` equals `(H : Set G)`. -/]
theorem coe_toFinset {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    (H.toFinset : Set G) = H := @Set.coe_toFinset G (H : Set G) (Fintype.ofFinite _)

/-- Cardinality of `H.toFinset` equals `Nat.card H`. -/
@[to_additive (attr := simp) /-- Cardinality of `H.toFinset` equals `Nat.card H`. -/]
theorem card_toFinset {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    H.toFinset.card = Nat.card H := by
  rw [← Set.ncard_coe_finset, coe_toFinset, Set.ncard_def]; rfl

/-- If `T : Finset G` satisfies `∀ g : G, ∃ t ∈ T, g * t⁻¹ ∈ H`, then `(H.toFinset, T)` is a
generating pair of `G`. -/
@[to_additive
  /-- If `T : Finset G` satisfies `∀ g : G, ∃ t ∈ T, g + -t ∈ H`, then `(H.toFinset, T)` is an
  additive generating pair of `G`. -/]
theorem isGeneratingPair_cosetTransversal {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (T : Finset G) (hT : ∀ g : G, ∃ t ∈ T, g * t⁻¹ ∈ H) :
    IsGeneratingPair H.toFinset T := fun g ↦ by
  obtain ⟨t, ht, hgt⟩ := hT g
  exact ⟨g * t⁻¹, (mem_toFinset H _).mpr hgt, t, ht, inv_mul_cancel_right g t⟩

/-- Every subgroup `H` of a finite group `G` admits a right coset transversal `T : Finset G` of
cardinality `H.index` via `Quotient.out`. -/
@[to_additive
  /-- Every additive subgroup `H` of a finite additive group `G` admits a right coset transversal
  `T : Finset G` of cardinality `H.index` via `Quotient.out`. -/]
theorem exists_cosetTransversal {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    ∃ T : Finset G, (∀ g : G, ∃ t ∈ T, g * t⁻¹ ∈ H) ∧ T.card = H.index := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let f : G ⧸ H → G := fun q ↦ (Quotient.out q)⁻¹
  have hf : Function.Injective f := fun q₁ q₂ h ↦ by
    rw [← Quotient.out_eq' q₁, ← Quotient.out_eq' q₂, inv_injective h]
  refine ⟨Finset.univ.image f, fun g ↦ ?_, ?_⟩
  · refine ⟨f (QuotientGroup.mk (s := H) g⁻¹), Finset.mem_image_of_mem f (Finset.mem_univ _), ?_⟩
    have hmk : QuotientGroup.mk (s := H) (Quotient.out (QuotientGroup.mk (s := H) g⁻¹)) =
        QuotientGroup.mk (s := H) g⁻¹ := Quotient.out_eq' _
    simpa [f, mul_inv_rev] using H.inv_mem (QuotientGroup.eq.mp hmk)
  · rw [Finset.card_image_of_injective Finset.univ hf, Finset.card_univ, index,
      Nat.card_eq_fintype_card]

/-! ### 2. Direct Product of Generating Pairs -/

/-- Cartesian product of generating pairs of `G₁` and `G₂`. -/
@[to_additive AddSubgroup.IsGeneratingPair.prod
  /-- Cartesian product of additive generating pairs of `G₁` and `G₂`. -/]
theorem IsGeneratingPair.prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {S₁ S₂ : Finset G₁} {T₁ T₂ : Finset G₂}
    (hS : IsGeneratingPair S₁ S₂) (hT : IsGeneratingPair T₁ T₂) :
    IsGeneratingPair (S₁ ×ˢ T₁) (S₂ ×ˢ T₂) := fun ⟨g₁, g₂⟩ ↦ by
  obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁⟩ := hS g₁; obtain ⟨x₂, hx₂, y₂, hy₂, hxy₂⟩ := hT g₂
  exact ⟨(x₁, x₂), Finset.mem_product.mpr ⟨hx₁, hx₂⟩,
    (y₁, y₂), Finset.mem_product.mpr ⟨hy₁, hy₂⟩, Prod.ext hxy₁ hxy₂⟩

end Subgroup

/-! ### 3. Explicit Generating Pairs for Cyclic Groups `ZMod n` -/

namespace AddSubgroup

private lemma card_image_mul_natCast_range (d q n : ℕ) (hd : 1 ≤ d) (hqn : ∀ j < q, d * j < n) :
    ((Finset.range q).image (fun j : ℕ ↦ ((d * j : ℕ) : ZMod n))).card = q := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ heq
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hqn j₁ (Finset.mem_range.mp hj₁)),
    Nat.mod_eq_of_lt (hqn j₂ (Finset.mem_range.mp hj₂))] at hval
  exact Nat.eq_of_mul_eq_mul_left hd hval

private lemma zmod_mul_decomp {d n : ℕ} [NeZero n] (g : ZMod n) :
    ((1 * (g.val % d) : ℕ) : ZMod n) + ((d * (g.val / d) : ℕ) : ZMod n) = g := by
  have hcast := congrArg (Nat.cast : ℕ → ZMod n)
    (show 1 * (g.val % d) + d * (g.val / d) = g.val by rw [one_mul, Nat.mod_add_div])
  rw [Nat.cast_add] at hcast; exact hcast.trans (ZMod.natCast_zmod_val g)

private lemma exists_isGeneratingPair_zmod_mul (d q : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q) :
    ∃ S₁ S₂ : Finset (ZMod (d * q)), IsGeneratingPair S₁ S₂ ∧ S₁.card = d ∧ S₂.card = q := by
  let : NeZero (d * q) := ⟨Nat.ne_of_gt (Nat.mul_pos hd hq)⟩
  refine ⟨(Finset.range d).image (fun i : ℕ ↦ ((1 * i : ℕ) : ZMod (d * q))),
    (Finset.range q).image (fun j : ℕ ↦ ((d * j : ℕ) : ZMod (d * q))), fun g ↦
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt g.val hd)),
       _, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (ZMod.val_lt g))),
       zmod_mul_decomp g⟩,
    card_image_mul_natCast_range 1 d (d * q) le_rfl
      (fun i hi ↦ by simpa using lt_of_lt_of_le hi (Nat.le_mul_of_pos_right d hq)),
    card_image_mul_natCast_range d q (d * q) hd (fun j hj ↦ Nat.mul_lt_mul_of_pos_left hj hd)⟩

/-- Explicit generating pair for `ZMod n` (`1 ≤ n`): `S₁.card = Nat.ceil (Real.sqrt n)`,
`S₂.card ≤ n / S₁.card + 1`, and `S₁.card = s ∧ S₂.card = s` whenever `n = s ^ 2`. -/
theorem exists_isGeneratingPair_zmod (n : ℕ) (hn : 1 ≤ n) :
    ∃ S₁ S₂ : Finset (ZMod n),
      IsGeneratingPair S₁ S₂ ∧ S₁.card = Nat.ceil (Real.sqrt n) ∧
        S₂.card ≤ n / S₁.card + 1 ∧ (∀ s : ℕ, n = s ^ 2 → S₁.card = s ∧ S₂.card = s) := by
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let m : ℕ := Nat.ceil (Real.sqrt n)
  have hm_def : m = Nat.ceil (Real.sqrt n) := rfl
  have hm_pos : 1 ≤ m := by
    exact_mod_cast (Real.one_le_sqrt.mpr (by exact_mod_cast hn)).trans (Nat.le_ceil (Real.sqrt n))
  have hm_le : m ≤ n := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact Nat.ceil_le.mpr <| (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  let q : ℕ := (n - 1) / m + 1
  have hq_def : q = (n - 1) / m + 1 := rfl
  let S₁ : Finset (ZMod n) := (Finset.range m).image (fun i : ℕ ↦ ((1 * i : ℕ) : ZMod n))
  let S₂ : Finset (ZMod n) := (Finset.range q).image (fun j : ℕ ↦ ((m * j : ℕ) : ZMod n))
  have hS₁ : S₁.card = m := card_image_mul_natCast_range 1 m n le_rfl
    (fun i hi ↦ by simpa using lt_of_lt_of_le hi hm_le)
  have hS₂ : S₂.card = q := card_image_mul_natCast_range m q n hm_pos fun j hj ↦ by
    rw [mul_comm]
    exact lt_of_le_of_lt
      ((Nat.mul_le_mul_right m (Nat.lt_succ_iff.mp hj)).trans (Nat.div_mul_le_self (n - 1) m))
      (Nat.sub_lt hn Nat.one_pos)
  refine ⟨S₁, S₂, fun g ↦
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt g.val hm_pos)),
     _, Finset.mem_image_of_mem _ (Finset.mem_range.mpr
       (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_sub_one_of_lt (ZMod.val_lt g))))),
     zmod_mul_decomp g⟩, hS₁.trans hm_def,
    by rw [hS₂, hq_def, hS₁]; exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le n 1)) 1,
    ?_⟩
  rintro s rfl
  have hs_pos : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr fun hs0 ↦ by simp [hs0] at hn
  have hm_s : m = s := by
    rw [hm_def, show ((s ^ 2 : ℕ) : ℝ) = (s : ℝ) ^ 2 by push_cast; ring,
      Real.sqrt_sq (by positivity), Nat.ceil_natCast]
  refine ⟨hS₁.trans hm_s, ?_⟩
  rw [hS₂, hq_def, hm_s]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs_pos)
  have hsq1 : (k + 1) ^ 2 = k + (k + 1) * k + 1 := by ring
  rw [show (k + 1) ^ 2 - 1 = k + (k + 1) * k by omega,
    Nat.add_mul_div_left _ _ (Nat.succ_pos k), Nat.div_eq_of_lt (Nat.lt_succ_self k), zero_add]

/-- Every cyclic group `ZMod n` (`2 ≤ n`) admits a generating pair `(S₁, S₂)` with both
`S₁.card ≤ 2 * Real.sqrt n` and `S₂.card ≤ 2 * Real.sqrt n`. -/
theorem exists_isGeneratingPair_zmod_le_two_mul_sqrt (n : ℕ) (hn : 2 ≤ n) :
    ∃ S₁ S₂ : Finset (ZMod n), IsGeneratingPair S₁ S₂ ∧
      (S₁.card : ℝ) ≤ 2 * Real.sqrt n ∧ (S₂.card : ℝ) ≤ 2 * Real.sqrt n := by
  obtain ⟨S₁, S₂, hgen, h1, h2, -⟩ := exists_isGeneratingPair_zmod n (by omega)
  have hsqrt_one : (1 : ℝ) ≤ Real.sqrt n :=
    Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  have hsqrt_pos : (0 : ℝ) < Real.sqrt n := lt_of_lt_of_le zero_lt_one hsqrt_one
  refine ⟨S₁, S₂, hgen, ?_, ?_⟩
  · linarith [show (S₁.card : ℝ) < Real.sqrt n + 1 from
      h1 ▸ Nat.ceil_lt_add_one (Real.sqrt_nonneg n)]
  · have hle1 : (S₂.card : ℝ) ≤ ((n / S₁.card : ℕ) : ℝ) + 1 := by exact_mod_cast h2
    have hle2 : ((n / S₁.card : ℕ) : ℝ) ≤ (n : ℝ) / (S₁.card : ℝ) := Nat.cast_div_le
    have hle3 : (n : ℝ) / (S₁.card : ℝ) ≤ Real.sqrt n :=
      (div_le_div_of_nonneg_left (by positivity) hsqrt_pos
        (h1 ▸ Nat.le_ceil (Real.sqrt n))).trans_eq Real.div_sqrt
    linarith

/-! ### 4. Explicit Generating Pairs for Odd Prime-Power Products -/

/-- Explicit base-`p` digit-splitting generating pair for `ZMod (p ^ k) × ZMod (p ^ l)` when `p` is
prime and `k, l` are odd, with `S₁.card = p ^ ((k + l) / 2)` and `S₂.card = p ^ ((k + l) / 2)`. -/
theorem exists_isGeneratingPair_zmod_prime_pow_prod {p k l : ℕ}
    (hp : p.Prime) (hk : Odd k) (hl : Odd l) :
    ∃ S₁ S₂ : Finset (ZMod (p ^ k) × ZMod (p ^ l)), IsGeneratingPair S₁ S₂ ∧
      S₁.card = p ^ ((k + l) / 2) ∧ S₂.card = p ^ ((k + l) / 2) := by
  obtain ⟨a, rfl⟩ := hk; obtain ⟨b, rfl⟩ := hl
  rw [show p ^ (2 * a + 1) = p ^ a * p ^ (a + 1) by ring,
    show p ^ (2 * b + 1) = p ^ (b + 1) * p ^ b by ring,
    show (2 * a + 1 + (2 * b + 1)) / 2 = a + b + 1 by omega]
  obtain ⟨A₁, A₂, hA, hA₁, hA₂⟩ := exists_isGeneratingPair_zmod_mul (p ^ a) (p ^ (a + 1))
    (Nat.one_le_pow _ _ hp.pos) (Nat.one_le_pow _ _ hp.pos)
  obtain ⟨B₁, B₂, hB, hB₁, hB₂⟩ := exists_isGeneratingPair_zmod_mul (p ^ (b + 1)) (p ^ b)
    (Nat.one_le_pow _ _ hp.pos) (Nat.one_le_pow _ _ hp.pos)
  refine ⟨A₁ ×ˢ B₁, A₂ ×ˢ B₂, AddSubgroup.IsGeneratingPair.prod hA hB, ?_, ?_⟩
  · rw [Finset.card_product, hA₁, hB₁, ← pow_add, add_assoc]
  · rw [Finset.card_product, hA₂, hB₂, ← pow_add]; ring_nf

/-! ### 5. Generating Pairs for Arbitrary Finite Abelian Groups -/

private abbrev PrimePowSpec := {x : ℕ × ℕ // 1 ≤ x.1}

private instance (x : PrimePowSpec) : NeZero (x.val.1 ^ x.val.2) :=
  ⟨Nat.ne_of_gt (Nat.pow_pos x.property)⟩

private def AbelianProd : List PrimePowSpec → Type
  | [] => PUnit
  | x :: rest => ZMod (x.val.1 ^ x.val.2) × AbelianProd rest

private instance instAddCommGroupAbelianProd : ∀ L : List PrimePowSpec, AddCommGroup (AbelianProd L)
  | [] => inferInstanceAs (AddCommGroup PUnit)
  | x :: rest => @Prod.instAddCommGroup (ZMod (x.val.1 ^ x.val.2)) (AbelianProd rest) inferInstance
      (instAddCommGroupAbelianProd rest)

private instance instFintypeAbelianProd : ∀ L : List PrimePowSpec, Fintype (AbelianProd L)
  | [] => inferInstanceAs (Fintype PUnit)
  | x :: rest => @instFintypeProd (ZMod (x.val.1 ^ x.val.2)) (AbelianProd rest) inferInstance
      (instFintypeAbelianProd rest)

private lemma card_abelianProd :
    ∀ L : List PrimePowSpec,
      Fintype.card (AbelianProd L) = (L.map fun y : PrimePowSpec ↦ y.val.1 ^ y.val.2).prod
  | [] => Fintype.card_punit
  | x :: rest => by simp [AbelianProd, Fintype.card_prod, ZMod.card, card_abelianProd rest]

private lemma nat_coprime_pow_list_prod (p e : ℕ) (hp : p.Prime) :
    ∀ rest : List PrimePowSpec, p ∉ rest.map (fun y ↦ y.val.1) →
      (∀ y ∈ rest, y.val.1.Prime ∧ 1 ≤ y.val.2) →
      Nat.Coprime (p ^ e) (rest.map fun y : PrimePowSpec ↦ y.val.1 ^ y.val.2).prod
  | [], _, _ => by simp
  | y :: tl, hnot, hrest => by
    rw [List.map_cons, List.mem_cons, not_or] at hnot
    have hy := hrest y List.mem_cons_self
    rw [List.map_cons, List.prod_cons]
    exact (((Nat.coprime_primes hp hy.1).mpr hnot.1).pow e y.val.2).mul_right
      (nat_coprime_pow_list_prod p e hp tl hnot.2 (fun z hz ↦ hrest z (List.mem_cons_of_mem _ hz)))

private noncomputable def zmodMulEquivOfCoprime {a b : ℕ}
    (hcop : Nat.Coprime a b) : ZMod (a * b) ≃+ ZMod a × ZMod b :=
  let f : Fin 2 → ℕ := ![a, b]
  have hf : Pairwise (fun i j ↦ Nat.Coprime (f i) (f j)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hcop | exact hcop.symm
  ((ZMod.ringEquivCongr (by simp [f])).toAddEquiv).trans ((ZMod.prodEquivPi f hf).toAddEquiv.trans {
    toFun := fun g ↦ ⟨g 0, g 1⟩
    invFun := fun ⟨x, y⟩ i ↦ match i with | ⟨0, _⟩ => x | ⟨1, _⟩ => y
    left_inv := fun g ↦ by ext i; fin_cases i <;> rfl
    right_inv := fun ⟨_, _⟩ ↦ rfl, map_add' := fun _ _ ↦ rfl })

private lemma exists_zmod_equiv_abelianProd_of_nodup :
    ∀ L : List PrimePowSpec, (L.map fun x ↦ x.val.1).Nodup →
      (∀ x ∈ L, x.val.1.Prime ∧ 1 ≤ x.val.2) →
      ∃ N : ℕ, 1 ≤ N ∧ Fintype.card (AbelianProd L) = N ∧
        Nonempty (ZMod N ≃+ AbelianProd L)
  | [], _, _ => ⟨1, le_rfl, card_abelianProd [], ⟨{
      toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun ⟨⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl }⟩⟩
  | x :: rest, hnodup, hL => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hrest : ∀ y ∈ rest, y.val.1.Prime ∧ 1 ≤ y.val.2 :=
      fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)
    obtain ⟨N', hN', hcard', ⟨eRest⟩⟩ :=
      exists_zmod_equiv_abelianProd_of_nodup rest hnodup.2 hrest
    have hx : x.val.1.Prime ∧ 1 ≤ x.val.2 := hL x List.mem_cons_self
    have hcop : Nat.Coprime (x.val.1 ^ x.val.2) N' :=
      (hcard'.symm.trans (card_abelianProd rest)) ▸
        nat_coprime_pow_list_prod x.val.1 x.val.2 hx.1 rest hnodup.1 hrest
    let : NeZero N' := ⟨by omega⟩
    exact ⟨x.val.1 ^ x.val.2 * N', Nat.mul_pos (Nat.pow_pos hx.1.pos) hN',
      by simp [AbelianProd, Fintype.card_prod, ZMod.card, hcard'],
      ⟨(zmodMulEquivOfCoprime hcop).trans ((AddEquiv.refl _).prodCongr eRest)⟩⟩

private def abelianProdRemoveEquiv :
    ∀ (r₁ : List PrimePowSpec) (x : PrimePowSpec) (r₂ : List PrimePowSpec),
      AbelianProd (r₁ ++ x :: r₂) ≃+ ZMod (x.val.1 ^ x.val.2) × AbelianProd (r₁ ++ r₂)
  | [], _, _ => AddEquiv.refl _
  | y :: r₁, x, r₂ =>
    ((AddEquiv.refl (ZMod (y.val.1 ^ y.val.2))).prodCongr (abelianProdRemoveEquiv r₁ x r₂)).trans
      (AddEquiv.prodAssoc.symm.trans
        (((AddEquiv.prodComm).prodCongr
          (AddEquiv.refl (AbelianProd (r₁ ++ r₂)))).trans AddEquiv.prodAssoc))

private lemma exists_remove_two_same_fst :
    ∀ (L : List PrimePowSpec), ¬ (L.map fun x ↦ x.val.1).Nodup →
      ∃ (p k l : ℕ) (hp : 1 ≤ p) (L₂ : List PrimePowSpec),
        (⟨(p, k), hp⟩ : PrimePowSpec) ∈ L ∧ (⟨(p, l), hp⟩ : PrimePowSpec) ∈ L ∧
        L₂.length + 2 = L.length ∧ (∀ x ∈ L₂, x ∈ L) ∧
        Nonempty (AbelianProd L ≃+ (ZMod (p ^ k) × ZMod (p ^ l)) × AbelianProd L₂)
  | [], h => absurd List.nodup_nil h
  | ⟨(p, k), hp⟩ :: tl, h => by
    rw [List.map_cons, List.nodup_cons, not_and] at h
    by_cases hp_mem : p ∈ tl.map (fun x ↦ x.val.1)
    · obtain ⟨⟨⟨q, l⟩, _⟩, hmem, hqp⟩ := List.mem_map.mp hp_mem
      dsimp only at hqp; subst hqp
      obtain ⟨r₁, r₂, rfl⟩ := List.mem_iff_append.mp hmem
      refine ⟨q, k, l, hp, r₁ ++ r₂, List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr List.mem_cons_self)),
        by simp [Nat.add_assoc], fun x hx ↦ List.mem_cons_of_mem _ ?_,
        ⟨((AddEquiv.refl (ZMod (q ^ k))).prodCongr
          (abelianProdRemoveEquiv r₁ ⟨(q, l), hp⟩ r₂)).trans AddEquiv.prodAssoc.symm⟩⟩
      rcases List.mem_append.mp hx with hx₁ | hx₂
      · exact List.mem_append_left _ hx₁
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx₂)
    · obtain ⟨p', k', l', hp', L₂, hk_mem, hl_mem, hlen, hsub, ⟨e⟩⟩ :=
        exists_remove_two_same_fst tl (h hp_mem)
      let swap12 : ZMod (p ^ k) × (ZMod (p' ^ k') × ZMod (p' ^ l')) × AbelianProd L₂ ≃+
          (ZMod (p' ^ k') × ZMod (p' ^ l')) × (ZMod (p ^ k) × AbelianProd L₂) :=
        AddEquiv.prodAssoc.symm.trans
          (((AddEquiv.prodComm).prodCongr
            (AddEquiv.refl (AbelianProd L₂))).trans AddEquiv.prodAssoc)
      refine ⟨p', k', l', hp', ⟨(p, k), hp⟩ :: L₂, List.mem_cons_of_mem _ hk_mem,
        List.mem_cons_of_mem _ hl_mem, by simp [hlen], fun x hx ↦ ?_,
        ⟨((AddEquiv.refl (ZMod (p ^ k))).prodCongr e).trans swap12⟩⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub x hx')

private lemma exists_isGeneratingPair_of_addEquiv {G H : Type*} [AddGroup G] [AddGroup H]
    {S₁ S₂ : Finset G} (h : IsGeneratingPair S₁ S₂) (e : G ≃+ H) :
    ∃ T₁ T₂ : Finset H, IsGeneratingPair T₁ T₂ ∧ T₁.card = S₁.card ∧ T₂.card = S₂.card :=
  ⟨S₁.map e.toEquiv.toEmbedding, S₂.map e.toEquiv.toEmbedding, h.map_addEquiv e,
    Finset.card_map _, Finset.card_map _⟩

private lemma exists_isGeneratingPair_of_prod_equiv
    {G G₁ G₂ : Type*} [AddGroup G] [AddGroup G₁] [AddGroup G₂]
    [Fintype G] [Fintype G₁] [Fintype G₂]
    (e : G ≃+ G₁ × G₂) {a : ℕ} (ha : (a : ℝ) = Real.sqrt (Fintype.card G₁))
    (hA : ∃ A₁ A₂ : Finset G₁, IsGeneratingPair A₁ A₂ ∧ A₁.card = a ∧ A₂.card = a)
    (hB : ∃ B₁ B₂ : Finset G₂, IsGeneratingPair B₁ B₂ ∧
      (B₁.card : ℝ) ≤ 2 * Real.sqrt (Fintype.card G₂) ∧
      (B₂.card : ℝ) ≤ 2 * Real.sqrt (Fintype.card G₂)) :
    ∃ S₁ S₂ : Finset G, IsGeneratingPair S₁ S₂ ∧
      (S₁.card : ℝ) ≤ 2 * Real.sqrt (Fintype.card G) ∧
      (S₂.card : ℝ) ≤ 2 * Real.sqrt (Fintype.card G) := by
  obtain ⟨A₁, A₂, hA_gen, hA₁, hA₂⟩ := hA; obtain ⟨B₁, B₂, hB_gen, hB₁, hB₂⟩ := hB
  obtain ⟨S₁, S₂, hS, hS₁, hS₂⟩ :=
    exists_isGeneratingPair_of_addEquiv (AddSubgroup.IsGeneratingPair.prod hA_gen hB_gen) e.symm
  have hcard : Fintype.card G = Fintype.card G₁ * Fintype.card G₂ := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod]
  refine ⟨S₁, S₂, hS, ?_, ?_⟩
  · rw [hS₁, Finset.card_product, hA₁, Nat.cast_mul, ha, hcard, Nat.cast_mul,
      Real.sqrt_mul (by positivity)]
    nlinarith [Real.sqrt_nonneg (Fintype.card G₂)]
  · rw [hS₂, Finset.card_product, hA₂, Nat.cast_mul, ha, hcard, Nat.cast_mul,
      Real.sqrt_mul (by positivity)]
    nlinarith [Real.sqrt_nonneg (Fintype.card G₂)]

private lemma exists_isGeneratingPair_abelianProd :
    ∀ (m : ℕ) (L : List PrimePowSpec), L.length ≤ m → (∀ x ∈ L, x.val.1.Prime ∧ 1 ≤ x.val.2) →
      ∃ S₁ S₂ : Finset (AbelianProd L), IsGeneratingPair S₁ S₂ ∧
        (S₁.card : ℝ) ≤ 2 * Real.sqrt (Fintype.card (AbelianProd L)) ∧
        (S₂.card : ℝ) ≤ 2 * Real.sqrt (Fintype.card (AbelianProd L))
  | _, [], _, _ => by
    let u : AbelianProd [] := PUnit.unit
    refine ⟨{u}, {u}, fun ⟨⟩ ↦ ⟨u, by simp, u, by simp, rfl⟩, ?_, ?_⟩ <;>
      · change ((1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((1 : ℕ) : ℝ); norm_num
  | 0, _ :: _, hlen, _ => absurd hlen (by simp)
  | m + 1, hd :: tl, hlen, hL => by
    by_cases heven : ∃ x ∈ hd :: tl, Even x.val.2
    · obtain ⟨⟨⟨p, e⟩, hp1⟩, hmem, ⟨s, rfl⟩⟩ := heven
      obtain ⟨hp, _⟩ := hL ⟨(p, s + s), hp1⟩ hmem
      let x : PrimePowSpec := ⟨(p, s + s), hp1⟩
      have : NeZero (p ^ (s + s)) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
      obtain ⟨r₁, r₂, hLeq⟩ := List.mem_iff_append.mp hmem
      have hlen' : (r₁ ++ r₂).length ≤ m := by
        have h1 : (r₁ ++ x :: r₂).length = (r₁ ++ r₂).length + 1 := by simp; omega
        rw [← hLeq] at h1; omega
      have hL' : ∀ y ∈ r₁ ++ r₂, y.val.1.Prime ∧ 1 ≤ y.val.2 := fun y hy ↦ by
        apply hL y; rw [hLeq]
        rcases List.mem_append.mp hy with hy₁ | hy₂
        · exact List.mem_append_left _ hy₁
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy₂)
      obtain ⟨A₁, A₂, hA, -, -, hAsq⟩ :=
        exists_isGeneratingPair_zmod (p ^ (s + s)) (Nat.one_le_pow _ _ hp.pos)
      obtain ⟨hA₁, hA₂⟩ := hAsq (p ^ s) (by ring)
      have ha : ((p ^ s : ℕ) : ℝ) = Real.sqrt (Fintype.card (ZMod (p ^ (s + s)))) := by
        rw [ZMod.card, show ((p ^ (s + s) : ℕ) : ℝ) = ((p ^ s : ℕ) : ℝ) ^ 2 from by
          exact_mod_cast (by ring : p ^ (s + s) = (p ^ s) ^ 2), Real.sqrt_sq (by positivity)]
      rw [hLeq]
      exact exists_isGeneratingPair_of_prod_equiv (abelianProdRemoveEquiv r₁ x r₂) ha
        ⟨A₁, A₂, hA, hA₁, hA₂⟩ (exists_isGeneratingPair_abelianProd m (r₁ ++ r₂) hlen' hL')
    · have hodd : ∀ x ∈ hd :: tl, Odd x.val.2 := fun x hx ↦
        Nat.not_even_iff_odd.mp fun hev ↦ heven ⟨x, hx, hev⟩
      by_cases hnodup : ((hd :: tl).map fun x ↦ x.val.1).Nodup
      · obtain ⟨N, -, hcardN, ⟨e⟩⟩ := exists_zmod_equiv_abelianProd_of_nodup (hd :: tl) hnodup hL
        have hN2 : 2 ≤ N := by
          have hp₀ : hd.val.1.Prime := (hL hd List.mem_cons_self).1
          have hhd : 2 ≤ hd.val.1 ^ hd.val.2 := calc 2 ≤ hd.val.1 := hp₀.two_le
            _ = hd.val.1 ^ 1 := (pow_one _).symm
            _ ≤ hd.val.1 ^ hd.val.2 := Nat.pow_le_pow_right hp₀.pos (hL hd List.mem_cons_self).2
          have hpos : 1 ≤ Fintype.card (AbelianProd tl) := Fintype.card_pos
          have hprod : N = hd.val.1 ^ hd.val.2 * Fintype.card (AbelianProd tl) := by
            rw [← hcardN]; simp [AbelianProd, Fintype.card_prod, ZMod.card]
          nlinarith
        obtain ⟨S₁, S₂, hgen, h1, h2⟩ := exists_isGeneratingPair_zmod_le_two_mul_sqrt N hN2
        obtain ⟨T₁, T₂, hT, hT₁, hT₂⟩ := exists_isGeneratingPair_of_addEquiv hgen e
        exact ⟨T₁, T₂, hT, hT₁ ▸ hcardN ▸ h1, hT₂ ▸ hcardN ▸ h2⟩
      · obtain ⟨p, k, l, hp1, L₂, hk_mem, hl_mem, hlen₂, hsub, ⟨e⟩⟩ :=
          exists_remove_two_same_fst (hd :: tl) hnodup
        have hp : p.Prime := (hL ⟨(p, k), hp1⟩ hk_mem).1
        have hk : Odd k := hodd ⟨(p, k), hp1⟩ hk_mem
        have hl : Odd l := hodd ⟨(p, l), hp1⟩ hl_mem
        let : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
        let : NeZero (p ^ l) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.pos)⟩
        have hkl_even : 2 * ((k + l) / 2) = k + l := by
          obtain ⟨a, rfl⟩ := hk; obtain ⟨b, rfl⟩ := hl; omega
        have ha : ((p ^ ((k + l) / 2) : ℕ) : ℝ) =
            Real.sqrt (Fintype.card (ZMod (p ^ k) × ZMod (p ^ l))) := by
          rw [Fintype.card_prod, ZMod.card, ZMod.card]
          have hcast : ((p ^ k * p ^ l : ℕ) : ℝ) = ((p ^ ((k + l) / 2) : ℕ) : ℝ) ^ 2 := by
            exact_mod_cast (by rw [← pow_add, ← pow_mul, mul_comm ((k + l) / 2) 2, hkl_even] :
              p ^ k * p ^ l = (p ^ ((k + l) / 2)) ^ 2)
          rw [hcast, Real.sqrt_sq (by positivity)]
        exact exists_isGeneratingPair_of_prod_equiv e ha
          (exists_isGeneratingPair_zmod_prime_pow_prod hp hk hl)
          (exists_isGeneratingPair_abelianProd m L₂ (by omega) (fun x hx ↦ hL x (hsub x hx)))

private lemma exists_abelianProd_equiv_pi :
    ∀ (n : ℕ) (p e : Fin n → ℕ), (∀ i, (p i).Prime) →
      ∃ L : List PrimePowSpec, (∀ x ∈ L, x.val.1.Prime ∧ 1 ≤ x.val.2) ∧
        Nonempty ((∀ i : Fin n, ZMod (p i ^ e i)) ≃+ AbelianProd L)
  | 0, _, _, _ => ⟨[], fun _ hx ↦ by simp at hx, ⟨{
      toFun := fun _ ↦ PUnit.unit, invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun f ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun ⟨⟩ ↦ rfl, map_add' := fun _ _ ↦ rfl }⟩⟩
  | n + 1, p, e, hp => by
    obtain ⟨L, hL, ⟨eRest⟩⟩ :=
      exists_abelianProd_equiv_pi n (fun j ↦ p j.succ) (fun j ↦ e j.succ) (fun j ↦ hp j.succ)
    let split : (∀ i : Fin (n + 1), ZMod (p i ^ e i)) ≃+ ZMod (p 0 ^ e 0) × AbelianProd L :=
      { toFun := fun f ↦ ⟨f 0, eRest (fun j ↦ f j.succ)⟩
        invFun := fun ⟨a, b⟩ ↦ Fin.cons a (eRest.symm b)
        left_inv := fun f ↦ by
          ext i; induction i using Fin.cases with | zero => rfl | succ j => simp
        right_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (by simp)
        map_add' := fun f₁ f₂ ↦ Prod.ext rfl
          (eRest.map_add (fun j ↦ f₁ j.succ) (fun j ↦ f₂ j.succ)) }
    by_cases he0 : 1 ≤ e 0
    · exact ⟨⟨(p 0, e 0), (hp 0).pos⟩ :: L, fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hp 0, he0⟩
        · exact hL x hx', ⟨split⟩⟩
    · have h0 : e 0 = 0 := by omega
      have hsub : Subsingleton (ZMod (p 0 ^ e 0)) :=
        ZMod.subsingleton_iff.mpr (by rw [h0, pow_zero])
      exact ⟨L, hL, ⟨split.trans {
        toFun := Prod.snd, invFun := fun b ↦ ⟨0, b⟩
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subsingleton.elim _ _) rfl
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }⟩⟩

private lemma zmod_ringEquivCongr_apply_heq {α : Sort*} {β : α → ℕ}
    [∀ a, NeZero (β a)] (f : ∀ a, ZMod (β a)) {a₁ a₂ : α} (h : a₁ = a₂) :
    ZMod.ringEquivCongr (congrArg β h) (f a₁) = f a₂ := by
  cases h
  calc ZMod.ringEquivCongr rfl (f a₁)
      = ZMod.ringEquivCongr rfl (((f a₁).val : ℕ) : ZMod (β a₁)) := by rw [ZMod.natCast_zmod_val]
    _ = (((f a₁).val : ℕ) : ZMod (β a₁)) := map_natCast (ZMod.ringEquivCongr rfl) (f a₁).val
    _ = f a₁ := ZMod.natCast_zmod_val (f a₁)

/-- Every finite additive commutative group `G` admits a generating pair `(S₁, S₂)` with both
`S₁.card ≤ 2 * Real.sqrt (Fintype.card G)` and `S₂.card ≤ 2 * Real.sqrt (Fintype.card G)`. -/
theorem exists_isGeneratingPair_finite_comm (G : Type*) [AddCommGroup G] [Fintype G] :
    ∃ S₁ S₂ : Finset G, IsGeneratingPair S₁ S₂ ∧
      (S₁.card : ℝ) ≤ 2 * Real.sqrt (Fintype.card G) ∧
      (S₂.card : ℝ) ≤ 2 * Real.sqrt (Fintype.card G) := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let p' : Fin (Fintype.card ι) → ℕ := fun j ↦ p (σ.symm j)
  let e' : Fin (Fintype.card ι) → ℕ := fun j ↦ e (σ.symm j)
  let : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨Nat.ne_of_gt (Nat.pow_pos (hp i).pos)⟩
  let reidx : (∀ i : ι, ZMod (p i ^ e i)) ≃+ (∀ j : Fin (Fintype.card ι), ZMod (p' j ^ e' j)) :=
    { toFun := fun g j ↦ g (σ.symm j)
      invFun := fun h i ↦
        ZMod.ringEquivCongr (congrArg (fun k ↦ p k ^ e k) (σ.symm_apply_apply i)) (h (σ i))
      left_inv := fun g ↦ funext fun i ↦
        zmod_ringEquivCongr_apply_heq (β := fun k ↦ p k ^ e k) g (σ.symm_apply_apply i)
      right_inv := fun h ↦ funext fun j ↦
        zmod_ringEquivCongr_apply_heq (β := fun j ↦ p' j ^ e' j) h (σ.apply_symm_apply j)
      map_add' := fun _ _ ↦ rfl }
  obtain ⟨L, hL, ⟨eProd⟩⟩ :=
    exists_abelianProd_equiv_pi (Fintype.card ι) p' e' (fun j ↦ hp (σ.symm j))
  let equivTotal : G ≃+ AbelianProd L :=
    f.trans ((DirectSum.addEquivProd _).trans (reidx.trans eProd))
  obtain ⟨S₁, S₂, hgen, h1, h2⟩ := exists_isGeneratingPair_abelianProd L.length L le_rfl hL
  obtain ⟨T₁, T₂, hT, hT₁, hT₂⟩ := exists_isGeneratingPair_of_addEquiv hgen equivTotal.symm
  have hcard : Fintype.card (AbelianProd L) = Fintype.card G :=
    Fintype.card_congr equivTotal.toEquiv.symm
  exact ⟨T₁, T₂, hT, hT₁ ▸ hcard ▸ h1, hT₂ ▸ hcard ▸ h2⟩

end AddSubgroup

namespace Subgroup

/-- Every finite multiplicative commutative group `G` admits a generating pair `(S₁, S₂)` with both
`S₁.card ≤ 2 * Real.sqrt (Fintype.card G)` and `S₂.card ≤ 2 * Real.sqrt (Fintype.card G)`. -/
@[to_additive existing]
theorem exists_isGeneratingPair_finite_comm (G : Type*) [CommGroup G] [Fintype G] :
    ∃ S₁ S₂ : Finset G, IsGeneratingPair S₁ S₂ ∧
      (S₁.card : ℝ) ≤ 2 * Real.sqrt (Fintype.card G) ∧
      (S₂.card : ℝ) ≤ 2 * Real.sqrt (Fintype.card G) := by
  obtain ⟨S₁, S₂, hgen, h1, h2⟩ := AddSubgroup.exists_isGeneratingPair_finite_comm (Additive G)
  refine ⟨S₁.map Additive.toMul.toEmbedding, S₂.map Additive.toMul.toEmbedding, ?_, ?_, ?_⟩
  · intro g; obtain ⟨x, hx, y, hy, hxy⟩ := hgen (Additive.ofMul g)
    exact ⟨Additive.toMul x, Finset.mem_map.mpr ⟨x, hx, rfl⟩,
      Additive.toMul y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, hxy⟩
  · simpa using h1
  · simpa using h2

/-! ### 6. Generating Pairs for Arbitrary Finite Groups -/

private lemma real_prod_le_prod {f g : ℕ → ℝ} :
    ∀ s : Finset ℕ, (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) →
      ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  intro s; induction s using Finset.induction with
  | empty => intro _ _; simp
  | insert a s ha ih =>
    intro h0 h1; rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (le_trans (h0 a (Finset.mem_insert_self a s)) (h1 a (Finset.mem_insert_self a s)))

private lemma real_one_sub_div_pow_lt_inv (t n : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ n) (htn : t ≤ n)
    (hsq : (n : ℝ) * Real.log n ≤ (t : ℝ) ^ 2) :
    (1 - (t : ℝ) / n) ^ t < 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hne : -(t : ℝ) / n ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
  have h1 : 1 - (t : ℝ) / n < Real.exp (-(t : ℝ) / n) := by
    have h := Real.add_one_lt_exp hne; rw [neg_div] at h ⊢; linarith
  have hnonneg : 0 ≤ 1 - (t : ℝ) / n := by
    rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast htn
  have hpow : (1 - (t : ℝ) / n) ^ t < (Real.exp (-(t : ℝ) / n)) ^ t :=
    pow_lt_pow_left₀ h1 hnonneg (by omega)
  have hexp_le : (Real.exp (-(t : ℝ) / n)) ^ t ≤ 1 / (n : ℝ) := by
    rw [← Real.exp_natCast_mul]
    have hexp_arg : (t : ℝ) * (-(t : ℝ) / n) ≤ -Real.log n := by
      rw [neg_div, mul_neg, neg_le_neg_iff, ← mul_div_assoc, ← sq, le_div_iff₀ hn_pos]; linarith
    calc Real.exp ((t : ℝ) * (-(t : ℝ) / n)) ≤ Real.exp (-Real.log n) :=
          Real.exp_le_exp.mpr hexp_arg
      _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
  exact lt_of_lt_of_le hpow hexp_le

private lemma nat_mul_choose_sub_lt_choose (n : ℕ) (hn : 2 ≤ n) :
    let t := Nat.ceil (Real.sqrt (n * Real.log n))
    t ≤ n ∧ n * Nat.choose (n - t) t < Nat.choose n t := by
  intro t
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hlog_le : Real.log n ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have ht_le : t ≤ n := Nat.ceil_le.mpr <| (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  refine ⟨ht_le, ?_⟩
  have ht_pos : 1 ≤ t := Nat.one_le_ceil_iff.mpr (Real.sqrt_pos.mpr (by positivity))
  by_cases hnt : n - t < t
  · rw [Nat.choose_eq_zero_of_lt hnt, mul_zero]; exact Nat.choose_pos ht_le
  · have h2t : 2 * t ≤ n := by omega
    have hfac_pos : (0 : ℝ) < t.factorial := by exact_mod_cast Nat.factorial_pos t
    suffices hreal : ((n : ℝ) * (Nat.choose (n - t) t : ℝ)) * (t.factorial : ℝ) <
        (Nat.choose n t : ℝ) * (t.factorial : ℝ) from
      by exact_mod_cast lt_of_mul_lt_mul_right hreal hfac_pos.le
    have hdesc1 : (Nat.choose (n - t) t : ℝ) * (t.factorial : ℝ) =
        ((n - t).descFactorial t : ℝ) := by
      exact_mod_cast (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose (n - t) t).symm
    have hdesc2 : (Nat.choose n t : ℝ) * (t.factorial : ℝ) = (n.descFactorial t : ℝ) := by
      exact_mod_cast (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n t).symm
    have hprod_num : ((n - t).descFactorial t : ℝ) =
        ∏ i ∈ Finset.range t, ((n : ℝ) - t - i) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega), Nat.cast_sub (by omega)]
    have hprod_den : (n.descFactorial t : ℝ) = ∏ i ∈ Finset.range t, ((n : ℝ) - i) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact Finset.prod_congr rfl fun i hi ↦ Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)
    have hden_pos : (0 : ℝ) < (n.descFactorial t : ℝ) := by
      rw [hprod_den]
      exact Finset.prod_pos fun i hi ↦ by
        have : (i : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp hi) (by omega)
        linarith
    rw [mul_assoc, hdesc1, hdesc2, ← div_lt_div_iff_of_pos_right hden_pos]
    have hratio : ((n - t).descFactorial t : ℝ) / (n.descFactorial t : ℝ) ≤
        (1 - (t : ℝ) / n) ^ t := by
      rw [hprod_num, hprod_den, ← Finset.prod_div_distrib,
        show (1 - (t : ℝ) / n) ^ t = ∏ _i ∈ Finset.range t, (1 - (t : ℝ) / n) by
          rw [Finset.prod_const, Finset.card_range]]
      refine real_prod_le_prod (Finset.range t) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · have h1 : (i : ℝ) + t ≤ n := by exact_mod_cast (by have := Finset.mem_range.mp hi; omega)
        have h2 : (i : ℝ) ≤ n := by exact_mod_cast (by have := Finset.mem_range.mp hi; omega)
        exact div_nonneg (by linarith) (by linarith)
      · have hden_i_pos : (0 : ℝ) < (n : ℝ) - i := by
          have : (i : ℝ) < n := by exact_mod_cast (by have := Finset.mem_range.mp hi; omega)
          linarith
        rw [div_le_iff₀ hden_i_pos]
        calc (n : ℝ) - t - i ≤ (n : ℝ) - t - i + (t : ℝ) * i / n :=
              le_add_of_nonneg_right (by positivity)
          _ = (1 - (t : ℝ) / n) * ((n : ℝ) - i) := by field_simp; ring
    have hsq : (n : ℝ) * Real.log n ≤ (t : ℝ) ^ 2 := by
      have hsq' : (Real.sqrt (n * Real.log n)) ^ 2 ≤ (t : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) 2
      linarith [Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * Real.log n)]
    have hexp_lt := real_one_sub_div_pow_lt_inv t n ht_pos hn ht_le hsq
    calc ((n : ℝ) * ((n - t).descFactorial t : ℝ)) / (n.descFactorial t : ℝ)
        = (n : ℝ) * (((n - t).descFactorial t : ℝ) / (n.descFactorial t : ℝ)) := by ring
      _ ≤ (n : ℝ) * (1 - (t : ℝ) / n) ^ t := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ < (n : ℝ) * (1 / (n : ℝ)) := mul_lt_mul_of_pos_left hexp_lt (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity : (n : ℝ) ≠ 0)
      _ = (n.descFactorial t : ℝ) / (n.descFactorial t : ℝ) := (div_self hden_pos.ne').symm

/-- Every finite group `G` with `1 < Fintype.card G` admits a generating pair `(S₁, S₂)` with both
`S₁.card = Nat.ceil (Real.sqrt (Fintype.card G * Real.log (Fintype.card G)))` and
`S₂.card = Nat.ceil (Real.sqrt (Fintype.card G * Real.log (Fintype.card G)))`. -/
theorem exists_isGeneratingPair_finite (G : Type*) [Group G] [Fintype G]
    (hn : 1 < Fintype.card G) :
    ∃ S₁ S₂ : Finset G, IsGeneratingPair S₁ S₂ ∧
      S₁.card = Nat.ceil (Real.sqrt (Fintype.card G * Real.log (Fintype.card G))) ∧
      S₂.card = Nat.ceil (Real.sqrt (Fintype.card G * Real.log (Fintype.card G))) := by
  classical
  set n : ℕ := Fintype.card G
  set t : ℕ := Nat.ceil (Real.sqrt (n * Real.log n))
  obtain ⟨ht_le, hcount⟩ := nat_mul_choose_sub_lt_choose n hn
  let F : Finset (Finset G) := Finset.univ.powersetCard t
  have hF_card : F.card = Nat.choose n t := by rw [Finset.card_powersetCard, Finset.card_univ]
  obtain ⟨S₂, hS₂⟩ := (Finset.powersetCard_nonempty (s := (Finset.univ : Finset G)) (n := t)).mpr
    (by rw [Finset.card_univ]; exact ht_le)
  have hS₂_card : S₂.card = t := (Finset.mem_powersetCard.mp hS₂).2
  let bad : G → Finset (Finset G) := fun g ↦ F.filter (fun S₁ ↦ ¬ ∃ x ∈ S₁, ∃ y ∈ S₂, x * y = g)
  have hbad_card : ∀ g : G, (bad g).card ≤ Nat.choose (n - t) t := fun g ↦ by
    let Tg : Finset G := S₂.image (fun y ↦ g * y⁻¹)
    have hTg_card : Tg.card = t := by
      rw [Finset.card_image_of_injective S₂ (fun y₁ y₂ h ↦ inv_injective (mul_left_cancel h)),
        hS₂_card]
    have hsub : bad g ⊆ (Finset.univ \ Tg).powersetCard t := by
      intro S₁ hS₁; rcases Finset.mem_filter.mp hS₁ with ⟨hS₁F, hmiss⟩
      refine Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxTg ↦ ?_⟩,
          (Finset.mem_powersetCard.mp hS₁F).2⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxTg
      exact hmiss ⟨g * y⁻¹, hx, y, hy, inv_mul_cancel_right g y⟩
    calc (bad g).card ≤ ((Finset.univ \ Tg).powersetCard t).card := Finset.card_le_card hsub
      _ = Nat.choose (Finset.univ \ Tg).card t := Finset.card_powersetCard _ _
      _ = Nat.choose (n - t) t := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ Tg), Finset.card_univ, hTg_card]
  have hBad_lt : (Finset.univ.biUnion bad).card < F.card := by
    calc (Finset.univ.biUnion bad).card ≤ ∑ g : G, (bad g).card := Finset.card_biUnion_le
      _ ≤ ∑ _g : G, Nat.choose (n - t) t := Finset.sum_le_sum fun g _ ↦ hbad_card g
      _ = n * Nat.choose (n - t) t := by simp [n]
      _ < Nat.choose n t := hcount
      _ = F.card := hF_card.symm
  obtain ⟨S₁, hS₁F, hS₁_notBad⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
  refine ⟨S₁, S₂, fun g ↦ ?_, (Finset.mem_powersetCard.mp hS₁F).2, hS₂_card⟩
  by_contra hmiss
  exact hS₁_notBad (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g,
    Finset.mem_filter.mpr ⟨hS₁F, hmiss⟩⟩)

/-! ### 7. Subgroup Product Pigeonhole Dichotomy, CLT Groups & Complements -/

section ProductDichotomy

attribute [local instance] Subgroup.fintypeOfFinite

/-- **Subgroup product pigeonhole dichotomy**: if `G₁, H` are subgroups of a finite group `G` with
`Fintype.card G / Fintype.card H ≤ Fintype.card G₁`, then either `(G₁ : Set G) * (H : Set G) =
Set.univ` or `1 < Fintype.card ↥(G₁ ⊓ H)`. -/
theorem mul_eq_univ_or_card_inf_gt_one {G : Type*} [Group G] [Fintype G]
    (G₁ H : Subgroup G) (hcard : Fintype.card G / Fintype.card H ≤ Fintype.card G₁) :
    (G₁ : Set G) * (H : Set G) = Set.univ ∨ 1 < Fintype.card ↥(G₁ ⊓ H) := by
  by_cases hinf : 1 < Fintype.card ↥(G₁ ⊓ H)
  · exact Or.inr hinf
  · left
    have hsub : Subsingleton ↥(G₁ ⊓ H) :=
      Fintype.card_le_one_iff_subsingleton.mp (Nat.le_of_not_lt hinf)
    have hbot : G₁ ⊓ H = ⊥ := eq_bot_iff.mpr fun x hx ↦
      Subtype.ext_iff.mp (Subsingleton.elim (⟨x, hx⟩ : ↥(G₁ ⊓ H)) 1)
    let φ : G₁ × H → G := fun p ↦ (p.1 : G) * (p.2 : G)
    have hinj : Function.Injective φ := mul_injective_of_disjoint (disjoint_iff.mpr hbot)
    have hdvd : Fintype.card H ∣ Fintype.card G := by
      simpa [Nat.card_eq_fintype_card] using card_subgroup_dvd_card H
    have hle_prod : Fintype.card G ≤ Fintype.card (G₁ × H) := by
      rw [Fintype.card_prod]
      calc Fintype.card G = (Fintype.card G / Fintype.card H) * Fintype.card H :=
            (Nat.div_mul_cancel hdvd).symm
        _ ≤ Fintype.card G₁ * Fintype.card H := Nat.mul_le_mul_right _ hcard
    have hsurj : Function.Surjective φ :=
      ((Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨hinj, le_antisymm (Fintype.card_le_of_injective φ hinj) hle_prod⟩).2
    rw [Set.eq_univ_iff_forall]
    intro g; obtain ⟨⟨x, y⟩, rfl⟩ := hsurj g; exact ⟨x.val, x.property, y.val, y.property, rfl⟩

/-- If `H` and `G₀` are subgroup complements in a finite group `G`, then
`Fintype.card G₀ = Fintype.card G / Fintype.card H` and `G₀ ⊓ H = ⊥`. -/
theorem IsComplement'.card_eq_div_and_inf_eq_bot {G : Type*} [Group G] [Fintype G]
    {H G₀ : Subgroup G} (hcomp : H.IsComplement' G₀) :
    Fintype.card G₀ = Fintype.card G / Fintype.card H ∧ G₀ ⊓ H = ⊥ := by
  refine ⟨?_, disjoint_iff.mp hcomp.disjoint.symm⟩
  have hmul : Fintype.card H * Fintype.card G₀ = Fintype.card G := by
    simpa [Nat.card_eq_fintype_card] using hcomp.card_mul_card
  exact Nat.eq_div_of_mul_eq_right Fintype.card_pos.ne' hmul

end ProductDichotomy

end Subgroup

namespace Group

attribute [local instance] Subgroup.fintypeOfFinite

/-- A group `G` satisfies the **Converse of Lagrange's Theorem** (`Group.IsCLT`) if for every
`d ∣ Nat.card G`, there exists a subgroup `H ≤ G` with `Nat.card H = d`. -/
@[to_additive
  /-- An additive group `G` satisfies the **Converse of Lagrange's Theorem** (`AddGroup.IsCLT`) if
  for every `d ∣ Nat.card G`, there exists an additive subgroup `H ≤ G` with `Nat.card H = d`. -/]
def IsCLT (G : Type*) [Group G] : Prop :=
  ∀ d : ℕ, d ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = d

/-- Definitional characterization of `Group.IsCLT`. -/
@[to_additive /-- Definitional characterization of `AddGroup.IsCLT`. -/]
theorem isCLT_def (G : Type*) [Group G] :
    IsCLT G ↔ ∀ d : ℕ, d ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = d := Iff.rfl

/-- In a finite CLT group `G`, every subgroup `H` admits a subgroup `G₀ ≤ G` with
`Fintype.card G₀ = Fintype.card G / Fintype.card H`. -/
theorem IsCLT.exists_subgroup_card_eq_div {G : Type*} [Group G] [Fintype G]
    (hCLT : IsCLT G) (H : Subgroup G) :
    ∃ G₀ : Subgroup G, Fintype.card G₀ = Fintype.card G / Fintype.card H := by
  have hdvd : Fintype.card G / Fintype.card H ∣ Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.div_dvd_of_dvd
      (by simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H)
  obtain ⟨G₀, hG₀⟩ := hCLT (Fintype.card G / Fintype.card H) hdvd
  exact ⟨G₀, by simpa [Nat.card_eq_fintype_card] using hG₀⟩

end Group

namespace AddCommGroup

/-- Every finite additive commutative group satisfies `AddGroup.IsCLT`. -/
theorem isCLT (G : Type*) [AddCommGroup G] [Finite G] : AddGroup.IsCLT G := by
  intro d hd
  have hd' : d ∣ Nat.card (Multiplicative G) := by rwa [Nat.card_congr Multiplicative.toAdd]
  obtain ⟨Hm, hHm, -⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hd'
  exact ⟨Subgroup.toAddSubgroup' Hm,
    (Nat.card_congr (Equiv.subtypeEquiv Multiplicative.ofAdd fun _ ↦ Iff.rfl)).trans hHm⟩

end AddCommGroup

namespace CommGroup

/-- Every finite commutative group satisfies `Group.IsCLT`. -/
@[to_additive existing]
theorem isCLT (G : Type*) [CommGroup G] [Finite G] : Group.IsCLT G := by
  intro d hd
  obtain ⟨H, hH, -⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hd
  exact ⟨H, hH⟩

end CommGroup

namespace alternatingGroup

/-- The alternating group `A₄` (`alternatingGroup (Fin 4)`, of order `12`) is not a CLT group:
it has no subgroup of order `6`. -/
theorem not_isCLT_fin_four : ¬ Group.IsCLT (alternatingGroup (Fin 4)) := by
  classical
  intro hCLT
  have hcardA4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  obtain ⟨H, hH⟩ := hCLT 6 (by rw [hcardA4]; decide)
  have hidx : H.index = 2 := by
    have hmul := H.card_mul_index; rw [hH, hcardA4] at hmul; omega
  have : H.Normal := Subgroup.normal_of_index_eq_two hidx
  have hsq : ∀ g : alternatingGroup (Fin 4), g ^ 2 ∈ H := fun g ↦ by
    have hqcard : Fintype.card (alternatingGroup (Fin 4) ⧸ H) = 2 := by
      rw [← Nat.card_eq_fintype_card]; exact hidx
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hqcard]
    exact pow_card_eq_one
  let c : Fin 6 → alternatingGroup (Fin 4) := ![
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
    ⟨Equiv.swap 1 2 * Equiv.swap 0 1, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
    ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
    ⟨Equiv.swap 1 3 * Equiv.swap 0 1, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
    ⟨Equiv.swap 0 2 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩,
    ⟨Equiv.swap 2 3 * Equiv.swap 0 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩]
  have mem_sq : ∀ i j : Fin 6, (c i : Equiv.Perm (Fin 4)) = (c j : Equiv.Perm (Fin 4)) ^ 2 →
      c i ∈ H := fun i j hst ↦ by rw [show c i = c j ^ 2 from Subtype.ext hst]; exact hsq (c j)
  let S : Finset (alternatingGroup (Fin 4)) := {1, c 0, c 1, c 2, c 3, c 4, c 5}
  have hS_sub : S ⊆ H.toFinset := fun x hx ↦ by
    rw [Subgroup.mem_toFinset]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact H.one_mem
    · exact mem_sq 0 1 (by dsimp only [c]; decide)
    · exact mem_sq 1 0 (by dsimp only [c]; decide)
    · exact mem_sq 2 3 (by dsimp only [c]; decide)
    · exact mem_sq 3 2 (by dsimp only [c]; decide)
    · exact mem_sq 4 5 (by dsimp only [c]; decide)
    · exact mem_sq 5 4 (by dsimp only [c]; decide)
  have hS_card : S.card = 7 := by decide
  have hle : 7 ≤ Nat.card H := by
    rw [← Subgroup.card_toFinset, ← hS_card]; exact Finset.card_le_card hS_sub
  omega

end alternatingGroup

end
