module

public import PaperLib.Combinatorics.Additive.SumDominant
public import PaperLib.Combinatorics.DifferenceSet.DillonDihedral
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Sumsets and Quotient Sets in Dihedral and Finite Groups

This module develops additive and multiplicative sumset/quotient-set theory for dihedral groups,
generalized dihedral groups, and arbitrary finite groups:

1. **Order and isomorphism transport**: equivalence `3 ≤ orderOf g ↔ g ^ 2 ≠ 1` in finite
   groups, isomorphism invariance of `Group.mulDominantCount`, `Group.divDominantCount`, and
   `Group.mulDivBalancedCount` on finite groups, and functoriality of
   `GeneralizedDihedral.mapMulEquiv`.
2. **Open conjectures and base cases**: the cardinality-stratified Miller--Vissuet / Haviland
   conjecture `DihedralGroup.HavilandCardConjecture`, the generalized dihedral MSTD conjecture
   `GeneralizedDihedral.MSTDConjecture`, and the cardinality-stratified generalized dihedral
   conjecture `GeneralizedDihedral.CardMSTDConjecture`, together with universe-independence
   characterizations, implication `CardMSTDConjecture.{0} → HavilandCardConjecture`, base cases on
   `DihedralGroup 3` and large subsets, and sharpness of `∃ g : G, 3 ≤ orderOf g` for elementary
   abelian $2$-groups.
3. **Rotation/reflection product and quotient decompositions**: exact formulas decomposing
   $A \cdot A$ and $A / A$ in `GeneralizedDihedral G` into `rotPart A` and `reflPart A`
   operations, showing in particular that reflections satisfy $S \cdot S = S / S$ while cross
   terms satisfy $R / S = R \cdot S = S / R$.
4. **Large-part and half-group criteria**: whenever $\max(|R|, |S|) > |G|/2$, both $A \cdot A$ and
   $A / A$ contain the entire rotation subgroup and $\neg A.\mathrm{IsDivDominant}$; whenever
   $|A| > |G|$, both $A \cdot A$ and $A / A$ equal $\mathrm{Dih}(G)$ and $A$ is balanced.
5. **Miller--Vissuet (2014) finite-group random-subset theorem**: for every finite group $G$ under
   the uniform probability measure on subsets of $G$,
   $\mathbb{P}(A \cdot A \neq G) \le |G| (3/4)^{\lfloor |G|/3 \rfloor}$ and
   $\mathbb{P}(A / A \neq G) \le |G| (3/4)^{\lfloor |G|/3 \rfloor}$, so as $|G| \to \infty$,
   $\mathbb{P}(A \cdot A = G = A / A) \to 1$ and $\mathbb{P}(A\text{ balanced}) \to 1$.

All results are proved under standard Lean axioms.

## Main declarations

* `Group.three_le_orderOf_iff_sq_ne_one`, `Group.exists_three_le_orderOf_iff`,
  `Group.mulDominantCount_congr`, `Group.divDominantCount_congr`,
  `Group.mulDivBalancedCount_congr`: finite-group order and isomorphism-invariance APIs.
* `GeneralizedDihedral.mapMulEquiv`, `DihedralGroup.HavilandCardConjecture`,
  `GeneralizedDihedral.MSTDConjecture`, `GeneralizedDihedral.CardMSTDConjecture`,
  `DihedralGroup.divDominantCardCount_three_eq_zero`,
  `DihedralGroup.divDominantCardCount_le_mulDominantCardCount_three`,
  `GeneralizedDihedral.cardMSTDConjecture_implies_havilandCardConjecture`,
  `GeneralizedDihedral.isMulDivBalanced_of_forall_sq_eq_one`: open conjectures, base cases, and
  elementary abelian $2$-group sharpness.
* `GeneralizedDihedral.rotPart_union_reflPart`,
  `GeneralizedDihedral.card_eq_card_rotPart_add_card_reflPart`,
  `GeneralizedDihedral.mul_self_eq_rot_refl_union`,
  `GeneralizedDihedral.div_self_eq_rot_refl_union`,
  `GeneralizedDihedral.rotSubgroup_subset_mul_self_of_half_lt`,
  `GeneralizedDihedral.rotSubgroup_subset_div_self_of_half_lt`,
  `GeneralizedDihedral.not_isDivDominant_of_half_lt`,
  `GeneralizedDihedral.mul_self_eq_univ_of_half_lt_card`,
  `GeneralizedDihedral.div_self_eq_univ_of_half_lt_card`,
  `GeneralizedDihedral.isMulDivBalanced_of_half_lt_card`: rotation/reflection decompositions and
  large-subset theorems.
* `Group.uniform_mul_self_ne_univ_prob_le`, `Group.uniform_div_self_ne_univ_prob_le`,
  `Group.tendsto_uniform_mul_div_eq_univ`, `Group.tendsto_uniform_isMulDivBalanced_eq_one`:
  Miller--Vissuet theorem that almost all subsets of a large finite group cover the group under both
  products and quotients and are balanced.

## References

* Ruben Ascoli, Justin Cheigh, Guilherme Zeus Dantas e Moura, Ryan Jeong, Andrew Keisling, et
  al., *Sum and Difference Sets in Generalized Dihedral Groups*, arXiv:2210.00669 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Finset Pointwise

/-! ### 1. Finite Group Order and Subset-Count Congruence -/

namespace Group

/-- In a finite group, an element has order at least `3` if and only if its square is not `1`. -/
theorem three_le_orderOf_iff_sq_ne_one {G : Type*} [Group G] [Finite G] (g : G) :
    3 ≤ orderOf g ↔ g ^ 2 ≠ 1 := by
  have hpos : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
  constructor
  · intro h hsq
    have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    have hle : orderOf g ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  · intro hne
    have hndvd : ¬ orderOf g ∣ 2 := fun hd ↦ hne (orderOf_dvd_iff_pow_eq_one.mp hd)
    have h1 : orderOf g ≠ 1 := fun h ↦ hndvd (h ▸ one_dvd 2)
    have h2 : orderOf g ≠ 2 := fun h ↦ hndvd (by rw [h])
    omega

/-- A finite group possesses an element of order at least `3` if and only if it is not of exponent
dividing `2`. -/
theorem exists_three_le_orderOf_iff {G : Type*} [Group G] [Finite G] :
    (∃ g : G, 3 ≤ orderOf g) ↔ ∃ g : G, g ^ 2 ≠ 1 :=
  exists_congr fun g ↦ three_le_orderOf_iff_sq_ne_one g

private lemma count_powerset_filter_congr {G H : Type*} [Fintype G] [Fintype H]
    (e : G ≃ H) (P : Finset G → Prop) (Q : Finset H → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ A : Finset G, Q (A.map e.toEmbedding) ↔ P A)
    (hQP : ∀ B : Finset H, P (B.map e.symm.toEmbedding) ↔ Q B) :
    #((Finset.univ : Finset G).powerset.filter P) =
      #((Finset.univ : Finset H).powerset.filter Q) := by
  classical
  refine Finset.card_bij (fun A _ ↦ A.map e.toEmbedding)
    (fun A hA ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      (hPQ A).mpr (Finset.mem_filter.mp hA).2⟩)
    (fun A₁ _ A₂ _ h ↦ by
      ext x
      have hx : e x ∈ A₁.map e.toEmbedding ↔ e x ∈ A₂.map e.toEmbedding := by rw [h]
      simpa using hx)
    (fun B hB ↦ ⟨B.map e.symm.toEmbedding,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        (hQP B).mpr (Finset.mem_filter.mp hB).2⟩,
      by ext y; simp⟩)

/-- Group isomorphisms preserve `Group.mulDominantCount` on finite groups. -/
theorem mulDominantCount_congr {G H : Type*} [Group G] [Group H] [Finite G] (e : G ≃* H) :
    mulDominantCount G = mulDominantCount H := by
  have : Finite H := Finite.of_equiv G e.toEquiv
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  classical
  rw [mulDominantCount_eq_card_filter, mulDominantCount_eq_card_filter]
  exact count_powerset_filter_congr e.toEquiv _ _
    (Finset.isMulDominant_map_mulEquiv e) (Finset.isMulDominant_map_mulEquiv e.symm)

/-- Group isomorphisms preserve `Group.divDominantCount` on finite groups. -/
theorem divDominantCount_congr {G H : Type*} [Group G] [Group H] [Finite G] (e : G ≃* H) :
    divDominantCount G = divDominantCount H := by
  have : Finite H := Finite.of_equiv G e.toEquiv
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  classical
  rw [divDominantCount_eq_card_filter, divDominantCount_eq_card_filter]
  exact count_powerset_filter_congr e.toEquiv _ _
    (Finset.isDivDominant_map_mulEquiv e) (Finset.isDivDominant_map_mulEquiv e.symm)

/-- Group isomorphisms preserve `Group.mulDivBalancedCount` on finite groups. -/
theorem mulDivBalancedCount_congr {G H : Type*} [Group G] [Group H] [Finite G] (e : G ≃* H) :
    mulDivBalancedCount G = mulDivBalancedCount H := by
  have : Finite H := Finite.of_equiv G e.toEquiv
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  classical
  rw [mulDivBalancedCount_eq_card_filter, mulDivBalancedCount_eq_card_filter]
  exact count_powerset_filter_congr e.toEquiv _ _
    (Finset.isMulDivBalanced_map_mulEquiv e) (Finset.isMulDivBalanced_map_mulEquiv e.symm)

end Group

/-! ### 2. Functoriality of `GeneralizedDihedral` and Open Conjectures -/

namespace GeneralizedDihedral

section Functoriality

variable {G H : Type*} [CommGroup G] [CommGroup H]

/-- A group isomorphism `G ≃* H` induces a canonical isomorphism
`GeneralizedDihedral G ≃* GeneralizedDihedral H` sending `rot g ↦ rot (e g)` and
`refl g ↦ refl (e g)`. -/
def mapMulEquiv (e : G ≃* H) : GeneralizedDihedral G ≃* GeneralizedDihedral H where
  toFun x := if x.right = 1 then rot (e x.left) else refl (e x.left)
  invFun y := if y.right = 1 then rot (e.symm y.left) else refl (e.symm y.left)
  left_inv x := by
    have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    rcases eq_rot_or_refl x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp [hne]
  right_inv y := by
    have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    rcases eq_rot_or_refl y with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp [hne]
  map_mul' x y := by
    have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    rcases eq_rot_or_refl x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases eq_rot_or_refl y with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      simp [hne]

/-- Unfolding equation for `GeneralizedDihedral.mapMulEquiv`. -/
theorem mapMulEquiv_def (e : G ≃* H) (x : GeneralizedDihedral G) :
    mapMulEquiv e x = if x.right = 1 then rot (e x.left) else refl (e x.left) := by
  rfl

/-- Evaluation of `GeneralizedDihedral.mapMulEquiv` on a rotation. -/
@[simp, grind =]
theorem mapMulEquiv_rot (e : G ≃* H) (g : G) :
    mapMulEquiv e (rot g) = rot (e g) := by
  simp [mapMulEquiv_def]

/-- Evaluation of `GeneralizedDihedral.mapMulEquiv` on a reflection. -/
@[simp, grind =]
theorem mapMulEquiv_refl (e : G ≃* H) (g : G) :
    mapMulEquiv e (refl g) = refl (e g) := by
  have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  simp [mapMulEquiv_def, hne]

/-- Inverse evaluation of `GeneralizedDihedral.mapMulEquiv` on a rotation. -/
@[simp, grind =]
theorem mapMulEquiv_symm_rot (e : G ≃* H) (h : H) :
    (mapMulEquiv e).symm (rot h) = rot (e.symm h) := by
  rfl

/-- Inverse evaluation of `GeneralizedDihedral.mapMulEquiv` on a reflection. -/
@[simp, grind =]
theorem mapMulEquiv_symm_refl (e : G ≃* H) (h : H) :
    (mapMulEquiv e).symm (refl h) = refl (e.symm h) := by
  have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  change (if (refl h).right = 1 then rot (e.symm (refl h).left)
    else refl (e.symm (refl h).left)) = refl (e.symm h)
  simp [hne]

end Functoriality

end GeneralizedDihedral

namespace DihedralGroup

/-- **Haviland--Miller--Vissuet Cardinality Conjecture**: for every `n ≥ 3` and every cardinality
`m ≤ 2 * n`, the dihedral group `DihedralGroup n` has at least as many `m`-element
product-dominant (MSTD) subsets as `m`-element quotient-dominant (MDTS) subsets. -/
def HavilandCardConjecture : Prop :=
  ∀ n m : ℕ, 3 ≤ n → m ≤ 2 * n →
    Group.divDominantCardCount (DihedralGroup n) m ≤
      Group.mulDominantCardCount (DihedralGroup n) m

/-- Definitional unfolding of `DihedralGroup.HavilandCardConjecture`. -/
theorem havilandCardConjecture_def :
    HavilandCardConjecture =
      ∀ n m : ℕ, 3 ≤ n → m ≤ 2 * n →
        Group.divDominantCardCount (DihedralGroup n) m ≤
          Group.mulDominantCardCount (DihedralGroup n) m := by
  rfl

/-- Equivalence unfolding of `DihedralGroup.HavilandCardConjecture`. -/
theorem havilandCardConjecture_iff :
    HavilandCardConjecture ↔
      ∀ n m : ℕ, 3 ≤ n → m ≤ 2 * n →
        Group.divDominantCardCount (DihedralGroup n) m ≤
          Group.mulDominantCardCount (DihedralGroup n) m := by
  rfl

/-- For `n > 0` and `m > n`, no `m`-element subset of `DihedralGroup n` is quotient-dominant. -/
theorem divDominantCardCount_eq_zero_of_lt {n m : ℕ} [NeZero n] (hm : n < m) :
    Group.divDominantCardCount (DihedralGroup n) m = 0 := by
  refine Group.divDominantCardCount_eq_zero_of_card_lt (DihedralGroup n) ?_
  rw [DihedralGroup.card]
  omega

/-- Unconditional base case `n = 3`: `DihedralGroup 3` has zero quotient-dominant subsets of
every cardinality `m`. -/
theorem divDominantCardCount_three_eq_zero (m : ℕ) :
    Group.divDominantCardCount (DihedralGroup 3) m = 0 := by
  have hemp :
      ((Finset.univ : Finset (DihedralGroup 3)).powerset.filter Finset.IsDivDominant) = ∅ := by
    rw [← Finset.card_eq_zero]
    decide
  rw [Group.divDominantCardCount_eq_card_filter, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro A _ hA
  have hmem : A ∈
      ((Finset.univ : Finset (DihedralGroup 3)).powerset.filter Finset.IsDivDominant) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ A), hA⟩
  rw [hemp] at hmem
  exact absurd hmem (Finset.notMem_empty A)

/-- Unconditional base case `n = 3` of `DihedralGroup.HavilandCardConjecture`. -/
theorem divDominantCardCount_le_mulDominantCardCount_three (m : ℕ) :
    Group.divDominantCardCount (DihedralGroup 3) m ≤
      Group.mulDominantCardCount (DihedralGroup 3) m := by
  rw [divDominantCardCount_three_eq_zero m]
  exact Nat.zero_le _

end DihedralGroup

namespace GeneralizedDihedral

private structure FinCommCopy {G : Type*} (e : G ≃ Fin (Nat.card G)) : Type where
  val : Fin (Nat.card G)

private def finCommCopyEquiv {G : Type*} (e : G ≃ Fin (Nat.card G)) : FinCommCopy e ≃ G where
  toFun x := e.symm x.val
  invFun g := ⟨e g⟩
  left_inv x := by cases x; simp
  right_inv g := by simp

private abbrev finCommCopyCommGroup {G : Type*} [CommGroup G]
    (e : G ≃ Fin (Nat.card G)) : CommGroup (FinCommCopy e) :=
  (finCommCopyEquiv e).commGroup

private def finCommCopyMulEquiv {G : Type*} [CommGroup G]
    (e : G ≃ Fin (Nat.card G)) :
    let _ : CommGroup (FinCommCopy e) := finCommCopyCommGroup e
    G ≃* FinCommCopy e := by
  let _ : CommGroup (FinCommCopy e) := finCommCopyCommGroup e
  exact ((finCommCopyEquiv e).mulEquiv).symm

/-- **Generalized Dihedral MSTD Conjecture**: for every finite commutative group `G` containing
an element of order at least `3` (equivalently, an element with `g ^ 2 ≠ 1`),
`GeneralizedDihedral G` has strictly more product-dominant subsets than quotient-dominant subsets.
-/
def MSTDConjecture.{u} : Prop :=
  ∀ (G : Type u) [CommGroup G] [Finite G],
    (∃ g : G, 3 ≤ orderOf g) →
      Group.divDominantCount (GeneralizedDihedral G) <
        Group.mulDominantCount (GeneralizedDihedral G)

/-- Definitional unfolding of `GeneralizedDihedral.MSTDConjecture`. -/
theorem mstdConjecture_def.{u} :
    MSTDConjecture.{u} =
      ∀ (G : Type u) [CommGroup G] [Finite G],
        (∃ g : G, 3 ≤ orderOf g) →
          Group.divDominantCount (GeneralizedDihedral G) <
            Group.mulDominantCount (GeneralizedDihedral G) := by
  rfl

/-- Equivalence unfolding of `GeneralizedDihedral.MSTDConjecture`. -/
theorem mstdConjecture_iff.{u} :
    MSTDConjecture.{u} ↔
      ∀ (G : Type u) [CommGroup G] [Finite G],
        (∃ g : G, 3 ≤ orderOf g) →
          Group.divDominantCount (GeneralizedDihedral G) <
            Group.mulDominantCount (GeneralizedDihedral G) := by
  rfl

/-- `GeneralizedDihedral.MSTDConjecture.{u}` is universe-independent. -/
theorem mstdConjecture_iff_type_zero.{u} :
    MSTDConjecture.{u} ↔ MSTDConjecture.{0} := by
  constructor
  · intro hu G _ _ ⟨g, hg⟩
    let e : G ≃* ULift.{u} G := MulEquiv.ulift.symm
    have hg' : ∃ x : ULift.{u} G, 3 ≤ orderOf x :=
      ⟨e g, by rw [MulEquiv.orderOf_eq e g]; exact hg⟩
    have hlt := hu (ULift.{u} G) hg'
    rwa [Group.divDominantCount_congr (mapMulEquiv e),
      Group.mulDominantCount_congr (mapMulEquiv e)]
  · intro h0 G _ _ ⟨g, hg⟩
    obtain ⟨m, ⟨e₀⟩⟩ := Finite.exists_equiv_fin G
    have hm : Nat.card G = m := by simpa using Nat.card_congr e₀
    let e : G ≃ Fin (Nat.card G) := e₀.trans (Equiv.cast (by rw [hm]))
    let _ : CommGroup (FinCommCopy e) := finCommCopyCommGroup e
    let _ : Finite (FinCommCopy e) := Finite.of_equiv G (finCommCopyEquiv e).symm
    let em : G ≃* FinCommCopy e := finCommCopyMulEquiv e
    have hg' : ∃ x : FinCommCopy e, 3 ≤ orderOf x :=
      ⟨em g, by rw [MulEquiv.orderOf_eq em g]; exact hg⟩
    have hlt := h0 (FinCommCopy e) hg'
    rwa [Group.divDominantCount_congr (mapMulEquiv em),
      Group.mulDominantCount_congr (mapMulEquiv em)]

/-- Universe-polymorphic elimination of `GeneralizedDihedral.MSTDConjecture.{0}` to any
universe. -/
theorem MSTDConjecture.divDominantCount_lt_mulDominantCount {G : Type*} [CommGroup G] [Finite G]
    (hconj : MSTDConjecture.{0}) (hg : ∃ g : G, 3 ≤ orderOf g) :
    Group.divDominantCount (GeneralizedDihedral G) <
      Group.mulDominantCount (GeneralizedDihedral G) :=
  mstdConjecture_iff_type_zero.mpr hconj G hg

/-- **Cardinality-Stratified Generalized Dihedral MSTD Conjecture**: for every finite commutative
group `G` and every cardinality `m ≤ 2 * Fintype.card G`, `GeneralizedDihedral G` has at least as
many `m`-element product-dominant subsets as `m`-element quotient-dominant subsets. -/
def CardMSTDConjecture.{u} : Prop :=
  ∀ (G : Type u) [CommGroup G] [Fintype G] (m : ℕ),
    m ≤ 2 * Fintype.card G →
      Group.divDominantCardCount (GeneralizedDihedral G) m ≤
        Group.mulDominantCardCount (GeneralizedDihedral G) m

/-- Definitional unfolding of `GeneralizedDihedral.CardMSTDConjecture`. -/
theorem cardMSTDConjecture_def.{u} :
    CardMSTDConjecture.{u} =
      ∀ (G : Type u) [CommGroup G] [Fintype G] (m : ℕ),
        m ≤ 2 * Fintype.card G →
          Group.divDominantCardCount (GeneralizedDihedral G) m ≤
            Group.mulDominantCardCount (GeneralizedDihedral G) m := by
  rfl

/-- Equivalence unfolding of `GeneralizedDihedral.CardMSTDConjecture`. -/
theorem cardMSTDConjecture_iff.{u} :
    CardMSTDConjecture.{u} ↔
      ∀ (G : Type u) [CommGroup G] [Fintype G] (m : ℕ),
        m ≤ 2 * Fintype.card G →
          Group.divDominantCardCount (GeneralizedDihedral G) m ≤
            Group.mulDominantCardCount (GeneralizedDihedral G) m := by
  rfl

/-- `GeneralizedDihedral.CardMSTDConjecture.{u}` is universe-independent. -/
theorem cardMSTDConjecture_iff_type_zero.{u} :
    CardMSTDConjecture.{u} ↔ CardMSTDConjecture.{0} := by
  constructor
  · intro hu G _ _ m hm
    let e : G ≃* ULift.{u} G := MulEquiv.ulift.symm
    have hcard : Fintype.card (ULift.{u} G) = Fintype.card G :=
      Fintype.card_congr e.toEquiv.symm
    have hle := hu (ULift.{u} G) m (hcard ▸ hm)
    rwa [Group.divDominantCardCount_congr (mapMulEquiv e) m,
      Group.mulDominantCardCount_congr (mapMulEquiv e) m]
  · intro h0 G _ _ m hm
    obtain ⟨k, ⟨e₀⟩⟩ := Finite.exists_equiv_fin G
    have hk : Nat.card G = k := by simpa using Nat.card_congr e₀
    let e : G ≃ Fin (Nat.card G) := e₀.trans (Equiv.cast (by rw [hk]))
    let _ : CommGroup (FinCommCopy e) := finCommCopyCommGroup e
    let _ : Fintype (FinCommCopy e) := Fintype.ofEquiv G (finCommCopyEquiv e).symm
    let em : G ≃* FinCommCopy e := finCommCopyMulEquiv e
    have hcard : Fintype.card (FinCommCopy e) = Fintype.card G :=
      Fintype.card_congr em.toEquiv.symm
    have hle := h0 (FinCommCopy e) m (hcard ▸ hm)
    rwa [Group.divDominantCardCount_congr (mapMulEquiv em) m,
      Group.mulDominantCardCount_congr (mapMulEquiv em) m]

/-- Universe-polymorphic elimination of `GeneralizedDihedral.CardMSTDConjecture.{0}`. -/
theorem CardMSTDConjecture.divDominantCardCount_le_mulDominantCardCount {G : Type*}
    [CommGroup G] [Fintype G] (hconj : CardMSTDConjecture.{0}) {m : ℕ}
    (hm : m ≤ 2 * Fintype.card G) :
    Group.divDominantCardCount (GeneralizedDihedral G) m ≤
      Group.mulDominantCardCount (GeneralizedDihedral G) m :=
  cardMSTDConjecture_iff_type_zero.mpr hconj G m hm

/-- `GeneralizedDihedral.CardMSTDConjecture` implies `DihedralGroup.HavilandCardConjecture` via
`GeneralizedDihedral.mulEquivDihedralGroup`. -/
theorem cardMSTDConjecture_implies_havilandCardConjecture :
    CardMSTDConjecture.{0} → DihedralGroup.HavilandCardConjecture := by
  intro hconj n m hn hm
  have : NeZero n := ⟨by omega⟩
  have hcard : Fintype.card (Multiplicative (ZMod n)) = n := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hle := hconj (Multiplicative (ZMod n)) m (hcard.symm ▸ hm)
  rwa [Group.divDominantCardCount_congr (mulEquivDihedralGroup n) m,
    Group.mulDominantCardCount_congr (mulEquivDihedralGroup n) m] at hle

/-- Sharpness of `(∃ g : G, 3 ≤ orderOf g)` in `GeneralizedDihedral.MSTDConjecture`: if every
element of `G` satisfies `g ^ 2 = 1`, then every element of `GeneralizedDihedral G` has square `1`
and every finite subset `A ⊆ GeneralizedDihedral G` is balanced. -/
theorem isMulDivBalanced_of_forall_sq_eq_one {G : Type*} [CommGroup G] [DecidableEq G]
    (hsq : ∀ g : G, g ^ 2 = 1) (A : Finset (GeneralizedDihedral G)) :
    A.IsMulDivBalanced := by
  have hinv_G : ∀ g : G, g⁻¹ = g := fun g ↦ inv_eq_of_mul_eq_one_right (by rw [← sq, hsq g])
  have hinv : ∀ x : GeneralizedDihedral G, x⁻¹ = x := by
    intro x
    rcases eq_rot_or_refl x with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · rw [rot_inv, hinv_G g]
    · exact inv_refl g
  have hEq : A * A = A / A := by
    ext z
    simp only [Finset.mem_mul, Finset.mem_div]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, by rw [div_eq_mul_inv, hinv b]⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, by rw [div_eq_mul_inv, hinv b]⟩
  rw [Finset.isMulDivBalanced_iff, hEq]

/-- When `∀ g : G, g ^ 2 = 1`, `GeneralizedDihedral G` has zero product-dominant subsets. -/
theorem mulDominantCount_eq_zero_of_forall_sq_eq_one {G : Type*} [CommGroup G] [Finite G]
    (hsq : ∀ g : G, g ^ 2 = 1) :
    Group.mulDominantCount (GeneralizedDihedral G) = 0 := by
  let _ := Fintype.ofFinite G
  classical
  rw [Group.mulDominantCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A _ hm
  exact hm.not_isMulDivBalanced (isMulDivBalanced_of_forall_sq_eq_one hsq A)

/-- When `∀ g : G, g ^ 2 = 1`, `GeneralizedDihedral G` has zero quotient-dominant subsets. -/
theorem divDominantCount_eq_zero_of_forall_sq_eq_one {G : Type*} [CommGroup G] [Finite G]
    (hsq : ∀ g : G, g ^ 2 = 1) :
    Group.divDominantCount (GeneralizedDihedral G) = 0 := by
  let _ := Fintype.ofFinite G
  classical
  rw [Group.divDominantCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro A _ hd
  exact hd.not_isMulDivBalanced (isMulDivBalanced_of_forall_sq_eq_one hsq A)

/-! ### 3. Rotation/Reflection Decomposition and Large-Subset Theorems -/

section Decomposition

open PaperLib.GeneralizedDihedral

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- Product of two rotation subsets. -/
theorem image_rot_mul_image_rot (R₁ R₂ : Finset G) :
    R₁.image rot * R₂.image rot = (R₁ * R₂).image rot := by
  ext x
  simp only [Finset.mem_mul, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, rot_mul_rot a b⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨rot a, ⟨a, ha, rfl⟩, rot b, ⟨b, hb, rfl⟩, (rot_mul_rot a b).symm⟩

/-- Quotient of two rotation subsets. -/
theorem image_rot_div_image_rot (R₁ R₂ : Finset G) :
    R₁.image rot / R₂.image rot = (R₁ / R₂).image rot := by
  ext x
  simp only [Finset.mem_div, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a / b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
    rw [div_eq_mul_inv, div_eq_mul_inv, rot_inv, rot_mul_rot]
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨rot a, ⟨a, ha, rfl⟩, rot b, ⟨b, hb, rfl⟩, ?_⟩
    rw [div_eq_mul_inv, div_eq_mul_inv, rot_inv, rot_mul_rot]

/-- Product of two reflection subsets equals the rotation image of their quotient. -/
theorem image_refl_mul_image_refl (S₁ S₂ : Finset G) :
    S₁.image refl * S₂.image refl = (S₁ / S₂).image rot := by
  ext x
  simp only [Finset.mem_mul, Finset.mem_div, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a / b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
    rw [div_eq_mul_inv, refl_mul_refl]
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨refl a, ⟨a, ha, rfl⟩, refl b, ⟨b, hb, rfl⟩, ?_⟩
    rw [div_eq_mul_inv, refl_mul_refl]

/-- Quotient of two reflection subsets equals the rotation image of their quotient. -/
theorem image_refl_div_image_refl (S₁ S₂ : Finset G) :
    S₁.image refl / S₂.image refl = (S₁ / S₂).image rot := by
  ext x
  simp only [Finset.mem_div, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a / b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
    rw [div_eq_mul_inv, div_eq_mul_inv, inv_refl, refl_mul_refl]
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨refl a, ⟨a, ha, rfl⟩, refl b, ⟨b, hb, rfl⟩, ?_⟩
    rw [div_eq_mul_inv, div_eq_mul_inv, inv_refl, refl_mul_refl]

/-- For any set of reflections `S.image refl`, its product set equals its quotient set. -/
theorem image_refl_mul_self_eq_div_self (S : Finset G) :
    S.image refl * S.image refl = S.image refl / S.image refl := by
  rw [image_refl_mul_image_refl, image_refl_div_image_refl]

/-- Product of a rotation subset on the left and a reflection subset on the right. -/
theorem image_rot_mul_image_refl (R S : Finset G) :
    R.image rot * S.image refl = (R * S).image refl := by
  ext x
  simp only [Finset.mem_mul, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, rot_mul_refl a b⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨rot a, ⟨a, ha, rfl⟩, refl b, ⟨b, hb, rfl⟩, (rot_mul_refl a b).symm⟩

/-- Product of a reflection subset on the left and a rotation subset on the right. -/
theorem image_refl_mul_image_rot (S R : Finset G) :
    S.image refl * R.image rot = (S / R).image refl := by
  ext x
  simp only [Finset.mem_mul, Finset.mem_div, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a / b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
    rw [div_eq_mul_inv, refl_mul_rot]
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨refl a, ⟨a, ha, rfl⟩, rot b, ⟨b, hb, rfl⟩, ?_⟩
    rw [div_eq_mul_inv, refl_mul_rot]

/-- Quotient of a rotation subset by a reflection subset equals `(R * S).image refl`. -/
theorem image_rot_div_image_refl (R S : Finset G) :
    R.image rot / S.image refl = (R * S).image refl := by
  ext x
  simp only [Finset.mem_div, Finset.mem_mul, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a * b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
    rw [div_eq_mul_inv, inv_refl, rot_mul_refl]
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨rot a, ⟨a, ha, rfl⟩, refl b, ⟨b, hb, rfl⟩, ?_⟩
    rw [div_eq_mul_inv, inv_refl, rot_mul_refl]

/-- Quotient of a reflection subset by a rotation subset equals `(R * S).image refl` by
commutativity of `G`. -/
theorem image_refl_div_image_rot (S R : Finset G) :
    S.image refl / R.image rot = (R * S).image refl := by
  ext x
  simp only [Finset.mem_div, Finset.mem_mul, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨b * a, ⟨b, hb, a, ha, rfl⟩, ?_⟩
    rw [div_eq_mul_inv, rot_inv, refl_mul_rot, inv_inv, mul_comm]
  · rintro ⟨_, ⟨b, hb, a, ha, rfl⟩, rfl⟩
    refine ⟨refl a, ⟨a, ha, rfl⟩, rot b, ⟨b, hb, rfl⟩, ?_⟩
    rw [div_eq_mul_inv, rot_inv, refl_mul_rot, inv_inv, mul_comm]

/-- `R.image rot / S.image refl = R.image rot * S.image refl`. -/
theorem image_rot_div_image_refl_eq_mul (R S : Finset G) :
    R.image rot / S.image refl = R.image rot * S.image refl := by
  rw [image_rot_div_image_refl, image_rot_mul_image_refl]

/-- `S.image refl / R.image rot = R.image rot * S.image refl`. -/
theorem image_refl_div_image_rot_eq_mul (S R : Finset G) :
    S.image refl / R.image rot = R.image rot * S.image refl := by
  rw [image_refl_div_image_rot, image_rot_mul_image_refl]

variable [Fintype G]

/-- Every subset `A ⊆ GeneralizedDihedral G` is the union of the rotation image of `rotPart A`
and the reflection image of `reflPart A`. -/
theorem rotPart_union_reflPart (A : Finset (GeneralizedDihedral G)) :
    (rotPart A).image rot ∪ (reflPart A).image refl = A := by
  rw [← cosetUnion_def, cosetUnion_rotPart_reflPart]

/-- Cardinality decomposition `#A = #(rotPart A) + #(reflPart A)`. -/
theorem card_eq_card_rotPart_add_card_reflPart (A : Finset (GeneralizedDihedral G)) :
    #A = #(rotPart A) + #(reflPart A) :=
  (card_rotPart_add_card_reflPart A).symm

/-- Exact rotation/reflection decomposition of `A * A` in `GeneralizedDihedral G`. -/
theorem mul_self_eq_rot_refl_union (A : Finset (GeneralizedDihedral G)) :
    A * A =
      (rotPart A * rotPart A ∪ reflPart A / reflPart A).image rot ∪
        (rotPart A * reflPart A ∪ reflPart A / rotPart A).image refl := by
  conv_lhs => rw [← rotPart_union_reflPart A]
  rw [Finset.union_mul, Finset.mul_union, Finset.mul_union, image_rot_mul_image_rot,
    image_rot_mul_image_refl, image_refl_mul_image_rot, image_refl_mul_image_refl]
  have hswap :
      ((rotPart A * rotPart A).image rot ∪ (rotPart A * reflPart A).image refl) ∪
        ((reflPart A / rotPart A).image refl ∪ (reflPart A / reflPart A).image rot) =
      ((rotPart A * rotPart A).image rot ∪ (reflPart A / reflPart A).image rot) ∪
        ((rotPart A * reflPart A).image refl ∪ (reflPart A / rotPart A).image refl) := by
    ac_rfl
  rw [hswap, ← Finset.image_union, ← Finset.image_union]

/-- Exact rotation/reflection decomposition of `A / A` in `GeneralizedDihedral G`. -/
theorem div_self_eq_rot_refl_union (A : Finset (GeneralizedDihedral G)) :
    A / A =
      (rotPart A / rotPart A ∪ reflPart A / reflPart A).image rot ∪
        (rotPart A * reflPart A).image refl := by
  conv_lhs => rw [← rotPart_union_reflPart A]
  rw [Finset.union_div, Finset.div_union, Finset.div_union, image_rot_div_image_rot,
    image_rot_div_image_refl, image_refl_div_image_rot, image_refl_div_image_refl]
  have hcomm :
      ((rotPart A / rotPart A).image rot ∪ (rotPart A * reflPart A).image refl) ∪
        ((rotPart A * reflPart A).image refl ∪ (reflPart A / reflPart A).image rot) =
      ((rotPart A / rotPart A).image rot ∪ (reflPart A / reflPart A).image rot) ∪
        ((rotPart A * reflPart A).image refl ∪ (rotPart A * reflPart A).image refl) := by
    ac_rfl
  rw [hcomm, ← Finset.image_union, Finset.union_self]

/-- Rotation part of `A * A`. -/
theorem rotPart_mul_self (A : Finset (GeneralizedDihedral G)) :
    rotPart (A * A) = rotPart A * rotPart A ∪ reflPart A / reflPart A := by
  rw [mul_self_eq_rot_refl_union, ← cosetUnion_def, rotPart_cosetUnion]

/-- Reflection part of `A * A`. -/
theorem reflPart_mul_self (A : Finset (GeneralizedDihedral G)) :
    reflPart (A * A) = rotPart A * reflPart A ∪ reflPart A / rotPart A := by
  rw [mul_self_eq_rot_refl_union, ← cosetUnion_def, reflPart_cosetUnion]

/-- Rotation part of `A / A`. -/
theorem rotPart_div_self (A : Finset (GeneralizedDihedral G)) :
    rotPart (A / A) = rotPart A / rotPart A ∪ reflPart A / reflPart A := by
  rw [div_self_eq_rot_refl_union, ← cosetUnion_def, rotPart_cosetUnion]

/-- Reflection part of `A / A`. -/
theorem reflPart_div_self (A : Finset (GeneralizedDihedral G)) :
    reflPart (A / A) = rotPart A * reflPart A := by
  rw [div_self_eq_rot_refl_union, ← cosetUnion_def, reflPart_cosetUnion]

/-- If `Fintype.card G < 2 * max #(rotPart A) #(reflPart A)`, then `A * A` contains the entire
rotation subgroup `rotSubgroup`. -/
theorem rotSubgroup_subset_mul_self_of_half_lt {A : Finset (GeneralizedDihedral G)}
    (hA : Fintype.card G < 2 * max #(rotPart A) #(reflPart A)) :
    (rotSubgroup (G := G) : Set (GeneralizedDihedral G)) ⊆ ((A * A : Finset _) : Set _) := by
  intro x hx
  obtain ⟨g, rfl⟩ := mem_rotSubgroup_iff.mp hx
  rw [Finset.mem_coe, ← mem_rotPart_iff, rotPart_mul_self]
  rcases lt_or_ge (Fintype.card G) (2 * #(rotPart A)) with hR | hR
  · have huniv := Finset.mul_self_eq_univ_of_card_lt_two_mul hR
    exact Finset.mem_union_left _ (huniv ▸ Finset.mem_univ g)
  · have hS : Fintype.card G < 2 * #(reflPart A) := by omega
    have huniv := Finset.div_self_eq_univ_of_card_lt_two_mul hS
    exact Finset.mem_union_right _ (huniv ▸ Finset.mem_univ g)

/-- If `Fintype.card G < 2 * max #(rotPart A) #(reflPart A)`, then `A / A` contains the entire
rotation subgroup `rotSubgroup`. -/
theorem rotSubgroup_subset_div_self_of_half_lt {A : Finset (GeneralizedDihedral G)}
    (hA : Fintype.card G < 2 * max #(rotPart A) #(reflPart A)) :
    (rotSubgroup (G := G) : Set (GeneralizedDihedral G)) ⊆ ((A / A : Finset _) : Set _) := by
  intro x hx
  obtain ⟨g, rfl⟩ := mem_rotSubgroup_iff.mp hx
  rw [Finset.mem_coe, ← mem_rotPart_iff, rotPart_div_self]
  rcases lt_or_ge (Fintype.card G) (2 * #(rotPart A)) with hR | hR
  · have huniv := Finset.div_self_eq_univ_of_card_lt_two_mul hR
    exact Finset.mem_union_left _ (huniv ▸ Finset.mem_univ g)
  · have hS : Fintype.card G < 2 * #(reflPart A) := by omega
    have huniv := Finset.div_self_eq_univ_of_card_lt_two_mul hS
    exact Finset.mem_union_right _ (huniv ▸ Finset.mem_univ g)

/-- If `Fintype.card G < 2 * max #(rotPart A) #(reflPart A)`, then `#(A / A) ≤ #(A * A)`. -/
theorem card_div_self_le_card_mul_self_of_half_lt {A : Finset (GeneralizedDihedral G)}
    (hA : Fintype.card G < 2 * max #(rotPart A) #(reflPart A)) :
    #(A / A) ≤ #(A * A) := by
  have hrot_mul : rotPart (A * A) = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro g
    rw [mem_rotPart_iff]
    exact rotSubgroup_subset_mul_self_of_half_lt hA (rot_mem_rotSubgroup g)
  have hrot_div : rotPart (A / A) = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro g
    rw [mem_rotPart_iff]
    exact rotSubgroup_subset_div_self_of_half_lt hA (rot_mem_rotSubgroup g)
  have hrefl_le : #(reflPart (A / A)) ≤ #(reflPart (A * A)) := by
    rw [reflPart_div_self, reflPart_mul_self]
    exact Finset.card_le_card Finset.subset_union_left
  rw [card_eq_card_rotPart_add_card_reflPart (A / A),
    card_eq_card_rotPart_add_card_reflPart (A * A), hrot_div, hrot_mul]
  omega

/-- If `Fintype.card G < 2 * max #(rotPart A) #(reflPart A)`, then `A` is not quotient-dominant
(MDTS). -/
theorem not_isDivDominant_of_half_lt {A : Finset (GeneralizedDihedral G)}
    (hA : Fintype.card G < 2 * max #(rotPart A) #(reflPart A)) :
    ¬ A.IsDivDominant := by
  rw [Finset.isDivDominant_iff, not_lt]
  exact card_div_self_le_card_mul_self_of_half_lt hA

/-- If `Fintype.card G < #A`, then `A * A = Finset.univ` in `GeneralizedDihedral G`. -/
theorem mul_self_eq_univ_of_half_lt_card {A : Finset (GeneralizedDihedral G)}
    (hA : Fintype.card G < #A) : A * A = Finset.univ := by
  refine Finset.mul_self_eq_univ_of_card_lt_two_mul ?_
  rw [card_eq_two_mul]
  omega

/-- If `Fintype.card G < #A`, then `A / A = Finset.univ` in `GeneralizedDihedral G`. -/
theorem div_self_eq_univ_of_half_lt_card {A : Finset (GeneralizedDihedral G)}
    (hA : Fintype.card G < #A) : A / A = Finset.univ := by
  refine Finset.div_self_eq_univ_of_card_lt_two_mul ?_
  rw [card_eq_two_mul]
  omega

/-- Every subset `A ⊆ GeneralizedDihedral G` with `Fintype.card G < #A` is balanced. -/
theorem isMulDivBalanced_of_half_lt_card {A : Finset (GeneralizedDihedral G)}
    (hA : Fintype.card G < #A) : A.IsMulDivBalanced := by
  rw [Finset.isMulDivBalanced_iff, mul_self_eq_univ_of_half_lt_card hA,
    div_self_eq_univ_of_half_lt_card hA]

end Decomposition

/-- Whenever `Fintype.card G < m`, no `m`-element subset of `GeneralizedDihedral G` is
quotient-dominant. -/
theorem divDominantCardCount_eq_zero_of_lt (G : Type*) [CommGroup G] [Fintype G] {m : ℕ}
    (hm : Fintype.card G < m) :
    Group.divDominantCardCount (GeneralizedDihedral G) m = 0 := by
  refine Group.divDominantCardCount_eq_zero_of_card_lt (GeneralizedDihedral G) ?_
  rw [card_eq_two_mul]
  omega

end GeneralizedDihedral

/-! ### 4. Miller--Vissuet (2014) Asymptotic Balancedness in Finite Groups -/

namespace Group

open Filter ProbabilityTheory
open scoped Topology

private lemma card_avoid_inj_pair_le {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hf : Function.Injective f) :
    (#((Finset.univ : Finset (Finset α)).filter
        fun A ↦ ∀ x : α, ¬ (x ∈ A ∧ f x ∈ A)) : ℝ) ≤
      (2 : ℝ) ^ Fintype.card α * (3 / 4 : ℝ) ^ (Fintype.card α / 3) := by
  classical
  let S : Finset α := Finset.univ.filter fun x ↦ f x = x
  let U : Finset α := Finset.univ.filter fun x ↦ f x ≠ x
  have hfU : ∀ x ∈ U, f x ∈ U := by
    intro x hx
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact fun hff ↦ hx (hf hff)
  have hSU_disj : Disjoint S U := by
    rw [Finset.disjoint_left]
    intro x hxS hxU
    simp only [S, U, Finset.mem_filter, Finset.mem_univ, true_and] at hxS hxU
    exact hxU hxS
  have hSU_union : S ∪ U = Finset.univ := by
    ext x
    simp only [S, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact eq_or_ne (f x) x
  have hcard_SU : #S + #U = Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hSU_disj, hSU_union, Finset.card_univ]
  let C : Finset (Finset α) :=
    (Finset.univ : Finset (Finset α)).filter fun T ↦ T ⊆ U ∧ Disjoint T (T.image f)
  have hC_ne : C.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.empty_subset U, Finset.disjoint_empty_left _⟩⟩
  obtain ⟨T, hTC, hTmax⟩ := Finset.exists_max_image C Finset.card hC_ne
  obtain ⟨hTU, hTdisj⟩ := (Finset.mem_filter.mp hTC).2
  let M : Finset α := T ∪ T.image f
  let R : Finset α := U \ M
  have hMU : M ⊆ U := by
    refine Finset.union_subset hTU ?_
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    exact hfU t (hTU ht)
  have hcard_M : #M = 2 * #T := by
    rw [Finset.card_union_of_disjoint hTdisj, Finset.card_image_of_injective T hf]
    omega
  have hcard_U : #M + #R = #U := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card hMU
  have hR_maps : R.image f ⊆ T := by
    intro y hy
    obtain ⟨z, hzR, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hzU, hzM⟩ := Finset.mem_sdiff.mp hzR
    have hfzM : f z ∈ M := by
      by_contra hfzM
      have hzT : z ∉ T := fun hz ↦ hzM (Finset.mem_union_left _ hz)
      have hz_im : z ∉ T.image f := fun hz ↦ hzM (Finset.mem_union_right _ hz)
      have hfz_T : f z ∉ T := fun hfz ↦ hfzM (Finset.mem_union_left _ hfz)
      have hz_ne : f z ≠ z := (Finset.mem_filter.mp hzU).2
      let T' := insert z T
      have hT'U : T' ⊆ U := Finset.insert_subset hzU hTU
      have hT'disj : Disjoint T' (T'.image f) := by
        rw [Finset.image_insert, Finset.disjoint_insert_left, Finset.disjoint_insert_right]
        refine ⟨?_, hfz_T, hTdisj⟩
        rw [Finset.mem_insert]
        rintro (hzz | hz_im')
        · exact hz_ne hzz.symm
        · exact hz_im hz_im'
      have hT'C : T' ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'U, hT'disj⟩
      have hle := hTmax T' hT'C
      rw [Finset.card_insert_of_notMem hzT] at hle
      omega
    rcases Finset.mem_union.mp hfzM with hfzT | hfz_im
    · exact hfzT
    · exfalso
      obtain ⟨t, htT, hft⟩ := Finset.mem_image.mp hfz_im
      have hzt : z = t := hf hft.symm
      exact hzM (Finset.mem_union_left _ (hzt ▸ htT))
  have hcard_R_le : #R ≤ #T := by
    rw [← Finset.card_image_of_injective R hf]
    exact Finset.card_le_card hR_maps
  have hcard_N : Fintype.card α = #S + 2 * #T + #R := by omega
  have hexp_le : Fintype.card α / 3 ≤ 2 * #S + #T := by
    have hmul : Fintype.card α ≤ 3 * (2 * #S + #T) := by omega
    exact Nat.div_le_of_le_mul hmul
  let Valid := {A : Finset α // ∀ x : α, ¬ (x ∈ A ∧ f x ∈ A)}
  let Pair := {p : Bool × Bool // ¬ (p.1 = true ∧ p.2 = true)}
  let Target := (T → Pair) × (R → Bool)
  let Φ : Valid → Target := fun A ↦
    (fun t ↦ ⟨(decide (t.val ∈ A.val), decide (f t.val ∈ A.val)), by simpa using A.property t.val⟩,
     fun r ↦ decide (r.val ∈ A.val))
  have hΦ_inj : Function.Injective Φ := by
    intro A₁ A₂ hΦ
    ext x
    by_cases hxS : x ∈ S
    · have hfx : f x = x := (Finset.mem_filter.mp hxS).2
      have h1 : x ∉ A₁.val := fun hx ↦ A₁.property x ⟨hx, by simpa [hfx] using hx⟩
      have h2 : x ∉ A₂.val := fun hx ↦ A₂.property x ⟨hx, by simpa [hfx] using hx⟩
      exact ⟨fun hx ↦ absurd hx h1, fun hx ↦ absurd hx h2⟩
    · have hxU : x ∈ U := by
        have hx := hSU_union ▸ Finset.mem_univ x
        exact (Finset.mem_union.mp hx).resolve_left hxS
      by_cases hxT : x ∈ T
      · have hfst := congrFun (congrArg Prod.fst hΦ) ⟨x, hxT⟩
        have h1 : decide (x ∈ A₁.val) = decide (x ∈ A₂.val) :=
          congrArg (fun p : Pair ↦ p.val.1) hfst
        exact decide_eq_decide.mp h1
      · by_cases hxFT : x ∈ T.image f
        · obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp hxFT
          have hfst := congrFun (congrArg Prod.fst hΦ) ⟨t, htT⟩
          have h2 : decide (f t ∈ A₁.val) = decide (f t ∈ A₂.val) :=
            congrArg (fun p : Pair ↦ p.val.2) hfst
          exact decide_eq_decide.mp h2
        · have hxR : x ∈ R := Finset.mem_sdiff.mpr
            ⟨hxU, fun hxM ↦ (Finset.mem_union.mp hxM).elim hxT hxFT⟩
          have hsnd : decide (x ∈ A₁.val) = decide (x ∈ A₂.val) :=
            congrFun (congrArg Prod.snd hΦ) ⟨x, hxR⟩
          exact decide_eq_decide.mp hsnd
  have hPair_card : Fintype.card Pair = 3 := by decide
  have hTarget_card : Fintype.card Target = 3 ^ #T * 2 ^ #R := by
    simp [Target, Fintype.card_prod, hPair_card]
  have hValid_card :
      #((Finset.univ : Finset (Finset α)).filter fun A ↦ ∀ x : α, ¬ (x ∈ A ∧ f x ∈ A)) ≤
        3 ^ #T * 2 ^ #R := by
    have hle := Fintype.card_le_of_injective Φ hΦ_inj
    rw [hTarget_card] at hle
    have hfilt :
        #((Finset.univ : Finset (Finset α)).filter fun A ↦ ∀ x : α, ¬ (x ∈ A ∧ f x ∈ A)) =
          Fintype.card Valid := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun A ↦ ⟨A.val, (Finset.mem_filter.mp A.property).2⟩
          invFun := fun A ↦ ⟨A.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.property⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [hfilt]
    exact hle
  have hreal_le :
      (#((Finset.univ : Finset (Finset α)).filter
          fun A ↦ ∀ x : α, ¬ (x ∈ A ∧ f x ∈ A)) : ℝ) ≤
        (3 : ℝ) ^ #T * (2 : ℝ) ^ #R := by
    exact_mod_cast hValid_card
  have hpow_eq :
      (3 : ℝ) ^ #T * (2 : ℝ) ^ #R =
        (2 : ℝ) ^ Fintype.card α * ((1 / 2 : ℝ) ^ #S * (3 / 4 : ℝ) ^ #T) := by
    rw [hcard_N, pow_add, pow_add, pow_mul]
    have h4 : ((2 : ℝ) ^ 2) ^ #T = (4 : ℝ) ^ #T := by norm_num
    have h12 : (1 / 2 : ℝ) ^ #S = ((2 : ℝ) ^ #S)⁻¹ := by
      rw [one_div, inv_pow]
    have h34 : (3 / 4 : ℝ) ^ #T = (3 : ℝ) ^ #T / (4 : ℝ) ^ #T := by
      rw [div_pow]
    rw [h4, h12, h34]
    have h2S : (2 : ℝ) ^ #S ≠ 0 := by positivity
    have h4T : (4 : ℝ) ^ #T ≠ 0 := by positivity
    field_simp [h2S, h4T]
  have hhalf_le : (1 / 2 : ℝ) ^ #S ≤ (3 / 4 : ℝ) ^ (2 * #S) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) #S
  have hprod_le :
      (1 / 2 : ℝ) ^ #S * (3 / 4 : ℝ) ^ #T ≤ (3 / 4 : ℝ) ^ (Fintype.card α / 3) := by
    calc (1 / 2 : ℝ) ^ #S * (3 / 4 : ℝ) ^ #T
        ≤ (3 / 4 : ℝ) ^ (2 * #S) * (3 / 4 : ℝ) ^ #T :=
          mul_le_mul_of_nonneg_right hhalf_le (by positivity)
      _ = (3 / 4 : ℝ) ^ (2 * #S + #T) := by rw [← pow_add]
      _ ≤ (3 / 4 : ℝ) ^ (Fintype.card α / 3) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_le
  calc (#((Finset.univ : Finset (Finset α)).filter
          fun A ↦ ∀ x : α, ¬ (x ∈ A ∧ f x ∈ A)) : ℝ)
      ≤ (3 : ℝ) ^ #T * (2 : ℝ) ^ #R := hreal_le
    _ = (2 : ℝ) ^ Fintype.card α * ((1 / 2 : ℝ) ^ #S * (3 / 4 : ℝ) ^ #T) := hpow_eq
    _ ≤ (2 : ℝ) ^ Fintype.card α * (3 / 4 : ℝ) ^ (Fintype.card α / 3) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)

private lemma uniformOn_univ_finset_real_eq {G : Type*} [Fintype G]
    (s : Finset (Finset G)) (S : Set (Finset G)) (hs : (s : Set (Finset G)) = S) :
    (uniformOn (Set.univ : Set (Finset G))).real S =
      (#s : ℝ) / (2 : ℝ) ^ Fintype.card G := by
  rw [← hs, Finset.uniformOn_univ_real_finset, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat]

/-- Under a uniformly random subset `A ⊆ G` of a finite group `G`, any fixed element `g : G`
fails to belong to `A * A` with probability at most `(3 / 4) ^ (Fintype.card G / 3)`. -/
theorem uniform_not_mem_mul_self_prob_le {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g : G) :
    (uniformOn (Set.univ : Set (Finset G))).real {A : Finset G | g ∉ A * A} ≤
      (3 / 4 : ℝ) ^ (Fintype.card G / 3) := by
  classical
  let s : Finset (Finset G) := Finset.univ.filter fun A ↦ g ∉ A * A
  have hs : (s : Set (Finset G)) = {A : Finset G | g ∉ A * A} := by
    ext A; simp [s]
  rw [uniformOn_univ_finset_real_eq s _ hs]
  have hfilt :
      s = ((Finset.univ : Finset (Finset G)).filter fun A ↦ ∀ x : G, ¬ (x ∈ A ∧ x⁻¹ * g ∈ A)) := by
    ext A
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_mul,
      not_exists, not_and]
    constructor
    · intro h x hx hxg
      exact h x hx (x⁻¹ * g) hxg (mul_inv_cancel_left x g)
    · intro h a ha b hb hab
      refine h a ha ?_
      rw [← hab, inv_mul_cancel_left]
      exact hb
  rw [hfilt]
  have hinj : Function.Injective (fun x : G ↦ x⁻¹ * g) := fun x y h ↦
    inv_injective (mul_right_cancel h)
  refine (div_le_iff₀ (by positivity)).mpr ?_
  rw [mul_comm]
  exact card_avoid_inj_pair_le (fun x : G ↦ x⁻¹ * g) hinj

/-- Under a uniformly random subset `A ⊆ G` of a finite group `G`, any fixed element `g : G`
fails to belong to `A / A` with probability at most `(3 / 4) ^ (Fintype.card G / 3)`. -/
theorem uniform_not_mem_div_self_prob_le {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (g : G) :
    (uniformOn (Set.univ : Set (Finset G))).real {A : Finset G | g ∉ A / A} ≤
      (3 / 4 : ℝ) ^ (Fintype.card G / 3) := by
  classical
  let s : Finset (Finset G) := Finset.univ.filter fun A ↦ g ∉ A / A
  have hs : (s : Set (Finset G)) = {A : Finset G | g ∉ A / A} := by
    ext A; simp [s]
  rw [uniformOn_univ_finset_real_eq s _ hs]
  have hfilt :
      s = ((Finset.univ : Finset (Finset G)).filter fun A ↦ ∀ x : G, ¬ (x ∈ A ∧ g⁻¹ * x ∈ A)) := by
    ext A
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_div,
      not_exists, not_and]
    constructor
    · intro h x hx hgx
      refine h x hx (g⁻¹ * x) hgx ?_
      rw [div_eq_mul_inv, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    · intro h a ha b hb hab
      refine h a ha ?_
      rw [div_eq_mul_inv] at hab
      rw [← hab, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      exact hb
  rw [hfilt]
  have hinj : Function.Injective (fun x : G ↦ g⁻¹ * x) := mul_right_injective g⁻¹
  refine (div_le_iff₀ (by positivity)).mpr ?_
  rw [mul_comm]
  exact card_avoid_inj_pair_le (fun x : G ↦ g⁻¹ * x) hinj

/-- **Miller--Vissuet (2014) product covering bound**: for a uniformly random subset `A ⊆ G` of
a finite group `G`, `P(A * A ≠ univ) ≤ |G| * (3 / 4) ^ (|G| / 3)`. -/
theorem uniform_mul_self_ne_univ_prob_le (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (uniformOn (Set.univ : Set (Finset G))).real {A : Finset G | A * A ≠ Finset.univ} ≤
      (Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ (Fintype.card G / 3) := by
  classical
  let s : Finset (Finset G) := Finset.univ.filter fun A ↦ A * A ≠ Finset.univ
  have hs : (s : Set (Finset G)) = {A : Finset G | A * A ≠ Finset.univ} := by
    ext A; simp [s]
  rw [uniformOn_univ_finset_real_eq s _ hs]
  have hsub :
      s ⊆ (Finset.univ : Finset G).biUnion fun g ↦
          (Finset.univ : Finset (Finset G)).filter fun A ↦ g ∉ A * A := by
    intro A hA
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hA ⊢
    by_contra hfor
    push Not at hfor
    exact hA (Finset.eq_univ_iff_forall.mpr hfor)
  have hcard_le :
      (#s : ℝ) ≤
        ∑ g : G, (#((Finset.univ : Finset (Finset G)).filter fun A ↦ g ∉ A * A) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card G := by positivity
  calc (#s : ℝ) / (2 : ℝ) ^ Fintype.card G
      ≤ (∑ g : G, (#((Finset.univ : Finset (Finset G)).filter fun A ↦ g ∉ A * A) : ℝ)) /
            (2 : ℝ) ^ Fintype.card G :=
          div_le_div_of_nonneg_right hcard_le hpos.le
    _ = ∑ g : G, (uniformOn (Set.univ : Set (Finset G))).real {A : Finset G | g ∉ A * A} := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          have hsg : ((Finset.univ.filter fun A : Finset G ↦ g ∉ A * A : Finset (Finset G)) :
              Set (Finset G)) = {A : Finset G | g ∉ A * A} := by
            ext A; simp
          rw [uniformOn_univ_finset_real_eq _ _ hsg]
    _ ≤ ∑ _g : G, (3 / 4 : ℝ) ^ (Fintype.card G / 3) :=
          Finset.sum_le_sum fun g _ ↦ uniform_not_mem_mul_self_prob_le g
    _ = (Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ (Fintype.card G / 3) := by
          simp [Finset.sum_const, nsmul_eq_mul]

/-- **Miller--Vissuet (2014) quotient covering bound**: for a uniformly random subset `A ⊆ G` of
a finite group `G`, `P(A / A ≠ univ) ≤ |G| * (3 / 4) ^ (|G| / 3)`. -/
theorem uniform_div_self_ne_univ_prob_le (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    (uniformOn (Set.univ : Set (Finset G))).real {A : Finset G | A / A ≠ Finset.univ} ≤
      (Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ (Fintype.card G / 3) := by
  classical
  let s : Finset (Finset G) := Finset.univ.filter fun A ↦ A / A ≠ Finset.univ
  have hs : (s : Set (Finset G)) = {A : Finset G | A / A ≠ Finset.univ} := by
    ext A; simp [s]
  rw [uniformOn_univ_finset_real_eq s _ hs]
  have hsub :
      s ⊆ (Finset.univ : Finset G).biUnion fun g ↦
          (Finset.univ : Finset (Finset G)).filter fun A ↦ g ∉ A / A := by
    intro A hA
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hA ⊢
    by_contra hfor
    push Not at hfor
    exact hA (Finset.eq_univ_iff_forall.mpr hfor)
  have hcard_le :
      (#s : ℝ) ≤
        ∑ g : G, (#((Finset.univ : Finset (Finset G)).filter fun A ↦ g ∉ A / A) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card G := by positivity
  calc (#s : ℝ) / (2 : ℝ) ^ Fintype.card G
      ≤ (∑ g : G, (#((Finset.univ : Finset (Finset G)).filter fun A ↦ g ∉ A / A) : ℝ)) /
            (2 : ℝ) ^ Fintype.card G :=
          div_le_div_of_nonneg_right hcard_le hpos.le
    _ = ∑ g : G, (uniformOn (Set.univ : Set (Finset G))).real {A : Finset G | g ∉ A / A} := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          have hsg : ((Finset.univ.filter fun A : Finset G ↦ g ∉ A / A : Finset (Finset G)) :
              Set (Finset G)) = {A : Finset G | g ∉ A / A} := by
            ext A; simp
          rw [uniformOn_univ_finset_real_eq _ _ hsg]
    _ ≤ ∑ _g : G, (3 / 4 : ℝ) ^ (Fintype.card G / 3) :=
          Finset.sum_le_sum fun g _ ↦ uniform_not_mem_div_self_prob_le g
    _ = (Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ (Fintype.card G / 3) := by
          simp [Finset.sum_const, nsmul_eq_mul]

/-- Lower bound on the probability that a uniformly random subset `A ⊆ G` satisfies
`A * A = Finset.univ ∧ A / A = Finset.univ`. -/
theorem uniform_mul_div_eq_univ_prob_ge (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    1 - 2 * (Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ (Fintype.card G / 3) ≤
      (uniformOn (Set.univ : Set (Finset G))).real
        {A : Finset G | A * A = Finset.univ ∧ A / A = Finset.univ} := by
  classical
  let E : Set (Finset G) := {A | A * A = Finset.univ ∧ A / A = Finset.univ}
  let Emul : Set (Finset G) := {A | A * A ≠ Finset.univ}
  let Ediv : Set (Finset G) := {A | A / A ≠ Finset.univ}
  let F_E :=
    (Finset.univ : Finset (Finset G)).filter fun A ↦ A * A = Finset.univ ∧ A / A = Finset.univ
  let F_not :=
    (Finset.univ : Finset (Finset G)).filter fun A ↦ ¬ (A * A = Finset.univ ∧ A / A = Finset.univ)
  let F_mul := (Finset.univ : Finset (Finset G)).filter fun A ↦ A * A ≠ Finset.univ
  let F_div := (Finset.univ : Finset (Finset G)).filter fun A ↦ A / A ≠ Finset.univ
  have hFE : (F_E : Set (Finset G)) = E := by ext A; simp [F_E, E]
  have hFmul : (F_mul : Set (Finset G)) = Emul := by ext A; simp [F_mul, Emul]
  have hFdiv : (F_div : Set (Finset G)) = Ediv := by ext A; simp [F_div, Ediv]
  have hsum : #F_E + #F_not = 2 ^ Fintype.card G := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Finset G)))
      (p := fun A ↦ A * A = Finset.univ ∧ A / A = Finset.univ)
    simpa [F_E, F_not, Fintype.card_finset] using h
  have hsub : F_not ⊆ F_mul ∪ F_div := by
    intro A hA
    simp only [F_not, F_mul, F_div, Finset.mem_filter, Finset.mem_univ, true_and,
      not_and_or, Finset.mem_union] at hA ⊢
    exact hA
  have hnot_le : (#F_not : ℝ) ≤ (#F_mul : ℝ) + (#F_div : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le F_mul F_div)
  have hsum_real : (#F_E : ℝ) + (#F_not : ℝ) = (2 : ℝ) ^ Fintype.card G := by
    exact_mod_cast hsum
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card G := by positivity
  have hcompl :
      (uniformOn (Set.univ : Set (Finset G))).real E =
        1 - (#F_not : ℝ) / (2 : ℝ) ^ Fintype.card G := by
    rw [uniformOn_univ_finset_real_eq F_E E hFE]
    have hE_eq : (#F_E : ℝ) = (2 : ℝ) ^ Fintype.card G - (#F_not : ℝ) := by linarith
    rw [hE_eq, sub_div, div_self hpos.ne']
  have hnot_prob :
      (#F_not : ℝ) / (2 : ℝ) ^ Fintype.card G ≤
        2 * (Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ (Fintype.card G / 3) := by
    calc (#F_not : ℝ) / (2 : ℝ) ^ Fintype.card G
        ≤ ((#F_mul : ℝ) + (#F_div : ℝ)) / (2 : ℝ) ^ Fintype.card G :=
          div_le_div_of_nonneg_right hnot_le hpos.le
      _ = (uniformOn (Set.univ : Set (Finset G))).real Emul +
            (uniformOn (Set.univ : Set (Finset G))).real Ediv := by
          rw [add_div, uniformOn_univ_finset_real_eq F_mul Emul hFmul,
            uniformOn_univ_finset_real_eq F_div Ediv hFdiv]
      _ ≤ (Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ (Fintype.card G / 3) +
            (Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ (Fintype.card G / 3) :=
          add_le_add (uniform_mul_self_ne_univ_prob_le G) (uniform_div_self_ne_univ_prob_le G)
      _ = 2 * (Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ (Fintype.card G / 3) := by ring
  linarith

/-- Lower bound on the probability that a uniformly random subset `A ⊆ G` is balanced. -/
theorem uniform_isMulDivBalanced_prob_ge (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    1 - 2 * (Fintype.card G : ℝ) * (3 / 4 : ℝ) ^ (Fintype.card G / 3) ≤
      (uniformOn (Set.univ : Set (Finset G))).real {A : Finset G | A.IsMulDivBalanced} := by
  refine (uniform_mul_div_eq_univ_prob_ge G).trans ?_
  refine MeasureTheory.measureReal_mono (fun A ⟨hm, hd⟩ ↦ ?_)
  rw [Set.mem_ofPred_eq, Finset.isMulDivBalanced_iff, hm, hd]

/-- **Miller--Vissuet (2014) Almost-All-Balanced Theorem**: along any sequence of finite groups
`G n` with `Fintype.card (G n) → ∞`, the probability that a uniformly random subset `A ⊆ G n`
satisfies `A * A = Finset.univ ∧ A / A = Finset.univ` converges to `1`. -/
theorem tendsto_uniform_mul_div_eq_univ (G : ℕ → Type*)
    [∀ n, Group (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
    (hcard : Tendsto (fun n ↦ Fintype.card (G n)) atTop atTop) :
    Tendsto (fun n ↦
      (uniformOn (Set.univ : Set (Finset (G n)))).real
        {A : Finset (G n) | A * A = Finset.univ ∧ A / A = Finset.univ})
      atTop (𝓝 1) := by
  have hdiv3 : Tendsto (fun n ↦ Fintype.card (G n) / 3) atTop atTop :=
    (Nat.tendsto_div_const_atTop (by decide : 3 ≠ 0)).comp hcard
  have hseq : Tendsto (fun k : ℕ ↦ 3 * ((k : ℝ) + 1) * (3 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one (r := (3 / 4 : ℝ))
      (by norm_num) (by norm_num)
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ))
      (by norm_num) (by norm_num)
    have hlim := ((tendsto_const_nhds (x := (3 : ℝ))).mul h1).add
      ((tendsto_const_nhds (x := (3 : ℝ))).mul h2)
    rw [mul_zero, add_zero] at hlim
    refine hlim.congr fun k ↦ ?_
    ring
  have herr :
      Tendsto (fun n ↦ (Fintype.card (G n) : ℝ) * (3 / 4 : ℝ) ^ (Fintype.card (G n) / 3))
        atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) (hseq.comp hdiv3)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (show Fintype.card (G n) ≤ 3 * (Fintype.card (G n) / 3 + 1) by omega)
  have hlo :
      Tendsto (fun n ↦
        1 - 2 * (Fintype.card (G n) : ℝ) * (3 / 4 : ℝ) ^ (Fintype.card (G n) / 3))
        atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul herr)
    rw [mul_zero, sub_zero] at h
    refine h.congr fun n ↦ ?_
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun n ↦ uniform_mul_div_eq_univ_prob_ge (G n)) (fun n ↦ ?_)
  have : MeasureTheory.IsProbabilityMeasure
      (uniformOn (Set.univ : Set (Finset (G n)))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  exact MeasureTheory.measureReal_le_one

/-- Along any sequence of finite groups `G n` with `Fintype.card (G n) → ∞`, the probability that
a uniformly random subset `A ⊆ G n` is product-quotient balanced converges to `1`. -/
theorem tendsto_uniform_isMulDivBalanced_eq_one (G : ℕ → Type*)
    [∀ n, Group (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
    (hcard : Tendsto (fun n ↦ Fintype.card (G n)) atTop atTop) :
    Tendsto (fun n ↦
      (uniformOn (Set.univ : Set (Finset (G n)))).real
        {A : Finset (G n) | A.IsMulDivBalanced})
      atTop (𝓝 1) := by
  have hlo :
      Tendsto (fun n ↦
        (uniformOn (Set.univ : Set (Finset (G n)))).real
          {A : Finset (G n) | A * A = Finset.univ ∧ A / A = Finset.univ})
        atTop (𝓝 1) := tendsto_uniform_mul_div_eq_univ G hcard
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun n ↦ MeasureTheory.measureReal_mono fun A ⟨hm, hd⟩ ↦ by
      rw [Set.mem_ofPred_eq, Finset.isMulDivBalanced_iff, hm, hd])
    (fun n ↦ ?_)
  have : MeasureTheory.IsProbabilityMeasure
      (uniformOn (Set.univ : Set (Finset (G n)))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  exact MeasureTheory.measureReal_le_one

end Group

