/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.Metacyclic
public import TauCeti.FieldTheory.Galois.Abelian.Maximal

import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Bounded-Exponent Groups, Abelian Composita, and the Checcoli–Zannier Theorem

Under standard Lean axioms, this module bridges `TauCeti.FieldTheory.Galois.Abelian.Maximal`,
`TauCeti.FieldTheory.Galois.Restriction`,
`PaperLib.NumberTheory.GlobalBrauerAdmissibility.Metacyclic`, and `Mathlib.GroupTheory.Exponent`
to formalize monoids and groups of bounded exponent, cardinality bounds on cyclic and metacyclic
groups of bounded exponent, cyclic quotient decompositions of finite abelian groups of bounded
exponent, Galois restriction to suprema of normal intermediate fields, bounded-degree and
bounded-abelian composita, the Checcoli–Zannier theorem, and finite-field and cyclotomic torsion
specializations.

## Main definitions

* `Monoid.HasBoundedExponent`: predicate asserting that a monoid has finite positive exponent at
  most `e`.
* `IntermediateField.restrictNormalHomiSup`, `IntermediateField.restrictNormalHomiSupPi`: Galois
  restriction homomorphisms from a compositum `⨆ i, K i` of normal intermediate fields to each
  factor `K i` and their product `∀ i, Gal(K i / F)`.
* `IntermediateField.boundedDegreeCompositum`: the bounded-degree compositum `k^{(d)}` of all
  finite-dimensional intermediate fields of degree at most `d`.
* `IntermediateField.boundedAbelianCompositum`: the bounded abelian compositum `k_ab^{(d)}` of
  all finite-dimensional abelian Galois intermediate fields of degree at most `d`.
* `IntermediateField.rootsOfUnityField`, `IntermediateField.multiplicativeTorsionField`: the
  `n`-torsion root-of-unity field `k(μ_n)` and the multiplicative torsion field `k(μ_∞)`.

## Main results

* `Monoid.HasBoundedExponent.pow_factorial_eq_one`, `Monoid.hasBoundedExponent_pi_factorial`,
  `Subgroup.pow_factorial_mem_of_index_le`, `Subgroup.pow_factorial_mul_factorial_mem_of_index_le`:
  bounded-exponent closure properties and factorial subgroup-index power laws.
* `IsCyclic.card_le_of_hasBoundedExponent`, `Group.IsMetacyclic.card_le_sq_of_hasBoundedExponent`:
  cyclic (`≤ e`) and metacyclic (`≤ e ^ 2`) cardinality bounds under bounded exponent `e`.
* `CommGroup.equiv_prod_multiplicative_zmod_of_hasBoundedExponent`,
  `Group.exists_cyclic_iInf_eq_bot_of_isMulCommutative_of_hasBoundedExponent`: cyclic factor and
  quotient decompositions of finite abelian groups of bounded exponent.
* `IntermediateField.restrictNormalHomiSupPi_injective`,
  `IntermediateField.hasBoundedExponent_galoisGroup_iSup_of_finrank_le`,
  `IntermediateField.hasBoundedExponent_galoisGroup_boundedAbelianCompositum`: injectivity of
  product restriction and bounded-exponent bounds on Galois groups of composita.
* `IntermediateField.le_boundedAbelianCompositum_of_isAbelianGalois_of_hasBoundedExponent`,
  `IntermediateField.exists_le_boundedAbelianCompositum_iff`: the Checcoli–Zannier theorem
  characterizing subfields of `boundedAbelianCompositum` inside `TauCeti.maximalAbelianExtension`.
* `FiniteField.isAbelianGalois`, `IntermediateField.isAbelianGalois_rootsOfUnityField`,
  `IntermediateField.isAbelianGalois_multiplicativeTorsionField`,
  `IntermediateField.le_boundedAbelianCompositum_of_le_multiplicativeTorsionField`: finite-field
  and cyclotomic torsion specializations.

## References

* D. Gorenstein, *Finite Groups*, American Mathematical Society (2007), ISBN 978-0-8218-4342-0.
* M. D. Fried and M. Jarden, *Field Arithmetic*, Springer (2005), doi:10.1007/b138352.
* S. Checcoli and U. Zannier, *On fields of algebraic numbers with bounded local degrees*,
  C. R. Math. Acad. Sci. Paris **349** (2011), 11–14, doi:10.1016/j.crma.2010.12.007.
* S. Checcoli, *Fields of algebraic numbers with bounded local degrees and their properties*,
  Trans. Amer. Math. Soc. **365** (2013), 2223–2240, doi:10.1090/s0002-9947-2012-05712-6.
* Martin Widmer, *On the Northcott property for infinite extensions*, arXiv:2310.11337 (2023)
  (source licensed under CC BY 4.0).

## Tags

bounded exponent, metacyclic group, abelian Galois extension, compositum,
Checcoli–Zannier theorem, cyclotomic extension
-/

public section

/-! ### 1. Monoids and Groups of Bounded Exponent -/

namespace Monoid

section Monoid
variable (G : Type*) [Monoid G] (e : ℕ)

/-- A monoid (or group) `G` has **bounded exponent `e`** if `Monoid.ExponentExists G` holds and
`Monoid.exponent G ≤ e`. -/
@[expose] def HasBoundedExponent : Prop := Monoid.ExponentExists G ∧ Monoid.exponent G ≤ e

variable {G e}

/-- Definitional characterization of `Monoid.HasBoundedExponent G e`. -/
@[simp, grind =]
theorem hasBoundedExponent_iff :
    HasBoundedExponent G e ↔ Monoid.ExponentExists G ∧ Monoid.exponent G ≤ e := Iff.rfl

/-- Characterization of `Monoid.HasBoundedExponent G e` via `0 < Monoid.exponent G`. -/
theorem hasBoundedExponent_iff_pos_and_exponent_le :
    HasBoundedExponent G e ↔ 0 < Monoid.exponent G ∧ Monoid.exponent G ≤ e := by
  rw [hasBoundedExponent_iff, Monoid.exponent_pos]

variable (G) in
/-- `Monoid.HasBoundedExponent G (Monoid.exponent G)` holds iff `Monoid.ExponentExists G`. -/
theorem hasBoundedExponent_exponent_iff :
    HasBoundedExponent G (Monoid.exponent G) ↔ Monoid.ExponentExists G := by
  simp [hasBoundedExponent_iff]

/-- `Monoid.HasBoundedExponent G e` holds iff `∃ m, 1 ≤ m ∧ m ≤ e ∧ ∀ g : G, g ^ m = 1`. -/
theorem hasBoundedExponent_iff_exists_pow_eq_one :
    HasBoundedExponent G e ↔ ∃ m : ℕ, 1 ≤ m ∧ m ≤ e ∧ ∀ g : G, g ^ m = 1 := by
  rw [hasBoundedExponent_iff_pos_and_exponent_le]
  refine ⟨fun ⟨hpos, hle⟩ ↦ ⟨Monoid.exponent G, hpos, hle, Monoid.pow_exponent_eq_one⟩, ?_⟩
  rintro ⟨m, hm₀, hme, hm⟩
  exact ⟨Monoid.exponent_pos_of_exists m hm₀ hm, (Monoid.exponent_min' m hm₀ hm).trans hme⟩

variable (G) in
/-- `(∃ e, Monoid.HasBoundedExponent G e)` holds iff `Monoid.ExponentExists G`. -/
theorem exists_hasBoundedExponent_iff :
    (∃ e : ℕ, HasBoundedExponent G e) ↔ Monoid.ExponentExists G :=
  ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨Monoid.exponent G, h, le_rfl⟩⟩

namespace HasBoundedExponent

/-- If `G` has bounded exponent `e`, then `Monoid.exponent G` is positive. -/
theorem exponent_pos (h : HasBoundedExponent G e) : 0 < Monoid.exponent G :=
  Monoid.exponent_pos.mpr h.1

/-- If `G` has bounded exponent `e`, then `1 ≤ e`. -/
theorem one_le (h : HasBoundedExponent G e) : 1 ≤ e :=
  h.exponent_pos.trans_le h.2

/-- If `G` has bounded exponent `e`, then `Monoid.exponent G ∣ e.factorial`. -/
theorem exponent_dvd_factorial (h : HasBoundedExponent G e) :
    Monoid.exponent G ∣ e.factorial :=
  Nat.dvd_factorial h.exponent_pos h.2

/-- If `G` has bounded exponent `e`, then `g ^ e.factorial = 1` for every `g : G`. -/
theorem pow_factorial_eq_one (h : HasBoundedExponent G e) (g : G) :
    g ^ e.factorial = 1 :=
  Monoid.exponent_dvd_iff_forall_pow_eq_one.mp h.exponent_dvd_factorial g

end HasBoundedExponent

/-- If `0 < e` and `∀ g : G, g ^ e = 1`, then `Monoid.HasBoundedExponent G e`. -/
theorem hasBoundedExponent_of_forall_pow_eq_one (he : 0 < e) (h : ∀ g : G, g ^ e = 1) :
    HasBoundedExponent G e :=
  ⟨⟨e, he, h⟩, Monoid.exponent_min' e he h⟩

namespace HasBoundedExponent

/-- `Monoid.HasBoundedExponent` transfers along an injective monoid homomorphism. -/
theorem of_injective {H : Type*} [Monoid H] (h : HasBoundedExponent G e)
    (f : H →* G) (hf : Function.Injective f) : HasBoundedExponent H e := by
  have hdvd : Monoid.exponent H ∣ Monoid.exponent G := Monoid.exponent_dvd_of_monoidHom f hf
  exact ⟨Monoid.exponent_pos.mp (Nat.pos_of_dvd_of_pos hdvd h.exponent_pos),
    (Nat.le_of_dvd h.exponent_pos hdvd).trans h.2⟩

/-- `Monoid.HasBoundedExponent` transfers along a surjective monoid homomorphism. -/
theorem of_surjective {H : Type*} [Monoid H] (h : HasBoundedExponent G e)
    (f : G →* H) (hf : Function.Surjective f) : HasBoundedExponent H e := by
  have hdvd : Monoid.exponent H ∣ Monoid.exponent G := MonoidHom.exponent_dvd hf
  exact ⟨Monoid.exponent_pos.mp (Nat.pos_of_dvd_of_pos hdvd h.exponent_pos),
    (Nat.le_of_dvd h.exponent_pos hdvd).trans h.2⟩

/-- Multiplicative equivalence preserves `Monoid.HasBoundedExponent`. -/
theorem congr {H : Type*} [Monoid H] (equiv : G ≃* H) :
    HasBoundedExponent G e ↔ HasBoundedExponent H e :=
  ⟨fun h ↦ h.of_surjective equiv.toMonoidHom equiv.surjective,
    fun h ↦ h.of_injective equiv.toMonoidHom equiv.injective⟩

end HasBoundedExponent

/-- For any family of monoids `M i` of bounded exponent `e`, `∀ i, M i` has bounded exponent
`e.factorial`. -/
theorem hasBoundedExponent_pi_factorial {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]
    (h : ∀ i, HasBoundedExponent (M i) e) : HasBoundedExponent (∀ i, M i) e.factorial :=
  hasBoundedExponent_of_forall_pow_eq_one (Nat.factorial_pos e) fun f ↦
    funext fun i ↦ (h i).pow_factorial_eq_one (f i)

end Monoid

section Group
variable {G : Type*} [Group G] {e : ℕ}

namespace HasBoundedExponent

/-- Every subgroup `H ≤ G` of a group of bounded exponent `e` has bounded exponent `e`. -/
theorem subgroup (h : HasBoundedExponent G e) (H : Subgroup G) :
    HasBoundedExponent H e :=
  h.of_injective H.subtype H.subtype_injective

/-- Every quotient `G ⧸ N` of a group of bounded exponent `e` has bounded exponent `e`. -/
theorem quotient (h : HasBoundedExponent G e) (N : Subgroup G) [N.Normal] :
    HasBoundedExponent (G ⧸ N) e :=
  h.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

end HasBoundedExponent

/-- Every finite group `G` with `Nat.card G ≤ e` has bounded exponent `e`. -/
theorem hasBoundedExponent_of_finite_of_card_le [Finite G] (hc : Nat.card G ≤ e) :
    HasBoundedExponent G e := by
  have hdvd : Monoid.exponent G ∣ Nat.card G := Group.exponent_dvd_nat_card
  exact ⟨⟨_, Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite, Monoid.pow_exponent_eq_one⟩,
    (Nat.le_of_dvd Nat.card_pos hdvd).trans hc⟩

/-- Positive `[Nontrivial]` witness for `Monoid.HasBoundedExponent`: `Multiplicative (ZMod 2)`. -/
theorem exists_hasBoundedExponent :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G), HasBoundedExponent G 2 :=
  ⟨Multiplicative (ZMod 2), inferInstance, Multiplicative.ofAdd.symm.nontrivial,
    hasBoundedExponent_of_finite_of_card_le
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])⟩

/-- Negative `[Nontrivial]` witness for `Monoid.HasBoundedExponent`: `Multiplicative ℤ`. -/
theorem exists_not_hasBoundedExponent (e : ℕ) :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G), ¬ HasBoundedExponent G e := by
  refine ⟨Multiplicative ℤ, inferInstance, Multiplicative.ofAdd.symm.nontrivial, fun h ↦ ?_⟩
  have hexp := Monoid.pow_exponent_eq_one (Multiplicative.ofAdd (1 : ℤ))
  rw [← ofAdd_nsmul, nsmul_one, ofAdd_eq_one] at hexp
  exact h.exponent_pos.ne' (Int.natCast_eq_zero.mp hexp)

end Group
end Monoid

namespace Subgroup
variable {G : Type*} [Group G]

/-- If `H ≤ G` has finite index `H.index ≤ c`, then `g ^ c.factorial ∈ H` for every `g : G`. -/
theorem pow_factorial_mem_of_index_le (H : Subgroup G) [H.FiniteIndex] {c : ℕ} (hc : H.index ≤ c)
    (g : G) : g ^ c.factorial ∈ H :=
  H.pow_mem_of_index_ne_zero_of_dvd Subgroup.FiniteIndex.index_ne_zero g
    fun _ hm₀ hmc ↦ Nat.dvd_factorial hm₀ (hmc.trans hc)

/-- If `K ≤ G` has finite index `K.index ≤ c` and `K ⧸ H` has bounded exponent `e`, then
`g ^ (c.factorial * e.factorial)` lies in `H`. -/
theorem pow_factorial_mul_factorial_mem_of_index_le (K : Subgroup G) [K.FiniteIndex]
    (H : Subgroup K) [H.Normal] {c e : ℕ} (hc : K.index ≤ c)
    (he : Monoid.HasBoundedExponent (K ⧸ H) e) (g : G) :
    ⟨g ^ (c.factorial * e.factorial),
      by rw [pow_mul]; exact pow_mem (K.pow_factorial_mem_of_index_le hc g) _⟩ ∈ H := by
  let x : K := ⟨g ^ c.factorial, K.pow_factorial_mem_of_index_le hc g⟩
  have hx : (QuotientGroup.mk' H x) ^ e.factorial = 1 :=
    he.pow_factorial_eq_one (QuotientGroup.mk' H x)
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx
  convert hx using 1; ext; exact pow_mul g c.factorial e.factorial

end Subgroup

/-! ### 2. Metacyclic Groups and Finite Abelian Groups of Bounded Exponent -/

namespace IsCyclic

/-- Every cyclic group `G` of bounded exponent `e` satisfies `Nat.card G ≤ e`. -/
theorem card_le_of_hasBoundedExponent {G : Type*} [Group G] [IsCyclic G] {e : ℕ}
    (he : Monoid.HasBoundedExponent G e) : Nat.card G ≤ e := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hfin : Finite (Subgroup.zpowers g) := he.1.isOfFinOrder.finite_zpowers
  have : Finite G :=
    Finite.of_surjective (fun x : Subgroup.zpowers g ↦ (x : G)) fun x ↦ ⟨⟨x, hg x⟩, rfl⟩
  exact IsCyclic.exponent_eq_card (α := G) ▸ he.2

end IsCyclic

namespace Group
namespace IsMetacyclic

/-- Every metacyclic group `G` of bounded exponent `e` has cardinality at most `e ^ 2`. -/
theorem card_le_sq_of_hasBoundedExponent {G : Type*} [Group G] {e : ℕ}
    (hG : IsMetacyclic G) (he : Monoid.HasBoundedExponent G e) : Nat.card G ≤ e ^ 2 :=
  have : IsMetacyclic G := hG
  (natCard_le_sq_of_pow_eq_one he.exponent_pos.ne' Monoid.pow_exponent_eq_one).trans
    (Nat.pow_le_pow_left he.2 2)

end IsMetacyclic
end Group

namespace CommGroup

/-- **Structure theorem for finite abelian groups of bounded exponent**: any finite commutative
group `G'` of bounded exponent `e` is isomorphic to a finite product of
`Multiplicative (ZMod (n i))`
with `1 < n i ≤ e`. -/
theorem equiv_prod_multiplicative_zmod_of_hasBoundedExponent {G' : Type*} [CommGroup G']
    [Finite G'] {e : ℕ} (he : Monoid.HasBoundedExponent G' e) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ),
      (∀ i, 1 < n i) ∧ (∀ i, n i ≤ e) ∧
        Nonempty (G' ≃* ((i : ι) → Multiplicative (ZMod (n i)))) := by
  obtain ⟨ι, hι, n, hn_gt, ⟨φ⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G'
  refine ⟨ι, hι, n, hn_gt, fun i ↦ ?_, ⟨φ⟩⟩
  let U : ι → Type := fun j ↦ Multiplicative (ZMod (n j))
  have heU : Monoid.HasBoundedExponent (U i) e :=
    he.of_surjective ((Pi.evalMonoidHom U i).comp φ.toMonoidHom)
      ((Function.surjective_eval i).comp φ.surjective)
  have : Fact (0 < n i) := ⟨zero_lt_one.trans (hn_gt i)⟩
  have hcard : Nat.card (U i) = n i := by
    rw [Nat.card_congr (Multiplicative.toAdd : U i ≃ ZMod (n i)), Nat.card_zmod]
  exact hcard ▸ IsCyclic.card_le_of_hasBoundedExponent heU

end CommGroup

namespace Group

/-- Every finite commutative group `G'` of bounded exponent `e` admits a finite family of normal
subgroups `H i` with cyclic quotients `G' ⧸ H i`, indices `(H i).index ≤ e`, and `⨅ i, H i = ⊥`. -/
theorem exists_cyclic_iInf_eq_bot_of_isMulCommutative_of_hasBoundedExponent {G' : Type*}
    [Group G'] [IsMulCommutative G'] [Finite G'] {e : ℕ} (he : Monoid.HasBoundedExponent G' e) :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G'),
      (∀ i, (H i).Normal) ∧ (∀ i, IsCyclic (G' ⧸ H i)) ∧
        (∀ i, (H i).index ≤ e) ∧ (⨅ i, H i) = ⊥ := by
  let : CommGroup G' := { ‹Group G'› with mul_comm := mul_comm' }
  obtain ⟨ι, hι, n, hn_gt, hn_le, ⟨φ⟩⟩ :=
    CommGroup.equiv_prod_multiplicative_zmod_of_hasBoundedExponent he
  let U : ι → Type := fun j ↦ Multiplicative (ZMod (n j))
  let π : ∀ i, G' →* U i := fun i ↦ (Pi.evalMonoidHom U i).comp φ.toMonoidHom
  have hπ_surj : ∀ i, Function.Surjective (π i) :=
    fun i ↦ (Function.surjective_eval i).comp φ.surjective
  refine ⟨ι, hι, fun i ↦ (π i).ker, fun i ↦ inferInstance, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · exact (QuotientGroup.quotientKerEquivOfSurjective (π i) (hπ_surj i)).isCyclic.mpr inferInstance
  · have : Fact (0 < n i) := ⟨zero_lt_one.trans (hn_gt i)⟩
    have hidx : (π i).ker.index = n i := by
      rw [Subgroup.index,
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (π i) (hπ_surj i)).toEquiv,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact hidx.le.trans (hn_le i)
  · rw [eq_bot_iff]; intro g hg
    rw [Subgroup.mem_iInf] at hg
    exact φ.injective (funext fun i ↦ (hg i).trans (congr_fun (map_one φ) i).symm)

end Group

/-! ### 3. Galois Restriction to Suprema, Bounded Composita, and the Checcoli–Zannier Theorem -/

namespace IntermediateField

section SupremaRestriction
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Restriction homomorphism `Gal(↥(⨆ j, K j)/F) →* Gal(K i/F)` on a compositum of intermediate
fields with `K i` normal over `F`. -/
@[expose] noncomputable def restrictNormalHomiSup {ι : Type*} (K : ι → IntermediateField F E)
    (i : ι) [Normal F (K i)] : Gal(↥(⨆ j, K j)/F) →* Gal(K i/F) :=
  (inclusion (le_iSup K i)).restrictNormalHom

/-- Evaluating `restrictNormalHomiSup K i σ` on `x : K i` agrees with `σ` inside `E`. -/
@[simp]
theorem coe_restrictNormalHomiSup_apply {ι : Type*} (K : ι → IntermediateField F E) (i : ι)
    [Normal F (K i)] (σ : Gal(↥(⨆ j, K j)/F)) (x : K i) :
    (restrictNormalHomiSup K i σ x : E) = (σ ⟨x, le_iSup K i x.property⟩ : E) :=
  congr_arg Subtype.val ((inclusion (le_iSup K i)).restrictNormalHom_commutes σ x)

/-- Product of `IntermediateField.restrictNormalHomiSup` over all `i : ι`, embedding
`Gal(↥(⨆ i, K i)/F)` into `∀ i, Gal(K i/F)`. -/
@[expose] noncomputable def restrictNormalHomiSupPi {ι : Type*} (K : ι → IntermediateField F E)
    [∀ i, Normal F (K i)] : Gal(↥(⨆ i, K i)/F) →* ∀ i, Gal(K i/F) :=
  MonoidHom.pi fun i ↦ restrictNormalHomiSup K i

/-- Component `i` of `restrictNormalHomiSupPi K σ` is `restrictNormalHomiSup K i σ`. -/
@[simp, grind =]
theorem restrictNormalHomiSupPi_apply {ι : Type*} (K : ι → IntermediateField F E)
    [∀ i, Normal F (K i)] (σ : Gal(↥(⨆ i, K i)/F)) (i : ι) :
    restrictNormalHomiSupPi K σ i = restrictNormalHomiSup K i σ := rfl

/-- `IntermediateField.restrictNormalHomiSupPi K` is injective for any family of normal
intermediate fields `K i`. -/
theorem restrictNormalHomiSupPi_injective {ι : Type*} (K : ι → IntermediateField F E)
    [∀ i, Normal F (K i)] : Function.Injective (restrictNormalHomiSupPi K) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ
  let L : IntermediateField F ↥(⨆ i, K i) := fixedField (Subgroup.zpowers σ)
  have hle : ⨆ i, K i ≤ L.map (⨆ i, K i).val := iSup_le fun i x hx ↦ by
    have hi : restrictNormalHomiSup K i σ = 1 := congr_fun hσ i
    have hrange : (inclusion (le_iSup K i)).fieldRange ≤ L := by
      rw [le_fixedField_iff_le_fixingSubgroup, Subgroup.zpowers_le, mem_fixingSubgroup_iff]
      rintro _ ⟨y, rfl⟩; ext
      exact (coe_restrictNormalHomiSup_apply K i σ y).symm.trans
        (by rw [hi, AlgEquiv.one_apply]; rfl)
    exact ⟨⟨x, le_iSup K i hx⟩, hrange ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  ext z
  obtain ⟨w, hw, hwz⟩ := hle z.property
  obtain rfl : w = z := Subtype.ext hwz
  exact congr_arg Subtype.val ((mem_fixedField_iff _ w).mp hw σ (Subgroup.mem_zpowers σ))

/-- The supremum `sSup S` of any set `S` of abelian Galois intermediate fields is abelian Galois
(bridging `IntermediateField.isAbelianGalois_iSup` from `TauCeti`). -/
theorem isAbelianGalois_sSup (S : Set (IntermediateField F E))
    (hS : ∀ K ∈ S, IsAbelianGalois F K) : IsAbelianGalois F ↥(sSup S) := by
  have : ∀ K : S, IsAbelianGalois F K.val := fun K ↦ hS K.val K.property
  rw [sSup_eq_iSup']
  infer_instance

/-- If every `K i` is finite Galois over `F` of degree `Module.finrank F (K i) ≤ d`, then
`Gal(↥(⨆ i, K i)/F)` has bounded exponent `d.factorial`. -/
theorem hasBoundedExponent_galoisGroup_iSup_of_finrank_le {ι : Type*}
    (K : ι → IntermediateField F E) [∀ i, IsGalois F (K i)] [∀ i, FiniteDimensional F (K i)]
    {d : ℕ} (hdeg : ∀ i, Module.finrank F (K i) ≤ d) :
    Monoid.HasBoundedExponent Gal(↥(⨆ i, K i)/F) d.factorial := by
  have hfactor : ∀ i, Monoid.HasBoundedExponent Gal(K i/F) d := fun i ↦
    Monoid.hasBoundedExponent_of_finite_of_card_le
      ((IsGalois.card_aut_eq_finrank F (K i)).le.trans (hdeg i))
  exact (Monoid.hasBoundedExponent_pi_factorial hfactor).of_injective
    (restrictNormalHomiSupPi K) (restrictNormalHomiSupPi_injective K)

/-- If `L ≤ M` are normal intermediate fields over `F` and `Gal(M/F)` has bounded exponent `e`,
then `Gal(L/F)` has bounded exponent `e`. -/
theorem hasBoundedExponent_galoisGroup_of_le {L M : IntermediateField F E} [Normal F L] [Normal F M]
    (hLM : L ≤ M) {e : ℕ} (he : Monoid.HasBoundedExponent Gal(M/F) e) :
    Monoid.HasBoundedExponent Gal(L/F) e :=
  he.of_surjective (inclusion hLM).restrictNormalHom (inclusion hLM).restrictNormalHom_surjective

end SupremaRestriction

section BoundedComposita
variable (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω]

/-- The **bounded-degree compositum** `k^{(d)}` of all finite-dimensional intermediate fields of
`Ω / k` of degree at most `d`. -/
@[expose] def boundedDegreeCompositum (d : ℕ) : IntermediateField k Ω :=
  sSup {E : IntermediateField k Ω | FiniteDimensional k E ∧ Module.finrank k E ≤ d}

/-- Definitional unfolding of `IntermediateField.boundedDegreeCompositum`. -/
theorem boundedDegreeCompositum_def (d : ℕ) :
    boundedDegreeCompositum k Ω d =
      sSup {E : IntermediateField k Ω | FiniteDimensional k E ∧ Module.finrank k E ≤ d} := rfl

/-- The **bounded abelian compositum** `k_ab^{(d)}` of all finite-dimensional abelian Galois
intermediate fields of `Ω / k` of degree at most `d`. -/
@[expose] def boundedAbelianCompositum (d : ℕ) : IntermediateField k Ω :=
  sSup {E : IntermediateField k Ω |
    IsAbelianGalois k E ∧ FiniteDimensional k E ∧ Module.finrank k E ≤ d}

/-- Definitional unfolding of `IntermediateField.boundedAbelianCompositum`. -/
theorem boundedAbelianCompositum_def (d : ℕ) :
    boundedAbelianCompositum k Ω d =
      sSup {E : IntermediateField k Ω |
        IsAbelianGalois k E ∧ FiniteDimensional k E ∧ Module.finrank k E ≤ d} := rfl

variable {k Ω}

/-- Every finite-dimensional intermediate field `E` of degree `≤ d` lies in
`boundedDegreeCompositum k Ω d`. -/
theorem le_boundedDegreeCompositum (E : IntermediateField k Ω) [FiniteDimensional k E] {d : ℕ}
    (h : Module.finrank k E ≤ d) : E ≤ boundedDegreeCompositum k Ω d :=
  le_sSup ⟨‹FiniteDimensional k E›, h⟩

/-- Every finite-dimensional abelian Galois intermediate field `E` of degree `≤ d` lies in
`boundedAbelianCompositum k Ω d`. -/
theorem le_boundedAbelianCompositum (E : IntermediateField k Ω) [IsAbelianGalois k E]
    [FiniteDimensional k E] {d : ℕ} (h : Module.finrank k E ≤ d) :
    E ≤ boundedAbelianCompositum k Ω d :=
  le_sSup ⟨‹IsAbelianGalois k E›, ‹FiniteDimensional k E›, h⟩

/-- `boundedAbelianCompositum k Ω d` is an abelian Galois extension of `k`. -/
instance isAbelianGalois_boundedAbelianCompositum (d : ℕ) :
    IsAbelianGalois k (boundedAbelianCompositum k Ω d) :=
  isAbelianGalois_sSup _ fun _ ⟨hab, _, _⟩ ↦ hab

/-- Bridging to `TauCeti.maximalAbelianExtension`: `boundedAbelianCompositum k Ω d` lies in
`TauCeti.maximalAbelianExtension k Ω`. -/
theorem boundedAbelianCompositum_le_maximalAbelianExtension (d : ℕ) :
    boundedAbelianCompositum k Ω d ≤ TauCeti.maximalAbelianExtension k Ω :=
  le_maximalAbelianExtension (boundedAbelianCompositum k Ω d)

/-- `boundedAbelianCompositum k Ω d` lies in `boundedDegreeCompositum k Ω d`. -/
theorem boundedAbelianCompositum_le_boundedDegreeCompositum (d : ℕ) :
    boundedAbelianCompositum k Ω d ≤ boundedDegreeCompositum k Ω d :=
  sSup_le_sSup fun _ ⟨_, hfin, hdeg⟩ ↦ ⟨hfin, hdeg⟩

/-- Any intermediate field `F ≤ boundedAbelianCompositum k Ω d` is abelian Galois over `k`. -/
theorem isAbelianGalois_of_le_boundedAbelianCompositum {d : ℕ} {F : IntermediateField k Ω}
    (hF : F ≤ boundedAbelianCompositum k Ω d) : IsAbelianGalois k F :=
  IsAbelianGalois.of_algHom (inclusion hF)

/-- For every `d : ℕ`, `Gal(boundedAbelianCompositum k Ω d / k)` has bounded exponent
`d.factorial`. -/
theorem hasBoundedExponent_galoisGroup_boundedAbelianCompositum (d : ℕ) :
    Monoid.HasBoundedExponent Gal(boundedAbelianCompositum k Ω d/k) d.factorial := by
  let S : Set (IntermediateField k Ω) :=
    {E : IntermediateField k Ω |
      IsAbelianGalois k E ∧ FiniteDimensional k E ∧ Module.finrank k E ≤ d}
  have : ∀ E : S, IsGalois k E.val := fun E ↦ E.property.1.toIsGalois
  have : ∀ E : S, FiniteDimensional k E.val := fun E ↦ E.property.2.1
  have hdeg : ∀ E : S, Module.finrank k E.val ≤ d := fun E ↦ E.property.2.2
  have heq : boundedAbelianCompositum k Ω d = ⨆ E : S, E.val := sSup_eq_iSup' S
  exact (Monoid.HasBoundedExponent.congr (IntermediateField.equivOfEq heq).autCongr).mpr
    (hasBoundedExponent_galoisGroup_iSup_of_finrank_le (fun E : S ↦ E.val) hdeg)

/-- For any `F ≤ boundedAbelianCompositum k Ω d`, `Gal(F/k)` has bounded exponent `d.factorial`. -/
theorem hasBoundedExponent_galoisGroup_of_le_boundedAbelianCompositum {d : ℕ}
    {F : IntermediateField k Ω} (hF : F ≤ boundedAbelianCompositum k Ω d) :
    Monoid.HasBoundedExponent Gal(F/k) d.factorial := by
  have : IsAbelianGalois k F := isAbelianGalois_of_le_boundedAbelianCompositum hF
  exact hasBoundedExponent_galoisGroup_of_le hF
    (hasBoundedExponent_galoisGroup_boundedAbelianCompositum d)

end BoundedComposita

section CheccoliZannier
variable {k L Ω : Type*} [Field k] [Field L] [Field Ω] [Algebra k Ω] [Algebra L Ω]

/-- Every Galois intermediate field `F` of `Ω / k` equals the supremum of its finite-dimensional
Galois intermediate subfields. -/
theorem eq_sSup_le_and_finiteDimensional_and_isGalois (F : IntermediateField k Ω) [IsGalois k F] :
    F = sSup {E : IntermediateField k Ω | E ≤ F ∧ FiniteDimensional k E ∧ IsGalois k E} := by
  refine le_antisymm (fun x hx ↦ ?_) (sSup_le fun _ hE ↦ hE.1)
  let xF : F := ⟨x, hx⟩
  let E₀ : IntermediateField k F :=
    (FiniteGaloisIntermediateField.adjoin k ({xF} : Set F)).toIntermediateField
  let E : IntermediateField k Ω := E₀.map F.val
  have eE : E₀ ≃ₐ[k] E := E₀.equivMap F.val
  have hE_mem : E ∈ {E : IntermediateField k Ω | E ≤ F ∧ FiniteDimensional k E ∧ IsGalois k E} :=
    ⟨by rintro _ ⟨z, -, rfl⟩; exact z.property, eE.toLinearEquiv.finiteDimensional,
      eE.transfer_galois.mp inferInstance⟩
  exact le_sSup hE_mem ⟨xF, FiniteGaloisIntermediateField.subset_adjoin k {xF} rfl, rfl⟩

/-- **The Checcoli–Zannier theorem**: every (possibly infinite) abelian Galois intermediate field
`F` of `Ω / L` whose Galois group `Gal(F/L)` has bounded exponent `e` satisfies
`F ≤ boundedAbelianCompositum L Ω e`. -/
theorem le_boundedAbelianCompositum_of_isAbelianGalois_of_hasBoundedExponent
    (F : IntermediateField L Ω) [IsAbelianGalois L F] {e : ℕ}
    (he : Monoid.HasBoundedExponent Gal(F/L) e) : F ≤ boundedAbelianCompositum L Ω e := by
  rw [eq_sSup_le_and_finiteDimensional_and_isGalois F]
  refine sSup_le fun F' ⟨hF'_le, hF'_fin, hF'_gal⟩ ↦ ?_
  have : FiniteDimensional L F' := hF'_fin
  have : IsGalois L F' := hF'_gal
  have : IsAbelianGalois L F' := IsAbelianGalois.of_algHom (inclusion hF'_le)
  obtain ⟨ι, _, H, _, _, hH_idx, hH_inf⟩ :=
    Group.exists_cyclic_iInf_eq_bot_of_isMulCommutative_of_hasBoundedExponent
      (hasBoundedExponent_galoisGroup_of_le hF'_le he)
  have hfix : (⨆ i, fixedField (H i)).fixingSubgroup = ⊥ := by
    rw [← le_bot_iff, ← hH_inf]
    exact le_iInf fun i ↦ by
      simpa [fixingSubgroup_fixedField] using
        fixingSubgroup_le (le_iSup (fun j ↦ fixedField (H j)) i)
  have htop : (⨆ i, fixedField (H i)) = (⊤ : IntermediateField L F') := by
    rw [← IsGalois.fixedField_fixingSubgroup (⨆ i, fixedField (H i)), hfix, fixedField_bot]
  let B : IntermediateField L F' :=
    { (boundedAbelianCompositum L Ω e).toSubfield.comap F'.val.toRingHom with
      algebraMap_mem' := fun _ ↦ by simp }
  have hleB : (⊤ : IntermediateField L F') ≤ B := by
    rw [← htop]
    refine iSup_le fun i ↦ ?_
    let E_i : IntermediateField L Ω := (fixedField (H i)).map F'.val
    let equiv_i : fixedField (H i) ≃ₐ[L] E_i := (fixedField (H i)).equivMap F'.val
    have : IsAbelianGalois L E_i := IsAbelianGalois.of_algHom equiv_i.symm.toAlgHom
    have : FiniteDimensional L E_i := equiv_i.toLinearEquiv.finiteDimensional
    have hdeg_i : Module.finrank L E_i ≤ e := by
      rw [← equiv_i.toLinearEquiv.finrank_eq, finrank_eq_fixingSubgroup_index,
        fixingSubgroup_fixedField]
      exact hH_idx i
    intro y hy
    exact le_boundedAbelianCompositum E_i hdeg_i ⟨y, hy, rfl⟩
  intro x hx
  exact hleB (mem_top : (⟨x, hx⟩ : F') ∈ (⊤ : IntermediateField L F'))

/-- **Characterization of subfields of `boundedAbelianCompositum` inside
`TauCeti.maximalAbelianExtension`**: `F ≤ TauCeti.maximalAbelianExtension L Ω` with `Gal(F/L)` of
finite exponent holds iff `∃ d, 1 ≤ d ∧ F ≤ boundedAbelianCompositum L Ω d`. -/
theorem exists_le_boundedAbelianCompositum_iff (F : IntermediateField L Ω) :
    (F ≤ TauCeti.maximalAbelianExtension L Ω ∧ ∃ e : ℕ, Monoid.HasBoundedExponent Gal(F/L) e) ↔
      ∃ d : ℕ, 1 ≤ d ∧ F ≤ boundedAbelianCompositum L Ω d := by
  refine ⟨fun ⟨hF, e, he⟩ ↦ ?_, fun ⟨d, _, hF⟩ ↦ ?_⟩
  · have : IsAbelianGalois L F := TauCeti.le_maximalAbelianExtension_iff.mp hF
    exact ⟨e, he.one_le, le_boundedAbelianCompositum_of_isAbelianGalois_of_hasBoundedExponent F he⟩
  · exact ⟨hF.trans (boundedAbelianCompositum_le_maximalAbelianExtension d),
      d.factorial, hasBoundedExponent_galoisGroup_of_le_boundedAbelianCompositum hF⟩

end CheccoliZannier
end IntermediateField

/-! ### 4. Finite Fields and Cyclotomic Torsion Specializations -/

namespace FiniteField

/-- Every (possibly infinite) Galois extension `F / k` of a finite field `k` is abelian Galois. -/
theorem isAbelianGalois (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [IsGalois k F] : IsAbelianGalois k F := by
  have : IsMulCommutative Gal(F/k) := .of_comm fun σ τ ↦ AlgEquiv.ext fun x ↦ by
    let L := FiniteGaloisIntermediateField.adjoin k ({x} : Set F)
    have : Finite L := Module.finite_of_finite k
    have : IsAbelianGalois k L := IsAbelianGalois.of_isCyclic k L
    let φ : Gal(F/k) →* Gal(L/k) := AlgEquiv.restrictNormalHom L.toIntermediateField
    have hcomm : φ (σ * τ) = φ (τ * σ) := by rw [map_mul, map_mul, mul_comm']
    let xL : L := ⟨x, FiniteGaloisIntermediateField.subset_adjoin k {x} rfl⟩
    have hστ := (AlgEquiv.restrictNormal_commutes (σ * τ) L.toIntermediateField xL).symm
    have hτσ := (AlgEquiv.restrictNormal_commutes (τ * σ) L.toIntermediateField xL).symm
    exact hστ.trans ((congr_arg Subtype.val (AlgEquiv.congr_fun hcomm xL)).trans hτσ.symm)
  exact {}

end FiniteField

namespace IntermediateField

section CyclotomicTorsion
variable (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω]

/-- The **`n`-torsion field `k(μ_n)`** of `𝔾_m` over `k` inside `Ω`, generated by
`{ζ : Ω | ζ ^ n = 1}`. -/
@[expose] def rootsOfUnityField (n : ℕ) : IntermediateField k Ω :=
  IntermediateField.adjoin k {ζ : Ω | ζ ^ n = 1}

/-- Definitional unfolding of `IntermediateField.rootsOfUnityField`. -/
theorem rootsOfUnityField_def (n : ℕ) :
    rootsOfUnityField k Ω n = IntermediateField.adjoin k {ζ : Ω | ζ ^ n = 1} := rfl

/-- The **multiplicative torsion field `k(μ_∞)`** over `k` inside `Ω`, defined as the compositum
`⨆ n : {n : ℕ // 0 < n}, rootsOfUnityField k Ω n.1`. -/
@[expose] def multiplicativeTorsionField : IntermediateField k Ω :=
  ⨆ n : {n : ℕ // 0 < n}, rootsOfUnityField k Ω n.val

/-- Definitional unfolding of `IntermediateField.multiplicativeTorsionField`. -/
theorem multiplicativeTorsionField_def :
    multiplicativeTorsionField k Ω = ⨆ n : {n : ℕ // 0 < n}, rootsOfUnityField k Ω n.val := rfl

/-- For `0 < n`, `rootsOfUnityField k Ω n` is a cyclotomic extension of `k`. -/
theorem isCyclotomicExtension_rootsOfUnityField {n : ℕ} (hn : 0 < n) :
    IsCyclotomicExtension
      {m : ℕ | m ∣ n ∧ m ≠ 0 ∧ ∃ r : Ω, IsPrimitiveRoot r m} k (rootsOfUnityField k Ω n) := by
  let S : Set ℕ := {m : ℕ | m ∣ n ∧ m ≠ 0 ∧ ∃ r : Ω, IsPrimitiveRoot r m}
  have hS : ∀ m ∈ S, m ≠ 0 → ∃ r : Ω, IsPrimitiveRoot r m := fun _ hm _ ↦ hm.2.2
  have hcyc := IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot S k Ω hS
  have hset : {ζ : Ω | ζ ^ n = 1} = {b : Ω | ∃ m ∈ S, m ≠ 0 ∧ b ^ m = 1} := by
    ext ζ
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hζ ↦ ?_, ?_⟩
    · have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hζ⟩
      have hm0 : orderOf ζ ≠ 0 := (orderOf_pos_iff.mpr hfin).ne'
      exact ⟨orderOf ζ, ⟨orderOf_dvd_of_pow_eq_one hζ, hm0, ζ, IsPrimitiveRoot.orderOf ζ⟩,
        hm0, pow_orderOf_eq_one ζ⟩
    · rintro ⟨_, ⟨⟨c, rfl⟩, -, -⟩, -, hζm⟩
      rw [pow_mul, hζm, one_pow]
  have heq : IntermediateField.adjoin k {b : Ω | ∃ m ∈ S, m ≠ 0 ∧ b ^ m = 1} =
      rootsOfUnityField k Ω n := by rw [rootsOfUnityField, hset]
  exact IsCyclotomicExtension.equiv S k _ (IntermediateField.equivOfEq heq)

/-- For `0 < n`, `rootsOfUnityField k Ω n` is finite-dimensional over `k`. -/
theorem finiteDimensional_rootsOfUnityField {n : ℕ} (hn : 0 < n) :
    FiniteDimensional k (rootsOfUnityField k Ω n) := by
  let S : Set ℕ := {m : ℕ | m ∣ n ∧ m ≠ 0 ∧ ∃ r : Ω, IsPrimitiveRoot r m}
  have hS_fin : S.Finite := (Set.finite_le_nat n).subset fun _ hm ↦ Nat.le_of_dvd hn hm.1
  have : Finite S := hS_fin.to_subtype
  have : IsCyclotomicExtension S k (rootsOfUnityField k Ω n) :=
    isCyclotomicExtension_rootsOfUnityField k Ω hn
  exact IsCyclotomicExtension.finiteDimensional S k (rootsOfUnityField k Ω n)

/-- For `0 < n`, `rootsOfUnityField k Ω n` is an abelian Galois extension of `k`. -/
theorem isAbelianGalois_rootsOfUnityField {n : ℕ} (hn : 0 < n) :
    IsAbelianGalois k (rootsOfUnityField k Ω n) := by
  let S : Set ℕ := {m : ℕ | m ∣ n ∧ m ≠ 0 ∧ ∃ r : Ω, IsPrimitiveRoot r m}
  have : IsCyclotomicExtension S k (rootsOfUnityField k Ω n) :=
    isCyclotomicExtension_rootsOfUnityField k Ω hn
  exact IsCyclotomicExtension.isAbelianGalois S k (rootsOfUnityField k Ω n)

/-- `multiplicativeTorsionField k Ω` is an abelian Galois extension of `k`. -/
instance isAbelianGalois_multiplicativeTorsionField :
    IsAbelianGalois k (multiplicativeTorsionField k Ω) := by
  have : ∀ n : {n : ℕ // 0 < n}, IsAbelianGalois k (rootsOfUnityField k Ω n.val) :=
    fun n ↦ isAbelianGalois_rootsOfUnityField k Ω n.property
  rw [multiplicativeTorsionField]
  infer_instance

variable {k Ω} in
/-- Every intermediate field `F ≤ multiplicativeTorsionField k Ω` whose Galois group `Gal(F/k)` has
bounded exponent `e` satisfies `F ≤ boundedAbelianCompositum k Ω e`. -/
theorem le_boundedAbelianCompositum_of_le_multiplicativeTorsionField {F : IntermediateField k Ω}
    (hF : F ≤ multiplicativeTorsionField k Ω) {e : ℕ}
    (he : Monoid.HasBoundedExponent Gal(F/k) e) : F ≤ boundedAbelianCompositum k Ω e := by
  have : IsAbelianGalois k F := IsAbelianGalois.of_algHom (inclusion hF)
  exact le_boundedAbelianCompositum_of_isAbelianGalois_of_hasBoundedExponent F he

end CyclotomicTorsion
end IntermediateField

end
