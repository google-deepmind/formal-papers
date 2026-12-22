module

public import PaperLib.NumberTheory.Multiquadratic.Signature
public import Mathlib.Algebra.MonoidAlgebra.Defs

import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.NumberField.Units.Basic
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Brauer–Kuroda Identities and the Herglotz–Kuroda Subfield Unit Subgroup

For an elementary abelian $2$-extension $L / K$ of degree $2^n$ ($n \ge 1$), index-$2$ subgroups
of $\mathrm{Gal}(L / K)$ yield the Brauer–Kuroda group-ring, trace, and norm relations across
`TauCeti.Multiquadratic.quadraticSubfields`. For multiquadratic $K / \mathbb{Q}$, we define
`subfieldUnitHom`, `subfieldUnitSubgroup` ($E_{\mathrm{sub}}(K)$), `unitIndex` ($Q(K)$), and
`fullUnitIndex` ($Q_{\mathrm{full}}(K)$), prove isomorphism invariance, low-degree evaluations,
the second-isomorphism relation, and the Brauer–Kuroda unit-power theorem
$u^{2^{n - 1}} \in E_{\mathrm{sub}}(K)$.

## Main declarations

- `TauCeti.Multiquadratic.card_subgroup_index_eq_two_and_mem_one`,
  `TauCeti.Multiquadratic.card_subgroup_index_eq_two_and_mem_of_ne_one`,
  `TauCeti.Multiquadratic.sum_subgroup_index_eq_two_monoidAlgebra`,
  `TauCeti.Multiquadratic.sum_trace_quadraticSubfields`,
  `TauCeti.Multiquadratic.prod_norm_quadraticSubfields`: hyperplane incidence counts and the
  Brauer–Kuroda group-ring, trace, and norm identities across `quadraticSubfields K L`.
- `TauCeti.Multiquadratic.subfieldUnitHom`, `TauCeti.Multiquadratic.subfieldUnitSubgroup`,
  `TauCeti.Multiquadratic.unitIndex`, `TauCeti.Multiquadratic.fullUnitIndex`,
  `TauCeti.Multiquadratic.unitIndex_congr`, `TauCeti.Multiquadratic.fullUnitIndex_congr`,
  `TauCeti.Multiquadratic.fullUnitIndex_eq_unitIndex_mul_relIndex`,
  `TauCeti.Multiquadratic.fullUnitIndex_eq_unitIndex_of_isTotallyReal`,
  `TauCeti.Multiquadratic.pow_mem_subfieldUnitSubgroup`: subfield unit subgroup
  $E_{\mathrm{sub}}(K)$, Herglotz–Kuroda indices $Q(K)$, $Q_{\mathrm{full}}(K)$, and unit squares.
-/

public section

open IntermediateField Module NumberField NumberField.Units
open scoped NumberField

namespace TauCeti.Multiquadratic

/-! ### 1. Brauer–Kuroda group-ring, trace, and norm identities -/

section BrauerKuroda

/-- In a finite group $G$ of exponent dividing $2$, the identity element $1 \in G$ belongs to all
$|G| - 1$ subgroups of index $2$. -/
theorem card_subgroup_index_eq_two_and_mem_one {G : Type*} [Group G] [Finite G]
    (hexp : Monoid.exponent G ∣ 2) :
    Nat.card {H : Subgroup G // H.index = 2 ∧ (1 : G) ∈ H} = Nat.card G - 1 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun H : Subgroup G ↦ and_iff_left (one_mem H)),
    card_subgroup_index_eq_two hexp]

/-- **Hyperplane incidence in elementary abelian $2$-groups.** Every non-identity element $g \neq 1$
of a finite group $G$ of exponent dividing $2$ lies in $|G| / 2 - 1$ subgroups of index $2$. -/
theorem card_subgroup_index_eq_two_and_mem_of_ne_one {G : Type*} [Group G] [Finite G]
    (hexp : Monoid.exponent G ∣ 2) {g : G} (hg : g ≠ 1) :
    Nat.card {H : Subgroup G // H.index = 2 ∧ g ∈ H} = Nat.card G / 2 - 1 := by
  have hord : Nat.card (Subgroup.zpowers g) = 2 := Nat.card_zpowers g ▸
    orderOf_eq_prime (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp g) hg
  have hNidx : (Subgroup.zpowers g).index = Nat.card G / 2 := by
    have hmul := Subgroup.index_mul_card (Subgroup.zpowers g); rw [hord] at hmul; omega
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun H : Subgroup G ↦
      and_comm.trans (and_congr_left' Subgroup.zpowers_le.symm)),
    card_subgroup_le_and_index_eq_two hexp (Subgroup.zpowers g), hNidx]

private lemma card_filter_mem_subgroup_index_two {G : Type*} [Group G]
    [Fintype {H : Subgroup G // H.index = 2}] [∀ H : Subgroup G, DecidablePred (· ∈ H)] (g : G) :
    (Finset.univ.filter (fun H : {H : Subgroup G // H.index = 2} ↦ g ∈ H.val)).card =
      Nat.card {H : Subgroup G // H.index = 2 ∧ g ∈ H} := by
  let eSub : {H : {H : Subgroup G // H.index = 2} //
      H ∈ Finset.univ.filter (fun H : {H : Subgroup G // H.index = 2} ↦ g ∈ H.val)} ≃
      {H : Subgroup G // H.index = 2 ∧ g ∈ H} :=
    { toFun := fun ⟨⟨H, hH⟩, hmem⟩ ↦ ⟨H, hH, (Finset.mem_filter.mp hmem).2⟩
      invFun := fun ⟨H, hH, hgH⟩ ↦ ⟨⟨H, hH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgH⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr eSub]

/-- **Brauer–Kuroda integral group-ring identity.** In the integral group ring $\mathbb{Z}[G]$ of a
finite group $G$ of exponent dividing $2$ and order $|G| = 2^n$ ($n \ge 1$), summing the subgroup
sums $\sum_{h \in H} h$ over all subgroups $H \le G$ of index $2$ yields
$2^{n - 1} \cdot 1_G + (2^{n - 1} - 1) \sum_{g \in G} g$. -/
theorem sum_subgroup_index_eq_two_monoidAlgebra {G : Type*} [Group G] [Fintype G]
    [Fintype {H : Subgroup G // H.index = 2}] [∀ H : Subgroup G, DecidablePred (· ∈ H)]
    (hexp : Monoid.exponent G ∣ 2) {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card G = 2 ^ n) :
    (∑ H : {H : Subgroup G // H.index = 2},
      ∑ h ∈ Finset.univ.filter (· ∈ H.val), MonoidAlgebra.single h (1 : ℤ)) =
      MonoidAlgebra.single (1 : G) ((2 ^ (n - 1) : ℕ) : ℤ) +
        ((2 ^ (n - 1) - 1 : ℕ) : ℤ) • ∑ g : G, MonoidAlgebra.single g (1 : ℤ) := by
  classical
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g ↦ ?_)
  let evalg : MonoidAlgebra ℤ G →+ ℤ := (FunLike.evalLinearMap ℤ (G →₀ ℤ) g).toAddMonoidHom.comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hevalg : ∀ x : MonoidAlgebra ℤ G, x.coeff g = evalg x := fun _ ↦ rfl
  rw [hevalg, hevalg]
  have hcardG : Nat.card G = 2 ^ n := by rw [Nat.card_eq_fintype_card, hcard]
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hlhs : evalg (∑ H : {H : Subgroup G // H.index = 2},
      ∑ h ∈ Finset.univ.filter (· ∈ H.val), MonoidAlgebra.single h (1 : ℤ)) =
      (Nat.card {H : Subgroup G // H.index = 2 ∧ g ∈ H} : ℤ) := by
    simp only [map_sum, evalg, AddMonoidHom.coe_comp, Function.comp_apply,
      AddEquiv.coe_toAddMonoidHom, LinearMap.toAddMonoidHom_coe, FunLike.evalLinearMap_apply,
      MonoidAlgebra.coeffAddEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sum_boole, card_filter_mem_subgroup_index_two]
  have hrhs : evalg (MonoidAlgebra.single (1 : G) ((2 ^ (n - 1) : ℕ) : ℤ) +
      ((2 ^ (n - 1) - 1 : ℕ) : ℤ) • ∑ x : G, MonoidAlgebra.single x (1 : ℤ)) =
      (if g = 1 then ((2 ^ (n - 1) : ℕ) : ℤ) else 0) + ((2 ^ (n - 1) - 1 : ℕ) : ℤ) := by
    simp only [map_add, map_zsmul, map_sum, evalg, AddMonoidHom.coe_comp, Function.comp_apply,
      AddEquiv.coe_toAddMonoidHom, LinearMap.toAddMonoidHom_coe, FunLike.evalLinearMap_apply,
      MonoidAlgebra.coeffAddEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_eq_mul, mul_one]
  rw [hlhs, hrhs]; by_cases hg1 : g = 1
  · subst hg1; rw [card_subgroup_index_eq_two_and_mem_one hexp, hcardG, ite_eq_left rfl]
    have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by omega); omega
  · rw [card_subgroup_index_eq_two_and_mem_of_ne_one hexp hg1, hcardG,
      ite_eq_right hg1, zero_add, show 2 ^ n / 2 = 2 ^ (n - 1) by omega]

private lemma prod_subgroup_index_eq_two {G M : Type*} [Group G] [Fintype G]
    [Fintype {H : Subgroup G // H.index = 2}] [∀ H : Subgroup G, DecidablePred (· ∈ H)]
    [CommMonoid M] (hexp : Monoid.exponent G ∣ 2) {n : ℕ} (hn : 1 ≤ n)
    (hcard : Nat.card G = 2 ^ n) (f : G → M) :
    (∏ H : {H : Subgroup G // H.index = 2}, ∏ g ∈ Finset.univ.filter (· ∈ H.val), f g) =
      f 1 ^ (2 ^ (n - 1)) * (∏ g : G, f g) ^ (2 ^ (n - 1) - 1) := by
  classical
  simp_rw [Finset.prod_filter]; rw [Finset.prod_comm]
  have hfactor : ∀ g : G, (∏ H : {H : Subgroup G // H.index = 2}, if g ∈ H.val then f g else 1) =
      f g ^ Nat.card {H : Subgroup G // H.index = 2 ∧ g ∈ H} := fun g ↦ by
    rw [← Finset.prod_filter, Finset.prod_const, card_filter_mem_subgroup_index_two]
  simp_rw [hfactor]
  rw [← Finset.prod_pow Finset.univ (2 ^ (n - 1) - 1),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : G)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : G)), ← mul_assoc]
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hge1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
  have h1 : Nat.card {H : Subgroup G // H.index = 2 ∧ (1 : G) ∈ H} =
      2 ^ (n - 1) + (2 ^ (n - 1) - 1) := by
    rw [card_subgroup_index_eq_two_and_mem_one hexp, hcard]; omega
  rw [h1, pow_add]; congr 1; refine Finset.prod_congr rfl fun g hg ↦ ?_
  rw [card_subgroup_index_eq_two_and_mem_of_ne_one hexp (Finset.ne_of_mem_erase hg), hcard,
    show 2 ^ n / 2 = 2 ^ (n - 1) by omega]

private noncomputable def quadraticSubfieldsEquivIndexTwo {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] :
    {F // F ∈ quadraticSubfields K L} ≃ {H : Subgroup (L ≃ₐ[K] L) // H.index = 2} :=
  (quadraticSubfieldsEquivSubtype K L).trans
    { toFun := fun ⟨F, hF⟩ ↦ ⟨F.fixingSubgroup, by
        rw [← IntermediateField.finrank_eq_fixingSubgroup_index, hF]⟩
      invFun := fun ⟨H, hH⟩ ↦ ⟨fixedField H, by
        rw [IntermediateField.finrank_eq_fixingSubgroup_index,
          IntermediateField.fixingSubgroup_fixedField, hH]⟩
      left_inv := fun ⟨F, _⟩ ↦ Subtype.ext (IsGalois.fixedField_fixingSubgroup F)
      right_inv := fun ⟨H, _⟩ ↦ Subtype.ext (IntermediateField.fixingSubgroup_fixedField H) }

private noncomputable def autEquivFilterFixingSubgroup {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [∀ H : Subgroup (L ≃ₐ[K] L), DecidablePred (· ∈ H)]
    (F : IntermediateField K L) :
    (L ≃ₐ[F] L) ≃ {g : L ≃ₐ[K] L // g ∈ Finset.univ.filter (· ∈ F.fixingSubgroup)} :=
  F.fixingSubgroupEquiv.symm.toEquiv.trans
    { toFun := fun ⟨g, hg⟩ ↦ ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩⟩
      invFun := fun ⟨g, hg⟩ ↦ ⟨g, (Finset.mem_filter.mp hg).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- **Brauer–Kuroda additive trace identity.** For a finite Galois extension $L / K$ whose Galois
group has exponent dividing $2$ and degree $[L : K] = 2^n$ ($n \ge 1$), every $x \in L$ satisfies
$2^{n - 1} x + (2^{n - 1} - 1) \mathrm{Tr}_{L/K}(x) = \sum_{F \in \mathcal{Q}(L/K)}
\mathrm{Tr}_{L/F}(x)$ in $L$. -/
theorem sum_trace_quadraticSubfields {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (hexp : Monoid.exponent (L ≃ₐ[K] L) ∣ 2)
    {n : ℕ} (hn : 1 ≤ n) (hdeg : finrank K L = 2 ^ n) (x : L) :
    (2 ^ (n - 1)) • x + (2 ^ (n - 1) - 1) • algebraMap K L (Algebra.trace K L x) =
      ∑ F ∈ quadraticSubfields K L, algebraMap F L (Algebra.trace F L x) := by
  classical
  let _ : Fintype {H : Subgroup (L ≃ₐ[K] L) // H.index = 2} := Fintype.ofFinite _
  have hcard : Nat.card (L ≃ₐ[K] L) = 2 ^ n := by rw [IsGalois.card_aut_eq_finrank, hdeg]
  have hadd := congrArg Multiplicative.toAdd <| prod_subgroup_index_eq_two (G := L ≃ₐ[K] L)
    (M := Multiplicative L) hexp hn hcard (fun σ ↦ Multiplicative.ofAdd (σ x))
  simp only [toAdd_mul, toAdd_pow, toAdd_prod, toAdd_ofAdd, AlgEquiv.one_apply] at hadd
  rw [trace_eq_sum_automorphisms x, ← Finset.sum_coe_sort (quadraticSubfields K L)]
  refine hadd.symm.trans (Fintype.sum_equiv quadraticSubfieldsEquivIndexTwo _ _ fun F ↦ ?_).symm
  change _ = ∑ g ∈ Finset.univ.filter (· ∈ F.val.fixingSubgroup), g x
  rw [trace_eq_sum_automorphisms x,
    ← Finset.sum_coe_sort (Finset.univ.filter (· ∈ F.val.fixingSubgroup))]
  exact Fintype.sum_equiv (autEquivFilterFixingSubgroup F.val) _ _ fun σ ↦ by
    simp [autEquivFilterFixingSubgroup, IntermediateField.coe_fixingSubgroupEquiv_symm_apply]

/-- **Brauer–Kuroda multiplicative norm identity.** For a finite Galois extension $L / K$ of
exponent dividing $2$ and degree $2^n$ ($n \ge 1$), every $x \in L$ (including $0$) satisfies
$x^{2^{n - 1}} \cdot (N_{L/K}(x))^{2^{n - 1} - 1} = \prod_{F \in \mathcal{Q}(L/K)} N_{L/F}(x)$. -/
theorem prod_norm_quadraticSubfields {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (hexp : Monoid.exponent (L ≃ₐ[K] L) ∣ 2)
    {n : ℕ} (hn : 1 ≤ n) (hdeg : finrank K L = 2 ^ n) (x : L) :
    x ^ (2 ^ (n - 1)) * (algebraMap K L (Algebra.norm K x)) ^ (2 ^ (n - 1) - 1) =
      ∏ F ∈ quadraticSubfields K L, algebraMap F L (Algebra.norm F x) := by
  classical
  let _ : Fintype {H : Subgroup (L ≃ₐ[K] L) // H.index = 2} := Fintype.ofFinite _
  have hcard : Nat.card (L ≃ₐ[K] L) = 2 ^ n := by rw [IsGalois.card_aut_eq_finrank, hdeg]
  have hid := prod_subgroup_index_eq_two (G := L ≃ₐ[K] L) (M := L) hexp hn hcard (fun σ ↦ σ x)
  rw [AlgEquiv.one_apply] at hid
  rw [Algebra.norm_eq_prod_automorphisms K x, ← Finset.prod_coe_sort (quadraticSubfields K L)]
  refine hid.symm.trans (Fintype.prod_equiv quadraticSubfieldsEquivIndexTwo _ _ fun F ↦ ?_).symm
  change _ = ∏ g ∈ Finset.univ.filter (· ∈ F.val.fixingSubgroup), g x
  rw [Algebra.norm_eq_prod_automorphisms F.val x,
    ← Finset.prod_coe_sort (Finset.univ.filter (· ∈ F.val.fixingSubgroup))]
  exact Fintype.prod_equiv (autEquivFilterFixingSubgroup F.val) _ _ fun σ ↦ by
    simp [autEquivFilterFixingSubgroup, IntermediateField.coe_fixingSubgroupEquiv_symm_apply]

end BrauerKuroda

/-! ### 2. Subfield unit subgroup and Herglotz–Kuroda unit indices -/

section SubfieldUnitSubgroup

/-- Canonical embedding $\mathcal{O}_F^\times \hookrightarrow \mathcal{O}_L^\times$. -/
@[expose] noncomputable def subfieldUnitHom {K L : Type*} [Field K] [Field L] [Algebra K L]
    (F : IntermediateField K L) : (𝓞 F)ˣ →* (𝓞 L)ˣ :=
  Units.map (RingOfIntegers.mapRingHom F.val.toRingHom).toMonoidHom

/-- Definitional expansion of `subfieldUnitHom`. -/
theorem subfieldUnitHom_def {K L : Type*} [Field K] [Field L] [Algebra K L]
    (F : IntermediateField K L) :
    subfieldUnitHom F = Units.map (RingOfIntegers.mapRingHom F.val.toRingHom).toMonoidHom := rfl

/-- Coercing the embedded subfield unit `subfieldUnitHom F u` to $L$ equals `F.val (u : F)`. -/
@[simp, grind =] theorem coe_subfieldUnitHom {K L : Type*} [Field K] [Field L] [Algebra K L]
    (F : IntermediateField K L) (u : (𝓞 F)ˣ) :
    ((subfieldUnitHom F u : (𝓞 L)ˣ) : L) = F.val (u : F) := rfl

/-- The canonical unit embedding `subfieldUnitHom F : (𝓞 F)ˣ →* (𝓞 L)ˣ` is injective. -/
theorem subfieldUnitHom_injective {K L : Type*} [Field K] [Field L] [Algebra K L]
    (F : IntermediateField K L) : Function.Injective (subfieldUnitHom F) := fun _ _ huv ↦
  NumberField.Units.coe_injective F <| F.val.injective <| by
    simpa using congrArg (fun w : (𝓞 L)ˣ ↦ (w : L)) huv

/-- The subfield unit subgroup $E_{\mathrm{sub}}(K) \le \mathcal{O}_K^\times$ generated by
$\mathcal{O}_F^\times$ over all $F \in \mathrm{quadraticSubfields}(\mathbb{Q}, K)$. -/
@[expose] noncomputable def subfieldUnitSubgroup (K : Type*) [Field K] [NumberField K]
    [IsGalois ℚ K] : Subgroup (𝓞 K)ˣ :=
  ⨆ F ∈ quadraticSubfields ℚ K, (subfieldUnitHom F).range

/-- Definitional expansion of `subfieldUnitSubgroup`. -/
theorem subfieldUnitSubgroup_def (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] :
    subfieldUnitSubgroup K = ⨆ F ∈ quadraticSubfields ℚ K, (subfieldUnitHom F).range := rfl

/-- Units of quadratic subfields map into `subfieldUnitSubgroup K`. -/
theorem subfieldUnitHom_mem_subfieldUnitSubgroup {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] {F : IntermediateField ℚ K} (hF : F ∈ quadraticSubfields ℚ K) (u : (𝓞 F)ˣ) :
    subfieldUnitHom F u ∈ subfieldUnitSubgroup K :=
  subfieldUnitSubgroup_def K ▸ Subgroup.mem_iSup_of_mem F (Subgroup.mem_iSup_of_mem hF ⟨u, rfl⟩)

/-- **The Herglotz–Kuroda unit index** $Q(K) = [\mathcal{O}_K^\times : E_{\mathrm{sub}}(K) \cdot
\mu(K)] \in \mathbb{N}$ of a Galois number field $K / \mathbb{Q}$. -/
@[expose] noncomputable def unitIndex (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] : ℕ :=
  (subfieldUnitSubgroup K ⊔ NumberField.Units.torsion K).index

/-- Definitional expansion of `unitIndex`. -/
theorem unitIndex_def (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] :
    unitIndex K = (subfieldUnitSubgroup K ⊔ NumberField.Units.torsion K).index := rfl

/-- **The unsaturated subfield unit index** $Q_{\mathrm{full}}(K) = [\mathcal{O}_K^\times :
E_{\mathrm{sub}}(K)] \in \mathbb{N}$ of a Galois number field $K / \mathbb{Q}$. -/
@[expose] noncomputable def fullUnitIndex (K : Type*) [Field K] [NumberField K]
    [IsGalois ℚ K] : ℕ := (subfieldUnitSubgroup K).index

/-- Definitional expansion of `fullUnitIndex`. -/
theorem fullUnitIndex_def (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] :
    fullUnitIndex K = (subfieldUnitSubgroup K).index := rfl

/-- When $[K : \mathbb{Q}] = 1$, there are no quadratic subfields, so `subfieldUnitSubgroup K` is
trivial. -/
@[simp] theorem subfieldUnitSubgroup_eq_bot_of_finrank_eq_one {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (hK : finrank ℚ K = 1) : subfieldUnitSubgroup K = ⊥ := by
  rw [subfieldUnitSubgroup_def, quadraticSubfields_eq_empty_of_finrank_eq_one hK]; simp

/-- When $[K : \mathbb{Q}] = 2$, $K$ is itself a quadratic subfield, so `subfieldUnitSubgroup K` is
all of $\mathcal{O}_K^\times$. -/
@[simp] theorem subfieldUnitSubgroup_eq_top_of_finrank_eq_two {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (hK : finrank ℚ K = 2) : subfieldUnitSubgroup K = ⊤ := by
  rw [eq_top_iff]; intro u _
  have htop_mem : (⊤ : IntermediateField ℚ K) ∈ quadraticSubfields ℚ K := by
    rw [mem_quadraticSubfields_iff, IntermediateField.finrank_top', hK]
  let uTop : (𝓞 (⊤ : IntermediateField ℚ K))ˣ :=
    Units.map (RingOfIntegers.mapRingHom IntermediateField.topEquiv.symm.toRingHom).toMonoidHom u
  exact (NumberField.Units.coe_injective K (by simp [subfieldUnitHom_def, uTop]) :
    subfieldUnitHom (⊤ : IntermediateField ℚ K) uTop = u) ▸
      subfieldUnitHom_mem_subfieldUnitSubgroup htop_mem uTop

/-- When $[K : \mathbb{Q}] = 1$, the Herglotz–Kuroda unit index equals $1$. -/
@[simp] theorem unitIndex_eq_one_of_finrank_eq_one {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K]
    (hK : finrank ℚ K = 1) : unitIndex K = 1 := by
  rw [unitIndex_def, subfieldUnitSubgroup_eq_bot_of_finrank_eq_one hK, bot_sup_eq,
    TauCeti.NumberField.Units.torsion_eq_top_iff_rank_eq_zero.mpr
      (NumberField.Units.rank_eq_zero_of_finrank_eq_one K hK), Subgroup.index_top]

/-- When $[K : \mathbb{Q}] = 1$, the unsaturated subfield unit index equals $2$. -/
@[simp] theorem fullUnitIndex_eq_two_of_finrank_eq_one {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K]
    (hK : finrank ℚ K = 1) : fullUnitIndex K = 2 := by
  rw [fullUnitIndex_def, subfieldUnitSubgroup_eq_bot_of_finrank_eq_one hK, Subgroup.index_bot,
    ← Subgroup.card_top, ← TauCeti.NumberField.Units.torsion_eq_top_iff_rank_eq_zero.mpr
      (NumberField.Units.rank_eq_zero_of_finrank_eq_one K hK)]
  exact NumberField.Units.torsionOrder_eq_two_of_odd_finrank (by rw [hK]; exact odd_one)

/-- When $[K : \mathbb{Q}] = 2$, the Herglotz–Kuroda unit index equals $1$. -/
@[simp] theorem unitIndex_eq_one_of_finrank_eq_two {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (hK : finrank ℚ K = 2) : unitIndex K = 1 := by
  rw [unitIndex_def, subfieldUnitSubgroup_eq_top_of_finrank_eq_two hK, top_sup_eq,
    Subgroup.index_top]

/-- When $[K : \mathbb{Q}] = 2$, the unsaturated subfield unit index equals $1$. -/
@[simp] theorem fullUnitIndex_eq_one_of_finrank_eq_two {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K]
    (hK : finrank ℚ K = 2) : fullUnitIndex K = 1 := by
  rw [fullUnitIndex_def, subfieldUnitSubgroup_eq_top_of_finrank_eq_two hK, Subgroup.index_top]

private lemma map_subfieldUnitSubgroup_le {K K' : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] [Field K'] [NumberField K'] [IsGalois ℚ K'] (e : K ≃ₐ[ℚ] K') :
    Subgroup.map (Units.mapEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv).toMulEquiv).toMonoidHom
      (subfieldUnitSubgroup K) ≤ subfieldUnitSubgroup K' := by
  rw [subfieldUnitSubgroup_def, subfieldUnitSubgroup_def, Subgroup.map_le_iff_le_comap]
  refine iSup₂_le fun F hF ↦ ?_
  rw [← Subgroup.map_le_iff_le_comap]
  let eF : F ≃ₐ[ℚ] F.map e.toAlgHom := IntermediateField.equivMap F e.toAlgHom
  have hFe : F.map e.toAlgHom ∈ quadraticSubfields ℚ K' := by
    rw [mem_quadraticSubfields_iff] at hF ⊢; rw [← LinearEquiv.finrank_eq eF.toLinearEquiv, hF]
  refine le_iSup₂_of_le (F.map e.toAlgHom) hFe ?_
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  exact ⟨Units.map (RingOfIntegers.mapRingEquiv eF.toRingEquiv).toMonoidHom u,
    NumberField.Units.coe_injective K' rfl⟩

private lemma map_subfieldUnitSubgroup_algEquiv {K K' : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] [Field K'] [NumberField K'] [IsGalois ℚ K'] (e : K ≃ₐ[ℚ] K') :
    Subgroup.map (Units.mapEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv).toMulEquiv).toMonoidHom
      (subfieldUnitSubgroup K) = subfieldUnitSubgroup K' := by
  refine le_antisymm (map_subfieldUnitSubgroup_le e) fun u' hu' ↦ ?_
  refine ⟨_, map_subfieldUnitSubgroup_le e.symm ⟨u', hu', rfl⟩,
    NumberField.Units.coe_injective K' ?_⟩
  change e (e.symm (u' : K')) = (u' : K'); exact e.apply_symm_apply _

/-- Isomorphism invariance of `unitIndex` along $K \simeq_{\mathbb{Q}} K'$. -/
theorem unitIndex_congr {K K' : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field K'] [NumberField K'] [IsGalois ℚ K'] (e : K ≃ₐ[ℚ] K') : unitIndex K = unitIndex K' := by
  let eUnits : (𝓞 K)ˣ ≃* (𝓞 K')ˣ :=
    Units.mapEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv).toMulEquiv
  have hmap_tors : Subgroup.map eUnits.toMonoidHom (torsion K) = torsion K' := Subgroup.ext
    fun u' ↦ ⟨fun ⟨_, hu, h⟩ ↦ h ▸ MonoidHom.isOfFinOrder _ hu, fun hu' ↦
      ⟨eUnits.symm u', MonoidHom.isOfFinOrder eUnits.symm.toMonoidHom hu', by simp⟩⟩
  rw [unitIndex_def, unitIndex_def, ← map_subfieldUnitSubgroup_algEquiv e, ← hmap_tors,
    ← Subgroup.map_sup]; exact (Subgroup.index_map_equiv _ eUnits).symm

/-- Isomorphism invariance of `fullUnitIndex` along $K \simeq_{\mathbb{Q}} K'$. -/
theorem fullUnitIndex_congr {K K' : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field K'] [NumberField K'] [IsGalois ℚ K'] (e : K ≃ₐ[ℚ] K') :
    fullUnitIndex K = fullUnitIndex K' := by
  rw [fullUnitIndex_def, fullUnitIndex_def, ← map_subfieldUnitSubgroup_algEquiv e]
  exact (Subgroup.index_map_equiv _
    (Units.mapEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv).toMulEquiv)).symm

/-- **Second-isomorphism relation:** $Q_{\mathrm{full}}(K) = Q(K) \cdot [\mu(K) : \mu(K) \cap
E_{\mathrm{sub}}(K)]$. -/
theorem fullUnitIndex_eq_unitIndex_mul_relIndex (K : Type*) [Field K] [NumberField K]
    [IsGalois ℚ K] :
    fullUnitIndex K = unitIndex K *
      (subfieldUnitSubgroup K ⊓ NumberField.Units.torsion K).relIndex
        (NumberField.Units.torsion K) := by
  rw [fullUnitIndex_def, unitIndex_def,
    ← Subgroup.relIndex_mul_index (le_sup_left : subfieldUnitSubgroup K ≤
      subfieldUnitSubgroup K ⊔ NumberField.Units.torsion K),
    Subgroup.relIndex_sup_left, Subgroup.inf_relIndex_right, mul_comm]

/-- In a totally real multiquadratic number field $K / \mathbb{Q}$ of degree $[K : \mathbb{Q}] \ge
2$, $\mu(K) = \{\pm 1\} \le E_{\mathrm{sub}}(K)$, so $Q_{\mathrm{full}}(K) = Q(K)$. -/
theorem fullUnitIndex_eq_unitIndex_of_isTotallyReal {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyReal K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (hdeg : 2 ≤ finrank ℚ K) : fullUnitIndex K = unitIndex K := by
  obtain ⟨F, hF⟩ := Finset.card_pos.mp (by rw [card_quadraticSubfields hexp]; omega)
  have htors_le : NumberField.Units.torsion K ≤ subfieldUnitSubgroup K := fun ζ hζ ↦ by
    rcases TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_torsionOrder_eq_two
      (torsionOrder_eq_two_of_isTotallyReal K) ⟨ζ, hζ⟩ with h1 | hneg1
    · change ζ = 1 at h1; rw [h1]; exact one_mem _
    · change ζ = -1 at hneg1; rw [hneg1]
      exact (NumberField.Units.coe_injective K (by simp) :
        subfieldUnitHom F (-1 : (𝓞 F)ˣ) = -1) ▸ subfieldUnitHom_mem_subfieldUnitSubgroup hF (-1)
  rw [fullUnitIndex_def, unitIndex_def, sup_of_le_left htors_le]

/-- **Brauer–Kuroda unit power theorem.** In a multiquadratic number field $L / \mathbb{Q}$ of
degree $[L : \mathbb{Q}] = 2^n$ ($n \ge 1$), every unit $u \in \mathcal{O}_L^\times$ satisfies
$u^{2^{n - 1}} \in E_{\mathrm{sub}}(L)$. -/
theorem pow_mem_subfieldUnitSubgroup {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    (hexp : Monoid.exponent (L ≃ₐ[ℚ] L) ∣ 2) {n : ℕ} (hn : 1 ≤ n)
    (hdeg : finrank ℚ L = 2 ^ n) (u : (𝓞 L)ˣ) :
    u ^ (2 ^ (n - 1)) ∈ subfieldUnitSubgroup L := by
  classical
  have hnorm_id := prod_norm_quadraticSubfields hexp hn hdeg (u : L)
  have hexists_vF : ∀ F ∈ quadraticSubfields ℚ L,
      ∃ v : (𝓞 F)ˣ, F.val (v : F) = algebraMap F L (Algebra.norm F (u : L)) := fun F _ ↦ by
    have hnF : IsUnit (NumberField.RingOfIntegers.norm F u.val) :=
      (NumberField.RingOfIntegers.isUnit_norm F).mpr u.isUnit
    exact ⟨hnF.unit, by rw [IsUnit.unit_spec hnF]; rfl⟩
  choose vF hvF using hexists_vF
  have h2le : 2 ≤ 2 ^ n := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hn)
  obtain ⟨F₀, hF₀⟩ := Finset.card_pos.mp (by rw [card_quadraticSubfields hexp, hdeg]; omega)
  have hneg_mem : (-1 : (𝓞 L)ˣ) ∈ subfieldUnitSubgroup L :=
    (NumberField.Units.coe_injective L (by simp) : subfieldUnitHom F₀ (-1 : (𝓞 F₀)ˣ) = -1) ▸
      subfieldUnitHom_mem_subfieldUnitSubgroup hF₀ (-1)
  let P : (𝓞 L)ˣ :=
      ∏ F ∈ (quadraticSubfields ℚ L).attach, subfieldUnitHom F.val (vF F.val F.property)
  have hP_mem : P ∈ subfieldUnitSubgroup L :=
    Subgroup.prod_mem _ fun F _ ↦ subfieldUnitHom_mem_subfieldUnitSubgroup F.property _
  have hP_coe :
      (P : L) = ∏ F ∈ quadraticSubfields ℚ L, algebraMap F L (Algebra.norm F (u : L)) := by
    let coeHomL : (𝓞 L)ˣ →* L := (algebraMap (𝓞 L) L).toMonoidHom.comp (Units.coeHom (𝓞 L))
    refine (map_prod coeHomL _ _).trans ((Finset.prod_congr rfl fun F _ ↦ ?_).trans
      (Finset.prod_attach (quadraticSubfields ℚ L) fun F ↦ algebraMap F L (Algebra.norm F (u : L))))
    change ((subfieldUnitHom F.val (vF F.val F.property) : (𝓞 L)ˣ) : L) = _
    rw [coe_subfieldUnitHom, hvF F.val F.property]
  rw [← hP_coe] at hnorm_id
  rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp (NumberField.Units.norm L u) with hn1 | hn_neg1
  · rw [hn1, map_one, one_pow, mul_one] at hnorm_id
    rwa [show u ^ (2 ^ (n - 1)) = P from NumberField.Units.coe_injective L (by
      change ((u ^ (2 ^ (n - 1)) : (𝓞 L)ˣ) : L) = (P : L)
      rw [NumberField.Units.coe_pow, hnorm_id])]
  · rw [hn_neg1, map_neg, map_one] at hnorm_id
    rcases Nat.even_or_odd (2 ^ (n - 1) - 1) with hev | hodd
    · rw [hev.neg_one_pow, mul_one] at hnorm_id
      rwa [show u ^ (2 ^ (n - 1)) = P from NumberField.Units.coe_injective L (by
        change ((u ^ (2 ^ (n - 1)) : (𝓞 L)ˣ) : L) = (P : L)
        rw [NumberField.Units.coe_pow, hnorm_id])]
    · rw [hodd.neg_one_pow, mul_neg_one] at hnorm_id
      rw [show u ^ (2 ^ (n - 1)) = -1 * P from NumberField.Units.coe_injective L (by
        change ((u ^ (2 ^ (n - 1)) : (𝓞 L)ˣ) : L) = ((-1 * P : (𝓞 L)ˣ) : L)
        rw [NumberField.Units.coe_pow, NumberField.Units.coe_mul, NumberField.Units.coe_neg_one]
        linear_combination -hnorm_id)]
      exact Subgroup.mul_mem _ hneg_mem hP_mem

end SubfieldUnitSubgroup

end TauCeti.Multiquadratic
