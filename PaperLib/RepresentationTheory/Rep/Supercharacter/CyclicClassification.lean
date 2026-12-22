module

public import PaperLib.RepresentationTheory.Rep.Supercharacter.DeltaProduct

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import PaperLib.RepresentationTheory.Rep.Supercharacter.MixedLayer

/-!
# Classification of Supercharacter Theories of Finite Cyclic Groups

Let `G` be a finite group. This module establishes the classification theory for supercharacter
theories of finite cyclic groups due to Schur (prime order), Pöschel (prime-power cyclic groups),
Leung--Man (Schur rings over arbitrary finite cyclic groups), and Hendrickson (Diaconis--Isaacs
supercharacter theories):

1. **Coarsest theory and small-order / cyclic $p$-group obstructions (standard Lean axioms only)**:
   `SupercharacterTheory.coarsest G` unifies `maximal G` (`Nontrivial G`) and `minimal G`
   (`Subsingleton G`), groups of cardinality `≤ 2` admit only `coarsest G`
   (`SupercharacterTheory.eq_coarsest_of_card_le_two`), and cyclic $p$-groups admit no
   nontrivial direct-product supercharacter theory
   (`SupercharacterTheory.not_isNontrivialDirectProduct_of_isCyclic_of_isPGroup`).
2. **Schur's prime-order classification (standard Lean axioms only)**: when `(Nat.card G).Prime`,
   every supercharacter theory of `G` is an automorphism-orbit theory
   (`SupercharacterTheory.isAutomorphismOrbit_of_prime_card`), proved via cyclotomic
   irreducibility over `ℚ` and discrete Fourier analysis on
   `MonoidAlgebra ℂ (Multiplicative (ZMod p))`.
3. **Hypothesis-sharpness counterexamples (standard Lean axioms only)**:
   `maximal (Multiplicative (ZMod 4))` refutes dropping `𝒯 ≠ maximal G`
   (`SupercharacterTheory.maximal_zmod4_sharpness`), and Wielandt's 3-superclass rook
   theory (`SupercharacterTheory.wielandtRookZMod4`) on
   `Multiplicative (ZMod 4) × Multiplicative (ZMod 4)` refutes weakening `[IsCyclic G]` to
   commutativity (`SupercharacterTheory.wielandtRookZMod4_sharpness`).
4. **Leung--Man and Hendrickson cyclic classification and corollaries (standard Lean axioms only)**:
   `SupercharacterTheory.leungMan_hendrickson_cyclic_classification` together with
   `SupercharacterTheory.cyclic_classification_of_ne_coarsest` and
   `SupercharacterTheory.cyclic_pGroup_classification`.

## Main declarations

All declarations below reside in `PaperLib.RepresentationTheory.Rep.Supercharacter`:

* `SupercharacterTheory.coarsest`, `SupercharacterTheory.coarsest_def`,
  `SupercharacterTheory.coarsest_eq_maximal`,
  `SupercharacterTheory.coarsest_eq_minimal`,
  `SupercharacterTheory.eq_minimal_of_subsingleton`,
  `SupercharacterTheory.eq_coarsest_of_card_le_two`,
  `SupercharacterTheory.not_isNontrivialDirectProduct_of_isCyclic_of_isPGroup`.
* `SupercharacterTheory.isAutomorphismOrbit_of_prime_card`.
* `SupercharacterTheory.not_isNontrivialDeltaProduct_maximal`,
  `SupercharacterTheory.not_isAutomorphismOrbit_maximal_zmod4`,
  `SupercharacterTheory.not_isNontrivialDirectProduct_maximal_zmod4`,
  `SupercharacterTheory.not_isNontrivialDeltaProduct_maximal_zmod4`,
  `SupercharacterTheory.maximal_zmod4_sharpness`.
* `SupercharacterTheory.wielandtRookZMod4`,
  `SupercharacterTheory.wielandtRookZMod4_superclasses`,
  `SupercharacterTheory.card_superclasses_wielandtRookZMod4`,
  `SupercharacterTheory.wielandtRookZMod4_ne_maximal`,
  `SupercharacterTheory.not_isAutomorphismOrbit_wielandtRookZMod4`,
  `SupercharacterTheory.not_isNontrivialDirectProduct_wielandtRookZMod4`,
  `SupercharacterTheory.not_isNontrivialDeltaProduct_wielandtRookZMod4`,
  `SupercharacterTheory.not_isCyclic_prod_zmod4`,
  `SupercharacterTheory.wielandtRookZMod4_sharpness`.
* `SupercharacterTheory.leungMan_hendrickson_cyclic_classification`,
  `SupercharacterTheory.cyclic_classification_of_ne_coarsest`,
  `SupercharacterTheory.cyclic_pGroup_classification`.
-/

public section

universe u

open TauCeti

namespace PaperLib.RepresentationTheory.Rep.Supercharacter

/-- Local `Nontrivial (ZMod n)` instance for `n ≥ 2` (`[n.AtLeastTwo]`). -/
local instance instNontrivialZModOfAtLeastTwo (n : ℕ) [n.AtLeastTwo] : Nontrivial (ZMod n) :=
  ZMod.nontrivial_iff.mpr (Nat.ne_of_gt Nat.AtLeastTwo.one_lt)

namespace SupercharacterTheory

/-! ### Coarsest supercharacter theory and small-order / cyclic $p$-group obstructions -/

section CoarsestAndObstructions

/-- The **coarsest supercharacter theory** of a finite group `G`, equal to `maximal G` when `G` is
nontrivial (`|G| ≥ 2`) and to `minimal G` when `G` is a subsingleton (`|G| = 1`). -/
noncomputable def coarsest (G : Type*) [Group G] [Finite G] : SupercharacterTheory G :=
  @dite _ (Nontrivial G) (Classical.propDecidable _) (fun h ↦ @maximal G _ _ h) (fun _ ↦ minimal G)

/-- Definitional case split for `SupercharacterTheory.coarsest` under any `Decidable`
instance on `Nontrivial G`. -/
theorem coarsest_def (G : Type*) [Group G] [Finite G] [Decidable (Nontrivial G)] :
    coarsest G = if h : Nontrivial G then @maximal G _ _ h else minimal G := by
  unfold coarsest; congr

/-- On a nontrivial finite group `G`, `coarsest G` coincides with `maximal G`. -/
@[simp, grind =]
theorem coarsest_eq_maximal {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    coarsest G = maximal G := by
  unfold coarsest; rw [dite_eq_left ‹Nontrivial G›]

/-- On a subsingleton group `G`, `coarsest G` coincides with `minimal G`. -/
@[simp, grind =]
theorem coarsest_eq_minimal {G : Type*} [Group G] [Finite G] [Subsingleton G] :
    coarsest G = minimal G := by
  unfold coarsest; rw [dite_eq_right (not_nontrivial G)]

/-- Every supercharacter theory of a subsingleton group equals `minimal G`. -/
theorem eq_minimal_of_subsingleton {G : Type*} [Group G] [Finite G] [Subsingleton G]
    (𝒯 : SupercharacterTheory G) : 𝒯 = minimal G := by
  have hsup : ∀ 𝒮 : SupercharacterTheory G, 𝒮.superclasses = {{1}} := fun 𝒮 ↦ by
    ext C
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hC ↦ ?_, fun hEq ↦ hEq ▸ 𝒮.singleton_one_mem_superclasses⟩
    obtain ⟨x, hx⟩ := 𝒮.nonempty_of_mem_superclasses hC
    exact Setoid.eq_of_mem_eqv_class 𝒮.isPartition_superclasses.2
      hC (Subsingleton.elim x 1 ▸ hx) 𝒮.singleton_one_mem_superclasses (Set.mem_singleton 1)
  exact ext_superclasses ((hsup 𝒯).trans (hsup (minimal G)).symm)

/-- Every supercharacter theory of a finite group `G` of cardinality `Nat.card G ≤ 2` equals
`coarsest G`. -/
theorem eq_coarsest_of_card_le_two {G : Type*} [Group G] [Finite G] (hG : Nat.card G ≤ 2)
    (𝒯 : SupercharacterTheory G) : 𝒯 = coarsest G := by
  by_cases hnt : Nontrivial G
  · rw [coarsest_eq_maximal]
    obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
    have htwo : ∀ x : G, x = 1 ∨ x = g₀ := fun x ↦ by
      by_contra h
      push Not at h
      classical
      let _ : Fintype G := Fintype.ofFinite G
      have hcard_univ : (Finset.univ : Finset G).card ≤ 2 := by
        rwa [Finset.card_univ, ← Nat.card_eq_fintype_card]
      have hmem1 : (1 : G) ∉ ({g₀, x} : Finset G) := by simp [hg₀.symm, h.1.symm]
      have hmem2 : g₀ ∉ ({x} : Finset G) := by simp [h.2.symm]
      have h3 : 3 ≤ (Finset.univ : Finset G).card := by
        calc
          3 = ({1, g₀, x} : Finset G).card := by
            rw [Finset.card_insert_of_notMem hmem1, Finset.card_insert_of_notMem hmem2,
              Finset.card_singleton]
          _ ≤ (Finset.univ : Finset G).card := Finset.card_le_univ _
      omega
    have hcompl_eq : ({1} : Set G)ᶜ = {g₀} :=
      Set.ext fun x ↦ ⟨fun hx ↦ (htwo x).resolve_left hx, fun hx ↦ hx ▸ hg₀⟩
    obtain ⟨K, ⟨hK, hg₀K⟩, _⟩ := 𝒯.isPartition_superclasses.2 g₀
    have h1_not_K : (1 : G) ∉ K := fun h1K ↦ hg₀ <| Set.mem_singleton_iff.mp <|
      Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2
        hK h1K 𝒯.singleton_one_mem_superclasses (Set.mem_singleton 1) ▸ hg₀K
    have hK_eq : K = ({1} : Set G)ᶜ := by
      rw [hcompl_eq]
      exact Set.ext fun x ↦ ⟨fun hxK ↦ (htwo x).resolve_left fun hx1 ↦ h1_not_K (hx1 ▸ hxK),
        fun hx ↦ hx ▸ hg₀K⟩
    apply ext_superclasses
    rw [maximal_superclasses]
    ext C
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hC ↦ ?_, fun h ↦ h.elim (· ▸ 𝒯.singleton_one_mem_superclasses) (· ▸ hK_eq ▸ hK)⟩
    obtain ⟨y, hyC⟩ := 𝒯.nonempty_of_mem_superclasses hC
    rcases htwo y with rfl | rfl
    · exact Or.inl (Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2
        hC hyC 𝒯.singleton_one_mem_superclasses (Set.mem_singleton 1))
    · exact Or.inr (hK_eq ▸ Setoid.eq_of_mem_eqv_class 𝒯.isPartition_superclasses.2
        hC hyC hK hg₀K)
  · have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnt
    rw [coarsest_eq_minimal]
    exact eq_minimal_of_subsingleton 𝒯

/-- **Cyclic $p$-group direct-product obstruction**: if `G` is a finite cyclic $p$-group
(`p` prime), then no supercharacter theory `𝒯` of `G` is a nontrivial direct-product theory. -/
theorem not_isNontrivialDirectProduct_of_isCyclic_of_isPGroup
    {G : Type*} [Group G] [Finite G] [IsCyclic G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (𝒯 : SupercharacterTheory G) :
    ¬ 𝒯.IsNontrivialDirectProduct := by
  have hp : p.Prime := Fact.out
  rw [isNontrivialDirectProduct_iff]
  rintro ⟨H₁, H₂, _, _, e, _, _, -⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hG
  have hcard : Nat.card H₁ * Nat.card H₂ = p ^ k := by
    rw [← Nat.card_prod, Nat.card_congr e.toEquiv, hk]
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp ⟨Nat.card H₂, hcard.symm⟩
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp
    ⟨Nat.card H₁, ((mul_comm (Nat.card H₂) (Nat.card H₁)).trans hcard).symm⟩
  have ha1 : 1 ≤ a := by
    by_contra h0
    have hgt : 1 < Nat.card H₁ := Finite.one_lt_card
    rw [ha, show a = 0 by omega, pow_zero] at hgt
    exact lt_irrefl 1 hgt
  have hb1 : 1 ≤ b := by
    by_contra h0
    have hgt : 1 < Nat.card H₂ := Finite.one_lt_card
    rw [hb, show b = 0 by omega, pow_zero] at hgt
    exact lt_irrefl 1 hgt
  rw [ha, hb, ← pow_add] at hcard
  have hab : a + b = k := Nat.pow_right_injective hp.one_lt hcard
  have hdvd₁ : Nat.card H₁ ∣ p ^ (k - 1) := ha ▸ pow_dvd_pow p (by omega)
  have hdvd₂ : Nat.card H₂ ∣ p ^ (k - 1) := hb ▸ pow_dvd_pow p (by omega)
  have hpow_one : ∀ g : G, g ^ (p ^ (k - 1)) = 1 := fun g ↦ by
    obtain ⟨⟨x₁, x₂⟩, rfl⟩ := e.surjective g
    rw [← map_pow, Prod.pow_def]
    obtain ⟨q₁, hq₁⟩ := hdvd₁
    obtain ⟨q₂, hq₂⟩ := hdvd₂
    have hx₁ : x₁ ^ (p ^ (k - 1)) = 1 := by rw [hq₁, pow_mul, pow_card_eq_one', one_pow]
    have hx₂ : x₂ ^ (p ^ (k - 1)) = 1 := by rw [hq₂, pow_mul, pow_card_eq_one', one_pow]
    rw [hx₁, hx₂]
    exact map_one e
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have hdvd_ord : p ^ k ∣ p ^ (k - 1) := by
    rw [← hk, ← hg₀]
    exact orderOf_dvd_iff_pow_eq_one.mpr (hpow_one g₀)
  exact not_lt_of_ge (Nat.le_of_dvd (pow_pos hp.pos _) hdvd_ord)
    (Nat.pow_lt_pow_right hp.one_lt (by omega))

end CoarsestAndObstructions

/-! ### Schur's prime-order classification -/

section SchurPrimeOrder

private def zmodMulAutHom (p : ℕ) : (ZMod p)ˣ →* MulAut (Multiplicative (ZMod p)) where
  toFun u :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((u : ZMod p) * Multiplicative.toAdd x)
      invFun := fun x ↦ Multiplicative.ofAdd ((↑u⁻¹ : ZMod p) * Multiplicative.toAdd x)
      left_inv := fun x ↦ by simp [← mul_assoc]
      right_inv := fun x ↦ by simp [← mul_assoc]
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd ((u : ZMod p) * (Multiplicative.toAdd x +
            Multiplicative.toAdd y)) = _
        rw [mul_add, ofAdd_add] }
  map_one' := by ext x; simp
  map_mul' u v := by
    ext x
    change Multiplicative.ofAdd (((u : ZMod p) * (v : ZMod p)) * Multiplicative.toAdd x) =
      Multiplicative.ofAdd ((u : ZMod p) * ((v : ZMod p) * Multiplicative.toAdd x))
    rw [mul_assoc]

@[simp]
private theorem zmodMulAutHom_apply (p : ℕ) (u : (ZMod p)ˣ) (x : ZMod p) :
    zmodMulAutHom p u (Multiplicative.ofAdd x) = Multiplicative.ofAdd ((u : ZMod p) * x) :=
  rfl

private theorem image_zmodMulAutHom_mul (p : ℕ) (u v : (ZMod p)ˣ)
    (K : Set (Multiplicative (ZMod p))) :
    zmodMulAutHom p (u * v) '' K = zmodMulAutHom p u '' (zmodMulAutHom p v '' K) := by
  rw [map_mul, MulAut.mul_def]
  exact Set.image_comp (zmodMulAutHom p u) (zmodMulAutHom p v) K

private theorem image_zmodMulAutHom_one (p : ℕ) (K : Set (Multiplicative (ZMod p))) :
    zmodMulAutHom p 1 '' K = K := by
  rw [map_one]; exact Set.image_id K

private def zmodUnitStab {p : ℕ} (𝒦 : Set (Set (Multiplicative (ZMod p)))) :
    Subgroup (ZMod p)ˣ where
  carrier := {w : (ZMod p)ˣ | ∀ K ∈ 𝒦, zmodMulAutHom p w '' K = K}
  one_mem' _ _ := image_zmodMulAutHom_one p _
  mul_mem' {u v} hu hv K hK := by rw [image_zmodMulAutHom_mul, hv K hK, hu K hK]
  inv_mem' {u} hu K hK := by
    calc
      zmodMulAutHom p u⁻¹ '' K
        = zmodMulAutHom p u⁻¹ '' (zmodMulAutHom p u '' K) := by rw [hu K hK]
      _ = zmodMulAutHom p (u⁻¹ * u) '' K := (image_zmodMulAutHom_mul p u⁻¹ u K).symm
      _ = K := by rw [inv_mul_cancel, image_zmodMulAutHom_one]

private theorem eq_of_sum_pow_primitiveRoot_eq {p : ℕ} [Fact p.Prime] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) {S₁ S₂ : Finset (ZMod p)} (h₁ : (0 : ZMod p) ∉ S₁)
    (h₂ : (0 : ZMod p) ∉ S₂) (hsum : ∑ a ∈ S₁, ζ ^ a.val = ∑ a ∈ S₂, ζ ^ a.val) :
    S₁ = S₂ := by
  classical
  have hp : p.Prime := Fact.out
  let e : Fin p ≃ ZMod p :=
    { toFun := fun k ↦ (k.val : ZMod p)
      invFun := fun a ↦ ⟨a.val, a.val_lt⟩
      left_inv := fun k ↦ Fin.ext (ZMod.val_cast_of_lt k.isLt)
      right_inv := fun a ↦ ZMod.natCast_zmod_val a }
  let α : Fin p → ℚ := fun k ↦ (if e k ∈ S₁ then 1 else 0) - (if e k ∈ S₂ then 1 else 0)
  have hpart : ∀ S : Finset (ZMod p),
      ∑ k : Fin p, (if e k ∈ S then (1 : ℂ) else 0) * ζ ^ k.val = ∑ a ∈ S, ζ ^ a.val := fun S ↦ by
    calc
      ∑ k : Fin p, (if e k ∈ S then (1 : ℂ) else 0) * ζ ^ k.val
        = ∑ k : Fin p, if e k ∈ S then ζ ^ (e k).val else 0 :=
            Finset.sum_congr rfl fun k _ ↦ by
              have hval : (e k).val = k.val := ZMod.val_cast_of_lt k.isLt
              by_cases hk : e k ∈ S <;> simp [hk, hval]
      _ = ∑ a : ZMod p, if a ∈ S then ζ ^ a.val else 0 :=
            Equiv.sum_comp e fun a ↦ if a ∈ S then ζ ^ a.val else 0
      _ = ∑ a ∈ S, ζ ^ a.val := by rw [← Finset.sum_filter]; congr 1; ext a; simp
  have hzero : ∑ k : Fin p, (α k : ℂ) * ζ ^ k.val = 0 := by
    have hexp : ∑ k : Fin p, (α k : ℂ) * ζ ^ k.val =
        (∑ k : Fin p, (if e k ∈ S₁ then (1 : ℂ) else 0) * ζ ^ k.val) -
          ∑ k : Fin p, (if e k ∈ S₂ then (1 : ℂ) else 0) * ζ ^ k.val := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [α, Rat.cast_sub, sub_mul]; congr 2 <;> split_ifs <;> simp
    rw [hexp, hpart S₁, hpart S₂, hsum, sub_self]
  have hconst := (hζ.sum_eq_zero_iff_forall_eq hp α).mp hzero
  have hα0 : α 0 = 0 := by
    have he0 : e 0 = 0 := by simp [e]
    simp only [α, he0, h₁, h₂, ite_false, sub_self]
  ext a
  have ha := (hconst (e.symm a) 0).trans hα0
  have hea : e (e.symm a) = a := e.apply_symm_apply a
  simp only [α, hea, sub_eq_zero] at ha
  by_cases ha1 : a ∈ S₁ <;> by_cases ha2 : a ∈ S₂ <;> simp_all

private def zmodCharHom {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (a : ZMod p) :
    Multiplicative (ZMod p) →* ℂ where
  toFun x := ζ ^ (a * Multiplicative.toAdd x).val
  map_one' := by change ζ ^ (a * (0 : ZMod p)).val = 1; simp
  map_mul' x y := by
    change ζ ^ (a * (Multiplicative.toAdd x + Multiplicative.toAdd y)).val =
      ζ ^ (a * Multiplicative.toAdd x).val * ζ ^ (a * Multiplicative.toAdd y).val
    rw [mul_add, ZMod.val_add]
    have hmod : ∀ m : ℕ, ζ ^ (m % p) = ζ ^ m := fun m ↦ by
      conv_rhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
    rw [hmod, pow_add]

private noncomputable def zmodFourierAlgHom {p : ℕ} [NeZero p] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) :
    MonoidAlgebra ℂ (Multiplicative (ZMod p)) →ₐ[ℂ] (ZMod p → ℂ) :=
  AlgHom.pi fun a : ZMod p ↦
    MonoidAlgebra.liftNCAlgHom (Algebra.ofId ℂ ℂ) (zmodCharHom hζ a) fun _ _ ↦ Algebra.commutes _ _

private theorem zmodFourierAlgHom_setSum {p : ℕ} [NeZero p] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (K : Set (Multiplicative (ZMod p))) [Fintype K] (a : ZMod p) :
    zmodFourierAlgHom hζ (setSum ℂ K) a =
      ∑ x ∈ K.toFinset, ζ ^ (a * Multiplicative.toAdd x).val := by
  rw [setSum_def, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by
    simp [zmodFourierAlgHom, zmodCharHom, MonoidAlgebra.of_apply]

private theorem zmodFourierAlgHom_setSum_unit {p : ℕ} [NeZero p] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (K : Set (Multiplicative (ZMod p))) (u : (ZMod p)ˣ)
    [DecidablePred (· ∈ zmodMulAutHom p u '' K)] :
    zmodFourierAlgHom hζ (setSum ℂ K) (u : ZMod p) =
      ∑ b ∈ Finset.univ.filter (fun b : ZMod p ↦ Multiplicative.ofAdd b ∈ zmodMulAutHom p u '' K),
        ζ ^ b.val := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  rw [zmodFourierAlgHom_setSum]
  refine Finset.sum_bij (fun x _ ↦ (u : ZMod p) * Multiplicative.toAdd x)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, Set.mem_toFinset.mp hx, rfl⟩)
    (fun _ _ _ _ hEq ↦ Multiplicative.toAdd.injective ((Units.mul_right_inj u).mp hEq))
    (fun b hb ↦ let ⟨_, x, hxK, hxb⟩ := Finset.mem_filter.mp hb
      ⟨x, Set.mem_toFinset.mpr hxK, Multiplicative.ofAdd.injective hxb⟩)
    (fun _ _ ↦ rfl)

private theorem zmodFourierAlgHom_setSum_univ {p : ℕ} [Fact p.Prime] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (a : ZMod p) :
    zmodFourierAlgHom hζ (setSum ℂ (Set.univ : Set (Multiplicative (ZMod p)))) a =
      if a = 0 then (p : ℂ) else 0 := by
  classical
  have hp : p.Prime := Fact.out
  rw [zmodFourierAlgHom_setSum, Set.toFinset_univ]
  by_cases ha : a = 0
  · subst ha; simp [ZMod.card]
  · rw [ite_eq_right ha]
    let u : (ZMod p)ˣ := Units.mk0 a ha
    have hbij1 : ∑ x : Multiplicative (ZMod p), ζ ^ (a * Multiplicative.toAdd x).val =
        ∑ y : ZMod p, ζ ^ y.val :=
      Fintype.sum_equiv
        ((Multiplicative.toAdd : Multiplicative (ZMod p) ≃ ZMod p).trans u.mulLeft) _ _
        fun _ ↦ rfl
    have hbij2 : ∑ y : ZMod p, ζ ^ y.val = ∑ k ∈ Finset.range p, ζ ^ k :=
      Finset.sum_bij (fun (y : ZMod p) _ ↦ y.val) (fun y _ ↦ Finset.mem_range.mpr y.val_lt)
        (fun _ _ _ _ h ↦ ZMod.val_injective p h)
        (fun k hk ↦ ⟨(k : ZMod p), Finset.mem_univ _, ZMod.val_cast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun _ _ ↦ rfl)
    rw [hbij1, hbij2]
    exact hζ.geom_sum_eq_zero hp.one_lt

private def subalgLevelSetoid {α : Type*} (A : Subalgebra ℂ (α → ℂ)) : Setoid α where
  r x y := ∀ f ∈ A, f x = f y
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h f hf ↦ (h f hf).symm,
    fun h₁ h₂ f hf ↦ (h₁ f hf).trans (h₂ f hf)⟩

private theorem card_subalgLevelSetoid_classes_le_finrank {α : Type*} [Finite α]
    (A : Subalgebra ℂ (α → ℂ)) :
    Nat.card (subalgLevelSetoid A).classes ≤ Module.finrank ℂ A := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let P := (subalgLevelSetoid A).classes
  have hP : Setoid.IsPartition P := Setoid.isPartition_classes (subalgLevelSetoid A)
  let _ : Fintype P := Fintype.ofFinite P
  have hind_mem : ∀ C : P, C.val.indicator (fun _ ↦ (1 : ℂ)) ∈ A := fun ⟨C, x₀, hC⟩ ↦ by
    subst hC
    have hsep : ∀ y : α, y ∉ {x : α | (subalgLevelSetoid A) x x₀} →
        ∃ g ∈ A, (∀ x, (subalgLevelSetoid A) x x₀ → g x = 1) ∧ g y = 0 := fun y hy ↦ by
      change ¬ ∀ f ∈ A, f y = f x₀ at hy
      push Not at hy
      obtain ⟨f, hf, hne⟩ := hy
      let g : α → ℂ := (f x₀ - f y)⁻¹ • (f - algebraMap ℂ (α → ℂ) (f y))
      exact ⟨g, A.smul_mem (A.sub_mem hf (A.algebraMap_mem (f y))) _,
        fun x hx ↦ by simp [g, hx f hf, inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm)],
        by simp [g]⟩
    choose g hgA hg1 hg0 using hsep
    let s : Finset α := Finset.univ.filter fun y ↦ y ∉ {x : α | (subalgLevelSetoid A) x x₀}
    have hprod_mem : (∏ y ∈ s, if hy : y ∈ s then g y (Finset.mem_filter.mp hy).2 else 1) ∈ A :=
      A.prod_mem fun y hy ↦ by simp [hy, hgA]
    have hEq : Set.indicator {x : α | (subalgLevelSetoid A) x x₀} (fun _ ↦ (1 : ℂ)) =
        ∏ y ∈ s, if hy : y ∈ s then g y (Finset.mem_filter.mp hy).2 else 1 := by
      ext x; rw [Finset.prod_apply]
      by_cases hx : (subalgLevelSetoid A) x x₀
      · rw [Set.indicator_of_mem hx, eq_comm]
        exact Finset.prod_eq_one fun y hy ↦ by simp [hy, hg1 y (Finset.mem_filter.mp hy).2 x hx]
      · rw [Set.indicator_of_notMem hx, eq_comm]
        have hxs : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        exact Finset.prod_eq_zero hxs (by simp [hxs, hg0 x hx])
    exact hEq.symm ▸ hprod_mem
  have hli : LinearIndependent ℂ
      (fun C : P ↦ (⟨C.val.indicator (fun _ ↦ (1 : ℂ)), hind_mem C⟩ : A)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc C₀
    obtain ⟨x₀, hx₀⟩ := Setoid.nonempty_of_mem_partition hP C₀.property
    have hval := congrFun (congrArg Subtype.val hc) x₀
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single C₀] at hval
    · simpa [Set.indicator_of_mem hx₀] using hval
    · intro C _ hCC₀
      have hx₀C : x₀ ∉ C.val := fun hm ↦
        hCC₀ (Subtype.ext (Setoid.eq_of_mem_eqv_class hP.2 C.property hm C₀.property hx₀))
      simp [Set.indicator_of_notMem hx₀C]
    · exact fun h ↦ absurd (Finset.mem_univ C₀) h
  rw [Nat.card_eq_fintype_card]
  exact hli.fintype_card_le_finrank

private theorem eq_of_refines_of_card_le {α : Type*} [Finite α]
    {P₁ P₂ : Set (Set α)} (hP₁ : Setoid.IsPartition P₁) (hP₂ : Setoid.IsPartition P₂)
    (href : ∀ C ∈ P₁, ∃ K ∈ P₂, C ⊆ K) (hcard : Nat.card P₁ ≤ Nat.card P₂) :
    P₁ = P₂ := by
  let _ : Fintype P₁ := Fintype.ofFinite P₁
  let _ : Fintype P₂ := Fintype.ofFinite P₂
  let f : P₁ → P₂ := fun C ↦
    let x := (Setoid.nonempty_of_mem_partition hP₁ C.property).some
    ⟨(hP₂.2 x).choose, (hP₂.2 x).choose_spec.1.1⟩
  have hf_sub : ∀ C : P₁, C.val ⊆ (f C).val := fun C ↦ by
    obtain ⟨K, hK, hCK⟩ := href C.val C.property
    have hxC := (Setoid.nonempty_of_mem_partition hP₁ C.property).some_mem
    have hEq : (f C).val = K :=
      Setoid.eq_of_mem_eqv_class hP₂.2 (f C).property
        (hP₂.2 (Setoid.nonempty_of_mem_partition hP₁ C.property).some).choose_spec.1.2 hK (hCK hxC)
    exact hEq ▸ hCK
  have hf_surj : Function.Surjective f := fun K ↦ by
    obtain ⟨y, hyK⟩ := Setoid.nonempty_of_mem_partition hP₂ K.property
    obtain ⟨C, ⟨hC, hyC⟩, _⟩ := hP₁.2 y
    exact ⟨⟨C, hC⟩, Subtype.ext <|
      Setoid.eq_of_mem_eqv_class hP₂.2 (f ⟨C, hC⟩).property (hf_sub ⟨C, hC⟩ hyC) K.property hyK⟩
  have hcard_eq : Fintype.card P₁ = Fintype.card P₂ :=
    le_antisymm (by rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard)
      (Fintype.card_le_of_surjective f hf_surj)
  have hf_inj : Function.Injective f :=
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcard_eq⟩).1
  have hf_eq : ∀ C : P₁, C.val = (f C).val := fun C ↦ by
    refine Set.Subset.antisymm (hf_sub C) fun y hy ↦ ?_
    obtain ⟨C', ⟨hC', hyC'⟩, _⟩ := hP₁.2 y
    have hfEq : f ⟨C', hC'⟩ = f C := Subtype.ext <|
      Setoid.eq_of_mem_eqv_class hP₂.2 (f ⟨C', hC'⟩).property (hf_sub ⟨C', hC'⟩ hyC')
          (f C).property hy
    exact congrArg Subtype.val (hf_inj hfEq) ▸ hyC'
  ext S
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · have hSEq : S = (f ⟨S, hS⟩).val := hf_eq ⟨S, hS⟩
    rw [hSEq]; exact (f ⟨S, hS⟩).property
  · obtain ⟨C, hC⟩ := hf_surj ⟨S, hS⟩
    have hSEq : S = C.val := (congrArg Subtype.val hC).symm.trans (hf_eq C).symm
    rw [hSEq]; exact C.property

private theorem subalgLevelSetoid_zmodFourier_iff {p : ℕ} [Fact p.Prime] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (𝒯 : SupercharacterTheory (Multiplicative (ZMod p)))
    {B : Subalgebra ℂ (MonoidAlgebra ℂ (Multiplicative (ZMod p)))}
    (hB : B.toSubmodule = Submodule.span ℂ (setSum ℂ '' 𝒯.superclasses)) (a b : ZMod p) :
    (subalgLevelSetoid (B.map (zmodFourierAlgHom hζ))) a b ↔
      ∃ φ ∈ (zmodUnitStab 𝒯.superclasses).map (zmodMulAutHom p),
        φ (Multiplicative.ofAdd a) = Multiplicative.ofAdd b := by
  classical
  have hp : p.Prime := Fact.out
  let C_p := Multiplicative (ZMod p)
  let 𝒦 := 𝒯.superclasses
  have h𝒦 : Setoid.IsPartition 𝒦 := 𝒯.isPartition_superclasses
  let Φ := zmodFourierAlgHom hζ
  let A : Subalgebra ℂ (ZMod p → ℂ) := B.map Φ
  let H₀ := zmodUnitStab 𝒦
  let H' : Subgroup (MulAut C_p) := H₀.map (zmodMulAutHom p)
  have hzero_sep : ∀ c : ZMod p, (subalgLevelSetoid A) c 0 ↔ c = 0 := fun c ↦ by
    refine ⟨fun hrel ↦ ?_, fun hc ↦ hc ▸ (subalgLevelSetoid A).refl 0⟩
    have huniv_B : setSum ℂ (Set.univ : Set C_p) ∈ B := by
      change setSum ℂ (Set.univ : Set C_p) ∈ B.toSubmodule
      rw [hB, mem_span_setSum_iff h𝒦]
      intro _ _ g _ h _
      rw [coeff_setSum, coeff_setSum, ite_eq_left (Set.mem_univ g), ite_eq_left (Set.mem_univ h)]
    have hval := hrel (Φ (setSum ℂ (Set.univ : Set C_p))) ⟨_, huniv_B, rfl⟩
    rw [zmodFourierAlgHom_setSum_univ hζ c, zmodFourierAlgHom_setSum_univ hζ 0,
      ite_eq_left rfl] at hval
    by_contra hc0
    rw [ite_eq_right hc0] at hval
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hval.symm
  have hunit_rel : ∀ u v : (ZMod p)ˣ,
      (subalgLevelSetoid A) (u : ZMod p) (v : ZMod p) ↔ v * u⁻¹ ∈ H₀ := fun u v ↦ by
    have hiff_gen : (subalgLevelSetoid A) (u : ZMod p) (v : ZMod p) ↔
        ∀ K ∈ 𝒦, Φ (setSum ℂ K) (u : ZMod p) = Φ (setSum ℂ K) (v : ZMod p) := by
      refine ⟨fun hrel K hK ↦ hrel (Φ (setSum ℂ K)) ⟨setSum ℂ K, ?_, rfl⟩, fun hgen f hf ↦ ?_⟩
      · change setSum ℂ K ∈ B.toSubmodule
        rw [hB]; exact Submodule.subset_span ⟨K, hK, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := hf
        have hspan : ∀ w ∈ Submodule.span ℂ (setSum ℂ '' 𝒦),
            Φ w (u : ZMod p) = Φ w (v : ZMod p) := fun w hw ↦ by
          induction hw using Submodule.span_induction with
          | mem _ hm => obtain ⟨K, hK, rfl⟩ := hm; exact hgen K hK
          | zero => simp
          | add _ _ _ _ hx hy => simp [map_add, hx, hy]
          | smul c _ _ hx => simp [map_smul, hx]
        exact hspan z (hB ▸ hz)
    rw [hiff_gen]
    refine forall₂_congr fun K hK ↦ ?_
    by_cases hK1 : K = {1}
    · subst hK1
      rw [setSum_singleton, map_one, map_one]; simp
    · have h1_not_K : (1 : C_p) ∉ K := fun h1K ↦ hK1 <|
        Setoid.eq_of_mem_eqv_class h𝒦.2 hK h1K 𝒯.singleton_one_mem_superclasses
          (Set.mem_singleton 1)
      have h0_not : ∀ w : (ZMod p)ˣ,
          (0 : ZMod p) ∉ Finset.univ.filter
            (fun d : ZMod p ↦ Multiplicative.ofAdd d ∈ zmodMulAutHom p w '' K) :=
        fun w hmem ↦ by
          obtain ⟨_, x, hxK, hx0⟩ := Finset.mem_filter.mp hmem
          exact h1_not_K ((zmodMulAutHom p w).injective (hx0.trans (map_one _).symm) ▸ hxK)
      rw [zmodFourierAlgHom_setSum_unit hζ K u, zmodFourierAlgHom_setSum_unit hζ K v]
      constructor
      · intro hsum
        have hfin := eq_of_sum_pow_primitiveRoot_eq hζ (h0_not u) (h0_not v) hsum
        have hset_K : zmodMulAutHom p u '' K = zmodMulAutHom p v '' K := by
          ext y
          have hm := congrArg (Multiplicative.toAdd y ∈ ·) hfin
          simpa only [eq_iff_iff, Finset.mem_filter, Finset.mem_univ, true_and, ofAdd_toAdd]
            using hm
        change zmodMulAutHom p (v * u⁻¹) '' K = K
        calc
          zmodMulAutHom p (v * u⁻¹) '' K
            = zmodMulAutHom p (u⁻¹ * v) '' K := by rw [mul_comm]
          _ = zmodMulAutHom p u⁻¹ '' (zmodMulAutHom p v '' K) := image_zmodMulAutHom_mul p u⁻¹ v K
          _ = zmodMulAutHom p u⁻¹ '' (zmodMulAutHom p u '' K) := by rw [← hset_K]
          _ = zmodMulAutHom p (u⁻¹ * u) '' K := (image_zmodMulAutHom_mul p u⁻¹ u K).symm
          _ = K := by rw [inv_mul_cancel, image_zmodMulAutHom_one]
      · intro hvu
        have hset_K : zmodMulAutHom p u '' K = zmodMulAutHom p v '' K := by
          calc
            zmodMulAutHom p u '' K
              = zmodMulAutHom p u '' (zmodMulAutHom p (v * u⁻¹) '' K) := by rw [hvu]
            _ = zmodMulAutHom p (u * (v * u⁻¹)) '' K :=
                  (image_zmodMulAutHom_mul p u (v * u⁻¹) K).symm
            _ = zmodMulAutHom p v '' K := by rw [mul_comm u _, inv_mul_cancel_right]
        have hfilt : Finset.univ.filter
              (fun d : ZMod p ↦ Multiplicative.ofAdd d ∈ zmodMulAutHom p u '' K) =
            Finset.univ.filter
              (fun d : ZMod p ↦ Multiplicative.ofAdd d ∈ zmodMulAutHom p v '' K) := by
          ext d; simp [hset_K]
        rw [hfilt]
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb; exact ⟨fun _ ↦ ⟨1, H'.one_mem, rfl⟩, fun _ ↦ (subalgLevelSetoid A).refl 0⟩
    · refine ⟨fun h ↦ False.elim (hb ((hzero_sep b).mp ((subalgLevelSetoid A).symm h))), ?_⟩
      rintro ⟨φ, _, hφ⟩
      exact False.elim (hb (Multiplicative.ofAdd.injective ((map_one φ).symm.trans hφ).symm))
  · by_cases hb : b = 0
    · subst hb
      refine ⟨fun h ↦ False.elim (ha ((hzero_sep a).mp h)), ?_⟩
      rintro ⟨φ, _, hφ⟩
      exact False.elim
        (ha (Multiplicative.ofAdd.injective (φ.injective (hφ.trans (map_one φ).symm))))
    · let u : (ZMod p)ˣ := Units.mk0 a ha
      let v : (ZMod p)ˣ := Units.mk0 b hb
      change (subalgLevelSetoid A) (u : ZMod p) (v : ZMod p) ↔ _
      rw [hunit_rel u v]
      constructor
      · intro hw
        refine ⟨zmodMulAutHom p (v * u⁻¹), ⟨v * u⁻¹, hw, rfl⟩, ?_⟩
        change Multiplicative.ofAdd (((v * u⁻¹ : (ZMod p)ˣ) : ZMod p) * a) = Multiplicative.ofAdd b
        congr 1
        change ((v : ZMod p) * (↑u⁻¹ : ZMod p)) * (u : ZMod p) = (v : ZMod p)
        rw [mul_assoc, Units.inv_mul, mul_one]
      · rintro ⟨_, ⟨w, hw, rfl⟩, hEq⟩
        have hmul : (w : ZMod p) * (u : ZMod p) = (v : ZMod p) := Multiplicative.ofAdd.injective hEq
        have hw_eq : w = v * u⁻¹ := Units.ext <| by
          calc
            (w : ZMod p) = ((w : ZMod p) * (u : ZMod p)) * (↑u⁻¹ : ZMod p) := by
              rw [mul_assoc, Units.mul_inv, mul_one]
            _ = (v : ZMod p) * (↑u⁻¹ : ZMod p) := by rw [hmul]
        exact hw_eq ▸ hw

private theorem isAutomorphismOrbit_zmod_prime (p : ℕ) [Fact p.Prime]
    (𝒯 : SupercharacterTheory (Multiplicative (ZMod p))) :
    𝒯.IsAutomorphismOrbit := by
  classical
  have hp : p.Prime := Fact.out
  let C_p := Multiplicative (ZMod p)
  let 𝒦 := 𝒯.superclasses
  have h𝒦 : Setoid.IsPartition 𝒦 := 𝒯.isPartition_superclasses
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let Φ := zmodFourierAlgHom hζ
  obtain ⟨B, -, hB⟩ :=
    isCentralSubalgebra_iff_exists_subalgebra.mp 𝒯.isCentralSubalgebra_span_setSum
  let A : Subalgebra ℂ (ZMod p → ℂ) := B.map Φ
  let H' : Subgroup (MulAut C_p) := (zmodUnitStab 𝒦).map (zmodMulAutHom p)
  have hrel_iff_aut := subalgLevelSetoid_zmodFourier_iff hζ 𝒯 hB
  have himg_class : ∀ (C : Set C_p) (_ : C ∈ (ofSubgroupAut H').superclasses) (a₀ : ZMod p),
      Multiplicative.ofAdd a₀ ∈ C →
      Multiplicative.ofAdd '' {b : ZMod p | (subalgLevelSetoid A) b a₀} = C :=
    fun C hC a₀ ha₀C ↦ by
      have hP_aut := (ofSubgroupAut H').isPartition_superclasses
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨φ, hφH, hφ_eq⟩ := (hrel_iff_aut a₀ b).mp ((subalgLevelSetoid A).symm hb)
        obtain ⟨K', hK', ha₀K', hyK'⟩ := (same_autSuperclass_iff_of_comm H').mpr ⟨φ, hφH, hφ_eq⟩
        rw [← ofSubgroupAut_superclasses] at hK'
        exact Setoid.eq_of_mem_eqv_class hP_aut.2 hK' ha₀K' hC ha₀C ▸ hyK'
      · intro hyC
        refine ⟨Multiplicative.toAdd y, (subalgLevelSetoid A).symm ((hrel_iff_aut a₀ _).mpr ?_),
          ofAdd_toAdd y⟩
        exact (same_autSuperclass_iff_of_comm H').mp
          ⟨C, by rwa [ofSubgroupAut_superclasses] at hC, ha₀C, hyC⟩
  have haut_eq_img : (ofSubgroupAut H').superclasses =
      Set.image Multiplicative.ofAdd '' (subalgLevelSetoid A).classes := by
    have hP_aut := (ofSubgroupAut H').isPartition_superclasses
    ext C
    simp only [Set.mem_image]
    constructor
    · intro hC
      obtain ⟨x₀, hx₀⟩ := (ofSubgroupAut H').nonempty_of_mem_superclasses hC
      refine ⟨{b : ZMod p | (subalgLevelSetoid A) b (Multiplicative.toAdd x₀)},
        ⟨Multiplicative.toAdd x₀, rfl⟩,
        himg_class C hC (Multiplicative.toAdd x₀) (by simpa using hx₀)⟩
    · rintro ⟨_, ⟨a₀, rfl⟩, rfl⟩
      obtain ⟨C₀, ⟨hC₀, ha₀C₀⟩, _⟩ := hP_aut.2 (Multiplicative.ofAdd a₀)
      exact (himg_class C₀ hC₀ a₀ ha₀C₀).symm ▸ hC₀
  have hcard_aut_le : Nat.card (ofSubgroupAut H').superclasses ≤ Nat.card 𝒦 := by
    have hcard_img : Nat.card (ofSubgroupAut H').superclasses =
        Nat.card (subalgLevelSetoid A).classes := by
      rw [haut_eq_img]
      exact Nat.card_image_of_injective (Set.image_injective.mpr Multiplicative.ofAdd.injective)
        (subalgLevelSetoid A).classes
    have hfin_A_le_B : Module.finrank ℂ A ≤ Module.finrank ℂ B := by
      have hrange : A.toSubmodule = LinearMap.range (Φ.toLinearMap.comp B.val.toLinearMap) := by
        ext f; simp [A]
      change Module.finrank ℂ A.toSubmodule ≤ Module.finrank ℂ B
      rw [hrange]
      exact LinearMap.finrank_range_le _
    have hfin_B_le_K : Module.finrank ℂ B ≤ Nat.card 𝒦 := by
      let _ : Fintype 𝒦 := Fintype.ofFinite 𝒦
      change Module.finrank ℂ B.toSubmodule ≤ Nat.card 𝒦
      rw [hB]
      calc
        Module.finrank ℂ (Submodule.span ℂ (setSum ℂ '' 𝒦))
          ≤ (Set.toFinset (setSum ℂ '' 𝒦)).card := finrank_span_le_card _
        _ ≤ (Set.toFinset 𝒦).card := by rw [Set.toFinset_image]; exact Finset.card_image_le
        _ = Nat.card 𝒦 := by rw [Set.toFinset_card, Nat.card_eq_fintype_card]
    exact hcard_img ▸ (card_subalgLevelSetoid_classes_le_finrank A).trans
      (hfin_A_le_B.trans hfin_B_le_K)
  have href : ∀ C ∈ (ofSubgroupAut H').superclasses, ∃ K ∈ 𝒦, C ⊆ K := fun C hC ↦ by
    obtain ⟨x₀, hx₀C⟩ := (ofSubgroupAut H').nonempty_of_mem_superclasses hC
    obtain ⟨K, ⟨hK, hx₀K⟩, _⟩ := h𝒦.2 x₀
    refine ⟨K, hK, fun y hyC ↦ ?_⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := (same_autSuperclass_iff_of_comm H').mp
      ⟨C, by rwa [ofSubgroupAut_superclasses] at hC, hx₀C, hyC⟩
    exact hw K hK ▸ ⟨x₀, hx₀K, rfl⟩
  have hsup_eq : 𝒯.superclasses = (ofSubgroupAut H').superclasses :=
    (eq_of_refines_of_card_le (ofSubgroupAut H').isPartition_superclasses h𝒦 href
      hcard_aut_le).symm
  exact isAutomorphismOrbit_iff.mpr ⟨H', ext_superclasses hsup_eq⟩

/-- **Schur's prime-order classification**: if `G` is a finite group whose cardinality
`Nat.card G` is prime, then every supercharacter theory `𝒯` of `G` is an automorphism-orbit theory
`ofSubgroupAut H` for some `H : Subgroup (MulAut G)`. -/
theorem isAutomorphismOrbit_of_prime_card {G : Type u} [Group G] [Finite G]
    (hp : (Nat.card G).Prime) (𝒯 : SupercharacterTheory G) :
    𝒯.IsAutomorphismOrbit := by
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  let e : Multiplicative (ZMod (Nat.card G)) ≃* G := zmodCyclicMulEquiv (isCyclic_of_prime_card rfl)
  rw [← map_map_symm e 𝒯, isAutomorphismOrbit_map_iff]
  exact isAutomorphismOrbit_zmod_prime (Nat.card G) (𝒯.map e.symm)

end SchurPrimeOrder

/-! ### Sharpness counterexamples (under standard Lean axioms) on `C₄` and `C₄ × C₄` -/

section SharpnessCounterexamples

/-- For any nontrivial finite group `G`, the maximal supercharacter theory `maximal G` is never a
nontrivial $\Delta$-product, because `{1}ᶜ` is a single superclass so `maximal G` admits no proper
nontrivial supernormal subgroup. -/
theorem not_isNontrivialDeltaProduct_maximal {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    ¬ (maximal G).IsNontrivialDeltaProduct := by
  rw [isNontrivialDeltaProduct_iff_supernormal]
  rintro ⟨N, M, hNM, hN_bot, hM_top, hNT, _, -⟩
  obtain ⟨g, hgN, hg1⟩ := (Subgroup.bot_or_exists_ne_one N).resolve_left hN_bot
  have hcompl_mem : ({1} : Set G)ᶜ ∈ (maximal G).superclasses := by
    rw [maximal_superclasses]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hcompl_sub : ({1} : Set G)ᶜ ⊆ (N : Set G) :=
    isSupernormal_iff_forall_inter_nonempty_subset.mp hNT ({1} : Set G)ᶜ hcompl_mem ⟨g, hg1, hgN⟩
  apply hM_top
  rw [eq_top_iff]
  intro x _
  exact hNM (by by_cases hx1 : x = 1; exacts [hx1 ▸ N.one_mem, hcompl_sub hx1])

/-- On the cyclic group `Multiplicative (ZMod 4)` of order `4`, `maximal (Multiplicative (ZMod 4))`
is not an automorphism-orbit theory. -/
theorem not_isAutomorphismOrbit_maximal_zmod4 :
    ¬ (maximal (Multiplicative (ZMod 4))).IsAutomorphismOrbit := by
  rw [isAutomorphismOrbit_iff]
  rintro ⟨H, hEq⟩
  let g₁ : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  let g₂ : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
  have hsame : ∃ K ∈ (ofSubgroupAut H).superclasses, g₁ ∈ K ∧ g₂ ∈ K := by
    rw [← hEq, maximal_superclasses]
    exact ⟨({1} : Set (Multiplicative (ZMod 4)))ᶜ,
      Set.mem_insert_of_mem _ (Set.mem_singleton _), by decide, by decide⟩
  rw [ofSubgroupAut_superclasses, same_autSuperclass_iff_of_comm] at hsame
  obtain ⟨φ, _, hφ⟩ := hsame
  have hsq : φ (g₁ * g₁) = 1 := by rw [map_mul, hφ]; decide
  exact (by decide : g₁ * g₁ ≠ 1) (φ.injective (hsq.trans (map_one φ).symm))

/-- On the cyclic group `Multiplicative (ZMod 4)` of order `4`, `maximal (Multiplicative (ZMod 4))`
is not a nontrivial direct-product theory. -/
theorem not_isNontrivialDirectProduct_maximal_zmod4 :
    ¬ (maximal (Multiplicative (ZMod 4))).IsNontrivialDirectProduct := by
  have h2 : IsPGroup 2 (Multiplicative (ZMod 4)) :=
    IsPGroup.of_card (show Nat.card (Multiplicative (ZMod 4)) = 2 ^ 2 by
      rw [Nat.card_eq_fintype_card]; decide)
  exact not_isNontrivialDirectProduct_of_isCyclic_of_isPGroup h2 _

/-- On the cyclic group `Multiplicative (ZMod 4)` of order `4`, `maximal (Multiplicative (ZMod 4))`
is not a nontrivial $\Delta$-product. -/
theorem not_isNontrivialDeltaProduct_maximal_zmod4 :
    ¬ (maximal (Multiplicative (ZMod 4))).IsNontrivialDeltaProduct :=
  not_isNontrivialDeltaProduct_maximal

/-- **Sharpness of `𝒯 ≠ maximal G`**: on the nontrivial cyclic group `Multiplicative (ZMod 4)`,
`maximal (Multiplicative (ZMod 4))` is neither an automorphism-orbit theory, nor a nontrivial
direct-product theory, nor a nontrivial $\Delta$-product. -/
theorem maximal_zmod4_sharpness :
    ¬ (maximal (Multiplicative (ZMod 4))).IsAutomorphismOrbit ∧
      ¬ (maximal (Multiplicative (ZMod 4))).IsNontrivialDirectProduct ∧
      ¬ (maximal (Multiplicative (ZMod 4))).IsNontrivialDeltaProduct :=
  ⟨not_isAutomorphismOrbit_maximal_zmod4,
    not_isNontrivialDirectProduct_maximal_zmod4,
    not_isNontrivialDeltaProduct_maximal_zmod4⟩

/-! #### Wielandt's rook theory on `Multiplicative (ZMod 4) × Multiplicative (ZMod 4)` -/

private abbrev rookGroup : Type := Multiplicative (ZMod 4) × Multiplicative (ZMod 4)

private def rookK0 : Set rookGroup := {(1 : rookGroup)}

private def rookK1 : Set rookGroup :=
  {p : rookGroup | (p.1 ≠ 1 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 ≠ 1)}

private def rookK2 : Set rookGroup :=
  {p : rookGroup | p.1 ≠ 1 ∧ p.2 ≠ 1}

private def rookClasses : Set (Set rookGroup) := {rookK0, rookK1, rookK2}

private theorem isPartition_rookClasses : Setoid.IsPartition rookClasses := by
  refine ⟨?_, fun p ↦ ?_⟩
  · rintro (h | h | h)
    · exact (Set.singleton_nonempty _).ne_empty h.symm
    · have hm : (Multiplicative.ofAdd (1 : ZMod 4), (1 : Multiplicative (ZMod 4))) ∈ rookK1 :=
        Or.inl ⟨by decide, rfl⟩
      rw [← h] at hm; exact hm
    · have hm : (Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (1 : ZMod 4)) ∈ rookK2 :=
        ⟨by decide, by decide⟩
      rw [← Set.mem_singleton_iff.mp h] at hm; exact hm
  · by_cases h1 : p.1 = 1 <;> by_cases h2 : p.2 = 1
    · refine ⟨rookK0, ⟨Or.inl rfl, Prod.ext h1 h2⟩, ?_⟩
      rintro C ⟨rfl | rfl | rfl, hpC⟩
      · rfl
      · rcases hpC with ⟨hne, _⟩ | ⟨_, hne⟩ <;> exact False.elim (by tauto)
      · exact False.elim (hpC.1 h1)
    · refine ⟨rookK1, ⟨Or.inr (Or.inl rfl), Or.inr ⟨h1, h2⟩⟩, ?_⟩
      rintro C ⟨rfl | rfl | rfl, hpC⟩
      · exact False.elim (h2 (congrArg Prod.snd hpC))
      · rfl
      · exact False.elim (hpC.1 h1)
    · refine ⟨rookK1, ⟨Or.inr (Or.inl rfl), Or.inl ⟨h1, h2⟩⟩, ?_⟩
      rintro C ⟨rfl | rfl | rfl, hpC⟩
      · exact False.elim (h1 (congrArg Prod.fst hpC))
      · rfl
      · exact False.elim (hpC.2 h2)
    · refine ⟨rookK2, ⟨Or.inr (Or.inr rfl), ⟨h1, h2⟩⟩, ?_⟩
      rintro C ⟨rfl | rfl | rfl, hpC⟩
      · exact False.elim (h1 (congrArg Prod.fst hpC))
      · rcases hpC with ⟨_, heq⟩ | ⟨heq, _⟩ <;> exact False.elim (by tauto)
      · rfl

private theorem setSum_subgroup_sq {A : Type*} [Group A] [Finite A] (H : Subgroup A) :
    setSum ℂ (H : Set A) * setSum ℂ (H : Set A) = (Nat.card H : ℂ) • setSum ℂ (H : Set A) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype H := Fintype.ofFinite H
  ext g
  rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_setSum]
  have hmul : (setSum ℂ (H : Set A) * setSum ℂ (H : Set A)).coeff g =
      ∑ h : H, (setSum ℂ (H : Set A)).coeff ((h : A)⁻¹ * g) := by
    rw [setSum_def ℂ (H : Set A), Finset.sum_mul, MonoidAlgebra.coeff_sum, sum_apply]
    refine Finset.sum_bij (fun x _ ↦ ⟨x, Set.mem_toFinset.mp ‹x ∈ _›⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun h _ ↦ ⟨h.val, Set.mem_toFinset.mpr h.property, rfl⟩) fun x _ ↦ ?_
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul]
  rw [hmul]
  by_cases hg : g ∈ (H : Set A)
  · rw [ite_eq_left hg, mul_one]
    have hall : ∀ h : H, (setSum ℂ (H : Set A)).coeff ((h : A)⁻¹ * g) = 1 := fun h ↦ by
      rw [coeff_setSum, ite_eq_left (SetLike.mem_coe.mpr (H.mul_mem (H.inv_mem h.property) hg))]
    simp [hall, Nat.card_eq_fintype_card]
  · rw [ite_eq_right hg, mul_zero]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    rw [coeff_setSum, ite_eq_right]
    exact fun hmem ↦ hg (by simpa using H.mul_mem h.property hmem)

private theorem mul_setSum_univ {A : Type*} [Group A] [Fintype A] (x : MonoidAlgebra ℂ A) :
    x * setSum ℂ (Set.univ : Set A) =
      (∑ a : A, x.coeff a) • setSum ℂ (Set.univ : Set A) := by
  induction x using MonoidAlgebra.induction_on with
  | of h =>
    ext g
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul,
      MonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_setSum, coeff_setSum,
      ite_eq_left (Set.mem_univ _), ite_eq_left (Set.mem_univ _), mul_one]
    simp [MonoidAlgebra.coeff_single]
  | add x y hx hy => simp [add_mul, hx, hy, Finset.sum_add_distrib, add_smul]
  | smul c x hx => simp [hx, ← Finset.mul_sum, mul_smul]

private theorem exists_wielandtRookZMod4 :
    ∃ 𝒯 : SupercharacterTheory rookGroup, 𝒯.superclasses = rookClasses := by
  classical
  rw [exists_supercharacterTheory_iff_isCentralSubalgebra isPartition_rookClasses,
    isCentralSubalgebra_iff]
  let V := Submodule.span ℂ (setSum ℂ '' rookClasses)
  have hcenter : V ≤ (Subalgebra.center ℂ (MonoidAlgebra ℂ rookGroup)).toSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨C, _, rfl⟩
    change setSum ℂ C ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ rookGroup)
    rw [setSum_mem_center_iff]
    exact fun g hg h ↦ by simpa [mul_comm, mul_left_comm] using hg
  have hone : (1 : MonoidAlgebra ℂ rookGroup) ∈ V := by
    rw [← map_one (MonoidAlgebra.of ℂ rookGroup), ← setSum_singleton ℂ (1 : rookGroup)]
    exact Submodule.subset_span ⟨rookK0, Or.inl rfl, rfl⟩
  let H₁ : Subgroup rookGroup := MonoidHom.range (MonoidHom.inl _ _)
  let H₂ : Subgroup rookGroup := MonoidHom.range (MonoidHom.inr _ _)
  let U : Set rookGroup := Set.univ
  let S : MonoidAlgebra ℂ rookGroup := setSum ℂ (H₁ : Set rookGroup) + setSum ℂ (H₂ : Set rookGroup)
  have hH₁_mem : ∀ p : rookGroup, p ∈ (H₁ : Set rookGroup) ↔ p.2 = 1 := fun p ↦
    ⟨fun ⟨a, ha⟩ ↦ congrArg Prod.snd ha.symm, fun hp2 ↦ ⟨p.1, Prod.ext rfl hp2.symm⟩⟩
  have hH₂_mem : ∀ p : rookGroup, p ∈ (H₂ : Set rookGroup) ↔ p.1 = 1 := fun p ↦
    ⟨fun ⟨b, hb⟩ ↦ congrArg Prod.fst hb.symm, fun hp1 ↦ ⟨p.2, Prod.ext hp1.symm rfl⟩⟩
  have hU_mem_V : setSum ℂ U ∈ V := by
    rw [mem_span_setSum_iff isPartition_rookClasses]
    intro _ _ g _ h _
    rw [coeff_setSum, coeff_setSum, ite_eq_left (Set.mem_univ g), ite_eq_left (Set.mem_univ h)]
  have hK0_eq : setSum ℂ rookK0 = 1 := by rw [rookK0, setSum_singleton, map_one]
  have hK1_eq : setSum ℂ rookK1 = S - (2 : ℂ) • (1 : MonoidAlgebra ℂ rookGroup) := by
    ext ⟨a, b⟩
    simp only [S, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_smul,
      sub_apply, add_apply, smul_apply, smul_eq_mul,
      MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      coeff_setSum, hH₁_mem, hH₂_mem, rookK1, Set.mem_ofPred_eq]
    by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [ha, hb]; norm_num
  have hK2_eq : setSum ℂ rookK2 = setSum ℂ U - S + 1 := by
    ext ⟨a, b⟩
    simp only [S, U, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, add_apply,
      sub_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      coeff_setSum, Set.mem_univ, ite_true, hH₁_mem, hH₂_mem, rookK2, Set.mem_ofPred_eq]
    by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> simp [ha, hb]
  have hS_mem_V : S ∈ V := by
    have hK1_V : setSum ℂ rookK1 ∈ V := Submodule.subset_span ⟨rookK1, Or.inr (Or.inl rfl), rfl⟩
    rw [show S = setSum ℂ rookK1 + (2 : ℂ) • (1 : MonoidAlgebra ℂ rookGroup) by
      rw [hK1_eq, sub_add_cancel]]
    exact V.add_mem hK1_V (V.smul_mem 2 hone)
  have hH₁_card : Nat.card H₁ = 4 := by
    have heq : Multiplicative (ZMod 4) ≃ H₁ :=
      ⟨fun a ↦ ⟨(a, 1), a, rfl⟩, fun x ↦ x.val.1, fun _ ↦ rfl,
        fun ⟨_, a, ha⟩ ↦ Subtype.ext (by subst ha; rfl)⟩
    rw [← Nat.card_congr heq, Nat.card_eq_fintype_card]; decide
  have hH₂_card : Nat.card H₂ = 4 := by
    have heq : Multiplicative (ZMod 4) ≃ H₂ :=
      ⟨fun b ↦ ⟨(1, b), b, rfl⟩, fun x ↦ x.val.2, fun _ ↦ rfl,
        fun ⟨_, b, hb⟩ ↦ Subtype.ext (by subst hb; rfl)⟩
    rw [← Nat.card_congr heq, Nat.card_eq_fintype_card]; decide
  have hH₁_mul_H₂ : setSum ℂ (H₁ : Set rookGroup) * setSum ℂ (H₂ : Set rookGroup) = setSum ℂ U := by
    ext ⟨a, b⟩
    rw [coeff_setSum, ite_eq_left (Set.mem_univ _), setSum_def ℂ (H₁ : Set rookGroup),
      Finset.sum_mul, MonoidAlgebra.coeff_sum, sum_apply]
    have hmem : ((a, 1) : rookGroup) ∈ (H₁ : Set rookGroup).toFinset :=
      Set.mem_toFinset.mpr ⟨a, rfl⟩
    rw [Finset.sum_eq_single (a, 1)]
    · rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul, coeff_setSum,
        ite_eq_left]
      exact ⟨b, Prod.ext (inv_mul_cancel a).symm (by simp)⟩
    · intro x hx hne
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul, coeff_setSum,
        ite_eq_right]
      obtain ⟨x₁, rfl⟩ := Set.mem_toFinset.mp hx
      intro hy
      have hx1 : x₁⁻¹ * a = 1 := (hH₂_mem _).mp hy
      exact hne (Prod.ext (mul_left_cancel (hx1.trans (inv_mul_cancel x₁).symm)).symm rfl)
    · exact fun h ↦ absurd hmem h
  have hS_sq : S * S = (4 : ℂ) • S + (2 : ℂ) • setSum ℂ U := by
    have hcomm : setSum ℂ (H₂ : Set rookGroup) * setSum ℂ (H₁ : Set rookGroup) = setSum ℂ U := by
      rw [mul_comm, hH₁_mul_H₂]
    have h1_sq : setSum ℂ (H₁ : Set rookGroup) * setSum ℂ (H₁ : Set rookGroup) =
        (4 : ℂ) • setSum ℂ (H₁ : Set rookGroup) := by rw [setSum_subgroup_sq H₁, hH₁_card]; norm_num
    have h2_sq : setSum ℂ (H₂ : Set rookGroup) * setSum ℂ (H₂ : Set rookGroup) =
        (4 : ℂ) • setSum ℂ (H₂ : Set rookGroup) := by rw [setSum_subgroup_sq H₂, hH₂_card]; norm_num
    simp only [S, add_mul, mul_add, h1_sq, h2_sq, hH₁_mul_H₂, hcomm]; module
  let W : Submodule ℂ (MonoidAlgebra ℂ rookGroup) := Submodule.span ℂ {1, S, setSum ℂ U}
  have hVW : V = W := le_antisymm
    (Submodule.span_le.mpr <| by
      rintro _ ⟨C, rfl | rfl | rfl, rfl⟩
      · rw [hK0_eq]; exact Submodule.subset_span (by simp)
      · rw [hK1_eq]; exact W.sub_mem (Submodule.subset_span (by simp))
          (W.smul_mem 2 (Submodule.subset_span (by simp)))
      · rw [hK2_eq]; exact W.add_mem
          (W.sub_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)))
          (Submodule.subset_span (by simp)))
    (Submodule.span_le.mpr <| by
      rintro x (rfl | rfl | rfl)
      · exact hone
      · exact hS_mem_V
      · exact hU_mem_V)
  refine ⟨hcenter, hone, ?_⟩
  change ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V
  rw [hVW]
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem u hu =>
    induction hy using Submodule.span_induction with
    | mem v hv =>
      have hU_W : setSum ℂ U ∈ W := Submodule.subset_span (by simp)
      have hS_W : S ∈ W := Submodule.subset_span (by simp)
      have h1_W : (1 : MonoidAlgebra ℂ rookGroup) ∈ W := Submodule.subset_span (by simp)
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · simpa using h1_W
      · simpa using hS_W
      · simpa using hU_W
      · simpa using hS_W
      · rw [hS_sq]; exact W.add_mem (W.smul_mem 4 hS_W) (W.smul_mem 2 hU_W)
      · rw [mul_setSum_univ]; exact W.smul_mem _ hU_W
      · simpa using hU_W
      · rw [mul_comm, mul_setSum_univ]; exact W.smul_mem _ hU_W
      · rw [mul_setSum_univ]; exact W.smul_mem _ hU_W
    | zero => rw [mul_zero]; exact W.zero_mem
    | add _ _ _ _ hy₁ hy₂ => rw [mul_add]; exact W.add_mem hy₁ hy₂
    | smul c _ _ hy₁ => rw [mul_smul_comm]; exact W.smul_mem c hy₁
  | zero => rw [zero_mul]; exact W.zero_mem
  | add _ _ _ _ hx₁ hx₂ => rw [add_mul]; exact W.add_mem hx₁ hx₂
  | smul c _ _ hx₁ => rw [smul_mul_assoc]; exact W.smul_mem c hx₁

/-- **Wielandt's rook supercharacter theory** on
`Multiplicative (ZMod 4) × Multiplicative (ZMod 4)`, whose three superclasses are `{(1, 1)}`, the
`6` non-identity axial elements `((C₄ \ {1}) × {1}) ∪ ({1} × (C₄ \ {1}))`, and the `9` off-axial
elements `(C₄ \ {1}) × (C₄ \ {1})`. -/
noncomputable def wielandtRookZMod4 :
    SupercharacterTheory (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) :=
  exists_wielandtRookZMod4.choose

/-- Superclass partition of `SupercharacterTheory.wielandtRookZMod4`. -/
@[simp, grind =]
theorem wielandtRookZMod4_superclasses :
    wielandtRookZMod4.superclasses =
      {{(1 : Multiplicative (ZMod 4) × Multiplicative (ZMod 4))},
        {p | (p.1 ≠ 1 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 ≠ 1)},
        {p | p.1 ≠ 1 ∧ p.2 ≠ 1}} :=
  exists_wielandtRookZMod4.choose_spec

/-- `wielandtRookZMod4` has exactly `3` superclasses. -/
theorem card_superclasses_wielandtRookZMod4 :
    Nat.card wielandtRookZMod4.superclasses = 3 := by
  classical
  have h01 : rookK0 ≠ rookK1 := fun h ↦ by
    have hm : (1 : rookGroup) ∈ rookK0 := Set.mem_singleton (1 : rookGroup)
    rw [h] at hm
    rcases hm with ⟨hne, _⟩ | ⟨_, hne⟩ <;> exact hne rfl
  have h02 : rookK0 ≠ rookK2 := fun h ↦ by
    have hm : (1 : rookGroup) ∈ rookK0 := Set.mem_singleton (1 : rookGroup)
    rw [h] at hm; exact hm.1 rfl
  have h12 : rookK1 ≠ rookK2 := fun h ↦ by
    have hm : (Multiplicative.ofAdd (1 : ZMod 4), (1 : Multiplicative (ZMod 4))) ∈ rookK1 :=
      Or.inl ⟨by decide, rfl⟩
    rw [h] at hm; exact hm.2 rfl
  have hsup : wielandtRookZMod4.superclasses = {rookK0, rookK1, rookK2} :=
    wielandtRookZMod4_superclasses
  rw [hsup, Nat.card_eq_fintype_card, ← Set.toFinset_card]
  simp only [Set.toFinset_insert, Set.toFinset_singleton]
  rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

/-- `wielandtRookZMod4` is strictly distinct from the maximal supercharacter theory on
`Multiplicative (ZMod 4) × Multiplicative (ZMod 4)`. -/
theorem wielandtRookZMod4_ne_maximal :
    wielandtRookZMod4 ≠
      maximal (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) := by
  intro hEq
  have hcard := congrArg (fun 𝒯 ↦ Nat.card 𝒯.superclasses) hEq
  rw [card_superclasses_wielandtRookZMod4, card_superclasses_maximal] at hcard
  omega

/-- `wielandtRookZMod4` is not an automorphism-orbit supercharacter theory, since its axial
superclass contains elements of orders `4` and `2`. -/
theorem not_isAutomorphismOrbit_wielandtRookZMod4 :
    ¬ wielandtRookZMod4.IsAutomorphismOrbit := by
  rw [isAutomorphismOrbit_iff]
  rintro ⟨H, hEq⟩
  let p₁ : rookGroup := (Multiplicative.ofAdd 1, 1)
  let p₂ : rookGroup := (Multiplicative.ofAdd 2, 1)
  have hsame : ∃ K ∈ (ofSubgroupAut H).superclasses, p₁ ∈ K ∧ p₂ ∈ K := by
    rw [← hEq, wielandtRookZMod4_superclasses]
    exact ⟨{p | (p.1 ≠ 1 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 ≠ 1)},
      Or.inr (Or.inl rfl), Or.inl ⟨by decide, rfl⟩, Or.inl ⟨by decide, rfl⟩⟩
  rw [ofSubgroupAut_superclasses, same_autSuperclass_iff_of_comm] at hsame
  obtain ⟨φ, _, hφ⟩ := hsame
  have hsq : φ (p₁ * p₁) = 1 := by rw [map_mul, hφ]; decide
  exact (by decide : p₁ * p₁ ≠ 1) (φ.injective (hsq.trans (map_one φ).symm))

private theorem two_le_card_superclasses_of_nontrivial {H : Type*} [Group H] [Finite H]
    [Nontrivial H] (𝒮 : SupercharacterTheory H) :
    2 ≤ Nat.card 𝒮.superclasses := by
  obtain ⟨h, hh⟩ := exists_ne (1 : H)
  obtain ⟨K, ⟨hK, hhK⟩, _⟩ := 𝒮.isPartition_superclasses.2 h
  have hne : (⟨{1}, 𝒮.singleton_one_mem_superclasses⟩ : 𝒮.superclasses) ≠ ⟨K, hK⟩ := fun hEq ↦ by
    have hK1 : ({1} : Set H) = K := congrArg Subtype.val hEq
    exact hh (Set.mem_singleton_iff.mp (hK1 ▸ hhK))
  have : Nontrivial 𝒮.superclasses := ⟨⟨_, _, hne⟩⟩
  exact Finite.one_lt_card

/-- `wielandtRookZMod4` is not a nontrivial direct-product theory, since any nontrivial direct
product has at least `2 * 2 = 4 > 3` superclasses. -/
theorem not_isNontrivialDirectProduct_wielandtRookZMod4 :
    ¬ wielandtRookZMod4.IsNontrivialDirectProduct := by
  rw [isNontrivialDirectProduct_iff]
  rintro ⟨H₁, H₂, _, _, e, 𝒯₁, 𝒯₂, hEq⟩
  have h1 : 2 ≤ Nat.card 𝒯₁.superclasses := two_le_card_superclasses_of_nontrivial 𝒯₁
  have h2 : 2 ≤ Nat.card 𝒯₂.superclasses := two_le_card_superclasses_of_nontrivial 𝒯₂
  have hcard := congrArg (fun 𝒯 ↦ Nat.card 𝒯.superclasses) hEq
  rw [card_superclasses_wielandtRookZMod4, map_superclasses,
    Nat.card_image_of_injective (Set.image_injective.mpr e.injective),
    ← Nat.card_congr (prodSuperclassesEquiv 𝒯₁ 𝒯₂), Nat.card_prod] at hcard
  nlinarith

/-- `wielandtRookZMod4` is not a nontrivial $\Delta$-product, since `wielandtRookZMod4` admits no
proper nontrivial supernormal subgroup. -/
theorem not_isNontrivialDeltaProduct_wielandtRookZMod4 :
    ¬ wielandtRookZMod4.IsNontrivialDeltaProduct := by
  rw [isNontrivialDeltaProduct_iff_supernormal]
  rintro ⟨N, M, hNM, hN_bot, hM_top, hNT, _, -⟩
  have hN_top : N ≠ ⊤ := fun htop ↦ hM_top (top_unique (htop ▸ hNM))
  have hsup : wielandtRookZMod4.superclasses = {rookK0, rookK1, rookK2} :=
    wielandtRookZMod4_superclasses
  have hK1_mem : rookK1 ∈ wielandtRookZMod4.superclasses := hsup ▸ Or.inr (Or.inl rfl)
  have hK2_mem : rookK2 ∈ wielandtRookZMod4.superclasses := hsup ▸ Or.inr (Or.inr rfl)
  have hK1_not_sub : ¬ rookK1 ⊆ (N : Set rookGroup) := fun hsub ↦ hN_top <| by
    rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    have ha : ((a, 1) : rookGroup) ∈ N := by
      by_cases ha1 : a = 1
      · rw [ha1]; exact N.one_mem
      · exact hsub (Or.inl ⟨ha1, rfl⟩)
    have hb : ((1, b) : rookGroup) ∈ N := by
      by_cases hb1 : b = 1
      · rw [hb1]; exact N.one_mem
      · exact hsub (Or.inr ⟨rfl, hb1⟩)
    simpa using N.mul_mem ha hb
  have hK1_disj : Disjoint rookK1 (N : Set rookGroup) :=
    (wielandtRookZMod4.subset_or_disjoint_of_isSupernormal hNT hK1_mem).resolve_left hK1_not_sub
  have hK2_not_sub : ¬ rookK2 ⊆ (N : Set rookGroup) := fun hsub ↦ by
    let x : rookGroup := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
    let y : rookGroup := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 3)
    have hxN : x ∈ N := hsub ⟨by decide, by decide⟩
    have hyN : y ∈ N := hsub ⟨by decide, by decide⟩
    have hxyK1 : x * y ∈ rookK1 := Or.inl ⟨by decide, by decide⟩
    exact Set.disjoint_left.mp hK1_disj hxyK1 (N.mul_mem hxN hyN)
  have hK2_disj : Disjoint rookK2 (N : Set rookGroup) :=
    (wielandtRookZMod4.subset_or_disjoint_of_isSupernormal hNT hK2_mem).resolve_left hK2_not_sub
  obtain ⟨p, hpN, hp1⟩ := (Subgroup.bot_or_exists_ne_one N).resolve_left hN_bot
  by_cases hp_fst : p.1 = 1
  · have hp_snd : p.2 ≠ 1 := fun h2 ↦ hp1 (Prod.ext hp_fst h2)
    exact Set.disjoint_left.mp hK1_disj (Or.inr ⟨hp_fst, hp_snd⟩) hpN
  · by_cases hp_snd : p.2 = 1
    · exact Set.disjoint_left.mp hK1_disj (Or.inl ⟨hp_fst, hp_snd⟩) hpN
    · exact Set.disjoint_left.mp hK2_disj ⟨hp_fst, hp_snd⟩ hpN

/-- The direct product `Multiplicative (ZMod 4) × Multiplicative (ZMod 4)` is not cyclic. -/
theorem not_isCyclic_prod_zmod4 :
    ¬ IsCyclic (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) := by
  intro hcyc
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard
    (α := Multiplicative (ZMod 4) × Multiplicative (ZMod 4))
  have hcard : Nat.card (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) = 16 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hpow4 : ∀ p : Multiplicative (ZMod 4) × Multiplicative (ZMod 4), p ^ 4 = 1 := by decide
  have hdvd : 16 ∣ 4 := by
    rw [← hcard, ← hg]
    exact orderOf_dvd_iff_pow_eq_one.mpr (hpow4 g)
  omega

/-- **Sharpness of `[IsCyclic G]` among finite abelian groups**: on the non-cyclic finite abelian
group `Multiplicative (ZMod 4) × Multiplicative (ZMod 4)`, Wielandt's rook supercharacter theory
`wielandtRookZMod4` satisfies `wielandtRookZMod4 ≠ maximal _` yet is neither an automorphism-orbit
theory, nor a nontrivial direct-product theory, nor a nontrivial $\Delta$-product. -/
theorem wielandtRookZMod4_sharpness :
    ¬ IsCyclic (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) ∧
      wielandtRookZMod4 ≠ maximal (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) ∧
      ¬ wielandtRookZMod4.IsAutomorphismOrbit ∧
      ¬ wielandtRookZMod4.IsNontrivialDirectProduct ∧
      ¬ wielandtRookZMod4.IsNontrivialDeltaProduct :=
  ⟨not_isCyclic_prod_zmod4,
    wielandtRookZMod4_ne_maximal,
    not_isAutomorphismOrbit_wielandtRookZMod4,
    not_isNontrivialDirectProduct_wielandtRookZMod4,
    not_isNontrivialDeltaProduct_wielandtRookZMod4⟩

end SharpnessCounterexamples

/-! ### Leung--Man and Hendrickson cyclic classification and corollaries -/

section ClassificationAndCorollaries

/-- **Leung--Man and Hendrickson classification of supercharacter theories of finite cyclic groups**
(Leung--Man 1996, 1998; Hendrickson 2012): for any nontrivial finite cyclic group `G` and any
supercharacter theory `𝒯` of `G` distinct from `SupercharacterTheory.maximal G`, `𝒯` is an
automorphism-orbit theory, a nontrivial direct-product theory, or a nontrivial $\Delta$-product. -/
theorem leungMan_hendrickson_cyclic_classification
    {G : Type u} [Group G] [Finite G] [IsCyclic G] [Nontrivial G]
    (𝒯 : SupercharacterTheory G) (h𝒯 : 𝒯 ≠ SupercharacterTheory.maximal G) :
    𝒯.IsAutomorphismOrbit ∨ 𝒯.IsNontrivialDirectProduct ∨ 𝒯.IsNontrivialDeltaProduct := by
  let n := Nat.card G
  have _ : NeZero n := ⟨Nat.card_pos.ne'⟩
  let e : Multiplicative (ZMod n) ≃* G := zmodCyclicMulEquiv ‹IsCyclic G›
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have _ : Nontrivial (Multiplicative (ZMod n)) :=
    ⟨⟨e.symm g₀, 1, fun h ↦ hg₀ (e.symm.injective (h.trans (map_one e.symm).symm))⟩⟩
  have hmap_ne : 𝒯.map e.symm ≠ SupercharacterTheory.maximal (Multiplicative (ZMod n)) :=
    fun hEq ↦ h𝒯 (by rw [← map_map_symm e 𝒯, hEq, map_maximal])
  rw [← map_map_symm e 𝒯, isAutomorphismOrbit_map_iff, isNontrivialDirectProduct_map_iff,
    isNontrivialDeltaProduct_map_iff]
  exact zmod_cyclic_classification n (𝒯.map e.symm) hmap_ne

/-- **Classification of supercharacter theories of arbitrary finite cyclic groups**: for any finite
cyclic group `G` and any supercharacter theory `𝒯` of `G` with `𝒯 ≠ coarsest G`, `𝒯` is an
automorphism-orbit theory, a nontrivial direct-product theory, or a nontrivial $\Delta$-product. -/
theorem cyclic_classification_of_ne_coarsest
    {G : Type u} [Group G] [Finite G] [IsCyclic G]
    (𝒯 : SupercharacterTheory G) (h𝒯 : 𝒯 ≠ SupercharacterTheory.coarsest G) :
    𝒯.IsAutomorphismOrbit ∨ 𝒯.IsNontrivialDirectProduct ∨ 𝒯.IsNontrivialDeltaProduct := by
  by_cases hnt : Nontrivial G
  · rw [coarsest_eq_maximal] at h𝒯
    exact leungMan_hendrickson_cyclic_classification 𝒯 h𝒯
  · have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnt
    rw [coarsest_eq_minimal] at h𝒯
    exact False.elim (h𝒯 (eq_minimal_of_subsingleton 𝒯))

/-- **Classification of supercharacter theories of finite cyclic $p$-groups** (Pöschel 1974;
Hendrickson 2012): for any prime `p`, any nontrivial finite cyclic $p$-group `G`, and any
supercharacter theory `𝒯` of `G` distinct from `SupercharacterTheory.maximal G`, either `𝒯` is an
automorphism-orbit theory or `𝒯` is a nontrivial $\Delta$-product. -/
theorem cyclic_pGroup_classification
    {G : Type u} [Group G] [Finite G] [IsCyclic G] [Nontrivial G]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (𝒯 : SupercharacterTheory G) (h𝒯 : 𝒯 ≠ SupercharacterTheory.maximal G) :
    𝒯.IsAutomorphismOrbit ∨ 𝒯.IsNontrivialDeltaProduct := by
  rcases leungMan_hendrickson_cyclic_classification 𝒯 h𝒯 with hAut | hProd | hDelta
  · exact Or.inl hAut
  · exact False.elim (not_isNontrivialDirectProduct_of_isCyclic_of_isPGroup hG 𝒯 hProd)
  · exact Or.inr hDelta

end ClassificationAndCorollaries

end SupercharacterTheory

end PaperLib.RepresentationTheory.Rep.Supercharacter
