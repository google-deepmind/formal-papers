module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MazurTorsion

import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated

/-!
# Consequences of Mazur's Rational Torsion Theorem and Additive `ℓ`-Cyclicity

This module develops two (under standard Lean axioms) algebraic toolkits alongside the fine
structural consequences of
Mazur's rational torsion theorem (`mazur_torsion`) for elliptic curves over `ℚ`:

1. **Additive `ℓ`-cyclicity, local-to-global cyclicity, and two-fiber divisibility (in Lean with
   standard axioms):**
   the predicate `IsAddLCyclic ℓ G` asserting cyclicity of the `ℓ`-primary component
   `AddCommGroup.primaryComponent G ℓ`, its functorial permanence under equivalences, injections,
   and finite-group surjections, its `ℓ`-torsion cardinality characterization
   `|G[ℓ]| ≤ ℓ`, squarefree `ℓ`-part sufficiency, local-to-global cyclicity for finite abelian
   groups, concrete `[Nontrivial]` positive and negative witnesses, and the two-fiber
   good-reduction torsion divisibility bound `|T| ∣ gcd(|F₁|, |F₂|)`.
2. **Fine structure of `IsMazurTorsionGroup` and canonical elliptic-curve splitting (in Lean with
   standard axioms):**
   exact element-order membership in `mazurCyclicOrders`, universal exponent `2520`, odd-prime
   `p`-cyclicity, exact characterization of non-cyclic Mazur groups as the four bicyclic types,
   cyclicity criteria when `4 ∤ |G|` or `Odd |G|`, sharp `2`-torsion, odd-prime `p`-torsion,
   and `p ≥ 11` vanishing bounds, ambient-group torsion bridges, and the canonical (Lean with
   standard axioms)
   Mordell–Weil splitting `nonempty_addEquiv_fin_finrank_prod_torsion_point` for elliptic curves
   over `ℚ` via TauCeti's `WeierstrassCurve.Affine.fg_point_of_numberField`.
3. **`@[megatheorem_corollary]` consequences of `mazur_torsion`:**
   instantiation of the fine-structure theorems for `W(ℚ)_tors` of every elliptic curve `W` over
   `ℚ` (`mazur_torsion_fine_structure`).

## Main declarations

All declarations live in `namespace TauCeti.AlgebraicGeometry.AbelianVariety`:

* `IsAddLCyclic`, `isAddLCyclic_iff`, `IsAddCyclic.isAddLCyclic`,
  `isAddLCyclic_of_subsingleton`, `isAddLCyclic_zmod`, `AddEquiv.isAddLCyclic_iff`,
  `IsAddLCyclic.of_injective`, `isAddLCyclic_iff_card_ker_nsmul_le`,
  `IsAddLCyclic.of_surjective`, `not_isAddLCyclic_prod_zmod`,
  `isAddLCyclic_of_not_sq_dvd_card`, `isAddCyclic_iff_forall_isAddLCyclic`,
  `isAddLCyclic_zmod_six`, `not_isAddLCyclic_two_zmod_two_prod`, and
  `natCard_dvd_gcd_of_two_injective_homs`: proved under standard Lean axioms, additive
  `ℓ`-cyclicity API, local-to-global cyclicity, witnesses, and two-fiber
  divisibility bound.
* `IsMazurTorsionGroup.addOrderOf_mem_mazurCyclicOrders`,
  `IsMazurTorsionGroup.nsmul_2520_eq_zero`, `IsMazurTorsionGroup.isAddLCyclic_of_odd_prime`,
  `IsMazurTorsionGroup.not_isAddCyclic_iff`,
  `IsMazurTorsionGroup.isAddCyclic_of_not_four_dvd_natCard`,
  `IsMazurTorsionGroup.isAddCyclic_of_odd_natCard`,
  `IsMazurTorsionGroup.natCard_torsionBy_two_le_four`,
  `IsMazurTorsionGroup.natCard_torsionBy_odd_prime_le`,
  `IsMazurTorsionGroup.subsingleton_torsionBy_of_prime_ge_eleven`,
  `addOrderOf_mem_and_nsmul_2520_of_isMazurTorsionGroup`,
  `natCard_torsionBy_two_le_four_of_isMazurTorsionGroup`,
  `natCard_torsionBy_odd_prime_le_of_isMazurTorsionGroup`,
  `subsingleton_torsionBy_of_prime_ge_eleven_of_isMazurTorsionGroup`, and
  `nonempty_addEquiv_fin_finrank_prod_torsion_point`: proved under standard Lean axioms, fine
  structure of `IsMazurTorsionGroup`, ambient-group bridges, and canonical
  elliptic-curve Mordell–Weil splitting.
* `mazur_torsion_fine_structure`:
  bundled `@[megatheorem_corollary]` consequences of `mazur_torsion` for elliptic curves over `ℚ`.
-/

public section

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open PaperLib.AlgebraicGeometry.AbelianVariety

/-! ### Under standard Lean axioms, additive `ℓ`-cyclicity, local-to-global cyclicity, and
two-fiber divisibility -/

section AddLCyclic

/-- Additive `ℓ`-cyclicity of an abelian group `G`: `G` is `ℓ`-cyclic if its `ℓ`-primary torsion
subgroup `AddCommGroup.primaryComponent G ℓ` is cyclic (`IsAddCyclic`). -/
def IsAddLCyclic (ℓ : ℕ) (G : Type*) [AddCommGroup G] : Prop :=
  IsAddCyclic (AddCommGroup.primaryComponent G ℓ)

@[simp, grind =]
theorem isAddLCyclic_iff (ℓ : ℕ) (G : Type*) [AddCommGroup G] :
    IsAddLCyclic ℓ G ↔ IsAddCyclic (AddCommGroup.primaryComponent G ℓ) :=
  Iff.rfl

/-- Every cyclic abelian group is `ℓ`-cyclic for every `ℓ : ℕ`. -/
theorem IsAddCyclic.isAddLCyclic {G : Type*} [AddCommGroup G] (hG : IsAddCyclic G) (ℓ : ℕ) :
    IsAddLCyclic ℓ G :=
  @AddSubgroup.isAddCyclic G _ hG (AddCommGroup.primaryComponent G ℓ)

/-- Every subsingleton abelian group is `ℓ`-cyclic for every `ℓ : ℕ`. -/
theorem isAddLCyclic_of_subsingleton (ℓ : ℕ) (G : Type*) [AddCommGroup G] [Subsingleton G] :
    IsAddLCyclic ℓ G :=
  IsAddCyclic.isAddLCyclic inferInstance ℓ

/-- Every cyclic residue group `ZMod n` is `ℓ`-cyclic for every `ℓ, n : ℕ`. -/
theorem isAddLCyclic_zmod (ℓ n : ℕ) : IsAddLCyclic ℓ (ZMod n) :=
  IsAddCyclic.isAddLCyclic inferInstance ℓ

/-- Additive group equivalences preserve `IsAddLCyclic`. -/
theorem AddEquiv.isAddLCyclic_iff {ℓ : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) : IsAddLCyclic ℓ G ↔ IsAddLCyclic ℓ H := by
  let eP : AddCommGroup.primaryComponent G ℓ ≃+ AddCommGroup.primaryComponent H ℓ :=
    { toFun := fun x ↦ ⟨e x.val, x.property.imp fun k hk ↦ by rw [← map_nsmul, hk, map_zero]⟩
      invFun := fun y ↦ ⟨e.symm y.val, y.property.imp fun k hk ↦ by rw [← map_nsmul, hk, map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (e.map_add x₁.val x₂.val) }
  exact eP.isAddCyclic

/-- Subgroup permanence: if `G` is `ℓ`-cyclic and `f : H →+ G` is injective, then `H` is
`ℓ`-cyclic. -/
theorem IsAddLCyclic.of_injective {ℓ : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (hG : IsAddLCyclic ℓ G) (f : H →+ G) (hf : Function.Injective f) :
    IsAddLCyclic ℓ H := by
  let fP : AddCommGroup.primaryComponent H ℓ →+ AddCommGroup.primaryComponent G ℓ :=
    { toFun := fun x ↦ ⟨f x.val, x.property.imp fun k hk ↦ by rw [← map_nsmul, hk, map_zero]⟩
      map_zero' := Subtype.ext f.map_zero
      map_add' := fun x₁ x₂ ↦ Subtype.ext (f.map_add x₁.val x₂.val) }
  have hfP : Function.Injective fP := fun x₁ x₂ h ↦
    Subtype.ext (hf (congrArg Subtype.val h))
  have : IsAddCyclic (AddCommGroup.primaryComponent G ℓ) := hG
  exact isAddCyclic_of_injective fP hfP

private lemma card_torsionBy_eq_card_ker_nsmul (G : Type*) [AddCommGroup G] (n : ℕ) :
    Nat.card (AddSubgroup.torsionBy G (n : ℤ)) =
      Nat.card (nsmulAddMonoidHom n : G →+ G).ker := by
  have heq : AddSubgroup.torsionBy G (n : ℤ) = (nsmulAddMonoidHom n : G →+ G).ker := by
    ext x
    rw [AddSubgroup.torsionBy.nsmul_iff, AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
  rw [heq]

private lemma card_quotient_nsmul_eq_card_ker (G : Type*) [AddCommGroup G] [Finite G] (n : ℕ) :
    Nat.card (G ⧸ (nsmulAddMonoidHom n : G →+ G).range) =
      Nat.card (nsmulAddMonoidHom n : G →+ G).ker := by
  let φ : G →+ G := nsmulAddMonoidHom n
  have h1 : Nat.card φ.range * Nat.card (G ⧸ φ.range) = Nat.card G :=
    AddSubgroup.card_mul_index φ.range
  have h2 : Nat.card φ.ker * Nat.card (G ⧸ φ.ker) = Nat.card G :=
    AddSubgroup.card_mul_index φ.ker
  have h3 : Nat.card (G ⧸ φ.ker) = Nat.card φ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
  rw [h3, mul_comm] at h2
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2.symm)

private lemma card_ker_nsmul_eq_card_filter (A : Type*) [AddCommGroup A] [Fintype A]
    [DecidableEq A] (m : ℕ) :
    Nat.card (nsmulAddMonoidHom m : A →+ A).ker = ({a : A | m • a = 0} : Finset A).card := by
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
      invFun := fun z ↦ ⟨z.val, (Finset.mem_filter.mp z.property).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Torsion-subgroup characterization of `ℓ`-cyclicity for a finite abelian group `G`: for prime
`ℓ`, `G` is `ℓ`-cyclic if and only if `Nat.card (AddSubgroup.torsionBy G (ℓ : ℤ)) ≤ ℓ`. -/
theorem isAddLCyclic_iff_card_ker_nsmul_le (G : Type*) [AddCommGroup G] [Finite G]
    {ℓ : ℕ} (hℓ : ℓ.Prime) :
    IsAddLCyclic ℓ G ↔ Nat.card (AddSubgroup.torsionBy G (ℓ : ℤ)) ≤ ℓ := by
  classical
  rw [card_torsionBy_eq_card_ker_nsmul]
  let P := AddCommGroup.primaryComponent G ℓ
  have : Fintype P := Fintype.ofFinite P
  have : Fintype G := Fintype.ofFinite G
  let S : Finset P := {p : P | ℓ • p = 0}
  have hker_eq : Nat.card (nsmulAddMonoidHom ℓ : G →+ G).ker = S.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨⟨x.val, 1, by rw [pow_one]; exact x.property⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext x.property⟩⟩
        invFun := fun z ↦ ⟨z.val.val, congrArg Subtype.val (Finset.mem_filter.mp z.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [isAddLCyclic_iff, hker_eq]
  refine ⟨fun hcyc ↦ @IsAddCyclic.card_nsmul_eq_zero_le P _ _ _ hcyc ℓ hℓ.pos, fun hle ↦ ?_⟩
  refine isAddCyclic_of_card_nsmul_eq_zero_le fun n hn ↦ ?_
  have hpow : ∀ k : ℕ, ({p : P | (ℓ ^ k) • p = 0} : Finset P).card ≤ ℓ ^ k := by
    intro k
    induction k with
    | zero =>
      have hsub : ({p : P | (ℓ ^ 0) • p = 0} : Finset P) ⊆ {0} := fun p hp ↦ by
        simp only [pow_zero, one_nsmul, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_singleton.mpr hp
      exact (Finset.card_le_card hsub).trans (by simp)
    | succ k ih =>
      let K₁ := (nsmulAddMonoidHom (ℓ ^ (k + 1)) : P →+ P).ker
      let K₀ := (nsmulAddMonoidHom (ℓ ^ k) : P →+ P).ker
      let ψ : K₁ →+ K₀ :=
        { toFun := fun x ↦ ⟨ℓ • x.val, by
            change (ℓ ^ k) • (ℓ • x.val) = 0
            rw [← mul_nsmul', ← pow_succ]
            exact x.property⟩
          map_zero' := Subtype.ext (smul_zero ℓ)
          map_add' := fun x y ↦ Subtype.ext (nsmul_add x.val y.val ℓ) }
      have hker_ψ : Nat.card ψ.ker ≤ S.card := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
        refine Fintype.card_le_of_injective
          (fun z : ψ.ker ↦
            (⟨z.val.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val
                z.property⟩⟩ : S)) ?_
        intro z₁ z₂ h
        exact Subtype.ext (Subtype.ext (congrArg (fun w : S ↦ w.val) h))
      have hindex : Nat.card ψ.ker * Nat.card (K₁ ⧸ ψ.ker) = Nat.card K₁ :=
        AddSubgroup.card_mul_index ψ.ker
      have hrange : Nat.card (K₁ ⧸ ψ.ker) ≤ Nat.card K₀ := by
        rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv]
        exact Nat.le_of_dvd Nat.card_pos ψ.range.card_addSubgroup_dvd_card
      rw [card_ker_nsmul_eq_card_filter P (ℓ ^ (k + 1))] at hindex
      rw [card_ker_nsmul_eq_card_filter P (ℓ ^ k)] at hrange
      calc ({p : P | (ℓ ^ (k + 1)) • p = 0} : Finset P).card
          = Nat.card (K₁ ⧸ ψ.ker) * Nat.card ψ.ker := by rw [mul_comm, hindex]
        _ ≤ ({p : P | (ℓ ^ k) • p = 0} : Finset P).card * S.card :=
            Nat.mul_le_mul hrange hker_ψ
        _ ≤ ℓ ^ k * ℓ := Nat.mul_le_mul ih hle
        _ = ℓ ^ (k + 1) := (pow_succ ℓ k).symm
  set k := n.factorization ℓ
  set m := n / ℓ ^ k
  have hcop : ℓ.Coprime m := Nat.coprime_ordCompl hℓ hn.ne'
  have hnm : ℓ ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n ℓ
  rw [← hnm] at hn ⊢
  have hm_pos : 0 < m := Nat.pos_of_mul_pos_left hn
  have hsub :
      ({p : P | (ℓ ^ k * m) • p = 0} : Finset P) ⊆ ({p : P | (ℓ ^ k) • p = 0} : Finset P) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨r, hr⟩ := p.property
    have hd1 : addOrderOf (p : G) ∣ ℓ ^ r := addOrderOf_dvd_of_nsmul_eq_zero hr
    have hd2 : addOrderOf (p : G) ∣ ℓ ^ k * m :=
      addOrderOf_dvd_of_nsmul_eq_zero (congrArg Subtype.val hp)
    have hd3 : addOrderOf (p : G) ∣ ℓ ^ k :=
      ((hcop.pow_left r).coprime_dvd_left hd1).dvd_of_dvd_mul_right hd2
    exact Subtype.ext (addOrderOf_dvd_iff_nsmul_eq_zero.mp hd3)
  calc ({p : P | (ℓ ^ k * m) • p = 0} : Finset P).card
      ≤ ({p : P | (ℓ ^ k) • p = 0} : Finset P).card := Finset.card_le_card hsub
    _ ≤ ℓ ^ k := hpow k
    _ ≤ ℓ ^ k * m := Nat.le_mul_of_pos_right _ hm_pos

/-- Quotient permanence for `IsAddLCyclic` on finite abelian groups: if `G` is finite and
`ℓ`-cyclic for a prime `ℓ`, and `f : G →+ H` is surjective, then `H` is `ℓ`-cyclic. -/
theorem IsAddLCyclic.of_surjective {ℓ : ℕ} {G H : Type*} [AddCommGroup G] [Finite G]
    [AddCommGroup H] (hG : IsAddLCyclic ℓ G) (hℓ : ℓ.Prime) (f : G →+ H)
    (hf : Function.Surjective f) : IsAddLCyclic ℓ H := by
  have : Finite H := Finite.of_surjective f hf
  rw [isAddLCyclic_iff_card_ker_nsmul_le H hℓ, card_torsionBy_eq_card_ker_nsmul,
    ← card_quotient_nsmul_eq_card_ker]
  have hG' : Nat.card (G ⧸ (nsmulAddMonoidHom ℓ : G →+ G).range) ≤ ℓ := by
    rw [card_quotient_nsmul_eq_card_ker, ← card_torsionBy_eq_card_ker_nsmul]
    exact (isAddLCyclic_iff_card_ker_nsmul_le G hℓ).mp hG
  have hker : (nsmulAddMonoidHom ℓ : G →+ G).range ≤
      ((QuotientAddGroup.mk' (nsmulAddMonoidHom ℓ : H →+ H).range).comp f).ker := by
    rintro _ ⟨x, rfl⟩
    change QuotientAddGroup.mk (f (ℓ • x)) = 0
    rw [map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨f x, rfl⟩
  let φ := QuotientAddGroup.lift _
    ((QuotientAddGroup.mk' (nsmulAddMonoidHom ℓ : H →+ H).range).comp f) hker
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  exact (Nat.card_le_card_of_surjective φ hφ_surj).trans hG'

private lemma not_isAddLCyclic_prod_zmod_self {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ¬ IsAddLCyclic ℓ (ZMod ℓ × ZMod ℓ) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  intro hcyc
  have htop : AddCommGroup.primaryComponent (ZMod ℓ × ZMod ℓ) ℓ = ⊤ := by
    ext ⟨x, y⟩
    simp only [AddCommGroup.mem_primaryComponent, AddSubgroup.mem_top, iff_true]
    exact ⟨1, by rw [pow_one]; ext <;> simp⟩
  have hfull : IsAddCyclic (ZMod ℓ × ZMod ℓ) := by
    have htop_cyc : IsAddCyclic (⊤ : AddSubgroup (ZMod ℓ × ZMod ℓ)) := htop ▸ hcyc
    exact AddSubgroup.topEquiv.isAddCyclic.mp htop_cyc
  have hcop := (AddGroup.isAddCyclic_prod_iff.mp hfull).2.2
  rw [Nat.card_zmod, Nat.coprime_self] at hcop
  exact hℓ.ne_one hcop

private lemma exists_injective_zmod_hom_of_dvd {ℓ m : ℕ} (hℓ : 0 < ℓ) (hm0 : m ≠ 0) (hm : ℓ ∣ m) :
    ∃ f : ZMod ℓ →+ ZMod m, Function.Injective f := by
  obtain ⟨a, rfl⟩ := hm
  have ha0 : a ≠ 0 := fun ha ↦ hm0 (by simp [ha])
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  have : NeZero (ℓ * a) := ⟨hm0⟩
  have hkill : (zmultiplesHom (ZMod (ℓ * a)) (a : ZMod (ℓ * a))) (ℓ : ℤ) = 0 := by
    change (ℓ : ℤ) • (a : ZMod (ℓ * a)) = 0
    rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_self]
  let f : ZMod ℓ →+ ZMod (ℓ * a) :=
    ZMod.lift ℓ ⟨zmultiplesHom (ZMod (ℓ * a)) (a : ZMod (ℓ * a)), hkill⟩
  refine ⟨f, (injective_iff_map_eq_zero f).mpr fun x hx ↦ ?_⟩
  have hfx : f x = ((x.val * a : ℕ) : ZMod (ℓ * a)) := by
    have hcast : ((x.val : ℤ) : ZMod ℓ) = x := by simp
    conv_lhs => rw [← hcast]
    rw [ZMod.lift_coe]
    change (x.val : ℤ) • (a : ZMod (ℓ * a)) = _
    rw [natCast_zsmul, nsmul_eq_mul, Nat.cast_mul]
  rw [hfx] at hx
  have hdvd : ℓ * a ∣ x.val * a := (ZMod.natCast_eq_zero_iff (x.val * a) (ℓ * a)).mp hx
  have hℓdvd : ℓ ∣ x.val := Nat.dvd_of_mul_dvd_mul_right ha_pos hdvd
  have hval0 : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hℓdvd (ZMod.val_lt x)
  exact (ZMod.val_eq_zero x).mp hval0

/-- If a prime `ℓ` divides two nonzero moduli `m` and `n`, then `ZMod m × ZMod n` is not
`ℓ`-cyclic. -/
theorem not_isAddLCyclic_prod_zmod {ℓ m n : ℕ} (hℓ : ℓ.Prime) (hm0 : m ≠ 0) (hn0 : n ≠ 0)
    (hm : ℓ ∣ m) (hn : ℓ ∣ n) : ¬ IsAddLCyclic ℓ (ZMod m × ZMod n) := by
  obtain ⟨f₁, hf₁⟩ := exists_injective_zmod_hom_of_dvd hℓ.pos hm0 hm
  obtain ⟨f₂, hf₂⟩ := exists_injective_zmod_hom_of_dvd hℓ.pos hn0 hn
  intro hcyc
  have hinj : Function.Injective (f₁.prodMap f₂) := fun x y hxy ↦
    Prod.ext (hf₁ (congrArg Prod.fst hxy)) (hf₂ (congrArg Prod.snd hxy))
  exact not_isAddLCyclic_prod_zmod_self hℓ (hcyc.of_injective (f₁.prodMap f₂) hinj)

/-- Squarefree `ℓ`-part sufficiency: if `G` is a finite abelian group and `ℓ ^ 2 ∤ Nat.card G` for
a prime `ℓ`, then `G` is `ℓ`-cyclic. -/
theorem isAddLCyclic_of_not_sq_dvd_card {G : Type*} [AddCommGroup G] [Finite G]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hndvd : ¬ ℓ ^ 2 ∣ Nat.card G) :
    IsAddLCyclic ℓ G := by
  rw [isAddLCyclic_iff_card_ker_nsmul_le G hℓ, card_torsionBy_eq_card_ker_nsmul]
  let K := (nsmulAddMonoidHom ℓ : G →+ G).ker
  have hK_dvd : Nat.card K ∣ Nat.card G := K.card_addSubgroup_dvd_card
  by_contra hgt
  have hgt' : ℓ < Nat.card K := not_le.mp hgt
  have hp_all : ∀ q : ℕ, q.Prime → q ∣ Nat.card K → q = ℓ := by
    intro q hq hqdvd
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card' q hqdvd
    have hℓz : ℓ • z = 0 := Subtype.ext z.property
    have hdvd_ℓ : addOrderOf z ∣ ℓ := addOrderOf_dvd_of_nsmul_eq_zero hℓz
    rw [hz] at hdvd_ℓ
    exact (Nat.prime_dvd_prime_iff_eq hq hℓ).mp hdvd_ℓ
  have hℓ_pos := hℓ.pos
  have hne1 : Nat.card K ≠ 1 := by omega
  have hmin1 : (Nat.card K).minFac = ℓ :=
    hp_all _ (Nat.minFac_prime hne1) (Nat.minFac_dvd _)
  obtain ⟨k, hk⟩ := hmin1 ▸ Nat.minFac_dvd (Nat.card K)
  have hk_ne1 : k ≠ 1 := by
    intro hk1
    rw [hk1, mul_one] at hk
    omega
  have hmin2 : k.minFac = ℓ :=
    hp_all _ (Nat.minFac_prime hk_ne1) (dvd_trans (Nat.minFac_dvd k) ⟨ℓ, by rw [hk]; ring⟩)
  obtain ⟨r, hr⟩ := hmin2 ▸ Nat.minFac_dvd k
  exact hndvd (dvd_trans ⟨r, by rw [hk, hr]; ring⟩ hK_dvd)

/-- **Local-to-global cyclicity** for finite abelian groups: a finite abelian group `G` is cyclic
if and only if `G` is `p`-cyclic for every prime `p`. -/
theorem isAddCyclic_iff_forall_isAddLCyclic (G : Type*) [AddCommGroup G] [Finite G] :
    IsAddCyclic G ↔ ∀ p : ℕ, p.Prime → IsAddLCyclic p G := by
  refine ⟨fun hG p _ ↦ IsAddCyclic.isAddLCyclic hG p, fun hall ↦ ?_⟩
  classical
  have : Fintype G := Fintype.ofFinite G
  refine isAddCyclic_of_card_nsmul_eq_zero_le fun m ↦ ?_
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases eq_or_ne m 1 with rfl | hm1
    · have hsub : ({a : G | (1 : ℕ) • a = 0} : Finset G) ⊆ {0} := fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_nsmul] at ha
        exact Finset.mem_singleton.mpr ha
      exact (Finset.card_le_card hsub).trans (by simp)
    · let ℓ := m.minFac
      have hℓ : ℓ.Prime := Nat.minFac_prime hm1
      set a := m.factorization ℓ
      set k := m / ℓ ^ a
      have ha : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hℓ hm.ne' (Nat.minFac_dvd m)
      have hmeq : m = ℓ ^ a * k := (Nat.ordProj_mul_ordCompl_eq_self m ℓ).symm
      have hcop : ℓ.Coprime k := Nat.coprime_ordCompl hℓ hm.ne'
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (hmeq ▸ hm)
      have hk_lt : k < m := hmeq ▸ lt_mul_of_one_lt_left hk_pos (one_lt_pow₀ hℓ.one_lt (by omega))
      have hcop_pow : (ℓ ^ a).Coprime k := hcop.pow_left a
      let u : ℤ := Nat.gcdA (ℓ ^ a) k
      let v : ℤ := Nat.gcdB (ℓ ^ a) k
      have hbez : (ℓ ^ a : ℤ) * u + (k : ℤ) * v = 1 := by
        have h := (Nat.gcd_eq_gcd_ab (ℓ ^ a) k).symm
        rw [hcop_pow.gcd_eq_one, Nat.cast_one, Nat.cast_pow] at h
        exact h
      let P := AddCommGroup.primaryComponent G ℓ
      have : IsAddCyclic P := hall ℓ hℓ
      let S_P : Finset P := {p : P | (ℓ ^ a) • p = 0}
      let S_k : Finset G := {x : G | k • x = 0}
      have kill_left : ∀ {x : G}, (ℓ ^ a * k) • x = 0 → (ℓ ^ a) • ((v * (k : ℤ)) • x) = 0 := by
        intro x hx
        rw [← natCast_zsmul, smul_smul, show ((ℓ ^ a : ℕ) : ℤ) * (v * (k : ℤ)) =
          v * ((ℓ ^ a * k : ℕ) : ℤ) by push_cast; ring, ← smul_smul, natCast_zsmul, hx, smul_zero]
      have kill_right : ∀ {x : G}, (ℓ ^ a * k) • x = 0 → k • ((u * (ℓ ^ a : ℤ)) • x) = 0 := by
        intro x hx
        rw [← natCast_zsmul, smul_smul, show (k : ℤ) * (u * (ℓ ^ a : ℤ)) =
          u * ((ℓ ^ a * k : ℕ) : ℤ) by push_cast; ring, ← smul_smul, natCast_zsmul, hx, smul_zero]
      let φ : G → P × G := fun x ↦
        (if hx : (ℓ ^ a) • ((v * (k : ℤ)) • x) = 0 then ⟨(v * (k : ℤ)) • x, ⟨a, hx⟩⟩ else 0,
         (u * (ℓ ^ a : ℤ)) • x)
      have hmaps : ∀ x ∈ ({x : G | m • x = 0} : Finset G), φ x ∈ S_P ×ˢ S_k := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmeq] at hx
        simp [φ, kill_left hx, kill_right hx, S_P, S_k, Subtype.ext_iff]
      have hinj : Set.InjOn φ ({x : G | m • x = 0} : Finset G) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hmeq] at hx hy
        have h1 : (v * (k : ℤ)) • x = (v * (k : ℤ)) • y := by
          simpa [φ, kill_left hx, kill_left hy, Subtype.ext_iff] using congrArg Prod.fst hxy
        have h2 : (u * (ℓ ^ a : ℤ)) • x = (u * (ℓ ^ a : ℤ)) • y :=
          congrArg Prod.snd hxy
        calc x = ((ℓ ^ a : ℤ) * u + (k : ℤ) * v) • x := by rw [hbez, one_zsmul]
          _ = (u * (ℓ ^ a : ℤ)) • x + (v * (k : ℤ)) • x := by
              rw [add_zsmul, mul_comm (ℓ ^ a : ℤ) u, mul_comm (k : ℤ) v]
          _ = (u * (ℓ ^ a : ℤ)) • y + (v * (k : ℤ)) • y := by rw [h2, h1]
          _ = ((ℓ ^ a : ℤ) * u + (k : ℤ) * v) • y := by
              rw [add_zsmul, mul_comm (ℓ ^ a : ℤ) u, mul_comm (k : ℤ) v]
          _ = y := by rw [hbez, one_zsmul]
      calc ({x : G | m • x = 0} : Finset G).card
          ≤ (S_P ×ˢ S_k).card := Finset.card_le_card_of_injOn φ hmaps hinj
        _ = S_P.card * S_k.card := Finset.card_product S_P S_k
        _ ≤ ℓ ^ a * k := Nat.mul_le_mul
            (IsAddCyclic.card_nsmul_eq_zero_le (pos_iff_ne_zero.mpr (pow_ne_zero a hℓ.ne_zero)))
            (ih k hk_lt hk_pos)
        _ = m := hmeq.symm

/-- Non-vacuity positive witness on the `[Nontrivial]` cyclic group `ZMod 6`: `ZMod 6` is
`ℓ`-cyclic for every `ℓ : ℕ`. -/
theorem isAddLCyclic_zmod_six (ℓ : ℕ) : IsAddLCyclic ℓ (ZMod 6) :=
  isAddLCyclic_zmod ℓ 6

/-- Non-tautology negative witness on the `[Nontrivial]` bicyclic group `ZMod 2 × ZMod 2`:
`ZMod 2 × ZMod 2` is not `2`-cyclic. -/
theorem not_isAddLCyclic_two_zmod_two_prod : ¬ IsAddLCyclic 2 (ZMod 2 × ZMod 2) :=
  not_isAddLCyclic_prod_zmod Nat.prime_two (by decide) (by decide) (dvd_refl 2) (dvd_refl 2)

private lemma natCard_dvd_of_injective_hom {T F : Type*} [AddCommGroup T] [AddCommGroup F]
    (f : T →+ F) (hf : Function.Injective f) :
    Nat.card T ∣ Nat.card F := by
  have h1 : Nat.card T = Nat.card (AddSubgroup.map f ⊤) := by
    rw [← AddSubgroup.card_top (G := T),
      Nat.card_congr (AddSubgroup.equivMapOfInjective ⊤ f hf).toEquiv]
  rw [h1]
  exact AddSubgroup.card_addSubgroup_dvd_card (AddSubgroup.map f ⊤)

/-- Under standard Lean axioms, two-fiber good-reduction torsion bound: if an abelian group `T`
admits injective
additive homomorphisms into two abelian groups `F₁` and `F₂` (in particular, finite reductions),
then `Nat.card T` divides `Nat.gcd (Nat.card F₁) (Nat.card F₂)`. -/
theorem natCard_dvd_gcd_of_two_injective_homs {T F₁ F₂ : Type*}
    [AddCommGroup T] [AddCommGroup F₁] [AddCommGroup F₂]
    (f₁ : T →+ F₁) (hf₁ : Function.Injective f₁)
    (f₂ : T →+ F₂) (hf₂ : Function.Injective f₂) :
    Nat.card T ∣ Nat.gcd (Nat.card F₁) (Nat.card F₂) :=
  Nat.dvd_gcd (natCard_dvd_of_injective_hom f₁ hf₁) (natCard_dvd_of_injective_hom f₂ hf₂)

end AddLCyclic

/-! ### Under standard Lean axioms, fine structure of `IsMazurTorsionGroup` -/

section MazurFineStructure

private def torsionByCongr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (n : ℕ) :
    AddSubgroup.torsionBy G (n : ℤ) ≃+ AddSubgroup.torsionBy H (n : ℤ) where
  toFun x := ⟨e x.val, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
    rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.property, map_zero]⟩
  invFun y := ⟨e.symm y.val, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
    rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp y.property, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

private def torsionByProdEquiv (G H : Type*) [AddCommGroup G] [AddCommGroup H] (n : ℕ) :
    AddSubgroup.torsionBy (G × H) (n : ℤ) ≃+
      AddSubgroup.torsionBy G (n : ℤ) × AddSubgroup.torsionBy H (n : ℤ) where
  toFun x :=
    (⟨x.val.1, AddSubgroup.torsionBy.nsmul_iff.mpr
        (congrArg Prod.fst (AddSubgroup.torsionBy.nsmul_iff.mp x.property))⟩,
      ⟨x.val.2, AddSubgroup.torsionBy.nsmul_iff.mpr
        (congrArg Prod.snd (AddSubgroup.torsionBy.nsmul_iff.mp x.property))⟩)
  invFun y := ⟨(y.1.val, y.2.val),
    AddSubgroup.torsionBy.nsmul_iff.mpr
      (Prod.ext (AddSubgroup.torsionBy.nsmul_iff.mp y.1.property)
        (AddSubgroup.torsionBy.nsmul_iff.mp y.2.property))⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  map_add' _ _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

/-- Every element of a group satisfying `IsMazurTorsionGroup` has additive order belonging to
`mazurCyclicOrders = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12}`. -/
theorem IsMazurTorsionGroup.addOrderOf_mem_mazurCyclicOrders {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) (x : G) : addOrderOf x ∈ mazurCyclicOrders := by
  have : Finite G := hG.finite
  have hpos : 0 < addOrderOf x := (isOfFinAddOrder_of_finite x).addOrderOf_pos
  have hle : addOrderOf x ≤ 12 := hG.addOrderOf_le_twelve x
  have hne : addOrderOf x ≠ 11 := hG.addOrderOf_ne_eleven x
  rw [mem_mazurCyclicOrders]
  omega

/-- The universal exponent `2520 = lcm(1, 2, ..., 10, 12)` annihilates every element of a group
satisfying `IsMazurTorsionGroup`. -/
theorem IsMazurTorsionGroup.nsmul_2520_eq_zero {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) (x : G) : 2520 • x = 0 := by
  have hmem := IsMazurTorsionGroup.addOrderOf_mem_mazurCyclicOrders hG x
  rw [mem_mazurCyclicOrders] at hmem
  have hdvd : addOrderOf x ∣ 2520 := by
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd

/-- Every group satisfying `IsMazurTorsionGroup` is `p`-cyclic for every odd prime `p`. -/
theorem IsMazurTorsionGroup.isAddLCyclic_of_odd_prime {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsAddLCyclic p G := by
  have : Finite G := hG.finite
  rcases (isMazurTorsionGroup_iff G).mp hG with ⟨n, _, ⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩
  · exact (AddEquiv.isAddLCyclic_iff e).mpr (isAddLCyclic_zmod p n)
  · apply isAddLCyclic_of_not_sq_dvd_card hp
    have hm0 : NeZero (2 * m) := ⟨by rw [mem_mazurBicyclicHalves] at hm; omega⟩
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    rw [mem_mazurBicyclicHalves] at hm
    intro hdvd
    have hp_ge : p = 3 ∨ 5 ≤ p := by
      have h2 := hp.two_le
      have hne4 : p ≠ 4 := fun h4 ↦ absurd (h4 ▸ hp) (by decide)
      omega
    rcases hp_ge with rfl | hp5
    · rcases hm with rfl | rfl | rfl | rfl <;> omega
    · have hm4 : m ≤ 4 := by omega
      have hle : p ^ 2 ≤ 2 * (2 * m) := Nat.le_of_dvd (by omega) hdvd
      nlinarith

/-- A group satisfying `IsMazurTorsionGroup` fails to be cyclic if and only if it is isomorphic
to one of the four bicyclic groups `ZMod 2 × ZMod (2 * m)` with `m ∈ mazurBicyclicHalves`. -/
theorem IsMazurTorsionGroup.not_isAddCyclic_iff {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) :
    ¬ IsAddCyclic G ↔ ∃ m ∈ mazurBicyclicHalves, Nonempty (G ≃+ ZMod 2 × ZMod (2 * m)) := by
  constructor
  · intro hnc
    rcases (isMazurTorsionGroup_iff G).mp hG with ⟨n, _, ⟨e⟩⟩ | hbi
    · exact absurd (e.isAddCyclic.mpr inferInstance) hnc
    · exact hbi
  · rintro ⟨m, hm, ⟨e⟩⟩ hcyc
    have hm0 : 2 * m ≠ 0 := by
      rw [mem_mazurBicyclicHalves] at hm
      omega
    have h2 : IsAddLCyclic 2 (ZMod 2 × ZMod (2 * m)) :=
      (AddEquiv.isAddLCyclic_iff e).mp (IsAddCyclic.isAddLCyclic hcyc 2)
    exact not_isAddLCyclic_prod_zmod Nat.prime_two (by decide) hm0 (dvd_refl 2)
      (dvd_mul_right 2 m) h2

/-- A group satisfying `IsMazurTorsionGroup` whose cardinality is not divisible by `4` is
cyclic. -/
theorem IsMazurTorsionGroup.isAddCyclic_of_not_four_dvd_natCard {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) (h4 : ¬ 4 ∣ Nat.card G) : IsAddCyclic G := by
  by_contra hnc
  obtain ⟨m, hm, ⟨e⟩⟩ := (IsMazurTorsionGroup.not_isAddCyclic_iff hG).mp hnc
  have : NeZero (2 * m) := ⟨by rw [mem_mazurBicyclicHalves] at hm; omega⟩
  have hcard : Nat.card G = 4 * m := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    ring
  exact h4 ⟨m, hcard⟩

/-- Every group of odd cardinality satisfying `IsMazurTorsionGroup` is cyclic. -/
theorem IsMazurTorsionGroup.isAddCyclic_of_odd_natCard {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) (hodd : Odd (Nat.card G)) : IsAddCyclic G := by
  apply IsMazurTorsionGroup.isAddCyclic_of_not_four_dvd_natCard hG
  rintro ⟨k, hk⟩
  rcases hodd with ⟨r, hr⟩
  omega

/-- The `2`-torsion subgroup of any group satisfying `IsMazurTorsionGroup` has cardinality at
most `4`. -/
theorem IsMazurTorsionGroup.natCard_torsionBy_two_le_four {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) : Nat.card (AddSubgroup.torsionBy G (2 : ℤ)) ≤ 4 := by
  change Nat.card (AddSubgroup.torsionBy G ((2 : ℕ) : ℤ)) ≤ 4
  have : Finite G := hG.finite
  rcases (isMazurTorsionGroup_iff G).mp hG with ⟨n, _, ⟨e⟩⟩ | ⟨m, hm, ⟨e⟩⟩
  · have h2 : IsAddLCyclic 2 G := (AddEquiv.isAddLCyclic_iff e).mpr (isAddLCyclic_zmod 2 n)
    have hle := (isAddLCyclic_iff_card_ker_nsmul_le G Nat.prime_two).mp h2
    omega
  · have : NeZero (2 * m) := ⟨by rw [mem_mazurBicyclicHalves] at hm; omega⟩
    let e2 := (torsionByCongr e 2).trans (torsionByProdEquiv (ZMod 2) (ZMod (2 * m)) 2)
    rw [Nat.card_congr e2.toEquiv, Nat.card_prod]
    have h1 : Nat.card (AddSubgroup.torsionBy (ZMod 2) ((2 : ℕ) : ℤ)) ≤ 2 :=
      (isAddLCyclic_iff_card_ker_nsmul_le (ZMod 2) Nat.prime_two).mp (isAddLCyclic_zmod 2 2)
    have h2 : Nat.card (AddSubgroup.torsionBy (ZMod (2 * m)) ((2 : ℕ) : ℤ)) ≤ 2 :=
      (isAddLCyclic_iff_card_ker_nsmul_le (ZMod (2 * m)) Nat.prime_two).mp
        (isAddLCyclic_zmod 2 (2 * m))
    nlinarith

/-- For every odd prime `p`, the `p`-torsion subgroup of any group satisfying `IsMazurTorsionGroup`
has cardinality at most `p`. -/
theorem IsMazurTorsionGroup.natCard_torsionBy_odd_prime_le {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup G) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (AddSubgroup.torsionBy G (p : ℤ)) ≤ p := by
  have : Finite G := hG.finite
  exact (isAddLCyclic_iff_card_ker_nsmul_le G hp).mp
    (IsMazurTorsionGroup.isAddLCyclic_of_odd_prime hG hp hp2)

/-- For every prime `p ≥ 11`, the `p`-torsion subgroup of any group satisfying
`IsMazurTorsionGroup` is trivial (`Subsingleton`). -/
theorem IsMazurTorsionGroup.subsingleton_torsionBy_of_prime_ge_eleven {G : Type*}
    [AddCommGroup G] (hG : IsMazurTorsionGroup G) {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    Subsingleton (AddSubgroup.torsionBy G (p : ℤ)) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ Subtype.ext ?_
  have hpx : p • x.val = 0 := AddSubgroup.torsionBy.nsmul_iff.mp x.property
  have hdvd : addOrderOf x.val ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hpx
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
  · have hx0 := addOrderOf_nsmul_eq_zero x.val
    rw [h1, one_nsmul] at hx0
    exact hx0
  · have hle : p ≤ 7 := hG.prime_addOrderOf_le_seven hp hp'
    omega

end MazurFineStructure

/-! ### Under standard Lean axioms, ambient-group bridges and elliptic-curve canonical splitting
-/

section AmbientMazurBridges

private def torsionByTorsionAddEquiv (G : Type*) [AddCommGroup G] {n : ℕ} (hn : 0 < n) :
    AddSubgroup.torsionBy G (n : ℤ) ≃+
      AddSubgroup.torsionBy (AddCommGroup.torsion G) (n : ℤ) where
  toFun x :=
    ⟨⟨x.val, isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n, hn, AddSubgroup.torsionBy.nsmul_iff.mp x.property⟩⟩,
      AddSubgroup.torsionBy.nsmul_iff.mpr
        (Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp x.property))⟩
  invFun y :=
    ⟨y.val.val, AddSubgroup.torsionBy.nsmul_iff.mpr
      (congrArg Subtype.val (AddSubgroup.torsionBy.nsmul_iff.mp y.property))⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)

private def moduleTorsionAddEquiv {G : Type*} [AddCommGroup G] :
    Submodule.torsion ℤ G ≃+ AddCommGroup.torsion G where
  toFun x := ⟨x.val, by
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x.val).mp x.property
    refine ⟨a.natAbs, Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha), ?_⟩
    have hsmul : a • x.val = 0 := hax
    rcases Int.natAbs_eq a with h | h
    · rw [← natCast_zsmul, ← h]
      exact hsmul
    · rw [← neg_eq_zero, ← natCast_zsmul, ← neg_smul, ← h]
      exact hsmul⟩
  invFun x := ⟨x.val, by
    rw [Submodule.mem_torsion_iff]
    have hx := x.property
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at hx
    obtain ⟨n, hn, hnx⟩ := hx
    refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')⟩, ?_⟩
    change (n : ℤ) • x.val = 0
    rwa [natCast_zsmul]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma exists_rank_and_torsion_addEquiv_of_fg {G : Type*} [AddCommGroup G]
    [hG : AddGroup.FG G] :
    ∃ r : ℕ, Nonempty (G ≃+ (Fin r → ℤ) × AddCommGroup.torsion G) := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr hG
  obtain ⟨r, ⟨g⟩⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := G ⧸ Submodule.torsion ℤ G)
  obtain ⟨f, hf⟩ := Module.projective_lifting_property _ LinearMap.id
    (Submodule.torsion ℤ G).mkQ_surjective
  have hexact : LinearMap.range (Submodule.torsion ℤ G).subtype =
      LinearMap.ker (Submodule.torsion ℤ G).mkQ := by
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  let e₁ : G ≃ₗ[ℤ] Submodule.torsion ℤ G × (G ⧸ Submodule.torsion ℤ G) :=
    (lequivProdOfRightSplitExact (Submodule.torsion ℤ G).injective_subtype hexact hf).symm
  let e₂ : G ≃+ Submodule.torsion ℤ G × (Fin r →₀ ℤ) :=
    e₁.toAddEquiv.trans ((AddEquiv.refl _).prodCongr g.toAddEquiv)
  let e₃ : G ≃+ (Fin r → ℤ) × AddCommGroup.torsion G :=
    e₂.trans <| AddEquiv.prodComm.trans <|
      Finsupp.addEquivFunOnFinite.prodCongr moduleTorsionAddEquiv
  exact ⟨r, ⟨e₃⟩⟩

/-- If the torsion subgroup of an abelian group `G` satisfies `IsMazurTorsionGroup`, then every
torsion element of `G` has additive order in `mazurCyclicOrders` and is killed by `2520`. -/
theorem addOrderOf_mem_and_nsmul_2520_of_isMazurTorsionGroup {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup (AddCommGroup.torsion G)) {P : G} (hP : IsOfFinAddOrder P) :
    addOrderOf P ∈ mazurCyclicOrders ∧ 2520 • P = 0 := by
  refine ⟨?_, congrArg Subtype.val (IsMazurTorsionGroup.nsmul_2520_eq_zero hG ⟨P, hP⟩)⟩
  have h := IsMazurTorsionGroup.addOrderOf_mem_mazurCyclicOrders hG ⟨P, hP⟩
  rwa [← AddSubgroup.addOrderOf_coe ⟨P, hP⟩] at h

/-- If the torsion subgroup of `G` satisfies `IsMazurTorsionGroup`, then `G[2]` has cardinality
at most `4`. -/
theorem natCard_torsionBy_two_le_four_of_isMazurTorsionGroup {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup (AddCommGroup.torsion G)) :
    Nat.card (AddSubgroup.torsionBy G (2 : ℤ)) ≤ 4 := by
  change Nat.card (AddSubgroup.torsionBy G ((2 : ℕ) : ℤ)) ≤ 4
  rw [Nat.card_congr (torsionByTorsionAddEquiv G (n := 2) (by decide)).toEquiv]
  exact IsMazurTorsionGroup.natCard_torsionBy_two_le_four hG

/-- If the torsion subgroup of `G` satisfies `IsMazurTorsionGroup`, then for every odd prime `p`,
`G[p]` has cardinality at most `p`. -/
theorem natCard_torsionBy_odd_prime_le_of_isMazurTorsionGroup {G : Type*} [AddCommGroup G]
    (hG : IsMazurTorsionGroup (AddCommGroup.torsion G)) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card (AddSubgroup.torsionBy G (p : ℤ)) ≤ p := by
  rw [Nat.card_congr (torsionByTorsionAddEquiv G hp.pos).toEquiv]
  exact IsMazurTorsionGroup.natCard_torsionBy_odd_prime_le hG hp hp2

/-- If the torsion subgroup of `G` satisfies `IsMazurTorsionGroup`, then for every prime `p ≥ 11`,
`G[p]` is trivial (`Subsingleton`). -/
theorem subsingleton_torsionBy_of_prime_ge_eleven_of_isMazurTorsionGroup {G : Type*}
    [AddCommGroup G] (hG : IsMazurTorsionGroup (AddCommGroup.torsion G))
    {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    Subsingleton (AddSubgroup.torsionBy G (p : ℤ)) := by
  have hsub := IsMazurTorsionGroup.subsingleton_torsionBy_of_prime_ge_eleven hG hp hp11
  exact (torsionByTorsionAddEquiv G hp.pos).toEquiv.subsingleton

/-- Under standard Lean axioms, canonical Mordell–Weil splitting for every elliptic curve `W` over
`ℚ` (via TauCeti's
(under standard Lean axioms) `WeierstrassCurve.Affine.fg_point_of_numberField`): `W(ℚ)` is
additively
isomorphic to
`(Fin (Module.finrank ℤ W.toAffine.Point) → ℤ) × AddCommGroup.torsion W.toAffine.Point`. -/
theorem nonempty_addEquiv_fin_finrank_prod_torsion_point (W : WeierstrassCurve ℚ)
    [W.IsElliptic] :
    Nonempty (W.toAffine.Point ≃+
      (Fin (Module.finrank ℤ W.toAffine.Point) → ℤ) × AddCommGroup.torsion W.toAffine.Point) := by
  have hfg : AddGroup.FG W.toAffine.Point :=
    WeierstrassCurve.Affine.fg_point_of_numberField (W := W.toAffine)
  have : Module.Finite ℤ W.toAffine.Point := Module.Finite.iff_addGroup_fg.mpr hfg
  have : Module.Finite ℤ (Submodule.torsion ℤ W.toAffine.Point) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hfinSub : Finite (Submodule.torsion ℤ W.toAffine.Point) :=
    Module.finite_of_fg_torsion (Submodule.torsion ℤ W.toAffine.Point)
      (Submodule.torsion_isTorsion (R := ℤ) (M := W.toAffine.Point))
  have hfinTor : Finite (AddCommGroup.torsion W.toAffine.Point) :=
    Finite.of_equiv _ (moduleTorsionAddEquiv (G := W.toAffine.Point)).toEquiv
  obtain ⟨r, ⟨e⟩⟩ := exists_rank_and_torsion_addEquiv_of_fg (G := W.toAffine.Point)
  have : Module.Finite ℤ (AddCommGroup.torsion W.toAffine.Point) :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  have htor_rk : Module.finrank ℤ (AddCommGroup.torsion W.toAffine.Point) = 0 :=
    Module.IsTorsion.finrank_eq_zero
      (isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite)
  have hr : Module.finrank ℤ W.toAffine.Point = r := by
    let π : (Fin r → ℤ) × AddCommGroup.torsion W.toAffine.Point →ₗ[ℤ] (Fin r → ℤ) :=
      LinearMap.fst ℤ (Fin r → ℤ) (AddCommGroup.torsion W.toAffine.Point)
    have hrn := (LinearMap.ker π).finrank_quotient_add_finrank
    have hq : Module.finrank ℤ (((Fin r → ℤ) × AddCommGroup.torsion W.toAffine.Point) ⧸
        LinearMap.ker π) = r := by
      rw [(π.quotKerEquivOfSurjective Prod.fst_surjective).finrank_eq, Module.finrank_fin_fun]
    have hk : Module.finrank ℤ (LinearMap.ker π) = 0 := by
      rw [LinearMap.ker_fst,
        LinearMap.finrank_range_of_inj (LinearMap.inr_injective (R := ℤ)
          (M := Fin r → ℤ) (M₂ := AddCommGroup.torsion W.toAffine.Point)), htor_rk]
    rw [e.toIntLinearEquiv.finrank_eq]
    omega
  exact hr ▸ ⟨e⟩

end AmbientMazurBridges

/-! ### `@[megatheorem_corollary]` consequences of `mazur_torsion` -/

section MazurCorollaries

/-- Bundled `@[megatheorem_corollary]` fine structural consequences of Mazur's rational torsion
theorem (`mazur_torsion`) for every elliptic curve `W` over `ℚ`:
1. every rational torsion point has additive order in `mazurCyclicOrders` and is killed by `2520`;
2. for every odd prime `p`, `W(ℚ)_tors` is `p`-cyclic and `|W(ℚ)[p]| ≤ p`;
3. `W(ℚ)_tors` fails to be cyclic iff it is isomorphic to `ZMod 2 × ZMod (2 * m)` for some
   `m ∈ mazurBicyclicHalves`;
4. `W(ℚ)_tors` is cyclic whenever `4 ∤ |W(ℚ)_tors|` or `Odd |W(ℚ)_tors|`;
5. `|W(ℚ)[2]| ≤ 4`, and `W(ℚ)[p]` is trivial for every prime `p ≥ 11`.
Combined with the standalone (under standard Lean axioms) splitting
`nonempty_addEquiv_fin_finrank_prod_torsion_point`
and `mazur_torsion_corollaries`, these yield the full Mordell–Weil + Mazur structure theorem
and cardinality bounds on `RationalPoints W.toAbelianVariety`. -/
@[megatheorem_corollary]
theorem mazur_torsion_fine_structure (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    (∀ {P : W.toAffine.Point}, IsOfFinAddOrder P →
      addOrderOf P ∈ mazurCyclicOrders ∧ 2520 • P = 0) ∧
    (∀ {p : ℕ}, p.Prime → p ≠ 2 →
      IsAddLCyclic p (AddCommGroup.torsion W.toAffine.Point) ∧
      Nat.card (AddSubgroup.torsionBy W.toAffine.Point (p : ℤ)) ≤ p) ∧
    (¬ IsAddCyclic (AddCommGroup.torsion W.toAffine.Point) ↔
      ∃ m ∈ mazurBicyclicHalves,
        Nonempty (AddCommGroup.torsion W.toAffine.Point ≃+ ZMod 2 × ZMod (2 * m))) ∧
    (¬ 4 ∣ Nat.card (AddCommGroup.torsion W.toAffine.Point) →
      IsAddCyclic (AddCommGroup.torsion W.toAffine.Point)) ∧
    (Odd (Nat.card (AddCommGroup.torsion W.toAffine.Point)) →
      IsAddCyclic (AddCommGroup.torsion W.toAffine.Point)) ∧
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point (2 : ℤ)) ≤ 4 ∧
    (∀ {p : ℕ}, p.Prime → 11 ≤ p →
      Subsingleton (AddSubgroup.torsionBy W.toAffine.Point (p : ℤ))) :=
  let hM := mazur_torsion W
  ⟨fun hP ↦ addOrderOf_mem_and_nsmul_2520_of_isMazurTorsionGroup hM hP,
   fun hp hp2 ↦
     ⟨IsMazurTorsionGroup.isAddLCyclic_of_odd_prime hM hp hp2,
      natCard_torsionBy_odd_prime_le_of_isMazurTorsionGroup hM hp hp2⟩,
   IsMazurTorsionGroup.not_isAddCyclic_iff hM,
   fun h4 ↦ IsMazurTorsionGroup.isAddCyclic_of_not_four_dvd_natCard hM h4,
   fun hodd ↦ IsMazurTorsionGroup.isAddCyclic_of_odd_natCard hM hodd,
   natCard_torsionBy_two_le_four_of_isMazurTorsionGroup hM,
   fun hp hp11 ↦ subsingleton_torsionBy_of_prime_ge_eleven_of_isMazurTorsionGroup hM hp hp11⟩

end MazurCorollaries

end TauCeti.AlgebraicGeometry.AbelianVariety
