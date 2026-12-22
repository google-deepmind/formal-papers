module

public import PaperLib.GroupTheory.Automorphism.Central
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.Extraspecial
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import TauCeti.GroupTheory.QuotientGroup.MulAut

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.SpecialNonCapable
import Mathlib.FieldTheory.Finiteness

/-!
# Special $p$-Group Power Maps, Automorphism Lifting, and Class-Two Models

This module develops odd-prime power maps, commutator rank bounds, class-2 normal-form extensions,
and Caranti's automorphism lifting theorem for finite special $p$-groups ($p$ prime):

1. **Odd-prime power map & commutator bounds**: `(xy)^p = x^p y^p` for `p ≠ 2`,
   `IsSpecialPGroup.powPrimeQuotientHom : H / [H, H] →* ℧₁(p, H)`, and
   `|[H, H]| ≤ p ^ (rank H).choose 2` with equality iff `IsSpecialPGroup.HasFreeCommutatorBasis`.
2. **Class-2 extensions `Group.ClassTwoZModExtension`**: Explicit group on `(Fin n → ZMod p) × W`
   with `g_i^p = q_i`, `[g_i, g_j] = c_{i,j}` (`i < j`), and universal property `lift`.
3. **Caranti's lifting theorem**: Unique normal form `∏ x_i^{a_i} z`,
   `IsSpecialPGroup.exists_mulAut_mapQuotient_eq_iff`, and
   `IsSpecialPGroup.centralAutSubgroup_eq_top_iff`.
4. **Witnesses**: `Group.heisenbergClassTwoEquiv`, full lifting on
   `TauCeti.HeisenbergGroup (ZMod p)` (`p ≠ 2`), `DihedralGroup 4` at `p = 2`, and non-lifting on
   the order-`p^5` Heisenberg central product.

## Main declarations

* `IsSpecialPGroup.{commutator_le_center, top_agemo_one_le_commutator, mul_pow_prime_of_odd,
  powPrimeQuotientHom*, natCard_agemo_le_natCard_quotient_commutator,
  natCard_commutator_le_pow_rank_choose_two, HasFreeCommutatorBasis*,
  existsUnique_normalForm_of_closure_eq_top, exists_mulAut_mapQuotient_eq_iff,
  centralAutSubgroup_eq_top_iff}`.
* `Group.ClassTwoZModExtension`, `Group.natCard_classTwoZModExtension`,
  `Group.ClassTwoZModExtension.{pow_prime_sq_eq_one, exponent_dvd_prime_sq, isPGroup, gen, ofW,
  commutator_le_center, gen_pow_prime, commutatorElement_gen_gen,
  closure_gen_sup_range_ofW_eq_top, lift}`.
* `Group.heisenbergClassTwoEquiv`, `IsSpecialPGroup.hasFreeCommutatorBasis_heisenbergGroup_zmod`,
  `MulAut.exists_mulAut_mapQuotient_eq_heisenbergGroup_zmod`,
  `MulAut.centralAutSubgroup_heisenbergGroup_zmod_ne_top`,
  `Group.CentralProduct.*_centralProduct_heisenberg`,
  `DihedralGroup.exists_mul_sq_ne_dihedralGroup_four`.

## References

* Rahul Dattatraya Kitture, Manoj K. Yadav, *Note on Caranti's Method of Construction of Miller
  groups*, arXiv:1607.02247 (2016) (source licensed under CC0 1.0).
-/

public section

open scoped commutatorElement

/-! ### 1. Odd-Prime Power Homomorphism and Commutator Bounds -/

namespace IsSpecialPGroup

section OddPowerAndBounds

variable {p : ℕ} {H : Type*} [Group H]

/-- In any special $p$-group $H$, $[H, H] \le Z(H)$. -/
theorem commutator_le_center (hH : IsSpecialPGroup p H) : commutator H ≤ Subgroup.center H := by
  rcases (isSpecialPGroup_iff.mp hH).2 with ⟨_, _⟩ | ⟨_, hZ⟩
  · exact (le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id H))).trans_le bot_le
  · exact hZ.le

private lemma prime_dvd_choose_two_of_ne_two (hp : p.Prime) (hp2 : p ≠ 2) : p ∣ p.choose 2 := by
  rw [Nat.choose_two_right,
    Nat.mul_div_assoc _ (Nat.Odd.sub_odd (hp.odd_of_ne_two hp2) odd_one).two_dvd]
  exact dvd_mul_right p _

private lemma pow_prime_mem_agemo_one (x : H) : x ^ p ∈ (⊤ : Subgroup H).agemo p 1 := by
  simpa [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top x)

private lemma commutator_eq_closure_pair_lt (hH : IsSpecialPGroup p H) {d : ℕ} (x : Fin d → H)
    (hx : Subgroup.closure (Set.range x) = ⊤) :
    commutator H = Subgroup.closure {c : H | ∃ i j : Fin d, i < j ∧ c = ⁅x i, x j⁆} := by
  let K : Subgroup H := Subgroup.closure {c : H | ∃ i j : Fin d, i < j ∧ c = ⁅x i, x j⁆}
  have hK_le : K ≤ commutator H := by
    rw [Subgroup.closure_le]; rintro _ ⟨_, _, _, rfl⟩
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hK_norm : K.Normal := Subgroup.normal_of_le_center (hK_le.trans hH.commutator_le_center)
  refine le_antisymm ?_ hK_le
  rw [_root_.commutator_def, ← hx]
  refine TauCeti.commutator_closure_closure_le Subgroup.le_normalizer_of_normal
    Subgroup.le_normalizer_of_normal fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ ↦ ?_
  subst hi hj; rcases lt_trichotomy i j with hij | rfl | hji
  · exact Subgroup.subset_closure ⟨i, j, hij, rfl⟩
  · rw [commutatorElement_self]; exact K.one_mem
  · rw [← commutatorElement_inv]; exact K.inv_mem (Subgroup.subset_closure ⟨j, i, hji, rfl⟩)

variable [Fact p.Prime]

/-- In a non-abelian special $p$-group $H$ ($p$ prime), $\mho_1(p, H) \le [H, H]$. -/
theorem top_agemo_one_le_commutator (hH : IsSpecialPGroup p H) (hnc : ¬ IsMulCommutative H) :
    (⊤ : Subgroup H).agemo p 1 ≤ commutator H := by
  refine Subgroup.agemo_le_iff.mpr fun x _ ↦ ?_
  rw [pow_one, hH.commutator_eq_center_of_not_isMulCommutative hnc]
  exact (isSpecialPGroup_iff.mp hH).1.pow_prime_mem_center
    (hH.frattini_eq_commutator_of_not_isMulCommutative hnc)
    (hH.commutator_eq_center_of_not_isMulCommutative hnc) x

private lemma pow_prime_mem_commutator (hH : IsSpecialPGroup p H) (hnc : ¬ IsMulCommutative H)
    (x : H) : x ^ p ∈ commutator H :=
  hH.top_agemo_one_le_commutator hnc (pow_prime_mem_agemo_one x)

/-- In a special $p$-group for an odd prime $p$, $(x y)^p = x^p y^p$. -/
theorem mul_pow_prime_of_odd (hH : IsSpecialPGroup p H) (hp2 : p ≠ 2) (x y : H) :
    (x * y) ^ p = x ^ p * y ^ p := by
  rcases (isSpecialPGroup_iff.mp hH).2 with ⟨hcomm, _⟩ | ⟨hΦ, hZ⟩
  · exact Commute.mul_pow (show Commute x y from hcomm.is_comm.comm x y) p
  · have hcZ : ⁅y, x⁆ ∈ Subgroup.center H := hZ.le (_root_.commutator_def H ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x))
    rw [(show Commute x ⁅y, x⁆ from Subgroup.mem_center_iff.mp hcZ x)
      |>.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two
        (Subgroup.mem_center_iff.mp hcZ y) p]
    obtain ⟨k, hk⟩ := prime_dvd_choose_two_of_ne_two Fact.out hp2
    rw [hk, pow_mul, (isSpecialPGroup_iff.mp hH).1.commutatorElement_pow_prime_eq_one hΦ hZ y x,
      one_pow, mul_one]

private def powPrimeAgemoHom (hH : IsSpecialPGroup p H) (hp2 : p ≠ 2) :
    H →* (⊤ : Subgroup H).agemo p 1 where
  toFun x := ⟨x ^ p, pow_prime_mem_agemo_one x⟩
  map_one' := Subtype.ext (one_pow p); map_mul' x y := Subtype.ext (hH.mul_pow_prime_of_odd hp2 x y)

/-- For a special $p$-group $H$ ($p$ odd prime), the $p$-th power homomorphism
$H / [H, H] \to \mho_1(p, H)$ sending $x [H, H] \mapsto x^p$. -/
def powPrimeQuotientHom (hH : IsSpecialPGroup p H) (hp2 : p ≠ 2) :
    H ⧸ commutator H →* (⊤ : Subgroup H).agemo p 1 :=
  QuotientGroup.lift (commutator H) (hH.powPrimeAgemoHom hp2) fun _ hz ↦ by
    rw [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one]
    exact hH.center_pow_prime_eq_one (hH.commutator_le_center hz)

/-- Definitional unfolding of `IsSpecialPGroup.powPrimeQuotientHom` on a coset. -/
theorem powPrimeQuotientHom_def (hH : IsSpecialPGroup p H) (hp2 : p ≠ 2) (x : H) :
    hH.powPrimeQuotientHom hp2 (x : H ⧸ commutator H) = ⟨x ^ p, by
      simpa [pow_one] using Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top x)⟩ :=
  (rfl)

/-- The underlying group element of `hH.powPrimeQuotientHom hp2 (x : H ⧸ commutator H)` is
`x ^ p`. -/
@[simp, grind =] theorem powPrimeQuotientHom_apply (hH : IsSpecialPGroup p H) (hp2 : p ≠ 2)
    (x : H) :
    ((hH.powPrimeQuotientHom hp2 (x : H ⧸ commutator H) : (⊤ : Subgroup H).agemo p 1) : H) =
      x ^ p := (rfl)

/-- For an odd prime $p$ and special $p$-group $H$, `IsSpecialPGroup.powPrimeQuotientHom` is
surjective onto $\mho_1(p, H)$. -/
theorem powPrimeQuotientHom_surjective (hH : IsSpecialPGroup p H) (hp2 : p ≠ 2) :
    Function.Surjective (hH.powPrimeQuotientHom hp2) := by
  rw [← MonoidHom.range_eq_top, Subgroup.eq_top_iff']; rintro ⟨y, hy⟩
  have hle : (⊤ : Subgroup H).agemo p 1 ≤
      (hH.powPrimeQuotientHom hp2).range.map ((⊤ : Subgroup H).agemo p 1).subtype :=
    Subgroup.agemo_le_iff.mpr fun x _ ↦
      ⟨hH.powPrimeQuotientHom hp2 (x : H ⧸ commutator H), ⟨x, rfl⟩, by simp [pow_one]⟩
  obtain ⟨z, hz, hzy⟩ := hle hy; exact (Subtype.ext hzy : z = ⟨y, hy⟩) ▸ hz

/-- In a finite special $p$-group $H$ for an odd prime $p$, $|\mho_1(p, H)| \le |H / [H, H]|$. -/
theorem natCard_agemo_le_natCard_quotient_commutator [Finite H] (hH : IsSpecialPGroup p H)
    (hp2 : p ≠ 2) :
    Nat.card ↥((⊤ : Subgroup H).agemo p 1) ≤ Nat.card (H ⧸ commutator H) :=
  Nat.card_le_card_of_surjective _ (hH.powPrimeQuotientHom_surjective hp2)

@[instance_reducible]
private def commutatorCommGroup (hH : IsSpecialPGroup p H) : CommGroup ↥(commutator H) where
  mul_comm a b :=
    Subtype.ext (Subgroup.mem_center_iff.mp (hH.commutator_le_center a.property) b.val).symm

@[instance_reducible]
private def commutatorZModModule (hH : IsSpecialPGroup p H) :
    let _ := hH.commutatorCommGroup; Module (ZMod p) (Additive ↥(commutator H)) :=
  let _ := hH.commutatorCommGroup
  AddCommGroup.zmodModule fun v ↦ Additive.toMul.injective <| Subtype.ext <| by
    rw [toMul_nsmul, toMul_zero, OneMemClass.coe_one, Subgroup.coe_pow]
    exact hH.center_pow_prime_eq_one (hH.commutator_le_center v.toMul.property)

private noncomputable def commutatorPairLinearMap (hH : IsSpecialPGroup p H) {d : ℕ}
    (x : Fin d → H) :
    let _ := hH.commutatorCommGroup; let _ := hH.commutatorZModModule
    ({ij : Fin d × Fin d // ij.1 < ij.2} → ZMod p) →ₗ[ZMod p] Additive ↥(commutator H) :=
  let _ := hH.commutatorCommGroup; let _ := hH.commutatorZModModule
  { toFun := fun c ↦ ∑ ij : {ij : Fin d × Fin d // ij.1 < ij.2}, c ij • Additive.ofMul
      (⟨⁅x ij.val.1, x ij.val.2⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
        (Subgroup.mem_top _)⟩ : ↥(commutator H))
    map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }

private lemma commutatorPairLinearMap_surjective (hH : IsSpecialPGroup p H) {d : ℕ}
    (x : Fin d → H) (hx : Subgroup.closure (Set.range x) = ⊤) :
    let _ := hH.commutatorCommGroup; let _ := hH.commutatorZModModule
    Function.Surjective (hH.commutatorPairLinearMap x) := by
  classical
  dsimp only
  let _ := hH.commutatorCommGroup; let _ := hH.commutatorZModModule
  let f := hH.commutatorPairLinearMap x
  have hle : commutator H ≤ ((AddMonoidHom.toMultiplicativeLeft f.toAddMonoidHom).range).map
      (commutator H).subtype := by
    refine le_trans (le_of_eq (hH.commutator_eq_closure_pair_lt x hx)) ?_
    rw [Subgroup.closure_le]; rintro _ ⟨i, j, hij, rfl⟩
    refine ⟨⟨⁅x i, x j⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
      (Subgroup.mem_top _)⟩, ⟨Multiplicative.ofAdd (Pi.single ⟨(i, j), hij⟩ (1 : ZMod p)), ?_⟩,
      rfl⟩
    apply Additive.ofMul.injective; change f (Pi.single ⟨(i, j), hij⟩ 1) = _
    simp only [f, commutatorPairLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single ⟨(i, j), hij⟩ (fun k _ hkne ↦ by simp [Pi.single_eq_of_ne hkne])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]; simp
  intro w; obtain ⟨_, ⟨m, hm⟩, hzw⟩ := hle w.toMul.property
  exact ⟨m.toAdd, Additive.toMul.injective (Subtype.ext ((congrArg Subtype.val hm).trans hzw))⟩

private lemma card_pair_lt (d : ℕ) :
    Fintype.card {ij : Fin d × Fin d // ij.1 < ij.2} = d.choose 2 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]

private lemma rank_witness (G : Type*) [Group G] [Finite G] :
    ∃ x : Fin (Group.rank G) → G, Subgroup.closure (Set.range x) = ⊤ := by
  obtain ⟨S, hScard, hScl⟩ := Group.rank_spec G
  let e : Fin (Group.rank G) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  refine ⟨fun i ↦ (e i).val, ?_⟩
  rw [show Set.range (fun i ↦ (e i).val) = (S : Set G) by
    ext g; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hg ↦ ⟨e.symm ⟨g, hg⟩, by simp⟩⟩, hScl]

/-- In a finite special $p$-group $H$ ($p$ prime), $|[H, H]| \le p^{\binom{\mathrm{rank}(H)}{2}}$.
-/
theorem natCard_commutator_le_pow_rank_choose_two [Finite H] (hH : IsSpecialPGroup p H) :
    Nat.card ↥(commutator H) ≤ p ^ (Group.rank H).choose 2 := by
  let _ := hH.commutatorCommGroup; let _ := hH.commutatorZModModule
  obtain ⟨x, hx⟩ := rank_witness H
  have hle := Nat.card_le_card_of_surjective _ (hH.commutatorPairLinearMap_surjective x hx)
  rwa [Nat.card_congr Additive.toMul, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := {ij : Fin (Group.rank H) × Fin (Group.rank H) // ij.1 < ij.2}),
    card_pair_lt] at hle

end OddPowerAndBounds

section FreeCommutatorBasis

/-- A group $H$ *has a free commutator basis* at $p$ if $H$ is finitely generated, $[H, H]$ is
commutative of exponent dividing $p$, and there exists a $\mathrm{rank}(H)$-element generating
tuple $x$ of $H$ whose commutators $\{[x_i, x_j] \mid i < j\}$ form a
$(\mathbb{Z}/p\mathbb{Z})$-basis of $\mathrm{Additive}([H, H])$. -/
def HasFreeCommutatorBasis (p : ℕ) (H : Type*) [Group H] : Prop :=
  ∃ (hfg : Group.FG H) (hc : IsMulCommutative ↥(commutator H))
    (hp : ∀ z : ↥(commutator H), z ^ p = 1) (x : Fin (Group.rank H) → H),
    Subgroup.closure (Set.range x) = ⊤ ∧
      let _ : CommGroup ↥(commutator H) :=
        { toGroup := inferInstance, mul_comm := have := hc; mul_comm' }
      let _ : Module (ZMod p) (Additive ↥(commutator H)) := AddCommGroup.zmodModule fun v ↦
        Additive.toMul.injective (by rw [toMul_nsmul, hp v.toMul, toMul_zero])
      Function.Bijective
        (fun c : {ij : Fin (Group.rank H) × Fin (Group.rank H) // ij.1 < ij.2} → ZMod p ↦
          ∑ ij, c ij • Additive.ofMul (⟨⁅x ij.val.1, x ij.val.2⁆,
            Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ :
              ↥(commutator H)))

/-- Definitional unfolding of `IsSpecialPGroup.HasFreeCommutatorBasis`. -/
theorem hasFreeCommutatorBasis_def (p : ℕ) (H : Type*) [Group H] :
    HasFreeCommutatorBasis p H =
      (∃ (hfg : Group.FG H) (hc : IsMulCommutative ↥(commutator H))
        (hp : ∀ z : ↥(commutator H), z ^ p = 1) (x : Fin (Group.rank H) → H),
        Subgroup.closure (Set.range x) = ⊤ ∧
          let _ : CommGroup ↥(commutator H) :=
            { toGroup := inferInstance, mul_comm := have := hc; mul_comm' }
          let _ : Module (ZMod p) (Additive ↥(commutator H)) := AddCommGroup.zmodModule fun v ↦
            Additive.toMul.injective (by rw [toMul_nsmul, hp v.toMul, toMul_zero])
          Function.Bijective
            (fun c : {ij : Fin (Group.rank H) × Fin (Group.rank H) // ij.1 < ij.2} → ZMod p ↦
              ∑ ij, c ij • Additive.ofMul (⟨⁅x ij.val.1, x ij.val.2⁆,
                Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ :
                  ↥(commutator H)))) := (rfl)

/-- A finite special $p$-group $H$ ($p$ prime) has a free commutator basis if and only if
$|[H, H]| = p^{\binom{\mathrm{rank}(H)}{2}}$. -/
theorem hasFreeCommutatorBasis_iff_natCard_commutator_eq {p : ℕ} [Fact p.Prime] {H : Type*}
    [Group H] [Finite H] (hH : IsSpecialPGroup p H) :
    HasFreeCommutatorBasis p H ↔ Nat.card ↥(commutator H) = p ^ (Group.rank H).choose 2 := by
  classical
  constructor
  · rintro ⟨_, _, _, _, _, hbij⟩
    rw [← Nat.card_congr Additive.toMul, ← Nat.card_congr (Equiv.ofBijective _ hbij),
      Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, card_pair_lt]
  · intro hcard
    let _ := hH.commutatorCommGroup; let _ := hH.commutatorZModModule
    obtain ⟨x, hx⟩ := rank_witness H
    have hdom : Nat.card ({ij : Fin (Group.rank H) × Fin (Group.rank H) // ij.1 < ij.2} → ZMod p) =
        Nat.card (Additive ↥(commutator H)) := by
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, card_pair_lt,
        Nat.card_congr Additive.toMul, hcard]
    exact ⟨inferInstance, ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp
        (hH.commutator_le_center a.property) b.val).symm⟩⟩,
      fun z ↦ Subtype.ext (hH.center_pow_prime_eq_one (hH.commutator_le_center z.property)),
      x, hx, (Nat.bijective_iff_surjective_and_card _).mpr
        ⟨hH.commutatorPairLinearMap_surjective x hx, hdom⟩⟩

end FreeCommutatorBasis

end IsSpecialPGroup

/-! ### 2. Class-2 Prime-Power Normal-Form Extensions -/

namespace Group

/-- Explicit normal-form class-2 extension on `(Fin n → ZMod p) × W` with $p$-th power cocycle
$q : \mathrm{Fin}\, n \to W$ and commutator parameters $c : \mathrm{Fin}\, n \to \mathrm{Fin}\, n
\to W$. -/
@[ext]
structure ClassTwoZModExtension (p n : ℕ) (W : Type*) (q : Fin n → W)
    (c : Fin n → Fin n → W) where
  /-- The quotient coordinate in `Fin n → ZMod p`. -/
  v : Fin n → ZMod p
  /-- The central coordinate in `W`. -/
  w : W

/-- Coordinate equivalence `ClassTwoZModExtension p n W q c ≃ (Fin n → ZMod p) × W`. -/
def ClassTwoZModExtension.equivProd (p n : ℕ) (W : Type*) (q : Fin n → W)
    (c : Fin n → Fin n → W) : ClassTwoZModExtension p n W q c ≃ (Fin n → ZMod p) × W where
  toFun a := (a.v, a.w); invFun x := ⟨x.1, x.2⟩; left_inv _ := rfl; right_inv _ := rfl

/-- Order formula `Nat.card (ClassTwoZModExtension p n W q c) = p ^ n * Nat.card W`. -/
theorem natCard_classTwoZModExtension {p n : ℕ} {W : Type*} {q : Fin n → W}
    {c : Fin n → Fin n → W} : Nat.card (ClassTwoZModExtension p n W q c) = p ^ n * Nat.card W := by
  rw [Nat.card_congr (ClassTwoZModExtension.equivProd p n W q c), Nat.card_prod, Nat.card_fun,
    Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

namespace ClassTwoZModExtension

section Core

variable {p n : ℕ} {W : Type*} {q : Fin n → W} {c : Fin n → Fin n → W}

@[simp, grind =] theorem equivProd_apply (a : ClassTwoZModExtension p n W q c) :
    equivProd p n W q c a = (a.v, a.w) := (rfl)

@[simp, grind =] theorem equivProd_symm_apply (x : (Fin n → ZMod p) × W) :
    (equivProd p n W q c).symm x = ⟨x.1, x.2⟩ := (rfl)

instance instFinite [Fact p.Prime] [Finite W] : Finite (ClassTwoZModExtension p n W q c) :=
  Finite.of_equiv _ (equivProd p n W q c).symm

/-- The $i$-th basis generator `gen q c i = ⟨Pi.single i 1, 0⟩` of `ClassTwoZModExtension`. -/
def gen [Zero W] (q : Fin n → W) (c : Fin n → Fin n → W) (i : Fin n) :
    ClassTwoZModExtension p n W q c := ⟨Pi.single i 1, 0⟩

/-- Unfolding equation for `ClassTwoZModExtension.gen`. -/
theorem gen_def [Zero W] (q : Fin n → W) (c : Fin n → Fin n → W) (i : Fin n) :
    gen (p := p) q c i = ⟨Pi.single i 1, 0⟩ := (rfl)

@[simp, grind =] theorem gen_v [Zero W] (q : Fin n → W) (c : Fin n → Fin n → W) (i : Fin n) :
    (gen (p := p) q c i).v = Pi.single i 1 := (rfl)

@[simp, grind =] theorem gen_w [Zero W] (q : Fin n → W) (c : Fin n → Fin n → W) (i : Fin n) :
    (gen (p := p) q c i).w = 0 := (rfl)

end Core

section CocycleHelpers

variable {p n : ℕ} {W : Type*} [AddCommGroup W]

private def carryCocycle (q : Fin n → W) (u v : Fin n → ZMod p) : W :=
  ∑ i : Fin n, (((u i).val + (v i).val) / p : ℕ) • q i

private lemma sum_carry_eq_zero_of_lt (q : Fin n → W) {u v : Fin n → ZMod p}
    (hlt : ∀ i, (u i).val + (v i).val < p) :
    (∑ i : Fin n, (((u i).val + (v i).val) / p : ℕ) • q i) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by rw [Nat.div_eq_of_lt (hlt i), zero_smul]

private lemma sum_bilin_eq_zero_of [Module (ZMod p) W] (c : Fin n → Fin n → W)
    {u v : Fin n → ZMod p} (h0 : ∀ i j, j < i → u i * v j = 0) :
    (∑ i : Fin n, ∑ j ∈ Finset.Iio i, (u i * v j) • c j i) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
    rw [h0 i j (Finset.mem_Iio.mp hj), zero_smul]

private lemma carryCocycle_assoc [Fact p.Prime] (q : Fin n → W) (u v z : Fin n → ZMod p) :
    carryCocycle (p := p) q u v + carryCocycle (p := p) q (u + v) z =
      carryCocycle (p := p) q v z + carryCocycle (p := p) q u (v + z) := by
  simp only [carryCocycle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← add_nsmul, ← add_nsmul]; congr 1
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [show ((u i).val + (v i).val) / p + (((u + v) i).val + (z i).val) / p =
      ((u i).val + (v i).val + (z i).val) / p by
    rw [Pi.add_apply, ZMod.val_add]
    conv_rhs => rw [← Nat.div_add_mod ((u i).val + (v i).val) p, add_assoc, Nat.mul_add_div hp],
    show ((v i).val + (z i).val) / p + ((u i).val + ((v + z) i).val) / p =
      ((u i).val + (v i).val + (z i).val) / p by
    rw [Pi.add_apply, ZMod.val_add]
    conv_rhs => rw [add_assoc, ← Nat.div_add_mod ((v i).val + (z i).val) p, add_comm ((u i).val),
      add_assoc, Nat.mul_add_div hp, add_comm (((v i).val + (z i).val) % p)]]

end CocycleHelpers

section GroupInstance

variable {p n : ℕ} {W : Type*} {q : Fin n → W} {c : Fin n → Fin n → W}
  [Fact p.Prime] [AddCommGroup W] [Module (ZMod p) W]

private lemma bilin_cocycle_add_left (u₁ u₂ v : Fin n → ZMod p) :
    (∑ i : Fin n, ∑ j ∈ Finset.Iio i, ((u₁ + u₂) i * v j) • c j i) =
      (∑ i : Fin n, ∑ j ∈ Finset.Iio i, (u₁ i * v j) • c j i) +
        ∑ i : Fin n, ∑ j ∈ Finset.Iio i, (u₂ i * v j) • c j i := by
  simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]

private lemma bilin_cocycle_add_right (u v₁ v₂ : Fin n → ZMod p) :
    (∑ i : Fin n, ∑ j ∈ Finset.Iio i, (u i * (v₁ + v₂) j) • c j i) =
      (∑ i : Fin n, ∑ j ∈ Finset.Iio i, (u i * v₁ j) • c j i) +
        ∑ i : Fin n, ∑ j ∈ Finset.Iio i, (u i * v₂ j) • c j i := by
  simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

/-- Canonical `Group` instance on `Group.ClassTwoZModExtension p n W q c`. -/
instance instGroup : Group (ClassTwoZModExtension p n W q c) where
  mul a b := ⟨a.v + b.v, a.w + b.w +
    (∑ i : Fin n, (((a.v i).val + (b.v i).val) / p : ℕ) • q i) -
      ∑ i : Fin n, ∑ j ∈ Finset.Iio i, (a.v i * b.v j) • c j i⟩
  one := ⟨0, 0⟩
  inv a := ⟨-a.v, -a.w - (∑ i : Fin n, ((((-a.v) i).val + (a.v i).val) / p : ℕ) • q i) +
    ∑ i : Fin n, ∑ j ∈ Finset.Iio i, ((-a.v) i * a.v j) • c j i⟩
  mul_assoc a b d := by
    ext i <;> [exact congrFun (add_assoc a.v b.v d.v) i; skip]
    · change a.w + b.w + carryCocycle q a.v b.v -
          (∑ i : Fin n, ∑ j ∈ Finset.Iio i, (a.v i * b.v j) • c j i) + d.w +
          carryCocycle q (a.v + b.v) d.v -
          (∑ i : Fin n, ∑ j ∈ Finset.Iio i, ((a.v + b.v) i * d.v j) • c j i) =
        a.w + (b.w + d.w + carryCocycle q b.v d.v -
          (∑ i : Fin n, ∑ j ∈ Finset.Iio i, (b.v i * d.v j) • c j i)) +
          carryCocycle q a.v (b.v + d.v) -
          (∑ i : Fin n, ∑ j ∈ Finset.Iio i, (a.v i * (b.v + d.v) j) • c j i)
      have hcarry := carryCocycle_assoc q a.v b.v d.v
      rw [bilin_cocycle_add_left, bilin_cocycle_add_right]; abel_nf at hcarry ⊢; rw [← sub_eq_zero]
      calc _ = carryCocycle q a.v b.v + carryCocycle q (a.v + b.v) d.v -
            (carryCocycle q b.v d.v + carryCocycle q a.v (b.v + d.v)) := by abel
        _ = 0 := by rw [hcarry, sub_self]
  one_mul a := by
    ext i <;> [exact congrFun (zero_add a.v) i;
      exact (by simp [Nat.div_eq_of_lt (ZMod.val_lt _)] : 0 + a.w + (∑ i : Fin n,
        (((0 : ZMod p).val + (a.v i).val) / p : ℕ) • q i) -
        (∑ i : Fin n, ∑ j ∈ Finset.Iio i, ((0 : ZMod p) * a.v j) • c j i) = a.w)]
  mul_one a := by
    ext i <;> [exact congrFun (add_zero a.v) i;
      exact (by simp [Nat.div_eq_of_lt (ZMod.val_lt _)] : a.w + 0 + (∑ i : Fin n,
        (((a.v i).val + (0 : ZMod p).val) / p : ℕ) • q i) -
        (∑ i : Fin n, ∑ j ∈ Finset.Iio i, (a.v i * (0 : ZMod p)) • c j i) = a.w)]
  inv_mul_cancel a := by
    ext i <;> [exact congrFun (neg_add_cancel a.v) i;
      exact (by abel : -a.w - (∑ i : Fin n, ((((-a.v) i).val + (a.v i).val) / p : ℕ) • q i) +
        (∑ i : Fin n, ∑ j ∈ Finset.Iio i, ((-a.v) i * a.v j) • c j i) + a.w +
        (∑ i : Fin n, ((((-a.v) i).val + (a.v i).val) / p : ℕ) • q i) -
        (∑ i : Fin n, ∑ j ∈ Finset.Iio i, ((-a.v) i * a.v j) • c j i) = 0)]

@[simp, grind =] theorem mul_v (a b : ClassTwoZModExtension p n W q c) : (a * b).v = a.v + b.v :=
  (rfl)

@[simp, grind =] theorem mul_w (a b : ClassTwoZModExtension p n W q c) :
    (a * b).w = a.w + b.w + (∑ i : Fin n, (((a.v i).val + (b.v i).val) / p : ℕ) • q i) -
      ∑ i : Fin n, ∑ j ∈ Finset.Iio i, (a.v i * b.v j) • c j i := (rfl)

@[simp, grind =] theorem one_v : (1 : ClassTwoZModExtension p n W q c).v = 0 := (rfl)

@[simp, grind =] theorem one_w : (1 : ClassTwoZModExtension p n W q c).w = 0 := (rfl)

@[simp, grind =] theorem inv_v (a : ClassTwoZModExtension p n W q c) : a⁻¹.v = -a.v := (rfl)

/-- Every element of `ClassTwoZModExtension p n W q c` satisfies `a ^ p ^ 2 = 1`. -/
theorem pow_prime_sq_eq_one (a : ClassTwoZModExtension p n W q c) : a ^ p ^ 2 = 1 := by
  have hpow_v : ∀ (k : ℕ) (x : ClassTwoZModExtension p n W q c), (x ^ k).v = k • x.v :=
    fun k x ↦ by
      induction k with | zero => ext i; simp | succ k ih => ext i; simp [pow_succ, ih, add_smul]
  have hpow_zero : ∀ w : W, (⟨0, w⟩ : ClassTwoZModExtension p n W q c) ^ p = 1 := fun w ↦ by
    have hk : ∀ k : ℕ, (⟨0, w⟩ : ClassTwoZModExtension p n W q c) ^ k = ⟨0, k • w⟩ :=
      fun k ↦ by
        induction k with | zero => ext <;> simp | succ k ih =>
          rw [pow_succ, ih]; ext i <;> simp [Nat.div_eq_of_lt (Fact.out : p.Prime).pos, add_smul]
    rw [hk p, ZModModule.char_nsmul_eq_zero p]; rfl
  rw [sq, pow_mul]
  have hv0 : (a ^ p).v = 0 := by rw [hpow_v, ZModModule.char_nsmul_eq_zero p]
  rw [show a ^ p = ⟨0, (a ^ p).w⟩ from by ext <;> simp [hv0]]; exact hpow_zero _

/-- The exponent of `ClassTwoZModExtension p n W q c` divides `p ^ 2`. -/
theorem exponent_dvd_prime_sq : Monoid.exponent (ClassTwoZModExtension p n W q c) ∣ p ^ 2 :=
  Monoid.exponent_dvd_of_forall_pow_eq_one pow_prime_sq_eq_one

/-- Every `ClassTwoZModExtension p n W q c` is a $p$-group (exponent dividing $p^2$). -/
theorem isPGroup : IsPGroup p (ClassTwoZModExtension p n W q c) :=
  fun a ↦ ⟨2, pow_prime_sq_eq_one a⟩

/-- Elements `⟨0, w⟩` lie in the center of `ClassTwoZModExtension p n W q c`. -/
theorem zero_mk_mem_center (w : W) :
    (⟨0, w⟩ : ClassTwoZModExtension p n W q c) ∈
      Subgroup.center (ClassTwoZModExtension p n W q c) := by
  rw [Subgroup.mem_center_iff]; intro b; ext i <;> simp [Nat.div_eq_of_lt (ZMod.val_lt _), add_comm]

/-- Canonical additive inclusion `W →+ Additive (Subgroup.center (ClassTwoZModExtension ...))`. -/
def ofW (q : Fin n → W) (c : Fin n → Fin n → W) :
    W →+ Additive ↥(Subgroup.center (ClassTwoZModExtension p n W q c)) where
  toFun w := Additive.ofMul ⟨⟨0, w⟩, zero_mk_mem_center w⟩
  map_zero' := rfl
  map_add' _ _ := Additive.toMul.injective <| Subtype.ext <| by
    ext i <;> simp [Nat.div_eq_of_lt (Fact.out : p.Prime).pos]

/-- Unfolding equation for `ClassTwoZModExtension.ofW`. -/
theorem ofW_def (q : Fin n → W) (c : Fin n → Fin n → W) (w : W) :
    ofW (p := p) q c w = Additive.ofMul ⟨⟨0, w⟩, zero_mk_mem_center w⟩ := (rfl)

/-- The underlying group element of `ofW q c w` is `⟨0, w⟩`. -/
@[simp, grind =] theorem coe_ofW_apply (q : Fin n → W) (c : Fin n → Fin n → W) (w : W) :
    ((Additive.toMul (ofW (p := p) q c w) : Subgroup.center (ClassTwoZModExtension p n W q c)) :
      ClassTwoZModExtension p n W q c) = ⟨0, w⟩ := (rfl)

/-- Every commutator of `ClassTwoZModExtension p n W q c` lies in its center. -/
theorem commutator_le_center :
    commutator (ClassTwoZModExtension p n W q c) ≤
      Subgroup.center (ClassTwoZModExtension p n W q c) := by
  rw [_root_.commutator_def, Subgroup.commutator_le]; intro a _ b _
  let π : ClassTwoZModExtension p n W q c →* Multiplicative (Fin n → ZMod p) :=
    { toFun := fun g ↦ Multiplicative.ofAdd g.v, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hv : ⁅a, b⁆.v = 0 := Multiplicative.ofAdd.injective <|
    (map_commutatorElement π a b).symm.trans (commutatorElement_eq_one_iff_mul_comm.mpr
      (mul_comm (π a) (π b)))
  rw [show ⁅a, b⁆ = ⟨0, ⁅a, b⁆.w⟩ from by ext <;> simp [hv]]; exact zero_mk_mem_center _

private lemma sum_bilin_single_eq_zero (c : Fin n → Fin n → W) (i j : Fin n) (a b : ZMod p)
    (hij : i ≤ j) : (∑ m : Fin n, ∑ k ∈ Finset.Iio m, ((Pi.single i a : Fin n → ZMod p) m *
      (Pi.single j b : Fin n → ZMod p) k) • c k m) = 0 :=
  sum_bilin_eq_zero_of c fun m k hkm ↦ by
    by_cases hmi : m = i
    · subst hmi; simp [Pi.single_eq_of_ne (lt_of_lt_of_le hkm hij).ne]
    · simp [Pi.single_eq_of_ne hmi]

private lemma gen_pow_lt_prime (i : Fin n) {k : ℕ} (hk : k < p) :
    (gen (p := p) q c i) ^ k = ⟨Pi.single i (k : ZMod p), 0⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    have hk' : k < p := Nat.lt_of_succ_lt hk
    rw [pow_succ, ih hk']; ext m
    · simp [Pi.single_apply]; split_ifs <;> simp
    · simp only [mul_w, gen_v, gen_w, add_zero, zero_add]
      rw [sum_carry_eq_zero_of_lt q fun m ↦ (by
          by_cases hm : m = i
          · subst hm; rwa [Pi.single_eq_same, Pi.single_eq_same, ZMod.val_natCast_of_lt hk',
              ZMod.val_one p]
          · simp [Pi.single_eq_of_ne hm, (Fact.out : p.Prime).pos]),
        sum_bilin_single_eq_zero c i i _ _ le_rfl, sub_zero]

/-- The $p$-th power of the $i$-th generator equals `ofW q c (q i)`. -/
theorem gen_pow_prime (q : Fin n → W) (c : Fin n → Fin n → W) (i : Fin n) :
    (gen (p := p) q c i) ^ p =
      ((Additive.toMul (ofW (p := p) q c (q i)) :
        Subgroup.center (ClassTwoZModExtension p n W q c)) : ClassTwoZModExtension p n W q c) := by
  have hp : p.Prime := Fact.out; obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hp.pos
  have hk' : p = k + 1 := by omega
  have hk_lt : k < p := by omega
  rw [show (gen (p := p) q c i) ^ p = (gen (p := p) q c i) ^ (k + 1) from congrArg _ hk',
    pow_succ, gen_pow_lt_prime i hk_lt]
  ext m
  · simp only [mul_v, gen_v, Pi.add_apply, coe_ofW_apply, Pi.zero_apply, Pi.single_apply]
    split_ifs <;> simp [← Nat.cast_add_one, ← hk']
  · simp only [mul_w, gen_v, gen_w, add_zero, coe_ofW_apply]
    rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
        (fun hmem ↦ absurd (Finset.mem_univ i) hmem), Pi.single_eq_same, Pi.single_eq_same,
      ZMod.val_natCast_of_lt hk_lt, ZMod.val_one p, ← hk', Nat.div_self hp.pos, one_nsmul,
      sum_bilin_single_eq_zero c i i _ _ le_rfl, sub_zero, zero_add]

/-- For `i < j`, the commutator `⁅gen q c i, gen q c j⁆` equals `ofW q c (c i j)`. -/
theorem commutatorElement_gen_gen (q : Fin n → W) (c : Fin n → Fin n → W) {i j : Fin n}
    (hij : i < j) :
    ⁅gen (p := p) q c i, gen (p := p) q c j⁆ =
      ((Additive.toMul (ofW (p := p) q c (c i j)) :
        Subgroup.center (ClassTwoZModExtension p n W q c)) : ClassTwoZModExtension p n W q c) := by
  have hcarry0 : ∀ (a b : Fin n), a ≠ b → ∀ m,
      ((Pi.single a (1 : ZMod p) : Fin n → ZMod p) m).val +
        ((Pi.single b (1 : ZMod p) : Fin n → ZMod p) m).val < p := fun a b hab m ↦ by
    by_cases hma : m = a
    · subst hma; simp [Pi.single_eq_of_ne hab, ZMod.val_lt]
    · simp [Pi.single_eq_of_ne hma, ZMod.val_lt]
  have hij' : gen (p := p) q c i * gen (p := p) q c j = ⟨Pi.single i 1 + Pi.single j 1, 0⟩ := by
    ext m <;> [simp; simp only [mul_w, gen_v, gen_w, add_zero]]
    · rw [sum_carry_eq_zero_of_lt q (hcarry0 i j hij.ne),
        sum_bilin_single_eq_zero c i j 1 1 hij.le, sub_zero, zero_add]
  have hji' : gen (p := p) q c j * gen (p := p) q c i =
      ⟨Pi.single i 1 + Pi.single j 1, - c i j⟩ := by
    ext m <;> [simp [add_comm]; simp only [mul_w, gen_v, gen_w, add_zero]]
    · rw [sum_carry_eq_zero_of_lt q (hcarry0 j i hij.ne'), zero_add,
        Finset.sum_eq_single j (fun m _ hm ↦ Finset.sum_eq_zero fun k _ ↦ by
          simp [Pi.single_eq_of_ne hm]) (fun h ↦ absurd (Finset.mem_univ j) h),
        Finset.sum_eq_single i (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
          (fun h ↦ absurd (Finset.mem_Iio.mpr hij) h),
        Pi.single_eq_same, Pi.single_eq_same, one_mul, one_smul, zero_sub]
  rw [commutatorElement_def, mul_assoc (gen q c i * gen q c j) _ _,
    show (gen (p := p) q c i)⁻¹ * (gen (p := p) q c j)⁻¹ =
      (gen (p := p) q c j * gen (p := p) q c i)⁻¹ from (mul_inv_rev _ _).symm, hij', hji']
  apply mul_right_cancel (b := ⟨Pi.single i 1 + Pi.single j 1, - c i j⟩)
  rw [mul_assoc, inv_mul_cancel, mul_one]; ext m <;> simp [Nat.div_eq_of_lt (ZMod.val_lt _)]

private def tailHom (q : Fin (n + 1) → W) (c : Fin (n + 1) → Fin (n + 1) → W) :
    ClassTwoZModExtension p n W (fun i ↦ q i.succ) (fun i j ↦ c i.succ j.succ) →*
      ClassTwoZModExtension p (n + 1) W q c where
  toFun a := ⟨Fin.cons (0 : ZMod p) a.v, a.w⟩
  map_one' := by ext m <;> [refine Fin.cases ?_ ?_ m <;> simp; simp]
  map_mul' a b := by
    ext m <;> [refine Fin.cases ?_ ?_ m <;> simp; skip]
    · simp only [mul_w, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ZMod.val_zero, add_zero,
        Nat.zero_div, zero_nsmul, zero_add, show Finset.Iio (0 : Fin (n + 1)) = ∅ by ext k; simp,
        Finset.sum_empty]
      rw [show (∑ x : Fin n, ∑ x_1 ∈ Finset.Iio x.succ, (a.v x * (Fin.cons (0 : ZMod p) b.v :
            Fin (n + 1) → ZMod p) x_1) • c x_1 x.succ) =
          ∑ i : Fin n, ∑ j ∈ Finset.Iio i, (a.v i * b.v j) • c j.succ i.succ from
        Finset.sum_congr rfl fun i _ ↦ by
          rw [show Finset.Iio i.succ = insert 0 ((Finset.Iio i).image Fin.succ) by
            ext k; refine Fin.cases ?_ ?_ k <;> simp [Fin.succ_lt_succ_iff],
            Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)]
          simp]

private lemma tailHom_gen (q : Fin (n + 1) → W) (c : Fin (n + 1) → Fin (n + 1) → W) (i : Fin n) :
    tailHom q c (gen (p := p) (fun k ↦ q k.succ) (fun k l ↦ c k.succ l.succ) i) =
      gen (p := p) q c i.succ := by
  ext m <;> [refine Fin.cases ?_ ?_ m <;> simp [tailHom, Pi.single_apply, Fin.succ_ne_zero];
    simp [tailHom]]

private lemma list_prod_gen_eq : ∀ (n : ℕ) (q : Fin n → W) (c : Fin n → Fin n → W)
    (v : Fin n → ZMod p),
    ((List.finRange n).map fun i ↦ gen (p := p) q c i ^ (v i).val).prod = ⟨v, 0⟩
  | 0, _, _, v => by
    rw [List.finRange_zero, List.map_nil, List.prod_nil]; ext i <;> [exact i.elim0; rfl]
  | n + 1, q, c, v => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    have htail : ((List.finRange n).map (fun i : Fin n ↦
        gen (p := p) q c i.succ ^ (v i.succ).val)).prod =
        ⟨Fin.cons (0 : ZMod p) (Fin.tail v), 0⟩ := by
      have hmap := congrArg (tailHom (p := p) q c)
        (list_prod_gen_eq n (fun k ↦ q k.succ) (fun k l ↦ c k.succ l.succ) (Fin.tail v))
      rw [map_list_prod, List.map_map] at hmap
      simp only [Function.comp_def, map_pow, tailHom_gen] at hmap; exact hmap
    change gen (p := p) q c 0 ^ (v 0).val *
        ((List.finRange n).map fun i ↦ gen (p := p) q c i.succ ^ (v i.succ).val).prod = ⟨v, 0⟩
    rw [htail, gen_pow_lt_prime 0 (ZMod.val_lt _), ZMod.natCast_zmod_val]
    ext m
    · refine Fin.cases ?_ ?_ m <;> simp [Fin.tail]
    · simp only [mul_w, add_zero, zero_add]
      rw [sum_carry_eq_zero_of_lt q fun m ↦ by refine Fin.cases ?_ ?_ m <;> simp [ZMod.val_lt],
        sum_bilin_eq_zero_of c fun m k hk ↦ by
          refine Fin.cases (fun h ↦ absurd h (Fin.not_lt_zero k)) (fun r _ ↦ by simp) m hk,
        sub_zero]

/-- Normal-form decomposition of any element of `ClassTwoZModExtension p n W q c` as
`∏ gen i ^ (a.v i).val * ofW a.w`. -/
theorem normalForm_eq (a : ClassTwoZModExtension p n W q c) :
    a = ((List.finRange n).map fun i ↦ gen (p := p) q c i ^ (a.v i).val).prod *
      ((Additive.toMul (ofW (p := p) q c a.w) :
        Subgroup.center (ClassTwoZModExtension p n W q c)) : ClassTwoZModExtension p n W q c) := by
  rw [list_prod_gen_eq, coe_ofW_apply]; ext i <;> simp [Nat.div_eq_of_lt (ZMod.val_lt _)]

/-- The generators `gen q c i` together with `ofW q c` generate `ClassTwoZModExtension p n W q c`.
-/
theorem closure_gen_sup_range_ofW_eq_top (q : Fin n → W) (c : Fin n → Fin n → W) :
    Subgroup.closure (Set.range (gen (p := p) q c)) ⊔
      ((Subgroup.center (ClassTwoZModExtension p n W q c)).subtype.comp
        (AddMonoidHom.toMultiplicativeLeft (ofW (p := p) q c))).range = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro a; rw [normalForm_eq a]
  refine Subgroup.mul_mem_sup ?_ (MonoidHom.mem_range.mpr ⟨Multiplicative.ofAdd a.w, rfl⟩)
  refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact pow_mem (Subgroup.subset_closure (Set.mem_range.mpr ⟨i, rfl⟩)) _

section UniversalProperty

private lemma list_prod_commutator {K : Type*} [Group K] (hKc : commutator K ≤ Subgroup.center K)
    {ι : Type*} (L : List ι) (f : ι → K) (z : K) :
    (L.map f).prod * z = (L.map fun i ↦ ⁅f i, z⁆).prod * (z * (L.map f).prod) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    have hmem : ∀ w, ⁅f w, z⁆ ∈ Subgroup.center K := fun _ ↦ hKc (_root_.commutator_def K ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    have hcprod : (L.map fun i ↦ ⁅f i, z⁆).prod ∈ Subgroup.center K := Subgroup.list_prod_mem _
      fun _ hw ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw; exact hmem i
    calc f a * (L.map f).prod * z
        = f a * ((L.map fun i ↦ ⁅f i, z⁆).prod * (z * (L.map f).prod)) := by rw [mul_assoc, ih]
      _ = (L.map fun i ↦ ⁅f i, z⁆).prod * (f a * z * (L.map f).prod) := by
          rw [← mul_assoc (f a), Subgroup.mem_center_iff.mp hcprod (f a)]; simp only [mul_assoc]
      _ = ⁅f a, z⁆ * (L.map fun i ↦ ⁅f i, z⁆).prod * (z * (f a * (L.map f).prod)) := by
          rw [show f a * z = ⁅f a, z⁆ * z * f a by rw [commutatorElement_def]; group]
          simp only [mul_assoc]; rw [← mul_assoc (L.map fun i ↦ ⁅f i, z⁆).prod ⁅f a, z⁆,
            Subgroup.mem_center_iff.mp (hmem a) _, mul_assoc]

private lemma toMul_zmod_smul_hom {K : Type*} [Group K] (φW : W →+ Additive ↥(Subgroup.center K))
    (r : ZMod p) (w : W) : ((Additive.toMul (φW (r • w)) : Subgroup.center K) : K) =
      ((Additive.toMul (φW w) : Subgroup.center K) : K) ^ r.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul, map_nsmul, toMul_nsmul]
  rfl

private lemma liftHeadComm {m : ℕ} {K : Type*} [Group K] (hKc : commutator K ≤ Subgroup.center K)
    (c' : Fin (m + 1) → Fin (m + 1) → W) (y : Fin (m + 1) → K)
    (φW : W →+ Additive ↥(Subgroup.center K))
    (hc : ∀ i j, i < j → ⁅y i, y j⁆ = ((Additive.toMul (φW (c' i j)) : Subgroup.center K) : K))
    (u' : Fin m → ZMod p) (v0 : ZMod p) :
    ((List.finRange m).map fun i ↦ ⁅y i.succ ^ (u' i).val, y 0 ^ v0.val⁆).prod =
      ((Additive.toMul (φW (- ∑ i : Fin m, (u' i * v0) • c' 0 i.succ)) :
        Subgroup.center K) : K) := by
  have hterm : ∀ i : Fin m, ⁅y i.succ ^ (u' i).val, y 0 ^ v0.val⁆ =
      ((Additive.toMul (φW (-((u' i * v0) • c' 0 i.succ))) : Subgroup.center K) : K) := fun i ↦ by
    rw [commutatorElement_pow_left_of_commutator_le_center hKc,
      commutatorElement_pow_right_of_commutator_le_center hKc, ← commutatorElement_inv (y 0) _,
      hc 0 i.succ (Fin.succ_pos i), map_neg, toMul_neg, Subgroup.coe_inv, ← pow_mul, inv_pow]
    have hp_w : (((Additive.toMul (φW (c' 0 i.succ)) : Subgroup.center K) : K)) ^ p = 1 :=
      congrArg (fun a : Additive ↥(Subgroup.center K) ↦ (a.toMul : K))
        (by rw [← map_nsmul, ZModModule.char_nsmul_eq_zero p, map_zero] : p • φW (c' 0 i.succ) = 0)
    rw [show ((Additive.toMul (φW (c' 0 i.succ)) : Subgroup.center K) : K) ^ (v0.val * (u' i).val) =
        ((Additive.toMul (φW (c' 0 i.succ)) : Subgroup.center K) : K) ^ (u' i * v0).val by
      rw [← Nat.div_add_mod (v0.val * (u' i).val) p, pow_add, pow_mul, hp_w, one_pow,
        one_mul, mul_comm v0.val (u' i).val, ZMod.val_mul], ← toMul_zmod_smul_hom]
  have hlist : ∀ L : List (Fin m), (L.map fun i ↦ ((Additive.toMul (φW (-((u' i * v0) •
      c' 0 i.succ))) : Subgroup.center K) : K)).prod = ((Additive.toMul (φW (- (L.map fun i ↦
        (u' i * v0) • c' 0 i.succ).sum)) : Subgroup.center K) : K) := fun L ↦ by
    induction L with | nil => simp | cons a L ihL => simp only [List.map_cons, List.prod_cons,
      List.sum_cons, neg_add, map_add, toMul_add, Subgroup.coe_mul, ihL]
  rw [show ((List.finRange m).map fun i ↦ ⁅y i.succ ^ (u' i).val, y 0 ^ v0.val⁆) =
      (List.finRange m).map fun i ↦ ((Additive.toMul (φW (-((u' i * v0) • c' 0 i.succ))) :
        Subgroup.center K) : K) from List.map_congr_left fun i _ ↦ hterm i, hlist,
    ← Fin.sum_univ_def]

private lemma lift_mul_prod : ∀ (n : ℕ) {K : Type*} [Group K],
    commutator K ≤ Subgroup.center K →
    ∀ (q : Fin n → W) (c : Fin n → Fin n → W) (y : Fin n → K)
      (φW : W →+ Additive ↥(Subgroup.center K)),
      (∀ i, y i ^ p = ((Additive.toMul (φW (q i)) : Subgroup.center K) : K)) →
      (∀ i j, i < j → ⁅y i, y j⁆ = ((Additive.toMul (φW (c i j)) : Subgroup.center K) : K)) →
      ∀ (u v : Fin n → ZMod p),
      ((List.finRange n).map fun i ↦ y i ^ (u i).val).prod *
          ((List.finRange n).map fun i ↦ y i ^ (v i).val).prod =
        ((List.finRange n).map fun i ↦ y i ^ (u i + v i).val).prod *
          ((Additive.toMul (φW ((∑ i : Fin n, (((u i).val + (v i).val) / p : ℕ) • q i) -
            ∑ i : Fin n, ∑ j ∈ Finset.Iio i, (u i * v j) • c j i)) : Subgroup.center K) : K)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => by simp
  | n + 1, K, _, hKc, q, c, y, φW, hq, hc, u, v => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map,
      List.map_cons, List.prod_cons, List.map_map, List.map_cons, List.prod_cons, List.map_map]
    let y' : Fin n → K := fun i ↦ y i.succ; let q' : Fin n → W := fun i ↦ q i.succ
    let c' : Fin n → Fin n → W := fun i j ↦ c i.succ j.succ
    let u' : Fin n → ZMod p := Fin.tail u; let v' : Fin n → ZMod p := Fin.tail v
    let C1 := ((Additive.toMul (φW (- ∑ i : Fin n, (u' i * v 0) • c 0 i.succ)) :
      Subgroup.center K) : K)
    let C2 := ((Additive.toMul (φW ((((u 0).val + (v 0).val) / p : ℕ) • q 0)) :
      Subgroup.center K) : K)
    have hy0 : y 0 ^ (u 0).val * y 0 ^ (v 0).val = y 0 ^ (u 0 + v 0).val * C2 := by
      have hz0 : ((Additive.toMul (φW (q 0)) : Subgroup.center K) : K) ^
          (((u 0).val + (v 0).val) / p) = C2 := by dsimp only [C2]; rw [map_nsmul, toMul_nsmul]; rfl
      rw [← pow_add]; conv_lhs => rw [← Nat.div_add_mod ((u 0).val + (v 0).val) p, pow_add,
        pow_mul, hq 0, hz0, ← Subgroup.mem_center_iff.mp (SetLike.coe_mem _) _, ← ZMod.val_add]
    have hC1 : ∀ z : K, C1 * z = z * C1 :=
      fun z ↦ (Subgroup.mem_center_iff.mp (SetLike.coe_mem _) z).symm
    have hC2 : ∀ z : K, C2 * z = z * C2 :=
      fun z ↦ (Subgroup.mem_center_iff.mp (SetLike.coe_mem _) z).symm
    change y 0 ^ (u 0).val * ((List.finRange n).map fun i ↦ y' i ^ (u' i).val).prod *
        (y 0 ^ (v 0).val * ((List.finRange n).map fun i ↦ y' i ^ (v' i).val).prod) = _
    calc y 0 ^ (u 0).val * ((List.finRange n).map fun i ↦ y' i ^ (u' i).val).prod *
          (y 0 ^ (v 0).val * ((List.finRange n).map fun i ↦ y' i ^ (v' i).val).prod)
        = y 0 ^ (u 0).val * (C1 * (y 0 ^ (v 0).val *
            ((List.finRange n).map fun i ↦ y' i ^ (u' i).val).prod) *
            ((List.finRange n).map fun i ↦ y' i ^ (v' i).val).prod) := by
          rw [mul_assoc (y 0 ^ (u 0).val), ← mul_assoc _ (y 0 ^ (v 0).val),
            list_prod_commutator hKc (List.finRange n) (fun i ↦ y' i ^ (u' i).val) _,
            liftHeadComm hKc c y φW hc u' (v 0)]
      _ = (y 0 ^ (u 0).val * y 0 ^ (v 0).val) *
            (((List.finRange n).map fun i ↦ y' i ^ (u' i).val).prod *
              ((List.finRange n).map fun i ↦ y' i ^ (v' i).val).prod) * C1 := by
          rw [mul_assoc C1, hC1, ← mul_assoc (y 0 ^ (u 0).val)]; simp only [mul_assoc]
      _ = y 0 ^ (u 0 + v 0).val * ((List.finRange n).map fun i ↦ y' i ^ (u' i + v' i).val).prod *
            (C2 * ((Additive.toMul (φW ((∑ i : Fin n, (((u' i).val + (v' i).val) / p : ℕ) • q' i) -
              ∑ i : Fin n, ∑ j ∈ Finset.Iio i, (u' i * v' j) • c' j i)) :
              Subgroup.center K) : K) * C1) := by
          rw [hy0, lift_mul_prod n hKc q' c' y' φW (fun i ↦ hq i.succ)
            (fun i j hij ↦ hc i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)) u' v']
          simp only [mul_assoc]; rw [← mul_assoc C2 ((List.finRange n).map _).prod, hC2, mul_assoc]
      _ = _ := by
          congr 1; rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, ← toMul_add, ← toMul_add, ← map_add,
            ← map_add]; congr 3
          have hIio0 : Finset.Iio (0 : Fin (n + 1)) = ∅ := by ext k; simp
          simp only [Fin.sum_univ_succ, hIio0, Finset.sum_empty, zero_add]
          simp_rw [fun i : Fin n ↦ show ∑ j ∈ Finset.Iio i.succ, (u i.succ * v j) • c j i.succ =
              (u' i * v 0) • c 0 i.succ + ∑ j ∈ Finset.Iio i, (u' i * v' j) • c' j i by
            rw [show Finset.Iio i.succ = insert 0 ((Finset.Iio i).image Fin.succ) by
              ext k; refine Fin.cases ?_ ?_ k <;> simp [Fin.succ_lt_succ_iff],
              Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_inj.mp h)]
            rfl, Finset.sum_add_distrib]
          simp only [u', v', q', Fin.tail]; abel

private lemma list_prod_single_one : ∀ (n : ℕ) {K : Type*} [Group K],
    (y : Fin n → K) → (i : Fin n) → (1 : ZMod p).val = 1 →
    ((List.finRange n).map fun k ↦
      y k ^ ((Pi.single i (1 : ZMod p) : Fin n → ZMod p) k).val).prod = y i
  | 0, _, _, _, i, _ => i.elim0
  | n + 1, _, _, y, i, h1 => by
    rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    refine Fin.cases ?_ ?_ i
    · have htail : ((List.finRange n).map fun k : Fin n ↦ y k.succ ^ ((Pi.single (0 : Fin (n + 1))
          (1 : ZMod p) : Fin (n + 1) → ZMod p) k.succ).val).prod = 1 :=
        List.prod_eq_one fun x hx ↦ by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; simp
      simp [Function.comp_def, h1]
    · intro j
      have hind := list_prod_single_one n (fun k ↦ y k.succ) j h1
      have heq : (fun k : Fin n ↦ y k.succ ^ ((Pi.single j.succ (1 : ZMod p) :
          Fin (n + 1) → ZMod p) k.succ).val) = (fun k : Fin n ↦ y k.succ ^
          ((Pi.single j (1 : ZMod p) : Fin n → ZMod p) k).val) := funext fun k ↦ by
        by_cases hkj : k = j <;> [subst hkj; skip] <;> simp [*, Pi.single_eq_of_ne, Fin.succ_inj.ne]
      simpa [Function.comp_def, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, heq] using hind

section

variable {K : Type*} [Group K] (hKc : commutator K ≤ Subgroup.center K)
  (y : Fin n → K) (φW : W →+ Additive ↥(Subgroup.center K))
  (hq : ∀ i, y i ^ p = ((Additive.toMul (φW (q i)) : Subgroup.center K) : K))
  (hc : ∀ i j, i < j → ⁅y i, y j⁆ = ((Additive.toMul (φW (c i j)) : Subgroup.center K) : K))

/-- Universal property of `ClassTwoZModExtension`: any class-2 target group `K` with elements
`y : Fin n → K` and central homomorphism `φW : W →+ Additive (Subgroup.center K)` matching `q`
and `c` admits a canonical homomorphism `ClassTwoZModExtension p n W q c →* K`. -/
def lift : ClassTwoZModExtension p n W q c →* K where
  toFun a := ((List.finRange n).map fun i ↦ y i ^ (a.v i).val).prod *
    ((Additive.toMul (φW a.w) : Subgroup.center K) : K)
  map_one' := by simp
  map_mul' a b := by
    simp only [mul_v, mul_w, Pi.add_apply]
    calc ((List.finRange n).map fun i ↦ y i ^ (a.v i + b.v i).val).prod *
          ((Additive.toMul (φW (a.w + b.w + (∑ i : Fin n, (((a.v i).val + (b.v i).val) / p : ℕ) •
            q i) - ∑ i : Fin n, ∑ j ∈ Finset.Iio i, (a.v i * b.v j) • c j i)) :
            Subgroup.center K) : K)
        = ((List.finRange n).map fun i ↦ y i ^ (a.v i + b.v i).val).prod * ((Additive.toMul (φW
            ((∑ i : Fin n, (((a.v i).val + (b.v i).val) / p : ℕ) • q i) -
              ∑ i : Fin n, ∑ j ∈ Finset.Iio i, (a.v i * b.v j) • c j i)) : Subgroup.center K) :
            K) * (((Additive.toMul (φW a.w) : Subgroup.center K) : K) *
              ((Additive.toMul (φW b.w) : Subgroup.center K) : K)) := by
          simp only [mul_assoc, ← Subgroup.coe_mul, ← toMul_add, ← map_add]; congr 3; abel_nf
      _ = ((List.finRange n).map fun i ↦ y i ^ (a.v i).val).prod *
            ((List.finRange n).map fun i ↦ y i ^ (b.v i).val).prod *
            (((Additive.toMul (φW a.w) : Subgroup.center K) : K) *
              ((Additive.toMul (φW b.w) : Subgroup.center K) : K)) := by
          rw [← lift_mul_prod n hKc q c y φW hq hc a.v b.v]
      _ = _ := by
          simp only [mul_assoc]; congr 1
          rw [← mul_assoc ((List.finRange n).map fun i ↦ y i ^ (b.v i).val).prod,
            Subgroup.mem_center_iff.mp (SetLike.coe_mem (Additive.toMul (φW a.w) :
              Subgroup.center K)) _, mul_assoc]

/-- Definitional evaluation formula for `ClassTwoZModExtension.lift`. -/
theorem lift_def (a : ClassTwoZModExtension p n W q c) :
    lift hKc y φW hq hc a = ((List.finRange n).map fun i ↦ y i ^ (a.v i).val).prod *
      ((Additive.toMul (φW a.w) : Subgroup.center K) : K) := (rfl)

/-- Evaluating `ClassTwoZModExtension.lift` on the $i$-th generator gives `y i`. -/
@[simp, grind =] theorem lift_gen (i : Fin n) : lift hKc y φW hq hc (gen q c i) = y i := by
  rw [lift_def, gen_v, gen_w, map_zero, toMul_zero, OneMemClass.coe_one, mul_one]
  exact list_prod_single_one n y i (ZMod.val_one p)

/-- Evaluating `ClassTwoZModExtension.lift` on `⟨0, w⟩` gives `φW w`. -/
@[simp, grind =] theorem lift_zero_mk (w : W) :
    lift hKc y φW hq hc ⟨0, w⟩ = ((Additive.toMul (φW w) : Subgroup.center K) : K) := by
  rw [lift_def, show ((List.finRange n).map fun i ↦ y i ^ ((0 : Fin n → ZMod p) i).val).prod = 1
    from List.prod_eq_one fun _ hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; simp, one_mul]

/-- Evaluating `ClassTwoZModExtension.lift` on `ofW q c w` gives `φW w`. -/
@[grind =] theorem lift_ofW (w : W) :
    lift hKc y φW hq hc ((Additive.toMul (ofW (p := p) q c w) :
        Subgroup.center (ClassTwoZModExtension p n W q c)) : ClassTwoZModExtension p n W q c) =
      ((Additive.toMul (φW w) : Subgroup.center K) : K) := by rw [lift_def, coe_ofW_apply]; simp

/-- Uniqueness of `ClassTwoZModExtension.lift` on the generators `gen` and `ofW`. -/
theorem lift_unique (f : ClassTwoZModExtension p n W q c →* K) (hgen : ∀ i, f (gen q c i) = y i)
    (hofW : ∀ w, f ((Additive.toMul (ofW (p := p) q c w) :
        Subgroup.center (ClassTwoZModExtension p n W q c)) : ClassTwoZModExtension p n W q c) =
      ((Additive.toMul (φW w) : Subgroup.center K) : K)) : f = lift hKc y φW hq hc := by
  ext a
  conv_lhs => rw [normalForm_eq a]
  rw [map_mul, map_list_prod, List.map_map, hofW, lift_def]
  congr 2; exact List.map_congr_left fun i _ ↦ by simp [hgen]

end

end UniversalProperty

end GroupInstance

end ClassTwoZModExtension

end Group

/-! ### 3. Caranti's Automorphism Lifting Theorem -/

namespace IsSpecialPGroup

section CarantiLifting

variable {p : ℕ} [Fact p.Prime] {H : Type*} [Group H]

private def specialPowQ [Finite H] (hH : IsSpecialPGroup p H) (hnc : ¬ IsMulCommutative H)
    (x : Fin (Group.rank H) → H) (i : Fin (Group.rank H)) : Additive ↥(commutator H) :=
  Additive.ofMul ⟨x i ^ p, hH.pow_prime_mem_commutator hnc (x i)⟩

omit [Fact p.Prime] in
private def specialCommC [Finite H] (x : Fin (Group.rank H) → H) (i j : Fin (Group.rank H)) :
    Additive ↥(commutator H) :=
  Additive.ofMul ⟨⁅x i, x j⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
    (Subgroup.mem_top _)⟩

private lemma classTwoLift_bijective [Finite H] (hH : IsSpecialPGroup p H)
    (hnc : ¬ IsMulCommutative H) {W : Type*} [AddCommGroup W] [Module (ZMod p) W] [Finite W]
    {q : Fin (Group.rank H) → W} {c : Fin (Group.rank H) → Fin (Group.rank H) → W}
    {x : Fin (Group.rank H) → H} (hx : Subgroup.closure (Set.range x) = ⊤)
    (φW : W →+ Additive ↥(Subgroup.center H)) (hW_card : Nat.card W = Nat.card ↥(Subgroup.center H))
    (hq : ∀ i, x i ^ p = ((Additive.toMul (φW (q i)) : Subgroup.center H) : H))
    (hc : ∀ i j, i < j → ⁅x i, x j⁆ = ((Additive.toMul (φW (c i j)) : Subgroup.center H) : H)) :
    Function.Bijective (Group.ClassTwoZModExtension.lift hH.commutator_le_center x φW hq hc) := by
  let π := Group.ClassTwoZModExtension.lift hH.commutator_le_center x φW hq hc
  refine (Nat.bijective_iff_surjective_and_card π).mpr ⟨?_, ?_⟩
  · rw [← MonoidHom.range_eq_top, eq_top_iff, ← hx, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Group.ClassTwoZModExtension.gen q c i, Group.ClassTwoZModExtension.lift_gen ..⟩
  · rw [Group.natCard_classTwoZModExtension, hW_card, ← hH.natCard_quotient_center_eq_pow_rank hnc,
      ← Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center H)]

/-- **Unique normal form for finite non-abelian special $p$-groups**: given any minimal
generating tuple $x_0, \dots, x_{d-1}$ ($d = \mathrm{rank}(H)$), every $g \in H$ factors uniquely
as $\bigl(\prod_{i=0}^{d-1} x_i^{a_i}\bigr) z$ with $0 \le a_i < p$ and $z \in [H, H]$. -/
theorem existsUnique_normalForm_of_closure_eq_top [Finite H] (hH : IsSpecialPGroup p H)
    (hnc : ¬ IsMulCommutative H) {x : Fin (Group.rank H) → H}
    (hx : Subgroup.closure (Set.range x) = ⊤) (g : H) :
    ∃! (az : (Fin (Group.rank H) → Fin p) × ↥(commutator H)),
      g = ((List.finRange (Group.rank H)).map fun i ↦ x i ^ (az.1 i : ℕ)).prod * (az.2 : H) := by
  let _ := hH.commutatorCommGroup; let _ := hH.commutatorZModModule
  let φW : Additive ↥(commutator H) →+ Additive ↥(Subgroup.center H) :=
    { toFun := fun z ↦ Additive.ofMul ⟨(z.toMul : H), hH.commutator_le_center z.toMul.property⟩
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hW_card : Nat.card (Additive ↥(commutator H)) = Nat.card ↥(Subgroup.center H) := by
    rw [Nat.card_congr Additive.toMul, hH.commutator_eq_center_of_not_isMulCommutative hnc]
  let e := MulEquiv.ofBijective _ (hH.classTwoLift_bijective hnc hx φW hW_card
    (q := hH.specialPowQ hnc x) (c := specialCommC x) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl))
  let convEquiv : (Fin (Group.rank H) → Fin p) × ↥(commutator H) ≃
      Group.ClassTwoZModExtension p (Group.rank H) (Additive ↥(commutator H))
        (hH.specialPowQ hnc x) (specialCommC x) :=
    { toFun := fun az ↦ ⟨fun i ↦ (az.1 i : ℕ), Additive.ofMul az.2⟩
      invFun := fun b ↦ (fun i ↦ ⟨(b.v i).val, ZMod.val_lt _⟩, b.w.toMul)
      left_inv := fun ⟨a, _⟩ ↦
        Prod.ext (funext fun i ↦ Fin.ext (ZMod.val_natCast_of_lt (a i).isLt)) rfl
      right_inv := fun _ ↦ by ext i <;> simp }
  have heval : ∀ az, e.toEquiv (convEquiv az) =
      ((List.finRange (Group.rank H)).map fun i ↦ x i ^ (az.1 i : ℕ)).prod * (az.2 : H) :=
    fun az ↦ (Group.ClassTwoZModExtension.lift_def hH.commutator_le_center x φW
      (q := hH.specialPowQ hnc x) (c := specialCommC x) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      (convEquiv az)).trans (by simp only [convEquiv, Equiv.coe_fn_mk,
        ZMod.val_natCast_of_lt (az.1 _).isLt]; rfl)
  refine (convEquiv.trans e.toEquiv).bijective.existsUnique g |> fun h ↦ ?_
  convert h using 2 with az; rw [Equiv.trans_apply, heval, eq_comm]

/-- **Caranti's automorphism lifting theorem (with explicit commutator compatibility)**: for a
finite non-abelian special $p$-group $H$ of odd prime $p$, an automorphism
$\alpha \in \mathrm{Aut}(H / [H, H])$ lifts to $\mathrm{Aut}(H)$ if and only if there exists
$\hat{\alpha} \in \mathrm{Aut}([H, H])$ satisfying both commutator compatibility
$\hat{\alpha}([x, y]) = [x', y']$ (for $x' \mapsto \alpha(\bar{x})$, $y' \mapsto \alpha(\bar{y})$)
and power-map compatibility $\hat{\alpha}(q^p) = (\alpha(q))^p$. -/
theorem exists_mulAut_mapQuotient_eq_iff [Finite H] (hH : IsSpecialPGroup p H) (hp2 : p ≠ 2)
    (hnc : ¬ IsMulCommutative H) (α : MulAut (H ⧸ commutator H)) :
    (∃ φ : MulAut H, MulAut.mapQuotient (commutator H) φ = α) ↔
      ∃ αHat : MulAut ↥(commutator H),
        (∀ x y x' y' : H,
          (x' : H ⧸ commutator H) = α (x : H ⧸ commutator H) →
          (y' : H ⧸ commutator H) = α (y : H ⧸ commutator H) →
          (αHat ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator
            (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ : H) = ⁅x', y'⁆) ∧
        ∀ q : H ⧸ commutator H,
          (αHat ⟨(hH.powPrimeQuotientHom hp2 q : H),
            hH.top_agemo_one_le_commutator hnc (hH.powPrimeQuotientHom hp2 q).property⟩ : H) =
            (hH.powPrimeQuotientHom hp2 (α q) : H) := by
  classical
  have hZ : commutator H = Subgroup.center H := hH.commutator_eq_center_of_not_isMulCommutative hnc
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨MulAut.characteristic (commutator H) φ, fun x y x' y' hx' hy' ↦ ?_, fun q ↦ ?_⟩
    · change φ ⁅x, y⁆ = ⁅x', y'⁆
      rw [map_commutatorElement, ← mul_inv_cancel_left (φ x) x', ← mul_inv_cancel_left (φ y) y']
      exact (TauCeti.commutatorElement_mul_mul_of_mem_center
        (hZ ▸ QuotientGroup.eq.mp (by rw [← MulAut.mapQuotient_mk (commutator H) φ x, hx']))
        (hZ ▸ QuotientGroup.eq.mp (by rw [← MulAut.mapQuotient_mk (commutator H) φ y, hy']))).symm
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      change φ (hH.powPrimeQuotientHom hp2 (x : H ⧸ commutator H) : H) =
        (hH.powPrimeQuotientHom hp2
          (MulAut.mapQuotient (commutator H) φ (x : H ⧸ commutator H)) : H)
      rw [MulAut.mapQuotient_mk, powPrimeQuotientHom_apply, powPrimeQuotientHom_apply, map_pow]
  · rintro ⟨αHat, hcomm, hpow⟩
    obtain ⟨x, hx⟩ := rank_witness H
    let _ := hH.commutatorCommGroup; let _ := hH.commutatorZModModule
    let φW : Additive ↥(commutator H) →+ Additive ↥(Subgroup.center H) :=
      { toFun := fun z ↦ Additive.ofMul ⟨(z.toMul : H), hH.commutator_le_center z.toMul.property⟩
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let e := MulEquiv.ofBijective _ (hH.classTwoLift_bijective hnc hx φW
      (by rw [Nat.card_congr Additive.toMul, hZ]) (q := hH.specialPowQ hnc x)
      (c := specialCommC x) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl))
    let x' : Fin (Group.rank H) → H :=
      fun i ↦ Classical.choose (QuotientGroup.mk_surjective (α (x i : H ⧸ commutator H)))
    have hx' : ∀ i, (x' i : H ⧸ commutator H) = α (x i : H ⧸ commutator H) :=
      fun i ↦ Classical.choose_spec (QuotientGroup.mk_surjective (α (x i : H ⧸ commutator H)))
    let φW' : Additive ↥(commutator H) →+ Additive ↥(Subgroup.center H) :=
      { toFun := fun z ↦ Additive.ofMul ⟨(αHat z.toMul : H),
          hH.commutator_le_center (αHat z.toMul).property⟩
        map_zero' := by apply Additive.toMul.injective; apply Subtype.ext; simp
        map_add' := fun _ _ ↦ by apply Additive.toMul.injective; apply Subtype.ext; simp }
    have hq' : ∀ i, x' i ^ p = ((Additive.toMul (φW' (hH.specialPowQ hnc x i)) :
        Subgroup.center H) : H) := fun i ↦ by
      have hp1 := hpow (x i : H ⧸ commutator H)
      rw [show (⟨(hH.powPrimeQuotientHom hp2 (x i : H ⧸ commutator H) : H),
          hH.top_agemo_one_le_commutator hnc (hH.powPrimeQuotientHom hp2
            (x i : H ⧸ commutator H)).property⟩ : ↥(commutator H)) =
          ⟨x i ^ p, hH.pow_prime_mem_commutator hnc (x i)⟩ from
        Subtype.ext (powPrimeQuotientHom_apply hH hp2 (x i))] at hp1
      rw [← powPrimeQuotientHom_apply hH hp2 (x' i), hx' i]; exact hp1.symm
    have hc' : ∀ i j, i < j → ⁅x' i, x' j⁆ =
        ((Additive.toMul (φW' (specialCommC x i j)) : Subgroup.center H) : H) :=
      fun i j _ ↦ (hcomm (x i) (x j) (x' i) (x' j) (hx' i) (hx' j)).symm
    let ψ := Group.ClassTwoZModExtension.lift hH.commutator_le_center x' φW' hq' hc'
    let φ₀ : H →* H := ψ.comp e.symm.toMonoidHom
    have hφ₀_gen : ∀ i, φ₀ (x i) = x' i := fun i ↦ by
      have he : e (Group.ClassTwoZModExtension.gen (hH.specialPowQ hnc x)
          (specialCommC x) i) = x i := by
        dsimp only [e]; rw [MulEquiv.ofBijective_apply]
        exact Group.ClassTwoZModExtension.lift_gen hH.commutator_le_center x φW
          (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) i
      change ψ (e.symm (x i)) = x' i; rw [← he, e.symm_apply_apply]
      exact Group.ClassTwoZModExtension.lift_gen ..
    have hφ₀_comm : ∀ z : ↥(commutator H), φ₀ (z : H) = (αHat z : H) := fun z ↦ by
      have he : e ((Additive.toMul (Group.ClassTwoZModExtension.ofW (p := p) (hH.specialPowQ hnc x)
          (specialCommC x) (Additive.ofMul z)) : Subgroup.center _) :
          Group.ClassTwoZModExtension p (Group.rank H) (Additive ↥(commutator H))
            (hH.specialPowQ hnc x) (specialCommC x)) = (z : H) := by
        dsimp only [e]; rw [MulEquiv.ofBijective_apply]
        exact Group.ClassTwoZModExtension.lift_ofW hH.commutator_le_center x φW
          (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (Additive.ofMul z)
      change ψ (e.symm (z : H)) = (αHat z : H); rw [← he, e.symm_apply_apply]
      exact Group.ClassTwoZModExtension.lift_ofW _ _ _ _ _ (Additive.ofMul z)
    have hgen_q : Subgroup.closure (Set.range fun i ↦ (x i : H ⧸ commutator H)) = ⊤ := by
      rw [show (Set.range fun i ↦ (x i : H ⧸ commutator H)) =
          (QuotientGroup.mk' (commutator H)) '' Set.range x by ext; simp, ← MonoidHom.map_closure,
        hx, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
    have hφ₀_surj : Function.Surjective φ₀ := by
      rw [← MonoidHom.range_eq_top, Subgroup.eq_top_iff']
      have hmap_top : φ₀.range.map (QuotientGroup.mk' (commutator H)) = ⊤ := by
        rw [eq_top_iff, ← show Subgroup.closure (Set.range fun i ↦ α (x i : H ⧸ commutator H)) =
            ⊤ by rw [show (Set.range fun i ↦ α (x i : H ⧸ commutator H)) =
              α.toMonoidHom '' Set.range (fun i ↦ (x i : H ⧸ commutator H)) by ext; simp,
            ← MonoidHom.map_closure, hgen_q, Subgroup.map_top_of_surjective _ α.surjective],
          Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩; exact ⟨x' i, ⟨x i, hφ₀_gen i⟩, by simpa using hx' i⟩
      intro h; obtain ⟨r, hr, hr_mk⟩ := show (h : H ⧸ commutator H) ∈
          φ₀.range.map (QuotientGroup.mk' (commutator H)) from hmap_top.symm ▸ Subgroup.mem_top _
      have hdiff : r⁻¹ * h ∈ commutator H := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          show (r : H ⧸ commutator H) = (h : H ⧸ commutator H) from hr_mk, inv_mul_cancel]
      exact (mul_inv_cancel_left r h).symm ▸ mul_mem hr
        ⟨(αHat.symm ⟨r⁻¹ * h, hdiff⟩ : H), by rw [hφ₀_comm]; simp⟩
    let φ : MulAut H :=
      MulEquiv.ofBijective φ₀ ⟨Finite.injective_iff_surjective.mpr hφ₀_surj, hφ₀_surj⟩
    refine ⟨φ, MulEquiv.ext fun q ↦ DFunLike.congr_fun
      (MonoidHom.eq_of_eqOn_dense (s := Set.range fun i ↦ (x i : H ⧸ commutator H))
        (by rw [hgen_q]) ?_ : (MulAut.mapQuotient (commutator H) φ).toMonoidHom = α.toMonoidHom)
      q⟩
    rintro _ ⟨i, rfl⟩
    change MulAut.mapQuotient (commutator H) φ (x i : H ⧸ commutator H) = α (x i : H ⧸ commutator H)
    rw [MulAut.mapQuotient_mk]; change (φ₀ (x i) : H ⧸ commutator H) = _; rw [hφ₀_gen i, hx' i]

/-- In a finite non-abelian odd-prime special $p$-group $H$, every automorphism of $H$ is central
(`MulAut.centralAutSubgroup H = ⊤`) if and only if the identity `1` is the only automorphism
of $H / [H, H]$ admitting a compatible $\hat{\alpha} \in \mathrm{Aut}([H, H])$. -/
theorem centralAutSubgroup_eq_top_iff [Finite H] (hH : IsSpecialPGroup p H) (hp2 : p ≠ 2)
    (hnc : ¬ IsMulCommutative H) :
    MulAut.centralAutSubgroup H = ⊤ ↔
      ∀ α : MulAut (H ⧸ commutator H),
        (∃ αHat : MulAut ↥(commutator H),
          (∀ x y x' y' : H,
            (x' : H ⧸ commutator H) = α (x : H ⧸ commutator H) →
            (y' : H ⧸ commutator H) = α (y : H ⧸ commutator H) →
            (αHat ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator
              (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ : H) = ⁅x', y'⁆) ∧
          ∀ q : H ⧸ commutator H,
            (αHat ⟨(hH.powPrimeQuotientHom hp2 q : H),
              hH.top_agemo_one_le_commutator hnc (hH.powPrimeQuotientHom hp2 q).property⟩ : H) =
              (hH.powPrimeQuotientHom hp2 (α q) : H)) →
        α = 1 := by
  have hZ : commutator H = Subgroup.center H := hH.commutator_eq_center_of_not_isMulCommutative hnc
  have hiff : MulAut.centralAutSubgroup H = ⊤ ↔ ∀ α : MulAut (H ⧸ commutator H),
      (∃ φ : MulAut H, MulAut.mapQuotient (commutator H) φ = α) → α = 1 := by
    rw [Subgroup.eq_top_iff']; constructor
    · rintro h α ⟨φ, rfl⟩; ext q; obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rw [MulAut.mapQuotient_mk, MulAut.one_apply, QuotientGroup.eq, hZ]
      simpa [mul_inv_rev] using inv_mem (MulAut.mem_centralAutSubgroup_iff.mp (h φ) x)
    · intro h φ; rw [MulAut.mem_centralAutSubgroup_iff]; intro x
      have hx := DFunLike.congr_fun (h (MulAut.mapQuotient (commutator H) φ) ⟨φ, rfl⟩)
        (x : H ⧸ commutator H)
      rw [MulAut.mapQuotient_mk, MulAut.one_apply, QuotientGroup.eq] at hx
      exact hZ ▸ (by simpa [mul_inv_rev] using inv_mem hx : x⁻¹ * φ x ∈ commutator H)
  rw [hiff]
  exact forall_congr' fun α ↦ imp_congr_left (hH.exists_mulAut_mapQuotient_eq_iff hp2 hnc α)

end CarantiLifting

end IsSpecialPGroup

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma heisenbergGroup_zmod_pow_prime_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (g : TauCeti.HeisenbergGroup (ZMod p)) : g ^ p = 1 := by
  have hp : p.Prime := Fact.out
  rw [TauCeti.HeisenbergGroup.pow_eq]
  ext <;> simp [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff (p.choose 2) p).mpr (by
    rw [Nat.choose_two_right,
      Nat.mul_div_assoc _ (Nat.Odd.sub_odd (hp.odd_of_ne_two hp2) odd_one).two_dvd]
    exact dvd_mul_right p _)]

private lemma commutatorElement_mul_pow_of_commutator_le_center {G : Type*} [Group G]
    (hc : commutator G ≤ Subgroup.center G) (a b : G) (i j k l : ℕ) :
    ⁅a ^ i * b ^ j, a ^ k * b ^ l⁆ = ⁅a, b⁆ ^ (i * l) * ⁅b, a⁆ ^ (j * k) := by
  rw [commutatorElement_mul_left_of_commutator_le_center hc,
    commutatorElement_mul_right_of_commutator_le_center hc,
    commutatorElement_mul_right_of_commutator_le_center hc]
  simp only [commutatorElement_pow_left_of_commutator_le_center hc,
    commutatorElement_pow_right_of_commutator_le_center hc,
    commutatorElement_self, one_pow, one_mul, mul_one, ← pow_mul, mul_comm l i, mul_comm k j]

/-- Realization of `TauCeti.HeisenbergGroup (ZMod p)` as `Group.ClassTwoZModExtension` with
$n = 2$, $W = \mathbb{Z}/p\mathbb{Z}$, $q = 0$, and $c_{0,1} = 1$. -/
noncomputable def Group.heisenbergClassTwoEquiv (p : ℕ) [Fact p.Prime] :
    Group.ClassTwoZModExtension p 2 (ZMod p) 0 (fun i j ↦ if i < j then 1 else 0) ≃*
      TauCeti.HeisenbergGroup (ZMod p) := by
  let c : Fin 2 → Fin 2 → ZMod p := fun i j ↦ if i < j then 1 else 0
  let y : Fin 2 → TauCeti.HeisenbergGroup (ZMod p) := ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩]
  let φW : ZMod p →+ Additive ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) :=
    { toFun := fun z ↦ Additive.ofMul ⟨⟨0, 0, z⟩,
        TauCeti.HeisenbergGroup.zAxis_le_center
          (TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩)⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ Additive.toMul.injective <| Subtype.ext <| by
        rw [toMul_add, Subgroup.coe_mul]; ext <;> simp }
  have hKc : commutator (TauCeti.HeisenbergGroup (ZMod p)) ≤
      Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)) := by
    rw [TauCeti.HeisenbergGroup.commutator_eq_zAxis]; exact TauCeti.HeisenbergGroup.zAxis_le_center
  have hq : ∀ i : Fin 2, y i ^ p = ((Additive.toMul (φW 0) :
      Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) : TauCeti.HeisenbergGroup (ZMod p)) :=
    fun i ↦ by
      fin_cases i <;> rw [TauCeti.HeisenbergGroup.pow_eq] <;> ext <;> simp [y, φW, nsmul_eq_mul]
  have hc : ∀ i j : Fin 2, i < j → ⁅y i, y j⁆ = ((Additive.toMul (φW (c i j)) :
      Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) : TauCeti.HeisenbergGroup (ZMod p)) :=
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij
      rw [TauCeti.HeisenbergGroup.commutatorElement_eq]; ext <;> simp [y, φW, c]
  let f := Group.ClassTwoZModExtension.lift hKc y φW hq hc
  have hsurj : Function.Surjective f := fun ⟨a, b, z⟩ ↦ ⟨⟨![a, b], z - a * b⟩, by
    rw [Group.ClassTwoZModExtension.lift_def, List.finRange_succ, List.finRange_succ,
      List.finRange_zero]; dsimp only [y, φW]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Fin.isValue,
      Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one]
    rw [TauCeti.HeisenbergGroup.pow_eq, TauCeti.HeisenbergGroup.pow_eq]
    ext <;> simp [nsmul_eq_mul]⟩
  exact MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr ⟨hsurj, by
    rw [Group.natCard_classTwoZModExtension, Nat.card_zmod, TauCeti.HeisenbergGroup.card_eq,
      Nat.card_zmod]; ring⟩)

private lemma rank_heisenbergGroup_zmod (p : ℕ) [Fact p.Prime] :
    Group.rank (TauCeti.HeisenbergGroup (ZMod p)) = 2 := by
  have hp : p.Prime := Fact.out; have hEs := isExtraspecialPGroup_heisenbergGroup_zmod (p := p)
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))
  rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod, (isExtraspecialPGroup_iff.mp hEs).2.2.2,
    hEs.isSpecialPGroup.natCard_quotient_center_eq_pow_rank hEs.not_isMulCommutative,
    show p ^ 3 = p ^ 2 * p by ring] at hmul
  exact Nat.pow_right_injective hp.two_le (Nat.mul_right_cancel hp.pos hmul.symm)

/-- For every prime $p$, `TauCeti.HeisenbergGroup (ZMod p)` has a free commutator basis. -/
theorem IsSpecialPGroup.hasFreeCommutatorBasis_heisenbergGroup_zmod (p : ℕ) [Fact p.Prime] :
    IsSpecialPGroup.HasFreeCommutatorBasis p (TauCeti.HeisenbergGroup (ZMod p)) := by
  have hEs := isExtraspecialPGroup_heisenbergGroup_zmod (p := p)
  rw [hEs.isSpecialPGroup.hasFreeCommutatorBasis_iff_natCard_commutator_eq,
    rank_heisenbergGroup_zmod, (isExtraspecialPGroup_iff.mp hEs).2.2.1,
    (isExtraspecialPGroup_iff.mp hEs).2.2.2]; simp

namespace MulAut

/-- For any odd prime $p$, every automorphism of the abelianization of
`TauCeti.HeisenbergGroup (ZMod p)` lifts to `Aut (TauCeti.HeisenbergGroup (ZMod p))`. -/
theorem exists_mulAut_mapQuotient_eq_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (α : MulAut (TauCeti.HeisenbergGroup (ZMod p) ⧸
      commutator (TauCeti.HeisenbergGroup (ZMod p)))) :
    ∃ φ : MulAut (TauCeti.HeisenbergGroup (ZMod p)),
      MulAut.mapQuotient (commutator (TauCeti.HeisenbergGroup (ZMod p))) φ = α := by
  classical
  let H := TauCeti.HeisenbergGroup (ZMod p); let Q := H ⧸ commutator H
  have hEs := isExtraspecialPGroup_heisenbergGroup_zmod (p := p)
  have hsp := hEs.isSpecialPGroup; have hnc := hEs.not_isMulCommutative
  have hZ_eq : commutator H = Subgroup.center H := (isExtraspecialPGroup_iff.mp hEs).2.2.1
  rw [hsp.exists_mulAut_mapQuotient_eq_iff hp2 hnc α]
  let e₁ : H := ⟨1, 0, 0⟩; let e₂ : H := ⟨0, 1, 0⟩
  obtain ⟨x', hx'⟩ := QuotientGroup.mk_surjective (α (e₁ : Q))
  obtain ⟨y', hy'⟩ := QuotientGroup.mk_surjective (α (e₂ : Q))
  let c : ZMod p := x'.x * y'.y - y'.x * x'.y
  have hkill_ne : ∀ a b : ZMod p, a * x'.x + b * y'.x = 0 → a * x'.y + b * y'.y = 0 →
      (a, b) = (0, 0) := fun a b h1 h2 ↦ by
    let g : H := e₁ ^ a.val * e₂ ^ b.val
    have hαg : α (g : Q) = 1 := by
      rw [show (g : Q) = (e₁ : Q) ^ a.val * (e₂ : Q) ^ b.val from by
        simp [g, QuotientGroup.mk_mul, QuotientGroup.mk_pow], map_mul, map_pow, map_pow, ← hx',
        ← hy', ← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul,
        QuotientGroup.eq_one_iff, TauCeti.HeisenbergGroup.commutator_eq_zAxis,
        TauCeti.HeisenbergGroup.mem_zAxis_iff, TauCeti.HeisenbergGroup.pow_eq,
        TauCeti.HeisenbergGroup.pow_eq]; simp [nsmul_eq_mul, h1, h2]
    have hg1 := α.injective (hαg.trans (map_one α).symm)
    rw [QuotientGroup.eq_one_iff, TauCeti.HeisenbergGroup.commutator_eq_zAxis,
      TauCeti.HeisenbergGroup.mem_zAxis_iff] at hg1
    dsimp only [H, g, e₁, e₂] at hg1
    simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.pow_eq, nsmul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      ZMod.natCast_zmod_val] at hg1; exact Prod.ext hg1.1 hg1.2
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have hdet : x'.x * y'.y = y'.x * x'.y := sub_eq_zero.mp hc0
    by_cases hxy0 : x'.y = 0 ∧ y'.y = 0
    · have h1 := Prod.ext_iff.mp (hkill_ne y'.x (-x'.x) (by ring) (by simp [hxy0.1, hxy0.2]))
      exact one_ne_zero (Prod.ext_iff.mp (hkill_ne 1 0 (by simp [neg_eq_zero.mp h1.2])
        (by simp [hxy0.1]))).1
    · have h1 := Prod.ext_iff.mp (hkill_ne y'.y (-x'.y) (by rw [mul_comm y'.y, hdet]; ring)
        (by ring)); exact hxy0 ⟨neg_eq_zero.mp h1.2, h1.1⟩
  have hmemZ : ∀ z : ZMod p, (⟨0, 0, z⟩ : H) ∈ commutator H := fun z ↦ by
    rw [TauCeti.HeisenbergGroup.commutator_eq_zAxis, TauCeti.HeisenbergGroup.mem_zAxis_iff]
    exact ⟨rfl, rfl⟩
  have hw_xy : ∀ w : ↥(commutator H), w.val.x = 0 ∧ w.val.y = 0 := fun w ↦
    TauCeti.HeisenbergGroup.mem_zAxis_iff.mp
      (Eq.mp (congrArg (w.val ∈ ·)
        (TauCeti.HeisenbergGroup.commutator_eq_zAxis (R := ZMod p))) w.property)
  let αHat : MulAut ↥(commutator H) :=
    { toFun := fun w ↦ ⟨⟨0, 0, c * w.val.z⟩, hmemZ _⟩
      invFun := fun w ↦ ⟨⟨0, 0, c⁻¹ * w.val.z⟩, hmemZ _⟩
      left_inv := fun w ↦ Subtype.ext <| TauCeti.HeisenbergGroup.ext
        (hw_xy w).1.symm (hw_xy w).2.symm (by simp [← mul_assoc, inv_mul_cancel₀ hc_ne])
      right_inv := fun w ↦ Subtype.ext <| TauCeti.HeisenbergGroup.ext
        (hw_xy w).1.symm (hw_xy w).2.symm (by simp [← mul_assoc, mul_inv_cancel₀ hc_ne])
      map_mul' := fun w₁ w₂ ↦ Subtype.ext <| by
        rw [Subgroup.coe_mul]; dsimp only [H]
        exact TauCeti.HeisenbergGroup.ext (by simp) (by simp) (by simp [(hw_xy w₁).1, mul_add]) }
  have hcoset : ∀ g : H, (g : Q) = (e₁ : Q) ^ g.x.val * (e₂ : Q) ^ g.y.val := fun g ↦ by
    rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_mul, QuotientGroup.eq,
      TauCeti.HeisenbergGroup.commutator_eq_zAxis, TauCeti.HeisenbergGroup.mem_zAxis_iff,
      TauCeti.HeisenbergGroup.pow_eq, TauCeti.HeisenbergGroup.pow_eq]
    dsimp only [H, e₁, e₂]; simp [nsmul_eq_mul]
  refine ⟨αHat, fun u v u' v' hu' hv' ↦ ?_, fun q ↦ ?_⟩
  · rw [← mul_inv_cancel_left (x' ^ u.x.val * y' ^ u.y.val) u',
      ← mul_inv_cancel_left (x' ^ v.x.val * y' ^ v.y.val) v',
      TauCeti.commutatorElement_mul_mul_of_mem_center
        (hZ_eq ▸ QuotientGroup.eq.mp (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow,
          QuotientGroup.mk_pow, hx', hy', ← map_pow, ← map_pow, ← map_mul, ← hcoset u, hu']))
        (hZ_eq ▸ QuotientGroup.eq.mp (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow,
          QuotientGroup.mk_pow, hx', hy', ← map_pow, ← map_pow, ← map_mul, ← hcoset v, hv'])),
      commutatorElement_mul_pow_of_commutator_le_center hsp.commutator_le_center,
      ← commutatorElement_inv x' y']
    change (⟨0, 0, c * ⁅u, v⁆.z⟩ : H) = _
    rw [TauCeti.HeisenbergGroup.commutatorElement_eq, TauCeti.HeisenbergGroup.commutatorElement_eq,
      TauCeti.HeisenbergGroup.pow_eq, inv_pow, TauCeti.HeisenbergGroup.pow_eq]
    ext <;> simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.inv_x, TauCeti.HeisenbergGroup.inv_y,
      TauCeti.HeisenbergGroup.inv_z, nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_zmod_val,
      mul_zero, add_zero, neg_zero, c]; ring
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective (α (g : Q))
    rw [show (⟨(hsp.powPrimeQuotientHom hp2 (g : Q) : H), hsp.top_agemo_one_le_commutator hnc
        (hsp.powPrimeQuotientHom hp2 (g : Q)).property⟩ : ↥(commutator H)) = 1 from Subtype.ext (by
      rw [IsSpecialPGroup.powPrimeQuotientHom_apply, heisenbergGroup_zmod_pow_prime_eq_one hp2 g]
      rfl), map_one, OneMemClass.coe_one, show (hsp.powPrimeQuotientHom hp2 (α (g : Q)) : H) = 1
        by rw [← hg', IsSpecialPGroup.powPrimeQuotientHom_apply,
          heisenbergGroup_zmod_pow_prime_eq_one hp2 g']]

/-- For an odd prime $p$, `TauCeti.HeisenbergGroup (ZMod p)` admits non-central automorphisms. -/
theorem centralAutSubgroup_heisenbergGroup_zmod_ne_top {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    MulAut.centralAutSubgroup (TauCeti.HeisenbergGroup (ZMod p)) ≠ ⊤ := by
  let H := TauCeti.HeisenbergGroup (ZMod p); let Q := H ⧸ commutator H
  have hEs := isExtraspecialPGroup_heisenbergGroup_zmod (p := p)
  have hcomm : IsMulCommutative Q :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := commutator H)).mpr le_rfl
  let invAut : MulAut Q :=
    { toFun := fun q ↦ q⁻¹, invFun := fun q ↦ q⁻¹, left_inv := inv_inv, right_inv := inv_inv,
      map_mul' := fun a b ↦ by rw [mul_inv_rev, hcomm.is_comm.comm a⁻¹ b⁻¹] }
  obtain ⟨φ, hφ⟩ := exists_mulAut_mapQuotient_eq_heisenbergGroup_zmod hp2 invAut
  intro htop; have hmem := htop.symm ▸ Subgroup.mem_top φ
  have heq : (φ ⟨1, 0, 0⟩ : Q) = ((⟨1, 0, 0⟩ : H) : Q) := by
    rw [QuotientGroup.eq, (isExtraspecialPGroup_iff.mp hEs).2.2.1]
    simpa [mul_inv_rev] using inv_mem (MulAut.mem_centralAutSubgroup_iff.mp hmem ⟨1, 0, 0⟩)
  have hinv : invAut ((⟨1, 0, 0⟩ : H) : Q) = ((⟨1, 0, 0⟩ : H) : Q) := by
    rw [← hφ, MulAut.mapQuotient_mk, heq]
  have hsq : ((⟨1, 0, 0⟩ : H) ^ 2) ∈ commutator H := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, sq]; conv_lhs => lhs; rw [← hinv]
    exact inv_mul_cancel ((⟨1, 0, 0⟩ : H) : Q)
  rw [TauCeti.HeisenbergGroup.commutator_eq_zAxis, TauCeti.HeisenbergGroup.mem_zAxis_iff,
    TauCeti.HeisenbergGroup.pow_eq] at hsq
  rcases (Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp
      (by simpa [nsmul_eq_mul] using hsq.1)) with h1 | h2
  · exact (Fact.out : p.Prime).ne_one h1
  · exact hp2 h2

end MulAut

namespace Group.CentralProduct

/-- Order-$p^5$ central product of two copies of `TauCeti.HeisenbergGroup (ZMod p)`. -/
theorem natCard_centralProduct_heisenberg (p : ℕ) [Fact p.Prime] :
    Nat.card (CentralProduct
      (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
      (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) (MulEquiv.refl _)) =
      p ^ 5 := by
  rw [natCard_of_isExtraspecialPGroup isExtraspecialPGroup_heisenbergGroup_zmod
    (MulEquiv.refl _), TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod,
    show p ^ 3 * p ^ 3 = p ^ 5 * p by ring, Nat.mul_div_cancel _ (Fact.out : p.Prime).pos]

/-- Rank $4$ of the central product of two copies of `TauCeti.HeisenbergGroup (ZMod p)`. -/
theorem rank_centralProduct_heisenberg (p : ℕ) [Fact p.Prime] :
    Group.rank (CentralProduct
      (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
      (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) (MulEquiv.refl _)) = 4 := by
  rw [rank_of_isExtraspecialPGroup isExtraspecialPGroup_heisenbergGroup_zmod
    isExtraspecialPGroup_heisenbergGroup_zmod (MulEquiv.refl _), rank_heisenbergGroup_zmod]

/-- Commutator order $p$ ($f = 1$) of the central product of two copies of
`TauCeti.HeisenbergGroup (ZMod p)`. -/
theorem natCard_commutator_centralProduct_heisenberg (p : ℕ) [Fact p.Prime] :
    Nat.card ↥(commutator (CentralProduct
      (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
      (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) (MulEquiv.refl _))) = p := by
  have hE := isExtraspecialPGroup (isExtraspecialPGroup_heisenbergGroup_zmod (p := p))
    (isExtraspecialPGroup_heisenbergGroup_zmod (p := p)) (MulEquiv.refl _)
  rw [(isExtraspecialPGroup_iff.mp hE).2.2.1, (isExtraspecialPGroup_iff.mp hE).2.2.2]

/-- For odd $p$, the central product of two copies of `TauCeti.HeisenbergGroup (ZMod p)` has
exponent $p$. -/
theorem exponent_centralProduct_heisenberg {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Monoid.exponent (CentralProduct
      (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
      (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) (MulEquiv.refl _)) = p := by
  have hE := isExtraspecialPGroup (isExtraspecialPGroup_heisenbergGroup_zmod (p := p))
    (isExtraspecialPGroup_heisenbergGroup_zmod (p := p)) (MulEquiv.refl _)
  exact ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ (Monoid.exponent_dvd_of_forall_pow_eq_one
    fun x ↦ by
      obtain ⟨⟨a, b⟩, rfl⟩ := mkHom_surjective _ _ _ x
      rw [← map_pow, show (a, b) ^ p = 1 from Prod.ext
        (heisenbergGroup_zmod_pow_prime_eq_one hp2 a)
        (heisenbergGroup_zmod_pow_prime_eq_one hp2 b), map_one])).resolve_left
    fun h1 ↦ hE.not_isMulCommutative ⟨⟨fun a b ↦ by
      rw [show a = 1 by rw [← pow_one a, ← h1, Monoid.pow_exponent_eq_one],
        show b = 1 by rw [← pow_one b, ← h1, Monoid.pow_exponent_eq_one]]⟩⟩

/-- The central product of two copies of `TauCeti.HeisenbergGroup (ZMod p)` fails
`HasFreeCommutatorBasis`. -/
theorem not_hasFreeCommutatorBasis_centralProduct_heisenberg (p : ℕ) [Fact p.Prime] :
    ¬ IsSpecialPGroup.HasFreeCommutatorBasis p (CentralProduct
      (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
      (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) (MulEquiv.refl _)) := by
  have hE := isExtraspecialPGroup (isExtraspecialPGroup_heisenbergGroup_zmod (p := p))
    (isExtraspecialPGroup_heisenbergGroup_zmod (p := p)) (MulEquiv.refl _)
  rw [hE.isSpecialPGroup.hasFreeCommutatorBasis_iff_natCard_commutator_eq,
    natCard_commutator_centralProduct_heisenberg, rank_centralProduct_heisenberg]
  intro heq; exact absurd (@Nat.pow_right_injective p (Fact.out : p.Prime).two_le 1 6 (by
    dsimp only; rw [pow_one]; simpa [show (4 : ℕ).choose 2 = 6 by decide] using heq)) (by decide)

/-- **Sharpness counterexample without `HasFreeCommutatorBasis`**: on the order-$p^5$ central
product $E = \mathrm{Heis}(\mathbb{Z}/p\mathbb{Z}) \circ \mathrm{Heis}(\mathbb{Z}/p\mathbb{Z})$,
swapping the middle quotient coordinates gives $\alpha \in \mathrm{Aut}(E / [E, E])$ for which
no commutator-preserving homomorphism $\hat{\alpha} : [E, E] \to [E, E]$ exists and $\alpha$ does
not lift to $\mathrm{Aut}(E)$. -/
theorem exists_nonlifting_centralProduct_heisenberg (p : ℕ) [Fact p.Prime] :
    let H := TauCeti.HeisenbergGroup (ZMod p)
    let E := CentralProduct (le_refl (Subgroup.center H)) (le_refl (Subgroup.center H))
      (MulEquiv.refl _)
    ∃ α : MulAut (E ⧸ commutator E),
      (¬ ∃ αHat : ↥(commutator E) →* ↥(commutator E),
        ∀ x y x' y' : E,
          (x' : E ⧸ commutator E) = α (x : E ⧸ commutator E) →
          (y' : E ⧸ commutator E) = α (y : E ⧸ commutator E) →
          (αHat ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator
            (Subgroup.mem_top x) (Subgroup.mem_top y)⟩ : E) = ⁅x', y'⁆) ∧
      ¬ ∃ φ : MulAut E, MulAut.mapQuotient (commutator E) φ = α := by
  let H := TauCeti.HeisenbergGroup (ZMod p)
  let E := CentralProduct (le_refl (Subgroup.center H)) (le_refl (Subgroup.center H))
    (MulEquiv.refl _)
  have hH := isExtraspecialPGroup_heisenbergGroup_zmod (p := p)
  have hE := isExtraspecialPGroup hH hH (MulEquiv.refl _)
  have hHZ : commutator H = Subgroup.center H := (isExtraspecialPGroup_iff.mp hH).2.2.1
  have hEZ : commutator E = Subgroup.center E := (isExtraspecialPGroup_iff.mp hE).2.2.1
  let Q := Multiplicative ((ZMod p × ZMod p) × (ZMod p × ZMod p))
  let qProj : H × H →* Q :=
    { toFun := fun ab ↦ Multiplicative.ofAdd ((ab.1.x, ab.1.y), (ab.2.x, ab.2.y))
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  let pE : E →* Q := QuotientGroup.lift _ qProj fun d hd ↦ by
    obtain ⟨z, rfl⟩ := Subgroup.mem_centralProductDiag_iff.mp hd
    have hz1 : z.val ∈ TauCeti.HeisenbergGroup.zAxis :=
      TauCeti.HeisenbergGroup.commutator_eq_zAxis (R := ZMod p) ▸ (hHZ.symm ▸ z.property)
    have hzi : (z.val)⁻¹ ∈ TauCeti.HeisenbergGroup.zAxis := inv_mem hz1
    rw [TauCeti.HeisenbergGroup.mem_zAxis_iff] at hz1 hzi; rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd ((z.val.x, z.val.y), ((z.val)⁻¹.x, (z.val)⁻¹.y)) = 1
    simp [hz1.1, hz1.2, hzi.1, hzi.2]
  have hpE_mk : ∀ a b : H, pE (mkHom _ _ _ (a, b)) = qProj (a, b) := fun a b ↦ by
    change QuotientGroup.lift _ qProj _ (mkHom _ _ _ (a, b)) = _; rw [mkHom_def]; rfl
  have hpE_surj : Function.Surjective pE := fun u ↦ ⟨mkHom _ _ _
    (⟨u.toAdd.1.1, u.toAdd.1.2, 0⟩, ⟨u.toAdd.2.1, u.toAdd.2.2, 0⟩),
    by rw [hpE_mk]; exact Multiplicative.toAdd.injective rfl⟩
  have hker_pE : pE.ker = commutator E := by
    refine le_antisymm ?_ (Group.Abelianization.commutator_le_ker pE)
    intro e he; obtain ⟨⟨a, b⟩, rfl⟩ := mkHom_surjective _ _ _ e
    rw [MonoidHom.mem_ker, hpE_mk] at he
    have hadd := congrArg Multiplicative.toAdd he
    change ((a.x, a.y), (b.x, b.y)) = (((0 : ZMod p), (0 : ZMod p)), ((0 : ZMod p), (0 : ZMod p)))
      at hadd
    rcases Prod.mk.inj hadd with ⟨h1, h2⟩
    rcases Prod.mk.inj h1 with ⟨hax, hay⟩; rcases Prod.mk.inj h2 with ⟨hbx, hby⟩
    have ha_eq : ⁅(⟨a.z, 0, 0⟩ : H), ⟨0, 1, 0⟩⁆ = a := by
      rw [TauCeti.HeisenbergGroup.commutatorElement_eq]; ext <;> simp [hax, hay]
    have hb_eq : ⁅(⟨b.z, 0, 0⟩ : H), ⟨0, 1, 0⟩⁆ = b := by
      rw [TauCeti.HeisenbergGroup.commutatorElement_eq]; ext <;> simp [hbx, hby]
    rw [show (a, b) = (a, (1 : H)) * ((1 : H), b) by simp]
    rw [show commutator E = (commutator (H × H)).map (mkHom _ _ _) by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ (mkHom_surjective _ _ _)]]
    exact ⟨_, mul_mem
      ((show (a, (1 : H)) = ⁅((⟨a.z, 0, 0⟩ : H), (1 : H)), ((⟨0, 1, 0⟩ : H), (1 : H))⁆ from
        Prod.ext (by change a = _; exact ha_eq.symm) (by simp [commutatorElement_def])) ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      ((show ((1 : H), b) = ⁅((1 : H), (⟨b.z, 0, 0⟩ : H)), ((1 : H), (⟨0, 1, 0⟩ : H))⁆ from
        Prod.ext (by simp [commutatorElement_def]) (by change b = _; exact hb_eq.symm)) ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)), rfl⟩
  let eQ : E ⧸ commutator E ≃* Q :=
    (QuotientGroup.quotientMulEquivOfEq hker_pE.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective pE hpE_surj)
  have heQ_mk : ∀ g : E, eQ (g : E ⧸ commutator E) = pE g := fun _ ↦ rfl
  let swapMid : Q ≃* Q :=
    { toFun := fun u ↦
        Multiplicative.ofAdd ((u.toAdd.1.1, u.toAdd.2.1), (u.toAdd.1.2, u.toAdd.2.2))
      invFun := fun u ↦
        Multiplicative.ofAdd ((u.toAdd.1.1, u.toAdd.2.1), (u.toAdd.1.2, u.toAdd.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl }
  let α : MulAut (E ⧸ commutator E) := (eQ.trans swapMid).trans eQ.symm
  let ι₁ := inl (le_refl (Subgroup.center H)) (le_refl (Subgroup.center H)) (MulEquiv.refl _)
  let ι₂ := inr (le_refl (Subgroup.center H)) (le_refl (Subgroup.center H)) (MulEquiv.refl _)
  let x₁ : E := ι₁ ⟨1, 0, 0⟩; let y₁ : E := ι₁ ⟨0, 1, 0⟩; let x₂ : E := ι₂ ⟨1, 0, 0⟩
  have hα_x₁ : α (x₁ : E ⧸ commutator E) = (x₁ : E ⧸ commutator E) := eQ.injective <| by
    simp only [α, MulEquiv.trans_apply, eQ.apply_symm_apply, heQ_mk, x₁, ι₁, inl_apply, hpE_mk]; rfl
  have hα_y₁ : α (y₁ : E ⧸ commutator E) = (x₂ : E ⧸ commutator E) := eQ.injective <| by
    simp only [α, MulEquiv.trans_apply, eQ.apply_symm_apply, heQ_mk, y₁, x₂, ι₁, ι₂,
      inl_apply, inr_apply, hpE_mk]; rfl
  have hα_x₂ : α (x₂ : E ⧸ commutator E) = (y₁ : E ⧸ commutator E) := eQ.injective <| by
    simp only [α, MulEquiv.trans_apply, eQ.apply_symm_apply, heQ_mk, y₁, x₂, ι₁, ι₂,
      inl_apply, inr_apply, hpE_mk]; rfl
  have hcomm_xy₁ : ⁅x₁, y₁⁆ ≠ 1 := fun h ↦
    one_ne_zero (congrArg TauCeti.HeisenbergGroup.z (inl_injective _ _ _ <|
      (show ι₁ ⟨0, 0, 1⟩ = 1 by
        rw [show (⟨0, 0, (1 : ZMod p)⟩ : H) = ⁅(⟨1, 0, 0⟩ : H), (⟨0, 1, 0⟩ : H)⁆ by
          rw [TauCeti.HeisenbergGroup.commutatorElement_eq]; simp, map_commutatorElement]
        exact h).trans (map_one ι₁).symm))
  have hcomm_x₁x₂ : ⁅x₁, x₂⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (commute_inl_inr _ _ _ _ _).eq
  refine ⟨α, fun ⟨_, hcompat⟩ ↦ hcomm_xy₁ <| (by
    have h1 := hcompat x₁ x₂ x₁ y₁ hα_x₁.symm hα_x₂.symm
    rw [show (⟨⁅x₁, x₂⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x₁)
        (Subgroup.mem_top x₂)⟩ : ↥(commutator E)) = 1 from Subtype.ext hcomm_x₁x₂,
      map_one, OneMemClass.coe_one] at h1; exact h1.symm),
    fun ⟨φ, hφ⟩ ↦ hcomm_xy₁ (φ.injective (Eq.trans (by
      rw [map_commutatorElement, ← mul_inv_cancel_left x₁ (φ x₁),
        ← mul_inv_cancel_left x₂ (φ y₁), TauCeti.commutatorElement_mul_mul_of_mem_center
          (hEZ ▸ QuotientGroup.eq.mp (by
            rw [← MulAut.mapQuotient_mk (commutator E) φ x₁, hφ, hα_x₁]))
          (hEZ ▸ QuotientGroup.eq.mp (by
            rw [← MulAut.mapQuotient_mk (commutator E) φ y₁, hφ, hα_y₁])), hcomm_x₁x₂])
      (map_one φ).symm))⟩

end Group.CentralProduct

/-- Sharpness at $p = 2$: the special $2$-group `DihedralGroup 4` does not satisfy
$(xy)^2 = x^2 y^2$. -/
theorem DihedralGroup.exists_mul_sq_ne_dihedralGroup_four :
    ∃ x y : DihedralGroup 4, (x * y) ^ 2 ≠ x ^ 2 * y ^ 2 :=
  ⟨DihedralGroup.r 1, DihedralGroup.sr 0, by decide⟩

end Witnesses

end
