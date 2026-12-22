module

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic

import PaperLib.GroupTheory.SpecificGroups.Dihedral
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import TauCeti.Data.ZMod.Torsion
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.SpecificGroups.KleinFour

/-!
# Semidihedral $2$-Groups and Pairwise Separation of the Four Maximal-Cyclic $2$-Group Families

For $k \in \mathbb{N}$, the semidihedral (or quasidihedral) $2$-group $SD_k$ (`SemidihedralGroup k`)
is the split cyclic-by-cyclic metacyclic group $M(2^{k+3}, 2, 2^{k+2} - 1)$ of order $2^{k+4}$.
Building on `SplitMetacyclicGroup`, `ModularMaximalCyclicGroup`, `DihedralGroup`, and
`QuaternionGroup`, we establish:

1. **Semidihedral structure and maximal nilpotency class**: self-inverse scaling unit
   `SemidihedralGroup.scaleUnit k`, lower central series
   $\gamma_r(SD_k) = \langle (2^r, 0) \rangle$,
   nilpotency class $k + 3$, `IsMaximalClassPGroup 2 (SemidihedralGroup k)`, derived subgroup
   $\langle (2, 0) \rangle$ of cardinality $2^{k+2}$, Klein-four abelianization, center
   $\langle (2^{k+2}, 0) \rangle$ of cardinality $2$, and central quotient isomorphism
   $SD_k / Z(SD_k) \simeq* D_{2^{k+2}}$.
2. **Coset squares, element orders, and solutions to $g^2 = 1$**: $(i, 1)^2 = (2^{k+2} i, 0)$,
   giving order $2$ for even $\tilde{\imath}$ and order $4$ for odd $\tilde{\imath}$, and
   $|\{g \in SD_k \mid g^2 = 1\}| = 2^{k+2} + 2$.
3. **Pairwise non-isomorphism of the four $2$-group families**: the four non-commutative
   $2$-groups of cardinality $2^{k+4}$ possessing a cyclic subgroup of index $2$ — $D_{2^{k+3}}$,
   $Q_{2^{k+2}}$, $SD_k$, and $\mathrm{Mod}_{2, k+1}$ — are pairwise non-isomorphic.

## Main declarations

* `SemidihedralGroup.scaleUnit`, `SemidihedralGroup.scaleUnit_sq`, `SemidihedralGroup`,
  `SemidihedralGroup.nat_card`, `SemidihedralGroup.not_isMulCommutative`,
  `SemidihedralGroup.lowerCentralSeries_top_eq_zpowers`,
  `SemidihedralGroup.nilpotencyClass_eq`, `SemidihedralGroup.isMaximalClassPGroup`,
  `SemidihedralGroup.commutator_eq_zpowers`, `SemidihedralGroup.natCard_commutator`,
  `SemidihedralGroup.abelianizationMulEquiv`, `SemidihedralGroup.isKleinFour_abelianization`,
  `SemidihedralGroup.center_eq_zpowers`, `SemidihedralGroup.natCard_center`,
  `SemidihedralGroup.quotientCenterMulEquiv`: structural invariants of $SD_k$.
* `SemidihedralGroup.coset_sq`, `SemidihedralGroup.orderOf_coset_of_even`,
  `SemidihedralGroup.orderOf_coset_of_odd`, `SemidihedralGroup.sqEqOneEquiv`,
  `SemidihedralGroup.natCard_sq_eq_one`: coset element orders and involution count.
* `SemidihedralGroup.not_nonempty_mulEquiv_dihedral_quaternion`,
  `SemidihedralGroup.not_nonempty_mulEquiv_dihedral_semidihedral`,
  `SemidihedralGroup.not_nonempty_mulEquiv_dihedral_modular`,
  `SemidihedralGroup.not_nonempty_mulEquiv_quaternion_semidihedral`,
  `SemidihedralGroup.not_nonempty_mulEquiv_quaternion_modular`,
  `SemidihedralGroup.not_nonempty_mulEquiv_semidihedral_modular`,
  `SemidihedralGroup.fourFamily`, `SemidihedralGroup.natCard_fourFamily`,
  `SemidihedralGroup.not_isMulCommutative_fourFamily`,
  `SemidihedralGroup.exists_isCyclic_index_two_fourFamily`,
  `SemidihedralGroup.fourFamily_pairwise_nonisomorphic`: separation of the four $2$-group families.
-/

public section

open Subgroup
open scoped commutatorElement

/-! ### 3. Semidihedral $2$-Groups and Pairwise Separation of the Four $2$-Group Families -/

namespace SemidihedralGroup

private lemma scale_val_sq_eq_one (k : ℕ) :
    ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2) - 1) ^ 2 = 1 := by
  have hzero : ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) ^ 2 = 0 := by
    rw [← pow_mul]
    have hdvd : 2 ^ (k + 3) ∣ 2 ^ ((k + 2) * 2) := Nat.pow_dvd_pow 2 (by omega)
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have htwo : (2 : ZMod (2 ^ (k + 3))) * (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) = 0 := by
    rw [mul_comm, ← pow_succ]
    exact_mod_cast ZMod.natCast_self (2 ^ (k + 3))
  calc ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2) - 1) ^ 2
      = ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) ^ 2 -
          (2 : ZMod (2 ^ (k + 3))) * (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) + 1 := by ring
    _ = 1 := by rw [hzero, htwo, sub_zero, zero_add]

/-- Self-inverse unit $v_k = 2^{k+2} - 1 \in (\mathbb{Z}/2^{k+3}\mathbb{Z})^\times$ defining the
semidihedral $2$-group $SD_k$. -/
@[expose] def scaleUnit (k : ℕ) : (ZMod (2 ^ (k + 3)))ˣ where
  val := (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) - 1
  inv := (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) - 1
  val_inv := by rw [← sq]; exact scale_val_sq_eq_one k
  inv_val := by rw [← sq]; exact scale_val_sq_eq_one k

/-- Underlying ring value of `SemidihedralGroup.scaleUnit k` in `ZMod (2 ^ (k + 3))`. -/
@[simp, grind =]
theorem val_scaleUnit (k : ℕ) :
    ((scaleUnit k : (ZMod (2 ^ (k + 3)))ˣ) : ZMod (2 ^ (k + 3))) =
      (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) - 1 := rfl

/-- For every $k \in \mathbb{N}$, `(scaleUnit k) ^ 2 = 1`. -/
theorem scaleUnit_sq (k : ℕ) : (scaleUnit k) ^ 2 = 1 := by
  ext; rw [Units.val_pow_eq_pow_val, val_scaleUnit, Units.val_one]; exact scale_val_sq_eq_one k

end SemidihedralGroup

/-- **Semidihedral $2$-group** $SD_k = M(2^{k+3}, 2, 2^{k+2} - 1)$ of order $2^{k+4}$
($k \in \mathbb{N}$). -/
abbrev SemidihedralGroup (k : ℕ) : Type :=
  SplitMetacyclicGroup (2 ^ (k + 3)) 2 (SemidihedralGroup.scaleUnit k)
    (SemidihedralGroup.scaleUnit_sq k)

namespace SemidihedralGroup

/-- Cardinality of `SemidihedralGroup k`: $|SD_k| = 2^{k+4}$. -/
theorem nat_card (k : ℕ) : Nat.card (SemidihedralGroup k) = 2 ^ (k + 4) := by
  rw [SplitMetacyclicGroup.nat_card, ← pow_succ]

/-- `SemidihedralGroup k` is a finite $2$-group. -/
theorem isPGroup (k : ℕ) : IsPGroup 2 (SemidihedralGroup k) :=
  IsPGroup.of_card (nat_card k)

private lemma scaleUnit_sub_one_eq (k : ℕ) :
    ((scaleUnit k : ZMod (2 ^ (k + 3))) - 1) =
      (2 : ZMod (2 ^ (k + 3))) * ((2 : ZMod (2 ^ (k + 3))) ^ (k + 1) - 1) := by
  rw [val_scaleUnit, pow_succ']
  ring

private lemma zpowers_mul_isUnit_eq {m d : ℕ} {u : (ZMod m)ˣ} {hu : u ^ d = 1}
    (w c : ZMod m) (hc : IsUnit c) :
    Subgroup.zpowers
        (SemidirectProduct.inl (φ := SplitMetacyclicGroup.action m d u hu)
          (Multiplicative.ofAdd (w * c))) =
      Subgroup.zpowers (SemidirectProduct.inl (Multiplicative.ofAdd w)) := by
  obtain ⟨cu, rfl⟩ := hc
  ext g
  simp only [SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨(cu : ZMod m) * i, by rw [hi, mul_assoc]⟩,
    fun ⟨i, hi⟩ ↦ ⟨((cu⁻¹ : (ZMod m)ˣ) : ZMod m) * i, by
      rw [hi, mul_assoc w (cu : ZMod m), ← mul_assoc (cu : ZMod m), Units.mul_inv, one_mul]⟩⟩

/-- For every $r \ge 1$, $\gamma_r(SD_k) = \langle (2^r, 0) \rangle$. -/
theorem lowerCentralSeries_top_eq_zpowers (k : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    lowerCentralSeries (⊤ : Subgroup (SemidihedralGroup k)) r =
      Subgroup.zpowers
        (SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ r))) := by
  rw [SplitMetacyclicGroup.lowerCentralSeries_top_eq_zpowers _ _ _ _ hr, scaleUnit_sub_one_eq,
    mul_pow]
  have hunit : IsUnit ((2 : ZMod (2 ^ (k + 3))) ^ (k + 1) - 1) := by
    rw [pow_succ' (2 : ZMod _) k, sub_eq_add_neg]
    exact ZMod.isUnit_two_mul_add isUnit_one.neg
  exact zpowers_mul_isUnit_eq _ _ (hunit.pow r)

/-- Derived subgroup of `SemidihedralGroup k`: $[SD_k, SD_k] = \langle (2, 0) \rangle$. -/
theorem commutator_eq_zpowers (k : ℕ) :
    commutator (SemidihedralGroup k) =
      Subgroup.zpowers (SemidirectProduct.inl (Multiplicative.ofAdd (2 : ZMod (2 ^ (k + 3))))) := by
  simpa only [Subgroup.top_lowerCentralSeries_one, pow_one] using
    lowerCentralSeries_top_eq_zpowers k le_rfl

/-- Cardinality of $[SD_k, SD_k]$ equals $2^{k+2}$. -/
theorem natCard_commutator (k : ℕ) : Nat.card (commutator (SemidihedralGroup k)) = 2 ^ (k + 2) := by
  rw [commutator_eq_zpowers, Nat.card_zpowers, orderOf_injective _ SemidirectProduct.inl_injective]
  change addOrderOf ((2 : ℕ) : ZMod (2 ^ (k + 3))) = 2 ^ (k + 2)
  rw [ZMod.addOrderOf_coe 2 (pow_ne_zero _ (by decide)),
    Nat.gcd_eq_right (dvd_pow_self 2 (Nat.succ_ne_zero _)), pow_succ' 2 (k + 2),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- `SemidihedralGroup k` is nilpotent of nilpotency class $k + 3$. -/
theorem nilpotencyClass_eq (k : ℕ) : Group.nilpotencyClass (SemidihedralGroup k) = k + 3 := by
  have hbot : lowerCentralSeries (⊤ : Subgroup (SemidihedralGroup k)) (k + 3) = ⊥ := by
    rw [lowerCentralSeries_top_eq_zpowers k (by omega), Subgroup.zpowers_eq_bot,
      show ((2 : ZMod (2 ^ (k + 3))) ^ (k + 3)) = 0 by
        exact_mod_cast ZMod.natCast_self (2 ^ (k + 3)),
      ofAdd_zero, map_one]
  have : Group.IsNilpotent (SemidihedralGroup k) :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨k + 3, hbot⟩
  have hle : Group.nilpotencyClass (SemidihedralGroup k) ≤ k + 3 :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp hbot
  have hnle : ¬ Group.nilpotencyClass (SemidihedralGroup k) ≤ k + 2 := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le,
      lowerCentralSeries_top_eq_zpowers k (by omega), Subgroup.zpowers_eq_bot]
    intro h0
    have hl := congrArg (fun z : SemidihedralGroup k ↦ Multiplicative.toAdd z.left) h0
    simp only [SemidirectProduct.left_inl, SemidirectProduct.one_left, toAdd_ofAdd, toAdd_one] at hl
    have hdvd : 2 ^ (k + 3) ∣ 2 ^ (k + 2) :=
      (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hl)
    have hle' := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
    omega
  omega

/-- Every semidihedral group `SemidihedralGroup k` is a $2$-group of maximal nilpotency class. -/
theorem isMaximalClassPGroup (k : ℕ) : IsMaximalClassPGroup 2 (SemidihedralGroup k) :=
  isMaximalClassPGroup_iff.mpr ⟨k + 4, by omega, nat_card k, nilpotencyClass_eq k⟩

/-- Every semidihedral group `SemidihedralGroup k` is non-commutative. -/
theorem not_isMulCommutative (k : ℕ) : ¬ IsMulCommutative (SemidihedralGroup k) :=
  (isMaximalClassPGroup k).not_isMulCommutative

/-- Surjective homomorphism $SD_k \to (\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$
sending $(i, j) \mapsto (i \bmod 2,\, j)$. -/
@[expose] def abelianizationHom (k : ℕ) :
    SemidihedralGroup k →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) where
  toFun g :=
    (Multiplicative.ofAdd
        (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero (k + 2))) (ZMod 2)
          (Multiplicative.toAdd g.left)),
      g.right)
  map_one' := Prod.ext (by simp) rfl
  map_mul' g₁ g₂ := by
    let π := ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero (k + 2))) (ZMod 2)
    refine Prod.ext ?_ rfl
    change Multiplicative.ofAdd (π (Multiplicative.toAdd (g₁ * g₂).left)) =
      Multiplicative.ofAdd (π (Multiplicative.toAdd g₁.left)) *
        Multiplicative.ofAdd (π (Multiplicative.toAdd g₂.left))
    rw [← ofAdd_add]
    congr 1
    simp only [SemidirectProduct.mul_left, toAdd_mul, SplitMetacyclicGroup.action_apply_toAdd,
      map_add, map_mul]
    have hπv : π (scaleUnit k : ZMod (2 ^ (k + 3))) = 1 := by
      rw [val_scaleUnit, map_sub, map_pow, map_ofNat, show (2 : ZMod 2) = 0 from rfl,
        zero_pow (Nat.succ_ne_zero _), zero_sub, map_one]
      decide
    have hu1 : π (((scaleUnit k ^ (ZMod.cast (Multiplicative.toAdd g₁.right) : ℤ) :
        (ZMod (2 ^ (k + 3)))ˣ) : ZMod (2 ^ (k + 3)))) = 1 := by
      rcases g₁.right.eq_one_or_eq_ofAdd_one with h | h <;> rw [h]
      · simp
      · change π (((scaleUnit k ^ (1 : ℤ) : (ZMod (2 ^ (k + 3)))ˣ) : ZMod (2 ^ (k + 3)))) = 1
        simpa using hπv
    rw [hu1, one_mul]

/-- Evaluation formula for `SemidihedralGroup.abelianizationHom k`. -/
@[simp, grind =]
theorem abelianizationHom_apply (k : ℕ) (g : SemidihedralGroup k) :
    abelianizationHom k g =
      (Multiplicative.ofAdd
          (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero (k + 2))) (ZMod 2)
            (Multiplicative.toAdd g.left)),
        g.right) := rfl

private def abelianizationRightInv (k : ℕ)
    (uv : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) : SemidihedralGroup k :=
  ⟨Multiplicative.ofAdd ((ZMod.cast (Multiplicative.toAdd uv.1) : ℤ) : ZMod (2 ^ (k + 3))), uv.2⟩

private lemma abelianizationRightInv_spec (k : ℕ) :
    Function.RightInverse (abelianizationRightInv k) (abelianizationHom k) := fun ⟨u, v⟩ ↦ by
  refine Prod.ext ?_ rfl
  simp [abelianizationRightInv, abelianizationHom_apply]

/-- Kernel of `SemidihedralGroup.abelianizationHom k` equals `[SD_k, SD_k]`. -/
theorem ker_abelianizationHom (k : ℕ) :
    (abelianizationHom k).ker = commutator (SemidihedralGroup k) := by
  rw [commutator_eq_zpowers]
  ext g
  rw [MonoidHom.mem_ker, SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff, abelianizationHom_apply,
    Prod.mk_eq_one, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
    ZMod.exact_mulCastHom_castHom 2 (pow_succ 2 (k + 2)).symm, Set.mem_range,
    ZMod.intCast_surjective.exists]
  simp only [ZMod.mulCastHom_intCast, Nat.cast_ofNat]
  constructor
  · rintro ⟨⟨q, hq⟩, hr⟩
    refine ⟨q, SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) hr⟩
    simpa [mul_comm] using hq.symm
  · rintro ⟨i, rfl⟩
    exact ⟨⟨ZMod.cast i, by simp [mul_comm]⟩, rfl⟩

/-- **Abelianization isomorphism for semidihedral $2$-groups**:
$SD_k^{\mathrm{ab}} \simeq* (\mathbb{Z}/2\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$. -/
def abelianizationMulEquiv (k : ℕ) :
    Group.Abelianization (SemidihedralGroup k) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_abelianizationHom k).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (abelianizationHom k)
      (abelianizationRightInv k) (abelianizationRightInv_spec k))

/-- Evaluation of `SemidihedralGroup.abelianizationMulEquiv` on `Abelianization.of g`. -/
@[simp, grind =]
theorem abelianizationMulEquiv_of (k : ℕ) (g : SemidihedralGroup k) :
    abelianizationMulEquiv k (Group.Abelianization.of g) = abelianizationHom k g := by
  simp [abelianizationMulEquiv]; rfl

/-- `Abelianization (SemidihedralGroup k)` is a Klein four-group. -/
theorem isKleinFour_abelianization (k : ℕ) :
    IsKleinFour (Group.Abelianization (SemidihedralGroup k)) :=
  ((MulEquiv.prodMultiplicative (ZMod 2) (ZMod 2)).trans
    (abelianizationMulEquiv k).symm).isKleinFour_congr.mp inferInstance

/-- **Center of `SemidihedralGroup k`**: $Z(SD_k) = \langle (2^{k+2}, 0) \rangle$. -/
theorem center_eq_zpowers (k : ℕ) :
    Subgroup.center (SemidihedralGroup k) =
      Subgroup.zpowers
        (SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)))) := by
  have hmax := isMaximalClassPGroup k
  have hcoinc := hmax.upperCentralSeries_eq_lowerCentralSeries (nat_card k) (j := 1) (by omega)
  rw [Subgroup.upperCentralSeries_one, show k + 4 - 1 - 1 = k + 2 by omega,
    lowerCentralSeries_top_eq_zpowers k (by omega)] at hcoinc
  exact hcoinc

/-- Cardinality of $Z(SD_k)$ equals $2$. -/
theorem natCard_center (k : ℕ) : Nat.card (Subgroup.center (SemidihedralGroup k)) = 2 :=
  (isMaximalClassPGroup k).natCard_center

/-- Surjective homomorphism $SD_k \to D_{2^{k+2}}$ sending $(i, 0) \mapsto r_{i \bmod 2^{k+2}}$
and $(i, 1) \mapsto sr_{-(i \bmod 2^{k+2})}$. -/
@[expose] def toDihedralHom (k : ℕ) : SemidihedralGroup k →* DihedralGroup (2 ^ (k + 2)) where
  toFun g :=
    if Multiplicative.toAdd g.right = 0 then
      DihedralGroup.r
        (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (k + 2))) (ZMod (2 ^ (k + 2)))
          (Multiplicative.toAdd g.left))
    else
      DihedralGroup.sr
        (-ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (k + 2))) (ZMod (2 ^ (k + 2)))
          (Multiplicative.toAdd g.left))
  map_one' := by simp
  map_mul' g₁ g₂ := by
    let π := ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (k + 2))) (ZMod (2 ^ (k + 2)))
    have hπ2 : π ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) = 0 := by
      have hc : ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) =
          ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3))) := by push_cast; rfl
      rw [hc, map_natCast, ZMod.natCast_self]
    have hπv : π (scaleUnit k : ZMod (2 ^ (k + 3))) = -1 := by
      rw [val_scaleUnit, map_sub, hπ2, zero_sub, map_one]
    have hne : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hcast1 : (ZMod.cast (1 : ZMod 2) : ℤ) = 1 := rfl
    rcases g₁ with ⟨x₁, y₁⟩
    rcases g₂ with ⟨x₂, y₂⟩
    rcases y₁.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
    rcases y₂.eq_one_or_eq_ofAdd_one with rfl | rfl
    · dsimp only
      simp only [SemidirectProduct.mul_right, SemidirectProduct.mul_left, one_mul,
        toAdd_one, ↓reduceIte, map_one, MulAut.one_apply, toAdd_mul, DihedralGroup.r_mul_r]
      exact congrArg DihedralGroup.r (map_add π _ _)
    · dsimp only
      simp only [SemidirectProduct.mul_right, SemidirectProduct.mul_left, one_mul,
        toAdd_one, toAdd_ofAdd, ↓reduceIte, ite_eq_right hne, map_one, MulAut.one_apply,
        toAdd_mul, DihedralGroup.r_mul_sr]
      refine congrArg DihedralGroup.sr ?_
      rw [map_add]; ring
    · dsimp only
      simp only [SemidirectProduct.mul_right, SemidirectProduct.mul_left, mul_one,
        toAdd_one, toAdd_ofAdd, ite_eq_right hne, ↓reduceIte, toAdd_mul,
        SplitMetacyclicGroup.action_apply_toAdd, hcast1, zpow_one, DihedralGroup.sr_mul_r]
      refine congrArg DihedralGroup.sr ?_
      change -(π (Multiplicative.toAdd x₁ + (scaleUnit k : ZMod (2 ^ (k + 3))) *
        Multiplicative.toAdd x₂)) =
        -π (Multiplicative.toAdd x₁) + π (Multiplicative.toAdd x₂)
      rw [map_add, map_mul, hπv]; ring
    · dsimp only
      have hmul11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by
        rw [← ofAdd_add, h11, ofAdd_zero]
      simp only [SemidirectProduct.mul_right, SemidirectProduct.mul_left, hmul11, toAdd_one,
        toAdd_ofAdd, ↓reduceIte, ite_eq_right hne, toAdd_mul,
        SplitMetacyclicGroup.action_apply_toAdd, hcast1, zpow_one, DihedralGroup.sr_mul_sr]
      refine congrArg DihedralGroup.r ?_
      change π (Multiplicative.toAdd x₁ + (scaleUnit k : ZMod (2 ^ (k + 3))) *
        Multiplicative.toAdd x₂) =
        -π (Multiplicative.toAdd x₂) - -π (Multiplicative.toAdd x₁)
      rw [map_add, map_mul, hπv]; ring

/-- Evaluation of `SemidihedralGroup.toDihedralHom k` on a base element `(i, 0)`. -/
@[simp, grind =]
theorem toDihedralHom_inl (k : ℕ) (i : ZMod (2 ^ (k + 3))) :
    toDihedralHom k (SemidirectProduct.inl (Multiplicative.ofAdd i)) =
      DihedralGroup.r (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (k + 2))) (ZMod (2 ^ (k + 2))) i) :=
  rfl

/-- Evaluation of `SemidihedralGroup.toDihedralHom k` on a non-base element `(i, 1)`. -/
@[simp, grind =]
theorem toDihedralHom_mk_ofAdd_one (k : ℕ) (i : ZMod (2 ^ (k + 3))) :
    toDihedralHom k ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ =
      DihedralGroup.sr
        (-ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (k + 2))) (ZMod (2 ^ (k + 2))) i) := rfl

private def toDihedralRightInv (k : ℕ) : DihedralGroup (2 ^ (k + 2)) → SemidihedralGroup k
  | DihedralGroup.r j =>
    SemidirectProduct.inl (Multiplicative.ofAdd ((j.val : ℕ) : ZMod (2 ^ (k + 3))))
  | DihedralGroup.sr j =>
    ⟨Multiplicative.ofAdd (-((j.val : ℕ) : ZMod (2 ^ (k + 3)))), Multiplicative.ofAdd 1⟩

private lemma toDihedralRightInv_spec (k : ℕ) :
    Function.RightInverse (toDihedralRightInv k) (toDihedralHom k) := by
  rintro (j | j)
  · simp [toDihedralRightInv]
  · change toDihedralHom k
      ⟨Multiplicative.ofAdd (-((j.val : ℕ) : ZMod (2 ^ (k + 3)))), Multiplicative.ofAdd 1⟩ =
      DihedralGroup.sr j
    rw [toDihedralHom_mk_ofAdd_one, map_neg, neg_neg, map_natCast, ZMod.natCast_zmod_val]

/-- Kernel of `SemidihedralGroup.toDihedralHom k` equals the center $Z(SD_k)$. -/
theorem ker_toDihedralHom (k : ℕ) :
    (toDihedralHom k).ker = Subgroup.center (SemidihedralGroup k) := by
  rw [center_eq_zpowers]
  ext ⟨x, y⟩
  rw [MonoidHom.mem_ker, SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
  rcases y.eq_one_or_eq_ofAdd_one with rfl | rfl
  · change DihedralGroup.r
        (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (k + 2))) (ZMod (2 ^ (k + 2)))
          (Multiplicative.toAdd x)) = 1 ↔ _
    rw [DihedralGroup.one_def, DihedralGroup.r.injEq,
      ZMod.exact_mulCastHom_castHom (2 ^ (k + 2)) (pow_succ' 2 (k + 2)).symm, Set.mem_range,
      ZMod.intCast_surjective.exists]
    simp only [ZMod.mulCastHom_intCast, Nat.cast_pow, Nat.cast_ofNat]
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) rfl⟩
      simpa [mul_comm] using hq.symm
    · rintro ⟨i, hi⟩
      have hl := congrArg (fun z : SemidihedralGroup k ↦ Multiplicative.toAdd z.left) hi
      simp only [SemidirectProduct.left_inl, toAdd_ofAdd] at hl
      exact ⟨ZMod.cast i, by simp [hl, mul_comm]⟩
  · constructor
    · intro h
      have h1 : toDihedralHom k
          ⟨Multiplicative.ofAdd (Multiplicative.toAdd x), Multiplicative.ofAdd 1⟩ = 1 := by
        simpa only [ofAdd_toAdd] using h
      rw [toDihedralHom_mk_ofAdd_one, DihedralGroup.one_def] at h1
      nomatch h1
    · rintro ⟨i, hi⟩
      have hr := congrArg SemidirectProduct.right hi
      exact absurd (Multiplicative.ofAdd.injective hr) (by decide)

/-- **Central quotient isomorphism**: $SD_k / Z(SD_k) \simeq* D_{2^{k+2}}$. -/
def quotientCenterMulEquiv (k : ℕ) :
    SemidihedralGroup k ⧸ Subgroup.center (SemidihedralGroup k) ≃*
      DihedralGroup (2 ^ (k + 2)) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_toDihedralHom k).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (toDihedralHom k) (toDihedralRightInv k)
      (toDihedralRightInv_spec k))

/-- Evaluation of `SemidihedralGroup.quotientCenterMulEquiv` on a coset `QuotientGroup.mk g`. -/
@[simp, grind =]
theorem quotientCenterMulEquiv_mk (k : ℕ) (g : SemidihedralGroup k) :
    quotientCenterMulEquiv k (QuotientGroup.mk g) = toDihedralHom k g := by
  simp [quotientCenterMulEquiv]

/-- Square of a non-base element $(i, 1) \in SD_k$: $(i, 1)^2 = (2^{k+2} i, 0)$. -/
theorem coset_sq (k : ℕ) (i : ZMod (2 ^ (k + 3))) :
    (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ : SemidihedralGroup k) ^ 2 =
      SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2) * i)) := by
  have hcast1 : (ZMod.cast (1 : ZMod 2) : ℤ) = 1 := rfl
  rw [sq]
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, toAdd_mul,
      SplitMetacyclicGroup.action_apply_toAdd, toAdd_ofAdd, hcast1, zpow_one, val_scaleUnit]
    ring
  · change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1
    rw [← ofAdd_add]; decide

/-- When `i.val` is even, the coset element `(i, 1) ∈ SD_k` has order $2$. -/
theorem orderOf_coset_of_even (k : ℕ) {i : ZMod (2 ^ (k + 3))} (hi : Even i.val) :
    orderOf (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ : SemidihedralGroup k) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [orderOf_eq_prime_iff]
  refine ⟨?_, fun h1 ↦ ?_⟩
  · have h0 : (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) * i = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (ZMod.dvd_val_iff_natCast_mul_eq_zero (pow_succ 2 (k + 2)).symm i).mp
          (even_iff_two_dvd.mp hi)
    rw [coset_sq, h0, ofAdd_zero, map_one]
  · have hr := congrArg SemidirectProduct.right h1
    exact absurd (Multiplicative.ofAdd.injective hr) (by decide)

/-- When `i.val` is odd, the coset element `(i, 1) ∈ SD_k` has order $4$. -/
theorem orderOf_coset_of_odd (k : ℕ) {i : ZMod (2 ^ (k + 3))} (hi : Odd i.val) :
    orderOf (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ : SemidihedralGroup k) = 4 := by
  let g : SemidihedralGroup k := ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩
  have hg2_ne : g ^ 2 ≠ 1 := by
    rw [coset_sq]
    intro h1
    have hl := congrArg (fun z : SemidihedralGroup k ↦ Multiplicative.toAdd z.left) h1
    simp only [SemidirectProduct.left_inl, SemidirectProduct.one_left, toAdd_ofAdd, toAdd_one] at hl
    have heven : Even i.val := even_iff_two_dvd.mpr
      ((ZMod.dvd_val_iff_natCast_mul_eq_zero (pow_succ 2 (k + 2)).symm i).mpr
        (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hl))
    exact Nat.not_even_iff_odd.mpr hi heven
  have hg4 : g ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, coset_sq, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
      Nat.cast_ofNat]
    have h0 : (2 : ZMod (2 ^ (k + 3))) * ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2) * i) = 0 := by
      rw [← mul_assoc, mul_comm (2 : ZMod (2 ^ (k + 3))), ← pow_succ,
        show ((2 : ZMod (2 ^ (k + 3))) ^ (k + 3)) = 0 by
          exact_mod_cast ZMod.natCast_self (2 ^ (k + 3)),
        zero_mul]
    rw [h0, ofAdd_zero, map_one]
  have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one hg4
  have hndvd : ¬ orderOf g ∣ 2 := fun h2 ↦ hg2_ne (orderOf_dvd_iff_pow_eq_one.mp h2)
  obtain ⟨r, hr, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf g ∣ 2 ^ 2 from hdvd)
  have hr2 : r = 2 := by
    by_contra hne
    have hr1 : r ≤ 1 := by omega
    exact hndvd (hord ▸ pow_one 2 ▸ Nat.pow_dvd_pow 2 hr1)
  rw [hord, hr2]
  rfl

private lemma base_sq_eq_one_iff (k : ℕ) (i : ZMod (2 ^ (k + 3))) :
    (SemidirectProduct.inl (Multiplicative.ofAdd i) : SemidihedralGroup k) ^ 2 = 1 ↔
      i = 0 ∨ i = (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) := by
  rw [← map_pow, ← SemidirectProduct.inl.map_one, SemidirectProduct.inl_injective.eq_iff,
    sq, ← ofAdd_add, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
    ← eq_neg_iff_add_eq_zero, eq_comm, ZMod.neg_eq_self_iff]
  refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hval : i.val = 2 ^ (k + 2) :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (h.trans (pow_succ' 2 (k + 2)))
    rw [← ZMod.natCast_zmod_val i, hval]; push_cast; rfl
  · have hv : i.val = 2 ^ (k + 2) := by
      rw [h, show (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) = ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3))) by
        push_cast; rfl, ZMod.val_natCast_of_lt
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))]
    rw [hv, ← pow_succ']

private def sqEqOneToFun (k : ℕ) (g : {g : SemidihedralGroup k // g ^ 2 = 1}) :
    Bool ⊕ ZMod (2 ^ (k + 2)) :=
  if Multiplicative.toAdd g.val.right = 0 then
    .inl (decide (Multiplicative.toAdd g.val.left = 0))
  else
    .inr (((Multiplicative.toAdd g.val.left).val / 2 : ℕ) : ZMod (2 ^ (k + 2)))

private def sqEqOneInvFun (k : ℕ) :
    Bool ⊕ ZMod (2 ^ (k + 2)) → {g : SemidihedralGroup k // g ^ 2 = 1}
  | .inl true => ⟨1, one_pow 2⟩
  | .inl false =>
    ⟨SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2))),
      (base_sq_eq_one_iff k _).mpr (Or.inr rfl)⟩
  | .inr j =>
    ⟨⟨Multiplicative.ofAdd (((2 * j.val : ℕ) : ZMod (2 ^ (k + 3)))), Multiplicative.ofAdd 1⟩, by
      have h0 : (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) * ((2 * j.val : ℕ) : ZMod (2 ^ (k + 3))) = 0 :=
        by
          rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, ← pow_succ,
            show ((2 : ZMod (2 ^ (k + 3))) ^ (k + 3)) = 0 by
              exact_mod_cast ZMod.natCast_self (2 ^ (k + 3)),
            zero_mul]
      rw [coset_sq, h0, ofAdd_zero, map_one]⟩

/-- Explicit equivalence identifying $\{g \in SD_k \mid g^2 = 1\}$ with
`Bool ⊕ ZMod (2 ^ (k + 2))` ($2$ central elements plus $2^{k+2}$ even-indexed coset elements). -/
def sqEqOneEquiv (k : ℕ) :
    {g : SemidihedralGroup k // g ^ 2 = 1} ≃ Bool ⊕ ZMod (2 ^ (k + 2)) where
  toFun := sqEqOneToFun k
  invFun := sqEqOneInvFun k
  left_inv := by
    have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := pow_succ' 2 (k + 2)
    have h2ne : ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff (2 ^ (k + 2)) (2 ^ (k + 3))).mp
        (by push_cast; exact h0)
      have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
      omega
    rintro ⟨⟨x, y⟩, hg⟩
    rcases y.eq_one_or_eq_ofAdd_one with rfl | rfl
    · have hx : (SemidirectProduct.inl x : SemidihedralGroup k) ^ 2 = 1 := hg
      rw [← ofAdd_toAdd x] at hx
      rcases (base_sq_eq_one_iff k (Multiplicative.toAdd x)).mp hx with hx0 | hxk
      · apply Subtype.ext
        have htf : sqEqOneToFun k ⟨⟨x, 1⟩, hg⟩ = .inl true := by
          simp [sqEqOneToFun, hx0]
        rw [htf]
        change (1 : SemidihedralGroup k) = ⟨x, 1⟩
        refine SemidirectProduct.ext ?_ rfl
        change (1 : Multiplicative (ZMod (2 ^ (k + 3)))) = x
        exact ofAdd_zero.symm.trans (by rw [← hx0, ofAdd_toAdd])
      · apply Subtype.ext
        have htf : sqEqOneToFun k ⟨⟨x, 1⟩, hg⟩ = .inl false := by
          simp [sqEqOneToFun, hxk, h2ne]
        rw [htf]
        change SemidirectProduct.inl (Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2))) =
          ⟨x, 1⟩
        refine SemidirectProduct.ext ?_ rfl
        change Multiplicative.ofAdd ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) = x
        rw [← hxk, ofAdd_toAdd]
    · have hne : (1 : ZMod 2) ≠ 0 := by decide
      have hx2 : (⟨Multiplicative.ofAdd (Multiplicative.toAdd x), Multiplicative.ofAdd 1⟩ :
          SemidihedralGroup k) ^ 2 = 1 := by
        simpa only [ofAdd_toAdd] using hg
      rw [coset_sq] at hx2
      have hl := congrArg (fun z : SemidihedralGroup k ↦ Multiplicative.toAdd z.left) hx2
      simp only [SemidirectProduct.left_inl, SemidirectProduct.one_left, toAdd_ofAdd,
        toAdd_one] at hl
      have heven : Even (Multiplicative.toAdd x).val := even_iff_two_dvd.mpr
        ((ZMod.dvd_val_iff_natCast_mul_eq_zero (pow_succ 2 (k + 2)).symm _).mpr
          (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hl))
      have hdiv_lt : (Multiplicative.toAdd x).val / 2 < 2 ^ (k + 2) := by
        have := (Multiplicative.toAdd x).val_lt; omega
      apply Subtype.ext
      let j0 : ZMod (2 ^ (k + 2)) :=
        (((Multiplicative.toAdd x).val / 2 : ℕ) : ZMod (2 ^ (k + 2)))
      have htf : sqEqOneToFun k ⟨⟨x, Multiplicative.ofAdd 1⟩, hg⟩ = .inr j0 := by
        simp [sqEqOneToFun, hne, j0]
      rw [htf]
      change (⟨Multiplicative.ofAdd (((2 * j0.val : ℕ) : ZMod (2 ^ (k + 3)))),
          Multiplicative.ofAdd 1⟩ : SemidihedralGroup k) =
        ⟨x, Multiplicative.ofAdd 1⟩
      refine SemidirectProduct.ext ?_ rfl
      have hj0 : j0.val = (Multiplicative.toAdd x).val / 2 := by
        dsimp only [j0]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
      rw [hj0, Nat.two_mul_div_two_of_even heven, ZMod.natCast_zmod_val, ofAdd_toAdd]
  right_inv := by
    have hpow : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := pow_succ' 2 (k + 2)
    have h2ne : ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff (2 ^ (k + 2)) (2 ^ (k + 3))).mp
        (by push_cast; exact h0)
      have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
      omega
    rintro ((b) | j)
    · cases b with
      | false =>
        simp only [sqEqOneToFun, sqEqOneInvFun, SemidirectProduct.right_inl, toAdd_one, ↓reduceIte,
          SemidirectProduct.left_inl, toAdd_ofAdd, Sum.inl.injEq]
        exact decide_eq_false h2ne
      | true =>
        simp [sqEqOneToFun, sqEqOneInvFun]
    · have hne : (1 : ZMod 2) ≠ 0 := by decide
      have hlt : 2 * j.val < 2 ^ (k + 3) := by have := j.val_lt; omega
      have h1 : sqEqOneToFun k (sqEqOneInvFun k (.inr j)) =
          .inr (((((2 * j.val : ℕ) : ZMod (2 ^ (k + 3)))).val / 2 : ℕ) : ZMod (2 ^ (k + 2))) := by
        simp [sqEqOneToFun, sqEqOneInvFun, hne]
      rw [h1]
      refine congrArg Sum.inr ?_
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
        Nat.mul_div_right _ (by decide : 0 < 2), ZMod.natCast_zmod_val]

/-- Exact count of solutions to $g^2 = 1$ in `SemidihedralGroup k`:
$|\{g \in SD_k \mid g^2 = 1\}| = 2^{k+2} + 2$. -/
theorem natCard_sq_eq_one (k : ℕ) :
    Nat.card {g : SemidihedralGroup k // g ^ 2 = 1} = 2 ^ (k + 2) + 2 := by
  rw [Nat.card_congr (sqEqOneEquiv k), Nat.card_sum]
  simp [Nat.card_eq_fintype_card, add_comm]

private lemma natCard_sq_eq_one_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card {g : G // g ^ 2 = 1} = Nat.card {h : H // h ^ 2 = 1} :=
  Nat.card_congr
    { toFun := fun g ↦ ⟨e g.val, by rw [← map_pow, g.property, map_one]⟩
      invFun := fun h ↦ ⟨e.symm h.val, by rw [← map_pow, h.property, map_one]⟩
      left_inv := fun g ↦ Subtype.ext (e.symm_apply_apply g.val)
      right_inv := fun h ↦ Subtype.ext (e.apply_symm_apply h.val) }

private lemma natCard_sq_eq_one_dihedral_two_pow (k : ℕ) :
    Nat.card {g : DihedralGroup (2 ^ (k + 3)) // g ^ 2 = 1} = 2 ^ (k + 3) + 2 := by
  rw [show 2 ^ (k + 3) = 2 * 2 ^ (k + 2) from pow_succ' 2 (k + 2)]
  exact DihedralGroup.natCard_sq_eq_one_even (pow_ne_zero (k + 2) (by decide))

/-- $D_{2^{k+3}}$ and $Q_{2^{k+2}}$ are non-isomorphic. -/
theorem not_nonempty_mulEquiv_dihedral_quaternion (k : ℕ) :
    ¬ Nonempty (DihedralGroup (2 ^ (k + 3)) ≃* QuaternionGroup (2 ^ (k + 2))) := by
  rintro ⟨e⟩
  have h := natCard_sq_eq_one_congr e
  rw [natCard_sq_eq_one_dihedral_two_pow,
    QuaternionGroup.natCard_sq_eq_one (pow_ne_zero (k + 2) (by decide))] at h
  have : 1 ≤ 2 ^ (k + 3) := Nat.one_le_pow _ _ (by decide)
  omega

/-- $D_{2^{k+3}}$ and $SD_k$ are non-isomorphic. -/
theorem not_nonempty_mulEquiv_dihedral_semidihedral (k : ℕ) :
    ¬ Nonempty (DihedralGroup (2 ^ (k + 3)) ≃* SemidihedralGroup k) := by
  rintro ⟨e⟩
  have h := natCard_sq_eq_one_congr e
  rw [natCard_sq_eq_one_dihedral_two_pow, natCard_sq_eq_one] at h
  have : 2 ^ (k + 2) < 2 ^ (k + 3) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
  omega

/-- $D_{2^{k+3}}$ and $\mathrm{Mod}_{2, k+1}$ are non-isomorphic. -/
theorem not_nonempty_mulEquiv_dihedral_modular (k : ℕ) :
    ¬ Nonempty (DihedralGroup (2 ^ (k + 3)) ≃* ModularMaximalCyclicGroup 2 (k + 1)) := by
  rintro ⟨e⟩
  exact ModularMaximalCyclicGroup.not_isMaximalClassPGroup_succ Nat.prime_two k
    ((isMaximalClassPGroup_two_dihedralGroup_two_pow (by omega : 2 ≤ k + 3)).of_mulEquiv e)

/-- $Q_{2^{k+2}}$ and $SD_k$ are non-isomorphic. -/
theorem not_nonempty_mulEquiv_quaternion_semidihedral (k : ℕ) :
    ¬ Nonempty (QuaternionGroup (2 ^ (k + 2)) ≃* SemidihedralGroup k) := by
  rintro ⟨e⟩
  have h := natCard_sq_eq_one_congr e
  rw [QuaternionGroup.natCard_sq_eq_one (pow_ne_zero (k + 2) (by decide)), natCard_sq_eq_one] at h
  have : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by decide)
  omega

/-- $Q_{2^{k+2}}$ and $\mathrm{Mod}_{2, k+1}$ are non-isomorphic. -/
theorem not_nonempty_mulEquiv_quaternion_modular (k : ℕ) :
    ¬ Nonempty (QuaternionGroup (2 ^ (k + 2)) ≃* ModularMaximalCyclicGroup 2 (k + 1)) := by
  rintro ⟨e⟩
  exact ModularMaximalCyclicGroup.not_isMaximalClassPGroup_succ Nat.prime_two k
    ((QuaternionGroup.isMaximalClassPGroup_two_pow (by omega : 1 ≤ k + 2)).of_mulEquiv e)

/-- $SD_k$ and $\mathrm{Mod}_{2, k+1}$ are non-isomorphic. -/
theorem not_nonempty_mulEquiv_semidihedral_modular (k : ℕ) :
    ¬ Nonempty (SemidihedralGroup k ≃* ModularMaximalCyclicGroup 2 (k + 1)) := by
  rintro ⟨e⟩
  exact ModularMaximalCyclicGroup.not_isMaximalClassPGroup_succ Nat.prime_two k
    ((isMaximalClassPGroup k).of_mulEquiv e)

/-- `Fin 4`-indexed family enumerating the four non-commutative $2$-groups of order $2^{k+4}$
possessing a cyclic subgroup of index $2$:
`0 ↦ D_{2^{k+3}}`, `1 ↦ Q_{2^{k+2}}`, `2 ↦ SD_k`, `3 ↦ Mod_{2, k+1}`. -/
@[expose] def fourFamily (k : ℕ) : Fin 4 → Type
  | ⟨0, _⟩ => DihedralGroup (2 ^ (k + 3))
  | ⟨1, _⟩ => QuaternionGroup (2 ^ (k + 2))
  | ⟨2, _⟩ => SemidihedralGroup k
  | ⟨3, _⟩ => ModularMaximalCyclicGroup 2 (k + 1)

/-- Canonical `Group` structure on each member of `SemidihedralGroup.fourFamily k`. -/
instance instGroupFourFamily (k : ℕ) : (i : Fin 4) → Group (fourFamily k i)
  | ⟨0, _⟩ => inferInstanceAs (Group (DihedralGroup (2 ^ (k + 3))))
  | ⟨1, _⟩ => inferInstanceAs (Group (QuaternionGroup (2 ^ (k + 2))))
  | ⟨2, _⟩ => inferInstanceAs (Group (SemidihedralGroup k))
  | ⟨3, _⟩ => inferInstanceAs (Group (ModularMaximalCyclicGroup 2 (k + 1)))

/-- Every member of `SemidihedralGroup.fourFamily k` has cardinality $2^{k+4}$. -/
theorem natCard_fourFamily (k : ℕ) : (i : Fin 4) → Nat.card (fourFamily k i) = 2 ^ (k + 4)
  | ⟨0, _⟩ => by
    change Nat.card (DihedralGroup (2 ^ (k + 3))) = 2 ^ (k + 4)
    rw [DihedralGroup.nat_card, ← pow_succ']
  | ⟨1, _⟩ => QuaternionGroup.nat_card_two_pow (k + 2)
  | ⟨2, _⟩ => nat_card k
  | ⟨3, _⟩ => ModularMaximalCyclicGroup.nat_card 2 (k + 1)

/-- Every member of `SemidihedralGroup.fourFamily k` is a non-commutative group. -/
theorem not_isMulCommutative_fourFamily (k : ℕ) :
    (i : Fin 4) → ¬ IsMulCommutative (fourFamily k i)
  | ⟨0, _⟩ =>
    (isMaximalClassPGroup_two_dihedralGroup_two_pow (by omega : 2 ≤ k + 3)).not_isMulCommutative
  | ⟨1, _⟩ =>
    (QuaternionGroup.isMaximalClassPGroup_two_pow (by omega : 1 ≤ k + 2)).not_isMulCommutative
  | ⟨2, _⟩ => not_isMulCommutative k
  | ⟨3, _⟩ => ModularMaximalCyclicGroup.not_isMulCommutative Nat.prime_two (k + 1)

/-- Every member of `SemidihedralGroup.fourFamily k` possesses a cyclic subgroup of index $2$. -/
theorem exists_isCyclic_index_two_fourFamily (k : ℕ) :
    (i : Fin 4) → ∃ H : Subgroup (fourFamily k i), IsCyclic H ∧ H.index = 2
  | ⟨0, _⟩ =>
    (show ∃ H : Subgroup (DihedralGroup (2 ^ (k + 3))), IsCyclic H ∧ H.index = 2 from
      ⟨TauCeti.dihedralRotations (2 ^ (k + 3)), inferInstance,
        TauCeti.index_dihedralRotations (2 ^ (k + 3))⟩)
  | ⟨1, _⟩ =>
    (show ∃ H : Subgroup (QuaternionGroup (2 ^ (k + 2))), IsCyclic H ∧ H.index = 2 from
      ⟨TauCeti.quaternionRotations (2 ^ (k + 2)), inferInstance,
        TauCeti.index_quaternionRotations (2 ^ (k + 2))⟩)
  | ⟨2, _⟩ =>
    (show ∃ H : Subgroup (SemidihedralGroup k), IsCyclic H ∧ H.index = 2 from
      ⟨SplitMetacyclicGroup.baseSubgroup _ _ _ _, inferInstance,
        SplitMetacyclicGroup.index_baseSubgroup _ _ _ _⟩)
  | ⟨3, _⟩ =>
    (show ∃ H : Subgroup (ModularMaximalCyclicGroup 2 (k + 1)), IsCyclic H ∧ H.index = 2 from
      ⟨SplitMetacyclicGroup.baseSubgroup _ _ _ _, inferInstance,
        SplitMetacyclicGroup.index_baseSubgroup _ _ _ _⟩)

/-- **Pairwise non-isomorphism of the four non-commutative $2$-group families**: for every
$k \in \mathbb{N}$ and distinct $i \neq j$ in `Fin 4`, `fourFamily k i` and `fourFamily k j` are
not isomorphic. -/
theorem fourFamily_pairwise_nonisomorphic (k : ℕ) :
    Pairwise fun i j : Fin 4 ↦ ¬ Nonempty (fourFamily k i ≃* fourFamily k j)
  | ⟨0, _⟩, ⟨0, _⟩, hij, _ => hij rfl
  | ⟨0, _⟩, ⟨1, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_dihedral_quaternion k ⟨e⟩
  | ⟨0, _⟩, ⟨2, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_dihedral_semidihedral k ⟨e⟩
  | ⟨0, _⟩, ⟨3, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_dihedral_modular k ⟨e⟩
  | ⟨1, _⟩, ⟨0, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_dihedral_quaternion k ⟨e.symm⟩
  | ⟨1, _⟩, ⟨1, _⟩, hij, _ => hij rfl
  | ⟨1, _⟩, ⟨2, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_quaternion_semidihedral k ⟨e⟩
  | ⟨1, _⟩, ⟨3, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_quaternion_modular k ⟨e⟩
  | ⟨2, _⟩, ⟨0, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_dihedral_semidihedral k ⟨e.symm⟩
  | ⟨2, _⟩, ⟨1, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_quaternion_semidihedral k ⟨e.symm⟩
  | ⟨2, _⟩, ⟨2, _⟩, hij, _ => hij rfl
  | ⟨2, _⟩, ⟨3, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_semidihedral_modular k ⟨e⟩
  | ⟨3, _⟩, ⟨0, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_dihedral_modular k ⟨e.symm⟩
  | ⟨3, _⟩, ⟨1, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_quaternion_modular k ⟨e.symm⟩
  | ⟨3, _⟩, ⟨2, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_semidihedral_modular k ⟨e.symm⟩
  | ⟨3, _⟩, ⟨3, _⟩, hij, _ => hij rfl

end SemidihedralGroup

end
