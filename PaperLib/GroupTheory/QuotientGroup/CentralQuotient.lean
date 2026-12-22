module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.Commutator.Basic
public import TauCeti.GroupTheory.Commutator.Map
public import TauCeti.GroupTheory.Commutator.Product
public import TauCeti.GroupTheory.Commutator.Subgroup

import Mathlib.GroupTheory.Schreier
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Central Quotients, Commutator Pairings, Schur's Theorems, and Capable Groups

This module studies how the central quotient `G ⧸ Subgroup.center G` controls simple commutators,
the derived subgroup `_root_.commutator G`, nilpotent generation, and the inverse problem of
realizing a group as a central quotient `E ⧸ Subgroup.center E`:

1. **Central quotient commutator pairing and class-two bilinearity**:
   Well-defined descent `QuotientGroup.centralCommutator` of `(x, y) ↦ ⁅x, y⁆` across any central
   subgroup `Z ≤ Subgroup.center G`, central supplement reduction `_root_.commutator G = ⁅H, H⁆ ≤ H`
   when `H ⊔ Z = ⊤`, and bimultiplicativity, bundled homomorphism
   `QuotientGroup.centralCommutatorHom`, power identities, and exponent divisibility when
   `_root_.commutator G ≤ Subgroup.center G`.
2. **Schur's central-quotient transfer and finiteness theorem**:
   Annihilation of `_root_.commutator G` by `(Subgroup.center G).index` via transfer, sharp simple
   commutator bound `Nat.card (commutatorSet G) ≤ 1 + ((Subgroup.center G).index - 1) ^ 2`,
   finiteness of `_root_.commutator G` when `G ⧸ Subgroup.center G` is finite, unconditional
   divisibility `Nat.card ↥(_root_.commutator G) ∣ m ^ (m ^ 3 + 1)`, and prime-divisor reflection.
3. **Hall's nilpotent supplement criterion and Baer's capability obstructions**:
   Hall's theorem `H ⊔ _root_.commutator G = ⊤ → H = ⊤` for nilpotent `G`, the capability class
   `Group.IsCapable`, triviality of nilpotent capable groups with cyclic abelianization (hence
   non-capability of nontrivial cyclic groups), capability of the Klein four-group via
   `DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)`, and `Equiv.Perm (Fin 3)` as a sharpness
   witness showing nilpotency cannot be omitted.

## Main declarations

- `QuotientGroup.centralCommutator`, `QuotientGroup.range_centralCommutator`
- `Subgroup.commutator_eq_of_sup_le_center`, `Subgroup.commutator_le_of_sup_le_center`
- `QuotientGroup.centralCommutatorHom`, `QuotientGroup.ker_centralCommutatorHom`,
  `Subgroup.exponent_commutator_dvd_exponent_quotient_center`
- `Subgroup.pow_index_center_eq_one_of_mem_commutator`,
  `Subgroup.exponent_commutator_dvd_index_center`,
  `Subgroup.card_commutatorSet_le_one_add_index_center_sub_one_sq`,
  `Subgroup.card_commutator_dvd_index_center_pow_cube_add_one`,
  `Subgroup.dvd_index_center_of_prime_dvd_card_commutator`
- `Subgroup.eq_top_of_sup_commutator_eq_top`, `Subgroup.sup_commutator_eq_top_iff`
- `Group.IsCapable`, `Group.isCapable_congr`,
  `Group.subsingleton_of_isNilpotent_of_isCapable_of_isCyclic_quotient_commutator`,
  `Group.not_isCapable_of_isCyclic`
- `DihedralGroup.quotientCenterFourMulEquiv`,
  `Group.instIsCapableMultiplicativeZModTwoProd`,
  `Group.not_isCapable_multiplicative_zmod_two`,
  `Group.perm_fin_three_capable_nonNilpotent_witness`

## References

* Pavel Shumyatsky, *Bounded conjugacy classes, commutators, and approximate subgroups*,
  arXiv:2102.11857 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement IsMulCommutative

/-! ### Central quotient commutator pairing and class-two bilinearity -/

namespace QuotientGroup

section CosetInvariance

variable {G : Type*} [Group G] {Z : Subgroup G}

/-- Commutators in `G` are invariant on left cosets of any central subgroup
`Z ≤ Subgroup.center G`. -/
theorem commutatorElement_congr_of_le_center (hZ : Z ≤ Subgroup.center G)
    {x₁ y₁ x₂ y₂ : G} (hx : QuotientGroup.leftRel Z x₁ x₂)
    (hy : QuotientGroup.leftRel Z y₁ y₂) : ⁅x₁, y₁⁆ = ⁅x₂, y₂⁆ := by
  have hx' : x₂ = x₁ * (x₁⁻¹ * x₂) := (mul_inv_cancel_left x₁ x₂).symm
  have hy' : y₂ = y₁ * (y₁⁻¹ * y₂) := (mul_inv_cancel_left y₁ y₂).symm
  rw [hx', hy']
  exact (TauCeti.commutatorElement_mul_mul_of_mem_center
    (hZ (QuotientGroup.leftRel_apply.mp hx))
    (hZ (QuotientGroup.leftRel_apply.mp hy))).symm

end CosetInvariance

section Pairing

variable {G : Type*} [Group G] {Z : Subgroup G}

/-- For any central subgroup `Z ≤ Subgroup.center G`, the commutator `(x, y) ↦ ⁅x, y⁆` descends to
a well-defined map `(G ⧸ Z) × (G ⧸ Z) → G`. -/
def centralCommutator (hZ : Z ≤ Subgroup.center G) : (G ⧸ Z) × (G ⧸ Z) → G :=
  fun p ↦ Quotient.liftOn₂' p.1 p.2 (fun x y ↦ ⁅x, y⁆)
    fun _ _ _ _ hx hy ↦ commutatorElement_congr_of_le_center hZ hx hy

/-- Definitional unfolding of `QuotientGroup.centralCommutator`. -/
theorem centralCommutator_def (hZ : Z ≤ Subgroup.center G) :
    centralCommutator hZ = fun p ↦ Quotient.liftOn₂' p.1 p.2 (fun x y ↦ ⁅x, y⁆)
      fun _ _ _ _ hx hy ↦ commutatorElement_congr_of_le_center hZ hx hy := by
  rfl

/-- Evaluating `QuotientGroup.centralCommutator` on a pair of cosets `((x : G ⧸ Z), (y : G ⧸ Z))`
yields `⁅x, y⁆`. -/
@[simp, grind =]
theorem centralCommutator_mk (hZ : Z ≤ Subgroup.center G) (x y : G) :
    centralCommutator hZ ((x : G ⧸ Z), (y : G ⧸ Z)) = ⁅x, y⁆ := by
  rfl

/-- The central commutator pairing vanishes on the diagonal `(u, u)`. -/
@[simp]
theorem centralCommutator_self (hZ : Z ≤ Subgroup.center G) (u : G ⧸ Z) :
    centralCommutator hZ (u, u) = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
  exact commutatorElement_self x

/-- The central commutator pairing vanishes when its left argument is `1`. -/
@[simp]
theorem centralCommutator_one_left [Z.Normal] (hZ : Z ≤ Subgroup.center G) (v : G ⧸ Z) :
    centralCommutator hZ (1, v) = 1 := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective v
  exact commutatorElement_one_left y

/-- The central commutator pairing vanishes when its right argument is `1`. -/
@[simp]
theorem centralCommutator_one_right [Z.Normal] (hZ : Z ≤ Subgroup.center G) (u : G ⧸ Z) :
    centralCommutator hZ (u, 1) = 1 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
  exact commutatorElement_one_right x

/-- Swapping the arguments of `centralCommutator` inverts the output. -/
theorem centralCommutator_swap (hZ : Z ≤ Subgroup.center G) (u v : G ⧸ Z) :
    centralCommutator hZ (v, u) = (centralCommutator hZ (u, v))⁻¹ := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective v
  exact (commutatorElement_inv x y).symm

/-- Every value of `centralCommutator` lies in the derived subgroup `_root_.commutator G`. -/
theorem centralCommutator_mem_commutator (hZ : Z ≤ Subgroup.center G)
    (p : (G ⧸ Z) × (G ⧸ Z)) : centralCommutator hZ p ∈ _root_.commutator G := by
  obtain ⟨u, v⟩ := p
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective v
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)

/-- The image of `centralCommutator` equals the set `commutatorSet G` of simple commutators. -/
@[simp]
theorem range_centralCommutator (hZ : Z ≤ Subgroup.center G) :
    Set.range (centralCommutator hZ) = commutatorSet G := by
  ext c
  constructor
  · rintro ⟨⟨u, v⟩, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective v
    exact ⟨x, y, rfl⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨((x : G ⧸ Z), (y : G ⧸ Z)), rfl⟩

end Pairing

end QuotientGroup

namespace Subgroup

section CentralSupplement

variable {G : Type*} [Group G]

/-- If `Z ≤ Subgroup.center G` and `H ⊔ Z = ⊤`, then the derived subgroup of `G` equals `⁅H, H⁆`. -/
theorem commutator_eq_of_sup_le_center {H Z : Subgroup G} (hZ : Z ≤ center G)
    (hHZ : H ⊔ Z = ⊤) : _root_.commutator G = ⁅H, H⁆ := by
  have : Z.Normal := normal_of_le_center hZ
  let π := QuotientGroup.mk' Z
  have hdecomp : ∀ g : G, ∃ h ∈ H, ∃ z ∈ Z, g = h * z := fun g ↦ by
    have hg : g ∈ (H.map π).comap π := by
      rw [comap_map_eq, QuotientGroup.ker_mk', hHZ]
      exact mem_top g
    obtain ⟨h, hh, hπ⟩ := hg
    refine ⟨h, hh, h⁻¹ * g, ?_, (mul_inv_cancel_left h g).symm⟩
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_mul_eq_one]
    exact hπ
  refine le_antisymm ?_ (commutator_mono le_top le_top)
  rw [_root_.commutator_def, commutator_le]
  intro x _ y _
  obtain ⟨h₁, hh₁, z₁, hz₁, rfl⟩ := hdecomp x
  obtain ⟨h₂, hh₂, z₂, hz₂, rfl⟩ := hdecomp y
  rw [TauCeti.commutatorElement_mul_mul_of_mem_center (hZ hz₁) (hZ hz₂)]
  exact commutator_mem_commutator hh₁ hh₂

/-- If `Z ≤ Subgroup.center G` and `H ⊔ Z = ⊤`, then `_root_.commutator G ≤ H`. -/
theorem commutator_le_of_sup_le_center {H Z : Subgroup G} (hZ : Z ≤ center G)
    (hHZ : H ⊔ Z = ⊤) : _root_.commutator G ≤ H := by
  rw [commutator_eq_of_sup_le_center hZ hHZ, commutator_le]
  intro a ha b hb
  rw [commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)

end CentralSupplement

end Subgroup

namespace QuotientGroup

section ClassTwo

variable {G : Type*} [Group G]

/-- When `_root_.commutator G ≤ Subgroup.center G`, `centralCommutator` is multiplicative in its
first argument. -/
theorem centralCommutator_mul_left (hG : _root_.commutator G ≤ Subgroup.center G)
    (u₁ u₂ v : G ⧸ Subgroup.center G) :
    centralCommutator le_rfl (u₁ * u₂, v) =
      centralCommutator le_rfl (u₁, v) * centralCommutator le_rfl (u₂, v) := by
  obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective u₁
  obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective u₂
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective v
  rw [← QuotientGroup.mk_mul, centralCommutator_mk, centralCommutator_mk, centralCommutator_mk,
    commutatorElement_mul_left_eq_conj_mul]
  have hc₂ : ⁅x₂, y⁆ ∈ Subgroup.center G :=
    hG (Subgroup.commutator_mem_commutator (Subgroup.mem_top x₂) (Subgroup.mem_top y))
  have hc₁ : ⁅x₁, y⁆ ∈ Subgroup.center G :=
    hG (Subgroup.commutator_mem_commutator (Subgroup.mem_top x₁) (Subgroup.mem_top y))
  rw [(Subgroup.mem_center_iff.mp hc₂ x₁), mul_inv_cancel_right, Subgroup.mem_center_iff.mp hc₁]

/-- When `_root_.commutator G ≤ Subgroup.center G`, `centralCommutator` is multiplicative in its
second argument. -/
theorem centralCommutator_mul_right (hG : _root_.commutator G ≤ Subgroup.center G)
    (u v₁ v₂ : G ⧸ Subgroup.center G) :
    centralCommutator le_rfl (u, v₁ * v₂) =
      centralCommutator le_rfl (u, v₁) * centralCommutator le_rfl (u, v₂) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨y₁, rfl⟩ := QuotientGroup.mk_surjective v₁
  obtain ⟨y₂, rfl⟩ := QuotientGroup.mk_surjective v₂
  rw [← QuotientGroup.mk_mul, centralCommutator_mk, centralCommutator_mk, centralCommutator_mk,
    commutatorElement_mul_right_eq_mul_conj]
  have hc₂ : ⁅x, y₂⁆ ∈ Subgroup.center G :=
    hG (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y₂))
  rw [mul_assoc ⁅x, y₁⁆ y₁ ⁅x, y₂⁆, Subgroup.mem_center_iff.mp hc₂ y₁, ← mul_assoc,
    mul_assoc, mul_inv_cancel, mul_one]

/-- When `_root_.commutator G ≤ Subgroup.center G`, the central commutator pairing bundles into a
group homomorphism `(G ⧸ Subgroup.center G) →* (G ⧸ Subgroup.center G) →* ↥(Subgroup.center G)`. -/
def centralCommutatorHom (hG : _root_.commutator G ≤ Subgroup.center G) :
    (G ⧸ Subgroup.center G) →* (G ⧸ Subgroup.center G) →* ↥(Subgroup.center G) where
  toFun u :=
    { toFun := fun v ↦
        ⟨centralCommutator le_rfl (u, v), hG (centralCommutator_mem_commutator le_rfl (u, v))⟩
      map_one' := Subtype.ext (centralCommutator_one_right le_rfl u)
      map_mul' := fun v₁ v₂ ↦ Subtype.ext (centralCommutator_mul_right hG u v₁ v₂) }
  map_one' := MonoidHom.ext fun v ↦ Subtype.ext (centralCommutator_one_left le_rfl v)
  map_mul' u₁ u₂ := MonoidHom.ext fun v ↦ Subtype.ext (centralCommutator_mul_left hG u₁ u₂ v)

/-- Definitional unfolding of `QuotientGroup.centralCommutatorHom`. -/
theorem centralCommutatorHom_def (hG : _root_.commutator G ≤ Subgroup.center G) :
    centralCommutatorHom hG =
      { toFun := fun u ↦
          { toFun := fun v ↦ ⟨centralCommutator le_rfl (u, v),
              hG (centralCommutator_mem_commutator le_rfl (u, v))⟩
            map_one' := Subtype.ext (centralCommutator_one_right le_rfl u)
            map_mul' := fun v₁ v₂ ↦ Subtype.ext (centralCommutator_mul_right hG u v₁ v₂) }
        map_one' := MonoidHom.ext fun v ↦ Subtype.ext (centralCommutator_one_left le_rfl v)
        map_mul' := fun u₁ u₂ ↦
          MonoidHom.ext fun v ↦ Subtype.ext (centralCommutator_mul_left hG u₁ u₂ v) } := by
  rfl

/-- Evaluating `QuotientGroup.centralCommutatorHom hG` on cosets of `x` and `y` yields `⁅x, y⁆`
in `Subgroup.center G`. -/
@[simp, grind =]
theorem centralCommutatorHom_apply_mk (hG : _root_.commutator G ≤ Subgroup.center G) (x y : G) :
    centralCommutatorHom hG (x : G ⧸ Subgroup.center G) (y : G ⧸ Subgroup.center G) =
      ⟨⁅x, y⁆,
        hG (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))⟩ := by
  rfl

/-- The underlying element of `QuotientGroup.centralCommutatorHom hG` on cosets of `x` and `y` is
`⁅x, y⁆`. -/
theorem coe_centralCommutatorHom_apply_mk (hG : _root_.commutator G ≤ Subgroup.center G)
    (x y : G) :
    (centralCommutatorHom hG (x : G ⧸ Subgroup.center G) (y : G ⧸ Subgroup.center G) : G) =
      ⁅x, y⁆ := by
  rfl

/-- The curried bilinear commutator homomorphism `centralCommutatorHom` has trivial kernel. -/
@[simp]
theorem ker_centralCommutatorHom (hG : _root_.commutator G ≤ Subgroup.center G) :
    (centralCommutatorHom hG).ker = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
  intro y
  have hxy : ⁅x, y⁆ = 1 := by
    have h := congrArg Subtype.val (DFunLike.congr_fun hu (y : G ⧸ Subgroup.center G))
    simpa [coe_centralCommutatorHom_apply_mk] using h
  exact (commutatorElement_eq_one_iff_mul_comm.mp hxy).symm

/-- The curried bilinear commutator homomorphism `centralCommutatorHom` is injective. -/
theorem centralCommutatorHom_injective (hG : _root_.commutator G ≤ Subgroup.center G) :
    Function.Injective (centralCommutatorHom hG) :=
  (MonoidHom.ker_eq_bot_iff (centralCommutatorHom hG)).mp (ker_centralCommutatorHom hG)

end ClassTwo

end QuotientGroup

namespace Subgroup

section ClassTwoIdentities

variable {G : Type*} [Group G]

/-- When `_root_.commutator G ≤ Subgroup.center G`, `⁅g ^ n, h⁆ = ⁅g, h⁆ ^ n` for all `n : ℕ`. -/
theorem commutatorElement_pow_left_of_commutator_le_center
    (hG : _root_.commutator G ≤ center G) (g h : G) (n : ℕ) :
    ⁅g ^ n, h⁆ = ⁅g, h⁆ ^ n := by
  have hval := congrArg Subtype.val <| DFunLike.congr_fun
    (map_pow (QuotientGroup.centralCommutatorHom hG) (g : G ⧸ center G) n)
    (h : G ⧸ center G)
  simpa [← QuotientGroup.mk_pow] using hval

/-- When `_root_.commutator G ≤ Subgroup.center G`, `⁅g, h ^ n⁆ = ⁅g, h⁆ ^ n` for all `n : ℕ`. -/
theorem commutatorElement_pow_right_of_commutator_le_center
    (hG : _root_.commutator G ≤ center G) (g h : G) (n : ℕ) :
    ⁅g, h ^ n⁆ = ⁅g, h⁆ ^ n := by
  have hval := congrArg Subtype.val <|
    map_pow (QuotientGroup.centralCommutatorHom hG (g : G ⧸ center G)) (h : G ⧸ center G) n
  simpa [← QuotientGroup.mk_pow] using hval

/-- When `_root_.commutator G ≤ Subgroup.center G`, `⁅g ^ n, h⁆ = ⁅g, h⁆ ^ n` for all `n : ℤ`. -/
theorem commutatorElement_zpow_left_of_commutator_le_center
    (hG : _root_.commutator G ≤ center G) (g h : G) (n : ℤ) :
    ⁅g ^ n, h⁆ = ⁅g, h⁆ ^ n := by
  have hval := congrArg Subtype.val <| DFunLike.congr_fun
    (map_zpow (QuotientGroup.centralCommutatorHom hG) (g : G ⧸ center G) n)
    (h : G ⧸ center G)
  simpa [← QuotientGroup.mk_zpow] using hval

/-- When `_root_.commutator G ≤ Subgroup.center G`, `⁅g, h ^ n⁆ = ⁅g, h⁆ ^ n` for all `n : ℤ`. -/
theorem commutatorElement_zpow_right_of_commutator_le_center
    (hG : _root_.commutator G ≤ center G) (g h : G) (n : ℤ) :
    ⁅g, h ^ n⁆ = ⁅g, h⁆ ^ n := by
  have hval := congrArg Subtype.val <|
    map_zpow (QuotientGroup.centralCommutatorHom hG (g : G ⧸ center G)) (h : G ⧸ center G) n
  simpa [← QuotientGroup.mk_zpow] using hval

/-- When `_root_.commutator G ≤ Subgroup.center G`, the exponent of `_root_.commutator G` divides
the exponent of `G ⧸ Subgroup.center G`. -/
theorem exponent_commutator_dvd_exponent_quotient_center
    (hG : _root_.commutator G ≤ center G) :
    Monoid.exponent ↥(_root_.commutator G) ∣ Monoid.exponent (G ⧸ center G) := by
  set e := Monoid.exponent (G ⧸ center G)
  let K : Subgroup G :=
    { carrier := {z : G | z ∈ center G ∧ z ^ e = 1}
      one_mem' := ⟨one_mem _, one_pow e⟩
      mul_mem' := fun {x y} hx hy ↦ ⟨mul_mem hx.1 hy.1, by
        have hxy : Commute x y := (mem_center_iff.mp hy.1 x)
        rw [hxy.mul_pow, hx.2, hy.2, mul_one]⟩
      inv_mem' := fun {x} hx ↦ ⟨inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have hcomm_le : _root_.commutator G ≤ K := by
    rw [_root_.commutator_def, commutator_le]
    intro g _ h _
    refine ⟨hG (commutator_mem_commutator (mem_top g) (mem_top h)), ?_⟩
    have hge : g ^ e ∈ center G := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      exact Monoid.pow_exponent_eq_one (g : G ⧸ center G)
    rw [← commutatorElement_pow_left_of_commutator_le_center hG,
      commutatorElement_eq_one_iff_mul_comm, mem_center_iff.mp hge h]
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  exact fun ⟨w, hw⟩ ↦ Subtype.ext (hcomm_le hw).2

end ClassTwoIdentities

/-! ### Schur's central-quotient transfer and finiteness theorem -/

section Schur

variable {G : Type*} [Group G]

/-- If `Subgroup.center G` has finite index `m`, then `x ^ m = 1` for every element `x` of the
derived subgroup `_root_.commutator G`. -/
theorem pow_index_center_eq_one_of_mem_commutator [(center G).FiniteIndex] {x : G}
    (hx : x ∈ _root_.commutator G) : x ^ (center G).index = 1 := by
  have hker : _root_.commutator G ≤ (MonoidHom.transferCenterPow G).ker := by
    rw [_root_.commutator_def, commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  exact congrArg Subtype.val (hker hx)

/-- Unconditionally on any group `G`, the exponent of `_root_.commutator G` divides
`(Subgroup.center G).index` in `ℕ`. -/
theorem exponent_commutator_dvd_index_center :
    Monoid.exponent ↥(_root_.commutator G) ∣ (center G).index := by
  by_cases h0 : (center G).index = 0
  · rw [h0]
    exact dvd_zero _
  · have : (center G).FiniteIndex := ⟨h0⟩
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    exact fun x ↦ Subtype.ext (pow_index_center_eq_one_of_mem_commutator x.property)

/-- If the central quotient `G ⧸ Subgroup.center G` is finite, then the set of simple commutators
`commutatorSet G` is finite. -/
instance instFiniteCommutatorSetOfFiniteQuotientCenter [Finite (G ⧸ center G)] :
    Finite (commutatorSet G) := by
  rw [← QuotientGroup.range_centralCommutator (le_refl (center G))]
  exact Set.finite_range _

/-- Sharp simple-commutator cardinality bound: if `Subgroup.center G` has finite index `m`, then
`Nat.card (commutatorSet G) ≤ 1 + (m - 1) ^ 2`. -/
theorem card_commutatorSet_le_one_add_index_center_sub_one_sq [(center G).FiniteIndex] :
    Nat.card (commutatorSet G) ≤ 1 + ((center G).index - 1) ^ 2 := by
  classical
  let _ : Fintype (G ⧸ center G) := (center G).fintypeQuotientOfFiniteIndex
  let S : Finset (G ⧸ center G) := Finset.univ.erase 1
  let I : Finset G := (S ×ˢ S).image (QuotientGroup.centralCommutator (le_refl (center G)))
  let T : Finset G := insert 1 I
  have hsub : commutatorSet G ⊆ (T : Set G) := by
    rw [← QuotientGroup.range_centralCommutator (le_refl (center G))]
    rintro _ ⟨⟨u, v⟩, rfl⟩
    simp only [T, I, Finset.coe_insert, Finset.coe_image, Finset.coe_product, S,
      Set.mem_insert_iff, Set.mem_image, Prod.exists]
    by_cases hu : u = 1
    · exact Or.inl (hu ▸ QuotientGroup.centralCommutator_one_left le_rfl v)
    · by_cases hv : v = 1
      · exact Or.inl (hv ▸ QuotientGroup.centralCommutator_one_right le_rfl u)
      · exact Or.inr ⟨u, v,
          ⟨Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩,
           Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩⟩, rfl⟩
  have hcardS : S.card = (center G).index - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← index_eq_card]
  calc
    Nat.card (commutatorSet G) ≤ Nat.card (T : Set G) :=
      Nat.card_mono T.finite_toSet hsub
    _ = T.card := (Nat.card_coe_set_eq _).trans (Set.ncard_coe_finset T)
    _ ≤ I.card + 1 := Finset.card_insert_le (1 : G) I
    _ = 1 + I.card := Nat.add_comm _ 1
    _ ≤ 1 + (S ×ˢ S).card := Nat.add_le_add_left Finset.card_image_le 1
    _ = 1 + ((center G).index - 1) ^ 2 := by
      rw [Finset.card_product, hcardS, sq]

/-- If `Subgroup.center G` has finite index `m`, then `Nat.card (commutatorSet G) ≤ m ^ 2`. -/
theorem card_commutatorSet_le_index_center_sq [(center G).FiniteIndex] :
    Nat.card (commutatorSet G) ≤ (center G).index ^ 2 := by
  have hm : 1 ≤ (center G).index := Nat.pos_of_ne_zero FiniteIndex.index_ne_zero
  refine card_commutatorSet_le_one_add_index_center_sub_one_sq.trans ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  rw [hk, Nat.add_sub_cancel_left]
  calc
    1 + k ^ 2 ≤ 1 + 2 * k + k ^ 2 := by omega
    _ = (1 + k) ^ 2 := by ring

/-- **Schur's Theorem**: if the central quotient `G ⧸ Subgroup.center G` is finite, then the
derived subgroup `_root_.commutator G` is finite. -/
instance instFiniteCommutatorOfFiniteQuotientCenter [Finite (G ⧸ center G)] :
    Finite ↥(_root_.commutator G) :=
  inferInstance

/-- **Schur's Central-Quotient Divisibility Bound**: unconditionally for any group `G`,
`Nat.card ↥(_root_.commutator G)` divides `m ^ (m ^ 3 + 1)` for `m = (Subgroup.center G).index`. -/
theorem card_commutator_dvd_index_center_pow_cube_add_one :
    Nat.card ↥(_root_.commutator G) ∣
      (center G).index ^ ((center G).index ^ 3 + 1) := by
  by_cases hm : (center G).index = 0
  · simp [hm]
  · have : (center G).FiniteIndex := ⟨hm⟩
    have : Finite (G ⧸ center G) :=
      @Fintype.finite _ (center G).fintypeQuotientOfFiniteIndex
    refine (card_commutator_dvd_index_center_pow G).trans (Nat.pow_dvd_pow (center G).index ?_)
    have hle : (center G).index * Nat.card (commutatorSet G) ≤
        (center G).index * (center G).index ^ 2 :=
      Nat.mul_le_mul_left _ card_commutatorSet_le_index_center_sq
    have hcube : (center G).index * (center G).index ^ 2 = (center G).index ^ 3 := by ring
    exact Nat.add_le_add_right (hcube ▸ hle) 1

/-- **Schur's Prime Divisor Theorem**: unconditionally for any group `G`, every prime dividing
`Nat.card ↥(_root_.commutator G)` divides `(Subgroup.center G).index` (and in particular divides
the order of `G ⧸ Subgroup.center G` whenever `G ⧸ Subgroup.center G` is finite). -/
theorem dvd_index_center_of_prime_dvd_card_commutator {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ Nat.card ↥(_root_.commutator G)) :
    p ∣ (center G).index :=
  hp.dvd_of_dvd_pow (hdvd.trans card_commutator_dvd_index_center_pow_cube_add_one)

end Schur

/-! ### Hall's nilpotent commutator-supplement criterion -/

section HallNilpotent

variable {G : Type*} [Group G]

/-- If `H ≤ G` satisfies `H ⊔ _root_.commutator G = ⊤`, then
`H ⊔ (⊤ : Subgroup G).lowerCentralSeries k = ⊤` for every `k : ℕ`. -/
theorem sup_lowerCentralSeries_eq_top_of_sup_commutator_eq_top {H : Subgroup G}
    (hH : H ⊔ _root_.commutator G = ⊤) (k : ℕ) :
    H ⊔ (⊤ : Subgroup G).lowerCentralSeries k = ⊤ := by
  induction k with
  | zero => rw [lowerCentralSeries_zero, sup_top_eq]
  | succ k ih =>
    let N := (⊤ : Subgroup G).lowerCentralSeries (k + 1)
    let π := QuotientGroup.mk' N
    have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective N
    have hZ : ((⊤ : Subgroup G).lowerCentralSeries k).map π ≤ center (G ⧸ N) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_center_iff]
      intro v
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective v
      exact (QuotientGroup.commute_mk_iff.mpr
        (commutator_mem_commutator hx (mem_top y))).symm.eq
    have hsupQ : H.map π ⊔ ((⊤ : Subgroup G).lowerCentralSeries k).map π = ⊤ := by
      rw [← map_sup, ih, map_top_of_surjective π hsurj]
    have hcommQ : _root_.commutator (G ⧸ N) ≤ H.map π :=
      commutator_le_of_sup_le_center hZ hsupQ
    have hcommG : _root_.commutator G ≤ H ⊔ N := by
      rw [_root_.commutator_def, commutator_le]
      intro a _ b _
      have hmem : π ⁅a, b⁆ ∈ H.map π := by
        rw [map_commutatorElement]
        exact hcommQ (commutator_mem_commutator (mem_top (π a)) (mem_top (π b)))
      have hker : N = π.ker := (QuotientGroup.ker_mk' N).symm
      rw [hker, ← comap_map_eq]
      exact hmem
    exact top_unique <| by
      calc
        ⊤ = H ⊔ _root_.commutator G := hH.symm
        _ ≤ H ⊔ N := sup_le le_sup_left hcommG

/-- **Hall's Nilpotent Commutator-Supplement Criterion**: in a nilpotent group `G`, any subgroup
`H ≤ G` satisfying `H ⊔ _root_.commutator G = ⊤` equals `⊤`. -/
theorem eq_top_of_sup_commutator_eq_top [Group.IsNilpotent G] {H : Subgroup G}
    (hH : H ⊔ _root_.commutator G = ⊤) : H = ⊤ := by
  have hc := sup_lowerCentralSeries_eq_top_of_sup_commutator_eq_top hH (Group.nilpotencyClass G)
  rwa [lowerCentralSeries_nilpotencyClass, sup_bot_eq] at hc

/-- In a nilpotent group `G`, `H ⊔ _root_.commutator G = ⊤` if and only if `H = ⊤`. -/
theorem sup_commutator_eq_top_iff [Group.IsNilpotent G] {H : Subgroup G} :
    H ⊔ _root_.commutator G = ⊤ ↔ H = ⊤ := by
  constructor
  · exact eq_top_of_sup_commutator_eq_top
  · rintro rfl
    exact top_sup_eq _

end HallNilpotent

end Subgroup

/-! ### Capable groups and Baer's capability obstructions -/

namespace Group

universe u

/-- A group `G : Type u` is *capable* if there exists a group `E : Type u` together with a group
isomorphism `E ⧸ Subgroup.center E ≃* G`. -/
class IsCapable (G : Type u) [Group G] : Prop where
  /-- Existence of a central extension in `Type u` realizing `G` as its central quotient. -/
  exists_quotient_center_mulEquiv :
    ∃ (E : Type u) (_ : Group E), Nonempty (E ⧸ Subgroup.center E ≃* G)

/-- Unfolded characterization of `Group.IsCapable G`. -/
theorem isCapable_iff (G : Type u) [Group G] :
    IsCapable G ↔ ∃ (E : Type u) (_ : Group E), Nonempty (E ⧸ Subgroup.center E ≃* G) :=
  ⟨fun h ↦ h.exists_quotient_center_mulEquiv, fun h ↦ ⟨h⟩⟩

/-- Capability is transported along group isomorphisms within the same universe. -/
theorem IsCapable.of_mulEquiv {G H : Type u} [Group G] [Group H] [IsCapable G]
    (e : G ≃* H) : IsCapable H := by
  obtain ⟨E, instE, ⟨eE⟩⟩ := IsCapable.exists_quotient_center_mulEquiv (G := G)
  exact ⟨⟨E, instE, ⟨eE.trans e⟩⟩⟩

/-- Isomorphic groups in the same universe are simultaneously capable or non-capable. -/
theorem isCapable_congr {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    IsCapable G ↔ IsCapable H :=
  ⟨fun h ↦ @IsCapable.of_mulEquiv G H _ _ h e,
   fun h ↦ @IsCapable.of_mulEquiv H G _ _ h e.symm⟩

/-- Every group with trivial center is capable (realized by `G ⧸ Subgroup.center G ≃* G`). -/
theorem IsCapable.of_center_eq_bot {G : Type u} [Group G] (hZ : Subgroup.center G = ⊥) :
    IsCapable G := by
  refine ⟨⟨G, inferInstance, ?_⟩⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot⟩

/-- Every trivial (`Subsingleton`) group is capable. -/
theorem IsCapable.of_subsingleton {G : Type u} [Group G] [Subsingleton G] : IsCapable G :=
  IsCapable.of_center_eq_bot (Subsingleton.elim _ _)

/-- Instance registering capability of every `Subsingleton` group. -/
instance instIsCapableOfSubsingleton {G : Type u} [Group G] [Subsingleton G] : IsCapable G :=
  IsCapable.of_subsingleton

/-- The direct product of two capable groups in the same universe is capable. -/
theorem IsCapable.prod {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    [IsCapable G₁] [IsCapable G₂] : IsCapable (G₁ × G₂) := by
  obtain ⟨E₁, _, ⟨e₁⟩⟩ := IsCapable.exists_quotient_center_mulEquiv (G := G₁)
  obtain ⟨E₂, _, ⟨e₂⟩⟩ := IsCapable.exists_quotient_center_mulEquiv (G := G₂)
  refine ⟨⟨E₁ × E₂, inferInstance, ?_⟩⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq Subgroup.center_prod).trans <|
    (QuotientGroup.prodMulEquiv (Subgroup.center E₁) (Subgroup.center E₂)).trans
      (MulEquiv.prodCongr e₁ e₂)⟩

/-- Instance registering capability of direct products of capable groups. -/
instance instIsCapableProd {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    [IsCapable G₁] [IsCapable G₂] : IsCapable (G₁ × G₂) :=
  IsCapable.prod

/-- **Nilpotent Cyclic-Abelianization Non-Capability Theorem**: if `G` is a nilpotent capable
group whose abelianization `G ⧸ _root_.commutator G` is cyclic, then `G` is trivial. -/
theorem subsingleton_of_isNilpotent_of_isCapable_of_isCyclic_quotient_commutator
    {G : Type u} [Group G] [IsNilpotent G] [IsCapable G]
    [IsCyclic (G ⧸ _root_.commutator G)] : Subsingleton G := by
  obtain ⟨E, _, ⟨e⟩⟩ := IsCapable.exists_quotient_center_mulEquiv (G := G)
  have : IsNilpotent (E ⧸ Subgroup.center E) := nilpotent_of_mulEquiv e.symm
  have : IsNilpotent E := Subgroup.isNilpotent_of_ker_le_center
    (QuotientGroup.mk' (Subgroup.center E)) (by rw [QuotientGroup.ker_mk'])
  let π : E →* G ⧸ _root_.commutator G :=
    (QuotientGroup.mk' (_root_.commutator G)).comp
      (e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center E)))
  have hπ_surj : Function.Surjective π :=
    (QuotientGroup.mk'_surjective _).comp
      (e.surjective.comp (QuotientGroup.mk'_surjective _))
  obtain ⟨q₀, hq₀⟩ := IsCyclic.exists_generator (α := G ⧸ _root_.commutator G)
  obtain ⟨a, rfl⟩ := hπ_surj q₀
  let H : Subgroup E := Subgroup.zpowers a ⊔ Subgroup.center E
  have hker_le : π.ker ≤ H ⊔ _root_.commutator E := by
    intro x hx
    have hex : e (x : E ⧸ Subgroup.center E) ∈ _root_.commutator G := by
      rwa [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff] at hx
    have hmap : (_root_.commutator E).map (e.toMonoidHom.comp
        (QuotientGroup.mk' (Subgroup.center E))) = _root_.commutator G := by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective _ (e.surjective.comp (QuotientGroup.mk'_surjective _))]
    rw [← hmap] at hex
    obtain ⟨c, hc, hcx⟩ := hex
    have hdiff : c⁻¹ * x ∈ Subgroup.center E := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        inv_mul_eq_one]
      exact e.injective hcx
    have hdecomp : x = c * (c⁻¹ * x) := (mul_inv_cancel_left c x).symm
    rw [hdecomp]
    exact mul_mem (Subgroup.mem_sup_right hc)
      (Subgroup.mem_sup_left (Subgroup.mem_sup_right hdiff))
  have hH_sup : H ⊔ _root_.commutator E = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hq₀ (π y))
    have hmem : (a ^ k)⁻¹ * y ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hk, inv_mul_cancel]
    have hdecomp : y = a ^ k * ((a ^ k)⁻¹ * y) := (mul_inv_cancel_left (a ^ k) y).symm
    rw [hdecomp]
    exact mul_mem (Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers a k)))
      (hker_le hmem)
  have hH_top : H = ⊤ := Subgroup.eq_top_of_sup_commutator_eq_top hH_sup
  have ha_cent : H ≤ Subgroup.centralizer ({a} : Set E) := by
    refine sup_le ?_ ?_
    · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
    · intro z hz
      rw [Subgroup.mem_centralizer_iff]
      intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact Subgroup.mem_center_iff.mp hz a
  have haZ : a ∈ Subgroup.center E := by
    rw [Subgroup.mem_center_iff]
    intro x
    have hx : x ∈ Subgroup.centralizer ({a} : Set E) := ha_cent (hH_top ▸ Subgroup.mem_top x)
    exact (Subgroup.mem_centralizer_iff.mp hx a rfl).symm
  have hZ_top : Subgroup.center E = ⊤ := by
    rw [← hH_top]
    exact le_antisymm le_sup_right (sup_le (Subgroup.zpowers_le.mpr haZ) le_rfl)
  have : Subsingleton (E ⧸ Subgroup.center E) := QuotientGroup.subsingleton_iff.mpr hZ_top
  exact e.symm.injective.subsingleton

/-- No nontrivial cyclic group is capable. -/
theorem not_isCapable_of_isCyclic {G : Type u} [Group G] [IsCyclic G] [Nontrivial G] :
    ¬ IsCapable G := by
  intro hcap
  have hcomm : IsMulCommutative G := IsCyclic.isMulCommutative
  have hZ : Subgroup.center G = ⊤ := Subgroup.center_eq_top
  have hnilp : IsNilpotent G := ⟨1, by rw [Subgroup.upperCentralSeries_one, hZ]⟩
  have hcyc : IsCyclic (G ⧸ _root_.commutator G) :=
    isCyclic_of_surjective (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)
  have : Subsingleton G :=
    subsingleton_of_isNilpotent_of_isCapable_of_isCyclic_quotient_commutator (G := G)
  exact not_subsingleton G this

end Group

/-! ### Capability and sharpness witnesses (`C₂ × C₂`, `C₂`, and `S₃`) -/

namespace DihedralGroup

/-- Explicit surjective homomorphism `DihedralGroup 4 →* Multiplicative (ZMod 2 × ZMod 2)` whose
kernel is `Subgroup.center (DihedralGroup 4)`. -/
def toKleinFourHom : DihedralGroup 4 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun
    | r i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i, 0)
    | sr i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i, 1)
  map_one' := rfl
  map_mul' := by decide

/-- Function-level unfolding of `DihedralGroup.toKleinFourHom`. -/
theorem toKleinFourHom_def :
    (toKleinFourHom : DihedralGroup 4 → Multiplicative (ZMod 2 × ZMod 2)) = fun
      | r i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i, 0)
      | sr i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i, 1) := by
  rfl

/-- Evaluating `DihedralGroup.toKleinFourHom` on a rotation `r i`. -/
@[simp, grind =]
theorem toKleinFourHom_r (i : ZMod 4) :
    toKleinFourHom (r i) =
      Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i, 0) := by
  rfl

/-- Evaluating `DihedralGroup.toKleinFourHom` on a reflection `sr i`. -/
@[simp, grind =]
theorem toKleinFourHom_sr (i : ZMod 4) :
    toKleinFourHom (sr i) =
      Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i, 1) := by
  rfl

/-- `DihedralGroup.toKleinFourHom` is surjective onto `Multiplicative (ZMod 2 × ZMod 2)`. -/
theorem surjective_toKleinFourHom : Function.Surjective toKleinFourHom := by
  intro y
  obtain ⟨⟨a, b⟩, rfl⟩ : ∃ p : ZMod 2 × ZMod 2, Multiplicative.ofAdd p = y :=
    ⟨Multiplicative.toAdd y, rfl⟩
  fin_cases a <;> fin_cases b
  · exact ⟨r 0, rfl⟩
  · exact ⟨sr 0, rfl⟩
  · exact ⟨r 1, rfl⟩
  · exact ⟨sr 1, rfl⟩

/-- The center of `DihedralGroup 4` is the kernel of `DihedralGroup.toKleinFourHom`. -/
theorem center_four_eq_ker_toKleinFourHom :
    Subgroup.center (DihedralGroup 4) = toKleinFourHom.ker := by
  ext g
  rw [Subgroup.mem_center_iff, MonoidHom.mem_ker]
  revert g
  decide

/-- Explicit central-quotient isomorphism
`DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4) ≃* Multiplicative (ZMod 2 × ZMod 2)`. -/
noncomputable def quotientCenterFourMulEquiv :
    DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4) ≃*
      Multiplicative (ZMod 2 × ZMod 2) :=
  (QuotientGroup.quotientMulEquivOfEq center_four_eq_ker_toKleinFourHom).trans
    (QuotientGroup.quotientKerEquivOfSurjective toKleinFourHom surjective_toKleinFourHom)

/-- Definitional unfolding of `DihedralGroup.quotientCenterFourMulEquiv`. -/
theorem quotientCenterFourMulEquiv_def :
    quotientCenterFourMulEquiv =
      (QuotientGroup.quotientMulEquivOfEq center_four_eq_ker_toKleinFourHom).trans
        (QuotientGroup.quotientKerEquivOfSurjective toKleinFourHom
          surjective_toKleinFourHom) := by
  rfl

/-- Evaluating `DihedralGroup.quotientCenterFourMulEquiv` on the coset of a rotation `r i`. -/
@[simp, grind =]
theorem quotientCenterFourMulEquiv_mk_r (i : ZMod 4) :
    quotientCenterFourMulEquiv
        ((r i : DihedralGroup 4) : DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) =
      Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i, 0) := by
  rfl

/-- Evaluating `DihedralGroup.quotientCenterFourMulEquiv` on the coset of a reflection `sr i`. -/
@[simp, grind =]
theorem quotientCenterFourMulEquiv_mk_sr (i : ZMod 4) :
    quotientCenterFourMulEquiv
        ((sr i : DihedralGroup 4) : DihedralGroup 4 ⧸ Subgroup.center (DihedralGroup 4)) =
      Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i, 1) := by
  rfl

end DihedralGroup

namespace Group

/-- Positive nontrivial abelian witness: the Klein four-group `Multiplicative (ZMod 2 × ZMod 2)`
is capable. -/
instance instIsCapableMultiplicativeZModTwoProd :
    IsCapable (Multiplicative (ZMod 2 × ZMod 2)) :=
  ⟨⟨DihedralGroup 4, inferInstance, ⟨DihedralGroup.quotientCenterFourMulEquiv⟩⟩⟩

/-- Negative nontrivial witness: the cyclic group `Multiplicative (ZMod 2)` of order `2` is not
capable. -/
theorem not_isCapable_multiplicative_zmod_two :
    ¬ IsCapable (Multiplicative (ZMod 2)) :=
  not_isCapable_of_isCyclic

end Group

namespace Equiv.Perm

/-- The symmetric group `Equiv.Perm (Fin 3)` (`S₃`) has trivial center. -/
@[simp]
theorem center_fin_three_eq_bot : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ := by
  ext σ
  rw [Subgroup.mem_center_iff, Subgroup.mem_bot]
  revert σ
  decide

/-- The abelianization `Equiv.Perm (Fin 3) ⧸ _root_.commutator (Equiv.Perm (Fin 3))` of `S₃` is
cyclic of order `2`. -/
instance instIsCyclicQuotientCommutatorFinThree :
    IsCyclic (Equiv.Perm (Fin 3) ⧸ _root_.commutator (Equiv.Perm (Fin 3))) :=
  isCyclic_of_prime_card (p := 2) TauCeti.card_abelianization_perm_fin_three

/-- The symmetric group `Equiv.Perm (Fin 3)` (`S₃`) is not nilpotent. -/
theorem not_isNilpotent_fin_three : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) :=
  fun _ ↦ Group.IsNilpotent.center_ne_bot (Equiv.Perm (Fin 3)) center_fin_three_eq_bot

end Equiv.Perm

namespace Group

/-- The symmetric group `Equiv.Perm (Fin 3)` (`S₃`) is capable since its center is trivial. -/
instance instIsCapablePermFinThree : IsCapable (Equiv.Perm (Fin 3)) :=
  IsCapable.of_center_eq_bot Equiv.Perm.center_fin_three_eq_bot

/-- Sharpness witness showing nilpotency cannot be dropped in
`subsingleton_of_isNilpotent_of_isCapable_of_isCyclic_quotient_commutator`: `Equiv.Perm (Fin 3)`
is nontrivial, capable, and has cyclic abelianization, yet is non-nilpotent. -/
theorem perm_fin_three_capable_nonNilpotent_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      IsCapable (Equiv.Perm (Fin 3)) ∧
      IsCyclic (Equiv.Perm (Fin 3) ⧸ _root_.commutator (Equiv.Perm (Fin 3))) ∧
      ¬ IsNilpotent (Equiv.Perm (Fin 3)) :=
  ⟨inferInstance, inferInstance, inferInstance, Equiv.Perm.not_isNilpotent_fin_three⟩

end Group

end
