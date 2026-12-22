module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Torsion
public import Mathlib.Order.Closure
public import TauCeti.Algebra.Group.Submonoid.NSMulSaturation

/-!
# Power-Saturated Subgroups, Group Isolators, and Universal Torsion-Free Quotients

This module develops root extraction, torsion-freeness criteria, element-order preservation,
subgroup isolators, normal isolators, and universal torsion-free quotients for arbitrary (not
necessarily commutative) groups:

1. **Torsion-freeness, power-saturated normal subgroups, and quotient element orders**:
   Equivalent characterizations of `IsMulTorsionFree G` without commutativity, the exact quotient
   criterion `IsMulTorsionFree (G ⧸ N) ↔ N.toSubmonoid.PowSaturated`, closure and functoriality of
   `Submonoid.PowSaturated`, and element-order divisibility and coprime preservation across normal
   quotients.
2. **Subgroup isolators, normal isolators, commutative radicals, and dihedral witnesses**:
   The isolator closure operator `Subgroup.isolatorClosureOperator`, normal isolator
   `Subgroup.normalIsolator`, universal torsion-free quotient `G ⧸ H.normalIsolator` with universal
   descent `QuotientGroup.liftNormalIsolator`, the radical formula on abelian groups, and explicit
   witnesses on `DihedralGroup 0` and `Multiplicative ℤ`.

## Main declarations

- `Group.isMulTorsionFree_iff_pow_eq_one`, `Group.isMulTorsionFree_iff_forall_isOfFinOrder`,
  `Group.tfae_isMulTorsionFree`
- `QuotientGroup.isMulTorsionFree_iff_powSaturated`, `QuotientGroup.powSaturated_comap_mk'_iff`
- `Subgroup.powSaturated_top`, `Subgroup.powSaturated_bot_iff_isMulTorsionFree`,
  `Submonoid.PowSaturated.inf`, `Subgroup.powSaturated_sInf`, `Subgroup.powSaturated_iInf`,
  `Submonoid.PowSaturated.comap`, `MonoidHom.powSaturated_ker`,
  `Submonoid.PowSaturated.map_mulEquiv`
- `QuotientGroup.orderOf_mk_eq_zero_of_finite`, `QuotientGroup.orderOf_mk_eq_of_coprime`
- `Subgroup.isolator`, `Subgroup.isolatorClosureOperator`, `Subgroup.normalIsolator`
- `QuotientGroup.instIsMulTorsionFreeQuotientNormalIsolator`, `QuotientGroup.liftNormalIsolator`,
  `QuotientGroup.liftNormalIsolatorEquiv`,
  `QuotientGroup.existsUnique_monoidHom_comp_mk'_normalIsolator`
- `Subgroup.isolator_eq_normalIsolator_of_commGroup`, `Subgroup.mem_isolator_commGroup_iff`,
  `Subgroup.isolator_bot_eq_torsion`
- `DihedralGroup.isolator_bot_zero`, `DihedralGroup.normalIsolator_bot_zero`
-/

@[expose] public section

/-! ### Group-level characterizations of torsion-freeness -/

namespace Group

section Group

variable {G : Type*} [Group G]

/-- A group `G` is torsion-free (`IsMulTorsionFree G`) if and only if every element of `G` of
finite order is equal to `1`. -/
theorem isMulTorsionFree_iff_forall_isOfFinOrder :
    IsMulTorsionFree G ↔ ∀ g : G, IsOfFinOrder g → g = 1 :=
  isMulTorsionFree_iff_not_isOfFinOrder.trans (forall_congr' fun _ ↦ not_imp_not)

/-- A group `G` is torsion-free (`IsMulTorsionFree G`) if and only if for every integer `n ≥ 1`
and every `g : G`, `g ^ n = 1` implies `g = 1`. -/
theorem isMulTorsionFree_iff_pow_eq_one :
    IsMulTorsionFree G ↔ ∀ n : ℕ, 0 < n → ∀ g : G, g ^ n = 1 → g = 1 := by
  rw [isMulTorsionFree_iff_forall_isOfFinOrder]
  exact ⟨fun h n hn g hgn ↦ h g (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hgn⟩),
    fun h g hg ↦ let ⟨n, hn, hgn⟩ := isOfFinOrder_iff_pow_eq_one.mp hg; h n hn g hgn⟩

/-- A group `G` is torsion-free (`IsMulTorsionFree G`) if and only if for every nonzero integer
`n : ℤ` and every `g : G`, `g ^ n = 1` implies `g = 1`. -/
theorem isMulTorsionFree_iff_zpow_eq_one :
    IsMulTorsionFree G ↔ ∀ n : ℤ, n ≠ 0 → ∀ g : G, g ^ n = 1 → g = 1 := by
  rw [isMulTorsionFree_iff_pow_eq_one]
  constructor
  · intro h n hn g hgn
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact h k (Nat.pos_of_ne_zero (by omega)) g (by simpa using hgn)
    · exact h k (Nat.pos_of_ne_zero (by omega)) g (inv_eq_one.mp (by simpa using hgn))
  · intro h n hn g hgn
    exact h n (Nat.cast_ne_zero.mpr hn.ne') g (by simpa using hgn)

variable (G) in
/-- Equivalent characterizations of torsion-freeness on an arbitrary group `G`:
1. Commuting root uniqueness (`IsMulTorsionFree G`);
2. Triviality of positive-exponent roots of unity (`∀ n > 0, ∀ g, g ^ n = 1 → g = 1`);
3. Triviality of elements of finite order (`∀ g, IsOfFinOrder g → g = 1`). -/
theorem tfae_isMulTorsionFree :
    List.TFAE
      [IsMulTorsionFree G,
       ∀ n : ℕ, 0 < n → ∀ g : G, g ^ n = 1 → g = 1,
       ∀ g : G, IsOfFinOrder g → g = 1] := by
  tfae_have 1 ↔ 2 := isMulTorsionFree_iff_pow_eq_one
  tfae_have 1 ↔ 3 := isMulTorsionFree_iff_forall_isOfFinOrder
  tfae_finish

end Group

end Group

/-! ### Closure and functoriality of power-saturated submonoids and subgroups -/

namespace Submonoid

section Monoid

variable {M N : Type*} [Monoid M] [Monoid N]

/-- The top submonoid `⊤` of any monoid is power-saturated. -/
@[simp]
theorem powSaturated_top : (⊤ : Submonoid M).PowSaturated :=
  fun _ _ _ ↦ Or.inr trivial

/-- The trivial submonoid `⊥` of a group `G` is power-saturated if and only if `G` is
torsion-free. -/
@[simp, grind =]
theorem powSaturated_bot_iff_isMulTorsionFree {G : Type*} [Group G] :
    (⊥ : Submonoid G).PowSaturated ↔ IsMulTorsionFree G := by
  rw [Submonoid.powSaturated_iff_npow, Group.isMulTorsionFree_iff_pow_eq_one]
  exact ⟨fun h n hn g hgn ↦ (h n g hgn).resolve_left hn.ne',
    fun h n g hgn ↦ if hn : n = 0 then Or.inl hn else Or.inr (h n (Nat.pos_of_ne_zero hn) g hgn)⟩

/-- Any intersection of a set of power-saturated submonoids is power-saturated. -/
theorem powSaturated_sInf {𝒮 : Set (Submonoid M)} (h𝒮 : ∀ S ∈ 𝒮, S.PowSaturated) :
    (sInf 𝒮).PowSaturated := fun n _ hgn ↦
  if hn : n = 0 then Or.inl hn
  else Or.inr <| Submonoid.mem_sInf.mpr fun S hS ↦
    (h𝒮 S hS (Submonoid.mem_sInf.mp hgn S hS)).resolve_left hn

/-- Any indexed intersection of power-saturated submonoids is power-saturated. -/
theorem powSaturated_iInf {ι : Sort*} {S : ι → Submonoid M}
    (hS : ∀ i, (S i).PowSaturated) : (⨅ i, S i).PowSaturated := by
  rw [iInf]
  exact powSaturated_sInf <| Set.forall_mem_range.mpr hS

/-- Power saturation is preserved under direct image along any multiplicative equivalence. -/
theorem PowSaturated.map_mulEquiv {S : Submonoid M} (hS : S.PowSaturated) (e : M ≃* N) :
    (S.map e.toMonoidHom).PowSaturated := by
  intro n y hyn
  obtain ⟨x, hx, hx_eq⟩ := Submonoid.mem_map.mp hyn
  have hxe : e.symm y ^ n ∈ S := by
    have h1 : e.symm (y ^ n) = e.symm (e x) := congrArg e.symm hx_eq.symm
    rw [map_pow, e.symm_apply_apply] at h1
    exact h1 ▸ hx
  exact (hS hxe).imp_right fun hxS ↦ ⟨e.symm y, hxS, e.apply_symm_apply y⟩

end Monoid

end Submonoid

namespace MonoidHom

/-- The kernel of a group homomorphism into a torsion-free monoid is power-saturated. -/
theorem powSaturated_ker {G M : Type*} [Group G] [Monoid M] [IsMulTorsionFree M]
    (f : G →* M) : f.ker.toSubmonoid.PowSaturated := fun _ _ hgn ↦
  (pow_eq_one_iff.mp (by simpa [MonoidHom.mem_ker] using hgn)).symm

end MonoidHom

namespace Subgroup

section Group

variable {G H : Type*} [Group G] [Group H]

/-- The top subgroup `⊤` of any group is power-saturated. -/
theorem powSaturated_top : (⊤ : Subgroup G).toSubmonoid.PowSaturated :=
  Submonoid.powSaturated_top

/-- The trivial subgroup `⊥` of a group `G` is power-saturated if and only if `G` is
torsion-free. -/
@[grind =]
theorem powSaturated_bot_iff_isMulTorsionFree :
    (⊥ : Subgroup G).toSubmonoid.PowSaturated ↔ IsMulTorsionFree G :=
  Submonoid.powSaturated_bot_iff_isMulTorsionFree

/-- Any intersection of a set of power-saturated subgroups is power-saturated. -/
theorem powSaturated_sInf {𝒮 : Set (Subgroup G)}
    (h𝒮 : ∀ K ∈ 𝒮, K.toSubmonoid.PowSaturated) :
    (sInf 𝒮).toSubmonoid.PowSaturated := fun n _ hgn ↦
  if hn : n = 0 then Or.inl hn
  else Or.inr <| Subgroup.mem_sInf.mpr fun K hK ↦
    (h𝒮 K hK (Subgroup.mem_sInf.mp hgn K hK)).resolve_left hn

/-- Any indexed intersection of power-saturated subgroups is power-saturated. -/
theorem powSaturated_iInf {ι : Sort*} {K : ι → Subgroup G}
    (hK : ∀ i, (K i).toSubmonoid.PowSaturated) :
    (⨅ i, K i).toSubmonoid.PowSaturated := by
  rw [iInf]
  exact powSaturated_sInf <| Set.forall_mem_range.mpr hK

/-- Direct image under a multiplicative equivalence preserves and reflects power saturation of
subgroups. -/
@[grind =]
theorem powSaturated_map_mulEquiv_iff {K : Subgroup G} (e : G ≃* H) :
    (K.map e.toMonoidHom).toSubmonoid.PowSaturated ↔ K.toSubmonoid.PowSaturated := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have h' := h.map_mulEquiv e.symm
  change ((K.map e.toMonoidHom).map e.symm.toMonoidHom).toSubmonoid.PowSaturated at h'
  have hid : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G :=
    MonoidHom.ext e.symm_apply_apply
  rwa [Subgroup.map_map, hid, Subgroup.map_id] at h'

end Group

end Subgroup

/-! ### Power-saturated normal subgroups, torsion-free quotients, and element orders -/

namespace QuotientGroup

section Group

variable {G : Type*} [Group G]

/-- For a normal subgroup `N` of `G`, the quotient group `G ⧸ N` is torsion-free if and only if
`N` is power-saturated. -/
theorem isMulTorsionFree_iff_powSaturated {N : Subgroup G} [N.Normal] :
    IsMulTorsionFree (G ⧸ N) ↔ N.toSubmonoid.PowSaturated := by
  rw [Group.isMulTorsionFree_iff_pow_eq_one, Submonoid.powSaturated_iff_npow]
  constructor
  · intro h n g hgn
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      change g ∈ N
      rw [← QuotientGroup.eq_one_iff]
      apply h n (Nat.pos_of_ne_zero hn) (g : G ⧸ N)
      rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  · intro h n hn q hqn
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqn
    exact (QuotientGroup.eq_one_iff g).mpr ((h n g hqn).resolve_left hn.ne')

/-- For `N ⊲ G` and `K ≤ G ⧸ N`, the preimage `(QuotientGroup.mk' N)⁻¹(K)` is power-saturated in
`G` if and only if `K` is power-saturated in `G ⧸ N`. -/
@[simp, grind =]
theorem powSaturated_comap_mk'_iff {N : Subgroup G} [N.Normal] {K : Subgroup (G ⧸ N)} :
    (K.comap (QuotientGroup.mk' N)).toSubmonoid.PowSaturated ↔
      K.toSubmonoid.PowSaturated := by
  refine ⟨fun h n q hqn ↦ ?_, fun h ↦ h.comap (QuotientGroup.mk' N)⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hgn : g ^ n ∈ K.comap (QuotientGroup.mk' N) := by
    simpa [Subgroup.mem_comap] using hqn
  exact (h hgn).imp_right fun hg ↦ hg

private lemma pow_orderOf_mk_mul_card_eq_one {N : Subgroup G} [N.Normal] (g : G) :
    g ^ (orderOf (g : G ⧸ N) * Nat.card N) = 1 := by
  have hmem : g ^ orderOf (g : G ⧸ N) ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    exact pow_orderOf_eq_one (g : G ⧸ N)
  have hpow : (⟨g ^ orderOf (g : G ⧸ N), hmem⟩ : N) ^ Nat.card N = 1 := pow_card_eq_one'
  rw [pow_mul]
  exact congrArg Subtype.val hpow

/-- If `N` is a finite normal subgroup of `G` and `g : G` has infinite order (`orderOf g = 0`),
then `(g : G ⧸ N)` also has infinite order (`orderOf (g : G ⧸ N) = 0`). -/
theorem orderOf_mk_eq_zero_of_finite {N : Subgroup G} [N.Normal] [Finite N] {g : G}
    (hg : orderOf g = 0) : orderOf (g : G ⧸ N) = 0 := by
  by_contra hd
  have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, Nat.mul_pos (Nat.pos_of_ne_zero hd) Nat.card_pos, pow_orderOf_mk_mul_card_eq_one g⟩
  exact hfin.orderOf_pos.ne' hg

/-- For any normal subgroup `N` of `G` and `g : G`, whenever `orderOf g` and `Nat.card N` are
coprime in `ℕ` (without assuming `N` is finite), the quotient projection preserves the order of
`g` (`orderOf (g : G ⧸ N) = orderOf g`). -/
theorem orderOf_mk_eq_of_coprime (N : Subgroup G) [N.Normal] {g : G}
    (hcop : Nat.Coprime (orderOf g) (Nat.card N)) :
    orderOf (g : G ⧸ N) = orderOf g := by
  by_cases hcard : Nat.card N = 0
  · rw [hcard, Nat.coprime_zero_right, orderOf_eq_one_iff] at hcop
    subst hcop
    simp
  · have : Finite N := Nat.finite_of_card_ne_zero hcard
    by_cases hg : orderOf g = 0
    · rw [hg, orderOf_mk_eq_zero_of_finite hg]
    · exact Nat.dvd_antisymm (orderOf_map_dvd (QuotientGroup.mk' N) g) <|
        hcop.dvd_of_dvd_mul_right (orderOf_dvd_of_pow_eq_one (pow_orderOf_mk_mul_card_eq_one g))

end Group

end QuotientGroup

/-! ### Subgroup isolators and normal isolators -/

namespace Subgroup

section Group

variable {G G' : Type*} [Group G] [Group G']

/-- The *isolator* `Iso_G(H)` of a subgroup `H ≤ G` is the intersection of all power-saturated
subgroups of `G` containing `H`. -/
def isolator (H : Subgroup G) : Subgroup G :=
  sInf {K : Subgroup G | H ≤ K ∧ K.toSubmonoid.PowSaturated}

/-- Definitional unfolding of `Subgroup.isolator`. -/
theorem isolator_def (H : Subgroup G) :
    H.isolator = sInf {K : Subgroup G | H ≤ K ∧ K.toSubmonoid.PowSaturated} :=
  rfl

/-- Membership characterization of `H.isolator`: `g ∈ H.isolator` iff `g` belongs to every
power-saturated subgroup containing `H`. -/
theorem mem_isolator_iff {H : Subgroup G} {g : G} :
    g ∈ H.isolator ↔ ∀ K : Subgroup G, H ≤ K → K.toSubmonoid.PowSaturated → g ∈ K := by
  simp [isolator_def, Subgroup.mem_sInf]

/-- Every subgroup is contained in its isolator. -/
theorem le_isolator (H : Subgroup G) : H ≤ H.isolator :=
  le_sInf fun _ hK ↦ hK.1

/-- The isolator of any subgroup is power-saturated. -/
@[simp]
theorem powSaturated_isolator (H : Subgroup G) : H.isolator.toSubmonoid.PowSaturated :=
  powSaturated_sInf fun _ hK ↦ hK.2

/-- The isolator `H.isolator` is contained in any power-saturated subgroup containing `H`. -/
theorem isolator_le {H K : Subgroup G} (hHK : H ≤ K) (hK : K.toSubmonoid.PowSaturated) :
    H.isolator ≤ K :=
  sInf_le ⟨hHK, hK⟩

/-- For any power-saturated subgroup `K`, `H.isolator ≤ K` if and only if `H ≤ K`. -/
@[simp, grind =]
theorem isolator_le_iff {H K : Subgroup G} (hK : K.toSubmonoid.PowSaturated) :
    H.isolator ≤ K ↔ H ≤ K :=
  ⟨fun h ↦ H.le_isolator.trans h, fun h ↦ isolator_le h hK⟩

/-- Taking subgroup isolators is monotone with respect to inclusion. -/
@[gcongr]
theorem isolator_mono {H K : Subgroup G} (hHK : H ≤ K) : H.isolator ≤ K.isolator :=
  isolator_le (hHK.trans K.le_isolator) K.powSaturated_isolator

/-- Taking subgroup isolators is idempotent. -/
@[simp, grind =]
theorem isolator_idem (H : Subgroup G) : H.isolator.isolator = H.isolator :=
  le_antisymm (isolator_le le_rfl H.powSaturated_isolator) H.isolator.le_isolator

/-- A subgroup equals its isolator if and only if it is power-saturated. -/
theorem isolator_eq_self_iff {H : Subgroup G} :
    H.isolator = H ↔ H.toSubmonoid.PowSaturated :=
  ⟨fun h ↦ h ▸ H.powSaturated_isolator,
   fun h ↦ le_antisymm (isolator_le le_rfl h) H.le_isolator⟩

/-- The isolator of the top subgroup `⊤` is `⊤`. -/
@[simp]
theorem isolator_top : (⊤ : Subgroup G).isolator = ⊤ :=
  isolator_eq_self_iff.mpr powSaturated_top

variable (G) in
/-- Subgroup isolators form a closure operator on `Subgroup G` whose closed elements are
precisely the power-saturated subgroups. -/
def isolatorClosureOperator : ClosureOperator (Subgroup G) where
  toFun := isolator
  monotone' _ _ h := isolator_mono h
  le_closure' := le_isolator
  idempotent' := isolator_idem
  IsClosed H := H.toSubmonoid.PowSaturated
  isClosed_iff := isolator_eq_self_iff.symm

variable (G) in
/-- Definitional unfolding of `Subgroup.isolatorClosureOperator`. -/
theorem isolatorClosureOperator_def :
    isolatorClosureOperator G =
      { toFun := isolator
        monotone' := fun _ _ h ↦ isolator_mono h
        le_closure' := le_isolator
        idempotent' := isolator_idem
        IsClosed := fun H ↦ H.toSubmonoid.PowSaturated
        isClosed_iff := isolator_eq_self_iff.symm } :=
  rfl

/-- Applying `Subgroup.isolatorClosureOperator G` to `H` yields `H.isolator`. -/
@[simp, grind =]
theorem isolatorClosureOperator_apply (H : Subgroup G) :
    isolatorClosureOperator G H = H.isolator :=
  rfl

/-- A subgroup `H` is closed for `Subgroup.isolatorClosureOperator G` iff `H` is power-saturated. -/
@[simp, grind =]
theorem isolatorClosureOperator_isClosed_iff {H : Subgroup G} :
    (isolatorClosureOperator G).IsClosed H ↔ H.toSubmonoid.PowSaturated :=
  Iff.rfl

/-- Subgroup isolators commute with multiplicative equivalences. -/
theorem isolator_map_mulEquiv (H : Subgroup G) (e : G ≃* G') :
    (H.map e.toMonoidHom).isolator = H.isolator.map e.toMonoidHom := by
  refine le_antisymm
    (isolator_le (Subgroup.map_mono H.le_isolator) (H.powSaturated_isolator.map_mulEquiv e)) ?_
  rw [Subgroup.map_le_iff_le_comap]
  exact isolator_le (Subgroup.map_le_iff_le_comap.mp (H.map e.toMonoidHom).le_isolator)
    ((H.map e.toMonoidHom).powSaturated_isolator.comap e.toMonoidHom)

/-- The isolator of a characteristic subgroup is characteristic. -/
instance instCharacteristicIsolator (H : Subgroup G) [H.Characteristic] :
    H.isolator.Characteristic := by
  rw [characteristic_iff_map_eq]
  intro ϕ
  rw [← isolator_map_mulEquiv, characteristic_iff_map_eq.mp ‹_› ϕ]

/-- The *normal isolator* `NIso_G(H)` of a subgroup `H ≤ G` is the intersection of all
power-saturated normal subgroups of `G` containing `H`. -/
def normalIsolator (H : Subgroup G) : Subgroup G :=
  sInf {N : Subgroup G | H ≤ N ∧ N.Normal ∧ N.toSubmonoid.PowSaturated}

/-- Definitional unfolding of `Subgroup.normalIsolator`. -/
theorem normalIsolator_def (H : Subgroup G) :
    H.normalIsolator = sInf {N : Subgroup G | H ≤ N ∧ N.Normal ∧ N.toSubmonoid.PowSaturated} :=
  rfl

/-- Membership characterization of `H.normalIsolator`: `g ∈ H.normalIsolator` iff `g` belongs to
every power-saturated normal subgroup containing `H`. -/
theorem mem_normalIsolator_iff {H : Subgroup G} {g : G} :
    g ∈ H.normalIsolator ↔
      ∀ N : Subgroup G, H ≤ N → N.Normal → N.toSubmonoid.PowSaturated → g ∈ N := by
  simp only [normalIsolator_def, Subgroup.mem_sInf, Set.mem_ofPred_eq, and_imp]

/-- Every subgroup is contained in its normal isolator. -/
theorem le_normalIsolator (H : Subgroup G) : H ≤ H.normalIsolator :=
  le_sInf fun _ hN ↦ hN.1

/-- The normal isolator of any subgroup is normal in `G`. -/
instance instNormalNormalIsolator (H : Subgroup G) : H.normalIsolator.Normal :=
  ⟨fun x hx g ↦ mem_normalIsolator_iff.mpr fun N hHN hN hsat ↦
    hN.conj_mem x (mem_normalIsolator_iff.mp hx N hHN hN hsat) g⟩

/-- The normal isolator of any subgroup is power-saturated. -/
@[simp]
theorem powSaturated_normalIsolator (H : Subgroup G) :
    H.normalIsolator.toSubmonoid.PowSaturated :=
  powSaturated_sInf fun _ hN ↦ hN.2.2

/-- `H.normalIsolator` is the least power-saturated normal subgroup of `G` containing `H`. -/
theorem normalIsolator_le {H N : Subgroup G} [N.Normal] (hHN : H ≤ N)
    (hN : N.toSubmonoid.PowSaturated) : H.normalIsolator ≤ N :=
  sInf_le ⟨hHN, ‹_›, hN⟩

/-- For any power-saturated normal subgroup `N`, `H.normalIsolator ≤ N` if and only if `H ≤ N`. -/
@[simp, grind =]
theorem normalIsolator_le_iff {H N : Subgroup G} [N.Normal]
    (hN : N.toSubmonoid.PowSaturated) : H.normalIsolator ≤ N ↔ H ≤ N :=
  ⟨fun h ↦ H.le_normalIsolator.trans h, fun h ↦ normalIsolator_le h hN⟩

/-- Taking normal isolators is monotone with respect to inclusion. -/
@[gcongr]
theorem normalIsolator_mono {H K : Subgroup G} (hHK : H ≤ K) :
    H.normalIsolator ≤ K.normalIsolator :=
  normalIsolator_le (hHK.trans K.le_normalIsolator) K.powSaturated_normalIsolator

/-- Taking normal isolators is idempotent. -/
@[simp, grind =]
theorem normalIsolator_idem (H : Subgroup G) :
    H.normalIsolator.normalIsolator = H.normalIsolator :=
  le_antisymm (normalIsolator_le le_rfl H.powSaturated_normalIsolator)
    H.normalIsolator.le_normalIsolator

/-- A normal subgroup equals its normal isolator if and only if it is power-saturated. -/
theorem normalIsolator_eq_self_iff {H : Subgroup G} [H.Normal] :
    H.normalIsolator = H ↔ H.toSubmonoid.PowSaturated :=
  ⟨fun h ↦ h ▸ H.powSaturated_normalIsolator,
   fun h ↦ le_antisymm (normalIsolator_le le_rfl h) H.le_normalIsolator⟩

/-- The normal isolator of the top subgroup `⊤` is `⊤`. -/
@[simp]
theorem normalIsolator_top : (⊤ : Subgroup G).normalIsolator = ⊤ :=
  normalIsolator_eq_self_iff.mpr powSaturated_top

/-- The isolator of `H` is contained in the normal isolator of `H`. -/
theorem isolator_le_normalIsolator (H : Subgroup G) : H.isolator ≤ H.normalIsolator :=
  isolator_le H.le_normalIsolator H.powSaturated_normalIsolator

/-- The normal closure of `H` is contained in the normal isolator of `H`. -/
theorem normalClosure_le_normalIsolator (H : Subgroup G) :
    normalClosure (H : Set G) ≤ H.normalIsolator :=
  normalClosure_le_normal H.le_normalIsolator

/-- The isolator of the normal closure of `H` is contained in the normal isolator of `H`,
completing the inclusion chain
`H ≤ H.isolator ≤ (normalClosure H).isolator ≤ H.normalIsolator`. -/
theorem isolator_normalClosure_le_normalIsolator (H : Subgroup G) :
    (normalClosure (H : Set G)).isolator ≤ H.normalIsolator :=
  isolator_le H.normalClosure_le_normalIsolator H.powSaturated_normalIsolator

/-- The normal isolator of the normal closure of `H` coincides with `H.normalIsolator`. -/
@[simp]
theorem normalIsolator_normalClosure (H : Subgroup G) :
    (normalClosure (H : Set G)).normalIsolator = H.normalIsolator :=
  le_antisymm
    (normalIsolator_le H.normalClosure_le_normalIsolator H.powSaturated_normalIsolator)
    (normalIsolator_mono subset_normalClosure)

/-- Normal isolators commute with multiplicative equivalences. -/
theorem normalIsolator_map_mulEquiv (H : Subgroup G) (e : G ≃* G') :
    (H.map e.toMonoidHom).normalIsolator = H.normalIsolator.map e.toMonoidHom := by
  have : (H.normalIsolator.map e.toMonoidHom).Normal :=
    H.instNormalNormalIsolator.map e.toMonoidHom e.surjective
  refine le_antisymm
    (normalIsolator_le (Subgroup.map_mono H.le_normalIsolator)
      (H.powSaturated_normalIsolator.map_mulEquiv e)) ?_
  rw [Subgroup.map_le_iff_le_comap]
  exact normalIsolator_le
    (Subgroup.map_le_iff_le_comap.mp (H.map e.toMonoidHom).le_normalIsolator)
    ((H.map e.toMonoidHom).powSaturated_normalIsolator.comap e.toMonoidHom)

/-- The normal isolator of a characteristic subgroup is characteristic. -/
instance instCharacteristicNormalIsolator (H : Subgroup G) [H.Characteristic] :
    H.normalIsolator.Characteristic := by
  rw [characteristic_iff_map_eq]
  intro ϕ
  rw [← normalIsolator_map_mulEquiv, characteristic_iff_map_eq.mp ‹_› ϕ]

end Group

end Subgroup

/-! ### Universal torsion-free quotient -/

namespace QuotientGroup

section Group

variable {G Q : Type*} [Group G] [Group Q] [IsMulTorsionFree Q]

/-- The quotient `G ⧸ H.normalIsolator` of any group `G` by the normal isolator of `H ≤ G` is
torsion-free. -/
instance instIsMulTorsionFreeQuotientNormalIsolator (H : Subgroup G) :
    IsMulTorsionFree (G ⧸ H.normalIsolator) :=
  isMulTorsionFree_iff_powSaturated.mpr H.powSaturated_normalIsolator

/-- Universal descent of a group homomorphism `φ : G →* Q` into a torsion-free group `Q` with
`H ≤ φ.ker` across `G ⧸ H.normalIsolator`. -/
def liftNormalIsolator (H : Subgroup G) (φ : G →* Q) (hH : H ≤ φ.ker) :
    G ⧸ H.normalIsolator →* Q :=
  QuotientGroup.lift H.normalIsolator φ (Subgroup.normalIsolator_le hH φ.powSaturated_ker)

/-- Definitional unfolding of `QuotientGroup.liftNormalIsolator`. -/
theorem liftNormalIsolator_def (H : Subgroup G) (φ : G →* Q) (hH : H ≤ φ.ker) :
    liftNormalIsolator H φ hH =
      QuotientGroup.lift H.normalIsolator φ
        (Subgroup.normalIsolator_le hH φ.powSaturated_ker) :=
  rfl

/-- Evaluating `QuotientGroup.liftNormalIsolator H φ hH` on the coset of `g` yields `φ g`. -/
@[simp, grind =]
theorem liftNormalIsolator_mk (H : Subgroup G) (φ : G →* Q) (hH : H ≤ φ.ker) (g : G) :
    liftNormalIsolator H φ hH (g : G ⧸ H.normalIsolator) = φ g :=
  rfl

/-- Composing `QuotientGroup.liftNormalIsolator H φ hH` with `QuotientGroup.mk' H.normalIsolator`
recovers `φ`. -/
@[simp, grind =]
theorem liftNormalIsolator_comp_mk' (H : Subgroup G) (φ : G →* Q) (hH : H ≤ φ.ker) :
    (liftNormalIsolator H φ hH).comp (QuotientGroup.mk' H.normalIsolator) = φ :=
  MonoidHom.ext fun g ↦ liftNormalIsolator_mk H φ hH g

/-- Uniqueness of homomorphism descent through `G ⧸ H.normalIsolator`. -/
theorem liftNormalIsolator_unique {H : Subgroup G} {φ : G →* Q} (hH : H ≤ φ.ker)
    {ψ : G ⧸ H.normalIsolator →* Q}
    (hψ : ψ.comp (QuotientGroup.mk' H.normalIsolator) = φ) :
    ψ = liftNormalIsolator H φ hH :=
  QuotientGroup.monoidHom_ext H.normalIsolator <|
    hψ.trans (liftNormalIsolator_comp_mk' H φ hH).symm

/-- Universal property of `G ⧸ H.normalIsolator`: for every torsion-free group `Q` and every
homomorphism `φ : G →* Q` vanishing on `H`, there exists a unique homomorphism
`ψ : G ⧸ H.normalIsolator →* Q` such that `ψ ∘ mk' = φ`. -/
theorem existsUnique_monoidHom_comp_mk'_normalIsolator (H : Subgroup G) (φ : G →* Q)
    (hH : H ≤ φ.ker) :
    ∃! ψ : G ⧸ H.normalIsolator →* Q,
      ψ.comp (QuotientGroup.mk' H.normalIsolator) = φ :=
  ⟨liftNormalIsolator H φ hH, liftNormalIsolator_comp_mk' H φ hH,
   fun _ hψ ↦ liftNormalIsolator_unique hH hψ⟩

/-- Bundled equivalence identifying homomorphisms `G ⧸ H.normalIsolator →* Q` into a
torsion-free group `Q` with homomorphisms `φ : G →* Q` satisfying `H ≤ φ.ker`. -/
def liftNormalIsolatorEquiv (H : Subgroup G) :
    (G ⧸ H.normalIsolator →* Q) ≃ {φ : G →* Q // H ≤ φ.ker} where
  toFun ψ := ⟨ψ.comp (QuotientGroup.mk' H.normalIsolator), fun g hg ↦ by
    simp [(QuotientGroup.eq_one_iff g).mpr (H.le_normalIsolator hg)]⟩
  invFun φ := liftNormalIsolator H φ.val φ.property
  left_inv _ := (liftNormalIsolator_unique _ rfl).symm
  right_inv φ := Subtype.ext (liftNormalIsolator_comp_mk' H φ.val φ.property)

/-- Definitional unfolding of `QuotientGroup.liftNormalIsolatorEquiv`. -/
theorem liftNormalIsolatorEquiv_def (H : Subgroup G) :
    (liftNormalIsolatorEquiv H : (G ⧸ H.normalIsolator →* Q) ≃ {φ : G →* Q // H ≤ φ.ker}) =
      { toFun := fun ψ ↦ ⟨ψ.comp (QuotientGroup.mk' H.normalIsolator), fun g hg ↦ by
          simp [(QuotientGroup.eq_one_iff g).mpr (H.le_normalIsolator hg)]⟩
        invFun := fun φ ↦ liftNormalIsolator H φ.val φ.property
        left_inv := fun _ ↦ (liftNormalIsolator_unique _ rfl).symm
        right_inv := fun φ ↦ Subtype.ext (liftNormalIsolator_comp_mk' H φ.val φ.property) } :=
  rfl

/-- Applying `QuotientGroup.liftNormalIsolatorEquiv H` to `ψ` yields
`ψ.comp (QuotientGroup.mk' H.normalIsolator)`. -/
@[simp, grind =]
theorem liftNormalIsolatorEquiv_apply (H : Subgroup G) (ψ : G ⧸ H.normalIsolator →* Q) :
    (liftNormalIsolatorEquiv H ψ).val = ψ.comp (QuotientGroup.mk' H.normalIsolator) :=
  rfl

/-- Applying `(QuotientGroup.liftNormalIsolatorEquiv H).symm` to `φ` yields
`liftNormalIsolator H φ.1 φ.2`. -/
@[simp, grind =]
theorem liftNormalIsolatorEquiv_symm_apply (H : Subgroup G) (φ : {φ : G →* Q // H ≤ φ.ker}) :
    (liftNormalIsolatorEquiv H).symm φ = liftNormalIsolator H φ.val φ.property :=
  rfl

end Group

end QuotientGroup

/-! ### Commutative radical formula -/

namespace Subgroup

section CommGroup

variable {A : Type*} [CommGroup A]

/-- In an abelian group `A`, every subgroup is normal, so the isolator and normal isolator of
`H ≤ A` coincide. -/
theorem isolator_eq_normalIsolator_of_commGroup (H : Subgroup A) :
    H.isolator = H.normalIsolator :=
  le_antisymm H.isolator_le_normalIsolator
    (normalIsolator_le H.le_isolator H.powSaturated_isolator)

/-- In an abelian group `A`, the underlying submonoid of `H.isolator` coincides with
`H.toSubmonoid.powSaturation`. -/
theorem isolator_toSubmonoid_eq_powSaturation (H : Subgroup A) :
    H.isolator.toSubmonoid = H.toSubmonoid.powSaturation := by
  let R : Subgroup A :=
    { H.toSubmonoid.powSaturation with
      inv_mem' := fun {x} hx ↦ by
        obtain ⟨n, hn, hxn⟩ := Submonoid.mem_powSaturation.mp hx
        exact Submonoid.mem_powSaturation.mpr ⟨n, hn, inv_pow x n ▸ H.inv_mem hxn⟩ }
  have hR_le : R ≤ H.isolator := fun x hx ↦ by
    obtain ⟨n, hn, hxn⟩ := Submonoid.mem_powSaturation.mp hx
    exact (H.powSaturated_isolator (H.le_isolator hxn)).resolve_left hn.ne'
  have hiso_le : H.isolator ≤ R :=
    isolator_le Submonoid.le_powSaturation Submonoid.powSaturated_powSaturation
  exact congrArg Subgroup.toSubmonoid (le_antisymm hiso_le hR_le)

/-- Commutative radical formula: in an abelian group `A`, an element `a : A` belongs to
`H.isolator` if and only if `a ^ n ∈ H` for some `n > 0`. -/
theorem mem_isolator_commGroup_iff {H : Subgroup A} {a : A} :
    a ∈ H.isolator ↔ ∃ n : ℕ, 0 < n ∧ a ^ n ∈ H := by
  change a ∈ H.isolator.toSubmonoid ↔ _
  rw [isolator_toSubmonoid_eq_powSaturation, Submonoid.mem_powSaturation]
  rfl

/-- In an abelian group `A`, an element `a : A` belongs to `H.normalIsolator` if and only if
`a ^ n ∈ H` for some `n > 0`. -/
theorem mem_normalIsolator_commGroup_iff {H : Subgroup A} {a : A} :
    a ∈ H.normalIsolator ↔ ∃ n : ℕ, 0 < n ∧ a ^ n ∈ H := by
  rw [← isolator_eq_normalIsolator_of_commGroup, mem_isolator_commGroup_iff]

/-- Carrier description of `H.isolator` in an abelian group as the radical set
`{a : A | ∃ n > 0, a ^ n ∈ H}`. -/
theorem coe_isolator_commGroup (H : Subgroup A) :
    (H.isolator : Set A) = {a : A | ∃ n : ℕ, 0 < n ∧ a ^ n ∈ H} :=
  Set.ext fun _ ↦ mem_isolator_commGroup_iff

variable (A) in
/-- In an abelian group `A`, the isolator of the trivial subgroup `⊥` is the torsion subgroup
`CommGroup.torsion A`. -/
@[simp]
theorem isolator_bot_eq_torsion :
    (⊥ : Subgroup A).isolator = CommGroup.torsion A := by
  ext a
  rw [mem_isolator_commGroup_iff, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  rfl

variable (A) in
/-- In an abelian group `A`, the normal isolator of `⊥` is the torsion subgroup
`CommGroup.torsion A`. -/
@[simp]
theorem normalIsolator_bot_eq_torsion :
    (⊥ : Subgroup A).normalIsolator = CommGroup.torsion A := by
  rw [← isolator_eq_normalIsolator_of_commGroup, isolator_bot_eq_torsion]

end CommGroup

end Subgroup

/-! ### Infinite dihedral separation witness and nontrivial torsion-free witnesses -/

namespace DihedralGroup

/-- In `DihedralGroup 0` (`D_∞`), although `sr 0` and `sr 1` both have order `2`, their product
`sr 0 * sr 1 = r 1` has infinite order: `(sr 0 * sr 1) ^ n ≠ 1` for every `n > 0`. -/
theorem sr_zero_mul_sr_one_pow_ne_one {n : ℕ} (hn : 0 < n) :
    ((sr 0 * sr 1 : DihedralGroup 0)) ^ n ≠ 1 := by
  have hmul : (sr 0 * sr 1 : DihedralGroup 0) = r 1 := by
    rw [sr_mul_sr, sub_zero]
  rw [hmul]
  exact orderOf_eq_zero_iff'.mp orderOf_r_one n hn

/-- In `DihedralGroup 0` (`D_∞`), the isolator of the trivial subgroup `⊥` is the entire group
`⊤`, even though `r 1` has infinite order. -/
@[simp]
theorem isolator_bot_zero : (⊥ : Subgroup (DihedralGroup 0)).isolator = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hsr : ∀ k : ZMod 0, sr k ∈ (⊥ : Subgroup (DihedralGroup 0)).isolator := fun k ↦ by
    have hsq : (sr k : DihedralGroup 0) ^ 2 ∈ (⊥ : Subgroup (DihedralGroup 0)).isolator := by
      rw [sq, sr_mul_self]
      exact one_mem _
    exact ((⊥ : Subgroup (DihedralGroup 0)).powSaturated_isolator hsq).resolve_left (by decide)
  cases g with
  | r k =>
    have hrk : (r k : DihedralGroup 0) = sr 0 * sr k := by
      rw [sr_mul_sr, sub_zero]
    rw [hrk]
    exact mul_mem (hsr 0) (hsr k)
  | sr k => exact hsr k

/-- In `DihedralGroup 0` (`D_∞`), the normal isolator of `⊥` is `⊤`. -/
@[simp]
theorem normalIsolator_bot_zero : (⊥ : Subgroup (DihedralGroup 0)).normalIsolator = ⊤ :=
  top_unique <| isolator_bot_zero ▸ (⊥ : Subgroup (DihedralGroup 0)).isolator_le_normalIsolator

/-- Every universal torsion-free quotient of `DihedralGroup 0` is trivial. -/
instance instSubsingletonQuotientNormalIsolatorBotZero :
    Subsingleton (DihedralGroup 0 ⧸ (⊥ : Subgroup (DihedralGroup 0)).normalIsolator) :=
  QuotientGroup.subsingleton_iff.mpr normalIsolator_bot_zero

/-- Every group homomorphism from `DihedralGroup 0` into a torsion-free group `Q` is trivial. -/
theorem monoidHom_eq_one_of_isMulTorsionFree {Q : Type*} [Group Q] [IsMulTorsionFree Q]
    (φ : DihedralGroup 0 →* Q) : φ = 1 := by
  ext g
  rw [← QuotientGroup.liftNormalIsolator_mk ⊥ φ bot_le g,
    Subsingleton.elim (g : DihedralGroup 0 ⧸ (⊥ : Subgroup (DihedralGroup 0)).normalIsolator) 1,
    map_one, MonoidHom.one_apply]

end DihedralGroup

namespace Subgroup

/-- Positive nontrivial torsion-free witness: on `Multiplicative ℤ`, the isolator of `⊥` is
`⊥`. -/
theorem isolator_bot_multiplicative_int :
    (⊥ : Subgroup (Multiplicative ℤ)).isolator = ⊥ :=
  isolator_eq_self_iff.mpr (powSaturated_bot_iff_isMulTorsionFree.mpr inferInstance)

/-- Positive nontrivial torsion-free witness: on `Multiplicative ℤ`, the normal isolator of `⊥`
is `⊥`. -/
theorem normalIsolator_bot_multiplicative_int :
    (⊥ : Subgroup (Multiplicative ℤ)).normalIsolator = ⊥ :=
  normalIsolator_eq_self_iff.mpr (powSaturated_bot_iff_isMulTorsionFree.mpr inferInstance)

/-- Negative nontrivial witness: in `Multiplicative ℤ`, the index-`2` cyclic subgroup generated
by `ofAdd 2` is not power-saturated. -/
theorem not_powSaturated_zpowers_ofAdd_two :
    ¬ (zpowers (Multiplicative.ofAdd (2 : ℤ))).toSubmonoid.PowSaturated := by
  intro hsat
  have hmem : (Multiplicative.ofAdd (1 : ℤ)) ^ 2 ∈ zpowers (Multiplicative.ofAdd (2 : ℤ)) := by
    rw [← ofAdd_nsmul]
    exact mem_zpowers (Multiplicative.ofAdd (2 : ℤ))
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ zpowers (Multiplicative.ofAdd (2 : ℤ)) :=
    (hsat hmem).resolve_left (by decide)
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp h1
  rw [← ofAdd_zsmul, Multiplicative.ofAdd.injective.eq_iff, zsmul_eq_mul] at hk
  omega

/-- Nontrivial positive witness: `Multiplicative ℤ` admits a proper power-saturated subgroup. -/
theorem exists_nontrivial_powSaturated :
    ∃ H : Subgroup (Multiplicative ℤ), H ≠ ⊤ ∧ H.toSubmonoid.PowSaturated :=
  ⟨⊥, bot_ne_top, powSaturated_bot_iff_isMulTorsionFree.mpr inferInstance⟩

/-- Nontrivial negative witness: `Multiplicative ℤ` admits a subgroup that is not
power-saturated. -/
theorem exists_nontrivial_not_powSaturated :
    ∃ H : Subgroup (Multiplicative ℤ), ¬ H.toSubmonoid.PowSaturated :=
  ⟨zpowers (Multiplicative.ofAdd (2 : ℤ)), not_powSaturated_zpowers_ofAdd_two⟩

end Subgroup

end
