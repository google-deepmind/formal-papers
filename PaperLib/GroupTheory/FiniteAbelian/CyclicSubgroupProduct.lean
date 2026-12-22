module

public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Data.Finset.NatDivisors
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Cyclic Subgroups of Finite Abelian Products

Cyclic generator equivalence, covering relations in cyclic subgroup posets, and exact
Hampejs–Tóth cyclic subgroup enumeration for products
$\mathbb{Z}/N_1\mathbb{Z} \times \mathbb{Z}/N_2\mathbb{Z}$.

## Main declarations

- `AddCommGroup.zmultiples_eq_zmultiples_iff_exists_int_coprime`,
  `AddCommGroup.zmultiples_eq_zmultiples_iff_exists_coprime_nsmul`,
  `AddCommGroup.zmultiples_eq_zmultiples_iff_exists_lt_coprime_nsmul`,
  `AddCommGroup.card_generators_zmultiples`, `AddCommGroup.sameZMultiplesSetoid`,
  `AddCommGroup.quotientSameZMultiplesEquivCyclic`: generator equivalence, Euler-totient
  generator counts, and the quotient bijection with `{H : AddSubgroup G // IsAddCyclic H}`.
- `ZMod.addOrderOf_eq_div_gcd`, `ZMod.addOrderOf_prod_eq_lcm`: element order formulas in
  $\mathbb{Z}/N\mathbb{Z}$ and $\mathbb{Z}/N_1\mathbb{Z} \times \mathbb{Z}/N_2\mathbb{Z}$.
- `ZMod.addSubgroupOrderIsoDivisors`, `ZMod.le_addSubgroup_iff_natCard_dvd`,
  `ZMod.zmultiples_div_le_zmultiples_div_iff`, `ZMod.covBy_addSubgroup_iff`,
  `ZMod.zmultiples_div_covBy_zmultiples_div_iff`,
  `AddCommGroup.covBy_zmultiples_iff_exists_primeFactors`, `AddCommGroup.covBy_zmultiples_iff`:
  subgroup–divisor order isomorphism for `ZMod N` and prime-index Hasse covering characterizations.
- `ZMod.natCard_cyclicAddSubgroup_prod_cell`, `ZMod.natCard_cyclicAddSubgroup_prod`,
  `ZMod.natCard_quotient_sameZMultiples_prod`: cell-level $\varphi(\gcd(D_1, D_2))$ count and
  Hampejs–Tóth cyclic subgroup enumeration for $\mathbb{Z}/N_1\mathbb{Z} \times
  \mathbb{Z}/N_2\mathbb{Z}$.
- `ZMod.natCard_cyclicAddSubgroup_prod_of_coprime`, `ZMod.sum_divisors_totient_gcd_self`,
  `ZMod.natCard_cyclicAddSubgroup_prod_self`, `ZMod.natCard_cyclicAddSubgroup_prod_prime_pow`,
  `ZMod.natCard_cyclicAddSubgroup_prod_prime_pow_rat`, `ZMod.natCard_cyclicAddSubgroup_prod_prime`:
  coprime, diagonal-square, prime-power square, and prime-square specializations.
- Concrete `[Nontrivial]` witnesses on $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$,
  $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$, and
  $\mathbb{Z}/30\mathbb{Z} \times \mathbb{Z}/30\mathbb{Z}$.
-/

public section

namespace AddCommGroup

/-! ### 1. Cyclic generator equivalence, generator counts, and quotient bijection -/

section GeneratorEquiv

variable {G : Type*} [AddGroup G]

/-- Two elements `p, q` of an additive group generate the same cyclic subgroup if and only if
`q = r • p` for some integer `r` coprime to `addOrderOf p`. -/
theorem zmultiples_eq_zmultiples_iff_exists_int_coprime {p q : G} :
    AddSubgroup.zmultiples p = AddSubgroup.zmultiples q ↔
      ∃ r : ℤ, IsCoprime r (addOrderOf p : ℤ) ∧ q = r • p := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hcop, hq⟩ ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (h ▸ AddSubgroup.mem_zmultiples q)
    refine ⟨r, Int.isCoprime_iff_gcd_eq_one.mpr ?_, rfl⟩
    have h1 : AddSubgroup.zmultiples (r • p) = AddSubgroup.zmultiples ((1 : ℤ) • p) := by
      simpa [one_zsmul] using h.symm
    simpa using (AddSubgroup.zmultiples_eq_zmultiples_iff' p r 1).mp h1
  · subst hq
    have h1 : AddSubgroup.zmultiples (r • p) = AddSubgroup.zmultiples ((1 : ℤ) • p) :=
      (AddSubgroup.zmultiples_eq_zmultiples_iff' p r 1).mpr
        (by simpa using Int.isCoprime_iff_gcd_eq_one.mp hcop)
    simpa [one_zsmul] using h1.symm

/-- In a finite additive group, two elements `p, q` generate the same cyclic subgroup if and only
if `q = r • p` for some natural number `r` coprime to `addOrderOf p`. -/
theorem zmultiples_eq_zmultiples_iff_exists_coprime_nsmul [Finite G] {p q : G} :
    AddSubgroup.zmultiples p = AddSubgroup.zmultiples q ↔
      ∃ r : ℕ, Nat.Coprime r (addOrderOf p) ∧ q = r • p := by
  rw [zmultiples_eq_zmultiples_iff_exists_int_coprime]
  refine ⟨fun ⟨r, hcop, hq⟩ ↦ ?_, fun ⟨r, hcop, hq⟩ ↦
    ⟨(r : ℤ), Nat.isCoprime_iff_coprime.mpr hcop, hq.trans (natCast_zsmul p r).symm⟩⟩
  subst hq
  have hd_pos : (0 : ℤ) < addOrderOf p :=
    Int.natCast_pos.mpr (addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite p))
  let k : ℕ := (r % (addOrderOf p : ℤ)).toNat
  have hk_cast : (k : ℤ) = r % (addOrderOf p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg r hd_pos.ne')
  refine ⟨k, ?_, ?_⟩
  · rw [Nat.Coprime, ← Int.gcd_natCast_natCast, hk_cast, Int.gcd_emod]
    exact Int.isCoprime_iff_gcd_eq_one.mp hcop
  · rw [← natCast_zsmul, hk_cast]
    exact zsmul_eq_zsmul_iff_modEq.mpr (Int.mod_modEq r (addOrderOf p)).symm

/-- In a finite additive group, two elements `p, q` generate the same cyclic subgroup if and only
if `q = r • p` for some `r < addOrderOf p` coprime to `addOrderOf p`. -/
theorem zmultiples_eq_zmultiples_iff_exists_lt_coprime_nsmul [Finite G] {p q : G} :
    AddSubgroup.zmultiples p = AddSubgroup.zmultiples q ↔
      ∃ r < addOrderOf p, Nat.Coprime r (addOrderOf p) ∧ q = r • p := by
  rw [zmultiples_eq_zmultiples_iff_exists_coprime_nsmul]
  refine ⟨fun ⟨r, hcop, hq⟩ ↦ ?_, fun ⟨r, _, hcop, hq⟩ ↦ ⟨r, hcop, hq⟩⟩
  subst hq
  refine ⟨r % addOrderOf p, Nat.mod_lt r (addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite p)),
    by rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]; exact hcop,
    nsmul_eq_nsmul_iff_modEq.mpr (Nat.mod_modEq r (addOrderOf p)).symm⟩

/-- The number of generators of the cyclic subgroup `AddSubgroup.zmultiples p` in a finite
additive group equals `Nat.totient (addOrderOf p)`. -/
theorem card_generators_zmultiples [Finite G] (p : G) :
    Nat.card {q : G // AddSubgroup.zmultiples q = AddSubgroup.zmultiples p} =
      Nat.totient (addOrderOf p) := by
  classical
  let d := addOrderOf p
  let s : Finset ℕ := (Finset.range d).filter d.Coprime
  have hs_card : Nat.card s = Nat.totient d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; rfl
  rw [← hs_card]
  refine Nat.card_congr (Equiv.ofBijective
    (fun r : s ↦ ⟨r.val • p, (zmultiples_eq_zmultiples_iff_exists_coprime_nsmul.mpr
      ⟨r.val, (Finset.mem_filter.mp r.property).2.symm, rfl⟩).symm⟩) ⟨?_, ?_⟩).symm
  · intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
    have h1 : r₁ < d := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have h2 : r₂ < d := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    have hmod : r₁ ≡ r₂ [MOD d] := nsmul_eq_nsmul_iff_modEq.mp (congrArg Subtype.val heq)
    have hEq : r₁ = r₂ := by rw [← Nat.mod_eq_of_lt h1, ← Nat.mod_eq_of_lt h2]; exact hmod
    exact Subtype.ext hEq
  · rintro ⟨q, hq⟩
    obtain ⟨r, hr_lt, hcop, rfl⟩ := zmultiples_eq_zmultiples_iff_exists_lt_coprime_nsmul.mp hq.symm
    exact ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hcop.symm⟩⟩, rfl⟩

variable (G) in
/-- The generator-equivalence setoid on an additive group, identifying elements that generate
the same cyclic subgroup. -/
def sameZMultiplesSetoid : Setoid G where
  r p q := AddSubgroup.zmultiples p = AddSubgroup.zmultiples q
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

variable (G) in
theorem sameZMultiplesSetoid_def :
    sameZMultiplesSetoid G =
      ⟨fun p q ↦ AddSubgroup.zmultiples p = AddSubgroup.zmultiples q,
        ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩ := (rfl)

@[simp, grind =]
theorem sameZMultiplesSetoid_r {p q : G} :
    (sameZMultiplesSetoid G).r p q ↔ AddSubgroup.zmultiples p = AddSubgroup.zmultiples q :=
  (Iff.rfl)

variable (G) in
/-- Canonical bijection between the quotient of an additive group by generator equivalence and
its set of cyclic subgroups. -/
noncomputable def quotientSameZMultiplesEquivCyclic :
    Quotient (sameZMultiplesSetoid G) ≃ {H : AddSubgroup G // IsAddCyclic H} where
  toFun := Quotient.lift (fun g ↦ ⟨AddSubgroup.zmultiples g, inferInstance⟩)
    (fun _ _ h ↦ Subtype.ext h)
  invFun H := Quotient.mk (sameZMultiplesSetoid G)
    ((AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H.val).mp H.property).choose
  left_inv q := Quotient.inductionOn q fun g ↦ Quotient.sound
    ((AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq
      (AddSubgroup.zmultiples g)).mp inferInstance).choose_spec
  right_inv H := Subtype.ext
    ((AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H.val).mp H.property).choose_spec

@[simp, grind =]
theorem quotientSameZMultiplesEquivCyclic_mk (g : G) :
    quotientSameZMultiplesEquivCyclic G (Quotient.mk (sameZMultiplesSetoid G) g) =
      ⟨AddSubgroup.zmultiples g, inferInstance⟩ := (rfl)

@[simp, grind =]
theorem quotientSameZMultiplesEquivCyclic_symm_zmultiples (g : G) :
    (quotientSameZMultiplesEquivCyclic G).symm ⟨AddSubgroup.zmultiples g, inferInstance⟩ =
      Quotient.mk (sameZMultiplesSetoid G) g := by
  rw [← quotientSameZMultiplesEquivCyclic_mk g]
  exact (quotientSameZMultiplesEquivCyclic G).symm_apply_apply _

end GeneratorEquiv

end AddCommGroup

namespace ZMod

/-! ### 2. Element orders and subgroup-divisor order isomorphism in `ZMod` -/

/-- The additive order of `k : ZMod N` equals `N / Nat.gcd k.val N`. -/
theorem addOrderOf_eq_div_gcd {N : ℕ} [NeZero N] (k : ZMod N) :
    addOrderOf k = N / Nat.gcd k.val N := by
  have hk := ZMod.addOrderOf_coe k.val (NeZero.ne N)
  rwa [ZMod.natCast_zmod_val, Nat.gcd_comm] at hk

/-- The additive order of `(k, l) : ZMod N₁ × ZMod N₂` equals
`Nat.lcm (N₁ / Nat.gcd k.val N₁) (N₂ / Nat.gcd l.val N₂)`. -/
theorem addOrderOf_prod_eq_lcm {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (k : ZMod N₁) (l : ZMod N₂) :
    addOrderOf (k, l) = Nat.lcm (N₁ / Nat.gcd k.val N₁) (N₂ / Nat.gcd l.val N₂) := by
  rw [Prod.addOrderOf_mk, addOrderOf_eq_div_gcd, addOrderOf_eq_div_gcd]

private lemma card_addSubgroup_dvd {N : ℕ} [NeZero N] (H : AddSubgroup (ZMod N)) :
    Nat.card H ∣ N := by
  have h := AddSubgroup.card_dvd_of_le (le_top : H ≤ ⊤)
  rwa [AddSubgroup.card_top, Nat.card_eq_fintype_card (α := ZMod N), ZMod.card] at h

private lemma natCard_zmultiples_div {N d : ℕ} [NeZero N] (hd : d ∣ N) :
    Nat.card (AddSubgroup.zmultiples ((N / d : ℕ) : ZMod N)) = d := by
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe (N / d) (NeZero.ne N),
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd), Nat.div_div_self hd (NeZero.ne N)]

private lemma eq_zmultiples_div_natCard {N : ℕ} [NeZero N] (H : AddSubgroup (ZMod N)) :
    H = AddSubgroup.zmultiples ((N / Nat.card H : ℕ) : ZMod N) := by
  have hd : Nat.card H ∣ N := card_addSubgroup_dvd H
  refine AddSubgroup.eq_of_le_of_card_ge (fun x hx ↦ ?_) (by rw [natCard_zmultiples_div hd])
  have hkill : (Nat.card H) • x = 0 :=
    congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨x, hx⟩ : H)))
  have hcast : ((Nat.card H * x.val : ℕ) : ZMod N) = 0 := by
    simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hkill
  have hdvd : Nat.card H * (N / Nat.card H) ∣ Nat.card H * x.val := by
    rw [Nat.mul_div_cancel' hd]; exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  obtain ⟨m, hm⟩ := (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp hdvd
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨(m : ℤ), by
    rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hm, ZMod.natCast_zmod_val]⟩

/-- Order isomorphism between `AddSubgroup (ZMod N)` ordered by inclusion and `{d : ℕ // d ∣ N}`
ordered by divisibility, sending a subgroup `H` to its cardinality `Nat.card H` and a divisor
`d ∣ N` to `AddSubgroup.zmultiples ((N / d : ℕ) : ZMod N)`. -/
noncomputable def addSubgroupOrderIsoDivisors (N : ℕ) [NeZero N] :
    ((· ≤ ·) : AddSubgroup (ZMod N) → AddSubgroup (ZMod N) → Prop) ≃r
      (fun a b : {d : ℕ // d ∣ N} ↦ a.val ∣ b.val) where
  toFun H := ⟨Nat.card H, card_addSubgroup_dvd H⟩
  invFun d := AddSubgroup.zmultiples ((N / d.val : ℕ) : ZMod N)
  left_inv H := (eq_zmultiples_div_natCard H).symm
  right_inv d := Subtype.ext (natCard_zmultiples_div d.property)
  map_rel_iff' {H₁ H₂} := by
    refine ⟨fun hdvd ↦ ?_, AddSubgroup.card_dvd_of_le⟩
    change Nat.card H₁ ∣ Nat.card H₂ at hdvd
    obtain ⟨k, hk⟩ := hdvd
    have hdiv : N / Nat.card H₁ = k * (N / Nat.card H₂) :=
      Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H₁)) <| by
        rw [Nat.mul_div_cancel' (card_addSubgroup_dvd H₁), ← mul_assoc, ← hk,
          Nat.mul_div_cancel' (card_addSubgroup_dvd H₂)]
    rw [eq_zmultiples_div_natCard H₁, eq_zmultiples_div_natCard H₂, AddSubgroup.zmultiples_le]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨(k : ℤ), by
      rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← hdiv]⟩

@[simp, grind =]
theorem addSubgroupOrderIsoDivisors_apply_val {N : ℕ} [NeZero N] (H : AddSubgroup (ZMod N)) :
    (addSubgroupOrderIsoDivisors N H).val = Nat.card H := (rfl)

@[simp, grind =]
theorem addSubgroupOrderIsoDivisors_symm_apply {N : ℕ} [NeZero N] (d : {d : ℕ // d ∣ N}) :
    (addSubgroupOrderIsoDivisors N).symm d = AddSubgroup.zmultiples ((N / d.val : ℕ) : ZMod N) :=
  (rfl)

/-- Subgroups of `ZMod N` satisfy `H ≤ K` if and only if `Nat.card H ∣ Nat.card K`. -/
theorem le_addSubgroup_iff_natCard_dvd {N : ℕ} [NeZero N] {H K : AddSubgroup (ZMod N)} :
    H ≤ K ↔ Nat.card H ∣ Nat.card K :=
  ((addSubgroupOrderIsoDivisors N).map_rel_iff).symm

/-- For divisors `d₁, d₂ ∣ N`, `⟨N / d₁⟩ ≤ ⟨N / d₂⟩` in `ZMod N` if and only if `d₁ ∣ d₂`. -/
theorem zmultiples_div_le_zmultiples_div_iff {N d₁ d₂ : ℕ} [NeZero N]
    (hd₁ : d₁ ∣ N) (hd₂ : d₂ ∣ N) :
    AddSubgroup.zmultiples ((N / d₁ : ℕ) : ZMod N) ≤
      AddSubgroup.zmultiples ((N / d₂ : ℕ) : ZMod N) ↔ d₁ ∣ d₂ := by
  rw [le_addSubgroup_iff_natCard_dvd, natCard_zmultiples_div hd₁, natCard_zmultiples_div hd₂]

private lemma eq_of_natCard_eq {N : ℕ} [NeZero N] {H K : AddSubgroup (ZMod N)}
    (h : Nat.card H = Nat.card K) : H = K :=
  le_antisymm (le_addSubgroup_iff_natCard_dvd.mpr h.dvd)
    (le_addSubgroup_iff_natCard_dvd.mpr h.symm.dvd)

/-- In `ZMod N`, `H ⋖ K` holds if and only if `Nat.card K = r * Nat.card H` for a prime `r`. -/
theorem covBy_addSubgroup_iff {N : ℕ} [NeZero N] {H K : AddSubgroup (ZMod N)} :
    H ⋖ K ↔ ∃ r : ℕ, r.Prime ∧ Nat.card K = r * Nat.card H := by
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hK_pos : 0 < Nat.card K := Nat.card_pos
  have hlt_of_mul {A B : AddSubgroup (ZMod N)} {k : ℕ} (hk : 1 < k)
      (h : Nat.card B = Nat.card A * k) : A < B :=
    lt_of_le_of_ne (le_addSubgroup_iff_natCard_dvd.mpr ⟨k, h⟩) fun heq ↦ by
      have h1 := congrArg (fun S : AddSubgroup (ZMod N) ↦ Nat.card S) heq
      rw [h] at h1
      have : k = 1 := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := A)) (by simpa using h1.symm)
      omega
  constructor
  · intro hcov
    obtain ⟨m, hm⟩ := le_addSubgroup_iff_natCard_dvd.mp hcov.lt.le
    have hm_gt : 1 < m := by
      rcases Nat.lt_trichotomy m 1 with h0 | rfl | hgt
      · rw [Nat.lt_one_iff.mp h0, mul_zero] at hm; exact absurd hm hK_pos.ne'
      · exact absurd (eq_of_natCard_eq (by rw [hm, mul_one])) hcov.lt.ne
      · exact hgt
    refine ⟨m, Nat.prime_def_lt'.mpr ⟨hm_gt, fun a ha2 ham ⟨b, hb⟩ ↦ ?_⟩, by rw [hm, mul_comm]⟩
    have hb_gt : 1 < b := by
      by_contra hle; have hb1 : b = 0 ∨ b = 1 := by omega
      rcases hb1 with rfl | rfl <;> [omega; exact ham.ne (by omega)]
    have hM_dvd : Nat.card H * a ∣ N :=
      dvd_trans ⟨b, by rw [hm, hb, mul_assoc]⟩ (card_addSubgroup_dvd K)
    let M := (addSubgroupOrderIsoDivisors N).symm ⟨Nat.card H * a, hM_dvd⟩
    have hM_card : Nat.card M = Nat.card H * a := natCard_zmultiples_div hM_dvd
    exact hcov.2 (hlt_of_mul (by omega) hM_card)
      (hlt_of_mul hb_gt (by rw [hM_card, mul_assoc, ← hb, ← hm]))
  · rintro ⟨r, hr, hcard⟩
    refine ⟨hlt_of_mul hr.one_lt (by rw [hcard, mul_comm]), fun M hHM hMK ↦ ?_⟩
    obtain ⟨a, ha⟩ := le_addSubgroup_iff_natCard_dvd.mp hHM.le
    obtain ⟨b, hb⟩ := le_addSubgroup_iff_natCard_dvd.mp hMK.le
    have hab : a * b = r := Nat.eq_of_mul_eq_mul_left hH_pos <| by
      rw [← mul_assoc, ← ha, ← hb, hcard, mul_comm]
    rcases (Nat.dvd_prime hr).mp ⟨b, hab.symm⟩ with rfl | rfl
    · exact hHM.ne (eq_of_natCard_eq (by rw [ha, mul_one]))
    · have hb1 : b = 1 := Nat.eq_of_mul_eq_mul_left hr.pos (by simpa using hab)
      exact hMK.ne (eq_of_natCard_eq (by rw [hb, hb1, mul_one]))

/-- For divisors `d₁, d₂ ∣ N`, `⟨N / d₁⟩ ⋖ ⟨N / d₂⟩` in `ZMod N` if and only if `d₂ = r * d₁`
for some prime `r`. -/
theorem zmultiples_div_covBy_zmultiples_div_iff {N d₁ d₂ : ℕ} [NeZero N]
    (hd₁ : d₁ ∣ N) (hd₂ : d₂ ∣ N) :
    AddSubgroup.zmultiples ((N / d₁ : ℕ) : ZMod N) ⋖
      AddSubgroup.zmultiples ((N / d₂ : ℕ) : ZMod N) ↔
      ∃ r : ℕ, r.Prime ∧ d₂ = r * d₁ := by
  rw [covBy_addSubgroup_iff, natCard_zmultiples_div hd₁, natCard_zmultiples_div hd₂]

end ZMod

namespace AddCommGroup

section CovByZMultiples

variable {G : Type*} [AddGroup G] [Finite G]

/-- In a finite additive group, a subgroup `H` is covered by `AddSubgroup.zmultiples p` if and
only if `H = AddSubgroup.zmultiples (r • p)` for some prime factor `r` of `addOrderOf p`. -/
theorem covBy_zmultiples_iff_exists_primeFactors {H : AddSubgroup G} {p : G} :
    H ⋖ AddSubgroup.zmultiples p ↔
      ∃ r ∈ (addOrderOf p).primeFactors, H = AddSubgroup.zmultiples (r • p) := by
  set n := addOrderOf p
  have hn_pos : 0 < n := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite p)
  have : NeZero n := ⟨hn_pos.ne'⟩
  let P := AddSubgroup.zmultiples p
  have hP_card : Nat.card P = n := Nat.card_zmultiples p
  have hgen : ∀ x : P, x ∈ AddSubgroup.zmultiples (⟨p, AddSubgroup.mem_zmultiples p⟩ : P) :=
    fun ⟨_, hx⟩ ↦ let ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      AddSubgroup.mem_zmultiples_iff.mpr ⟨k, Subtype.ext hk⟩
  let e : ZMod n ≃+ P := zmodAddEquivOfGenerator hgen hP_card
  let φ : ZMod n →+ G := P.subtype.comp e.toAddMonoidHom
  have hφ_inj : Function.Injective φ := P.subtype_injective.comp e.injective
  have hmap_inj : Function.Injective (AddSubgroup.map φ) := fun A B h ↦ by
    ext a
    constructor <;> intro ha
    · obtain ⟨b, hb, hba⟩ := show φ a ∈ AddSubgroup.map φ B from h ▸ ⟨a, ha, rfl⟩
      exact hφ_inj hba ▸ hb
    · obtain ⟨b, hb, hba⟩ := show φ a ∈ AddSubgroup.map φ A from h.symm ▸ ⟨a, ha, rfl⟩
      exact hφ_inj hba ▸ hb
  have hmap_top : AddSubgroup.map φ ⊤ = P := by
    ext x; exact ⟨fun ⟨a, _, hx⟩ ↦ hx ▸ (e a).property, fun hx ↦ ⟨e.symm ⟨x, hx⟩, trivial,
      by simp [φ]⟩⟩
  have hmap_comap (K : AddSubgroup G) (hK : K ≤ P) :
      AddSubgroup.map φ (AddSubgroup.comap φ K) = K := by
    ext x
    exact ⟨fun ⟨a, ha, hx⟩ ↦ hx ▸ ha,
      fun hx ↦ ⟨e.symm ⟨x, hK hx⟩, by simpa [φ] using hx, by simp [φ]⟩⟩
  have hmap_zmultiples (k : ℕ) :
      AddSubgroup.map φ (AddSubgroup.zmultiples (k : ZMod n)) = AddSubgroup.zmultiples (k • p) := by
    rw [AddMonoidHom.map_zmultiples]
    have h1 := congrArg Subtype.val (zmodAddEquivOfGenerator_apply_intCast hgen hP_card (k : ℤ))
    exact congrArg AddSubgroup.zmultiples (by simpa [φ, e, natCast_zsmul] using h1)
  have hcov_iff (A : AddSubgroup (ZMod n)) :
      AddSubgroup.map φ A ⋖ P ↔ A ⋖ (⊤ : AddSubgroup (ZMod n)) := by
    refine ⟨fun hcov ↦ ⟨lt_of_le_of_ne le_top fun h ↦ hcov.lt.ne (by rw [h, hmap_top]),
      fun M hAM hMt ↦ hcov.2
        (lt_of_le_of_ne (AddSubgroup.map_mono hAM.le) fun h ↦ hAM.ne (hmap_inj h))
        (lt_of_le_of_ne (hmap_top ▸ AddSubgroup.map_mono le_top)
          fun h ↦ hMt.ne (hmap_inj (h.trans hmap_top.symm)))⟩, fun hcov ↦ ?_⟩
    refine ⟨lt_of_le_of_ne (hmap_top ▸ AddSubgroup.map_mono le_top)
      fun h ↦ hcov.lt.ne (hmap_inj (h.trans hmap_top.symm)), fun M hAM hMP ↦ ?_⟩
    have hM : AddSubgroup.map φ (AddSubgroup.comap φ M) = M := hmap_comap M hMP.le
    exact hcov.2
      (lt_of_le_of_ne (fun a ha ↦ hAM.le ⟨a, ha, rfl⟩) fun h ↦ hAM.ne (by rw [h, hM]))
      (lt_of_le_of_ne le_top fun h ↦ hMP.ne (by rw [← hM, h, hmap_top]))
  constructor
  · intro hcov
    have hmapH₀ : AddSubgroup.map φ (AddSubgroup.comap φ H) = H := hmap_comap H hcov.lt.le
    obtain ⟨r, hr_prime, hcard⟩ := ZMod.covBy_addSubgroup_iff.mp
      ((hcov_iff _).mp (hmapH₀.symm ▸ hcov))
    rw [AddSubgroup.card_top, Nat.card_eq_fintype_card, ZMod.card] at hcard
    have hr_dvd : r ∣ n := ⟨Nat.card (AddSubgroup.comap φ H), hcard⟩
    have hH₀_card : Nat.card (AddSubgroup.comap φ H) = n / r :=
      Nat.eq_of_mul_eq_mul_left hr_prime.pos (by rw [← hcard, Nat.mul_div_cancel' hr_dvd])
    have hH₀_eq : AddSubgroup.comap φ H = AddSubgroup.zmultiples (r : ZMod n) := by
      have h1 := (ZMod.addSubgroupOrderIsoDivisors n).symm_apply_apply (AddSubgroup.comap φ H)
      rw [ZMod.addSubgroupOrderIsoDivisors_symm_apply, ZMod.addSubgroupOrderIsoDivisors_apply_val,
        hH₀_card, Nat.div_div_self hr_dvd hn_pos.ne'] at h1
      exact h1.symm
    exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd, hn_pos.ne'⟩,
      by rw [← hmapH₀, hH₀_eq, hmap_zmultiples]⟩
  · rintro ⟨r, hr_mem, rfl⟩
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_dvd : r ∣ n := Nat.dvd_of_mem_primeFactors hr_mem
    rw [← hmap_zmultiples r, hcov_iff, ZMod.covBy_addSubgroup_iff, AddSubgroup.card_top,
      Nat.card_eq_fintype_card, ZMod.card, Nat.card_zmultiples,
      ZMod.addOrderOf_coe r hn_pos.ne', Nat.gcd_eq_right hr_dvd]
    exact ⟨r, hr_prime, (Nat.mul_div_cancel' hr_dvd).symm⟩

/-- In a finite additive group, `AddSubgroup.zmultiples q ⋖ AddSubgroup.zmultiples p` if and only
if `AddSubgroup.zmultiples q = AddSubgroup.zmultiples (r • p)` for some prime factor `r` of
`addOrderOf p`. -/
theorem covBy_zmultiples_iff {p q : G} :
    AddSubgroup.zmultiples q ⋖ AddSubgroup.zmultiples p ↔
      ∃ r ∈ (addOrderOf p).primeFactors,
        AddSubgroup.zmultiples q = AddSubgroup.zmultiples (r • p) :=
  covBy_zmultiples_iff_exists_primeFactors

end CovByZMultiples

end AddCommGroup

namespace ZMod

/-! ### 3. Hampejs–Tóth cyclic subgroup enumeration for `ZMod N₁ × ZMod N₂` -/

private lemma totient_mul_of_dvd {d m : ℕ} (hdm : d ∣ m) :
    Nat.totient (d * m) = d * Nat.totient m := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  have hd : d ≠ 0 := fun h ↦ hm (by simpa [h] using hdm)
  have hpf : (d * m).primeFactors = m.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, mul_eq_zero, not_or]
    exact ⟨fun ⟨hp, hdvd, _, _⟩ ↦ ⟨hp, (hp.dvd_mul.mp hdvd).elim (·.trans hdm) id, hm⟩,
      fun ⟨hp, hdvd, _⟩ ↦ ⟨hp, dvd_mul_of_dvd_right hdvd d, hd, hm⟩⟩
  have hprod_pos : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  apply Nat.eq_of_mul_eq_mul_right hprod_pos
  have h1 := Nat.totient_mul_prod_primeFactors (d * m)
  rw [hpf] at h1
  calc Nat.totient (d * m) * ∏ p ∈ m.primeFactors, p
      = d * (m * ∏ p ∈ m.primeFactors, (p - 1)) := by rw [h1]; ring
    _ = d * Nat.totient m * ∏ p ∈ m.primeFactors, p := by
        rw [← Nat.totient_mul_prod_primeFactors m]; ring

private lemma totient_gcd_mul_totient_lcm (a b : ℕ) :
    Nat.totient (Nat.gcd a b) * Nat.totient (Nat.lcm a b) = Nat.totient a * Nat.totient b := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  have hdvd : Nat.gcd a b ∣ Nat.lcm a b := (Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b)
  apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha))
  calc Nat.totient (Nat.gcd a b) * Nat.totient (Nat.lcm a b) * Nat.gcd a b
      = Nat.totient (Nat.gcd a b) * (Nat.gcd a b * Nat.totient (Nat.lcm a b)) := by ring
    _ = Nat.totient (Nat.gcd a b) * Nat.totient (a * b) := by
        rw [← totient_mul_of_dvd hdvd, Nat.gcd_mul_lcm]
    _ = Nat.totient a * Nat.totient b * Nat.gcd a b := Nat.totient_gcd_mul_totient_mul a b

private lemma addOrderOf_fst_snd_eq_of_zmultiples_eq {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {p q : ZMod N₁ × ZMod N₂} (h : AddSubgroup.zmultiples p = AddSubgroup.zmultiples q) :
    addOrderOf p.1 = addOrderOf q.1 ∧ addOrderOf p.2 = addOrderOf q.2 := by
  obtain ⟨r, hcop, rfl⟩ := AddCommGroup.zmultiples_eq_zmultiples_iff_exists_coprime_nsmul.mp h
  exact ⟨(hcop.symm.coprime_dvd_left (by rw [Prod.addOrderOf]; exact Nat.dvd_lcm_left _ _)
      |>.addOrderOf_nsmul).symm,
    (hcop.symm.coprime_dvd_left (by rw [Prod.addOrderOf]; exact Nat.dvd_lcm_right _ _)
      |>.addOrderOf_nsmul).symm⟩

private lemma finite_addSubgroup_of_finite (G : Type*) [AddGroup G] [Finite G] :
    Finite (AddSubgroup G) :=
  Finite.of_injective (fun H : AddSubgroup G ↦ (H : Set G)) SetLike.coe_injective

private lemma natCard_eq_sum_fiber {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α = ∑ b : β, Nat.card {a : α // f a = b} := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let e : α ≃ Σ b : β, {a : α // f a = b} :=
    ⟨fun a ↦ ⟨f a, ⟨a, rfl⟩⟩, fun ⟨_, ⟨a, _⟩⟩ ↦ a, fun _ ↦ rfl,
      fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card]

/-- Cell-level cyclic subgroup count in `ZMod N₁ × ZMod N₂`: for divisors `D₁ ∈ N₁.divisors` and
`D₂ ∈ N₂.divisors`, the number of cyclic subgroups `⟨(k, l)⟩` with `addOrderOf k = D₁` and
`addOrderOf l = D₂` equals `Nat.totient (Nat.gcd D₁ D₂)`. -/
theorem natCard_cyclicAddSubgroup_prod_cell {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {D₁ D₂ : ℕ} (hD₁ : D₁ ∈ N₁.divisors) (hD₂ : D₂ ∈ N₂.divisors) :
    Nat.card {H : AddSubgroup (ZMod N₁ × ZMod N₂) //
        ∃ k l, addOrderOf k = D₁ ∧ addOrderOf l = D₂ ∧ H = AddSubgroup.zmultiples (k, l)} =
      Nat.totient (Nat.gcd D₁ D₂) := by
  classical
  have : Finite (AddSubgroup (ZMod N₁ × ZMod N₂)) :=
    finite_addSubgroup_of_finite (ZMod N₁ × ZMod N₂)
  let Cell := {H : AddSubgroup (ZMod N₁ × ZMod N₂) //
    ∃ k l, addOrderOf k = D₁ ∧ addOrderOf l = D₂ ∧ H = AddSubgroup.zmultiples (k, l)}
  let Elem := {p : ZMod N₁ × ZMod N₂ // addOrderOf p.1 = D₁ ∧ addOrderOf p.2 = D₂}
  have : Fintype Cell := Fintype.ofFinite Cell
  have hElem_card : Nat.card Elem = Nat.totient D₁ * Nat.totient D₂ := by
    let e : Elem ≃ {k : ZMod N₁ // addOrderOf k = D₁} × {l : ZMod N₂ // addOrderOf l = D₂} :=
      ⟨fun ⟨⟨k, l⟩, hk, hl⟩ ↦ (⟨k, hk⟩, ⟨l, hl⟩), fun ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ ↦ ⟨(k, l), hk, hl⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_subtype, Fintype.card_subtype,
      IsAddCyclic.card_addOrderOf_eq_totient (by rw [ZMod.card]; exact Nat.dvd_of_mem_divisors hD₁),
      IsAddCyclic.card_addOrderOf_eq_totient (by rw [ZMod.card]; exact Nat.dvd_of_mem_divisors hD₂)]
  let π : Elem → Cell :=
    fun p ↦ ⟨AddSubgroup.zmultiples p.val, p.val.1, p.val.2, p.property.1, p.property.2, rfl⟩
  have hfiber (H : Cell) : Nat.card {p : Elem // π p = H} = Nat.totient (Nat.lcm D₁ D₂) := by
    rcases H with ⟨H, k, l, hk, hl, hH⟩
    have hord : addOrderOf (k, l) = Nat.lcm D₁ D₂ := by rw [Prod.addOrderOf_mk, hk, hl]
    rw [← hord, ← AddCommGroup.card_generators_zmultiples (k, l)]
    refine Nat.card_congr
      ⟨fun ⟨⟨p, _⟩, hp⟩ ↦ ⟨p, by simpa [π, hH] using congrArg Subtype.val hp⟩,
       fun ⟨p, hp⟩ ↦
         ⟨⟨p, let ⟨h1, h2⟩ := addOrderOf_fst_snd_eq_of_zmultiples_eq hp
              ⟨h1.trans hk, h2.trans hl⟩⟩, Subtype.ext (by simpa [π, hH] using hp)⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum : Nat.card Elem = Nat.card Cell * Nat.totient (Nat.lcm D₁ D₂) := by
    rw [natCard_eq_sum_fiber π]; simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have htot_pos : 0 < Nat.totient (Nat.lcm D₁ D₂) :=
    Nat.totient_pos.mpr (Nat.lcm_pos (Nat.pos_of_mem_divisors hD₁) (Nat.pos_of_mem_divisors hD₂))
  exact Nat.eq_of_mul_eq_mul_right htot_pos
    (by rw [← hsum, hElem_card, totient_gcd_mul_totient_lcm])

/-- **Hampejs–Tóth cyclic subgroup enumeration theorem**: for positive integers `N₁, N₂`, the
number of cyclic subgroups of `ZMod N₁ × ZMod N₂` equals
`∑ a ∈ N₁.divisors, ∑ b ∈ N₂.divisors, Nat.totient (Nat.gcd a b)`. -/
theorem natCard_cyclicAddSubgroup_prod (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] :
    Nat.card {H : AddSubgroup (ZMod N₁ × ZMod N₂) // IsAddCyclic H} =
      ∑ a ∈ N₁.divisors, ∑ b ∈ N₂.divisors, Nat.totient (Nat.gcd a b) := by
  classical
  have : Finite (AddSubgroup (ZMod N₁ × ZMod N₂)) :=
    finite_addSubgroup_of_finite (ZMod N₁ × ZMod N₂)
  let Cyc := {H : AddSubgroup (ZMod N₁ × ZMod N₂) // IsAddCyclic H}
  let Idx := (N₁.divisors ×ˢ N₂.divisors : Finset (ℕ × ℕ))
  let cellOf (H : Cyc) : Idx :=
    let g := ((AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H.val).mp H.property).choose
    ⟨(addOrderOf g.1, addOrderOf g.2), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨by have h := addOrderOf_dvd_card (x := g.1); rwa [ZMod.card] at h,
          NeZero.ne N₁⟩,
       Nat.mem_divisors.mpr ⟨by have h := addOrderOf_dvd_card (x := g.2); rwa [ZMod.card] at h,
          NeZero.ne N₂⟩⟩⟩
  have hcellOf_spec (H : Cyc) (k : ZMod N₁) (l : ZMod N₂)
      (hH : H.val = AddSubgroup.zmultiples (k, l)) :
      (cellOf H).val = (addOrderOf k, addOrderOf l) := by
    have hg := ((AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H.val).mp H.property).choose_spec
    have ⟨h1, h2⟩ := addOrderOf_fst_snd_eq_of_zmultiples_eq (hg.trans hH)
    exact Prod.ext h1 h2
  have hfiber (d : Idx) :
      Nat.card {H : Cyc // cellOf H = d} = Nat.totient (Nat.gcd d.val.1 d.val.2) := by
    have hd := Finset.mem_product.mp d.property
    rw [← natCard_cyclicAddSubgroup_prod_cell hd.1 hd.2]
    refine Nat.card_congr
      ⟨fun ⟨H, hHd⟩ ↦
        let g := ((AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H.val).mp H.property).choose
        let hg :=
          ((AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H.val).mp H.property).choose_spec
        have hpair : (addOrderOf g.1, addOrderOf g.2) = d.val := congrArg Subtype.val hHd
        ⟨H.val, g.1, g.2, congrArg Prod.fst hpair, congrArg Prod.snd hpair, hg.symm⟩,
       fun ⟨H, hH⟩ ↦
        ⟨⟨H, (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).mpr
            (let ⟨k, l, _, _, hEq⟩ := hH; ⟨(k, l), hEq.symm⟩)⟩,
          Subtype.ext (by
            obtain ⟨k, l, hk, hl, hEq⟩ := hH; rw [hcellOf_spec _ k l hEq, hk, hl])⟩,
       fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [natCard_eq_sum_fiber cellOf]; simp_rw [hfiber]
  rw [Finset.sum_coe_sort (N₁.divisors ×ˢ N₂.divisors) (fun ab ↦ Nat.totient (Nat.gcd ab.1 ab.2)),
    Finset.sum_product]

/-- The quotient of `ZMod N₁ × ZMod N₂` by cyclic generator equivalence has cardinality
`∑ a ∈ N₁.divisors, ∑ b ∈ N₂.divisors, Nat.totient (Nat.gcd a b)`. -/
theorem natCard_quotient_sameZMultiples_prod (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂] :
    Nat.card (Quotient (AddCommGroup.sameZMultiplesSetoid (ZMod N₁ × ZMod N₂))) =
      ∑ a ∈ N₁.divisors, ∑ b ∈ N₂.divisors, Nat.totient (Nat.gcd a b) := by
  rw [Nat.card_congr (AddCommGroup.quotientSameZMultiplesEquivCyclic (ZMod N₁ × ZMod N₂)),
    natCard_cyclicAddSubgroup_prod]

/-! ### 4. Closed-form specializations -/

/-- When `N₁` and `N₂` are coprime positive integers, the number of cyclic subgroups of
`ZMod N₁ × ZMod N₂` equals `N₁.divisors.card * N₂.divisors.card`. -/
theorem natCard_cyclicAddSubgroup_prod_of_coprime {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (hcop : Nat.Coprime N₁ N₂) :
    Nat.card {H : AddSubgroup (ZMod N₁ × ZMod N₂) // IsAddCyclic H} =
      N₁.divisors.card * N₂.divisors.card := by
  rw [natCard_cyclicAddSubgroup_prod]
  calc ∑ a ∈ N₁.divisors, ∑ b ∈ N₂.divisors, Nat.totient (Nat.gcd a b)
      = ∑ _ ∈ N₁.divisors, ∑ _ ∈ N₂.divisors, 1 :=
        Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by
          rw [((hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
            (Nat.dvd_of_mem_divisors hb)).gcd_eq_one, Nat.totient_one]
    _ = N₁.divisors.card * N₂.divisors.card := by simp [Finset.sum_const]

private lemma sum_divisors_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) (f g h : ℕ → ℕ)
    (hfg : ∀ a ∈ m.divisors, ∀ b ∈ n.divisors, f (a * b) = g a * h b) :
    ∑ d ∈ (m * n).divisors, f d = (∑ a ∈ m.divisors, g a) * ∑ b ∈ n.divisors, h b := by
  rw [hcop.divisors_mul, Finset.sum_map, Finset.sum_mul_sum]
  change ∑ x ∈ (m.divisors ×ˢ n.divisors).attach, f (x.val.1 * x.val.2) = _
  rw [Finset.sum_congr rfl fun x _ ↦
      hfg x.val.1 (Finset.mem_product.mp x.property).1 x.val.2 (Finset.mem_product.mp x.property).2,
    Finset.sum_attach (m.divisors ×ˢ n.divisors) (fun x ↦ g x.1 * h x.2), Finset.sum_product]

private lemma gcd_mul_dvd_mul_gcd (k b b' : ℕ) :
    Nat.gcd k (b * b') ∣ Nat.gcd k b * Nat.gcd k b' := by
  set d := Nat.gcd k (b * b')
  rcases eq_or_ne d 0 with hd0 | hd0
  · obtain ⟨rfl, hbb⟩ := Nat.gcd_eq_zero_iff.mp hd0
    rcases mul_eq_zero.mp hbb with rfl | rfl <;> simp
  set g := Nat.gcd d b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero hd0)
  have hgd : g ∣ d := Nat.gcd_dvd_left d b
  have hgb : g ∣ b := Nat.gcd_dvd_right d b
  have hdvd_bb' : g * (d / g) ∣ g * ((b / g) * b') := by
    rw [Nat.mul_div_cancel' hgd, ← mul_assoc, Nat.mul_div_cancel' hgb]
    exact Nat.gcd_dvd_right k (b * b')
  have hd1_b' : d / g ∣ b' :=
    (Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_left
      ((Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd_bb')
  rw [← Nat.mul_div_cancel' hgd]
  exact mul_dvd_mul (Nat.dvd_gcd (hgd.trans (Nat.gcd_dvd_left _ _)) hgb)
    (Nat.dvd_gcd ((Nat.div_dvd_of_dvd hgd).trans (Nat.gcd_dvd_left _ _)) hd1_b')

private lemma gcd_mul_mul_of_coprime {a a' b b' : ℕ}
    (hab' : Nat.Coprime a b') (ha'b : Nat.Coprime a' b) :
    Nat.gcd (a * a') (b * b') = Nat.gcd a b * Nat.gcd a' b' := by
  apply Nat.dvd_antisymm
  · rw [← ha'b.gcd_mul_right_cancel a,
      ← (by rw [mul_comm a a']; exact hab'.gcd_mul_right_cancel a' :
        Nat.gcd (a * a') b' = Nat.gcd a' b')]
    exact gcd_mul_dvd_mul_gcd (a * a') b b'
  · exact Nat.dvd_gcd (mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left a' b'))
      (mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right a' b'))

private def diagTotientSum (N : ℕ) : ℕ :=
  ∑ a ∈ N.divisors, ∑ b ∈ N.divisors, Nat.totient (Nat.gcd a b)

private def diagOmegaSum (N : ℕ) : ℕ :=
  ∑ d ∈ N.divisors, d * 2 ^ (N / d).primeFactors.card

private lemma diagTotientSum_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    diagTotientSum (m * n) = diagTotientSum m * diagTotientSum n := by
  unfold diagTotientSum
  refine sum_divisors_mul_of_coprime hcop
    (fun a ↦ ∑ b ∈ (m * n).divisors, Nat.totient (Nat.gcd a b))
    (fun a ↦ ∑ b ∈ m.divisors, Nat.totient (Nat.gcd a b))
    (fun a' ↦ ∑ b' ∈ n.divisors, Nat.totient (Nat.gcd a' b')) fun a ha a' ha' ↦ ?_
  refine sum_divisors_mul_of_coprime hcop (fun b ↦ Nat.totient (Nat.gcd (a * a') b))
    (fun b ↦ Nat.totient (Nat.gcd a b)) (fun b' ↦ Nat.totient (Nat.gcd a' b')) fun b hb b' hb' ↦ ?_
  have hab' := (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hb')
  have ha'b := (hcop.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors ha')).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hb)
  have hgcop := (hcop.coprime_dvd_left ((Nat.gcd_dvd_left a b).trans (Nat.dvd_of_mem_divisors ha)))
    |>.coprime_dvd_right ((Nat.gcd_dvd_left a' b').trans (Nat.dvd_of_mem_divisors ha'))
  rw [gcd_mul_mul_of_coprime hab' ha'b, Nat.totient_mul hgcop]

private lemma diagOmegaSum_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    diagOmegaSum (m * n) = diagOmegaSum m * diagOmegaSum n := by
  unfold diagOmegaSum
  refine sum_divisors_mul_of_coprime hcop (fun d ↦ d * 2 ^ (m * n / d).primeFactors.card)
    (fun a ↦ a * 2 ^ (m / a).primeFactors.card) (fun b ↦ b * 2 ^ (n / b).primeFactors.card)
    fun a ha b hb ↦ ?_
  have ham := Nat.dvd_of_mem_divisors ha
  have hbn := Nat.dvd_of_mem_divisors hb
  have hma_ne := (Nat.div_ne_zero_iff_of_dvd ham).mpr
    ⟨Nat.ne_zero_of_mem_divisors ha, (Nat.pos_of_mem_divisors ha).ne'⟩
  have hnb_ne := (Nat.div_ne_zero_iff_of_dvd hbn).mpr
    ⟨Nat.ne_zero_of_mem_divisors hb, (Nat.pos_of_mem_divisors hb).ne'⟩
  have hqcop := (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd ham)).coprime_dvd_right
    (Nat.div_dvd_of_dvd hbn)
  have hdisj : Disjoint (m / a).primeFactors (n / b).primeFactors :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦ (Nat.prime_of_mem_primeFactors hp1).not_dvd_one
      (hqcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp1) (Nat.dvd_of_mem_primeFactors hp2))
  rw [Nat.mul_div_mul_comm ham hbn, Nat.primeFactors_mul hma_ne hnb_ne,
    Finset.card_union_of_disjoint hdisj, pow_add]; ring

private lemma diagTotientSum_prime_pow_succ {p : ℕ} (hp : p.Prime) (α : ℕ) :
    diagTotientSum (p ^ (α + 1)) = diagTotientSum (p ^ α) + p ^ α + p ^ (α + 1) := by
  unfold diagTotientSum; simp only [Nat.sum_divisors_prime_pow hp]
  have hborder : ∑ i ∈ Finset.range (α + 1), Nat.totient (Nat.gcd (p ^ i) (p ^ (α + 1))) =
      p ^ α := by
    calc ∑ i ∈ Finset.range (α + 1), Nat.totient (Nat.gcd (p ^ i) (p ^ (α + 1)))
        = ∑ i ∈ Finset.range (α + 1), Nat.totient (p ^ i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Nat.gcd_eq_left (Nat.pow_dvd_pow p
              (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))]
      _ = ∑ d ∈ (p ^ α).divisors, Nat.totient d := (Nat.sum_divisors_prime_pow hp).symm
      _ = p ^ α := Nat.sum_totient (p ^ α)
  have hborder' : ∑ j ∈ Finset.range (α + 1), Nat.totient (Nat.gcd (p ^ (α + 1)) (p ^ j)) =
      p ^ α := by simpa only [Nat.gcd_comm] using hborder
  have hinner (i : ℕ) :
      ∑ j ∈ Finset.range (α + 1 + 1), Nat.totient (Nat.gcd (p ^ i) (p ^ j)) =
        (∑ j ∈ Finset.range (α + 1), Nat.totient (Nat.gcd (p ^ i) (p ^ j))) +
          Nat.totient (Nat.gcd (p ^ i) (p ^ (α + 1))) := Finset.sum_range_succ _ _
  have hstep :
      ∑ i ∈ Finset.range (α + 1 + 1), ∑ j ∈ Finset.range (α + 1 + 1),
          Nat.totient (Nat.gcd (p ^ i) (p ^ j)) =
        (∑ i ∈ Finset.range (α + 1), ∑ j ∈ Finset.range (α + 1),
          Nat.totient (Nat.gcd (p ^ i) (p ^ j))) + p ^ α + (p ^ α + Nat.totient (p ^ (α + 1))) := by
    rw [Finset.sum_range_succ]; simp_rw [hinner]
    rw [Finset.sum_add_distrib, hborder, hborder', Nat.gcd_self]
  rw [hstep, Nat.totient_prime_pow_succ hp]
  have hsub : p ^ α + p ^ α * (p - 1) = p ^ (α + 1) := by
    calc p ^ α + p ^ α * (p - 1) = p ^ α * (1 + (p - 1)) := by ring
      _ = p ^ α * p := by rw [Nat.add_sub_of_le hp.one_lt.le]
      _ = p ^ (α + 1) := (pow_succ p α).symm
  omega

private lemma diagOmegaSum_prime_pow_succ {p : ℕ} (hp : p.Prime) (α : ℕ) :
    diagOmegaSum (p ^ (α + 1)) = diagOmegaSum (p ^ α) + p ^ α + p ^ (α + 1) := by
  unfold diagOmegaSum; simp only [Nat.sum_divisors_prime_pow hp]
  have hdiv_pow (m j : ℕ) (hj : j ≤ m) : p ^ m / p ^ j = p ^ (m - j) :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos j) <| by
      rw [Nat.div_mul_cancel (Nat.pow_dvd_pow p hj), ← pow_add, Nat.sub_add_cancel hj]
  have heval (m : ℕ) :
      ∑ j ∈ Finset.range (m + 1), p ^ j * 2 ^ (p ^ m / p ^ j).primeFactors.card =
        (∑ j ∈ Finset.range m, p ^ j * 2) + p ^ m := by
    rw [Finset.sum_range_succ, Nat.div_self (pow_pos hp.pos m), Nat.primeFactors_one,
      Finset.card_empty, pow_zero, mul_one]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt := Finset.mem_range.mp hj
    rw [hdiv_pow m j hlt.le, Nat.primeFactors_prime_pow (Nat.sub_ne_zero_of_lt hlt) hp,
      Finset.card_singleton, pow_one]
  rw [heval (α + 1), heval α, Finset.sum_range_succ]; ring

/-- Diagonal square divisor-totient identity: for every `N : ℕ`,
`∑ a ∈ N.divisors, ∑ b ∈ N.divisors, Nat.totient (Nat.gcd a b) =
  ∑ d ∈ N.divisors, d * 2 ^ (N / d).primeFactors.card`. -/
theorem sum_divisors_totient_gcd_self (N : ℕ) :
    ∑ a ∈ N.divisors, ∑ b ∈ N.divisors, Nat.totient (Nat.gcd a b) =
      ∑ d ∈ N.divisors, d * 2 ^ (N / d).primeFactors.card := by
  change diagTotientSum N = diagOmegaSum N
  induction N using Nat.recOnPrimeCoprime with
  | zero => simp [diagTotientSum, diagOmegaSum]
  | prime_pow p α hp =>
    induction α with
    | zero => simp [diagTotientSum, diagOmegaSum]
    | succ α ih => rw [diagTotientSum_prime_pow_succ hp, diagOmegaSum_prime_pow_succ hp, ih]
  | coprime a b _ _ hcop iha ihb => rw [diagTotientSum_mul hcop, diagOmegaSum_mul hcop, iha, ihb]

/-- For positive `N`, the number of cyclic subgroups of `ZMod N × ZMod N` equals
`∑ d ∈ N.divisors, d * 2 ^ (N / d).primeFactors.card`. -/
theorem natCard_cyclicAddSubgroup_prod_self (N : ℕ) [NeZero N] :
    Nat.card {H : AddSubgroup (ZMod N × ZMod N) // IsAddCyclic H} =
      ∑ d ∈ N.divisors, d * 2 ^ (N / d).primeFactors.card := by
  rw [natCard_cyclicAddSubgroup_prod, sum_divisors_totient_gcd_self]

private lemma prime_pow_formula_add_two {p : ℕ} (hp : p.Prime) (α : ℕ) :
    (p - 1) * diagTotientSum (p ^ α) + 2 = p ^ (α + 1) + p ^ α := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  induction α with
  | zero =>
    have h0 : diagTotientSum (p ^ 0) = 1 := by simp [diagTotientSum]
    rw [h0, mul_one, zero_add, pow_one, pow_zero]; omega
  | succ α ih =>
    rw [diagTotientSum_prime_pow_succ hp]
    have hmul (x : ℕ) : (p - 1) * x + x = p * x := by
      calc (p - 1) * x + x = ((p - 1) + 1) * x := by ring
        _ = p * x := by rw [Nat.sub_add_cancel hp1]
    calc (p - 1) * (diagTotientSum (p ^ α) + p ^ α + p ^ (α + 1)) + 2
        = ((p - 1) * diagTotientSum (p ^ α) + 2) + (p - 1) * p ^ α + (p - 1) * p ^ (α + 1) := by
          ring
      _ = p ^ (α + 1) + ((p - 1) * p ^ α + p ^ α) + (p - 1) * p ^ (α + 1) := by rw [ih]; ring
      _ = ((p - 1) * p ^ (α + 1) + p ^ (α + 1)) + p ^ (α + 1) := by rw [hmul, ← pow_succ']; ring
      _ = p ^ (α + 1 + 1) + p ^ (α + 1) := by rw [hmul, ← pow_succ']

/-- Prime-power square cyclic subgroup count (division-free in `ℕ`): for prime `p` and `α : ℕ`,
`(p - 1) * Nat.card {H : AddSubgroup (ZMod (p ^ α) × ZMod (p ^ α)) // IsAddCyclic H} =
  p ^ (α + 1) + p ^ α - 2`. -/
theorem natCard_cyclicAddSubgroup_prod_prime_pow {p : ℕ} (hp : p.Prime) (α : ℕ) :
    (p - 1) * Nat.card {H : AddSubgroup (ZMod (p ^ α) × ZMod (p ^ α)) // IsAddCyclic H} =
      p ^ (α + 1) + p ^ α - 2 := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  rw [natCard_cyclicAddSubgroup_prod]
  exact Nat.eq_sub_of_add_eq (prime_pow_formula_add_two hp α)

/-- Rational closed form for the prime-power square cyclic subgroup count: for prime `p` and
`α : ℕ`, the number of cyclic subgroups of `ZMod (p ^ α) × ZMod (p ^ α)` equals
`((p : ℚ) ^ (α + 1) + (p : ℚ) ^ α - 2) / ((p : ℚ) - 1)`. -/
theorem natCard_cyclicAddSubgroup_prod_prime_pow_rat {p : ℕ} (hp : p.Prime) (α : ℕ) :
    (Nat.card {H : AddSubgroup (ZMod (p ^ α) × ZMod (p ^ α)) // IsAddCyclic H} : ℚ) =
      ((p : ℚ) ^ (α + 1) + (p : ℚ) ^ α - 2) / ((p : ℚ) - 1) := by
  have : NeZero (p ^ α) := ⟨pow_ne_zero α hp.ne_zero⟩
  have hp_gt : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  rw [eq_div_iff (sub_ne_zero.mpr hp_gt.ne'), natCard_cyclicAddSubgroup_prod]
  have hq : ((p - 1 : ℕ) : ℚ) * (diagTotientSum (p ^ α) : ℚ) + 2 =
      (p : ℚ) ^ (α + 1) + (p : ℚ) ^ α := by exact_mod_cast prime_pow_formula_add_two hp α
  have hsub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by simp [Nat.cast_sub hp.one_lt.le]
  rw [hsub] at hq
  change (diagTotientSum (p ^ α) : ℚ) * ((p : ℚ) - 1) = _
  calc (diagTotientSum (p ^ α) : ℚ) * ((p : ℚ) - 1)
      = ((p : ℚ) - 1) * (diagTotientSum (p ^ α) : ℚ) + 2 - 2 := by ring
    _ = (p : ℚ) ^ (α + 1) + (p : ℚ) ^ α - 2 := by rw [hq]

/-- For any prime `p`, the number of cyclic subgroups of `ZMod p × ZMod p` equals `p + 2`. -/
theorem natCard_cyclicAddSubgroup_prod_prime {p : ℕ} (hp : p.Prime) :
    Nat.card {H : AddSubgroup (ZMod p × ZMod p) // IsAddCyclic H} = p + 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [natCard_cyclicAddSubgroup_prod]
  have h1 := prime_pow_formula_add_two hp 1
  simp only [pow_one] at h1
  change (p - 1) * diagTotientSum p + 2 = p ^ 2 + p at h1
  have hadd : (p - 1) * (p + 2) + 2 = p ^ 2 + p := by
    have hmul : (p - 1) * (p + 2) + (p + 2) = p * (p + 2) := by
      calc (p - 1) * (p + 2) + (p + 2) = ((p - 1) + 1) * (p + 2) := by ring
        _ = p * (p + 2) := by rw [Nat.sub_add_cancel hp.one_lt.le]
    have hsq : p * (p + 2) = p ^ 2 + p + p := by ring
    omega
  change diagTotientSum p = p + 2
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) (by omega)

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

/-- `ZMod 2 × ZMod 3` has exactly `4` cyclic subgroups. -/
theorem natCard_cyclicAddSubgroup_zmod_two_prod_zmod_three :
    Nat.card {H : AddSubgroup (ZMod 2 × ZMod 3) // IsAddCyclic H} = 4 := by
  rw [natCard_cyclicAddSubgroup_prod_of_coprime (by decide)]; decide

/-- `ZMod 4 × ZMod 6` has exactly `12` cyclic subgroups. -/
theorem natCard_cyclicAddSubgroup_zmod_four_prod_zmod_six :
    Nat.card {H : AddSubgroup (ZMod 4 × ZMod 6) // IsAddCyclic H} = 12 := by
  rw [natCard_cyclicAddSubgroup_prod]; decide

/-- Concrete covering witness in `ZMod 4 × ZMod 6`: `⟨(0, 4)⟩ ⋖ ⟨(0, 1)⟩` and
`⟨(0, 4)⟩ = ⟨2 • (0, 1)⟩`, even though `(0, 4) ≠ r • (0, 1)` for every prime `r ∣ 6`. -/
theorem covBy_zmultiples_zero_four_zero_one_witness :
    let p : ZMod 4 × ZMod 6 := (0, 1)
    let q : ZMod 4 × ZMod 6 := (0, 4)
    AddSubgroup.zmultiples q ⋖ AddSubgroup.zmultiples p ∧
      AddSubgroup.zmultiples q = AddSubgroup.zmultiples (2 • p) ∧
      ∀ r : ℕ, r.Prime → r ∣ 6 → q ≠ r • p := by
  intro p q
  have hord : addOrderOf p = 6 := by
    change addOrderOf ((0 : ZMod 4), (1 : ZMod 6)) = 6; rw [addOrderOf_prod_eq_lcm]; decide
  have hsub : AddSubgroup.zmultiples q = AddSubgroup.zmultiples (2 • p) :=
    le_antisymm (AddSubgroup.zmultiples_le.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨2, by decide⟩))
      (AddSubgroup.zmultiples_le.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨2, by decide⟩))
  refine ⟨?_, hsub, fun r hr_prime hr_dvd heq ↦ ?_⟩
  · rw [AddCommGroup.covBy_zmultiples_iff]
    exact ⟨2, by rw [hord]; exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by decide, by decide⟩,
      hsub⟩
  · have := Nat.le_of_dvd (by decide) hr_dvd; have := hr_prime.two_le
    interval_cases r <;> first | exact absurd heq (by decide) | exact absurd hr_prime (by decide)

/-- Non-covering witness in `ZMod 4 × ZMod 6`: `⟨(0, 0)⟩` is not covered by `⟨(0, 1)⟩`. -/
theorem not_covBy_zmultiples_zero_zero_one :
    ¬ (AddSubgroup.zmultiples ((0 : ZMod 4), (0 : ZMod 6)) ⋖
      AddSubgroup.zmultiples ((0 : ZMod 4), (1 : ZMod 6))) := by
  rw [AddCommGroup.covBy_zmultiples_iff]
  rintro ⟨r, hr, heq⟩
  have hord : addOrderOf ((0 : ZMod 4), (1 : ZMod 6)) = 6 := by
    rw [addOrderOf_prod_eq_lcm]; decide
  rw [hord] at hr
  have hmem : r • ((0 : ZMod 4), (1 : ZMod 6)) ∈ AddSubgroup.zmultiples (0 : ZMod 4 × ZMod 6) :=
    heq.symm ▸ AddSubgroup.mem_zmultiples _
  rw [AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot] at hmem
  have hprime := Nat.prime_of_mem_primeFactors hr
  have := Nat.le_of_dvd (by decide) (Nat.dvd_of_mem_primeFactors hr); have := hprime.two_le
  interval_cases r <;> first | exact absurd hmem (by decide) | exact absurd hprime (by decide)

/-- Positive and negative `[Nontrivial]` witnesses for `AddCommGroup.sameZMultiplesSetoid` on
`ZMod 4`. -/
theorem sameZMultiplesSetoid_zmod_four_witness :
    (AddCommGroup.sameZMultiplesSetoid (ZMod 4)).r 1 3 ∧
      ¬ (AddCommGroup.sameZMultiplesSetoid (ZMod 4)).r 1 2 := by
  simp only [AddCommGroup.sameZMultiplesSetoid_r,
    AddCommGroup.zmultiples_eq_zmultiples_iff_exists_lt_coprime_nsmul, ZMod.addOrderOf_one]
  refine ⟨⟨3, by decide, by decide, by decide⟩, fun ⟨r, hr_lt, hcop, heq⟩ ↦ ?_⟩
  interval_cases r <;> first | exact absurd heq (by decide) | exact absurd hcop (by decide)

/-- `ZMod 30 × ZMod 30` has exactly `140` cyclic subgroups. -/
theorem natCard_cyclicAddSubgroup_zmod_thirty_prod_zmod_thirty :
    Nat.card {H : AddSubgroup (ZMod 30 × ZMod 30) // IsAddCyclic H} = 140 := by
  rw [natCard_cyclicAddSubgroup_prod]; change diagTotientSum (2 * (3 * 5)) = 140
  have hprime (p : ℕ) (hp : p.Prime) : diagTotientSum p = p + 2 := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have h := natCard_cyclicAddSubgroup_prod_prime hp
    rwa [natCard_cyclicAddSubgroup_prod] at h
  rw [diagTotientSum_mul (by decide), diagTotientSum_mul (by decide),
    hprime 2 Nat.prime_two, hprime 3 Nat.prime_three, hprime 5 (by decide)]

end ZMod
