module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Basis.VectorSpace

import Mathlib.GroupTheory.Goursat

/-!
# Extended Element Orders, Primary Decomposition, and Coprime Periodic Splitting

This module develops extended element orders in $\mathbb{N}_\infty$, `enatLcm`, order sets and
order-characteristic subsets and subgroups, the $p$-socle `AddCommGroup.pSocle` with its canonical
$(\mathbb{Z}/p\mathbb{Z})$-module structure, Bézout primary cyclic factorizations and primary
direct-sum decompositions over `Nat.Primes`, and Goursat subgroup, normal-subgroup, homomorphism,
and isomorphism splitting for coprime periodic products and pairwise-coprime direct sums.

## Main declarations

- `extOrderOf`, `enatLcm`, `mulOrderSet`, `IsMulOrderCharacteristic`: extended element orders in
  $\mathbb{N}_\infty$, extended LCM, order sets, and order-characteristic subsets.
- `AddCommGroup.pSocle`, `AddCommGroup.instModuleZModPSocle`,
  `AddCommGroup.HomocyclicSocleIndex`: $p$-socle, $(\mathbb{Z}/p\mathbb{Z})$-module, and basis.
- `Group.coprimeFactorFst`, `Group.coprimeFactorSnd`, `Subgroup.mem_of_pow_mem_of_coprime`,
  `AddCommGroup.primaryDirectSumEquivTorsion`, `IsAddTorsion.primaryDirectSumEquiv`: Bézout coprime
  factorizations and primary direct-sum isomorphisms indexed by `Nat.Primes`.
- `AreCoprimeMulTorsion`, `AreCoprimeAddTorsion`, `AreCoprimeMulTorsion.eq_prod_map`,
  `AreCoprimeMulTorsion.subgroupOrderIso`, `coprimeProdMonoidHomEquiv`, `coprimeProdMulEquiv`:
  coprime periodic binary direct-product subgroup, homomorphism, and isomorphism splitting.
- `IsPairwiseCoprimeAddTorsion`, `IsPairwiseCoprimeAddTorsion.directSumAddSubgroupOrderIso`,
  `directSumAddMonoidHomEquiv`, `directSumAddEquiv`: pairwise-coprime periodic direct-sum subgroup,
  homomorphism, and isomorphism splitting.
-/

@[expose] public section

section ExtendedOrderAndOrderCharacteristic

/-- Extended multiplicative order of $g \in G$, equal to $\top$ when `orderOf g = 0`. -/
@[to_additive /-- Extended additive order of $g \in G$, equal to $\top$ when `addOrderOf g = 0`. -/]
noncomputable def extOrderOf {G : Type*} [Monoid G] (g : G) : ℕ∞ :=
  if orderOf g = 0 then ⊤ else (orderOf g : ℕ∞)

/-- Definitional formula for `extOrderOf`. -/
@[to_additive /-- Definitional formula for `extAddOrderOf`. -/]
lemma extOrderOf_def {G : Type*} [Monoid G] (g : G) :
    extOrderOf g = if orderOf g = 0 then ⊤ else (orderOf g : ℕ∞) := rfl

/-- An element $g \in G$ has extended order $\top$ iff $g$ is not of finite order. -/
@[to_additive (attr := simp, grind =)
  /-- An element $g \in G$ has extended additive order $\top$ iff $g$ is not of finite additive
  order. -/]
theorem extOrderOf_eq_top_iff {G : Type*} [Monoid G] {g : G} :
    extOrderOf g = ⊤ ↔ ¬ IsOfFinOrder g := by
  rw [extOrderOf_def]; split_ifs with h
  · exact iff_of_true rfl (orderOf_eq_zero_iff.mp h)
  · simp [orderOf_eq_zero_iff.not.mp h]

/-- For $g \in G$ of finite order, `extOrderOf g = (orderOf g : ℕ∞)`. -/
@[to_additive
  /-- For $g \in G$ of finite additive order, `extAddOrderOf g = (addOrderOf g : ℕ∞)`. -/]
lemma extOrderOf_of_isOfFinOrder {G : Type*} [Monoid G] {g : G}
    (hg : IsOfFinOrder g) : extOrderOf g = (orderOf g : ℕ∞) := by
  rw [extOrderOf_def, ite_eq_right_iff]; exact fun h0 ↦ (hg.orderOf_pos.ne' h0).elim

/-- For $n > 0$, `extOrderOf g = (n : ℕ∞)` iff `orderOf g = n`. -/
@[to_additive /-- For $n > 0$, `extAddOrderOf g = (n : ℕ∞)` iff `addOrderOf g = n`. -/]
theorem extOrderOf_eq_coe_iff {G : Type*} [Monoid G] {g : G} {n : ℕ} (hn : 0 < n) :
    extOrderOf g = (n : ℕ∞) ↔ orderOf g = n := by
  rw [extOrderOf_def]; split_ifs with h; · simp [h, hn.ne]
  · exact Nat.cast_inj

/-- The extended order of every element $g \in G$ is nonzero in $\mathbb{N}_\infty$. -/
@[to_additive /-- The extended additive order of every element $g \in G$ is nonzero. -/]
theorem extOrderOf_ne_zero {G : Type*} [Monoid G] (g : G) : extOrderOf g ≠ 0 := by
  rw [extOrderOf_def]; split_ifs with h; · exact ENat.top_ne_zero
  · exact Nat.cast_ne_zero.mpr h

/-- The extended order of $1 \in G$ is $1$. -/
@[to_additive (attr := simp, grind =) /-- The extended additive order of $0 \in G$ is $1$. -/]
theorem extOrderOf_one (G : Type*) [Monoid G] :
    extOrderOf (1 : G) = 1 := by rw [extOrderOf_def, orderOf_one]; simp

/-- Injective monoid homomorphisms preserve extended element orders. -/
@[to_additive /-- Injective additive monoid homomorphisms preserve extended additive orders. -/]
theorem MonoidHom.extOrderOf_apply_of_injective {G G' : Type*} [Monoid G]
    [Monoid G'] (f : G →* G') (hf : Function.Injective f) (g : G) :
    extOrderOf (f g) = extOrderOf g := by
  rw [extOrderOf_def, extOrderOf_def, orderOf_injective f hf g]

/-- Multiplicative equivalences preserve extended element orders. -/
@[to_additive (attr := simp, grind =)
  /-- Additive equivalences preserve extended additive element orders. -/]
theorem MulEquiv.extOrderOf_apply {G G' : Type*} [Monoid G]
    [Monoid G'] (e : G ≃* G') (g : G) : extOrderOf (e g) = extOrderOf g :=
  e.toMonoidHom.extOrderOf_apply_of_injective e.injective g

/-- Extended least common multiple on $\mathbb{N}_\infty$ ($0$ at $0$, $\top$ at nonzero $\top$). -/
def enatLcm (a b : ℕ∞) : ℕ∞ :=
  if a = 0 ∨ b = 0 then 0 else a.recTopCoe ⊤ fun m ↦ b.recTopCoe ⊤ fun n ↦ (Nat.lcm m n : ℕ∞)

/-- Definitional formula for `enatLcm`. -/
lemma enatLcm_def (a b : ℕ∞) : enatLcm a b = if a = 0 ∨ b = 0 then 0
    else a.recTopCoe ⊤ fun m ↦ b.recTopCoe ⊤ fun n ↦ (Nat.lcm m n : ℕ∞) := rfl

/-- `enatLcm 0 b = 0`. -/
@[simp, grind =] lemma enatLcm_zero_left (b : ℕ∞) : enatLcm 0 b = 0 := by simp [enatLcm_def]

/-- `enatLcm a 0 = 0`. -/
@[simp, grind =] lemma enatLcm_zero_right (a : ℕ∞) : enatLcm a 0 = 0 := by simp [enatLcm_def]

/-- `enatLcm ⊤ b = ⊤` for nonzero $b \in \mathbb{N}_\infty$. -/
@[simp, grind =] lemma enatLcm_top_left {b : ℕ∞} (hb : b ≠ 0) : enatLcm ⊤ b = ⊤ := by
  simp [enatLcm_def, hb]

/-- `enatLcm a ⊤ = ⊤` for nonzero $a \in \mathbb{N}_\infty$. -/
@[simp, grind =] lemma enatLcm_top_right {a : ℕ∞} (ha : a ≠ 0) : enatLcm a ⊤ = ⊤ := by
  cases a <;> simp [enatLcm_def, ha]

/-- `enatLcm` on finite natural numbers agrees with `Nat.lcm`. -/
@[simp, grind =] lemma enatLcm_coe_coe (m n : ℕ) :
    enatLcm (m : ℕ∞) (n : ℕ∞) = (Nat.lcm m n : ℕ∞) := by
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [enatLcm_def, hm, hn]

/-- Set $o(A) \subseteq \mathbb{N}_\infty$ of extended multiplicative orders of $A \subseteq G$. -/
@[to_additive
  /-- Set $o(A) \subseteq \mathbb{N}_\infty$ of extended additive orders of $A \subseteq G$. -/]
noncomputable def mulOrderSet {G : Type*} [Monoid G] (A : Set G) : Set ℕ∞ := extOrderOf '' A

/-- Definitional formula for `mulOrderSet`. -/
@[to_additive /-- Definitional formula for `addOrderSet`. -/]
lemma mulOrderSet_def {G : Type*} [Monoid G] (A : Set G) :
    mulOrderSet A = extOrderOf '' A := rfl

/-- Membership criterion for `mulOrderSet A`. -/
@[to_additive (attr := simp, grind =) /-- Membership criterion for `addOrderSet A`. -/]
lemma mem_mulOrderSet_iff {G : Type*} [Monoid G]
    {A : Set G} {m : ℕ∞} : m ∈ mulOrderSet A ↔ ∃ a ∈ A, extOrderOf a = m := Iff.rfl

/-- Subset $A \subseteq G$ is *order-characteristic* if elements of order in $o(A)$ lie in $A$. -/
@[to_additive /-- Subset $A \subseteq G$ is *additively order-characteristic*. -/]
def IsMulOrderCharacteristic {G : Type*} [Monoid G] (A : Set G) : Prop :=
  ∀ x : G, extOrderOf x ∈ mulOrderSet A → x ∈ A

/-- Definitional characterization of `IsMulOrderCharacteristic A`. -/
@[to_additive (attr := simp, grind =)
  /-- Definitional characterization of `IsAddOrderCharacteristic A`. -/]
lemma isMulOrderCharacteristic_iff {G : Type*} [Monoid G]
    {A : Set G} : IsMulOrderCharacteristic A ↔ ∀ x : G, extOrderOf x ∈ mulOrderSet A → x ∈ A :=
  Iff.rfl

/-- Every order-characteristic subset $A \subseteq G$ is invariant under `MulAut G`. -/
@[to_additive
  /-- Every additively order-characteristic subset $A \subseteq G$ is invariant under
  `AddAut G`. -/]
theorem IsMulOrderCharacteristic.mulAut_image_eq {G : Type*} [Monoid G] {A : Set G}
    (hA : IsMulOrderCharacteristic A) (φ : MulAut G) : φ '' A = A := by
  ext y; exact ⟨fun ⟨x, hxA, hxy⟩ ↦ hxy ▸ hA (φ x) ⟨x, hxA, (φ.extOrderOf_apply x).symm⟩,
    fun hyA ↦ ⟨φ.symm y, hA (φ.symm y) ⟨y, hyA, (φ.symm.extOrderOf_apply y).symm⟩,
      φ.apply_symm_apply y⟩⟩

/-- Two order-characteristic subsets of $G$ with equal order sets coincide. -/
@[to_additive
  /-- Two additively order-characteristic subsets of $G$ with equal order sets coincide. -/]
theorem IsMulOrderCharacteristic.eq_of_mulOrderSet_eq {G : Type*} [Monoid G]
    {A B : Set G} (hA : IsMulOrderCharacteristic A) (hB : IsMulOrderCharacteristic B)
    (heq : mulOrderSet A = mulOrderSet B) : A = B := by
  ext x; exact ⟨fun hx ↦ hB x (heq ▸ ⟨x, hx, rfl⟩), fun hx ↦ hA x (heq.symm ▸ ⟨x, hx, rfl⟩)⟩

section Group
variable {G G' : Type*} [Group G] [Group G']

/-- Extended order of a subgroup element `x : H` agrees with its extended order in `G`. -/
@[to_additive (attr := simp, grind =)
  /-- Extended additive order of an additive subgroup element `x : H` agrees with that in `G`. -/]
lemma Subgroup.extOrderOf_coe {H : Subgroup G} (x : H) :
    extOrderOf (x : G) = extOrderOf x :=
  H.subtype.extOrderOf_apply_of_injective H.subtype_injective x

/-- Extended order of a commuting cyclic-disjoint product equals `enatLcm` of extended orders. -/
@[to_additive
  /-- Extended additive order of an add-commuting cyclic-disjoint sum equals `enatLcm` of extended
  additive orders. -/]
theorem extOrderOf_mul_of_zpowers_inf_eq_bot {g h : G} (hcomm : Commute g h)
    (hdisj : Subgroup.zpowers g ⊓ Subgroup.zpowers h = ⊥) :
    extOrderOf (g * h) = enatLcm (extOrderOf g) (extOrderOf h) := by
  have hpow_eq : ∀ {k : ℕ}, (g * h) ^ k = 1 → g ^ k = 1 ∧ h ^ k = 1 := fun {k} hk ↦ by
    rw [hcomm.mul_pow] at hk
    have hgk1 : g ^ k = 1 := Subgroup.mem_bot.mp (hdisj ▸ ⟨⟨k, zpow_natCast g k⟩,
      (mul_eq_one_iff_eq_inv.mp hk) ▸ Subgroup.inv_mem _ ⟨k, zpow_natCast h k⟩⟩)
    exact ⟨hgk1, by simpa [hgk1] using hk⟩
  by_cases hg : IsOfFinOrder g
  · by_cases hh : IsOfFinOrder h
    · rw [extOrderOf_of_isOfFinOrder (hcomm.isOfFinOrder_mul hg hh), extOrderOf_of_isOfFinOrder hg,
        extOrderOf_of_isOfFinOrder hh, enatLcm_coe_coe, Nat.cast_inj]
      obtain ⟨hgk, hhk⟩ := hpow_eq (pow_orderOf_eq_one (g * h))
      exact Nat.dvd_antisymm hcomm.orderOf_mul_dvd_lcm
        (Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one hgk) (orderOf_dvd_of_pow_eq_one hhk))
    · rw [extOrderOf_of_isOfFinOrder hg, extOrderOf_eq_top_iff.mpr hh,
        enatLcm_top_right (Nat.cast_ne_zero.mpr hg.orderOf_pos.ne'), extOrderOf_eq_top_iff]
      exact fun hgh ↦ let ⟨k, hk_pos, hk1⟩ := isOfFinOrder_iff_pow_eq_one.mp hgh
        hh (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk_pos, (hpow_eq hk1).2⟩)
  · rw [extOrderOf_eq_top_iff.mpr hg, enatLcm_top_left (extOrderOf_ne_zero h),
      extOrderOf_eq_top_iff]
    exact fun hgh ↦ let ⟨k, hk_pos, hk1⟩ := isOfFinOrder_iff_pow_eq_one.mp hgh
      hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk_pos, (hpow_eq hk1).1⟩)

/-- Isomorphic subgroups have equal order sets in $\mathbb{N}_\infty$. -/
@[to_additive /-- Isomorphic additive subgroups have equal additive order sets. -/]
theorem Subgroup.mulOrderSet_coe_eq_of_mulEquiv {H : Subgroup G} {H' : Subgroup G'}
    (e : H ≃* H') : mulOrderSet (H : Set G) = mulOrderSet (H' : Set G') := by
  ext m; exact ⟨fun ⟨a, ha, hm⟩ ↦ ⟨e ⟨a, ha⟩, (e ⟨a, ha⟩).property,
    (Subgroup.extOrderOf_coe _).trans
    ((e.extOrderOf_apply _).trans ((Subgroup.extOrderOf_coe _).symm.trans hm))⟩,
    fun ⟨b, hb, hm⟩ ↦ ⟨e.symm ⟨b, hb⟩, (e.symm ⟨b, hb⟩).property, (Subgroup.extOrderOf_coe _).trans
      ((e.symm.extOrderOf_apply _).trans ((Subgroup.extOrderOf_coe _).symm.trans hm))⟩⟩

/-- If $(m : ℕ∞) \in o(H)$ for $H \le G$ and $d \mid m$ ($d > 0$), then $(d : ℕ∞) \in o(H)$. -/
@[to_additive
  /-- If $(m : ℕ∞)$ lies in the additive order set of $H \le G$ and $d \mid m$ ($d > 0$), then
  $(d : ℕ∞)$ does as well. -/]
theorem Subgroup.coe_mem_mulOrderSet_of_dvd {H : Subgroup G} {m d : ℕ}
    (hm : (m : ℕ∞) ∈ mulOrderSet (H : Set G)) (hd : 0 < d) (hdvd : d ∣ m) :
    (d : ℕ∞) ∈ mulOrderSet (H : Set G) := by
  obtain ⟨x, hxH, hx_ord⟩ := hm
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun h0 ↦ extOrderOf_ne_zero x (by simpa [h0] using hx_ord)
  rw [extOrderOf_eq_coe_iff hm_pos] at hx_ord; refine ⟨x ^ (m / d), H.pow_mem hxH _, ?_⟩
  rw [extOrderOf_eq_coe_iff hd, ← hx_ord]
  exact orderOf_pow_orderOf_div (hx_ord ▸ hm_pos.ne') (hx_ord ▸ hdvd)

/-- Commuting elements of $H \le G$ of coprime orders $m, n > 0$ yield $(m n : ℕ∞) \in o(H)$. -/
@[to_additive
  /-- Add-commuting elements of $H \le G$ of coprime additive orders $m, n > 0$ yield
  $(m n : ℕ∞)$ in the additive order set of $H$. -/]
theorem Subgroup.mul_mem_mulOrderSet_of_commute_of_coprime {H : Subgroup G}
    {x y : G} (hx : x ∈ H) (hy : y ∈ H) (hcomm : Commute x y) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hxm : orderOf x = m) (hyn : orderOf y = n) (hcop : Nat.Coprime m n) :
    (((m * n : ℕ) : ℕ∞)) ∈ mulOrderSet (H : Set G) := by
  refine ⟨x * y, H.mul_mem hx hy, ?_⟩; rw [extOrderOf_eq_coe_iff (mul_pos hm hn)]
  have hco : (orderOf x).Coprime (orderOf y) := by rwa [hxm, hyn]
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hco, hxm, hyn]

/-- For periodic $H \le G$ and $\psi : G \to^* G'$, $o(\psi(H)) \subseteq o(H)$. -/
@[to_additive
  /-- For periodic $H \le G$ and $\psi : G \to^+ G'$, the additive order set of $\psi(H)$ is
  contained in that of $H$. -/]
theorem Subgroup.mulOrderSet_image_subset_of_isMulTorsion {H : Subgroup G}
    (hH : IsMulTorsion H) (ψ : G →* G') :
    mulOrderSet (ψ '' (H : Set G)) ⊆ mulOrderSet (H : Set G) := by
  rintro _ ⟨_, ⟨x, hxH, rfl⟩, rfl⟩
  have hx_fin : IsOfFinOrder x := Submonoid.isOfFinOrder_coe.mpr (hH ⟨x, hxH⟩)
  have hψx_fin := ψ.isOfFinOrder hx_fin; rw [extOrderOf_of_isOfFinOrder hψx_fin]
  exact Subgroup.coe_mem_mulOrderSet_of_dvd ⟨x, hxH, extOrderOf_of_isOfFinOrder hx_fin⟩
    hψx_fin.orderOf_pos (orderOf_map_dvd ψ x)

/-- Every subgroup $H \le G$ whose underlying set is order-characteristic is characteristic. -/
@[to_additive
  /-- Every additive subgroup $H \le G$ whose carrier is additively order-characteristic is
  characteristic. -/]
theorem IsMulOrderCharacteristic.characteristic {H : Subgroup G}
    (hH : IsMulOrderCharacteristic (H : Set G)) : H.Characteristic :=
  Subgroup.characteristic_iff_map_eq.mpr fun φ ↦ SetLike.ext' (hH.mulAut_image_eq φ)

/-- Periodic $H \le G$ maps into order-characteristic $H'$ under $o(H) \subseteq o(H')$. -/
@[to_additive
  /-- Periodic $H \le G$ maps into additively order-characteristic $H'$ when its additive order
  set is contained in that of $H'$. -/]
theorem Subgroup.map_le_of_isMulTorsion_of_isMulOrderCharacteristic {H : Subgroup G}
    {H' : Subgroup G'} (hH : IsMulTorsion H) (hH' : IsMulOrderCharacteristic (H' : Set G'))
    (hord : mulOrderSet (H : Set G) ⊆ mulOrderSet (H' : Set G')) (ψ : G →* G') : H.map ψ ≤ H' :=
  fun _ ⟨x, hxH, hψ⟩ ↦ hψ ▸ hH' (ψ x) (hord (Subgroup.mulOrderSet_image_subset_of_isMulTorsion
    hH ψ ⟨ψ x, ⟨x, hxH, rfl⟩, rfl⟩))

/-- Homomorphisms map periodic $H \le G$ into any isomorphic order-characteristic $H' \le G'$. -/
@[to_additive
  /-- Additive homomorphisms map periodic $H \le G$ into any isomorphic additively
  order-characteristic $H' \le G'$. -/]
theorem Subgroup.map_le_of_isMulTorsion_of_isMulOrderCharacteristic_of_mulEquiv
    {H : Subgroup G} {H' : Subgroup G'} (hH : IsMulTorsion H)
    (hH' : IsMulOrderCharacteristic (H' : Set G')) (e : H ≃* H') (ψ : G →* G') : H.map ψ ≤ H' :=
  Subgroup.map_le_of_isMulTorsion_of_isMulOrderCharacteristic hH hH'
    (Subgroup.mulOrderSet_coe_eq_of_mulEquiv e).subset ψ
end Group

/-- Non-tautology witness: a nontrivial group with a subgroup failing `IsMulOrderCharacteristic`. -/
theorem exists_nontrivial_not_isMulOrderCharacteristic :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (H : Subgroup G),
      ¬ IsMulOrderCharacteristic (H : Set G) := by
  let A := Multiplicative (ZMod 2); let a : A := Multiplicative.ofAdd 1
  have ha1 : (1 : A) ≠ a := by decide
  have : Nontrivial A := ⟨1, a, ha1⟩
  refine ⟨A × A, inferInstance, inferInstance, (MonoidHom.inl A A).range, fun hchar ↦ ?_⟩
  have hord : extOrderOf (a, (1 : A)) = extOrderOf ((1 : A), a) := by
    rw [extOrderOf_def, extOrderOf_def, Prod.orderOf_mk, Prod.orderOf_mk, orderOf_one,
      Nat.lcm_one_right, Nat.lcm_one_left]
  rcases hchar ((1 : A), a) ⟨(a, 1), ⟨a, rfl⟩, hord⟩ with ⟨_, hx⟩
  exact ha1 (congrArg Prod.snd hx)

end ExtendedOrderAndOrderCharacteristic

section PSocle

/-- The $p$-socle $A[p] = \{x \in A \mid p \cdot x = 0\}$ of an additive commutative group $A$. -/
def AddCommGroup.pSocle (A : Type*) [AddCommGroup A] (p : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom p : A →+ A).ker

/-- Definitional formula for `AddCommGroup.pSocle A p`. -/
lemma AddCommGroup.pSocle_def (A : Type*) [AddCommGroup A] (p : ℕ) :
    AddCommGroup.pSocle A p = (nsmulAddMonoidHom p : A →+ A).ker := rfl

/-- Membership criterion for the $p$-socle `AddCommGroup.pSocle A p`. -/
@[simp, grind =] lemma AddCommGroup.mem_pSocle_iff {A : Type*} [AddCommGroup A] {p : ℕ} {x : A} :
    x ∈ AddCommGroup.pSocle A p ↔ p • x = 0 := Iff.rfl

/-- Canonical $(\mathbb{Z}/p\mathbb{Z})$-module structure on `AddCommGroup.pSocle A p`. -/
@[instance_reducible] def AddCommGroup.instModuleZModPSocle (A : Type*) [AddCommGroup A] (p : ℕ) :
    Module (ZMod p) (AddCommGroup.pSocle A p) :=
      AddCommGroup.zmodModule fun x ↦ Subtype.ext x.property

section LocalPSocleInstance
attribute [local instance] AddCommGroup.instModuleZModPSocle

/-- Scalar multiplication by `c : ZMod p` on `AddCommGroup.pSocle A p` acts by `c.val • x.1`. -/
@[simp, grind =] lemma AddCommGroup.coe_zmod_smul_pSocle {A : Type*} [AddCommGroup A] {p : ℕ}
    [NeZero p] (c : ZMod p) (x : AddCommGroup.pSocle A p) :
    ((c • x : AddCommGroup.pSocle A p) : A) = c.val • x.val := by
  have hp : p ≠ 0 := NeZero.ne p; match p, hp with | _ + 1, _ => rfl

/-- Canonical $(\mathbb{Z}/p\mathbb{Z})$-basis index of `AddCommGroup.pSocle A p` ($p$ prime). -/
noncomputable abbrev AddCommGroup.HomocyclicSocleIndex (A : Type*) [AddCommGroup A] (p : ℕ)
    [Fact p.Prime] : Type _ :=
  @Module.Basis.ofVectorSpaceIndex (ZMod p) (AddCommGroup.pSocle A p) _ _
    (AddCommGroup.instModuleZModPSocle A p)
end LocalPSocleInstance
end PSocle

section PrimaryDecomposition
open scoped DirectSum

section Group
variable {G : Type*} [Group G]

/-- First Bézout coprime factor $g^{n b}$ of $g \in G$ ($m a + n b = \gcd(m, n)$). -/
@[to_additive AddGroup.coprimeSummandFst /-- First Bézout coprime summand $(n b) \cdot g$. -/]
def Group.coprimeFactorFst (g : G) (m n : ℕ) : G := g ^ ((n : ℤ) * Nat.gcdB m n)

/-- Definitional formula for `Group.coprimeFactorFst`. -/
@[to_additive AddGroup.coprimeSummandFst_def
  /-- Definitional formula for `AddGroup.coprimeSummandFst`. -/]
lemma Group.coprimeFactorFst_def (g : G) (m n : ℕ) :
    Group.coprimeFactorFst g m n = g ^ ((n : ℤ) * Nat.gcdB m n) := rfl

/-- Second Bézout coprime factor $g^{m a}$ of $g \in G$ ($m a + n b = \gcd(m, n)$). -/
@[to_additive AddGroup.coprimeSummandSnd /-- Second Bézout coprime summand $(m a) \cdot g$. -/]
def Group.coprimeFactorSnd (g : G) (m n : ℕ) : G := g ^ ((m : ℤ) * Nat.gcdA m n)

/-- Definitional formula for `Group.coprimeFactorSnd`. -/
@[to_additive AddGroup.coprimeSummandSnd_def
  /-- Definitional formula for `AddGroup.coprimeSummandSnd`. -/]
lemma Group.coprimeFactorSnd_def (g : G) (m n : ℕ) :
    Group.coprimeFactorSnd g m n = g ^ ((m : ℤ) * Nat.gcdA m n) := rfl

/-- The Bézout coprime factors `Group.coprimeFactorFst` and `Group.coprimeFactorSnd` commute. -/
@[to_additive AddGroup.addCommute_coprimeSummandFst_coprimeSummandSnd
  /-- The Bézout coprime summands `AddGroup.coprimeSummandFst` and `AddGroup.coprimeSummandSnd`
  add-commute. -/]
theorem Group.commute_coprimeFactorFst_coprimeFactorSnd (g : G) (m n : ℕ) :
    Commute (Group.coprimeFactorFst g m n) (Group.coprimeFactorSnd g m n) := by
  rw [Group.coprimeFactorFst_def, Group.coprimeFactorSnd_def, commute_iff_eq, ← zpow_add,
    ← zpow_add, add_comm]

/-- When $\gcd(m, n) = 1$, the Bézout coprime factors of $g \in G$ multiply to $g$. -/
@[to_additive AddGroup.coprimeSummandFst_add_coprimeSummandSnd
  /-- When $\gcd(m, n) = 1$, the Bézout coprime summands of $g \in G$ sum to $g$. -/]
theorem Group.coprimeFactorFst_mul_coprimeFactorSnd (g : G) {m n : ℕ} (hcop : Nat.Coprime m n) :
    Group.coprimeFactorFst g m n * Group.coprimeFactorSnd g m n = g := by
  rw [Group.coprimeFactorFst_def, Group.coprimeFactorSnd_def]
  have hbez := Nat.gcd_eq_gcd_ab m n; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  rw [← zpow_add, add_comm, ← hbez, zpow_one]

@[to_additive AddGroup.nsmul_coprimeSummandSnd_eq_zero]
private lemma Group.coprimeFactorSnd_pow_eq_one {g : G} {m n : ℕ} (hg : g ^ (m * n) = 1) :
    Group.coprimeFactorSnd g m n ^ n = 1 := by
  rw [Group.coprimeFactorSnd_def]
  have hexp : (m : ℤ) * Nat.gcdA m n * (n : ℤ) = ((m * n : ℕ) : ℤ) * Nat.gcdA m n := by
    push_cast; ring
  rw [← zpow_natCast, ← zpow_mul, hexp, zpow_mul, zpow_natCast, hg, one_zpow]

/-- When `orderOf g = m * n` with $\gcd(m, n) = 1$, `Group.coprimeFactorFst g m n` has order $m$. -/
@[to_additive AddGroup.addOrderOf_coprimeSummandFst
  /-- When `addOrderOf g = m * n` with $\gcd(m, n) = 1$, `AddGroup.coprimeSummandFst g m n` has
  additive order $m$. -/]
theorem Group.orderOf_coprimeFactorFst {g : G} {m n : ℕ} (hord : orderOf g = m * n)
    (hcop : Nat.Coprime m n) : orderOf (Group.coprimeFactorFst g m n) = m := by
  rcases eq_or_ne m 0 with rfl | hm
  · obtain rfl : n = 1 := (Nat.coprime_zero_left n).mp hcop
    have h1 := Group.coprimeFactorFst_mul_coprimeFactorSnd g hcop
    simp only [Group.coprimeFactorSnd_def, Nat.cast_zero, zero_mul, zpow_zero, mul_one] at h1
    rw [h1, hord, zero_mul]
  · rcases eq_or_ne n 0 with rfl | hn
    · obtain rfl : m = 1 := (Nat.coprime_zero_right m).mp hcop; simp [Group.coprimeFactorFst_def]
    · have hm_pos := Nat.pos_of_ne_zero hm; have hn_pos := Nat.pos_of_ne_zero hn
      have hg_pow : g ^ (m * n) = 1 := hord ▸ pow_orderOf_eq_one g
      have hpow₁ : Group.coprimeFactorFst g m n ^ m = 1 := by
        rw [Group.coprimeFactorFst_def]
        have hexp : (n : ℤ) * Nat.gcdB m n * (m : ℤ) = ((m * n : ℕ) : ℤ) * Nat.gcdB m n := by
          push_cast; ring
        rw [← zpow_natCast, ← zpow_mul, hexp, zpow_mul, zpow_natCast, hg_pow, one_zpow]
      have hdvd₁ := orderOf_dvd_of_pow_eq_one hpow₁
      have hdvd₂ := orderOf_dvd_of_pow_eq_one (Group.coprimeFactorSnd_pow_eq_one hg_pow)
      have hle₁ := Nat.le_of_dvd hm_pos hdvd₁; have hle₂ := Nat.le_of_dvd hn_pos hdvd₂
      have hco := (hcop.coprime_dvd_left hdvd₁).coprime_dvd_right hdvd₂
      have hprod : m * n =
          orderOf (Group.coprimeFactorFst g m n) * orderOf (Group.coprimeFactorSnd g m n) :=
        hord.symm.trans ((congrArg orderOf (Group.coprimeFactorFst_mul_coprimeFactorSnd g hcop).symm
          ).trans ((Group.commute_coprimeFactorFst_coprimeFactorSnd g m n
            ).orderOf_mul_eq_mul_orderOf_of_coprime hco))
      nlinarith

/-- When `orderOf g = m * n` with $\gcd(m, n) = 1$, `Group.coprimeFactorSnd g m n` has order $n$. -/
@[to_additive AddGroup.addOrderOf_coprimeSummandSnd
  /-- When `addOrderOf g = m * n` with $\gcd(m, n) = 1$, `AddGroup.coprimeSummandSnd g m n` has
  additive order $n$. -/]
theorem Group.orderOf_coprimeFactorSnd {g : G} {m n : ℕ} (hord : orderOf g = m * n)
    (hcop : Nat.Coprime m n) : orderOf (Group.coprimeFactorSnd g m n) = n := by
  rcases eq_or_ne m 0 with rfl | hm
  · obtain rfl : n = 1 := (Nat.coprime_zero_left n).mp hcop; simp [Group.coprimeFactorSnd_def]
  · rcases eq_or_ne n 0 with rfl | hn
    · obtain rfl : m = 1 := (Nat.coprime_zero_right m).mp hcop
      have h1 := Group.coprimeFactorFst_mul_coprimeFactorSnd g hcop
      simp only [Group.coprimeFactorFst_def, Nat.cast_zero, zero_mul, zpow_zero, one_mul] at h1
      rw [h1, hord, mul_zero]
    · have hg_pow : g ^ (m * n) = 1 := hord ▸ pow_orderOf_eq_one g
      have h₁ := Group.orderOf_coprimeFactorFst hord hcop
      have hco : (orderOf (Group.coprimeFactorFst g m n)).Coprime
          (orderOf (Group.coprimeFactorSnd g m n)) := by
        rw [h₁]
        exact hcop.coprime_dvd_right
          (orderOf_dvd_of_pow_eq_one (Group.coprimeFactorSnd_pow_eq_one hg_pow))
      have hprod : m * n = m * orderOf (Group.coprimeFactorSnd g m n) :=
        (hord.symm.trans (congrArg orderOf (Group.coprimeFactorFst_mul_coprimeFactorSnd g hcop).symm
          )).trans (((Group.commute_coprimeFactorFst_coprimeFactorSnd g m n
            ).orderOf_mul_eq_mul_orderOf_of_coprime hco).trans (by rw [h₁]))
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) hprod.symm

/-- Uniqueness of the first coprime factor among commuting $m$-torsion and $n$-torsion factors. -/
@[to_additive AddGroup.eq_coprimeSummandFst_of_add_eq
  /-- Uniqueness of the first coprime summand among add-commuting $m$-torsion and $n$-torsion
  summands. -/]
theorem Group.eq_coprimeFactorFst_of_mul_eq {g h₁ h₂ : G} {m n : ℕ} (hcomm : Commute h₁ h₂)
    (hmul : h₁ * h₂ = g) (hh₁ : h₁ ^ m = 1) (hh₂ : h₂ ^ n = 1) (hcop : Nat.Coprime m n) :
    h₁ = Group.coprimeFactorFst g m n := by
  rw [Group.coprimeFactorFst_def, ← hmul, hcomm.mul_zpow]
  have hh₂_zero : h₂ ^ ((n : ℤ) * Nat.gcdB m n) = 1 := by
    rw [zpow_mul, zpow_natCast, hh₂, one_zpow]
  have hbez := Nat.gcd_eq_gcd_ab m n; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hexp : (n : ℤ) * Nat.gcdB m n = 1 - (m : ℤ) * Nat.gcdA m n := by linarith
  rw [hh₂_zero, mul_one, hexp, zpow_sub, zpow_one, zpow_mul, zpow_natCast, hh₁, one_zpow, inv_one,
    mul_one]

/-- Uniqueness of the second coprime factor among commuting $m$-torsion and $n$-torsion factors. -/
@[to_additive AddGroup.eq_coprimeSummandSnd_of_add_eq
  /-- Uniqueness of the second coprime summand among add-commuting $m$-torsion and $n$-torsion
  summands. -/]
theorem Group.eq_coprimeFactorSnd_of_mul_eq {g h₁ h₂ : G} {m n : ℕ} (hcomm : Commute h₁ h₂)
    (hmul : h₁ * h₂ = g) (hh₁ : h₁ ^ m = 1) (hh₂ : h₂ ^ n = 1) (hcop : Nat.Coprime m n) :
    h₂ = Group.coprimeFactorSnd g m n :=
  mul_left_cancel (hmul.trans ((Group.eq_coprimeFactorFst_of_mul_eq hcomm hmul hh₁ hh₂ hcop) ▸
    (Group.coprimeFactorFst_mul_coprimeFactorSnd g hcop).symm))

/-- If $g^m \in H$ and $g^n \in H$ for $H \le G$ with $\gcd(m, n) = 1$, then $g \in H$. -/
@[to_additive /-- If $m \cdot g \in H$ and $n \cdot g \in H$ for $H \le G$ with $\gcd(m, n) = 1$,
then $g \in H$. -/]
theorem Subgroup.mem_of_pow_mem_of_coprime {H : Subgroup G} {g : G} {m n : ℕ}
    (hm : g ^ m ∈ H) (hn : g ^ n ∈ H) (hcop : Nat.Coprime m n) : g ∈ H := by
  have hbez := Nat.gcd_eq_gcd_ab m n; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hmem : g ^ ((m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n) ∈ H := by
    rw [zpow_add, zpow_mul, zpow_natCast, zpow_mul, zpow_natCast]
    exact H.mul_mem (H.zpow_mem hm _) (H.zpow_mem hn _)
  rwa [← hbez, zpow_one] at hmem
end Group

private lemma DirectSum.toAddMonoid_subtype_apply {ι A : Type*} [DecidableEq ι] [AddCommGroup A]
    (H : ι → AddSubgroup A) [∀ (i : ι) (z : H i), Decidable (z ≠ 0)] (x : ⨁ i, H i) :
    DirectSum.toAddMonoid (fun i ↦ (H i).subtype) x = ∑ i ∈ x.support, (x i).val := by
  have hx : x = ∑ i ∈ x.support, DirectSum.of (fun j ↦ H j) i (x i) :=
    (DFinsupp.sum_single (f := x)).symm
  conv_lhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ DirectSum.toAddMonoid_of (fun j ↦ (H j).subtype) i (x i)

/-- Canonical summation homomorphism $\bigoplus_{p \in \mathbb{P}} A[p^\infty] \to^+ A$. -/
def AddCommGroup.primaryDirectSumToAddCommGroup (A : Type*) [AddCommGroup A] :
    (⨁ p : Nat.Primes, AddCommGroup.primaryComponent A p.val) →+ A :=
  DirectSum.toAddMonoid fun p : Nat.Primes ↦ (AddCommGroup.primaryComponent A p.val).subtype

/-- Definitional equation for `AddCommGroup.primaryDirectSumToAddCommGroup`. -/
lemma AddCommGroup.primaryDirectSumToAddCommGroup_def (A : Type*) [AddCommGroup A] :
    AddCommGroup.primaryDirectSumToAddCommGroup A =
      DirectSum.toAddMonoid fun p ↦ (AddCommGroup.primaryComponent A p.val).subtype := rfl

/-- Evaluation of `AddCommGroup.primaryDirectSumToAddCommGroup A` on a single primary summand. -/
@[simp, grind =] lemma AddCommGroup.primaryDirectSumToAddCommGroup_of {A : Type*} [AddCommGroup A]
    (p : Nat.Primes) (x : AddCommGroup.primaryComponent A p.val) :
    AddCommGroup.primaryDirectSumToAddCommGroup A
      (DirectSum.of (fun q : Nat.Primes ↦ AddCommGroup.primaryComponent A q.val) p x) = x.val :=
  DirectSum.toAddMonoid_of (fun q : Nat.Primes ↦
    (AddCommGroup.primaryComponent A q.val).subtype) p x

/-- `AddCommGroup.primaryDirectSumToAddCommGroup` is injective. -/
theorem AddCommGroup.primaryDirectSumToAddCommGroup_injective (A : Type*) [AddCommGroup A] :
    Function.Injective (AddCommGroup.primaryDirectSumToAddCommGroup A) := by
  classical
  rw [injective_iff_map_eq_zero]; intro x hx
  have hsum := (DirectSum.toAddMonoid_subtype_apply _ x).symm.trans hx
  refine DFinsupp.ext fun p ↦ Subtype.ext ?_
  by_cases hp : p ∈ x.support
  · have hsplit : (x p).val + ∑ q ∈ x.support.erase p, (x q).val = 0 := by
      rw [Finset.add_sum_erase x.support (fun q : Nat.Primes ↦ (x q).val) hp, hsum]
    choose k hk using fun q : Nat.Primes ↦ (x q).property
    let M : ℕ := ∏ q ∈ x.support.erase p, q.val ^ (k q)
    have hM_sum : M • (∑ q ∈ x.support.erase p, (x q).val) = 0 := by
      rw [Finset.smul_sum]; refine Finset.sum_eq_zero fun q hq ↦ ?_
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun r : Nat.Primes ↦ r.val ^ (k r)) hq
      dsimp only [M]; rw [hc, mul_comm, mul_nsmul', hk q, nsmul_zero]
    have hM_xp : M • (x p).val = 0 := by
      simpa [nsmul_add, hM_sum] using congrArg (fun z : A ↦ M • z) hsplit
    exact AddSubgroup.mem_bot.mp (AddSubgroup.mem_of_nsmul_mem_of_coprime (H := ⊥) hM_xp (hk p)
      (Nat.Coprime.prod_left fun q hq ↦ (((Nat.coprime_primes q.property p.property).mpr
        (Subtype.ext_iff.not.mp (Finset.mem_erase.mp hq).1)).pow_left (k q)).pow_right (k p)))
  · exact congrArg Subtype.val (not_ne_iff.mp (DFinsupp.mem_support_iff.not.mp hp))

/-- The range of `AddCommGroup.primaryDirectSumToAddCommGroup A` equals `AddCommGroup.torsion A`. -/
theorem AddCommGroup.range_primaryDirectSumToAddCommGroup (A : Type*) [AddCommGroup A] :
    (AddCommGroup.primaryDirectSumToAddCommGroup A).range = AddCommGroup.torsion A := by
  classical
  let S := (AddCommGroup.primaryDirectSumToAddCommGroup A).range
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [AddCommGroup.primaryDirectSumToAddCommGroup_def, DirectSum.toAddMonoid_subtype_apply]
    refine (AddCommGroup.torsion A).sum_mem fun q _ ↦ ?_
    rcases (x q).property with ⟨k, hk⟩; exact (AddCommGroup.mem_torsion _).mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨q.val ^ k, pow_pos q.property.pos k, hk⟩)
  · suffices hord : ∀ n : ℕ, 0 < n → ∀ a : A, addOrderOf a = n → a ∈ S from
      fun a ha ↦ hord (addOrderOf a) ((AddCommGroup.mem_torsion a).mp ha).addOrderOf_pos a rfl
    intro n; induction n using Nat.recOnPrimeCoprime with
    | zero => exact fun hpos ↦ (lt_irrefl 0 hpos).elim
    | prime_pow p k hp =>
      intro _ a ha
      have hmem : a ∈ AddCommGroup.primaryComponent A p := ⟨k, ha ▸ addOrderOf_nsmul_eq_zero a⟩
      exact ⟨DirectSum.of (fun q : Nat.Primes ↦ AddCommGroup.primaryComponent A q.val)
        ⟨p, hp⟩ ⟨a, hmem⟩, AddCommGroup.primaryDirectSumToAddCommGroup_of ⟨p, hp⟩ ⟨a, hmem⟩⟩
    | coprime m n _ _ hcop ihm ihn =>
      intro hmn_pos a ha
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hmn_pos
      have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hmn_pos
      rw [← AddGroup.coprimeSummandFst_add_coprimeSummandSnd a hcop]
      exact S.add_mem (ihm hm_pos _ (AddGroup.addOrderOf_coprimeSummandFst ha hcop))
        (ihn hn_pos _ (AddGroup.addOrderOf_coprimeSummandSnd ha hcop))

/-- Primary isomorphism $\bigoplus_{p \in \mathbb{P}} A[p^\infty] \simeq^+ \mathrm{torsion}(A)$. -/
noncomputable def AddCommGroup.primaryDirectSumEquivTorsion (A : Type*) [AddCommGroup A] :
    (⨁ p : Nat.Primes, AddCommGroup.primaryComponent A p.val) ≃+ AddCommGroup.torsion A :=
  (AddEquiv.ofBijective (AddCommGroup.primaryDirectSumToAddCommGroup A).rangeRestrict
    ⟨fun _ _ hxy ↦ AddCommGroup.primaryDirectSumToAddCommGroup_injective A
      (congrArg Subtype.val hxy), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩).trans
    (AddEquiv.addSubgroupCongr (AddCommGroup.range_primaryDirectSumToAddCommGroup A))

/-- Definitional equation for `AddCommGroup.primaryDirectSumEquivTorsion`. -/
lemma AddCommGroup.primaryDirectSumEquivTorsion_def (A : Type*) [AddCommGroup A] :
    AddCommGroup.primaryDirectSumEquivTorsion A =
      (AddEquiv.ofBijective (AddCommGroup.primaryDirectSumToAddCommGroup A).rangeRestrict
        ⟨fun _ _ hxy ↦ AddCommGroup.primaryDirectSumToAddCommGroup_injective A
          (congrArg Subtype.val hxy), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩).trans
        (AddEquiv.addSubgroupCongr (AddCommGroup.range_primaryDirectSumToAddCommGroup A)) := rfl

/-- Coercion of `AddCommGroup.primaryDirectSumEquivTorsion A x` agrees with summation into `A`. -/
@[simp, grind =] lemma AddCommGroup.coe_primaryDirectSumEquivTorsion_apply {A : Type*}
    [AddCommGroup A] (x : ⨁ p : Nat.Primes, AddCommGroup.primaryComponent A p.val) :
    (AddCommGroup.primaryDirectSumEquivTorsion A x : A) =
      AddCommGroup.primaryDirectSumToAddCommGroup A x := rfl

/-- Summing `(AddCommGroup.primaryDirectSumEquivTorsion A).symm z` recovers `z.1`. -/
@[simp, grind =]
lemma AddCommGroup.primaryDirectSumToAddCommGroup_primaryDirectSumEquivTorsion_symm {A : Type*}
    [AddCommGroup A] (z : AddCommGroup.torsion A) :
    AddCommGroup.primaryDirectSumToAddCommGroup A
      ((AddCommGroup.primaryDirectSumEquivTorsion A).symm z) = z.val :=
  (AddCommGroup.coe_primaryDirectSumEquivTorsion_apply _).symm.trans
    (congrArg Subtype.val ((AddCommGroup.primaryDirectSumEquivTorsion A).apply_symm_apply z))

/-- Inverse of `AddCommGroup.primaryDirectSumEquivTorsion` on a `p`-primary element `y`. -/
@[simp, grind =] lemma AddCommGroup.primaryDirectSumEquivTorsion_symm_mk {A : Type*}
    [AddCommGroup A] (p : Nat.Primes) (y : AddCommGroup.primaryComponent A p.val)
    (hy : y.val ∈ AddCommGroup.torsion A) :
    (AddCommGroup.primaryDirectSumEquivTorsion A).symm ⟨y.val, hy⟩ =
      DirectSum.of (fun q : Nat.Primes ↦ AddCommGroup.primaryComponent A q.val) p y :=
  AddCommGroup.primaryDirectSumToAddCommGroup_injective A (by simp)

/-- Primary isomorphism $\bigoplus_{p \in \mathbb{P}} A[p^\infty] \simeq^+ A$ for periodic $A$. -/
noncomputable def IsAddTorsion.primaryDirectSumEquiv {A : Type*} [AddCommGroup A]
    (hA : IsAddTorsion A) : (⨁ p : Nat.Primes, AddCommGroup.primaryComponent A p.val) ≃+ A :=
  (AddCommGroup.primaryDirectSumEquivTorsion A).trans hA.torsionAddEquiv

/-- Definitional equation for `IsAddTorsion.primaryDirectSumEquiv`. -/
lemma IsAddTorsion.primaryDirectSumEquiv_def {A : Type*} [AddCommGroup A] (hA : IsAddTorsion A) :
    hA.primaryDirectSumEquiv =
      (AddCommGroup.primaryDirectSumEquivTorsion A).trans hA.torsionAddEquiv := rfl

/-- Evaluation of `IsAddTorsion.primaryDirectSumEquiv` agrees with summation into `A`. -/
@[simp, grind =] lemma IsAddTorsion.primaryDirectSumEquiv_apply {A : Type*} [AddCommGroup A]
    (hA : IsAddTorsion A) (x : ⨁ p : Nat.Primes, AddCommGroup.primaryComponent A p.val) :
    hA.primaryDirectSumEquiv x = AddCommGroup.primaryDirectSumToAddCommGroup A x := rfl

/-- Inverse of `IsAddTorsion.primaryDirectSumEquiv` on a `p`-primary element `y`. -/
@[simp, grind =] lemma IsAddTorsion.primaryDirectSumEquiv_symm_coe {A : Type*} [AddCommGroup A]
    (hA : IsAddTorsion A) (p : Nat.Primes) (y : AddCommGroup.primaryComponent A p.val) :
    hA.primaryDirectSumEquiv.symm y.val =
      DirectSum.of (fun q : Nat.Primes ↦ AddCommGroup.primaryComponent A q.val) p y :=
  hA.primaryDirectSumEquiv.injective (by simp)
end PrimaryDecomposition

section CoprimePeriodicDirectProducts
/-- Monoids $H$ and $K$ are *periodic of coprime orders* if both are torsion with coprime orders. -/
@[to_additive /-- Additive monoids $H$ and $K$ are *periodic of coprime additive orders*. -/]
def AreCoprimeMulTorsion (H K : Type*) [Monoid H] [Monoid K] : Prop :=
  IsMulTorsion H ∧ IsMulTorsion K ∧ ∀ (h : H) (k : K), Nat.Coprime (orderOf h) (orderOf k)

/-- Definitional characterization of `AreCoprimeMulTorsion H K`. -/
@[to_additive (attr := simp, grind =)
  /-- Definitional characterization of `AreCoprimeAddTorsion H K`. -/]
lemma areCoprimeMulTorsion_iff {H K : Type*} [Monoid H]
    [Monoid K] : AreCoprimeMulTorsion H K ↔
      IsMulTorsion H ∧ IsMulTorsion K ∧ ∀ (h : H) (k : K), Nat.Coprime (orderOf h) (orderOf k) :=
  Iff.rfl

/-- Symmetry of `AreCoprimeMulTorsion`. -/
@[to_additive /-- Symmetry of `AreCoprimeAddTorsion`. -/]
theorem AreCoprimeMulTorsion.symm {H K : Type*} [Monoid H] [Monoid K]
    (hHK : AreCoprimeMulTorsion H K) : AreCoprimeMulTorsion K H :=
  ⟨hHK.2.1, hHK.1, fun k h ↦ (hHK.2.2 h k).symm⟩
end CoprimePeriodicDirectProducts

section CoprimePeriodicBinary
variable {H K : Type*} [Group H] [Group K]

/-- On groups, `AreCoprimeMulTorsion H K` iff periodic with $o(H) \cap o(K) \subseteq \{1\}$. -/
@[to_additive
  /-- On additive groups, `AreCoprimeAddTorsion H K` iff periodic with
  $o(H) \cap o(K) \subseteq \{1\}$. -/]
theorem areCoprimeMulTorsion_iff_mulOrderSet_inter_subset :
    AreCoprimeMulTorsion H K ↔ IsMulTorsion H ∧ IsMulTorsion K ∧
      mulOrderSet (Set.univ : Set H) ∩ mulOrderSet (Set.univ : Set K) ⊆ {1} := by
  refine ⟨fun ⟨hH, hK, hcop⟩ ↦ ⟨hH, hK, ?_⟩, fun ⟨hH, hK, hinter⟩ ↦ ⟨hH, hK, fun h k ↦ ?_⟩⟩
  · rintro m ⟨⟨h, -, rfl⟩, ⟨k, -, hk⟩⟩
    rw [extOrderOf_of_isOfFinOrder (hH h), extOrderOf_of_isOfFinOrder (hK k), Nat.cast_inj] at hk
    have h1 : orderOf h = 1 := by have hc := hcop h k; rwa [hk, Nat.coprime_self] at hc
    rw [Set.mem_singleton_iff, extOrderOf_of_isOfFinOrder (hH h), h1, Nat.cast_one]
  · let d := Nat.gcd (orderOf h) (orderOf k)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (orderOf k) (hH h).orderOf_pos
    have hmemH : (d : ℕ∞) ∈ mulOrderSet ((⊤ : Subgroup H) : Set H) :=
      Subgroup.coe_mem_mulOrderSet_of_dvd
        ⟨h, trivial, extOrderOf_of_isOfFinOrder (hH h)⟩ hd_pos (Nat.gcd_dvd_left _ _)
    have hmemK : (d : ℕ∞) ∈ mulOrderSet ((⊤ : Subgroup K) : Set K) :=
      Subgroup.coe_mem_mulOrderSet_of_dvd
        ⟨k, trivial, extOrderOf_of_isOfFinOrder (hK k)⟩ hd_pos (Nat.gcd_dvd_right _ _)
    rw [Subgroup.coe_top] at hmemH hmemK
    exact Nat.cast_inj.mp (Set.mem_singleton_iff.mp (hinter ⟨hmemH, hmemK⟩))

/-- Under `AreCoprimeMulTorsion H K`, `(MonoidHom.inl H K).range` is order-characteristic. -/
@[to_additive
  /-- Under `AreCoprimeAddTorsion H K`, `(AddMonoidHom.inl H K).range` is order-characteristic. -/]
theorem AreCoprimeMulTorsion.isMulOrderCharacteristic_range_inl
    (hHK : AreCoprimeMulTorsion H K) :
    IsMulOrderCharacteristic ((MonoidHom.inl H K).range : Set (H × K)) := by
  rintro ⟨h, k⟩ ⟨_, ⟨h₀, rfl⟩, hord⟩; simp only [MonoidHom.inl_apply] at hord
  rw [extOrderOf_of_isOfFinOrder ((hHK.1 h₀).prod_mk IsOfFinOrder.one),
    extOrderOf_of_isOfFinOrder ((hHK.1 h).prod_mk (hHK.2.1 k)), Nat.cast_inj,
    Prod.orderOf_mk, Prod.orderOf_mk, orderOf_one, Nat.lcm_one_right] at hord
  have hdvd : orderOf k ∣ orderOf h₀ := hord.symm ▸ Nat.dvd_lcm_right (orderOf h) (orderOf k)
  exact ⟨h, Prod.ext rfl (orderOf_eq_one_iff.mp
    (Nat.dvd_one.mp ((hHK.2.2 h₀ k).gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl))).symm⟩

/-- Under `AreCoprimeMulTorsion H K`, `(MonoidHom.inr H K).range` is order-characteristic. -/
@[to_additive
  /-- Under `AreCoprimeAddTorsion H K`, `(AddMonoidHom.inr H K).range` is order-characteristic. -/]
theorem AreCoprimeMulTorsion.isMulOrderCharacteristic_range_inr
    (hHK : AreCoprimeMulTorsion H K) :
    IsMulOrderCharacteristic ((MonoidHom.inr H K).range : Set (H × K)) := by
  rintro ⟨h, k⟩ ⟨_, ⟨k₀, rfl⟩, hord⟩; simp only [MonoidHom.inr_apply] at hord
  rw [extOrderOf_of_isOfFinOrder (IsOfFinOrder.one.prod_mk (hHK.2.1 k₀)),
    extOrderOf_of_isOfFinOrder ((hHK.1 h).prod_mk (hHK.2.1 k)), Nat.cast_inj,
    Prod.orderOf_mk, Prod.orderOf_mk, orderOf_one, Nat.lcm_one_left] at hord
  have hdvd : orderOf h ∣ orderOf k₀ := hord.symm ▸ Nat.dvd_lcm_left (orderOf h) (orderOf k)
  exact ⟨k, Prod.ext (orderOf_eq_one_iff.mp
    (Nat.dvd_one.mp ((hHK.2.2 h k₀).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd))).symm rfl⟩

/-- Under `AreCoprimeMulTorsion H K`, every subgroup $L \le H \times K$ splits via projections. -/
@[to_additive
  /-- Under `AreCoprimeAddTorsion H K`, every additive subgroup $L \le H \times K$ splits via
  projections. -/]
theorem AreCoprimeMulTorsion.eq_prod_map (hHK : AreCoprimeMulTorsion H K)
    (L : Subgroup (H × K)) : L = (L.map (MonoidHom.fst H K)).prod (L.map (MonoidHom.snd H K)) := by
  have h₁ : L.map (MonoidHom.fst H K) ≤ L.goursatFst := fun h ⟨⟨h', k⟩, hmem, heq⟩ ↦
    heq ▸ Subgroup.mem_goursatFst.mpr (Subgroup.mem_of_pow_mem_of_coprime
      ((Prod.ext rfl (by simp [pow_orderOf_eq_one]) : (h', (1 : K)) ^ orderOf k =
        (h', k) ^ orderOf k) ▸ L.pow_mem hmem (orderOf k))
      ((Prod.ext (by simp [pow_orderOf_eq_one]) (by simp) : (h', (1 : K)) ^ orderOf h' = 1) ▸
        L.one_mem) (hHK.2.2 h' k).symm)
  have h₂ : L.map (MonoidHom.snd H K) ≤ L.goursatSnd := fun k ⟨⟨h, k'⟩, hmem, heq⟩ ↦
    heq ▸ Subgroup.mem_goursatSnd.mpr (Subgroup.mem_of_pow_mem_of_coprime
      ((Prod.ext (by simp [pow_orderOf_eq_one]) rfl : ((1 : H), k') ^ orderOf h =
        (h, k') ^ orderOf h) ▸ L.pow_mem hmem (orderOf h))
      ((Prod.ext (by simp) (by simp [pow_orderOf_eq_one]) : ((1 : H), k') ^ orderOf k' = 1) ▸
        L.one_mem) (hHK.2.2 h k'))
  exact le_antisymm (Subgroup.le_prod_iff.mpr ⟨le_rfl, le_rfl⟩)
    ((Subgroup.prod_mono h₁ h₂).trans (Subgroup.goursatFst_prod_goursatSnd_le L))

/-- Subgroup lattice order isomorphism on $H \times K$ under `AreCoprimeMulTorsion H K`. -/
@[to_additive /-- Additive subgroup lattice order isomorphism under `AreCoprimeAddTorsion`. -/]
def AreCoprimeMulTorsion.subgroupOrderIso (hHK : AreCoprimeMulTorsion H K) :
    Subgroup (H × K) ≃o Subgroup H × Subgroup K where
  toFun L := (L.map (MonoidHom.fst H K), L.map (MonoidHom.snd H K))
  invFun P := P.1.prod P.2
  left_inv L := (hHK.eq_prod_map L).symm
  right_inv P := Prod.ext
    (by ext h; simp only [Subgroup.mem_map, MonoidHom.coe_fst, Subgroup.mem_prod, Prod.exists]
        exact ⟨fun ⟨_, _, ⟨hh, _⟩, heq⟩ ↦ heq ▸ hh, fun hh ↦ ⟨h, 1, ⟨hh, P.2.one_mem⟩, rfl⟩⟩)
    (by ext k; simp only [Subgroup.mem_map, MonoidHom.coe_snd, Subgroup.mem_prod, Prod.exists]
        exact ⟨fun ⟨_, _, ⟨_, hk⟩, heq⟩ ↦ heq ▸ hk, fun hk ↦ ⟨1, k, ⟨P.1.one_mem, hk⟩, rfl⟩⟩)
  map_rel_iff' {L₁ L₂} := by
    refine ⟨fun h ↦ ?_, fun hle ↦ ⟨Subgroup.map_mono hle, Subgroup.map_mono hle⟩⟩
    rw [hHK.eq_prod_map L₁, hHK.eq_prod_map L₂]; exact Subgroup.prod_mono h.1 h.2

/-- Definitional equation for `AreCoprimeMulTorsion.subgroupOrderIso`. -/
@[to_additive /-- Definitional equation for `AreCoprimeAddTorsion.addSubgroupOrderIso`. -/]
lemma AreCoprimeMulTorsion.subgroupOrderIso_def (hHK : AreCoprimeMulTorsion H K) :
    hHK.subgroupOrderIso = ⟨⟨fun L ↦ (L.map (.fst H K), L.map (.snd H K)), fun P ↦ P.1.prod P.2,
      fun L ↦ (hHK.eq_prod_map L).symm, hHK.subgroupOrderIso.right_inv⟩,
      hHK.subgroupOrderIso.map_rel_iff'⟩ := rfl

/-- Forward application of `AreCoprimeMulTorsion.subgroupOrderIso` takes coordinate projections. -/
@[to_additive (attr := simp, grind =)
  /-- Forward application of `AreCoprimeAddTorsion.addSubgroupOrderIso` takes coordinate
  projections. -/]
lemma AreCoprimeMulTorsion.subgroupOrderIso_apply (hHK : AreCoprimeMulTorsion H K)
    (L : Subgroup (H × K)) :
    hHK.subgroupOrderIso L = (L.map (MonoidHom.fst H K), L.map (MonoidHom.snd H K)) := rfl

/-- Inverse of `AreCoprimeMulTorsion.subgroupOrderIso` forms the product subgroup `P.1.prod P.2`. -/
@[to_additive (attr := simp, grind =)
  /-- Inverse of `AreCoprimeAddTorsion.addSubgroupOrderIso` forms `P.1.prod P.2`. -/]
lemma AreCoprimeMulTorsion.subgroupOrderIso_symm_apply (hHK : AreCoprimeMulTorsion H K)
    (P : Subgroup H × Subgroup K) : hHK.subgroupOrderIso.symm P = P.1.prod P.2 := rfl

/-- A product subgroup `L₁.prod L₂` of $H \times K$ is normal iff both factors are normal. -/
@[to_additive
  /-- A product additive subgroup `L₁.prod L₂` of $H \times K$ is normal iff both factors are. -/]
theorem Subgroup.prod_normal_iff {L₁ : Subgroup H} {L₂ : Subgroup K} :
    (L₁.prod L₂).Normal ↔ L₁.Normal ∧ L₂.Normal :=
  ⟨fun hN ↦ ⟨⟨fun x hx g ↦ (hN.conj_mem (x, 1) ⟨hx, L₂.one_mem⟩ (g, 1)).1⟩,
    ⟨fun y hy g ↦ (hN.conj_mem (1, y) ⟨L₁.one_mem, hy⟩ (1, g)).2⟩⟩,
    fun ⟨_, _⟩ ↦ Subgroup.prod_normal L₁ L₂⟩

/-- Under `AreCoprimeMulTorsion H K`, $L \le H \times K$ is normal iff both projections are. -/
@[to_additive
  /-- Under `AreCoprimeAddTorsion H K`, $L \le H \times K$ is normal iff both projections are. -/]
theorem AreCoprimeMulTorsion.normal_iff (hHK : AreCoprimeMulTorsion H K)
    {L : Subgroup (H × K)} :
    L.Normal ↔ (L.map (MonoidHom.fst H K)).Normal ∧ (L.map (MonoidHom.snd H K)).Normal := by
  conv_lhs => rw [hHK.eq_prod_map L]
  exact Subgroup.prod_normal_iff
end CoprimePeriodicBinary

section CoprimePeriodicWitnesses
/-- Non-vacuity witness: nontrivial periodic groups of coprime orders. -/
theorem exists_nontrivial_areCoprimeMulTorsion :
    ∃ (H K : Type) (_ : Group H) (_ : Group K) (_ : Nontrivial H) (_ : Nontrivial K),
      AreCoprimeMulTorsion H K := by
  let H : Type := Multiplicative (ZMod 2); let K : Type := Multiplicative (ZMod 3)
  have hH_nt : Nontrivial H := ⟨.ofAdd 0, .ofAdd 1, by decide⟩
  have hK_nt : Nontrivial K := ⟨.ofAdd 0, .ofAdd 1, by decide⟩
  refine ⟨H, K, inferInstanceAs (Group H), inferInstanceAs (Group K), hH_nt, hK_nt,
    isMulTorsion_of_finite, isMulTorsion_of_finite, fun h k ↦ ?_⟩
  exact ((by decide : Nat.Coprime 2 3).coprime_dvd_left
    (orderOf_dvd_of_pow_eq_one (by revert h; decide))).coprime_dvd_right
    (orderOf_dvd_of_pow_eq_one (by revert k; decide))

/-- Non-tautology witness: nontrivial groups failing `AreCoprimeMulTorsion`. -/
theorem exists_nontrivial_not_areCoprimeMulTorsion :
    ∃ (H K : Type) (_ : Group H) (_ : Group K) (_ : Nontrivial H) (_ : Nontrivial K),
      ¬ AreCoprimeMulTorsion H K := by
  let G := Multiplicative (ZMod 2); have hG_nt : Nontrivial G := ⟨.ofAdd 0, .ofAdd 1, by decide⟩
  refine ⟨G, G, inferInstanceAs (Group G), inferInstanceAs (Group G), hG_nt, hG_nt, ?_⟩
  rintro ⟨-, -, hcop⟩; obtain ⟨g, hg⟩ := @exists_ne G hG_nt 1
  exact hg (orderOf_eq_one_iff.mp ((Nat.coprime_self (orderOf g)).mp (hcop g g)))

/-- Non-vacuity witness: nontrivial group with proper nontrivial order-characteristic subgroup. -/
theorem exists_nontrivial_isMulOrderCharacteristic :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (H : Subgroup G),
      H ≠ ⊥ ∧ H ≠ ⊤ ∧ IsMulOrderCharacteristic (H : Set G) := by
  obtain ⟨A, B, _, _, hntA, hntB, hAB⟩ := exists_nontrivial_areCoprimeMulTorsion
  refine ⟨A × B, inferInstance, inferInstance, (MonoidHom.inl A B).range, fun hbot ↦ ?_,
    fun htop ↦ ?_, hAB.isMulOrderCharacteristic_range_inl⟩
  · obtain ⟨a, ha⟩ := exists_ne (1 : A)
    exact ha (congrArg Prod.fst (Subgroup.mem_bot.mp (by rw [← hbot]; exact ⟨a, rfl⟩)))
  · obtain ⟨b, hb⟩ := exists_ne (1 : B); rcases htop ▸ Subgroup.mem_top ((1 : A), b) with ⟨a, ha⟩
    exact hb (congrArg Prod.snd ha).symm
end CoprimePeriodicWitnesses

section CoprimeProdHomSplitting
variable {H₁ K₁ H₂ K₂ : Type*} [Group H₁] [Group K₁] [Group H₂] [Group K₂]

/-- Cross-coprime periodic product homomorphisms factor diagonally via `MonoidHom.prodMap`. -/
@[to_additive
  /-- Cross-coprime periodic product additive homomorphisms factor diagonally via
  `AddMonoidHom.prodMap`. -/]
theorem MonoidHom.eq_prodMap_of_coprime_orderOf (hHK : AreCoprimeMulTorsion H₁ K₂)
    (hKH : AreCoprimeMulTorsion K₁ H₂) (θ : H₁ × K₁ →* H₂ × K₂) :
    θ = MonoidHom.prodMap ((MonoidHom.fst H₂ K₂).comp (θ.comp (MonoidHom.inl H₁ K₁)))
          ((MonoidHom.snd H₂ K₂).comp (θ.comp (MonoidHom.inr H₁ K₁))) := by
  refine MonoidHom.ext fun ⟨h₁, k₁⟩ ↦ ?_
  have hsplit : (h₁, k₁) = (h₁, (1 : K₁)) * ((1 : H₁), k₁) := by ext <;> simp
  let ψ₁ : K₁ →* H₂ := (MonoidHom.fst H₂ K₂).comp (θ.comp (MonoidHom.inr H₁ K₁))
  let ψ₂ : H₁ →* K₂ := (MonoidHom.snd H₂ K₂).comp (θ.comp (MonoidHom.inl H₁ K₁))
  have h0₁ : (θ (1, k₁)).1 = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp
    ((hKH.2.2 k₁ (ψ₁ k₁)).gcd_eq_one ▸ Nat.dvd_gcd (orderOf_map_dvd ψ₁ k₁) dvd_rfl))
  have h0₂ : (θ (h₁, 1)).2 = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp
    ((hHK.2.2 h₁ (ψ₂ h₁)).gcd_eq_one ▸ Nat.dvd_gcd (orderOf_map_dvd ψ₂ h₁) dvd_rfl))
  exact Prod.ext (by (conv_lhs => rw [hsplit, map_mul, Prod.fst_mul, h0₁, mul_one]); rfl)
    (by (conv_lhs => rw [hsplit, map_mul, Prod.snd_mul, h0₂, one_mul]); rfl)

/-- Homomorphism splitting $(H_1 \times K_1 \to^* H_2 \times K_2) \simeq (H_1 \to^* H_2) \times
(K_1 \to^* K_2)$ for cross-coprime periodic groups. -/
@[to_additive coprimeProdAddMonoidHomEquiv /-- Homomorphism splitting on $H_1 \times K_1 \to^+
H_2 \times K_2$ for cross-coprime periodic additive groups. -/]
def coprimeProdMonoidHomEquiv (hHK : AreCoprimeMulTorsion H₁ K₂)
    (hKH : AreCoprimeMulTorsion K₁ H₂) :
    (H₁ × K₁ →* H₂ × K₂) ≃ (H₁ →* H₂) × (K₁ →* K₂) where
  toFun θ := ((MonoidHom.fst H₂ K₂).comp (θ.comp (MonoidHom.inl H₁ K₁)),
    (MonoidHom.snd H₂ K₂).comp (θ.comp (MonoidHom.inr H₁ K₁)))
  invFun f := MonoidHom.prodMap f.1 f.2
  left_inv θ := (MonoidHom.eq_prodMap_of_coprime_orderOf hHK hKH θ).symm
  right_inv f := by ext x <;> simp

/-- Definitional equation for `coprimeProdMonoidHomEquiv`. -/
@[to_additive /-- Definitional equation for `coprimeProdAddMonoidHomEquiv`. -/]
lemma coprimeProdMonoidHomEquiv_def (hHK : AreCoprimeMulTorsion H₁ K₂)
    (hKH : AreCoprimeMulTorsion K₁ H₂) :
    coprimeProdMonoidHomEquiv hHK hKH =
      ⟨fun θ ↦ ((MonoidHom.fst H₂ K₂).comp (θ.comp (MonoidHom.inl H₁ K₁)),
          (MonoidHom.snd H₂ K₂).comp (θ.comp (MonoidHom.inr H₁ K₁))),
        fun f ↦ MonoidHom.prodMap f.1 f.2, (coprimeProdMonoidHomEquiv hHK hKH).left_inv,
        (coprimeProdMonoidHomEquiv hHK hKH).right_inv⟩ := rfl

/-- Forward application of `coprimeProdMonoidHomEquiv` extracts coordinate homomorphisms. -/
@[to_additive (attr := simp, grind =)
  /-- Forward application of `coprimeProdAddMonoidHomEquiv` extracts coordinate homomorphisms. -/]
lemma coprimeProdMonoidHomEquiv_apply (hHK : AreCoprimeMulTorsion H₁ K₂)
    (hKH : AreCoprimeMulTorsion K₁ H₂) (θ : H₁ × K₁ →* H₂ × K₂) :
    coprimeProdMonoidHomEquiv hHK hKH θ =
      ((MonoidHom.fst H₂ K₂).comp (θ.comp (MonoidHom.inl H₁ K₁)),
        (MonoidHom.snd H₂ K₂).comp (θ.comp (MonoidHom.inr H₁ K₁))) := rfl

/-- Inverse of `coprimeProdMonoidHomEquiv` sends `(f.1, f.2)` to `MonoidHom.prodMap f.1 f.2`. -/
@[to_additive (attr := simp, grind =)
  /-- Inverse of `coprimeProdAddMonoidHomEquiv` sends `(f.1, f.2)` to
  `AddMonoidHom.prodMap f.1 f.2`. -/]
lemma coprimeProdMonoidHomEquiv_symm_apply (hHK : AreCoprimeMulTorsion H₁ K₂)
    (hKH : AreCoprimeMulTorsion K₁ H₂) (f : (H₁ →* H₂) × (K₁ →* K₂)) :
    (coprimeProdMonoidHomEquiv hHK hKH).symm f = MonoidHom.prodMap f.1 f.2 := rfl

/-- `MonoidHom.prodMap f g` is injective iff both `f` and `g` are injective. -/
@[to_additive /-- `AddMonoidHom.prodMap f g` is injective iff both `f` and `g` are injective. -/]
theorem MonoidHom.prodMap_injective_iff (f : H₁ →* H₂) (g : K₁ →* K₂) :
    Function.Injective (MonoidHom.prodMap f g) ↔ Function.Injective f ∧ Function.Injective g :=
  ⟨fun hinj ↦ ⟨fun x y hxy ↦ congrArg Prod.fst (hinj (a₁ := (x, 1)) (a₂ := (y, 1))
    (Prod.ext hxy rfl)), fun x y hxy ↦ congrArg Prod.snd (hinj (a₁ := (1, x)) (a₂ := (1, y))
      (Prod.ext rfl hxy))⟩, fun ⟨hf, hg⟩ ↦ hf.prodMap hg⟩

/-- `MonoidHom.prodMap f g` is surjective iff both `f` and `g` are surjective. -/
@[to_additive /-- `AddMonoidHom.prodMap f g` is surjective iff both `f` and `g` are surjective. -/]
theorem MonoidHom.prodMap_surjective_iff (f : H₁ →* H₂) (g : K₁ →* K₂) :
    Function.Surjective (MonoidHom.prodMap f g) ↔
      Function.Surjective f ∧ Function.Surjective g :=
  ⟨fun hsurj ↦ ⟨fun h₂ ↦ let ⟨⟨h₁, _⟩, heq⟩ := hsurj (h₂, 1); ⟨h₁, congrArg Prod.fst heq⟩,
    fun k₂ ↦ let ⟨⟨_, k₁⟩, heq⟩ := hsurj (1, k₂); ⟨k₁, congrArg Prod.snd heq⟩⟩,
    fun ⟨hf, hg⟩ ↦ hf.prodMap hg⟩

/-- `MonoidHom.prodMap f g` is bijective iff both `f` and `g` are bijective. -/
@[to_additive /-- `AddMonoidHom.prodMap f g` is bijective iff both `f` and `g` are bijective. -/]
theorem MonoidHom.prodMap_bijective_iff (f : H₁ →* H₂) (g : K₁ →* K₂) :
    Function.Bijective (MonoidHom.prodMap f g) ↔ Function.Bijective f ∧ Function.Bijective g := by
  simp only [Function.Bijective, MonoidHom.prodMap_injective_iff, MonoidHom.prodMap_surjective_iff]
  tauto

/-- Isomorphism splitting $(H_1 \times K_1 \simeq^* H_2 \times K_2) \simeq (H_1 \simeq^* H_2)
\times (K_1 \simeq^* K_2)$ for cross-coprime periodic groups. -/
@[to_additive coprimeProdAddEquiv /-- Isomorphism splitting on $H_1 \times K_1 \simeq^+
H_2 \times K_2$ for cross-coprime periodic additive groups. -/]
noncomputable def coprimeProdMulEquiv (hHK₁₂ : AreCoprimeMulTorsion H₁ K₂)
    (hKH₁₂ : AreCoprimeMulTorsion K₁ H₂) :
    (H₁ × K₁ ≃* H₂ × K₂) ≃ (H₁ ≃* H₂) × (K₁ ≃* K₂) where
  toFun e :=
    let hbij := (MonoidHom.prodMap_bijective_iff
      (coprimeProdMonoidHomEquiv hHK₁₂ hKH₁₂ e.toMonoidHom).1
      (coprimeProdMonoidHomEquiv hHK₁₂ hKH₁₂ e.toMonoidHom).2).mp
      ((MonoidHom.eq_prodMap_of_coprime_orderOf hHK₁₂ hKH₁₂ e.toMonoidHom) ▸
        (e.bijective : Function.Bijective e.toMonoidHom))
    (.ofBijective _ hbij.1, .ofBijective _ hbij.2)
  invFun e := MulEquiv.prodCongr e.1 e.2
  left_inv e := MulEquiv.ext fun x ↦
    DFunLike.congr_fun (MonoidHom.eq_prodMap_of_coprime_orderOf hHK₁₂ hKH₁₂ e.toMonoidHom).symm x
  right_inv _ := Prod.ext (MulEquiv.ext fun _ ↦ rfl) (MulEquiv.ext fun _ ↦ rfl)

/-- Definitional equation for `coprimeProdMulEquiv`. -/
@[to_additive /-- Definitional equation for `coprimeProdAddEquiv`. -/]
lemma coprimeProdMulEquiv_def (hHK₁₂ : AreCoprimeMulTorsion H₁ K₂)
    (hKH₁₂ : AreCoprimeMulTorsion K₁ H₂) :
    coprimeProdMulEquiv hHK₁₂ hKH₁₂ = ⟨(coprimeProdMulEquiv hHK₁₂ hKH₁₂).toFun,
      fun e ↦ .prodCongr e.1 e.2, (coprimeProdMulEquiv hHK₁₂ hKH₁₂).left_inv,
      (coprimeProdMulEquiv hHK₁₂ hKH₁₂).right_inv⟩ := rfl

/-- Evaluation of the first coordinate isomorphism extracted by `coprimeProdMulEquiv`. -/
@[to_additive (attr := simp, grind =)
  /-- Evaluation of the first coordinate isomorphism extracted by `coprimeProdAddEquiv`. -/]
lemma coprimeProdMulEquiv_fst_apply (hHK₁₂ : AreCoprimeMulTorsion H₁ K₂)
    (hKH₁₂ : AreCoprimeMulTorsion K₁ H₂) (e : H₁ × K₁ ≃* H₂ × K₂) (h₁ : H₁) :
    (coprimeProdMulEquiv hHK₁₂ hKH₁₂ e).1 h₁ = (e (h₁, 1)).1 := rfl

/-- Evaluation of the second coordinate isomorphism extracted by `coprimeProdMulEquiv`. -/
@[to_additive (attr := simp, grind =)
  /-- Evaluation of the second coordinate isomorphism extracted by `coprimeProdAddEquiv`. -/]
lemma coprimeProdMulEquiv_snd_apply (hHK₁₂ : AreCoprimeMulTorsion H₁ K₂)
    (hKH₁₂ : AreCoprimeMulTorsion K₁ H₂) (e : H₁ × K₁ ≃* H₂ × K₂) (k₁ : K₁) :
    (coprimeProdMulEquiv hHK₁₂ hKH₁₂ e).2 k₁ = (e (1, k₁)).2 := rfl

/-- Inverse of `coprimeProdMulEquiv` sends `(e.1, e.2)` to `MulEquiv.prodCongr e.1 e.2`. -/
@[to_additive (attr := simp, grind =)
  /-- Inverse of `coprimeProdAddEquiv` sends `(e.1, e.2)` to `AddEquiv.prodCongr e.1 e.2`. -/]
lemma coprimeProdMulEquiv_symm_apply (hHK₁₂ : AreCoprimeMulTorsion H₁ K₂)
    (hKH₁₂ : AreCoprimeMulTorsion K₁ H₂) (e : (H₁ ≃* H₂) × (K₁ ≃* K₂)) :
    (coprimeProdMulEquiv hHK₁₂ hKH₁₂).symm e = MulEquiv.prodCongr e.1 e.2 := rfl
end CoprimeProdHomSplitting

section PairwiseCoprimeDirectSum
open scoped DirectSum

/-- Indexed family $(A_i)_i$ of additive torsion monoids with pairwise coprime element orders. -/
def IsPairwiseCoprimeAddTorsion {ι : Type*} (A : ι → Type*) [∀ i, AddCommMonoid (A i)] : Prop :=
  (∀ i, IsAddTorsion (A i)) ∧
    Pairwise fun i j ↦ ∀ (x : A i) (y : A j), Nat.Coprime (addOrderOf x) (addOrderOf y)

/-- Definitional characterization of `IsPairwiseCoprimeAddTorsion`. -/
@[simp, grind =] lemma isPairwiseCoprimeAddTorsion_iff {ι : Type*} {A : ι → Type*}
    [∀ i, AddCommMonoid (A i)] : IsPairwiseCoprimeAddTorsion A ↔ (∀ i, IsAddTorsion (A i)) ∧
      Pairwise fun i j ↦ ∀ (x : A i) (y : A j), Nat.Coprime (addOrderOf x) (addOrderOf y) := Iff.rfl

/-- Primary components $(G[p^\infty])_{p \in I}$ over primes $I$ are pairwise-coprime torsion. -/
theorem AddCommGroup.isPairwiseCoprimeAddTorsion_primaryComponent (G : Type*) [AddCommGroup G]
    {I : Set ℕ} (hI : ∀ p ∈ I, p.Prime) :
    IsPairwiseCoprimeAddTorsion (fun p : I ↦ AddCommGroup.primaryComponent G p.val) := by
  refine ⟨fun p ⟨x, k, hk⟩ ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨p.val ^ k, pow_pos (hI p.val p.property).pos k, Subtype.ext hk⟩,
    fun p q hpq ⟨x, kx, hkx⟩ ⟨y, ky, hky⟩ ↦ ?_⟩
  have hcop := (((Nat.coprime_primes (hI p.val p.property) (hI q.val q.property)).mpr
    (Subtype.ext_iff.not.mp hpq)).pow_left kx).pow_right ky
  exact (hcop.coprime_dvd_left (addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext hkx))
    ).coprime_dvd_right (addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext hky))

/-- Non-vacuity witness for `IsPairwiseCoprimeAddTorsion` on nontrivial summands. -/
theorem exists_nontrivial_isPairwiseCoprimeAddTorsion :
    ∃ (ι : Type) (_ : Nontrivial ι) (A : ι → Type) (_ : ∀ i, AddCommGroup (A i))
      (_ : ∀ i, Nontrivial (A i)), IsPairwiseCoprimeAddTorsion A := by
  refine ⟨Fin 2, inferInstance, fun i ↦ ZMod (if i = 0 then 2 else 3), inferInstance,
    fun i ↦ by fin_cases i <;> dsimp <;> infer_instance, fun i ↦ ?_, fun i j hij x y ↦ ?_⟩
  · fin_cases i <;> exact isAddTorsion_of_finite
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ((by decide : Nat.Coprime 2 3).coprime_dvd_left (addOrderOf_dvd_of_nsmul_eq_zero
        (by revert x; decide))).coprime_dvd_right
        (addOrderOf_dvd_of_nsmul_eq_zero (by revert y; decide))
    · exact ((by decide : Nat.Coprime 3 2).coprime_dvd_left (addOrderOf_dvd_of_nsmul_eq_zero
        (by revert x; decide))).coprime_dvd_right
        (addOrderOf_dvd_of_nsmul_eq_zero (by revert y; decide))
    · exact (hij rfl).elim

/-- Non-tautology witness: constant two-summand family of a nontrivial group fails coprimality. -/
theorem not_isPairwiseCoprimeAddTorsion_const (A : Type*) [AddCommGroup A] [Nontrivial A] :
    ¬ IsPairwiseCoprimeAddTorsion (fun _ : Fin 2 ↦ A) := by
  rintro ⟨-, hpair⟩; obtain ⟨a, ha⟩ := exists_ne (0 : A)
  exact ha (AddMonoid.addOrderOf_eq_one_iff.mp
    ((Nat.coprime_self _).mp (hpair (by decide : (0 : Fin 2) ≠ 1) a a)))

/-- `DirectSum.map f` is bijective iff every component homomorphism `f i` is bijective. -/
theorem DirectSum.map_bijective_iff {ι : Type*} {A B : ι → Type*} [∀ i, AddCommGroup (A i)]
    [∀ i, AddCommGroup (B i)] (f : ∀ i, A i →+ B i) :
    Function.Bijective (DirectSum.map f) ↔ ∀ i, Function.Bijective (f i) := by
  simp only [Function.Bijective, DirectSum.map_injective, DirectSum.map_surjective]
  exact forall_and.symm

section DecidableIndex
variable {ι : Type*} [DecidableEq ι] {A B : ι → Type*}
  [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]

private lemma IsPairwiseCoprimeAddTorsion.of_mem_of_mem (hA : IsPairwiseCoprimeAddTorsion A)
    {L : AddSubgroup (⨁ i, A i)} {x : ⨁ i, A i} (hx : x ∈ L) (i : ι) :
    DirectSum.of A i (x i) ∈ L := by
  classical
  let s : Finset ι := x.support.erase i; let M : ℕ := ∏ j ∈ s, addOrderOf (x j)
  have hx_decomp : x = DirectSum.of A i (x i) + ∑ j ∈ s, DirectSum.of A j (x j) := by
    by_cases hi : i ∈ x.support
    · conv_lhs => rw [← DFinsupp.sum_single (f := x)]
      exact (Finset.add_sum_erase x.support (fun j ↦ DirectSum.of A j (x j)) hi).symm
    · dsimp only [s]; rw [not_ne_iff.mp (DFinsupp.mem_support_iff.not.mp hi), map_zero, zero_add,
        Finset.erase_eq_of_notMem hi]; exact (DFinsupp.sum_single (f := x)).symm
  have hM_tail : M • ∑ j ∈ s, DirectSum.of A j (x j) = 0 := by
    rw [Finset.smul_sum]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun k : ι ↦ addOrderOf (x k)) hj
    dsimp only [M]; rw [hc, mul_comm, mul_nsmul', ← map_nsmul, addOrderOf_nsmul_eq_zero,
      map_zero, nsmul_zero]
  have hM_mem : M • DirectSum.of A i (x i) ∈ L := by
    have hMx : M • x ∈ L := L.nsmul_mem hx M; rwa [hx_decomp, nsmul_add, hM_tail, add_zero] at hMx
  have hord_mem : addOrderOf (x i) • DirectSum.of A i (x i) ∈ L := by
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]; exact L.zero_mem
  exact AddSubgroup.mem_of_nsmul_mem_of_coprime hM_mem hord_mem
    (Nat.Coprime.prod_left fun j hj ↦ hA.2 (Finset.mem_erase.mp hj).1 (x j) (x i))

/-- Subgroup lattice order isomorphism on $\bigoplus_i A_i$ under `IsPairwiseCoprimeAddTorsion`. -/
def IsPairwiseCoprimeAddTorsion.directSumAddSubgroupOrderIso (hA : IsPairwiseCoprimeAddTorsion A) :
    AddSubgroup (⨁ i, A i) ≃o ∀ i, AddSubgroup (A i) where
  toFun L i := L.comap (DirectSum.of A i)
  invFun H :=
    { carrier := {x | ∀ i, x i ∈ H i}, zero_mem' := fun i ↦ (H i).zero_mem
      add_mem' := fun hx hy i ↦ (H i).add_mem (hx i) (hy i)
      neg_mem' := fun hx i ↦ (H i).neg_mem (hx i) }
  left_inv L := by
    classical
    ext x; refine ⟨fun hx ↦ ?_, fun hx i ↦ hA.of_mem_of_mem hx i⟩
    rw [← DFinsupp.sum_single (f := x)]; exact L.sum_mem fun j _ ↦ hx j
  right_inv H := by
    funext i; ext a; refine ⟨fun ha ↦ by simpa [DirectSum.of_eq_same] using ha i, fun ha j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; simpa [DirectSum.of_eq_same] using ha
    · rw [DirectSum.of_eq_of_ne i j a (Ne.symm hij)]; exact (H j).zero_mem
  map_rel_iff' {L₁ L₂} := by
    classical
    refine ⟨fun h x hx ↦ ?_, fun h i a ha ↦ h ha⟩
    rw [← DFinsupp.sum_single (f := x)]; exact L₂.sum_mem fun j _ ↦ h j (hA.of_mem_of_mem hx j)

/-- Definitional equation for `IsPairwiseCoprimeAddTorsion.directSumAddSubgroupOrderIso`. -/
lemma IsPairwiseCoprimeAddTorsion.directSumAddSubgroupOrderIso_def
    (hA : IsPairwiseCoprimeAddTorsion A) :
    hA.directSumAddSubgroupOrderIso = ⟨⟨fun L i ↦ L.comap (DirectSum.of A i), fun H ↦
      { carrier := {x | ∀ i, x i ∈ H i}, zero_mem' := fun i ↦ (H i).zero_mem
        add_mem' := fun hx hy i ↦ (H i).add_mem (hx i) (hy i)
        neg_mem' := fun hx i ↦ (H i).neg_mem (hx i) },
      hA.directSumAddSubgroupOrderIso.left_inv, hA.directSumAddSubgroupOrderIso.right_inv⟩,
      hA.directSumAddSubgroupOrderIso.map_rel_iff'⟩ := rfl

/-- Evaluation of `IsPairwiseCoprimeAddTorsion.directSumAddSubgroupOrderIso` at coordinate `i`. -/
@[simp, grind =] lemma IsPairwiseCoprimeAddTorsion.directSumAddSubgroupOrderIso_apply
    (hA : IsPairwiseCoprimeAddTorsion A) (L : AddSubgroup (⨁ i, A i)) (i : ι) :
    hA.directSumAddSubgroupOrderIso L i = L.comap (DirectSum.of A i) := rfl

/-- Membership criterion for
`(IsPairwiseCoprimeAddTorsion.directSumAddSubgroupOrderIso hA).symm`. -/
@[simp, grind =] lemma IsPairwiseCoprimeAddTorsion.mem_directSumAddSubgroupOrderIso_symm_iff
    (hA : IsPairwiseCoprimeAddTorsion A) (H : ∀ i, AddSubgroup (A i)) (x : ⨁ i, A i) :
    x ∈ hA.directSumAddSubgroupOrderIso.symm H ↔ ∀ i, x i ∈ H i := Iff.rfl

/-- Homomorphism splitting on $\bigoplus_i A_i \to^+ \bigoplus_i B_i$ under coprime torsion. -/
def directSumAddMonoidHomEquiv (hAB : ∀ i j, i ≠ j → AreCoprimeAddTorsion (A i) (B j)) :
    ((⨁ i, A i) →+ (⨁ i, B i)) ≃ ∀ i, A i →+ B i where
  toFun θ i := (DFinsupp.evalAddMonoidHom i).comp (θ.comp (DirectSum.of A i))
  invFun f := DirectSum.map f
  left_inv θ := DirectSum.addHom_ext fun i a ↦ by
    rw [DirectSum.map_of]; ext j; by_cases hij : i = j
    · subst hij; exact DirectSum.of_eq_same i ((θ (DirectSum.of A i a)) i)
    · rw [DirectSum.of_eq_of_ne i j _ (Ne.symm hij)]
      let ψ : A i →+ B j := (DFinsupp.evalAddMonoidHom j).comp (θ.comp (DirectSum.of A i))
      exact (AddMonoid.addOrderOf_eq_one_iff.mp (Nat.dvd_one.mp
        (((hAB i j hij).2.2 a (ψ a)).gcd_eq_one ▸
          Nat.dvd_gcd (addOrderOf_map_dvd ψ a) dvd_rfl))).symm
  right_inv f := funext fun i ↦ AddMonoidHom.ext fun a ↦
    (DirectSum.map_apply f i (DirectSum.of A i a)).trans (by simp [DirectSum.of_eq_same])

/-- Definitional equation for `directSumAddMonoidHomEquiv`. -/
lemma directSumAddMonoidHomEquiv_def (hAB : ∀ i j, i ≠ j → AreCoprimeAddTorsion (A i) (B j)) :
    directSumAddMonoidHomEquiv hAB = ⟨fun θ i ↦
      (DFinsupp.evalAddMonoidHom i).comp (θ.comp (DirectSum.of A i)), DirectSum.map,
      (directSumAddMonoidHomEquiv hAB).left_inv, (directSumAddMonoidHomEquiv hAB).right_inv⟩ := rfl

/-- Coordinate homomorphism extracted by `directSumAddMonoidHomEquiv`. -/
@[simp, grind =] lemma directSumAddMonoidHomEquiv_apply
    (hAB : ∀ i j, i ≠ j → AreCoprimeAddTorsion (A i) (B j))
    (θ : (⨁ i, A i) →+ (⨁ i, B i)) (i : ι) :
    directSumAddMonoidHomEquiv hAB θ i =
      (DFinsupp.evalAddMonoidHom i).comp (θ.comp (DirectSum.of A i)) := rfl

/-- Inverse of `directSumAddMonoidHomEquiv` sends a family `f` to `DirectSum.map f`. -/
@[simp, grind =] lemma directSumAddMonoidHomEquiv_symm_apply
    (hAB : ∀ i j, i ≠ j → AreCoprimeAddTorsion (A i) (B j)) (f : ∀ i, A i →+ B i) :
    (directSumAddMonoidHomEquiv hAB).symm f = DirectSum.map f := rfl

/-- Isomorphism splitting on $\bigoplus_i A_i \simeq^+ \bigoplus_i B_i$ under coprime torsion. -/
noncomputable def directSumAddEquiv (hAB : ∀ i j, i ≠ j → AreCoprimeAddTorsion (A i) (B j)) :
    ((⨁ i, A i) ≃+ (⨁ i, B i)) ≃ ∀ i, A i ≃+ B i where
  toFun e i := AddEquiv.ofBijective (directSumAddMonoidHomEquiv hAB e.toAddMonoidHom i) <| by
    have heq : DirectSum.map (directSumAddMonoidHomEquiv hAB e.toAddMonoidHom) = e.toAddMonoidHom :=
      (directSumAddMonoidHomEquiv hAB).left_inv e.toAddMonoidHom
    exact (DirectSum.map_bijective_iff _).mp (by rw [heq]; exact e.bijective) i
  invFun e := DFinsupp.mapRange.addEquiv e
  left_inv e := AddEquiv.ext fun x ↦ by
    ext i; have hx := congrArg (fun y : ⨁ j, B j ↦ y i)
      (DFunLike.congr_fun ((directSumAddMonoidHomEquiv hAB).left_inv e.toAddMonoidHom) x)
    exact (by simp : (DFinsupp.mapRange.addEquiv _ x) i = _).trans
      ((DirectSum.map_apply _ i x).symm.trans hx)
  right_inv e := funext fun i ↦ AddEquiv.ext fun a ↦ congrArg (e i) (DirectSum.of_eq_same i a)

/-- Definitional equation for `directSumAddEquiv`. -/
lemma directSumAddEquiv_def (hAB : ∀ i j, i ≠ j → AreCoprimeAddTorsion (A i) (B j)) :
    directSumAddEquiv hAB = ⟨(directSumAddEquiv hAB).toFun, fun e ↦ DFinsupp.mapRange.addEquiv e,
      (directSumAddEquiv hAB).left_inv, (directSumAddEquiv hAB).right_inv⟩ := rfl

/-- Evaluation of the `i`-th coordinate equivalence extracted by `directSumAddEquiv`. -/
@[simp, grind =] lemma directSumAddEquiv_apply
    (hAB : ∀ i j, i ≠ j → AreCoprimeAddTorsion (A i) (B j))
    (e : (⨁ i, A i) ≃+ (⨁ i, B i)) (i : ι) (a : A i) :
    directSumAddEquiv hAB e i a = e (DirectSum.of A i a) i := rfl

/-- Inverse of `directSumAddEquiv` sends a family `e` to `DFinsupp.mapRange.addEquiv e`. -/
@[simp, grind =] lemma directSumAddEquiv_symm_apply
    (hAB : ∀ i j, i ≠ j → AreCoprimeAddTorsion (A i) (B j)) (e : ∀ i, A i ≃+ B i) :
    (directSumAddEquiv hAB).symm e = DFinsupp.mapRange.addEquiv e := rfl
end DecidableIndex
end PairwiseCoprimeDirectSum
