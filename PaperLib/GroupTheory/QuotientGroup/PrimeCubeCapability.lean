module

public import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
public import PaperLib.GroupTheory.SpecificGroups.PrimeCube
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.SpecialNonCapable
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.IndexNormal
import TauCeti.GroupTheory.ExponentPrime.Automorphisms
import TauCeti.GroupTheory.ExponentPrime.Basic

/-!
# Berkovich--Zhmud Formula and Capability of Groups of Order $p^3$

This module develops cross-universe capability transfer, the Berkovich--Zhmud prime-index
abelian normal subgroup cardinality identity, Beyl--Felgner--Schmid's capability classification for
non-abelian groups of order $p^3$, and an explicit order-$p^6$ two-step nilpotent central-quotient
witness classifying capability for abelian groups of order $p^3$:

1. **Cross-universe capability transfer (`FreeGroup` quotient descent)**:
   `Group.IsCapable.of_mulEquiv_univ` and `Group.isCapable_congr_univ` transport
   `Group.IsCapable` across any group isomorphism `e : G ≃* H` between arbitrary universes `Type u`
   and `Type v`.
2. **Berkovich--Zhmud prime-index abelian normal subgroup formula**:
   `Subgroup.natCard_eq_index_mul_commutator_mul_center` proves that if $G$ is a finite
   noncommutative group with an abelian normal subgroup $A \trianglelefteq G$ of prime index $p$,
   then $|G| = [G : A] \cdot |[G, G]| \cdot |Z(G)|$.
3. **Capability of non-abelian groups of order $p^3$**:
   - `QuaternionGroup.not_isCapable_two`: $Q_8$ is not capable.
   - `ModularMaximalCyclicGroup.not_isCapable_zero`: $\mathrm{Mod}_{p, 0} = C_{p^2} \rtimes C_p$ is
     not capable for any odd prime $p$.
   - `Group.heisenbergCentralExtensionAct`, `Group.HeisenbergCentralExtension`, and
     `TauCeti.HeisenbergGroup.isCapable_zmod`: explicit order-$p^4$ semidirect product
     $(\mathbb{Z}/p\mathbb{Z})^3 \rtimes \mathbb{Z}/p\mathbb{Z}$ realizing the Heisenberg group
     $\mathbb{H}_{p^3}$ as $E / Z(E)$ for every odd prime $p$.
   - `Group.isCapable_iff_exponent_eq_prime_of_not_isMulCommutative_of_natCard_eq_prime_cube`: a
     non-abelian group $G$ of order $p^3$ ($p$ prime) is capable if and only if $G \cong D_8$
     ($p = 2$) or $G$ has exponent $p$ ($G \cong \mathbb{H}_{p^3}$ for odd $p$).
4. **Order-$p^6$ two-step nilpotent witness and abelian order-$p^3$ capability classification**:
   - `Group.TwoStepNilpotentCube`: explicit nilpotency-class-$2$ group of order $p^6$ whose center
     has order $p^3$ and whose central quotient is $(\mathbb{Z}/p\mathbb{Z})^3$, proving
     `Group.isCapable_pi_zmod_three`.
   - `Group.isCapable_iff_mulEquiv_pi_zmod_three_of_isMulCommutative_of_natCard_eq_prime_cube`: an
     abelian group $G$ of order $p^3$ ($p$ prime) is capable if and only if
     $G \cong (\mathbb{Z}/p\mathbb{Z})^3$.
   - Complete witness families at $p = 2$ and $p = 3$.

## Main declarations

- `Group.IsCapable.of_mulEquiv_univ`, `Group.isCapable_congr_univ`
- `Subgroup.natCard_eq_index_mul_commutator_mul_center`
- `QuaternionGroup.not_isCapable_two`, `ModularMaximalCyclicGroup.not_isCapable_zero`
- `Group.heisenbergCentralExtensionAct`, `Group.HeisenbergCentralExtension`,
  `Group.quotientCenterHeisenbergCentralExtensionMulEquiv`,
  `TauCeti.HeisenbergGroup.isCapable_zmod`
- `Group.isCapable_iff_exponent_eq_prime_of_not_isMulCommutative_of_natCard_eq_prime_cube`
- `Group.TwoStepNilpotentCube`, `Group.natCard_twoStepNilpotentCube`,
  `Group.center_twoStepNilpotentCube`, `Group.natCard_center_twoStepNilpotentCube`,
  `Group.quotientCenterTwoStepNilpotentCubeMulEquiv`, `Group.isCapable_pi_zmod_three`,
  `Group.isCapable_iff_mulEquiv_pi_zmod_three_of_isMulCommutative_of_natCard_eq_prime_cube`,
  `Group.isCapable_iff_of_natCard_eq_prime_cube`
- Concrete witnesses at $p = 2$ and $p = 3$

## References

* Sekhar Jyoti Baishya, *On capable groups of order p^2q*, arXiv:1911.03279 (2019) (source
  licensed under CC0 1.0).
-/

public section

open scoped Pointwise commutatorElement

/-! ### 1. Cross-Universe Capability Transfer -/

namespace Group

universe u v

private def quotientCenterCongr {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    A ⧸ Subgroup.center A ≃* B ⧸ Subgroup.center B :=
  QuotientGroup.congr (Subgroup.center A) (Subgroup.center B) e <| by
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ b
      obtain ⟨a, rfl⟩ := e.surjective b
      change e a * e x = e x * e a
      rw [← map_mul, ← map_mul, hx a]
    · intro hy
      refine ⟨e.symm y, fun a ↦ e.injective ?_, e.apply_symm_apply y⟩
      rw [map_mul, map_mul, e.apply_symm_apply, hy (e a)]

/-- Capability transfers along any group isomorphism `e : G ≃* H` between arbitrary universes
`Type u` and `Type v` via `FreeGroup H` quotient descent. -/
theorem IsCapable.of_mulEquiv_univ {G : Type u} {H : Type v} [Group G] [Group H]
    [IsCapable G] (e : G ≃* H) : IsCapable H := by
  obtain ⟨E, _, ⟨eE⟩⟩ := IsCapable.exists_quotient_center_mulEquiv (G := G)
  let π : E →* H :=
    e.toMonoidHom.comp (eE.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center E)))
  have hπ_surj : Function.Surjective π :=
    e.surjective.comp (eE.surjective.comp (QuotientGroup.mk'_surjective _))
  have hker_π : π.ker = Subgroup.center E := by ext x; simp [π]
  let s : H → E := Function.surjInv hπ_surj
  have hs : ∀ h : H, π (s h) = h := Function.surjInv_eq hπ_surj
  let E₀ : Subgroup E := Subgroup.closure (Set.range s)
  let π₀ : E₀ →* H := π.comp E₀.subtype
  have hπ₀_surj : Function.Surjective π₀ := fun h ↦
    ⟨⟨s h, Subgroup.subset_closure ⟨h, rfl⟩⟩, hs h⟩
  have hker_π₀ : π₀.ker = Subgroup.center E₀ := by
    ext ⟨x, hx⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, ← MonoidHom.mem_ker,
      hker_π, Subgroup.mem_center_iff, Subgroup.mem_center_iff]
    refine ⟨fun hxz ⟨y, _⟩ ↦ Subtype.ext (hxz y), fun hxz g ↦ ?_⟩
    have hz : (s (π g))⁻¹ * g ∈ Subgroup.center E := by
      rw [← hker_π, MonoidHom.mem_ker, map_mul, map_inv, hs (π g), inv_mul_cancel]
    have hcomm_s : s (π g) * x = x * s (π g) :=
      congrArg Subtype.val (hxz ⟨s (π g), Subgroup.subset_closure ⟨π g, rfl⟩⟩)
    have hcomm_z : ((s (π g))⁻¹ * g) * x = x * ((s (π g))⁻¹ * g) :=
      (Subgroup.mem_center_iff.mp hz x).symm
    calc g * x = (s (π g) * ((s (π g))⁻¹ * g)) * x := by rw [mul_inv_cancel_left]
      _ = s (π g) * (((s (π g))⁻¹ * g) * x) := by rw [mul_assoc]
      _ = (s (π g) * x) * ((s (π g))⁻¹ * g) := by rw [hcomm_z, mul_assoc]
      _ = x * (s (π g) * ((s (π g))⁻¹ * g)) := by rw [hcomm_s, mul_assoc]
      _ = x * g := by rw [mul_inv_cancel_left]
  let f : H → E₀ := fun h ↦ ⟨s h, Subgroup.subset_closure ⟨h, rfl⟩⟩
  let φ : FreeGroup H →* E₀ := FreeGroup.lift f
  have hφ_surj : Function.Surjective φ := by
    rw [FreeGroup.lift_surjective_iff_closure_range_eq_top, eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨h, rfl⟩ := hz
      exact Subgroup.subset_closure ⟨h, rfl⟩
    | one => exact one_mem _
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
    | inv _ _ h1 => exact inv_mem h1
  let e₁ : FreeGroup H ⧸ φ.ker ≃* E₀ :=
    QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj
  let eQ : (FreeGroup H ⧸ φ.ker) ⧸ Subgroup.center (FreeGroup H ⧸ φ.ker) ≃* H :=
    (quotientCenterCongr e₁).trans
      ((QuotientGroup.quotientMulEquivOfEq hker_π₀).symm.trans
        (QuotientGroup.quotientKerEquivOfSurjective π₀ hπ₀_surj))
  exact ⟨⟨FreeGroup H ⧸ φ.ker, inferInstance, ⟨eQ⟩⟩⟩

/-- Capability is preserved across any group isomorphism `e : G ≃* H` between arbitrary universes
`Type u` and `Type v`. -/
theorem isCapable_congr_univ {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    IsCapable G ↔ IsCapable H :=
  ⟨fun _ ↦ IsCapable.of_mulEquiv_univ e, fun _ ↦ IsCapable.of_mulEquiv_univ e.symm⟩

end Group

/-! ### 2. Berkovich--Zhmud Prime-Index Abelian Normal Subgroup Formula -/

namespace Subgroup

/-- **Berkovich--Zhmud Prime-Index Abelian Normal Subgroup Formula**: if $G$ is a finite
noncommutative group possessing an abelian normal subgroup $A \trianglelefteq G$ of prime index,
then $|G| = [G : A] \cdot |[G, G]| \cdot |Z(G)|$. -/
theorem natCard_eq_index_mul_commutator_mul_center {G : Type*} [Group G] [Finite G]
    (hnc : ¬ IsMulCommutative G) {A : Subgroup G} [hANorm : A.Normal] (hA : IsMulCommutative A)
    (hp : A.index.Prime) :
    Nat.card G = A.index * Nat.card (_root_.commutator G) * Nat.card (Subgroup.center G) := by
  have hcommA : ∀ {x y : G}, x ∈ A → y ∈ A → Commute x y := fun {x y} hx hy ↦
    Subtype.ext_iff.mp (@mul_comm' A _ hA ⟨x, hx⟩ ⟨y, hy⟩)
  have hsup_top : ∀ {x : G}, x ∉ A → A ⊔ zpowers x = ⊤ := fun {x} hxA ↦ by
    have hlt : A < A ⊔ zpowers x := lt_of_le_of_ne le_sup_left fun heq ↦
      hxA (heq ▸ mem_sup_right (mem_zpowers x))
    exact (isCoatom_of_index_prime hp).2 _ hlt
  have hZ_le_A : center G ≤ A := by
    intro z hz
    by_contra hzA
    have htop := hsup_top hzA
    apply hnc
    refine ⟨⟨fun x y ↦ ?_⟩⟩
    have hx_mem : x ∈ (A : Set G) * (zpowers z : Set G) := by
      rw [← normal_mul]; exact htop.symm ▸ mem_top x
    have hy_mem : y ∈ (A : Set G) * (zpowers z : Set G) := by
      rw [← normal_mul]; exact htop.symm ▸ mem_top y
    rcases Set.mem_mul.mp hx_mem with ⟨a₁, ha₁, c₁, hc₁, rfl⟩
    rcases Set.mem_mul.mp hy_mem with ⟨a₂, ha₂, c₂, hc₂, rfl⟩
    obtain ⟨k₁, rfl⟩ := mem_zpowers_iff.mp hc₁
    obtain ⟨k₂, rfl⟩ := mem_zpowers_iff.mp hc₂
    have hz_comm : ∀ w : G, Commute z w := fun w ↦ (mem_center_iff.mp hz w).symm
    have hc₁_comm : ∀ w : G, Commute (z ^ k₁) w := fun w ↦ (hz_comm w).zpow_left k₁
    have hc₂_comm : ∀ w : G, Commute (z ^ k₂) w := fun w ↦ (hz_comm w).zpow_left k₂
    calc (a₁ * z ^ k₁) * (a₂ * z ^ k₂)
        = a₁ * (z ^ k₁ * a₂) * z ^ k₂ := by simp only [mul_assoc]
      _ = (a₁ * a₂) * (z ^ k₁ * z ^ k₂) := by rw [(hc₁_comm a₂).eq]; simp only [mul_assoc]
      _ = (a₂ * a₁) * (z ^ k₂ * z ^ k₁) := by rw [(hcommA ha₁ ha₂).eq, (hc₁_comm (z ^ k₂)).eq]
      _ = a₂ * (a₁ * z ^ k₂) * z ^ k₁ := by simp only [mul_assoc]
      _ = (a₂ * z ^ k₂) * (a₁ * z ^ k₁) := by rw [(hc₂_comm a₁).symm.eq]; simp only [mul_assoc]
  obtain ⟨g, hgA⟩ : ∃ g : G, g ∉ A := by
    by_contra h
    push Not at h
    have htop : A = ⊤ := eq_top_iff.mpr fun x _ ↦ h x
    rw [htop, index_top] at hp
    exact hp.ne_one rfl
  have hAg_top : A ⊔ zpowers g = ⊤ := hsup_top hgA
  have hcomm_mem_A : ∀ a : A, ⁅(a : G), g⁆ ∈ A := fun a ↦ by
    rw [commutatorElement_def, mul_assoc (a : G) g, mul_assoc (a : G)]
    exact mul_mem a.property (hANorm.conj_mem (a : G)⁻¹ (inv_mem a.property) g)
  let φ : A →* A :=
    { toFun := fun a ↦ ⟨⁅(a : G), g⁆, hcomm_mem_A a⟩
      map_one' := Subtype.ext (commutatorElement_one_left g)
      map_mul' := fun a b ↦ Subtype.ext <| by
        change ⁅(a : G) * (b : G), g⁆ = ⁅(a : G), g⁆ * ⁅(b : G), g⁆
        rw [commutatorElement_mul_left_eq_conj_mul]
        have hconj : (a : G) * ⁅(b : G), g⁆ * (a : G)⁻¹ = ⁅(b : G), g⁆ :=
          mul_inv_eq_of_eq_mul (hcommA a.property (hcomm_mem_A b)).eq
        rw [hconj, (hcommA (hcomm_mem_A b) (hcomm_mem_A a)).eq] }
  have hker : φ.ker = (center G).subgroupOf A := by
    ext a
    rw [MonoidHom.mem_ker, Subtype.ext_iff, OneMemClass.coe_one, mem_subgroupOf]
    change ⁅(a : G), g⁆ = 1 ↔ (a : G) ∈ center G
    rw [commutatorElement_eq_one_iff_mul_comm, mem_center_iff]
    refine ⟨fun hag x ↦ ?_, fun ha ↦ (ha g).symm⟩
    have hx_mem : x ∈ (A : Set G) * (zpowers g : Set G) := by
      rw [← normal_mul]; exact hAg_top.symm ▸ mem_top x
    rcases Set.mem_mul.mp hx_mem with ⟨b, hbA, c, hc, rfl⟩
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hc
    exact ((hcommA hbA a.property).mul_left ((Commute.symm hag).zpow_left k)).eq
  let K : Subgroup G := φ.range.map A.subtype
  have hK_le_A : K ≤ A := map_subtype_le φ.range
  have hK_eq_comm : K = _root_.commutator G := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨a, ⟨x, rfl⟩, rfl⟩
      exact _root_.commutator_def G ▸ commutator_mem_commutator (mem_top (x : G)) (mem_top g)
    · have hK_norm : K.Normal := by
        rw [← normalizer_eq_top_iff, eq_top_iff, ← hAg_top]
        refine sup_le ?_ (zpowers_le.mpr (mem_normalizer_iff.mpr fun k ↦ ?_))
        · intro b hbA
          rw [mem_normalizer_iff]
          intro k
          refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
          · have hkA : k ∈ A := hK_le_A hk
            rwa [(hcommA hbA hkA).eq, mul_inv_cancel_right]
          · have hbkA : b * k * b⁻¹ ∈ A := hK_le_A hk
            have hkA : k ∈ A := by
              simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hbA) hbkA) hbA
            rwa [(hcommA hbA hkA).eq, mul_inv_cancel_right] at hk
        · constructor
          · rintro ⟨a, ⟨x, rfl⟩, rfl⟩
            change g * ⁅(x : G), g⁆ * g⁻¹ ∈ K
            have hconj_eq : g * ⁅(x : G), g⁆ * g⁻¹ = ⁅g * (x : G) * g⁻¹, g⁆ := by
              simp only [commutatorElement_def]; group
            rw [hconj_eq]
            exact ⟨⟨⁅g * (x : G) * g⁻¹, g⁆,
              hcomm_mem_A ⟨g * (x : G) * g⁻¹, hANorm.conj_mem (x : G) x.property g⟩⟩,
              ⟨⟨g * (x : G) * g⁻¹, hANorm.conj_mem (x : G) x.property g⟩, rfl⟩, rfl⟩
          · rintro ⟨a, ⟨x, rfl⟩, hkx⟩
            change ⁅(x : G), g⁆ = g * k * g⁻¹ at hkx
            have hx' : g⁻¹ * (x : G) * g ∈ A := hANorm.conj_mem' (x : G) x.property g
            have hk_eq : k = ⁅g⁻¹ * (x : G) * g, g⁆ := by
              calc k = g⁻¹ * (g * k * g⁻¹) * g := by group
                _ = g⁻¹ * ⁅(x : G), g⁆ * g := by rw [← hkx]
                _ = ⁅g⁻¹ * (x : G) * g, g⁆ := by simp only [commutatorElement_def]; group
            rw [hk_eq]
            exact ⟨⟨⁅g⁻¹ * (x : G) * g, g⁆, hcomm_mem_A ⟨g⁻¹ * (x : G) * g, hx'⟩⟩,
              ⟨⟨g⁻¹ * (x : G) * g, hx'⟩, rfl⟩, rfl⟩
      rw [← Normal.quotient_commutative_iff_commutator_le]
      refine ⟨⟨fun q₁ q₂ ↦ ?_⟩⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
      have hx_mem : x ∈ (A : Set G) * (zpowers g : Set G) := by
        rw [← normal_mul]; exact hAg_top.symm ▸ mem_top x
      have hy_mem : y ∈ (A : Set G) * (zpowers g : Set G) := by
        rw [← normal_mul]; exact hAg_top.symm ▸ mem_top y
      rcases Set.mem_mul.mp hx_mem with ⟨a₁, ha₁, c₁, hc₁, rfl⟩
      rcases Set.mem_mul.mp hy_mem with ⟨a₂, ha₂, c₂, hc₂, rfl⟩
      obtain ⟨k₁, rfl⟩ := mem_zpowers_iff.mp hc₁
      obtain ⟨k₂, rfl⟩ := mem_zpowers_iff.mp hc₂
      have hcomm_Ag : ∀ {a : G}, a ∈ A →
          Commute (a : G ⧸ K) (g : G ⧸ K) := fun {a} haA ↦ by
        rw [commute_iff_eq, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
          QuotientGroup.eq_iff_div_mem]
        have hmem : a * g / (g * a) = ⁅a, g⁆ := by
          simp only [commutatorElement_def, div_eq_mul_inv, mul_inv_rev, mul_assoc]
        rw [hmem]
        exact ⟨⟨⁅a, g⁆, hcomm_mem_A ⟨a, haA⟩⟩, ⟨⟨a, haA⟩, rfl⟩, rfl⟩
      have hcomm_AA : ∀ {u v : G}, u ∈ A → v ∈ A →
          Commute (u : G ⧸ K) (v : G ⧸ K) := fun hu hv ↦ by
        rw [commute_iff_eq, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, (hcommA hu hv).eq]
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_zpow]
      exact ((hcomm_AA ha₁ ha₂).mul_right ((hcomm_Ag ha₁).zpow_right k₂)).mul_left
        (((hcomm_Ag ha₂).symm.zpow_left k₁).mul_right (Commute.zpow_zpow_self _ k₁ k₂))
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite A
  have hrange_card : Nat.card φ.range = Nat.card (_root_.commutator G) := by
    rw [← hK_eq_comm,
      ← Nat.card_congr
        (equivMapOfInjective φ.range A.subtype (Subgroup.subtype_injective A)).symm.toEquiv]
  have hker_card : Nat.card φ.ker = Nat.card (center G) := by
    rw [hker]
    exact Nat.card_congr (subgroupOfEquivOfLe hZ_le_A).toEquiv
  have hA_card : Nat.card A = Nat.card (_root_.commutator G) * Nat.card (center G) := by
    have hq := card_eq_card_quotient_mul_card_subgroup φ.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
      hrange_card, hker_card] at hq
    exact hq
  have hG_card := A.card_mul_index
  rw [hA_card] at hG_card
  calc Nat.card G = Nat.card (_root_.commutator G) * Nat.card (center G) * A.index := hG_card.symm
    _ = A.index * Nat.card (_root_.commutator G) * Nat.card (center G) := by ring

end Subgroup

/-! ### 3. Capability of Non-Abelian Groups of Order $p^3$ -/

private def liftQuaternionTwo {E : Type*} [Group E] (u v : E) : QuaternionGroup 2 → E
  | .a i => u ^ i.val
  | .xa i => v * u ^ i.val

/-- The quaternion group $Q_8$ (`QuaternionGroup 2`) is not capable. -/
theorem QuaternionGroup.not_isCapable_two : ¬ Group.IsCapable (QuaternionGroup 2) := by
  rintro ⟨E, _, ⟨e⟩⟩
  let π : E →* QuaternionGroup 2 :=
    e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center E))
  have hπ_surj : Function.Surjective π :=
    e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hker_π : π.ker = Subgroup.center E := by ext x; simp [π]
  obtain ⟨u, hu⟩ := hπ_surj (QuaternionGroup.a 1)
  obtain ⟨v, hv⟩ := hπ_surj (QuaternionGroup.xa 0)
  have ha1_sq : (QuaternionGroup.a 1 : QuaternionGroup 2) ^ 2 = QuaternionGroup.a 2 := by decide
  have hxa0_sq : (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ 2 = QuaternionGroup.a 2 := by decide
  have hcomm_xa_a :
      ⁅(QuaternionGroup.xa 0 : QuaternionGroup 2),
        (QuaternionGroup.a 1 : QuaternionGroup 2)⁆ = QuaternionGroup.a 2 := by decide
  have ha2_ne : (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1 := by decide
  have hz₁ : (u ^ 2)⁻¹ * ⁅v, u⁆ ∈ Subgroup.center E := by
    rw [← hker_π, MonoidHom.mem_ker, map_mul, map_inv, map_pow, map_commutatorElement, hu, hv,
      ha1_sq, hcomm_xa_a, inv_mul_cancel]
  have hz₂ : (v ^ 2)⁻¹ * ⁅v, u⁆ ∈ Subgroup.center E := by
    rw [← hker_π, MonoidHom.mem_ker, map_mul, map_inv, map_pow, map_commutatorElement, hu, hv,
      hxa0_sq, hcomm_xa_a, inv_mul_cancel]
  let C : Subgroup E := Subgroup.centralizer ({⁅v, u⁆} : Set E)
  have huC : u ∈ C := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy, ← mul_inv_cancel_left (u ^ 2) ⁅v, u⁆]
    exact ((Commute.self_pow u 2).mul_right (Subgroup.mem_center_iff.mp hz₁ u)).symm.eq
  have hvC : v ∈ C := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy, ← mul_inv_cancel_left (v ^ 2) ⁅v, u⁆]
    exact ((Commute.self_pow v 2).mul_right (Subgroup.mem_center_iff.mp hz₂ v)).symm.eq
  have hZC : Subgroup.center E ≤ C := fun z hz ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦
    Set.mem_singleton_iff.mp hy ▸ Subgroup.mem_center_iff.mp hz ⁅v, u⁆
  have hlift_C : ∀ q : QuaternionGroup 2, liftQuaternionTwo u v q ∈ C := by
    rintro (i | i)
    · exact pow_mem huC i.val
    · exact mul_mem hvC (pow_mem huC i.val)
  have hlift_π : ∀ q : QuaternionGroup 2, π (liftQuaternionTwo u v q) = q := by
    rintro (i | i)
    · simp only [liftQuaternionTwo, map_pow, hu, QuaternionGroup.a_one_pow,
        ZMod.natCast_zmod_val]
    · simp only [liftQuaternionTwo, map_mul, map_pow, hv, hu, QuaternionGroup.a_one_pow,
        ZMod.natCast_zmod_val, QuaternionGroup.xa_mul_a, zero_add]
  have hC_top : C = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let w := liftQuaternionTwo u v (π x)
    have hw_ker : w⁻¹ * x ∈ Subgroup.center E := by
      rw [← hker_π, MonoidHom.mem_ker, map_mul, map_inv, hlift_π (π x), inv_mul_cancel]
    rw [← mul_inv_cancel_left w x]
    exact mul_mem (hlift_C (π x)) (hZC hw_ker)
  have hcomm_Z : ⁅v, u⁆ ∈ Subgroup.center E := Subgroup.mem_center_iff.mpr fun x ↦
    (Subgroup.mem_centralizer_iff.mp (hC_top ▸ Subgroup.mem_top x) ⁅v, u⁆ rfl).symm
  have h1 : π ⁅v, u⁆ = 1 := (MonoidHom.mem_ker.mp (hker_π ▸ hcomm_Z))
  rw [map_commutatorElement, hu, hv, hcomm_xa_a] at h1
  exact ha2_ne h1

private lemma dvd_choose_two_of_odd {p : ℕ} (hp : Odd p) : p ∣ p.choose 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_assoc _ (Nat.Odd.sub_odd hp odd_one).two_dvd]
  exact dvd_mul_right p _

private lemma sum_range_add_three (f : ℕ → ℕ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 3), f m =
      (∑ m ∈ Finset.range n, f (m + 3)) + f 2 + f 1 + f 0 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']

private lemma odd_prime_pow_succ_decomp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ K : ℕ, (p + 1) ^ p = 1 + p ^ 2 * K ∧
      (∑ j ∈ Finset.range p, (p + 1) ^ j) = p * K ∧ Nat.Coprime K p := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hbin : (p + 1) ^ p = ∑ m ∈ Finset.range (p + 1), p ^ m * p.choose m := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [one_pow, mul_one, Nat.cast_id]
  conv_rhs at hbin => rw [show p + 1 = (p - 2) + 3 by omega, sum_range_add_three]
  have hdvd_tail : p ^ 3 ∣
      (∑ x ∈ Finset.range (p - 2), p ^ (x + 3) * p.choose (x + 3)) +
        p ^ 2 * p.choose 2 := by
    refine dvd_add (Finset.dvd_sum fun x _ ↦ ?_) ?_
    · rw [add_comm x 3, pow_add]
      exact dvd_mul_of_dvd_left (dvd_mul_right (p ^ 3) (p ^ x)) _
    · obtain ⟨q, hq⟩ := dvd_choose_two_of_odd hp_odd
      rw [hq]
      exact ⟨q, by ring⟩
  obtain ⟨M, hM⟩ := hdvd_tail
  have hpow_p : (p + 1) ^ p = 1 + p ^ 2 * (1 + p * M) := by
    have h0 : p ^ 0 * p.choose 0 = 1 := by simp
    have h1 : p ^ 1 * p.choose 1 = p ^ 2 := by simp [sq]
    calc (p + 1) ^ p
        = ((∑ x ∈ Finset.range (p - 2), p ^ (x + 3) * p.choose (x + 3)) +
            p ^ 2 * p.choose 2) + p ^ 1 * p.choose 1 + p ^ 0 * p.choose 0 := hbin
      _ = p ^ 3 * M + p ^ 2 + 1 := by rw [hM, h1, h0]
      _ = 1 + p ^ 2 * (1 + p * M) := by ring
  refine ⟨1 + p * M, hpow_p, ?_, ?_⟩
  · have hgeom : ∀ k : ℕ, (p + 1) ^ k = 1 + p * ∑ j ∈ Finset.range k, (p + 1) ^ j := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ← add_assoc, ← ih, pow_succ]
        ring
    have hpow_eq : 1 + p * ∑ j ∈ Finset.range p, (p + 1) ^ j = 1 + p * (p * (1 + p * M)) := by
      calc 1 + p * ∑ j ∈ Finset.range p, (p + 1) ^ j = (p + 1) ^ p := (hgeom p).symm
        _ = 1 + p ^ 2 * (1 + p * M) := hpow_p
        _ = 1 + p * (p * (1 + p * M)) := by ring
    exact Nat.mul_left_cancel hp.pos (Nat.add_left_cancel hpow_eq)
  · rw [add_comm]
    exact ((Nat.coprime_mul_left_add_right p 1 M).mpr (Nat.coprime_one_right p)).symm

/-- For every odd prime $p$, `ModularMaximalCyclicGroup p 0` ($C_{p^2} \rtimes C_p$) is not
capable. -/
theorem ModularMaximalCyclicGroup.not_isCapable_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ Group.IsCapable (ModularMaximalCyclicGroup p 0) := by
  have hp : p.Prime := Fact.out
  rintro ⟨E, _, ⟨e⟩⟩
  let π : E →* ModularMaximalCyclicGroup p 0 :=
    e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center E))
  have hπ_surj : Function.Surjective π :=
    e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hker_π : π.ker = Subgroup.center E := by ext x; simp [π]
  obtain ⟨u, hu⟩ := hπ_surj (genU p)
  obtain ⟨v, hv⟩ := hπ_surj (genV p)
  have hu_sq : u ^ (p ^ 2) ∈ Subgroup.center E := by
    rw [← hker_π, MonoidHom.mem_ker, map_pow, hu, genU_pow_sq]
  have hv_pow : v ^ p ∈ Subgroup.center E := by
    rw [← hker_π, MonoidHom.mem_ker, map_pow, hv, genV_pow]
  have hz : (u ^ (p + 1))⁻¹ * (v * u * v⁻¹) ∈ Subgroup.center E := by
    rw [← hker_π, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, map_inv, map_pow,
      hu, hv, genV_mul_genU, mul_inv_cancel_right, inv_mul_cancel]
  set z : E := (u ^ (p + 1))⁻¹ * (v * u * v⁻¹)
  have hvuv : v * u * v⁻¹ = u ^ (p + 1) * z := (mul_inv_cancel_left (u ^ (p + 1)) _).symm
  have hconj_nat : ∀ (x : E) (n : ℕ), v * x ^ n * v⁻¹ = (v * x * v⁻¹) ^ n := fun x n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', ← ih]; group
  have hconj_pow : ∀ k : ℕ,
      v ^ k * u * (v⁻¹) ^ k = u ^ ((p + 1) ^ k) * z ^ (∑ j ∈ Finset.range k, (p + 1) ^ j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hcomm_uz : Commute (u ^ (p + 1)) z := Subgroup.mem_center_iff.mp hz (u ^ (p + 1))
      calc v ^ (k + 1) * u * (v⁻¹) ^ (k + 1)
          = v * (v ^ k * u * (v⁻¹) ^ k) * v⁻¹ := by rw [pow_succ', pow_succ]; group
        _ = v * (u ^ ((p + 1) ^ k) * z ^ (∑ j ∈ Finset.range k, (p + 1) ^ j)) * v⁻¹ := by rw [ih]
        _ = (v * u ^ ((p + 1) ^ k) * v⁻¹) *
              (v * z ^ (∑ j ∈ Finset.range k, (p + 1) ^ j) * v⁻¹) := by group
        _ = (v * u * v⁻¹) ^ ((p + 1) ^ k) *
              (v * z * v⁻¹) ^ (∑ j ∈ Finset.range k, (p + 1) ^ j) := by
            rw [hconj_nat u ((p + 1) ^ k), hconj_nat z _]
        _ = (u ^ (p + 1) * z) ^ ((p + 1) ^ k) * z ^ (∑ j ∈ Finset.range k, (p + 1) ^ j) := by
            rw [hvuv, Subgroup.mem_center_iff.mp hz v, mul_inv_cancel_right]
        _ = u ^ ((p + 1) * (p + 1) ^ k) * z ^ ((p + 1) ^ k) *
              z ^ (∑ j ∈ Finset.range k, (p + 1) ^ j) := by
            rw [hcomm_uz.mul_pow, ← pow_mul]
        _ = u ^ ((p + 1) ^ (k + 1)) *
              z ^ (∑ j ∈ Finset.range (k + 1), (p + 1) ^ j) := by
            rw [← pow_succ', mul_assoc, ← pow_add, Finset.sum_range_succ, add_comm ((p + 1) ^ k)]
  have hu_eq_p := hconj_pow p
  have hvp_conj : v ^ p * u * (v⁻¹) ^ p = u := by
    rw [inv_pow v p, (Subgroup.mem_center_iff.mp hv_pow u).symm, mul_inv_cancel_right]
  rw [hvp_conj] at hu_eq_p
  obtain ⟨K, hKp1, hKsum, hKcop⟩ := odd_prime_pow_succ_decomp hp hp2
  set w : E := u ^ (p ^ 2) * z ^ p
  have hwZ : w ∈ Subgroup.center E := mul_mem hu_sq (pow_mem hz p)
  have hwK : w ^ K = 1 := by
    have hcomm_uzp : Commute (u ^ (p ^ 2)) (z ^ p) :=
      Subgroup.mem_center_iff.mp (pow_mem hz p) (u ^ (p ^ 2))
    have hw_mul : u * w ^ K = u * 1 := by
      calc u * w ^ K = u * (u ^ (p ^ 2 * K) * z ^ (p * K)) := by
            rw [hcomm_uzp.mul_pow, ← pow_mul, ← pow_mul]
        _ = u ^ (1 + p ^ 2 * K) * z ^ (p * K) := by rw [pow_add, pow_one, mul_assoc]
        _ = u := by rw [← hKp1, ← hKsum, ← hu_eq_p]
        _ = u * 1 := (mul_one u).symm
    exact mul_left_cancel hw_mul
  have hv_upz : v * (u ^ p * z) * v⁻¹ = (u ^ p * z) * w := by
    have hcomm_up1z : Commute (u ^ (p + 1)) z := Subgroup.mem_center_iff.mp hz (u ^ (p + 1))
    have hcomm_up2z : Commute (u ^ (p ^ 2)) z := Subgroup.mem_center_iff.mp hz (u ^ (p ^ 2))
    calc v * (u ^ p * z) * v⁻¹
        = (v * u ^ p * v⁻¹) * (v * z * v⁻¹) := by group
      _ = (v * u * v⁻¹) ^ p * (v * z * v⁻¹) := by rw [hconj_nat u p]
      _ = (u ^ (p + 1) * z) ^ p * z := by
          rw [hvuv, Subgroup.mem_center_iff.mp hz v, mul_inv_cancel_right]
      _ = u ^ ((p + 1) * p) * z ^ p * z := by rw [hcomm_up1z.mul_pow, ← pow_mul]
      _ = u ^ p * (u ^ (p ^ 2) * (z ^ p * z)) := by
          rw [show (p + 1) * p = p + p ^ 2 by ring, pow_add]; simp only [mul_assoc]
      _ = u ^ p * (u ^ (p ^ 2) * (z * z ^ p)) := by rw [pow_mul_comm' z p]
      _ = (u ^ p * z) * (u ^ (p ^ 2) * z ^ p) := by
          rw [← mul_assoc (u ^ p ^ 2) z (z ^ p), hcomm_up2z.eq]
          simp only [mul_assoc]
  have hwp : w ^ p = 1 := by
    have hcomm_upz : Commute u z := Subgroup.mem_center_iff.mp hz u
    have hupz_pow : (u ^ p * z) ^ p = w := by
      rw [(hcomm_upz.pow_left p).mul_pow, ← pow_mul, ← sq]
    have hcomm_w : Commute (u ^ p * z) w := Subgroup.mem_center_iff.mp hwZ (u ^ p * z)
    have hw_pow : w * w ^ p = w * 1 := by
      calc w * w ^ p = (u ^ p * z) ^ p * w ^ p := by rw [hupz_pow]
        _ = ((u ^ p * z) * w) ^ p := (hcomm_w.mul_pow p).symm
        _ = (v * (u ^ p * z) * v⁻¹) ^ p := by rw [hv_upz]
        _ = v * (u ^ p * z) ^ p * v⁻¹ := (hconj_nat (u ^ p * z) p).symm
        _ = v * w * v⁻¹ := by rw [hupz_pow]
        _ = w := by rw [Subgroup.mem_center_iff.mp hwZ v, mul_inv_cancel_right]
        _ = w * 1 := (mul_one w).symm
    exact mul_left_cancel hw_pow
  have hw1 : w = 1 := by
    have hord : orderOf w ∣ Nat.gcd K p :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hwK) (orderOf_dvd_of_pow_eq_one hwp)
    rwa [hKcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at hord
  rw [hw1, mul_one] at hv_upz
  have hupz_Z : u ^ p * z ∈ Subgroup.center E := by
    rw [Subgroup.mem_center_iff]
    intro x
    set i : ℕ := (Multiplicative.toAdd (π x).left).val
    set j : ℕ := (Multiplicative.toAdd (π x).right).val
    have hπx : π (u ^ i * v ^ j) = π x := by
      rw [map_mul, map_pow, map_pow, hu, hv]
      have hui : (genU p) ^ i = SemidirectProduct.inl (π x).left := by
        rw [genU_def, ← SemidirectProduct.inl.map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
          ZMod.natCast_zmod_val, ofAdd_toAdd]
      have hvj : (genV p) ^ j = SemidirectProduct.inr (π x).right := by
        rw [genV_def, ← SemidirectProduct.inr.map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
          ZMod.natCast_zmod_val, ofAdd_toAdd]
      rw [hui, hvj]
      ext <;> simp
    have hcZ : (u ^ i * v ^ j)⁻¹ * x ∈ Subgroup.center E := by
      rw [← hker_π, MonoidHom.mem_ker, map_mul, map_inv, hπx, inv_mul_cancel]
    have hcomm_u : Commute u (u ^ p * z) :=
      (Commute.self_pow u p).mul_right (Subgroup.mem_center_iff.mp hz u)
    have hcomm_v : Commute v (u ^ p * z) := eq_mul_of_mul_inv_eq hv_upz
    have hcomm_c : Commute ((u ^ i * v ^ j)⁻¹ * x) (u ^ p * z) :=
      (Subgroup.mem_center_iff.mp hcZ (u ^ p * z)).symm
    rw [← mul_inv_cancel_left (u ^ i * v ^ j) x]
    exact (((hcomm_u.pow_left i).mul_left (hcomm_v.pow_left j)).mul_left hcomm_c).eq
  have h1 : π (u ^ p * z) = 1 := MonoidHom.mem_ker.mp (hker_π ▸ hupz_Z)
  rw [map_mul, map_pow, hu, MonoidHom.mem_ker.mp (hker_π ▸ hz), mul_one] at h1
  exact genU_pow_prime_ne_one h1

namespace Group

private def stepAddEquiv (p : ℕ) :
    (ZMod p × ZMod p × ZMod p) ≃+ (ZMod p × ZMod p × ZMod p) where
  toFun v := (v.1, v.2.1 + v.1, v.2.2 + v.2.1)
  invFun v := (v.1, v.2.1 - v.1, v.2.2 - v.2.1 + v.1)
  left_inv v := by ext <;> dsimp <;> ring
  right_inv v := by ext <;> dsimp <;> ring
  map_add' u v := by ext <;> dsimp <;> ring

private def stepMulAut (p : ℕ) :
    MulAut (Multiplicative (ZMod p × ZMod p × ZMod p)) :=
  AddEquiv.toMultiplicative (stepAddEquiv p)

private lemma stepMulAut_apply (p : ℕ) (y z t : ZMod p) :
    stepMulAut p (Multiplicative.ofAdd (y, z, t)) =
      Multiplicative.ofAdd (y, z + y, t + z) := rfl

private lemma stepMulAut_pow_apply (p n : ℕ) (y z t : ZMod p) :
    ((stepMulAut p) ^ n) (Multiplicative.ofAdd (y, z, t)) =
      Multiplicative.ofAdd
        (y, z + (n : ZMod p) * y, t + (n : ZMod p) * z + (n.choose 2 : ZMod p) * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, stepMulAut_apply]
    congr 1
    ext <;> simp [Nat.choose_succ_succ' n 1, Nat.choose_one_right] <;> ring

private lemma stepMulAut_pow_eq_one {p : ℕ} (hp : Odd p) : (stepMulAut p) ^ p = 1 := by
  refine MulEquiv.ext fun v ↦ ?_
  obtain ⟨⟨y, z, t⟩, rfl⟩ : ∃ w : ZMod p × ZMod p × ZMod p, Multiplicative.ofAdd w = v :=
    ⟨Multiplicative.toAdd v, rfl⟩
  rw [stepMulAut_pow_apply, MulAut.one_apply]
  have hchoose : (p.choose 2 : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_choose_two_of_odd hp)
  simp [hchoose]

/-- Automorphism action of `Multiplicative (ZMod p)` on `Multiplicative (ZMod p × ZMod p × ZMod p)`
sending the additive generator `1` to `(y, z, t) ↦ (y, z + y, t + z)` for odd `p` (and `1` for
even `p`). -/
def heisenbergCentralExtensionAct (p : ℕ) :
    Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod p × ZMod p × ZMod p)) where
  toFun a := if p % 2 = 1 then (stepMulAut p) ^ (Multiplicative.toAdd a).val else 1
  map_one' := by split_ifs <;> simp
  map_mul' a b := by
    split_ifs with hp
    · have hp_odd : Odd p := Nat.odd_iff.mpr hp
      have : NeZero p := ⟨hp_odd.pos.ne'⟩
      have hpow := stepMulAut_pow_eq_one hp_odd
      have hpow_mod : ∀ m : ℕ, stepMulAut p ^ (m % p) = stepMulAut p ^ m := fun m ↦ by
        conv_rhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hpow, one_pow, one_mul]
      rw [toAdd_mul, ZMod.val_add, hpow_mod, pow_add]
    · simp

/-- Unfolding of `Group.heisenbergCentralExtensionAct` on `Multiplicative.ofAdd x` when `p` is
odd. -/
theorem heisenbergCentralExtensionAct_ofAdd_of_odd {p : ℕ} (hp : Odd p) (x y z t : ZMod p) :
    heisenbergCentralExtensionAct p (Multiplicative.ofAdd x) (Multiplicative.ofAdd (y, z, t)) =
      Multiplicative.ofAdd (y, z + x * y, t + x * z + (x.val.choose 2 : ZMod p) * y) := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  have hpmod : p % 2 = 1 := Nat.odd_iff.mp hp
  change (if p % 2 = 1 then (stepMulAut p) ^ (Multiplicative.toAdd (Multiplicative.ofAdd x)).val
    else 1) (Multiplicative.ofAdd (y, z, t)) = _
  split_ifs
  rw [toAdd_ofAdd, stepMulAut_pow_apply, ZMod.natCast_zmod_val]

/-- Evaluating `Group.heisenbergCentralExtensionAct` at the additive generator `1` for odd `p`. -/
@[simp]
theorem heisenbergCentralExtensionAct_ofAdd_one {p : ℕ} (hp : Odd p) (y z t : ZMod p) :
    heisenbergCentralExtensionAct p (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (y, z, t)) =
      Multiplicative.ofAdd (y, z + y, t + z) := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  rw [heisenbergCentralExtensionAct_ofAdd_of_odd hp]
  rcases eq_or_ne p 1 with rfl | hp1
  · have hy : y = 0 := Subsingleton.elim _ _
    have hz : z = 0 := Subsingleton.elim _ _
    have ht : t = 0 := Subsingleton.elim _ _
    simp [hy, hz, ht]
  · have h1p : 1 < p := lt_of_le_of_ne hp.pos hp1.symm
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1p]
    simp

/-- Evaluating `Group.heisenbergCentralExtensionAct` when `p` is even gives the trivial
homomorphism. -/
theorem heisenbergCentralExtensionAct_of_even {p : ℕ} (hp : Even p) :
    heisenbergCentralExtensionAct p = 1 := by
  refine MonoidHom.ext fun a ↦ MulEquiv.ext fun v ↦ ?_
  have hmod : ¬ (p % 2 = 1) := by
    rw [← Nat.odd_iff]
    exact Nat.not_odd_iff_even.mpr hp
  dsimp [heisenbergCentralExtensionAct]
  split_ifs
  rfl

/-- Explicit order-$p^4$ semidirect product witnessing capability of
`TauCeti.HeisenbergGroup (ZMod p)` for odd primes $p$. -/
abbrev HeisenbergCentralExtension (p : ℕ) : Type :=
  Multiplicative (ZMod p × ZMod p × ZMod p) ⋊[heisenbergCentralExtensionAct p]
    Multiplicative (ZMod p)

/-- Canonical projection `HeisenbergCentralExtension p →* TauCeti.HeisenbergGroup (ZMod p)` for
odd `p`, forgetting the fourth coordinate. -/
@[expose] def heisenbergCentralExtensionProjHom (p : ℕ) (hp : Odd p) :
    HeisenbergCentralExtension p →* TauCeti.HeisenbergGroup (ZMod p) where
  toFun g := ⟨Multiplicative.toAdd g.right, (Multiplicative.toAdd g.left).1,
    (Multiplicative.toAdd g.left).2.1⟩
  map_one' := rfl
  map_mul' g₁ g₂ := by
    obtain ⟨l₁, r₁⟩ := g₁
    obtain ⟨l₂, r₂⟩ := g₂
    obtain ⟨⟨y₁, z₁, t₁⟩, rfl⟩ :=
      (⟨Multiplicative.toAdd l₁, rfl⟩ : ∃ w, Multiplicative.ofAdd w = l₁)
    obtain ⟨⟨y₂, z₂, t₂⟩, rfl⟩ :=
      (⟨Multiplicative.toAdd l₂, rfl⟩ : ∃ w, Multiplicative.ofAdd w = l₂)
    obtain ⟨x₁, rfl⟩ := (⟨Multiplicative.toAdd r₁, rfl⟩ : ∃ w, Multiplicative.ofAdd w = r₁)
    obtain ⟨x₂, rfl⟩ := (⟨Multiplicative.toAdd r₂, rfl⟩ : ∃ w, Multiplicative.ofAdd w = r₂)
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      heisenbergCentralExtensionAct_ofAdd_of_odd hp, ← ofAdd_add, toAdd_ofAdd, Prod.fst_add,
      Prod.snd_add]
    ext <;> simp [add_assoc]

/-- Explicit central-quotient isomorphism
`HeisenbergCentralExtension p ⧸ Subgroup.center (HeisenbergCentralExtension p) ≃*
TauCeti.HeisenbergGroup (ZMod p)` for odd `p`. -/
@[expose] noncomputable def quotientCenterHeisenbergCentralExtensionMulEquiv (p : ℕ) (hp : Odd p) :
    HeisenbergCentralExtension p ⧸ Subgroup.center (HeisenbergCentralExtension p) ≃*
      TauCeti.HeisenbergGroup (ZMod p) := by
  have hker : (heisenbergCentralExtensionProjHom p hp).ker =
      Subgroup.center (HeisenbergCentralExtension p) := by
    ext ⟨l, r⟩
    obtain ⟨⟨y, z, t⟩, rfl⟩ :=
      (⟨Multiplicative.toAdd l, rfl⟩ : ∃ w, Multiplicative.ofAdd w = l)
    obtain ⟨x, rfl⟩ := (⟨Multiplicative.toAdd r, rfl⟩ : ∃ w, Multiplicative.ofAdd w = r)
    rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro h0 ⟨l', r'⟩
      obtain ⟨⟨y', z', t'⟩, rfl⟩ :=
        (⟨Multiplicative.toAdd l', rfl⟩ : ∃ w, Multiplicative.ofAdd w = l')
      obtain ⟨x', rfl⟩ := (⟨Multiplicative.toAdd r', rfl⟩ : ∃ w, Multiplicative.ofAdd w = r')
      have hx : x = 0 := congrArg TauCeti.HeisenbergGroup.x h0
      have hy : y = 0 := congrArg TauCeti.HeisenbergGroup.y h0
      have hz : z = 0 := congrArg TauCeti.HeisenbergGroup.z h0
      subst hx hy hz
      apply SemidirectProduct.ext <;> apply Multiplicative.toAdd.injective
      · simp only [SemidirectProduct.mul_left, heisenbergCentralExtensionAct_ofAdd_of_odd hp,
          ← ofAdd_add, toAdd_ofAdd, zero_mul, add_zero, zero_add, ZMod.val_zero]
        ext <;> dsimp <;> simp [add_comm]
      · simp only [SemidirectProduct.mul_right, ← ofAdd_add, toAdd_ofAdd, zero_add, add_zero]
    · intro hcent
      have h1 := hcent ⟨Multiplicative.ofAdd (1, 0, 0), Multiplicative.ofAdd 0⟩
      have hz1 := congrArg
        (fun g : HeisenbergCentralExtension p ↦ (Multiplicative.toAdd g.left).2.1) h1
      simp only [SemidirectProduct.mul_left, heisenbergCentralExtensionAct_ofAdd_of_odd hp,
        ← ofAdd_add, toAdd_ofAdd, zero_mul, add_zero, mul_one] at hz1
      have hx : x = 0 := by simpa using hz1.symm
      subst hx
      have h2 := hcent ⟨Multiplicative.ofAdd (0, 0, 0), Multiplicative.ofAdd 1⟩
      have hz2 := congrArg
        (fun g : HeisenbergCentralExtension p ↦ (Multiplicative.toAdd g.left).2.1) h2
      have ht2 := congrArg
        (fun g : HeisenbergCentralExtension p ↦ (Multiplicative.toAdd g.left).2.2) h2
      simp only [SemidirectProduct.mul_left, heisenbergCentralExtensionAct_ofAdd_one hp,
        ← ofAdd_add, toAdd_ofAdd] at hz2 ht2
      have hy : y = 0 := by simpa using hz2
      have hz : z = 0 := by simpa using ht2
      subst hy hz
      rfl
  exact (QuotientGroup.quotientMulEquivOfEq hker).symm.trans
    (QuotientGroup.quotientKerEquivOfRightInverse (heisenbergCentralExtensionProjHom p hp)
      (fun ⟨x, y, z⟩ ↦ ⟨Multiplicative.ofAdd (y, z, 0), Multiplicative.ofAdd x⟩)
      (fun _ ↦ rfl))

/-- Evaluation of `Group.quotientCenterHeisenbergCentralExtensionMulEquiv` on a quotient coset. -/
@[simp, grind =]
theorem quotientCenterHeisenbergCentralExtensionMulEquiv_mk (p : ℕ) (hp : Odd p)
    (g : HeisenbergCentralExtension p) :
    quotientCenterHeisenbergCentralExtensionMulEquiv p hp
        (g : HeisenbergCentralExtension p ⧸ Subgroup.center (HeisenbergCentralExtension p)) =
      ⟨Multiplicative.toAdd g.right, (Multiplicative.toAdd g.left).1,
        (Multiplicative.toAdd g.left).2.1⟩ := rfl

end Group

namespace TauCeti.HeisenbergGroup

/-- For every odd prime $p$, the Heisenberg group `TauCeti.HeisenbergGroup (ZMod p)` is capable. -/
theorem isCapable_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Group.IsCapable (HeisenbergGroup (ZMod p)) :=
  ⟨⟨Group.HeisenbergCentralExtension p, inferInstance,
    ⟨Group.quotientCenterHeisenbergCentralExtensionMulEquiv p
      ((Fact.out : p.Prime).odd_of_ne_two hp2)⟩⟩⟩

end TauCeti.HeisenbergGroup

namespace Group

private lemma nonempty_dihedral_or_quaternion_of_card_eight {G : Type*} [Group G]
    (hcard : Nat.card G = 2 ^ 3) (hnc : ¬ IsMulCommutative G) :
    Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  have hnot_cyc : ¬ IsCyclic G := fun _ ↦ hnc IsCyclic.isMulCommutative
  have hex_not_sq : ∃ a : G, a ^ 2 ≠ 1 := by
    by_contra h
    push Not at h
    exact hnc ⟨⟨fun a b ↦ Commute.of_orderOf_dvd_two
      (fun x ↦ orderOf_dvd_of_pow_eq_one (h x)) a b⟩⟩
  obtain ⟨a, ha2⟩ := hex_not_sq
  have hord_dvd : orderOf a ∣ 2 ^ 3 := hcard ▸ orderOf_dvd_natCard a
  have hord_ne8 : orderOf a ≠ 2 ^ 3 := fun h8 ↦ hnot_cyc <|
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, Subgroup.eq_top_of_card_eq _
      (by rw [Nat.card_zpowers, h8, hcard])⟩
  have hord_ndvd2 : ¬ (orderOf a ∣ 2) := fun hd ↦ ha2 (orderOf_dvd_iff_pow_eq_one.mp hd)
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hk2 : k = 2 := by
    by_contra hk_ne
    rcases show k = 0 ∨ k = 1 ∨ k = 3 by omega with rfl | rfl | rfl
    · exact hord_ndvd2 (by rw [hk_eq]; decide)
    · exact hord_ndvd2 (by rw [hk_eq]; decide)
    · exact hord_ne8 hk_eq
  have hord4 : orderOf a = 4 := by rw [hk_eq, hk2]; norm_num
  have hA_idx : (Subgroup.zpowers a).index = 2 := by
    have hmul := (Subgroup.zpowers a).card_mul_index
    rw [Nat.card_zpowers, hord4, hcard] at hmul
    omega
  rcases (IsPGroup.card_two_pow_not_isCyclic_exists_index_two_iff (n := 3)).mp
      ⟨hcard, hnot_cyc, Subgroup.zpowers a, inferInstance, hA_idx⟩ with
    ⟨_, ⟨e⟩⟩ | ⟨h4, _⟩ | ⟨_, hD⟩ | ⟨_, hQ⟩ | ⟨h4, _⟩
  · exact False.elim (hnc ⟨⟨fun x y ↦ e.injective (by
      rw [map_mul, map_mul, (@mul_comm' _ _ inferInstance (e x) (e y))])⟩⟩)
  · omega
  · exact Or.inl hD
  · exact Or.inr hQ
  · omega

/-- **Beyl--Felgner--Schmid Capability Characterization for Non-Abelian Groups of Order $p^3$**:
a non-abelian group $G$ of order $p^3$ ($p$ prime) is capable if and only if $G \cong D_8$ (when
$p = 2$) or every element of $G$ satisfies $x^p = 1$ (which characterizes $\mathbb{H}_{p^3}$ for
odd $p$). -/
theorem isCapable_iff_exponent_eq_prime_of_not_isMulCommutative_of_natCard_eq_prime_cube
    {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ 3)
    (hnc : ¬ IsMulCommutative G) :
    IsCapable G ↔ Nonempty (G ≃* DihedralGroup 4) ∨ ∀ x : G, x ^ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hcap
    rcases eq_or_ne p 2 with rfl | hp2
    · rcases nonempty_dihedral_or_quaternion_of_card_eight hcard hnc with hD | hQ
      · exact Or.inl hD
      · obtain ⟨eQ⟩ := hQ
        exact False.elim (QuaternionGroup.not_isCapable_two
          ((isCapable_congr_univ eQ).mp hcap))
    · rcases nonempty_mulEquiv_heisenberg_or_modular_of_card_eq_prime_cube hp2 hcard hnc with
        hH | hM
      · obtain ⟨eH⟩ := hH
        refine Or.inr fun x ↦ eH.injective ?_
        rw [map_pow, map_one]
        exact TauCeti.HeisenbergGroup.pow_eq_one_of_odd (hp.odd_of_ne_two hp2) (eH x)
      · obtain ⟨eM⟩ := hM
        exact False.elim (ModularMaximalCyclicGroup.not_isCapable_zero hp2
          ((isCapable_congr_univ eM).mp hcap))
  · rintro (hD | hpow)
    · obtain ⟨eD⟩ := hD
      have : IsCapable (DihedralGroup 4) := isCapable_dihedralGroup_four
      exact IsCapable.of_mulEquiv_univ eD.symm
    · rcases eq_or_ne p 2 with rfl | hp2
      · exact False.elim (hnc ⟨⟨fun a b ↦ Commute.of_orderOf_dvd_two
          (fun x ↦ orderOf_dvd_of_pow_eq_one (hpow x)) a b⟩⟩)
      · rcases nonempty_mulEquiv_heisenberg_or_modular_of_card_eq_prime_cube hp2 hcard hnc with
          hH | hM
        · obtain ⟨eH⟩ := hH
          have : IsCapable (TauCeti.HeisenbergGroup (ZMod p)) :=
            TauCeti.HeisenbergGroup.isCapable_zmod hp2
          exact IsCapable.of_mulEquiv_univ eH.symm
        · obtain ⟨eM⟩ := hM
          have hu : (ModularMaximalCyclicGroup.genU p) ^ p = 1 := by
            simpa only [map_pow, eM.apply_symm_apply, map_one] using
              congrArg eM (hpow (eM.symm (ModularMaximalCyclicGroup.genU p)))
          exact False.elim (ModularMaximalCyclicGroup.genU_pow_prime_ne_one hu)

end Group

/-! ### 4. Order-$p^6$ Two-Step Nilpotent Witness and Abelian Order-$p^3$ Classification -/

namespace Group

/-- Explicit nilpotency-class-$2$ group of order $p^6$ with elements $(x, z) \in
(\mathbb{Z}/p\mathbb{Z})^3 \times (\mathbb{Z}/p\mathbb{Z})^3$, center $\{0\} \times
(\mathbb{Z}/p\mathbb{Z})^3$, and central quotient $(\mathbb{Z}/p\mathbb{Z})^3$. -/
@[ext]
structure TwoStepNilpotentCube (p : ℕ) where
  /-- Base coordinates in `(ZMod p)^3`. -/
  x : Fin 3 → ZMod p
  /-- Central commutator coordinates in `(ZMod p)^3`. -/
  z : Fin 3 → ZMod p

namespace TwoStepNilpotentCube

/-- Multiplication on `Group.TwoStepNilpotentCube p`. -/
instance instMul (p : ℕ) : Mul (TwoStepNilpotentCube p) :=
  ⟨fun a b ↦ ⟨a.x + b.x, fun
    | ⟨0, _⟩ => a.z 0 + b.z 0 + a.x 0 * b.x 1
    | ⟨1, _⟩ => a.z 1 + b.z 1 + a.x 0 * b.x 2
    | ⟨2, _⟩ => a.z 2 + b.z 2 + a.x 1 * b.x 2⟩⟩

/-- Identity element of `Group.TwoStepNilpotentCube p`. -/
instance instOne (p : ℕ) : One (TwoStepNilpotentCube p) :=
  ⟨⟨0, 0⟩⟩

/-- Inversion on `Group.TwoStepNilpotentCube p`. -/
instance instInv (p : ℕ) : Inv (TwoStepNilpotentCube p) :=
  ⟨fun a ↦ ⟨-a.x, fun
    | ⟨0, _⟩ => -a.z 0 + a.x 0 * a.x 1
    | ⟨1, _⟩ => -a.z 1 + a.x 0 * a.x 2
    | ⟨2, _⟩ => -a.z 2 + a.x 1 * a.x 2⟩⟩

@[simp, grind =]
theorem mul_x {p : ℕ} (a b : TwoStepNilpotentCube p) (i : Fin 3) :
    (a * b).x i = a.x i + b.x i := rfl

@[simp, grind =]
theorem mul_z_zero {p : ℕ} (a b : TwoStepNilpotentCube p) :
    (a * b).z 0 = a.z 0 + b.z 0 + a.x 0 * b.x 1 := rfl

@[simp, grind =]
theorem mul_z_one {p : ℕ} (a b : TwoStepNilpotentCube p) :
    (a * b).z 1 = a.z 1 + b.z 1 + a.x 0 * b.x 2 := rfl

@[simp, grind =]
theorem mul_z_two {p : ℕ} (a b : TwoStepNilpotentCube p) :
    (a * b).z 2 = a.z 2 + b.z 2 + a.x 1 * b.x 2 := rfl

@[simp, grind =]
theorem one_x (p : ℕ) (i : Fin 3) : (1 : TwoStepNilpotentCube p).x i = 0 := rfl

@[simp, grind =]
theorem one_z (p : ℕ) (i : Fin 3) : (1 : TwoStepNilpotentCube p).z i = 0 := rfl

@[simp, grind =]
theorem inv_x {p : ℕ} (a : TwoStepNilpotentCube p) (i : Fin 3) : a⁻¹.x i = -a.x i := rfl

@[simp, grind =]
theorem inv_z_zero {p : ℕ} (a : TwoStepNilpotentCube p) :
    a⁻¹.z 0 = -a.z 0 + a.x 0 * a.x 1 := rfl

@[simp, grind =]
theorem inv_z_one {p : ℕ} (a : TwoStepNilpotentCube p) :
    a⁻¹.z 1 = -a.z 1 + a.x 0 * a.x 2 := rfl

@[simp, grind =]
theorem inv_z_two {p : ℕ} (a : TwoStepNilpotentCube p) :
    a⁻¹.z 2 = -a.z 2 + a.x 1 * a.x 2 := rfl

end TwoStepNilpotentCube

/-- Group structure on `Group.TwoStepNilpotentCube p`. -/
instance instGroupTwoStepNilpotentCube (p : ℕ) : Group (TwoStepNilpotentCube p) where
  mul_assoc a b c := by ext i <;> fin_cases i <;> simp <;> ring
  one_mul a := by ext i <;> fin_cases i <;> simp
  mul_one a := by ext i <;> fin_cases i <;> simp
  inv_mul_cancel a := by ext i <;> fin_cases i <;> simp

/-- Coordinate equivalence `Group.TwoStepNilpotentCube p ≃ (Fin 3 → ZMod p) × (Fin 3 → ZMod p)`. -/
def twoStepNilpotentCubeEquivProd (p : ℕ) :
    TwoStepNilpotentCube p ≃ (Fin 3 → ZMod p) × (Fin 3 → ZMod p) where
  toFun g := (g.x, g.z)
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `Group.TwoStepNilpotentCube p` for `p ≠ 0`. -/
instance instFintypeTwoStepNilpotentCube (p : ℕ) [NeZero p] :
    Fintype (TwoStepNilpotentCube p) :=
  Fintype.ofEquiv _ (twoStepNilpotentCubeEquivProd p).symm

/-- `Finite` instance on `Group.TwoStepNilpotentCube p` for `p ≠ 0`. -/
instance instFiniteTwoStepNilpotentCube (p : ℕ) [NeZero p] :
    Finite (TwoStepNilpotentCube p) :=
  Finite.of_equiv _ (twoStepNilpotentCubeEquivProd p).symm

/-- For every $p \neq 0$, `Group.TwoStepNilpotentCube p` has cardinality $p^6$. -/
theorem natCard_twoStepNilpotentCube (p : ℕ) [NeZero p] :
    Nat.card (TwoStepNilpotentCube p) = p ^ 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (twoStepNilpotentCubeEquivProd p),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  ring

/-- Membership characterization for `Subgroup.center (Group.TwoStepNilpotentCube p)`: an element
$g = (x, z)$ is central if and only if $x = 0$. -/
@[simp, grind =]
theorem mem_center_twoStepNilpotentCube_iff (p : ℕ) (g : TwoStepNilpotentCube p) :
    g ∈ Subgroup.center (TwoStepNilpotentCube p) ↔ g.x = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have h01 := congrArg (fun u : TwoStepNilpotentCube p ↦ u.z 0)
      (h ⟨Pi.single 1 1, 0⟩)
    have h12 := congrArg (fun u : TwoStepNilpotentCube p ↦ u.z 2)
      (h ⟨Pi.single 2 1, 0⟩)
    have h02 := congrArg (fun u : TwoStepNilpotentCube p ↦ u.z 1)
      (h ⟨Pi.single 0 1, 0⟩)
    simp only [TwoStepNilpotentCube.mul_z_zero, TwoStepNilpotentCube.mul_z_two,
      TwoStepNilpotentCube.mul_z_one, Pi.zero_apply, Pi.single_apply, Fin.isValue] at h01 h12 h02
    have hx0 : g.x 0 = 0 := by simpa using h01
    have hx1 : g.x 1 = 0 := by simpa using h12
    have hx2 : g.x 2 = 0 := by simpa using h02.symm
    ext i
    fin_cases i <;> simp [hx0, hx1, hx2]
  · intro hx h
    ext i <;> fin_cases i <;> simp [hx, add_comm]

/-- The center of `Group.TwoStepNilpotentCube p` is the subgroup $\{g \mid g.x = 0\}$. -/
theorem center_twoStepNilpotentCube (p : ℕ) :
    Subgroup.center (TwoStepNilpotentCube p) =
      { carrier := { g : TwoStepNilpotentCube p | g.x = 0 }
        one_mem' := rfl
        mul_mem' := fun {a b} ha hb ↦ by
          change a.x = 0 at ha; change b.x = 0 at hb
          change a.x + b.x = 0
          rw [ha, hb, add_zero]
        inv_mem' := fun {a} ha ↦ by
          change a.x = 0 at ha
          change -a.x = 0
          rw [ha, neg_zero] } := by
  ext g
  exact mem_center_twoStepNilpotentCube_iff p g

/-- For every $p \neq 0$, the center of `Group.TwoStepNilpotentCube p` has cardinality $p^3$. -/
theorem natCard_center_twoStepNilpotentCube (p : ℕ) [NeZero p] :
    Nat.card (Subgroup.center (TwoStepNilpotentCube p)) = p ^ 3 := by
  let e : ↥(Subgroup.center (TwoStepNilpotentCube p)) ≃ (Fin 3 → ZMod p) :=
    { toFun := fun g ↦ g.val.z
      invFun := fun z ↦ ⟨⟨0, z⟩, (mem_center_twoStepNilpotentCube_iff p ⟨0, z⟩).mpr rfl⟩
      left_inv := fun ⟨⟨x, z⟩, hx⟩ ↦ by
        have hx0 : x = 0 := (mem_center_twoStepNilpotentCube_iff p ⟨x, z⟩).mp hx
        subst hx0; rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp

/-- Canonical projection `Group.TwoStepNilpotentCube p →* Multiplicative (Fin 3 → ZMod p)`. -/
@[expose] def projTwoStepNilpotentCubeHom (p : ℕ) :
    TwoStepNilpotentCube p →* Multiplicative (Fin 3 → ZMod p) where
  toFun g := Multiplicative.ofAdd g.x
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem projTwoStepNilpotentCubeHom_apply (p : ℕ) (g : TwoStepNilpotentCube p) :
    projTwoStepNilpotentCubeHom p g = Multiplicative.ofAdd g.x := rfl

/-- Explicit central-quotient isomorphism
`TwoStepNilpotentCube p ⧸ Subgroup.center (TwoStepNilpotentCube p) ≃*
Multiplicative (Fin 3 → ZMod p)`. -/
@[expose] noncomputable def quotientCenterTwoStepNilpotentCubeMulEquiv (p : ℕ) :
    TwoStepNilpotentCube p ⧸ Subgroup.center (TwoStepNilpotentCube p) ≃*
      Multiplicative (Fin 3 → ZMod p) := by
  have hker : (projTwoStepNilpotentCubeHom p).ker = Subgroup.center (TwoStepNilpotentCube p) := by
    ext g
    rw [MonoidHom.mem_ker, mem_center_twoStepNilpotentCube_iff]
    change Multiplicative.ofAdd g.x = 1 ↔ g.x = 0
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
  exact (QuotientGroup.quotientMulEquivOfEq hker).symm.trans
    (QuotientGroup.quotientKerEquivOfRightInverse (projTwoStepNilpotentCubeHom p)
      (fun y ↦ ⟨Multiplicative.toAdd y, 0⟩) (fun _ ↦ rfl))

/-- Evaluation of `Group.quotientCenterTwoStepNilpotentCubeMulEquiv` on a quotient coset. -/
@[simp, grind =]
theorem quotientCenterTwoStepNilpotentCubeMulEquiv_mk (p : ℕ)
    (g : TwoStepNilpotentCube p) :
    quotientCenterTwoStepNilpotentCubeMulEquiv p
        (g : TwoStepNilpotentCube p ⧸ Subgroup.center (TwoStepNilpotentCube p)) =
      Multiplicative.ofAdd g.x := rfl

/-- For every prime $p$, the elementary abelian group `Multiplicative (Fin 3 → ZMod p)` of
order $p^3$ is capable. -/
theorem isCapable_pi_zmod_three (p : ℕ) [Fact p.Prime] :
    IsCapable (Multiplicative (Fin 3 → ZMod p)) :=
  ⟨⟨TwoStepNilpotentCube p, inferInstance, ⟨quotientCenterTwoStepNilpotentCubeMulEquiv p⟩⟩⟩

private lemma quotient_center_pow_prime_eq_one_of_natCard_eq_prime_cube
    {E : Type*} [Group E] {p : ℕ} (hp : p.Prime)
    (hcardQ : Nat.card (E ⧸ Subgroup.center E) = p ^ 3)
    (hcommQ : IsMulCommutative (E ⧸ Subgroup.center E))
    (q : E ⧸ Subgroup.center E) : q ^ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let Q := E ⧸ Subgroup.center E
  let _ : CommGroup Q := { toGroup := inferInstance, mul_comm := hcommQ.is_comm.comm }
  let π : E →* Q := QuotientGroup.mk' (Subgroup.center E)
  have hfinQ : Finite Q :=
    Nat.finite_of_card_ne_zero (by rw [hcardQ]; exact pow_ne_zero 3 hp.ne_zero)
  have hcZ : _root_.commutator E ≤ Subgroup.center E :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := Subgroup.center E)).mp hcommQ
  by_contra hqp
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  change (π u) ^ p ≠ 1 at hqp
  let H : Subgroup Q := Subgroup.zpowers (π u)
  have hord_dvd : orderOf (π u) ∣ p ^ 3 := hcardQ ▸ orderOf_dvd_natCard (π u)
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hord_dvd
  have hord_ne1 : orderOf (π u) ≠ 1 := fun h1 ↦ hqp (by rw [orderOf_eq_one_iff.mp h1, one_pow])
  have hord_nep : orderOf (π u) ≠ p := fun hp1 ↦ hqp (hp1 ▸ pow_orderOf_eq_one (π u))
  have hk_ne3 : k ≠ 3 := fun hk3 ↦ by
    have hH_top : H = ⊤ := Subgroup.eq_top_of_card_eq _
      (by rw [Nat.card_zpowers, hk_eq, hk3, hcardQ])
    have : IsCyclic Q := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨π u, hH_top⟩
    have hE_comm : IsMulCommutative E :=
      π.isMulCommutative_of_isCyclic_of_ker_le_center (QuotientGroup.ker_mk' _).le
    have hZ_top : Subgroup.center E = ⊤ := @Subgroup.center_eq_top E _ hE_comm
    have : Subsingleton Q := QuotientGroup.subsingleton_iff.mpr hZ_top
    exact hqp (Subsingleton.elim _ _)
  have hk2 : k = 2 := by
    by_contra hk_ne2
    rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
    · exact hord_ne1 (by simpa using hk_eq)
    · exact hord_nep (by simpa using hk_eq)
  have hord2 : orderOf (π u) = p ^ 2 := by rw [hk_eq, hk2]
  have hH_idx : H.index = p := by
    have hmul := H.card_mul_index
    rw [Nat.card_zpowers, hord2, hcardQ] at hmul
    exact Nat.mul_left_cancel (pow_pos hp.pos 2) (hmul.trans (by ring))
  obtain ⟨wQ, hwQ⟩ : ∃ wQ : Q, wQ ∉ H := by
    by_contra h
    push Not at h
    have htop : H = ⊤ := eq_top_iff.mpr fun x _ ↦ h x
    rw [htop, Subgroup.index_top] at hH_idx
    exact hp.ne_one hH_idx.symm
  obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center E) wQ
  change π w ∉ H at hwQ
  have hH_top : H ⊔ Subgroup.zpowers (π w) = ⊤ :=
    (Subgroup.isCoatom_of_index_prime (hH_idx ▸ hp)).2 _
      (lt_of_le_of_ne le_sup_left fun heq ↦ hwQ (heq ▸ Subgroup.mem_sup_right
        (Subgroup.mem_zpowers (π w))))
  have hwp_mem : (π w) ^ p ∈ H := by
    let _ := Fintype.ofFinite (Q ⧸ H)
    have hcard_QH : Fintype.card (Q ⧸ H) = p := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hH_idx]
    have hq1 : ((π w : Q ⧸ H)) ^ p = 1 := by rw [← hcard_QH, pow_card_eq_one]
    rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq1
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hwp_mem
  have hz : (u ^ m)⁻¹ * w ^ p ∈ Subgroup.center E := by
    rw [← QuotientGroup.eq_one_iff]
    change π ((u ^ m)⁻¹ * w ^ p) = 1
    rw [map_mul, map_inv, map_zpow, map_pow, hm, inv_mul_cancel]
  have hcomm_uwp : ⁅u, w ^ p⁆ = 1 := by
    rw [← mul_inv_cancel_left (u ^ m) (w ^ p), commutatorElement_eq_one_iff_mul_comm]
    exact ((Commute.self_zpow u m).mul_right (Subgroup.mem_center_iff.mp hz u)).eq
  have hcomm_uw_pow : ⁅u, w⁆ ^ p = 1 := by
    rw [← Subgroup.commutatorElement_pow_right_of_commutator_le_center hcZ u w p, hcomm_uwp]
  have hcomm_upw : Commute (u ^ p) w := by
    rw [commute_iff_eq, ← commutatorElement_eq_one_iff_mul_comm,
      Subgroup.commutatorElement_pow_left_of_commutator_le_center hcZ u w p, hcomm_uw_pow]
  have hup_Z : u ^ p ∈ Subgroup.center E := by
    rw [Subgroup.mem_center_iff]
    intro x
    have hx_mem : π x ∈ H ⊔ Subgroup.zpowers (π w) := hH_top.symm ▸ Subgroup.mem_top (π x)
    rw [← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul] at hx_mem
    rcases hx_mem with ⟨q₁, hq₁, q₂, hq₂, hqx⟩
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hq₁
    obtain ⟨b, rfl⟩ := Subgroup.mem_zpowers_iff.mp hq₂
    have hcZ_x : (u ^ a * w ^ b)⁻¹ * x ∈ Subgroup.center E := by
      rw [← QuotientGroup.eq_one_iff]
      change π ((u ^ a * w ^ b)⁻¹ * x) = 1
      rw [map_mul, map_inv, map_mul, map_zpow, map_zpow, hqx, inv_mul_cancel]
    have hcomm_u : Commute u (u ^ p) := Commute.self_pow u p
    have hcomm_w : Commute w (u ^ p) := hcomm_upw.symm
    have hcomm_c : Commute ((u ^ a * w ^ b)⁻¹ * x) (u ^ p) :=
      (Subgroup.mem_center_iff.mp hcZ_x (u ^ p)).symm
    rw [← mul_inv_cancel_left (u ^ a * w ^ b) x]
    exact (((hcomm_u.zpow_left a).mul_left (hcomm_w.zpow_left b)).mul_left hcomm_c).eq
  exact hqp ((QuotientGroup.eq_one_iff (u ^ p)).mpr hup_Z)

/-- **Capability Classification for Abelian Groups of Order $p^3$**: an abelian group $G$ of
order $p^3$ ($p$ prime) is capable if and only if $G \cong (\mathbb{Z}/p\mathbb{Z})^3$. -/
theorem isCapable_iff_mulEquiv_pi_zmod_three_of_isMulCommutative_of_natCard_eq_prime_cube
    {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ 3)
    (hcomm : IsMulCommutative G) :
    IsCapable G ↔ Nonempty (G ≃* Multiplicative (Fin 3 → ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hcap
    obtain ⟨E, _, ⟨e⟩⟩ := IsCapable.exists_quotient_center_mulEquiv (G := G)
    have hcardQ : Nat.card (E ⧸ Subgroup.center E) = p ^ 3 :=
      (Nat.card_congr e.toEquiv).trans hcard
    have hcommQ : IsMulCommutative (E ⧸ Subgroup.center E) := ⟨⟨fun a b ↦
      e.injective (by rw [map_mul, map_mul, (@mul_comm' G _ hcomm (e a) (e b))])⟩⟩
    have hexp : Monoid.exponent (E ⧸ Subgroup.center E) ∣ p :=
      Monoid.exponent_dvd_of_forall_pow_eq_one
        (quotient_center_pow_prime_eq_one_of_natCard_eq_prime_cube hp hcardQ hcommQ)
    obtain ⟨eQ⟩ :=
      TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow hp hexp hcardQ
    exact ⟨e.symm.trans eQ⟩
  · rintro ⟨e⟩
    have : IsCapable (Multiplicative (Fin 3 → ZMod p)) := isCapable_pi_zmod_three p
    exact IsCapable.of_mulEquiv_univ e.symm

/-- **Unified Capability Classification for Groups of Order $p^3$**: a group $G$ of order $p^3$
($p$ prime, abelian or non-abelian) is capable if and only if $G \cong D_8$ or every element of
$G$ satisfies $x^p = 1$ (which holds precisely for $(\mathbb{Z}/p\mathbb{Z})^3$ in the abelian
case, and for $\mathbb{H}_{p^3}$ in the odd non-abelian case). -/
theorem isCapable_iff_of_natCard_eq_prime_cube {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card G = p ^ 3) :
    IsCapable G ↔ Nonempty (G ≃* DihedralGroup 4) ∨ ∀ x : G, x ^ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hcomm : IsMulCommutative G
  · rw [isCapable_iff_mulEquiv_pi_zmod_three_of_isMulCommutative_of_natCard_eq_prime_cube
      hp hcard hcomm]
    constructor
    · rintro ⟨e⟩
      refine Or.inr fun x ↦ e.injective ?_
      rw [map_pow, map_one]
      apply Multiplicative.toAdd.injective
      ext i
      simp only [toAdd_pow, nsmul_eq_mul, toAdd_one, Pi.zero_apply]
      exact mul_eq_zero.mpr (Or.inl (ZMod.natCast_self p))
    · rintro (hD | hpow)
      · obtain ⟨eD⟩ := hD
        have hcommD : (DihedralGroup.sr 0 : DihedralGroup 4) * DihedralGroup.r 1 =
            DihedralGroup.r 1 * DihedralGroup.sr 0 :=
          eD.symm.injective (by
            rw [map_mul, map_mul, (@mul_comm' G _ hcomm (eD.symm _) (eD.symm _))])
        exact absurd hcommD (by decide)
      · exact TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow hp
          (Monoid.exponent_dvd_of_forall_pow_eq_one hpow) hcard
  · exact isCapable_iff_exponent_eq_prime_of_not_isMulCommutative_of_natCard_eq_prime_cube
      hp hcard hcomm

/-! ### Concrete Witnesses at $p = 2$ and $p = 3$ -/

/-- Concrete witness at $p = 2$: `Group.TwoStepNilpotentCube 2` has cardinality $64$. -/
theorem natCard_twoStepNilpotentCube_two : Nat.card (TwoStepNilpotentCube 2) = 64 := by
  rw [natCard_twoStepNilpotentCube]
  norm_num

/-- Concrete witness at $p = 2$: the center of `Group.TwoStepNilpotentCube 2` has cardinality
$8$. -/
theorem natCard_center_twoStepNilpotentCube_two :
    Nat.card (Subgroup.center (TwoStepNilpotentCube 2)) = 8 := by
  rw [natCard_center_twoStepNilpotentCube]
  norm_num

/-- Concrete witness at $p = 2$: explicit central-quotient isomorphism
`TwoStepNilpotentCube 2 ⧸ Subgroup.center (TwoStepNilpotentCube 2) ≃*
Multiplicative (Fin 3 → ZMod 2)`. -/
noncomputable def quotientCenterTwoStepNilpotentCubeTwoMulEquiv :
    TwoStepNilpotentCube 2 ⧸ Subgroup.center (TwoStepNilpotentCube 2) ≃*
      Multiplicative (Fin 3 → ZMod 2) :=
  quotientCenterTwoStepNilpotentCubeMulEquiv 2

/-- Concrete witness at $p = 2$: the elementary abelian group `Multiplicative (Fin 3 → ZMod 2)`
of order $8$ is capable. -/
theorem isCapable_pi_zmod_three_two : IsCapable (Multiplicative (Fin 3 → ZMod 2)) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  isCapable_pi_zmod_three 2

/-- Concrete witness at $p = 2$: the cyclic group `Multiplicative (ZMod 8)` of order $8$ is not
capable. -/
theorem not_isCapable_multiplicative_zmod_eight : ¬ IsCapable (Multiplicative (ZMod 8)) :=
  have : Nontrivial (Multiplicative (ZMod 8)) := ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩
  not_isCapable_of_isCyclic

/-- Concrete witness at $p = 2$: the abelian group `Multiplicative (ZMod 4 × ZMod 2)` of order $8$
is not capable. -/
theorem not_isCapable_multiplicative_zmod_four_prod_two :
    ¬ IsCapable (Multiplicative (ZMod 4 × ZMod 2)) := by
  intro hcap
  have hcard : Nat.card (Multiplicative (ZMod 4 × ZMod 2)) = 2 ^ 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    norm_num
  obtain ⟨e⟩ :=
    (isCapable_iff_mulEquiv_pi_zmod_three_of_isMulCommutative_of_natCard_eq_prime_cube
      Nat.prime_two hcard inferInstance).mp hcap
  have h2 : (Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2))) ^ 2 = 1 := e.injective <| by
    rw [map_pow, map_one]
    apply Multiplicative.toAdd.injective
    ext i
    simp only [toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat, toAdd_one, Pi.zero_apply]
    exact mul_eq_zero.mpr (Or.inl (ZMod.natCast_self 2))
  exact absurd h2 (by decide)

/-- Concrete witness at $p = 3$: `Group.TwoStepNilpotentCube 3` has cardinality $729$. -/
theorem natCard_twoStepNilpotentCube_three : Nat.card (TwoStepNilpotentCube 3) = 729 := by
  rw [natCard_twoStepNilpotentCube]
  norm_num

/-- Concrete witness at $p = 3$: the center of `Group.TwoStepNilpotentCube 3` has cardinality
$27$. -/
theorem natCard_center_twoStepNilpotentCube_three :
    Nat.card (Subgroup.center (TwoStepNilpotentCube 3)) = 27 := by
  rw [natCard_center_twoStepNilpotentCube]
  norm_num

/-- Concrete witness at $p = 3$: explicit central-quotient isomorphism
`TwoStepNilpotentCube 3 ⧸ Subgroup.center (TwoStepNilpotentCube 3) ≃*
Multiplicative (Fin 3 → ZMod 3)`. -/
noncomputable def quotientCenterTwoStepNilpotentCubeThreeMulEquiv :
    TwoStepNilpotentCube 3 ⧸ Subgroup.center (TwoStepNilpotentCube 3) ≃*
      Multiplicative (Fin 3 → ZMod 3) :=
  quotientCenterTwoStepNilpotentCubeMulEquiv 3

/-- Concrete witness at $p = 3$: the elementary abelian group `Multiplicative (Fin 3 → ZMod 3)`
of order $27$ is capable. -/
theorem isCapable_pi_zmod_three_three : IsCapable (Multiplicative (Fin 3 → ZMod 3)) :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  isCapable_pi_zmod_three 3

/-- Concrete witness at $p = 3$: the cyclic group `Multiplicative (ZMod 27)` of order $27$ is not
capable. -/
theorem not_isCapable_multiplicative_zmod_twentyseven :
    ¬ IsCapable (Multiplicative (ZMod 27)) :=
  have : Nontrivial (Multiplicative (ZMod 27)) := ⟨⟨1, Multiplicative.ofAdd 1, by decide⟩⟩
  not_isCapable_of_isCyclic

/-- Concrete witness at $p = 3$: the abelian group `Multiplicative (ZMod 9 × ZMod 3)` of order $27$
is not capable. -/
theorem not_isCapable_multiplicative_zmod_nine_prod_three :
    ¬ IsCapable (Multiplicative (ZMod 9 × ZMod 3)) := by
  intro hcap
  have hcard : Nat.card (Multiplicative (ZMod 9 × ZMod 3)) = 3 ^ 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    norm_num
  obtain ⟨e⟩ :=
    (isCapable_iff_mulEquiv_pi_zmod_three_of_isMulCommutative_of_natCard_eq_prime_cube
      (by decide : Nat.Prime 3) hcard inferInstance).mp hcap
  have h3 : (Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3))) ^ 3 = 1 := e.injective <| by
    rw [map_pow, map_one]
    apply Multiplicative.toAdd.injective
    ext i
    simp only [toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat, toAdd_one, Pi.zero_apply]
    exact mul_eq_zero.mpr (Or.inl (ZMod.natCast_self 3))
  exact absurd h3 (by decide)

end Group

namespace TauCeti.HeisenbergGroup

/-- Concrete witness at $p = 3$: `TauCeti.HeisenbergGroup (ZMod 3)` of order $27$ is capable. -/
theorem isCapable_zmod_three : Group.IsCapable (HeisenbergGroup (ZMod 3)) :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  isCapable_zmod (by decide)

end TauCeti.HeisenbergGroup

namespace ModularMaximalCyclicGroup

/-- Concrete witness at $p = 3$: `ModularMaximalCyclicGroup 3 0` of order $27$ is not capable. -/
theorem not_isCapable_three_zero : ¬ Group.IsCapable (ModularMaximalCyclicGroup 3 0) :=
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  not_isCapable_zero (by decide)

end ModularMaximalCyclicGroup

end
