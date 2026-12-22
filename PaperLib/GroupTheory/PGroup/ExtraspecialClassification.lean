module

public import PaperLib.GroupTheory.PGroup.Extraspecial
public import PaperLib.GroupTheory.PGroup.ExtraspecialNerve.Models
public import PaperLib.GroupTheory.PGroup.ExtraspecialPlusMinus

import PaperLib.GroupTheory.Factorization.CentralProduct
import PaperLib.GroupTheory.PGroup.AgemoOhm
import PaperLib.GroupTheory.PGroup.CentralPower
import PaperLib.GroupTheory.PGroup.ExtraspecialStructure
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import PaperLib.GroupTheory.SpecificGroups.PrimeCube
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Classification of Finite Extraspecial $p$-Groups

Complete classification of finite extraspecial $p$-groups up to isomorphism for both odd primes
$p$ and $p = 2$, together with $2$-torsion counts distinguishing the two types at $p = 2$.

## Main declarations

* `IsExtraspecialPGroup.nonempty_mulEquiv_dihedralFour_or_quaternionTwo`,
  `IsExtraspecialPGroup.not_nonempty_mulEquiv_dihedralFour_quaternionTwo`:
  classification and non-isomorphism of non-abelian groups of order $8$ ($D_8$ and $Q_8$).
* `IsExtraspecialPGroup.nonempty_mulEquiv_odd_plus`,
  `IsExtraspecialPGroup.nonempty_mulEquiv_odd_minus`,
  `IsExtraspecialPGroup.nonempty_mulEquiv_odd`,
  `IsExtraspecialPGroup.not_nonempty_mulEquiv_plus_minus_odd`:
  classification of finite extraspecial $p$-groups ($p$ odd) of order $p^{2k+1}$ as
  `Group.ExtraspecialPlus p (k - 1)` (exponent $p$) or `Group.ExtraspecialMinus p (k - 1)`
  (exponent $p^2$), and non-isomorphism between the two types.
* `ExtraspecialPlus.natCard_sq_eq_one_two`, `ExtraspecialMinusTwo.natCard_sq_eq_one`,
  `IsExtraspecialPGroup.nonempty_mulEquiv_two`,
  `IsExtraspecialPGroup.not_nonempty_mulEquiv_plus_minus_two`:
  exact $2$-torsion counts ($4^k + 2^k$ vs.\ $4^k - 2^k$), complete classification of finite
  extraspecial $2$-groups of order $2^{2k+1}$ as `ExtraspecialPlus 2 k` or
  `ExtraspecialMinusTwo k`, and non-isomorphism between the two types.

## References

* Mihai-Silviu Lazorec, *A set theoretic version of equations on groups*, arXiv:2603.27026
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

universe u

private lemma exponent_eq_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Monoid.exponent G = Monoid.exponent H := by
  refine Nat.dvd_antisymm ?_ ?_ <;> rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  · exact fun g ↦ e.injective (by rw [map_pow, map_one, Monoid.pow_exponent_eq_one])
  · exact fun h ↦ e.symm.injective (by rw [map_pow, map_one, Monoid.pow_exponent_eq_one])

/-! ### 1. Symplectic Centralizer Splitting -/

section SymplecticSplitting

@[instance_reducible]
private def quotientCenterAddCommGroup {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) : AddCommGroup (Additive (G ⧸ Subgroup.center G)) :=
  { add_comm := fun a b ↦ Additive.toMul.injective <| by
      have := hG.isMulCommutative_quotient_center; exact mul_comm' a.toMul b.toMul }

@[instance_reducible]
private def quotientCenterModule {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) :
    let _ := quotientCenterAddCommGroup hG
    Module (ZMod p) (Additive (G ⧸ Subgroup.center G)) :=
  let _ := quotientCenterAddCommGroup hG
  AddCommGroup.zmodModule fun x ↦ Additive.toMul.injective <| by
    change Additive.toMul (p • x) = 1
    rw [toMul_nsmul, hG.quotient_center_pow_prime_eq_one]

private noncomputable def buildQuotientBilin {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) {z : G} (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) :
    let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
    LinearMap.BilinForm (ZMod p) (Additive (G ⧸ Subgroup.center G)) := by
  let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
  let f : Additive (G ⧸ Subgroup.center G) → Additive (G ⧸ Subgroup.center G) → ZMod p :=
    fun u v ↦ hG.commutatorForm hz hz1 u v
  have hB_eq := hG.commutatorForm_eq_iff hz hz1
  have hB_pow := hG.pow_commutatorForm_val hz hz1
  obtain ⟨hP, hΦ, hZ, _⟩ := isExtraspecialPGroup_iff.mp hG
  have hzp : z ^ p = 1 := hP.pow_prime_eq_one_of_mem_center hΦ hZ hz
  have hpow_mod (n : ℕ) : z ^ (n % p) = z ^ n := by
    conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hzp, one_pow, one_mul]
  have hlift (u : Additive (G ⧸ Subgroup.center G)) :
      ∃ x : G, u = Additive.ofMul (x : G ⧸ Subgroup.center G) :=
    let ⟨x, hx⟩ := QuotientGroup.mk_surjective u.toMul
    ⟨x, (ofMul_toMul u).symm.trans (congrArg Additive.ofMul hx.symm)⟩
  have hsmul_mk (c : ZMod p) (x : G) :
      c • Additive.ofMul (x : G ⧸ Subgroup.center G) =
        Additive.ofMul ((x ^ c.val : G) : G ⧸ Subgroup.center G) :=
    Additive.toMul.injective <| by
      conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
      rw [toMul_nsmul, toMul_ofMul, toMul_ofMul, QuotientGroup.mk_pow]
  exact LinearMap.mk₂ (ZMod p) f
    (fun u₁ u₂ v ↦ by
      obtain ⟨x₁, rfl⟩ := hlift u₁; obtain ⟨x₂, rfl⟩ := hlift u₂; obtain ⟨y, rfl⟩ := hlift v
      change f (Additive.ofMul ((x₁ * x₂ : G) : G ⧸ Subgroup.center G)) _ = _
      rw [hB_eq, ZMod.val_add, hpow_mod, pow_add, hB_pow, hB_pow]
      exact commutatorElement_mul_left_of_commutator_le_center hZ.le x₁ x₂ y)
    (fun c u v ↦ by
      obtain ⟨x, rfl⟩ := hlift u; obtain ⟨y, rfl⟩ := hlift v
      rw [hsmul_mk, smul_eq_mul, hB_eq, ZMod.val_mul, hpow_mod, mul_comm, pow_mul, hB_pow]
      exact commutatorElement_pow_left_of_commutator_le_center hZ.le x y c.val)
    (fun u v₁ v₂ ↦ by
      obtain ⟨x, rfl⟩ := hlift u; obtain ⟨y₁, rfl⟩ := hlift v₁; obtain ⟨y₂, rfl⟩ := hlift v₂
      change f _ (Additive.ofMul ((y₁ * y₂ : G) : G ⧸ Subgroup.center G)) = _
      rw [hB_eq, ZMod.val_add, hpow_mod, pow_add, hB_pow, hB_pow]
      exact commutatorElement_mul_right_of_commutator_le_center hZ.le x y₁ y₂)
    (fun c u v ↦ by
      obtain ⟨x, rfl⟩ := hlift u; obtain ⟨y, rfl⟩ := hlift v
      rw [hsmul_mk, smul_eq_mul, hB_eq, ZMod.val_mul, hpow_mod, mul_comm, pow_mul, hB_pow]
      exact commutatorElement_pow_right_of_commutator_le_center hZ.le x y c.val)

private lemma buildQuotientBilin_eq_iff {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) {z : G} (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1)
    (x y : G) (c : ZMod p) :
    let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
    buildQuotientBilin hG hz hz1 (Additive.ofMul (x : G ⧸ Subgroup.center G))
      (Additive.ofMul (y : G ⧸ Subgroup.center G)) = c ↔ ⁅x, y⁆ = z ^ c.val :=
  hG.commutatorForm_eq_iff hz hz1 x y c

private lemma buildQuotientBilin_isAlt {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) {z : G} (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) :
    let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
    LinearMap.BilinForm.IsAlt (buildQuotientBilin hG hz hz1) := by
  dsimp only; let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
  intro u; obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul u)
  rw [(ofMul_toMul u).symm.trans (congrArg Additive.ofMul hx.symm)]
  exact (buildQuotientBilin_eq_iff hG hz hz1 x x 0).mpr
    (by rw [commutatorElement_self, ZMod.val_zero, pow_zero])

private lemma card_map_quotient_center {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) (H : Subgroup G) (hZ_le : Subgroup.center G ≤ H) :
    Nat.card ↥(H.map (QuotientGroup.mk' (Subgroup.center G))) * p = Nat.card ↥H := by
  obtain ⟨_, _, _, hZcard⟩ := isExtraspecialPGroup_iff.mp hG
  let π : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' (Subgroup.center G)
  have hsub_card : Nat.card ↥((Subgroup.center G).subgroupOf H) = p := by
    have heq := Nat.card_congr
      (Subgroup.equivMapOfInjective ((Subgroup.center G).subgroupOf H) H.subtype
        H.subtype_injective).toEquiv
    rwa [Subgroup.map_subgroupOf_eq_of_le hZ_le, hZcard] at heq
  have hquot_card : Nat.card (↥H ⧸ (Subgroup.center G).subgroupOf H) = Nat.card ↥(H.map π) := by
    let πH : ↥H →* G ⧸ Subgroup.center G := π.comp H.subtype
    have hker' : πH.ker = (Subgroup.center G).subgroupOf H := by
      ext x; simp [πH, π, MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    have hrange : πH.range = H.map π := by
      ext y; simp [πH, Subgroup.mem_map]
    rw [← hrange, ← hker']; exact Nat.card_congr (QuotientGroup.quotientKerEquivRange πH).toEquiv
  have heq := Subgroup.card_eq_card_quotient_mul_card_subgroup ((Subgroup.center G).subgroupOf H)
  rw [hquot_card, hsub_card] at heq; exact heq.symm

private lemma exists_mulEquiv_centralProduct_center {G : Type*} [Group G]
    {K H : Subgroup G} (hKH : K.IsInternalCentralProduct H)
    (hinf : K ⊓ H = Subgroup.center G)
    (hZK : Subgroup.center G ≤ K) (hZH : Subgroup.center G ≤ H) :
    ∃ θ : ↥(Subgroup.center ↥K) ≃* ↥(Subgroup.center ↥H),
      Nonempty (G ≃* Group.CentralProduct (le_refl (Subgroup.center ↥K))
        (le_refl (Subgroup.center ↥H)) θ) := by
  have hK_eq : (K ⊓ H).subgroupOf K = Subgroup.center ↥K := by
    apply Subgroup.map_injective K.subtype_injective
    rw [Subgroup.map_subgroupOf_eq_of_le inf_le_left, hKH.map_subtype_center_left,
      hinf, inf_eq_right.mpr hZK]
  have hH_eq : (K ⊓ H).subgroupOf H = Subgroup.center ↥H := by
    apply Subgroup.map_injective H.subtype_injective
    rw [Subgroup.map_subgroupOf_eq_of_le inf_le_right, hKH.map_subtype_center_right,
      hinf, inf_eq_right.mpr hZH]
  let θ : ↥(Subgroup.center ↥K) ≃* ↥(Subgroup.center ↥H) :=
    ((MulEquiv.subgroupCongr hK_eq.symm).trans (Subgroup.centralOverlapEquiv K H)).trans
      (MulEquiv.subgroupCongr hH_eq)
  have hmap₁ : ((K ⊓ H).subgroupOf K).map (MulEquiv.refl ↥K).toMonoidHom = Subgroup.center ↥K := by
    simp [hK_eq]
  have hcompat : ∀ z : ↥((K ⊓ H).subgroupOf K),
      (MulEquiv.refl ↥H) (Subgroup.centralOverlapEquiv K H z : ↥H) =
        (θ ⟨(MulEquiv.refl ↥K) z, hmap₁ ▸ ⟨z, z.property, rfl⟩⟩ : ↥H) := fun z ↦
    Subtype.ext (by simp [θ])
  exact ⟨θ, ⟨hKH.mulEquivCentralProduct.trans
    (Group.CentralProduct.congr (MulEquiv.refl ↥K) (MulEquiv.refl ↥H) hmap₁ hcompat)⟩⟩

private lemma commutator_closure_pair_splitting {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsExtraspecialPGroup p G)
    {k : ℕ} (hk : 1 ≤ k) (hcard : Nat.card G = p ^ (2 * (k + 1) + 1))
    {x y : G} (hxy : ⁅x, y⁆ ≠ 1) :
    let H : Subgroup G := Subgroup.closure {x, y}
    let K : Subgroup G := Subgroup.centralizer (H : Set G)
    H.IsInternalCentralProduct K ∧ H ⊓ K = Subgroup.center G ∧
      Subgroup.center G ≤ H ∧ Subgroup.center G ≤ K ∧
      IsExtraspecialPGroup p ↥H ∧ Nat.card ↥H = p ^ 3 ∧
      IsExtraspecialPGroup p ↥K ∧ Nat.card ↥K = p ^ (2 * k + 1) ∧
      ∃ θ : ↥(Subgroup.center ↥K) ≃* ↥(Subgroup.center ↥H),
        Nonempty (G ≃* Group.CentralProduct (le_refl (Subgroup.center ↥K))
          (le_refl (Subgroup.center ↥H)) θ) := by
  intro H K
  obtain ⟨hP, hΦ, hZ, hZcard⟩ := isExtraspecialPGroup_iff.mp hG
  have hp : p.Prime := Fact.out
  set z : G := ⁅x, y⁆
  have hz : z ∈ Subgroup.center G := hZ.le (_root_.commutator_def G ▸
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
  have hxH : x ∈ H := Subgroup.subset_closure (by simp)
  have hyH : y ∈ H := Subgroup.subset_closure (by simp)
  have hzH : z ∈ H := by
    rw [show z = x * y * x⁻¹ * y⁻¹ from commutatorElement_def x y]
    exact mul_mem (mul_mem (mul_mem hxH hyH) (inv_mem hxH)) (inv_mem hyH)
  have hZH : Subgroup.center G ≤ H :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hz) (by
      rw [Nat.card_zpowers, orderOf_eq_prime (hP.pow_prime_eq_one_of_mem_center hΦ hZ hz) hxy,
        hZcard])).symm ▸ Subgroup.zpowers_le.mpr hzH
  have hZK : Subgroup.center G ≤ K := fun w hw ↦
    Subgroup.mem_centralizer_iff.mpr fun h _ ↦ Subgroup.mem_center_iff.mp hw h
  have hcomm_HK : ∀ h ∈ H, ∀ c ∈ K, Commute h c := fun h hh c hc ↦
    Subgroup.mem_centralizer_iff.mp hc h hh
  let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
  let B := buildQuotientBilin hG hz hxy
  have hB_eq := buildQuotientBilin_eq_iff hG hz hxy
  have hAlt := buildQuotientBilin_isAlt hG hz hxy
  let π : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' (Subgroup.center G)
  let e : Additive (G ⧸ Subgroup.center G) := Additive.ofMul (π y)
  let f : Additive (G ⧸ Subgroup.center G) := Additive.ofMul (π x)
  have hfe : B f e = 1 := (hB_eq x y 1).mpr (by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt, pow_one])
  have hlin : LinearIndependent (ZMod p) ![e, f] :=
    LinearMap.BilinForm.IsAlt.linearIndependent_pair_of_apply_eq_one hAlt hfe
  have hsmul_mk (c : ZMod p) (w : G) :
      c • Additive.ofMul (π w) = Additive.ofMul (π (w ^ c.val)) :=
    Additive.toMul.injective <| by
      conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
      rw [toMul_nsmul, toMul_ofMul, toMul_ofMul, map_pow]
  have hsup : H ⊔ K = ⊤ := by
    rw [Subgroup.eq_top_iff']; intro g
    let u : Additive (G ⧸ Subgroup.center G) := Additive.ofMul (π g)
    have horth :=
      LinearMap.BilinForm.IsAlt.sub_smul_add_smul_mem_orthogonal_span_pair hAlt hfe u
    set a : ℕ := (B f u).val; set b : ℕ := (B e u).val
    let c : G := g * (y ^ a)⁻¹ * x ^ b
    have hc_mk : Additive.ofMul (π c) = u - B f u • e + B e u • f := by
      apply Additive.toMul.injective
      have ha_s : Additive.toMul (B f u • e) = (π y) ^ a := by rw [hsmul_mk (B f u) y]; rfl
      have hb_s : Additive.toMul (B e u • f) = (π x) ^ b := by rw [hsmul_mk (B e u) x]; rfl
      rw [sub_eq_add_neg]
      simp only [c, u, map_mul, map_inv, map_pow, toMul_ofMul, toMul_add, toMul_neg, ha_s, hb_s]
    have hBc (w : G) (hw : Additive.ofMul (π w) ∈ ({e, f} : Set _)) : Commute w c := by
      have h0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp horth) _ (Submodule.subset_span hw)
      have hc0 := (hB_eq w c 0).mp (hc_mk ▸ h0)
      rw [ZMod.val_zero, pow_zero] at hc0; exact commutatorElement_eq_one_iff_mul_comm.mp hc0
    have hcK : c ∈ K := Subgroup.mem_centralizer_iff.mpr fun h hh ↦
      Subgroup.mem_centralizer_singleton_iff.mp ((Subgroup.closure_le _).2 (by
        rintro w (rfl | rfl) <;>
          exact Subgroup.mem_centralizer_singleton_iff.mpr (hBc _ (by simp [e, f]))) hh)
    have hg_eq : g = c * ((x ^ b)⁻¹ * y ^ a) := by
      simp only [c, mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one]
    rw [hg_eq, sup_comm]
    exact Subgroup.mul_mem_sup hcK (mul_mem (inv_mem (pow_mem hxH b)) (pow_mem hyH a))
  have hHK : H.IsInternalCentralProduct K :=
    Subgroup.IsInternalCentralProduct.of_sup_eq_top_of_commute hsup hcomm_HK
  have hinf : H ⊓ K = Subgroup.center G := le_antisymm hHK.inf_le_center (le_inf hZH hZK)
  have hH_card : Nat.card ↥H = p ^ 3 := by
    let S : Submodule (ZMod p) (Additive (G ⧸ Subgroup.center G)) :=
      Submodule.span (ZMod p) {e, f}
    have hH_mem_S : ∀ h ∈ H, Additive.ofMul (π h) ∈ S := fun h hh ↦ by
      induction hh using Subgroup.closure_induction with
      | mem w hw => rcases hw with rfl | rfl <;> exact Submodule.subset_span (by simp [e, f])
      | one => rw [map_one]; exact S.zero_mem
      | mul _ _ _ _ ha hb => rw [map_mul]; exact S.add_mem ha hb
      | inv _ _ ha => rw [map_inv]; exact S.neg_mem ha
    have hS_bij : Nat.card ↥(H.map π) = Nat.card ↥S := by
      refine Nat.card_congr
        { toFun := fun q ↦ ⟨Additive.ofMul q.val, let ⟨h, hh, hhq⟩ :=
            q.property; hhq ▸ hH_mem_S h hh⟩
          invFun := fun v ↦ ⟨v.val.toMul, by
            obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp v.property
            refine ⟨y ^ a.val * x ^ b.val, mul_mem (pow_mem hyH a.val) (pow_mem hxH b.val), ?_⟩
            apply Additive.ofMul.injective
            change Additive.ofMul (π (y ^ a.val * x ^ b.val)) = v.val
            rw [map_mul, ofMul_mul, ← hsmul_mk a y, ← hsmul_mk b x]; exact hab⟩
          left_inv := fun q ↦ Subtype.ext (toMul_ofMul q.val)
          right_inv := fun v ↦ Subtype.ext (ofMul_toMul v.val) }
    have hS_dim : Module.finrank (ZMod p) ↥S = 2 := by
      rw [show S = Submodule.span (ZMod p) (Set.range ![e, f]) by
        rw [Matrix.range_cons_cons_empty], finrank_span_eq_card hlin, Fintype.card_fin]
    have hS_card : Nat.card ↥S = p ^ 2 := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := ↥S), Nat.card_zmod, hS_dim]
    rw [← card_map_quotient_center hG H hZH, hS_bij, hS_card]; ring
  have hH_es : IsExtraspecialPGroup p ↥H := by
    rw [isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hH_card]
    intro hcomm; exact hxy (congrArg Subtype.val (commutatorElement_eq_one_iff_mul_comm.mpr
      (@mul_comm' ↥H _ hcomm ⟨x, hxH⟩ ⟨y, hyH⟩)))
  have hK_card : Nat.card ↥K = p ^ (2 * k + 1) := by
    have hmul := hHK.natCard_mul_inf; rw [hcard, hinf, hZcard, hH_card] at hmul
    exact Nat.mul_left_cancel (pow_pos hp.pos 3) (hmul.symm.trans (by
      rw [← pow_succ, ← pow_add]; congr 1; ring))
  have hK_P : IsPGroup p ↥K := IsPGroup.of_card hK_card
  have hK_center_map : (Subgroup.center ↥K).map K.subtype = Subgroup.center G := by
    rw [hHK.map_subtype_center_right, inf_eq_right.mpr hZK]
  have hK_center_eq : Subgroup.center ↥K = (Subgroup.center G).subgroupOf K := by
    apply Subgroup.map_injective K.subtype_injective
    rw [hK_center_map, Subgroup.map_subgroupOf_eq_of_le hZK]
  have hK_center_card : Nat.card ↥(Subgroup.center ↥K) = p :=
    (Nat.card_congr (Subgroup.equivMapOfInjective (Subgroup.center ↥K) K.subtype
      K.subtype_injective).toEquiv).trans (by rw [hK_center_map, hZcard])
  have hK_comm_le : commutator ↥K ≤ Subgroup.center ↥K := by
    rw [_root_.commutator_def, Subgroup.commutator_le]; intro a _ b _
    refine Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext <| Subgroup.mem_center_iff.mp
      (hZ.le (_root_.commutator_def G ▸ Subgroup.commutator_mem_commutator
        (Subgroup.mem_top a.val) (Subgroup.mem_top b.val))) y.val
  have hK_comm_ne_bot : commutator ↥K ≠ ⊥ := fun hbot ↦ by
    have hcomm : IsMulCommutative ↥K := ⟨⟨fun a b ↦ commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (hbot ▸ _root_.commutator_def ↥K ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)))⟩⟩
    have hlt : p ^ 1 < p ^ (2 * k + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
    rw [pow_one, ← hK_card, ← hK_center_card, Subgroup.center_eq_top, Subgroup.card_top] at hlt
    exact hlt.false
  have hK_comm_eq : commutator ↥K = Subgroup.center ↥K := by
    have hdvd := Subgroup.card_dvd_of_le hK_comm_le; rw [hK_center_card] at hdvd
    have hcard_c : Nat.card ↥(commutator ↥K) = p := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left
      fun h1 ↦ hK_comm_ne_bot (Subgroup.eq_bot_of_card_eq _ h1)
    exact Subgroup.eq_of_le_of_card_ge hK_comm_le (by rw [hK_center_card, hcard_c])
  have hK_frattini : frattini ↥K = commutator ↥K := by
    rw [hK_P.frattini_eq_top_agemo_sup_commutator, sup_eq_right, Subgroup.agemo_le_iff]
    intro a _; rw [pow_one, hK_comm_eq, hK_center_eq]; exact hP.pow_prime_mem_center hΦ hZ a.val
  refine ⟨hHK, hinf, hZH, hZK, hH_es, hH_card,
    isExtraspecialPGroup_iff.mpr ⟨hK_P, hK_frattini, hK_comm_eq, hK_center_card⟩, hK_card,
    exists_mulEquiv_centralProduct_center hHK.symm (inf_comm K H ▸ hinf) hZK hZH⟩

end SymplecticSplitting

/-! ### 2. Order-8 Non-Abelian Classification -/

namespace IsExtraspecialPGroup

/-- Every noncommutative group $G$ of order $8$ is isomorphic either to `DihedralGroup 4` ($D_8$)
or to `QuaternionGroup 2` ($Q_8$). -/
theorem nonempty_mulEquiv_dihedralFour_or_quaternionTwo {G : Type*} [Group G]
    (hcard : Nat.card G = 8) (hnc : ¬ IsMulCommutative G) :
    Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hG : IsExtraspecialPGroup 2 G :=
    (isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube
      (by simpa using hcard)).mpr hnc
  obtain ⟨hP, hΦ, hZ, hZcard⟩ := isExtraspecialPGroup_iff.mp hG
  obtain ⟨a, ha2⟩ : ∃ a : G, a ^ 2 ≠ 1 := by
    by_contra hall; push Not at hall
    refine hnc ⟨⟨fun x y ↦ ?_⟩⟩
    have hinv : ∀ g : G, g⁻¹ = g := fun g ↦ inv_eq_of_mul_eq_one_right (by simpa [sq] using hall g)
    calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv y, hinv x]
  have ha4 : a ^ (2 ^ 2) = 1 := by simpa using hG.pow_prime_sq_eq_one a
  have ha_ord : orderOf a = 4 := by
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one ha4)
    interval_cases k
    · exact absurd (orderOf_dvd_iff_pow_eq_one.mp (by rw [hk_eq]; decide)) ha2
    · exact absurd (orderOf_dvd_iff_pow_eq_one.mp (by rw [hk_eq]; decide)) ha2
    · rw [hk_eq]; decide
  have hord2 : orderOf (a ^ 2) = 2 :=
    orderOf_eq_prime (by rw [← pow_mul]; simpa using ha4) ha2
  have hZ_eq : Subgroup.zpowers (a ^ 2) = Subgroup.center G :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (hP.pow_prime_mem_center hΦ hZ a))
      (by rw [Nat.card_zpowers, hord2, hZcard])
  obtain ⟨b, hb⟩ : ∃ b : G, b ∉ Subgroup.zpowers a := by
    by_contra hall; push Not at hall
    have htop := Subgroup.card_top (G := G)
    rw [← (Subgroup.eq_top_iff' _).mpr hall, Nat.card_zpowers, ha_ord, hcard] at htop; omega
  have hA_idx : (Subgroup.zpowers a).index = 2 := by
    have hm := (Subgroup.zpowers a).card_mul_index
    rw [Nat.card_zpowers, ha_ord, hcard] at hm; omega
  have hgen : Subgroup.closure ({a, b} : Set G) = ⊤ :=
    (Subgroup.isCoatom_of_index_prime (hA_idx ▸ Nat.prime_two)).2 _
      (lt_of_le_of_ne (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
        fun h ↦ hb (h ▸ Subgroup.subset_closure (by simp)))
  have hnc_ab : a * b ≠ b * a := fun hab ↦ by
    have hle : Subgroup.closure ({a, b} : Set G) ≤ Subgroup.centralizer {a} :=
      (Subgroup.closure_le _).2 (by rintro w (rfl | rfl) <;>
        exact Subgroup.mem_centralizer_singleton_iff.mpr (by first | rfl | exact hab.symm))
    have haZ : a ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦
      Subgroup.mem_centralizer_singleton_iff.mp (hle (hgen ▸ Subgroup.mem_top g))
    have hdvd := Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr haZ)
    rw [Nat.card_zpowers, ha_ord, hZcard] at hdvd; omega
  have hcomm_ab : ⁅b, a⁆ = a ^ 2 := ((Subgroup.mem_zpowers_iff_of_orderOf_eq_two hord2).mp <|
    hZ_eq ▸ hZ.le (_root_.commutator_def G ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top b)
      (Subgroup.mem_top a))).resolve_left fun h ↦
        hnc_ab (commutatorElement_eq_one_iff_mul_comm.mp h).symm
  have hconj : b * a * b⁻¹ = a⁻¹ := by
    have h1 : ⁅b, a⁆ * a = b * a * b⁻¹ := by rw [commutatorElement_def]; group
    have hr : a ^ 2 * a = a⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_succ, ← pow_succ]; exact ha4)
    exact h1.symm.trans ((congrArg (· * a) hcomm_ab).trans hr)
  have hb2Z : b ^ 2 ∈ Subgroup.zpowers (a ^ 2) := hZ_eq ▸ hP.pow_prime_mem_center hΦ hZ b
  rcases (Subgroup.mem_zpowers_iff_of_orderOf_eq_two hord2).mp hb2Z with hb2 | hb2
  · left
    have hba2 : (b * a) * (b * a) = 1 := by
      calc (b * a) * (b * a) = (b * a * b⁻¹) * (b * b) * a := by group
        _ = a⁻¹ * 1 * a := by rw [hconj, ← sq, hb2]
        _ = 1 := by group
    have hbs : b * (b * a) = a := by rw [← mul_assoc, ← sq, hb2, one_mul]
    have hba1 : b * a ≠ 1 :=
      fun h ↦ hb (eq_inv_of_mul_eq_one_left h ▸ inv_mem (Subgroup.mem_zpowers a))
    have ha_mem : a ∈ Subgroup.closure ({b, b * a} : Set G) := by
      have hm := mul_mem (Subgroup.subset_closure (by simp) : b ∈ Subgroup.closure {b, b * a})
        (Subgroup.subset_closure (by simp) : b * a ∈ Subgroup.closure {b, b * a})
      rwa [hbs] at hm
    have hgen' : Subgroup.closure ({b, b * a} : Set G) = ⊤ := eq_top_iff.mpr <| hgen ▸
      (Subgroup.closure_le _).2 (by
        rintro y (rfl | rfl) <;> [exact ha_mem; exact Subgroup.subset_closure (by simp)])
    exact ⟨(TauCeti.dihedralGroupMulEquiv (by rw [← sq, hb2]) hba2
      (fun (h : b = 1) ↦ hb (h.symm ▸ one_mem _)) hba1 (by rw [hbs, ha_ord]) hgen').symm⟩
  · right
    exact ⟨(QuaternionGroup.liftMulEquiv (n := 2) (by simpa using ha_ord) hb2 hconj hb hgen).symm⟩

/-- `DihedralGroup 4` ($D_8$) and `QuaternionGroup 2` ($Q_8$) are not isomorphic. -/
theorem not_nonempty_mulEquiv_dihedralFour_quaternionTwo :
    ¬ Nonempty (DihedralGroup 4 ≃* QuaternionGroup 2) :=
  fun ⟨e⟩ ↦ QuaternionGroup.not_nonempty_mulEquiv_dihedralGroup (n := 2) (by decide) ⟨e.symm⟩

/-! ### 3. Odd-Prime Classification -/

section OddClassification

private lemma natCard_center_heisenberg (p : ℕ) [Fact p.Prime] :
    Nat.card ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) = p :=
  (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_heisenbergGroup_zmod).2.2.2

private lemma natCard_center_modular (p : ℕ) [Fact p.Prime] :
    Nat.card ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) = p := by
  rw [ModularMaximalCyclicGroup.natCard_center Fact.out 0, pow_one]

private lemma exists_pow_of_center_mulEquiv {p : ℕ} [Fact p.Prime] {H : Type*} [Group H]
    (hZ : Nat.card ↥(Subgroup.center H) = p)
    (α : ↥(Subgroup.center H) ≃* ↥(Subgroup.center H)) :
    ∃ c : ℕ, 0 < c ∧ c < p ∧ ∀ z : Subgroup.center H, (α z : H) = (z : H) ^ c := by
  have hp : p.Prime := Fact.out; have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : Finite ↥(Subgroup.center H) := Nat.finite_of_card_ne_zero (hZ ▸ hp.ne_zero)
  have _ : IsCyclic ↥(Subgroup.center H) := isCyclic_of_prime_card hZ
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := ↥(Subgroup.center H))
  have hord : orderOf g = p := by
    rw [← Nat.card_zpowers, (Subgroup.eq_top_iff' _).mpr hg, Subgroup.card_top, hZ]
  obtain ⟨k, hk⟩ := hg (α g); set c : ℕ := (k : ZMod p).val
  have hgc : g ^ c = α g := by
    rw [← hk, ← zpow_natCast, zpow_eq_zpow_iff_modEq, hord, ← ZMod.intCast_eq_intCast_iff,
      Int.cast_natCast, ZMod.natCast_zmod_val]
  have hc0 : 0 < c := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, pow_zero] at hgc; have hg1 := α.injective (hgc.symm.trans (map_one α).symm)
    have := hp.two_le; rw [hg1, orderOf_one] at hord; omega
  refine ⟨c, hc0, (k : ZMod p).val_lt, fun z ↦ ?_⟩; obtain ⟨m, rfl⟩ := hg z
  exact congrArg Subtype.val (show α (g ^ m) = (g ^ m) ^ c by
    rw [map_zpow, ← hgc, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast])

private lemma heisenberg_center_aut {p : ℕ} [Fact p.Prime] {c : ℕ} (hc0 : 0 < c) (hcp : c < p) :
    ∃ φ : TauCeti.HeisenbergGroup (ZMod p) ≃* TauCeti.HeisenbergGroup (ZMod p),
      ∀ z : Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)),
        (φ z.val : TauCeti.HeisenbergGroup (ZMod p)) = z.val ^ c := by
  have hc : (c : ZMod p) ≠ 0 := fun h ↦ by
    have hd := Nat.le_of_dvd hc0 ((ZMod.natCast_eq_zero_iff c p).mp h); omega
  refine ⟨{
    toFun := fun a ↦ ⟨(c : ZMod p) * a.x, a.y, (c : ZMod p) * a.z⟩
    invFun := fun a ↦ ⟨(c : ZMod p)⁻¹ * a.x, a.y, (c : ZMod p)⁻¹ * a.z⟩
    left_inv := fun a ↦ by ext <;> simp [← mul_assoc, inv_mul_cancel₀ hc]
    right_inv := fun a ↦ by ext <;> simp [← mul_assoc, mul_inv_cancel₀ hc]
    map_mul' := fun a b ↦ by ext <;> simp <;> ring }, fun z ↦ ?_⟩
  have hx : z.val.x = 0 := by
    simpa using (congrArg TauCeti.HeisenbergGroup.z
        (Subgroup.mem_center_iff.mp z.property ⟨0, 1, 0⟩)).symm
  have hy : z.val.y = 0 := by
    simpa using congrArg TauCeti.HeisenbergGroup.z (Subgroup.mem_center_iff.mp z.property ⟨1, 0, 0⟩)
  rw [TauCeti.HeisenbergGroup.pow_eq]; ext <;> simp [hx, hy, nsmul_eq_mul]

private lemma modular_center_aut {p : ℕ} [Fact p.Prime] {c : ℕ} (hc0 : 0 < c) (hcp : c < p) :
    ∃ φ : ModularMaximalCyclicGroup p 0 ≃* ModularMaximalCyclicGroup p 0,
      ∀ z : Subgroup.center (ModularMaximalCyclicGroup p 0),
        (φ z.val : ModularMaximalCyclicGroup p 0) = z.val ^ c := by
  have hp : p.Prime := Fact.out
  let u₀ := ModularMaximalCyclicGroup.genU p; let v₀ := ModularMaximalCyclicGroup.genV p
  have hu_sq : (u₀ ^ c) ^ (p ^ 2) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, ModularMaximalCyclicGroup.genU_pow_sq, one_pow]
  have hup : (u₀ ^ c) ^ p ≠ 1 := fun h ↦ by
    have hord : orderOf (u₀ ^ p) = p := orderOf_eq_prime
      (by rw [← pow_mul, ← sq, ModularMaximalCyclicGroup.genU_pow_sq])
      ModularMaximalCyclicGroup.genU_pow_prime_ne_one
    rw [← pow_mul, mul_comm c p, pow_mul] at h
    have hd := Nat.le_of_dvd hc0 (hord ▸ orderOf_dvd_of_pow_eq_one h); omega
  have hvu : v₀ * u₀ ^ c = (u₀ ^ c) ^ (p + 1) * v₀ := by
    have h1 : v₀ * u₀ * v₀⁻¹ = u₀ ^ (p + 1) := by
      rw [ModularMaximalCyclicGroup.genV_mul_genU, mul_inv_cancel_right]
    have hc1 : v₀ * u₀ ^ c * v₀⁻¹ = (u₀ ^ c) ^ (p + 1) := by
      rw [← conj_pow, h1, ← pow_mul, mul_comm, pow_mul]
    calc v₀ * u₀ ^ c = (v₀ * u₀ ^ c * v₀⁻¹) * v₀ := by group
      _ = (u₀ ^ c) ^ (p + 1) * v₀ := hc1 ▸ rfl
  let φ := ModularMaximalCyclicGroup.liftMulEquivZero p (u₀ ^ c) v₀ hu_sq hup
    (ModularMaximalCyclicGroup.genV_pow p) hvu (ModularMaximalCyclicGroup.nat_card p 0)
  have hZ_eq : Subgroup.center (ModularMaximalCyclicGroup p 0) = Subgroup.zpowers (u₀ ^ p) := by
    rw [ModularMaximalCyclicGroup.center_eq_zpowers hp 0]; congr 1
    dsimp only [u₀]; rw [ModularMaximalCyclicGroup.genU_def, ← map_pow]; congr 1
    exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
  refine ⟨φ, fun z ↦ ?_⟩
  obtain ⟨m, hm⟩ :=
      Subgroup.mem_zpowers_iff.mp (hZ_eq ▸ z.property : z.val ∈ Subgroup.zpowers (u₀ ^ p))
  rw [← hm, map_zpow, map_pow, ModularMaximalCyclicGroup.liftMulEquivZero_genU, ← pow_mul,
    mul_comm c p, pow_mul, ← zpow_natCast (u₀ ^ p) c, ← zpow_mul, mul_comm (c : ℤ) m, zpow_mul,
    zpow_natCast]

private lemma centralProduct_congr_right_heisenberg {p : ℕ} [Fact p.Prime]
    {K₁ K₂ H : Type*} [Group K₁] [Group K₂] [Group H]
    (e₁ : K₁ ≃* K₂) (e₂ : H ≃* TauCeti.HeisenbergGroup (ZMod p))
    (θ₁ : ↥(Subgroup.center K₁) ≃* ↥(Subgroup.center H))
    (θ₂ : ↥(Subgroup.center K₂) ≃* ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) :
    Nonempty (Group.CentralProduct (le_refl _) (le_refl _) θ₁ ≃*
      Group.CentralProduct (le_refl _) (le_refl _) θ₂) := by
  let α := (Group.centerEquivOfMulEquiv e₂).symm.trans
    (θ₁.symm.trans ((Group.centerEquivOfMulEquiv e₁).trans θ₂))
  obtain ⟨c, hc0, hcp, hα⟩ := exists_pow_of_center_mulEquiv (natCard_center_heisenberg p) α
  obtain ⟨φ, hφ⟩ := heisenberg_center_aut hc0 hcp
  refine ⟨Group.CentralProduct.congrCenter e₁ (e₂.trans φ) fun z ↦ ?_⟩
  have hz := (hφ (Group.centerEquivOfMulEquiv e₂ (θ₁ z))).trans
    (hα (Group.centerEquivOfMulEquiv e₂ (θ₁ z))).symm
  simpa [α] using hz

private lemma centralProduct_congr_left_modular {p : ℕ} [Fact p.Prime]
    {B : Type*} [Group B]
    (θ₁ θ₂ : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃* ↥(Subgroup.center B)) :
    Nonempty (Group.CentralProduct (le_refl _) (le_refl _) θ₁ ≃*
      Group.CentralProduct (le_refl _) (le_refl _) θ₂) := by
  let α := θ₁.trans θ₂.symm
  obtain ⟨c, hc0, hcp, hα⟩ := exists_pow_of_center_mulEquiv (natCard_center_modular p) α
  obtain ⟨φ, hφ⟩ := modular_center_aut hc0 hcp
  refine ⟨Group.CentralProduct.congrCenter φ (MulEquiv.refl B) fun z ↦ ?_⟩
  have hz : Group.centerEquivOfMulEquiv φ z = α z := by
    apply Subtype.ext
    simpa [Group.coe_centerEquivOfMulEquiv_apply] using (hφ z).trans (hα z).symm
  simpa [α] using (congrArg (fun w ↦ (θ₂ w : B)) hz).symm

private lemma mulEquiv_heisenberg_of_pow_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {H : Type*} [Group H] (hH_es : IsExtraspecialPGroup p H)
    (hH_card : Nat.card H = p ^ 3) (hpow : ∀ h : H, h ^ p = 1) :
    Nonempty (H ≃* TauCeti.HeisenbergGroup (ZMod p)) := by
  rcases nonempty_mulEquiv_heisenberg_or_modular_of_card_eq_prime_cube hp2 hH_card
      hH_es.not_isMulCommutative with h | h
  · exact h
  · obtain ⟨e⟩ := h
    have h1 : (e.symm (ModularMaximalCyclicGroup.genU p)) ^ p = 1 := hpow _
    rw [← map_pow] at h1
    exact absurd (e.symm.injective (h1.trans (map_one e.symm).symm))
      ModularMaximalCyclicGroup.genU_pow_prime_ne_one

private theorem odd_classify_centralPow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ {k : ℕ} (_ : 1 ≤ k) {G : Type u} [Group G] [Finite G],
      IsExtraspecialPGroup p G → Nat.card G = p ^ (2 * k + 1) →
      (Monoid.exponent G = p →
        Nonempty (G ≃* Group.centralPow (TauCeti.HeisenbergGroup (ZMod p)) p
          (natCard_center_heisenberg p) k)) ∧
      (Monoid.exponent G = p ^ 2 →
        (k = 1 ∧ Nonempty (G ≃* ModularMaximalCyclicGroup p 0)) ∨
        (∃ (m : ℕ) (hm : 1 ≤ m), k = m + 1 ∧
          Nonempty (G ≃* Group.CentralProduct (le_refl _) (le_refl _)
            (Group.centerMulEquivOfCardEqPrime (natCard_center_modular p)
              (Group.centralPow.natCard_center (TauCeti.HeisenbergGroup (ZMod p)) p
                (natCard_center_heisenberg p) hm))))) := by
  have hp : p.Prime := Fact.out
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      intro G _ _ hG hcard
      refine ⟨fun hexp ↦ ?_, fun hexp ↦ Or.inl ⟨rfl, ?_⟩⟩
      · obtain ⟨e⟩ := mulEquiv_heisenberg_of_pow_prime hp2 hG hcard
          (fun g ↦ hexp ▸ Monoid.pow_exponent_eq_one g)
        exact ⟨e.trans (Group.centralPow.oneMulEquiv _ p (natCard_center_heisenberg p)).symm⟩
      · rcases nonempty_mulEquiv_heisenberg_or_modular_of_card_eq_prime_cube hp2
            (by simpa using hcard) hG.not_isMulCommutative with h | h
        · obtain ⟨e⟩ := h; exfalso; have he := exponent_eq_of_mulEquiv e
          rw [hexp, TauCeti.HeisenbergGroup.exponent_zmod hp2] at he; nlinarith [hp.two_le]
        · exact h
  | succ m hm ih =>
      intro G _ _ hG hcard
      refine ⟨fun hexp ↦ ?_, fun hexp ↦ Or.inr ⟨m, hm, rfl, ?_⟩⟩
      · obtain ⟨x, y, hxy⟩ : ∃ x y : G, ⁅x, y⁆ ≠ 1 := by
          by_contra hall; push Not at hall
          exact hG.not_isMulCommutative ⟨⟨fun a b ↦
            commutatorElement_eq_one_iff_mul_comm.mp (hall a b)⟩⟩
        obtain ⟨_, _, _, _, hH_es, hH_card, hK_es, hK_card, θ, ⟨eG⟩⟩ :=
          commutator_closure_pair_splitting hG hm hcard hxy
        have hpowG (g : G) : g ^ p = 1 := hexp ▸ Monoid.pow_exponent_eq_one g
        obtain ⟨eH⟩ := mulEquiv_heisenberg_of_pow_prime hp2 hH_es hH_card
          (fun h ↦ Subtype.ext (hpowG h.val))
        have hK_exp : Monoid.exponent ↥(Subgroup.centralizer
            (Subgroup.closure ({x, y} : Set G) : Set G)) = p :=
          (hp.eq_one_or_self_of_dvd _ (Monoid.exponent_dvd_of_forall_pow_eq_one
            (fun a ↦ Subtype.ext (hpowG a.val)))).resolve_left fun h1 ↦
              hK_es.not_isMulCommutative ⟨⟨fun a b ↦ by
                rw [show a = 1 by rw [← pow_one a, ← h1, Monoid.pow_exponent_eq_one],
                  show b = 1 by rw [← pow_one b, ← h1, Monoid.pow_exponent_eq_one]]⟩⟩
        obtain ⟨eK⟩ := (ih hK_es hK_card).1 hK_exp
        let θ' := Group.centerMulEquivOfCardEqPrime
          (Group.centralPow.natCard_center _ p (natCard_center_heisenberg p) hm)
          (natCard_center_heisenberg p)
        obtain ⟨eProd⟩ := centralProduct_congr_right_heisenberg eK eH θ θ'
        exact ⟨eG.trans (eProd.trans
          (Group.centralPow.succMulEquiv _ p (natCard_center_heisenberg p) hm).symm)⟩
      · obtain ⟨K₀, hK₀_es, _, hK₀_exp, _⟩ :=
          (hG.exists_top_ohm_one_mulEquiv_prod_of_exponent_sq hp2 (by omega) hcard hexp).2
            (by omega)
        obtain ⟨x₀, y₀, hxy₀⟩ : ∃ x y : ↥K₀, ⁅x, y⁆ ≠ 1 := by
          by_contra hall; push Not at hall
          exact hK₀_es.not_isMulCommutative ⟨⟨fun a b ↦
            commutatorElement_eq_one_iff_mul_comm.mp (hall a b)⟩⟩
        have hxy : ⁅(x₀ : G), (y₀ : G)⁆ ≠ 1 := fun h ↦ hxy₀ (Subtype.ext h)
        obtain ⟨_, _, _, _, hH_es, hH_card, hK_es, hK_card, θ, ⟨eG⟩⟩ :=
          commutator_closure_pair_splitting hG hm hcard hxy
        have hH_pow : ∀ h : ↥(Subgroup.closure ({(x₀ : G), (y₀ : G)} : Set G)), h ^ p = 1 := by
          have hle : Subgroup.closure ({(x₀ : G), (y₀ : G)} : Set G) ≤ (⊤ : Subgroup G).ohm p 1 :=
            (Subgroup.closure_le _).2 (by
              rintro w (rfl | rfl) <;> refine (hG.mem_top_ohm_one_iff_of_odd hp2).mpr ?_
              · exact congrArg Subtype.val (hK₀_exp ▸ Monoid.pow_exponent_eq_one x₀)
              · exact congrArg Subtype.val (hK₀_exp ▸ Monoid.pow_exponent_eq_one y₀))
          exact fun h ↦ Subtype.ext ((hG.mem_top_ohm_one_iff_of_odd hp2).mp (hle h.property))
        obtain ⟨eH⟩ := mulEquiv_heisenberg_of_pow_prime hp2 hH_es hH_card hH_pow
        have hK_exp : Monoid.exponent ↥(Subgroup.centralizer
            (Subgroup.closure ({(x₀ : G), (y₀ : G)} : Set G) : Set G)) = p ^ 2 := by
          rcases hK_es.exponent_eq_prime_or_sq_of_odd hp2 with ⟨hKp, _⟩ | ⟨hKsq, _⟩
          · exfalso
            have hall : ∀ g : G, g ^ p = 1 := fun g ↦ eG.injective <| by
              obtain ⟨⟨a, b⟩, hab⟩ := Group.CentralProduct.mkHom_surjective _ _ θ (eG g)
              have hap : a ^ p = 1 := hKp ▸ Monoid.pow_exponent_eq_one a
              have hbp : b ^ p = 1 := hH_pow b
              rw [map_pow, map_one, ← hab, ← map_pow, show (a, b) ^ p = 1 from Prod.ext hap hbp,
                map_one]
            have hd := Nat.le_of_dvd hp.pos
              (hexp ▸ Monoid.exponent_dvd_of_forall_pow_eq_one hall)
            nlinarith [hp.two_le]
          · exact hKsq
        rcases (ih hK_es hK_card).2 hK_exp with ⟨rfl, ⟨eK⟩⟩ | ⟨r, hr1, hr_eq, ⟨eK⟩⟩
        · let θ₁ := Group.centerMulEquivOfCardEqPrime
            (natCard_center_modular p) (natCard_center_heisenberg p)
          let θ₂ := Group.centerMulEquivOfCardEqPrime (natCard_center_modular p)
            (Group.centralPow.natCard_center _ p (natCard_center_heisenberg p) (le_refl 1))
          obtain ⟨eProd⟩ := centralProduct_congr_right_heisenberg eK eH θ θ₁
          let e₁ := (Group.centralPow.oneMulEquiv _ p (natCard_center_heisenberg p)).symm
          let θ₁' := θ₁.trans (Group.centerEquivOfMulEquiv e₁)
          obtain ⟨eL⟩ := centralProduct_congr_left_modular θ₁' θ₂
          have eS : Group.CentralProduct (le_refl _) (le_refl _) θ₁ ≃*
              Group.CentralProduct (le_refl _) (le_refl _) θ₁' :=
            Group.CentralProduct.congrCenter (MulEquiv.refl (ModularMaximalCyclicGroup p 0))
              e₁ fun z ↦ by
                have hz_id :
                    Group.centerEquivOfMulEquiv (MulEquiv.refl (ModularMaximalCyclicGroup p 0)) z =
                      z :=
                  Subtype.ext (by simp)
                simp [θ₁', hz_id]
          exact ⟨eG.trans (eProd.trans (eS.trans eL))⟩
        · subst hr_eq
          let θ₁₂ := Group.centerMulEquivOfCardEqPrime (natCard_center_modular p)
            (Group.centralPow.natCard_center _ p (natCard_center_heisenberg p) hr1)
          let θ₂₃ := Group.centerMulEquivOfCardEqPrime
            (Group.centralPow.natCard_center _ p (natCard_center_heisenberg p) hr1)
            (natCard_center_heisenberg p)
          let θL := (Group.CentralProduct.centerInlEquiv θ₁₂).symm.trans (θ₁₂.trans θ₂₃)
          let θR := θ₁₂.trans (Group.CentralProduct.centerInlEquiv θ₂₃)
          obtain ⟨eProd⟩ := centralProduct_congr_right_heisenberg eK eH θ θL
          let eSucc := (Group.centralPow.succMulEquiv _ p (natCard_center_heisenberg p) hr1).symm
          let θR' := θR.trans (Group.centerEquivOfMulEquiv eSucc)
          let θtgt := Group.centerMulEquivOfCardEqPrime (natCard_center_modular p)
            (Group.centralPow.natCard_center _ p (natCard_center_heisenberg p)
              (by omega : 1 ≤ r + 1))
          obtain ⟨eL⟩ := centralProduct_congr_left_modular θR' θtgt
          have eA := Group.CentralProduct.assoc θ₁₂ θ₂₃ θL θR (fun z ↦ by simp [θL]) (fun _ ↦ rfl)
          have eS : Group.CentralProduct (le_refl _) (le_refl _) θR ≃*
              Group.CentralProduct (le_refl _) (le_refl _) θR' :=
            Group.CentralProduct.congrCenter (MulEquiv.refl (ModularMaximalCyclicGroup p 0))
              eSucc fun z ↦ by
                have hz_id :
                    Group.centerEquivOfMulEquiv (MulEquiv.refl (ModularMaximalCyclicGroup p 0)) z =
                      z :=
                  Subtype.ext (by simp)
                simp [θR', hz_id]
          exact ⟨eG.trans (eProd.trans (eA.trans (eS.trans eL)))⟩

end OddClassification

/-- **Odd-prime plus-type classification**: every finite extraspecial $p$-group $G$ ($p$ odd) of
order $p^{2k+1}$ ($k \ge 1$) and exponent $p$ is isomorphic to `Group.ExtraspecialPlus p (k - 1)`.
-/
theorem nonempty_mulEquiv_odd_plus {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [Group G] [Finite G] (hG : IsExtraspecialPGroup p G)
    {k : ℕ} (hk : 1 ≤ k) (hcard : Nat.card G = p ^ (2 * k + 1))
    (hexp : Monoid.exponent G = p) : Nonempty (G ≃* Group.ExtraspecialPlus p (k - 1)) := by
  obtain ⟨eG⟩ := (odd_classify_centralPow hp2 hk hG hcard).1 hexp
  have hcardE : Nat.card (Group.ExtraspecialPlus p (k - 1)) = p ^ (2 * k + 1) := by
    rw [Group.ExtraspecialPlus.natCard]; congr 1; omega
  obtain ⟨eE⟩ := (odd_classify_centralPow hp2 hk (Group.ExtraspecialPlus.isExtraspecialPGroup _)
    hcardE).1 (Group.ExtraspecialPlus.exponent hp2 _)
  exact ⟨eG.trans eE.symm⟩

/-- **Odd-prime minus-type classification**: every finite extraspecial $p$-group $G$ ($p$ odd) of
order $p^{2k+1}$ ($k \ge 1$) and exponent $p^2$ is isomorphic to
`Group.ExtraspecialMinus p (k - 1)`. -/
theorem nonempty_mulEquiv_odd_minus {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [Group G] [Finite G] (hG : IsExtraspecialPGroup p G)
    {k : ℕ} (hk : 1 ≤ k) (hcard : Nat.card G = p ^ (2 * k + 1))
    (hexp : Monoid.exponent G = p ^ 2) : Nonempty (G ≃* Group.ExtraspecialMinus p (k - 1)) := by
  have hcardE : Nat.card (Group.ExtraspecialMinus p (k - 1)) = p ^ (2 * k + 1) := by
    rw [Group.ExtraspecialMinus.natCard]; congr 1; omega
  have hE := (odd_classify_centralPow hp2 hk (Group.ExtraspecialMinus.isExtraspecialPGroup _)
    hcardE).2 (Group.ExtraspecialMinus.exponent hp2 _)
  rcases (odd_classify_centralPow hp2 hk hG hcard).2 hexp with
    ⟨rfl, ⟨eG⟩⟩ | ⟨m, _, hm_eq, ⟨eG⟩⟩
  · rcases hE with ⟨_, ⟨eE⟩⟩ | ⟨_, _, hm, _⟩ <;> [exact ⟨eG.trans eE.symm⟩; omega]
  · rcases hE with ⟨_, _⟩ | ⟨m', _, hm', ⟨eE⟩⟩
    · omega
    · have : m' = m := by omega
      subst this; exact ⟨eG.trans eE.symm⟩

/-- **Complete classification of odd extraspecial $p$-groups**: every finite extraspecial $p$-group
$G$ ($p$ odd) of order $p^{2k+1}$ ($k \ge 1$) is isomorphic either to
`Group.ExtraspecialPlus p (k - 1)` or to `Group.ExtraspecialMinus p (k - 1)`. -/
theorem nonempty_mulEquiv_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [Group G] [Finite G] (hG : IsExtraspecialPGroup p G)
    {k : ℕ} (hk : 1 ≤ k) (hcard : Nat.card G = p ^ (2 * k + 1)) :
    Nonempty (G ≃* Group.ExtraspecialPlus p (k - 1)) ∨
      Nonempty (G ≃* Group.ExtraspecialMinus p (k - 1)) := by
  rcases hG.exponent_eq_prime_or_sq_of_odd hp2 with ⟨hexp, _⟩ | ⟨hexp, _⟩
  · exact Or.inl (nonempty_mulEquiv_odd_plus hp2 hG hk hcard hexp)
  · exact Or.inr (nonempty_mulEquiv_odd_minus hp2 hG hk hcard hexp)

/-- For every odd prime $p$ and $n \in \mathbb{N}$, `Group.ExtraspecialPlus p n` and
`Group.ExtraspecialMinus p n` are not isomorphic. -/
theorem not_nonempty_mulEquiv_plus_minus_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    ¬ Nonempty (Group.ExtraspecialPlus p n ≃* Group.ExtraspecialMinus p n) := by
  rintro ⟨e⟩
  have hp : p.Prime := Fact.out
  have he := exponent_eq_of_mulEquiv e
  rw [Group.ExtraspecialPlus.exponent hp2 n, Group.ExtraspecialMinus.exponent hp2 n] at he
  nlinarith [hp.two_le]

end IsExtraspecialPGroup

/-! ### 4. Two-Torsion Counts and $p = 2$ Classification -/

section TwoClassification

private lemma natCard_symplecticCocycle_eq (n : ℕ) :
    Nat.card { v : Fin n → ZMod 2 × ZMod 2 // symplecticCocycle 2 n v v = 0 } * 2 =
      4 ^ n + 2 ^ n ∧
    Nat.card { v : Fin n → ZMod 2 × ZMod 2 // symplecticCocycle 2 n v v = 1 } * 2 =
      4 ^ n - 2 ^ n := by
  induction n with
  | zero =>
      have h0 : Nat.card { v : Fin 0 → ZMod 2 × ZMod 2 // symplecticCocycle 2 0 v v = 0 } = 1 := by
        have _ : Unique { v : Fin 0 → ZMod 2 × ZMod 2 // symplecticCocycle 2 0 v v = 0 } :=
          ⟨⟨⟨0, by simp [symplecticCocycle_def]⟩⟩,
            fun v ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
        exact Nat.card_unique
      have h1 : Nat.card { v : Fin 0 → ZMod 2 × ZMod 2 // symplecticCocycle 2 0 v v = 1 } = 0 := by
        have _ : IsEmpty { v : Fin 0 → ZMod 2 × ZMod 2 // symplecticCocycle 2 0 v v = 1 } :=
          ⟨fun ⟨v, hv⟩ ↦ by
            have hz : symplecticCocycle 2 0 v v = 0 := by simp [symplecticCocycle_def]
            rw [hz] at hv; exact absurd hv (by decide)⟩
        exact Nat.card_of_isEmpty
      rw [h0, h1]; decide
  | succ m ih =>
      let A0 := { w : Fin m → ZMod 2 × ZMod 2 // symplecticCocycle 2 m w w = 0 }
      let A1 := { w : Fin m → ZMod 2 × ZMod 2 // symplecticCocycle 2 m w w = 1 }
      let P0 := { p : ZMod 2 × ZMod 2 // p.1 * p.2 = 0 }
      let P1 := { p : ZMod 2 × ZMod 2 // p.1 * p.2 = 1 }
      have hP0 : Nat.card P0 = 3 := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
      have hP1 : Nat.card P1 = 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
      have hsplit (v : Fin (m + 1) → ZMod 2 × ZMod 2) :
          symplecticCocycle 2 (m + 1) v v =
            (v 0).1 * (v 0).2 + symplecticCocycle 2 m (Fin.tail v) (Fin.tail v) := by
        rw [symplecticCocycle_def, Fin.sum_univ_succ]; rfl
      have h0_eq :
          Nat.card { v : Fin (m + 1) → ZMod 2 × ZMod 2 // symplecticCocycle 2 (m + 1) v v = 0 } =
            Nat.card (P0 × A0 ⊕ P1 × A1) := by
        refine Nat.card_congr
          { toFun := fun ⟨v, hv⟩ ↦ by
              have hs := hsplit v; rw [hv] at hs
              by_cases hp : (v 0).1 * (v 0).2 = 0
              · refine Sum.inl (⟨v 0, hp⟩, ⟨Fin.tail v, ?_⟩)
                have hs' : 0 = 0 + symplecticCocycle 2 m (Fin.tail v) (Fin.tail v) := hp ▸ hs
                simpa using hs'.symm
              · have hp1 : (v 0).1 * (v 0).2 = 1 :=
                  (zmod_two_eq_zero_or_one _).resolve_left hp
                refine Sum.inr (⟨v 0, hp1⟩, ⟨Fin.tail v, ?_⟩)
                have hs' : 0 = 1 + symplecticCocycle 2 m (Fin.tail v) (Fin.tail v) := hp1 ▸ hs
                rcases zmod_two_eq_zero_or_one (symplecticCocycle 2 m (Fin.tail v) (Fin.tail v))
                  with hw | hw
                · rw [hw] at hs'; exact absurd hs' (by decide)
                · exact hw
            invFun := fun
              | Sum.inl (p, w) => ⟨Fin.cons p.val w.val, by
                  rw [hsplit, Fin.cons_zero, Fin.tail_cons, p.property, w.property, add_zero]⟩
              | Sum.inr (p, w) => ⟨Fin.cons p.val w.val, by
                  rw [hsplit, Fin.cons_zero, Fin.tail_cons, p.property, w.property]; decide⟩
            left_inv := fun ⟨v, _⟩ ↦ by
              dsimp only
              split_ifs <;> exact Subtype.ext (Fin.cons_self_tail v)
            right_inv := fun
              | Sum.inl (p, w) => by
                  dsimp only
                  split_ifs with h
                  · exact congrArg Sum.inl (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
                  · exfalso; apply h
                    change (Fin.cons (α := fun _ ↦ ZMod 2 × ZMod 2) p.val w.val 0).1 *
                      (Fin.cons (α := fun _ ↦ ZMod 2 × ZMod 2) p.val w.val 0).2 = 0
                    rw [Fin.cons_zero]; exact p.property
              | Sum.inr (p, w) => by
                  dsimp only
                  split_ifs with h
                  · exfalso
                    have h' : (Fin.cons (α := fun _ ↦ ZMod 2 × ZMod 2) p.val w.val 0).1 *
                        (Fin.cons (α := fun _ ↦ ZMod 2 × ZMod 2) p.val w.val 0).2 = 0 := h
                    rw [Fin.cons_zero, p.property] at h'
                    exact absurd h' (by decide)
                  · exact congrArg Sum.inr (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)) }
      have h1_eq :
          Nat.card { v : Fin (m + 1) → ZMod 2 × ZMod 2 // symplecticCocycle 2 (m + 1) v v = 1 } =
            Nat.card (P0 × A1 ⊕ P1 × A0) := by
        refine Nat.card_congr
          { toFun := fun ⟨v, hv⟩ ↦ by
              have hs := hsplit v; rw [hv] at hs
              by_cases hp : (v 0).1 * (v 0).2 = 0
              · refine Sum.inl (⟨v 0, hp⟩, ⟨Fin.tail v, ?_⟩)
                have hs' : 1 = 0 + symplecticCocycle 2 m (Fin.tail v) (Fin.tail v) := hp ▸ hs
                simpa using hs'.symm
              · have hp1 : (v 0).1 * (v 0).2 = 1 :=
                  (zmod_two_eq_zero_or_one _).resolve_left hp
                refine Sum.inr (⟨v 0, hp1⟩, ⟨Fin.tail v, ?_⟩)
                have hs' : 1 = 1 + symplecticCocycle 2 m (Fin.tail v) (Fin.tail v) := hp1 ▸ hs
                rcases zmod_two_eq_zero_or_one (symplecticCocycle 2 m (Fin.tail v) (Fin.tail v))
                  with hw | hw
                · exact hw
                · rw [hw] at hs'; exact absurd hs' (by decide)
            invFun := fun
              | Sum.inl (p, w) => ⟨Fin.cons p.val w.val, by
                  rw [hsplit, Fin.cons_zero, Fin.tail_cons, p.property, w.property, zero_add]⟩
              | Sum.inr (p, w) => ⟨Fin.cons p.val w.val, by
                  rw [hsplit, Fin.cons_zero, Fin.tail_cons, p.property, w.property, add_zero]⟩
            left_inv := fun ⟨v, _⟩ ↦ by
              dsimp only
              split_ifs <;> exact Subtype.ext (Fin.cons_self_tail v)
            right_inv := fun
              | Sum.inl (p, w) => by
                  dsimp only
                  split_ifs with h
                  · exact congrArg Sum.inl (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))
                  · exfalso; apply h
                    change (Fin.cons (α := fun _ ↦ ZMod 2 × ZMod 2) p.val w.val 0).1 *
                      (Fin.cons (α := fun _ ↦ ZMod 2 × ZMod 2) p.val w.val 0).2 = 0
                    rw [Fin.cons_zero]; exact p.property
              | Sum.inr (p, w) => by
                  dsimp only
                  split_ifs with h
                  · exfalso
                    have h' : (Fin.cons (α := fun _ ↦ ZMod 2 × ZMod 2) p.val w.val 0).1 *
                        (Fin.cons (α := fun _ ↦ ZMod 2 × ZMod 2) p.val w.val 0).2 = 0 := h
                    rw [Fin.cons_zero, p.property] at h'
                    exact absurd h' (by decide)
                  · exact congrArg Sum.inr (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)) }
      rw [h0_eq, h1_eq, Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod,
        Nat.card_prod, hP0, hP1]
      have hm_le : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by omega) m
      have hm1_le : 2 ^ (m + 1) ≤ 4 ^ (m + 1) := Nat.pow_le_pow_left (by omega) (m + 1)
      have ha : (3 * Nat.card A0 + 1 * Nat.card A1) * 2 = 4 ^ (m + 1) + 2 ^ (m + 1) := by
        have hcalc : (3 * Nat.card A0 + 1 * Nat.card A1) * 2 =
            3 * (Nat.card A0 * 2) + (Nat.card A1 * 2) := by ring
        rw [hcalc, ih.1, ih.2]
        zify [hm_le]; ring
      have hb : (3 * Nat.card A1 + 1 * Nat.card A0) * 2 = 4 ^ (m + 1) - 2 ^ (m + 1) := by
        have hcalc : (3 * Nat.card A1 + 1 * Nat.card A0) * 2 =
            3 * (Nat.card A1 * 2) + (Nat.card A0 * 2) := by ring
        rw [hcalc, ih.1, ih.2]
        zify [hm_le, hm1_le]; ring
      exact ⟨ha, hb⟩

/-- For every $n \in \mathbb{N}$, `ExtraspecialPlus 2 n` has exactly $4^n + 2^n$ elements satisfying
$g^2 = 1$. -/
theorem ExtraspecialPlus.natCard_sq_eq_one_two (n : ℕ) :
    Nat.card { g : ExtraspecialPlus 2 n // g ^ 2 = 1 } = 4 ^ n + 2 ^ n := by
  let e : { g : ExtraspecialPlus 2 n // g ^ 2 = 1 } ≃
      { v : Fin n → ZMod 2 × ZMod 2 // symplecticCocycle 2 n v v = 0 } × ZMod 2 :=
    { toFun := fun ⟨g, hg⟩ ↦ (⟨g.vec, by
        simpa [ExtraspecialPlus.sq_eq_two] using congrArg ExtraspecialPlus.z hg⟩, g.z)
      invFun := fun (v, z) ↦ ⟨⟨v.val, z⟩, by
        rw [ExtraspecialPlus.sq_eq_two]; exact ExtraspecialPlus.ext rfl v.property⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (ExtraspecialPlus.ext rfl rfl)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]
  exact (natCard_symplecticCocycle_eq n).1

/-- For every $n \ge 1$, `ExtraspecialMinusTwo n` has exactly $4^n - 2^n$ elements satisfying
$g^2 = 1$. -/
theorem ExtraspecialMinusTwo.natCard_sq_eq_one {n : ℕ} (hn : 1 ≤ n) :
    Nat.card { g : ExtraspecialMinusTwo n // g ^ 2 = 1 } = 4 ^ n - 2 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let q : ZMod 2 × ZMod 2 → ZMod 2 := fun p ↦ p.1 * p.2 + p.1 * p.1 + p.2 * p.2
  let Q0 := { p : ZMod 2 × ZMod 2 // q p = 0 }
  let Q1 := { p : ZMod 2 × ZMod 2 // q p = 1 }
  let A0 := { w : Fin m → ZMod 2 × ZMod 2 // symplecticCocycle 2 m w w = 0 }
  let A1 := { w : Fin m → ZMod 2 × ZMod 2 // symplecticCocycle 2 m w w = 1 }
  have hQ0 : Nat.card Q0 = 1 := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
  have hQ1 : Nat.card Q1 = 3 := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
  have hsplit (v : Fin (m + 1) → ZMod 2 × ZMod 2) :
      minusTwoCocycle (m + 1) v v =
        q (v 0) + symplecticCocycle 2 m (Fin.tail v) (Fin.tail v) := by
    rw [minusTwoCocycle_def, symplecticCocycle_def, Fin.sum_univ_succ]
    split_ifs with h
    · change (v 0).1 * (v 0).2 + (∑ i : Fin m, (v i.succ).1 * (v i.succ).2) +
        ((v 0).1 * (v 0).1 + (v 0).2 * (v 0).2) =
        q (v 0) + ∑ i : Fin m, (Fin.tail v i).1 * (Fin.tail v i).2
      dsimp only [q, Fin.tail]; ring
    · exact absurd (Nat.succ_pos m) h
  let e : { g : ExtraspecialMinusTwo (m + 1) // g ^ 2 = 1 } ≃ (Q0 × A0 ⊕ Q1 × A1) × ZMod 2 :=
    { toFun := fun ⟨g, hg⟩ ↦ (by
        have hs := hsplit g.vec
        have hz : minusTwoCocycle (m + 1) g.vec g.vec = 0 := by
          simpa [ExtraspecialMinusTwo.sq_eq] using congrArg ExtraspecialMinusTwo.z hg
        rw [hz] at hs
        by_cases hq : q (g.vec 0) = 0
        · refine Sum.inl (⟨g.vec 0, hq⟩, ⟨Fin.tail g.vec, ?_⟩)
          have hs' : 0 = 0 + symplecticCocycle 2 m (Fin.tail g.vec) (Fin.tail g.vec) := hq ▸ hs
          simpa using hs'.symm
        · have hq1 : q (g.vec 0) = 1 := (zmod_two_eq_zero_or_one _).resolve_left hq
          refine Sum.inr (⟨g.vec 0, hq1⟩, ⟨Fin.tail g.vec, ?_⟩)
          have hs' : 0 = 1 + symplecticCocycle 2 m (Fin.tail g.vec) (Fin.tail g.vec) := hq1 ▸ hs
          rcases zmod_two_eq_zero_or_one (symplecticCocycle 2 m (Fin.tail g.vec) (Fin.tail g.vec))
            with hw | hw
          · rw [hw] at hs'; exact absurd hs' (by decide)
          · exact hw, g.z)
      invFun := fun (s, z) ↦ match s with
        | Sum.inl (p, w) => ⟨⟨Fin.cons p.val w.val, z⟩, by
            rw [ExtraspecialMinusTwo.sq_eq]; refine ExtraspecialMinusTwo.ext rfl ?_
            dsimp only
            rw [ExtraspecialMinusTwo.one_z, hsplit, Fin.cons_zero, Fin.tail_cons, p.property,
                w.property,
              add_zero]⟩
        | Sum.inr (p, w) => ⟨⟨Fin.cons p.val w.val, z⟩, by
            rw [ExtraspecialMinusTwo.sq_eq]; refine ExtraspecialMinusTwo.ext rfl ?_
            dsimp only
            rw [ExtraspecialMinusTwo.one_z, hsplit, Fin.cons_zero, Fin.tail_cons, p.property,
                w.property]
            decide⟩
      left_inv := fun ⟨g, _⟩ ↦ by
        dsimp only
        split_ifs <;> exact Subtype.ext (ExtraspecialMinusTwo.ext (Fin.cons_self_tail g.vec) rfl)
      right_inv := fun (s, z) ↦ match s with
        | Sum.inl (p, w) => by
            dsimp only
            split_ifs with h
            · exact Prod.ext (congrArg Sum.inl (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))) rfl
            · exfalso; apply h
              change q (Fin.cons (α := fun _ ↦ ZMod 2 × ZMod 2) p.val w.val 0) = 0
              rw [Fin.cons_zero]; exact p.property
        | Sum.inr (p, w) => by
            dsimp only
            split_ifs with h
            · exfalso
              have h' : q (Fin.cons (α := fun _ ↦ ZMod 2 × ZMod 2) p.val w.val 0) = 0 := h
              rw [Fin.cons_zero, p.property] at h'
              exact absurd h' (by decide)
            · exact Prod.ext (congrArg Sum.inr (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)))
                rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
    hQ0, hQ1]
  have ih := natCard_symplecticCocycle_eq m
  have hm_le : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by omega) m
  have hm1_le : 2 ^ (m + 1) ≤ 4 ^ (m + 1) := Nat.pow_le_pow_left (by omega) (m + 1)
  have hcalc : (1 * Nat.card A0 + 3 * Nat.card A1) * 2 =
      (Nat.card A0 * 2) + 3 * (Nat.card A1 * 2) := by ring
  rw [hcalc, ih.1, ih.2]
  zify [hm_le, hm1_le]; ring

private lemma natCard_center_extraspecialPlus_two (n : ℕ) :
    Nat.card ↥(Subgroup.center (ExtraspecialPlus 2 n)) = 2 := by
  have h : ↥(Subgroup.center (ExtraspecialPlus 2 n)) ≃ ZMod 2 :=
    { toFun := fun z ↦ z.val.z
      invFun := fun c ↦ ⟨⟨0, c⟩, (ExtraspecialPlus.mem_center_iff _).mpr rfl⟩
      left_inv := fun z ↦ Subtype.ext
        (ExtraspecialPlus.ext ((ExtraspecialPlus.mem_center_iff z.val).mp z.property).symm rfl)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr h, Nat.card_zmod]

private lemma natCard_center_extraspecialMinusTwo (n : ℕ) :
    Nat.card ↥(Subgroup.center (ExtraspecialMinusTwo n)) = 2 := by
  have h : ↥(Subgroup.center (ExtraspecialMinusTwo n)) ≃ ZMod 2 :=
    { toFun := fun z ↦ z.val.z
      invFun := fun c ↦ ⟨⟨0, c⟩, (ExtraspecialMinusTwo.mem_center_iff _).mpr rfl⟩
      left_inv := fun z ↦ Subtype.ext
        (ExtraspecialMinusTwo.ext
            ((ExtraspecialMinusTwo.mem_center_iff z.val).mp z.property).symm rfl)
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr h, Nat.card_zmod]

private lemma natCard_center_dihedralFour :
    Nat.card ↥(Subgroup.center (DihedralGroup 4)) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_dihedralGroup_four).2.2.2

private lemma natCard_center_quaternionTwo :
    Nat.card ↥(Subgroup.center (QuaternionGroup 2)) = 2 :=
  QuaternionGroup.natCard_center (n := 2) (le_refl 2)

private lemma not_nonempty_mulEquiv_quaternionTwo_of_noncentral_sq_one
    {H : Type*} [Group H] {x y : H} (hx2 : x ^ 2 = 1) (hcomm : ¬ Commute x y) :
    ¬ Nonempty (H ≃* QuaternionGroup 2) := by
  rintro ⟨e⟩
  have hq : ∀ q w : QuaternionGroup 2, q ^ 2 = 1 → q * w = w * q := by decide
  have h1 : (e x) ^ 2 = 1 := by rw [← map_pow, hx2, map_one]
  exact hcomm <| by
    have := hq (e x) (e y) h1
    rw [← map_mul, ← map_mul] at this
    exact e.injective this

private lemma quaternionTwo_centralProduct_quaternionTwo_mulEquiv_extraspecialPlus_two :
    Nonempty (Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
      (le_refl (Subgroup.center (QuaternionGroup 2)))
      (MulEquiv.refl (↥(Subgroup.center (QuaternionGroup 2)))) ≃* ExtraspecialPlus 2 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P := Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
    (le_refl (Subgroup.center (QuaternionGroup 2)))
    (MulEquiv.refl (↥(Subgroup.center (QuaternionGroup 2))))
  have hP_es : IsExtraspecialPGroup 2 P := Group.CentralProduct.isExtraspecialPGroup
    isExtraspecialPGroup_two_quaternionGroup_two isExtraspecialPGroup_two_quaternionGroup_two _
  have hP_card : Nat.card P = 2 ^ (2 * (1 + 1) + 1) := by
    have hmul := Group.CentralProduct.natCard_mul_prime_of_isExtraspecialPGroup
      isExtraspecialPGroup_two_quaternionGroup_two
      (MulEquiv.refl (↥(Subgroup.center (QuaternionGroup 2))))
    have hQ : Nat.card (QuaternionGroup 2) = 8 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    rw [hQ] at hmul
    exact Nat.mul_right_cancel (by omega : 0 < 2) (hmul.trans (by decide))
  let π := Group.CentralProduct.mkHom (le_refl (Subgroup.center (QuaternionGroup 2)))
    (le_refl (Subgroup.center (QuaternionGroup 2)))
    (MulEquiv.refl (↥(Subgroup.center (QuaternionGroup 2))))
  let ι₁ := Group.CentralProduct.inl (le_refl (Subgroup.center (QuaternionGroup 2)))
    (le_refl (Subgroup.center (QuaternionGroup 2)))
    (MulEquiv.refl (↥(Subgroup.center (QuaternionGroup 2))))
  let ι₂ := Group.CentralProduct.inr (le_refl (Subgroup.center (QuaternionGroup 2)))
    (le_refl (Subgroup.center (QuaternionGroup 2)))
    (MulEquiv.refl (↥(Subgroup.center (QuaternionGroup 2))))
  let a : QuaternionGroup 2 := .a 1
  let b : QuaternionGroup 2 := .xa 0
  let z : QuaternionGroup 2 := .a 2
  have hzZ : z ∈ Subgroup.center (QuaternionGroup 2) := by
    rw [QuaternionGroup.center_eq_zpowers_a (n := 2) (le_refl 2)]; exact Subgroup.mem_zpowers z
  have hz_eq : ι₁ z = ι₂ z :=
    Group.CentralProduct.inl_coe_eq_inr_theta _ _ _ ⟨z, hzZ⟩
  have hzz : ι₁ z * ι₂ z = 1 := by
    rw [← hz_eq, ← map_mul, show z * z = 1 from by decide, map_one]
  have hsplit_zz : π (z, z) = ι₁ z * ι₂ z := by
    rw [Group.CentralProduct.inl_apply, Group.CentralProduct.inr_apply, ← map_mul]; simp [π]
  let x : P := π (a, a)
  let y : P := π (b, a)
  have hx2 : x ^ 2 = 1 := by
    change (π (a, a)) ^ 2 = 1
    rw [← map_pow, show (a, a) ^ 2 = (z, z) from by decide, hsplit_zz, hzz]
  have hy2 : y ^ 2 = 1 := by
    change (π (b, a)) ^ 2 = 1
    rw [← map_pow, show (b, a) ^ 2 = (z, z) from by decide, hsplit_zz, hzz]
  have hxy_comm : ⁅x, y⁆ = ι₁ z := by
    change ⁅π (a, a), π (b, a)⁆ = ι₁ z
    rw [← map_commutatorElement,
      show ⁅(a, a), (b, a)⁆ = (z, (1 : QuaternionGroup 2)) from by decide,
      ← Group.CentralProduct.inl_apply]
  have hxy : ⁅x, y⁆ ≠ 1 := by
    rw [hxy_comm]; intro h
    exact absurd (Group.CentralProduct.inl_injective _ _ _ (h.trans (map_one ι₁).symm)) (by decide)
  let H : Subgroup P := Subgroup.closure {x, y}
  let K : Subgroup P := Subgroup.centralizer (H : Set P)
  have hsplit_res : H.IsInternalCentralProduct K ∧ H ⊓ K = Subgroup.center P ∧
      Subgroup.center P ≤ H ∧ Subgroup.center P ≤ K ∧
      IsExtraspecialPGroup 2 ↥H ∧ Nat.card ↥H = 2 ^ 3 ∧
      IsExtraspecialPGroup 2 ↥K ∧ Nat.card ↥K = 2 ^ (2 * 1 + 1) ∧
      ∃ θ : ↥(Subgroup.center ↥K) ≃* ↥(Subgroup.center ↥H),
        Nonempty (P ≃* Group.CentralProduct (le_refl (Subgroup.center ↥K))
          (le_refl (Subgroup.center ↥H)) θ) :=
    commutator_closure_pair_splitting hP_es (k := 1) (le_refl 1) hP_card hxy
  obtain ⟨_, _, _, _, _, hH_card, _, hK_card, θ, ⟨eP⟩⟩ := hsplit_res
  have hxH : x ∈ H := Subgroup.subset_closure (by simp)
  have hyH : y ∈ H := Subgroup.subset_closure (by simp)
  have hH_not_Q : ¬ Nonempty (↥H ≃* QuaternionGroup 2) :=
    not_nonempty_mulEquiv_quaternionTwo_of_noncentral_sq_one
      (Subtype.ext hx2 : (⟨x, hxH⟩ : H) ^ 2 = 1)
      (fun h : Commute (⟨x, hxH⟩ : H) ⟨y, hyH⟩ ↦
        hxy (congrArg Subtype.val (commutatorElement_eq_one_iff_mul_comm.mpr h)))
  obtain ⟨eH⟩ := (IsExtraspecialPGroup.nonempty_mulEquiv_dihedralFour_or_quaternionTwo
    (by simpa using hH_card) (fun h ↦ hxy (congrArg Subtype.val
      (commutatorElement_eq_one_iff_mul_comm.mpr
        (@mul_comm' _ _ h ⟨x, hxH⟩ ⟨y, hyH⟩))))).resolve_right
    hH_not_Q
  let u : P := π (a * b, b)
  let w : P := π (1, a)
  have hcomm_ux : Commute u x := commutatorElement_eq_one_iff_mul_comm.mp <| by
    change ⁅π (a * b, b), π (a, a)⁆ = 1
    rw [← map_commutatorElement, show ⁅(a * b, b), (a, a)⁆ = (z, z) from by decide,
      hsplit_zz, hzz]
  have hcomm_uy : Commute u y := commutatorElement_eq_one_iff_mul_comm.mp <| by
    change ⁅π (a * b, b), π (b, a)⁆ = 1
    rw [← map_commutatorElement, show ⁅(a * b, b), (b, a)⁆ = (z, z) from by decide,
      hsplit_zz, hzz]
  have hcomm_wx : Commute w x := commutatorElement_eq_one_iff_mul_comm.mp <| by
    change ⁅π (1, a), π (a, a)⁆ = 1
    rw [← map_commutatorElement,
      show ⁅((1 : QuaternionGroup 2), a), (a, a)⁆ = (1 : QuaternionGroup 2 × QuaternionGroup 2)
        from by decide,
      map_one]
  have hcomm_wy : Commute w y := commutatorElement_eq_one_iff_mul_comm.mp <| by
    change ⁅π (1, a), π (b, a)⁆ = 1
    rw [← map_commutatorElement,
      show ⁅((1 : QuaternionGroup 2), a), (b, a)⁆ = (1 : QuaternionGroup 2 × QuaternionGroup 2)
        from by decide,
      map_one]
  have huK : u ∈ K := Subgroup.mem_centralizer_iff.mpr fun h hh ↦
    Subgroup.mem_centralizer_singleton_iff.mp ((Subgroup.closure_le _).2 (by
      rintro g (rfl | rfl) <;> exact Subgroup.mem_centralizer_singleton_iff.mpr
        (by first | exact hcomm_ux.symm | exact hcomm_uy.symm)) hh)
  have hwK : w ∈ K := Subgroup.mem_centralizer_iff.mpr fun h hh ↦
    Subgroup.mem_centralizer_singleton_iff.mp ((Subgroup.closure_le _).2 (by
      rintro g (rfl | rfl) <;> exact Subgroup.mem_centralizer_singleton_iff.mpr
        (by first | exact hcomm_wx.symm | exact hcomm_wy.symm)) hh)
  have hu2 : u ^ 2 = 1 := by
    change (π (a * b, b)) ^ 2 = 1
    rw [← map_pow, show (a * b, b) ^ 2 = (z, z) from by decide, hsplit_zz, hzz]
  have huw : ⁅u, w⁆ ≠ 1 := by
    change ⁅π (a * b, b), π (1, a)⁆ ≠ 1
    rw [← map_commutatorElement,
      show ⁅(a * b, b), ((1 : QuaternionGroup 2), a)⁆ = (1, z) from by decide,
      ← Group.CentralProduct.inr_apply]
    intro h
    exact absurd (Group.CentralProduct.inr_injective _ _ _ (h.trans (map_one ι₂).symm)) (by decide)
  have hK_not_Q : ¬ Nonempty (↥K ≃* QuaternionGroup 2) :=
    not_nonempty_mulEquiv_quaternionTwo_of_noncentral_sq_one
      (Subtype.ext hu2 : (⟨u, huK⟩ : K) ^ 2 = 1)
      (fun h : Commute (⟨u, huK⟩ : K) ⟨w, hwK⟩ ↦
        huw (congrArg Subtype.val (commutatorElement_eq_one_iff_mul_comm.mpr h)))
  obtain ⟨eK⟩ := (IsExtraspecialPGroup.nonempty_mulEquiv_dihedralFour_or_quaternionTwo
    (by simpa using hK_card) (fun h ↦ huw (congrArg Subtype.val
      (commutatorElement_eq_one_iff_mul_comm.mpr
        (@mul_comm' _ _ h ⟨u, huK⟩ ⟨w, hwK⟩))))).resolve_right
    hK_not_Q
  let eProd := Group.CentralProduct.congrCenterOfCardEqTwo (θ := θ)
    (θ' := MulEquiv.refl (↥(Subgroup.center (DihedralGroup 4))))
    natCard_center_dihedralFour natCard_center_dihedralFour eK eH
  exact ⟨eP.trans (eProd.trans ExtraspecialPlus.mulEquivCentralProductDihedralFour.symm)⟩

private lemma centralProduct_quaternionTwo_extraspecialPlus_mulEquiv :
    ∀ {m : ℕ} (_ : 1 ≤ m)
      (θ : ↥(Subgroup.center (QuaternionGroup 2)) ≃* ↥(Subgroup.center (ExtraspecialPlus 2 m))),
      Nonempty (Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
        (le_refl (Subgroup.center (ExtraspecialPlus 2 m))) θ ≃* ExtraspecialMinusTwo (m + 1)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
      intro θ
      let e₁ : QuaternionGroup 2 ≃* ExtraspecialMinusTwo 1 :=
        ExtraspecialMinusTwo.mulEquivQuaternionGroupTwo.symm
      let eProd := Group.CentralProduct.congrCenterOfCardEqTwo (θ := θ)
        (θ' := ExtraspecialMinusTwo.centerEquivPlusOne 1)
        (natCard_center_extraspecialMinusTwo 1) (natCard_center_extraspecialPlus_two 1)
        e₁ (MulEquiv.refl (ExtraspecialPlus 2 1))
      exact ⟨eProd.trans (ExtraspecialMinusTwo.mulEquivCentralProductSucc (by omega)).symm⟩
  | succ r hr ih =>
      intro θ
      let e₁ := ExtraspecialPlus.mulEquivCentralProductSucc 2 r
      let eSplit := Group.CentralProduct.congrCenterOfCardEqTwo (θ := θ)
        (θ' := Group.centerMulEquivOfCardEqPrime natCard_center_quaternionTwo
          (Group.CentralProduct.natCard_center (ExtraspecialPlus.centerEquiv 2 r 1) ▸
            natCard_center_extraspecialPlus_two r))
        natCard_center_quaternionTwo
        (Group.CentralProduct.natCard_center (ExtraspecialPlus.centerEquiv 2 r 1) ▸
          natCard_center_extraspecialPlus_two r)
        (MulEquiv.refl (QuaternionGroup 2)) e₁
      let θ₁₂ := Group.centerMulEquivOfCardEqPrime
        natCard_center_quaternionTwo (natCard_center_extraspecialPlus_two r)
      let θ₂₃ := ExtraspecialPlus.centerEquiv 2 r 1
      let θL := Group.centerMulEquivOfCardEqPrime
        (Group.CentralProduct.natCard_center θ₁₂ ▸ natCard_center_quaternionTwo)
        (natCard_center_extraspecialPlus_two 1)
      let θR := Group.centerMulEquivOfCardEqPrime natCard_center_quaternionTwo
        (Group.CentralProduct.natCard_center θ₂₃ ▸ natCard_center_extraspecialPlus_two r)
      have hL : ∀ z : Subgroup.center (QuaternionGroup 2),
          θL (Group.CentralProduct.centerInlEquiv θ₁₂ z) = θ₂₃ (θ₁₂ z) := fun z ↦
        DFunLike.congr_fun (Group.mulEquiv_eq_of_natCard_eq_two natCard_center_quaternionTwo
          (natCard_center_extraspecialPlus_two 1)
          ((Group.CentralProduct.centerInlEquiv θ₁₂).trans θL) (θ₁₂.trans θ₂₃)) z
      have hR : ∀ z : Subgroup.center (QuaternionGroup 2),
          θR z = Group.CentralProduct.centerInlEquiv θ₂₃ (θ₁₂ z) := fun z ↦
        DFunLike.congr_fun (Group.mulEquiv_eq_of_natCard_eq_two natCard_center_quaternionTwo
          (Group.CentralProduct.natCard_center θ₂₃ ▸ natCard_center_extraspecialPlus_two r)
          θR (θ₁₂.trans (Group.CentralProduct.centerInlEquiv θ₂₃))) z
      have eA := (Group.CentralProduct.assoc θ₁₂ θ₂₃ θL θR hL hR).symm
      obtain ⟨eIH⟩ := ih θ₁₂
      let eLeft := Group.CentralProduct.congrCenterOfCardEqTwo (θ := θL)
        (θ' := ExtraspecialMinusTwo.centerEquivPlusOne (r + 1))
        (natCard_center_extraspecialMinusTwo (r + 1)) (natCard_center_extraspecialPlus_two 1)
        eIH (MulEquiv.refl (ExtraspecialPlus 2 1))
      exact ⟨eSplit.trans (eA.trans (eLeft.trans
        (ExtraspecialMinusTwo.mulEquivCentralProductSucc (by omega : 1 ≤ r + 1)).symm))⟩

namespace IsExtraspecialPGroup

/-- **Complete classification of extraspecial $2$-groups**: every finite extraspecial $2$-group $G$
of order $2^{2k+1}$ ($k \ge 1$) is isomorphic either to `ExtraspecialPlus 2 k` ($D_8^{\circ k}$)
or to `ExtraspecialMinusTwo k` ($Q_8 \circ D_8^{\circ (k-1)}$). -/
theorem nonempty_mulEquiv_two {G : Type*} [Group G] [Finite G] (hG : IsExtraspecialPGroup 2 G)
    {k : ℕ} (hk : 1 ≤ k) (hcard : Nat.card G = 2 ^ (2 * k + 1)) :
    Nonempty (G ≃* ExtraspecialPlus 2 k) ∨ Nonempty (G ≃* ExtraspecialMinusTwo k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction k, hk using Nat.le_induction generalizing G with
  | base =>
      rcases nonempty_mulEquiv_dihedralFour_or_quaternionTwo (by simpa using hcard)
          hG.not_isMulCommutative with h | h
      · obtain ⟨e⟩ := h
        exact Or.inl ⟨e.trans ExtraspecialPlus.mulEquivDihedralGroupFour.symm⟩
      · obtain ⟨e⟩ := h
        exact Or.inr ⟨e.trans ExtraspecialMinusTwo.mulEquivQuaternionGroupTwo.symm⟩
  | succ m hm ih =>
      obtain ⟨x, y, hxy⟩ : ∃ x y : G, ⁅x, y⁆ ≠ 1 := by
        by_contra hall; push Not at hall
        exact hG.not_isMulCommutative ⟨⟨fun a b ↦
          commutatorElement_eq_one_iff_mul_comm.mp (hall a b)⟩⟩
      obtain ⟨_, _, _, _, hH_es, hH_card, hK_es, hK_card, θ, ⟨eG⟩⟩ :=
        commutator_closure_pair_splitting hG hm hcard hxy
      rcases ih hK_es hK_card with hK | hK <;>
        rcases nonempty_mulEquiv_dihedralFour_or_quaternionTwo (by simpa using hH_card)
            hH_es.not_isMulCommutative with hH | hH
      · obtain ⟨eK⟩ := hK; obtain ⟨eH⟩ := hH
        left
        let eH' := eH.trans ExtraspecialPlus.mulEquivDihedralGroupFour.symm
        let eProd := Group.CentralProduct.congrCenterOfCardEqTwo (θ := θ)
          (θ' := ExtraspecialPlus.centerEquiv 2 m 1)
          (natCard_center_extraspecialPlus_two m) (natCard_center_extraspecialPlus_two 1) eK eH'
        exact ⟨eG.trans (eProd.trans (ExtraspecialPlus.mulEquivCentralProductSucc 2 m).symm)⟩
      · obtain ⟨eK⟩ := hK; obtain ⟨eH⟩ := hH
        right
        let eSwap := Group.CentralProduct.comm (le_refl _) (le_refl _) θ
        let θ' := Group.centerMulEquivOfCardEqPrime natCard_center_quaternionTwo
          (natCard_center_extraspecialPlus_two m)
        let eProd := Group.CentralProduct.congrCenterOfCardEqTwo (θ := θ.symm) (θ' := θ')
          natCard_center_quaternionTwo (natCard_center_extraspecialPlus_two m) eH eK
        obtain ⟨eM⟩ := centralProduct_quaternionTwo_extraspecialPlus_mulEquiv hm θ'
        exact ⟨eG.trans (eSwap.trans (eProd.trans eM))⟩
      · obtain ⟨eK⟩ := hK; obtain ⟨eH⟩ := hH
        right
        let eH' := eH.trans ExtraspecialPlus.mulEquivDihedralGroupFour.symm
        let eProd := Group.CentralProduct.congrCenterOfCardEqTwo (θ := θ)
          (θ' := ExtraspecialMinusTwo.centerEquivPlusOne m)
          (natCard_center_extraspecialMinusTwo m) (natCard_center_extraspecialPlus_two 1) eK eH'
        exact ⟨eG.trans (eProd.trans (ExtraspecialMinusTwo.mulEquivCentralProductSucc hm).symm)⟩
      · obtain ⟨eK⟩ := hK; obtain ⟨eH⟩ := hH
        left
        rcases Nat.eq_or_lt_of_le hm with rfl | hm2
        · let eK' := eK.trans ExtraspecialMinusTwo.mulEquivQuaternionGroupTwo
          let eProd := Group.CentralProduct.congrCenterOfCardEqTwo (θ := θ)
            (θ' := MulEquiv.refl (↥(Subgroup.center (QuaternionGroup 2))))
            natCard_center_quaternionTwo natCard_center_quaternionTwo eK' eH
          obtain ⟨e2⟩ := quaternionTwo_centralProduct_quaternionTwo_mulEquiv_extraspecialPlus_two
          exact ⟨eG.trans (eProd.trans e2)⟩
        · obtain ⟨r, hr, rfl⟩ : ∃ r, 1 ≤ r ∧ m = r + 1 := ⟨m - 1, by omega, by omega⟩
          let θ₀ := Group.centerMulEquivOfCardEqPrime natCard_center_quaternionTwo
            (natCard_center_extraspecialPlus_two r)
          obtain ⟨eM⟩ := centralProduct_quaternionTwo_extraspecialPlus_mulEquiv hr θ₀
          let eK' := (eK.trans eM.symm).trans (Group.CentralProduct.comm _ _ θ₀)
          let θ₁₂ := θ₀.symm
          let θ₂₃ := MulEquiv.refl (↥(Subgroup.center (QuaternionGroup 2)))
          let θL := Group.centerMulEquivOfCardEqPrime
            (Group.CentralProduct.natCard_center θ₁₂ ▸ natCard_center_extraspecialPlus_two r)
            natCard_center_quaternionTwo
          let θR := Group.centerMulEquivOfCardEqPrime (natCard_center_extraspecialPlus_two r)
            (Group.CentralProduct.natCard_center θ₂₃ ▸ natCard_center_quaternionTwo)
          have hL : ∀ z : Subgroup.center (ExtraspecialPlus 2 r),
              θL (Group.CentralProduct.centerInlEquiv θ₁₂ z) = θ₂₃ (θ₁₂ z) := fun z ↦
            DFunLike.congr_fun (Group.mulEquiv_eq_of_natCard_eq_two
              (natCard_center_extraspecialPlus_two r) natCard_center_quaternionTwo
              ((Group.CentralProduct.centerInlEquiv θ₁₂).trans θL) (θ₁₂.trans θ₂₃)) z
          have hR : ∀ z : Subgroup.center (ExtraspecialPlus 2 r),
              θR z = Group.CentralProduct.centerInlEquiv θ₂₃ (θ₁₂ z) := fun z ↦
            DFunLike.congr_fun (Group.mulEquiv_eq_of_natCard_eq_two
              (natCard_center_extraspecialPlus_two r)
              (Group.CentralProduct.natCard_center θ₂₃ ▸ natCard_center_quaternionTwo)
              θR (θ₁₂.trans (Group.CentralProduct.centerInlEquiv θ₂₃))) z
          let eProd1 := Group.CentralProduct.congrCenterOfCardEqTwo (θ := θ) (θ' := θL)
            (Group.CentralProduct.natCard_center θ₁₂ ▸ natCard_center_extraspecialPlus_two r)
            natCard_center_quaternionTwo eK' eH
          have eA1 := Group.CentralProduct.assoc θ₁₂ θ₂₃ θL θR hL hR
          obtain ⟨eQ2⟩ := quaternionTwo_centralProduct_quaternionTwo_mulEquiv_extraspecialPlus_two
          let eR2 := eQ2.trans (ExtraspecialPlus.mulEquivCentralProductSucc 2 1)
          let θ₁' := ExtraspecialPlus.centerEquiv 2 1 1
          let θ₁₂' := ExtraspecialPlus.centerEquiv 2 r 1
          let θR' := Group.centerMulEquivOfCardEqPrime (natCard_center_extraspecialPlus_two r)
            (Group.CentralProduct.natCard_center θ₁' ▸ natCard_center_extraspecialPlus_two 1)
          let θL' := Group.centerMulEquivOfCardEqPrime
            (Group.CentralProduct.natCard_center θ₁₂' ▸ natCard_center_extraspecialPlus_two r)
            (natCard_center_extraspecialPlus_two 1)
          let eProd2 := Group.CentralProduct.congrCenterOfCardEqTwo (θ := θR) (θ' := θR')
            (natCard_center_extraspecialPlus_two r)
            (Group.CentralProduct.natCard_center θ₁' ▸ natCard_center_extraspecialPlus_two 1)
            (MulEquiv.refl (ExtraspecialPlus 2 r)) eR2
          have hL' : ∀ z : Subgroup.center (ExtraspecialPlus 2 r),
              θL' (Group.CentralProduct.centerInlEquiv θ₁₂' z) = θ₁' (θ₁₂' z) := fun z ↦
            DFunLike.congr_fun (Group.mulEquiv_eq_of_natCard_eq_two
              (natCard_center_extraspecialPlus_two r) (natCard_center_extraspecialPlus_two 1)
              ((Group.CentralProduct.centerInlEquiv θ₁₂').trans θL') (θ₁₂'.trans θ₁')) z
          have hR' : ∀ z : Subgroup.center (ExtraspecialPlus 2 r),
              θR' z = Group.CentralProduct.centerInlEquiv θ₁' (θ₁₂' z) := fun z ↦
            DFunLike.congr_fun (Group.mulEquiv_eq_of_natCard_eq_two
              (natCard_center_extraspecialPlus_two r)
              (Group.CentralProduct.natCard_center θ₁' ▸ natCard_center_extraspecialPlus_two 1)
              θR' (θ₁₂'.trans (Group.CentralProduct.centerInlEquiv θ₁'))) z
          have eA2 := (Group.CentralProduct.assoc θ₁₂' θ₁' θL' θR' hL' hR').symm
          let eFinal := Group.CentralProduct.congrCenterOfCardEqTwo (θ := θL')
            (θ' := ExtraspecialPlus.centerEquiv 2 (r + 1) 1)
            (natCard_center_extraspecialPlus_two (r + 1)) (natCard_center_extraspecialPlus_two 1)
            (ExtraspecialPlus.mulEquivCentralProductSucc 2 r).symm
            (MulEquiv.refl (ExtraspecialPlus 2 1))
          exact ⟨eG.trans (eProd1.trans (eA1.trans (eProd2.trans (eA2.trans (eFinal.trans
            (ExtraspecialPlus.mulEquivCentralProductSucc 2 (r + 1)).symm)))))⟩

/-- For every $k \ge 1$, `ExtraspecialPlus 2 k` and `ExtraspecialMinusTwo k` are not isomorphic. -/
theorem not_nonempty_mulEquiv_plus_minus_two {k : ℕ} (hk : 1 ≤ k) :
    ¬ Nonempty (ExtraspecialPlus 2 k ≃* ExtraspecialMinusTwo k) := by
  rintro ⟨e⟩
  have hbij : { g : ExtraspecialPlus 2 k // g ^ 2 = 1 } ≃
      { g : ExtraspecialMinusTwo k // g ^ 2 = 1 } :=
    { toFun := fun g ↦ ⟨e g.val, by rw [← map_pow, g.property, map_one]⟩
      invFun := fun h ↦ ⟨e.symm h.val, by rw [← map_pow, h.property, map_one]⟩
      left_inv := fun g ↦ Subtype.ext (e.symm_apply_apply g.val)
      right_inv := fun h ↦ Subtype.ext (e.apply_symm_apply h.val) }
  have hcard := Nat.card_congr hbij
  rw [ExtraspecialPlus.natCard_sq_eq_one_two, ExtraspecialMinusTwo.natCard_sq_eq_one hk] at hcard
  have hle : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by omega) k
  have hpos : 0 < 2 ^ k := by positivity
  omega

end IsExtraspecialPGroup

end TwoClassification

end
