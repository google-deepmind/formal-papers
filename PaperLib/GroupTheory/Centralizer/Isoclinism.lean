module

public import PaperLib.GroupTheory.Nilpotent.Isoclinism
public import PaperLib.GroupTheory.PGroup.Extraspecial
public import PaperLib.GroupTheory.QuotientGroup.CentralQuotient

import PaperLib.GroupTheory.Presentation.Tietze.Abelianization
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Group Isoclinism, Hall's Normalization, and Extraspecial Symplectic Realization

Building on Philip Hall's `Group.Isoclinism` and `Group.IsIsoclinic` from
`PaperLib.GroupTheory.Nilpotent.Isoclinism`, this module develops additional equivalence API,
structural criteria (central supplements, commutator-disjoint quotients, abelian direct products),
Hall's central-commutator normalization theorem `Z(H) ≤ [H, H]` via free abelianization splitting,
symplectic isoclinism of same-order finite extraspecial $p$-groups, and concrete witnesses.

## Main declarations

* `Group.Isoclinism.apply_centralCommutator`, `Group.Isoclinism.symm_symm`,
  `Group.Isoclinism.refl_symm`, `Group.Isoclinism.refl_trans`, `Group.Isoclinism.trans_refl`,
  `Group.IsIsoclinic.congr_left`, `Group.IsIsoclinic.congr_right`,
  `Group.IsIsoclinic.isMulCommutative_iff`: supplementary isoclinism API and commutativity
  invariance.
* `Group.isIsoclinic_of_sup_center_eq_top`,
  `Group.isIsoclinic_quotient_of_disjoint_commutator`,
  `Group.isIsoclinic_prod_right`, `Group.isIsoclinic_prod_left`: subgroup, quotient, and
  direct-product criteria for isoclinism.
* `Group.exists_isIsoclinic_center_le_commutator`: **Hall's central-commutator normalization**,
  showing every group is isoclinic to a group $H$ with $Z(H) \le [H, H]$.
* `IsExtraspecialPGroup.isIsoclinic_of_natCard_eq`: **symplectic isoclinism of extraspecial
  $p$-groups**, showing any two finite extraspecial $p$-groups of the same order are isoclinic.
* `DihedralGroup.isIsoclinic_four_quaternionGroup_two`,
  `QuaternionGroup.isIsoclinic_two_prod_int`,
  `Equiv.Perm.not_isIsoclinic_fin_three_zmod_six`: concrete positive and negative witnesses.

## References

* Sekhar Jyoti Baishya, *On groups with same number of centralizers*, arXiv:2305.17621 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement IsMulCommutative

namespace Group

universe u v w

/-! ### 1. Supplementary Isoclinism API -/

namespace Isoclinism

section Operations

private def ofCommSpec {G : Type u} {H : Type v} [Group G] [Group H]
    (quotCenterEquiv : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H))
    (commutatorEquiv : _root_.commutator G ≃* _root_.commutator H)
    (comm_spec : ∀ (g₁ g₂ : G) (h₁ h₂ : H),
      quotCenterEquiv (g₁ : G ⧸ Subgroup.center G) = (h₁ : H ⧸ Subgroup.center H) →
      quotCenterEquiv (g₂ : G ⧸ Subgroup.center G) = (h₂ : H ⧸ Subgroup.center H) →
      (commutatorEquiv ⟨⁅g₁, g₂⁆,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂)⟩ : H) =
        ⁅h₁, h₂⁆) : Isoclinism G H where
  quotCenterEquiv := quotCenterEquiv
  commutatorEquiv := commutatorEquiv
  comm_diag u v := by
    refine QuotientGroup.induction_on u fun g₁ ↦ QuotientGroup.induction_on v fun g₂ ↦ ?_
    obtain ⟨h₁, hh₁⟩ := QuotientGroup.mk_surjective
      (quotCenterEquiv (g₁ : G ⧸ Subgroup.center G))
    obtain ⟨h₂, hh₂⟩ := QuotientGroup.mk_surjective
      (quotCenterEquiv (g₂ : G ⧸ Subgroup.center G))
    have harg :
        (⟨QuotientGroup.centralCommutator le_rfl
            ((g₁ : G ⧸ Subgroup.center G), (g₂ : G ⧸ Subgroup.center G)),
          QuotientGroup.centralCommutator_mem_commutator le_rfl _⟩ : _root_.commutator G) =
        ⟨⁅g₁, g₂⁆,
          Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂)⟩ :=
      Subtype.ext (QuotientGroup.centralCommutator_mk le_rfl g₁ g₂)
    rw [harg, comm_spec g₁ g₂ h₁ h₂ hh₁.symm hh₂.symm, ← hh₁, ← hh₂,
      QuotientGroup.centralCommutator_mk]

private lemma map_commutator_of_surjective {A B : Type*} [Group A] [Group B] {f : A →* B}
    (hf : Function.Surjective f) : (_root_.commutator A).map f = _root_.commutator B := by
  rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
    Subgroup.map_top_of_surjective f hf]

/-- An isoclinism `e : Isoclinism G H` intertwines the descended central-quotient commutator
pairing `QuotientGroup.centralCommutator`. -/
theorem apply_centralCommutator {G : Type u} {H : Type v} [Group G] [Group H]
    (e : Isoclinism G H) (u v : G ⧸ Subgroup.center G) :
    (e.commutatorEquiv ⟨QuotientGroup.centralCommutator (le_refl _) (u, v),
      QuotientGroup.centralCommutator_mem_commutator (le_refl _) (u, v)⟩ : H) =
      QuotientGroup.centralCommutator (le_refl _) (e.quotCenterEquiv u, e.quotCenterEquiv v) :=
  e.comm_diag u v

@[simp] theorem symm_symm {G : Type u} {H : Type v} [Group G] [Group H] (e : Isoclinism G H) :
    e.symm.symm = e := by
  ext x <;> simp

@[simp] theorem refl_symm (G : Type u) [Group G] : (refl G).symm = refl G := by
  ext x <;> simp

@[simp] theorem refl_trans {G : Type u} {H : Type v} [Group G] [Group H] (e : Isoclinism G H) :
    (refl G).trans e = e := by
  ext x <;> simp

@[simp] theorem trans_refl {G : Type u} {H : Type v} [Group G] [Group H] (e : Isoclinism G H) :
    e.trans (refl H) = e := by
  ext x <;> simp

end Operations

end Isoclinism

namespace IsIsoclinic

/-- Isoclinism respects group isomorphism in its left argument. -/
theorem congr_left {G : Type u} {G' : Type v} {H : Type w} [Group G] [Group G'] [Group H]
    (e : G ≃* G') : IsIsoclinic G H ↔ IsIsoclinic G' H :=
  ⟨fun h ↦ (of_mulEquiv e.symm).trans h, fun h ↦ (of_mulEquiv e).trans h⟩

/-- Isoclinism respects group isomorphism in its right argument. -/
theorem congr_right {G : Type u} {H : Type v} {H' : Type w} [Group G] [Group H] [Group H']
    (e : H ≃* H') : IsIsoclinic G H ↔ IsIsoclinic G H' :=
  ⟨fun h ↦ h.trans (of_mulEquiv e), fun h ↦ h.trans (of_mulEquiv e.symm)⟩

private lemma isMulCommutative_iff_subsingleton_commutator (A : Type*) [Group A] :
    IsMulCommutative A ↔ Subsingleton ↥(_root_.commutator A) :=
  ⟨fun _ ↦ by
    have hbot : _root_.commutator A = ⊥ :=
      le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id A))
    rw [hbot]
    infer_instance, fun _ ↦ ⟨⟨fun a b ↦ by
      have h1 : (⟨⁅a, b⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top a)
          (Subgroup.mem_top b)⟩ : _root_.commutator A) = 1 := Subsingleton.elim _ _
      exact commutatorElement_eq_one_iff_mul_comm.mp (congrArg Subtype.val h1)⟩⟩⟩

/-- Isoclinic groups are simultaneously commutative or noncommutative. -/
theorem isMulCommutative_iff {G : Type u} {H : Type v} [Group G] [Group H]
    (h : IsIsoclinic G H) : IsMulCommutative G ↔ IsMulCommutative H := by
  obtain ⟨e⟩ := (isIsoclinic_iff G H).mp h
  rw [isMulCommutative_iff_subsingleton_commutator, isMulCommutative_iff_subsingleton_commutator]
  exact e.commutatorEquiv.toEquiv.subsingleton_congr

end IsIsoclinic

/-! ### 2. Subgroup, Quotient, and Direct-Product Criteria -/

private lemma exists_mul_center_of_sup_center_eq_top {G : Type*} [Group G] {H : Subgroup G}
    (hH : H ⊔ Subgroup.center G = ⊤) (g : G) :
    ∃ h ∈ H, ∃ z ∈ Subgroup.center G, g = h * z := by
  let π := QuotientGroup.mk' (Subgroup.center G)
  have hg : g ∈ (H.map π).comap π := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', hH]
    exact Subgroup.mem_top g
  obtain ⟨h, hh, hπ⟩ := hg
  refine ⟨h, hh, h⁻¹ * g, ?_, (mul_inv_cancel_left h g).symm⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_mul_eq_one]
  exact hπ

private lemma center_subgroup_eq_of_sup_center_eq_top {G : Type*} [Group G] {H : Subgroup G}
    (hH : H ⊔ Subgroup.center G = ⊤) :
    Subgroup.center H = (Subgroup.center G).subgroupOf H := by
  ext ⟨h, hh⟩
  rw [Subgroup.mem_center_iff, Subgroup.mem_subgroupOf, Subgroup.mem_center_iff]
  refine ⟨fun hcent g ↦ ?_, fun hcent ⟨y, _⟩ ↦ Subtype.ext (hcent y)⟩
  obtain ⟨k, hk, z, hz, rfl⟩ := exists_mul_center_of_sup_center_eq_top hH g
  have hhk : k * h = h * k := congrArg Subtype.val (hcent ⟨k, hk⟩)
  have hhz : z * h = h * z := (Subgroup.mem_center_iff.mp hz h).symm
  rw [mul_assoc k z h, hhz, ← mul_assoc k h z, hhk, mul_assoc]

/-- If a subgroup `H ≤ G` satisfies `H ⊔ Subgroup.center G = ⊤`, then `G` is isoclinic to `H`. -/
theorem isIsoclinic_of_sup_center_eq_top {G : Type u} [Group G] {H : Subgroup G}
    (hH : H ⊔ Subgroup.center G = ⊤) : IsIsoclinic G H := by
  let φ : H →* G ⧸ Subgroup.center G := (QuotientGroup.mk' (Subgroup.center G)).comp H.subtype
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk, z, hz, rfl⟩ := exists_mul_center_of_sup_center_eq_top hH g
    refine ⟨⟨k, hk⟩, ?_⟩
    change (k : G ⧸ Subgroup.center G) = ((k * z : G) : G ⧸ Subgroup.center G)
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z).mpr hz, mul_one]
  have hφ_ker : φ.ker = Subgroup.center H := by
    rw [center_subgroup_eq_of_sup_center_eq_top hH]; ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.comp_apply, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  let eQuot : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H) :=
    ((QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)).symm
  have hcomm_eq : (_root_.commutator H).map H.subtype = _root_.commutator G := by
    rw [Subgroup.commutator_eq_of_sup_le_center (le_refl (Subgroup.center G)) hH,
      _root_.commutator_def, Subgroup.map_commutator,
      show (⊤ : Subgroup H).map H.subtype = H from by ext; simp]
  let eComm : _root_.commutator G ≃* _root_.commutator H :=
    ((Subgroup.equivMapOfInjective (_root_.commutator H) H.subtype Subtype.val_injective).trans
      (MulEquiv.subgroupCongr hcomm_eq)).symm
  refine (isIsoclinic_iff _ _).mpr ⟨Isoclinism.ofCommSpec eQuot eComm
    fun g₁ g₂ k₁ k₂ hq₁ hq₂ ↦ ?_⟩
  have hsymm_mk : ∀ k : H,
      eQuot.symm (k : H ⧸ Subgroup.center H) = ((k : G) : G ⧸ Subgroup.center G) := fun _ ↦ rfl
  have hg₁ := (eQuot.symm_apply_apply _).symm.trans ((congrArg eQuot.symm hq₁).trans (hsymm_mk k₁))
  have hg₂ := (eQuot.symm_apply_apply _).symm.trans ((congrArg eQuot.symm hq₂).trans (hsymm_mk k₂))
  have heq_G : ⁅g₁, g₂⁆ = ⁅(k₁ : G), (k₂ : G)⁆ := by
    rw [← QuotientGroup.centralCommutator_mk (le_refl _) g₁ g₂, hg₁, hg₂,
      QuotientGroup.centralCommutator_mk]
  have hy := eComm.symm_apply_apply ⟨⁅g₁, g₂⁆,
    Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂)⟩
  exact Subtype.ext ((congrArg (Subtype.val : _ → G) hy).trans heq_G)

private lemma mem_center_of_mk_mem_center_of_inf_commutator_eq_bot {G : Type*} [Group G]
    {N : Subgroup G} [N.Normal] (hN : N ⊓ _root_.commutator G = ⊥) {x : G}
    (hx : (x : G ⧸ N) ∈ Subgroup.center (G ⧸ N)) : x ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]; intro g
  have hcomm_mk : QuotientGroup.mk' N ⁅x, g⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp hx (QuotientGroup.mk' N g)).symm
  have h1 : ⁅x, g⁆ = 1 := Subgroup.mem_bot.mp (hN ▸ ⟨(QuotientGroup.eq_one_iff _).mp hcomm_mk,
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top g)⟩)
  exact (commutatorElement_eq_one_iff_mul_comm.mp h1).symm

/-- If `N` is normal in `G` and disjoint from `_root_.commutator G`, then `G` is isoclinic to
`G ⧸ N`. -/
theorem isIsoclinic_quotient_of_disjoint_commutator {G : Type u} [Group G] {N : Subgroup G}
    [N.Normal] (hN : N ⊓ _root_.commutator G = ⊥) : IsIsoclinic G (G ⧸ N) := by
  let π := QuotientGroup.mk' N
  let φ : G →* (G ⧸ N) ⧸ Subgroup.center (G ⧸ N) :=
    (QuotientGroup.mk' (Subgroup.center (G ⧸ N))).comp π
  have hφ_ker : φ.ker = Subgroup.center G := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    refine ⟨mem_center_of_mk_mem_center_of_inf_commutator_eq_bot hN, fun hx ↦ ?_⟩
    rw [Subgroup.mem_center_iff]; intro q; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    change (y : G ⧸ N) * (x : G ⧸ N) = (x : G ⧸ N) * (y : G ⧸ N)
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Subgroup.mem_center_iff.mp hx y]
  let eQuot : (G ⧸ Subgroup.center G) ≃* ((G ⧸ N) ⧸ Subgroup.center (G ⧸ N)) :=
    (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ
        ((QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective N)))
  have hcomm_map : (_root_.commutator G).map π = _root_.commutator (G ⧸ N) :=
    map_commutator_of_surjective (QuotientGroup.mk'_surjective N)
  let ψ : _root_.commutator G →* _root_.commutator (G ⧸ N) :=
    (π.comp (_root_.commutator G).subtype).codRestrict _ fun c ↦
      hcomm_map ▸ Subgroup.mem_map_of_mem π c.property
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨(injective_iff_map_eq_one ψ).mpr fun ⟨c, hc⟩ h1 ↦ Subtype.ext (Subgroup.mem_bot.mp
      (hN ▸ ⟨(QuotientGroup.eq_one_iff c).mp (congrArg Subtype.val h1), hc⟩)), fun ⟨y, hy⟩ ↦ ?_⟩
    rw [← hcomm_map, Subgroup.mem_map] at hy; obtain ⟨c, hc, rfl⟩ := hy
    exact ⟨⟨c, hc⟩, Subtype.ext rfl⟩
  refine (isIsoclinic_iff _ _).mpr ⟨Isoclinism.ofCommSpec eQuot
    (MulEquiv.ofBijective ψ hψ_bij) fun g₁ g₂ h₁ h₂ hq₁ hq₂ ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective h₁
  obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective h₂
  have hx₁ : eQuot (x₁ : G ⧸ Subgroup.center G) = ((x₁ : G ⧸ N) : (G ⧸ N) ⧸ Subgroup.center _) :=
    rfl
  have hx₂ : eQuot (x₂ : G ⧸ Subgroup.center G) = ((x₂ : G ⧸ N) : (G ⧸ N) ⧸ Subgroup.center _) :=
    rfl
  have hg₁ := eQuot.injective (hq₁.trans hx₁.symm)
  have hg₂ := eQuot.injective (hq₂.trans hx₂.symm)
  have heq_G : ⁅g₁, g₂⁆ = ⁅x₁, x₂⁆ := by
    rw [← QuotientGroup.centralCommutator_mk (le_refl _) g₁ g₂, hg₁, hg₂,
      QuotientGroup.centralCommutator_mk]
  change ((⁅g₁, g₂⁆ : G) : G ⧸ N) = ⁅(x₁ : G ⧸ N), (x₂ : G ⧸ N)⁆
  rw [heq_G]; exact map_commutatorElement (QuotientGroup.mk' N) x₁ x₂

/-- Every group `G` is isoclinic to `G × A` for any commutative group `A`. -/
theorem isIsoclinic_prod_right {G : Type u} {A : Type v} [Group G] [Group A]
    [IsMulCommutative A] : IsIsoclinic G (G × A) := by
  let H : Subgroup (G × A) := (MonoidHom.inl G A).range
  have hinj : Function.Injective (MonoidHom.inl G A) := fun x y h ↦ congrArg Prod.fst h
  let eGH : G ≃* H :=
    (Subgroup.topEquiv.symm.trans (Subgroup.equivMapOfInjective ⊤ (MonoidHom.inl G A) hinj)).trans
      (MulEquiv.subgroupCongr (MonoidHom.range_eq_map _).symm)
  have hsup : H ⊔ Subgroup.center (G × A) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨g, a⟩ _
    have ha : (1, a) ∈ Subgroup.center (G × A) := by
      rw [Subgroup.mem_center_iff]
      rintro ⟨x, y⟩
      exact Prod.ext (by simp) (mul_comm' y a)
    have hg : (g, (1 : A)) ∈ H := ⟨g, rfl⟩
    rw [show (g, a) = (g, (1 : A)) * ((1 : G), a) from Prod.ext (mul_one g).symm (one_mul a).symm]
    exact Subgroup.mul_mem_sup hg ha
  exact (IsIsoclinic.of_mulEquiv eGH).trans (isIsoclinic_of_sup_center_eq_top hsup).symm

/-- Every group `G` is isoclinic to `A × G` for any commutative group `A`. -/
theorem isIsoclinic_prod_left {G : Type u} {A : Type v} [Group G] [Group A]
    [IsMulCommutative A] : IsIsoclinic G (A × G) :=
  isIsoclinic_prod_right.trans (IsIsoclinic.of_mulEquiv (MulEquiv.prodComm : G × A ≃* A × G))

/-! ### 3. Hall's Central-Commutator Normalization Theorem -/

private lemma freeGroup_lift_id_surjective (G : Type u) [Group G] :
    Function.Surjective (FreeGroup.lift (id : G → G)) :=
  fun g ↦ ⟨FreeGroup.of g, FreeGroup.lift_apply_of⟩

private lemma commutator_center_comap_le_ker_and_commutator {G : Type u} [Group G] :
    let π := FreeGroup.lift (id : G → G)
    let S := (Subgroup.center G).comap π
    ⁅S, (⊤ : Subgroup (FreeGroup G))⁆ ≤ π.ker ∧
      ⁅S, (⊤ : Subgroup (FreeGroup G))⁆ ≤ _root_.commutator (FreeGroup G) := by
  intro π S
  refine ⟨?_, ?_⟩
  · rw [Subgroup.commutator_le]
    intro s hs f _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp hs (π f)).symm
  · rw [_root_.commutator_def]
    exact Subgroup.commutator_mono le_top le_rfl

private lemma exists_split_subgroup_of_injective_finsupp {α : Type u}
    {S₀ : Type u} [Group S₀] [IsMulCommutative S₀] (I_RC I_SC : Subgroup S₀)
    [I_RC.Normal] [I_SC.Normal] (hI : I_RC ≤ I_SC)
    (emb : (S₀ ⧸ I_SC) →* Multiplicative (α →₀ ℤ)) (hemb : Function.Injective emb) :
    ∃ M : Subgroup S₀, I_RC ≤ M ∧ M ⊓ I_SC = I_RC ∧ I_SC ⊔ M = ⊤ := by
  let A := S₀ ⧸ I_RC; let B := S₀ ⧸ I_SC
  let _ : CommGroup A :=
    { mul_comm := fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦
        congrArg QuotientGroup.mk (mul_comm' a b) }
  let _ : CommGroup B :=
    { mul_comm := fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦
        congrArg QuotientGroup.mk (mul_comm' a b) }
  let p : A →* B := QuotientGroup.lift I_RC (QuotientGroup.mk' I_SC) fun x hx ↦
    (QuotientGroup.eq_one_iff x).mpr (hI hx)
  have hp_surj : Function.Surjective p := fun b ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective b; exact ⟨QuotientGroup.mk x, rfl⟩
  let embAdd : Additive B →+ (α →₀ ℤ) :=
    { toFun := fun b ↦ Multiplicative.toAdd (emb (Additive.toMul b))
      map_zero' := by simp, map_add' := fun x y ↦ by simp }
  have hembAdd_inj : Function.Injective embAdd :=
    fun _ _ h ↦ Additive.toMul.injective (hemb (Multiplicative.toAdd.injective h))
  have hfreeG : Module.Free ℤ (α →₀ ℤ) :=
    Module.Free.of_basis (Finsupp.basisSingleOne : Module.Basis α ℤ _)
  have hfreeB : Module.Free ℤ (Additive B) :=
    Module.Free.of_injective_of_projective_of_isPrincipalIdealRing embAdd.toIntLinearMap hembAdd_inj
  let pAdd : Additive A →+ Additive B :=
    { toFun := fun a ↦ Additive.ofMul (p (Additive.toMul a))
      map_zero' := by simp, map_add' := fun x y ↦ by simp }
  have hp_lin_surj : LinearMap.range pAdd.toIntLinearMap = ⊤ := LinearMap.range_eq_top.mpr fun b ↦
    let ⟨a, ha⟩ := hp_surj (Additive.toMul b); ⟨Additive.ofMul a, congrArg Additive.ofMul ha⟩
  obtain ⟨s_lin, hs_lin⟩ :=
    LinearMap.exists_rightInverse_of_surjective pAdd.toIntLinearMap hp_lin_surj
  let s : B →* A :=
    { toFun := fun b ↦ Additive.toMul (s_lin (Additive.ofMul b))
      map_one' := by simp, map_mul' := fun x y ↦ by rw [ofMul_mul, s_lin.map_add]; rfl }
  have hps : ∀ b : B, p (s b) = b := fun b ↦
    congrArg Additive.toMul (DFunLike.congr_fun hs_lin (Additive.ofMul b))
  let qA : S₀ →* A := QuotientGroup.mk' I_RC
  let M : Subgroup S₀ := s.range.comap qA
  refine ⟨M, fun x hx ↦ ?_, le_antisymm ?_ ?_, le_antisymm le_top ?_⟩
  · change qA x ∈ s.range; rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
    exact one_mem _
  · rintro m ⟨⟨b, hb⟩, hmC⟩
    have hpm1 : p (qA m) = 1 := (QuotientGroup.eq_one_iff m).mpr hmC
    have hb1 : b = 1 := by rw [← hps b, hb, hpm1]
    exact (QuotientGroup.eq_one_iff m).mp
      (by rw [← QuotientGroup.mk'_apply I_RC, ← hb, hb1, map_one])
  · exact le_inf (fun x hx ↦ by
      change qA x ∈ s.range; rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact one_mem _) hI
  · intro x _
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (s (p (qA x)))
    have hpy : p (qA y) = p (qA x) := by change p (QuotientGroup.mk y) = p (qA x); rw [hy, hps]
    have h1 : (QuotientGroup.mk (y⁻¹ * x) : B) = 1 := by
      change p (qA (y⁻¹ * x)) = 1; rw [map_mul, map_inv, map_mul, map_inv, hpy, inv_mul_cancel]
    have hdiv : y⁻¹ * x ∈ I_SC := (QuotientGroup.eq_one_iff (y⁻¹ * x)).mp h1
    rw [show x = y * (y⁻¹ * x) from (mul_inv_cancel_left y x).symm]
    exact mul_mem (Subgroup.mem_sup_right ⟨p (qA x), hy.symm⟩) (Subgroup.mem_sup_left hdiv)

private lemma hall_exists_splitting_subgroup {G : Type u} [Group G]
    (K₀ : Type u) [Group K₀] (π₀ : K₀ →* G)
    (ψ₀ : K₀ →* Group.Abelianization (FreeGroup G)) (hψ₀_ker : ψ₀.ker = _root_.commutator K₀)
    (hS₀_le_center : (Subgroup.center G).comap π₀ ≤ Subgroup.center K₀) :
    ∃ M : Subgroup K₀, M ≤ (Subgroup.center G).comap π₀ ∧
      M ⊓ _root_.commutator K₀ = π₀.ker ⊓ _root_.commutator K₀ ∧
      ((Subgroup.center G).comap π₀ ⊓ _root_.commutator K₀) ⊔ M =
        (Subgroup.center G).comap π₀ := by
  let S₀ : Subgroup K₀ := (Subgroup.center G).comap π₀
  let R₀ : Subgroup K₀ := π₀.ker; let C₀ : Subgroup K₀ := _root_.commutator K₀
  have hR₀_le_S₀ : R₀ ≤ S₀ := fun x hx ↦ by
    change π₀ x ∈ Subgroup.center G; rw [MonoidHom.mem_ker.mp hx]; exact one_mem _
  have hcommS₀ : IsMulCommutative S₀ :=
    ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hS₀_le_center b.property) a)⟩⟩
  let I_RC : Subgroup S₀ := (R₀ ⊓ C₀).subgroupOf S₀
  let I_SC : Subgroup S₀ := (S₀ ⊓ C₀).subgroupOf S₀
  have hI_le : I_RC ≤ I_SC := fun _ hx ↦ ⟨hR₀_le_S₀ hx.1, hx.2⟩
  let embB : (S₀ ⧸ I_SC) →* Group.Abelianization (FreeGroup G) :=
    QuotientGroup.lift I_SC (ψ₀.comp S₀.subtype) fun ⟨x, hx⟩ h ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, ← MonoidHom.mem_ker,
        hψ₀_ker]; exact h.2
  have hembB_inj : Function.Injective embB := (injective_iff_map_eq_one embB).mpr fun b hb ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective b
    have hker : x ∈ ψ₀.ker := hb
    rw [hψ₀_ker] at hker; exact (QuotientGroup.eq_one_iff (⟨x, hx⟩ : S₀)).mpr ⟨hx, hker⟩
  let embMul : (S₀ ⧸ I_SC) →* Multiplicative (G →₀ ℤ) :=
    { toFun := fun b ↦ Multiplicative.ofAdd (FreeGroup.abelianizationFinsuppAddEquiv
        (Additive.ofMul (embB b)))
      map_one' := by rw [map_one, ofMul_one, map_zero, ofAdd_zero]
      map_mul' := fun x y ↦ by rw [map_mul, ofMul_mul, map_add, ofAdd_add] }
  have hembMul_inj : Function.Injective embMul := fun _ _ h ↦
    hembB_inj (Additive.ofMul.injective (FreeGroup.abelianizationFinsuppAddEquiv.injective
      (Multiplicative.ofAdd.injective h)))
  obtain ⟨M₀, hM₀_RC, hM₀_inf, hM₀_sup⟩ :=
    exists_split_subgroup_of_injective_finsupp I_RC I_SC hI_le embMul hembMul_inj
  let M : Subgroup K₀ := M₀.map S₀.subtype
  have hM_le_S₀ : M ≤ S₀ := Subgroup.map_subtype_le _
  refine ⟨M, hM_le_S₀, le_antisymm ?_ ?_, le_antisymm (sup_le inf_le_left hM_le_S₀) ?_⟩
  · rintro m ⟨⟨⟨x, hxS⟩, hxM, rfl⟩, hxC⟩
    have hmem : (⟨x, hxS⟩ : S₀) ∈ M₀ ⊓ I_SC := ⟨hxM, ⟨hxS, hxC⟩⟩
    rw [hM₀_inf] at hmem; exact hmem
  · rintro x ⟨hxR, hxC⟩
    exact ⟨⟨⟨x, hR₀_le_S₀ hxR⟩, hM₀_RC ⟨hxR, hxC⟩, rfl⟩, hxC⟩
  · intro x hxS
    have hx_top : (⟨x, hxS⟩ : S₀) ∈ I_SC ⊔ M₀ := by rw [hM₀_sup]; exact Subgroup.mem_top _
    have hmap : (I_SC ⊔ M₀).map S₀.subtype = (S₀ ⊓ C₀) ⊔ M := by
      rw [Subgroup.map_sup]; congr 1; ext y; rw [Subgroup.mem_map]
      exact ⟨fun ⟨⟨z, hzS⟩, hzI, hzy⟩ ↦ hzy ▸ hzI, fun hy ↦ ⟨⟨y, hy.1⟩, hy, rfl⟩⟩
    rw [← hmap]; exact ⟨⟨x, hxS⟩, hx_top, rfl⟩

private lemma center_hall_quotient {G K₀ H : Type u} [Group G] [Group K₀] [Group H]
    (π₀ : K₀ →* G) (hπ₀ : Function.Surjective π₀) (q : K₀ →* H) (hq : Function.Surjective q)
    (hS₀_le_center : (Subgroup.center G).comap π₀ ≤ Subgroup.center K₀)
    (hinf_eq : q.ker ⊓ _root_.commutator K₀ = π₀.ker ⊓ _root_.commutator K₀) :
    Subgroup.center H = ((Subgroup.center G).comap π₀).map q := by
  refine le_antisymm ?_ ?_
  · intro h hh; obtain ⟨k, rfl⟩ := hq h; refine ⟨k, ?_, rfl⟩
    change π₀ k ∈ Subgroup.center G; rw [Subgroup.mem_center_iff]; intro g
    obtain ⟨y, rfl⟩ := hπ₀ g
    have hcomm_q : q ⁅k, y⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp hh (q y)).symm
    have hmem : ⁅k, y⁆ ∈ q.ker ⊓ _root_.commutator K₀ :=
      ⟨hcomm_q, Subgroup.commutator_mem_commutator (Subgroup.mem_top k) (Subgroup.mem_top y)⟩
    rw [hinf_eq] at hmem
    have hcomm_π : π₀ ⁅k, y⁆ = 1 := hmem.1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hcomm_π
    exact hcomm_π.symm
  · rintro _ ⟨k, hk, rfl⟩; rw [Subgroup.mem_center_iff]; intro h; obtain ⟨y, rfl⟩ := hq h
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hS₀_le_center hk) y]

private lemma isIsoclinic_hall_quotient {G K₀ H : Type u} [Group G] [Group K₀] [Group H]
    (π₀ : K₀ →* G) (hπ₀ : Function.Surjective π₀) (q : K₀ →* H) (hq : Function.Surjective q)
    (hker_q_le_S₀ : q.ker ≤ (Subgroup.center G).comap π₀)
    (hS₀_le_center : (Subgroup.center G).comap π₀ ≤ Subgroup.center K₀)
    (hinf_eq : q.ker ⊓ _root_.commutator K₀ = π₀.ker ⊓ _root_.commutator K₀) :
    IsIsoclinic G H := by
  let S₀ : Subgroup K₀ := (Subgroup.center G).comap π₀; let C₀ : Subgroup K₀ := _root_.commutator K₀
  have hcenter_H : Subgroup.center H = S₀.map q :=
    center_hall_quotient π₀ hπ₀ q hq hS₀_le_center hinf_eq
  let φG : K₀ →* G ⧸ Subgroup.center G := (QuotientGroup.mk' (Subgroup.center G)).comp π₀
  have hφG_ker : φG.ker = S₀ := by ext k; simp [φG, S₀]
  let eG : K₀ ⧸ S₀ ≃* G ⧸ Subgroup.center G :=
    (QuotientGroup.quotientMulEquivOfEq hφG_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φG ((QuotientGroup.mk'_surjective _).comp hπ₀))
  let φH : K₀ →* H ⧸ Subgroup.center H := (QuotientGroup.mk' (Subgroup.center H)).comp q
  have hφH_ker : φH.ker = S₀ := by
    ext k; rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, hcenter_H, Subgroup.mem_map]
    refine ⟨?_, fun hk ↦ ⟨k, hk, rfl⟩⟩; rintro ⟨s, hs, hsq⟩
    rw [show k = s * (s⁻¹ * k) from (mul_inv_cancel_left s k).symm]
    exact mul_mem hs
      (hker_q_le_S₀ (by rw [MonoidHom.mem_ker, map_mul, map_inv, hsq, inv_mul_cancel]))
  let eH : K₀ ⧸ S₀ ≃* H ⧸ Subgroup.center H :=
    (QuotientGroup.quotientMulEquivOfEq hφH_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φH ((QuotientGroup.mk'_surjective _).comp hq))
  let quotCenterEquiv : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H) := eG.symm.trans eH
  have hC_G : C₀.map π₀ = _root_.commutator G := map_commutator_of_surjective hπ₀
  have hC_H : C₀.map q = _root_.commutator H := map_commutator_of_surjective hq
  let resG : C₀ →* _root_.commutator G :=
    (π₀.comp C₀.subtype).codRestrict _ fun c ↦ hC_G ▸ Subgroup.mem_map_of_mem π₀ c.property
  have hresG_surj : Function.Surjective resG := by
    rintro ⟨g, hg⟩; rw [← hC_G, Subgroup.mem_map] at hg
    obtain ⟨c, hc, rfl⟩ := hg; exact ⟨⟨c, hc⟩, Subtype.ext rfl⟩
  let resH : C₀ →* _root_.commutator H :=
    (q.comp C₀.subtype).codRestrict _ fun c ↦ hC_H ▸ Subgroup.mem_map_of_mem q c.property
  have hresH_surj : Function.Surjective resH := by
    rintro ⟨h, hh⟩; rw [← hC_H, Subgroup.mem_map] at hh
    obtain ⟨c, hc, rfl⟩ := hh; exact ⟨⟨c, hc⟩, Subtype.ext rfl⟩
  have hres_ker : resG.ker = resH.ker := by
    ext ⟨c, hc⟩; rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff, Subtype.ext_iff]
    have h1 : c ∈ π₀.ker ⊓ C₀ ↔ c ∈ q.ker ⊓ C₀ := by rw [hinf_eq]
    simpa [resG, resH, hc] using h1
  let commutatorEquiv : _root_.commutator G ≃* _root_.commutator H :=
    (QuotientGroup.quotientKerEquivOfSurjective resG hresG_surj).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hres_ker).trans
        (QuotientGroup.quotientKerEquivOfSurjective resH hresH_surj))
  refine (isIsoclinic_iff _ _).mpr ⟨Isoclinism.ofCommSpec quotCenterEquiv commutatorEquiv
    fun g₁ g₂ h₁ h₂ hq₁ hq₂ ↦ ?_⟩
  obtain ⟨k₁, rfl⟩ := hπ₀ g₁; obtain ⟨k₂, rfl⟩ := hπ₀ g₂
  have hquot_k : ∀ k : K₀, quotCenterEquiv (π₀ k : G ⧸ Subgroup.center G) =
      (q k : H ⧸ Subgroup.center H) := fun k ↦ by
    have heGk : eG (k : K₀ ⧸ S₀) = (π₀ k : G ⧸ Subgroup.center G) := rfl
    change eH (eG.symm (π₀ k : G ⧸ Subgroup.center G)) = (q k : H ⧸ Subgroup.center H)
    rw [← heGk, eG.symm_apply_apply]; rfl
  let c : C₀ := ⟨⁅k₁, k₂⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top k₁)
    (Subgroup.mem_top k₂)⟩
  have hcG : resG c = ⟨⁅π₀ k₁, π₀ k₂⁆,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ :=
    Subtype.ext (map_commutatorElement π₀ k₁ k₂)
  have hcomm_apply : commutatorEquiv (resG c) = resH c := by
    have hsymm : (QuotientGroup.quotientKerEquivOfSurjective resG hresG_surj).symm (resG c) =
        (c : C₀ ⧸ resG.ker) :=
      (QuotientGroup.quotientKerEquivOfSurjective resG hresG_surj).symm_apply_eq.mpr rfl
    change (QuotientGroup.quotientKerEquivOfSurjective resH hresH_surj)
      ((QuotientGroup.quotientMulEquivOfEq hres_ker)
        ((QuotientGroup.quotientKerEquivOfSurjective resG hresG_surj).symm (resG c))) = resH c
    rw [hsymm]; rfl
  have hcH : resH c = ⟨⁅q k₁, q k₂⁆,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ :=
    Subtype.ext (map_commutatorElement q k₁ k₂)
  have hval : (commutatorEquiv ⟨⁅π₀ k₁, π₀ k₂⁆, Subgroup.commutator_mem_commutator
      (Subgroup.mem_top _) (Subgroup.mem_top _)⟩ : H) = ⁅q k₁, q k₂⁆ := by
    rw [← hcG]; exact congrArg Subtype.val (hcomm_apply.trans hcH)
  rw [hval, ← QuotientGroup.centralCommutator_mk (le_refl _) (q k₁) (q k₂),
    (hquot_k k₁).symm.trans hq₁, (hquot_k k₂).symm.trans hq₂, QuotientGroup.centralCommutator_mk]

/-- **Hall's Central-Commutator Normalization Theorem**: every group `G` is isoclinic to a group
`H` (in the same universe) satisfying `Subgroup.center H ≤ _root_.commutator H`. -/
theorem exists_isIsoclinic_center_le_commutator (G : Type u) [Group G] :
    ∃ (H : Type u) (_ : Group H), IsIsoclinic G H ∧ Subgroup.center H ≤ _root_.commutator H := by
  let π := FreeGroup.lift (id : G → G)
  have hπ_surj : Function.Surjective π := freeGroup_lift_id_surjective G
  let S : Subgroup (FreeGroup G) := (Subgroup.center G).comap π
  let N : Subgroup (FreeGroup G) := ⁅S, (⊤ : Subgroup (FreeGroup G))⁆
  have ⟨hN_le_R, hN_le_comm⟩ := commutator_center_comap_le_ker_and_commutator (G := G)
  let K₀ := FreeGroup G ⧸ N; let q₀ : FreeGroup G →* K₀ := QuotientGroup.mk' N
  let π₀ : K₀ →* G := QuotientGroup.lift N π hN_le_R
  have hπ₀_surj : Function.Surjective π₀ := fun g ↦
    let ⟨f, hf⟩ := hπ_surj g; ⟨q₀ f, hf ▸ rfl⟩
  let ψ₀ : K₀ →* Group.Abelianization (FreeGroup G) := QuotientGroup.lift N Group.Abelianization.of
    (fun f hf ↦ by
      rw [MonoidHom.mem_ker, ← MonoidHom.mem_ker, Group.Abelianization.ker_of]; exact hN_le_comm hf)
  have hψ₀_ker : ψ₀.ker = _root_.commutator K₀ := by
    rw [← map_commutator_of_surjective (QuotientGroup.mk'_surjective N)]
    ext k; obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective N k
    rw [MonoidHom.mem_ker, show ψ₀ (q₀ f) = Group.Abelianization.of f from rfl,
      ← MonoidHom.mem_ker, Group.Abelianization.ker_of, Subgroup.mem_map]
    refine ⟨fun hf ↦ ⟨f, hf, rfl⟩, ?_⟩; rintro ⟨f', hf', hq⟩
    have hdiff : f'⁻¹ * f ∈ N := (QuotientGroup.eq_one_iff _).mp
      (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← QuotientGroup.mk'_apply,
        ← QuotientGroup.mk'_apply, hq, inv_mul_cancel])
    rw [show f = f' * (f'⁻¹ * f) from (mul_inv_cancel_left f' f).symm]
    exact mul_mem hf' (hN_le_comm hdiff)
  have hS₀_le_center : (Subgroup.center G).comap π₀ ≤ Subgroup.center K₀ := by
    intro k hk; obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective N k
    rw [Subgroup.mem_center_iff]; intro y; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
    have hcomm : ⁅g, f⁆ ∈ N := by
      rw [← commutatorElement_inv]
      exact N.inv_mem (Subgroup.commutator_mem_commutator hk (Subgroup.mem_top g))
    have hq1 : q₀ ⁅g, f⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm
    rwa [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hq1
  obtain ⟨M, hM_le_S₀, hinf_eq, hsup_eq⟩ :=
    hall_exists_splitting_subgroup K₀ π₀ ψ₀ hψ₀_ker hS₀_le_center
  have hM_norm : M.Normal := Subgroup.normal_of_le_center (hM_le_S₀.trans hS₀_le_center)
  let H := K₀ ⧸ M; let q : K₀ →* H := QuotientGroup.mk' M
  have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective M
  have hq_ker : q.ker = M := QuotientGroup.ker_mk' M
  refine ⟨H, inferInstance, isIsoclinic_hall_quotient π₀ hπ₀_surj q hq_surj
    (hq_ker.symm ▸ hM_le_S₀) hS₀_le_center (hq_ker.symm ▸ hinf_eq), ?_⟩
  have hZ_H : Subgroup.center H = ((Subgroup.center G).comap π₀).map q :=
    center_hall_quotient π₀ hπ₀_surj q hq_surj hS₀_le_center (hq_ker.symm ▸ hinf_eq)
  rw [hZ_H, ← hsup_eq, Subgroup.map_le_iff_le_comap, sup_le_iff]
  refine ⟨le_trans inf_le_right ?_, fun m hm ↦ ?_⟩
  · rw [← Subgroup.map_le_iff_le_comap, map_commutator_of_surjective hq_surj]
  · rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff m).mpr hm]
    exact one_mem _

end Group

/-! ### 4. Extraspecial Same-Order Isoclinism -/

namespace IsExtraspecialPGroup

private lemma pow_mod_eq_of_pow_eq {G : Type*} [Group G] {z : G} {p : ℕ} (hz : z ^ p = 1)
    (n : ℕ) : z ^ (n % p) = z ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p]
  rw [pow_add, pow_mul, hz, one_pow, one_mul]

private lemma exists_center_mulEquiv_apply {p : ℕ} [Fact p.Prime]
    {E₁ E₂ : Type*} [Group E₁] [Group E₂]
    (hE₁ : IsExtraspecialPGroup p E₁) (hE₂ : IsExtraspecialPGroup p E₂)
    {z₁ : Subgroup.center E₁} (hz₁ : (z₁ : E₁) ≠ 1)
    {z₂ : Subgroup.center E₂} (hz₂ : (z₂ : E₂) ≠ 1) :
    ∃ e : ↥(Subgroup.center E₁) ≃* ↥(Subgroup.center E₂), e z₁ = z₂ := by
  have hp : p.Prime := Fact.out
  have hfin₁ := hE₁.finite_center
  have hfin₂ := hE₂.finite_center
  obtain ⟨hP₁, hΦ₁, hZ₁, hcard₁⟩ := isExtraspecialPGroup_iff.mp hE₁
  obtain ⟨hP₂, hΦ₂, hZ₂, hcard₂⟩ := isExtraspecialPGroup_iff.mp hE₂
  have hpow₁ : z₁ ^ p = 1 := Subtype.ext (hP₁.pow_prime_eq_one_of_mem_center hΦ₁ hZ₁ z₁.property)
  have hpow₂ : z₂ ^ p = 1 := Subtype.ext (hP₂.pow_prime_eq_one_of_mem_center hΦ₂ hZ₂ z₂.property)
  have hord₁ : orderOf z₁ = p := orderOf_eq_prime hpow₁ (fun h ↦ hz₁ (congrArg Subtype.val h))
  have hord₂ : orderOf z₂ = p := orderOf_eq_prime hpow₂ (fun h ↦ hz₂ (congrArg Subtype.val h))
  have hgen₁ : ∀ w : Subgroup.center E₁, w ∈ Subgroup.zpowers z₁ := fun w ↦
    (Subgroup.eq_top_of_card_eq (Subgroup.zpowers z₁)
      (by rw [Nat.card_zpowers, hord₁, hcard₁])).symm ▸ Subgroup.mem_top w
  have hgen₂ : ∀ w : Subgroup.center E₂, w ∈ Subgroup.zpowers z₂ := fun w ↦
    (Subgroup.eq_top_of_card_eq (Subgroup.zpowers z₂)
      (by rw [Nat.card_zpowers, hord₂, hcard₂])).symm ▸ Subgroup.mem_top w
  let φ : Subgroup.center E₁ →* Subgroup.center E₂ :=
    { toFun := fun w ↦ z₂ ^ TauCeti.cyclicLog z₁ hgen₁ w
      map_one' := by
        have h := TauCeti.cyclicLog_pow z₁ hgen₁ 0
        rw [pow_zero, Nat.zero_mod] at h; rw [h, pow_zero]
      map_mul' := fun a b ↦ by
        rw [TauCeti.cyclicLog_mul, hord₁, pow_mod_eq_of_pow_eq hpow₂, pow_add] }
  let ψ : Subgroup.center E₂ →* Subgroup.center E₁ :=
    { toFun := fun w ↦ z₁ ^ TauCeti.cyclicLog z₂ hgen₂ w
      map_one' := by
        have h := TauCeti.cyclicLog_pow z₂ hgen₂ 0
        rw [pow_zero, Nat.zero_mod] at h; rw [h, pow_zero]
      map_mul' := fun a b ↦ by
        rw [TauCeti.cyclicLog_mul, hord₂, pow_mod_eq_of_pow_eq hpow₁, pow_add] }
  refine ⟨MulEquiv.mk ⟨φ, ψ, fun w ↦ ?_, fun w ↦ ?_⟩ φ.map_mul, ?_⟩
  · change z₁ ^ TauCeti.cyclicLog z₂ hgen₂ (z₂ ^ TauCeti.cyclicLog z₁ hgen₁ w) = w
    rw [TauCeti.cyclicLog_pow, hord₂, pow_mod_eq_of_pow_eq hpow₁, TauCeti.pow_cyclicLog]
  · change z₂ ^ TauCeti.cyclicLog z₁ hgen₁ (z₁ ^ TauCeti.cyclicLog z₂ hgen₂ w) = w
    rw [TauCeti.cyclicLog_pow, hord₁, pow_mod_eq_of_pow_eq hpow₂, TauCeti.pow_cyclicLog]
  · have hlog1 : TauCeti.cyclicLog z₁ hgen₁ z₁ = 1 := by
      have h := TauCeti.cyclicLog_pow z₁ hgen₁ 1
      rwa [pow_one, hord₁, Nat.mod_eq_of_lt hp.one_lt] at h
    change z₂ ^ TauCeti.cyclicLog z₁ hgen₁ z₁ = z₂; rw [hlog1, pow_one]

private lemma map_ofMul_mul_quotCenter {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hG : IsExtraspecialPGroup p G)
    {z : G} (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1)
    {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    (f : let _ := hG.commGroupQuotientCenter; let _ := hG.moduleZModAdditiveQuotientCenter;
      Additive (G ⧸ Subgroup.center G) →ₗ[ZMod p] W)
    (x₁ x₂ : G) :
    f (Additive.ofMul ((x₁ * x₂ : G) : G ⧸ Subgroup.center G)) =
      f (Additive.ofMul (x₁ : G ⧸ Subgroup.center G)) +
        f (Additive.ofMul (x₂ : G ⧸ Subgroup.center G)) := by
  obtain ⟨hP, hΦ, hZ, _⟩ := isExtraspecialPGroup_iff.mp hG
  let _ := hG.commGroupQuotientCenter
  let _ := hG.moduleZModAdditiveQuotientCenter
  let B := hG.commutatorForm hz hz1
  have hB_diff : B (Additive.ofMul ((x₁ * x₂ : G) : G ⧸ Subgroup.center G)) -
      (B (Additive.ofMul (x₁ : G ⧸ Subgroup.center G)) +
        B (Additive.ofMul (x₂ : G ⧸ Subgroup.center G))) = 0 := by
    refine LinearMap.ext fun v ↦ ?_
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul v)
    have hv : v = Additive.ofMul (y : G ⧸ Subgroup.center G) :=
      (ofMul_toMul v).symm.trans (congrArg Additive.ofMul hy.symm)
    rw [hv, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.zero_apply, sub_eq_zero]
    set c₁ := B (Additive.ofMul (x₁ : G ⧸ Subgroup.center G))
      (Additive.ofMul (y : G ⧸ Subgroup.center G))
    set c₂ := B (Additive.ofMul (x₂ : G ⧸ Subgroup.center G))
      (Additive.ofMul (y : G ⧸ Subgroup.center G))
    have hpow_z : z ^ p = 1 := hP.pow_prime_eq_one_of_mem_center hΦ hZ hz
    have hcomm : ⁅x₁ * x₂, y⁆ = z ^ (c₁ + c₂).val := by
      rw [commutatorElement_mul_left_of_commutator_le_center hZ.le,
        ← hG.pow_commutatorForm_val hz hz1 x₁ y, ← hG.pow_commutatorForm_val hz hz1 x₂ y,
        ← pow_add, ZMod.val_add, pow_mod_eq_of_pow_eq hpow_z]
    exact (hG.commutatorForm_eq_iff hz hz1 (x₁ * x₂) y (c₁ + c₂)).mpr hcomm
  rw [← B.map_add, ← B.map_sub] at hB_diff
  have heq : Additive.ofMul ((x₁ * x₂ : G) : G ⧸ Subgroup.center G) =
      (@Additive.addCommGroup _ hG.commGroupQuotientCenter).toAddMonoid.toAdd.add
        (Additive.ofMul (x₁ : G ⧸ Subgroup.center G))
        (Additive.ofMul (x₂ : G ⧸ Subgroup.center G)) := by
    refine (@sub_eq_zero _ (@Additive.addCommGroup _ hG.commGroupQuotientCenter).toAddGroup _ _).mp
      ((hG.nondegenerate_commutatorForm hz hz1).1 _ fun v ↦ ?_)
    exact LinearMap.congr_fun hB_diff v
  rw [heq]
  exact f.map_add _ _

private lemma exists_extraspecial_quotCenterEquiv {p : ℕ} [Fact p.Prime]
    {E₁ E₂ : Type*} [Group E₁] [Group E₂] [Finite E₁] [Finite E₂]
    (hE₁ : IsExtraspecialPGroup p E₁) (hE₂ : IsExtraspecialPGroup p E₂)
    (hcard : Nat.card E₁ = Nat.card E₂)
    {z₁ : Subgroup.center E₁} (hz₁ : (z₁ : E₁) ≠ 1)
    {z₂ : Subgroup.center E₂} (hz₂ : (z₂ : E₂) ≠ 1) :
    ∃ e : (E₁ ⧸ Subgroup.center E₁) ≃* (E₂ ⧸ Subgroup.center E₂),
      ∀ x₁ x₂ y₁ y₂,
        e (x₁ : E₁ ⧸ Subgroup.center E₁) = (y₁ : E₂ ⧸ Subgroup.center E₂) →
        e (x₂ : E₁ ⧸ Subgroup.center E₁) = (y₂ : E₂ ⧸ Subgroup.center E₂) →
        hE₂.commutatorForm z₂.property hz₂ (Additive.ofMul (y₁ : E₂ ⧸ Subgroup.center E₂))
          (Additive.ofMul (y₂ : E₂ ⧸ Subgroup.center E₂)) =
        hE₁.commutatorForm z₁.property hz₁ (Additive.ofMul (x₁ : E₁ ⧸ Subgroup.center E₁))
          (Additive.ofMul (x₂ : E₁ ⧸ Subgroup.center E₁)) := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, _, hcard₁⟩ := isExtraspecialPGroup_iff.mp hE₁
  obtain ⟨_, _, _, hcard₂⟩ := isExtraspecialPGroup_iff.mp hE₂
  let _ := hE₁.commGroupQuotientCenter; let _ := hE₁.moduleZModAdditiveQuotientCenter
  let _ := hE₂.commGroupQuotientCenter; let _ := hE₂.moduleZModAdditiveQuotientCenter
  let B₁ := hE₁.commutatorForm z₁.property hz₁; let B₂ := hE₂.commutatorForm z₂.property hz₂
  obtain ⟨m₁, b₁, hb₁⟩ := (hE₁.isAlt_commutatorForm z₁.property hz₁).exists_basis_toMatrix_eq_J
    (hE₁.nondegenerate_commutatorForm z₁.property hz₁)
  obtain ⟨m₂, b₂, hb₂⟩ := (hE₂.isAlt_commutatorForm z₂.property hz₂).exists_basis_toMatrix_eq_J
    (hE₂.nondegenerate_commutatorForm z₂.property hz₂)
  have hm_eq : m₁ = m₂ := by
    have hq₁ : Nat.card (E₁ ⧸ Subgroup.center E₁) = p ^ (2 * m₁) := by
      rw [← Nat.card_congr Additive.toMul, Module.natCard_eq_pow_finrank (K := ZMod p),
        Nat.card_zmod, Module.finrank_eq_card_basis b₁, Fintype.card_sum, Fintype.card_fin, two_mul]
    have hq₂ : Nat.card (E₂ ⧸ Subgroup.center E₂) = p ^ (2 * m₂) := by
      rw [← Nat.card_congr Additive.toMul, Module.natCard_eq_pow_finrank (K := ZMod p),
        Nat.card_zmod, Module.finrank_eq_card_basis b₂, Fintype.card_sum, Fintype.card_fin, two_mul]
    have hE₁_eq : Nat.card E₁ = p ^ (2 * m₁) * p := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center E₁), hq₁, hcard₁]
    have hE₂_eq : Nat.card E₂ = p ^ (2 * m₂) * p := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center E₂), hq₂, hcard₂]
    have h2m := Nat.pow_right_injective hp.two_le
      (Nat.mul_right_cancel hp.pos (hE₁_eq.symm.trans (hcard.trans hE₂_eq)))
    omega
  subst hm_eq
  let L := b₁.equiv b₂ (Equiv.refl _)
  have hB_mat : (B₂.comp L.toLinearMap L.toLinearMap).toMatrix b₁ = B₁.toMatrix b₁ := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.comp_apply,
      LinearEquiv.coe_toLinearMap, L, Module.Basis.equiv_apply, Equiv.refl_apply]
    rw [← LinearMap.BilinForm.toMatrix_apply b₂ B₂ i j, hb₂, ← hb₁,
      LinearMap.BilinForm.toMatrix_apply]
  have hB_eq : ∀ u v, B₂ (L u) (L v) = B₁ u v := fun u v ↦
    congrArg (fun (B : LinearMap.BilinForm (ZMod p) _) ↦ B u v)
      ((LinearMap.BilinForm.toMatrix b₁).injective hB_mat)
  refine ⟨{
    toFun := fun u ↦ Additive.toMul (L (Additive.ofMul u))
    invFun := fun v ↦ Additive.toMul (L.symm (Additive.ofMul v))
    left_inv := fun u ↦ by simp
    right_inv := fun v ↦ by simp
    map_mul' := fun u₁ u₂ ↦ by
      obtain ⟨x₁, hx₁⟩ := QuotientGroup.mk_surjective u₁
      obtain ⟨x₂, hx₂⟩ := QuotientGroup.mk_surjective u₂
      obtain ⟨y₁, hy₁⟩ := QuotientGroup.mk_surjective (Additive.toMul (L (Additive.ofMul u₁)))
      obtain ⟨y₂, hy₂⟩ := QuotientGroup.mk_surjective (Additive.toMul (L (Additive.ofMul u₂)))
      rw [hy₁.symm, hy₂.symm, ← QuotientGroup.mk_mul, ← hx₁, ← hx₂, ← QuotientGroup.mk_mul]
      have hL₁ : L (Additive.ofMul (x₁ : E₁ ⧸ Subgroup.center E₁)) =
          Additive.ofMul (y₁ : E₂ ⧸ Subgroup.center E₂) := by rw [hx₁, hy₁, ofMul_toMul]
      have hL₂ : L (Additive.ofMul (x₂ : E₁ ⧸ Subgroup.center E₁)) =
          Additive.ofMul (y₂ : E₂ ⧸ Subgroup.center E₂) := by rw [hx₂, hy₂, ofMul_toMul]
      have hgoal : L (Additive.ofMul ((x₁ * x₂ : E₁) : E₁ ⧸ Subgroup.center E₁)) =
          Additive.ofMul ((y₁ * y₂ : E₂) : E₂ ⧸ Subgroup.center E₂) := by
        have hmul₁ := map_ofMul_mul_quotCenter hE₁ z₁.property hz₁ L.toLinearMap x₁ x₂
        have hmul₂ := map_ofMul_mul_quotCenter hE₂ z₂.property hz₂
          (LinearMap.id : Additive (E₂ ⧸ Subgroup.center E₂) →ₗ[ZMod p] _) y₁ y₂
        change L.toLinearMap (Additive.ofMul ((x₁ * x₂ : E₁) : E₁ ⧸ Subgroup.center E₁)) = _
        simp only [LinearMap.id_apply] at hmul₂
        rw [hmul₁, hmul₂]; simp only [LinearEquiv.coe_toLinearMap]; rw [hL₁, hL₂]
      exact congrArg Additive.toMul hgoal },
    fun x₁ x₂ y₁ y₂ hq₁ hq₂ ↦ ?_⟩
  have hL₁ : L (Additive.ofMul (x₁ : E₁ ⧸ Subgroup.center E₁)) =
      Additive.ofMul (y₁ : E₂ ⧸ Subgroup.center E₂) := by simpa using congrArg Additive.ofMul hq₁
  have hL₂ : L (Additive.ofMul (x₂ : E₁ ⧸ Subgroup.center E₁)) =
      Additive.ofMul (y₂ : E₂ ⧸ Subgroup.center E₂) := by simpa using congrArg Additive.ofMul hq₂
  rw [← hL₁, ← hL₂]; exact hB_eq _ _

/-- **Symplectic Isoclinism of Extraspecial $p$-Groups**: any two finite extraspecial $p$-groups
of the same cardinality are isoclinic. -/
theorem isIsoclinic_of_natCard_eq {p : ℕ} [Fact p.Prime] {E₁ E₂ : Type*} [Group E₁] [Group E₂]
    [Finite E₁] [Finite E₂] (hE₁ : IsExtraspecialPGroup p E₁) (hE₂ : IsExtraspecialPGroup p E₂)
    (hcard : Nat.card E₁ = Nat.card E₂) : Group.IsIsoclinic E₁ E₂ := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, _, hZ₁, hcard₁⟩ := isExtraspecialPGroup_iff.mp hE₁
  obtain ⟨_, _, hZ₂, hcard₂⟩ := isExtraspecialPGroup_iff.mp hE₂
  have hfin₁ := hE₁.finite_center; have hfin₂ := hE₂.finite_center
  have hnt₁ : Nontrivial ↥(Subgroup.center E₁) :=
    Finite.one_lt_card_iff_nontrivial.mp (hcard₁.symm ▸ hp.one_lt)
  have hnt₂ : Nontrivial ↥(Subgroup.center E₂) :=
    Finite.one_lt_card_iff_nontrivial.mp (hcard₂.symm ▸ hp.one_lt)
  obtain ⟨z₁, hz₁_ne⟩ := exists_ne (1 : Subgroup.center E₁)
  obtain ⟨z₂, hz₂_ne⟩ := exists_ne (1 : Subgroup.center E₂)
  have hz₁ : (z₁ : E₁) ≠ 1 := fun h ↦ hz₁_ne (Subtype.ext h)
  have hz₂ : (z₂ : E₂) ≠ 1 := fun h ↦ hz₂_ne (Subtype.ext h)
  obtain ⟨quotCenterEquiv, hB_eq⟩ :=
    exists_extraspecial_quotCenterEquiv hE₁ hE₂ hcard hz₁ hz₂
  obtain ⟨centerEquiv, hcenter_z⟩ := exists_center_mulEquiv_apply hE₁ hE₂ hz₁ hz₂
  let commutatorEquiv : _root_.commutator E₁ ≃* _root_.commutator E₂ :=
    (MulEquiv.subgroupCongr hZ₁).trans (centerEquiv.trans (MulEquiv.subgroupCongr hZ₂.symm))
  refine (Group.isIsoclinic_iff _ _).mpr ⟨Group.Isoclinism.ofCommSpec quotCenterEquiv
    commutatorEquiv fun x₁ x₂ y₁ y₂ hq₁ hq₂ ↦ ?_⟩
  let c : ZMod p :=
      hE₁.commutatorForm z₁.property hz₁ (Additive.ofMul (x₁ : E₁ ⧸ Subgroup.center E₁))
    (Additive.ofMul (x₂ : E₁ ⧸ Subgroup.center E₁))
  have hc₁ : ⁅x₁, x₂⁆ = (z₁ : E₁) ^ c.val := (hE₁.pow_commutatorForm_val z₁.property hz₁ x₁ x₂).symm
  have hc₂ : ⁅y₁, y₂⁆ = (z₂ : E₂) ^ c.val := by
    dsimp [c]; rw [← hB_eq x₁ x₂ y₁ y₂ hq₁ hq₂]
    exact (hE₂.pow_commutatorForm_val z₂.property hz₂ y₁ y₂).symm
  have hsub₁ : (⟨⁅x₁, x₂⁆, hZ₁.le (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top x₁) (Subgroup.mem_top x₂))⟩ : Subgroup.center E₁) = z₁ ^ c.val :=
    Subtype.ext hc₁
  have hcomm_eq : commutatorEquiv ⟨⁅x₁, x₂⁆,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x₁) (Subgroup.mem_top x₂)⟩ =
      ⟨(z₂ : E₂) ^ c.val, hZ₂.ge ((Subgroup.center E₂).pow_mem z₂.property c.val)⟩ := by
    apply Subtype.ext
    change ((centerEquiv ⟨⁅x₁, x₂⁆, _⟩ : Subgroup.center E₂) : E₂) = (z₂ : E₂) ^ c.val
    rw [show (⟨⁅x₁, x₂⁆, _⟩ : Subgroup.center E₁) = z₁ ^ c.val from hsub₁, map_pow, hcenter_z]
    rfl
  exact (congrArg Subtype.val hcomm_eq).trans hc₂.symm

end IsExtraspecialPGroup

/-! ### 5. Concrete Positive and Negative Witnesses -/

namespace DihedralGroup

/-- Positive witness: `DihedralGroup 4` ($D_8$) and `QuaternionGroup 2` ($Q_8$) are isoclinic
(while non-isomorphic). -/
theorem isIsoclinic_four_quaternionGroup_two :
    Group.IsIsoclinic (DihedralGroup 4) (QuaternionGroup 2) :=
  IsExtraspecialPGroup.isIsoclinic_of_natCard_eq
    isExtraspecialPGroup_two_dihedralGroup_four isExtraspecialPGroup_two_quaternionGroup_two
    (by rw [DihedralGroup.nat_card, Nat.card_eq_fintype_card, QuaternionGroup.card])

end DihedralGroup

namespace QuaternionGroup

/-- Infinite-isoclinic witness: `QuaternionGroup 2` ($Q_8$) is isoclinic to the infinite group
`QuaternionGroup 2 × Multiplicative ℤ`. -/
theorem isIsoclinic_two_prod_int :
    Group.IsIsoclinic (QuaternionGroup 2) (QuaternionGroup 2 × Multiplicative ℤ) :=
  Group.isIsoclinic_prod_right

end QuaternionGroup

namespace Equiv.Perm

/-- Negative same-order witness: `Equiv.Perm (Fin 3)` ($S_3$, non-abelian of order `6`) is not
isoclinic to `Multiplicative (ZMod 6)` (abelian of order `6`). -/
theorem not_isIsoclinic_fin_three_zmod_six :
    ¬ Group.IsIsoclinic (Equiv.Perm (Fin 3)) (Multiplicative (ZMod 6)) := fun h ↦
  absurd (@mul_comm' (Equiv.Perm (Fin 3)) _ (h.isMulCommutative_iff.mpr inferInstance)
    (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)

end Equiv.Perm

end
