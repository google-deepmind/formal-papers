module

public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import PaperLib.GroupTheory.PGroup.Extraspecial
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Basic
import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Cayley
import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Congruence
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Order.Atoms.Finite
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.GroupTheory.PGroup.ConjugateElements
import TauCeti.GroupTheory.PGroup.Coset
import TauCeti.GroupTheory.PGroup.Extraspecial
import TauCeti.GroupTheory.PGroup.FixedPointSum
import TauCeti.GroupTheory.PGroup.Quotient
import TauCeti.GroupTheory.PGroup.StableChiefSeries

/-!
# Semi-Extraspecial and Ultraspecial $p$-Groups

A finite $p$-group $G$ is *semi-extraspecial* if $Z(G)$ is nontrivial and for every maximal
proper subgroup $N < Z(G)$, the quotient $G / N$ is an extraspecial $p$-group; it is
*ultraspecial* if in addition $[G : Z(G)] = |Z(G)|^2$.

Every finite semi-extraspecial $p$-group ($p$ prime) is non-abelian special ($\Phi(G) = [G, G] =
Z(G)$), so both $Z(G)$ and $G / Z(G)$ are elementary abelian $p$-groups, with $|Z(G)| = p^m$ and
$[G : Z(G)] = p^{2n}$ for positive integers $m, n \ge 1$. Moreover, every non-central element
$a \in G \setminus Z(G)$ satisfies $[G : C_G(a)] = |Z(G)|$ and $[Z(C_G(a)) : Z(G)] \le |Z(G)|$,
and the Beisiegel–Verardi inequality $m \le n$ ($|Z(G)|^2 \le [G : Z(G)]$) holds by evaluating the
Pfaffian polynomial of the commutator alternating matrix pencil over $\mathbb{F}_p$ and applying
Chevalley–Warning.

## Main declarations

* `Group.IsSemiExtraspecialPGroup`, `Group.isSemiExtraspecialPGroup_def`,
  `Group.isSemiExtraspecialPGroup_iff`, `Group.IsSemiExtraspecialPGroup.finite`,
  `Group.IsSemiExtraspecialPGroup.isPGroup`, `Group.IsSemiExtraspecialPGroup.nontrivial_center`,
  `Group.IsSemiExtraspecialPGroup.isExtraspecialPGroup_quotient`,
  `Group.IsSemiExtraspecialPGroup.of_mulEquiv`, `Group.isSemiExtraspecialPGroup_congr`,
  `Group.isSemiExtraspecialPGroup_of_isExtraspecial`.
* `Group.IsUltraspecialPGroup`, `Group.isUltraspecialPGroup_def`,
  `Group.isUltraspecialPGroup_iff`, `Group.IsUltraspecialPGroup.isSemiExtraspecialPGroup`,
  `Group.IsUltraspecialPGroup.index_center_eq_natCard_sq`,
  `Group.IsUltraspecialPGroup.of_mulEquiv`, `Group.isUltraspecialPGroup_congr`.
* `Group.IsSemiExtraspecialPGroup.exists_coatom_center`,
  `Group.IsSemiExtraspecialPGroup.not_isMulCommutative`,
  `Group.IsSemiExtraspecialPGroup.commutator_eq_center`,
  `Group.IsSemiExtraspecialPGroup.frattini_eq_commutator`,
  `Group.IsSemiExtraspecialPGroup.isSpecialPGroup`,
  `Group.IsSemiExtraspecialPGroup.isElemAbelian_center`,
  `Group.IsSemiExtraspecialPGroup.isElemAbelian_quotient_center`.
* `Group.IsSemiExtraspecialPGroup.exists_natCard_index_center`,
  `Group.IsSemiExtraspecialPGroup.isUltraspecialPGroup_iff_exists_rank`,
  `Group.IsSemiExtraspecialPGroup.index_centralizer_eq_natCard_center`,
  `Group.IsSemiExtraspecialPGroup.relIndex_center_map_centralizer_le_natCard_center`,
  `Group.IsSemiExtraspecialPGroup.natCard_center_sq_le_index_center`.
* `Group.isUltraspecialPGroup_of_isExtraspecial_natCard_eq_prime_cube`,
  `Group.isUltraspecialPGroup_heisenbergGroup_field`,
  `Group.isUltraspecialPGroup_heisenbergGroup_zmod`,
  `Group.isUltraspecialPGroup_heisenbergGroup_galoisField`,
  `Group.not_isExtraspecialPGroup_heisenbergGroup_galoisField_two`,
  `Group.isUltraspecialPGroup_two_dihedralGroup_four`,
  `Group.not_isSemiExtraspecialPGroup_two_dihedralGroup_eight`.

## References

* Mark L. Lewis, *A lower bound on the size of maximal abelian subgroups*, arXiv:2402.12221
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

namespace Group

section Defs

/-- A finite group $G$ is a *semi-extraspecial $p$-group* if $G$ is a finite $p$-group with
nontrivial center $Z(G)$ such that $G / N$ is extraspecial for every maximal proper subgroup
$N < Z(G)$. -/
def IsSemiExtraspecialPGroup (p : ℕ) (G : Type*) [Group G] : Prop :=
  Finite G ∧ IsPGroup p G ∧ Nontrivial ↥(Subgroup.center G) ∧
    ∀ N : Subgroup ↥(Subgroup.center G), IsCoatom N →
      let _ : (N.map (Subgroup.center G).subtype).Normal :=
        Subgroup.normal_of_le_center (Subgroup.map_subtype_le N)
      IsExtraspecialPGroup p (G ⧸ N.map (Subgroup.center G).subtype)

/-- Definitional unfolding of `Group.IsSemiExtraspecialPGroup`. -/
theorem isSemiExtraspecialPGroup_def (p : ℕ) (G : Type*) [Group G] :
    IsSemiExtraspecialPGroup p G = (Finite G ∧ IsPGroup p G ∧
      Nontrivial ↥(Subgroup.center G) ∧
      ∀ N : Subgroup ↥(Subgroup.center G), IsCoatom N →
        let _ : (N.map (Subgroup.center G).subtype).Normal :=
          Subgroup.normal_of_le_center (Subgroup.map_subtype_le N)
        IsExtraspecialPGroup p (G ⧸ N.map (Subgroup.center G).subtype)) := (rfl)

/-- A finite semi-extraspecial $p$-group $G$ is *ultraspecial* if $[G : Z(G)] = |Z(G)|^2$. -/
def IsUltraspecialPGroup (p : ℕ) (G : Type*) [Group G] : Prop :=
  IsSemiExtraspecialPGroup p G ∧ (Subgroup.center G).index = Nat.card ↥(Subgroup.center G) ^ 2

/-- Definitional unfolding of `Group.IsUltraspecialPGroup`. -/
theorem isUltraspecialPGroup_def (p : ℕ) (G : Type*) [Group G] :
    IsUltraspecialPGroup p G = (IsSemiExtraspecialPGroup p G ∧
      (Subgroup.center G).index = Nat.card ↥(Subgroup.center G) ^ 2) := (rfl)

variable {p : ℕ} {G H : Type*} [Group G] [Group H]

/-- Characterization of `Group.IsSemiExtraspecialPGroup p G`. -/
@[simp, grind =] theorem isSemiExtraspecialPGroup_iff :
    IsSemiExtraspecialPGroup p G ↔ Finite G ∧ IsPGroup p G ∧ Nontrivial ↥(Subgroup.center G) ∧
      ∀ N : Subgroup ↥(Subgroup.center G), IsCoatom N →
        let _ : (N.map (Subgroup.center G).subtype).Normal :=
          Subgroup.normal_of_le_center (Subgroup.map_subtype_le N)
        IsExtraspecialPGroup p (G ⧸ N.map (Subgroup.center G).subtype) := Iff.rfl

/-- Every semi-extraspecial $p$-group is finite. -/
theorem IsSemiExtraspecialPGroup.finite (hG : IsSemiExtraspecialPGroup p G) : Finite G :=
  hG.1

/-- Every semi-extraspecial $p$-group is a $p$-group. -/
theorem IsSemiExtraspecialPGroup.isPGroup (hG : IsSemiExtraspecialPGroup p G) : IsPGroup p G :=
  hG.2.1

/-- Every semi-extraspecial $p$-group has nontrivial center. -/
theorem IsSemiExtraspecialPGroup.nontrivial_center (hG : IsSemiExtraspecialPGroup p G) :
    Nontrivial ↥(Subgroup.center G) := hG.2.2.1

/-- For any maximal proper subgroup $N < Z(G)$ of a semi-extraspecial $p$-group $G$, the quotient
$G / N$ is extraspecial. -/
theorem IsSemiExtraspecialPGroup.isExtraspecialPGroup_quotient
    (hG : IsSemiExtraspecialPGroup p G) {N : Subgroup ↥(Subgroup.center G)} (hN : IsCoatom N) :
    let _ : (N.map (Subgroup.center G).subtype).Normal :=
      Subgroup.normal_of_le_center (Subgroup.map_subtype_le N)
    IsExtraspecialPGroup p (G ⧸ N.map (Subgroup.center G).subtype) :=
  hG.2.2.2 N hN

/-- Characterization of `Group.IsUltraspecialPGroup p G`. -/
@[simp, grind =] theorem isUltraspecialPGroup_iff :
    IsUltraspecialPGroup p G ↔ IsSemiExtraspecialPGroup p G ∧
      (Subgroup.center G).index = Nat.card ↥(Subgroup.center G) ^ 2 := Iff.rfl

/-- Every ultraspecial $p$-group is semi-extraspecial. -/
theorem IsUltraspecialPGroup.isSemiExtraspecialPGroup (hG : IsUltraspecialPGroup p G) :
    IsSemiExtraspecialPGroup p G := hG.1

/-- Every ultraspecial $p$-group satisfies $[G : Z(G)] = |Z(G)|^2$. -/
theorem IsUltraspecialPGroup.index_center_eq_natCard_sq (hG : IsUltraspecialPGroup p G) :
    (Subgroup.center G).index = Nat.card ↥(Subgroup.center G) ^ 2 := hG.2

private lemma map_center_mulEquiv (e : G ≃* H) :
    (Subgroup.center G).map (e : G →* H) = Subgroup.center H := by
  ext y; rw [Subgroup.mem_map]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, Subgroup.mem_center_iff.mpr fun a ↦
    e.injective (by simpa using Subgroup.mem_center_iff.mp hy (e a)), e.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩; refine Subgroup.mem_center_iff.mpr fun b ↦ ?_
  calc b * e x = e (e.symm b * x) := by simp
    _ = e (x * e.symm b) := by rw [Subgroup.mem_center_iff.mp hx]
    _ = e x * b := by simp

private def centerMulEquiv (e : G ≃* H) :
    ↥(Subgroup.center G) ≃* ↥(Subgroup.center H) where
  toFun z := ⟨e z.val, map_center_mulEquiv e ▸ ⟨z.val, z.property, rfl⟩⟩
  invFun w := ⟨e.symm w.val, map_center_mulEquiv e.symm ▸ ⟨w.val, w.property, rfl⟩⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.val)
  right_inv w := Subtype.ext (e.apply_symm_apply w.val)
  map_mul' z₁ z₂ := Subtype.ext (map_mul e z₁.val z₂.val)

private lemma map_center_map_subtype (e : G ≃* H) (N : Subgroup ↥(Subgroup.center G)) :
    (N.map (Subgroup.center G).subtype).map (e : G →* H) =
      (N.map (centerMulEquiv e : ↥(Subgroup.center G) →* ↥(Subgroup.center H))).map
        (Subgroup.center H).subtype := by
  ext y
  constructor
  · rintro ⟨x, ⟨z, hzN, rfl⟩, rfl⟩
    exact ⟨centerMulEquiv e z, ⟨z, hzN, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨z, hzN, rfl⟩, rfl⟩
    exact ⟨z.val, ⟨z, hzN, rfl⟩, rfl⟩

/-- `Group.IsSemiExtraspecialPGroup` transfers along multiplicative equivalences. -/
theorem IsSemiExtraspecialPGroup.of_mulEquiv (hG : IsSemiExtraspecialPGroup p G)
    (e : G ≃* H) : IsSemiExtraspecialPGroup p H := by
  have _ := hG.finite
  have _ := hG.nontrivial_center
  have hnt : Nontrivial ↥(Subgroup.center H) :=
    (centerMulEquiv e).injective.nontrivial
  refine ⟨Finite.of_equiv G e.toEquiv, hG.isPGroup.of_equiv e, hnt, fun M hM ↦ ?_⟩
  let eZ : ↥(Subgroup.center G) ≃* ↥(Subgroup.center H) := centerMulEquiv e
  let N : Subgroup ↥(Subgroup.center G) := M.comap eZ.toMonoidHom
  have hM_eq : N.map (eZ : ↥(Subgroup.center G) →* ↥(Subgroup.center H)) = M :=
    Subgroup.map_comap_eq_self (by simp [eZ.surjective])
  let eSub : Subgroup ↥(Subgroup.center G) ≃o Subgroup ↥(Subgroup.center H) := eZ.mapSubgroup
  have hN : IsCoatom N := by
    have hM' : IsCoatom (eSub N) := by
      change IsCoatom (N.map eZ.toMonoidHom)
      rwa [show N.map eZ.toMonoidHom = M from hM_eq]
    exact (OrderIso.isCoatom_iff eSub N).mp hM'
  have _ : (N.map (Subgroup.center G).subtype).Normal :=
    Subgroup.normal_of_le_center (Subgroup.map_subtype_le N)
  have _ : (M.map (Subgroup.center H).subtype).Normal :=
    Subgroup.normal_of_le_center (Subgroup.map_subtype_le M)
  have hmap_eq : (N.map (Subgroup.center G).subtype).map (e : G →* H) =
      M.map (Subgroup.center H).subtype :=
    (map_center_map_subtype e N).trans (by rw [hM_eq])
  exact (hG.isExtraspecialPGroup_quotient hN).of_mulEquiv (QuotientGroup.congr _ _ e hmap_eq)

/-- Multiplicative equivalences preserve `Group.IsSemiExtraspecialPGroup`. -/
theorem isSemiExtraspecialPGroup_congr (e : G ≃* H) :
    IsSemiExtraspecialPGroup p G ↔ IsSemiExtraspecialPGroup p H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every finite extraspecial $p$-group ($p$ prime) is semi-extraspecial. -/
theorem isSemiExtraspecialPGroup_of_isExtraspecial [Fact p.Prime] [Finite G]
    (hG : IsExtraspecialPGroup p G) : IsSemiExtraspecialPGroup p G := by
  have hp : p.Prime := Fact.out
  obtain ⟨hGP, -, -, hZcard⟩ := isExtraspecialPGroup_iff.mp hG
  have _ : Finite ↥(Subgroup.center G) := hG.finite_center
  have hnt : Nontrivial ↥(Subgroup.center G) :=
    Finite.one_lt_card_iff_nontrivial.mp (hZcard.symm ▸ hp.one_lt)
  refine ⟨inferInstance, hGP, hnt, fun N hN ↦ ?_⟩
  have hN_bot : N = ⊥ := by
    have hdvd : Nat.card ↥N ∣ p := hZcard ▸ Subgroup.card_subgroup_dvd_card N
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact Subgroup.eq_bot_of_card_eq N h1
    · exact False.elim (hN.1 (Subgroup.eq_top_of_card_eq N (hp'.trans hZcard.symm)))
  have hmap_bot : N.map (Subgroup.center G).subtype = ⊥ := by rw [hN_bot, Subgroup.map_bot]
  have _ : (N.map (Subgroup.center G).subtype).Normal :=
    Subgroup.normal_of_le_center (Subgroup.map_subtype_le N)
  have e : G ≃* (G ⧸ N.map (Subgroup.center G).subtype) :=
    (QuotientGroup.quotientBot.symm).trans (QuotientGroup.quotientMulEquivOfEq hmap_bot.symm)
  exact hG.of_mulEquiv e

/-- `Group.IsUltraspecialPGroup` transfers along multiplicative equivalences. -/
theorem IsUltraspecialPGroup.of_mulEquiv (hG : IsUltraspecialPGroup p G) (e : G ≃* H) :
    IsUltraspecialPGroup p H := by
  refine ⟨hG.isSemiExtraspecialPGroup.of_mulEquiv e, ?_⟩
  have hidx : (Subgroup.center H).index = (Subgroup.center G).index := by
    rw [← map_center_mulEquiv e, Subgroup.index_map_equiv]
  have hcard : Nat.card ↥(Subgroup.center H) = Nat.card ↥(Subgroup.center G) :=
    Nat.card_congr (centerMulEquiv e).symm.toEquiv
  rw [hidx, hcard, hG.index_center_eq_natCard_sq]

/-- Multiplicative equivalences preserve `Group.IsUltraspecialPGroup`. -/
theorem isUltraspecialPGroup_congr (e : G ≃* H) :
    IsUltraspecialPGroup p G ↔ IsUltraspecialPGroup p H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

end Defs

namespace IsSemiExtraspecialPGroup

section Coatoms

variable {p : ℕ} {G : Type*} [Group G]

/-- Every finite semi-extraspecial $p$-group admits at least one maximal proper subgroup
$N < Z(G)$. -/
theorem exists_coatom_center (hG : IsSemiExtraspecialPGroup p G) :
    ∃ N : Subgroup ↥(Subgroup.center G), IsCoatom N := by
  have _ := hG.finite
  have _ := hG.nontrivial_center
  have _ : Finite (Subgroup ↥(Subgroup.center G)) := inferInstance
  have hne : (⊥ : Subgroup ↥(Subgroup.center G)) ≠ ⊤ := bot_ne_top
  obtain ⟨N, hN, -⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup ↥(Subgroup.center G))).resolve_left hne
  exact ⟨N, hN⟩

end Coatoms

section SpecialStructure

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

private lemma map_center_eq_center_quotient (hG : IsSemiExtraspecialPGroup p G)
    {N : Subgroup ↥(Subgroup.center G)} (hN : IsCoatom N)
    [(N.map (Subgroup.center G).subtype).Normal] :
    (Subgroup.center G).map (QuotientGroup.mk' (N.map (Subgroup.center G).subtype)) =
      Subgroup.center (G ⧸ N.map (Subgroup.center G).subtype) := by
  have _ := hG.finite
  let N' : Subgroup G := N.map (Subgroup.center G).subtype
  have hE : IsExtraspecialPGroup p (G ⧸ N') := hG.isExtraspecialPGroup_quotient hN
  obtain ⟨-, -, -, hEZcard⟩ := isExtraspecialPGroup_iff.mp hE
  let π := QuotientGroup.mk' N'
  have hle : (Subgroup.center G).map π ≤ Subgroup.center (G ⧸ N') := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk'_apply N' x, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz x]
  have hNidx : N.index = p :=
    ((hG.isPGroup.to_subgroup (Subgroup.center G)).normal_and_index_eq_prime_of_isCoatom hN).2
  let φ : ↥(Subgroup.center G) →* (G ⧸ N') := π.comp (Subgroup.center G).subtype
  have hker_res : φ.ker = N := by
    ext z
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact ⟨fun ⟨w, hwN, hw⟩ ↦ (Subgroup.center G).subtype_injective hw ▸ hwN,
      fun hzN ↦ ⟨z, hzN, rfl⟩⟩
  have hrange : φ.range = (Subgroup.center G).map π := by
    ext y
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.val, z.property, hz⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, hxy⟩⟩
  have hcard_map : Nat.card ↥((Subgroup.center G).map π) = p := by
    rw [← hrange, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
      hker_res, ← Subgroup.index_eq_card, hNidx]
  exact Subgroup.eq_of_le_of_card_ge hle (hEZcard.trans hcard_map.symm).le

private lemma comap_center_quotient_eq_center (hG : IsSemiExtraspecialPGroup p G)
    {N : Subgroup ↥(Subgroup.center G)} (hN : IsCoatom N)
    [(N.map (Subgroup.center G).subtype).Normal] :
    (Subgroup.center (G ⧸ N.map (Subgroup.center G).subtype)).comap
      (QuotientGroup.mk' (N.map (Subgroup.center G).subtype)) = Subgroup.center G := by
  rw [← map_center_eq_center_quotient hG hN, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
    sup_eq_left.mpr (Subgroup.map_subtype_le N)]

private lemma commutator_le_center_of_ses (hG : IsSemiExtraspecialPGroup p G) :
    commutator G ≤ Subgroup.center G := by
  obtain ⟨N, hN⟩ := hG.exists_coatom_center
  let N' : Subgroup G := N.map (Subgroup.center G).subtype
  have _ : N'.Normal := Subgroup.normal_of_le_center (Subgroup.map_subtype_le N)
  have hE : IsExtraspecialPGroup p (G ⧸ N') := hG.isExtraspecialPGroup_quotient hN
  obtain ⟨-, -, hEZ, -⟩ := isExtraspecialPGroup_iff.mp hE
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro x _ y _
  rw [← comap_center_quotient_eq_center hG hN, Subgroup.mem_comap, map_commutatorElement, ← hEZ]
  exact _root_.commutator_def (G ⧸ N') ▸
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma pow_prime_mem_center_of_ses (hG : IsSemiExtraspecialPGroup p G) (x : G) :
    x ^ p ∈ Subgroup.center G := by
  obtain ⟨N, hN⟩ := hG.exists_coatom_center
  let N' : Subgroup G := N.map (Subgroup.center G).subtype
  have _ : N'.Normal := Subgroup.normal_of_le_center (Subgroup.map_subtype_le N)
  have hE : IsExtraspecialPGroup p (G ⧸ N') := hG.isExtraspecialPGroup_quotient hN
  obtain ⟨hEP, hEΦ, hEZ, -⟩ := isExtraspecialPGroup_iff.mp hE
  rw [← comap_center_quotient_eq_center hG hN, Subgroup.mem_comap, QuotientGroup.mk'_apply,
    QuotientGroup.mk_pow]
  exact hEP.pow_prime_mem_center hEΦ hEZ (x : G ⧸ N')

/-- Every finite semi-extraspecial $p$-group ($p$ prime) is noncommutative. -/
theorem not_isMulCommutative (hG : IsSemiExtraspecialPGroup p G) : ¬ IsMulCommutative G := by
  intro _
  obtain ⟨N, hN⟩ := hG.exists_coatom_center
  let N' : Subgroup G := N.map (Subgroup.center G).subtype
  have _ : N'.Normal := Subgroup.normal_of_le_center (Subgroup.map_subtype_le N)
  have hcommQ : IsMulCommutative (G ⧸ N') :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := N')).mpr
      ((Group.Abelianization.commutator_le_ker (MonoidHom.id G)).trans
        (by rw [MonoidHom.ker_id]; exact bot_le))
  exact (hG.isExtraspecialPGroup_quotient hN).not_isMulCommutative hcommQ

/-- In a finite semi-extraspecial $p$-group ($p$ prime), $[G, G] = Z(G)$. -/
theorem commutator_eq_center (hG : IsSemiExtraspecialPGroup p G) :
    commutator G = Subgroup.center G := by
  have _ := hG.finite
  refine le_antisymm hG.commutator_le_center_of_ses ?_
  by_contra hnot
  have hlt : (commutator G).subgroupOf (Subgroup.center G) < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop ↦ hnot fun z hz ↦ by
      have hz' : (⟨z, hz⟩ : Subgroup.center G) ∈ (commutator G).subgroupOf (Subgroup.center G) :=
        htop.symm ▸ Subgroup.mem_top _
      exact Subgroup.mem_subgroupOf.mp hz'
  have _ : Finite (Subgroup ↥(Subgroup.center G)) := inferInstance
  obtain ⟨N, hN, hle⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left hlt.ne
  let N' : Subgroup G := N.map (Subgroup.center G).subtype
  have _ : N'.Normal := Subgroup.normal_of_le_center (Subgroup.map_subtype_le N)
  have hcomm_le : commutator G ≤ N' := fun c hc ↦
    ⟨⟨c, hG.commutator_le_center_of_ses hc⟩, hle hc, rfl⟩
  have hcommQ : IsMulCommutative (G ⧸ N') :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := N')).mpr hcomm_le
  exact (hG.isExtraspecialPGroup_quotient hN).not_isMulCommutative hcommQ

/-- In a finite semi-extraspecial $p$-group ($p$ prime), $\Phi(G) = [G, G]$. -/
theorem frattini_eq_commutator (hG : IsSemiExtraspecialPGroup p G) :
    frattini G = commutator G := by
  have _ := hG.finite
  rw [hG.isPGroup.frattini_eq_top_agemo_sup_commutator, sup_eq_right]
  refine Subgroup.agemo_le_iff.mpr fun x _ ↦ ?_
  rw [pow_one, hG.commutator_eq_center]
  exact hG.pow_prime_mem_center_of_ses x

/-- Every finite semi-extraspecial $p$-group ($p$ prime) is a special $p$-group. -/
theorem isSpecialPGroup (hG : IsSemiExtraspecialPGroup p G) : IsSpecialPGroup p G :=
  isSpecialPGroup_iff.mpr
    ⟨hG.isPGroup, Or.inr ⟨hG.frattini_eq_commutator, hG.commutator_eq_center⟩⟩

/-- The center $Z(G)$ of a finite semi-extraspecial $p$-group ($p$ prime) is elementary
abelian. -/
theorem isElemAbelian_center (hG : IsSemiExtraspecialPGroup p G) :
    (Subgroup.center G).IsElemAbelian p :=
  have _ := hG.finite
  ⟨inferInstance, fun _ hz ↦
    hG.isPGroup.pow_prime_eq_one_of_mem_center
      hG.frattini_eq_commutator hG.commutator_eq_center hz⟩

/-- The central quotient $G / Z(G)$ of a finite semi-extraspecial $p$-group ($p$ prime) is
elementary abelian. -/
theorem isElemAbelian_quotient_center (hG : IsSemiExtraspecialPGroup p G) :
    (⊤ : Subgroup (G ⧸ Subgroup.center G)).IsElemAbelian p := by
  have _ := hG.finite
  have _ : IsMulCommutative (G ⧸ Subgroup.center G) :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := Subgroup.center G)).mpr
      hG.commutator_eq_center.le
  refine ⟨inferInstance, fun q _ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact hG.isPGroup.pow_prime_mem_center hG.frattini_eq_commutator hG.commutator_eq_center x

end SpecialStructure

section Parameters

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- In a finite semi-extraspecial $p$-group ($p$ prime), $[G : Z(G)] = p^{2n}$, $|Z(G)| = p^m$,
and $|G| = p^{2n + m}$ for some $n, m \ge 1$. -/
theorem exists_natCard_index_center (hG : IsSemiExtraspecialPGroup p G) :
    ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ (Subgroup.center G).index = p ^ (2 * n) ∧
      Nat.card ↥(Subgroup.center G) = p ^ m ∧ Nat.card G = p ^ (2 * n + m) := by
  have _ := hG.finite
  obtain ⟨m, hm_card⟩ := IsPGroup.iff_card.mp (hG.isPGroup.to_subgroup (Subgroup.center G))
  have hm1 : 1 ≤ m := by
    have _ := hG.nontrivial_center
    have hlt : 1 < Nat.card ↥(Subgroup.center G) := Finite.one_lt_card
    rw [hm_card] at hlt
    exact Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ by simp [hm0] at hlt
  obtain ⟨N, hN⟩ := hG.exists_coatom_center
  let N' : Subgroup G := N.map (Subgroup.center G).subtype
  have _ : N'.Normal := Subgroup.normal_of_le_center (Subgroup.map_subtype_le N)
  have hE : IsExtraspecialPGroup p (G ⧸ N') := hG.isExtraspecialPGroup_quotient hN
  obtain ⟨n, hn1, _, hQcard, _⟩ := hE.exists_rank_and_natCard
  let f : G →* (G ⧸ N') ⧸ Subgroup.center (G ⧸ N') :=
    (QuotientGroup.mk' _).comp (QuotientGroup.mk' N')
  have hf_surj : Function.Surjective f :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective N')
  have hf_ker : f.ker = Subgroup.center G := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    exact comap_center_quotient_eq_center hG hN
  let eQ : (G ⧸ Subgroup.center G) ≃* ((G ⧸ N') ⧸ Subgroup.center (G ⧸ N')) :=
    (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
  have hidx : (Subgroup.center G).index = p ^ (2 * n) := by
    rw [Subgroup.index_eq_card, Nat.card_congr eQ.toEquiv, hQcard]
  have hGcard : Nat.card G = p ^ (2 * n + m) := by
    rw [← (Subgroup.center G).card_mul_index, hm_card, hidx, ← pow_add, add_comm]
  exact ⟨n, m, hn1, hm1, hidx, hm_card, hGcard⟩

/-- A finite semi-extraspecial $p$-group ($p$ prime) is ultraspecial if and only if there exists
$n \ge 1$ with $[G : Z(G)] = p^{2n}$, $|Z(G)| = p^n$, and $|G| = p^{3n}$. -/
theorem isUltraspecialPGroup_iff_exists_rank (hG : IsSemiExtraspecialPGroup p G) :
    IsUltraspecialPGroup p G ↔ ∃ n ≥ 1, (Subgroup.center G).index = p ^ (2 * n) ∧
      Nat.card ↥(Subgroup.center G) = p ^ n ∧ Nat.card G = p ^ (3 * n) := by
  have hp : p.Prime := Fact.out
  refine ⟨fun hU ↦ ?_, ?_⟩
  · obtain ⟨n, m, hn1, -, hidx, hZcard, hGcard⟩ := hG.exists_natCard_index_center
    have heq : p ^ (2 * n) = p ^ (2 * m) := by
      rw [← hidx, hU.index_center_eq_natCard_sq, hZcard, ← pow_mul, mul_comm m 2]
    have hnm : n = m := by
      have := Nat.pow_right_injective hp.two_le heq
      omega
    refine ⟨n, hn1, hidx, hnm ▸ hZcard, ?_⟩
    rw [hGcard, ← hnm, show 2 * n + n = 3 * n by omega]
  · rintro ⟨n, -, hidx, hZcard, -⟩
    refine ⟨hG, ?_⟩
    rw [hidx, hZcard, ← pow_mul, mul_comm n 2]

end Parameters

section CommutatorFormAndCoatoms

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

private lemma isMulCommutative_quotient_center (hG : IsSemiExtraspecialPGroup p G) :
    IsMulCommutative (G ⧸ Subgroup.center G) :=
  (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := Subgroup.center G)).mpr
    hG.commutator_eq_center.le

@[instance_reducible]
private def commGroupQuotientCenter (hG : IsSemiExtraspecialPGroup p G) :
    CommGroup (G ⧸ Subgroup.center G) where
  __ := QuotientGroup.Quotient.group (Subgroup.center G)
  mul_comm := fun x y ↦ @mul_comm' _ _ (isMulCommutative_quotient_center hG) x y

@[instance_reducible]
private def modQ (hG : IsSemiExtraspecialPGroup p G) :
    let _ := commGroupQuotientCenter hG
    Module (ZMod p) (Additive (G ⧸ Subgroup.center G)) :=
  let _ := commGroupQuotientCenter hG
  AddCommGroup.zmodModule fun v ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective v.toMul
    rw [← ofMul_toMul v, ← hx]
    have hxpow : (x : G ⧸ Subgroup.center G) ^ p = 1 :=
      hG.isElemAbelian_quotient_center.pow_eq_one (Subgroup.mem_top _)
    change p • Additive.ofMul (x : G ⧸ Subgroup.center G) = 0
    rw [← ofMul_pow]
    exact congrArg Additive.ofMul hxpow

@[instance_reducible]
private def modZ (hG : IsSemiExtraspecialPGroup p G) :
    let _ := hG.isElemAbelian_center.commGroup
    Module (ZMod p) (Additive ↥(Subgroup.center G)) :=
  hG.isElemAbelian_center.moduleZMod

private noncomputable def commutatorBilin (hG : IsSemiExtraspecialPGroup p G) :
    let _ : CommGroup (G ⧸ Subgroup.center G) := commGroupQuotientCenter hG
    let _ : CommGroup ↥(Subgroup.center G) := hG.isElemAbelian_center.commGroup
    let _ : Module (ZMod p) (Additive (G ⧸ Subgroup.center G)) := modQ hG
    let _ : Module (ZMod p) (Additive ↥(Subgroup.center G)) := modZ hG
    Additive (G ⧸ Subgroup.center G) →ₗ[ZMod p]
      Additive (G ⧸ Subgroup.center G) →ₗ[ZMod p] Additive ↥(Subgroup.center G) :=
  let _ : CommGroup (G ⧸ Subgroup.center G) := commGroupQuotientCenter hG
  let _ : CommGroup ↥(Subgroup.center G) := hG.isElemAbelian_center.commGroup
  let _ : Module (ZMod p) (Additive (G ⧸ Subgroup.center G)) := modQ hG
  let _ : Module (ZMod p) (Additive ↥(Subgroup.center G)) := modZ hG
  let hc : commutator G ≤ Subgroup.center G := hG.commutator_eq_center.le
  let qc : (G ⧸ Subgroup.center G) → (G ⧸ Subgroup.center G) → ↥(Subgroup.center G) :=
    Quotient.lift₂ (fun x y : G ↦ ⟨⁅x, y⁆, hc (_root_.commutator_def G ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))⟩)
      fun x₁ y₁ x₂ y₂ hx hy ↦ Subtype.ext <|
        (TauCeti.commutatorElement_mul_mul_of_mem_center
          (QuotientGroup.leftRel_apply.mp hx) (QuotientGroup.leftRel_apply.mp hy)).symm.trans <|
          by rw [mul_inv_cancel_left, mul_inv_cancel_left]
  let cRight (u : Additive (G ⧸ Subgroup.center G)) :
      Additive (G ⧸ Subgroup.center G) →ₗ[ZMod p] Additive ↥(Subgroup.center G) :=
    ({ toFun := fun v ↦ Additive.ofMul (qc u.toMul v.toMul)
       map_zero' := by
         obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective u.toMul
         rw [toMul_zero, ← hx, ← QuotientGroup.mk_one]
         exact congrArg Additive.ofMul (Subtype.ext (commutatorElement_one_right x))
       map_add' := fun v₁ v₂ ↦ by
         rw [toMul_add]
         exact congrArg Additive.ofMul <| Quotient.inductionOn₃ u.toMul v₁.toMul v₂.toMul
           fun x y₁ y₂ ↦ Subtype.ext
             (commutatorElement_mul_right_of_commutator_le_center hc x y₁ y₂) } :
      Additive (G ⧸ Subgroup.center G) →+ Additive ↥(Subgroup.center G)).toZModLinearMap p
  ({ toFun := cRight
     map_zero' := LinearMap.ext fun v ↦ by
       obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective v.toMul
       change cRight 0 v = 0
       dsimp only [cRight]
       rw [AddMonoidHom.coe_toZModLinearMap]
       dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
       rw [toMul_zero, ← hy, ← QuotientGroup.mk_one]
       exact congrArg Additive.ofMul (Subtype.ext (commutatorElement_one_left y))
     map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
       change cRight (u₁ + u₂) v = cRight u₁ v + cRight u₂ v
       dsimp only [cRight]
       simp only [AddMonoidHom.coe_toZModLinearMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
       rw [toMul_add, ← ofMul_mul]
       exact congrArg Additive.ofMul <| Quotient.inductionOn₃ u₁.toMul u₂.toMul v.toMul
         fun x₁ x₂ y ↦ Subtype.ext
           (commutatorElement_mul_left_of_commutator_le_center hc x₁ x₂ y) } :
    Additive (G ⧸ Subgroup.center G) →+
      (Additive (G ⧸ Subgroup.center G) →ₗ[ZMod p]
        Additive ↥(Subgroup.center G))).toZModLinearMap p

private lemma commutatorBilin_apply_mk (hG : IsSemiExtraspecialPGroup p G) :
    let _ : CommGroup (G ⧸ Subgroup.center G) := commGroupQuotientCenter hG
    let _ : CommGroup ↥(Subgroup.center G) := hG.isElemAbelian_center.commGroup
    let _ : Module (ZMod p) (Additive (G ⧸ Subgroup.center G)) := modQ hG
    let _ : Module (ZMod p) (Additive ↥(Subgroup.center G)) := modZ hG
    ∀ x y : G,
      (commutatorBilin hG (Additive.ofMul (x : G ⧸ Subgroup.center G))
        (Additive.ofMul (y : G ⧸ Subgroup.center G))).toMul.val = ⁅x, y⁆ := by
  intro _ _ _ _ x y
  rfl

private lemma commutatorBilin_self (hG : IsSemiExtraspecialPGroup p G) :
    let _ : CommGroup (G ⧸ Subgroup.center G) := commGroupQuotientCenter hG
    let _ : CommGroup ↥(Subgroup.center G) := hG.isElemAbelian_center.commGroup
    let _ : Module (ZMod p) (Additive (G ⧸ Subgroup.center G)) := modQ hG
    let _ : Module (ZMod p) (Additive ↥(Subgroup.center G)) := modZ hG
    ∀ u : Additive (G ⧸ Subgroup.center G), commutatorBilin hG u u = 0 := by
  intro _ _ _ _ u
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective u.toMul
  rw [← ofMul_toMul u, ← hx]
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [commutatorBilin_apply_mk, commutatorElement_self]
  rfl

private def zmodLinearMapKerSubgroup {Z : Type*} [CommGroup Z] [Module (ZMod p) (Additive Z)]
    (lam : Additive Z →ₗ[ZMod p] ZMod p) : Subgroup Z where
  carrier := {z | lam (Additive.ofMul z) = 0}
  one_mem' := by change lam (Additive.ofMul 1) = 0; rw [ofMul_one, map_zero]
  mul_mem' := fun {z₁ z₂} hz₁ hz₂ ↦ by
    change lam (Additive.ofMul z₁) = 0 at hz₁
    change lam (Additive.ofMul z₂) = 0 at hz₂
    change lam (Additive.ofMul (z₁ * z₂)) = 0
    rw [ofMul_mul, map_add, hz₁, hz₂, add_zero]
  inv_mem' := fun {z} hz ↦ by
    change lam (Additive.ofMul z) = 0 at hz
    change lam (Additive.ofMul z⁻¹) = 0
    rw [ofMul_inv, map_neg, hz, neg_zero]

private lemma isCoatom_ker_zmodLinearMap {Z : Type*} [CommGroup Z] [Module (ZMod p) (Additive Z)]
    {lam : Additive Z →ₗ[ZMod p] ZMod p} (hlam : lam ≠ 0) :
    IsCoatom (zmodLinearMapKerSubgroup lam) := by
  let N := zmodLinearMapKerSubgroup lam
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, lam w₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hlam (LinearMap.ext h0)
  have hN_ne_top : N ≠ ⊤ := fun htop ↦ by
    have hz : Additive.toMul w₀ ∈ N := htop.symm ▸ Subgroup.mem_top _
    change lam (Additive.ofMul (Additive.toMul w₀)) = 0 at hz
    rw [ofMul_toMul] at hz
    exact hw₀ hz
  refine ⟨hN_ne_top, fun K hNK ↦ ?_⟩
  obtain ⟨y, hyK, hyN⟩ : ∃ y ∈ K, y ∉ N := by
    by_contra hle
    push Not at hle
    exact hNK.ne (le_antisymm hNK.le fun x hx ↦ by_contra fun hxN ↦ hxN (hle x hx))
  have hly : lam (Additive.ofMul y) ≠ 0 := hyN
  rw [Subgroup.eq_top_iff']
  intro z
  let t : ZMod p := lam (Additive.ofMul z) * (lam (Additive.ofMul y))⁻¹
  have hrem : z * y⁻¹ ^ t.val ∈ N := by
    change lam (Additive.ofMul (z * y⁻¹ ^ t.val)) = 0
    rw [ofMul_mul, map_add, ofMul_pow, ← Nat.cast_smul_eq_nsmul (ZMod p),
      map_smul, ZMod.natCast_zmod_val, ofMul_inv, map_neg, smul_eq_mul, mul_neg]
    dsimp only [t]
    rw [mul_assoc, inv_mul_cancel₀ hly, mul_one, add_neg_cancel]
  have hzw : z = (z * y⁻¹ ^ t.val) * y ^ t.val := by
    rw [mul_assoc, inv_pow, inv_mul_cancel, mul_one]
  rw [hzw]
  exact K.mul_mem (hNK.le hrem) (K.pow_mem hyK t.val)

private lemma separatingLeft_comp_commutatorBilin (hG : IsSemiExtraspecialPGroup p G) :
    let _ : CommGroup (G ⧸ Subgroup.center G) := commGroupQuotientCenter hG
    let _ : CommGroup ↥(Subgroup.center G) := hG.isElemAbelian_center.commGroup
    let _ : Module (ZMod p) (Additive (G ⧸ Subgroup.center G)) := modQ hG
    let _ : Module (ZMod p) (Additive ↥(Subgroup.center G)) := modZ hG
    ∀ {lam : Additive ↥(Subgroup.center G) →ₗ[ZMod p] ZMod p}, lam ≠ 0 →
      ((commutatorBilin hG).compr₂ lam).SeparatingLeft := by
  intro _ _ _ _ lam hlam
  let N := zmodLinearMapKerSubgroup lam
  have hN : IsCoatom N := isCoatom_ker_zmodLinearMap (p := p) hlam
  let N' : Subgroup G := N.map (Subgroup.center G).subtype
  have _ : N'.Normal := Subgroup.normal_of_le_center (Subgroup.map_subtype_le N)
  let π := QuotientGroup.mk' N'
  intro u hu
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective u.toMul
  have hx_cent : π x ∈ Subgroup.center (G ⧸ N') := by
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk'_apply N' y]
    apply (commutatorElement_eq_one_iff_mul_comm.mp _).symm
    rw [← map_commutatorElement, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    have h0 := hu (Additive.ofMul (y : G ⧸ Subgroup.center G))
    rw [LinearMap.compr₂_apply, ← ofMul_toMul u, ← hx] at h0
    let cxy : ↥(Subgroup.center G) := ⟨⁅x, y⁆, hG.commutator_eq_center.le
      (_root_.commutator_def G ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top x)
        (Subgroup.mem_top y))⟩
    have hce : (commutatorBilin hG (Additive.ofMul (x : G ⧸ Subgroup.center G))
        (Additive.ofMul (y : G ⧸ Subgroup.center G))) = Additive.ofMul cxy := by
      apply Additive.toMul.injective
      apply Subtype.ext
      exact commutatorBilin_apply_mk hG x y
    rw [hce] at h0
    exact ⟨cxy, h0, rfl⟩
  dsimp only [π] at hx_cent
  rw [← Subgroup.mem_comap, comap_center_quotient_eq_center hG hN] at hx_cent
  rw [← ofMul_toMul u, ← hx, (QuotientGroup.eq_one_iff x).mpr hx_cent, ofMul_one]

end CommutatorFormAndCoatoms

section Centralizers

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- For every non-central element $a \in G \setminus Z(G)$ of a finite semi-extraspecial $p$-group
($p$ prime), $[G : C_G(a)] = |Z(G)|$. -/
theorem index_centralizer_eq_natCard_center (hG : IsSemiExtraspecialPGroup p G)
    {a : G} (ha : a ∉ Subgroup.center G) :
    (Subgroup.centralizer ({a} : Set G)).index = Nat.card ↥(Subgroup.center G) := by
  have _ := hG.finite
  have hc : commutator G ≤ Subgroup.center G := hG.commutator_eq_center.le
  let φ : G →* Subgroup.center G :=
    { toFun := fun x ↦ ⟨⁅a, x⁆, hc (_root_.commutator_def G ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top x))⟩
      map_one' := Subtype.ext (commutatorElement_one_right a)
      map_mul' := fun x y ↦ Subtype.ext
        (commutatorElement_mul_right_of_commutator_le_center hc a x y) }
  have hker : φ.ker = Subgroup.centralizer ({a} : Set G) := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_singleton_iff, Subtype.ext_iff,
      OneMemClass.coe_one]
    change ⁅a, x⁆ = 1 ↔ x * a = a * x
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact eq_comm
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top]
    by_contra hne
    have _ : Finite (Subgroup ↥(Subgroup.center G)) := inferInstance
    obtain ⟨N, hN, hle⟩ := (IsCoatomic.eq_top_or_exists_le_coatom φ.range).resolve_left hne
    let N' : Subgroup G := N.map (Subgroup.center G).subtype
    have _ : N'.Normal := Subgroup.normal_of_le_center (Subgroup.map_subtype_le N)
    let π := QuotientGroup.mk' N'
    have ha_cent : π a ∈ Subgroup.center (G ⧸ N') := by
      rw [Subgroup.mem_center_iff]
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← QuotientGroup.mk'_apply N' x]
      apply (commutatorElement_eq_one_iff_mul_comm.mp _).symm
      rw [← map_commutatorElement, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact ⟨φ x, hle ⟨x, rfl⟩, rfl⟩
    dsimp only [π] at ha_cent
    rw [← Subgroup.mem_comap, comap_center_quotient_eq_center hG hN] at ha_cent
    exact ha ha_cent
  rw [← hker, Subgroup.index_eq_card]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv

/-- For every non-central element $a \in G \setminus Z(G)$ of a finite semi-extraspecial $p$-group
($p$ prime), $[Z(C_G(a)) : Z(G)] \le |Z(G)|$. -/
theorem relIndex_center_map_centralizer_le_natCard_center (hG : IsSemiExtraspecialPGroup p G)
    {a : G} (ha : a ∉ Subgroup.center G) :
    (Subgroup.center G).relIndex
      ((Subgroup.center (Subgroup.centralizer ({a} : Set G))).map
        (Subgroup.centralizer ({a} : Set G)).subtype) ≤ Nat.card ↥(Subgroup.center G) := by
  have _ := hG.finite
  let C := Subgroup.centralizer ({a} : Set G)
  let ZC := (Subgroup.center C).map C.subtype
  have hZ_le_C : Subgroup.center G ≤ C := fun z hz ↦
    Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_center_iff.mp hz a).symm
  let Q := G ⧸ Subgroup.center G
  let instCommQ : CommGroup Q := commGroupQuotientCenter hG
  let instCommZ : CommGroup ↥(Subgroup.center G) := hG.isElemAbelian_center.commGroup
  let V := Additive Q
  let WZ := Additive ↥(Subgroup.center G)
  let instModV : Module (ZMod p) V := modQ hG
  let instModWZ : Module (ZMod p) WZ := modZ hG
  let c := commutatorBilin hG
  have _ : Nontrivial WZ := hG.nontrivial_center
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : WZ)
  obtain ⟨lamAdd, hlamAdd⟩ := TauCeti.exists_addMonoidHom_zmod_apply_ne_zero
    (ZModModule.char_nsmul_eq_zero p) hz₀
  let lam : WZ →ₗ[ZMod p] ZMod p := lamAdd.toZModLinearMap p
  have hlam : lam ≠ 0 := fun h ↦ hlamAdd (by
    have h0 := DFunLike.congr_fun h z₀
    rw [LinearMap.zero_apply] at h0
    exact h0)
  let B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p := c.compr₂ lam
  have hSep : B.SeparatingLeft := separatingLeft_comp_commutatorBilin hG hlam
  let WC : Submodule (ZMod p) V :=
    { carrier := {v : V | ∃ y ∈ C, v = Additive.ofMul (y : Q)}
      zero_mem' := ⟨1, C.one_mem, by simp [ofMul_one]⟩
      add_mem' := by
        rintro _ _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩
        exact ⟨y₁ * y₂, C.mul_mem hy₁ hy₂, by simp [ofMul_mul]⟩
      smul_mem' := by
        rintro k _ ⟨y, hy, rfl⟩
        refine ⟨y ^ k.val, C.pow_mem hy k.val, ?_⟩
        have hk : (k.val : ZMod p) = k := ZMod.natCast_zmod_val k
        calc k • Additive.ofMul (y : Q)
            = (k.val : ZMod p) • Additive.ofMul (y : Q) := by rw [hk]
          _ = k.val • Additive.ofMul (y : Q) := Nat.cast_smul_eq_nsmul (ZMod p) k.val _
          _ = Additive.ofMul ((y ^ k.val : G) : Q) := by rw [← ofMul_pow, QuotientGroup.mk_pow] }
  have horth : ∀ u : ZC, ∀ w ∈ WC, B (Additive.ofMul (u.val : Q)) w = 0 := by
    rintro ⟨u, ⟨⟨u', hu'⟩, huZ, rfl⟩⟩ w ⟨y, hy, rfl⟩
    have hcomm_u : (⟨u', hu'⟩ : C) * ⟨y, hy⟩ = ⟨y, hy⟩ * ⟨u', hu'⟩ :=
      (Subgroup.mem_center_iff.mp huZ ⟨y, hy⟩).symm
    have hcomm_G : ⁅u', y⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (congrArg Subtype.val hcomm_u)
    have hcu : c (Additive.ofMul (u' : Q)) (Additive.ofMul (y : Q)) = 0 := by
      apply Additive.toMul.injective
      apply Subtype.ext
      change (c (Additive.ofMul (u' : Q)) (Additive.ofMul (y : Q))).toMul.val = (1 : G)
      rw [commutatorBilin_apply_mk, hcomm_G]
    change lam (c (Additive.ofMul (u' : Q)) (Additive.ofMul (y : Q))) = 0
    rw [hcu, map_zero]
  let liftFn (u : ZC) : Module.Dual (ZMod p) (V ⧸ WC) :=
    WC.liftQ (B (Additive.ofMul (u.val : Q))) fun w hw ↦ by
      rw [LinearMap.mem_ker]
      exact horth u w hw
  let Φ : ↥ZC →* Multiplicative (Module.Dual (ZMod p) (V ⧸ WC)) :=
    { toFun := fun u ↦ Multiplicative.ofAdd (liftFn u)
      map_one' := by
        apply Multiplicative.toAdd.injective
        ext v
        change liftFn 1 (WC.mkQ v) = 0
        simp [liftFn, ofMul_one, map_zero]
      map_mul' := fun u₁ u₂ ↦ by
        apply Multiplicative.toAdd.injective
        ext v
        change liftFn (u₁ * u₂) (WC.mkQ v) = liftFn u₁ (WC.mkQ v) + liftFn u₂ (WC.mkQ v)
        simp [liftFn, QuotientGroup.mk_mul, ofMul_mul, map_add] }
  have hker_Φ : Φ.ker = (Subgroup.center G).subgroupOf ZC := by
    ext ⟨u, hu⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    refine ⟨fun h ↦ ?_, fun huZ ↦ ?_⟩
    · have hB0 : ∀ v : V, B (Additive.ofMul (u : Q)) v = 0 := fun v ↦ by
        have hv : liftFn ⟨u, hu⟩ (WC.mkQ v) = 0 := by
          have := congrArg Multiplicative.toAdd h
          exact DFunLike.congr_fun this (WC.mkQ v)
        simpa [liftFn] using hv
      have hq1 : (u : Q) = 1 := Additive.ofMul.injective (hSep _ hB0)
      exact (QuotientGroup.eq_one_iff u).mp hq1
    · apply Multiplicative.toAdd.injective
      ext v
      have hq1 : (u : Q) = 1 := (QuotientGroup.eq_one_iff u).mpr huZ
      change liftFn ⟨u, hu⟩ (WC.mkQ v) = 0
      simp [liftFn, hq1, ofMul_one, map_zero]
  have hcard_dual : Nat.card (Module.Dual (ZMod p) (V ⧸ WC)) = Nat.card (V ⧸ WC) :=
    (AddEquiv.refl (ZMod p)).natCard_linearMap_zmod
  let gMap : G →* Multiplicative (V ⧸ WC) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (WC.mkQ (Additive.ofMul (g : Q)))
      map_one' := by simp [ofMul_one]
      map_mul' := fun x y ↦ by
        apply Multiplicative.toAdd.injective
        simp [QuotientGroup.mk_mul, ofMul_mul, map_add] }
  have hg_surj : Function.Surjective gMap := fun q ↦ by
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective WC q.toAdd
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective v.toMul
    refine ⟨g, Multiplicative.toAdd.injective ?_⟩
    rw [show gMap g = Multiplicative.ofAdd (WC.mkQ (Additive.ofMul (g : Q))) from rfl,
      toAdd_ofAdd, hg, ofMul_toMul]
    exact hv
  have hg_ker : gMap.ker = C := by
    ext x
    rw [MonoidHom.mem_ker]
    refine ⟨fun hx ↦ ?_, fun hx ↦ Multiplicative.toAdd.injective (by
      simpa [gMap] using (Submodule.Quotient.mk_eq_zero WC).mpr ⟨x, hx, rfl⟩)⟩
    have hxW : Additive.ofMul (x : Q) ∈ WC :=
      (Submodule.Quotient.mk_eq_zero WC).mp (congrArg Multiplicative.toAdd hx)
    obtain ⟨y, hyC, hy_eq⟩ := hxW
    have hq_eq : (y : Q) = (x : Q) := Additive.ofMul.injective hy_eq.symm
    have hyx : y⁻¹ * x ∈ Subgroup.center G :=
      (QuotientGroup.eq_one_iff _).mp (by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq_eq, inv_mul_cancel])
    rw [← mul_inv_cancel_left y x]
    exact C.mul_mem hyC (hZ_le_C hyx)
  have hcard_VW : Nat.card (V ⧸ WC) = Nat.card ↥(Subgroup.center G) := by
    rw [← Nat.card_congr Multiplicative.toAdd,
      ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective gMap hg_surj).toEquiv,
      hg_ker, ← Subgroup.index_eq_card, hG.index_centralizer_eq_natCard_center ha]
  have hrel : (Subgroup.center G).relIndex ZC = Nat.card ↥(Φ.range) := by
    rw [Subgroup.relIndex, ← hker_Φ, Subgroup.index_ker]
  rw [hrel]
  have _ : Finite (V ⧸ WC) := Finite.of_surjective (fun g : G ↦ WC.mkQ (Additive.ofMul (g : Q)))
    fun q ↦ by
      obtain ⟨g, hg⟩ := hg_surj (Multiplicative.ofAdd q)
      exact ⟨g, congrArg Multiplicative.toAdd hg⟩
  have _ : Finite (Module.Dual (ZMod p) (V ⧸ WC)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_dual, hcard_VW]; exact Nat.card_pos.ne')
  have _ : Finite (Multiplicative (Module.Dual (ZMod p) (V ⧸ WC))) :=
    inferInstanceAs (Finite (Module.Dual (ZMod p) (V ⧸ WC)))
  have hle_cod : Nat.card ↥Φ.range ≤
      Nat.card (Multiplicative (Module.Dual (ZMod p) (V ⧸ WC))) :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card Φ.range)
  simpa [Nat.card_congr Multiplicative.toAdd, hcard_dual, hcard_VW] using hle_cod

end Centralizers

section BeisiegelVerardi

private lemma totalDegree_pfaffian_le {K σ : Type*} [CommRing K] :
    ∀ (n : ℕ) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) (MvPolynomial σ K)),
      (∀ i j, (M i j).totalDegree ≤ 1) → M.pfaffian.totalDegree ≤ n
  | 0, M, _ => by
    rw [Matrix.pfaffian_zero_dim, MvPolynomial.totalDegree_one]
  | n + 1, M, hM => by
    rw [Matrix.pfaffian_succ]
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    have hsub : ((M.submatrix (Fin.succ ∘ j.succAbove)
        (Fin.succ ∘ j.succAbove)).pfaffian).totalDegree ≤ n :=
      totalDegree_pfaffian_le n _ fun i' j' ↦ hM _ _
    have hsign : ((-1 : MvPolynomial σ K) ^ (j : ℕ)).totalDegree ≤ 0 := by
      have h1 : (-1 : MvPolynomial σ K) ^ (j : ℕ) = MvPolynomial.C ((-1 : K) ^ (j : ℕ)) := by
        simp
      rw [h1, MvPolynomial.totalDegree_C]
    calc ((-1 : MvPolynomial σ K) ^ (j : ℕ) * M 0 j.succ *
          (M.submatrix (Fin.succ ∘ j.succAbove) (Fin.succ ∘ j.succAbove)).pfaffian).totalDegree
        ≤ ((-1 : MvPolynomial σ K) ^ (j : ℕ) * M 0 j.succ).totalDegree +
            (M.submatrix (Fin.succ ∘ j.succAbove)
              (Fin.succ ∘ j.succAbove)).pfaffian.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ ((-1 : MvPolynomial σ K) ^ (j : ℕ)).totalDegree + (M 0 j.succ).totalDegree + n :=
          add_le_add (MvPolynomial.totalDegree_mul _ _) hsub
      _ ≤ 0 + 1 + n := add_le_add (add_le_add hsign (hM 0 j.succ)) le_rfl
      _ = n + 1 := by omega

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- **Beisiegel–Verardi inequality**: in a finite semi-extraspecial $p$-group ($p$ prime),
$|Z(G)|^2 \le [G : Z(G)]$, i.e., if $|Z(G)| = p^m$ and $[G : Z(G)] = p^{2n}$ then $m \le n$. -/
theorem natCard_center_sq_le_index_center (hG : IsSemiExtraspecialPGroup p G) :
    Nat.card ↥(Subgroup.center G) ^ 2 ≤ (Subgroup.center G).index := by
  classical
  have _ := hG.finite
  have hp : p.Prime := Fact.out
  obtain ⟨n, m, hn1, hm1, hidx, hZcard, -⟩ := hG.exists_natCard_index_center
  rw [hZcard, hidx, ← pow_mul, mul_comm m 2]
  refine Nat.pow_le_pow_right hp.pos (by
    by_contra hlt
    have hnm : n < m := by omega
    let Q := G ⧸ Subgroup.center G
    let instCommQ : CommGroup Q := commGroupQuotientCenter hG
    let instCommZ : CommGroup ↥(Subgroup.center G) := hG.isElemAbelian_center.commGroup
    let V := Additive Q
    let W := Additive ↥(Subgroup.center G)
    let instModV : Module (ZMod p) V := modQ hG
    let instModW : Module (ZMod p) W := modZ hG
    have _ : Finite V := inferInstanceAs (Finite Q)
    have _ : Finite W := inferInstanceAs (Finite ↥(Subgroup.center G))
    have _ : Module.Finite (ZMod p) V := Module.Finite.of_finite
    have _ : Module.Finite (ZMod p) W := Module.Finite.of_finite
    have hdimV : Module.finrank (ZMod p) V = 2 * n := by
      have hcardV : Nat.card V = p ^ Module.finrank (ZMod p) V := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := V), Nat.card_zmod]
      have hpow : p ^ Module.finrank (ZMod p) V = p ^ (2 * n) := by
        rw [← hcardV, Nat.card_congr Additive.toMul, ← Subgroup.index_eq_card, hidx]
      exact Nat.pow_right_injective hp.two_le hpow
    have hdimW : Module.finrank (ZMod p) W = m := by
      have hcardW : Nat.card W = p ^ Module.finrank (ZMod p) W := by
        rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := W), Nat.card_zmod]
      have hpow : p ^ Module.finrank (ZMod p) W = p ^ m := by
        rw [← hcardW, Nat.card_congr Additive.toMul, hZcard]
      exact Nat.pow_right_injective hp.two_le hpow
    let bV : Module.Basis (Fin (2 * n)) (ZMod p) V :=
      Module.finBasisOfFinrankEq (ZMod p) V hdimV
    let bW : Module.Basis (Fin m) (ZMod p) W :=
      Module.finBasisOfFinrankEq (ZMod p) W hdimW
    let c := commutatorBilin hG
    let B (k : Fin m) : LinearMap.BilinForm (ZMod p) V := c.compr₂ (bW.coord k)
    have hB_alt : ∀ k : Fin m, (B k).IsAlt := fun k u ↦ by
      change (bW.coord k) (c u u) = 0
      rw [commutatorBilin_self, map_zero]
    let A (k : Fin m) : Matrix (Fin (2 * n)) (Fin (2 * n)) (ZMod p) :=
      LinearMap.BilinForm.toMatrix bV (B k)
    let M : Matrix (Fin (2 * n)) (Fin (2 * n)) (MvPolynomial (Fin m) (ZMod p)) :=
      Matrix.of fun i j ↦ ∑ k : Fin m, MvPolynomial.C (A k i j) * MvPolynomial.X k
    let P : MvPolynomial (Fin m) (ZMod p) := M.pfaffian
    have hM_deg : ∀ i j, (M i j).totalDegree ≤ 1 := fun i j ↦ by
      dsimp only [M, Matrix.of_apply]
      exact MvPolynomial.totalDegree_finsetSum_le fun k _ ↦ by
        calc (MvPolynomial.C (A k i j) * MvPolynomial.X k).totalDegree
            ≤ (MvPolynomial.C (A k i j)).totalDegree +
                (MvPolynomial.X k : MvPolynomial (Fin m) (ZMod p)).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ = 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
    have hP_deg : P.totalDegree ≤ n := totalDegree_pfaffian_le n M hM_deg
    have hP_eval : ∀ α : Fin m → ZMod p,
        MvPolynomial.eval α P = (∑ k : Fin m, α k • A k).pfaffian := fun α ↦ by
      rw [show MvPolynomial.eval α P = (M.map (MvPolynomial.eval α)).pfaffian from
        RingHom.map_pfaffian (MvPolynomial.eval α) M]
      congr 1; ext i j
      simp [M, Matrix.sum_apply, mul_comm]
    have hzero : MvPolynomial.eval (0 : Fin m → ZMod p) P = 0 := by
      rw [hP_eval]
      have h0 : (∑ k : Fin m, (0 : Fin m → ZMod p) k • A k) = 0 := by simp
      rw [h0]
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      subst hr
      exact Matrix.pfaffian_zero_succ r
    have hnonzero : ∀ α : Fin m → ZMod p, α ≠ 0 → MvPolynomial.eval α P ≠ 0 := fun α hα ↦ by
      let Bα : LinearMap.BilinForm (ZMod p) V := ∑ k : Fin m, α k • B k
      have hBα_alt : Bα.IsAlt := fun u ↦ by
        simp only [Bα, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hB_alt k u, mul_zero]
      have hmat : LinearMap.BilinForm.toMatrix bV Bα = ∑ k : Fin m, α k • A k := by
        ext i j
        simp [Bα, A, LinearMap.BilinForm.toMatrix_apply, Matrix.sum_apply]
      let lam : W →ₗ[ZMod p] ZMod p := ∑ k : Fin m, α k • bW.coord k
      have hBα_eq : Bα = c.compr₂ lam := by
        ext u v
        simp [Bα, B, lam, LinearMap.sum_apply]
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin m, α k₀ ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hα (funext h0)
      have hlam : lam ≠ 0 := fun h0 ↦ by
        have hv := DFunLike.congr_fun h0 (bW k₀)
        have hval : lam (bW k₀) = α k₀ := by
          simp [lam, LinearMap.sum_apply, bW.coord_apply, bW.repr_self, Finsupp.single_apply]
        exact hk₀ (hval.symm.trans hv)
      have hSep : Bα.SeparatingLeft := by
        rw [hBα_eq]
        exact separatingLeft_comp_commutatorBilin hG hlam
      have hnd : Bα.Nondegenerate := LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft hSep
      have hdet : (∑ k : Fin m, α k • A k).det ≠ 0 := by
        rw [← hmat]
        exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bV).mp hnd
      have hskew : Matrix.transpose (∑ k : Fin m, α k • A k) = -(∑ k : Fin m, α k • A k) := by
        rw [← hmat]
        ext i j
        simp only [Matrix.transpose_apply, Matrix.neg_apply, LinearMap.BilinForm.toMatrix_apply]
        exact (hBα_alt.neg_eq (bV i) (bV j)).symm
      have hdiag : ∀ i, (∑ k : Fin m, α k • A k) i i = 0 := fun i ↦ by
        rw [← hmat, LinearMap.BilinForm.toMatrix_apply]
        exact hBα_alt (bV i)
      have hsq := Matrix.pfaffian_sq_eq_det hskew hdiag
      rw [hP_eval]
      intro hpf0
      rw [hpf0, zero_pow two_ne_zero] at hsq
      exact hdet hsq.symm
    have huniq : Unique {α : Fin m → ZMod p // MvPolynomial.eval α P = 0} :=
      { default := ⟨0, hzero⟩
        uniq := fun ⟨α, hα⟩ ↦ Subtype.ext (by_contra fun hne ↦ hnonzero α hne hα) }
    have hdvd := _root_.char_dvd_card_solutions (K := ZMod p) (σ := Fin m) p
      (by rw [Fintype.card_fin]; exact hP_deg.trans_lt hnm)
    rw [Fintype.card_unique] at hdvd
    exact hp.ne_one (Nat.dvd_one.mp hdvd))

end BeisiegelVerardi

end IsSemiExtraspecialPGroup

section Witnesses

/-- Every extraspecial $p$-group ($p$ prime) of order $p^3$ is ultraspecial. -/
theorem isUltraspecialPGroup_of_isExtraspecial_natCard_eq_prime_cube {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hG : IsExtraspecialPGroup p G) (hcard : Nat.card G = p ^ 3) :
    IsUltraspecialPGroup p G := by
  have hp : p.Prime := Fact.out
  have _ : Finite G := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero 3 hp.ne_zero)
  obtain ⟨-, -, -, hZcard⟩ := isExtraspecialPGroup_iff.mp hG
  refine ⟨isSemiExtraspecialPGroup_of_isExtraspecial hG, ?_⟩
  have hmul := (Subgroup.center G).card_mul_index
  rw [hZcard, hcard] at hmul
  have hidx : (Subgroup.center G).index = p ^ 2 :=
    Nat.mul_left_cancel hp.pos (hmul.trans (by ring))
  rw [hidx, hZcard]

/-- For every prime $p$ and every finite field $K$ of characteristic $p$, the Heisenberg group
`TauCeti.HeisenbergGroup K` is an ultraspecial $p$-group. -/
theorem isUltraspecialPGroup_heisenbergGroup_field {p : ℕ} [Fact p.Prime]
    (K : Type*) [Field K] [Finite K] [CharP K p] :
    IsUltraspecialPGroup p (TauCeti.HeisenbergGroup K) := by
  have hp : p.Prime := Fact.out
  let _ := Fintype.ofFinite K
  let G := TauCeti.HeisenbergGroup K
  obtain ⟨k, _, hKcard⟩ := FiniteField.card K p
  have hKnat : Nat.card K = p ^ (k : ℕ) := by rw [Nat.card_eq_fintype_card, hKcard]
  have hGcard : Nat.card G = p ^ (3 * (k : ℕ)) := by
    rw [TauCeti.HeisenbergGroup.card_eq, hKnat, ← pow_mul, mul_comm]
  have hfinG : Finite G := Nat.finite_of_card_ne_zero (hGcard ▸ pow_ne_zero _ hp.ne_zero)
  have hGP : IsPGroup p G := IsPGroup.of_card hGcard
  have hZ : Subgroup.center G = TauCeti.HeisenbergGroup.zAxis := by
    refine le_antisymm (fun a ha ↦ ?_) TauCeti.HeisenbergGroup.zAxis_le_center
    rw [TauCeti.HeisenbergGroup.mem_zAxis_iff]
    have h1 : ⁅a, (⟨0, 1, 0⟩ : G)⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp ha _).symm
    have h2 : ⁅a, (⟨1, 0, 0⟩ : G)⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp ha _).symm
    rw [TauCeti.HeisenbergGroup.commutatorElement_eq] at h1 h2
    have hz1 := congrArg TauCeti.HeisenbergGroup.z h1
    have hz2 := congrArg TauCeti.HeisenbergGroup.z h2
    simp only [one_mul, mul_one, mul_zero, zero_mul, sub_zero, zero_sub, neg_eq_zero,
      TauCeti.HeisenbergGroup.one_z] at hz1 hz2
    exact ⟨hz1, hz2⟩
  let eZ : ↥(Subgroup.center G) ≃ K :=
    { toFun := fun a ↦ a.val.z
      invFun := fun z ↦
        ⟨⟨0, 0, z⟩, hZ.symm ▸ TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        obtain ⟨hx, hy⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp (hZ ▸ ha)
        exact Subtype.ext (TauCeti.HeisenbergGroup.ext hx.symm hy.symm rfl)
      right_inv := fun _ ↦ rfl }
  have hZcard : Nat.card ↥(Subgroup.center G) = Nat.card K := Nat.card_congr eZ
  have hnt : Nontrivial ↥(Subgroup.center G) :=
    Finite.one_lt_card_iff_nontrivial.mp (hZcard ▸ Nat.card_eq_fintype_card (α := K) ▸
      Fintype.one_lt_card)
  have hidx : (Subgroup.center G).index = Nat.card ↥(Subgroup.center G) ^ 2 := by
    have hmul := (Subgroup.center G).card_mul_index
    rw [TauCeti.HeisenbergGroup.card_eq] at hmul
    exact Nat.mul_left_cancel Nat.card_pos (hmul.trans (by rw [hZcard]; ring))
  refine ⟨⟨hfinG, hGP, hnt, fun N hN ↦ ?_⟩, hidx⟩
  let N' : Subgroup G := N.map (Subgroup.center G).subtype
  have _ : N'.Normal := Subgroup.normal_of_le_center (Subgroup.map_subtype_le N)
  let π := QuotientGroup.mk' N'
  have hZQ : Subgroup.center (G ⧸ N') = (Subgroup.center G).map π := by
    refine le_antisymm (fun q hq ↦ ?_) ?_
    · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      have hax : a.x = 0 := by
        by_contra hax0
        have htop : N = ⊤ := by
          rw [Subgroup.eq_top_iff']
          rintro ⟨⟨x, y, z⟩, hz⟩
          obtain ⟨hx0, hy0⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp (hZ ▸ hz)
          have hmem : ⁅a, (⟨0, a.x⁻¹ * z, 0⟩ : G)⁆ ∈ N' := by
            rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply N', map_commutatorElement,
              QuotientGroup.mk'_apply, QuotientGroup.mk'_apply]
            exact commutatorElement_eq_one_iff_mul_comm.mpr
              (Subgroup.mem_center_iff.mp hq _).symm
          rw [TauCeti.HeisenbergGroup.commutatorElement_eq] at hmem
          dsimp only at hmem
          rw [zero_mul, sub_zero, mul_inv_cancel_left₀ hax0] at hmem
          obtain ⟨w, hwN, hw⟩ := hmem
          have hw_eq : (⟨⟨x, y, z⟩, hz⟩ : ↥(Subgroup.center G)) = w :=
            Subtype.ext (TauCeti.HeisenbergGroup.ext
              (hx0.trans (congrArg TauCeti.HeisenbergGroup.x hw).symm)
              (hy0.trans (congrArg TauCeti.HeisenbergGroup.y hw).symm)
              (congrArg TauCeti.HeisenbergGroup.z hw).symm)
          exact hw_eq ▸ hwN
        exact hN.1 htop
      have hay : a.y = 0 := by
        by_contra hay0
        have htop : N = ⊤ := by
          rw [Subgroup.eq_top_iff']
          rintro ⟨⟨x, y, z⟩, hz⟩
          obtain ⟨hx0, hy0⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp (hZ ▸ hz)
          have hmem : ⁅a, (⟨-(a.y⁻¹ * z), 0, 0⟩ : G)⁆ ∈ N' := by
            rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply N', map_commutatorElement,
              QuotientGroup.mk'_apply, QuotientGroup.mk'_apply]
            exact commutatorElement_eq_one_iff_mul_comm.mpr
              (Subgroup.mem_center_iff.mp hq _).symm
          rw [TauCeti.HeisenbergGroup.commutatorElement_eq] at hmem
          dsimp only at hmem
          rw [mul_zero, zero_sub, neg_mul, neg_neg, mul_comm _ a.y,
            mul_inv_cancel_left₀ hay0] at hmem
          obtain ⟨w, hwN, hw⟩ := hmem
          have hw_eq : (⟨⟨x, y, z⟩, hz⟩ : ↥(Subgroup.center G)) = w :=
            Subtype.ext (TauCeti.HeisenbergGroup.ext
              (hx0.trans (congrArg TauCeti.HeisenbergGroup.x hw).symm)
              (hy0.trans (congrArg TauCeti.HeisenbergGroup.y hw).symm)
              (congrArg TauCeti.HeisenbergGroup.z hw).symm)
          exact hw_eq ▸ hwN
        exact hN.1 htop
      exact ⟨a, hZ.symm ▸ TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨hax, hay⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [Subgroup.mem_center_iff]
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← QuotientGroup.mk'_apply N' x, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz x]
  have hcommQ : commutator (G ⧸ N') = Subgroup.center (G ⧸ N') := by
    rw [hZQ, hZ, ← TauCeti.HeisenbergGroup.commutator_eq_zAxis (R := K),
      _root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective N')]
  have hfratQ : frattini (G ⧸ N') = commutator (G ⧸ N') := by
    have hQP : IsPGroup p (G ⧸ N') := hGP.to_quotient N'
    rw [hQP.frattini_eq_top_agemo_sup_commutator, sup_eq_right, Subgroup.agemo_le_iff]
    intro q _
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    rw [pow_one, hcommQ, hZQ, ← QuotientGroup.mk'_apply N' a, ← map_pow]
    exact ⟨a ^ p, hZ.symm ▸ TauCeti.HeisenbergGroup.pow_char_mem_zAxis p a, rfl⟩
  have hZcardQ : Nat.card ↥(Subgroup.center (G ⧸ N')) = p := by
    let φ : ↥(Subgroup.center G) →* (G ⧸ N') := π.comp (Subgroup.center G).subtype
    have hker_res : φ.ker = N := by
      ext z
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact ⟨fun ⟨w, hwN, hw⟩ ↦ (Subgroup.center G).subtype_injective hw ▸ hwN,
        fun hzN ↦ ⟨z, hzN, rfl⟩⟩
    have hrange : φ.range = Subgroup.center (G ⧸ N') := by
      rw [hZQ]
      ext q
      exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.val, z.property, hz⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, hxy⟩⟩
    have hNidx : N.index = p :=
      ((hGP.to_subgroup (Subgroup.center G)).normal_and_index_eq_prime_of_isCoatom hN).2
    rw [← hrange, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
      hker_res, ← Subgroup.index_eq_card, hNidx]
  exact isExtraspecialPGroup_iff.mpr ⟨hGP.to_quotient N', hfratQ, hcommQ, hZcardQ⟩

/-- For every prime $p$, `TauCeti.HeisenbergGroup (ZMod p)` is an ultraspecial $p$-group. -/
theorem isUltraspecialPGroup_heisenbergGroup_zmod {p : ℕ} [Fact p.Prime] :
    IsUltraspecialPGroup p (TauCeti.HeisenbergGroup (ZMod p)) :=
  isUltraspecialPGroup_of_isExtraspecial_natCard_eq_prime_cube
    isExtraspecialPGroup_heisenbergGroup_zmod
    (by rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod])

/-- For every prime $p$ and every $m \ge 1$, `TauCeti.HeisenbergGroup (GaloisField p m)` is an
ultraspecial $p$-group of order $p^{3m}$. -/
theorem isUltraspecialPGroup_heisenbergGroup_galoisField {p m : ℕ} [Fact p.Prime]
    (hm : 1 ≤ m) :
    IsUltraspecialPGroup p (TauCeti.HeisenbergGroup (GaloisField p m)) ∧
      Nat.card (TauCeti.HeisenbergGroup (GaloisField p m)) = p ^ (3 * m) := by
  refine ⟨isUltraspecialPGroup_heisenbergGroup_field (GaloisField p m), ?_⟩
  rw [TauCeti.HeisenbergGroup.card_eq, GaloisField.card p m (by omega), ← pow_mul, mul_comm]

/-- For every prime $p$, `TauCeti.HeisenbergGroup (GaloisField p 2)` is an ultraspecial
(hence semi-extraspecial) $p$-group of order $p^6$ that is not extraspecial. -/
theorem not_isExtraspecialPGroup_heisenbergGroup_galoisField_two {p : ℕ} [Fact p.Prime] :
    ¬ IsExtraspecialPGroup p (TauCeti.HeisenbergGroup (GaloisField p 2)) := by
  intro hE
  have hp : p.Prime := Fact.out
  obtain ⟨-, -, -, hZcard⟩ := isExtraspecialPGroup_iff.mp hE
  obtain ⟨hU, hcard⟩ :=
    isUltraspecialPGroup_heisenbergGroup_galoisField (p := p) (m := 2) (by omega)
  have hmul := (Subgroup.center (TauCeti.HeisenbergGroup (GaloisField p 2))).card_mul_index
  rw [hZcard, hU.index_center_eq_natCard_sq, hZcard, hcard] at hmul
  rw [pow_two] at hmul
  have hpow : p ^ 3 = p ^ 6 := by
    calc p ^ 3 = p * (p * p) := by ring
      _ = p ^ 6 := hmul
  exact absurd (Nat.pow_right_injective hp.two_le hpow) (by decide)

/-- The dihedral group $D_8$ (`DihedralGroup 4`) is an ultraspecial $2$-group. -/
theorem isUltraspecialPGroup_two_dihedralGroup_four : IsUltraspecialPGroup 2 (DihedralGroup 4) :=
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  isUltraspecialPGroup_of_isExtraspecial_natCard_eq_prime_cube
    isExtraspecialPGroup_two_dihedralGroup_four
    (by rw [DihedralGroup.nat_card]; decide)

/-- The dihedral group $D_{16}$ (`DihedralGroup 8`) is not a semi-extraspecial $2$-group. -/
theorem not_isSemiExtraspecialPGroup_two_dihedralGroup_eight :
    ¬ IsSemiExtraspecialPGroup 2 (DihedralGroup 8) := by
  intro hG
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hZ_eq : Subgroup.center (DihedralGroup 8) = Subgroup.zpowers (DihedralGroup.r 4) := by
    refine le_antisymm (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
    · have hc : ∀ y : DihedralGroup 8, x * y = y * x :=
        fun y ↦ (Subgroup.mem_center_iff.mp hx y).symm
      rcases x with i | i <;> fin_cases i
      · exact one_mem _
      · exact absurd (hc (.sr 0)) (by decide)
      · exact absurd (hc (.sr 0)) (by decide)
      · exact absurd (hc (.sr 0)) (by decide)
      · exact Subgroup.mem_zpowers _
      · exact absurd (hc (.sr 0)) (by decide)
      · exact absurd (hc (.sr 0)) (by decide)
      · exact absurd (hc (.sr 0)) (by decide)
      all_goals exact absurd (hc (.r 1)) (by decide)
    · rw [Subgroup.mem_center_iff]
      intro y
      rcases y with j | j <;> fin_cases j <;> decide
  have hZ_card : Nat.card ↥(Subgroup.center (DihedralGroup 8)) = 2 := by
    rw [hZ_eq, Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  obtain ⟨n, m, -, -, -, hm_card, hGcard⟩ := hG.exists_natCard_index_center
  have hm1 : m = 1 := Nat.pow_right_injective (by decide : 2 ≤ 2)
    (hm_card.symm.trans (hZ_card.trans (pow_one 2).symm))
  have h4 : 2 * n + m = 4 := Nat.pow_right_injective (by decide : 2 ≤ 2)
    (hGcard.symm.trans (DihedralGroup.nat_card.trans (by decide : 2 * 8 = 2 ^ 4)))
  omega

end Witnesses

end Group
