module

public import PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice
public import PaperLib.GroupTheory.PGroup.Frattini
public import Mathlib.GroupTheory.Transfer
public import TauCeti.RepresentationTheory.CharacterTable.Solvable

import PaperLib.GroupTheory.ElementOrderSum.Basic
import PaperLib.GroupTheory.Finite.ChermakDelgado.Lattice
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Prime-Index Abelian Normal Subgroups, Cyclic Abelianizations of $p$-Groups,
  and Squarefree Structure

This module gathers structural results on finite groups used in the classification of normal
subgroup lattices and Leinster groups:

1. **Cyclic abelianization of finite $p$-groups**: a finite $p$-group $G$ ($p$ prime) with
   cyclic abelianization $G / [G, G]$ (or `Abelianization G`) is itself cyclic, via
   $[G, G] \le \Phi(G)$.
2. **Berkovich--Zhmud lemma**: for a finite non-abelian group $G$ admitting an abelian normal
   subgroup $A \trianglelefteq G$ of prime index $p$, $|G| = p \, |[G, G]| \, |Z(G)|$. A witness
   on $\mathbb{Z}/4\mathbb{Z}$ demonstrates that non-commutativity cannot be omitted.
3. **Transfer normal complements**: wrapper for the Burnside/Ganev cyclic smallest-Sylow
   complement theorem.
4. **Normal-subgroup lattice of squarefree-order groups**: in a finite group $G$ of squarefree
   order, normal subgroups satisfy $|M \vee N| = \mathrm{lcm}(|M|, |N|)$ and
   $|M \wedge N| = \mathrm{gcd}(|M|, |N|)$, are uniquely determined by their cardinality, and $G$
   is always solvable; moreover any non-simple group of order $p^2 q r$ is solvable.
5. **Automorphism prime divisors for groups of order $p^2$**: any prime $l > p$ dividing
   $|\mathrm{Aut}(P)|$ when $|P| = p^2$ satisfies $p = 2$ and $l = 3$.

## Main declarations

* `IsPGroup.isCyclic_of_isCyclic_quotient_commutator`,
  `IsPGroup.isCyclic_of_isCyclic_abelianization`.
* `Group.center_le_of_normal_isMulCommutative_index_prime`,
  `Group.card_eq_prime_mul_card_commutator_mul_card_center`,
  `Group.not_card_eq_prime_mul_card_commutator_mul_card_center_zmod_four`.
* `Group.exists_normal_complement_of_isCyclic_sylow_minFac`.
* `Subgroup.card_sup_eq_lcm_of_squarefree`, `Subgroup.card_inf_eq_gcd_of_squarefree`,
  `Subgroup.eq_of_normal_of_card_eq_of_squarefree`, `Group.isSolvable_of_squarefree`,
  `Group.isSolvable_of_not_isSimpleGroup_of_card_eq_prime_sq_mul_prime_mul_prime`.
* `IsPGroup.eq_two_and_three_of_prime_dvd_card_mulAut_of_card_sq`.

## References

* Sekhar Jyoti Baishya, *On Leinster groups of order pqrs*, arXiv:1911.04829 (2019) (source
  licensed under CC0 1.0).
-/

public section

open Subgroup
open scoped commutatorElement Pointwise

/-! ### 1. Cyclic Abelianizations of Finite $p$-Groups -/

namespace IsPGroup

section CyclicAbelianization

variable {G : Type*} [Group G] [Finite G] {p : ℕ}

/-- A finite $p$-group ($p$ prime) whose quotient $G / [G, G]$ is cyclic is itself cyclic. -/
theorem isCyclic_of_isCyclic_quotient_commutator [Fact p.Prime] (hG : IsPGroup p G)
    (hcyc : IsCyclic (G ⧸ commutator G)) : IsCyclic G := by
  have hp : p.Prime := Fact.out
  let f : G ⧸ commutator G →* G ⧸ frattini G :=
    QuotientGroup.lift (commutator G) (QuotientGroup.mk' (frattini G)) fun x hx ↦
      (QuotientGroup.eq_one_iff x).mpr (hG.commutator_le_frattini hx)
  have hf : Function.Surjective f :=
    QuotientGroup.lift_surjective_of_surjective (commutator G)
      (QuotientGroup.mk' (frattini G)) (QuotientGroup.mk'_surjective (frattini G)) _
  have hcycQ : IsCyclic (G ⧸ frattini G) := isCyclic_of_surjective f hf
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G ⧸ frattini G)
  have hpow : g ^ p = 1 := hG.quotient_frattini_pow_eq_one g
  have hcardQ : Nat.card (G ⧸ frattini G) ≤ p := by
    have hcard' : Nat.card (G ⧸ frattini G) = orderOf g := by
      rw [← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ ↦ hg x,
        Subgroup.card_top]
    rw [hcard']
    exact orderOf_le_of_pow_eq_one hp.pos hpow
  exact hG.isCyclic_iff_natCard_quotient_frattini_le.mpr hcardQ

/-- A finite $p$-group ($p$ prime) whose `Abelianization G` is cyclic is itself cyclic. -/
theorem isCyclic_of_isCyclic_abelianization [Fact p.Prime] (hG : IsPGroup p G)
    (hcyc : IsCyclic (Group.Abelianization G)) : IsCyclic G :=
  hG.isCyclic_of_isCyclic_quotient_commutator hcyc

/-- Sharpness witness: `Multiplicative (ZMod 4)` is a cyclic $2$-group with cyclic
abelianization. -/
theorem isCyclic_quotient_commutator_witness_zmod_four :
    IsPGroup 2 (Multiplicative (ZMod 4)) ∧
      IsCyclic (Multiplicative (ZMod 4) ⧸ commutator (Multiplicative (ZMod 4))) ∧
      IsCyclic (Multiplicative (ZMod 4)) := by
  refine ⟨IsPGroup.of_card (p := 2) (n := 2) (by simp), ?_, inferInstance⟩
  exact isCyclic_of_surjective _ (QuotientGroup.mk'_surjective _)

/-- Negative boundary witness: the Klein four-group `Multiplicative (ZMod 2 × ZMod 2)` is a
$2$-group whose abelianization is non-cyclic. -/
theorem not_isCyclic_abelianization_witness_klein_four :
    IsPGroup 2 (Multiplicative (ZMod 2 × ZMod 2)) ∧
      ¬ IsCyclic (Group.Abelianization (Multiplicative (ZMod 2 × ZMod 2))) ∧
      ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) := by
  have hP : IsPGroup 2 (Multiplicative (ZMod 2 × ZMod 2)) :=
    IsPGroup.of_card (p := 2) (n := 2) (by simp)
  have hnc : ¬ IsCyclic (Multiplicative (ZMod 2 × ZMod 2)) := by
    intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Multiplicative (ZMod 2 × ZMod 2))
    have hg2 : g ^ 2 = 1 := by
      rcases g with ⟨a, b⟩
      change Multiplicative.ofAdd ((2 : ℕ) • (a, b)) = 1
      have ha : (2 : ℕ) • a = 0 := by fin_cases a <;> rfl
      have hb : (2 : ℕ) • b = 0 := by fin_cases b <;> rfl
      simp [Prod.smul_mk, ha, hb]
    have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) ≤ 2 := by
      have ht : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = orderOf g := by
        rw [← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ ↦ hg x,
          Subgroup.card_top]
      rw [ht]
      exact orderOf_le_of_pow_eq_one (by decide) hg2
    simp at hcard
  exact ⟨hP, fun hc ↦ hnc (hP.isCyclic_of_isCyclic_abelianization hc), hnc⟩

end CyclicAbelianization

end IsPGroup

/-! ### 2. Berkovich--Zhmud Lemma on Abelian Normal Subgroups of Prime Index -/

namespace Group

section BerkovichZhmud

variable {G : Type*} [Group G]

private lemma index_sup_zpowers_eq_one_of_notMem {p : ℕ} (hp : p.Prime)
    {A : Subgroup G} (hidx : A.index = p) {g : G} (hg : g ∉ A) :
    A ⊔ Subgroup.zpowers g = ⊤ := by
  have hdvd : (A ⊔ Subgroup.zpowers g).index ∣ A.index :=
    Subgroup.index_dvd_of_le le_sup_left
  rw [hidx] at hdvd
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · exact Subgroup.index_eq_one.mp h1
  · exfalso
    have hrel : A.relIndex (A ⊔ Subgroup.zpowers g) * (A ⊔ Subgroup.zpowers g).index = A.index :=
      Subgroup.relIndex_mul_index le_sup_left
    rw [hp', hidx] at hrel
    have hrel1 : A.relIndex (A ⊔ Subgroup.zpowers g) = 1 :=
      Nat.eq_of_mul_eq_mul_right hp.pos (hrel.trans (one_mul p).symm)
    have hle : A ⊔ Subgroup.zpowers g ≤ A := Subgroup.relIndex_eq_one.mp hrel1
    exact hg (hle (le_sup_right (a := A) (Subgroup.mem_zpowers g)))

/-- In a non-abelian group $G$ with an abelian normal subgroup $A \trianglelefteq G$ of
prime index $p$, the center $Z(G)$ is contained in $A$. -/
theorem center_le_of_normal_isMulCommutative_index_prime {p : ℕ} (hp : p.Prime)
    (hnc : ¬ IsMulCommutative G) {A : Subgroup G} [hAn : A.Normal] [hA : IsMulCommutative A]
    (hidx : A.index = p) : Subgroup.center G ≤ A := by
  by_contra hnot
  obtain ⟨z, hzZ, hzA⟩ := not_le_iff_exists_mem_notMem.mp hnot
  have htop : A ⊔ Subgroup.zpowers z = ⊤ :=
    index_sup_zpowers_eq_one_of_notMem hp hidx hzA
  apply hnc
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  have hmem : ∀ u : G, ∃ a ∈ A, ∃ k : ℤ, u = a * z ^ k := by
    intro u
    have hu : u ∈ (Subgroup.zpowers z ⊔ A : Subgroup G) := sup_comm A _ ▸ htop ▸ trivial
    have hset : u ∈ (A : Set G) * (Subgroup.zpowers z : Set G) := by
      rw [← Subgroup.set_mul_normal_comm (Subgroup.zpowers z : Set G) A,
        ← Subgroup.mul_normal (Subgroup.zpowers z) A]
      exact hu
    rcases hset with ⟨a, ha, w, hw, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    exact ⟨a, ha, k, rfl⟩
  obtain ⟨a₁, ha₁, k₁, rfl⟩ := hmem x
  obtain ⟨a₂, ha₂, k₂, rfl⟩ := hmem y
  have hz1a2 : Commute (z ^ k₁) a₂ :=
    Commute.zpow_left (Subgroup.mem_center_iff.mp hzZ a₂).symm k₁
  have hz2a1 : Commute (z ^ k₂) a₁ :=
    Commute.zpow_left (Subgroup.mem_center_iff.mp hzZ a₁).symm k₂
  have ha12 : a₁ * a₂ = a₂ * a₁ :=
    congrArg Subtype.val (hA.is_comm.comm ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩)
  have hzz : z ^ k₁ * z ^ k₂ = z ^ k₂ * z ^ k₁ := (Commute.refl z).zpow_zpow k₁ k₂
  calc (a₁ * z ^ k₁) * (a₂ * z ^ k₂)
      = a₁ * (z ^ k₁ * a₂) * z ^ k₂ := by simp [mul_assoc]
    _ = a₁ * (a₂ * z ^ k₁) * z ^ k₂ := by rw [hz1a2.eq]
    _ = (a₁ * a₂) * (z ^ k₁ * z ^ k₂) := by simp [mul_assoc]
    _ = (a₂ * a₁) * (z ^ k₂ * z ^ k₁) := by rw [ha12, hzz]
    _ = a₂ * (a₁ * z ^ k₂) * z ^ k₁ := by simp [mul_assoc]
    _ = a₂ * (z ^ k₂ * a₁) * z ^ k₁ := by rw [hz2a1.symm.eq]
    _ = (a₂ * z ^ k₂) * (a₁ * z ^ k₁) := by simp [mul_assoc]

/-- **Berkovich--Zhmud Lemma (Part I, Lemma 4)**: if a non-abelian group $G$ has an abelian
normal subgroup $A \trianglelefteq G$ of prime index $p$, then
$|G| = p \, |[G, G]| \, |Z(G)|$. -/
theorem card_eq_prime_mul_card_commutator_mul_card_center {p : ℕ} (hp : p.Prime)
    (hnc : ¬ IsMulCommutative G) {A : Subgroup G} [hAn : A.Normal] [hAc : IsMulCommutative A]
    (hidx : A.index = p) :
    Nat.card G = p * Nat.card (commutator G) * Nat.card (Subgroup.center G) := by
  have hA_ne_top : A ≠ ⊤ := by
    intro h
    rw [h, Subgroup.index_top] at hidx
    exact hp.ne_one hidx.symm
  obtain ⟨g, hg⟩ : ∃ g : G, g ∉ A := by
    by_contra h
    push Not at h
    exact hA_ne_top (eq_top_iff.mpr fun x _ ↦ h x)
  have htop : A ⊔ Subgroup.zpowers g = ⊤ :=
    index_sup_zpowers_eq_one_of_notMem hp hidx hg
  have hZ_le : Subgroup.center G ≤ A :=
    center_le_of_normal_isMulCommutative_index_prime hp hnc hidx
  have hconj_mem (a : A) : g * (a : G) * g⁻¹ ∈ A := hAn.conj_mem a a.property g
  have hcomm_A (x y : G) (hx : x ∈ A) (hy : y ∈ A) : x * y = y * x :=
    congrArg Subtype.val (hAc.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  let φ : A →* G :=
    { toFun := fun a ↦ ⁅g, (a : G)⁆
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [Subgroup.coe_mul, commutatorElement_def, mul_inv_rev]
        have hg_b : g * (b : G) * g⁻¹ ∈ A := hconj_mem b
        have hba : (b : G)⁻¹ * (a : G)⁻¹ = (a : G)⁻¹ * (b : G)⁻¹ :=
          hcomm_A _ _ (inv_mem b.property) (inv_mem a.property)
        have hgb_a : (g * (b : G) * g⁻¹) * (a : G)⁻¹ = (a : G)⁻¹ * (g * (b : G) * g⁻¹) :=
          hcomm_A _ _ hg_b (inv_mem a.property)
        calc g * ((a : G) * (b : G)) * g⁻¹ * ((b : G)⁻¹ * (a : G)⁻¹)
            = g * (a : G) * (b : G) * g⁻¹ * ((a : G)⁻¹ * (b : G)⁻¹) := by
                rw [hba]; simp [mul_assoc]
          _ = (g * (a : G) * g⁻¹) * ((g * (b : G) * g⁻¹) * (a : G)⁻¹) * (b : G)⁻¹ := by
                simp [mul_assoc]
          _ = (g * (a : G) * g⁻¹) * ((a : G)⁻¹ * (g * (b : G) * g⁻¹)) * (b : G)⁻¹ := by
                rw [hgb_a]
          _ = (g * (a : G) * g⁻¹ * (a : G)⁻¹) * (g * (b : G) * g⁻¹ * (b : G)⁻¹) := by
                simp [mul_assoc] }
  have hrange_le : φ.range ≤ commutator G := by
    rintro _ ⟨a, rfl⟩
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top (a : G))
  have hrange_le_A : φ.range ≤ A := by
    rintro _ ⟨a, rfl⟩
    exact A.mul_mem (hconj_mem a) (inv_mem a.property)
  have hconj_range (z : G) (hy : z ∈ φ.range) (k : ℤ) :
      g ^ k * z * (g ^ k)⁻¹ ∈ φ.range := by
    have hstep : ∀ y ∈ φ.range, g * y * g⁻¹ ∈ φ.range ∧ g⁻¹ * y * g ∈ φ.range := by
      rintro _ ⟨a, rfl⟩
      refine ⟨⟨⟨g * (a : G) * g⁻¹, hconj_mem a⟩, ?_⟩,
        ⟨⟨g⁻¹ * (a : G) * g, hAn.conj_mem' a a.property g⟩, ?_⟩⟩
      · change ⁅g, g * (a : G) * g⁻¹⁆ = g * ⁅g, (a : G)⁆ * g⁻¹
        simp [commutatorElement_def, mul_assoc]
      · change ⁅g, g⁻¹ * (a : G) * g⁆ = g⁻¹ * ⁅g, (a : G)⁆ * g
        simp [commutatorElement_def, mul_assoc]
    suffices ∀ m : ℕ, (g ^ m * z * (g ^ m)⁻¹ ∈ φ.range ∧
        (g⁻¹) ^ m * z * ((g⁻¹) ^ m)⁻¹ ∈ φ.range) by
      rcases k with m | m
      · simpa using (this m).1
      · have h := (this (m + 1)).2
        simpa [zpow_negSucc, inv_pow] using h
    intro m
    induction m with
    | zero => simpa using hy
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · rw [pow_succ', mul_assoc, mul_inv_rev, ← mul_assoc _ (g ^ m)⁻¹ g⁻¹]
        simpa [mul_assoc] using (hstep _ ih.1).1
      · rw [pow_succ', mul_assoc, mul_inv_rev, ← mul_assoc _ ((g⁻¹) ^ m)⁻¹ (g⁻¹)⁻¹]
        simpa [mul_assoc] using (hstep _ ih.2).2
  have hnorm_range : φ.range.Normal := by
    refine ⟨fun z hz x ↦ ?_⟩
    have hx_mem : x ∈ (Subgroup.zpowers g ⊔ A : Subgroup G) := sup_comm A _ ▸ htop ▸ trivial
    have hx_mul : ∃ a ∈ A, ∃ k : ℤ, x = a * g ^ k := by
      have : x ∈ (A : Set G) * (Subgroup.zpowers g : Set G) := by
        rw [← Subgroup.set_mul_normal_comm (Subgroup.zpowers g : Set G) A,
          ← Subgroup.mul_normal (Subgroup.zpowers g) A]
        exact hx_mem
      rcases this with ⟨a, ha, w, hw, rfl⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
      exact ⟨a, ha, k, rfl⟩
    obtain ⟨a, ha, k, rfl⟩ := hx_mul
    have hgw := hconj_range z hz k
    have heq : a * g ^ k * z * (a * g ^ k)⁻¹ = a * (g ^ k * z * (g ^ k)⁻¹) * a⁻¹ := by group
    rw [heq, hcomm_A a _ ha (hrange_le_A hgw), mul_inv_cancel_right]
    exact hgw
  have hcomm_le_range : commutator G ≤ φ.range := by
    rw [_root_.commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    change ⁅x, y⁆ ∈ φ.range
    rw [← QuotientGroup.eq_one_iff (N := φ.range), ← QuotientGroup.mk'_apply φ.range,
      map_commutatorElement, commutatorElement_eq_one_iff_commute]
    have hcomm_ga (a : G) (ha : a ∈ A) :
        (QuotientGroup.mk g : G ⧸ φ.range) * QuotientGroup.mk a =
          QuotientGroup.mk a * QuotientGroup.mk g := by
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      have hmem : ⁅g, a⁻¹⁆ ∈ φ.range := ⟨⟨a⁻¹, inv_mem ha⟩, rfl⟩
      have heq : (g * a)⁻¹ * (a * g) = g⁻¹ * ⁅g, a⁻¹⁆ * g := by
        simp [commutatorElement_def, mul_assoc]
      rw [heq]
      exact hnorm_range.conj_mem' _ hmem g
    have hgen_comm (u : G) (hu : u ∈ A ∨ u = g) (v : G) (hv : v ∈ A ∨ v = g) :
        (QuotientGroup.mk u : G ⧸ φ.range) * QuotientGroup.mk v =
          QuotientGroup.mk v * QuotientGroup.mk u := by
      rcases hu with huA | hu_eq <;> rcases hv with hvA | hv_eq
      · rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hcomm_A u v huA hvA]
      · rw [hv_eq]; exact (hcomm_ga u huA).symm
      · rw [hu_eq]; exact hcomm_ga v hvA
      · rw [hu_eq, hv_eq]
    have hx' : x ∈ Subgroup.closure ((A : Set G) ∪ {g}) := by
      rw [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure, htop]
      trivial
    have hy' : y ∈ Subgroup.closure ((A : Set G) ∪ {g}) := by
      rw [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure, htop]
      trivial
    change (QuotientGroup.mk x : G ⧸ φ.range) * QuotientGroup.mk y =
      QuotientGroup.mk y * QuotientGroup.mk x
    induction hx' using Subgroup.closure_induction with
    | mem x hx =>
      induction hy' using Subgroup.closure_induction with
      | mem y hy => exact hgen_comm x hx y hy
      | one => simp
      | mul y₁ y₂ _ _ ih₁ ih₂ =>
        rw [QuotientGroup.mk_mul, ← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
      | inv y _ ih =>
        rw [QuotientGroup.mk_inv]
        exact (Commute.inv_right ih).eq
    | one => simp
    | mul x₁ x₂ _ _ ih₁ ih₂ =>
      rw [QuotientGroup.mk_mul, mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
    | inv x _ ih =>
      rw [QuotientGroup.mk_inv]
      exact (Commute.inv_left ih).eq
  have hrange_eq : φ.range = commutator G := le_antisymm hrange_le hcomm_le_range
  have hker_eq : φ.ker = (Subgroup.center G).subgroupOf A := by
    ext a
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_center_iff]
    constructor
    · intro ha x
      change ⁅g, (a : G)⁆ = 1 at ha
      have hga : g * (a : G) = (a : G) * g := commutatorElement_eq_one_iff_commute.mp ha
      have ha_comm_gen : ∀ u ∈ ((A : Set G) ∪ {g}), (a : G) * u = u * (a : G) := by
        rintro u (huA | rfl)
        · exact hcomm_A _ _ a.property huA
        · exact hga.symm
      have hx' : x ∈ Subgroup.closure ((A : Set G) ∪ {g}) := by
        rw [Subgroup.closure_union, Subgroup.closure_eq, ← Subgroup.zpowers_eq_closure, htop]
        trivial
      induction hx' using Subgroup.closure_induction with
      | mem u hu => exact (ha_comm_gen u hu).symm
      | one => simp
      | mul u₁ u₂ _ _ ih₁ ih₂ =>
        calc u₁ * u₂ * (a : G) = u₁ * (u₂ * (a : G)) := mul_assoc _ _ _
          _ = u₁ * ((a : G) * u₂) := by rw [ih₂]
          _ = (u₁ * (a : G)) * u₂ := (mul_assoc _ _ _).symm
          _ = ((a : G) * u₁) * u₂ := by rw [ih₁]
          _ = (a : G) * (u₁ * u₂) := mul_assoc _ _ _
      | inv u _ ih =>
        exact (Commute.inv_left (ih : Commute u (a : G))).eq
    · intro ha
      change ⁅g, (a : G)⁆ = 1
      exact commutatorElement_eq_one_iff_commute.mpr (ha g)
  have hcard_A : Nat.card A = Nat.card φ.ker * Nat.card φ.range := by
    have hmul := φ.ker.card_mul_index
    rw [Subgroup.index_ker] at hmul
    exact hmul.symm
  have hcard_ker : Nat.card φ.ker = Nat.card (Subgroup.center G) := by
    rw [hker_eq]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le).toEquiv
  have hcard_range : Nat.card φ.range = Nat.card (commutator G) := by
    rw [hrange_eq]
  rw [hcard_ker, hcard_range] at hcard_A
  have hcardG := A.card_mul_index
  rw [hidx] at hcardG
  calc Nat.card G = Nat.card A * p := hcardG.symm
    _ = p * Nat.card (commutator G) * Nat.card (Subgroup.center G) := by
        rw [hcard_A]; ring

/-- Sharpness counterexample for Berkovich--Zhmud Lemma 4: the hypothesis that $G$ is
non-abelian (`¬ IsMulCommutative G`) is essential. In $G = \mathbb{Z}/4\mathbb{Z}$ with the
abelian normal subgroup $A = \langle 2 \rangle$ of prime index $2$, $|G| = 4$ while
$2 \, |[G, G]| \, |Z(G)| = 2 \cdot 1 \cdot 4 = 8$. -/
theorem not_card_eq_prime_mul_card_commutator_mul_card_center_zmod_four :
    let G := Multiplicative (ZMod 4)
    let A : Subgroup G := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))
    A.Normal ∧ IsMulCommutative A ∧ A.index = 2 ∧
      Nat.card G ≠ 2 * Nat.card (commutator G) * Nat.card (Subgroup.center G) := by
  dsimp
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · have hcardA : Nat.card (Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))) = 2 := by
      rw [Nat.card_zpowers]
      have hord : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2 := by
        refine orderOf_eq_prime ?_ ?_
        · change Multiplicative.ofAdd ((2 : ℕ) • (2 : ZMod 4)) = 1
          decide
        · decide
      exact hord
    have hmul := (Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))).card_mul_index
    rw [hcardA, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] at hmul
    omega
  · have hcomm : commutator (Multiplicative (ZMod 4)) = ⊥ := by
      rw [eq_bot_iff, _root_.commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      exact Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_commute.mpr (mul_comm a b))
    have hZ : Subgroup.center (Multiplicative (ZMod 4)) = ⊤ := Subgroup.center_eq_top
    rw [hcomm, hZ, Subgroup.card_bot, Subgroup.card_top, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card]
    decide

end BerkovichZhmud

/-! ### 3. Normal Complements for Cyclic Smallest-Prime Sylow Subgroups -/

section TransferComplement

/-- **Ganev Theorem 15 / Burnside normal $p$-complement**: if $p$ is the smallest prime divisor
of $|G|$ and a Sylow $p$-subgroup $P \in \mathrm{Syl}_p(G)$ is cyclic, then $P$ admits a normal
complement $N \trianglelefteq G$. -/
theorem exists_normal_complement_of_isCyclic_sylow_minFac {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : (Nat.card G).minFac = p) (P : Sylow p G) (hcyc : IsCyclic P) :
    ∃ N : Subgroup G, N.Normal ∧ N.IsComplement' P :=
  ⟨(MonoidHom.transferSylow P (hcyc.normalizer_le_centralizer hp)).ker,
    inferInstance, hcyc.isComplement' hp⟩

end TransferComplement

end Group

/-! ### 4. Squarefree-Order Normal Sublattices and Solvability -/

namespace Subgroup

section SquarefreeNormal

variable {G : Type*} [Group G] [Finite G]

private lemma card_sup_mul_card_inf (M N : Subgroup G) [N.Normal] :
    Nat.card ↥(M ⊔ N) * Nat.card ↥(M ⊓ N) = Nat.card M * Nat.card N :=
  ((card_mul_card_eq_card_sup_mul_card_inf_iff M N).mpr (mul_normal M N).symm).symm

/-- In a finite group of squarefree order, the cardinality of the join of a subgroup $M$ with
a normal subgroup $N$ equals the least common multiple of their cardinalities. -/
theorem card_sup_eq_lcm_of_squarefree (hsq : Squarefree (Nat.card G))
    (M N : Subgroup G) [N.Normal] :
    Nat.card ↥(M ⊔ N) = Nat.lcm (Nat.card M) (Nat.card N) := by
  have hm_dvd : Nat.card ↥(M ⊔ N) ∣ Nat.card G := Subgroup.card_subgroup_dvd_card (M ⊔ N)
  have hsq_sup : Squarefree (Nat.card ↥(M ⊔ N)) := hsq.squarefree_of_dvd hm_dvd
  have hmul : Nat.card ↥(M ⊔ N) * Nat.card ↥(M ⊓ N) = Nat.card M * Nat.card N :=
    card_sup_mul_card_inf M N
  have hM_dvd : Nat.card M ∣ Nat.card ↥(M ⊔ N) :=
    Subgroup.card_dvd_of_le (le_sup_left : M ≤ M ⊔ N)
  have hN_dvd : Nat.card N ∣ Nat.card ↥(M ⊔ N) :=
    Subgroup.card_dvd_of_le (le_sup_right : N ≤ M ⊔ N)
  have hlcm_dvd : Nat.lcm (Nat.card M) (Nat.card N) ∣ Nat.card ↥(M ⊔ N) :=
    Nat.lcm_dvd hM_dvd hN_dvd
  have hsup_pos : Nat.card ↥(M ⊔ N) ≠ 0 := Nat.card_pos.ne'
  have hlcm_pos : Nat.lcm (Nat.card M) (Nat.card N) ≠ 0 :=
    (Nat.lcm_pos Nat.card_pos Nat.card_pos).ne'
  have hsup_dvd : Nat.card ↥(M ⊔ N) ∣ Nat.lcm (Nat.card M) (Nat.card N) := by
    rw [← Nat.factorization_le_iff_dvd hsup_pos hlcm_pos]
    intro p
    by_cases hp : p.Prime
    · have hle1 : (Nat.card ↥(M ⊔ N)).factorization p ≤ 1 :=
        (Nat.squarefree_iff_factorization_le_one hsup_pos).mp hsq_sup p
      rcases Nat.eq_zero_or_pos ((Nat.card ↥(M ⊔ N)).factorization p) with h0 | hpos
      · simp [h0]
      · have hpm : p ∣ Nat.card ↥(M ⊔ N) := Nat.dvd_of_factorization_pos hpos.ne'
        have hpmul : p ∣ Nat.card M * Nat.card N := hmul ▸ dvd_mul_of_dvd_left hpm _
        have hp_lcm : p ∣ Nat.lcm (Nat.card M) (Nat.card N) := by
          rcases hp.dvd_mul.mp hpmul with hpM | hpN
          · exact dvd_trans hpM (Nat.dvd_lcm_left _ _)
          · exact dvd_trans hpN (Nat.dvd_lcm_right _ _)
        have hge1 : 1 ≤ (Nat.lcm (Nat.card M) (Nat.card N)).factorization p :=
          Nat.Prime.factorization_pos_of_dvd hp hlcm_pos hp_lcm
        omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.dvd_antisymm hsup_dvd hlcm_dvd

/-- In a finite group of squarefree order, the cardinality of the intersection of a subgroup $M$
with a normal subgroup $N$ equals the greatest common divisor of their cardinalities. -/
theorem card_inf_eq_gcd_of_squarefree (hsq : Squarefree (Nat.card G))
    (M N : Subgroup G) [N.Normal] :
    Nat.card ↥(M ⊓ N) = Nat.gcd (Nat.card M) (Nat.card N) := by
  have hmul : Nat.card ↥(M ⊔ N) * Nat.card ↥(M ⊓ N) = Nat.card M * Nat.card N :=
    card_sup_mul_card_inf M N
  rw [card_sup_eq_lcm_of_squarefree hsq M N] at hmul
  rw [← Nat.lcm_mul_gcd (Nat.card M) (Nat.card N)] at hmul
  have hlcm_pos : 0 < Nat.lcm (Nat.card M) (Nat.card N) :=
    Nat.lcm_pos Nat.card_pos Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hlcm_pos hmul

/-- In a finite group of squarefree order, a normal subgroup $N$ is the unique subgroup of its
cardinality. -/
theorem eq_of_normal_of_card_eq_of_squarefree (hsq : Squarefree (Nat.card G))
    {M N : Subgroup G} [N.Normal] (hcard : Nat.card M = Nat.card N) : M = N := by
  have hinf : Nat.card ↥(M ⊓ N) = Nat.card M := by
    rw [card_inf_eq_gcd_of_squarefree hsq M N, hcard, Nat.gcd_self]
  have hMN : M ⊓ N = M :=
    Subgroup.eq_of_le_of_card_ge inf_le_left (by simpa using hinf.ge)
  have hNM : M ⊓ N = N :=
    Subgroup.eq_of_le_of_card_ge inf_le_right (by simpa [hcard] using hinf.ge)
  exact hMN.symm.trans hNM

/-- In a finite group of squarefree order, a subgroup $M$ is contained in a normal subgroup $N$
if and only if $|M| \mid |N|$. -/
theorem le_iff_card_dvd_of_squarefree (hsq : Squarefree (Nat.card G))
    {M N : Subgroup G} [N.Normal] :
    M ≤ N ↔ Nat.card M ∣ Nat.card N := by
  refine ⟨fun h ↦ Subgroup.card_dvd_of_le h, fun hdvd ↦ ?_⟩
  have hinf : Nat.card ↥(M ⊓ N) = Nat.card M := by
    rw [card_inf_eq_gcd_of_squarefree hsq M N, Nat.gcd_eq_left hdvd]
  have hEq : M ⊓ N = M :=
    Subgroup.eq_of_le_of_card_ge inf_le_left (by simpa using hinf.ge)
  rw [← hEq]
  exact inf_le_right

end SquarefreeNormal

end Subgroup

namespace Group

/-- Every finite group of squarefree order is solvable. -/
theorem isSolvable_of_squarefree {G : Type*} [Group G] [Finite G]
    (hsq : Squarefree (Nat.card G)) : Group.IsSolvable G := by
  suffices ∀ n : ℕ, ∀ (H : Type _) [Group H] [Finite H],
      Nat.card H = n → Squarefree (Nat.card H) → Group.IsSolvable H by
    exact this (Nat.card G) G rfl hsq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ hn hsqH
    rcases le_or_gt n 1 with hn1 | hn1
    · have : Subsingleton H :=
        (Nat.card_eq_one_iff_unique.mp (by have : 0 < Nat.card H := Nat.card_pos; omega)).1
      infer_instance
    · have hne1 : Nat.card H ≠ 1 := by omega
      set p := (Nat.card H).minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p H))
      have hP_card : Nat.card P = p := by
        have hmult : Nat.card P = p ^ (Nat.card H).factorization p := P.card_eq_multiplicity
        have hle1 : (Nat.card H).factorization p ≤ 1 := by
          rw [Nat.squarefree_iff_factorization_le_one (Nat.card_pos.ne')] at hsqH
          exact hsqH p
        have hge1 : 1 ≤ (Nat.card H).factorization p :=
          Nat.Prime.factorization_pos_of_dvd hp (Nat.card_pos.ne') (Nat.minFac_dvd _)
        have heq1 : (Nat.card H).factorization p = 1 := le_antisymm hle1 hge1
        rw [hmult, heq1, pow_one]
      have hcyc : IsCyclic P := isCyclic_of_prime_card hP_card
      obtain ⟨N, hN_norm, hN_comp⟩ := exists_normal_complement_of_isCyclic_sylow_minFac rfl P hcyc
      have hcardN_lt : Nat.card N < n := by
        have hmul : Nat.card N * Nat.card P = Nat.card H := hN_comp.card_mul_card
        rw [hP_card, hn] at hmul
        have hpos : 0 < Nat.card N := Nat.card_pos
        nlinarith [hp.one_lt]
      have hsqN : Squarefree (Nat.card N) :=
        hsqH.squarefree_of_dvd (Subgroup.card_subgroup_dvd_card N)
      have hSolvN : Group.IsSolvable N := ih (Nat.card N) hcardN_lt N rfl hsqN
      have hIsoQ : H ⧸ N ≃* P := hN_comp.symm.QuotientMulEquiv
      have hQ_card : Nat.card (H ⧸ N) = p :=
        (Nat.card_congr hIsoQ.toEquiv).trans hP_card
      have hSolvQ : Group.IsSolvable (H ⧸ N) :=
        TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow hp hp (a := 1) (b := 0)
          (by simpa using hQ_card)
      exact Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N) (fun x hx ↦ by
        simpa using (QuotientGroup.eq_one_iff x).mp hx)

/-- Every non-simple finite group of order $p^2 q r$ (with $p, q, r$ primes) is solvable. -/
theorem isSolvable_of_not_isSimpleGroup_of_card_eq_prime_sq_mul_prime_mul_prime
    {G : Type*} [Group G] [Finite G] (hns : ¬ IsSimpleGroup G)
    {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hcard : Nat.card G = p ^ 2 * q * r) : Group.IsSolvable G := by
  rcases eq_or_ne p q with rfl | hpq
  · exact TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow hp hr (a := 3) (b := 1)
      (by rw [hcard]; ring)
  rcases eq_or_ne p r with rfl | hpr
  · exact TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow hp hq (a := 3) (b := 1)
      (by rw [hcard]; ring)
  rcases eq_or_ne q r with rfl | hqr
  · exact TauCeti.isSolvable_of_card_eq_prime_pow_mul_prime_pow hp hq (a := 2) (b := 2)
      (by rw [hcard]; ring)
  have hnt : Nontrivial G := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    have hp1 : 1 < p ^ 2 := by nlinarith [hp.one_lt]
    have hpq1 : 1 < p ^ 2 * q := by nlinarith [hq.one_lt]
    nlinarith [hr.one_lt]
  have hnot : ¬ ∀ N : Subgroup G, N.Normal → N = ⊥ ∨ N = ⊤ := fun h ↦
    hns ⟨h⟩
  push Not at hnot
  obtain ⟨N, hNn, hNbot, hNtop⟩ := hnot
  have hmul : Nat.card N * Nat.card (G ⧸ N) = p ^ 2 * q * r := by
    rw [← hcard, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
    ring
  have hsolv_of_dvd_pq_pr_qr : ∀ {H : Type _} [Group H] [Finite H],
      (Nat.card H ∣ p ^ 2 * q ∨ Nat.card H ∣ p ^ 2 * r ∨ Nat.card H ∣ q * r ∨
        Squarefree (Nat.card H)) → Group.IsSolvable H := by
    intro H _ _ h
    rcases h with h1 | h2 | h3 | h4
    · exact TauCeti.isSolvable_of_card_dvd_prime_pow_mul_prime_pow hp hq (a := 2) (b := 1)
        (by simpa using h1)
    · exact TauCeti.isSolvable_of_card_dvd_prime_pow_mul_prime_pow hp hr (a := 2) (b := 1)
        (by simpa using h2)
    · exact TauCeti.isSolvable_of_card_dvd_prime_pow_mul_prime_pow hq hr (a := 1) (b := 1)
        (by simpa using h3)
    · exact isSolvable_of_squarefree h4
  have hN_card_gt : 1 < Nat.card N :=
    Finite.one_lt_card_iff_nontrivial.mpr ((Subgroup.nontrivial_iff_ne_bot N).mpr hNbot)
  have hQ_card_gt : 1 < Nat.card (G ⧸ N) := by
    by_contra hle
    have h1 : Nat.card (G ⧸ N) = 1 := Nat.le_antisymm (by omega) Nat.card_pos
    have hsub : Subsingleton (G ⧸ N) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact hNtop (eq_top_iff.mpr fun x _ ↦
      (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim _ 1))
  have hclassify : ∀ {a b : ℕ}, 1 < a → 1 < b → a * b = p ^ 2 * q * r →
      (a ∣ p ^ 2 * q ∨ a ∣ p ^ 2 * r ∨ a ∣ q * r ∨ Squarefree a) := by
    intro a b ha hb hab
    by_cases hpa : p ^ 2 ∣ a
    · obtain ⟨k, rfl⟩ := hpa
      have hk : k * b = q * r := by
        have h1 : p ^ 2 * (k * b) = p ^ 2 * (q * r) := by
          calc p ^ 2 * (k * b) = p ^ 2 * k * b := (mul_assoc _ _ _).symm
            _ = p ^ 2 * q * r := hab
            _ = p ^ 2 * (q * r) := mul_assoc _ _ _
        exact Nat.eq_of_mul_eq_mul_left (sq_pos_of_pos hp.pos) h1
      have hkdvd : k ∣ q * r := ⟨b, hk.symm⟩
      have hk_cases : k = 1 ∨ k = q ∨ k = r ∨ k = q * r := by
        by_cases hqk : q ∣ k
        · obtain ⟨m, hm_eq⟩ := hqk
          have hmdvd : m ∣ r := (Nat.mul_dvd_mul_iff_left hq.pos).mp (hm_eq ▸ hkdvd)
          rcases (Nat.dvd_prime hr).mp hmdvd with hm1 | hmr
          · right; left; rw [hm_eq, hm1, mul_one]
          · right; right; right; rw [hm_eq, hmr]
        · have hcop : Nat.Coprime k q := (hq.coprime_iff_not_dvd.mpr hqk).symm
          have hkr : k ∣ r := hcop.dvd_of_dvd_mul_left hkdvd
          rcases (Nat.dvd_prime hr).mp hkr with hk1 | hkr'
          · left; exact hk1
          · right; right; left; exact hkr'
      rcases hk_cases with h1 | h1 | h1 | h1
      · left; rw [h1, mul_one]; exact dvd_mul_right _ _
      · left; rw [h1]
      · right; left; rw [h1]
      · exfalso; rw [h1] at hk
        have hb1 : b = 1 := Nat.eq_of_mul_eq_mul_left (mul_pos hq.pos hr.pos)
          (by simpa [mul_one] using hk)
        omega
    · right; right; right
      have ha_dvd : a ∣ p ^ 2 * q * r := ⟨b, hab.symm⟩
      rw [Nat.squarefree_iff_factorization_le_one (by omega)]
      intro l
      by_cases hl : l.Prime
      · by_contra hgt
        have hl2 : 2 ≤ a.factorization l := by omega
        have hl_sq : l ^ 2 ∣ a := (hl.pow_dvd_iff_le_factorization (by omega)).mpr hl2
        have hl_sq_dvd : l ^ 2 ∣ p ^ 2 * q * r := hl_sq.trans ha_dvd
        have hl_eq_p : l = p := by
          have h1 : l ∣ p ^ 2 * q * r := (dvd_pow_self l (by decide : 2 ≠ 0)).trans hl_sq_dvd
          rcases hl.dvd_mul.mp h1 with h12 | hr_dvd
          · rcases hl.dvd_mul.mp h12 with hp2 | hq_dvd
            · exact (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hp2)
            · have hlq := (Nat.prime_dvd_prime_iff_eq hl hq).mp hq_dvd
              exfalso
              have hq2 : q ^ 2 ∣ p ^ 2 * q * r := hlq ▸ hl_sq_dvd
              have hq2' : q * q ∣ q * (p ^ 2 * r) := by
                convert hq2 using 1 <;> ring
              have hq_pr : q ∣ p ^ 2 * r := (Nat.mul_dvd_mul_iff_left hq.pos).mp hq2'
              rcases hq.dvd_mul.mp hq_pr with hp2 | hr'
              · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hp2)).symm
              · exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp hr')
          · have hlr := (Nat.prime_dvd_prime_iff_eq hl hr).mp hr_dvd
            exfalso
            have hr2 : r ^ 2 ∣ p ^ 2 * q * r := hlr ▸ hl_sq_dvd
            have hr2' : r * r ∣ r * (p ^ 2 * q) := by convert hr2 using 1 <;> ring
            have hr_pq : r ∣ p ^ 2 * q := (Nat.mul_dvd_mul_iff_left hr.pos).mp hr2'
            rcases hr.dvd_mul.mp hr_pq with hp2 | hq'
            · exact hpr ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hp2)).symm
            · exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp hq').symm
        rw [hl_eq_p] at hl_sq
        exact hpa hl_sq
      · simp [Nat.factorization_eq_zero_of_not_prime a hl]
  have hSolvN : Group.IsSolvable N :=
    hsolv_of_dvd_pq_pr_qr (hclassify hN_card_gt hQ_card_gt hmul)
  have hSolvQ : Group.IsSolvable (G ⧸ N) :=
    hsolv_of_dvd_pq_pr_qr (hclassify hQ_card_gt hN_card_gt (by rw [mul_comm, hmul]))
  exact Group.isSolvable_of_ker_le_range N.subtype (QuotientGroup.mk' N) (fun x hx ↦ by
    simpa using (QuotientGroup.eq_one_iff x).mp hx)

end Group

/-! ### 5. Automorphism Prime Divisors of Groups of Order $p^2$ -/

namespace IsPGroup

private lemma card_gl_zmod_fin (p r : ℕ) [Fact p.Prime] :
    Nat.card (Matrix.GeneralLinearGroup (Fin r) (ZMod p)) =
      ∏ i : Fin r, (p ^ r - p ^ (i : ℕ)) := by
  rw [Matrix.card_GL_field]
  simp only [ZMod.card]

/-- If $P$ is a group of order $p^2$ ($p$ prime) and a prime $l > p$ divides $|\mathrm{Aut}(P)|$,
then $p = 2$ and $l = 3$. -/
theorem eq_two_and_three_of_prime_dvd_card_mulAut_of_card_sq {P : Type*} [Group P] [Finite P]
    {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hpl : p < l) (hcard : Nat.card P = p ^ 2)
    (hdvd : l ∣ Nat.card (MulAut P)) : p = 2 ∧ l = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p P := IsPGroup.of_card hcard
  have hdvd_aut := hP.natCard_mulAut_dvd
  have hlt := hdvd.trans hdvd_aut
  rcases hl.dvd_mul.mp hlt with hfrat | hgl
  · exfalso
    have hfr_card : Nat.card (frattini P) ∣ p ^ 2 :=
      hcard ▸ Subgroup.card_subgroup_dvd_card (frattini P)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hfr_card
    have : l ∣ p ^ (k * Group.rank P) := by rwa [hk, ← pow_mul] at hfrat
    have hlp := (Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow this)
    omega
  · have hr_dvd : p ^ Group.rank P ∣ p ^ 2 := by
      rw [← hP.natCard_quotient_frattini_eq_pow_rank, ← hcard]
      exact Subgroup.card_quotient_dvd_card (frattini P)
    have hr_le : Group.rank P ≤ 2 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hr_dvd
    rw [card_gl_zmod_fin] at hgl
    interval_cases hrank : Group.rank P
    · rw [Fin.prod_univ_zero] at hgl; exact absurd (Nat.dvd_one.mp hgl) hl.ne_one
    · rw [Fin.prod_univ_one] at hgl
      simp only [Fin.val_zero, pow_zero, pow_one] at hgl
      have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
      exact absurd (Nat.le_of_dvd hpos hgl) (by omega)
    · rw [Fin.prod_univ_two] at hgl
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one] at hgl
      have hfact : (p ^ 2 - 1) * (p ^ 2 - p) = p * (p - 1) ^ 2 * (p + 1) := by
        have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
        have hp_le : p ≤ p ^ 2 := by nlinarith [hp.one_lt]
        zify [hp.pos, h1, hp_le]
        ring
      rw [hfact] at hgl
      rcases hl.dvd_mul.mp hgl with hmul | hp1
      · rcases hl.dvd_mul.mp hmul with hlp | hpm1
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hl hp).mp hlp) (by omega)
        · have : l ∣ p - 1 := hl.dvd_of_dvd_pow hpm1
          have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
          exact absurd (Nat.le_of_dvd hpos this) (by omega)
      · have hle : l ≤ p + 1 := Nat.le_of_dvd (by omega) hp1
        have hl_eq : l = p + 1 := by omega
        have hp2 : p = 2 := by
          rcases hp.eq_two_or_odd with rfl | hodd
          · rfl
          · exfalso
            have heven : 2 ∣ p + 1 := by omega
            rw [← hl_eq] at heven
            have hl2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hl).mp heven
            have hp2_le := hp.two_le
            omega
        exact ⟨hp2, by omega⟩

end IsPGroup

end
