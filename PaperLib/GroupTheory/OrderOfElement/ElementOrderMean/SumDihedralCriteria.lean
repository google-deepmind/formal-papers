module

public import PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.Basic
public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.GroupTheory.Nilpotent.Supersolvable

import PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.SemidirectProd
import PaperLib.GroupTheory.ElementOrderSum.CyclicMaximization
import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.Finite.Gaschutz.FrattiniSplitting
import PaperLib.GroupTheory.Nilpotent.FiniteSupersolvable
import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Tactic.Positivity
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Structure of Finite Groups Exceeding the Dihedral Arithmetic Element-Order Mean Ratio

Baniasad Azad–Khosravi (2021) structure theorems for finite groups $G$ satisfying
$\psi''(G) > \psi''(D_{2 p})$ for an odd prime $p > 2$: supersolvability, commutativity of the
derived subgroup $G'$, metabelianity $[G', G'] \le Z(G)$, $p$-nilpotency, normal
complementation of $O_p(G)$ and $O_{p'}(G)$, direct-product decomposition
$G \cong O_p(G) \times O_{p'}(G)$, and cyclicity of the $p$-core $O_p(G)$, proved under
standard Lean axioms in `namespace PaperLib.GroupTheory.OrderOfElement`.

## Main declarations

* `PaperLib.GroupTheory.OrderOfElement.isSupersolvable_of_elementOrderSumRatio_gt_dihedral`:
  supersolvability of $G$.
* `isMulCommutative_commutator_of_elementOrderSumRatio_gt_dihedral` (in
  `PaperLib.GroupTheory.OrderOfElement`): commutativity of $G' = [G, G]$.
* `commutator_commutator_le_center_of_elementOrderSumRatio_gt_dihedral` (in
  `PaperLib.GroupTheory.OrderOfElement`): central containment $[G', G'] \le Z(G)$.
* `PaperLib.GroupTheory.OrderOfElement.isPNilpotent_of_elementOrderSumRatio_gt_dihedral`:
  $p$-nilpotency of $G$.
* `isComplement'_pCore_piCore_of_elementOrderSumRatio_gt_dihedral` (in
  `PaperLib.GroupTheory.OrderOfElement`): complementation of $O_p(G)$ by $O_{p'}(G)$ in $G$.
* `PaperLib.GroupTheory.OrderOfElement.eq_pCore_mul_piCore_of_elementOrderSumRatio_gt_dihedral`:
  set factorization $G = O_p(G) \cdot O_{p'}(G)$.
* `mulEquiv_pCore_prod_piCore_of_elementOrderSumRatio_gt_dihedral` (in
  `PaperLib.GroupTheory.OrderOfElement`): group isomorphism $G \simeq^* O_p(G) \times O_{p'}(G)$.
* `PaperLib.GroupTheory.OrderOfElement.isCyclic_pCore_of_elementOrderSumRatio_gt_dihedral`:
  cyclicity of $O_p(G)$.

## References

* M. Baniasad Azad and B. Khosravi, *On two conjectures about the sum of element orders*,
  Canad. Math. Bull. **65** (2021), no. 1, 30–38, doi:10.4153/s0008439521000047.
* M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*,
  Israel J. Math. **238** (2020), no. 2, 629–637, doi:10.1007/s11856-020-2033-9.
* V. Grazian, C. Monetta, and M. Noce, *On the structure of finite groups determined by the
  arithmetic and geometric means of element orders*, Comm. Algebra **52** (2024), no. 7,
  2715–2723, doi:10.1080/00927872.2024.2305283.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, American
  Mathematical Society (2008), doi:10.1090/gsm/092, ISBN 978-0-8218-4344-4.
* D. J. S. Robinson, *A Course in the Theory of Groups*, Graduate Texts in Mathematics **80**,
  Springer, New York (1996), doi:10.1007/978-1-4419-8594-1, ISBN 978-1-4612-6443-9.
-/

public section

open scoped commutatorElement Pointwise IsMulCommutative

namespace PaperLib.GroupTheory.OrderOfElement

/-! ### Supersolvability and Abelian Derived Subgroup above $\psi''(D_{2 p})$ -/

section SupersolvableAndDerived

private lemma one_div_four_lt_elementOrderSumRatio_dihedral {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) :
    (1 / 4 : ℚ) < elementOrderSumRatio (DihedralGroup p) := by
  have hp_pos : (0 : ℚ) < p := by exact_mod_cast lt_trans (by decide : 0 < 2) hp2
  rw [elementOrderSumRatio_dihedral hp, div_lt_div_iff₀ (by norm_num) (mul_pos (by norm_num)
    (pow_pos hp_pos 2))]
  nlinarith

private lemma exists_zpowers_index_lt_four_of_elementOrderSumRatio_gt_dihedral
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hgt : elementOrderSumRatio (DihedralGroup p) < elementOrderSumRatio G) :
    ∃ x : G, (Subgroup.zpowers x).index < 4 := by
  have h14 : (1 / 4 : ℝ) < (elementOrderSumRatio G : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr
      ((one_div_four_lt_elementOrderSumRatio_dihedral hp hp2).trans hgt)
  obtain ⟨x, hx⟩ := exists_index_zpowers_lt_inv_of_elementOrderSumRatio_gt
    (by positivity : (0 : ℝ) < 1 / 4) h14
  rw [show ((1 / 4 : ℝ)⁻¹) = (4 : ℕ) by norm_num] at hx
  exact ⟨x, Nat.cast_lt.mp hx⟩

private lemma isSupersolvable_and_isMulCommutative_commutator_of_zpowers_index_lt_four
    {G : Type*} [Group G] [Finite G] (x : G) (hx : (Subgroup.zpowers x).index < 4) :
    Group.IsSupersolvable G ∧ IsMulCommutative ↥(_root_.commutator G) := by
  let C : Subgroup G := Subgroup.zpowers x
  have hcycC : IsCyclic C := inferInstanceAs (IsCyclic (Subgroup.zpowers x))
  have hC_pos : 0 < C.index := by rw [C.index_eq_card]; exact Nat.card_pos
  interval_cases hidx : C.index
  · have hC_top : C = ⊤ := Subgroup.index_eq_one.mp hidx
    have hcycG : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hC_top⟩
    let _ : CommGroup G := hcycG.commGroup
    exact ⟨inferInstance, ⟨⟨fun a b ↦ Subtype.ext (mul_comm (a : G) (b : G))⟩⟩⟩
  · have hC_norm : C.Normal := Subgroup.normal_of_index_eq_two hidx
    have hcardQ : Nat.card (G ⧸ C) = 2 := by rw [← C.index_eq_card, hidx]
    have : IsCyclic (G ⧸ C) := isCyclic_of_prime_card hcardQ
    have hcomm_le : _root_.commutator G ≤ C := by
      have hle := Group.Abelianization.commutator_le_ker (QuotientGroup.mk' C)
      rwa [QuotientGroup.ker_mk' C] at hle
    let _ : CommGroup C := hcycC.commGroup
    refine ⟨Group.IsSupersolvable.of_isCyclic_of_index_eq_two hidx,
      ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩⟩
    exact congrArg (Subtype.val : ↥C → G)
      (mul_comm (⟨(a : G), hcomm_le a.property⟩ : C) ⟨(b : G), hcomm_le b.property⟩)
  · let K : Subgroup G := C.normalCore
    have hKC : K ≤ C := C.normalCore_le
    have : K.Normal := C.normalCore_normal
    have hcycK : IsCyclic K :=
      isCyclic_of_injective (Subgroup.inclusion hKC) (Subgroup.inclusion_injective hKC)
    let e : (G ⧸ C) ≃ Fin 3 := Finite.equivFinOfCardEq (by rw [← C.index_eq_card, hidx])
    let pe : Equiv.Perm (G ⧸ C) ≃* Equiv.Perm (Fin 3) :=
      { toEquiv := Equiv.permCongr e
        map_mul' := fun σ τ ↦ by ext i; simp [Equiv.permCongr_apply] }
    let φ : G →* Equiv.Perm (Fin 3) :=
      pe.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ C))
    have hφ_ker : φ.ker = K := by
      rw [show K = C.normalCore from rfl, Subgroup.normalCore_eq_ker]
      ext g
      simp [φ, MonoidHom.mem_ker]
    let f : (G ⧸ K) →* Equiv.Perm (Fin 3) :=
      (QuotientGroup.kerLift φ).comp
        (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).toMonoidHom
    have hf_inj : Function.Injective f :=
      (QuotientGroup.kerLift_injective φ).comp (MulEquiv.injective _)
    have hQ_sup : Group.IsSupersolvable (G ⧸ K) := Group.IsSupersolvable.of_injective hf_inj
    have : IsCyclic ↥(QuotientGroup.mk' K).ker :=
      (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).isCyclic.mpr hcycK
    have hG_sup : Group.IsSupersolvable G :=
      Group.IsSupersolvable.of_isCyclic_ker (f := QuotientGroup.mk' K)
    have hcomm_cent : _root_.commutator G ≤ Subgroup.centralizer (K : Set G) := by
      let ψ : G →* MulAut K := MulAut.conjNormal
      have hle := Group.Abelianization.commutator_le_ker ψ
      intro g hg k hk
      have hconj : ψ g ⟨k, hk⟩ = ⟨k, hk⟩ := by rw [hle hg, MulAut.one_apply]
      have h1 : g * k * g⁻¹ = k := by
        simpa [ψ, MulAut.conjNormal_apply] using congrArg Subtype.val hconj
      calc k * g = (g * k * g⁻¹) * g := by rw [h1]
        _ = g * k := by group
    have hcomm_alt : ∀ g ∈ _root_.commutator G, φ g ∈ alternatingGroup (Fin 3) := fun g hg ↦ by
      rw [Equiv.Perm.mem_alternatingGroup]
      have hle := Group.Abelianization.commutator_le_ker (Equiv.Perm.sign.comp φ)
      exact MonoidHom.mem_ker.mp (hle hg)
    let θ : ↥(_root_.commutator G) →* alternatingGroup (Fin 3) :=
      (φ.comp (_root_.commutator G).subtype).codRestrict (alternatingGroup (Fin 3))
        fun g ↦ hcomm_alt g.val g.property
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hcycA3 : IsCyclic (alternatingGroup (Fin 3)) :=
      isCyclic_of_prime_card TauCeti.card_alternatingGroup_fin_three
    have hker_cent : θ.ker ≤ Subgroup.center ↥(_root_.commutator G) := by
      intro a ha
      rw [Subgroup.mem_center_iff]
      have haK : (a : G) ∈ K := by
        rw [← hφ_ker, MonoidHom.mem_ker]
        exact congrArg Subtype.val (MonoidHom.mem_ker.mp ha)
      intro b
      exact Subtype.ext ((hcomm_cent b.property (a : G) haK).symm)
    exact ⟨hG_sup, MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center θ hker_cent⟩

/-- **Baniasad Azad–Khosravi supersolvability theorem**: if $G$ is a finite group and $p > 2$ is
an odd prime with $\psi''(G) > \psi''(D_{2 p})$, then $G$ is supersolvable. -/
theorem isSupersolvable_of_elementOrderSumRatio_gt_dihedral {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hgt : elementOrderSumRatio (DihedralGroup p) < elementOrderSumRatio G) :
    Group.IsSupersolvable G := by
  obtain ⟨x, hx⟩ := exists_zpowers_index_lt_four_of_elementOrderSumRatio_gt_dihedral hp hp2 hgt
  exact (isSupersolvable_and_isMulCommutative_commutator_of_zpowers_index_lt_four x hx).1

/-- **Baniasad Azad–Khosravi abelian-derived theorem**: if $G$ is a finite group and $p > 2$ is
an odd prime with $\psi''(G) > \psi''(D_{2 p})$, then the derived subgroup $G' = [G, G]$ is
commutative. -/
theorem isMulCommutative_commutator_of_elementOrderSumRatio_gt_dihedral {G : Type*}
    [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hgt : elementOrderSumRatio (DihedralGroup p) < elementOrderSumRatio G) :
    IsMulCommutative ↥(_root_.commutator G) := by
  obtain ⟨x, hx⟩ := exists_zpowers_index_lt_four_of_elementOrderSumRatio_gt_dihedral hp hp2 hgt
  exact (isSupersolvable_and_isMulCommutative_commutator_of_zpowers_index_lt_four x hx).2

/-- **Baniasad Azad–Khosravi metabelian central-derived theorem**: if $G$ is a finite group and
$p > 2$ is an odd prime with $\psi''(G) > \psi''(D_{2 p})$, then
$[G', G'] \le Z(G)$. -/
theorem commutator_commutator_le_center_of_elementOrderSumRatio_gt_dihedral {G : Type*}
    [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hgt : elementOrderSumRatio (DihedralGroup p) < elementOrderSumRatio G) :
    ⁅_root_.commutator G, _root_.commutator G⁆ ≤ Subgroup.center G := by
  have hcomm :=
    isMulCommutative_commutator_of_elementOrderSumRatio_gt_dihedral hp hp2 hgt
  have hle : _root_.commutator G ≤ Subgroup.centralizer (_root_.commutator G : Set G) := by
    intro a ha b hb
    exact congrArg Subtype.val (mul_comm' (⟨b, hb⟩ : _root_.commutator G) ⟨a, ha⟩)
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer.mpr hle]
  exact bot_le

end SupersolvableAndDerived

/-! ### $p$-Nilpotency and Direct-Product Core Decomposition above $\psi''(D_{2 p})$ -/

section PNilpotencyAndDecomposition

private lemma elementOrderSum_le_sq_sub_add_one {H : Type*} [Group H] [Finite H] :
    Monoid.elementOrderSum H ≤ (Nat.card H) ^ 2 - Nat.card H + 1 := by
  classical
  let _ := Fintype.ofFinite H
  have hm_pos : 1 ≤ Nat.card H := Nat.card_pos
  have hcard_erase : (Finset.univ.erase (1 : H)).card = Nat.card H - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Nat.card_eq_fintype_card]
  have hsum : Monoid.elementOrderSum H =
      1 + ∑ x ∈ Finset.univ.erase (1 : H), orderOf x := by
    rw [Monoid.elementOrderSum_eq_sum,
      ← Finset.add_sum_erase Finset.univ (fun x : H ↦ orderOf x) (Finset.mem_univ 1), orderOf_one]
  have hle_each : ∑ x ∈ Finset.univ.erase (1 : H), orderOf x ≤ (Nat.card H - 1) * Nat.card H := by
    calc ∑ x ∈ Finset.univ.erase (1 : H), orderOf x
        ≤ ∑ _x ∈ Finset.univ.erase (1 : H), Nat.card H :=
          Finset.sum_le_sum fun x _ ↦ Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard x)
      _ = (Nat.card H - 1) * Nat.card H := by rw [Finset.sum_const, hcard_erase, smul_eq_mul]
  rw [hsum]
  refine (Nat.add_le_add_left hle_each 1).trans_eq ?_
  zify [hm_pos, show Nat.card H ≤ (Nat.card H) ^ 2 by nlinarith]; ring

private lemma elementOrderSum_prime_card {P : Type*} [Group P] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card P = p) : Monoid.elementOrderSum P = p ^ 2 - p + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic P := isCyclic_of_prime_card hcard
  rw [IsCyclic.elementOrderSum_eq, hcard]
  have h1 := hp.add_one_mul_cyclicElementOrderSum_pow 1
  rw [pow_one] at h1
  have h2 : (p + 1) * (p ^ 2 - p + 1) = p ^ (2 * 1 + 1) + 1 := by
    zify [hp.one_le, show p ≤ p ^ 2 by nlinarith]; ring
  exact Nat.mul_left_cancel (by positivity) (h1.trans h2.symm)

private lemma four_mul_elementOrderSum_le_dihedral_mul_sq {p m S : ℕ} (hp3 : 3 ≤ p) (hm3 : 3 ≤ m)
    (hS : S ≤ p * (m ^ 2 - m + 1) + (p - 1) ^ 2) :
    4 * S ≤ (p ^ 2 + p + 1) * m ^ 2 := by
  zify [show 1 ≤ p by omega, show 1 ≤ m by omega,
    show m ≤ m ^ 2 by nlinarith] at hS ⊢
  have hp_quad : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 3 * (p : ℤ) + 1 := by nlinarith
  have hm_sq : (9 : ℤ) ≤ (m : ℤ) ^ 2 := by nlinarith
  have hmain : ((p : ℤ) ^ 2 - 3 * (p : ℤ) + 1) * 9 ≤
      ((p : ℤ) ^ 2 - 3 * (p : ℤ) + 1) * (m : ℤ) ^ 2 := by nlinarith
  nlinarith

private lemma centralizer_normal_of_normal {G : Type*} [Group G] {P : Subgroup G} [P.Normal] :
    (Subgroup.centralizer (P : Set G)).Normal :=
  ⟨fun c hc g a ha ↦ by
    have hconj := hc (g⁻¹ * a * g) (‹P.Normal›.conj_mem' a ha g)
    calc a * (g * c * g⁻¹) = g * ((g⁻¹ * a * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * a * g)) * g⁻¹ := by rw [hconj]
      _ = (g * c * g⁻¹) * a := by group⟩

private lemma centralizer_sylow_eq_self_of_piCore_eq_bot {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) [(P : Subgroup G).Normal] [IsCyclic P]
    (hpi : Subgroup.piCore ({p}ᶜ : Set ℕ) G = ⊥) :
    Subgroup.centralizer ((P : Subgroup G) : Set G) = P := by
  have : Fact p.Prime := ⟨hp⟩
  let C : Subgroup G := Subgroup.centralizer ((P : Subgroup G) : Set G)
  have hPC : (P : Subgroup G) ≤ C := by
    let _ : CommGroup P := ‹IsCyclic P›.commGroup
    intro a ha b hb; exact congrArg Subtype.val (mul_comm (⟨b, hb⟩ : P) ⟨a, ha⟩)
  let P_C : Subgroup C := (P : Subgroup G).subgroupOf C
  have : P_C.Normal := Subgroup.normal_subgroupOf
  have hcop : (Nat.card P_C).Coprime P_C.index := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
    have hcard_PC : Nat.card P_C = p ^ k := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv, hk]
    have hndvd : ¬ p ∣ P_C.index := fun hdvd ↦
      P.not_dvd_index (hdvd.trans (Subgroup.relIndex_dvd_index_of_le hPC))
    rw [hcard_PC]; exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
  obtain ⟨H₀, hcompl₀⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hPC_cent : P_C ≤ Subgroup.center C := fun a ha ↦
    Subgroup.mem_center_iff.mpr fun b ↦ Subtype.ext (b.property (a : G) ha).symm
  have hH₀_norm : H₀.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hcompl₀.sup_eq_top]
    refine sup_le (fun a ha ↦ ?_) Subgroup.le_normalizer
    rw [Subgroup.mem_normalizer_iff]
    intro y
    have ha_cent : a ∈ Subgroup.center C := hPC_cent ha
    have hcomm : a * y * a⁻¹ = y := by
      rw [(Subgroup.mem_center_iff.mp ha_cent y).symm, mul_inv_cancel_right]
    simp [hcomm]
  have hH₀_pi : IsPiGroup ({p}ᶜ : Set ℕ) H₀ := by
    refine isPiGroup_iff_prime_dvd_card.mpr fun q _ hdvd hq ↦ ?_
    have hqp : q = p := by simpa using hq
    have hidx : Nat.card H₀ = P_C.index := by
      have h1 := hcompl₀.card_mul_card
      have h2 := P_C.card_mul_index
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2.symm)
    rw [hidx, hqp] at hdvd
    exact P.not_dvd_index (hdvd.trans (Subgroup.relIndex_dvd_index_of_le hPC))
  have : C.Normal := centralizer_normal_of_normal
  have hH₀_map : H₀.map C.subtype ≤ Subgroup.piCore ({p}ᶜ : Set ℕ) G :=
    (Subgroup.map_mono (Subgroup.le_piCore_of_isPiGroup hH₀_pi)).trans
      piCore_map_subtype_le_of_normal
  rw [hpi] at hH₀_map
  have hH₀_bot : H₀ = ⊥ := eq_bot_iff.mpr fun x hx ↦
    Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp
      (hH₀_map (Subgroup.mem_map_of_mem C.subtype hx))))
  have hcard_eq : Nat.card C = Nat.card P := by
    have h1 := hcompl₀.card_mul_card
    rw [hH₀_bot, Subgroup.card_bot, mul_one,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv] at h1
    exact h1.symm
  exact (Subgroup.eq_of_le_of_card_ge hPC hcard_eq.le).symm

/-- **Baniasad Azad–Khosravi $p$-nilpotency theorem**: if $G$ is a finite group and $p > 2$ is an
odd prime with $\psi''(G) > \psi''(D_{2 p})$, then $G$ is $p$-nilpotent. -/
theorem isPNilpotent_of_elementOrderSumRatio_gt_dihedral {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hgt : elementOrderSumRatio (DihedralGroup p) < elementOrderSumRatio G) :
    Group.IsPNilpotent p G := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  suffices ∀ (n : ℕ) (K : Type _) [Group K] [Finite K], Nat.card K = n →
      elementOrderSumRatio (DihedralGroup p) < elementOrderSumRatio K →
      Group.IsPNilpotent p K from this (Nat.card G) G rfl hgt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K _ _ hn hgtK
    by_contra hnot
    have hinv : (p : ℝ)⁻¹ < (elementOrderSumRatio K : ℝ) := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr
        ((inv_lt_elementOrderSumRatio_dihedral hp (by omega : 3 ≤ p)).trans hgtK)
    obtain ⟨P, hP_norm, hP_cyc⟩ :=
      exists_normal_isCyclic_sylow_of_elementOrderSumRatio_gt_inv hp hinv
    by_cases hpdvd : p ∣ Nat.card K
    · have hP_gt1 : 1 < Nat.card P := by
        rw [P.card_eq_multiplicity]
        have hpos := hp.factorization_pos_of_dvd Nat.card_pos.ne' hpdvd
        exact lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) p)
      have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hP_gt1
      have hpi_bot : Subgroup.piCore ({p}ᶜ : Set ℕ) K = ⊥ := by
        by_contra hne
        have h1lt : 1 < Nat.card (Subgroup.piCore ({p}ᶜ : Set ℕ) K) :=
          (Subgroup.one_lt_card_iff_ne_bot _).mpr hne
        have hcard_lt : Nat.card (K ⧸ Subgroup.piCore ({p}ᶜ : Set ℕ) K) < n := by
          rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup
            (Subgroup.piCore ({p}ᶜ : Set ℕ) K)]
          exact lt_mul_of_one_lt_right Nat.card_pos h1lt
        have hQ_gt : elementOrderSumRatio (DihedralGroup p) <
            elementOrderSumRatio (K ⧸ Subgroup.piCore ({p}ᶜ : Set ℕ) K) :=
          hgtK.trans (elementOrderSumRatio_lt_quotient hne)
        exact hnot (isPNilpotent_of_quotient_piCore (ih _ hcard_lt _ rfl hQ_gt))
      have hΦ_bot : frattini K = ⊥ := by
        by_contra hne
        have h1lt : 1 < Nat.card (frattini K) := (Subgroup.one_lt_card_iff_ne_bot _).mpr hne
        have hcard_lt : Nat.card (K ⧸ frattini K) < n := by
          rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini K)]
          exact lt_mul_of_one_lt_right Nat.card_pos h1lt
        have hQ_gt : elementOrderSumRatio (DihedralGroup p) <
            elementOrderSumRatio (K ⧸ frattini K) :=
          hgtK.trans (elementOrderSumRatio_lt_quotient hne)
        exact hnot (isPNilpotent_of_quotient_frattini hp (ih _ hcard_lt _ rfl hQ_gt))
      have hΦP_bot : frattini (P : Subgroup K) = ⊥ := by
        have hle := PaperLib.Subgroup.map_frattini_le_frattini_of_normal (P : Subgroup K)
        rw [hΦ_bot] at hle
        exact eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (Subtype.ext
          (Subgroup.mem_bot.mp (hle (Subgroup.mem_map_of_mem (P : Subgroup K).subtype hx))))
      have hcardP : Nat.card P = p := by
        have hiff := (P.isPGroup).isCyclic_iff_natCard_quotient_frattini_eq_prime
        have heq := hiff.mp hP_cyc
        rw [hΦP_bot] at heq
        rwa [Nat.card_congr QuotientGroup.quotientBot.toEquiv] at heq
      have hcent : Subgroup.centralizer ((P : Subgroup K) : Set K) = P :=
        centralizer_sylow_eq_self_of_piCore_eq_bot hp P hpi_bot
      have hcop_P : (Nat.card (P : Subgroup K)).Coprime (P : Subgroup K).index := by
        rw [hcardP]; exact hp.coprime_iff_not_dvd.mpr P.not_dvd_index
      obtain ⟨H, hcompl⟩ := Subgroup.exists_right_complement'_of_coprime hcop_P
      have hcop_H : p.Coprime (Nat.card H) := by
        have hidx : Nat.card H = (P : Subgroup K).index :=
          Nat.eq_of_mul_eq_mul_left Nat.card_pos
            (hcompl.card_mul_card.trans (P : Subgroup K).card_mul_index.symm)
        rw [hidx]; exact hp.coprime_iff_not_dvd.mpr P.not_dvd_index
      set m := Nat.card H
      have hm_pos : 1 ≤ m := Nat.card_pos
      rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with hm1 | hm2 | hm3
      · have hcardK : Nat.card K = p := by
          have hmul := hcompl.card_mul_card
          rw [hcardP, show Nat.card H = 1 from hm1, mul_one] at hmul
          exact hmul.symm
        exact hnot (IsPGroup.of_card (n := 1) (by simpa using hcardK)).isPNilpotent
      · rcases dihedral_or_bounds_of_prime_selfCentralizing_prime_complement P hp hp2
            hcardP hcent hcompl Nat.prime_two hm2 with ⟨-, ⟨e⟩⟩ | ⟨h3le, -⟩
        · exact absurd (elementOrderSumRatio_congr e) hgtK.ne'
        · omega
      · have hinf_bot : Subgroup.centralizer ((P : Subgroup K) : Set K) ⊓ H = ⊥ := by
          rw [hcent]; exact disjoint_iff.mp hcompl.disjoint
        have hsumK : Monoid.elementOrderSum K =
            p * Monoid.elementOrderSum H + (p - 1) ^ 2 := by
          rw [Monoid.elementOrderSum_eq_of_isComplement'_of_isCyclic_isPGroup hp P.isPGroup
            hcop_H hcompl, hcardP, hinf_bot, Monoid.elementOrderSum_bot, mul_one,
            elementOrderSum_prime_card hp hcardP]
          congr 1
          have hle_pp : p ≤ p ^ 2 - p + 1 := by
            zify [show p ≤ p ^ 2 by nlinarith]; nlinarith
          zify [hp.one_le, show p ≤ p ^ 2 by nlinarith, hle_pp]; ring
        have hle_sum : Monoid.elementOrderSum K ≤ p * (m ^ 2 - m + 1) + (p - 1) ^ 2 := by
          rw [hsumK]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left p elementOrderSum_le_sq_sub_add_one) _
        have hnat_le :=
          four_mul_elementOrderSum_le_dihedral_mul_sq (by omega : 3 ≤ p) hm3 hle_sum
        have hleQ :
            elementOrderSumRatio K ≤ elementOrderSumRatio (DihedralGroup p) := by
          rw [elementOrderSumRatio_def, elementOrderSumRatio_dihedral hp,
            ← hcompl.card_mul_card, hcardP]
          push_cast
          change (Monoid.elementOrderSum K : ℚ) / (((p : ℚ) * (m : ℚ)) ^ 2) ≤
            ((p : ℚ) ^ 2 + (p : ℚ) + 1) / (4 * (p : ℚ) ^ 2)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hq : (4 : ℚ) * (Monoid.elementOrderSum K : ℚ) ≤
              ((p : ℚ) ^ 2 + (p : ℚ) + 1) * (m : ℚ) ^ 2 := by exact_mod_cast hnat_le
          calc (Monoid.elementOrderSum K : ℚ) * (4 * (p : ℚ) ^ 2)
              = (4 * (Monoid.elementOrderSum K : ℚ)) * (p : ℚ) ^ 2 := by ring
            _ ≤ (((p : ℚ) ^ 2 + (p : ℚ) + 1) * (m : ℚ) ^ 2) * (p : ℚ) ^ 2 :=
                mul_le_mul_of_nonneg_right hq (by positivity)
            _ = ((p : ℚ) ^ 2 + (p : ℚ) + 1) * ((p : ℚ) * (m : ℚ)) ^ 2 := by ring
        exact hgtK.not_ge hleQ
    · have hpiK : IsPiGroup ({p}ᶜ : Set ℕ) K :=
        isPiGroup_iff_prime_dvd_card.mpr fun q _ hdvd hq ↦ by
          have hqp : q = p := by simpa using hq
          exact hpdvd (hqp ▸ hdvd)
      exact hnot hpiK.isPNilpotent

private lemma pCore_eq_normal_sylow_of_gt_dihedral {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p)
    (hgt : elementOrderSumRatio (DihedralGroup p) < elementOrderSumRatio G) :
    ∃ P : Sylow p G, (P : Subgroup G).Normal ∧ IsCyclic P ∧
      Subgroup.pCore p G = (P : Subgroup G) := by
  have hinv : (p : ℝ)⁻¹ < (elementOrderSumRatio G : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr
      ((inv_lt_elementOrderSumRatio_dihedral hp (by omega : 3 ≤ p)).trans hgt)
  obtain ⟨P, hP_norm, hP_cyc⟩ :=
    exists_normal_isCyclic_sylow_of_elementOrderSumRatio_gt_inv hp hinv
  have hpCore_eq : Subgroup.pCore p G = (P : Subgroup G) := by
    rw [Subgroup.pCore_eq_normalCore_sylow P]
    exact le_antisymm (P : Subgroup G).normalCore_le
      ((Subgroup.normal_le_normalCore (H := (P : Subgroup G))).mpr le_rfl)
  exact ⟨P, hP_norm, hP_cyc, hpCore_eq⟩

/-- **Baniasad Azad–Khosravi core-complementation theorem**: if $G$ is a finite group and $p > 2$
is an odd prime with $\psi''(G) > \psi''(D_{2 p})$, then $O_{p'}(G)$ complements $O_p(G)$ in
$G$. -/
theorem isComplement'_pCore_piCore_of_elementOrderSumRatio_gt_dihedral {G : Type*} [Group G]
    [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hgt : elementOrderSumRatio (DihedralGroup p) < elementOrderSumRatio G) :
    (Subgroup.pCore p G).IsComplement' (Subgroup.piCore ({p}ᶜ : Set ℕ) G) := by
  have hpnil := isPNilpotent_of_elementOrderSumRatio_gt_dihedral hp hp2 hgt
  obtain ⟨P, -, -, hpCore_eq⟩ := pCore_eq_normal_sylow_of_gt_dihedral hp hp2 hgt
  obtain ⟨N, hN_norm, hN_pi, hN_compl⟩ :=
    (Group.isPNilpotent_iff_exists_normal_isComplement'_sylow hp).mp hpnil
  have hN_eq : N = Subgroup.piCore ({p}ᶜ : Set ℕ) G :=
    (Group.eq_piCore_of_normal_of_isComplement'_sylow hp hN_pi (hN_compl P)).1
  rw [hpCore_eq, ← hN_eq]
  exact (hN_compl P).symm

/-- **Baniasad Azad–Khosravi set-factorization theorem**: if $G$ is a finite group and $p > 2$ is
an odd prime with $\psi''(G) > \psi''(D_{2 p})$, then $G = O_p(G) \cdot O_{p'}(G)$. -/
theorem eq_pCore_mul_piCore_of_elementOrderSumRatio_gt_dihedral {G : Type*} [Group G]
    [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hgt : elementOrderSumRatio (DihedralGroup p) < elementOrderSumRatio G) :
    Set.univ = (Subgroup.pCore p G : Set G) * (Subgroup.piCore ({p}ᶜ : Set ℕ) G : Set G) := by
  have hcompl := isComplement'_pCore_piCore_of_elementOrderSumRatio_gt_dihedral hp hp2 hgt
  refine (Set.eq_univ_iff_forall.mpr fun g ↦ ?_).symm
  obtain ⟨⟨a, b⟩, hab⟩ := hcompl.2 g
  exact ⟨(a : G), a.property, (b : G), b.property, hab⟩

/-- **Baniasad Azad–Khosravi direct-product decomposition theorem**: if $G$ is a finite group and
$p > 2$ is an odd prime with $\psi''(G) > \psi''(D_{2 p})$, then
$G \simeq^* O_p(G) \times O_{p'}(G)$. -/
theorem mulEquiv_pCore_prod_piCore_of_elementOrderSumRatio_gt_dihedral {G : Type*} [Group G]
    [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hgt : elementOrderSumRatio (DihedralGroup p) < elementOrderSumRatio G) :
    Nonempty (G ≃* ↥(Subgroup.pCore p G) × ↥(Subgroup.piCore ({p}ᶜ : Set ℕ) G)) :=
  ⟨(Subgroup.mulEquivProdOfNormalIsComplement
    (isComplement'_pCore_piCore_of_elementOrderSumRatio_gt_dihedral hp hp2 hgt)).symm⟩

/-- **Baniasad Azad–Khosravi cyclic $p$-core theorem**: if $G$ is a finite group and $p > 2$ is
an odd prime with $\psi''(G) > \psi''(D_{2 p})$, then $O_p(G)$ is cyclic. -/
theorem isCyclic_pCore_of_elementOrderSumRatio_gt_dihedral {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hgt : elementOrderSumRatio (DihedralGroup p) < elementOrderSumRatio G) :
    IsCyclic (Subgroup.pCore p G) := by
  obtain ⟨P, -, hP_cyc, hpCore_eq⟩ := pCore_eq_normal_sylow_of_gt_dihedral hp hp2 hgt
  rwa [hpCore_eq]

end PNilpotencyAndDecomposition

end PaperLib.GroupTheory.OrderOfElement
