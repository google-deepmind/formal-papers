module

public import PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.Basic
public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.GroupTheory.Nilpotent.Supersolvable

import PaperLib.GroupTheory.OrderOfElement.ElementOrderMean.SemidirectProd
import PaperLib.GroupTheory.ElementOrderSum.CyclicMaximization
import PaperLib.GroupTheory.ElementOrderSum.SpecificGroups
import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.Finite.Gaschutz.FrattiniSplitting
import PaperLib.GroupTheory.Nilpotent.FiniteSupersolvable
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Positivity

/-!
# Index-Based Structural Criteria for Element-Order Mean Ratios

Structural group-theoretic criteria derived from element-order arithmetic and geometric mean
ratios $\psi''(G) = \psi(G) / |G|^2$ and $l(G) = \rho(G)^{1 / |G|} / |G|$ via the averaging
principle for cyclic-subgroup index bounds, proved unconditionally under standard Lean axioms in
`namespace PaperLib.GroupTheory.OrderOfElement`.

## Main declarations

* `PaperLib.GroupTheory.OrderOfElement.isCyclic_of_elementOrderSumRatio_gt_zmod_two_prod`,
  `PaperLib.GroupTheory.OrderOfElement.isCyclic_of_elementOrderProdRatio_gt_zmod_two_prod`:
  cyclicity criteria above $C_2 \times C_2$.
* `isMulCommutative_of_elementOrderSumRatio_gt_quaternionGroup_two`,
  `isMulCommutative_of_elementOrderProdRatio_gt_quaternionGroup_two` (in
  `PaperLib.GroupTheory.OrderOfElement`): commutativity criteria above $Q_8$.
* `PaperLib.GroupTheory.OrderOfElement.isNilpotent_of_elementOrderSumRatio_gt_perm_fin_three`,
  `PaperLib.GroupTheory.OrderOfElement.isNilpotent_of_elementOrderProdRatio_gt_perm_fin_three`:
  nilpotency criteria above $S_3$.
* `isSupersolvable_of_elementOrderSumRatio_gt_alternatingGroup_fin_four`,
  `isSupersolvable_of_elementOrderProdRatio_gt_alternatingGroup_fin_four`,
  `isPNilpotent_two_of_elementOrderSumRatio_gt_alternatingGroup_fin_four`,
  `isPNilpotent_two_of_elementOrderProdRatio_gt_alternatingGroup_fin_four` (in
  `PaperLib.GroupTheory.OrderOfElement`): supersolvability and $2$-nilpotency criteria above $A_4$.

## References

* M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*,
  Israel J. Math. **238** (2020), no. 2, 629–637, doi:10.1007/s11856-020-2033-9.
* M. Baniasad Azad and B. Khosravi, *On two conjectures about the sum of element orders*,
  Canad. Math. Bull. **65** (2021), no. 1, 30–38, doi:10.4153/s0008439521000047.
* V. Grazian, C. Monetta, and M. Noce, *On the structure of finite groups determined by the
  arithmetic and geometric means of element orders*, Comm. Algebra **52** (2024), no. 7,
  2715–2723, doi:10.1080/00927872.2024.2305283.
* I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, American
  Mathematical Society (2008), doi:10.1090/gsm/092, ISBN 978-0-8218-4344-4.
* D. J. S. Robinson, *A Course in the Theory of Groups*, Springer New York (1996),
  doi:10.1007/978-1-4419-8594-1, ISBN 978-1-4612-6443-9.
-/

public section

open scoped commutatorElement IsMulCommutative Pointwise

namespace PaperLib.GroupTheory.OrderOfElement

/-! ### Benchmark Inequalities and Maximal-Cyclic $2$-Group Bounds -/

section BenchmarkInequalities

private lemma one_div_three_lt_prodRatio_perm_fin_three :
    (1 / 3 : ℝ) < elementOrderProdRatio (Equiv.Perm (Fin 3)) := by
  rw [elementOrderProdRatio_perm_fin_three]
  have hpow : ((1 / 3 : ℝ) ^ 6) <
      ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 6 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_natCast ((3 : ℝ) ^ _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  have hnonneg : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
  exact lt_of_pow_lt_pow_left₀ 6 hnonneg hpow

private lemma prodRatio_perm_fin_three_lt_three_div_eight :
    elementOrderProdRatio (Equiv.Perm (Fin 3)) < (3 / 8 : ℝ) := by
  rw [elementOrderProdRatio_perm_fin_three]
  have hpow : ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 : ℝ) ^ (-(2 / 3 : ℝ))) ^ 6 < (3 / 8 : ℝ) ^ 6 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_natCast ((3 : ℝ) ^ _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 6 (by norm_num) hpow

private lemma three_div_eight_lt_prodRatio_quaternionGroup_two :
    (3 / 8 : ℝ) < elementOrderProdRatio (QuaternionGroup 2) := by
  rw [elementOrderProdRatio_quaternionGroup_two]
  have hpow : (3 / 8 : ℝ) ^ 8 < ((2 : ℝ) ^ (-(11 / 8 : ℝ))) ^ 8 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 8 (by positivity) hpow

private lemma prodRatio_quaternionGroup_two_lt_zmod_two_prod :
    elementOrderProdRatio (QuaternionGroup 2) <
      elementOrderProdRatio (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  rw [elementOrderProdRatio_quaternionGroup_two,
    elementOrderProdRatio_zmod_two_prod]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by norm_num)

private lemma prodRatio_perm_fin_three_lt_quaternionGroup_two :
    elementOrderProdRatio (Equiv.Perm (Fin 3)) <
      elementOrderProdRatio (QuaternionGroup 2) :=
  prodRatio_perm_fin_three_lt_three_div_eight.trans
    three_div_eight_lt_prodRatio_quaternionGroup_two

private lemma one_div_five_lt_prodRatio_alternatingGroup_fin_four :
    (1 / 5 : ℝ) < elementOrderProdRatio (alternatingGroup (Fin 4)) := by
  rw [elementOrderProdRatio_alternatingGroup_fin_four]
  have hpow : (1 / 5 : ℝ) ^ 12 <
      ((2 : ℝ) ^ (-(7 / 4 : ℝ)) * (3 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 12 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_natCast ((3 : ℝ) ^ _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 12 (by positivity) hpow

private lemma sumRatio_lt_three_div_eight_of_card_two_pow {G : Type*} [Group G] {n N : ℕ}
    (hcard : Nat.card G = 2 ^ n) (hsum : 3 * Monoid.elementOrderSum G = N)
    (hlt : 8 * N < 9 * 2 ^ (2 * n)) :
    (elementOrderSumRatio G : ℝ) < 3 / 8 := by
  have hq : elementOrderSumRatio G < 3 / 8 := by
    rw [elementOrderSumRatio_def, hcard]
    push_cast
    have hpow : ((2 : ℚ) ^ n) ^ 2 = (2 : ℚ) ^ (2 * n) := by rw [← pow_mul, mul_comm]
    rw [hpow, div_lt_iff₀ (by positivity)]
    have hsumQ : (3 : ℚ) * (Monoid.elementOrderSum G : ℚ) = N := by exact_mod_cast hsum
    have hltQ : (8 : ℚ) * N < 9 * (2 : ℚ) ^ (2 * n) := by exact_mod_cast hlt
    linarith
  simpa using Rat.cast_lt (K := ℝ).mpr hq

private lemma sumRatio_two_group_maximal_cyclic_bounds {G : Type*} [Group G] {n : ℕ}
    (hcard : Nat.card G = 2 ^ n) (hnc : ¬ IsCyclic G) {A : Subgroup G} [IsCyclic A]
    (hA : A.index = 2) :
    (IsMulCommutative G ∧ elementOrderSumRatio G = 7 / 16 ∧
        elementOrderProdRatio G = (2 : ℝ) ^ (-(5 / 4 : ℝ))) ∨
      (elementOrderSumRatio G = 27 / 64 ∧
        elementOrderProdRatio G = (2 : ℝ) ^ (-(11 / 8 : ℝ))) ∨
      (elementOrderSumRatio G : ℝ) < 3 / 8 := by
  rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hcard hnc hA with
    he | ⟨hn4, ⟨e⟩⟩ | ⟨hn3, ⟨e⟩⟩ | ⟨hn3, ⟨e⟩⟩ | ⟨hn4, ⟨e⟩⟩
  · obtain ⟨e⟩ := he
    have hn2 : 2 ≤ n := IsPGroup.two_le_of_card_two_pow_not_isCyclic hcard hnc
    rcases eq_or_lt_of_le hn2 with rfl | hn3
    · refine Or.inl ⟨{ is_comm := ⟨fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩ },
        ?_, ?_⟩
      · rw [elementOrderSumRatio_congr e]
        exact elementOrderSumRatio_zmod_two_prod
      · rw [elementOrderProdRatio_congr e]
        exact elementOrderProdRatio_zmod_two_prod
    · refine Or.inr (Or.inr ?_)
      rw [elementOrderSumRatio_congr e]
      have hcardH : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (n - 1)))) =
          2 ^ n := by rw [Nat.card_congr e.toEquiv.symm, hcard]
      refine sumRatio_lt_three_div_eight_of_card_two_pow hcardH
        (Monoid.three_mul_elementOrderSum_zmod_two_prod_two_pow (by omega)) ?_
      have hpow : 64 ≤ 2 ^ (2 * n) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 6 ≤ 2 * n)
      omega
  · refine Or.inr (Or.inr ?_)
    rw [elementOrderSumRatio_congr e]
    refine sumRatio_lt_three_div_eight_of_card_two_pow (ModularMaximalCyclicGroup.nat_card 2 _)
      (ModularMaximalCyclicGroup.three_mul_elementOrderSum_two_sub_three hn4) ?_
    have hge : 64 ≤ 2 ^ (2 * n) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 6 ≤ 2 * n)
    rw [show 2 * (n - 3 + 3) = 2 * n by omega]; omega
  · refine Or.inr (Or.inr ?_)
    rw [elementOrderSumRatio_congr e]
    have hcardD : Nat.card (DihedralGroup (2 ^ (n - 1))) = 2 ^ n := by
      rw [DihedralGroup.nat_card, ← pow_succ', Nat.sub_add_cancel (by omega)]
    refine sumRatio_lt_three_div_eight_of_card_two_pow hcardD
      (DihedralGroup.three_mul_elementOrderSum_two_pow (by omega)) ?_
    have h2 : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by rw [← pow_succ']; congr 1; omega
    have hge : 8 ≤ 2 ^ n := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ n)
    have hsq : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
    nlinarith
  · rcases eq_or_lt_of_le hn3 with rfl | hn4
    · refine Or.inr (Or.inl ⟨?_, ?_⟩)
      · rw [elementOrderSumRatio_congr e]
        simpa using elementOrderSumRatio_quaternionGroup_two
      · rw [elementOrderProdRatio_congr e]
        simpa using elementOrderProdRatio_quaternionGroup_two
    · refine Or.inr (Or.inr ?_)
      rw [elementOrderSumRatio_congr e]
      have hcardQ : Nat.card (QuaternionGroup (2 ^ (n - 2))) = 2 ^ n := by
        rw [QuaternionGroup.nat_card_two_pow]; congr 1; omega
      refine sumRatio_lt_three_div_eight_of_card_two_pow hcardQ
        (QuaternionGroup.three_mul_elementOrderSum_two_pow (by omega)) ?_
      have h2 : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by rw [← pow_succ']; congr 1; omega
      have h3 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
      have hge : 16 ≤ 2 ^ n := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ n)
      have hsq : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
      nlinarith
  · refine Or.inr (Or.inr ?_)
    rw [elementOrderSumRatio_congr e]
    have hcardSD : Nat.card (SemidihedralGroup (n - 4)) = 2 ^ n := by
      rw [SemidihedralGroup.nat_card]; congr 1; omega
    refine sumRatio_lt_three_div_eight_of_card_two_pow hcardSD
      (SemidihedralGroup.three_mul_elementOrderSum_sub_four hn4) ?_
    have h2 : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by rw [← pow_succ']; congr 1; omega
    have h1 : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    have hge : 16 ≤ 2 ^ n := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ n)
    have hsq : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
    nlinarith

end BenchmarkInequalities

/-! ### Central Odd-Sylow Splitting and Index-Two Structural Dichotomy -/

section IndexTwoDichotomy

private lemma peel_central_odd_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hp_dvd : p ∣ Nat.card G) (P : Sylow p G) [IsCyclic P]
    (hcent : (P : Subgroup G) ≤ Subgroup.center G) :
    ∃ K : Subgroup G, Nat.card K < Nat.card G ∧
      elementOrderSumRatio G < elementOrderSumRatio K ∧
      elementOrderProdRatio G < elementOrderProdRatio K ∧
      (IsCyclic K → IsCyclic G) ∧ (IsMulCommutative K → IsMulCommutative G) ∧
      (Group.IsNilpotent K → Group.IsNilpotent G) := by
  have : Fact p.Prime := ⟨hp⟩
  have hPnorm : (P : Subgroup G).Normal := Subgroup.normal_of_le_center hcent
  obtain ⟨e_card, he_card⟩ : ∃ k : ℕ, Nat.card (P : Subgroup G) = p ^ k :=
    IsPGroup.iff_card.mp P.isPGroup
  have hk_pos : 1 ≤ e_card := by
    have h1 : (Nat.card G).factorization p = e_card := by
      have hP_card := P.card_eq_multiplicity
      rw [he_card] at hP_card
      exact Nat.pow_right_injective hp.two_le hP_card.symm
    rw [← h1]
    exact hp.factorization_pos_of_dvd Nat.card_pos.ne' hp_dvd
  have hP_gt1 : 1 < Nat.card (P : Subgroup G) := by
    rw [he_card]; exact lt_of_lt_of_le hp.one_lt (Nat.le_self_pow (by omega) p)
  have : Nontrivial (P : Subgroup G) := Finite.one_lt_card_iff_nontrivial.mp hP_gt1
  have hcop_idx : (Nat.card (P : Subgroup G)).Coprime (P : Subgroup G).index := by
    rw [he_card]; exact (hp.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left e_card
  obtain ⟨K, hcompl⟩ := Subgroup.exists_right_complement'_of_coprime hcop_idx
  have hK_norm : K.Normal := by
    constructor; intro k hk g
    obtain ⟨⟨a, b⟩, hab⟩ := hcompl.surjective g
    have hcomm : Commute (a : G) ((b : G) * k * (b : G)⁻¹) :=
      (Subgroup.mem_center_iff.mp (hcent a.property) _).symm
    have hconj : g * k * g⁻¹ = (b : G) * k * (b : G)⁻¹ := by
      calc g * k * g⁻¹ = (a : G) * ((b : G) * k * (b : G)⁻¹) * (a : G)⁻¹ := by rw [← hab]; group
        _ = (b : G) * k * (b : G)⁻¹ := by rw [hcomm.eq]; group
    exact hconj ▸ K.mul_mem (K.mul_mem b.property hk) (K.inv_mem b.property)
  have hK_card : Nat.card K = (P : Subgroup G).index := Nat.eq_of_mul_eq_mul_left Nat.card_pos
    (hcompl.card_mul_card.trans (P : Subgroup G).card_mul_index.symm)
  have hcop : (Nat.card (P : Subgroup G)).Coprime (Nat.card K) := by rw [hK_card]; exact hcop_idx
  let e : ↥(P : Subgroup G) × ↥K ≃* G := Subgroup.mulEquivProdOfNormalIsComplement hcompl
  have hcardK_lt : Nat.card K < Nat.card G := by
    rw [← hcompl.card_mul_card]; exact lt_mul_of_one_lt_left Nat.card_pos hP_gt1
  have hsum_lt : elementOrderSumRatio G < elementOrderSumRatio K := by
    rw [elementOrderSumRatio_eq_mul_of_normal_isComplement hcompl hcop]
    exact mul_lt_of_lt_one_left (elementOrderSumRatio_pos K)
      (elementOrderSumRatio_lt_one _)
  have hprod_lt : elementOrderProdRatio G < elementOrderProdRatio K := by
    rw [elementOrderProdRatio_eq_mul_of_normal_isComplement hcompl hcop]
    exact mul_lt_of_lt_one_left (elementOrderProdRatio_pos K)
      (elementOrderProdRatio_lt_one _)
  refine ⟨K, hcardK_lt, hsum_lt, hprod_lt, fun hK ↦ ?_, fun hK ↦ ?_, fun hK ↦ ?_⟩
  · have : IsCyclic (↥(P : Subgroup G) × ↥K) :=
      Group.isCyclic_prod_iff.mpr ⟨inferInstance, hK, hcop⟩
    exact isCyclic_of_surjective e e.surjective
  · have : IsMulCommutative (↥(P : Subgroup G) × ↥K) :=
      ⟨⟨fun x y ↦ Prod.ext (mul_comm' x.1 y.1) (mul_comm' x.2 y.2)⟩⟩
    exact ⟨⟨fun x y ↦ e.symm.injective (by simp [map_mul, mul_comm'])⟩⟩
  · have : Group.IsNilpotent (P : Subgroup G) := P.isPGroup.isNilpotent
    exact (Group.isNilpotent_congr e).mp inferInstance

private lemma inv_mul_pow_mul' {G : Type*} [Group G] (b a : G) (s : ℕ) :
    b⁻¹ * a ^ s * b = (b⁻¹ * a * b) ^ s := by
  induction s with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_succ, ← ih]; group

private lemma prod_dvd_of_pairwise_coprime_prime_pow' {P : Finset ℕ} {e : ℕ → ℕ} {a : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hdvd : ∀ p ∈ P, p ^ e p ∣ a) :
    (∏ p ∈ P, p ^ e p) ∣ a := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hne : p ≠ q := fun heq ↦ hps (heq ▸ hq)
      exact ((Nat.coprime_primes hp (hs q hq)).mpr hne).pow (e p) (e q)
    rw [Finset.prod_insert hps]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
      (ih hs fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq))

private lemma two_coset_dichotomy {G : Type*} [Group G] [Finite G] {C : Subgroup G}
    (hC_idx : C.index = 2) {b₀ : G} (hb₀ : b₀ ∉ C) (g : G) :
    g ∈ C ∨ b₀⁻¹ * g ∈ C := by
  classical
  have : C.Normal := Subgroup.normal_of_index_eq_two hC_idx
  let _ := Fintype.ofFinite (G ⧸ C)
  have hq_card : Fintype.card (G ⧸ C) = 2 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hC_idx]
  have hne : (1 : G ⧸ C) ≠ QuotientGroup.mk b₀ := fun heq ↦
    hb₀ ((QuotientGroup.eq_one_iff b₀).mp heq.symm)
  have huniv : ({(1 : G ⧸ C), QuotientGroup.mk b₀} : Finset (G ⧸ C)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hne, hq_card]
  have hmem : QuotientGroup.mk g ∈ ({(1 : G ⧸ C), QuotientGroup.mk b₀} : Finset (G ⧸ C)) :=
    huniv ▸ Finset.mem_univ _
  rcases Finset.mem_insert.mp hmem with h1 | h2
  · exact Or.inl ((QuotientGroup.eq_one_iff g).mp h1)
  · rw [Finset.mem_singleton] at h2
    refine Or.inr ((QuotientGroup.eq_one_iff (b₀⁻¹ * g)).mp ?_)
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← h2, inv_mul_cancel]

private lemma inv_conj_odd_part_of_no_central_odd_sylow {G : Type*} [Group G] [Finite G] {x : G}
    (hC_idx : (Subgroup.zpowers x).index = 2)
    (hno_cent : ∀ (p : ℕ), p.Prime → 2 < p → p ∣ Nat.card G →
      ∀ P : Sylow p G, ¬ (P : Subgroup G) ≤ Subgroup.center G)
    {k u : ℕ} (hk : k = (Nat.card (Subgroup.zpowers x)).factorization 2)
    (hu : u = Nat.card (Subgroup.zpowers x) / 2 ^ k) :
    ∀ g : G, g ∉ Subgroup.zpowers x → ∀ y ∈ Subgroup.zpowers (x ^ (2 ^ k)),
      g⁻¹ * y * g = y⁻¹ := by
  let C : Subgroup G := Subgroup.zpowers x
  have : C.Normal := Subgroup.normal_of_index_eq_two hC_idx
  have hC_card : Nat.card C = 2 ^ k * u := by
    rw [hu, hk, Nat.mul_div_cancel' (Nat.ordProj_dvd _ 2)]
  have hord_x : orderOf x = 2 ^ k * u := by rw [← Nat.card_zpowers, ← hC_card]
  have hndvd2 : ¬ 2 ∣ u := by
    rw [hu, hk]; exact Nat.not_dvd_ordCompl Nat.prime_two Nat.card_pos.ne'
  have hu_odd : Odd u := Nat.not_even_iff_odd.mp fun he ↦ hndvd2 (even_iff_two_dvd.mp he)
  have hu_pos : 0 < u := hu_odd.pos
  obtain ⟨b₀, hb₀⟩ : ∃ b : G, b ∉ C := by
    by_contra hall; push Not at hall
    have htop : C = ⊤ := eq_top_iff.mpr fun z _ ↦ hall z
    have hidx1 : C.index = 1 := htop ▸ Subgroup.index_top
    change C.index = 2 at hC_idx
    omega
  have hb₀_conj : b₀⁻¹ * x * b₀ ∈ C := ‹C.Normal›.conj_mem' x (Subgroup.mem_zpowers x) b₀
  obtain ⟨z₀, hz₀⟩ := Subgroup.mem_zpowers_iff.mp hb₀_conj
  have hpos_ord : (0 : ℤ) < (orderOf x : ℤ) := Nat.cast_pos.mpr (orderOf_pos x)
  set r : ℕ := (z₀ % (orderOf x : ℤ)).toNat
  have hr : x ^ r = b₀⁻¹ * x * b₀ := by
    have hz' : x ^ r = x ^ z₀ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z₀ hpos_ord.ne'), zpow_mod_orderOf]
    exact hz'.trans hz₀
  have hb₀_sq : b₀ ^ 2 ∈ C := by
    let q : G ⧸ C := QuotientGroup.mk b₀
    let _ := Fintype.ofFinite (G ⧸ C)
    have hq_card : Fintype.card (G ⧸ C) = 2 := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hC_idx]
    have hq : q ^ 2 = 1 := hq_card ▸ pow_card_eq_one
    rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
  have hr_sq_mod : r ^ 2 ≡ 1 [MOD 2 ^ k * u] := by
    have hconj2 : (b₀ ^ 2)⁻¹ * x * (b₀ ^ 2) = x ^ (r ^ 2) := by
      calc (b₀ ^ 2)⁻¹ * x * (b₀ ^ 2) = b₀⁻¹ * (b₀⁻¹ * x * b₀) * b₀ := by rw [sq]; group
        _ = b₀⁻¹ * x ^ r * b₀ := by rw [← hr]
        _ = (b₀⁻¹ * x * b₀) ^ r := inv_mul_pow_mul' b₀ x r
        _ = (x ^ r) ^ r := by rw [← hr]
        _ = x ^ (r ^ 2) := by rw [← pow_mul, sq]
    have hcomm_sq : (b₀ ^ 2)⁻¹ * x * (b₀ ^ 2) = x := by
      obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hb₀_sq; rw [← hs]; group
    have hpow_eq : x ^ (r ^ 2) = x ^ 1 := by rw [← hconj2, hcomm_sq, pow_one]
    rwa [pow_eq_pow_iff_modEq, hord_x] at hpow_eq
  have hG_card : Nat.card G = 2 ^ (k + 1) * u := by
    rw [← C.card_mul_index, hC_idx, hC_card]; ring
  have hpa_dvd : ∀ p ∈ u.primeFactors, p ^ (u.factorization p) ∣ r + 1 := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd_u : p ∣ u := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_ne2 : p ≠ 2 := fun h2 ↦ hndvd2 (h2 ▸ hp_dvd_u)
    have hp2 : 2 < p := lt_of_le_of_ne hp.two_le hp_ne2.symm
    set a : ℕ := u.factorization p
    have hpa_dvd_u : p ^ a ∣ u := Nat.ordProj_dvd u p
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hr_eq : r = 0 := by omega
      have hmod_p : 0 ^ 2 ≡ 1 [MOD p] :=
        (hr_eq ▸ hr_sq_mod).of_dvd (hp_dvd_u.trans (dvd_mul_left u (2 ^ k)))
      rw [zero_pow (by decide), Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt hp.one_lt] at hmod_p
      omega
    have hsub_mul : (r - 1) * (r + 1) = r ^ 2 - 1 := by
      zify [hr1, Nat.one_le_pow 2 r hr1]
      ring
    have hu_dvd_prod : u ∣ (r - 1) * (r + 1) := by
      rw [hsub_mul]
      exact (dvd_mul_left u (2 ^ k)).trans
        ((Nat.modEq_iff_dvd' (Nat.one_le_pow 2 r hr1)).mp hr_sq_mod.symm)
    have hpa_dvd_prod : p ^ a ∣ (r - 1) * (r + 1) := hpa_dvd_u.trans hu_dvd_prod
    have hnot_sub : ¬ p ∣ r - 1 := by
      intro hp_sub
      have hnot_add : ¬ p ∣ r + 1 := by
        intro hp_add
        have h2 : p ∣ 2 := by
          have := Nat.dvd_sub hp_add hp_sub
          rwa [show r + 1 - (r - 1) = 2 by omega] at this
        have := Nat.le_of_dvd (by decide) h2
        omega
      have hcop_add : (p ^ a).Coprime (r + 1) :=
        (hp.coprime_iff_not_dvd.mpr hnot_add).pow_left a
      have hpa_dvd_sub : p ^ a ∣ r - 1 := hcop_add.dvd_of_dvd_mul_right hpa_dvd_prod
      have hpa_dvd_C : p ^ a ∣ 2 ^ k * u := hpa_dvd_u.trans (dvd_mul_left u (2 ^ k))
      set m : ℕ := (2 ^ k * u) / p ^ a
      have hm_mul : p ^ a * m = 2 ^ k * u := Nat.mul_div_cancel' hpa_dvd_C
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
        rw [hm0, mul_zero] at hm_mul
        have : 0 < 2 ^ k * u := mul_pos (pow_pos (by decide) k) hu_pos
        omega
      let y₀ : G := x ^ m
      have hy₀_ord : orderOf y₀ = p ^ a := by
        have hm_dvd : m ∣ orderOf x := ⟨p ^ a, by rw [hord_x, ← hm_mul, mul_comm]⟩
        rw [orderOf_pow, Nat.gcd_eq_right hm_dvd, hord_x, ← hm_mul, Nat.mul_div_cancel _ hm_pos]
      let P₀ : Subgroup G := Subgroup.zpowers y₀
      have hP₀_card : Nat.card P₀ = p ^ a := by rw [Nat.card_zpowers, hy₀_ord]
      have hfactG : (Nat.card G).factorization p = a := by
        have h2_fact : (2 ^ (k + 1)).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun h ↦
            hp2.ne' ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
        rw [hG_card, Nat.factorization_mul (pow_ne_zero _ (by decide)) hu_pos.ne',
          add_apply, h2_fact, zero_add]
      have : Fact p.Prime := ⟨hp⟩
      let P : Sylow p G := Sylow.ofCard P₀ (by rw [hP₀_card, hfactG])
      have hb₀_comm : b₀⁻¹ * y₀ * b₀ = y₀ := by
        obtain ⟨t, ht⟩ := hpa_dvd_sub
        have hr_eq : r = p ^ a * t + 1 := by omega
        calc b₀⁻¹ * x ^ m * b₀ = (b₀⁻¹ * x * b₀) ^ m := inv_mul_pow_mul' b₀ x m
          _ = (x ^ r) ^ m := by rw [← hr]
          _ = x ^ (r * m) := (pow_mul x r m).symm
          _ = x ^ (t * (p ^ a * m) + m) := by congr 1; rw [hr_eq]; ring
          _ = (x ^ orderOf x) ^ t * x ^ m := by
              rw [pow_add, mul_comm t _, hm_mul, hord_x, pow_mul]
          _ = y₀ := by rw [pow_orderOf_eq_one, one_pow, one_mul]
      have hP_cent : (P : Subgroup G) ≤ Subgroup.center G := by
        rw [Sylow.coe_ofCard, Subgroup.zpowers_le, Subgroup.mem_center_iff]
        intro g
        have hcomm_C : ∀ c ∈ C, c * y₀ = y₀ * c := fun c hc ↦ by
          obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
          dsimp only [y₀]
          rw [← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
        rcases two_coset_dichotomy hC_idx hb₀ g with hgC | hbgC
        · exact hcomm_C g hgC
        · have hb₀' : b₀ * y₀ = y₀ * b₀ := by
            calc b₀ * y₀ = b₀ * (b₀⁻¹ * y₀ * b₀) := by rw [hb₀_comm]
              _ = y₀ * b₀ := by group
          have hg_eq : g = b₀ * (b₀⁻¹ * g) := by group
          rw [hg_eq, mul_assoc, hcomm_C _ hbgC, ← mul_assoc, hb₀', mul_assoc]
      exact hno_cent p hp hp2 (by rw [hG_card]; exact dvd_mul_of_dvd_right hp_dvd_u _) P hP_cent
    have hcop_sub : (p ^ a).Coprime (r - 1) :=
      (hp.coprime_iff_not_dvd.mpr hnot_sub).pow_left a
    exact hcop_sub.dvd_of_dvd_mul_left hpa_dvd_prod
  have hu_dvd : u ∣ r + 1 := by
    have hprod_eq : ∏ p ∈ u.primeFactors, p ^ u.factorization p = u := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hu_pos.ne'
    rw [← hprod_eq]
    exact prod_dvd_of_pairwise_coprime_prime_pow'
      (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hpa_dvd
  have hconj_xk : b₀⁻¹ * x ^ (2 ^ k) * b₀ = (x ^ (2 ^ k))⁻¹ := by
    obtain ⟨t, ht⟩ := hu_dvd
    have hpow1 : x ^ (2 ^ k * (r + 1)) = 1 := by
      calc x ^ (2 ^ k * (r + 1)) = x ^ (2 ^ k * u * t) := by rw [ht]; ring_nf
        _ = (x ^ orderOf x) ^ t := by rw [hord_x, pow_mul]
        _ = 1 := by rw [pow_orderOf_eq_one, one_pow]
    have hmul1 : (b₀⁻¹ * x ^ (2 ^ k) * b₀) * x ^ (2 ^ k) = 1 := by
      calc (b₀⁻¹ * x ^ (2 ^ k) * b₀) * x ^ (2 ^ k)
          = (b₀⁻¹ * x * b₀) ^ (2 ^ k) * x ^ (2 ^ k) := by rw [inv_mul_pow_mul']
        _ = (x ^ r) ^ (2 ^ k) * x ^ (2 ^ k) := by rw [← hr]
        _ = x ^ (2 ^ k * r) * x ^ (2 ^ k) := by rw [← pow_mul, mul_comm r (2 ^ k)]
        _ = x ^ (2 ^ k * (r + 1)) := by rw [mul_add, mul_one, pow_add]
        _ = 1 := hpow1
    exact eq_inv_of_mul_eq_one_left hmul1
  intro g hg y hy
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hconj_b₀ : b₀⁻¹ * (x ^ (2 ^ k)) ^ z * b₀ = ((x ^ (2 ^ k)) ^ z)⁻¹ := by
    have hmul : b₀⁻¹ * (x ^ (2 ^ k)) ^ z * b₀ = (b₀⁻¹ * x ^ (2 ^ k) * b₀) ^ z := by
      simpa using map_zpow (MulAut.conj b₀⁻¹) (x ^ (2 ^ k)) z
    rw [hmul, hconj_xk, inv_zpow]
  rcases two_coset_dichotomy hC_idx hb₀ g with hgC | hbgC
  · exact (hg hgC).elim
  · obtain ⟨w, hw⟩ := Subgroup.mem_zpowers_iff.mp hbgC
    have hg_eq : g = b₀ * x ^ w := by rw [hw]; group
    have hcomm_y : (x ^ w)⁻¹ * ((x ^ (2 ^ k)) ^ z)⁻¹ * x ^ w = ((x ^ (2 ^ k)) ^ z)⁻¹ := by
      have hpow_z : ((x ^ (2 ^ k)) ^ z)⁻¹ = x ^ (-((2 ^ k : ℕ) : ℤ) * z) := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_neg, neg_mul]
      rw [hpow_z, ← zpow_neg, ← zpow_add, ← zpow_add]; congr 1; ring
    calc g⁻¹ * (x ^ (2 ^ k)) ^ z * g
        = (x ^ w)⁻¹ * (b₀⁻¹ * (x ^ (2 ^ k)) ^ z * b₀) * x ^ w := by
            rw [hg_eq, mul_inv_rev]; group
      _ = ((x ^ (2 ^ k)) ^ z)⁻¹ := by rw [hconj_b₀, hcomm_y]

private lemma orderOf_pow_two_succ_eq_one_of_notMem_zpowers {G : Type*} [Group G] [Finite G]
    {x : G} (hC_idx : (Subgroup.zpowers x).index = 2)
    (hno_cent : ∀ (p : ℕ), p.Prime → 2 < p → p ∣ Nat.card G →
      ∀ P : Sylow p G, ¬ (P : Subgroup G) ≤ Subgroup.center G)
    {k u : ℕ} (hk : k = (Nat.card (Subgroup.zpowers x)).factorization 2)
    (hu : u = Nat.card (Subgroup.zpowers x) / 2 ^ k)
    {g : G} (hg : g ∉ Subgroup.zpowers x) :
    g ^ (2 ^ (k + 1)) = 1 := by
  let C : Subgroup G := Subgroup.zpowers x
  have hC_card : Nat.card C = 2 ^ k * u := by
    rw [hu, hk, Nat.mul_div_cancel' (Nat.ordProj_dvd _ 2)]
  have hord_x : orderOf x = 2 ^ k * u := by rw [← Nat.card_zpowers, ← hC_card]
  have hndvd2 : ¬ 2 ∣ u := by
    rw [hu, hk]; exact Nat.not_dvd_ordCompl Nat.prime_two Nat.card_pos.ne'
  have hg_sq : g ^ 2 ∈ C := by
    have : C.Normal := Subgroup.normal_of_index_eq_two hC_idx
    let _ := Fintype.ofFinite (G ⧸ C)
    have hq_card : Fintype.card (G ⧸ C) = 2 := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hC_idx]
    have hq : (QuotientGroup.mk g : G ⧸ C) ^ 2 = 1 := hq_card ▸ pow_card_eq_one
    rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hg_sq
  let y : G := g ^ (2 ^ (k + 1))
  have hy_mem : y ∈ Subgroup.zpowers (x ^ (2 ^ k)) := by
    refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hn, ← pow_mul,
      mul_comm 2, ← pow_succ]
  have hconj := inv_conj_odd_part_of_no_central_odd_sylow hC_idx hno_cent hk hu g hg y hy_mem
  have hcomm : g⁻¹ * y * g = y := by
    dsimp only [y]
    rw [mul_assoc, ← pow_succ, pow_succ', inv_mul_cancel_left]
  have hy_sq : y ^ 2 = 1 := by
    rw [sq]; nth_rw 1 [hcomm.symm.trans hconj]; exact inv_mul_cancel y
  have hy_dvd2 : orderOf y ∣ 2 := orderOf_dvd_of_pow_eq_one hy_sq
  have hord_xk : orderOf (x ^ (2 ^ k)) = u := by
    rw [orderOf_pow, hord_x, Nat.gcd_eq_right ⟨u, rfl⟩,
      Nat.mul_div_cancel_left _ (pow_pos (by decide) k)]
  have hy_dvdu : orderOf y ∣ u := by
    have h1 := orderOf_dvd_natCard (⟨y, hy_mem⟩ : Subgroup.zpowers (x ^ (2 ^ k)))
    rwa [Subgroup.orderOf_mk, Nat.card_zpowers, hord_xk] at h1
  have hcop : u.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd2).symm
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop hy_dvdu hy_dvd2)

end IndexTwoDichotomy

/-! ### Cyclicity, Commutativity, and Nilpotency Above $C_2 \times C_2$, $Q_8$, and $S_3$ -/

section SmallBenchmarkCriteria

private lemma elementOrderSum_subgroup_le_sq_sub_add {H : Type*} [Group H] [Fintype H]
    (hpos : 1 ≤ Fintype.card H) :
    Monoid.elementOrderSum H ≤ (Fintype.card H) ^ 2 - Fintype.card H + 1 := by
  classical
  rw [Monoid.elementOrderSum_eq_sum]
  have hle : ∑ y : H, orderOf y ≤ ∑ y : H, (if y = 1 then 1 else Fintype.card H) := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    split_ifs with hy
    · rw [hy, orderOf_one]
    · exact Nat.le_of_dvd Fintype.card_pos orderOf_dvd_card
  have heval : ∑ y : H, (if y = 1 then 1 else Fintype.card H) =
      (Fintype.card H) ^ 2 - Fintype.card H + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : H)),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hrest : ∑ y ∈ Finset.univ.erase (1 : H), (if y = 1 then 1 else Fintype.card H) =
        (Fintype.card H - 1) * Fintype.card H := by
      rw [Finset.sum_congr rfl fun y hy ↦
            ite_eq_right_iff.mpr fun h ↦ (Finset.mem_erase.mp hy).1 h |>.elim,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          smul_eq_mul]
    rw [hrest]; zify [hpos, Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card H)]; ring
  exact hle.trans_eq heval

private lemma card_filter_notMem_of_index_two {G : Type*} [Group G] [Fintype G]
    (C : Subgroup G) [DecidablePred (· ∈ C)] (hC_idx : C.index = 2) :
    (Finset.univ.filter (fun g : G ↦ g ∉ C)).card = Nat.card C := by
  let _ := Fintype.ofFinite C
  have hcard_in : (Finset.univ.filter (fun g : G ↦ g ∈ C)).card = Nat.card C := by
    rw [Nat.card_eq_fintype_card]
    exact (Finset.card_bij (fun (y : C) _ ↦ (y : G))
      (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun g hg ↦ ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)).symm
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
    (fun g ↦ g ∈ C)
  have hG : Fintype.card G = 2 * Nat.card C := by
    rw [← Nat.card_eq_fintype_card, ← C.card_mul_index, hC_idx, mul_comm]
  rw [Finset.card_univ, hcard_in, hG] at hadd; omega

private lemma sum_zpowers_add_compl_le {G : Type*} [Group G] [Finite G] {x : G}
    (hC_idx : (Subgroup.zpowers x).index = 2)
    (hno_cent : ∀ (p : ℕ), p.Prime → 2 < p → p ∣ Nat.card G →
      ∀ P : Sylow p G, ¬ (P : Subgroup G) ≤ Subgroup.center G)
    {k u : ℕ} (hk : k = (Nat.card (Subgroup.zpowers x)).factorization 2)
    (hu : u = Nat.card (Subgroup.zpowers x) / 2 ^ k) :
    Monoid.elementOrderSum G ≤
      Monoid.elementOrderSum (Subgroup.zpowers x) + 2 ^ (2 * k + 1) * u := by
  classical
  let C : Subgroup G := Subgroup.zpowers x
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite C
  have hC_card : Nat.card C = 2 ^ k * u := by
    rw [hu, hk, Nat.mul_div_cancel' (Nat.ordProj_dvd _ 2)]
  rw [Monoid.elementOrderSum_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G) (fun g ↦ g ∈ C) orderOf]
  have hsum_in : ∑ g ∈ Finset.univ.filter (fun g : G ↦ g ∈ C), orderOf g =
      Monoid.elementOrderSum C := by
    rw [Monoid.elementOrderSum_eq_sum]
    exact (Finset.sum_bij (fun (y : C) _ ↦ (y : G))
      (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun g hg ↦ ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)
      (fun y _ ↦ (Subgroup.orderOf_coe y).symm)).symm
  have hsum_out : ∑ g ∈ Finset.univ.filter (fun g : G ↦ g ∉ C), orderOf g ≤
      2 ^ (2 * k + 1) * u := by
    calc ∑ g ∈ Finset.univ.filter (fun g : G ↦ g ∉ C), orderOf g
        ≤ ∑ _g ∈ Finset.univ.filter (fun g : G ↦ g ∉ C), 2 ^ (k + 1) :=
          Finset.sum_le_sum fun g hg ↦ Nat.le_of_dvd (pow_pos (by decide) _)
            (orderOf_dvd_of_pow_eq_one
              (orderOf_pow_two_succ_eq_one_of_notMem_zpowers hC_idx hno_cent hk hu
                (Finset.mem_filter.mp hg).2))
      _ = (2 ^ k * u) * 2 ^ (k + 1) := by
          rw [Finset.sum_const, card_filter_notMem_of_index_two C hC_idx, hC_card, smul_eq_mul]
      _ = 2 ^ (2 * k + 1) * u := by
          rw [mul_assoc, mul_comm u _, ← mul_assoc, ← pow_add]; ring_nf
  rw [hsum_in]; exact Nat.add_le_add_left hsum_out _

private lemma prod_zpowers_mul_compl_le {G : Type*} [Group G] [Finite G] {x : G}
    (hC_idx : (Subgroup.zpowers x).index = 2)
    (hno_cent : ∀ (p : ℕ), p.Prime → 2 < p → p ∣ Nat.card G →
      ∀ P : Sylow p G, ¬ (P : Subgroup G) ≤ Subgroup.center G)
    {k u : ℕ} (hk : k = (Nat.card (Subgroup.zpowers x)).factorization 2)
    (hu : u = Nat.card (Subgroup.zpowers x) / 2 ^ k) :
    elementOrderProd G ≤
      elementOrderProd (Subgroup.zpowers x) * (2 ^ (k + 1)) ^ (2 ^ k * u) := by
  classical
  let C : Subgroup G := Subgroup.zpowers x
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite C
  have hC_card : Nat.card C = 2 ^ k * u := by
    rw [hu, hk, Nat.mul_div_cancel' (Nat.ordProj_dvd _ 2)]
  rw [elementOrderProd_eq_prod,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset G) (fun g ↦ g ∈ C) orderOf]
  have hprod_in : ∏ g ∈ Finset.univ.filter (fun g : G ↦ g ∈ C), orderOf g =
      elementOrderProd C := by
    rw [elementOrderProd_eq_prod]
    exact (Finset.prod_bij (fun (y : C) _ ↦ (y : G))
      (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun g hg ↦ ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)
      (fun y _ ↦ (Subgroup.orderOf_coe y).symm)).symm
  have hprod_out : ∏ g ∈ Finset.univ.filter (fun g : G ↦ g ∉ C), orderOf g ≤
      (2 ^ (k + 1)) ^ (2 ^ k * u) := by
    calc ∏ g ∈ Finset.univ.filter (fun g : G ↦ g ∉ C), orderOf g
        ≤ ∏ _g ∈ Finset.univ.filter (fun g : G ↦ g ∉ C), 2 ^ (k + 1) :=
          Finset.prod_le_prod fun g hg ↦ Nat.le_of_dvd (pow_pos (by decide) _)
            (orderOf_dvd_of_pow_eq_one
              (orderOf_pow_two_succ_eq_one_of_notMem_zpowers hC_idx hno_cent hk hu
                (Finset.mem_filter.mp hg).2))
      _ = (2 ^ (k + 1)) ^ (2 ^ k * u) := by
          rw [Finset.prod_const, card_filter_notMem_of_index_two C hC_idx, hC_card]
  rw [hprod_in]; exact Nat.mul_le_mul_left _ hprod_out

private lemma zpowers_two_odd_complement {G : Type*} [Group G] [Finite G] (x : G)
    {k u : ℕ} (hk : k = (Nat.card (Subgroup.zpowers x)).factorization 2)
    (hu : u = Nat.card (Subgroup.zpowers x) / 2 ^ k) :
    let C := Subgroup.zpowers x
    let xc : C := ⟨x, Subgroup.mem_zpowers x⟩
    let P₂ : Subgroup C := Subgroup.zpowers (xc ^ u)
    let Pu : Subgroup C := Subgroup.zpowers (xc ^ (2 ^ k))
    Nat.card P₂ = 2 ^ k ∧ Nat.card Pu = u ∧ (Nat.card P₂).Coprime (Nat.card Pu) ∧
      P₂.IsComplement' Pu := by
  intro C xc P₂ Pu
  have hC_card : Nat.card C = 2 ^ k * u := by
    rw [hu, hk, Nat.mul_div_cancel' (Nat.ordProj_dvd _ 2)]
  have hndvd2 : ¬ 2 ∣ u := by
    rw [hu, hk]; exact Nat.not_dvd_ordCompl Nat.prime_two Nat.card_pos.ne'
  have hu_pos : 0 < u := (Nat.not_even_iff_odd.mp fun he ↦ hndvd2 (even_iff_two_dvd.mp he)).pos
  have hord_xc : orderOf xc = 2 ^ k * u := by
    rw [Subgroup.orderOf_mk, ← Nat.card_zpowers, ← hC_card]
  have hP2 : Nat.card P₂ = 2 ^ k := by
    rw [Nat.card_zpowers, orderOf_pow, hord_xc, Nat.gcd_eq_right (dvd_mul_left u _),
      Nat.mul_div_cancel _ hu_pos]
  have hPu : Nat.card Pu = u := by
    rw [Nat.card_zpowers, orderOf_pow, hord_xc, Nat.gcd_eq_right (dvd_mul_right (2 ^ k) _),
      Nat.mul_div_cancel_left _ (pow_pos (by decide) k)]
  have hcop : (Nat.card P₂).Coprime (Nat.card Pu) := by
    rw [hP2, hPu]; exact (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd2).pow_left k
  have hdisj : Disjoint P₂ Pu := by
    rw [Subgroup.disjoint_def]
    intro y hy2 hyu
    have hy_dvd : orderOf y ∣ Nat.gcd (Nat.card P₂) (Nat.card Pu) := by
      refine Nat.dvd_gcd ?_ ?_
      · simpa only [Subgroup.orderOf_mk] using orderOf_dvd_natCard (⟨y, hy2⟩ : P₂)
      · simpa only [Subgroup.orderOf_mk] using orderOf_dvd_natCard (⟨y, hyu⟩ : Pu)
    rw [hcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at hy_dvd
    exact hy_dvd
  have hcompl : P₂.IsComplement' Pu :=
    Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [hP2, hPu, hC_card]) hdisj
  exact ⟨hP2, hPu, hcop, hcompl⟩

private lemma odd_part_eq_one_of_sumRatio_gt_s3 {G : Type*} [Group G] [Finite G] {x : G}
    (hC_idx : (Subgroup.zpowers x).index = 2)
    (hno_cent : ∀ (p : ℕ), p.Prime → 2 < p → p ∣ Nat.card G →
      ∀ P : Sylow p G, ¬ (P : Subgroup G) ≤ Subgroup.center G)
    (hgt : elementOrderSumRatio (Equiv.Perm (Fin 3)) < elementOrderSumRatio G) :
    Nat.card (Subgroup.zpowers x) /
      2 ^ ((Nat.card (Subgroup.zpowers x)).factorization 2) = 1 := by
  let C : Subgroup G := Subgroup.zpowers x
  set k : ℕ := (Nat.card C).factorization 2
  set u : ℕ := Nat.card C / 2 ^ k
  have hndvd2 : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two Nat.card_pos.ne'
  have hu_odd : Odd u := Nat.not_even_iff_odd.mp fun he ↦ hndvd2 (even_iff_two_dvd.mp he)
  by_contra hu1
  have hu3 : 3 ≤ u := by
    obtain ⟨m, hm⟩ := hu_odd
    rcases m with _ | m
    · exact absurd (by omega) hu1
    · omega
  have hC_card : Nat.card C = 2 ^ k * u := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ 2)).symm
  have hG_card : Nat.card G = 2 ^ (k + 1) * u := by
    rw [← C.card_mul_index, hC_idx, hC_card]; ring
  let xc : C := ⟨x, Subgroup.mem_zpowers x⟩
  let P₂ : Subgroup C := Subgroup.zpowers (xc ^ u)
  let Pu : Subgroup C := Subgroup.zpowers (xc ^ (2 ^ k))
  obtain ⟨hP2_card, hPu_card, hcop_C, hcompl_C⟩ :=
    zpowers_two_odd_complement x (k := k) (u := u) rfl rfl
  let _ : CommGroup C := IsCyclic.commGroup
  have hP2_norm : P₂.Normal := inferInstance
  have hPu_norm : Pu.Normal := inferInstance
  have hC_sum : Monoid.elementOrderSum C =
      Monoid.elementOrderSum P₂ * Monoid.elementOrderSum Pu :=
    Monoid.elementOrderSum_eq_mul_of_normal_isComplement hcompl_C hcop_C
  have hG_sum := sum_zpowers_add_compl_le hC_idx hno_cent (k := k) (u := u) rfl rfl
  let _ := Fintype.ofFinite Pu
  have hPu_sum_le : Monoid.elementOrderSum Pu ≤ u ^ 2 - u + 1 := by
    have hle := elementOrderSum_subgroup_le_sq_sub_add (H := Pu)
      (by rw [← Nat.card_eq_fintype_card, hPu_card]; omega)
    rwa [← Nat.card_eq_fintype_card, hPu_card] at hle
  have hPu_sum_sq : Monoid.elementOrderSum Pu ≤ u ^ 2 := by
    have : u ≤ u ^ 2 := Nat.le_self_pow (by decide) u
    omega
  have hle_s3 : elementOrderSumRatio G ≤
      elementOrderSumRatio (Equiv.Perm (Fin 3)) := by
    rw [elementOrderSumRatio_perm_fin_three, elementOrderSumRatio_def]
    have hden_pos : (0 : ℚ) < (Nat.card G : ℚ) ^ 2 := pow_pos (Nat.cast_pos.mpr Nat.card_pos) 2
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    suffices hnat : 36 * Monoid.elementOrderSum G ≤ 13 * (Nat.card G) ^ 2 by
      have hq : (36 : ℚ) * (Monoid.elementOrderSum G : ℚ) ≤ 13 * (Nat.card G : ℚ) ^ 2 := by
        exact_mod_cast hnat
      linarith
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · have hP2_sum : Monoid.elementOrderSum P₂ = 1 := by
        let _ := Fintype.ofFinite P₂
        have hc1 : Fintype.card P₂ = 1 := by
          rw [← Nat.card_eq_fintype_card, hP2_card, hk0, pow_zero]
        have : Subsingleton P₂ := Fintype.card_le_one_iff_subsingleton.mp hc1.le
        rw [Monoid.elementOrderSum_eq_sum, Finset.sum_eq_single 1
          (fun b _ hb ↦ (hb (Subsingleton.elim b 1)).elim)
          (fun h ↦ (h (Finset.mem_univ _)).elim), orderOf_one]
      have hG_sum0 : Monoid.elementOrderSum G ≤ u ^ 2 + u + 1 := by
        calc Monoid.elementOrderSum G
            ≤ Monoid.elementOrderSum C + 2 ^ (2 * k + 1) * u := hG_sum
          _ = 1 * Monoid.elementOrderSum Pu + 2 * u := by
              rw [hC_sum, hP2_sum, hk0]; norm_num
          _ ≤ (u ^ 2 - u + 1) + 2 * u := by omega
          _ = u ^ 2 + u + 1 := by
              have : u ≤ u ^ 2 := Nat.le_self_pow (by decide) u; omega
      have hG_sq : (Nat.card G) ^ 2 = 4 * u ^ 2 := by rw [hG_card, hk0]; ring
      rw [hG_sq]
      nlinarith
    · have hP2_ratio :=
        elementOrderSumRatio_of_card_prime_pow (P := P₂) Nat.prime_two hP2_card
      rw [elementOrderSumRatio_def, hP2_card] at hP2_ratio
      have hP2_mul : 3 * Monoid.elementOrderSum P₂ = 2 ^ (2 * k + 1) + 1 := by
        have hP2_eq : (3 : ℚ) * (Monoid.elementOrderSum P₂ : ℚ) =
            (2 : ℚ) ^ (2 * k + 1) + 1 := by
          have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ (2 * k) := by positivity
          have hden1 : ((2 : ℚ) ^ k) ^ 2 = (2 : ℚ) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
          have hden2 : (2 : ℚ) ^ (2 * k + 1) + (2 : ℚ) ^ (2 * k) = 3 * (2 : ℚ) ^ (2 * k) := by
            rw [pow_succ']; ring
          push_cast at hP2_ratio
          rw [hden1, hden2] at hP2_ratio
          have hden_ne : (3 : ℚ) * (2 : ℚ) ^ (2 * k) ≠ 0 := by positivity
          rw [div_eq_div_iff h2k_pos.ne' hden_ne, ← mul_assoc] at hP2_ratio
          have hmul := mul_right_cancel₀ h2k_pos.ne' hP2_ratio
          linarith
        exact_mod_cast hP2_eq
      have h4_le : 4 ≤ 2 ^ (2 * k) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2 * k)
      have hP2_ub : 4 * Monoid.elementOrderSum P₂ ≤ 3 * 2 ^ (2 * k) := by
        have _h2p : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [pow_succ']
        omega
      have hC_ub : 4 * Monoid.elementOrderSum C ≤ 3 * 2 ^ (2 * k) * u ^ 2 := by
        calc 4 * Monoid.elementOrderSum C
            = (4 * Monoid.elementOrderSum P₂) * Monoid.elementOrderSum Pu := by
              rw [hC_sum, mul_assoc]
          _ ≤ (3 * 2 ^ (2 * k)) * u ^ 2 := Nat.mul_le_mul hP2_ub hPu_sum_sq
      have hG_ub : 4 * Monoid.elementOrderSum G ≤
          3 * 2 ^ (2 * k) * u ^ 2 + 8 * 2 ^ (2 * k) * u := by
        calc 4 * Monoid.elementOrderSum G
            ≤ 4 * (Monoid.elementOrderSum C + 2 ^ (2 * k + 1) * u) :=
              Nat.mul_le_mul_left 4 hG_sum
          _ = 4 * Monoid.elementOrderSum C + 8 * 2 ^ (2 * k) * u := by
              rw [mul_add, pow_succ']; ring
          _ ≤ 3 * 2 ^ (2 * k) * u ^ 2 + 8 * 2 ^ (2 * k) * u := Nat.add_le_add_right hC_ub _
      have hG_sq : (Nat.card G) ^ 2 = 4 * 2 ^ (2 * k) * u ^ 2 := by rw [hG_card]; ring
      have h72 : 72 * 2 ^ (2 * k) * u ≤ 24 * 2 ^ (2 * k) * u ^ 2 := by
        have h3u : 3 * u ≤ u ^ 2 := by nlinarith
        calc 72 * 2 ^ (2 * k) * u = 24 * 2 ^ (2 * k) * (3 * u) := by ring
          _ ≤ 24 * 2 ^ (2 * k) * u ^ 2 := Nat.mul_le_mul_left _ h3u
      calc 36 * Monoid.elementOrderSum G
          = 9 * (4 * Monoid.elementOrderSum G) := by ring
        _ ≤ 9 * (3 * 2 ^ (2 * k) * u ^ 2 + 8 * 2 ^ (2 * k) * u) := Nat.mul_le_mul_left 9 hG_ub
        _ = 27 * 2 ^ (2 * k) * u ^ 2 + 72 * 2 ^ (2 * k) * u := by ring
        _ ≤ 51 * 2 ^ (2 * k) * u ^ 2 := by linarith
        _ ≤ 52 * 2 ^ (2 * k) * u ^ 2 := by nlinarith [pow_pos (by decide : 0 < 2) (2 * k)]
        _ = 13 * (Nat.card G) ^ 2 := by rw [hG_sq]; ring
  exact not_le_of_gt hgt hle_s3

private lemma two_pow_sub_one_le_mul_two_pow (k : ℕ) : 2 ^ k - 1 ≤ k * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k _ =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    rw [hpow, add_mul, one_mul]; omega

private lemma elementOrderProd_of_card_two_pow_cyclic {P : Type*} [Group P] [IsCyclic P]
    {k : ℕ} (hcard : Nat.card P = 2 ^ k) :
    elementOrderProd P = 2 ^ (k * 2 ^ k - (2 ^ k - 1)) := by
  have hP := elementOrderProdRatio_of_card_prime_pow (P := P) Nat.prime_two hcard
  rw [elementOrderProdRatio_def, hcard] at hP
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1 : ((elementOrderProd P : ℝ) ^ ((2 ^ k : ℝ)⁻¹)) =
      (2 : ℝ) ^ k * (2 : ℝ) ^ (-(((2 ^ k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ k)) := by
    have hP' : (elementOrderProd P : ℝ) ^ ((2 ^ k : ℝ)⁻¹) / (2 : ℝ) ^ k =
        (2 : ℝ) ^ (-(((2 ^ k - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ k * ((2 : ℝ) - 1)))) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hP
    rw [show ((2 : ℝ) - 1) = 1 by norm_num, mul_one] at hP'
    exact (div_eq_iff h2k_pos.ne').mp hP' |>.trans (mul_comm _ _)
  have hpow := congrArg (fun t : ℝ ↦ t ^ (2 ^ k)) h1
  have hlhs : ((elementOrderProd P : ℝ) ^ ((2 ^ k : ℝ)⁻¹)) ^ (2 ^ k) =
      (elementOrderProd P : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_pow, Nat.cast_ofNat,
      inv_mul_cancel₀ h2k_pos.ne', Real.rpow_one]
  have hrhs : ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(((2 ^ k - 1 : ℕ) : ℝ) / (2 : ℝ) ^ k))) ^ (2 ^ k) =
      ((2 ^ (k * 2 ^ k - (2 ^ k - 1)) : ℕ) : ℝ) := by
    have hsub := two_pow_sub_one_le_mul_two_pow k
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ _),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2), Nat.cast_pow, Nat.cast_ofNat,
      neg_mul, div_mul_cancel₀ _ h2k_pos.ne', ← Real.rpow_natCast (2 : ℝ) (k * 2 ^ k),
      ← Real.rpow_add (by positivity : (0 : ℝ) < 2), ← sub_eq_add_neg, ← Nat.cast_sub hsub,
      Real.rpow_natCast]
    norm_cast
  rw [hlhs, hrhs] at hpow
  exact_mod_cast hpow

private lemma elementOrderProd_of_card_three {P : Type*} [Group P] (hcard : Nat.card P = 3) :
    elementOrderProd P = 9 := by
  classical
  have : Finite P := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  let _ := Fintype.ofFinite P
  have hF : Fintype.card P = 3 := by rwa [← Nat.card_eq_fintype_card]
  have hord : ∀ y : P, orderOf y = if y = 1 then 1 else 3 := fun y ↦ by
    split_ifs with hy
    · rw [hy, orderOf_one]
    · exact (Nat.prime_three.eq_one_or_self_of_dvd _ (hcard ▸ orderOf_dvd_natCard y)).resolve_left
        (mt orderOf_eq_one_iff.mp hy)
  rw [elementOrderProd_eq_prod, Finset.prod_congr rfl fun y _ ↦ hord y,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : P)),
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), one_mul,
    Finset.prod_congr rfl fun y hy ↦
      ite_eq_right_iff.mpr fun h ↦ (Finset.mem_erase.mp hy).1 h |>.elim,
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hF]
  decide

private lemma odd_part_eq_one_of_prodRatio_gt_s3 {G : Type*} [Group G] [Finite G] {x : G}
    (hC_idx : (Subgroup.zpowers x).index = 2)
    (hno_cent : ∀ (p : ℕ), p.Prime → 2 < p → p ∣ Nat.card G →
      ∀ P : Sylow p G, ¬ (P : Subgroup G) ≤ Subgroup.center G)
    (hgt : elementOrderProdRatio (Equiv.Perm (Fin 3)) < elementOrderProdRatio G) :
    Nat.card (Subgroup.zpowers x) /
      2 ^ ((Nat.card (Subgroup.zpowers x)).factorization 2) = 1 := by
  classical
  let C : Subgroup G := Subgroup.zpowers x
  set k : ℕ := (Nat.card C).factorization 2
  set u : ℕ := Nat.card C / 2 ^ k
  have hndvd2 : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two Nat.card_pos.ne'
  have hu_odd : Odd u := Nat.not_even_iff_odd.mp fun he ↦ hndvd2 (even_iff_two_dvd.mp he)
  by_contra hu1
  have hu3 : 3 ≤ u := by obtain ⟨m, hm⟩ := hu_odd; omega
  have hC_card : Nat.card C = 2 ^ k * u := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ 2)).symm
  have hG_card : Nat.card G = 2 ^ (k + 1) * u := by
    rw [← C.card_mul_index, hC_idx, hC_card]; ring
  have hG_prod := prod_zpowers_mul_compl_le hC_idx hno_cent (k := k) (u := u) rfl rfl
  have hnat_bound : 648 ^ Nat.card G * (elementOrderProd G) ^ 6 ≤
      (Nat.card G) ^ (6 * Nat.card G) := by
    rcases eq_or_lt_of_le hu3 with hu3_eq | hu_gt3
    · let xc : C := ⟨x, Subgroup.mem_zpowers x⟩
      let P₂ : Subgroup C := Subgroup.zpowers (xc ^ 3)
      let Pu : Subgroup C := Subgroup.zpowers (xc ^ (2 ^ k))
      obtain ⟨hP2_card, hPu_card, hcop_C, hcompl_C⟩ :=
        zpowers_two_odd_complement x (k := k) (u := 3) rfl (by rw [hu3_eq])
      let _ : CommGroup C := IsCyclic.commGroup
      have : P₂.Normal := inferInstance; have : Pu.Normal := inferInstance
      let eC := Subgroup.mulEquivProdOfNormalIsComplement hcompl_C
      have hC_prod : elementOrderProd C =
          2 ^ (3 * (k * 2 ^ k - (2 ^ k - 1))) * 3 ^ (2 * 2 ^ k) := by
        rw [← elementOrderProd_congr eC, elementOrderProd_prod_of_coprime hcop_C,
          elementOrderProd_of_card_two_pow_cyclic hP2_card,
          elementOrderProd_of_card_three hPu_card,
          hP2_card, hPu_card, ← pow_mul, mul_comm _ 3, show (9 : ℕ) = 3 ^ 2 from rfl, ← pow_mul]
      have hG_prod3 : elementOrderProd G ≤
          2 ^ (3 * (k * 2 ^ k - (2 ^ k - 1)) + 3 * (k + 1) * 2 ^ k) * 3 ^ (2 * 2 ^ k) := by
        calc elementOrderProd G
            ≤ elementOrderProd C * (2 ^ (k + 1)) ^ (2 ^ k * 3) := by
              simpa [← hu3_eq] using hG_prod
          _ = 2 ^ (3 * (k * 2 ^ k - (2 ^ k - 1)) + 3 * (k + 1) * 2 ^ k) * 3 ^ (2 * 2 ^ k) := by
              rw [hC_prod, mul_comm (2 ^ k) 3, ← pow_mul]; ring_nf
      have hG3 : Nat.card G = 3 * 2 ^ (k + 1) := by rw [hG_card, ← hu3_eq]; ring
      have hG6 : 6 * Nat.card G = 36 * 2 ^ k := by rw [hG3, pow_succ']; ring
      have hexp2 : 3 * Nat.card G + 6 * (3 * (k * 2 ^ k - (2 ^ k - 1)) + 3 * (k + 1) * 2 ^ k) ≤
          (k + 1) * (36 * 2 ^ k) := by
        have hG_val : Nat.card G = 6 * 2 ^ k := by rw [hG3, pow_succ']; ring
        have hsub := two_pow_sub_one_le_mul_two_pow k
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        rw [hG_val]; zify [hsub, h1]; nlinarith
      calc 648 ^ Nat.card G * (elementOrderProd G) ^ 6
          ≤ (2 ^ 3 * 3 ^ 4) ^ Nat.card G *
              (2 ^ (3 * (k * 2 ^ k - (2 ^ k - 1)) + 3 * (k + 1) * 2 ^ k) *
                3 ^ (2 * 2 ^ k)) ^ 6 := by
            rw [show (648 : ℕ) = 2 ^ 3 * 3 ^ 4 by decide]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hG_prod3 6)
        _ = 2 ^ (3 * Nat.card G + 6 * (3 * (k * 2 ^ k - (2 ^ k - 1)) + 3 * (k + 1) * 2 ^ k)) *
              3 ^ (4 * Nat.card G + 12 * 2 ^ k) := by
            simp only [mul_pow, ← pow_mul]; ring_nf
        _ ≤ 2 ^ ((k + 1) * (36 * 2 ^ k)) * 3 ^ (36 * 2 ^ k) := by
            rw [show 4 * Nat.card G + 12 * 2 ^ k = 36 * 2 ^ k by rw [hG3, pow_succ']; ring]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hexp2)
        _ = (Nat.card G) ^ (6 * Nat.card G) := by
            rw [hG6, hG3, mul_pow, ← pow_mul, mul_comm (3 ^ (36 * 2 ^ k))]
    · have hu5 : 5 ≤ u := by obtain ⟨m, hm⟩ := hu_odd; omega
      let _ := Fintype.ofFinite C
      have hC_prod : elementOrderProd C ≤ (2 ^ k * u) ^ (2 ^ k * u) := by
        rw [elementOrderProd_eq_prod]
        calc ∏ c : C, orderOf c
            ≤ ∏ _c : C, (2 ^ k * u) := Finset.prod_le_prod fun c _ ↦
              hC_card ▸ Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard c)
          _ = (2 ^ k * u) ^ (2 ^ k * u) := by
              rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hC_card]
      have hG_prod5 : elementOrderProd G ≤ (2 ^ (2 * k + 1) * u) ^ (2 ^ k * u) := by
        calc elementOrderProd G
            ≤ elementOrderProd C * (2 ^ (k + 1)) ^ (2 ^ k * u) := hG_prod
          _ ≤ (2 ^ k * u) ^ (2 ^ k * u) * (2 ^ (k + 1)) ^ (2 ^ k * u) :=
              Nat.mul_le_mul_right _ hC_prod
          _ = (2 ^ (2 * k + 1) * u) ^ (2 ^ k * u) := by
              rw [← mul_pow]; congr 1
              rw [pow_succ', show 2 * k + 1 = k + (k + 1) by omega, pow_add]; ring
      have hG_prod5_pow6 : (elementOrderProd G) ^ 6 ≤
          ((2 ^ (2 * k + 1) * u) ^ 3) ^ Nat.card G := by
        calc (elementOrderProd G) ^ 6
            ≤ ((2 ^ (2 * k + 1) * u) ^ (2 ^ k * u)) ^ 6 := Nat.pow_le_pow_left hG_prod5 6
          _ = ((2 ^ (2 * k + 1) * u) ^ 3) ^ Nat.card G := by
              rw [← pow_mul, ← pow_mul, hG_card, pow_succ']; ring_nf
      have h648_lt : 648 * (2 ^ (2 * k + 1) * u) ^ 3 ≤ (Nat.card G) ^ 6 := by
        have h25 : 25 ≤ u ^ 2 := by nlinarith
        have h125 : 125 ≤ u ^ 3 := by nlinarith
        calc 648 * (2 ^ (2 * k + 1) * u) ^ 3
            ≤ (8 * u ^ 3) * (2 ^ (2 * k + 1) * u) ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = (2 ^ 3 * (2 ^ (2 * k + 1)) ^ 3) * u ^ 6 := by ring
          _ = (2 ^ (k + 1)) ^ 6 * u ^ 6 := by
              rw [← pow_mul, ← pow_add, ← pow_mul]; congr 2; omega
          _ = (Nat.card G) ^ 6 := by rw [← mul_pow, hG_card]
      calc 648 ^ Nat.card G * (elementOrderProd G) ^ 6
          ≤ 648 ^ Nat.card G * ((2 ^ (2 * k + 1) * u) ^ 3) ^ Nat.card G :=
            Nat.mul_le_mul_left _ hG_prod5_pow6
        _ = (648 * (2 ^ (2 * k + 1) * u) ^ 3) ^ Nat.card G := (mul_pow _ _ _).symm
        _ ≤ ((Nat.card G) ^ 6) ^ Nat.card G := Nat.pow_le_pow_left h648_lt _
        _ = (Nat.card G) ^ (6 * Nat.card G) := by rw [← pow_mul, mul_comm 6]
  have hle_s3 : elementOrderProdRatio G ≤
      elementOrderProdRatio (Equiv.Perm (Fin 3)) := by
    have hR : (648 : ℝ) ^ Nat.card G * (elementOrderProd G : ℝ) ^ 6 ≤
        (Nat.card G : ℝ) ^ (6 * Nat.card G) := by exact_mod_cast hnat_bound
    have hG_pos : (0 : ℝ) < Nat.card G := Nat.cast_pos.mpr Nat.card_pos
    have h6G_pos : (0 : ℝ) < 6 * (Nat.card G : ℝ) := by positivity
    have hroot := Real.rpow_le_rpow (by positivity) hR (inv_pos.mpr h6G_pos).le
    have hlhs : ((648 : ℝ) ^ Nat.card G * (elementOrderProd G : ℝ) ^ 6) ^
        ((6 * (Nat.card G : ℝ))⁻¹) =
        (648 : ℝ) ^ ((6 : ℝ)⁻¹) * (elementOrderProd G : ℝ) ^ ((Nat.card G : ℝ)⁻¹) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (648 : ℝ), ← Real.rpow_natCast (elementOrderProd G : ℝ),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 648), ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      · congr 1; field_simp
      · congr 1; push_cast; field_simp
    have hrhs : ((Nat.card G : ℝ) ^ (6 * Nat.card G)) ^ ((6 * (Nat.card G : ℝ))⁻¹) =
        (Nat.card G : ℝ) := by
      rw [← Real.rpow_natCast (Nat.card G : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _)]
      push_cast; rw [mul_inv_cancel₀ h6G_pos.ne', Real.rpow_one]
    rw [hlhs, hrhs] at hroot
    have hdiv : elementOrderProdRatio G ≤ ((648 : ℝ) ^ ((6 : ℝ)⁻¹))⁻¹ := by
      rw [elementOrderProdRatio_def, div_le_iff₀ hG_pos]
      calc (elementOrderProd G : ℝ) ^ ((Nat.card G : ℝ)⁻¹)
          = ((648 : ℝ) ^ ((6 : ℝ)⁻¹))⁻¹ *
              ((648 : ℝ) ^ ((6 : ℝ)⁻¹) *
                (elementOrderProd G : ℝ) ^ ((Nat.card G : ℝ)⁻¹)) := by field_simp
        _ ≤ ((648 : ℝ) ^ ((6 : ℝ)⁻¹))⁻¹ * (Nat.card G : ℝ) :=
            mul_le_mul_of_nonneg_left hroot (inv_nonneg.mpr (by positivity))
    have hs3_eq : elementOrderProdRatio (Equiv.Perm (Fin 3)) =
        ((648 : ℝ) ^ ((6 : ℝ)⁻¹))⁻¹ := by
      have hpow6 : (elementOrderProdRatio (Equiv.Perm (Fin 3))) ^ 6 =
          (((648 : ℝ) ^ ((6 : ℝ)⁻¹))⁻¹) ^ 6 := by
        rw [elementOrderProdRatio_def, elementOrderProd_perm_fin_three,
          Nat.card_perm, Nat.card_fin, show Nat.factorial 3 = 6 by decide, div_pow, inv_pow]
        push_cast
        rw [← Real.rpow_natCast ((72 : ℝ) ^ _), ← Real.rpow_natCast ((648 : ℝ) ^ _),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
        norm_num
      exact (pow_left_inj₀ (elementOrderProdRatio_pos _).le (by positivity)
        (by decide : 6 ≠ 0)).mp hpow6
    exact hs3_eq ▸ hdiv
  exact not_le_of_gt hgt hle_s3

end SmallBenchmarkCriteria

section SmallCriteria

universe u

private lemma zpowers_index_eq_two_of_lt_three {H : Type u} [Group H] [Finite H]
    (hnc : ¬ IsCyclic H) {x : H} (hx : ((Subgroup.zpowers x).index : ℝ) < (1 / 3 : ℝ)⁻¹) :
    (Subgroup.zpowers x).index = 2 := by
  have hx_lt : (Subgroup.zpowers x).index < 3 := by
    have hxR : ((Subgroup.zpowers x).index : ℝ) < (3 : ℝ) := by simpa using hx
    exact_mod_cast hxR
  have hpos : 0 < (Subgroup.zpowers x).index :=
    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rcases (by omega : (Subgroup.zpowers x).index = 1 ∨
      (Subgroup.zpowers x).index = 2) with h1 | h2
  · rw [Subgroup.index_eq_one] at h1
    exact absurd (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, h1⟩) hnc
  · exact h2

private lemma card_two_pow_succ_of_odd_part_eq_one {H : Type u} [Group H] {x : H}
    (hC_idx : (Subgroup.zpowers x).index = 2)
    (hu1 : Nat.card (Subgroup.zpowers x) /
      2 ^ ((Nat.card (Subgroup.zpowers x)).factorization 2) = 1) :
    Nat.card H = 2 ^ ((Nat.card (Subgroup.zpowers x)).factorization 2 + 1) := by
  let C := Subgroup.zpowers x
  set k : ℕ := (Nat.card C).factorization 2
  have hC_card : Nat.card C = 2 ^ k := by
    have hmul := Nat.mul_div_cancel' (Nat.ordProj_dvd (Nat.card C) 2)
    change Nat.card C / 2 ^ k = 1 at hu1
    rw [hu1, mul_one] at hmul
    exact hmul.symm
  rw [← C.card_mul_index, hC_idx, hC_card, pow_succ]

private lemma sumRatio_two_group_or_peel_of_gt_s3 {H : Type u} [Group H] [Finite H]
    (hnc : ¬ IsCyclic H)
    (hgt : elementOrderSumRatio (Equiv.Perm (Fin 3)) < elementOrderSumRatio H) :
    (∃ (k : ℕ) (A : Subgroup H), IsCyclic A ∧ A.index = 2 ∧ Nat.card H = 2 ^ (k + 1)) ∨
      ∃ K : Subgroup H, Nat.card K < Nat.card H ∧
        elementOrderSumRatio H < elementOrderSumRatio K ∧
        (IsCyclic K → IsCyclic H) ∧ (IsMulCommutative K → IsMulCommutative H) ∧
        (Group.IsNilpotent K → Group.IsNilpotent H) := by
  have h13 : (1 / 3 : ℝ) < (elementOrderSumRatio H : ℝ) := by
    have hq : (1 / 3 : ℚ) < elementOrderSumRatio H :=
      lt_of_lt_of_le (by rw [elementOrderSumRatio_perm_fin_three]; norm_num) hgt.le
    simpa using Rat.cast_lt (K := ℝ).mpr hq
  obtain ⟨x, hx⟩ := exists_index_zpowers_lt_inv_of_elementOrderSumRatio_gt
    (by norm_num : (0 : ℝ) < 1 / 3) h13
  have hC_idx := zpowers_index_eq_two_of_lt_three hnc hx
  by_cases hcent : ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ Nat.card H ∧
      ∃ P : Sylow p H, (P : Subgroup H) ≤ Subgroup.center H
  · obtain ⟨p, hp, hp2, hp_dvd, P, hP_cent⟩ := hcent
    have hp_inv : (p : ℝ)⁻¹ < (elementOrderSumRatio H : ℝ) :=
      lt_of_le_of_lt (by rw [one_div]; exact (inv_le_inv₀ (by exact_mod_cast hp.pos)
        (by norm_num)).mpr (by exact_mod_cast hp2)) h13
    obtain ⟨Q, -, hQ_cyc⟩ :=
      exists_normal_isCyclic_sylow_of_elementOrderSumRatio_gt_inv hp hp_inv
    have : IsCyclic P := (Sylow.forall_isCyclic_iff_exists hp).mpr ⟨Q, hQ_cyc⟩ P
    obtain ⟨K, hcardK, hsumK, -, hcycK, hcommK, hnilK⟩ :=
      peel_central_odd_sylow hp hp_dvd P hP_cent
    exact Or.inr ⟨K, hcardK, hsumK, hcycK, hcommK, hnilK⟩
  · push Not at hcent
    exact Or.inl ⟨_, Subgroup.zpowers x, inferInstance, hC_idx,
      card_two_pow_succ_of_odd_part_eq_one hC_idx
        (odd_part_eq_one_of_sumRatio_gt_s3 hC_idx hcent hgt)⟩

private lemma prodRatio_two_group_or_peel_of_gt_s3 {H : Type u} [Group H] [Finite H]
    (hnc : ¬ IsCyclic H)
    (hgt : elementOrderProdRatio (Equiv.Perm (Fin 3)) < elementOrderProdRatio H) :
    (∃ (k : ℕ) (A : Subgroup H), IsCyclic A ∧ A.index = 2 ∧ Nat.card H = 2 ^ (k + 1)) ∨
      ∃ K : Subgroup H, Nat.card K < Nat.card H ∧
        elementOrderProdRatio H < elementOrderProdRatio K ∧
        (IsCyclic K → IsCyclic H) ∧ (IsMulCommutative K → IsMulCommutative H) ∧
        (Group.IsNilpotent K → Group.IsNilpotent H) := by
  have h13 : (1 / 3 : ℝ) < elementOrderProdRatio H :=
    one_div_three_lt_prodRatio_perm_fin_three.trans hgt
  obtain ⟨x, hx⟩ := exists_index_zpowers_lt_inv_of_elementOrderProdRatio_gt
    (by norm_num : (0 : ℝ) < 1 / 3) h13
  have hC_idx := zpowers_index_eq_two_of_lt_three hnc hx
  by_cases hcent : ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ Nat.card H ∧
      ∃ P : Sylow p H, (P : Subgroup H) ≤ Subgroup.center H
  · obtain ⟨p, hp, hp2, hp_dvd, P, hP_cent⟩ := hcent
    have hp_inv : (p : ℝ)⁻¹ < elementOrderProdRatio H :=
      lt_of_le_of_lt (by rw [one_div]; exact (inv_le_inv₀ (by exact_mod_cast hp.pos)
        (by norm_num)).mpr (by exact_mod_cast hp2)) h13
    obtain ⟨Q, -, hQ_cyc⟩ :=
      exists_normal_isCyclic_sylow_of_elementOrderProdRatio_gt_inv hp hp_inv
    have : IsCyclic P := (Sylow.forall_isCyclic_iff_exists hp).mpr ⟨Q, hQ_cyc⟩ P
    obtain ⟨K, hcardK, -, hprodK, hcycK, hcommK, hnilK⟩ :=
      peel_central_odd_sylow hp hp_dvd P hP_cent
    exact Or.inr ⟨K, hcardK, hprodK, hcycK, hcommK, hnilK⟩
  · push Not at hcent
    exact Or.inl ⟨_, Subgroup.zpowers x, inferInstance, hC_idx,
      card_two_pow_succ_of_odd_part_eq_one hC_idx
        (odd_part_eq_one_of_prodRatio_gt_s3 hC_idx hcent hgt)⟩

private lemma prop_of_sumRatio_gt {P : ∀ (H : Type u) [Group H] [Finite H], Prop}
    {B : Type*} [Group B]
    (hb : elementOrderSumRatio (Equiv.Perm (Fin 3)) ≤ elementOrderSumRatio B)
    (hcyc : ∀ (H : Type u) [Group H] [Finite H], IsCyclic H → P H)
    (h2 : ∀ (H : Type u) [Group H] [Finite H] {k : ℕ} {A : Subgroup H} [IsCyclic A],
      A.index = 2 → Nat.card H = 2 ^ (k + 1) → ¬ P H →
      elementOrderSumRatio B < elementOrderSumRatio H → False)
    (hpeel : ∀ (H : Type u) [Group H] [Finite H] (K : Subgroup H),
      (IsCyclic K → IsCyclic H) → (IsMulCommutative K → IsMulCommutative H) →
      (Group.IsNilpotent K → Group.IsNilpotent H) → P K → P H)
    {G : Type u} [Group G] [Finite G]
    (h : elementOrderSumRatio B < elementOrderSumRatio G) : P G := by
  suffices hs : ∀ (n : ℕ) {H : Type u} [Group H] [Finite H],
      Nat.card H = n → elementOrderSumRatio B < elementOrderSumRatio H → P H from
    hs (Nat.card G) rfl h
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ hcard hH; by_contra hnp
    have hnc : ¬ IsCyclic H := fun hc ↦ hnp (hcyc H hc)
    rcases sumRatio_two_group_or_peel_of_gt_s3 hnc (lt_of_le_of_lt hb hH) with
      ⟨_, _, _, hA, hcard2⟩ | ⟨K, hlt, hsumK, hc, ha, hn⟩
    · exact h2 H hA hcard2 hnp hH
    · exact hnp (hpeel H K hc ha hn (ih _ (hcard ▸ hlt) rfl (hH.trans hsumK)))

private lemma prop_of_prodRatio_gt {P : ∀ (H : Type u) [Group H] [Finite H], Prop}
    {B : Type*} [Group B]
    (hb : elementOrderProdRatio (Equiv.Perm (Fin 3)) ≤ elementOrderProdRatio B)
    (hcyc : ∀ (H : Type u) [Group H] [Finite H], IsCyclic H → P H)
    (h2 : ∀ (H : Type u) [Group H] [Finite H] {k : ℕ} {A : Subgroup H} [IsCyclic A],
      A.index = 2 → Nat.card H = 2 ^ (k + 1) → ¬ P H →
      elementOrderProdRatio B < elementOrderProdRatio H → False)
    (hpeel : ∀ (H : Type u) [Group H] [Finite H] (K : Subgroup H),
      (IsCyclic K → IsCyclic H) → (IsMulCommutative K → IsMulCommutative H) →
      (Group.IsNilpotent K → Group.IsNilpotent H) → P K → P H)
    {G : Type u} [Group G] [Finite G]
    (h : elementOrderProdRatio B < elementOrderProdRatio G) : P G := by
  suffices hs : ∀ (n : ℕ) {H : Type u} [Group H] [Finite H],
      Nat.card H = n → elementOrderProdRatio B < elementOrderProdRatio H → P H from
    hs (Nat.card G) rfl h
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ hcard hH; by_contra hnp
    have hnc : ¬ IsCyclic H := fun hc ↦ hnp (hcyc H hc)
    rcases prodRatio_two_group_or_peel_of_gt_s3 hnc (lt_of_le_of_lt hb hH) with
      ⟨_, _, _, hA, hcard2⟩ | ⟨K, hlt, hprodK, hc, ha, hn⟩
    · exact h2 H hA hcard2 hnp hH
    · exact hnp (hpeel H K hc ha hn (ih _ (hcard ▸ hlt) rfl (hH.trans hprodK)))

/-- **Tărnăuceanu cyclicity criterion for $\psi''$**: every finite group $G$ satisfying
$\psi''(C_2 \times C_2) < \psi''(G)$ is cyclic. -/
theorem isCyclic_of_elementOrderSumRatio_gt_zmod_two_prod
    {G : Type u} [Group G] [Finite G]
    (h : elementOrderSumRatio (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) <
      elementOrderSumRatio G) :
    IsCyclic G := by
  refine prop_of_sumRatio_gt (P := fun H _ _ ↦ IsCyclic H)
    (by rw [elementOrderSumRatio_perm_fin_three, elementOrderSumRatio_zmod_two_prod]
        norm_num) (fun _ _ _ h ↦ h) (fun H _ _ _ _ _ hA hcard2 hnc hH ↦ ?_)
    (fun _ _ _ _ hc _ _ ↦ hc) h
  have h716 : (7 / 16 : ℝ) < (elementOrderSumRatio H : ℝ) := by
    rw [elementOrderSumRatio_zmod_two_prod] at hH
    simpa using Rat.cast_lt (K := ℝ).mpr hH
  rcases sumRatio_two_group_maximal_cyclic_bounds hcard2 hnc hA with
    ⟨-, hsum, -⟩ | ⟨hsum, -⟩ | hlt38
  · rw [hsum] at h716; norm_num at h716
  · rw [hsum] at h716; norm_num at h716
  · linarith

/-- **Tărnăuceanu cyclicity criterion for $l$**: every finite group $G$ satisfying
$l(C_2 \times C_2) < l(G)$ is cyclic. -/
theorem isCyclic_of_elementOrderProdRatio_gt_zmod_two_prod
    {G : Type u} [Group G] [Finite G]
    (h : elementOrderProdRatio (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) <
      elementOrderProdRatio G) :
    IsCyclic G := by
  refine prop_of_prodRatio_gt (P := fun H _ _ ↦ IsCyclic H)
    (prodRatio_perm_fin_three_lt_quaternionGroup_two.trans
      prodRatio_quaternionGroup_two_lt_zmod_two_prod).le
    (fun _ _ _ h ↦ h) (fun H _ _ _ _ _ hA hcard2 hnc hH ↦ ?_) (fun _ _ _ _ hc _ _ ↦ hc) h
  rcases sumRatio_two_group_maximal_cyclic_bounds hcard2 hnc hA with
    ⟨-, -, hprod⟩ | ⟨-, hprod⟩ | hlt38
  · rw [hprod, ← elementOrderProdRatio_zmod_two_prod] at hH
    exact (lt_irrefl _ hH).elim
  · have hlt : elementOrderProdRatio (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) <
        elementOrderProdRatio (QuaternionGroup 2) := by
      rwa [hprod, ← elementOrderProdRatio_quaternionGroup_two] at hH
    exact (lt_asymm hlt prodRatio_quaternionGroup_two_lt_zmod_two_prod).elim
  · have hlt := (elementOrderProdRatio_le_elementOrderSumRatio H).trans_lt hlt38
    have h38 : (3 / 8 : ℝ) < elementOrderProdRatio H :=
      (three_div_eight_lt_prodRatio_quaternionGroup_two.trans
        prodRatio_quaternionGroup_two_lt_zmod_two_prod).trans hH
    exact (lt_asymm h38 hlt).elim

/-- **Commutativity criterion for $\psi''$**: every finite group $G$ satisfying
$\psi''(Q_8) < \psi''(G)$ is abelian. -/
theorem isMulCommutative_of_elementOrderSumRatio_gt_quaternionGroup_two
    {G : Type u} [Group G] [Finite G]
    (h : elementOrderSumRatio (QuaternionGroup 2) < elementOrderSumRatio G) :
    IsMulCommutative G := by
  refine prop_of_sumRatio_gt (P := fun H _ _ ↦ IsMulCommutative H)
    (by rw [elementOrderSumRatio_perm_fin_three,
            elementOrderSumRatio_quaternionGroup_two]; norm_num)
    (fun _ _ _ _ ↦ IsCyclic.isMulCommutative) (fun H _ _ _ _ _ hA hcard2 hnab hH ↦ ?_)
    (fun _ _ _ _ _ hc _ ↦ hc) h
  have hnc : ¬ IsCyclic H := fun _ ↦ hnab IsCyclic.isMulCommutative
  have h2764 : (27 / 64 : ℝ) < (elementOrderSumRatio H : ℝ) := by
    rw [elementOrderSumRatio_quaternionGroup_two] at hH
    simpa using Rat.cast_lt (K := ℝ).mpr hH
  rcases sumRatio_two_group_maximal_cyclic_bounds hcard2 hnc hA with
    ⟨hab, -, -⟩ | ⟨hsum, -⟩ | hlt38
  · exact hnab hab
  · rw [hsum] at h2764; norm_num at h2764
  · linarith

/-- **Commutativity criterion for $l$**: every finite group $G$ satisfying
$l(Q_8) < l(G)$ is abelian. -/
theorem isMulCommutative_of_elementOrderProdRatio_gt_quaternionGroup_two
    {G : Type u} [Group G] [Finite G]
    (h : elementOrderProdRatio (QuaternionGroup 2) < elementOrderProdRatio G) :
    IsMulCommutative G := by
  refine prop_of_prodRatio_gt (P := fun H _ _ ↦ IsMulCommutative H)
    prodRatio_perm_fin_three_lt_quaternionGroup_two.le
    (fun _ _ _ _ ↦ IsCyclic.isMulCommutative) (fun H _ _ _ _ _ hA hcard2 hnab hH ↦ ?_)
    (fun _ _ _ _ _ hc _ ↦ hc) h
  have hnc : ¬ IsCyclic H := fun _ ↦ hnab IsCyclic.isMulCommutative
  rcases sumRatio_two_group_maximal_cyclic_bounds hcard2 hnc hA with
    ⟨hab, -, -⟩ | ⟨-, hprod⟩ | hlt38
  · exact hnab hab
  · rw [hprod, ← elementOrderProdRatio_quaternionGroup_two] at hH
    exact (lt_irrefl _ hH).elim
  · have hlt := (elementOrderProdRatio_le_elementOrderSumRatio H).trans_lt hlt38
    exact (lt_asymm (three_div_eight_lt_prodRatio_quaternionGroup_two.trans hH) hlt).elim

/-- **Nilpotency criterion for $\psi''$**: every finite group $G$ satisfying
$\psi''(S_3) < \psi''(G)$ is nilpotent. -/
theorem isNilpotent_of_elementOrderSumRatio_gt_perm_fin_three
    {G : Type u} [Group G] [Finite G]
    (h : elementOrderSumRatio (Equiv.Perm (Fin 3)) < elementOrderSumRatio G) :
    Group.IsNilpotent G :=
  prop_of_sumRatio_gt (P := fun H _ _ ↦ Group.IsNilpotent H) le_rfl
    (fun H _ _ _ ↦ by let _ := IsCyclic.isMulCommutative (α := H); exact inferInstance)
    (fun _ _ _ _ _ _ _ hcard2 hnn _ ↦ hnn (IsPGroup.of_card hcard2).isNilpotent)
    (fun _ _ _ _ _ _ hn ↦ hn) h

/-- **Nilpotency criterion for $l$**: every finite group $G$ satisfying
$l(S_3) < l(G)$ is nilpotent. -/
theorem isNilpotent_of_elementOrderProdRatio_gt_perm_fin_three
    {G : Type u} [Group G] [Finite G]
    (h : elementOrderProdRatio (Equiv.Perm (Fin 3)) < elementOrderProdRatio G) :
    Group.IsNilpotent G :=
  prop_of_prodRatio_gt (P := fun H _ _ ↦ Group.IsNilpotent H) le_rfl
    (fun H _ _ _ ↦ by let _ := IsCyclic.isMulCommutative (α := H); exact inferInstance)
    (fun _ _ _ _ _ _ _ hcard2 hnn _ ↦ hnn (IsPGroup.of_card hcard2).isNilpotent)
    (fun _ _ _ _ _ _ hn ↦ hn) h

end SmallCriteria

/-! ### Supersolvability and $2$-Nilpotency Above $A_4$ -/

section AlternatingFourCriteria

universe u

private lemma card_quotient_lt_of_ne_bot {H : Type u} [Group H] [Finite H]
    (N : Subgroup H) (hN_ne : N ≠ ⊥) : Nat.card (H ⧸ N) < Nat.card H := by
  have hN_gt1 : 1 < Nat.card N := (Subgroup.one_lt_card_iff_ne_bot N).mpr hN_ne
  have hcard_mul : Nat.card N * Nat.card (H ⧸ N) = Nat.card H := by
    rw [← Subgroup.index_eq_card, Subgroup.card_mul_index]
  have hQ_pos : 0 < Nat.card (H ⧸ N) := Nat.card_pos; nlinarith

private lemma nonempty_mulEquiv_a4_or_s4_of_quotients_supersolvable {H : Type u} [Group H]
    [Finite H] (h15 : (1 / 5 : ℝ) < (elementOrderSumRatio H : ℝ))
    (hns : ¬ Group.IsSupersolvable H)
    (hq : ∀ (N : Subgroup H) [N.Normal], N ≠ ⊥ → Group.IsSupersolvable (H ⧸ N)) :
    Nonempty (H ≃* alternatingGroup (Fin 4)) ∨ Nonempty (H ≃* Equiv.Perm (Fin 4)) := by
  obtain ⟨x, hx⟩ := exists_index_zpowers_lt_inv_of_elementOrderSumRatio_gt
    (by norm_num : (0 : ℝ) < 1 / 5) h15
  let C : Subgroup H := Subgroup.zpowers x
  have hC_lt : C.index < 5 := by
    have hxR : (C.index : ℝ) < (5 : ℝ) := by simpa using hx
    exact_mod_cast hxR
  have hC_pos : 0 < C.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hC_34 : C.index = 3 ∨ C.index = 4 := by
    rcases (by omega : C.index = 1 ∨ C.index = 2 ∨ C.index = 3 ∨ C.index = 4) with
      h1 | h2 | h3 | h4
    · rw [Subgroup.index_eq_one] at h1
      have : IsCyclic H := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, h1⟩
      exact absurd (inferInstance : Group.IsSupersolvable H) hns
    · exact absurd (Group.IsSupersolvable.of_isCyclic_of_index_eq_two h2) hns
    · exact Or.inl h3
    · exact Or.inr h4
  let K : Subgroup H := C.normalCore
  have hK_norm : K.Normal := C.normalCore_normal
  have hK_cyc : IsCyclic K :=
    (Subgroup.subgroupOfEquivOfLe C.normalCore_le).isCyclic.mp inferInstance
  have hK_bot : K = ⊥ := by
    by_contra hK_ne
    have : Group.IsSupersolvable (H ⧸ K) := hq K hK_ne
    have : IsCyclic ↥(QuotientGroup.mk' K).ker :=
      (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K)).isCyclic.mpr hK_cyc
    exact hns (Group.IsSupersolvable.of_isCyclic_ker (f := QuotientGroup.mk' K))
  let ψ : H →* Equiv.Perm (H ⧸ C) := MulAction.toPermHom H (H ⧸ C)
  have hψ_inj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker]; exact hK_bot
  have : Finite (H ⧸ C) := Quotient.finite _; let _ := Fintype.ofFinite (H ⧸ C)
  rcases hC_34 with h3 | h4
  · have hq3 : Fintype.card (H ⧸ C) = 3 := by
      rw [← Nat.card_eq_fintype_card, ← C.index_eq_card, h3]
    let eP : Equiv.Perm (H ⧸ C) ≃* Equiv.Perm (Fin 3) :=
      { toEquiv := Equiv.permCongr (Fintype.equivFinOfCardEq hq3),
        map_mul' := fun _ _ ↦ by ext; simp }
    exact absurd (Group.IsSupersolvable.of_injective (f := eP.toMonoidHom.comp ψ)
      (eP.injective.comp hψ_inj)) hns
  · have hq4 : Fintype.card (H ⧸ C) = 4 := by
      rw [← Nat.card_eq_fintype_card, ← C.index_eq_card, h4]
    let eP : Equiv.Perm (H ⧸ C) ≃* Equiv.Perm (Fin 4) :=
      { toEquiv := Equiv.permCongr (Fintype.equivFinOfCardEq hq4),
        map_mul' := fun _ _ ↦ by ext; simp }
    let R : Subgroup (Equiv.Perm (Fin 4)) := (eP.toMonoidHom.comp ψ).range
    let eR : H ≃* R := MonoidHom.ofInjective (eP.injective.comp hψ_inj)
    have hR_card : Nat.card R = Nat.card H := Nat.card_congr eR.symm.toEquiv
    have h4_dvd : 4 ∣ Nat.card R := by
      rw [hR_card]; exact ⟨Nat.card C, by rw [← C.card_mul_index, h4, mul_comm]⟩
    have hR_dvd24 : Nat.card R ∣ 24 := by
      have hd := Subgroup.card_subgroup_dvd_card R
      rwa [Nat.card_perm, Nat.card_fin, show Nat.factorial 4 = 24 by decide] at hd
    set m : ℕ := Nat.card R / 4
    have hm_eq : Nat.card R = 4 * m := (Nat.mul_div_cancel' h4_dvd).symm
    have hm_dvd6 : m ∣ 6 := by
      obtain ⟨d, hd⟩ := hR_dvd24
      rw [hm_eq, mul_assoc, show (24 : ℕ) = 4 * 6 by decide] at hd
      exact ⟨d, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hd⟩
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 :=
      (by decide : ∀ x ∈ Nat.divisors 6, x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 6) m
        (Nat.mem_divisors.mpr ⟨hm_dvd6, by decide⟩)
    rcases hm_cases with hm1 | hm2 | hm3 | hm6
    · have : Group.IsNilpotent H :=
        (IsPGroup.of_card (p := 2) (n := 2) (by rw [← hR_card, hm_eq, hm1]; decide)).isNilpotent
      exact absurd (Group.IsSupersolvable.of_finite_of_isNilpotent (G := H)) hns
    · have : Group.IsNilpotent H :=
        (IsPGroup.of_card (p := 2) (n := 3) (by rw [← hR_card, hm_eq, hm2]; decide)).isNilpotent
      exact absurd (Group.IsSupersolvable.of_finite_of_isNilpotent (G := H)) hns
    · have hidx2 : R.index = 2 := by
        have hmul := R.card_mul_index
        rw [hm_eq, hm3, Nat.card_perm, Nat.card_fin, show Nat.factorial 4 = 24 by decide] at hmul
        omega
      exact Or.inl ⟨eR.trans (MulEquiv.subgroupCongr
        (Equiv.Perm.eq_alternatingGroup_of_index_eq_two hidx2))⟩
    · have hidx1 : R.index = 1 := by
        have hmul := R.card_mul_index
        rw [hm_eq, hm6, Nat.card_perm, Nat.card_fin, show Nat.factorial 4 = 24 by decide] at hmul
        omega
      exact Or.inr ⟨eR.trans
        ((MulEquiv.subgroupCongr (Subgroup.index_eq_one.mp hidx1)).trans Subgroup.topEquiv)⟩

/-- **Supersolvability criterion for $\psi''$**: every finite group $G$ satisfying
$\psi''(A_4) < \psi''(G)$ is supersolvable. -/
theorem isSupersolvable_of_elementOrderSumRatio_gt_alternatingGroup_fin_four
    {G : Type u} [Group G] [Finite G]
    (h : elementOrderSumRatio (alternatingGroup (Fin 4)) < elementOrderSumRatio G) :
    Group.IsSupersolvable G := by
  suffices hs : ∀ (n : ℕ) {H : Type u} [Group H] [Finite H], Nat.card H = n →
      elementOrderSumRatio (alternatingGroup (Fin 4)) < elementOrderSumRatio H →
      Group.IsSupersolvable H from hs (Nat.card G) rfl h
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ hcard hH; by_contra hns
    have h15 : (1 / 5 : ℝ) < (elementOrderSumRatio H : ℝ) := by
      have hq : (1 / 5 : ℚ) < elementOrderSumRatio H := lt_of_lt_of_le
        (by rw [elementOrderSumRatio_alternatingGroup_fin_four]; norm_num) hH.le
      simpa using Rat.cast_lt (K := ℝ).mpr hq
    have hquot : ∀ (N : Subgroup H) [N.Normal], N ≠ ⊥ → Group.IsSupersolvable (H ⧸ N) :=
      fun N _ hN_ne ↦ ih _ (hcard ▸ card_quotient_lt_of_ne_bot N hN_ne) rfl
        (hH.trans (elementOrderSumRatio_lt_quotient hN_ne))
    rcases nonempty_mulEquiv_a4_or_s4_of_quotients_supersolvable h15 hns hquot with he | he
    · obtain ⟨e⟩ := he; rw [elementOrderSumRatio_congr e] at hH; exact (lt_irrefl _ hH).elim
    · obtain ⟨e⟩ := he
      rw [elementOrderSumRatio_congr e, elementOrderSumRatio_perm_fin_four,
        elementOrderSumRatio_alternatingGroup_fin_four] at hH
      norm_num at hH

/-- **Supersolvability criterion for $l$**: every finite group $G$ satisfying
$l(A_4) < l(G)$ is supersolvable. -/
theorem isSupersolvable_of_elementOrderProdRatio_gt_alternatingGroup_fin_four
    {G : Type u} [Group G] [Finite G]
    (h : elementOrderProdRatio (alternatingGroup (Fin 4)) < elementOrderProdRatio G) :
    Group.IsSupersolvable G := by
  suffices hs : ∀ (n : ℕ) {H : Type u} [Group H] [Finite H], Nat.card H = n →
      elementOrderProdRatio (alternatingGroup (Fin 4)) < elementOrderProdRatio H →
      Group.IsSupersolvable H from hs (Nat.card G) rfl h
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ hcard hH; by_contra hns
    have h15 : (1 / 5 : ℝ) < (elementOrderSumRatio H : ℝ) :=
      (one_div_five_lt_prodRatio_alternatingGroup_fin_four.trans hH).trans_le
        (elementOrderProdRatio_le_elementOrderSumRatio H)
    have hquot : ∀ (N : Subgroup H) [N.Normal], N ≠ ⊥ → Group.IsSupersolvable (H ⧸ N) :=
      fun N _ hN_ne ↦ ih _ (hcard ▸ card_quotient_lt_of_ne_bot N hN_ne) rfl
        (hH.trans (elementOrderProdRatio_lt_quotient hN_ne))
    rcases nonempty_mulEquiv_a4_or_s4_of_quotients_supersolvable h15 hns hquot with he | he
    · obtain ⟨e⟩ := he
      rw [elementOrderProdRatio_congr e] at hH; exact (lt_irrefl _ hH).elim
    · obtain ⟨e⟩ := he
      rw [elementOrderProdRatio_congr e, elementOrderProdRatio_perm_fin_four,
        elementOrderProdRatio_alternatingGroup_fin_four] at hH
      have h2 : (2 : ℝ) ^ (-(17 / 8 : ℝ)) < (2 : ℝ) ^ (-(7 / 4 : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      have h3 : (3 : ℝ) ^ (-(2 / 3 : ℝ)) < (3 : ℝ) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      have hs4_lt := (mul_lt_mul_of_pos_right h2 (by positivity)).trans
        (mul_lt_mul_of_pos_left h3 (by positivity))
      exact (lt_asymm hH hs4_lt).elim

/-- **$2$-nilpotency criterion for $\psi''$**: every finite group $G$ satisfying
$\psi''(A_4) < \psi''(G)$ is $2$-nilpotent. -/
theorem isPNilpotent_two_of_elementOrderSumRatio_gt_alternatingGroup_fin_four
    {G : Type u} [Group G] [Finite G]
    (h : elementOrderSumRatio (alternatingGroup (Fin 4)) < elementOrderSumRatio G) :
    Group.IsPNilpotent 2 G :=
  have : Group.IsSupersolvable G :=
    isSupersolvable_of_elementOrderSumRatio_gt_alternatingGroup_fin_four h
  isPNilpotent_two_of_isSupersolvable

/-- **$2$-nilpotency criterion for $l$**: every finite group $G$ satisfying
$l(A_4) < l(G)$ is $2$-nilpotent. -/
theorem isPNilpotent_two_of_elementOrderProdRatio_gt_alternatingGroup_fin_four
    {G : Type u} [Group G] [Finite G]
    (h : elementOrderProdRatio (alternatingGroup (Fin 4)) < elementOrderProdRatio G) :
    Group.IsPNilpotent 2 G :=
  have : Group.IsSupersolvable G :=
    isSupersolvable_of_elementOrderProdRatio_gt_alternatingGroup_fin_four h
  isPNilpotent_two_of_isSupersolvable

end AlternatingFourCriteria

end PaperLib.GroupTheory.OrderOfElement
