/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.MonoidAlgebra.Jennings
public import PaperLib.GroupTheory.PGroup.AgemoOhm

import Mathlib.Algebra.Field.ZMod
import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import PaperLib.GroupTheory.PGroup.Frattini
import TauCeti.Algebra.MonoidAlgebra.Basic

/-!
# Abelian Jennings Filtration Formula and Passman's Modular Abelian Rigidity

For a commutative group $G$ and prime $p$, Lazard's formula collapses Zassenhaus's restricted lower
$p$-central series $\Gamma_n(G)$ to the agemo subgroups $\mho_k(G)$ for $p^{k-1} < n \le p^k$.
Combining Jennings' recovery of $|\Gamma_w(G)/\Gamma_{w+1}(G)|$ from the modular group algebra
$F[G]$ (`PaperLib.Algebra.MonoidAlgebra.Jennings`) with Ulm's classification of finite abelian
groups (`PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm`) yields Passman's abelian rigidity
theorem: two finite commutative $p$-groups with isomorphic modular group algebras
$F[G] \cong_F F[H]$ over a field $F$ of characteristic $p$ are isomorphic as groups. We also
compute the graded augmentation quotients on $\mathbb{F}_2[C_4]$ and $\mathbb{F}_2[V_4]$ and
deduce $\mathbb{F}_2[C_4] \not\cong \mathbb{F}_2[V_4]$. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Subgroup.restrictedLowerPCentralSeries_eq_agemo_of_isMulCommutative`,
  `Subgroup.restrictedLowerPCentralSeries_prime_pow_of_isMulCommutative`,
  `Subgroup.restrictedLowerPCentralSeries_prime_pow_add_one_of_isMulCommutative`: abelian
  identification $\Gamma_n(G) = \mho_k(G)$.
* `IsPGroup.nonempty_mulEquiv_of_restrictedLowerPCentralSeries_quotient_card_eq`,
  `IsPGroup.nonempty_mulEquiv_of_algEquiv_of_isMulCommutative`: Passman's abelian rigidity theorem.
* `MonoidAlgebra.dimensionSubgroup_zmod_two_multiplicative_zmod_four_two_ne_bot`,
  `MonoidAlgebra.dimensionSubgroup_zmod_two_multiplicative_zmod_two_prod_two_eq_bot`,
  `MonoidAlgebra.finrank_ker_augmentation_pow_quotient_zmod_four`,
  `MonoidAlgebra.finrank_ker_augmentation_pow_quotient_zmod_two_prod`,
  `MonoidAlgebra.isEmpty_algEquiv_zmod_two_zmod_four_zmod_two_prod`: concrete separation witnesses
  on $C_4$ and $V_4$ over $\mathbb{F}_2$.

## References

* S. A. Jennings, *The structure of the group ring of a $p$-group over a modular field*,
  Trans. Amer. Math. Soc. 50 (1941), 175–185, `doi:10.1090/s0002-9947-1941-0004626-6`.
* M. Lazard, *Sur les groupes nilpotents et les anneaux de Lie*, Ann. Sci. École Norm. Sup.
  (3) 71 (1954), 101–190, `doi:10.24033/asens.1021`.
* D. S. Passman, *Isomorphic groups and group rings*, Pacific J. Math. 15 (1965), 561–583,
  `doi:10.2140/pjm.1965.15.561`.
* D. S. Passman, *The Algebraic Structure of Group Rings*, Wiley-Interscience, 1977.
* S. K. Sehgal, *Units in Integral Group Rings*, Longman Scientific & Technical, 1993.
* Czesław Bagiński, Kamil Zabielski, *The Modular Isomorphism Problem – the alternative
  perspective on counterexamples*, arXiv:2406.01810 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

/-! ### 1. Abelian Jennings formula and Passman's abelian rigidity theorem -/

section AbelianRigidity

private lemma exists_restrictedLowerPCentralSeries_pair_eq_bot' (p : ℕ) [Fact p.Prime]
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hG : IsPGroup p G) (hH : IsPGroup p H) :
    ∃ N : ℕ, Subgroup.restrictedLowerPCentralSeries p G N = ⊥ ∧
      Subgroup.restrictedLowerPCentralSeries p H N = ⊥ := by
  obtain ⟨NG, -, hNG⟩ := MonoidAlgebra.exists_restrictedLowerPCentralSeries_eq_bot G hG
  obtain ⟨NH, -, hNH⟩ := MonoidAlgebra.exists_restrictedLowerPCentralSeries_eq_bot H hH
  exact ⟨max NG NH,
    le_bot_iff.mp ((Subgroup.restrictedLowerPCentralSeries_antitone p G
      (le_max_left _ _)).trans_eq hNG),
    le_bot_iff.mp ((Subgroup.restrictedLowerPCentralSeries_antitone p H
      (le_max_right _ _)).trans_eq hNH)⟩

/-- **Lazard–Jennings abelian formula**: in a commutative group $G$, for prime $p$ and
$n \ge 1$ with $k = 0, n = 1$ or $p^{k-1} < n \le p^k$, $\Gamma_n(G) = \mho_k(G)$. -/
theorem Subgroup.restrictedLowerPCentralSeries_eq_agemo_of_isMulCommutative {p : ℕ} (hp : p.Prime)
    (G : Type*) [Group G] [IsMulCommutative G] {n k : ℕ}
    (hnk : (k = 0 ∧ n = 1) ∨ (0 < k ∧ p ^ (k - 1) < n ∧ n ≤ p ^ k)) :
    Subgroup.restrictedLowerPCentralSeries p G n = (⊤ : Subgroup G).agemo p k := by
  have hcomm : ∀ a b : G, a * b = b * a := IsMulCommutative.is_comm.comm
  have hic_len2 : ∀ l : List G, 2 ≤ l.length → Group.iteratedCommutator l = 1 := fun l ↦ by
    induction l with
    | nil => intro h; simp at h
    | cons a as ih =>
      intro hl; match as with
      | [] => simp at hl
      | [b] =>
        rw [Group.iteratedCommutator_cons_cons, Group.iteratedCommutator_singleton]
        change ⁅a, b⁆ = 1; simp [commutatorElement_def, hcomm a b]
      | b :: c :: cs =>
        rw [Group.iteratedCommutator_cons_cons, ih (by simp)]; simp [commutatorElement_def]
  refine le_antisymm ?_ ?_
  · rw [Subgroup.restrictedLowerPCentralSeries_def, Subgroup.closure_le]
    rintro _ ⟨l, t, hl, hnt, rfl⟩
    by_cases hl1 : l.length = 1
    · obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp hl1
      simp only [List.length_cons, List.length_nil, zero_add, one_mul] at hnt
      have hkt : k ≤ t := by
        rcases hnk with ⟨rfl, _⟩ | ⟨hk, hlt, _⟩; · exact Nat.zero_le t
        · by_contra! htk
          have hle : p ^ t ≤ p ^ (k - 1) := Nat.pow_le_pow_right hp.pos (by omega); omega
      exact Subgroup.agemo_antitone hkt (by simp [Subgroup.pow_mem_agemo])
    · rw [hic_len2 l (by omega), one_pow]; exact Subgroup.one_mem _
  · rw [Subgroup.agemo_def, Subgroup.closure_le]
    rintro _ ⟨g, -, rfl⟩
    have hnk' : n ≤ [g].length * p ^ k := by
      rcases hnk with ⟨rfl, rfl⟩ | ⟨-, -, hle⟩ <;> simp [*]
    simpa using Subgroup.generator_pow_mem_restrictedLowerPCentralSeries p
      (s := n) (l := [g]) (t := k) (by simp) hnk'

/-- Specialization of the abelian Jennings formula at $n = p^k$: $\Gamma_{p^k}(G) = \mho_k(G)$. -/
theorem Subgroup.restrictedLowerPCentralSeries_prime_pow_of_isMulCommutative {p : ℕ}
    (hp : p.Prime) (G : Type*) [Group G] [IsMulCommutative G] (k : ℕ) :
    Subgroup.restrictedLowerPCentralSeries p G (p ^ k) = (⊤ : Subgroup G).agemo p k :=
  Subgroup.restrictedLowerPCentralSeries_eq_agemo_of_isMulCommutative hp G (by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Or.inl ⟨rfl, pow_zero p⟩
    · exact Or.inr ⟨hk, Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hk Nat.one_pos), le_rfl⟩)

/-- Specialization of the abelian Jennings formula at $n = p^k + 1$:
$\Gamma_{p^k + 1}(G) = \mho_{k + 1}(G)$. -/
theorem Subgroup.restrictedLowerPCentralSeries_prime_pow_add_one_of_isMulCommutative {p : ℕ}
    (hp : p.Prime) (G : Type*) [Group G] [IsMulCommutative G] (k : ℕ) :
    Subgroup.restrictedLowerPCentralSeries p G (p ^ k + 1) = (⊤ : Subgroup G).agemo p (k + 1) :=
  Subgroup.restrictedLowerPCentralSeries_eq_agemo_of_isMulCommutative hp G (by
    refine Or.inr ⟨Nat.succ_pos k, by simp, ?_⟩
    have h2 : 2 * p ^ k ≤ p ^ (k + 1) := by
      rw [pow_succ' p k]; exact Nat.mul_le_mul_right _ hp.two_le
    have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    omega)

private lemma natCard_agemo_eq_of_restrictedLowerPCentralSeries_quotient_card_eq {p : ℕ}
    (hp : p.Prime) {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    [IsMulCommutative G] [IsMulCommutative H] (hG : IsPGroup p G) (hH : IsPGroup p H)
    (hcard : ∀ w : ℕ, 1 ≤ w →
      Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p G w) ⧸
        (Subgroup.restrictedLowerPCentralSeries p G (w + 1)).subgroupOf _) =
      Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p H w) ⧸
        (Subgroup.restrictedLowerPCentralSeries p H (w + 1)).subgroupOf _)) (k : ℕ) :
    Nat.card ↥((⊤ : Subgroup G).agemo p k) = Nat.card ↥((⊤ : Subgroup H).agemo p k) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨N, hNG', hNH'⟩ := exists_restrictedLowerPCentralSeries_pair_eq_bot' p hG hH
  have hall : ∀ d n : ℕ, N - d = n → 1 ≤ n → n ≤ N →
      Nat.card ↥(Subgroup.restrictedLowerPCentralSeries p G n) =
        Nat.card ↥(Subgroup.restrictedLowerPCentralSeries p H n) := fun d ↦ by
    induction d with
    | zero =>
      intro n hdn _ _
      obtain rfl : n = N := by omega
      simp [hNG', hNH']
    | succ d ih =>
      intro n hdn hn1 hnN
      by_cases hNd : N ≤ d
      · exact ih n (by omega) hn1 hnN
      · by_cases hn_eq : n = N
        · subst hn_eq; simp [hNG', hNH']
        · have ih' := ih (n + 1) (by omega) (by omega) (by omega)
          have hmG := Subgroup.card_eq_card_quotient_mul_card_subgroup
            ((Subgroup.restrictedLowerPCentralSeries p G (n + 1)).subgroupOf
              (Subgroup.restrictedLowerPCentralSeries p G n))
          have hmH := Subgroup.card_eq_card_quotient_mul_card_subgroup
            ((Subgroup.restrictedLowerPCentralSeries p H (n + 1)).subgroupOf
              (Subgroup.restrictedLowerPCentralSeries p H n))
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
            (Subgroup.restrictedLowerPCentralSeries_antitone p G (Nat.le_succ n))).toEquiv] at hmG
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
            (Subgroup.restrictedLowerPCentralSeries_antitone p H (Nat.le_succ n))).toEquiv] at hmH
          rw [hmG, hmH, hcard n hn1, ih']
  rw [← Subgroup.restrictedLowerPCentralSeries_prime_pow_of_isMulCommutative hp G k,
    ← Subgroup.restrictedLowerPCentralSeries_prime_pow_of_isMulCommutative hp H k]
  by_cases hkN : p ^ k ≤ N
  · exact hall (N - p ^ k) (p ^ k) (by omega) (Nat.one_le_pow k p hp.pos) hkN
  · have hNle : N ≤ p ^ k := Nat.le_of_not_le hkN
    have hbotG : Subgroup.restrictedLowerPCentralSeries p G (p ^ k) = ⊥ :=
      le_bot_iff.mp ((Subgroup.restrictedLowerPCentralSeries_antitone p G hNle).trans_eq hNG')
    have hbotH : Subgroup.restrictedLowerPCentralSeries p H (p ^ k) = ⊥ :=
      le_bot_iff.mp ((Subgroup.restrictedLowerPCentralSeries_antitone p H hNle).trans_eq hNH')
    simp [hbotG, hbotH]

private lemma natCard_nsmulSubgroup_eq_agemo {K : Type*} [CommGroup K] (p k : ℕ) :
    Nat.card ↥(AddCommGroup.nsmulSubgroup (Additive K) (p ^ k)) =
      Nat.card ↥((⊤ : Subgroup K).agemo p k) :=
  Nat.card_congr
    { toFun := fun a ↦ ⟨Additive.toMul a.val, Subgroup.mem_top_agemo_iff_exists_pow.mpr <| by
        obtain ⟨y, hy⟩ := AddCommGroup.mem_nsmulSubgroup_iff.mp a.property
        exact ⟨Additive.toMul y, by simpa using congrArg Additive.toMul hy⟩⟩
      invFun := fun x ↦ ⟨Additive.ofMul x.val,
        AddCommGroup.mem_nsmulSubgroup_iff.mpr <| by
          obtain ⟨y, hy⟩ := Subgroup.mem_top_agemo_iff_exists_pow.mp x.property
          exact ⟨Additive.ofMul y, by simpa using congrArg Additive.ofMul hy⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma natCard_nsmulSubgroup_mul_ulmSubgroup {K : Type*} [CommGroup K] [Finite K]
    (p k : ℕ) :
    Nat.card ↥(AddCommGroup.nsmulSubgroup (Additive K) (p ^ (k + 1))) *
      Nat.card ↥(AddCommGroup.ulmSubgroup (Additive K) p k) =
    Nat.card ↥(AddCommGroup.nsmulSubgroup (Additive K) (p ^ k)) := by
  let A := AddCommGroup.nsmulSubgroup (Additive K) (p ^ k)
  have hcard_mul := AddCommGroup.card_nsmulSubgroup_mul_card_torsionBy A p
  have heq1 : Nat.card ↥(AddCommGroup.nsmulSubgroup A p) =
      Nat.card ↥(AddCommGroup.nsmulSubgroup (Additive K) (p ^ (k + 1))) :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.val.val, by
          obtain ⟨a, ha⟩ := AddCommGroup.mem_nsmulSubgroup_iff.mp x.property
          obtain ⟨y, hy⟩ := AddCommGroup.mem_nsmulSubgroup_iff.mp a.property
          refine AddCommGroup.mem_nsmulSubgroup_iff.mpr ⟨y, ?_⟩
          have ha' := congrArg Subtype.val ha
          change p • a.val = x.val.val at ha'
          rw [← ha', ← hy, ← mul_nsmul', mul_comm, ← pow_succ]⟩
        invFun := fun x ↦ ⟨⟨x.val, AddCommGroup.mem_nsmulSubgroup_iff.mpr
            (by obtain ⟨y, hy⟩ := AddCommGroup.mem_nsmulSubgroup_iff.mp x.property
                exact ⟨p • y, by
                  rw [← hy, pow_succ', mul_nsmul', ← mul_nsmul', mul_comm, mul_nsmul']⟩)⟩,
          AddCommGroup.mem_nsmulSubgroup_iff.mpr (by
            obtain ⟨y, hy⟩ := AddCommGroup.mem_nsmulSubgroup_iff.mp x.property
            refine ⟨⟨p ^ k • y, AddCommGroup.nsmul_mem_nsmulSubgroup (p ^ k) y⟩, ?_⟩
            ext; change p • (p ^ k • y) = x.val
            rw [← mul_nsmul', mul_comm, ← pow_succ, hy])⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have heq2 : Nat.card ↥(AddSubgroup.torsionBy A (p : ℤ)) =
      Nat.card ↥(AddCommGroup.ulmSubgroup (Additive K) p k) :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.val.val, AddCommGroup.mem_ulmSubgroup_iff.mpr
          ⟨AddCommGroup.mem_nsmulSubgroup_iff.mp x.val.property,
            by simpa [Subtype.ext_iff] using
              AddSubgroup.torsionBy.nsmul_iff.mp x.property⟩⟩
        invFun := fun x ↦ ⟨⟨x.val, AddCommGroup.mem_nsmulSubgroup_iff.mpr
            (AddCommGroup.mem_ulmSubgroup_iff.mp x.property).1⟩,
          AddSubgroup.torsionBy.nsmul_iff.mpr <| Subtype.ext <|
            (AddCommGroup.mem_ulmSubgroup_iff.mp x.property).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rwa [heq1, heq2] at hcard_mul

private lemma card_ulmSubgroup_eq_pow_mul {K : Type*} [CommGroup K] [Finite K]
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card ↥(AddCommGroup.ulmSubgroup (Additive K) p k) =
      p ^ AddCommGroup.ulmInvariant (Additive K) p k *
        Nat.card ↥(AddCommGroup.ulmSubgroup (Additive K) p (k + 1)) := by
  have hker : (AddCommGroup.ulmQuotientMk (Additive K) p k).ker =
      (AddCommGroup.ulmSubgroup (Additive K) p (k + 1)).addSubgroupOf
        (AddCommGroup.ulmSubgroup (Additive K) p k) := by
    ext x; exact AddCommGroup.ulmQuotientMk_eq_zero_iff x
  have hm := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (AddCommGroup.ulmQuotientMk (Additive K) p k).ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _
      (AddCommGroup.ulmQuotientMk_surjective (Additive K) p k)).toEquiv,
    AddCommGroup.card_ulmQuotient_eq_pow_ulmInvariant hp k, hker,
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe
      (AddCommGroup.ulmSubgroup_succ_le p k)).toEquiv] at hm
  exact hm

private lemma ulmInvariant_eq_zero_of_ne {K : Type*} [CommGroup K] [Finite K] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) (hK : IsPGroup p K) (k : ℕ) :
    AddCommGroup.ulmInvariant (Additive K) q k = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he⟩ := hK.exists_card_eq
  have hdvd1 : q ^ AddCommGroup.ulmInvariant (Additive K) q k ∣
      Nat.card ↥(AddCommGroup.ulmSubgroup (Additive K) q k) :=
    ⟨_, card_ulmSubgroup_eq_pow_mul hq k⟩
  have hdvd2 : Nat.card ↥(AddCommGroup.ulmSubgroup (Additive K) q k) ∣ p ^ e := by
    rw [← he, ← Nat.card_congr (Additive.toMul : Additive K ≃ K)]
    exact AddSubgroup.card_addSubgroup_dvd_card _
  by_contra h0
  have h1dvd : q ∣ q ^ AddCommGroup.ulmInvariant (Additive K) q k := by
    simpa [pow_one] using pow_dvd_pow q (Nat.pos_of_ne_zero h0)
  have hqp' := hq.dvd_of_dvd_pow (h1dvd.trans (hdvd1.trans hdvd2))
  exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp')

/-- **Passman's abelian rigidity theorem (Zassenhaus factor version)**:
two finite commutative $p$-groups with identical Zassenhaus factor cardinalities
$|\Gamma_w(G)/\Gamma_{w+1}(G)| = |\Gamma_w(H)/\Gamma_{w+1}(H)|$ are isomorphic. -/
theorem IsPGroup.nonempty_mulEquiv_of_restrictedLowerPCentralSeries_quotient_card_eq {p : ℕ}
    (hp : p.Prime) {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    [IsMulCommutative G] [IsMulCommutative H] (hG : IsPGroup p G) (hH : IsPGroup p H)
    (hcard : ∀ w : ℕ, 1 ≤ w →
      Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p G w) ⧸
        (Subgroup.restrictedLowerPCentralSeries p G (w + 1)).subgroupOf _) =
      Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p H w) ⧸
        (Subgroup.restrictedLowerPCentralSeries p H (w + 1)).subgroupOf _)) :
    Nonempty (G ≃* H) := by
  let instCG : CommGroup G :=
    { (inferInstance : Group G) with mul_comm := IsMulCommutative.is_comm.comm }
  let instCH : CommGroup H :=
    { (inferInstance : Group H) with mul_comm := IsMulCommutative.is_comm.comm }
  -- Step 1: Match `p^k`-multiple (agemo) subgroup cardinalities via the abelian Jennings formula.
  have hnsmul_eq : ∀ k : ℕ,
      Nat.card ↥(@AddCommGroup.nsmulSubgroup (Additive G)
        (@Additive.addCommGroup G instCG) (p ^ k)) =
        Nat.card ↥(@AddCommGroup.nsmulSubgroup (Additive H)
          (@Additive.addCommGroup H instCH) (p ^ k)) := fun k ↦ by
    rw [@natCard_nsmulSubgroup_eq_agemo G instCG p k, @natCard_nsmulSubgroup_eq_agemo H instCH p k]
    exact natCard_agemo_eq_of_restrictedLowerPCentralSeries_quotient_card_eq hp hG hH hcard k
  -- Step 2: Deduce equality of Ulm subgroups and `p`-primary Ulm--Kaplansky invariants.
  have hulm_sub_eq : ∀ k : ℕ,
      Nat.card ↥(@AddCommGroup.ulmSubgroup (Additive G) (@Additive.addCommGroup G instCG) p k) =
        Nat.card ↥(@AddCommGroup.ulmSubgroup (Additive H) (@Additive.addCommGroup H instCH) p k) :=
    fun k ↦ by
      have hG1 := @natCard_nsmulSubgroup_mul_ulmSubgroup G instCG _ p k
      have hH1 := @natCard_nsmulSubgroup_mul_ulmSubgroup H instCH _ p k
      rw [hnsmul_eq (k + 1), hnsmul_eq k] at hG1
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hG1.trans hH1.symm)
  have hulm_inv_p : ∀ k : ℕ,
      @AddCommGroup.ulmInvariant (Additive G) (@Additive.addCommGroup G instCG) p k =
        @AddCommGroup.ulmInvariant (Additive H) (@Additive.addCommGroup H instCH) p k := fun k ↦ by
    have h1 := @card_ulmSubgroup_eq_pow_mul G instCG _ p hp k
    have h2 := @card_ulmSubgroup_eq_pow_mul H instCH _ p hp k
    rw [hulm_sub_eq k, hulm_sub_eq (k + 1)] at h1
    exact Nat.pow_right_injective hp.two_le
      (Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.symm.trans h2))
  -- Step 3: Apply Ulm's classification across all primes and convert `AddEquiv` to `MulEquiv`.
  have hadd : Nonempty (@AddEquiv (Additive G) (Additive H) _ _) :=
    (@AddCommGroup.nonempty_addEquiv_iff_forall_prime_ulmInvariant_eq (Additive G) (Additive H)
      (@Additive.addCommGroup G instCG) (@Additive.addCommGroup H instCH) _ _).mpr fun q k hq ↦ by
        by_cases hqp : q = p
        · subst hqp; exact hulm_inv_p k
        · rw [@ulmInvariant_eq_zero_of_ne G instCG _ p q hp hq hqp hG k,
            @ulmInvariant_eq_zero_of_ne H instCH _ p q hp hq hqp hH k]
  obtain ⟨e⟩ := hadd
  exact ⟨{ toFun := fun g ↦ Additive.toMul (e (Additive.ofMul g))
           invFun := fun h ↦ Additive.toMul (e.symm (Additive.ofMul h))
           left_inv := fun g ↦ by simp
           right_inv := fun h ↦ by simp
           map_mul' := fun g₁ g₂ ↦ by simp }⟩

/-- **Passman's abelian rigidity theorem**: two finite commutative $p$-groups whose modular
group algebras over a field $F$ of characteristic $p$ are $F$-algebra isomorphic are isomorphic
as groups. -/
theorem IsPGroup.nonempty_mulEquiv_of_algEquiv_of_isMulCommutative (F : Type*) [Field F] {p : ℕ}
    [CharP F p] [Fact p.Prime] {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    [IsMulCommutative G] [IsMulCommutative H] (hG : IsPGroup p G) (hH : IsPGroup p H)
    (e : MonoidAlgebra F G ≃ₐ[F] MonoidAlgebra F H) : Nonempty (G ≃* H) :=
  nonempty_mulEquiv_of_restrictedLowerPCentralSeries_quotient_card_eq Fact.out hG hH
    (MonoidAlgebra.restrictedLowerPCentralSeries_quotient_card_eq_of_algEquiv hG hH e)

end AbelianRigidity

/-! ### 2. Modular separation witnesses on `ℤ/4ℤ` and `(ℤ/2ℤ)²` -/

namespace MonoidAlgebra

section ModularWitnesses

/-- Over $\mathbb{F}_2$, the second dimension subgroup $D_2(\mathbb{F}_2[C_4])$ is nontrivial. -/
theorem dimensionSubgroup_zmod_two_multiplicative_zmod_four_two_ne_bot :
    dimensionSubgroup (ZMod 2) (Multiplicative (ZMod 4)) 2 ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [dimensionSubgroup_eq_restrictedLowerPCentralSeries _ _
    isPGroup_two_multiplicative_zmod_four 2]
  exact Multiplicative.restrictedLowerPCentralSeries_two_zmod_four_ne_bot

private lemma pow_two_zmod_two_prod_eq_one (y : Multiplicative (ZMod 2 × ZMod 2)) :
    y ^ 2 = 1 := by
  revert y; decide

private lemma pow_four_zmod_four_eq_one (y : Multiplicative (ZMod 4)) :
    y ^ 2 ^ (1 + 1) = 1 := by
  revert y; decide

/-- Over $\mathbb{F}_2$, the second dimension subgroup $D_2(\mathbb{F}_2[V_4])$ is trivial. -/
theorem dimensionSubgroup_zmod_two_multiplicative_zmod_two_prod_two_eq_bot :
    dimensionSubgroup (ZMod 2) (Multiplicative (ZMod 2 × ZMod 2)) 2 = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [dimensionSubgroup_eq_restrictedLowerPCentralSeries _ _
      isPGroup_two_multiplicative_zmod_two_prod 2,
    show Subgroup.restrictedLowerPCentralSeries 2 (Multiplicative (ZMod 2 × ZMod 2)) 2 =
      (⊤ : Subgroup _).agemo 2 1 from
      Subgroup.restrictedLowerPCentralSeries_prime_pow_of_isMulCommutative Nat.prime_two _ 1]
  ext x; simp only [Subgroup.mem_bot, Subgroup.mem_top_agemo_iff_exists_pow, pow_one]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨1, by simp [hx]⟩⟩
  rw [← hy]; exact pow_two_zmod_two_prod_eq_one y

private lemma natCard_agemo_two_one_zmod_four :
    Nat.card ↥((⊤ : Subgroup (Multiplicative (ZMod 4))).agemo 2 1) = 2 := by
  have heq : (⊤ : Subgroup (Multiplicative (ZMod 4))).agemo 2 1 =
      frattini (Multiplicative (ZMod 4)) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcb : commutator (Multiplicative (ZMod 4)) = ⊥ := by
      change ⁅(⊤ : Subgroup (Multiplicative (ZMod 4))), ⊤⁆ = ⊥
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro a _ b _; exact (IsMulCommutative.is_comm.comm a b).symm
    rw [isPGroup_two_multiplicative_zmod_four.frattini_eq_top_agemo_sup_commutator, hcb, sup_bot_eq]
  rw [heq]; exact natCard_frattini_multiplicative_zmod_four

private lemma finrank_ker_pow_quotient_eq_coeff_zmod_two {G : Type*} [Group G]
    {M : ℕ} {P : Polynomial ℤ}
    (hM : (RingHom.ker (MonoidAlgebra.augmentation (ZMod 2) G)) ^ (M + 1) = ⊥)
    (hpoly : ∑ i ∈ Finset.range (M + 1), (Module.finrank (ZMod 2)
        (((RingHom.ker (MonoidAlgebra.augmentation (ZMod 2) G)) ^ i).restrictScalars
          (ZMod 2) ⧸ (((RingHom.ker (MonoidAlgebra.augmentation (ZMod 2) G)) ^
          (i + 1)).restrictScalars (ZMod 2)).submoduleOf _) : Polynomial ℤ) *
        Polynomial.X ^ i = P) :
    (∀ i, i < M + 1 → (Module.finrank (ZMod 2)
      (((RingHom.ker (MonoidAlgebra.augmentation (ZMod 2) G)) ^ i).restrictScalars
        (ZMod 2) ⧸ (((RingHom.ker (MonoidAlgebra.augmentation (ZMod 2) G)) ^
        (i + 1)).restrictScalars (ZMod 2)).submoduleOf _) : ℤ) = P.coeff i) ∧
    (∀ i, M + 1 ≤ i → Module.finrank (ZMod 2)
      (((RingHom.ker (MonoidAlgebra.augmentation (ZMod 2) G)) ^ i).restrictScalars
        (ZMod 2) ⧸ (((RingHom.ker (MonoidAlgebra.augmentation (ZMod 2) G)) ^
        (i + 1)).restrictScalars (ZMod 2)).submoduleOf _) = 0) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hc := congrArg (fun Q : Polynomial ℤ ↦ Q.coeff i) hpoly
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_natCast_mul,
      Polynomial.coeff_X_pow] at hc
    rw [Finset.sum_eq_single i] at hc
    · simpa using hc
    · intro j _ hj; simp [Ne.symm hj]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · have hbot : (RingHom.ker (MonoidAlgebra.augmentation (ZMod 2) G)) ^ i = ⊥ :=
      eq_bot_iff.mpr ((Ideal.pow_le_pow_right hi).trans (le_of_eq hM))
    have : Subsingleton (((RingHom.ker (MonoidAlgebra.augmentation (ZMod 2) G)) ^
        i).restrictScalars (ZMod 2) ⧸ (((RingHom.ker (MonoidAlgebra.augmentation
        (ZMod 2) G)) ^ (i + 1)).restrictScalars (ZMod 2)).submoduleOf _) :=
      ⟨fun a b ↦ Quotient.inductionOn₂ a b fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        have ha0 : a = 0 := by rw [← Ideal.mem_bot, ← hbot]; exact ha
        have hb0 : b = 0 := by rw [← Ideal.mem_bot, ← hbot]; exact hb
        subst ha0 hb0; rfl⟩
    exact Module.finrank_zero_of_subsingleton

/-- On $\mathbb{F}_2[C_4]$, the graded dimensions $\dim_{\mathbb{F}_2}(\Delta^i/\Delta^{i+1})$
are $(1, 1, 1, 1, 0, \dots)$. -/
theorem finrank_ker_augmentation_pow_quotient_zmod_four :
    let I := RingHom.ker (MonoidAlgebra.augmentation (ZMod 2) (Multiplicative (ZMod 4)))
    (∀ i < 4, Module.finrank (ZMod 2)
      ((I ^ i).restrictScalars (ZMod 2) ⧸
        ((I ^ (i + 1)).restrictScalars (ZMod 2)).submoduleOf
          ((I ^ i).restrictScalars (ZMod 2))) = 1) ∧
    (∀ i, 4 ≤ i → Module.finrank (ZMod 2)
      ((I ^ i).restrictScalars (ZMod 2) ⧸
        ((I ^ (i + 1)).restrictScalars (ZMod 2)).submoduleOf
          ((I ^ i).restrictScalars (ZMod 2))) = 0) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Step 1: Establish nilpotency of the augmentation ideal and Zassenhaus series truncation.
  obtain ⟨M0, hM0⟩ := augmentationIdeal_pow_eq_bot_of_isPGroup (ZMod 2)
    (Multiplicative (ZMod 4)) isPGroup_two_multiplicative_zmod_four
  let M := max M0 3
  have hM : (RingHom.ker (MonoidAlgebra.augmentation (ZMod 2)
      (Multiplicative (ZMod 4)))) ^ (M + 1) = ⊥ :=
    eq_bot_iff.mpr ((Ideal.pow_le_pow_right (by omega : M0 ≤ M + 1)).trans (le_of_eq hM0))
  have hN : Subgroup.restrictedLowerPCentralSeries 2 (Multiplicative (ZMod 4)) 3 = ⊥ := by
    rw [show (3 : ℕ) = 2 ^ 1 + 1 by rfl,
      Subgroup.restrictedLowerPCentralSeries_prime_pow_add_one_of_isMulCommutative
        Nat.prime_two _ 1]
    ext x; simp only [Subgroup.mem_bot, Subgroup.mem_top_agemo_iff_exists_pow]
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨1, by simp [hx]⟩⟩
    rw [← hy]; exact pow_four_zmod_four_eq_one y
  -- Step 2: Evaluate Jennings' Poincaré polynomial using factor orders 2 and 2.
  have hpoly := jennings_poincare_polynomial (ZMod 2) (Multiplicative (ZMod 4))
    isPGroup_two_multiplicative_zmod_four hM hN
  have hcard1 : Nat.card (↥(Subgroup.restrictedLowerPCentralSeries 2
      (Multiplicative (ZMod 4)) 1) ⧸ (Subgroup.restrictedLowerPCentralSeries 2
      (Multiplicative (ZMod 4)) 2).subgroupOf _) = 2 := by
    rw [Subgroup.restrictedLowerPCentralSeries_one,
      show Subgroup.restrictedLowerPCentralSeries 2 (Multiplicative (ZMod 4)) 2 =
        (⊤ : Subgroup _).agemo 2 1 from
        Subgroup.restrictedLowerPCentralSeries_prime_pow_of_isMulCommutative Nat.prime_two _ 1]
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (((⊤ : Subgroup (Multiplicative (ZMod 4))).agemo 2 1).subgroupOf ⊤)
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_top).toEquiv, Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      natCard_agemo_two_one_zmod_four] at hm
    omega
  have hcard2 : Nat.card (↥(Subgroup.restrictedLowerPCentralSeries 2
      (Multiplicative (ZMod 4)) 2) ⧸ (Subgroup.restrictedLowerPCentralSeries 2
      (Multiplicative (ZMod 4)) 3).subgroupOf _) = 2 := by
    rw [show Subgroup.restrictedLowerPCentralSeries 2 (Multiplicative (ZMod 4)) 2 =
        (⊤ : Subgroup _).agemo 2 1 from
        Subgroup.restrictedLowerPCentralSeries_prime_pow_of_isMulCommutative Nat.prime_two _ 1,
      hN]
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup
      ((⊥ : Subgroup (Multiplicative (ZMod 4))).subgroupOf ((⊤ : Subgroup _).agemo 2 1))
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe bot_le).toEquiv, Subgroup.card_bot,
      mul_one, natCard_agemo_two_one_zmod_four] at hm; exact hm.symm
  have hrhs : (∏ w ∈ Finset.Ico 1 3,
      (∑ j ∈ Finset.range 2, (Polynomial.X : Polynomial ℤ) ^ (j * w)) ^
        Nat.log 2 (Nat.card (↥(Subgroup.restrictedLowerPCentralSeries 2
          (Multiplicative (ZMod 4)) w) ⧸ (Subgroup.restrictedLowerPCentralSeries 2
          (Multiplicative (ZMod 4)) (w + 1)).subgroupOf _))) =
      1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    have hlog2 : Nat.log 2 2 = 1 := by decide
    rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.prod_pair (by decide), hcard1, hcard2,
      hlog2]
    simp only [pow_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      zero_mul, one_mul, pow_zero]; ring
  rw [hrhs] at hpoly
  -- Step 3: Read off the graded finranks from the polynomial coefficients.
  obtain ⟨hcoeff_eq, hzero_eq⟩ := finrank_ker_pow_quotient_eq_coeff_zmod_two hM hpoly
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hc := hcoeff_eq i (by omega); simp only [Polynomial.coeff_add, Polynomial.coeff_one,
      Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc; interval_cases i <;>
      norm_num at hc <;> omega
  · by_cases hiM : i < M + 1
    · have hc := hcoeff_eq i hiM; simp only [Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc; split_ifs at hc <;> omega
    · exact hzero_eq i (Nat.le_of_not_lt hiM)

/-- On $\mathbb{F}_2[V_4]$, the graded dimensions $\dim_{\mathbb{F}_2}(\Delta^i/\Delta^{i+1})$
are $(1, 2, 1, 0, \dots)$. -/
theorem finrank_ker_augmentation_pow_quotient_zmod_two_prod :
    let I := RingHom.ker
      (MonoidAlgebra.augmentation (ZMod 2) (Multiplicative (ZMod 2 × ZMod 2)))
    let q : ℕ → ℕ := fun i ↦ Module.finrank (ZMod 2)
      ((I ^ i).restrictScalars (ZMod 2) ⧸
        ((I ^ (i + 1)).restrictScalars (ZMod 2)).submoduleOf
          ((I ^ i).restrictScalars (ZMod 2)))
    q 0 = 1 ∧ q 1 = 2 ∧ q 2 = 1 ∧ ∀ i, 3 ≤ i → q i = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Step 1: Establish nilpotency of the augmentation ideal and Zassenhaus series truncation.
  obtain ⟨M0, hM0⟩ := augmentationIdeal_pow_eq_bot_of_isPGroup (ZMod 2)
    (Multiplicative (ZMod 2 × ZMod 2)) isPGroup_two_multiplicative_zmod_two_prod
  let M := max M0 2
  have hM : (RingHom.ker (MonoidAlgebra.augmentation (ZMod 2)
      (Multiplicative (ZMod 2 × ZMod 2)))) ^ (M + 1) = ⊥ :=
    eq_bot_iff.mpr ((Ideal.pow_le_pow_right (by omega : M0 ≤ M + 1)).trans (le_of_eq hM0))
  have hN : Subgroup.restrictedLowerPCentralSeries 2 (Multiplicative (ZMod 2 × ZMod 2)) 2 = ⊥ := by
    rw [← dimensionSubgroup_eq_restrictedLowerPCentralSeries (ZMod 2) _
      isPGroup_two_multiplicative_zmod_two_prod 2]
    exact dimensionSubgroup_zmod_two_multiplicative_zmod_two_prod_two_eq_bot
  -- Step 2: Evaluate Jennings' Poincaré polynomial using factor order 4.
  have hpoly := jennings_poincare_polynomial (ZMod 2) (Multiplicative (ZMod 2 × ZMod 2))
    isPGroup_two_multiplicative_zmod_two_prod hM hN
  have hcard1 : Nat.card (↥(Subgroup.restrictedLowerPCentralSeries 2
      (Multiplicative (ZMod 2 × ZMod 2)) 1) ⧸ (Subgroup.restrictedLowerPCentralSeries 2
      (Multiplicative (ZMod 2 × ZMod 2)) 2).subgroupOf _) = 4 := by
    rw [Subgroup.restrictedLowerPCentralSeries_one, hN]
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup
      ((⊥ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))).subgroupOf ⊤)
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe bot_le).toEquiv, Subgroup.card_bot,
      mul_one, Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_prod,
      Nat.card_zmod] at hm; omega
  have hrhs : (∏ w ∈ Finset.Ico 1 2,
      (∑ j ∈ Finset.range 2, (Polynomial.X : Polynomial ℤ) ^ (j * w)) ^
        Nat.log 2 (Nat.card (↥(Subgroup.restrictedLowerPCentralSeries 2
          (Multiplicative (ZMod 2 × ZMod 2)) w) ⧸ (Subgroup.restrictedLowerPCentralSeries 2
          (Multiplicative (ZMod 2 × ZMod 2)) (w + 1)).subgroupOf _))) =
      1 + 2 * Polynomial.X + Polynomial.X ^ 2 := by
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton, hcard1,
      show (4 : ℕ) = 2 ^ 2 by rfl, Nat.log_pow (by decide : 1 < 2)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      zero_mul, one_mul, pow_zero, pow_one]; ring
  rw [hrhs] at hpoly
  -- Step 3: Read off the graded finranks from the polynomial coefficients.
  obtain ⟨hcoeff_eq, hzero_eq⟩ := finrank_ker_pow_quotient_eq_coeff_zmod_two hM hpoly
  have hpt : ∀ k < 3, (Module.finrank (ZMod 2)
      (((RingHom.ker (MonoidAlgebra.augmentation (ZMod 2)
        (Multiplicative (ZMod 2 × ZMod 2)))) ^ k).restrictScalars (ZMod 2) ⧸
        (((RingHom.ker (MonoidAlgebra.augmentation (ZMod 2)
          (Multiplicative (ZMod 2 × ZMod 2)))) ^ (k + 1)).restrictScalars
          (ZMod 2)).submoduleOf _) : ℤ) =
      (1 + 2 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ).coeff k := fun k hk ↦
    hcoeff_eq k (by omega)
  have hsmall : ∀ k (hk : k < 3) (c : ℕ),
      (1 + 2 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ).coeff k = (c : ℤ) →
      Module.finrank (ZMod 2)
        (((RingHom.ker (MonoidAlgebra.augmentation (ZMod 2)
          (Multiplicative (ZMod 2 × ZMod 2)))) ^ k).restrictScalars (ZMod 2) ⧸
          (((RingHom.ker (MonoidAlgebra.augmentation (ZMod 2)
            (Multiplicative (ZMod 2 × ZMod 2)))) ^ (k + 1)).restrictScalars
            (ZMod 2)).submoduleOf _) = c := fun k hk c hc ↦
    Int.ofNat.inj ((hpt k hk).trans hc)
  have hc0 : (1 + 2 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ).coeff 0 = (1 : ℕ) := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]; norm_num
  have hc1 : (1 + 2 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ).coeff 1 = (2 : ℕ) := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]; norm_num
  have hc2 : (1 + 2 * Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ).coeff 2 = (1 : ℕ) := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]; norm_num
  refine ⟨hsmall 0 (by decide) 1 hc0, hsmall 1 (by decide) 2 hc1,
    hsmall 2 (by decide) 1 hc2, fun i hi ↦ ?_⟩
  · by_cases hiM : i < M + 1
    · have hc := hcoeff_eq i hiM
      simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc; dsimp only; split_ifs at hc <;> omega
    · exact hzero_eq i (Nat.le_of_not_lt hiM)

/-- Modular separation witness: $\mathbb{F}_2[C_4] \not\cong \mathbb{F}_2[V_4]$. -/
theorem isEmpty_algEquiv_zmod_two_zmod_four_zmod_two_prod :
    IsEmpty (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 4)) ≃ₐ[ZMod 2]
      MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2 × ZMod 2))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; refine ⟨fun e ↦ ?_⟩
  obtain ⟨m⟩ := IsPGroup.nonempty_mulEquiv_of_algEquiv_of_isMulCommutative (ZMod 2)
    isPGroup_two_multiplicative_zmod_four isPGroup_two_multiplicative_zmod_two_prod e
  exact AddCommGroup.isEmpty_addEquiv_zmod_four_prod_zmod_two.false
    { toFun := fun x ↦ (m (Multiplicative.ofAdd x)).toAdd
      invFun := fun y ↦ (m.symm (Multiplicative.ofAdd y)).toAdd
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_add' := fun x₁ x₂ ↦ by
        change (m (Multiplicative.ofAdd x₁ * Multiplicative.ofAdd x₂)).toAdd = _
        rw [m.map_mul]; rfl }

end ModularWitnesses

end MonoidAlgebra

end
