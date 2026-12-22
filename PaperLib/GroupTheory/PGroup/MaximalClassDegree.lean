module

public import PaperLib.GroupTheory.PGroup.MaximalClass
public import PaperLib.GroupTheory.PGroup.MaximalClassBlackburn
public import PaperLib.GroupTheory.PGroup.TwoStepCentralizer
import Mathlib.GroupTheory.IndexNormal
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Nilpotent.LowerCentralSeries
import PaperLib.GroupTheory.PGroup.MaximalClassTwo
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.Commutator.GradedLie

/-!
# Maximal-Class Filtration, Normal Subgroups, and Degree of Commutativity

This module develops the Blackburn and Leedham-Green--McKay structural theory of finite
$p$-groups of maximal nilpotency class:

1. **The Blackburn / Leedham-Green--McKay series** `Group.maximalClassSeries G`:
   $G_0 = G$, $G_1 = P_1(G)$ (the first two-step centralizer), and $G_{k+2} = \gamma_{k+1}(G)$
   for $k \ge 0$ (in `0`-indexed `lowerCentralSeries`, so $G_2 = [G, G]$).
2. **Normal subgroup classification**: every normal subgroup $N \trianglelefteq G$ of a
   maximal-class $p$-group satisfies either $N = G_i$ for some $2 \le i \le n$ (when
   $N \le [G, G]$) or $[G, G] \le N$ (when $N \not\le [G, G]$, and indeed whenever
   $N \not\le G_3$).
3. **Degree of commutativity** `IsMaximalClassPGroup.degreeOfCommutativity`: the largest
   $l \in \mathbb{N}$ such that $[G_i, G_j] \le G_{i+j+l}$ for all $i, j \ge 1$ when $G_1$ is
   noncommutative, and $n - 3$ when $G_1$ is commutative (Leedham-Green--McKay, Definition 3.2.1).
4. **Non-exceptionality criterion** (Leedham-Green--McKay, Corollary 3.2.7): for $n \ge 4$,
   $l(G) > 0$ if and only if $G$ is not exceptional.
5. **Positivity for $p = 2$, $n = 4$, and odd $n \ge 5$** (Blackburn; Leedham-Green--McKay,
   Theorem 3.2.11): for every prime $p$ and maximal-class $p$-group $G$ of order $p^n$,
   $G_1$ is commutative whenever $p = 2$ ($n \ge 4$) or $n = 4$, and $l(G) > 0$ (equivalently
   $G$ is non-exceptional) whenever $n \ge 5$ is odd.
6. **Concrete non-vacuity and sharpness witnesses**: dihedral $2$-groups $D_{2^m}$ ($m \ge 3$),
   the maximal-class $5$-group `Group.UnipotentShiftFiveThree` of order $5^4$, the Heisenberg
   group of order $p^3$ ($n = 3$ sharpness), and an exceptional $5$-group of order $5^6$
   ($n$ odd sharpness).

All results are proved under standard Lean axioms.

## References

* Jingjing Duan, Lijian An, *On quadratic conjecture*, arXiv:2309.10474 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped commutatorElement

/-! ### Private Algebraic Helpers -/

private lemma eq_sup_zpowers_of_prime_index {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) {K H : Subgroup G} (hKH : K ≤ H) {x : G} (hx : x ∈ H) (hx_not : x ∉ K)
    (hcard : Nat.card H = p * Nat.card K) :
    H = K ⊔ Subgroup.zpowers x := by
  have hle : K ⊔ Subgroup.zpowers x ≤ H := sup_le hKH (Subgroup.zpowers_le.mpr hx)
  have hK_lt : K < K ⊔ Subgroup.zpowers x :=
    lt_of_le_of_ne le_sup_left fun heq ↦
      hx_not (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x))
  have hK_pos : 0 < Nat.card K := Nat.card_pos
  have hK_lt_card : Nat.card K < Nat.card ↥(K ⊔ Subgroup.zpowers x) := by
    refine lt_of_le_of_ne (Subgroup.card_le_of_le le_sup_left) fun heq ↦ ?_
    exact hK_lt.ne (Subgroup.eq_of_le_of_card_ge le_sup_left heq.ge)
  have hdvd1 : Nat.card K ∣ Nat.card ↥(K ⊔ Subgroup.zpowers x) :=
    Subgroup.card_dvd_of_le le_sup_left
  have hdvd2 : Nat.card ↥(K ⊔ Subgroup.zpowers x) ∣ Nat.card H :=
    Subgroup.card_dvd_of_le hle
  obtain ⟨m, hm⟩ := hdvd1
  rw [hm, hcard] at hdvd2
  have hm_dvd : m ∣ p := (mul_dvd_mul_iff_left hK_pos.ne').mp (by simpa [mul_comm] using hdvd2)
  rcases hp.eq_one_or_self_of_dvd m hm_dvd with rfl | rfl
  · rw [mul_one] at hm; exact absurd hm.symm hK_lt_card.ne
  · refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
    rw [hcard, hm, mul_comm]

private lemma commutator_self_eq_commutator_of_sup_zpowers {G : Type*} [Group G]
    {K H : Subgroup G} [H.Normal] [K.Normal] (hKH : K ≤ H) {x : G}
    (hH : H = K ⊔ Subgroup.zpowers x) :
    ⁅H, H⁆ = ⁅H, K⁆ := by
  refine le_antisymm ?_ (Subgroup.commutator_mono le_rfl hKH)
  set N : Subgroup G := ⁅H, K⁆
  have hN : N.Normal := inferInstance
  let φ : G →* G ⧸ N := QuotientGroup.mk' N
  have hcomm_K : ∀ a ∈ H, ∀ k ∈ K, Commute (φ a) (φ k) := by
    intro a ha k hk
    have hmem : ⁅a, k⁆ ∈ N := Subgroup.commutator_mem_commutator ha hk
    have h1 : φ ⁅a, k⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    rw [map_commutatorElement] at h1
    exact commutatorElement_eq_one_iff_commute.mp h1
  have hcent_x : H ≤ (Subgroup.centralizer ({φ x} : Set (G ⧸ N))).comap φ := by
    rw [hH]
    refine sup_le ?_ ?_
    · intro k hk
      simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
        forall_eq]
      exact (hcomm_K x (hH ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x)) k hk).eq
    · rw [Subgroup.zpowers_le]
      simp [Subgroup.mem_centralizer_iff]
  have hcomm_H : ∀ a ∈ H, ∀ b ∈ H, Commute (φ a) (φ b) := by
    intro a ha
    have hcent_a : H ≤ (Subgroup.centralizer ({φ a} : Set (G ⧸ N))).comap φ := by
      rw [hH]
      refine sup_le ?_ ?_
      · intro k hk
        simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
          forall_eq]
        exact (hcomm_K a ha k hk).eq
      · rw [Subgroup.zpowers_le]
        simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
          forall_eq]
        have hax := hcent_x ha
        simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
          forall_eq] at hax
        exact hax.symm
    intro b hb
    have hab := hcent_a hb
    simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
      forall_eq] at hab
    exact hab
  rw [Subgroup.commutator_le]
  intro a ha b hb
  refine (QuotientGroup.eq_one_iff ⁅a, b⁆).mp ?_
  change φ ⁅a, b⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact hcomm_H a ha b hb

private lemma commutator_eq_bot_iff_isMulCommutative {G : Type*} [Group G] (H : Subgroup G) :
    ⁅H, H⁆ = ⊥ ↔ IsMulCommutative ↥H := by
  constructor
  · intro hbot
    refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
    have hmem : ⁅(a : G), (b : G)⁆ ∈ (⊥ : Subgroup G) :=
      hbot ▸ Subgroup.commutator_mem_commutator a.property b.property
    exact commutatorElement_eq_one_iff_commute.mp (Subgroup.mem_bot.mp hmem)
  · intro hcomm
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro a ha b hb
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
    exact congrArg Subtype.val (hcomm.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)

private lemma commutator_le_bot_of_le_center {G : Type*} [Group G] (H K : Subgroup G)
    (hK : K ≤ Subgroup.center G) :
    ⁅H, K⁆ = ⊥ := by
  rw [eq_bot_iff, Subgroup.commutator_le]
  intro a _ b hb
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
  exact Subgroup.mem_center_iff.mp (hK hb) a

private lemma isMulCommutative_of_closure_pair_commute {G : Type*} [Group G] {a b : G}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (hab : Commute a b) :
    IsMulCommutative G := by
  have ha_cent : a ∈ Subgroup.center G := by
    have hle : Subgroup.closure ({a, b} : Set G) ≤ Subgroup.centralizer ({a} : Set G) := by
      rw [Subgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · simp [Subgroup.mem_centralizer_iff]
      · simp [Subgroup.mem_centralizer_iff, hab.eq]
    rw [Subgroup.mem_center_iff]
    intro g
    have hg := hle (hgen.symm ▸ Subgroup.mem_top g)
    simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] at hg
    exact hg.symm
  have hb_cent : b ∈ Subgroup.center G := by
    have hle : Subgroup.closure ({a, b} : Set G) ≤ Subgroup.centralizer ({b} : Set G) := by
      rw [Subgroup.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · simp [Subgroup.mem_centralizer_iff, hab.symm.eq]
      · simp [Subgroup.mem_centralizer_iff]
    rw [Subgroup.mem_center_iff]
    intro g
    have hg := hle (hgen.symm ▸ Subgroup.mem_top g)
    simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] at hg
    exact hg.symm
  have hcent_top : Subgroup.center G = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ha_cent
    · exact hb_cent
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  exact Subgroup.mem_center_iff.mp (hcent_top.symm ▸ Subgroup.mem_top y) x

private lemma map_lowerCentralSeries_top_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) :
    ∀ k : ℕ, ((⊤ : Subgroup G).lowerCentralSeries k).map f =
      (⊤ : Subgroup H).lowerCentralSeries k
  | 0 => by
    rw [Subgroup.lowerCentralSeries_zero, Subgroup.lowerCentralSeries_zero, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr hf]
  | k + 1 => by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
      Subgroup.map_commutator, map_lowerCentralSeries_top_of_surjective f hf k,
      Subgroup.map_top, MonoidHom.range_eq_top.mpr hf]

private lemma eq_lowerCentralSeries_of_normal_le_commutator_aux {p : ℕ} [Fact p.Prime] :
    ∀ (n : ℕ) {G : Type*} [Group G],
      IsMaximalClassPGroup p G → Nat.card G = p ^ n →
      ∀ (N : Subgroup G) [N.Normal], N ≤ commutator G →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ N = (⊤ : Subgroup G).lowerCentralSeries k := by
  intro n
  induction n with
  | zero =>
    intro G _ hG hcard
    have := hG.three_le_of_natCard_eq_pow hcard
    omega
  | succ m ih =>
    intro G _ hG hcard N hN_norm hN_le
    have hp : p.Prime := Fact.out
    have : Finite G := hG.finite
    have : Group.IsNilpotent G := hG.isNilpotent
    have h3 : 3 ≤ m + 1 := hG.three_le_of_natCard_eq_pow hcard
    by_cases hm3 : m + 1 = 3
    · have hcardC : Nat.card ↥(commutator G) = p := by
        rw [hG.natCard_commutator hcard, hm3]; simp
      have hdvd : Nat.card ↥N ∣ p := hcardC ▸ Subgroup.card_dvd_of_le hN_le
      rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
      · refine ⟨2, by decide, by omega, ?_⟩
        have hbot : N = ⊥ := Subgroup.eq_bot_of_card_eq N h1
        have hcl : Group.nilpotencyClass G = 2 := by
          rw [hG.nilpotencyClass_eq_of_natCard_eq_pow hcard, hm3]
        have hL2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ :=
          Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hcl.le
        rw [hbot, hL2]
      · refine ⟨1, le_rfl, by omega, ?_⟩
        rw [Subgroup.top_lowerCentralSeries_one]
        exact Subgroup.eq_of_le_of_card_ge hN_le (by rw [hcardC, hp_eq])
    · have h4 : 4 ≤ m + 1 := by omega
      by_cases hN_bot : N = ⊥
      · refine ⟨m, by omega, by omega, ?_⟩
        have hcl : Group.nilpotencyClass G = m := by
          rw [hG.nilpotencyClass_eq_of_natCard_eq_pow hcard]; omega
        rw [hN_bot, Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hcl.le]
      · obtain ⟨Z₀, hZ₀_le, _, hZ₀_card⟩ :=
          IsPGroup.exists_le_inf_center_card_eq_prime hG.isPGroup hN_bot
        have hZ₀_le_Z : Z₀ ≤ Subgroup.center G := hZ₀_le.trans inf_le_right
        have hZ₀_eq_Z : Z₀ = Subgroup.center G :=
          Subgroup.eq_of_le_of_card_ge hZ₀_le_Z (by rw [hG.natCard_center, hZ₀_card])
        have hZ_le_N : Subgroup.center G ≤ N := hZ₀_eq_Z ▸ hZ₀_le.trans inf_le_left
        let Z := Subgroup.center G
        let π := QuotientGroup.mk' Z
        have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective Z
        have hQ : IsMaximalClassPGroup p (G ⧸ Z) := hG.quotient_center hcard h4
        have hQ_card : Nat.card (G ⧸ Z) = p ^ m := by
          simpa using hG.natCard_quotient_center hcard
        have hNmap_norm : (N.map π).Normal := hN_norm.map π hπ_surj
        have hNmap_le : N.map π ≤ commutator (G ⧸ Z) := by
          rw [← Subgroup.top_lowerCentralSeries_one,
            ← map_lowerCentralSeries_top_of_surjective π hπ_surj 1,
            Subgroup.top_lowerCentralSeries_one]
          exact Subgroup.map_mono hN_le
        obtain ⟨k, hk1, hkm, hNmap_eq⟩ := ih hQ hQ_card (N.map π) hNmap_le
        refine ⟨k, hk1, by omega, ?_⟩
        have hcomap_N : (N.map π).comap π = N := by
          rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hZ_le_N]
        have hZ_le_Lk : Z ≤ (⊤ : Subgroup G).lowerCentralSeries k := by
          have hZ_eq : Z = (⊤ : Subgroup G).lowerCentralSeries (m - 1) := by
            have := hG.upperCentralSeries_eq_lowerCentralSeries hcard (j := 1) (by omega)
            rw [Subgroup.upperCentralSeries_one] at this
            simpa [Z] using this
          rw [hZ_eq]
          exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega)
        have hcomap_L :
            ((⊤ : Subgroup (G ⧸ Z)).lowerCentralSeries k).comap π =
              (⊤ : Subgroup G).lowerCentralSeries k := by
          rw [← map_lowerCentralSeries_top_of_surjective π hπ_surj k, Subgroup.comap_map_eq,
            QuotientGroup.ker_mk', sup_eq_left.mpr hZ_le_Lk]
        rw [← hcomap_N, hNmap_eq, hcomap_L]

/-! ### 1. The Blackburn / Leedham-Green--McKay Series -/

namespace Group

/-- The standard Blackburn / Leedham-Green--McKay series $G_0 \ge G_1 \ge G_2 \ge \dots$ of a
group $G$: $G_0 = G$, $G_1 = P_1(G)$ is the first two-step centralizer, and
$G_{k+2} = \gamma_{k+1}(G)$ for all $k \ge 0$ (in `0`-indexed `lowerCentralSeries`, so
$G_2 = [G, G]$). -/
def maximalClassSeries (G : Type*) [Group G] : ℕ → Subgroup G
  | 0 => ⊤
  | 1 => firstTwoStepCentralizer G
  | k + 2 => (⊤ : Subgroup G).lowerCentralSeries (k + 1)

/-- Definitional unfolding of `Group.maximalClassSeries`. -/
theorem maximalClassSeries_def (G : Type*) [Group G] (i : ℕ) :
    maximalClassSeries G i =
      match i with
      | 0 => ⊤
      | 1 => firstTwoStepCentralizer G
      | k + 2 => (⊤ : Subgroup G).lowerCentralSeries (k + 1) := by
  cases i with
  | zero => rfl
  | succ i => cases i <;> rfl

/-- The zeroth term of `Group.maximalClassSeries` is $\top$. -/
@[simp]
theorem maximalClassSeries_zero (G : Type*) [Group G] :
    maximalClassSeries G 0 = ⊤ := by
  rfl

/-- The first term of `Group.maximalClassSeries` is `Group.firstTwoStepCentralizer G`. -/
@[simp]
theorem maximalClassSeries_one (G : Type*) [Group G] :
    maximalClassSeries G 1 = firstTwoStepCentralizer G := by
  rfl

/-- For every $k \in \mathbb{N}$, the $(k + 2)$-nd term of `Group.maximalClassSeries` is the
$(k + 1)$-st term of the `0`-indexed lower central series. -/
@[simp]
theorem maximalClassSeries_add_two (G : Type*) [Group G] (k : ℕ) :
    maximalClassSeries G (k + 2) = (⊤ : Subgroup G).lowerCentralSeries (k + 1) := by
  rfl

/-- The second term of `Group.maximalClassSeries` is the derived subgroup $[G, G]$. -/
theorem maximalClassSeries_two (G : Type*) [Group G] :
    maximalClassSeries G 2 = commutator G :=
  Subgroup.top_lowerCentralSeries_one

/-- Every term of `Group.maximalClassSeries G` is a normal subgroup of $G$. -/
instance maximalClassSeries_normal (G : Type*) [Group G] (i : ℕ) :
    (maximalClassSeries G i).Normal := by
  cases i with
  | zero => rw [maximalClassSeries_zero]; infer_instance
  | succ i =>
    cases i with
    | zero => rw [maximalClassSeries_one]; infer_instance
    | succ k => rw [maximalClassSeries_add_two]; infer_instance

/-- The Blackburn / Leedham-Green--McKay series `Group.maximalClassSeries G` is antitone. -/
theorem maximalClassSeries_antitone (G : Type*) [Group G] :
    Antitone (maximalClassSeries G) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  cases i with
  | zero => simp
  | succ i =>
    cases i with
    | zero =>
      rw [maximalClassSeries_one, maximalClassSeries_two]
      exact commutator_le_firstTwoStepCentralizer G
    | succ k =>
      exact (⊤ : Subgroup G).lowerCentralSeries_antitone (Nat.le_succ _)

/-- For all $i, j \ge 1$ in any group $G$, $[G_i, G_j] \le G_{i + j}$. -/
theorem commutator_maximalClassSeries_le_add (G : Type*) [Group G] {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ⁅maximalClassSeries G i, maximalClassSeries G j⁆ ≤ maximalClassSeries G (i + j) := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · rcases eq_or_lt_of_le hj with rfl | hj2
    · rw [maximalClassSeries_two]
      exact Subgroup.commutator_mono le_top le_top
    · obtain ⟨b, rfl⟩ : ∃ b, j = b + 2 := ⟨j - 2, by omega⟩
      rw [show 1 + (b + 2) = (b + 1) + 2 by omega, maximalClassSeries_add_two,
        maximalClassSeries_add_two, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
      exact Subgroup.commutator_mono le_rfl le_top
  · obtain ⟨a, rfl⟩ : ∃ a, i = a + 2 := ⟨i - 2, by omega⟩
    rcases eq_or_lt_of_le hj with rfl | hj2
    · rw [show a + 2 + 1 = (a + 1) + 2 by omega, maximalClassSeries_add_two,
        maximalClassSeries_add_two, Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mono le_rfl le_top
    · obtain ⟨b, rfl⟩ : ∃ b, j = b + 2 := ⟨j - 2, by omega⟩
      rw [show a + 2 + (b + 2) = (a + b + 2) + 2 by omega, maximalClassSeries_add_two,
        maximalClassSeries_add_two, maximalClassSeries_add_two]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        Subgroup.commutator_lowerCentralSeries_le (⊤ : Subgroup G) (a + 1) (b + 1)

end Group

namespace IsMaximalClassPGroup

section

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- In a maximal-class $p$-group of order $p^n$, $G_i = \bot$ for all $i \ge n$. -/
theorem maximalClassSeries_eq_bot_of_ge (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) {i : ℕ} (hi : n ≤ i) :
    Group.maximalClassSeries G i = ⊥ := by
  have : Group.IsNilpotent G := hG.isNilpotent
  have h3 : 3 ≤ n := hG.three_le_of_natCard_eq_pow hcard
  have hcl : Group.nilpotencyClass G = n - 1 := hG.nilpotencyClass_eq_of_natCard_eq_pow hcard
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  rw [Group.maximalClassSeries_add_two]
  exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)

/-- In a maximal-class $p$-group of order $p^n$, $G_{n - j} = Z_j(G)$ for all $0 \le j \le n - 2$.
-/
theorem maximalClassSeries_sub_eq_upperCentralSeries (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) {j : ℕ} (hj : j ≤ n - 2) :
    Group.maximalClassSeries G (n - j) = Subgroup.upperCentralSeries G j := by
  have h3 : 3 ≤ n := hG.three_le_of_natCard_eq_pow hcard
  rw [show n - j = (n - 2 - j) + 2 by omega, Group.maximalClassSeries_add_two,
    show n - 2 - j + 1 = n - 1 - j by omega]
  exact (hG.upperCentralSeries_eq_lowerCentralSeries hcard hj).symm

/-- In a maximal-class $p$-group of order $p^n$, $G_{n - 1} = Z(G)$. -/
theorem maximalClassSeries_pred_eq_center (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) :
    Group.maximalClassSeries G (n - 1) = Subgroup.center G := by
  have h3 : 3 ≤ n := hG.three_le_of_natCard_eq_pow hcard
  rw [hG.maximalClassSeries_sub_eq_upperCentralSeries hcard (by omega : 1 ≤ n - 2),
    Subgroup.upperCentralSeries_one]

/-- In a maximal-class $p$-group of order $p^n$ ($n \ge 4$), $\lvert G_k \rvert = p^{n - k}$ for
all $0 \le k \le n$. -/
theorem natCard_maximalClassSeries (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) {k : ℕ} (hkn : k ≤ n) :
    Nat.card ↥(Group.maximalClassSeries G k) = p ^ (n - k) := by
  cases k with
  | zero =>
    rw [Group.maximalClassSeries_zero, Nat.sub_zero, Subgroup.card_top, hcard]
  | succ k =>
    cases k with
    | zero =>
      rw [Group.maximalClassSeries_one]
      exact hG.natCard_firstTwoStepCentralizer hcard hn
    | succ m =>
      rw [Group.maximalClassSeries_add_two]
      have := hG.natCard_lowerCentralSeries hcard (k := m + 1) (by omega) (by omega)
      rwa [show n - 1 - (m + 1) = n - (m + 2) by omega] at this

/-- In any maximal-class $p$-group $G$, $[G_i, G] = G_{i + 1}$ for every $i \ge 1$. -/
theorem commutator_maximalClassSeries_top (hG : IsMaximalClassPGroup p G) {i : ℕ} (hi : 1 ≤ i) :
    ⁅Group.maximalClassSeries G i, (⊤ : Subgroup G)⁆ = Group.maximalClassSeries G (i + 1) := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · obtain ⟨n, hn3, hcard, hcl⟩ := isMaximalClassPGroup_iff.mp hG
    have hp : p.Prime := Fact.out
    have : Finite G := hG.finite
    have : Group.IsNilpotent G := hG.isNilpotent
    rw [Group.maximalClassSeries_one, show (1 : ℕ) + 1 = 2 by rfl, Group.maximalClassSeries_two]
    by_cases hn4 : 4 ≤ n
    · have hne : Group.firstTwoStepCentralizer G ≠ ⊤ := hG.firstTwoStepCentralizer_ne_top hcard hn4
      have hne' : ¬ (⊤ : Subgroup G) ≤ Group.firstTwoStepCentralizer G := fun h ↦
        hne (top_unique h)
      obtain ⟨s, -, hs_not⟩ := not_le_iff_exists_mem_notMem.mp hne'
      have htop : (⊤ : Subgroup G) = Group.firstTwoStepCentralizer G ⊔ Subgroup.zpowers s := by
        refine eq_sup_zpowers_of_prime_index hp le_top (Subgroup.mem_top s) hs_not ?_
        rw [Subgroup.card_top, hcard, hG.natCard_firstTwoStepCentralizer hcard hn4, ← pow_succ',
          Nat.sub_add_cancel (by omega)]
      rw [Subgroup.commutator_comm,
        ← commutator_self_eq_commutator_of_sup_zpowers le_top htop]
      rfl
    · have hL2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ :=
        Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega)
      have hP1 : Group.firstTwoStepCentralizer G = ⊤ := by
        rw [eq_top_iff, Group.le_firstTwoStepCentralizer_iff, Subgroup.commutator_comm,
          ← Subgroup.lowerCentralSeries_succ, hL2]
        exact bot_le
      rw [hP1]
      rfl
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    rw [Group.maximalClassSeries_add_two, show k + 2 + 1 = (k + 1) + 2 by omega,
      Group.maximalClassSeries_add_two, Subgroup.lowerCentralSeries_succ (⊤ : Subgroup G) (k + 1)]

/-- In a maximal-class $p$-group of order $p^n$ ($n \ge 4$), $[G_i, G_i] = [G_i, G_{i + 1}]$ for
every $i \in \mathbb{N}$. -/
theorem commutator_maximalClassSeries_self_eq (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) (i : ℕ) :
    ⁅Group.maximalClassSeries G i, Group.maximalClassSeries G i⁆ =
      ⁅Group.maximalClassSeries G i, Group.maximalClassSeries G (i + 1)⁆ := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  by_cases hin : n ≤ i
  · rw [hG.maximalClassSeries_eq_bot_of_ge hcard hin,
      hG.maximalClassSeries_eq_bot_of_ge hcard (by omega)]
  · have hle : Group.maximalClassSeries G (i + 1) ≤ Group.maximalClassSeries G i :=
      Group.maximalClassSeries_antitone G (Nat.le_succ i)
    have hcard_i : Nat.card ↥(Group.maximalClassSeries G i) = p ^ (n - i) :=
      hG.natCard_maximalClassSeries hcard hn (by omega)
    have hcard_succ : Nat.card ↥(Group.maximalClassSeries G (i + 1)) = p ^ (n - (i + 1)) :=
      hG.natCard_maximalClassSeries hcard hn (by omega)
    have hne : ¬ Group.maximalClassSeries G i ≤ Group.maximalClassSeries G (i + 1) := by
      intro hge
      have hcard_le := Subgroup.card_le_of_le hge
      rw [hcard_i, hcard_succ] at hcard_le
      have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le
      omega
    obtain ⟨x, hx, hx_not⟩ := not_le_iff_exists_mem_notMem.mp hne
    have hsup :
        Group.maximalClassSeries G i =
          Group.maximalClassSeries G (i + 1) ⊔ Subgroup.zpowers x := by
      refine eq_sup_zpowers_of_prime_index hp hle hx hx_not ?_
      rw [hcard_i, hcard_succ, ← pow_succ', show n - (i + 1) + 1 = n - i by omega]
    exact commutator_self_eq_commutator_of_sup_zpowers hle hsup

/-! ### 2. Normal Subgroup Structure of Maximal-Class $p$-Groups -/

/-- Every normal subgroup $N \trianglelefteq G$ of a maximal-class $p$-group of order $p^n$
contained in $[G, G]$ equals $\gamma_k(G)$ for some $1 \le k \le n - 1$ (`0`-indexed). -/
theorem eq_lowerCentralSeries_of_normal_le_commutator (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) {N : Subgroup G} [N.Normal] (hN : N ≤ commutator G) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ N = (⊤ : Subgroup G).lowerCentralSeries k :=
  eq_lowerCentralSeries_of_normal_le_commutator_aux n hG hcard N hN

/-- Every normal subgroup $N \trianglelefteq G$ of a maximal-class $p$-group of order $p^n$
contained in $[G, G]$ equals $G_i$ for some $2 \le i \le n$. -/
theorem eq_maximalClassSeries_of_normal_le_commutator (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) {N : Subgroup G} [N.Normal] (hN : N ≤ commutator G) :
    ∃ i : ℕ, 2 ≤ i ∧ i ≤ n ∧ N = Group.maximalClassSeries G i := by
  obtain ⟨k, hk1, hkn, rfl⟩ := hG.eq_lowerCentralSeries_of_normal_le_commutator hcard hN
  refine ⟨k + 1, by omega, by omega, ?_⟩
  rw [show k + 1 = (k - 1) + 2 by omega, Group.maximalClassSeries_add_two,
    show k - 1 + 1 = k by omega]

/-- If $N \trianglelefteq G$ satisfies $N \le [G, G]$ and $\lvert N \rvert \le p^{n - i}$
($0 \le i \le n$), then $N \le G_i$. -/
theorem le_maximalClassSeries_of_normal_le_commutator_of_card_le (hG : IsMaximalClassPGroup p G)
    {n : ℕ} (hcard : Nat.card G = p ^ n) {N : Subgroup G} [N.Normal] (hN : N ≤ commutator G)
    {i : ℕ} (hin : i ≤ n) (hcardN : Nat.card ↥N ≤ p ^ (n - i)) :
    N ≤ Group.maximalClassSeries G i := by
  have hp : p.Prime := Fact.out
  obtain ⟨j, hj2, hjn, rfl⟩ := hG.eq_maximalClassSeries_of_normal_le_commutator hcard hN
  have hcard_j : Nat.card ↥(Group.maximalClassSeries G j) = p ^ (n - j) := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    rw [Group.maximalClassSeries_add_two]
    have := hG.natCard_lowerCentralSeries hcard (k := m + 1) (by omega) (by omega)
    rwa [show n - 1 - (m + 1) = n - (m + 2) by omega] at this
  rw [hcard_j] at hcardN
  have hij : i ≤ j := by
    have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hcardN
    omega
  exact Group.maximalClassSeries_antitone G hij

/-- In a maximal-class $p$-group $G$, every normal subgroup $N \trianglelefteq G$ not contained
in $[G, G]$ contains $[G, G]$. -/
theorem commutator_le_of_normal_not_le_commutator (hG : IsMaximalClassPGroup p G)
    {N : Subgroup G} [N.Normal] (hnot : ¬ N ≤ commutator G) :
    commutator G ≤ N := by
  have hp : p.Prime := Fact.out
  have : Finite G := hG.finite
  obtain ⟨n, hn3, hcard, _⟩ := isMaximalClassPGroup_iff.mp hG
  set M : Subgroup G := N ⊔ commutator G
  by_cases hM_top : M = ⊤
  · have hN_top : N = ⊤ := by
      refine _root_.frattini_nongenerating ?_
      rwa [hG.frattini_eq_commutator]
    rw [hN_top]
    exact le_top
  · obtain ⟨x, hxN, hx_not⟩ := not_le_iff_exists_mem_notMem.mp hnot
    have hC_lt_M : commutator G < M :=
      lt_of_le_of_ne le_sup_right fun heq ↦ hx_not (heq ▸ Subgroup.mem_sup_left hxN)
    have hC_card : Nat.card ↥(commutator G) = p ^ (n - 2) := hG.natCard_commutator hcard
    have hM_dvd_G : Nat.card ↥M ∣ p ^ n := by
      simpa [Subgroup.card_top, hcard] using Subgroup.card_dvd_of_le (le_top : M ≤ ⊤)
    have hC_lt_card : p ^ (n - 2) < Nat.card ↥M := by
      refine lt_of_le_of_ne (hC_card ▸ Subgroup.card_le_of_le le_sup_right) fun heq ↦ ?_
      exact hC_lt_M.ne (Subgroup.eq_of_le_of_card_ge le_sup_right (hC_card ▸ heq.ge))
    have hM_lt_card : Nat.card ↥M < p ^ n := by
      refine lt_of_le_of_ne (by
        simpa [Subgroup.card_top, hcard] using Subgroup.card_le_of_le (le_top : M ≤ ⊤))
        fun heq ↦ ?_
      exact hM_top (top_unique (Subgroup.eq_of_le_of_card_ge (le_top : M ≤ ⊤)
        (by rw [Subgroup.card_top, hcard, heq])).ge)
    have hM_card : Nat.card ↥M = p ^ (n - 1) := by
      obtain ⟨r, hr, hMr⟩ := (Nat.dvd_prime_pow hp).mp hM_dvd_G
      have h1 : n - 2 < r := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hMr ▸ hC_lt_card)
      have h2 : r < n := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hMr ▸ hM_lt_card)
      rw [hMr, show r = n - 1 by omega]
    have hM_sup : M = commutator G ⊔ Subgroup.zpowers x := by
      refine eq_sup_zpowers_of_prime_index hp le_sup_right (Subgroup.mem_sup_left hxN) hx_not ?_
      rw [hM_card, hC_card, ← pow_succ', show n - 2 + 1 = n - 1 by omega]
    have hM_not_top : ¬ (⊤ : Subgroup G) ≤ M := fun h ↦ hM_top (top_unique h)
    obtain ⟨y, -, hy_not⟩ := not_le_iff_exists_mem_notMem.mp hM_not_top
    have htop_sup : (⊤ : Subgroup G) = M ⊔ Subgroup.zpowers y := by
      refine eq_sup_zpowers_of_prime_index hp le_top (Subgroup.mem_top y) hy_not ?_
      rw [Subgroup.card_top, hcard, hM_card, ← pow_succ', Nat.sub_add_cancel (by omega)]
    have hgen : Subgroup.closure ({x, y} : Set G) = ⊤ := by
      refine _root_.frattini_nongenerating ?_
      rw [hG.frattini_eq_commutator, eq_top_iff, htop_sup, hM_sup]
      refine sup_le (sup_le le_sup_right ?_) ?_
      · rw [Subgroup.zpowers_le]
        exact Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))
      · rw [Subgroup.zpowers_le]
        exact Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))
    have hcomm_mem_N : ⁅x, y⁆ ∈ N := by
      rw [commutatorElement_def]
      have h1 : y * x⁻¹ * y⁻¹ ∈ N :=
        (‹N.Normal›.conj_mem x⁻¹ (inv_mem hxN) y)
      simpa [mul_assoc] using mul_mem hxN h1
    have hcomm_mem_C : ⁅x, y⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    have hcomm_not_L2 : ⁅x, y⁆ ∉ (⊤ : Subgroup G).lowerCentralSeries 2 := by
      intro hmem
      let L2 := (⊤ : Subgroup G).lowerCentralSeries 2
      let π := QuotientGroup.mk' L2
      have hπ_comm : Commute (π x) (π y) := by
        rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
        exact (QuotientGroup.eq_one_iff _).mpr hmem
      have hπ_gen : Subgroup.closure ({π x, π y} : Set (G ⧸ L2)) = ⊤ := by
        rw [← Set.image_pair, ← MonoidHom.map_closure, hgen, Subgroup.map_top,
          MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective L2)]
      have hQ_comm : IsMulCommutative (G ⧸ L2) :=
        isMulCommutative_of_closure_pair_commute hπ_gen hπ_comm
      have hC_le_L2 : commutator G ≤ L2 := by
        change ⁅(⊤ : Subgroup G), ⊤⁆ ≤ L2
        rw [Subgroup.commutator_le]
        intro a _ b _
        refine (QuotientGroup.eq_one_iff ⁅a, b⁆).mp ?_
        change π ⁅a, b⁆ = 1
        rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
        exact hQ_comm.is_comm.comm (π a) (π b)
      have hcard_le := Subgroup.card_le_of_le hC_le_L2
      rw [hC_card, hG.natCard_lowerCentralSeries hcard (k := 2) (by decide) (by omega)] at hcard_le
      have := (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard_le
      omega
    obtain ⟨k, hk1, _, hk_eq⟩ :=
      hG.eq_lowerCentralSeries_of_normal_le_commutator hcard (N := N ⊓ commutator G) inf_le_right
    have hk_eq1 : k = 1 := by
      by_contra hk_ne
      have hk2 : 2 ≤ k := by omega
      have hle2 : N ⊓ commutator G ≤ (⊤ : Subgroup G).lowerCentralSeries 2 := by
        rw [hk_eq]
        exact (⊤ : Subgroup G).lowerCentralSeries_antitone hk2
      exact hcomm_not_L2 (hle2 ⟨hcomm_mem_N, hcomm_mem_C⟩)
    rw [hk_eq1, Subgroup.top_lowerCentralSeries_one] at hk_eq
    exact hk_eq.symm.le.trans inf_le_left

/-- In a maximal-class $p$-group $G$, every normal subgroup $N \trianglelefteq G$ not contained
in $G_3 = \gamma_2(G)$ contains $[G, G]$. -/
theorem commutator_le_of_normal_not_le_third (hG : IsMaximalClassPGroup p G)
    {N : Subgroup G} [N.Normal] (hnot : ¬ N ≤ Group.maximalClassSeries G 3) :
    commutator G ≤ N := by
  by_cases hle : N ≤ commutator G
  · obtain ⟨n, _, hcard, _⟩ := isMaximalClassPGroup_iff.mp hG
    obtain ⟨i, hi2, _, rfl⟩ := hG.eq_maximalClassSeries_of_normal_le_commutator hcard hle
    have hi_eq : i = 2 := by
      by_contra hne
      exact hnot (Group.maximalClassSeries_antitone G (by omega : 3 ≤ i))
    rw [hi_eq, Group.maximalClassSeries_two]
  · exact hG.commutator_le_of_normal_not_le_commutator hle

end

/-! ### 3. Degree of Commutativity (Leedham-Green--McKay, Definition 3.2.1) -/

/-- The degree of commutativity $l(G)$ of a maximal-class $p$-group $G$ of order $p^n$
(Leedham-Green--McKay, Definition 3.2.1): if $G_1$ is commutative then $l(G) = n - 3$; otherwise
$l(G)$ is the largest integer $l \in \mathbb{N}$ such that $[G_i, G_j] \le G_{i + j + l}$ for all
$i, j \ge 1$. -/
noncomputable def degreeOfCommutativity (G : Type*) [Group G] (n : ℕ) : ℕ :=
  @ite ℕ (IsMulCommutative ↥(Group.maximalClassSeries G 1)) (Classical.propDecidable _)
    (n - 3)
    (sSup {l : ℕ | ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      ⁅Group.maximalClassSeries G i, Group.maximalClassSeries G j⁆ ≤
        Group.maximalClassSeries G (i + j + l)})

/-- Definitional unfolding of `IsMaximalClassPGroup.degreeOfCommutativity`. -/
theorem degreeOfCommutativity_def (G : Type*) [Group G] (n : ℕ) :
    degreeOfCommutativity G n =
      @ite ℕ (IsMulCommutative ↥(Group.maximalClassSeries G 1)) (Classical.propDecidable _)
        (n - 3)
        (sSup {l : ℕ | ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
          ⁅Group.maximalClassSeries G i, Group.maximalClassSeries G j⁆ ≤
            Group.maximalClassSeries G (i + j + l)}) := by
  rfl

/-- When $G_1$ is commutative, the degree of commutativity equals $n - 3$. -/
@[simp]
theorem degreeOfCommutativity_of_isMulCommutative (G : Type*) [Group G] (n : ℕ)
    (hcomm : IsMulCommutative ↥(Group.maximalClassSeries G 1)) :
    degreeOfCommutativity G n = n - 3 := by
  classical
  rw [degreeOfCommutativity_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hcomm h

/-- When $G_1$ is noncommutative, the degree of commutativity is the supremum of all shifts $l$
such that $[G_i, G_j] \le G_{i + j + l}$ for all $i, j \ge 1$. -/
theorem degreeOfCommutativity_of_not_isMulCommutative (G : Type*) [Group G] (n : ℕ)
    (hnc : ¬ IsMulCommutative ↥(Group.maximalClassSeries G 1)) :
    degreeOfCommutativity G n =
      sSup {l : ℕ | ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
        ⁅Group.maximalClassSeries G i, Group.maximalClassSeries G j⁆ ≤
          Group.maximalClassSeries G (i + j + l)} := by
  classical
  rw [degreeOfCommutativity_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnc

section

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- When $G_1$ is noncommutative in a maximal-class $p$-group of order $p^n$ ($n \ge 4$), every
commutativity shift $l$ satisfies $l \le n - 3$, so the defining set is bounded above. -/
theorem degreeOfCommutativity_bddAbove_of_not_isMulCommutative (hG : IsMaximalClassPGroup p G)
    {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n)
    (hnc : ¬ IsMulCommutative ↥(Group.maximalClassSeries G 1)) :
    BddAbove {l : ℕ | ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      ⁅Group.maximalClassSeries G i, Group.maximalClassSeries G j⁆ ≤
        Group.maximalClassSeries G (i + j + l)} := by
  refine ⟨n - 3, fun l hl ↦ ?_⟩
  by_contra hgt
  have h11 := hl 1 1 le_rfl le_rfl
  rw [hG.maximalClassSeries_eq_bot_of_ge hcard (by omega : n ≤ 1 + 1 + l)] at h11
  exact hnc ((commutator_eq_bot_iff_isMulCommutative _).mp (le_bot_iff.mp h11))

/-- For a maximal-class $p$-group of order $p^n$ ($n \ge 4$), `degreeOfCommutativity G n ≤ n - 3`.
-/
theorem degreeOfCommutativity_le_sub_three (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) :
    degreeOfCommutativity G n ≤ n - 3 := by
  by_cases hcomm : IsMulCommutative ↥(Group.maximalClassSeries G 1)
  · rw [degreeOfCommutativity_of_isMulCommutative _ _ hcomm]
  · rw [degreeOfCommutativity_of_not_isMulCommutative _ _ hcomm]
    refine csSup_le ⟨0, fun i j hi hj ↦ Group.commutator_maximalClassSeries_le_add G hi hj⟩ ?_
    intro l hl
    by_contra hgt
    have h11 := hl 1 1 le_rfl le_rfl
    rw [hG.maximalClassSeries_eq_bot_of_ge hcard (by omega : n ≤ 1 + 1 + l)] at h11
    exact hcomm ((commutator_eq_bot_iff_isMulCommutative _).mp (le_bot_iff.mp h11))

/-- Fundamental commutator inclusion for the degree of commutativity: for every
$l \le \mathrm{degreeOfCommutativity}(G, n)$ and all $i, j \ge 1$,
$[G_i, G_j] \le G_{i + j + l}$. -/
theorem commutator_maximalClassSeries_le_of_le_degreeOfCommutativity
    (hG : IsMaximalClassPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n)
    {l i j : ℕ} (hl : l ≤ degreeOfCommutativity G n) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ⁅Group.maximalClassSeries G i, Group.maximalClassSeries G j⁆ ≤
      Group.maximalClassSeries G (i + j + l) := by
  by_cases hcomm : IsMulCommutative ↥(Group.maximalClassSeries G 1)
  · have hbot : ⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G 1⁆ = ⊥ :=
      (commutator_eq_bot_iff_isMulCommutative _).mpr hcomm
    calc
      ⁅Group.maximalClassSeries G i, Group.maximalClassSeries G j⁆
          ≤ ⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G 1⁆ :=
        Subgroup.commutator_mono (Group.maximalClassSeries_antitone G hi)
          (Group.maximalClassSeries_antitone G hj)
      _ = ⊥ := hbot
      _ ≤ Group.maximalClassSeries G (i + j + l) := bot_le
  · rw [degreeOfCommutativity_of_not_isMulCommutative _ _ hcomm] at hl
    set S : Set ℕ := {m : ℕ | ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      ⁅Group.maximalClassSeries G a, Group.maximalClassSeries G b⁆ ≤
        Group.maximalClassSeries G (a + b + m)}
    have hne : S.Nonempty :=
      ⟨0, fun a b ha hb ↦ Group.commutator_maximalClassSeries_le_add G ha hb⟩
    have hbdd : BddAbove S :=
      hG.degreeOfCommutativity_bddAbove_of_not_isMulCommutative hcard hn hcomm
    have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
    exact (hmem i j hi hj).trans (Group.maximalClassSeries_antitone G (by omega))

/-- Lower-bound criterion for `IsMaximalClassPGroup.degreeOfCommutativity`: if $l \le n - 3$ and
$[G_i, G_j] \le G_{i + j + l}$ for all $i, j \ge 1$, then $l \le l(G)$. -/
theorem le_degreeOfCommutativity_of_forall (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) {l : ℕ} (hl_le : l ≤ n - 3)
    (hl : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
      ⁅Group.maximalClassSeries G i, Group.maximalClassSeries G j⁆ ≤
        Group.maximalClassSeries G (i + j + l)) :
    l ≤ degreeOfCommutativity G n := by
  by_cases hcomm : IsMulCommutative ↥(Group.maximalClassSeries G 1)
  · rwa [degreeOfCommutativity_of_isMulCommutative _ _ hcomm]
  · rw [degreeOfCommutativity_of_not_isMulCommutative _ _ hcomm]
    exact le_csSup (hG.degreeOfCommutativity_bddAbove_of_not_isMulCommutative hcard hn hcomm) hl

/-! ### 4. Non-Exceptionality Criterion (Leedham-Green--McKay, Corollary 3.2.7) -/

/-- A maximal-class $p$-group of order $p^n$ ($n \ge 4$) is non-exceptional if and only if every
two-step centralizer `Group.twoStepCentralizer G k` ($1 \le k \le n - 3$) equals
`Group.firstTwoStepCentralizer G`. -/
theorem not_isExceptional_iff_twoStepCentralizer_eq (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) :
    ¬ PaperLib.IsExceptionalMaximalClassPGroup p G ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n - 3 →
        Group.twoStepCentralizer G k = Group.firstTwoStepCentralizer G := by
  have hp : p.Prime := Fact.out
  rw [PaperLib.isExceptionalMaximalClassPGroup_iff]
  constructor
  · intro hnot k hk1 hkn
    by_contra hne
    refine hnot ⟨hp, n, hn, hcard, hG.nilpotencyClass_eq_of_natCard_eq_pow hcard, k, 1,
      hk1, hkn, le_rfl, by omega, ?_⟩
    rwa [← Group.firstTwoStepCentralizer_def]
  · rintro hall ⟨-, m, hm4, hcardm, -, k₁, k₂, hk₁1, hk₁m, hk₂1, hk₂m, hne⟩
    have hmn : m = n := Nat.pow_right_injective hp.two_le (hcardm.symm.trans hcard)
    subst hmn
    rw [hall k₁ hk₁1 hk₁m, hall k₂ hk₂1 hk₂m] at hne
    exact hne rfl

/-- **Leedham-Green--McKay, Corollary 3.2.7**: a maximal-class $p$-group $G$ of order $p^n$
($n \ge 4$) has positive degree of commutativity if and only if it is not exceptional. -/
theorem degreeOfCommutativity_pos_iff_not_exceptional (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 4 ≤ n) :
    0 < degreeOfCommutativity G n ↔ ¬ PaperLib.IsExceptionalMaximalClassPGroup p G := by
  have : Finite G := hG.finite
  rw [hG.not_isExceptional_iff_twoStepCentralizer_eq hcard hn]
  constructor
  · intro hpos k hk1 hkn
    have h1 : 1 ≤ degreeOfCommutativity G n := hpos
    have hcomm := hG.commutator_maximalClassSeries_le_of_le_degreeOfCommutativity hcard hn h1
      (i := 1) (j := k + 1) le_rfl (by omega)
    rw [Group.maximalClassSeries_one, show k + 1 = (k - 1) + 2 by omega,
      Group.maximalClassSeries_add_two, show k - 1 + 1 = k by omega,
      show 1 + (k - 1 + 2) + 1 = (k + 1) + 2 by omega,
      Group.maximalClassSeries_add_two, show k + 1 + 1 = k + 2 by omega] at hcomm
    have hle : Group.firstTwoStepCentralizer G ≤ Group.twoStepCentralizer G k :=
      Group.le_twoStepCentralizer_iff_commutator_le.mpr hcomm
    refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
    rw [hG.natCard_twoStepCentralizer hcard hn hk1 hkn,
      hG.natCard_firstTwoStepCentralizer hcard hn]
  · intro hall
    have h1j : ∀ j : ℕ, 1 ≤ j →
        ⁅Group.maximalClassSeries G 1, Group.maximalClassSeries G j⁆ ≤
          Group.maximalClassSeries G (j + 2) := by
      intro j hj1
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · rw [hG.commutator_maximalClassSeries_self_eq hcard hn 1,
          Group.maximalClassSeries_one, Group.maximalClassSeries_two,
          ← Subgroup.top_lowerCentralSeries_one]
        have hle :=
          Group.le_firstTwoStepCentralizer_iff.mp (le_refl (Group.firstTwoStepCentralizer G))
        exact hle.trans (Group.maximalClassSeries_antitone G (by omega : 3 ≤ 4))
      · by_cases hjn : j ≤ n - 2
        · have hkj := hall (j - 1) (by omega) (by omega)
          have hle := Group.le_twoStepCentralizer_iff_commutator_le.mp hkj.ge
          rw [Group.maximalClassSeries_one, show j = (j - 2) + 2 by omega,
            Group.maximalClassSeries_add_two, show j - 2 + 1 = j - 1 by omega,
            show j - 2 + 2 + 2 = (j - 1 + 1) + 2 by omega, Group.maximalClassSeries_add_two,
            show j - 1 + 1 + 1 = j - 1 + 2 by omega]
          exact hle
        · have hle_Z : Group.maximalClassSeries G j ≤ Subgroup.center G := by
            rw [← hG.maximalClassSeries_pred_eq_center hcard]
            exact Group.maximalClassSeries_antitone G (by omega)
          rw [commutator_le_bot_of_le_center _ _ hle_Z]
          exact bot_le
    have hij : ∀ i : ℕ, 1 ≤ i → ∀ j : ℕ, 1 ≤ j →
        ⁅Group.maximalClassSeries G i, Group.maximalClassSeries G j⁆ ≤
          Group.maximalClassSeries G (i + j + 1) := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base =>
        intro j hj
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1j j hj
      | succ i hi ih =>
        intro j hj
        rw [← hG.commutator_maximalClassSeries_top hi]
        refine TauCeti.commutator_commutator_le_of_rotate ?_ ?_
        · rw [Subgroup.commutator_comm (⊤ : Subgroup G), hG.commutator_maximalClassSeries_top hj,
            Subgroup.commutator_comm]
          simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ih (j + 1) (by omega)
        · rw [Subgroup.commutator_comm (Group.maximalClassSeries G j)]
          calc
            ⁅⁅Group.maximalClassSeries G i, Group.maximalClassSeries G j⁆, (⊤ : Subgroup G)⁆
                ≤ ⁅Group.maximalClassSeries G (i + j + 1), (⊤ : Subgroup G)⁆ :=
              Subgroup.commutator_mono (ih j hj) le_rfl
            _ = Group.maximalClassSeries G (i + j + 1 + 1) :=
              hG.commutator_maximalClassSeries_top (by omega)
            _ = Group.maximalClassSeries G (i + 1 + j + 1) := by
              congr 1; omega
    exact hG.le_degreeOfCommutativity_of_forall hcard hn (by omega) fun i j hi hj ↦ hij i hi j hj

/-! ### 5. Positivity for $p = 2$, $n = 4$, and Odd $n \ge 5$ (LM, Theorem 3.2.11) -/

/-- In any maximal-class $p$-group of order $p^4$, the first two-step centralizer $G_1$ is
commutative. -/
theorem isMulCommutative_firstTwoStepCentralizer_of_natCard_eq_pow_four
    (hG : IsMaximalClassPGroup p G) (hcard : Nat.card G = p ^ 4) :
    IsMulCommutative ↥(Group.firstTwoStepCentralizer G) := by
  rw [← Group.maximalClassSeries_one, ← commutator_eq_bot_iff_isMulCommutative,
    hG.commutator_maximalClassSeries_self_eq hcard (by decide) 1,
    Group.maximalClassSeries_one, Group.maximalClassSeries_two,
    ← Subgroup.top_lowerCentralSeries_one]
  have hle := Group.le_firstTwoStepCentralizer_iff.mp (le_refl (Group.firstTwoStepCentralizer G))
  have hbot : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ := by
    have := hG.maximalClassSeries_eq_bot_of_ge hcard (i := 4) le_rfl
    simpa [Group.maximalClassSeries_add_two] using this
  exact le_bot_iff.mp (hle.trans hbot.le)

/-- Every maximal-class $p$-group of order $p^4$ has degree of commutativity $1$. -/
theorem degreeOfCommutativity_of_natCard_eq_pow_four (hG : IsMaximalClassPGroup p G)
    (hcard : Nat.card G = p ^ 4) :
    degreeOfCommutativity G 4 = 1 := by
  have hcomm : IsMulCommutative ↥(Group.maximalClassSeries G 1) := by
    rw [Group.maximalClassSeries_one]
    exact hG.isMulCommutative_firstTwoStepCentralizer_of_natCard_eq_pow_four hcard
  rw [degreeOfCommutativity_of_isMulCommutative _ _ hcomm]

/-- In every maximal-class $2$-group of order $2^n$ ($n \ge 4$), the first two-step centralizer
$G_1$ is commutative (indeed cyclic of index $2$). -/
theorem isMulCommutative_firstTwoStepCentralizer_two (hG : IsMaximalClassPGroup 2 G) {n : ℕ}
    (hcard : Nat.card G = 2 ^ n) (hn : 4 ≤ n) :
    IsMulCommutative ↥(Group.firstTwoStepCentralizer G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite G := hG.finite
  obtain ⟨A, hA_cyc, hA_idx⟩ := hG.exists_isCyclic_index_eq_two
  have hA_norm : A.Normal := Subgroup.normal_of_index_eq_two hA_idx
  have hQ_card : Nat.card (G ⧸ A) = 2 := by
    rw [← Subgroup.index_eq_card, hA_idx]
  have hQ_cyc : IsCyclic (G ⧸ A) := isCyclic_of_prime_card hQ_card
  have hQ_comm : IsMulCommutative (G ⧸ A) := inferInstance
  have hC_le_A : commutator G ≤ A := by
    change ⁅(⊤ : Subgroup G), ⊤⁆ ≤ A
    rw [Subgroup.commutator_le]
    intro a _ b _
    refine (QuotientGroup.eq_one_iff ⁅a, b⁆).mp ?_
    change QuotientGroup.mk' A ⁅a, b⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact hQ_comm.is_comm.comm _ _
  have hA_comm : IsMulCommutative ↥A := inferInstance
  have hA_le : A ≤ Group.firstTwoStepCentralizer G := by
    rw [Group.le_firstTwoStepCentralizer_iff, Subgroup.top_lowerCentralSeries_one]
    calc
      ⁅A, commutator G⁆ ≤ ⁅A, A⁆ := Subgroup.commutator_mono le_rfl hC_le_A
      _ = ⊥ := (commutator_eq_bot_iff_isMulCommutative A).mpr hA_comm
      _ ≤ (⊤ : Subgroup G).lowerCentralSeries 3 := bot_le
  have hA_card : Nat.card ↥A = 2 ^ (n - 1) := by
    have hmul := Subgroup.card_mul_index A
    rw [hcard, hA_idx] at hmul
    have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul
  have hA_eq : A = Group.firstTwoStepCentralizer G :=
    Subgroup.eq_of_le_of_card_ge hA_le
      (by rw [hG.natCard_firstTwoStepCentralizer hcard hn, hA_card])
  rwa [← hA_eq]

/-- Every maximal-class $2$-group of order $2^n$ ($n \ge 4$) has degree of commutativity $n - 3$.
-/
theorem degreeOfCommutativity_two (hG : IsMaximalClassPGroup 2 G) {n : ℕ}
    (hcard : Nat.card G = 2 ^ n) (hn : 4 ≤ n) :
    degreeOfCommutativity G n = n - 3 := by
  have hcomm : IsMulCommutative ↥(Group.maximalClassSeries G 1) := by
    rw [Group.maximalClassSeries_one]
    exact hG.isMulCommutative_firstTwoStepCentralizer_two hcard hn
  rw [degreeOfCommutativity_of_isMulCommutative _ _ hcomm]

/-- No maximal-class $2$-group is exceptional. -/
theorem not_isExceptional_two (hG : IsMaximalClassPGroup 2 G) :
    ¬ PaperLib.IsExceptionalMaximalClassPGroup 2 G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn3, hcard, _⟩ := isMaximalClassPGroup_iff.mp hG
  by_cases hn4 : 4 ≤ n
  · rw [← hG.degreeOfCommutativity_pos_iff_not_exceptional hcard hn4,
      hG.degreeOfCommutativity_two hcard hn4]
    omega
  · exact PaperLib.not_isExceptionalMaximalClassPGroup_of_natCard_eq_pow_le_four hcard (by omega)

private lemma lie_right_deriv {L : Type*} [LieRing L] (x y z : L) :
    ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆ + ⁅x, ⁅y, z⁆⁆ := by
  rw [← lie_skew ⁅x, y⁆ z, leibniz_lie, ← lie_skew z x, ← lie_skew z y,
    neg_lie, lie_neg, neg_add, neg_neg, neg_neg]

private lemma twoStepCentralizer_sub_three_eq_of_odd_odd (hp_odd : Odd p)
    (hG : IsMaximalClassPGroup p G) {n : ℕ} (hcard : Nat.card G = p ^ n) (hn : 5 ≤ n)
    (hodd : Odd n) :
    Group.twoStepCentralizer G (n - 3) = Group.firstTwoStepCentralizer G := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by obtain ⟨t, ht⟩ := hp_odd; have := hp.two_le; omega
  have : Finite G := hG.finite
  set k : ℕ := n - 3
  have hk2 : 2 ≤ k := by omega
  have hk_even : Even k := by
    obtain ⟨t, ht⟩ := hodd
    exact ⟨t - 1, by omega⟩
  obtain ⟨s, s₁, _, hs₁, hs₁_not, _, _, hu, hu_s1⟩ :=
    hG.exists_blackburn_generators hp_odd hcard (by omega)
  let u := Group.blackburnSeq s s₁
  have hu_mem : ∀ j : ℕ, u j ∈ (⊤ : Subgroup G).lowerCentralSeries j :=
    Group.blackburnSeq_mem_lowerCentralSeries s s₁
  have hv_mem_k2 : ⁅u k, s₁⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2) := by
    by_contra hv_not
    let v : G := ⁅u k, s₁⁆
    have hv_mem : v ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1) := by
      rw [Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator (hu_mem k) (Subgroup.mem_top s₁)
    let hF := PaperLib.Subgroup.isStronglyCentralFiltration_lowerCentralSeries (G := G)
    let x₀ : Group.LowerCentralLieRing G :=
      Group.lowerCentralLieOf G 0 (hF.gradedSymbol 0 ⟨s, Subgroup.mem_top s⟩)
    let e : ℕ → Group.LowerCentralLieRing G := fun j ↦
      Group.lowerCentralLieOf G j (hF.gradedSymbol j ⟨u j, hu_mem j⟩)
    have he0 : e 0 = Group.lowerCentralLieOf G 0 (hF.gradedSymbol 0 ⟨s₁, hu_mem 0⟩) := by
      simp only [e, u, Group.blackburnSeq_zero]
    have he_succ : ∀ j : ℕ, ⁅e j, x₀⁆ = e (j + 1) := fun j ↦ by
      simpa [e, x₀, u] using
        Group.lowerCentralLieOf_lie G j 0 ⟨u j, hu_mem j⟩ ⟨s, Subgroup.mem_top s⟩
    have he_zero_right : ∀ j : ℕ, j < k → ⁅e j, e 0⁆ = 0 := fun j hjk ↦ by
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
      · exact lie_self (e 0)
      · have hmem2 := hu_s1 j hj_pos (by omega)
        have hlie := Group.lowerCentralLieOf_lie G j 0 ⟨u j, hu_mem j⟩ ⟨s₁, hu_mem 0⟩
        rw [he0, show ⁅e j, Group.lowerCentralLieOf G 0 (hF.gradedSymbol 0 ⟨s₁, hu_mem 0⟩)⁆ = _
          from hlie, (hF.gradedSymbol_eq_zero_iff (j + 1) _).mpr hmem2, map_zero]
    have he_lt_k : ∀ a b : ℕ, a + b < k → ⁅e a, e b⁆ = 0 := fun a ↦ by
      induction a with
      | zero =>
        intro b h0b
        rw [← lie_skew (e 0) (e b), he_zero_right b (by omega), neg_zero]
      | succ a ih =>
        intro b hab
        have h0 : ⁅⁅e a, e b⁆, x₀⁆ = 0 := by rw [ih b (by omega), zero_lie]
        rwa [lie_right_deriv, he_succ, he_succ, ih (b + 1) (by omega), add_zero] at h0
    let w : Group.LowerCentralLieRing G :=
      Group.lowerCentralLieOf G (k + 1) (hF.gradedSymbol (k + 1) ⟨v, hv_mem⟩)
    have hek_e0 : ⁅e k, e 0⁆ = w := by
      simpa [e, w, v, u] using Group.lowerCentralLieOf_lie G k 0 ⟨u k, hu_mem k⟩ ⟨s₁, hu_mem 0⟩
    have he_sum_k : ∀ a : ℕ, a ≤ k → ⁅e a, e (k - a)⁆ = (-1 : ℤ) ^ a • (-w) := fun a ↦ by
      induction a with
      | zero =>
        intro _
        simp only [Nat.sub_zero, pow_zero, one_zsmul]
        rw [← lie_skew, hek_e0]
      | succ a ih =>
        intro ha
        have h0 : ⁅⁅e a, e (k - 1 - a)⁆, x₀⁆ = 0 := by
          rw [he_lt_k a (k - 1 - a) (by omega), zero_lie]
        rw [lie_right_deriv, he_succ, he_succ, show k - 1 - a + 1 = k - a by omega,
          show k - 1 - a = k - (a + 1) by omega, ih (by omega)] at h0
        rw [pow_succ', neg_one_mul, neg_zsmul]
        exact eq_neg_of_add_eq_zero_left h0
    have h1 := he_sum_k k le_rfl
    rw [Nat.sub_self, hek_e0, hk_even.neg_one_pow, one_zsmul] at h1
    have h2w : (2 : ℕ) • w = 0 := by
      rw [two_nsmul]
      exact add_eq_zero_iff_eq_neg.mpr h1
    have h2sym : (2 : ℕ) • hF.gradedSymbol (k + 1) ⟨v, hv_mem⟩ = 0 := by
      apply Group.lowerCentralLieOf_injective G (k + 1)
      rw [map_nsmul, map_zero]
      exact h2w
    rw [← hF.gradedSymbol_pow (k + 1) ⟨v, hv_mem⟩ 2, hF.gradedSymbol_eq_zero_iff] at h2sym
    let Lk1 := (⊤ : Subgroup G).lowerCentralSeries (k + 1)
    let Lk2sub := ((⊤ : Subgroup G).lowerCentralSeries (k + 2)).subgroupOf Lk1
    have hcard_fac : Nat.card (↥Lk1 ⧸ Lk2sub) = p :=
      hG.natCard_lowerCentralSeries_factor hcard (by omega) (by omega)
    let v' : ↥Lk1 := ⟨v, hv_mem⟩
    let q : ↥Lk1 ⧸ Lk2sub := QuotientGroup.mk v'
    have hq_ne : q ≠ 1 := by
      intro hq1
      exact hv_not ((QuotientGroup.eq_one_iff v').mp hq1)
    have hq_pow2 : q ^ 2 = 1 := by
      change QuotientGroup.mk (v' ^ 2) = 1
      exact (QuotientGroup.eq_one_iff (v' ^ 2)).mpr h2sym
    have hord_dvd_p : orderOf q ∣ p := by
      rw [← hcard_fac]
      exact orderOf_dvd_natCard q
    have hord_eq_p : orderOf q = p := by
      rcases hp.eq_one_or_self_of_dvd _ hord_dvd_p with h1 | hp_eq
      · exact absurd (orderOf_eq_one_iff.mp h1) hq_ne
      · exact hp_eq
    have hp_dvd_two : p ∣ 2 := hord_eq_p ▸ orderOf_dvd_of_pow_eq_one hq_pow2
    have := Nat.le_of_dvd (by decide) hp_dvd_two
    omega
  have hLk_sup :
      (⊤ : Subgroup G).lowerCentralSeries k =
        (⊤ : Subgroup G).lowerCentralSeries (k + 1) ⊔ Subgroup.zpowers (u k) :=
    hG.lowerCentralSeries_eq_sup_zpowers hcard (by omega) (by omega)
      (hu k (by omega) (by omega)).1 (hu k (by omega) (by omega)).2
  have hs₁_mem_Ck : s₁ ∈ Group.twoStepCentralizer G k := by
    rw [Group.mem_twoStepCentralizer_iff]
    let L2 := (⊤ : Subgroup G).lowerCentralSeries (k + 2)
    let φ := QuotientGroup.mk' L2
    have hle_cent :
        (⊤ : Subgroup G).lowerCentralSeries k ≤
          (Subgroup.centralizer ({φ s₁} : Set (G ⧸ L2))).comap φ := by
      rw [hLk_sup]
      refine sup_le ?_ ?_
      · intro x hx
        simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
          forall_eq]
        have hmem : ⁅x, s₁⁆ ∈ L2 := by
          change ⁅x, s₁⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 2)
          rw [Subgroup.lowerCentralSeries_succ]
          exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top s₁)
        have h1 : φ ⁅x, s₁⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
        rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at h1
        exact h1.symm.eq
      · rw [Subgroup.zpowers_le]
        simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
          forall_eq]
        have h1 : φ ⁅u k, s₁⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hv_mem_k2
        rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at h1
        exact h1.symm.eq
    intro x hx
    have hcomm := hle_cent hx
    simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff,
      forall_eq] at hcomm
    refine (QuotientGroup.eq_one_iff ⁅x, s₁⁆).mp ?_
    change φ ⁅x, s₁⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact hcomm.symm
  have hP1_sup :
      Group.firstTwoStepCentralizer G = commutator G ⊔ Subgroup.zpowers s₁ := by
    refine eq_sup_zpowers_of_prime_index hp (Group.commutator_le_firstTwoStepCentralizer G)
      hs₁ hs₁_not ?_
    rw [hG.natCard_firstTwoStepCentralizer hcard (by omega), hG.natCard_commutator hcard,
      ← pow_succ', show n - 2 + 1 = n - 1 by omega]
  have hP1_le_Ck : Group.firstTwoStepCentralizer G ≤ Group.twoStepCentralizer G k := by
    rw [hP1_sup]
    exact sup_le (Group.commutator_le_twoStepCentralizer G k) (Subgroup.zpowers_le.mpr hs₁_mem_Ck)
  refine (Subgroup.eq_of_le_of_card_ge hP1_le_Ck ?_).symm
  rw [hG.natCard_twoStepCentralizer hcard (by omega) (by omega) le_rfl,
    hG.natCard_firstTwoStepCentralizer hcard (by omega)]

/-- **Blackburn / Leedham-Green--McKay, Theorem 3.2.11**: no maximal-class $p$-group of odd
prime-power exponent $n \ge 5$ is exceptional. -/
theorem not_isExceptional_of_odd (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 5 ≤ n) (hodd : Odd n) :
    ¬ PaperLib.IsExceptionalMaximalClassPGroup p G := by
  have hp : p.Prime := Fact.out
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · exact hG.not_isExceptional_two
  · rw [hG.not_isExceptional_iff_twoStepCentralizer_eq hcard (by omega)]
    intro k hk1 hkn
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · exact twoStepCentralizer_sub_three_eq_of_odd_odd hp_odd hG hcard hn hodd
    · exact hG.twoStepCentralizer_eq_firstTwoStepCentralizer hp_odd hcard (by omega) hk1 (by omega)

/-- **Blackburn / Leedham-Green--McKay, Theorem 3.2.11**: every maximal-class $p$-group $G$ of
order $p^n$ with $n \ge 5$ odd has positive degree of commutativity. -/
theorem degreeOfCommutativity_pos_of_odd (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 5 ≤ n) (hodd : Odd n) :
    0 < degreeOfCommutativity G n :=
  (hG.degreeOfCommutativity_pos_iff_not_exceptional hcard (by omega)).mpr
    (hG.not_isExceptional_of_odd hcard hn hodd)

end

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness for $p = 2$: the dihedral group $D_{2^m}$ ($m \ge 3$) of order $2^{m+1}$
has degree of commutativity $m - 2 > 0$. -/
theorem degreeOfCommutativity_dihedralGroup_two_pow {m : ℕ} (hm : 3 ≤ m) :
    degreeOfCommutativity (DihedralGroup (2 ^ m)) (m + 1) = m - 2 := by
  have hG : IsMaximalClassPGroup 2 (DihedralGroup (2 ^ m)) :=
    isMaximalClassPGroup_two_dihedralGroup_two_pow (by omega)
  have hcard : Nat.card (DihedralGroup (2 ^ m)) = 2 ^ (m + 1) := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card, pow_succ']
  rw [hG.degreeOfCommutativity_two hcard (by omega)]
  omega

/-- Non-vacuity witness for odd $p$: `Group.UnipotentShiftFiveThree` of order $5^4$ has degree
of commutativity $1$. -/
theorem degreeOfCommutativity_unipotentShiftFiveThree :
    degreeOfCommutativity Group.UnipotentShiftFiveThree 4 = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact degreeOfCommutativity_of_natCard_eq_pow_four
    Group.isMaximalClassPGroup_five_unipotentShiftFiveThree
    Group.natCard_unipotentShiftFiveThree

/-- Sharpness of $4 \le n$: on the order-$p^3$ maximal-class Heisenberg group
`TauCeti.HeisenbergGroup (ZMod p)`, `degreeOfCommutativity` equals $0$. -/
theorem degreeOfCommutativity_heisenbergGroup_zmod (p : ℕ) [Fact p.Prime] :
    degreeOfCommutativity (TauCeti.HeisenbergGroup (ZMod p)) 3 = 0 := by
  have hG : IsMaximalClassPGroup p (TauCeti.HeisenbergGroup (ZMod p)) :=
    isMaximalClassPGroup_heisenbergGroup_zmod
  have hcard : Nat.card (TauCeti.HeisenbergGroup (ZMod p)) = p ^ 3 := by
    rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
  have hP1 : Group.maximalClassSeries (TauCeti.HeisenbergGroup (ZMod p)) 1 = ⊤ := by
    rw [Group.maximalClassSeries_one]
    exact Group.firstTwoStepCentralizer_heisenbergGroup_zmod
  have hnc :
      ¬ IsMulCommutative ↥(Group.maximalClassSeries (TauCeti.HeisenbergGroup (ZMod p)) 1) := by
    rw [hP1]
    intro hcomm
    have hbot := (commutator_eq_bot_iff_isMulCommutative (⊤ : Subgroup _)).mpr hcomm
    have hG_comm : IsMulCommutative (TauCeti.HeisenbergGroup (ZMod p)) := by
      refine ⟨⟨fun a b ↦ ?_⟩⟩
      have hmem : ⁅a, b⁆ ∈ (⊥ : Subgroup _) :=
        hbot ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      exact commutatorElement_eq_one_iff_commute.mp (Subgroup.mem_bot.mp hmem)
    exact hG.not_isMulCommutative hG_comm
  rw [degreeOfCommutativity_of_not_isMulCommutative _ _ hnc]
  refine Nat.eq_zero_of_le_zero (csSup_le ⟨0, fun i j hi hj ↦
    Group.commutator_maximalClassSeries_le_add _ hi hj⟩ fun l hl ↦ ?_)
  by_contra hpos
  have h11 := hl 1 1 le_rfl le_rfl
  rw [hG.maximalClassSeries_eq_bot_of_ge hcard (by omega : 3 ≤ 1 + 1 + l)] at h11
  exact hnc ((commutator_eq_bot_iff_isMulCommutative _).mp (le_bot_iff.mp h11))

/-- Sharpness of odd $n$ in `degreeOfCommutativity_pos_of_odd`: there exists a maximal-class
$5$-group of even exponent $5^6$ with degree of commutativity $0$. -/
theorem exists_degreeOfCommutativity_eq_zero_five_pow_six :
    ∃ (G : Type) (_ : Group G),
      IsMaximalClassPGroup 5 G ∧ Nat.card G = 5 ^ 6 ∧ degreeOfCommutativity G 6 = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨G, hGrp, hExc, hcard⟩ := exists_isExceptionalMaximalClassPGroup_five
  refine ⟨G, hGrp, hExc.isMaximalClassPGroup, hcard, ?_⟩
  have hnot_pos : ¬ 0 < degreeOfCommutativity G 6 := fun hpos ↦
    ((hExc.isMaximalClassPGroup.degreeOfCommutativity_pos_iff_not_exceptional hcard
      (by decide)).mp hpos) hExc
  omega

end IsMaximalClassPGroup

end
