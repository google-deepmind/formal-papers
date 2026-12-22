module

public import PaperLib.GroupTheory.Commutator.RestrictedLowerCentral
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Nilpotent
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Quotient

import PaperLib.GroupTheory.PGroup.NormalAbelian
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.GroupTheory.PLowerCentralSeries

/-!
# Modular Dimension Subgroups and Jennings' PBW Basis Theorem

For a ring $R$ and group $G$ with augmentation ideal $\Delta_R(G) = \ker(\varepsilon_{R,G})$, the
$n$-th modular dimension subgroup is $D_n(R[G]) = \{g \in G \mid g - 1 \in \Delta_R(G)^n\}$.
Over a prime-characteristic commutative ring, $D_n(R[G])$ satisfies commutator and $p$-power
filtration laws, whence Zassenhaus's restricted lower $p$-central series satisfies
$\Gamma_n(G) \le D_n(R[G])$.

When $F$ is a field of prime characteristic $p$ and $G$ is a finite $p$-group, Jennings' basis
theorem refines $\Gamma_\bullet(G)$ into a step-by-$p$ normal chain and constructs a PBW basis of
$F[G]$ filtering $\Delta_F(G)^m$, establishing $D_n(F[G]) = \Gamma_n(G)$ for all $n \in \mathbb{N}$.

## Main declarations

* `MonoidAlgebra.dimensionSubgroup`, `MonoidAlgebra.dimensionSubgroup_def`,
  `MonoidAlgebra.mem_dimensionSubgroup_iff`, `MonoidAlgebra.dimensionSubgroup_zero`,
  `MonoidAlgebra.dimensionSubgroup_one`, `MonoidAlgebra.dimensionSubgroup_antitone`,
  `MonoidAlgebra.instNormalDimensionSubgroup`, `MonoidAlgebra.commutator_dimensionSubgroup_le`,
  `MonoidAlgebra.pow_prime_mem_dimensionSubgroup`,
  `MonoidAlgebra.restrictedLowerPCentralSeries_le_dimensionSubgroup`,
  `MonoidAlgebra.exists_restrictedLowerPCentralSeries_eq_bot`, `MonoidAlgebra.exists_jenningsBasis`,
  `MonoidAlgebra.dimensionSubgroup_eq_restrictedLowerPCentralSeries`.

## References

* Czesław Bagiński, Kamil Zabielski, *The Modular Isomorphism Problem – the alternative
  perspective on counterexamples*, arXiv:2406.01810 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

namespace MonoidAlgebra

private lemma ideal_pow_mul_mem {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided]
    {m n : ℕ} {x y : A} (hx : x ∈ I ^ m) (hy : y ∈ I ^ n) : x * y ∈ I ^ (m + n) :=
  (Ideal.IsTwoSided.pow_add (I := I) m n) ▸ Ideal.mul_mem_mul hx hy

private lemma ideal_pow_pow_mem {A : Type*} [Ring A] {I : Ideal A} [I.IsTwoSided]
    {m : ℕ} {x : A} (hx : x ∈ I ^ m) : ∀ k : ℕ, x ^ k ∈ I ^ (m * k)
  | 0 => by simp [Submodule.pow_zero, Ideal.one_eq_top]
  | k + 1 => by rw [pow_succ, Nat.mul_succ]; exact ideal_pow_mul_mem (ideal_pow_pow_mem hx k) hx

/-! ### 1. Modular dimension subgroups -/

section DimensionSubgroups

variable (R : Type*) [Ring R] (G : Type*) [Group G]

/-- The $n$-th modular dimension subgroup
$D_n(R[G]) = \{g \in G \mid 1_R \cdot g - 1_{R[G]} \in \Delta_R(G)^n\}$. -/
def dimensionSubgroup (n : ℕ) : Subgroup G where
  carrier :=
    { g : G | single g (1 : R) - 1 ∈ (RingHom.ker (MonoidAlgebra.augmentation R G)) ^ n }
  one_mem' := by simp [← one_def]
  mul_mem' {g h} hg hh := by
    change single (g * h) (1 : R) - 1 ∈ (RingHom.ker (MonoidAlgebra.augmentation R G)) ^ n
    rw [show single (g * h) (1 : R) - 1 = single g (1 : R) * (single h (1 : R) - 1) +
        (single g (1 : R) - 1) by
      rw [mul_sub, mul_one, single_mul_single, mul_one, sub_add_sub_cancel]]
    exact add_mem (Ideal.mul_mem_left _ (single g 1) hh) hg
  inv_mem' {g} hg := by
    change single g⁻¹ (1 : R) - 1 ∈ (RingHom.ker (MonoidAlgebra.augmentation R G)) ^ n
    rw [show single g⁻¹ (1 : R) - 1 = -(single g⁻¹ (1 : R) * (single g (1 : R) - 1)) by
      rw [mul_sub, mul_one, single_mul_single, mul_one, inv_mul_cancel, ← one_def, neg_sub]]
    exact neg_mem (Ideal.mul_mem_left _ (single g⁻¹ 1) hg)

/-- Definitional carrier expansion of `MonoidAlgebra.dimensionSubgroup`. -/
theorem dimensionSubgroup_def (n : ℕ) :
    (dimensionSubgroup R G n : Set G) = { g : G |
      single g (1 : R) - 1 ∈ (RingHom.ker (MonoidAlgebra.augmentation R G)) ^ n } := by
  rw [dimensionSubgroup]; rfl

variable {R G}

/-- Membership in `dimensionSubgroup R G n` means `single g 1 - 1 ∈ ker(augmentation)^n`. -/
@[simp, grind =]
theorem mem_dimensionSubgroup_iff {n : ℕ} {g : G} :
    g ∈ dimensionSubgroup R G n ↔
      single g (1 : R) - 1 ∈ (RingHom.ker (MonoidAlgebra.augmentation R G)) ^ n := by
  rw [← SetLike.mem_coe, dimensionSubgroup_def]; rfl

variable (R G)

/-- At $n = 0$, `dimensionSubgroup R G 0 = ⊤`. -/
@[simp] theorem dimensionSubgroup_zero : dimensionSubgroup R G 0 = ⊤ := by
  ext g; simp [Submodule.pow_zero, Ideal.one_eq_top]

/-- At $n = 1$, `dimensionSubgroup R G 1 = ⊤`. -/
@[simp] theorem dimensionSubgroup_one : dimensionSubgroup R G 1 = ⊤ := by
  ext g; simp [Submodule.pow_one, RingHom.mem_ker]

/-- `dimensionSubgroup R G` is antitone in the filtration degree $n$. -/
theorem dimensionSubgroup_antitone : Antitone (dimensionSubgroup R G) := fun _ _ hmn _ hg ↦
  mem_dimensionSubgroup_iff.mpr (Ideal.pow_le_pow_right hmn (mem_dimensionSubgroup_iff.mp hg))

/-- Every modular dimension subgroup $D_n(R[G])$ is normal in $G$. -/
instance instNormalDimensionSubgroup (n : ℕ) : (dimensionSubgroup R G n).Normal where
  conj_mem g hg x := by
    rw [mem_dimensionSubgroup_iff] at hg ⊢
    rw [show single (x * g * x⁻¹) (1 : R) - 1 = single x (1 : R) * (single g (1 : R) - 1) *
        single x⁻¹ 1 by
      rw [mul_sub, mul_one, sub_mul, single_mul_single, single_mul_single, single_mul_single]
      simp [one_def]]
    exact Ideal.mul_mem_right (single x⁻¹ 1) _ (Ideal.mul_mem_left _ (single x 1) hg)

variable {R G}

/-- Commutator pairing for modular dimension subgroups:
$[D_m(R[G]), D_n(R[G])] \le D_{m + n}(R[G])$. -/
theorem commutator_dimensionSubgroup_le (m n : ℕ) :
    ⁅dimensionSubgroup R G m, dimensionSubgroup R G n⁆ ≤ dimensionSubgroup R G (m + n) := by
  rw [Subgroup.commutator_le]; intro x hx y hy; rw [mem_dimensionSubgroup_iff] at hx hy ⊢
  rw [show single ⁅x, y⁆ (1 : R) - 1 = ((single x (1 : R) - 1) * (single y (1 : R) - 1) -
      (single y (1 : R) - 1) * (single x (1 : R) - 1)) * single (x⁻¹ * y⁻¹) 1 by
    rw [commutatorElement_def]; simp only [sub_mul, mul_sub, one_mul, mul_one, single_mul_single,
      one_def, mul_assoc, mul_inv_cancel, mul_inv_cancel_left]; abel]
  exact Ideal.mul_mem_right _ _
    (sub_mem (ideal_pow_mul_mem hx hy) (add_comm m n ▸ ideal_pow_mul_mem hy hx))

end DimensionSubgroups

/-- In prime characteristic $p$, $g \in D_n(R[G])$ implies $g^p \in D_{p n}(R[G])$. -/
theorem pow_prime_mem_dimensionSubgroup {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    [Fact p.Prime] {G : Type*} [Group G] {n : ℕ} {g : G} (hg : g ∈ dimensionSubgroup R G n) :
    g ^ p ∈ dimensionSubgroup R G (p * n) := by
  have : Nonempty G := ⟨1⟩
  have : CharP (MonoidAlgebra R G) p :=
    charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R (MonoidAlgebra R G)) p
  rw [mem_dimensionSubgroup_iff] at hg ⊢
  rw [show single (g ^ p) (1 : R) - 1 = (single g (1 : R) - 1) ^ p by
    rw [sub_pow_char_of_commute p (Commute.one_right _), single_pow, one_pow, one_pow], mul_comm]
  exact ideal_pow_pow_mem hg p

private lemma iteratedCommutator_mem_dimensionSubgroup {R : Type*} [Ring R] {G : Type*} [Group G] :
    ∀ l : List G, 1 ≤ l.length → Group.iteratedCommutator l ∈ dimensionSubgroup R G l.length
  | [], hl => by simp at hl
  | [_], _ => by simp
  | x :: y :: xs, _ => by
    rw [Group.iteratedCommutator_cons_cons, List.length_cons, Nat.add_comm]
    exact commutator_dimensionSubgroup_le (R := R) 1 (y :: xs).length
      (Subgroup.commutator_mem_commutator (by rw [dimensionSubgroup_one]; exact Subgroup.mem_top x)
        (iteratedCommutator_mem_dimensionSubgroup (R := R) (y :: xs) (by simp)))

/-- Over a commutative ring of prime characteristic $p$, Zassenhaus's restricted lower
$p$-central series is contained in the modular dimension subgroups: $\Gamma_n(G) \le D_n(R[G])$. -/
theorem restrictedLowerPCentralSeries_le_dimensionSubgroup {R : Type*} [CommRing R] {p : ℕ}
    [CharP R p] [Fact p.Prime] (G : Type*) [Group G] (n : ℕ) :
    Subgroup.restrictedLowerPCentralSeries p G n ≤ dimensionSubgroup R G n := by
  rw [Subgroup.restrictedLowerPCentralSeries_def, Subgroup.closure_le]
  rintro _ ⟨l, t, hl, hs, rfl⟩
  have hpow : ∀ k : ℕ, ∀ z ∈ dimensionSubgroup R G l.length,
      z ^ (p ^ k) ∈ dimensionSubgroup R G (l.length * p ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      intro z hz
      rw [pow_succ, pow_mul, mul_comm (p ^ k) p, ← mul_assoc, mul_comm l.length p, mul_assoc]
      exact pow_prime_mem_dimensionSubgroup (ih z hz)
  exact dimensionSubgroup_antitone R G hs (hpow t _ (iteratedCommutator_mem_dimensionSubgroup l hl))

/-! ### 2. Termination of Zassenhaus series and normal step-by-`p` refinement -/

section ZassenhausRefinement

private lemma restrictedLowerPCentralSeries_prime_pow_le_pLowerCentralSeries {p : ℕ}
    (hp : p.Prime) (G : Type*) [Group G] (r : ℕ) :
    Subgroup.restrictedLowerPCentralSeries p G (p ^ r) ≤
      (⊤ : Subgroup G).pLowerCentralSeries p r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hge2 : 2 ≤ p ^ (r + 1) := by
      have : p ≤ p ^ (r + 1) := Nat.le_self_pow (Nat.succ_ne_zero r) p; omega
    have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
    have hpred : p ^ r ≤ p ^ (r + 1) - 1 := by
      have : 2 * p ^ r ≤ p ^ (r + 1) := by rw [pow_succ' p r]; exact Nat.mul_le_mul_right _ hp_ge2
      omega
    have hdiv : (p ^ (r + 1) + p - 1) / p = p ^ r := by
      rw [pow_succ' p r, show p * p ^ r + p - 1 = (p - 1) + p * p ^ r by omega,
        Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
    rw [Subgroup.restrictedLowerPCentralSeries_rec hp G hge2, Subgroup.pLowerCentralSeries_succ,
      sup_comm, hdiv]
    exact sup_le (le_sup_left.trans' (Subgroup.closure_mono (Set.image_mono ih)))
      (le_sup_right.trans' (Subgroup.commutator_mono
        ((Subgroup.restrictedLowerPCentralSeries_antitone p G hpred).trans ih) le_rfl))

/-- For a finite $p$-group $G$ ($p$ prime), the restricted lower $p$-central series terminates:
there exists $N \ge 1$ with $\Gamma_N(G) = \bot$. -/
theorem exists_restrictedLowerPCentralSeries_eq_bot {p : ℕ} [Fact p.Prime] (G : Type*)
    [Group G] [Finite G] (hG : IsPGroup p G) :
    ∃ N : ℕ, 1 ≤ N ∧ Subgroup.restrictedLowerPCentralSeries p G N = ⊥ := by
  obtain ⟨r, hr⟩ := IsPGroup.exists_pLowerCentralSeries_eq_bot (p := p) (S := (⊤ : Subgroup G))
    (hG.to_subgroup _)
  exact ⟨p ^ r, Nat.one_le_pow r p (Fact.out : p.Prime).pos, le_bot_iff.mp
    ((restrictedLowerPCentralSeries_prime_pow_le_pLowerCentralSeries Fact.out G r).trans_eq hr)⟩

private lemma exists_step_chain {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (M K : Subgroup G) [M.Normal] [K.Normal] (hMK : M ≤ K) :
    ∃ (d : ℕ) (C : ℕ → Subgroup G), C 0 = K ∧ C d = M ∧ (∀ i, (C i).Normal) ∧
      (∀ i < d, C (i + 1) ≤ C i ∧ Nat.card ↥(C i) = p * Nat.card ↥(C (i + 1))) := by
  classical
  have hmain : ∀ q : ℕ, ∀ M K : Subgroup G, [M.Normal] → [K.Normal] → M ≤ K →
      Nat.card (↥K ⧸ M.subgroupOf K) = q →
      ∃ (d : ℕ) (C : ℕ → Subgroup G), C 0 = K ∧ C d = M ∧ (∀ i, (C i).Normal) ∧
        (∀ i < d, C (i + 1) ≤ C i ∧ Nat.card ↥(C i) = p * Nat.card ↥(C (i + 1))) := fun q ↦ by
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      intro M K _ _ hMK hq; rcases eq_or_lt_of_le hMK with rfl | hlt
      · exact ⟨0, fun _ ↦ M, rfl, rfl, fun _ ↦ inferInstance,
          fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
      · obtain ⟨L, hLnorm, hML, hLK, hLcard, -⟩ := hG.exists_normal_step_of_lt hlt
        have : L.Normal := hLnorm
        have hKL_card_lt : Nat.card (↥K ⧸ L.subgroupOf K) < q := by
          have hmulM := Subgroup.card_eq_card_quotient_mul_card_subgroup (M.subgroupOf K)
          have hmulL := Subgroup.card_eq_card_quotient_mul_card_subgroup (L.subgroupOf K)
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hMK).toEquiv, hq] at hmulM
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLK).toEquiv, hLcard] at hmulL
          have hposM : 0 < Nat.card ↥M := Nat.card_pos
          have hposKL : 0 < Nat.card (↥K ⧸ L.subgroupOf K) := Nat.card_pos
          have hqp : q = p * Nat.card (↥K ⧸ L.subgroupOf K) :=
            Nat.eq_of_mul_eq_mul_right hposM (by nlinarith)
          have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le; nlinarith
        obtain ⟨d, C, hC0, hCd, hCnorm, hCstep⟩ := ih _ hKL_card_lt L K hLK rfl
        let C' : ℕ → Subgroup G := fun i ↦ if i ≤ d then C i else M
        refine ⟨d + 1, C', by simp [C', hC0], by simp [C'],
          fun i ↦ by dsimp only [C']; split_ifs <;> [exact hCnorm i; exact inferInstance],
          fun i hi ↦ ?_⟩
        by_cases hid : i < d
        · have hi1 : i + 1 ≤ d := hid; simp only [C', hid.le, ↓reduceIte, hi1]; exact hCstep i hid
        · have hieq : i = d := by omega
          rw [show C' i = L by simp [C', hieq, hCd],
            show C' (i + 1) = M by simp [C', show ¬ i + 1 ≤ d by omega]]
          exact ⟨hML, hLcard⟩
  exact hmain _ M K hMK rfl

private lemma exists_zassenhaus_refinement {p : ℕ} [Fact p.Prime] (G : Type*) [Group G] [Finite G]
    (hG : IsPGroup p G) :
    ∃ (N t : ℕ) (G_ : ℕ → Subgroup G) (cut : ℕ → ℕ) (w : Fin t → ℕ) (x : Fin t → G),
      1 ≤ N ∧ Subgroup.restrictedLowerPCentralSeries p G N = ⊥ ∧
      G_ 0 = ⊤ ∧ G_ t = ⊥ ∧ (∀ s, (G_ s).Normal) ∧
      (∀ s < t, G_ (s + 1) ≤ G_ s ∧ Nat.card ↥(G_ s) = p * Nat.card ↥(G_ (s + 1))) ∧
      cut 1 = 0 ∧ cut N = t ∧ MonotoneOn cut (Set.Icc 1 N) ∧
      (∀ u ∈ Set.Icc 1 N, G_ (cut u) = Subgroup.restrictedLowerPCentralSeries p G u) ∧
      Monotone w ∧
      (∀ r : Fin t, 1 ≤ w r ∧ w r < N ∧ cut (w r) ≤ r.val ∧ r.val < cut (w r + 1)) ∧
      (∀ r : Fin t, x r ∈ G_ r.val ∧ x r ∉ G_ (r.val + 1)) := by
  classical
  obtain ⟨N, hN1, hNbot⟩ := exists_restrictedLowerPCentralSeries_eq_bot G hG
  let Γ := Subgroup.restrictedLowerPCentralSeries p G
  have hprefix : ∀ m : ℕ, 1 ≤ m → ∃ (t : ℕ) (G_ : ℕ → Subgroup G) (cut : ℕ → ℕ),
      G_ 0 = ⊤ ∧ G_ t = Γ m ∧ (∀ s, (G_ s).Normal) ∧
      (∀ s < t, G_ (s + 1) ≤ G_ s ∧ Nat.card ↥(G_ s) = p * Nat.card ↥(G_ (s + 1))) ∧
      cut 1 = 0 ∧ cut m = t ∧ MonotoneOn cut (Set.Icc 1 m) ∧
      (∀ u ∈ Set.Icc 1 m, G_ (cut u) = Γ u) := fun m hm1 ↦ by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        exact ⟨0, fun _ ↦ ⊤, fun _ ↦ 0, rfl, by simp [Γ], fun _ ↦ inferInstance,
          fun s hs ↦ (Nat.not_lt_zero s hs).elim, rfl, rfl, fun _ _ _ _ _ ↦ le_rfl,
          fun u hu ↦ by simp only [Nat.zero_add, Set.mem_Icc] at hu; simp [Γ, show u = 1 by omega]⟩
      · obtain ⟨t, G_, cut, hG0, hGt, hGnorm, hGstep, hc1, hcm, hcmono, hcΓ⟩ := ih (by omega)
        obtain ⟨d, C, hC0, hCd, hCnorm, hCstep⟩ := exists_step_chain hG (Γ (m + 1)) (Γ m)
          (Subgroup.restrictedLowerPCentralSeries_antitone p G (Nat.le_succ m))
        let G_' : ℕ → Subgroup G := fun s ↦ if s ≤ t then G_ s else C (s - t)
        let cut' : ℕ → ℕ := fun u ↦ if u ≤ m then cut u else t + d
        refine ⟨t + d, G_', cut', by simp [G_', hG0], ?_,
          fun s ↦ by dsimp only [G_']; split_ifs <;> [exact hGnorm s; exact hCnorm (s - t)],
          fun s hs ↦ ?_, by simp [cut', show 1 ≤ m by omega, hc1], by simp [cut'], ?_,
          fun u hu ↦ ?_⟩
        · by_cases hd0 : d = 0
          · subst hd0; simp [G_', hGt, ← hC0, hCd]
          · simp [G_', show ¬ t + d ≤ t by omega, hCd]
        · by_cases hst : s < t
          · simp only [G_', hst.le, ↓reduceIte, show s + 1 ≤ t by omega]; exact hGstep s hst
          · by_cases hseq : s = t
            · rw [show G_' s = C 0 by simp [G_', hseq, hGt, hC0], show G_' (s + 1) = C 1 by
                simp [G_', show ¬ s + 1 ≤ t by omega, show s + 1 - t = 1 by omega]]
              exact hCstep 0 (by omega)
            · rw [show G_' s = C (s - t) by simp [G_', show ¬ s ≤ t by omega],
                show G_' (s + 1) = C (s - t + 1) by
                  simp [G_', show ¬ s + 1 ≤ t by omega, show s + 1 - t = s - t + 1 by omega]]
              exact hCstep (s - t) (by omega)
        · intro a ha b hb hab; dsimp only [cut']; split_ifs with ha' hb' hb'
          · exact hcmono ⟨ha.1, ha'⟩ ⟨hb.1, hb'⟩ hab
          · exact (hcmono ⟨ha.1, ha'⟩ ⟨by omega, le_rfl⟩ ha').trans (hcm ▸ Nat.le_add_right t d)
          · exfalso; omega
          · exact le_rfl
        · dsimp only [cut']; by_cases hu_m : u ≤ m
          · simp only [hu_m, ↓reduceIte, G_',
              show cut u ≤ t from hcm ▸ hcmono ⟨hu.1, hu_m⟩ ⟨by omega, le_rfl⟩ hu_m]
            exact hcΓ u ⟨hu.1, hu_m⟩
          · have hum : u = m + 1 := by simp only [Set.mem_Icc] at hu; omega
            subst hum; by_cases hd0 : d = 0
            · subst hd0; simp [G_', hGt, ← hC0, hCd]
            · simp [G_', show ¬ t + d ≤ t by omega, hCd]
  obtain ⟨t, G_, cut, hG0, hGt, hGnorm, hGstep, hc1, hcm, hcmono, hcΓ⟩ := hprefix N hN1
  have hbound : ∀ r : Fin t, ∃ u, u < N ∧ r.val < cut (u + 1) := fun r ↦
    ⟨N - 1, by omega, by rw [Nat.sub_add_cancel hN1, hcm]; exact r.isLt⟩
  let w : Fin t → ℕ := fun r ↦ Nat.find (hbound r)
  have hw_spec : ∀ r : Fin t, 1 ≤ w r ∧ w r < N ∧ cut (w r) ≤ r.val ∧ r.val < cut (w r + 1) :=
    fun r ↦ by
      have hsp : w r < N ∧ r.val < cut (w r + 1) := Nat.find_spec (hbound r)
      have hw0 : w r ≠ 0 := fun h0 ↦
        Nat.not_lt_zero _ (hc1 ▸ (by simpa [h0] using hsp.2 : r.val < cut 1))
      have hmin : ¬ (w r - 1 < N ∧ r.val < cut (w r)) := by
        have h := Nat.find_min (hbound r) (Nat.sub_lt (Nat.pos_of_ne_zero hw0) Nat.one_pos)
        change ¬ (w r - 1 < N ∧ r.val < cut (w r - 1 + 1)) at h
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hw0)] at h
      exact ⟨Nat.pos_of_ne_zero hw0, hsp.1, by omega, hsp.2⟩
  have hw_mono : Monotone w := fun r₁ r₂ hr ↦ by
    have hle : r₁.val ≤ r₂.val := hr; by_contra! hlt
    obtain ⟨hw1_pos, hw1_lt, _, _⟩ := hw_spec r₁
    have := hcmono ⟨by omega, by omega⟩ ⟨hw1_pos, hw1_lt.le⟩ (by omega : w r₂ + 1 ≤ w r₁)
    have := (hw_spec r₁).2.2.1; have := (hw_spec r₂).2.2.2; omega
  have hx_exists : ∀ r : Fin t, ∃ g : G, g ∈ G_ r.val ∧ g ∉ G_ (r.val + 1) := fun r ↦ by
    have hstep := hGstep r.val r.isLt
    refine exists_mem_notMem_of_lt (lt_of_le_of_ne hstep.1 fun heq ↦ ?_)
    have hcard := hstep.2; rw [heq] at hcard; have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hpos : 0 < Nat.card ↥(G_ (r.val + 1)) := Nat.card_pos; nlinarith
  choose x hx using hx_exists
  exact ⟨N, t, G_, cut, w, x, hN1, hNbot, hG0, hGt.trans hNbot, hGnorm, hGstep, hc1, hcm, hcmono,
    hcΓ, hw_mono, hw_spec, hx⟩

end ZassenhausRefinement

/-! ### 3. Jennings PBW basis, ideal powers, nilpotency, and `D_n = Γ_n` -/

section JenningsPBW

private lemma quotient_card_eq_of_mul_card {p : ℕ} {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (hBA : B ≤ A) (hcard : Nat.card ↥A = p * Nat.card ↥B) :
    Nat.card (↥A ⧸ B.subgroupOf A) = p := by
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (B.subgroupOf A)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBA).toEquiv, hcard] at hmul
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul.symm

private lemma exists_pow_mul_mem_succ {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} [B.Normal] (hBA : B ≤ A) (hcard : Nat.card ↥A = p * Nat.card ↥B)
    {x : G} (hxA : x ∈ A) (hxB : x ∉ B) {g : G} (hg : g ∈ A) :
    ∃ a : ℕ, a < p ∧ ∃ g' ∈ B, g = x ^ a * g' := by
  have hp : p.Prime := Fact.out
  let Q := ↥A ⧸ B.subgroupOf A; have hQcard := quotient_card_eq_of_mul_card hBA hcard
  let xQ : Q := (⟨x, hxA⟩ : A)
  have hxQ1 : xQ ≠ 1 := fun h1 ↦
    hxB (Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp h1))
  have hgen : Subgroup.zpowers xQ = ⊤ := Subgroup.eq_top_of_card_eq _
    ((hp.eq_one_or_self_of_dvd _ (hQcard ▸ Subgroup.card_subgroup_dvd_card _)).resolve_left
      (fun h1 ↦ hxQ1 (by
        rw [← Subgroup.mem_bot, ← Subgroup.card_eq_one.mp h1]; exact Subgroup.mem_zpowers xQ))
      |>.trans hQcard.symm)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen.symm ▸ Subgroup.mem_top ((⟨g, hg⟩ : A) : Q))
  have hxQpz : xQ ^ (p : ℤ) = 1 := by exact_mod_cast (hQcard ▸ pow_card_eq_one' : xQ ^ p = 1)
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  let a : ℕ := (k % (p : ℤ)).toNat
  have ha_lt : a < p := by
    have := Int.emod_lt_of_pos k hp_pos; have := Int.emod_nonneg k hp_pos.ne'; omega
  have hak : xQ ^ a = xQ ^ k := by
    rw [← zpow_natCast,
      show (a : ℤ) = k % (p : ℤ) from Int.toNat_of_nonneg (Int.emod_nonneg k hp_pos.ne')]
    conv_rhs => rw [← Int.mul_ediv_add_emod k (p : ℤ), zpow_add, zpow_mul, hxQpz, one_zpow, one_mul]
  rw [← hak] at hk; change (((⟨x, hxA⟩ : A) ^ a : A) : Q) = (⟨g, hg⟩ : A) at hk
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hk
  exact ⟨a, ha_lt, (x ^ a)⁻¹ * g, by simpa using hk, by group⟩

private lemma pow_prime_mem_succ_of_card {p : ℕ} {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} [B.Normal] (hBA : B ≤ A) (hcard : Nat.card ↥A = p * Nat.card ↥B)
    {x : G} (hxA : x ∈ A) : x ^ p ∈ B := by
  have h1 : ((⟨x, hxA⟩ : A) : ↥A ⧸ B.subgroupOf A) ^ p = 1 :=
    quotient_card_eq_of_mul_card hBA hcard ▸ pow_card_eq_one'
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
  simpa using h1

private noncomputable def jenningsElem (F : Type*) [Ring F] {G : Type*} [Group G]
    {p t : ℕ} (x : Fin t → G) (e : Fin t → Fin p) : MonoidAlgebra F G :=
  ((List.finRange t).map fun r ↦ (single (x r) (1 : F) - 1) ^ (e r).val).prod

private def jenningsWeight {p t : ℕ} (w : Fin t → ℕ) (e : Fin t → Fin p) : ℕ :=
  ∑ r : Fin t, (e r).val * w r

private lemma jenningsElem_zero (F : Type*) [Ring F] {G : Type*} [Group G]
    {p t : ℕ} [NeZero p] (x : Fin t → G) : jenningsElem F x (0 : Fin t → Fin p) = 1 := by
  rw [jenningsElem, List.prod_eq_one]; intro z hz; rcases List.mem_map.mp hz with ⟨r, -, rfl⟩; simp

private lemma mem_take_finRange_lt {t s : ℕ} {r : Fin t} (hr : r ∈ (List.finRange t).take s) :
    r.val < s := by
  rw [List.mem_iff_getElem] at hr; obtain ⟨i, hi, rfl⟩ := hr
  simp only [List.length_take, List.length_finRange] at hi
  simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]; omega

private lemma mem_drop_finRange_ge {t s : ℕ} {r : Fin t} (hr : r ∈ (List.finRange t).drop s) :
    s ≤ r.val := by
  rw [List.mem_iff_getElem] at hr; obtain ⟨i, hi, rfl⟩ := hr
  simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]; omega

private lemma jenningsElem_single (F : Type*) [Ring F] {G : Type*} [Group G]
    {p t : ℕ} [NeZero p] (hp : 1 < p) (x : Fin t → G) (r : Fin t) :
    jenningsElem F x (Pi.single r (1 : Fin p)) = single (x r) (1 : F) - 1 := by
  have hsplit : List.finRange t =
      (List.finRange t).take r.val ++ ⟨r.val, r.isLt⟩ :: (List.finRange t).drop (r.val + 1) := by
    conv_lhs => rw [← List.take_append_drop r.val (List.finRange t)]
    congr 1; rw [← List.cons_getElem_drop_succ (h := by simp)]; simp [List.getElem_finRange]
  rw [jenningsElem, hsplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  have htake : ((List.finRange t).take r.val |>.map fun i ↦
      (single (x i) (1 : F) - 1) ^ (((Pi.single r (1 : Fin p) : Fin t → Fin p) i).val)).prod = 1 :=
    List.prod_eq_one fun _ hz ↦ by
      rcases List.mem_map.mp hz with ⟨i, hi, rfl⟩
      simp [Pi.single_eq_of_ne (Fin.ne_of_lt (mem_take_finRange_lt hi))]
  have hdrop : ((List.finRange t).drop (r.val + 1) |>.map fun i ↦
      (single (x i) (1 : F) - 1) ^ (((Pi.single r (1 : Fin p) : Fin t → Fin p) i).val)).prod = 1 :=
    List.prod_eq_one fun _ hz ↦ by
      rcases List.mem_map.mp hz with ⟨i, hi, rfl⟩
      simp [Pi.single_eq_of_ne (Fin.ne_of_gt (mem_drop_finRange_ge hi))]
  have hval : ((1 : Fin p) : ℕ) = 1 := Nat.mod_eq_of_lt hp
  rw [htake, hdrop, one_mul, mul_one]
  simp only [Fin.eta, Pi.single_eq_same, hval, pow_one]

private lemma jenningsElem_eq_drop (F : Type*) [Ring F] {G : Type*} [Group G]
    {p t : ℕ} [NeZero p] (x : Fin t → G) {s : ℕ} {e : Fin t → Fin p}
    (he : ∀ r : Fin t, r.val < s → e r = 0) :
    jenningsElem F x e =
      (((List.finRange t).drop s).map fun r ↦ (single (x r) (1 : F) - 1) ^ (e r).val).prod := by
  rw [jenningsElem]
  conv_lhs => rw [← List.take_append_drop s (List.finRange t), List.map_append, List.prod_append]
  rw [List.prod_eq_one (fun _ hz ↦ by
      rcases List.mem_map.mp hz with ⟨r, hr, rfl⟩; rw [he r (mem_take_finRange_lt hr)]; simp),
    one_mul]

private lemma jenningsElem_succ_decompose (F : Type*) [Ring F] {G : Type*} [Group G]
    {p t : ℕ} [NeZero p] (x : Fin t → G) (w : Fin t → ℕ) {s : ℕ} (hs : s < t)
    {e : Fin t → Fin p} (he : ∀ r : Fin t, r.val < s → e r = 0) :
    let s' : Fin t := ⟨s, hs⟩; let e' := Function.update e s' 0
    (∀ r : Fin t, r.val < s + 1 → e' r = 0) ∧
      jenningsWeight w e = (e s').val * w s' + jenningsWeight w e' ∧
      jenningsElem F x e = (single (x s') (1 : F) - 1) ^ (e s').val * jenningsElem F x e' := by
  intro s' e'
  have he' : ∀ r : Fin t, r.val < s + 1 → e' r = 0 := fun r hr ↦ by
    by_cases hrs : r = s'
    · subst hrs; simp [e']
    · dsimp only [e']; rw [Function.update_of_ne hrs]
      exact he r (by have : r.val ≠ s := fun h ↦ hrs (Fin.ext h); omega)
  have hwt : jenningsWeight w e = (e s').val * w s' + jenningsWeight w e' := by
    have hsum : ∀ r ∈ (Finset.univ : Finset (Fin t)), (e r).val * w r =
        (if r = s' then (e s').val * w s' else 0) + (e' r).val * w r := fun r _ ↦ by
      by_cases hrs : r = s' <;> simp [e', hrs]
    rw [jenningsWeight, Finset.sum_congr rfl hsum, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [jenningsWeight]
  refine ⟨he', hwt, ?_⟩
  rw [jenningsElem_eq_drop F x he, jenningsElem_eq_drop F x he',
    show (List.finRange t).drop s = s' :: (List.finRange t).drop (s + 1) from by
      rw [← List.cons_getElem_drop_succ (h := by simpa using hs)]; congr 1
      simp [s', List.getElem_finRange], List.map_cons, List.prod_cons]
  congr 1; refine congrArg List.prod (List.map_congr_left fun r hr ↦ ?_)
  have hrs : r ≠ s' :=
    Fin.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (mem_drop_finRange_ge hr))
  simp [e', Function.update_of_ne hrs]

private lemma jenningsElem_eq_list_prod (F : Type*) [Ring F] {G : Type*} [Group G]
    {p t : ℕ} [NeZero p] (x : Fin t → G) (w : Fin t → ℕ) {s : ℕ} {e : Fin t → Fin p}
    (he : ∀ r : Fin t, r.val < s → e r = 0) :
    ∃ l : List { r : Fin t // s ≤ r.val },
      jenningsElem F x e = (l.map fun r ↦ single (x r.val) (1 : F) - 1).prod ∧
      jenningsWeight w e = (l.map fun r ↦ w r.val).sum := by
  have hfold : ∀ (L : List (Fin t)), (∀ r ∈ L, s ≤ r.val) →
      ∃ l : List { r : Fin t // s ≤ r.val },
        (L.map fun r ↦ (single (x r) (1 : F) - 1) ^ (e r).val).prod =
          (l.map fun r ↦ single (x r.val) (1 : F) - 1).prod ∧
        (L.map fun r ↦ (e r).val * w r).sum = (l.map fun r ↦ w r.val).sum := fun L hL ↦ by
    induction L with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons r rs ih =>
      obtain ⟨l', hl1, hl2⟩ := ih fun y hy ↦ hL y (List.mem_cons_of_mem r hy)
      exact ⟨List.replicate (e r).val ⟨r, hL r List.mem_cons_self⟩ ++ l',
        by simp [hl1, List.map_replicate, List.prod_replicate],
        by simp [hl2, List.map_replicate, List.sum_replicate]⟩
  obtain ⟨l, hl1, hl2⟩ := hfold ((List.finRange t).drop s) fun _ ↦ mem_drop_finRange_ge
  refine ⟨l, (jenningsElem_eq_drop F x he).trans hl1, ?_⟩
  rw [← hl2, jenningsWeight, show ∑ r : Fin t, (e r).val * w r =
    ((List.finRange t).map fun r ↦ (e r).val * w r).sum from
      by rw [← List.sum_ofFn]; simp [List.ofFn_eq_map]]
  conv_lhs => rw [← List.take_append_drop s (List.finRange t), List.map_append, List.sum_append]
  rw [List.sum_eq_zero (fun _ hn ↦ by
    rcases List.mem_map.mp hn with ⟨r, hr, rfl⟩; rw [he r (mem_take_finRange_lt hr)]; simp),
    zero_add]

private noncomputable def jenningsSubmodule (F : Type*) [Field F] {G : Type*} [Group G]
    {p t : ℕ} [NeZero p] (w : Fin t → ℕ) (x : Fin t → G) (s m : ℕ) :
    Submodule F (MonoidAlgebra F G) :=
  Submodule.span F { z | ∃ e : Fin t → Fin p,
    (∀ r : Fin t, r.val < s → e r = 0) ∧ m ≤ jenningsWeight w e ∧ z = jenningsElem F x e }

private lemma jenningsSubmodule_antitone (F : Type*) [Field F] {G : Type*} [Group G]
    {p t : ℕ} [NeZero p] (w : Fin t → ℕ) (x : Fin t → G) (s : ℕ) :
    Antitone (jenningsSubmodule F (p := p) w x s) := fun _ _ hab ↦
  Submodule.span_mono (by rintro _ ⟨e, he1, he2, rfl⟩; exact ⟨e, he1, hab.trans he2, rfl⟩)

private lemma one_mem_jenningsSubmodule (F : Type*) [Field F] {G : Type*} [Group G]
    {p t : ℕ} [NeZero p] (w : Fin t → ℕ) (x : Fin t → G) (s : ℕ) :
    (1 : MonoidAlgebra F G) ∈ jenningsSubmodule F (p := p) w x s 0 :=
  Submodule.subset_span ⟨0, fun _ _ ↦ rfl, Nat.zero_le _, (jenningsElem_zero F x).symm⟩

private lemma single_sub_one_mem_jenningsSubmodule (F : Type*) [Field F] {G : Type*} [Group G]
    {p t : ℕ} [NeZero p] (hp : 1 < p) (w : Fin t → ℕ) (x : Fin t → G) {s : ℕ} (r : Fin t)
    (hrs : s ≤ r.val) :
    single (x r) (1 : F) - 1 ∈ jenningsSubmodule F (p := p) w x s (w r) := by
  let e : Fin t → Fin p := Pi.single r (1 : Fin p)
  refine Submodule.subset_span ⟨e, fun i hi ↦ by
    simp [e, Pi.single_eq_of_ne (Fin.ne_of_lt (Nat.lt_of_lt_of_le hi hrs))], ?_,
    (jenningsElem_single F hp x r).symm⟩
  change w r ≤ ∑ i : Fin t, ((Pi.single r (1 : Fin p) : Fin t → Fin p) i).val * w i
  rw [Finset.sum_eq_single r (f := fun i : Fin t ↦
    ((Pi.single r (1 : Fin p) : Fin t → Fin p) i).val * w i)]
  · simp [Nat.mod_eq_of_lt hp]
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · simp

private noncomputable def subgroup_mem_jenningsSubmodule_of_mul (F : Type*) [Field F] {G : Type*}
    [Group G] [Finite G] {p t : ℕ} [NeZero p] (w : Fin t → ℕ) (x : Fin t → G) {s : ℕ}
    (hmul : ∀ a b : ℕ, ∀ u ∈ jenningsSubmodule F (p := p) w x s a,
      ∀ v ∈ jenningsSubmodule F (p := p) w x s b,
        u * v ∈ jenningsSubmodule F (p := p) w x s (a + b)) (m : ℕ) : Subgroup G :=
  let V := jenningsSubmodule F (p := p) w x s m
  have hmul_mem : ∀ {a b : G}, single a (1 : F) - 1 ∈ V → single b (1 : F) - 1 ∈ V →
      single (a * b) (1 : F) - 1 ∈ V := fun {a b} ha hb ↦ by
    rw [show single (a * b) (1 : F) - 1 = (single a (1 : F) - 1) * (single b (1 : F) - 1) +
        (single a (1 : F) - 1) + (single b (1 : F) - 1) by
      simp only [sub_mul, mul_sub, one_mul, mul_one, single_mul_single]; abel]
    exact add_mem (add_mem (jenningsSubmodule_antitone F w x s (by omega)
      (hmul m m _ ha _ hb)) ha) hb
  { carrier := { g : G | single g (1 : F) - 1 ∈ V }
    one_mem' := by simp [← one_def]
    mul_mem' := hmul_mem
    inv_mem' := fun {a} ha ↦ by
      have hpow_eq : a⁻¹ = a ^ (orderOf a - 1) := by
        calc a⁻¹ = a⁻¹ * a ^ orderOf a := by rw [pow_orderOf_eq_one, mul_one]
          _ = a⁻¹ * (a * a ^ (orderOf a - 1)) := by
            rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a)]
          _ = a ^ (orderOf a - 1) := by group
      have hpow_mem : ∀ k : ℕ, single (a ^ k) (1 : F) - 1 ∈ V := fun k ↦ by
        induction k with
        | zero => simp [← one_def]
        | succ k ih => rw [pow_succ']; exact hmul_mem ha ih
      change single a⁻¹ (1 : F) - 1 ∈ V; rw [hpow_eq]; exact hpow_mem _ }

private lemma subgroup_le_of_step_chain {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    {t : ℕ} {G_ : ℕ → Subgroup G} (hGt : G_ t = ⊥) (hGnorm : ∀ s, (G_ s).Normal)
    (hGstep : ∀ s < t, G_ (s + 1) ≤ G_ s ∧ Nat.card ↥(G_ s) = p * Nat.card ↥(G_ (s + 1)))
    {x : Fin t → G} (hx : ∀ r : Fin t, x r ∈ G_ r.val ∧ x r ∉ G_ (r.val + 1))
    {K : Subgroup G} {u : ℕ} (hu : u ≤ t) (hK : ∀ r : Fin t, u ≤ r.val → x r ∈ K) :
    G_ u ≤ K := by
  have hdown : ∀ d u : ℕ, u ≤ t → u = t - d → (∀ r : Fin t, u ≤ r.val → x r ∈ K) →
      G_ u ≤ K := fun d ↦ by
    induction d with
    | zero => intro u _ htu _ g hg; rw [htu, Nat.sub_zero, hGt, Subgroup.mem_bot] at hg; simp [hg]
    | succ d ih =>
      intro u hu htu hK g hg; by_cases htd : t ≤ d
      · exact ih u hu (by omega) hK hg
      · have hlt : t - (d + 1) < t := by omega
        have hstep := hGstep _ hlt; let r : Fin t := ⟨t - (d + 1), hlt⟩; rw [htu] at hg
        obtain ⟨a, -, g', hg', rfl⟩ := exists_pow_mul_mem_succ hstep.1 hstep.2 (hx r).1 (hx r).2 hg
        rw [show t - (d + 1) + 1 = t - d by omega] at hg'
        exact K.mul_mem (K.pow_mem (hK r (by simp [r, htu])) a)
          (ih (t - d) (by omega) rfl (fun r' hr' ↦ hK r' (by omega)) hg')
  exact hdown (t - u) u hu (by omega) hK

private lemma step_chain_antitone {G : Type*} [Group G] {t : ℕ} {G_ : ℕ → Subgroup G}
    (hGstep : ∀ s < t, G_ (s + 1) ≤ G_ s) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ t) :
    G_ j ≤ G_ i := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact (hGstep _ (by omega)).trans (ih (by omega))

private lemma jenningsSubmodule_mul_le (F : Type*) [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] {N t : ℕ} {G_ : ℕ → Subgroup G} {cut : ℕ → ℕ}
    {w : Fin t → ℕ} {x : Fin t → G}
    (hN1 : 1 ≤ N) (hNbot : Subgroup.restrictedLowerPCentralSeries p G N = ⊥)
    (hGt : G_ t = ⊥) (hGnorm : ∀ s, (G_ s).Normal)
    (hGstep : ∀ s < t, G_ (s + 1) ≤ G_ s ∧ Nat.card ↥(G_ s) = p * Nat.card ↥(G_ (s + 1)))
    (hcm : cut N = t) (hcmono : MonotoneOn cut (Set.Icc 1 N))
    (hcΓ : ∀ u ∈ Set.Icc 1 N, G_ (cut u) = Subgroup.restrictedLowerPCentralSeries p G u)
    (hw_spec : ∀ r : Fin t, 1 ≤ w r ∧ w r < N ∧ cut (w r) ≤ r.val ∧ r.val < cut (w r + 1))
    (hx : ∀ r : Fin t, x r ∈ G_ r.val ∧ x r ∉ G_ (r.val + 1)) :
    ∀ s ≤ t, ∀ a b : ℕ, ∀ u ∈ jenningsSubmodule F (p := p) w x s a,
      ∀ v ∈ jenningsSubmodule F (p := p) w x s b,
        u * v ∈ jenningsSubmodule F (p := p) w x s (a + b) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hchar : CharP (MonoidAlgebra F G) p :=
    charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F (MonoidAlgebra F G)) p
  have hGanti : ∀ {i j : ℕ}, i ≤ j → j ≤ t → G_ j ≤ G_ i :=
    step_chain_antitone fun s hs ↦ (hGstep s hs).1
  let V := jenningsSubmodule F (p := p) w x
  have hdown : ∀ d s : ℕ, t - d = s → s ≤ t →
      ∀ a b : ℕ, ∀ u ∈ V s a, ∀ v ∈ V s b, u * v ∈ V s (a + b) := fun d ↦ by
    induction d with
    | zero =>
      intro s hts _ a b u hu v hv
      have hst : s = t := by rw [← hts, Nat.sub_zero]
      rw [hst] at hu hv ⊢
      have hV_zero : ∀ z ∈ V t 0, ∃ c : F, z = c • (1 : MonoidAlgebra F G) := fun z hz ↦ by
        refine Submodule.span_induction (p := fun z _ ↦ ∃ c : F, z = c • (1 : MonoidAlgebra F G))
          ?_ ⟨0, by simp⟩ (fun _ _ _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩ ↦ ⟨c₁ + c₂, by rw [h1, h2, add_smul]⟩)
          (fun r _ _ ⟨c, h1⟩ ↦ ⟨r * c, by rw [h1, smul_smul]⟩) hz
        rintro _ ⟨e, he, -, rfl⟩
        have he0 : e = 0 := funext fun r ↦ he r r.isLt
        exact ⟨1, by simp [he0, jenningsElem_zero]⟩
      have hV_pos : ∀ {m : ℕ}, 0 < m → V t m = ⊥ := fun {m} hm ↦ by
        rw [show V t m = Submodule.span F _ from rfl, eq_bot_iff, Submodule.span_le]
        rintro _ ⟨e, he, hwm, rfl⟩
        have he0 : e = 0 := funext fun r ↦ he r r.isLt; simp [he0, jenningsWeight] at hwm; omega
      rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb
      · obtain ⟨c₁, rfl⟩ := hV_zero u hu; obtain ⟨c₂, rfl⟩ := hV_zero v hv
        rw [smul_mul_smul_comm, mul_one]
        exact (V t 0).smul_mem _ (one_mem_jenningsSubmodule F w x t)
      · rw [hV_pos hb, Submodule.mem_bot] at hv; simp [hv]
      · rw [hV_pos ha, Submodule.mem_bot] at hu; simp [hu]
      · rw [hV_pos ha, Submodule.mem_bot] at hu; simp [hu]
    | succ d ih =>
      intro s hts hst a b u hu v hv; by_cases htd : t ≤ d
      · have hs0 : s = 0 := by omega
        subst hs0; exact ih 0 (by omega) hst a b u hu v hv
      · have hs_lt : s < t := by omega
        have hih : ∀ a' b' : ℕ, ∀ u' ∈ V (s + 1) a', ∀ v' ∈ V (s + 1) b',
            u' * v' ∈ V (s + 1) (a' + b') := ih (s + 1) (by omega) (by omega)
        let s' : Fin t := ⟨s, hs_lt⟩; let Xs : MonoidAlgebra F G := single (x s') (1 : F) - 1
        let ws : ℕ := w s'
        have hx_mem_Γ : ∀ r : Fin t,
            x r ∈ Subgroup.restrictedLowerPCentralSeries p G (w r) := fun r ↦ by
          rw [← hcΓ (w r) ⟨(hw_spec r).1, (hw_spec r).2.1.le⟩]
          exact hGanti (hw_spec r).2.2.1 r.isLt.le (hx r).1
        have hmem_succ : ∀ m : ℕ, ∀ g : G,
            g ∈ G_ (s + 1) ⊓ Subgroup.restrictedLowerPCentralSeries p G m →
            single g (1 : F) - 1 ∈ V (s + 1) m := fun m g ⟨hgG, hgΓ⟩ ↦ by
          suffices g ∈ subgroup_mem_jenningsSubmodule_of_mul F w x hih m from this
          by_cases hmN : N ≤ m
          · have hg1 : g = 1 := by
              rw [← Subgroup.mem_bot, ← hNbot]
              exact Subgroup.restrictedLowerPCentralSeries_antitone p G hmN hgΓ
            simp [hg1]
          · rcases (by omega : 1 ≤ m ∨ m = 0) with hm1 | rfl
            · have hm_mem : m ∈ Set.Icc 1 N := ⟨hm1, by omega⟩
              have hr₀_mem : g ∈ G_ (max (s + 1) (cut m)) := by
                by_cases hle : s + 1 ≤ cut m
                · rw [max_eq_right hle, hcΓ m hm_mem]; exact hgΓ
                · rw [max_eq_left (by omega)]; exact hgG
              refine subgroup_le_of_step_chain hGt hGnorm hGstep hx
                (max_le hs_lt (hcm ▸ hcmono hm_mem ⟨hN1, le_rfl⟩ (by omega)))
                (fun r hr ↦ ?_) hr₀_mem
              have hmr : m ≤ w r := by
                by_contra! hlt
                have := hcmono ⟨by omega, by omega⟩ hm_mem (by omega : w r + 1 ≤ m)
                have := (hw_spec r).2.2.2; omega
              exact jenningsSubmodule_antitone F w x (s + 1) hmr
                (single_sub_one_mem_jenningsSubmodule F hp.one_lt w x r
                  (le_trans (le_max_left _ _) hr))
            · exact subgroup_le_of_step_chain hGt hGnorm hGstep hx hs_lt (fun r hr ↦
                jenningsSubmodule_antitone F w x (s + 1) (Nat.zero_le _)
                  (single_sub_one_mem_jenningsSubmodule F hp.one_lt w x r hr)) hgG
        have hXs_pow : Xs ^ p ∈ V (s + 1) (p * ws) := by
          rw [show Xs ^ p = single (x s' ^ p) (1 : F) - 1 by
            rw [sub_pow_char_of_commute p (Commute.one_right _), single_pow, one_pow, one_pow]]
          have _ := hGnorm (s + 1)
          exact hmem_succ (p * ws) (x s' ^ p)
            ⟨pow_prime_mem_succ_of_card (hGstep s hs_lt).1 (hGstep s hs_lt).2 (hx s').1,
             Subgroup.pow_prime_mem_restrictedLowerPCentralSeries hp (hx_mem_Γ s')⟩
        have hXk_comm : ∀ k : Fin t, s + 1 ≤ k.val →
            ∃ Y : MonoidAlgebra F G, Y ∈ V (s + 1) (w k + ws) ∧
              (single (x k) (1 : F) - 1) * Xs = Xs * ((single (x k) (1 : F) - 1) + Y) + Y := by
          intro k hk; let c : G := ⁅(x k)⁻¹, (x s')⁻¹⁆
          have hxk : x k ∈ G_ (s + 1) := hGanti hk k.isLt.le (hx k).1
          have hc_G : c ∈ G_ (s + 1) := by
            have hc_conj : (x s')⁻¹ * x k * x s' ∈ G_ (s + 1) := by
              simpa using (hGnorm (s + 1)).conj_mem (x k) hxk (x s')⁻¹
            simpa [c, commutatorElement_def, mul_assoc] using
              (G_ (s + 1)).mul_mem ((G_ (s + 1)).inv_mem hxk) hc_conj
          have hc_V := hmem_succ (w k + ws) c ⟨hc_G,
            Subgroup.commutator_restrictedLowerPCentralSeries_le hp G (w k) ws
              (Subgroup.commutator_mem_commutator
                ((Subgroup.restrictedLowerPCentralSeries p G (w k)).inv_mem (hx_mem_Γ k))
                ((Subgroup.restrictedLowerPCentralSeries p G ws).inv_mem (hx_mem_Γ s')))⟩
          let Y : MonoidAlgebra F G := single (x k) (1 : F) * (single c (1 : F) - 1)
          have hY_V : Y ∈ V (s + 1) (w k + ws) := by
            rw [show Y = (single (x k) (1 : F) - 1) * (single c (1 : F) - 1) +
                (single c (1 : F) - 1) by rw [sub_mul, one_mul, sub_add_cancel]]
            exact add_mem (jenningsSubmodule_antitone F w x (s + 1) (by omega)
              (hih _ _ _ (single_sub_one_mem_jenningsSubmodule F hp.one_lt w x k hk) _ hc_V)) hc_V
          refine ⟨Y, hY_V, ?_⟩
          have hc_eq : x k * x s' = x s' * x k * c := by simp [c, commutatorElement_def, mul_assoc]
          rw [show (single (x k) (1 : F) - 1) * Xs =
              single (x s' * x k * c) (1 : F) - single (x k) 1 - single (x s') 1 + 1 by
            rw [← hc_eq]; simp [Xs, sub_mul, mul_sub, single_mul_single, one_def]; abel]
          dsimp [Xs, Y]
          simp only [mul_add, mul_sub, sub_mul, one_mul, mul_one, single_mul_single, ← mul_assoc]
          abel
        have hlist_mul : ∀ l : List { r : Fin t // s + 1 ≤ r.val },
            ∃ u' ∈ V (s + 1) (l.map fun r ↦ w r.val).sum,
            ∃ v' ∈ V (s + 1) ((l.map fun r ↦ w r.val).sum + ws),
              (l.map fun r ↦ single (x r.val) (1 : F) - 1).prod * Xs = Xs * u' + v' := fun l ↦ by
          induction l with
          | nil =>
            exact ⟨1, one_mem_jenningsSubmodule F w x (s + 1), 0, Submodule.zero_mem _, by simp⟩
          | cons r rs ih_l =>
            obtain ⟨u', hu', v', hv', heq_l⟩ := ih_l
            obtain ⟨Y, hYV, hcomm⟩ := hXk_comm r.val r.property
            let Xr : MonoidAlgebra F G := single (x r.val) (1 : F) - 1
            have hXrV := single_sub_one_mem_jenningsSubmodule F hp.one_lt w x r.val r.property
            refine ⟨(Xr + Y) * u', ?_, Y * u' + Xr * v', ?_, ?_⟩
            · simpa [List.map_cons, List.sum_cons] using hih _ _ _ (add_mem hXrV
                (jenningsSubmodule_antitone F w x (s + 1) (Nat.le_add_right _ _) hYV)) _ hu'
            · have h1 := hih _ _ _ hYV _ hu'
              rw [show w r.val + ws + (rs.map fun r ↦ w r.val).sum =
                w r.val + (rs.map fun r ↦ w r.val).sum + ws by ring] at h1
              simpa [List.map_cons, List.sum_cons] using add_mem h1
                (by simpa [add_assoc] using hih _ _ _ hXrV _ hv')
            · rw [List.map_cons, List.prod_cons, mul_assoc, heq_l, mul_add, ← mul_assoc, hcomm,
                add_mul, mul_assoc, add_assoc]
        have hVsucc_mul_Xs : ∀ b' : ℕ, ∀ v' ∈ V (s + 1) b',
            ∃ u' ∈ V (s + 1) b', ∃ v'' ∈ V (s + 1) (b' + ws), v' * Xs = Xs * u' + v'' :=
          fun b' v' hv' ↦ by
            refine Submodule.span_induction (p := fun z _ ↦ ∃ u' ∈ V (s + 1) b',
                ∃ v'' ∈ V (s + 1) (b' + ws), z * Xs = Xs * u' + v'')
              ?_ ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp⟩
              (fun _ _ _ _ ⟨u₁, hu₁, v₁, hv₁, h1⟩ ⟨u₂, hu₂, v₂, hv₂, h2⟩ ↦ ⟨u₁ + u₂,
                add_mem hu₁ hu₂, v₁ + v₂, add_mem hv₁ hv₂, by rw [add_mul, h1, h2, mul_add]; abel⟩)
              (fun c _ _ ⟨u₁, hu₁, v₁, hv₁, h1⟩ ↦ ⟨c • u₁, (V (s + 1) b').smul_mem c hu₁,
                c • v₁, (V (s + 1) (b' + ws)).smul_mem c hv₁,
                by rw [Algebra.smul_mul_assoc, h1, smul_add, Algebra.mul_smul_comm]⟩) hv'
            rintro _ ⟨e, he, hwb', rfl⟩
            obtain ⟨l, hl_prod, hl_wt⟩ := jenningsElem_eq_list_prod F x w he
            obtain ⟨u', hu', v'', hv'', hl_eq⟩ := hlist_mul l
            rw [← hl_wt] at hu' hv''; rw [← hl_prod] at hl_eq
            exact ⟨u', jenningsSubmodule_antitone F w x (s + 1) hwb' hu',
              v'', jenningsSubmodule_antitone F w x (s + 1) (by omega) hv'', hl_eq⟩
        have hpow_Xs_mul : ∀ j b' : ℕ, ∀ v' ∈ V (s + 1) b', Xs ^ j * v' ∈ V s (j * ws + b') :=
          fun j ↦ by
            induction j using Nat.strong_induction_on with
            | _ j ihj =>
              intro b' v' hv'; by_cases hjp : j < p
              · refine Submodule.span_induction (p := fun z _ ↦ Xs ^ j * z ∈ V s (j * ws + b'))
                  ?_ (by simp) (fun _ _ _ _ hz₁ hz₂ ↦ by rw [mul_add]; exact add_mem hz₁ hz₂)
                  (fun c _ _ hz ↦ by rw [Algebra.mul_smul_comm]; exact (V s _).smul_mem c hz) hv'
                rintro _ ⟨e, he, hwb', rfl⟩
                let e' := Function.update e s' ⟨j, hjp⟩
                have he'1 : ∀ r : Fin t, r.val < s → e' r = 0 := fun r hr ↦ by
                  dsimp only [e']; rw [Function.update_of_ne (Fin.ne_of_lt hr)]
                  exact he r (by omega)
                have he'2 : Function.update e' s' 0 = e := by
                  ext r; by_cases hrs : r = s' <;> simp [e', hrs, he s' (by dsimp [s']; omega)]
                obtain ⟨-, hwt', hsplit⟩ := jenningsElem_succ_decompose F x w hs_lt he'1
                have hup1 : Function.update e' ⟨s, hs_lt⟩ 0 = e := he'2
                have hup2 : e' ⟨s, hs_lt⟩ = ⟨j, hjp⟩ := Function.update_self s' ⟨j, hjp⟩ e
                have hw_eq : w ⟨s, hs_lt⟩ = ws := rfl
                have hval : (⟨j, hjp⟩ : Fin p).val = j := rfl
                rw [hup1, hup2] at hwt' hsplit; rw [hw_eq, hval] at hwt'
                exact Submodule.subset_span ⟨e', he'1, by rw [hwt']; omega, hsplit.symm⟩
              · have hp_ge : p ≤ j := Nat.le_of_not_lt hjp; have hp0 : 0 < p := hp.pos
                rw [show Xs ^ j * v' = Xs ^ (j - p) * (Xs ^ p * v') by
                  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hp_ge]]
                exact (show (j - p) * ws + (p * ws + b') = j * ws + b' by
                    rw [← add_assoc, ← add_mul, Nat.sub_add_cancel hp_ge]) ▸
                  ihj (j - p) (Nat.sub_lt (by omega) hp0) (p * ws + b') _ (hih _ _ _ hXs_pow _ hv')
        have hV_mul_Xs : ∀ m : ℕ, ∀ z ∈ V s m, z * Xs ∈ V s (m + ws) := fun m z hz ↦ by
          refine Submodule.span_induction (p := fun z _ ↦ z * Xs ∈ V s (m + ws)) ?_ (by simp)
            (fun _ _ _ _ hz₁ hz₂ ↦ by rw [add_mul]; exact add_mem hz₁ hz₂)
            (fun c _ _ hz₁ ↦ by rw [Algebra.smul_mul_assoc]; exact (V s _).smul_mem c hz₁) hz
          rintro _ ⟨e, he, hwm, rfl⟩
          obtain ⟨he', he_wt, he_split⟩ := jenningsElem_succ_decompose F x w hs_lt he
          obtain ⟨u', hu', v'', hv'', heq⟩ :=
            hVsucc_mul_Xs _ _ (Submodule.subset_span ⟨_, he', le_rfl, rfl⟩)
          rw [he_split, mul_assoc, heq, mul_add]
          refine add_mem ?_ (jenningsSubmodule_antitone F w x s
            (by dsimp only [s', ws] at *; omega) (hpow_Xs_mul _ _ v'' hv''))
          rw [← mul_assoc, ← pow_succ]
          exact jenningsSubmodule_antitone F w x s
            (by dsimp only [s', ws] at *; simp only [add_mul, one_mul]; omega)
            (hpow_Xs_mul _ _ u' hu')
        have hV_mul_pow_Xs : ∀ j m : ℕ, ∀ z ∈ V s m, z * Xs ^ j ∈ V s (m + j * ws) := fun j ↦ by
          induction j with
          | zero => simp
          | succ j ihj =>
            intro m z hz; rw [pow_succ, ← mul_assoc]
            simpa [show m + j * ws + ws = m + (j + 1) * ws by ring] using
              hV_mul_Xs (m + j * ws) _ (ihj m z hz)
        have hV_mul_V_succ : ∀ m c : ℕ, ∀ z ∈ V s m, ∀ y ∈ V (s + 1) c, z * y ∈ V s (m + c) :=
          fun m c z hz y hy ↦ by
            refine Submodule.span_induction (p := fun z _ ↦ z * y ∈ V s (m + c)) ?_ (by simp)
              (fun _ _ _ _ hz₁ hz₂ ↦ by rw [add_mul]; exact add_mem hz₁ hz₂)
              (fun r _ _ hz₁ ↦ by rw [Algebra.smul_mul_assoc]; exact (V s _).smul_mem r hz₁) hz
            rintro _ ⟨e, he, hwm, rfl⟩
            obtain ⟨he', he_wt, he_split⟩ := jenningsElem_succ_decompose F x w hs_lt he
            rw [he_split, mul_assoc]
            exact jenningsSubmodule_antitone F w x s (by dsimp only [s', ws] at *; omega)
              (hpow_Xs_mul _ _ _ (hih _ _ _ (Submodule.subset_span ⟨_, he', le_rfl, rfl⟩) _ hy))
        refine Submodule.span_induction (p := fun y _ ↦ u * y ∈ V s (a + b))
          ?_ (by simp) (fun _ _ _ _ hy₁ hy₂ ↦ by rw [mul_add]; exact add_mem hy₁ hy₂)
          (fun r _ _ hy₁ ↦ by rw [Algebra.mul_smul_comm]; exact (V s _).smul_mem r hy₁) hv
        rintro _ ⟨e, he, hwb, rfl⟩
        obtain ⟨he', he_wt, he_split⟩ := jenningsElem_succ_decompose F x w hs_lt he
        rw [he_split, ← mul_assoc]
        exact jenningsSubmodule_antitone F w x s (by dsimp only [s', ws] at *; omega)
          (hV_mul_V_succ (a + (e s').val * ws) _ _ (hV_mul_pow_Xs _ a u hu) _
            (Submodule.subset_span ⟨_, he', le_rfl, rfl⟩))
  exact fun s hs ↦ hdown (t - s) s (by omega) hs

private lemma jenningsBasis_and_dim_aux (F : Type*) [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]
    (G : Type*) [Group G] [Finite G] (hG : IsPGroup p G) :
    (∃ (t : ℕ) (x : Fin t → G) (w : Fin t → ℕ)
        (b : Module.Basis (Fin t → Fin p) F (MonoidAlgebra F G)),
        Monotone w ∧
        (∀ r : Fin t, 1 ≤ w r ∧
          x r ∈ Subgroup.restrictedLowerPCentralSeries p G (w r) ∧
          x r ∉ Subgroup.restrictedLowerPCentralSeries p G (w r + 1)) ∧
        (∀ e : Fin t → Fin p,
          b e = ((List.finRange t).map fun r ↦ (single (x r) (1 : F) - 1) ^ (e r).val).prod) ∧
        (∀ m : ℕ,
          Submodule.span F (b '' { e : Fin t → Fin p | m ≤ ∑ r : Fin t, (e r).val * w r }) =
            ((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ m).restrictScalars F) ∧
        (∀ w₀ : ℕ, 1 ≤ w₀ →
          Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p G w₀) ⧸
            (Subgroup.restrictedLowerPCentralSeries p G (w₀ + 1)).subgroupOf _) =
            p ^ (Finset.univ.filter fun r : Fin t ↦ w r = w₀).card)) ∧
      (∀ n : ℕ, dimensionSubgroup F G n = Subgroup.restrictedLowerPCentralSeries p G n) := by
  classical
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨N, t, G_, cut, w, x, hN1, hNbot, hG0, hGt, hGnorm, hGstep, hc1, hcm, hcmono, hcΓ,
    hw_mono, hw_spec, hx⟩ := exists_zassenhaus_refinement G hG
  have hGanti : ∀ {i j : ℕ}, i ≤ j → j ≤ t → G_ j ≤ G_ i :=
    step_chain_antitone fun s hs ↦ (hGstep s hs).1
  let V := jenningsSubmodule F (p := p) w x
  have hVmul := jenningsSubmodule_mul_le F hN1 hNbot hGt hGnorm hGstep hcm hcmono hcΓ hw_spec hx 0
    (Nat.zero_le t)
  have hK_top : V 0 0 = ⊤ := by
    have htop_le_K : (⊤ : Subgroup G) ≤ subgroup_mem_jenningsSubmodule_of_mul F w x hVmul 0 :=
      hG0 ▸ subgroup_le_of_step_chain hGt hGnorm hGstep hx (Nat.zero_le t) fun r _ ↦
        jenningsSubmodule_antitone F w x 0 (Nat.zero_le _)
          (single_sub_one_mem_jenningsSubmodule F hp.one_lt w x r (Nat.zero_le _))
    suffices ∀ z : MonoidAlgebra F G, z ∈ V 0 0 from eq_top_iff.mpr fun z _ ↦ this z
    intro z; induction z using MonoidAlgebra.induction_on with
    | of g =>
      have hg : single g (1 : F) - 1 ∈ V 0 0 := htop_le_K (Subgroup.mem_top g)
      simpa [of_apply] using add_mem hg (one_mem_jenningsSubmodule F w x 0)
    | add _ _ hy₁ hy₂ => exact add_mem hy₁ hy₂
    | smul c _ hy => exact (V 0 0).smul_mem c hy
  have hspan_top : ⊤ ≤ Submodule.span F (Set.range (jenningsElem F (p := p) x)) :=
    hK_top ▸ Submodule.span_mono (by rintro _ ⟨e, -, -, rfl⟩; exact ⟨e, rfl⟩)
  have hcut_card : ∀ a b : ℕ, a ≤ b → b ≤ t →
      Nat.card ↥(G_ a) = p ^ (b - a) * Nat.card ↥(G_ b) := fun a b hab hbt ↦ by
    induction hdiff : b - a generalizing a b with
    | zero =>
      have hab_eq : a = b := by omega
      rw [hab_eq]; simp
    | succ d ih =>
      rw [(hGstep a (by omega)).2, ih (a + 1) b (by omega) hbt (by omega), ← mul_assoc, ← pow_succ']
  have hcard_eq : Fintype.card (Fin t → Fin p) = Module.finrank F (MonoidAlgebra F G) := by
    have hG_card : Nat.card G = p ^ t := by
      have h := hcut_card 0 t (Nat.zero_le t) le_rfl; simpa [hG0, hGt] using h
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis G F), hG_card]
  let b := basisOfTopLeSpanOfCardEqFinrank (jenningsElem F (p := p) x) hspan_top hcard_eq
  have hb_coe : ∀ e, b e = jenningsElem F x e := fun e ↦ by simp [b]
  have hx_mem_Γ : ∀ r : Fin t, x r ∈ Subgroup.restrictedLowerPCentralSeries p G (w r) ∧
      x r ∉ Subgroup.restrictedLowerPCentralSeries p G (w r + 1) := fun r ↦
    ⟨by rw [← hcΓ (w r) ⟨(hw_spec r).1, (hw_spec r).2.1.le⟩]
        exact hGanti (hw_spec r).2.2.1 r.isLt.le (hx r).1,
     fun hmem ↦ (hx r).2 (hGanti (hw_spec r).2.2.2
      (hcm ▸ hcmono ⟨by omega, (hw_spec r).2.1⟩ ⟨hN1, le_rfl⟩ (hw_spec r).2.1)
      (by rwa [hcΓ (w r + 1) ⟨by omega, (hw_spec r).2.1⟩]))⟩
  let I := RingHom.ker (MonoidAlgebra.augmentation F G)
  have hV_le_I : ∀ m : ℕ, V 0 m ≤ (I ^ m).restrictScalars F := fun m ↦ by
    rw [show V 0 m = Submodule.span F _ from rfl, Submodule.span_le]
    rintro _ ⟨e, -, hwm, rfl⟩; rw [SetLike.mem_coe]; change jenningsElem F x e ∈ I ^ m
    refine Ideal.pow_le_pow_right hwm ?_
    have hprod_mem : ∀ L : List (Fin t), (L.map fun r ↦ (single (x r) (1 : F) - 1) ^ (e r).val).prod
        ∈ I ^ (L.map fun r ↦ (e r).val * w r).sum := fun L ↦ by
      induction L with
      | nil => simp [Submodule.pow_zero, Ideal.one_eq_top]
      | cons r rs ih_L =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        refine ideal_pow_mul_mem ?_ ih_L
        rw [mul_comm (e r).val (w r)]
        exact ideal_pow_pow_mem (mem_dimensionSubgroup_iff.mp
          (restrictedLowerPCentralSeries_le_dimensionSubgroup G (w r) (hx_mem_Γ r).1)) (e r).val
    rw [jenningsElem, show jenningsWeight w e = ((List.finRange t).map fun r ↦ (e r).val * w r).sum
      from by rw [jenningsWeight, ← List.sum_ofFn]; simp [List.ofFn_eq_map]]
    exact hprod_mem (List.finRange t)
  have hwt_pos_of_ne : ∀ e : Fin t → Fin p, e ≠ 0 → 1 ≤ jenningsWeight w e := fun e he0 ↦ by
    obtain ⟨r, hrpos⟩ : ∃ r : Fin t, 0 < (e r).val := by
      by_contra! hzero; exact he0 (funext fun r ↦ Fin.ext
        (by have := hzero r; rw [Pi.zero_apply, Fin.val_zero]; omega))
    exact (Nat.succ_le_of_lt (Nat.mul_pos hrpos (hw_spec r).1)).trans
      (Finset.single_le_sum (f := fun i : Fin t ↦ (e i).val * w i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
  have hI_one : I.restrictScalars F = V 0 1 := by
    refine le_antisymm ?_ (by simpa [Submodule.pow_one] using hV_le_I 1)
    intro z hz; change z ∈ I at hz; rw [RingHom.mem_ker] at hz
    have hrep : z = ∑ e : Fin t → Fin p, b.repr z e • jenningsElem F x e := by
      simpa [hb_coe] using (b.sum_repr z).symm
    have he0_coeff : b.repr z 0 = 0 := by
      have haug := congrArg (MonoidAlgebra.augmentation F G) hrep
      rw [hz, map_sum, Finset.sum_eq_single 0] at haug
      · rw [jenningsElem_zero, one_def, smul_single, smul_eq_mul, mul_one,
          MonoidAlgebra.augmentation_single] at haug; exact haug.symm
      · intro e _ he0
        have hjI : jenningsElem F x e ∈ I := Ideal.pow_le_self one_ne_zero (by
          simpa using hV_le_I 1 (Submodule.subset_span
            ⟨e, fun _ hi ↦ by omega, hwt_pos_of_ne e he0, rfl⟩))
        rw [Algebra.smul_def, map_mul, RingHom.mem_ker.mp hjI, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hrep]; refine Submodule.sum_mem _ fun e _ ↦ ?_
    by_cases he0 : e = 0
    · simp [he0, he0_coeff]
    · exact (V 0 1).smul_mem _ (Submodule.subset_span
        ⟨e, fun _ hi ↦ by omega, hwt_pos_of_ne e he0, rfl⟩)
  have hI_eq : ∀ m : ℕ, (I ^ m).restrictScalars F = V 0 m := fun m ↦ le_antisymm (by
    induction m with
    | zero => simp [Submodule.pow_zero, Ideal.one_eq_top, hK_top]
    | succ m ihm =>
      intro z hz; change z ∈ I ^ (m + 1) at hz; rw [Ideal.IsTwoSided.pow_succ] at hz
      refine Submodule.mul_induction_on hz (fun a ha b hb ↦ ?_) fun _ _ ↦ add_mem
      have haV : a ∈ V 0 1 := by rw [← hI_one]; exact ha
      simpa [add_comm 1 m] using hVmul 1 m a haV b (ihm hb)) (hV_le_I m)
  have hspan_eq : ∀ m : ℕ,
      Submodule.span F (b '' { e : Fin t → Fin p | m ≤ ∑ r : Fin t, (e r).val * w r }) =
        (I ^ m).restrictScalars F := fun m ↦ by
    rw [hI_eq m]; congr 1; ext z; simp only [Set.mem_image, Set.mem_ofPred_eq, hb_coe]
    exact ⟨fun ⟨e, he, h⟩ ↦ ⟨e, fun _ hr ↦ (Nat.not_lt_zero _ hr).elim, he, h.symm⟩,
      fun ⟨e, _, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩
  have hw_iff : ∀ w₀ : ℕ, 1 ≤ w₀ → w₀ < N → ∀ r : Fin t,
      w r = w₀ ↔ cut w₀ ≤ r.val ∧ r.val < cut (w₀ + 1) := fun w₀ hw₀ hw₀N r ↦ by
    refine ⟨fun hr ↦ by subst hr; exact ⟨(hw_spec r).2.2.1, (hw_spec r).2.2.2⟩, fun hr ↦ ?_⟩
    by_contra! hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hcmono ⟨by omega, by omega⟩ ⟨hw₀, hw₀N.le⟩ (by omega : w r + 1 ≤ w₀)
      have := (hw_spec r).2.2.2; omega
    · have h1 := hcmono ⟨by omega, hw₀N⟩ ⟨(hw_spec r).1, (hw_spec r).2.1.le⟩
        (by omega : w₀ + 1 ≤ w r)
      have := (hw_spec r).2.2.1; rw [Nat.succ_eq_add_one] at h1; omega
  have hcard_factor : ∀ w₀ : ℕ, 1 ≤ w₀ →
      Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p G w₀) ⧸
        (Subgroup.restrictedLowerPCentralSeries p G (w₀ + 1)).subgroupOf _) =
        p ^ (Finset.univ.filter fun r : Fin t ↦ w r = w₀).card := fun w₀ hw₀ ↦ by
    by_cases hw₀N : w₀ < N
    · have hc_t : cut (w₀ + 1) ≤ t := hcm ▸ hcmono ⟨by omega, hw₀N⟩ ⟨hN1, le_rfl⟩ hw₀N
      have hcard_rel := hcut_card (cut w₀) (cut (w₀ + 1))
        (hcmono ⟨hw₀, hw₀N.le⟩ ⟨by omega, hw₀N⟩ (Nat.le_succ w₀)) hc_t
      rw [hcΓ w₀ ⟨hw₀, hw₀N.le⟩, hcΓ (w₀ + 1) ⟨by omega, hw₀N⟩] at hcard_rel
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
        ((Subgroup.restrictedLowerPCentralSeries p G (w₀ + 1)).subgroupOf
          (Subgroup.restrictedLowerPCentralSeries p G w₀))
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (Subgroup.restrictedLowerPCentralSeries_antitone p G (Nat.le_succ w₀))).toEquiv,
        hcard_rel] at hmul
      rw [Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul.symm]; congr 1
      rw [show (Finset.univ.filter fun r : Fin t ↦ w r = w₀) =
          Finset.univ.filter fun r : Fin t ↦ cut w₀ ≤ r.val ∧ r.val < cut (w₀ + 1) from by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hw_iff w₀ hw₀ hw₀N r,
        show (Finset.univ.filter fun r : Fin t ↦ cut w₀ ≤ r.val ∧ r.val < cut (w₀ + 1)).card
          = (Finset.Ico (cut w₀) (cut (w₀ + 1))).card from Finset.card_bij (fun r _ ↦ r.val)
            (fun _ hr ↦ by simpa using hr) (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ by
              simp only [Finset.mem_Ico] at hk; exact ⟨⟨k, by omega⟩, by simpa using hk, rfl⟩,
        Nat.card_Ico]
    · have hbot1 : Subgroup.restrictedLowerPCentralSeries p G w₀ = ⊥ := le_bot_iff.mp
        ((Subgroup.restrictedLowerPCentralSeries_antitone p G
          (Nat.le_of_not_lt hw₀N)).trans_eq hNbot)
      have : Subsingleton (↥(Subgroup.restrictedLowerPCentralSeries p G w₀) ⧸
          (Subgroup.restrictedLowerPCentralSeries p G (w₀ + 1)).subgroupOf _) := ⟨fun a b ↦ by
        obtain ⟨⟨a, ha⟩, rfl⟩ := QuotientGroup.mk_surjective a
        obtain ⟨⟨b, hb⟩, rfl⟩ := QuotientGroup.mk_surjective b
        rw [hbot1, Subgroup.mem_bot] at ha hb; subst ha hb; rfl⟩
      rw [Nat.card_unique, Finset.filter_eq_empty_iff.mpr
        (fun r _ hweq ↦ by have := (hw_spec r).2.1; omega), Finset.card_empty, pow_zero]
  refine ⟨⟨t, x, w, b, hw_mono, fun r ↦ ⟨(hw_spec r).1, hx_mem_Γ r⟩, hb_coe, hspan_eq,
    hcard_factor⟩, fun n ↦ le_antisymm ?_ (restrictedLowerPCentralSeries_le_dimensionSubgroup G n)⟩
  by_cases hn1 : n ≤ 1
  · interval_cases n <;> simp
  · intro g hg; by_contra hg_not
    let S : Set ℕ := { u | u < n ∧ g ∈ Subgroup.restrictedLowerPCentralSeries p G u }
    have hS_bdd : BddAbove S := ⟨n, fun _ hu ↦ hu.1.le⟩; let w₀ : ℕ := sSup S
    have hw₀_mem : w₀ ∈ S := Nat.sSup_mem ⟨1, by omega, by simp⟩ hS_bdd
    have hw₀_ge1 : 1 ≤ w₀ := le_csSup hS_bdd ⟨by omega, by simp⟩
    have hw₀_lt_n : w₀ < n := hw₀_mem.1; have hgΓ := hw₀_mem.2
    have hg_not_succ : g ∉ Subgroup.restrictedLowerPCentralSeries p G (w₀ + 1) := fun hmem ↦ by
      by_cases hlt : w₀ + 1 < n
      · have hle := le_csSup hS_bdd ⟨hlt, hmem⟩; omega
      · exact hg_not ((by omega : w₀ + 1 = n) ▸ hmem)
    have hw₀_lt_N : w₀ < N := by
      by_contra! hge
      have := Subgroup.restrictedLowerPCentralSeries_antitone p G hge hgΓ
      rw [hNbot, Subgroup.mem_bot] at this; exact hg_not_succ (this ▸ Subgroup.one_mem _)
    have hcut_le := hcmono ⟨hw₀_ge1, hw₀_lt_N.le⟩ ⟨by omega, hw₀_lt_N⟩ (Nat.le_succ w₀)
    have hcut_t : cut (w₀ + 1) ≤ t := hcm ▸ hcmono ⟨by omega, hw₀_lt_N⟩ ⟨hN1, le_rfl⟩ hw₀_lt_N
    have hpow_lin : ∀ z ∈ Subgroup.restrictedLowerPCentralSeries p G w₀, ∀ a : ℕ,
        (single (z ^ a) (1 : F) - 1) - (a : F) • (single z (1 : F) - 1) ∈ I ^ (w₀ + 1) :=
      fun z hz a ↦ by
        induction a with
        | zero => simp [← one_def]
        | succ a iha =>
          rw [show (single (z ^ (a + 1)) (1 : F) - 1) - ((a + 1 : ℕ) : F) • (single z (1 : F) - 1) =
              ((single (z ^ a) (1 : F) - 1) - (a : F) • (single z (1 : F) - 1)) +
                (single z (1 : F) - 1) * (single (z ^ a) (1 : F) - 1) by
            rw [pow_succ', Nat.cast_add, Nat.cast_one, add_smul, one_smul, sub_mul, mul_sub,
              one_mul, mul_one, single_mul_single, mul_one]; abel]
          exact add_mem iha (Ideal.pow_le_pow_right (by omega : w₀ + 1 ≤ w₀ + w₀)
            (ideal_pow_mul_mem
              (mem_dimensionSubgroup_iff.mp (restrictedLowerPCentralSeries_le_dimensionSubgroup
                (R := F) G w₀ hz))
              (mem_dimensionSubgroup_iff.mp (restrictedLowerPCentralSeries_le_dimensionSubgroup
                (R := F) G w₀ ((Subgroup.restrictedLowerPCentralSeries p G w₀).pow_mem hz a)))))
    have hdown_exp : ∀ s : ℕ, cut w₀ ≤ s → s ≤ cut (w₀ + 1) → ∀ y ∈ G_ s,
        ∃ a : Fin t → ℕ, (∀ r, a r < p) ∧
          (∀ r : Fin t, r.val < s ∨ cut (w₀ + 1) ≤ r.val → a r = 0) ∧
          (y ∈ G_ (cut (w₀ + 1)) ↔ ∀ r, a r = 0) ∧
          (single y (1 : F) - 1) - ∑ r : Fin t, (a r : F) • b (Pi.single r 1) ∈ I ^ (w₀ + 1) := by
      intro s hs_ge hs_le; induction hd : cut (w₀ + 1) - s generalizing s with
      | zero =>
        intro y hy
        have hseq : s = cut (w₀ + 1) := by omega
        rw [hseq] at hy
        refine ⟨0, fun _ ↦ hp.pos, fun _ _ ↦ rfl, by simp [hy], ?_⟩
        simpa [← hcΓ (w₀ + 1) ⟨by omega, hw₀_lt_N⟩] using mem_dimensionSubgroup_iff.mp
          (restrictedLowerPCentralSeries_le_dimensionSubgroup G (w₀ + 1)
            (by rwa [← hcΓ (w₀ + 1) ⟨by omega, hw₀_lt_N⟩]))
      | succ d ih =>
        intro y hy; have hs_lt : s < cut (w₀ + 1) := by omega
        have hs_lt_t : s < t := lt_of_lt_of_le hs_lt hcut_t
        let s' : Fin t := ⟨s, hs_lt_t⟩; have hstep := hGstep s hs_lt_t
        obtain ⟨a₀, ha₀_lt, y', hy', rfl⟩ :=
          exists_pow_mul_mem_succ hstep.1 hstep.2 (hx s').1 (hx s').2 hy
        obtain ⟨a', ha'_lt, ha'_supp, hy'_iff, hy'_diff⟩ :=
          ih (s + 1) (by omega) hs_lt (by omega) y' hy'
        let a : Fin t → ℕ := Function.update a' s' a₀
        have ha_supp : ∀ r : Fin t, r.val < s ∨ cut (w₀ + 1) ≤ r.val → a r = 0 := fun r hr ↦ by
          have hrs : r ≠ s' := by intro h; rw [h] at hr; simp [s'] at hr; omega
          dsimp only [a]; rw [Function.update_of_ne hrs]
          exact ha'_supp r (hr.imp (fun h ↦ by omega) id)
        have ha₀_eq : x s' ^ a₀ ∈ G_ (s + 1) ↔ a₀ = 0 := by
          refine ⟨fun hpow ↦ ?_, fun h0 ↦ by simp [h0]⟩; by_contra ha₀0
          let Q := ↥(G_ s) ⧸ (G_ (s + 1)).subgroupOf (G_ s)
          let xQ : Q := (⟨x s', (hx s').1⟩ : G_ s)
          have hxQ1 : xQ ^ a₀ = 1 := by
            change (((⟨x s', (hx s').1⟩ : G_ s) ^ a₀ : G_ s) : Q) = 1
            rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]; exact hpow
          have hxQp : xQ ^ p = 1 := by
            change (((⟨x s', (hx s').1⟩ : G_ s) ^ p : G_ s) : Q) = 1
            rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
            have _ := hGnorm (s + 1); exact pow_prime_mem_succ_of_card hstep.1 hstep.2 (hx s').1
          have hord : orderOf xQ = p := (hp.eq_one_or_self_of_dvd _
            (orderOf_dvd_of_pow_eq_one hxQp)).resolve_left fun h1 ↦ (hx s').2 (by
              have hq1 := orderOf_eq_one_iff.mp h1
              change (((⟨x s', (hx s').1⟩ : G_ s) : Q)) = 1 at hq1
              rwa [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hq1)
          exact ha₀0 (Nat.eq_zero_of_dvd_of_lt (hord ▸ orderOf_dvd_of_pow_eq_one hxQ1) ha₀_lt)
        have hy_iff : x s' ^ a₀ * y' ∈ G_ (cut (w₀ + 1)) ↔ ∀ r, a r = 0 := by
          refine ⟨fun hmem ↦ ?_, fun ha0 ↦ ?_⟩
          · have hmem_s1 : x s' ^ a₀ ∈ G_ (s + 1) := by
              simpa [mul_assoc] using (G_ (s + 1)).mul_mem
                (hGanti (by omega : s + 1 ≤ cut (w₀ + 1)) hcut_t hmem) ((G_ (s + 1)).inv_mem hy')
            have ha₀0 : a₀ = 0 := ha₀_eq.mp hmem_s1
            have hy'cut : y' ∈ G_ (cut (w₀ + 1)) := by simpa [ha₀0] using hmem
            intro r; by_cases hrs : r = s' <;> simp [a, hrs, ha₀0, hy'_iff.mp hy'cut r]
          · have ha₀0 : a₀ = 0 := by simpa [a] using ha0 s'
            simpa [ha₀0] using hy'_iff.mpr fun r ↦ by
              by_cases hrs : r = s'
              · rw [hrs]; exact ha'_supp s' (Or.inl (by dsimp [s']; omega))
              · simpa [a, hrs] using ha0 r
        have hxs_Γ : x s' ∈ Subgroup.restrictedLowerPCentralSeries p G w₀ := by
          rw [← hcΓ w₀ ⟨hw₀_ge1, hw₀_lt_N.le⟩]; exact hGanti hs_ge hs_lt_t.le (hx s').1
        have hy'_Γ : y' ∈ Subgroup.restrictedLowerPCentralSeries p G w₀ := by
          rw [← hcΓ w₀ ⟨hw₀_ge1, hw₀_lt_N.le⟩]; exact hGanti (by omega) (by omega : s + 1 ≤ t) hy'
        have hsum_split : ∑ r : Fin t, (a r : F) • b (Pi.single r 1) =
            (a₀ : F) • b (Pi.single s' 1) + ∑ r : Fin t, (a' r : F) • b (Pi.single r 1) := by
          have ha's : a' s' = 0 := ha'_supp s' (Or.inl (by dsimp [s']; omega))
          have hterm : ∀ r ∈ (Finset.univ : Finset (Fin t)), (a r : F) • b (Pi.single r 1) =
              (if r = s' then (a₀ : F) • b (Pi.single s' 1) else 0) +
                (a' r : F) • b (Pi.single r 1) := fun r _ ↦ by
            by_cases hrs : r = s' <;> simp [a, hrs, ha's]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
        refine ⟨a, fun r ↦ by by_cases hrs : r = s' <;> simp [a, hrs, ha₀_lt, ha'_lt r],
          ha_supp, hy_iff, ?_⟩
        rw [show (single (x s' ^ a₀ * y') (1 : F) - 1) -
            ∑ r : Fin t, (a r : F) • b (Pi.single r 1) =
          ((single (x s' ^ a₀) (1 : F) - 1) - (a₀ : F) • b (Pi.single s' 1)) +
            ((single y' (1 : F) - 1) - ∑ r : Fin t, (a' r : F) • b (Pi.single r 1)) +
            (single (x s' ^ a₀) (1 : F) - 1) * (single y' (1 : F) - 1) by
          rw [hsum_split]; simp only [sub_mul, mul_sub, one_mul, mul_one, single_mul_single]; abel]
        refine add_mem (add_mem ?_ hy'_diff) (Ideal.pow_le_pow_right (by omega : w₀ + 1 ≤ w₀ + w₀)
          (ideal_pow_mul_mem (mem_dimensionSubgroup_iff.mp
            (restrictedLowerPCentralSeries_le_dimensionSubgroup G w₀
              ((Subgroup.restrictedLowerPCentralSeries p G w₀).pow_mem hxs_Γ a₀)))
            (mem_dimensionSubgroup_iff.mp
              (restrictedLowerPCentralSeries_le_dimensionSubgroup G w₀ hy'_Γ))))
        rw [hb_coe, jenningsElem_single F hp.one_lt x s']; exact hpow_lin (x s') hxs_Γ a₀
    obtain ⟨a, ha_lt, ha_supp, hg_iff, hg_diff⟩ := hdown_exp (cut w₀) le_rfl hcut_le g
      (by rwa [hcΓ w₀ ⟨hw₀_ge1, hw₀_lt_N.le⟩])
    have hsum_I : ∑ r : Fin t, (a r : F) • b (Pi.single r 1) ∈ (I ^ (w₀ + 1)).restrictScalars F :=
      by simpa using sub_mem (Ideal.pow_le_pow_right (by omega : w₀ + 1 ≤ n)
        (mem_dimensionSubgroup_iff.mp hg)) hg_diff
    rw [← hspan_eq (w₀ + 1)] at hsum_I
    have ha_zero : ∀ r : Fin t, a r = 0 := fun r₀ ↦ by
      by_cases hr₀ : cut w₀ ≤ r₀.val ∧ r₀.val < cut (w₀ + 1)
      · have hwr₀ : w r₀ = w₀ := (hw_iff w₀ hw₀_ge1 hw₀_lt_N r₀).mpr hr₀
        let e₀ : Fin t → Fin p := Pi.single r₀ (1 : Fin p)
        have hrepr0 : b.repr (∑ r : Fin t, (a r : F) • b (Pi.single r 1)) e₀ = 0 := by
          refine Submodule.span_induction (p := fun z _ ↦ b.repr z e₀ = 0) ?_ (by simp)
            (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun c _ _ h1 ↦ by simp [h1]) hsum_I
          rintro _ ⟨e, he_wt, rfl⟩
          have hne : e ≠ e₀ := fun h ↦ by
            rw [Set.mem_ofPred_eq] at he_wt
            have heval : ∑ r : Fin t, (e₀ r).val * w r = w₀ := by
              rw [Finset.sum_eq_single r₀]
              · simp [e₀, Nat.mod_eq_of_lt hp.one_lt, hwr₀]
              · intro r _ hr; simp [e₀, Pi.single_eq_of_ne hr]
              · simp
            rw [h, heval] at he_wt; omega
          simp [b.repr_self, Finsupp.single_eq_of_ne hne.symm]
        have hrepr_val : b.repr (∑ r : Fin t, (a r : F) • b (Pi.single r 1)) e₀ = (a r₀ : F) := by
          rw [← b.coord_apply, map_sum]; simp_rw [map_smul, b.coord_apply, b.repr_self]
          rw [Finset.sum_eq_single r₀]
          · simp [e₀]
          · intro r _ hr
            have hne : (Pi.single r (1 : Fin p) : Fin t → Fin p) ≠ e₀ := fun heq ↦ by
              have h1 := congrFun heq r
              simp only [e₀, Pi.single_eq_same, Pi.single_eq_of_ne hr] at h1
              exact (by simp [Nat.mod_eq_of_lt hp.one_lt] : ((1 : Fin p) : ℕ) ≠ ((0 : Fin p) : ℕ))
                (congrArg Fin.val h1)
            rw [Finsupp.single_eq_of_ne hne.symm, smul_zero]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        exact Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff F p _).mp
          (hrepr_val.symm.trans hrepr0)) (ha_lt r₀)
      · exact ha_supp r₀ (by omega)
    exact hg_not_succ (by rw [← hcΓ (w₀ + 1) ⟨by omega, hw₀_lt_N⟩]; exact hg_iff.mpr ha_zero)

/-- **Jennings' PBW basis theorem** (Passman, Ch. 11):
over a field $F$ of prime characteristic $p$ and for any finite $p$-group $G$, refining the
terminating Zassenhaus series produces elements $x_1, \dots, x_t \in G$ with nondecreasing weights
$w_1 \le \dots \le w_t$ ($x_r \in \Gamma_{w_r}(G) \setminus \Gamma_{w_r + 1}(G)$) such that the
ordered products $\eta(e) = \prod_{r=1}^t (x_r - 1)^{e_r}$ ($0 \le e_r < p$) form an $F$-basis
of $F[G]$ filtering the augmentation ideal powers $\Delta_F(G)^m = \mathrm{span}_F\{\eta(e) \mid
\sum_r e_r w_r \ge m\}$, and $|\Gamma_{w_0}(G)/\Gamma_{w_0+1}(G)| = p^{\#\{r \mid w_r = w_0\}}$. -/
theorem exists_jenningsBasis (F : Type*) [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]
    (G : Type*) [Group G] [Finite G] (hG : IsPGroup p G) :
    ∃ (t : ℕ) (x : Fin t → G) (w : Fin t → ℕ)
      (b : Module.Basis (Fin t → Fin p) F (MonoidAlgebra F G)),
      Monotone w ∧
      (∀ r : Fin t, 1 ≤ w r ∧
        x r ∈ Subgroup.restrictedLowerPCentralSeries p G (w r) ∧
        x r ∉ Subgroup.restrictedLowerPCentralSeries p G (w r + 1)) ∧
      (∀ e : Fin t → Fin p,
        b e = ((List.finRange t).map fun r ↦ (single (x r) (1 : F) - 1) ^ (e r).val).prod) ∧
      (∀ m : ℕ,
        Submodule.span F (b '' { e : Fin t → Fin p | m ≤ ∑ r : Fin t, (e r).val * w r }) =
          ((RingHom.ker (MonoidAlgebra.augmentation F G)) ^ m).restrictScalars F) ∧
      (∀ w₀ : ℕ, 1 ≤ w₀ →
        Nat.card (↥(Subgroup.restrictedLowerPCentralSeries p G w₀) ⧸
          (Subgroup.restrictedLowerPCentralSeries p G (w₀ + 1)).subgroupOf _) =
          p ^ (Finset.univ.filter fun r : Fin t ↦ w r = w₀).card) :=
  (jenningsBasis_and_dim_aux F G hG).1

/-- **Jennings' dimension-subgroup equality**: for any finite $p$-group $G$ over a field $F$ of
characteristic $p$, $D_n(F[G]) = \Gamma_n(G)$ for every $n \in \mathbb{N}$. -/
theorem dimensionSubgroup_eq_restrictedLowerPCentralSeries (F : Type*) [Field F] {p : ℕ}
    [CharP F p] [Fact p.Prime] (G : Type*) [Group G] [Finite G] (hG : IsPGroup p G) (n : ℕ) :
    dimensionSubgroup F G n = Subgroup.restrictedLowerPCentralSeries p G n :=
  (jenningsBasis_and_dim_aux F G hG).2 n

end JenningsPBW

end MonoidAlgebra

end
