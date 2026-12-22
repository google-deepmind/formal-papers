module

public import Mathlib.GroupTheory.IsSubnormal
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.Commutator.ThreeSubgroups
import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Nilpotent
import TauCeti.GroupTheory.Nilpotent.LowerCentralSeries

/-!
# Hall's Nilpotency Criterion, Cross-Commutators, Self-Centralizing Normals, and Baer's Theorem

Building on `TauCeti` (`Subgroup.normal_upperCentralSeriesStep`,
`TauCeti.lt_upperCentralSeriesStep`, `TauCeti.commutator_normalClosure_singleton_le`,
`TauCeti.commutator_closure_closure_le`, `Subgroup.pLowerCentralSeries`,
`IsPGroup.exists_pLowerCentralSeries_eq_bot`) and `PaperLib`
(`PaperLib.GroupTheory.Commutator.ThreeSubgroups`,
`PaperLib.GroupTheory.Subgroup.ChiefSeries`,
`PaperLib.GroupTheory.QuotientGroup.CentralQuotient`), this module establishes quantitative and
qualitative central-series structure theorems for general groups:

1. **Philip Hall's nilpotency criterion (1958)**: derived-series vanishing when
   $\mathrm{cl}(G) \le 2^d - 1$, quantitative bound $\mathrm{cl}(G) \le \binom{c + 1}{2}(k - 1) + c$
   from $\gamma_c(N) = \{1\}$ and $\gamma_k(G / [N, N]) = \{1\}$, and nilpotency of $G$ from
   nilpotency of $N \trianglelefteq G$ and $G / [N, N]$.
2. **Upper-central intersections, subnormality, and self-centralizing normals**:
   $H \cap Z(G) = \{1\} \implies H \cap Z_k(G) = \{1\}$, subnormality via $L \vee Z_i(G)$, and
   self-centralization $C_G(A) = A$ (plus Zorn existence) of maximal commutative normal subgroups.
3. **Baer's finiteness theorem (1945) and $H_3(\mathbb{Z})$ witnesses**: finiteness of $[K, G]$
   from finite $K / (K \cap Z(G))$ and $G / C_G(K)$, finiteness of $\gamma_k(G)$ from finite
   $G / Z_k(G)$, and class-$2$ degree-$1$/$2$ separation on `TauCeti.HeisenbergGroup ℤ`.

## Main declarations

* `Subgroup.derivedSeries_eq_bot_of_nilpotencyClass_le`,
  `Subgroup.lowerCentralSeries_eq_bot_of_normal_of_quotient_commutator`,
  `Group.nilpotencyClass_le_of_lowerCentralSeries_normal_of_quotient_commutator`,
  `Group.isNilpotent_of_normal_of_quotient_commutator`
* `Subgroup.inf_upperCentralSeries_eq_bot_of_inf_center_eq_bot`, `Subgroup.inf_center_eq_bot_iff`,
  `Subgroup.isSubnormal_of_isNilpotent`,
  `Subgroup.centralizer_eq_self_of_maximal_normal_isMulCommutative`,
  `Group.IsNilpotent.exists_normal_isMulCommutative_centralizer_eq_self`
* `Subgroup.finite_commutator_top_of_finite_quotient_center_centralizer`,
  `Subgroup.finite_lowerCentralSeries_of_finite_quotient_upperCentralSeries`,
  `Subgroup.finite_lowerCentralSeries_of_index_upperCentralSeries_ne_zero`,
  `TauCeti.HeisenbergGroup.zAxisMulEquivInt`, `TauCeti.HeisenbergGroup.quotientCenterIntMulEquiv`,
  `TauCeti.HeisenbergGroup.nilpotencyClass_int`
-/

public section

open scoped commutatorElement IsMulCommutative

/-! ### 1. Derived-Series Nilpotency-Class Bound and Philip Hall's Nilpotency Criterion -/

section HallNilpotencyCriterion

variable {G : Type*} [Group G]

/-- If $G$ is a nilpotent group of nilpotency class at most $2^d - 1$, then its $d$-th derived
subgroup vanishes: $G^{(d)} = \{1\}$. -/
theorem Subgroup.derivedSeries_eq_bot_of_nilpotencyClass_le [Group.IsNilpotent G] {d : ℕ}
    (h : Group.nilpotencyClass G ≤ 2 ^ d - 1) :
    Subgroup.derivedSeries G d = ⊥ :=
  Subgroup.derivedSeries_eq_bot_of_lowerCentralSeries_eq_bot
    Subgroup.lowerCentralSeries_nilpotencyClass h

private def iterCommTop (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | t + 1 => ⁅iterCommTop H t, (⊤ : Subgroup G)⁆

private lemma iterCommTop_zero (H : Subgroup G) : iterCommTop H 0 = H := rfl

private lemma iterCommTop_succ (H : Subgroup G) (t : ℕ) :
    iterCommTop H (t + 1) = ⁅iterCommTop H t, (⊤ : Subgroup G)⁆ := rfl

namespace Subgroup

private instance instNormalIterCommTop (H : Subgroup G) [H.Normal] (t : ℕ) :
    (iterCommTop H t).Normal := by
  induction t with
  | zero => exact ‹H.Normal›
  | succ t _ => rw [iterCommTop_succ]; exact Subgroup.commutator_normal (iterCommTop H t) ⊤

end Subgroup

private lemma iterCommTop_mono_left {A B : Subgroup G} (h : A ≤ B) (t : ℕ) :
    iterCommTop A t ≤ iterCommTop B t := by
  induction t with
  | zero => exact h
  | succ _ ih => exact Subgroup.commutator_mono_left ih

private lemma iterCommTop_sup (A B : Subgroup G) (t : ℕ) :
    iterCommTop (A ⊔ B) t = iterCommTop A t ⊔ iterCommTop B t := by
  induction t with
  | zero => rfl
  | succ _ ih =>
    rw [iterCommTop_succ, ih, Subgroup.commutator_sup_right, iterCommTop_succ, iterCommTop_succ]

private lemma iterCommTop_add (H : Subgroup G) (a b : ℕ) :
    iterCommTop H (a + b) = iterCommTop (iterCommTop H a) b := by
  induction b with
  | zero => rfl
  | succ _ ih => rw [Nat.add_succ, iterCommTop_succ, iterCommTop_succ, ih]

private lemma iterCommTop_comm_succ (H : Subgroup G) (t : ℕ) :
    iterCommTop ⁅H, (⊤ : Subgroup G)⁆ t = iterCommTop H (t + 1) := by
  rw [Nat.add_comm t 1, iterCommTop_add, iterCommTop_succ, iterCommTop_zero]

private lemma iterCommTop_le_self_of_normal (H : Subgroup G) [H.Normal] (t : ℕ) :
    iterCommTop H t ≤ H := by
  induction t with
  | zero => exact le_rfl
  | succ _ ih =>
    exact (Subgroup.commutator_mono_left ih).trans
      (Subgroup.le_normalizer_iff_commutator_le_left.mp Subgroup.le_normalizer_of_normal)

private lemma iterCommTop_top_eq_lowerCentralSeries (t : ℕ) :
    iterCommTop (⊤ : Subgroup G) t = (⊤ : Subgroup G).lowerCentralSeries t := by
  induction t with
  | zero => rfl
  | succ _ ih => rw [iterCommTop_succ, Subgroup.lowerCentralSeries_succ, ih]

private lemma commutator_commutator_top_le_sup (A B : Subgroup G) [A.Normal] [B.Normal] :
    ⁅⁅A, B⁆, (⊤ : Subgroup G)⁆ ≤ ⁅⁅A, (⊤ : Subgroup G)⁆, B⁆ ⊔ ⁅A, ⁅B, (⊤ : Subgroup G)⁆⁆ := by
  refine TauCeti.commutator_commutator_le_of_rotate ?_ ?_
  · rw [Subgroup.commutator_comm ⁅B, (⊤ : Subgroup G)⁆ A]; exact le_sup_right
  · rw [Subgroup.commutator_comm (⊤ : Subgroup G) A]; exact le_sup_left

private lemma iterCommTop_commutator_le {A B L : Subgroup G} [A.Normal] [B.Normal] [L.Normal]
    (m n : ℕ) (hAB_a : ⁅iterCommTop A (m + 1), B⁆ ≤ L)
    (hAB_b : ⁅A, iterCommTop B (n + 1)⁆ ≤ L) :
    iterCommTop ⁅A, B⁆ (m + n + 1) ≤ L := by
  induction hs : m + n using Nat.strong_induction_on generalizing A B m n with
  | ind s ih =>
    rw [Nat.add_comm s 1, iterCommTop_add]
    refine (iterCommTop_mono_left (commutator_commutator_top_le_sup A B) s).trans ?_
    rw [iterCommTop_sup]
    refine sup_le ?_ ?_
    · rcases m with _ | m'
      · exact (iterCommTop_mono_left hAB_a s).trans (iterCommTop_le_self_of_normal L _)
      · have h1 : ⁅iterCommTop ⁅A, (⊤ : Subgroup G)⁆ (m' + 1), B⁆ ≤ L := by
          rwa [iterCommTop_comm_succ]
        have h2 : ⁅⁅A, (⊤ : Subgroup G)⁆, iterCommTop B (n + 1)⁆ ≤ L :=
          (Subgroup.commutator_mono_left (iterCommTop_le_self_of_normal A 1)).trans hAB_b
        have hres := ih (m' + n) (by omega) m' n h1 h2 rfl
        rwa [show m' + n + 1 = s by omega] at hres
    · rcases n with _ | n'
      · exact (iterCommTop_mono_left hAB_b s).trans (iterCommTop_le_self_of_normal L _)
      · have h1 : ⁅iterCommTop A (m + 1), ⁅B, (⊤ : Subgroup G)⁆⁆ ≤ L :=
          (Subgroup.commutator_mono_right (iterCommTop_le_self_of_normal B 1)).trans hAB_a
        have h2 : ⁅A, iterCommTop ⁅B, (⊤ : Subgroup G)⁆ (n' + 1)⁆ ≤ L := by
          rwa [iterCommTop_comm_succ]
        have hres := ih (m + n') (by omega) m n' h1 h2 rfl
        rwa [show m + n' + 1 = s by omega] at hres

private lemma hall_step {N : Subgroup G} [N.Normal] {k : ℕ} (hk1 : 1 ≤ k)
    (hQ : (⊤ : Subgroup G).lowerCentralSeries k ≤ ⁅N, N⁆) (r : ℕ) :
    iterCommTop (N.lowerCentralSeries r) ((r + 1) * (k - 1) + 1) ≤
      N.lowerCentralSeries (r + 1) := by
  have hk_top : iterCommTop N k ≤ N.lowerCentralSeries 1 := by
    rw [← iterCommTop_top_eq_lowerCentralSeries] at hQ
    exact (iterCommTop_mono_left le_top k).trans hQ
  induction r with
  | zero =>
    rw [Subgroup.lowerCentralSeries_zero, show (0 + 1) * (k - 1) + 1 = k by omega]; exact hk_top
  | succ r ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    obtain ⟨q, hq⟩ : ∃ q, k - 1 = q := ⟨k - 1, rfl⟩
    rw [show (r + 1 + 1) * (k - 1) + 1 = ((r + 1) * q) + q + 1 by rw [hq]; ring]
    have h1 : ⁅iterCommTop (N.lowerCentralSeries r) ((r + 1) * q + 1), N⁆ ≤
        N.lowerCentralSeries (r + 1 + 1) := by
      rw [← hq, Subgroup.lowerCentralSeries_succ]; exact Subgroup.commutator_mono_left ih
    have h2 : ⁅N.lowerCentralSeries r, iterCommTop N (q + 1)⁆ ≤
        N.lowerCentralSeries (r + 1 + 1) := by
      rw [show q + 1 = k by omega]
      exact (Subgroup.commutator_mono_right hk_top).trans
        (Subgroup.commutator_lowerCentralSeries_le N r 1)
    exact iterCommTop_commutator_le ((r + 1) * q) q h1 h2

private lemma hall_chain {N : Subgroup G} [N.Normal] {k : ℕ} (hk1 : 1 ≤ k)
    (hQ : (⊤ : Subgroup G).lowerCentralSeries k ≤ ⁅N, N⁆) {c : ℕ} (hc1 : 1 ≤ c) :
    (⊤ : Subgroup G).lowerCentralSeries ((c + 1).choose 2 * (k - 1) + c) ≤
      N.lowerCentralSeries c := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  clear hc1
  induction m with
  | zero =>
    have hidx : Nat.choose (0 + 1 + 1) 2 * (k - 1) + (0 + 1) = k := by
      change 1 * (k - 1) + 1 = k; omega
    rw [hidx, Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]; exact hQ
  | succ m ih =>
    have hchoose : Nat.choose ((m + 1 + 1) + 1) 2 = (m + 1 + 1) + Nat.choose (m + 1 + 1) 2 := by
      simpa using Nat.choose_succ_succ' (m + 1 + 1) 1
    have hidx : Nat.choose (m + 1 + 1 + 1) 2 * (k - 1) + (m + 1 + 1) =
        (Nat.choose (m + 1 + 1) 2 * (k - 1) + (m + 1)) + ((m + 1 + 1) * (k - 1) + 1) := by
      rw [hchoose]; ring
    rw [← iterCommTop_top_eq_lowerCentralSeries, hidx, iterCommTop_add,
      iterCommTop_top_eq_lowerCentralSeries]
    exact (iterCommTop_mono_left ih _).trans (hall_step hk1 hQ (m + 1))

/-- **Philip Hall's Nilpotency Criterion (quantitative lower-central form)**: if
$N \trianglelefteq G$ is a normal subgroup with $\gamma_c(N) = \{1\}$ ($c \ge 1$) and the quotient
$G / [N, N]$ satisfies $\gamma_k(G / [N, N]) = \{1\}$ ($k \ge 1$), then $\gamma_M(G) = \{1\}$ for
$M = \binom{c + 1}{2}(k - 1) + c$. -/
theorem Subgroup.lowerCentralSeries_eq_bot_of_normal_of_quotient_commutator
    {N : Subgroup G} [N.Normal] {c k : ℕ} (hc1 : 1 ≤ c) (hk1 : 1 ≤ k)
    (hN : N.lowerCentralSeries c = ⊥)
    (hQ : (⊤ : Subgroup (G ⧸ ⁅N, N⁆)).lowerCentralSeries k = ⊥) :
    (⊤ : Subgroup G).lowerCentralSeries ((c + 1).choose 2 * (k - 1) + c) = ⊥ := by
  have hQ' : (⊤ : Subgroup G).lowerCentralSeries k ≤ ⁅N, N⁆ := by
    rw [← QuotientGroup.ker_mk' ⁅N, N⁆, ← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective ⁅N, N⁆)]
    exact hQ
  exact le_bot_iff.mp ((hall_chain hk1 hQ' hc1).trans_eq hN)

/-- Nilpotency conclusion from the quantitative hypotheses of Philip Hall's nilpotency criterion:
if $N \trianglelefteq G$ satisfies $\gamma_c(N) = \{1\}$ ($c \ge 1$) and
$\gamma_k(G / [N, N]) = \{1\}$ ($k \ge 1$), then $G$ is nilpotent. -/
theorem Group.isNilpotent_of_lowerCentralSeries_normal_of_quotient_commutator
    {N : Subgroup G} [N.Normal] {c k : ℕ} (hc1 : 1 ≤ c) (hk1 : 1 ≤ k)
    (hN : N.lowerCentralSeries c = ⊥)
    (hQ : (⊤ : Subgroup (G ⧸ ⁅N, N⁆)).lowerCentralSeries k = ⊥) :
    Group.IsNilpotent G :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr
    ⟨_, Subgroup.lowerCentralSeries_eq_bot_of_normal_of_quotient_commutator hc1 hk1 hN hQ⟩

/-- **Philip Hall's Nilpotency Class Bound**: if $N \trianglelefteq G$ is a normal subgroup with
$\gamma_c(N) = \{1\}$ ($c \ge 1$) and $\gamma_k(G / [N, N]) = \{1\}$ ($k \ge 1$), then
$\mathrm{cl}(G) \le \binom{c + 1}{2}(k - 1) + c$. -/
theorem Group.nilpotencyClass_le_of_lowerCentralSeries_normal_of_quotient_commutator
    {N : Subgroup G} [N.Normal] {c k : ℕ} (hc1 : 1 ≤ c) (hk1 : 1 ≤ k)
    (hN : N.lowerCentralSeries c = ⊥)
    (hQ : (⊤ : Subgroup (G ⧸ ⁅N, N⁆)).lowerCentralSeries k = ⊥) :
    Group.nilpotencyClass G ≤ (c + 1).choose 2 * (k - 1) + c := by
  have : Group.IsNilpotent G :=
    Group.isNilpotent_of_lowerCentralSeries_normal_of_quotient_commutator hc1 hk1 hN hQ
  exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
    (Subgroup.lowerCentralSeries_eq_bot_of_normal_of_quotient_commutator hc1 hk1 hN hQ)

/-- **Philip Hall's Nilpotency Criterion (1958)**: if $N \trianglelefteq G$ is a normal nilpotent
subgroup such that $G / [N, N]$ is nilpotent, then $G$ is nilpotent. -/
theorem Group.isNilpotent_of_normal_of_quotient_commutator
    (N : Subgroup G) [N.Normal] [Group.IsNilpotent N] [Group.IsNilpotent (G ⧸ ⁅N, N⁆)] :
    Group.IsNilpotent G := by
  obtain ⟨c₀, hc₀⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries N).mp ‹Group.IsNilpotent N›
  obtain ⟨k₀, hk₀⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp ‹Group.IsNilpotent (G ⧸ ⁅N, N⁆)›
  exact Group.isNilpotent_of_lowerCentralSeries_normal_of_quotient_commutator
    (Nat.succ_pos c₀) (Nat.succ_pos k₀)
    (le_bot_iff.mp ((N.lowerCentralSeries_antitone (Nat.le_succ c₀)).trans_eq hc₀))
    (le_bot_iff.mp (((⊤ : Subgroup (G ⧸ ⁅N, N⁆)).lowerCentralSeries_antitone
      (Nat.le_succ k₀)).trans_eq hk₀))

end HallNilpotencyCriterion

/-! ### 2. Upper-Central Intersections, Subnormality, and Self-Centralizing Normal Subgroups -/

section UpperCentralAndSelfCentralizing

variable {G : Type*} [Group G]

/-- If a normal subgroup $H \trianglelefteq G$ intersects the center trivially
($H \cap Z(G) = \{1\}$), then $H \cap Z_k(G) = \{1\}$ for every $k \in \mathbb{N}$. -/
theorem Subgroup.inf_upperCentralSeries_eq_bot_of_inf_center_eq_bot {H : Subgroup G} [H.Normal]
    (hH : H ⊓ Subgroup.center G = ⊥) (k : ℕ) :
    H ⊓ Subgroup.upperCentralSeries G k = ⊥ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [eq_bot_iff]
    rintro x ⟨hxH, hxZ⟩
    have hx_cent : x ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦ by
      have hcH : ⁅x, g⁆ ∈ H :=
        (Subgroup.le_normalizer_iff_commutator_le_left.mp Subgroup.le_normalizer_of_normal)
          (Subgroup.commutator_mem_commutator hxH (Subgroup.mem_top g))
      have hcZ : ⁅x, g⁆ ∈ Subgroup.upperCentralSeries G k :=
        Subgroup.mem_upperCentralSeries_succ_iff.mp hxZ g
      exact (commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp (ih ▸ ⟨hcH, hcZ⟩))).symm
    exact hH ▸ ⟨hxH, hx_cent⟩

/-- In a nilpotent group $G$, a normal subgroup $H \trianglelefteq G$ intersects the center
trivially if and only if $H = \{1\}$. -/
@[simp, grind =]
theorem Subgroup.inf_center_eq_bot_iff [Group.IsNilpotent G] {H : Subgroup G} [H.Normal] :
    H ⊓ Subgroup.center G = ⊥ ↔ H = ⊥ :=
  ⟨not_imp_not.mp Group.IsNilpotent.inf_center_ne_bot_of_normal, fun h ↦ by simp [h]⟩

/-- Every subgroup $L \le G$ of a nilpotent group $G$ is subnormal in $G$ (witnessed by the
ascending chain $L \vee Z_i(G)$). -/
theorem Subgroup.isSubnormal_of_isNilpotent [Group.IsNilpotent G] (L : Subgroup G) :
    L.IsSubnormal := by
  rw [Subgroup.IsSubnormal.isSubnormal_iff]
  refine ⟨Group.nilpotencyClass G, fun i ↦ L ⊔ Subgroup.upperCentralSeries G i,
    fun i j hij ↦ sup_le_sup_left (Subgroup.upperCentralSeries_mono G hij) L, fun i ↦ ?_,
    by simp, ?_⟩
  · refine Subgroup.normal_subgroupOf_of_le_normalizer (sup_le (le_sup_left.trans le_normalizer) ?_)
    dsimp only
    rw [Subgroup.le_normalizer_iff_commutator_le_right]
    exact (Subgroup.commutator_mono_right le_top).trans
      ((Subgroup.commutator_upperCentralSeries_top_le G i).trans le_sup_right)
  · dsimp only
    rw [Subgroup.upperCentralSeries_nilpotencyClass, sup_top_eq]

/-- **Self-centralization of maximal commutative normal subgroups**: in a nilpotent group $G$, if
$A \trianglelefteq G$ is a commutative normal subgroup such that every commutative normal subgroup
$B \trianglelefteq G$ containing $A$ equals $A$, then $C_G(A) = A$. -/
theorem Subgroup.centralizer_eq_self_of_maximal_normal_isMulCommutative [Group.IsNilpotent G]
    {A : Subgroup G} [A.Normal] [IsMulCommutative A]
    (hmax : ∀ B : Subgroup G, B.Normal → IsMulCommutative B → A ≤ B → B = A) :
    Subgroup.centralizer (A : Set G) = A := by
  have hAC : A ≤ Subgroup.centralizer (A : Set G) := Subgroup.le_centralizer A
  by_contra hne
  let C := Subgroup.centralizer (A : Set G)
  have _ : (Subgroup.upperCentralSeriesStep A).Normal := Subgroup.normal_upperCentralSeriesStep A
  let π := QuotientGroup.mk' A
  have hCU_ne : (C ⊓ Subgroup.upperCentralSeriesStep A).map π ≠ ⊥ := by
    have hC_map_ne : C.map π ≠ ⊥ := fun hbot ↦ by
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
      exact hne (le_antisymm hbot hAC)
    have : (C.map π).Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective A)
    have hinf_ne : C.map π ⊓ Subgroup.center (G ⧸ A) ≠ ⊥ :=
      Group.IsNilpotent.inf_center_ne_bot_of_normal hC_map_ne
    intro hbot
    apply hinf_ne
    rw [eq_bot_iff]
    rintro _ ⟨⟨c, hcC, rfl⟩, hcZ⟩
    have hcU : c ∈ Subgroup.upperCentralSeriesStep A := by
      rwa [Subgroup.upperCentralSeriesStep_eq_comap_center]
    exact hbot ▸ Subgroup.mem_map_of_mem π ⟨hcC, hcU⟩
  obtain ⟨⟨_, c, ⟨hcC, hcU⟩, rfl⟩, hq1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hCU_ne
  have hc_not_A : c ∉ A := fun hcA ↦ hq1 (Subtype.ext ((QuotientGroup.eq_one_iff c).mpr hcA))
  have hqZ : π c ∈ Subgroup.center (G ⧸ A) := by
    rwa [Subgroup.upperCentralSeriesStep_eq_comap_center] at hcU
  let B : Subgroup G := Subgroup.comap π (Subgroup.zpowers (π c))
  have hB_eq : B = A ⊔ Subgroup.zpowers c := by
    refine le_antisymm (fun x hx ↦ ?_) (sup_le (QuotientGroup.le_comap_mk' A _) ?_)
    · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hdiff : x * (c ^ n)⁻¹ ∈ A := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          QuotientGroup.mk_zpow]
        change π x * (π c ^ n)⁻¹ = 1; rw [hn, mul_inv_cancel]
      rw [show x = (x * (c ^ n)⁻¹) * c ^ n by group]
      exact mul_mem (Subgroup.mem_sup_left hdiff)
        (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers c n))
    · rw [Subgroup.zpowers_le]; exact Subgroup.mem_zpowers (π c)
  have _ : (Subgroup.zpowers (π c)).Normal :=
    Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hqZ)
  have hB_comm : IsMulCommutative B := by
    rw [← Subgroup.le_centralizer_iff_isMulCommutative]
    refine hB_eq ▸ sup_le (fun a ha b hb ↦ ?_) (Subgroup.zpowers_le.mpr fun b hb ↦ ?_)
    · have hsub : A ⊔ Subgroup.zpowers c ≤ Subgroup.centralizer ({a} : Set G) := sup_le
        (fun a' ha' _ hy ↦ by
          rw [Set.mem_singleton_iff.mp hy]; exact Subgroup.le_centralizer A ha' a ha)
        (Subgroup.zpowers_le.mpr fun _ hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact hcC a ha)
      exact (hsub hb a rfl).symm
    · have hsub : A ⊔ Subgroup.zpowers c ≤ Subgroup.centralizer ({c} : Set G) := sup_le
        (fun a ha _ hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact (hcC a ha).symm)
        (fun z hz _ hy ↦ by
          rw [Set.mem_singleton_iff.mp hy]; obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
          exact Commute.zpow_right (Commute.refl c) n)
      exact (hsub hb c rfl).symm
  have hBA : B = A := hmax B inferInstance hB_comm (hB_eq ▸ le_sup_left)
  exact hc_not_A (hBA ▸ hB_eq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers c))

/-- Every nilpotent group $G$ possesses a commutative normal subgroup $A \trianglelefteq G$ that is
self-centralizing ($C_G(A) = A$). -/
theorem Group.IsNilpotent.exists_normal_isMulCommutative_centralizer_eq_self
    [Group.IsNilpotent G] :
    ∃ A : Subgroup G, A.Normal ∧ IsMulCommutative A ∧ Subgroup.centralizer (A : Set G) = A := by
  let S : Set (Subgroup G) := {H | H.Normal ∧ IsMulCommutative H}
  obtain ⟨A, -, hAmax⟩ := zorn_le_nonempty₀ S (fun c hcS hchain y hyc ↦ by
    refine ⟨⨆ H : c, (H : Subgroup G), ⟨?_, ?_⟩,
      fun z hzc ↦ le_iSup (fun H : c ↦ (H : Subgroup G)) ⟨z, hzc⟩⟩
    · rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff]
      refine Subgroup.le_normalizer_iSup_of_commutator_le ⊤
        (fun H : c ↦ (H : Subgroup G)) fun H ↦ ?_
      have : (H : Subgroup G).Normal := (hcS H.property).1
      exact (Subgroup.le_normalizer_iff_commutator_le_right.mp
        Subgroup.le_normalizer_of_normal).trans (le_iSup (fun K : c ↦ (K : Subgroup G)) H)
    · have : Nonempty c := ⟨⟨y, hyc⟩⟩
      have hdir : Directed (· ≤ ·) (fun H : c ↦ (H : Subgroup G)) :=
        hchain.directedOn.directed_val
      refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
      obtain ⟨⟨H₁, hH₁⟩, ha₁⟩ := (Subgroup.mem_iSup_of_directed hdir).mp a.property
      obtain ⟨⟨H₂, hH₂⟩, hb₂⟩ := (Subgroup.mem_iSup_of_directed hdir).mp b.property
      obtain ⟨⟨H₃, hH₃⟩, h13, h23⟩ := hdir ⟨H₁, hH₁⟩ ⟨H₂, hH₂⟩
      have : IsMulCommutative H₃ := (hcS hH₃).2
      exact congrArg (Subtype.val : H₃ → G)
        (mul_comm (⟨a.val, h13 ha₁⟩ : H₃) ⟨b.val, h23 hb₂⟩))
    ⊥ ⟨inferInstance, inferInstance⟩
  have hAnorm : A.Normal := hAmax.prop.1
  have hAcomm : IsMulCommutative A := hAmax.prop.2
  exact ⟨A, hAnorm, hAcomm, Subgroup.centralizer_eq_self_of_maximal_normal_isMulCommutative
    fun B hBn hBc hAB ↦ le_antisymm (hAmax.le_of_ge ⟨hBn, hBc⟩ hAB) hAB⟩

end UpperCentralAndSelfCentralizing

/-! ### 3. Baer's Finiteness Theorem for Upper and Lower Central Series -/

namespace Subgroup

section BaerFiniteness

private lemma commutatorElement_congr_center_centralizer {G : Type*} [Group G] {K : Subgroup G}
    {x₁ x₂ : K} {y₁ y₂ : G}
    (hx : QuotientGroup.leftRel ((Subgroup.center G).subgroupOf K) x₁ x₂)
    (hy : QuotientGroup.leftRel (Subgroup.centralizer (K : Set G)) y₁ y₂) :
    ⁅(x₁ : G), y₁⁆ = ⁅(x₂ : G), y₂⁆ := by
  have hz : (x₁ : G)⁻¹ * (x₂ : G) ∈ Subgroup.center G :=
    Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hx)
  have hc : y₁⁻¹ * y₂ ∈ Subgroup.centralizer (K : Set G) := QuotientGroup.leftRel_apply.mp hy
  have hbc : Commute ((x₁ : G)⁻¹ * (x₂ : G)) y₁ := (Subgroup.mem_center_iff.mp hz y₁).symm
  have had : Commute (x₁ : G) (y₁⁻¹ * y₂) := Subgroup.mem_centralizer_iff.mp hc x₁.val x₁.property
  have hbd : ⁅(x₁ : G)⁻¹ * (x₂ : G), y₁⁻¹ * y₂⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz _).symm
  rw [show (x₂ : G) = (x₁ : G) * ((x₁ : G)⁻¹ * (x₂ : G)) from (mul_inv_cancel_left _ _).symm,
    show y₂ = y₁ * (y₁⁻¹ * y₂) from (mul_inv_cancel_left _ _).symm,
    TauCeti.commutatorElement_mul_mul_eq_mul_of_commute hbc had (hbd ▸ Commute.one_right _), hbd,
    mul_one]

private def centerCentralizerCommutator {G : Type*} [Group G] (K : Subgroup G) :
    (↥K ⧸ (Subgroup.center G).subgroupOf K) × (G ⧸ Subgroup.centralizer (K : Set G)) → G :=
  fun p ↦ Quotient.liftOn₂' p.1 p.2 (fun (x : K) (y : G) ↦ ⁅(x : G), y⁆)
    fun _ _ _ _ hx hy ↦ commutatorElement_congr_center_centralizer hx hy

private lemma range_centerCentralizerCommutator {G : Type*} [Group G] (K : Subgroup G) :
    Set.range (centerCentralizerCommutator K) =
      {c : G | ∃ p ∈ K, ∃ q ∈ (⊤ : Subgroup G), ⁅p, q⁆ = c} := by
  ext c
  refine ⟨?_, ?_⟩
  swap; · rintro ⟨x, hx, y, -, rfl⟩; exact ⟨(Quotient.mk'' ⟨x, hx⟩, Quotient.mk'' y), rfl⟩
  rintro ⟨⟨u, v⟩, rfl⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep u
  obtain ⟨y, rfl⟩ := Quotient.exists_rep v
  exact ⟨x.val, x.property, y, Subgroup.mem_top y, rfl⟩

private lemma closure_range_centerCentralizerCommutator {G : Type*} [Group G] (K : Subgroup G) :
    Subgroup.closure (Set.range (centerCentralizerCommutator K)) = ⁅K, (⊤ : Subgroup G)⁆ := by
  rw [range_centerCentralizerCommutator]; rfl

/-- **Baer's Normal-Commutator Finiteness Lemma**: if $K \trianglelefteq G$ is a normal subgroup
such that both $K / (K \cap Z(G))$ (`↥K ⧸ (Subgroup.center G).subgroupOf K`) and $G / C_G(K)$ are
finite, then $[K, G]$ is finite. -/
theorem finite_commutator_top_of_finite_quotient_center_centralizer
    {G : Type*} [Group G] {K : Subgroup G} [K.Normal]
    [Finite (↥K ⧸ (Subgroup.center G).subgroupOf K)]
    [Finite (G ⧸ Subgroup.centralizer (K : Set G))] :
    Finite ↥⁅K, (⊤ : Subgroup G)⁆ := by
  classical
  let ZK : Subgroup K := (Subgroup.center G).subgroupOf K
  have hZK_le : ZK ≤ Subgroup.center K := fun x hx ↦ Subgroup.mem_center_iff.mpr fun y ↦
    Subtype.ext (Subgroup.mem_center_iff.mp (Subgroup.mem_subgroupOf.mp hx) y.val)
  have : ZK.Normal := Subgroup.normal_of_le_center hZK_le
  have : Finite (↥K ⧸ Subgroup.center K) := Finite.of_surjective
    (QuotientGroup.map ZK (Subgroup.center K) (MonoidHom.id K) (by simpa using hZK_le)) fun q ↦ by
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨k, rfl⟩
  have : Finite ↥(_root_.commutator K) := Subgroup.instFiniteCommutatorOfFiniteQuotientCenter
  let D : Subgroup G := ⁅K, K⁆
  have hD_eq : (_root_.commutator K).map K.subtype = D := by
    rw [_root_.commutator_def, Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
  have : Finite ↥D := by
    rw [← hD_eq]
    exact Finite.of_surjective
      (fun x : ↥(_root_.commutator K) ↦
        (⟨K.subtype x.val, x.val, x.property, rfl⟩ : ↥((_root_.commutator K).map K.subtype)))
      fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
  have : D.Normal := Subgroup.commutator_normal K K
  let πD := QuotientGroup.mk' D
  let Q : Subgroup (G ⧸ D) := ⁅K, (⊤ : Subgroup G)⁆.map πD
  have hQ_eq : Q = Subgroup.closure (πD '' Set.range (centerCentralizerCommutator K)) := by
    change ⁅K, (⊤ : Subgroup G)⁆.map πD = _
    rw [← closure_range_centerCentralizerCommutator K, MonoidHom.map_closure]
  have : Finite ↥(πD '' Set.range (centerCentralizerCommutator K)) :=
    Set.Finite.to_subtype ((Set.finite_range (centerCentralizerCommutator K)).image πD)
  have : Group.FG ↥Q := hQ_eq ▸ inferInstance
  have hKG_le_K : ⁅K, (⊤ : Subgroup G)⁆ ≤ K :=
    Subgroup.le_normalizer_iff_commutator_le_left.mp Subgroup.le_normalizer_of_normal
  have hQ_comm : IsMulCommutative ↥Q := by
    rw [← Subgroup.commutator_self_eq_bot_iff, ← Subgroup.map_commutator, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
    exact Subgroup.commutator_mono hKG_le_K hKG_le_K
  let _ : CommGroup ↥Q := { (inferInstance : Group ↥Q) with mul_comm := mul_comm }
  let _ : Fintype (↥K ⧸ ZK) := Fintype.ofFinite (↥K ⧸ ZK)
  set m := Fintype.card (↥K ⧸ ZK)
  have hpow_gen : ∀ x ∈ K, ∀ g : G, (πD ⁅x, g⁆) ^ m = 1 := fun x hx g ↦ by
    have hxm_ZK : (⟨x, hx⟩ : K) ^ m ∈ ZK := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact pow_card_eq_one
    have hxm_Z : x ^ m ∈ Subgroup.center G := Subgroup.mem_subgroupOf.mp hxm_ZK
    have hxg_K : ⁅x, g⁆ ∈ K := hKG_le_K (Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g))
    have hcomm_x : Commute (πD x) ⁅πD x, πD g⁆ := by
      rw [← map_commutatorElement]
      exact QuotientGroup.commute_mk_iff.mpr (Subgroup.commutator_mem_commutator hx hxg_K)
    rw [map_commutatorElement, hcomm_x.commutatorElement_pow_left m, ← map_pow,
      ← map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hxm_Z g).symm, map_one]
  let M : Subgroup (G ⧸ D) :=
    { carrier := {q : G ⧸ D | q ∈ Q ∧ q ^ m = 1}
      one_mem' := ⟨one_mem Q, one_pow m⟩
      mul_mem' := fun {a b} ha hb ↦ ⟨mul_mem ha.1 hb.1, by
        have hab : Commute a b := congrArg Subtype.val (mul_comm (⟨a, ha.1⟩ : Q) (⟨b, hb.1⟩ : Q))
        rw [hab.mul_pow, ha.2, hb.2, mul_one]⟩
      inv_mem' := fun {a} ha ↦ ⟨inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hQ_le_M : Q ≤ M := by
    rw [hQ_eq, Subgroup.closure_le]
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨x, hx, g, -, rfl⟩ := (range_centerCentralizerCommutator K ▸ hc)
    exact ⟨hQ_eq ▸ Subgroup.subset_closure ⟨⁅x, g⁆, hc, rfl⟩, hpow_gen x hx g⟩
  have : Finite ↥Q := CommGroup.finite_of_fg_isMulTorsion ↥Q fun q ↦
    isOfFinOrder_iff_pow_eq_one.mpr ⟨m, Fintype.card_pos, Subtype.ext (hQ_le_M q.property).2⟩
  let ψ : ↥⁅K, (⊤ : Subgroup G)⁆ →* ↥Q :=
    { toFun := fun x ↦ ⟨πD x.val, x.val, x.property, rfl⟩
      map_one' := Subtype.ext (map_one πD)
      map_mul' := fun x y ↦ Subtype.ext (map_mul πD x.val y.val) }
  have hψ_ker : ψ.ker = D.subgroupOf ⁅K, (⊤ : Subgroup G)⁆ := by
    ext x; rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.mem_subgroupOf]
    exact QuotientGroup.eq_one_iff x.val
  have : Finite ↥ψ.ker := by
    rw [hψ_ker]
    exact Finite.of_equiv _
      (Subgroup.subgroupOfEquivOfLe (Subgroup.commutator_mono_right le_top)).symm.toEquiv
  have : Finite ↥ψ.range := Subtype.finite
  have : Finite (↥⁅K, (⊤ : Subgroup G)⁆ ⧸ ψ.ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ψ).symm.toEquiv
  exact Finite.of_subgroup_quotient ψ.ker

/-- Intersection-center formulation of
`Subgroup.finite_commutator_top_of_finite_quotient_center_centralizer`: if $K \trianglelefteq G$
has finite quotients `↥K ⧸ (K ⊓ Subgroup.center G).subgroupOf K` and $G / C_G(K)$, then $[K, G]$ is
finite. -/
theorem finite_commutator_top_of_finite_quotient_inf_center_centralizer
    {G : Type*} [Group G] {K : Subgroup G} [K.Normal]
    [Finite (↥K ⧸ (K ⊓ Subgroup.center G).subgroupOf K)]
    [Finite (G ⧸ Subgroup.centralizer (K : Set G))] :
    Finite ↥⁅K, (⊤ : Subgroup G)⁆ := by
  have : Finite (↥K ⧸ (Subgroup.center G).subgroupOf K) := Finite.of_equiv _
    (QuotientGroup.quotientMulEquivOfEq ((Subgroup.center G).inf_subgroupOf_left K)).toEquiv
  exact finite_commutator_top_of_finite_quotient_center_centralizer

/-- Symmetric right-factor version of
`Subgroup.finite_commutator_top_of_finite_quotient_center_centralizer`: if $K \trianglelefteq G$
has finite quotients $K / (K \cap Z(G))$ and $G / C_G(K)$, then $[G, K]$ is finite. -/
theorem finite_top_commutator_of_finite_quotient_center_centralizer
    {G : Type*} [Group G] {K : Subgroup G} [K.Normal]
    [Finite (↥K ⧸ (Subgroup.center G).subgroupOf K)]
    [Finite (G ⧸ Subgroup.centralizer (K : Set G))] :
    Finite ↥⁅(⊤ : Subgroup G), K⁆ := by
  rw [Subgroup.commutator_comm]
  exact finite_commutator_top_of_finite_quotient_center_centralizer

/-- **Baer's Central-Series Finiteness Theorem (1945)**: for every group $G$ and $k \in \mathbb{N}$,
if the upper central quotient $G / Z_k(G)$ is finite, then the $k$-th lower central subgroup
$\gamma_k(G)$ is finite. -/
theorem finite_lowerCentralSeries_of_finite_quotient_upperCentralSeries
    {G : Type*} [Group G] (k : ℕ) [Finite (G ⧸ Subgroup.upperCentralSeries G k)] :
    Finite ↥((⊤ : Subgroup G).lowerCentralSeries k) := by
  induction k generalizing G with
  | zero =>
    rw [Subgroup.lowerCentralSeries_zero]
    have e1 : G ⧸ Subgroup.upperCentralSeries G 0 ≃* G :=
      (QuotientGroup.quotientMulEquivOfEq (Subgroup.upperCentralSeries_zero G)).trans
        QuotientGroup.quotientBot
    have : Finite G := Finite.of_equiv _ e1.toEquiv
    infer_instance
  | succ k ih =>
    let Z := Subgroup.center G
    let π := QuotientGroup.mk' Z
    have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective Z
    have hmap_eq : (Subgroup.upperCentralSeries G (k + 1)).map π =
        Subgroup.upperCentralSeries (G ⧸ Z) k := by
      rw [← Subgroup.comap_upperCentralSeries_quotient_center k]
      exact Subgroup.map_comap_eq_self_of_surjective hsurj _
    have hZ_le : Z ≤ Subgroup.upperCentralSeries G (k + 1) := by
      change Subgroup.center G ≤ Subgroup.upperCentralSeries G (k + 1)
      rw [← Subgroup.upperCentralSeries_one]
      exact Subgroup.upperCentralSeries_mono G (Nat.succ_le_succ (Nat.zero_le k))
    let eQ : (G ⧸ Z) ⧸ Subgroup.upperCentralSeries (G ⧸ Z) k ≃*
        G ⧸ Subgroup.upperCentralSeries G (k + 1) :=
      (QuotientGroup.quotientMulEquivOfEq hmap_eq.symm).trans
        (QuotientGroup.quotientQuotientEquivQuotient Z (Subgroup.upperCentralSeries G (k + 1))
          hZ_le)
    have : Finite ((G ⧸ Z) ⧸ Subgroup.upperCentralSeries (G ⧸ Z) k) :=
      Finite.of_equiv _ eQ.symm.toEquiv
    let K := (⊤ : Subgroup G).lowerCentralSeries k
    have hK_map : K.map π = (⊤ : Subgroup (G ⧸ Z)).lowerCentralSeries k := by
      rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective π hsurj]
    have : Finite ↥(K.map π) := by rw [hK_map]; exact ih
    let φ : K →* ↥(K.map π) :=
      { toFun := fun x ↦ ⟨π x.val, x.val, x.property, rfl⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun x y ↦ Subtype.ext (map_mul π x.val y.val) }
    have hφ_ker : φ.ker = Z.subgroupOf K := by
      ext x; rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.mem_subgroupOf]
      exact QuotientGroup.eq_one_iff x.val
    have eK : ↥K ⧸ Z.subgroupOf K ≃* ↥(K.map π) :=
      (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩)
    have : Finite (↥K ⧸ Z.subgroupOf K) := Finite.of_equiv _ eK.symm.toEquiv
    have hZ_le_cent : Subgroup.upperCentralSeries G (k + 1) ≤ Subgroup.centralizer (K : Set G) :=
      Subgroup.upperCentralSeries_succ_le_centralizer_lowerCentralSeries G k
    have : Finite (G ⧸ Subgroup.centralizer (K : Set G)) := Finite.of_surjective
      (QuotientGroup.map (Subgroup.upperCentralSeries G (k + 1))
        (Subgroup.centralizer (K : Set G)) (MonoidHom.id G) (by simpa using hZ_le_cent)) fun q ↦ by
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨g, rfl⟩
    rw [Subgroup.lowerCentralSeries_succ]
    exact finite_commutator_top_of_finite_quotient_center_centralizer

/-- Index formulation of Baer's central-series finiteness theorem: if $[G : Z_k(G)]_0 \ne 0$, then
$\gamma_k(G)$ is finite. -/
theorem finite_lowerCentralSeries_of_index_upperCentralSeries_ne_zero
    {G : Type*} [Group G] {k : ℕ} (h : (Subgroup.upperCentralSeries G k).index ≠ 0) :
    Finite ↥((⊤ : Subgroup G).lowerCentralSeries k) := by
  have : (Subgroup.upperCentralSeries G k).FiniteIndex := ⟨h⟩
  have : Finite (G ⧸ Subgroup.upperCentralSeries G k) :=
    @Fintype.finite _ (Subgroup.upperCentralSeries G k).fintypeQuotientOfFiniteIndex
  exact finite_lowerCentralSeries_of_finite_quotient_upperCentralSeries k

end BaerFiniteness

end Subgroup

/-! ### 4. Concrete Central-Series Separation Witness on `TauCeti.HeisenbergGroup ℤ` -/

namespace TauCeti.HeisenbergGroup

/-- In the integer Heisenberg group $H_3(\mathbb{Z})$, the first upper central subgroup
$Z_1(H_3(\mathbb{Z}))$ equals the $z$-axis $\{(0, 0, z) \mid z \in \mathbb{Z}\}$. -/
@[simp]
theorem upperCentralSeries_one_int :
    Subgroup.upperCentralSeries (HeisenbergGroup ℤ) 1 = zAxis := by
  rw [Subgroup.upperCentralSeries_one, center_eq_zAxis]

/-- In the integer Heisenberg group $H_3(\mathbb{Z})$, the first lower central subgroup
$\gamma_1(H_3(\mathbb{Z})) = [H_3(\mathbb{Z}), H_3(\mathbb{Z})]$ equals the $z$-axis. -/
theorem lowerCentralSeries_one_int :
    (⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 1 = zAxis := by
  rw [Subgroup.top_lowerCentralSeries_one, commutator_eq_zAxis]

/-- Canonical multiplicative isomorphism $z\text{-axis}(H_3(\mathbb{Z})) \simeq^*
\mathrm{Multiplicative}(\mathbb{Z})$ sending $(0, 0, z) \mapsto \mathrm{ofAdd}(z)$. -/
def zAxisMulEquivInt : ↥(zAxis (R := ℤ)) ≃* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd a.val.z
  invFun z := ⟨⟨0, 0, Multiplicative.toAdd z⟩, mem_zAxis_iff.mpr ⟨rfl, rfl⟩⟩
  left_inv a := by obtain ⟨hx, hy⟩ := mem_zAxis_iff.mp a.property; ext <;> simp [hx, hy]
  right_inv _ := rfl
  map_mul' a b := by
    obtain ⟨hax, _⟩ := mem_zAxis_iff.mp a.property
    change Multiplicative.ofAdd (a.val.z + b.val.z + a.val.x * b.val.y) =
      Multiplicative.ofAdd a.val.z * Multiplicative.ofAdd b.val.z
    rw [hax, zero_mul, add_zero, ofAdd_add]

/-- Evaluation of `zAxisMulEquivInt` on an element of the $z$-axis returns its $z$-coordinate in
$\mathrm{Multiplicative}(\mathbb{Z})$. -/
@[simp, grind =]
theorem zAxisMulEquivInt_apply (a : ↥(zAxis (R := ℤ))) :
    zAxisMulEquivInt a = Multiplicative.ofAdd a.val.z := by
  change Multiplicative.ofAdd a.val.z = Multiplicative.ofAdd a.val.z; rfl

/-- Evaluation of `zAxisMulEquivInt.symm` embeds $z \in \mathrm{Multiplicative}(\mathbb{Z})$ as
the element $(0, 0, \mathrm{toAdd}(z))$ of $H_3(\mathbb{Z})$. -/
@[simp, grind =]
theorem zAxisMulEquivInt_symm_apply (z : Multiplicative ℤ) :
    (zAxisMulEquivInt.symm z : HeisenbergGroup ℤ) = ⟨0, 0, Multiplicative.toAdd z⟩ := by
  change (⟨0, 0, Multiplicative.toAdd z⟩ : HeisenbergGroup ℤ) = ⟨0, 0, Multiplicative.toAdd z⟩; rfl

/-- The central $z$-axis $\gamma_1(H_3(\mathbb{Z})) = Z_1(H_3(\mathbb{Z}))$ of the integer
Heisenberg group is infinite. -/
instance instInfiniteZAxisInt : Infinite ↥(zAxis (R := ℤ)) :=
  Infinite.of_injective _ zAxisMulEquivInt.symm.injective

/-- Canonical multiplicative isomorphism from $H_3(\mathbb{Z}) / Z(H_3(\mathbb{Z}))$ onto
$\mathrm{Multiplicative}(\mathbb{Z} \times \mathbb{Z})$ induced by $(x, y, z) \mapsto (x, y)$. -/
def quotientCenterIntMulEquiv :
    HeisenbergGroup ℤ ⧸ Subgroup.center (HeisenbergGroup ℤ) ≃* Multiplicative (ℤ × ℤ) :=
  (QuotientGroup.quotientMulEquivOfEq (center_eq_zAxis.trans commutator_eq_zAxis.symm)).trans
    abelianizationMulEquiv

/-- Evaluation of `quotientCenterIntMulEquiv` on the coset of $a \in H_3(\mathbb{Z})$ projects to
its $(x, y)$-coordinates in $\mathrm{Multiplicative}(\mathbb{Z} \times \mathbb{Z})$. -/
@[simp, grind =]
theorem quotientCenterIntMulEquiv_mk (a : HeisenbergGroup ℤ) :
    quotientCenterIntMulEquiv (a : HeisenbergGroup ℤ ⧸ Subgroup.center (HeisenbergGroup ℤ)) =
      Multiplicative.ofAdd (a.x, a.y) :=
  abelianizationMulEquiv_of a

/-- Evaluation of `quotientCenterIntMulEquiv.symm` sends
$v \in \mathrm{Multiplicative}(\mathbb{Z} \times \mathbb{Z})$ to the coset of $(v_1, v_2, 0)$
modulo $Z(H_3(\mathbb{Z}))$. -/
@[simp, grind =]
theorem quotientCenterIntMulEquiv_symm_apply (v : Multiplicative (ℤ × ℤ)) :
    quotientCenterIntMulEquiv.symm v =
      ((⟨v.toAdd.1, v.toAdd.2, 0⟩ : HeisenbergGroup ℤ) :
        HeisenbergGroup ℤ ⧸ Subgroup.center (HeisenbergGroup ℤ)) := by
  change (QuotientGroup.quotientMulEquivOfEq
      (center_eq_zAxis.trans commutator_eq_zAxis.symm)).symm
      (abelianizationMulEquiv.symm v) = _
  rw [abelianizationMulEquiv_symm_apply]; rfl

/-- The first upper central quotient $H_3(\mathbb{Z}) / Z_1(H_3(\mathbb{Z}))$ is infinite. -/
instance instInfiniteQuotientUpperCentralSeriesOneInt :
    Infinite (HeisenbergGroup ℤ ⧸ Subgroup.upperCentralSeries (HeisenbergGroup ℤ) 1) := by
  let e : HeisenbergGroup ℤ ⧸ Subgroup.upperCentralSeries (HeisenbergGroup ℤ) 1 ≃*
      Multiplicative (ℤ × ℤ) :=
    (QuotientGroup.quotientMulEquivOfEq (Subgroup.upperCentralSeries_one _)).trans
      quotientCenterIntMulEquiv
  exact Infinite.of_injective _ e.symm.injective

/-- In $H_3(\mathbb{Z})$, the second lower central subgroup vanishes:
$\gamma_2(H_3(\mathbb{Z})) = \{1\}$. -/
theorem lowerCentralSeries_two_int :
    (⊤ : Subgroup (HeisenbergGroup ℤ)).lowerCentralSeries 2 = ⊥ := by
  refine Subgroup.lowerCentralSeries_succ_eq_bot ⊤ ?_
  rw [lowerCentralSeries_one_int]; exact zAxis_le_center

/-- In $H_3(\mathbb{Z})$, the second upper central subgroup is the full group:
$Z_2(H_3(\mathbb{Z})) = H_3(\mathbb{Z})$. -/
@[simp]
theorem upperCentralSeries_two_int :
    Subgroup.upperCentralSeries (HeisenbergGroup ℤ) 2 = ⊤ :=
  Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp lowerCentralSeries_two_int

/-- The integer Heisenberg group $H_3(\mathbb{Z})$ has nilpotency class $2$. -/
@[simp]
theorem nilpotencyClass_int : Group.nilpotencyClass (HeisenbergGroup ℤ) = 2 := by
  refine le_antisymm
    (Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp upperCentralSeries_two_int) ?_
  by_contra hlt
  have h1 : Subgroup.upperCentralSeries (HeisenbergGroup ℤ) 1 = ⊤ :=
    Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr (by omega)
  have hmem : (⟨1, 0, 0⟩ : HeisenbergGroup ℤ) ∈ zAxis := by
    rw [← upperCentralSeries_one_int, h1]; exact Subgroup.mem_top _
  exact one_ne_zero (mem_zAxis_iff.mp hmem).1

/-- The second upper central quotient $H_3(\mathbb{Z}) / Z_2(H_3(\mathbb{Z}))$ has order $1$. -/
theorem card_quotient_upperCentralSeries_two_int :
    Nat.card (HeisenbergGroup ℤ ⧸ Subgroup.upperCentralSeries (HeisenbergGroup ℤ) 2) = 1 := by
  have : Subsingleton (HeisenbergGroup ℤ ⧸ Subgroup.upperCentralSeries (HeisenbergGroup ℤ) 2) :=
    QuotientGroup.subsingleton_iff.mpr upperCentralSeries_two_int
  exact Nat.card_unique

end TauCeti.HeisenbergGroup
