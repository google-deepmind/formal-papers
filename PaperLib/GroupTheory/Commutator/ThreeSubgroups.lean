module

public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.Commutator.Basic
public import TauCeti.GroupTheory.Nilpotent.LowerCentralSeries

import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Relative Three-Subgroups Calculus and Central-Series Commutator Pairings

Given a group $G$ and subgroups $A, B, C, K \le G$, Philip Hall's absolute three-subgroups lemma
(`Subgroup.commutator_commutator_eq_bot_of_rotate`) asserts that $[[B, C], A] = \{1\}$ and
$[[C, A], B] = \{1\}$ force $[[A, B], C] = \{1\}$, and `TauCeti.commutator_commutator_le_of_rotate`
generalizes this to any normal subgroup $N \trianglelefteq G$. Passing to the subgroup
$M = A \vee B \vee C$ and its normal intersection $K \cap M \trianglelefteq M$ lifts this
criterion to any target subgroup $K$ normalized by $A$, $B$, and $C$, unlocking exact index laws
across the lower central series $\gamma_n(H)$, the derived series $G^{(d)}$, and the upper central
series $Z_n(G)$ (complementing `Subgroup.commutator_lowerCentralSeries_le` and
`TauCeti.derivedSeries_le_lowerCentralSeries_top_two_pow_sub_one` from
`TauCeti.GroupTheory.Nilpotent.LowerCentralSeries`), together with class-two nilpotency of derived
centralizers and centralization of perfect subgroups.

1. **Relative three-subgroups calculus**:
   - `Subgroup.commutator_commutator_le_of_le_normalizer` and its right-nested counterpart
     `Subgroup.commutator_commutator_right_le_of_le_normalizer`: if $A, B, C \le N_G(K)$,
     $[[B, C], A] \le K$, and $[[C, A], B] \le K$, then $[[A, B], C] \le K$ (and
     $[C, [A, B]] \le K$).
   - `Subgroup.commutator_commutator_right_le_of_rotate`: right-nested counterpart of
     `TauCeti.commutator_commutator_le_of_rotate` for a normal subgroup $N \trianglelefteq G$.
   - `Subgroup.commutator_commutator_le_normalClosure_sup` and
     `Subgroup.commutator_commutator_le_sup_of_normal`: unconditional normal-closure bound
     $[[A, B], C] \le \langle\!\langle [[B, C], A] \vee [[C, A], B] \rangle\!\rangle_G$, collapsing
     to $[[B, C], A] \vee [[C, A], B]$ when both factors are normal in $G$.
2. **Central-series and derived-series commutator index laws**:
   - `Subgroup.derivedSeries_eq_bot_of_lowerCentralSeries_eq_bot`: solvable-length vanishing
     $G^{(d)} = \{1\}$ when $\gamma_c(G) = \{1\}$ with $c \le 2^d - 1$, deduced from
     `TauCeti.derivedSeries_le_lowerCentralSeries_top_two_pow_sub_one`.
   - `Subgroup.commutator_lowerCentralSeries_upperCentralSeries_le`,
     `Subgroup.commutator_lowerCentralSeries_upperCentralSeries_le_of_lt`,
     `Subgroup.commutator_lowerCentralSeries_upperCentralSeries_eq_bot`,
     `Subgroup.commutator_lowerCentralSeries_upperCentralSeries_succ_eq_bot`, and
     `Subgroup.upperCentralSeries_succ_le_centralizer_lowerCentralSeries`: cross-central pairing
     $[\gamma_m(G), Z_n(G)] \le Z_{n - (m + 1)}(G)$, vanishing for $n \le m + 1$, and centralizer
     inclusion $Z_{k + 1}(G) \le C_G(\gamma_k(G))$.
3. **Derived-centralizer class-two rigidity, perfect centralization, and sharpness witnesses**:
   - `Subgroup.commutator_self_commutator_eq_bot_of_commutator_commutator_eq_bot` and
     `Subgroup.commutator_self_le_centralizer_of_commutator_commutator_eq_bot`: two-step
     centralizer criterion $[[K, A], A] = \{1\} \implies [[A, A], K] = \{1\}$ (equivalently
     $[A, A] \le C_G(K)$).
   - `Subgroup.commutator_self_inf_centralizer_commutator_eq_bot`,
     `Subgroup.commutator_inf_centralizer_commutator_le`,
     `Subgroup.lowerCentralSeries_two_inf_centralizer_commutator_eq_bot`,
     `Subgroup.isNilpotent_inf_centralizer_commutator`,
     `Subgroup.nilpotencyClass_inf_centralizer_commutator_le`, together with ambient specializations
     `Subgroup.lowerCentralSeries_two_centralizer_commutator_eq_bot`,
     `Subgroup.isNilpotent_centralizer_commutator`, and
     `Subgroup.nilpotencyClass_centralizer_commutator_le`: for $C = H \cap C_G([H, H])$, one has
     $[[C, C], H] = \{1\}$, $[C, C] \le C \cap C_G(H)$, $\gamma_2(C) = \{1\}$, and nilpotency of
     class at most $2$ (specializing at $H = G$ via Mathlib's
     `commutator_centralizer_commutator_le_center` to $C_G([G, G])$).
   - `Equiv.Perm.centralizer_commutator_fin_three_eq_alternatingGroup`,
     `Equiv.Perm.card_centralizer_commutator_fin_three`,
     `Equiv.Perm.centralizer_commutator_fin_three_ne_bot`,
     `Equiv.Perm.upperCentralSeries_two_fin_three`, and
     `Equiv.Perm.not_centralizer_commutator_le_upperCentralSeries_two_fin_three`: sharpness on
     $\mathfrak{S}_3$, where $C_{\mathfrak{S}_3}([\mathfrak{S}_3, \mathfrak{S}_3]) = \mathfrak{A}_3$
     has order $3$ whereas $Z_2(\mathfrak{S}_3) = \{1\}$.
   - `Subgroup.commutator_upperCentralSeries_eq_bot_of_isPerfect` and
     `Subgroup.upperCentralSeries_le_centralizer_of_isPerfect`: every perfect subgroup $H \le G$
     satisfies $[H, Z_n(G)] = \{1\}$ and $Z_n(G) \le C_G(H)$ for all $n \in \mathbb{N}$.
   - `DihedralGroup.lowerCentralSeries_one_four_ne_bot`,
     `DihedralGroup.lowerCentralSeries_two_four_eq_bot`,
     `DihedralGroup.upperCentralSeries_two_four_eq_top`, and
     `DihedralGroup.commutator_lowerCentralSeries_one_upperCentralSeries_two_four`: non-abelian
     witness on $D_4$ of order $8$.

## Main declarations

* `Subgroup.commutator_commutator_le_of_le_normalizer`,
  `Subgroup.commutator_commutator_right_le_of_le_normalizer`,
  `Subgroup.commutator_commutator_right_le_of_rotate`,
  `Subgroup.commutator_commutator_le_normalClosure_sup`,
  `Subgroup.commutator_commutator_le_sup_of_normal`: relative three-subgroups calculus.
* `Subgroup.derivedSeries_eq_bot_of_lowerCentralSeries_eq_bot`,
  `Subgroup.commutator_lowerCentralSeries_upperCentralSeries_le`,
  `Subgroup.commutator_lowerCentralSeries_upperCentralSeries_le_of_lt`,
  `Subgroup.commutator_lowerCentralSeries_upperCentralSeries_eq_bot`,
  `Subgroup.commutator_lowerCentralSeries_upperCentralSeries_succ_eq_bot`,
  `Subgroup.upperCentralSeries_succ_le_centralizer_lowerCentralSeries`: lower central, derived, and
  upper central index laws.
* `Subgroup.commutator_self_commutator_eq_bot_of_commutator_commutator_eq_bot`,
  `Subgroup.commutator_self_le_centralizer_of_commutator_commutator_eq_bot`,
  `Subgroup.commutator_self_inf_centralizer_commutator_eq_bot`,
  `Subgroup.commutator_inf_centralizer_commutator_le`,
  `Subgroup.lowerCentralSeries_two_inf_centralizer_commutator_eq_bot`,
  `Subgroup.isNilpotent_inf_centralizer_commutator`,
  `Subgroup.nilpotencyClass_inf_centralizer_commutator_le`,
  `Subgroup.lowerCentralSeries_two_centralizer_commutator_eq_bot`,
  `Subgroup.isNilpotent_centralizer_commutator`,
  `Subgroup.nilpotencyClass_centralizer_commutator_le`,
  `Subgroup.commutator_upperCentralSeries_eq_bot_of_isPerfect`,
  `Subgroup.upperCentralSeries_le_centralizer_of_isPerfect`: centralizer nilpotency and perfect
  subgroup centralization.
* `Equiv.Perm.centralizer_commutator_fin_three_eq_alternatingGroup`,
  `Equiv.Perm.card_centralizer_commutator_fin_three`,
  `Equiv.Perm.centralizer_commutator_fin_three_ne_bot`,
  `Equiv.Perm.upperCentralSeries_two_fin_three`,
  `Equiv.Perm.not_centralizer_commutator_le_upperCentralSeries_two_fin_three`,
  `DihedralGroup.lowerCentralSeries_one_four_ne_bot`,
  `DihedralGroup.lowerCentralSeries_two_four_eq_bot`,
  `DihedralGroup.upperCentralSeries_two_four_eq_top`,
  `DihedralGroup.commutator_lowerCentralSeries_one_upperCentralSeries_two_four`: sharpness and
  nontriviality witnesses on $\mathfrak{S}_3$ and $D_4$.
-/

public section

open Subgroup
open scoped commutatorElement

/-! ### 1. Relative Three-Subgroups Calculus -/

namespace Subgroup

section RelativeThreeSubgroups

variable {G : Type*} [Group G]

private lemma subgroupOf_commutator_eq {M X Y : Subgroup G} (hX : X ≤ M) (hY : Y ≤ M) :
    ⁅X.subgroupOf M, Y.subgroupOf M⁆ = ⁅X, Y⁆.subgroupOf M := by
  rw [← map_subtype_inj, map_commutator, map_subgroupOf_eq_of_le hX, map_subgroupOf_eq_of_le hY,
    map_subgroupOf_eq_of_le (commutator_le_of_le hX hY)]

/-- **Relative Three-Subgroups Lemma (normalizer form)**: if subgroups $A, B, C \le G$ normalize a
subgroup $K \le G$ and satisfy $[[B, C], A] \le K$ and $[[C, A], B] \le K$, then
$[[A, B], C] \le K$. -/
theorem commutator_commutator_le_of_le_normalizer {A B C K : Subgroup G}
    (hA : A ≤ normalizer (K : Set G)) (hB : B ≤ normalizer (K : Set G))
    (hC : C ≤ normalizer (K : Set G))
    (hBC : ⁅⁅B, C⁆, A⁆ ≤ K) (hCA : ⁅⁅C, A⁆, B⁆ ≤ K) :
    ⁅⁅A, B⁆, C⁆ ≤ K := by
  let M : Subgroup G := A ⊔ B ⊔ C
  have hAM : A ≤ M := le_sup_of_le_left le_sup_left
  have hBM : B ≤ M := le_sup_of_le_left le_sup_right
  have hCM : C ≤ M := le_sup_right
  have hAB_M : ⁅⁅A, B⁆, C⁆ ≤ M := commutator_le_of_le (commutator_le_of_le hAM hBM) hCM
  have : (K.subgroupOf M).Normal :=
    normal_subgroupOf_of_le_normalizer (sup_le (sup_le hA hB) hC)
  have hBC' : ⁅⁅B.subgroupOf M, C.subgroupOf M⁆, A.subgroupOf M⁆ ≤ K.subgroupOf M := by
    rw [subgroupOf_commutator_eq hBM hCM,
      subgroupOf_commutator_eq (commutator_le_of_le hBM hCM) hAM]
    exact subgroupOf_mono M hBC
  have hCA' : ⁅⁅C.subgroupOf M, A.subgroupOf M⁆, B.subgroupOf M⁆ ≤ K.subgroupOf M := by
    rw [subgroupOf_commutator_eq hCM hAM,
      subgroupOf_commutator_eq (commutator_le_of_le hCM hAM) hBM]
    exact subgroupOf_mono M hCA
  have hrot : ⁅⁅A.subgroupOf M, B.subgroupOf M⁆, C.subgroupOf M⁆ ≤ K.subgroupOf M :=
    TauCeti.commutator_commutator_le_of_rotate hBC' hCA'
  rw [subgroupOf_commutator_eq hAM hBM,
    subgroupOf_commutator_eq (commutator_le_of_le hAM hBM) hCM] at hrot
  have hmap := map_mono (f := M.subtype) hrot
  rw [map_subgroupOf_eq_of_le hAB_M, subgroupOf_map_subtype] at hmap
  exact hmap.trans inf_le_left

/-- Right-nested counterpart of `Subgroup.commutator_commutator_le_of_le_normalizer`: if
$A, B, C \le N_G(K)$, $[[B, C], A] \le K$, and $[[C, A], B] \le K$, then $[C, [A, B]] \le K$. -/
theorem commutator_commutator_right_le_of_le_normalizer {A B C K : Subgroup G}
    (hA : A ≤ normalizer (K : Set G)) (hB : B ≤ normalizer (K : Set G))
    (hC : C ≤ normalizer (K : Set G))
    (hBC : ⁅⁅B, C⁆, A⁆ ≤ K) (hCA : ⁅⁅C, A⁆, B⁆ ≤ K) :
    ⁅C, ⁅A, B⁆⁆ ≤ K := by
  rw [commutator_comm C ⁅A, B⁆]
  exact commutator_commutator_le_of_le_normalizer hA hB hC hBC hCA

/-- Right-nested normal-subgroup form of the relative three-subgroups lemma: if
$N \trianglelefteq G$, $[[B, C], A] \le N$, and $[[C, A], B] \le N$, then $[C, [A, B]] \le N$. -/
theorem commutator_commutator_right_le_of_rotate {A B C N : Subgroup G} [N.Normal]
    (hBC : ⁅⁅B, C⁆, A⁆ ≤ N) (hCA : ⁅⁅C, A⁆, B⁆ ≤ N) :
    ⁅C, ⁅A, B⁆⁆ ≤ N := by
  rw [commutator_comm C ⁅A, B⁆]
  exact TauCeti.commutator_commutator_le_of_rotate hBC hCA

/-- For any subgroups $A, B, C \le G$, the iterated commutator $[[A, B], C]$ is contained in the
normal closure of $[[B, C], A] \vee [[C, A], B]$ in $G$. -/
theorem commutator_commutator_le_normalClosure_sup (A B C : Subgroup G) :
    ⁅⁅A, B⁆, C⁆ ≤ normalClosure ((⁅⁅B, C⁆, A⁆ ⊔ ⁅⁅C, A⁆, B⁆ : Subgroup G) : Set G) := by
  have hle : (⁅⁅B, C⁆, A⁆ ⊔ ⁅⁅C, A⁆, B⁆ : Subgroup G) ≤
      normalClosure ((⁅⁅B, C⁆, A⁆ ⊔ ⁅⁅C, A⁆, B⁆ : Subgroup G) : Set G) :=
    le_normalClosure
  exact TauCeti.commutator_commutator_le_of_rotate (le_sup_left.trans hle) (le_sup_right.trans hle)

/-- When both $[[B, C], A]$ and $[[C, A], B]$ are normal in $G$, the iterated commutator
$[[A, B], C]$ lies in their join $[[B, C], A] \vee [[C, A], B]$. -/
theorem commutator_commutator_le_sup_of_normal (A B C : Subgroup G)
    [⁅⁅B, C⁆, A⁆.Normal] [⁅⁅C, A⁆, B⁆.Normal] :
    ⁅⁅A, B⁆, C⁆ ≤ ⁅⁅B, C⁆, A⁆ ⊔ ⁅⁅C, A⁆, B⁆ :=
  TauCeti.commutator_commutator_le_of_rotate le_sup_left le_sup_right

end RelativeThreeSubgroups

/-! ### 2. Lower Central, Derived, and Upper Central Commutator Index Laws -/

section CentralSeriesIndexLaws

/-- Solvable-length consequence of
`TauCeti.derivedSeries_le_lowerCentralSeries_top_two_pow_sub_one`: if $\gamma_c(G) = \{1\}$ and
$c \le 2^d - 1$, then $G^{(d)} = \{1\}$. -/
theorem derivedSeries_eq_bot_of_lowerCentralSeries_eq_bot {G : Type*} [Group G] {c d : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (hcd : c ≤ 2 ^ d - 1) :
    Subgroup.derivedSeries G d = ⊥ :=
  le_bot_iff.mp <| (TauCeti.derivedSeries_le_lowerCentralSeries_top_two_pow_sub_one d).trans <|
    ((⊤ : Subgroup G).lowerCentralSeries_antitone hcd).trans_eq hc

/-- **Lower-against-upper central pairing**: for every group $G$ and all $m, n \in \mathbb{N}$,
$[\gamma_m(G), Z_n(G)] \le Z_{n - (m + 1)}(G)$ (with $\mathbb{N}$ truncated subtraction, where
$Z_0(G) = \{1\}$). -/
theorem commutator_lowerCentralSeries_upperCentralSeries_le (G : Type*) [Group G] (m n : ℕ) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries m, Subgroup.upperCentralSeries G n⁆ ≤
      Subgroup.upperCentralSeries G (n - (m + 1)) := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero =>
      simp
    | succ k =>
      rw [lowerCentralSeries_zero, Nat.add_sub_cancel_right, commutator_comm]
      exact commutator_upperCentralSeries_top_le G k
  | succ m ih =>
    by_cases hle : n ≤ m + 1
    · have hsub1 : n - (m + 1) = 0 := Nat.sub_eq_zero_of_le hle
      have hsub2 : n - (m + 2) = 0 := Nat.sub_eq_zero_of_le (by omega)
      have hm_bot :
          ⁅(⊤ : Subgroup G).lowerCentralSeries m, Subgroup.upperCentralSeries G n⁆ ≤ ⊥ := by
        have h := ih n
        rwa [hsub1, upperCentralSeries_zero] at h
      rw [hsub2, upperCentralSeries_zero]
      exact (commutator_mono_left ((⊤ : Subgroup G).lowerCentralSeries_antitone
        (Nat.le_succ m))).trans hm_bot
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hsub_pred : k - (m + 1) = (k + 1) - (m + 2) := by omega
      have hsub_succ : (k + 1) - (m + 1) = ((k + 1) - (m + 2)) + 1 := by omega
      let N := Subgroup.upperCentralSeries G ((k + 1) - (m + 2))
      have hN_norm : N.Normal := inferInstance
      have hBC : ⁅⁅(⊤ : Subgroup G), Subgroup.upperCentralSeries G (k + 1)⁆,
          (⊤ : Subgroup G).lowerCentralSeries m⁆ ≤ N := by
        have hstep : ⁅(⊤ : Subgroup G), Subgroup.upperCentralSeries G (k + 1)⁆ ≤
            Subgroup.upperCentralSeries G k := by
          rw [commutator_comm]
          exact commutator_upperCentralSeries_top_le G k
        calc
          ⁅⁅(⊤ : Subgroup G), Subgroup.upperCentralSeries G (k + 1)⁆,
              (⊤ : Subgroup G).lowerCentralSeries m⁆
            ≤ ⁅Subgroup.upperCentralSeries G k, (⊤ : Subgroup G).lowerCentralSeries m⁆ :=
              commutator_mono_left hstep
          _ = ⁅(⊤ : Subgroup G).lowerCentralSeries m, Subgroup.upperCentralSeries G k⁆ :=
              commutator_comm _ _
          _ ≤ Subgroup.upperCentralSeries G (k - (m + 1)) := ih k
          _ = N := by rw [hsub_pred]
      have hCA : ⁅⁅Subgroup.upperCentralSeries G (k + 1), (⊤ : Subgroup G).lowerCentralSeries m⁆,
          (⊤ : Subgroup G)⁆ ≤ N := by
        rw [commutator_comm (Subgroup.upperCentralSeries G (k + 1))]
        have hm_le : ⁅(⊤ : Subgroup G).lowerCentralSeries m,
            Subgroup.upperCentralSeries G (k + 1)⁆ ≤ Subgroup.upperCentralSeries G
              (((k + 1) - (m + 2)) + 1) := by
          rw [← hsub_succ]
          exact ih (k + 1)
        exact (commutator_mono_left hm_le).trans
          (commutator_upperCentralSeries_top_le G ((k + 1) - (m + 2)))
      rw [lowerCentralSeries_succ]
      exact TauCeti.commutator_commutator_le_of_rotate hBC hCA

/-- Strict-index specialization of `Subgroup.commutator_lowerCentralSeries_upperCentralSeries_le`:
when $m < n$, $[\gamma_m(G), Z_n(G)] \le Z_{n - 1 - m}(G)$ without outer clamping. -/
theorem commutator_lowerCentralSeries_upperCentralSeries_le_of_lt {G : Type*} [Group G] {m n : ℕ}
    (h : m < n) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries m, Subgroup.upperCentralSeries G n⁆ ≤
      Subgroup.upperCentralSeries G (n - 1 - m) := by
  have hidx : n - 1 - m = n - (m + 1) := by
    have hle : 1 ≤ n - m := Nat.le_sub_of_add_le' h
    omega
  rw [hidx]
  exact commutator_lowerCentralSeries_upperCentralSeries_le G m n

/-- Vanishing specialization of `Subgroup.commutator_lowerCentralSeries_upperCentralSeries_le`:
whenever $n \le m + 1$, $[\gamma_m(G), Z_n(G)] = \{1\}$. -/
theorem commutator_lowerCentralSeries_upperCentralSeries_eq_bot {G : Type*} [Group G] {m n : ℕ}
    (h : n ≤ m + 1) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries m, Subgroup.upperCentralSeries G n⁆ = ⊥ := by
  refine le_bot_iff.mp ?_
  have hle := commutator_lowerCentralSeries_upperCentralSeries_le G m n
  rwa [Nat.sub_eq_zero_of_le h, upperCentralSeries_zero] at hle

/-- At adjacent indices $m = k$ and $n = k + 1$, $[\gamma_k(G), Z_{k + 1}(G)] = \{1\}$. -/
theorem commutator_lowerCentralSeries_upperCentralSeries_succ_eq_bot (G : Type*) [Group G] (k : ℕ) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries k, Subgroup.upperCentralSeries G (k + 1)⁆ = ⊥ :=
  commutator_lowerCentralSeries_upperCentralSeries_eq_bot le_rfl

/-- For every group $G$ and $k \in \mathbb{N}$, the $(k + 1)$-st upper central subgroup centralizes
the $k$-th lower central subgroup: $Z_{k + 1}(G) \le C_G(\gamma_k(G))$. -/
theorem upperCentralSeries_succ_le_centralizer_lowerCentralSeries (G : Type*) [Group G] (k : ℕ) :
    Subgroup.upperCentralSeries G (k + 1) ≤
      Subgroup.centralizer ((⊤ : Subgroup G).lowerCentralSeries k : Set G) := by
  rw [← commutator_eq_bot_iff_le_centralizer, commutator_comm]
  exact commutator_lowerCentralSeries_upperCentralSeries_succ_eq_bot G k

end CentralSeriesIndexLaws

/-! ### 3. Centralizer Nilpotency and Perfect Subgroup Centralization -/

section RelativeDerivedCentralizer

variable {G : Type*} [Group G]

/-- **Two-step centralizer criterion (commutator form)**: for subgroups $A, K \le G$, if
$[[K, A], A] = \{1\}$, then $[[A, A], K] = \{1\}$. -/
theorem commutator_self_commutator_eq_bot_of_commutator_commutator_eq_bot {A K : Subgroup G}
    (h : ⁅⁅K, A⁆, A⁆ = ⊥) :
    ⁅⁅A, A⁆, K⁆ = ⊥ := by
  refine commutator_commutator_eq_bot_of_rotate ?_ h
  rwa [commutator_comm A K]

/-- **Two-step centralizer criterion (centralizer form)**: for subgroups $A, K \le G$, if
$[[K, A], A] = \{1\}$, then $[A, A] \le C_G(K)$. -/
theorem commutator_self_le_centralizer_of_commutator_commutator_eq_bot {A K : Subgroup G}
    (h : ⁅⁅K, A⁆, A⁆ = ⊥) :
    ⁅A, A⁆ ≤ Subgroup.centralizer (K : Set G) :=
  commutator_eq_bot_iff_le_centralizer.mp
    (commutator_self_commutator_eq_bot_of_commutator_commutator_eq_bot h)

/-- For every subgroup $H \le G$, the relative derived centralizer
$C = H \cap C_G([H, H])$ satisfies $[[C, C], H] = \{1\}$. -/
theorem commutator_self_inf_centralizer_commutator_eq_bot (H : Subgroup G) :
    ⁅⁅H ⊓ Subgroup.centralizer ((⁅H, H⁆ : Subgroup G) : Set G),
      H ⊓ Subgroup.centralizer ((⁅H, H⁆ : Subgroup G) : Set G)⁆, H⁆ = ⊥ := by
  let C := H ⊓ Subgroup.centralizer ((⁅H, H⁆ : Subgroup G) : Set G)
  refine commutator_self_commutator_eq_bot_of_commutator_commutator_eq_bot ?_
  have hHC : ⁅H, C⁆ ≤ ⁅H, H⁆ := commutator_mono_right inf_le_left
  have hC_cent : C ≤ Subgroup.centralizer ((⁅H, H⁆ : Subgroup G) : Set G) := inf_le_right
  have hHH_C : ⁅⁅H, H⁆, C⁆ = ⊥ := by
    rw [commutator_comm, commutator_eq_bot_iff_le_centralizer]
    exact hC_cent
  exact le_bot_iff.mp ((commutator_mono_left hHC).trans_eq hHH_C)

/-- For every subgroup $H \le G$ with $C = H \cap C_G([H, H])$, the derived subgroup $[C, C]$ lies
in $C \cap C_G(H)$. -/
theorem commutator_inf_centralizer_commutator_le (H : Subgroup G) :
    ⁅H ⊓ Subgroup.centralizer ((⁅H, H⁆ : Subgroup G) : Set G),
      H ⊓ Subgroup.centralizer ((⁅H, H⁆ : Subgroup G) : Set G)⁆ ≤
      (H ⊓ Subgroup.centralizer ((⁅H, H⁆ : Subgroup G) : Set G)) ⊓
        Subgroup.centralizer (H : Set G) := by
  refine le_inf (commutator_le_self _) ?_
  rw [← commutator_eq_bot_iff_le_centralizer]
  exact commutator_self_inf_centralizer_commutator_eq_bot H

/-- For every subgroup $H \le G$, the relative derived centralizer $C = H \cap C_G([H, H])$ has
trivial second lower central subgroup: $\gamma_2(C) = \{1\}$. -/
theorem lowerCentralSeries_two_inf_centralizer_commutator_eq_bot (H : Subgroup G) :
    (H ⊓ Subgroup.centralizer ((⁅H, H⁆ : Subgroup G) : Set G)).lowerCentralSeries 2 = ⊥ := by
  rw [lowerCentralSeries_succ, lowerCentralSeries_succ, lowerCentralSeries_zero]
  exact le_bot_iff.mp
    ((commutator_mono_right inf_le_left).trans_eq
      (commutator_self_inf_centralizer_commutator_eq_bot H))

/-- For every subgroup $H \le G$, $C = H \cap C_G([H, H])$ is a nilpotent group. -/
instance isNilpotent_inf_centralizer_commutator (H : Subgroup G) :
    Group.IsNilpotent ↥(H ⊓ Subgroup.centralizer ((⁅H, H⁆ : Subgroup G) : Set G)) :=
  isNilpotent_of_lowerCentralSeries_eq_bot
    (lowerCentralSeries_two_inf_centralizer_commutator_eq_bot H)

/-- For every subgroup $H \le G$, $C = H \cap C_G([H, H])$ has nilpotency class at most $2$. -/
theorem nilpotencyClass_inf_centralizer_commutator_le (H : Subgroup G) :
    Group.nilpotencyClass ↥(H ⊓ Subgroup.centralizer ((⁅H, H⁆ : Subgroup G) : Set G)) ≤ 2 := by
  rw [← lowerCentralSeries_eq_bot_iff_nilpotencyClass_le, ← map_subtype_inj, map_bot,
    top_subtype_lowerCentralSeries]
  exact lowerCentralSeries_two_inf_centralizer_commutator_eq_bot H

/-- **Centralization of perfect subgroups by the upper central series (commutator form)**: if
$H \le G$ is a perfect subgroup (`Group.IsPerfect H`), then $[H, Z_n(G)] = \{1\}$ for every
$n \in \mathbb{N}$. -/
theorem commutator_upperCentralSeries_eq_bot_of_isPerfect (H : Subgroup G) [Group.IsPerfect H]
    (n : ℕ) :
    ⁅H, Subgroup.upperCentralSeries G n⁆ = ⊥ := by
  have hH_le : H ≤ (⊤ : Subgroup G).lowerCentralSeries n := by
    rw [← Group.IsPerfect.lowerCentralSeries_eq_top H n]
    exact lowerCentralSeries_mono n le_top
  refine le_bot_iff.mp ((commutator_mono_left hH_le).trans_eq ?_)
  exact commutator_lowerCentralSeries_upperCentralSeries_eq_bot (Nat.le_succ n)

/-- **Centralization of perfect subgroups by the upper central series (centralizer form)**: if
$H \le G$ is a perfect subgroup (`Group.IsPerfect H`), then $Z_n(G) \le C_G(H)$ for every
$n \in \mathbb{N}$. -/
theorem upperCentralSeries_le_centralizer_of_isPerfect (H : Subgroup G) [Group.IsPerfect H]
    (n : ℕ) :
    Subgroup.upperCentralSeries G n ≤ Subgroup.centralizer (H : Set G) := by
  rw [← commutator_eq_bot_iff_le_centralizer, commutator_comm]
  exact commutator_upperCentralSeries_eq_bot_of_isPerfect H n

end RelativeDerivedCentralizer

section AmbientDerivedCentralizer

variable (G : Type*) [Group G]

/-- Ambient specialization via `commutator_centralizer_commutator_le_center`: the centralizer
$C_G([G, G])$ of the derived subgroup has $\gamma_2(C_G([G, G])) = \{1\}$. -/
theorem lowerCentralSeries_two_centralizer_commutator_eq_bot :
    (Subgroup.centralizer (_root_.commutator G : Set G)).lowerCentralSeries 2 = ⊥ := by
  refine lowerCentralSeries_succ_eq_bot _ ?_
  rw [lowerCentralSeries_succ, lowerCentralSeries_zero]
  exact commutator_centralizer_commutator_le_center G

/-- For every group $G$, the centralizer $C_G([G, G])$ of the derived subgroup is nilpotent. -/
instance isNilpotent_centralizer_commutator :
    Group.IsNilpotent ↥(Subgroup.centralizer (_root_.commutator G : Set G)) :=
  isNilpotent_of_lowerCentralSeries_eq_bot
    (lowerCentralSeries_two_centralizer_commutator_eq_bot G)

/-- For every group $G$, the centralizer $C_G([G, G])$ of the derived subgroup has nilpotency class
at most $2$. -/
theorem nilpotencyClass_centralizer_commutator_le :
    Group.nilpotencyClass ↥(Subgroup.centralizer (_root_.commutator G : Set G)) ≤ 2 := by
  rw [← lowerCentralSeries_eq_bot_iff_nilpotencyClass_le, ← map_subtype_inj, map_bot,
    top_subtype_lowerCentralSeries]
  exact lowerCentralSeries_two_centralizer_commutator_eq_bot G

end AmbientDerivedCentralizer

end Subgroup

/-! ### 4. Sharpness and Nontriviality Witnesses on $\mathfrak{S}_3$ and $D_4$ -/

namespace Equiv.Perm

/-- In the symmetric group $\mathfrak{S}_3$ (`Equiv.Perm (Fin 3)`), the centralizer of the derived
subgroup coincides with the alternating subgroup $\mathfrak{A}_3$. -/
theorem centralizer_commutator_fin_three_eq_alternatingGroup :
    Subgroup.centralizer (_root_.commutator (Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) =
      alternatingGroup (Fin 3) := by
  rw [TauCeti.commutator_perm_fin_three_eq_alternatingGroup]
  refine le_antisymm TauCeti.centralizer_alternatingGroup_fin_three_le ?_
  have hcyc : IsCyclic (alternatingGroup (Fin 3)) :=
    isCyclic_of_prime_card TauCeti.card_alternatingGroup_fin_three
  have hcomm : IsMulCommutative (alternatingGroup (Fin 3)) := hcyc.isMulCommutative
  rwa [← Subgroup.le_centralizer_iff_isMulCommutative] at hcomm

/-- In $\mathfrak{S}_3$, the centralizer $C_{\mathfrak{S}_3}([\mathfrak{S}_3, \mathfrak{S}_3])$ has
cardinality $3$. -/
theorem card_centralizer_commutator_fin_three :
    Nat.card ↥(Subgroup.centralizer
      (_root_.commutator (Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3)))) = 3 := by
  rw [centralizer_commutator_fin_three_eq_alternatingGroup]
  exact TauCeti.card_alternatingGroup_fin_three

/-- In $\mathfrak{S}_3$, the centralizer $C_{\mathfrak{S}_3}([\mathfrak{S}_3, \mathfrak{S}_3])$ is
nontrivial ($\ne \bot$). -/
theorem centralizer_commutator_fin_three_ne_bot :
    Subgroup.centralizer
      (_root_.commutator (Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) ≠ ⊥ := by
  intro hbot
  have hcard := card_centralizer_commutator_fin_three
  rw [hbot, Subgroup.card_bot] at hcard
  omega

/-- In $\mathfrak{S}_3$, the second upper central subgroup vanishes:
$Z_2(\mathfrak{S}_3) = \bot$. -/
theorem upperCentralSeries_two_fin_three :
    Subgroup.upperCentralSeries (Equiv.Perm (Fin 3)) 2 = ⊥ := by
  have hz1 : Subgroup.upperCentralSeries (Equiv.Perm (Fin 3)) 1 = ⊥ := by
    rw [Subgroup.upperCentralSeries_one, eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    exact (by decide : ∀ τ : Equiv.Perm (Fin 3),
      Equiv.swap 0 1 * τ = τ * Equiv.swap 0 1 →
      Equiv.swap 1 2 * τ = τ * Equiv.swap 1 2 → τ = 1)
      σ (Subgroup.mem_center_iff.mp hσ _) (Subgroup.mem_center_iff.mp hσ _)
  rw [eq_bot_iff]
  intro σ hσ
  have hmem : σ ∈ Subgroup.upperCentralSeries (Equiv.Perm (Fin 3)) 1 := by
    rw [Subgroup.upperCentralSeries_one, Subgroup.mem_center_iff]
    intro τ
    have hcomm : ⁅σ, τ⁆ = 1 :=
      Subgroup.mem_bot.mp (hz1 ▸ Subgroup.mem_upperCentralSeries_succ_iff.mp hσ τ)
    exact (commutatorElement_eq_one_iff_mul_comm.mp hcomm).symm
  rwa [hz1] at hmem

/-- Sharpness witness on $\mathfrak{S}_3$: although $C_G([G, G])$ is always nilpotent of class at
most $2$, $C_{\mathfrak{S}_3}([\mathfrak{S}_3, \mathfrak{S}_3])$ is not contained in
$Z_2(\mathfrak{S}_3)$. -/
theorem not_centralizer_commutator_le_upperCentralSeries_two_fin_three :
    ¬ Subgroup.centralizer (_root_.commutator (Equiv.Perm (Fin 3)) : Set (Equiv.Perm (Fin 3))) ≤
        Subgroup.upperCentralSeries (Equiv.Perm (Fin 3)) 2 := by
  rw [upperCentralSeries_two_fin_three, le_bot_iff]
  exact centralizer_commutator_fin_three_ne_bot

end Equiv.Perm

namespace DihedralGroup

private lemma lowerCentralSeries_one_four_le_center :
    (⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1 ≤ Subgroup.center (DihedralGroup 4) := by
  rw [Subgroup.top_lowerCentralSeries_one, _root_.commutator_def, Subgroup.commutator_le]
  rintro x - y -
  rw [Subgroup.mem_center_iff]
  intro z
  exact (by decide : ∀ a b c : DihedralGroup 4, c * ⁅a, b⁆ = ⁅a, b⁆ * c) x y z

/-- In the dihedral group $D_4$ of order $8$, the first lower central subgroup
$\gamma_1(D_4) = [D_4, D_4]$ is nontrivial ($\ne \bot$). -/
theorem lowerCentralSeries_one_four_ne_bot :
    (⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1 ≠ ⊥ := by
  intro hbot
  have hmem : ⁅sr (0 : ZMod 4), r (1 : ZMod 4)⁆ ∈
      (⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1 := by
    rw [Subgroup.top_lowerCentralSeries_one, _root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hne : ⁅sr (0 : ZMod 4), r (1 : ZMod 4)⁆ ≠ 1 := by decide
  exact hne (Subgroup.mem_bot.mp (hbot ▸ hmem))

/-- In the dihedral group $D_4$ of order $8$, the second lower central subgroup vanishes:
$\gamma_2(D_4) = \bot$. -/
theorem lowerCentralSeries_two_four_eq_bot :
    (⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 2 = ⊥ :=
  (⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries_succ_eq_bot
    lowerCentralSeries_one_four_le_center

/-- In the dihedral group $D_4$ of order $8$, the second upper central subgroup is the full group:
$Z_2(D_4) = \top$. -/
theorem upperCentralSeries_two_four_eq_top :
    Subgroup.upperCentralSeries (DihedralGroup 4) 2 = ⊤ :=
  Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mp
    lowerCentralSeries_two_four_eq_bot

/-- Non-vacuous pairing witness in $D_4$: with $\gamma_1(D_4) \ne \bot$ and $Z_2(D_4) = \top$, one
has $[\gamma_1(D_4), Z_2(D_4)] = \bot$. -/
theorem commutator_lowerCentralSeries_one_upperCentralSeries_two_four :
    ⁅(⊤ : Subgroup (DihedralGroup 4)).lowerCentralSeries 1,
      Subgroup.upperCentralSeries (DihedralGroup 4) 2⁆ = ⊥ :=
  Subgroup.commutator_lowerCentralSeries_upperCentralSeries_succ_eq_bot (DihedralGroup 4) 1

end DihedralGroup
