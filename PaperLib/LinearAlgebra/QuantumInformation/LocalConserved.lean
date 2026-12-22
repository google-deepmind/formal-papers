module

public import PaperLib.LinearAlgebra.QuantumInformation.IteratedDoubling

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# Descent of Local Conserved Quantities and Hokkyo's Reduction Theorem

This module proves Hokkyo's reduction theorem for periodic nearest-neighbor spin chains on
`ZMod N` under local commutator injectivity and uniqueness of length-`2` commutator-bounded
operators, establishing that any `k`-local conserved quantity with `3 ≤ k` and `2 * k ≤ N`
descends to a `3`-local operator whose commutator with the Hamiltonian has support length at most
`2`, together with half-chain support-length sharpness, `U(1)` bond commutator invariance, and a
concrete spin-`1/2` XYZ commutator-injectivity witness under standard Lean axioms.

## Main declarations

- `QuantumInformation.exists_three_local_of_commutator_le`,
  `QuantumInformation.no_local_conserved_of_no_three_local`: inductive length descent and full
  reduction from `k`-local conserved quantities (`3 ≤ k`, `2 * k ≤ N`) to length-`3` obstructions.
- `QuantumInformation.opLen_bondOp_half_eq`,
  `QuantumInformation.commutator_bondOp_sum_subsystemLift_eq_zero`: half-chain support-length
  sharpness (`N / 2 + 1`) and global single-site commutator invariance for weight-balanced bond
  operators.
- `QuantumInformation.xyzInteraction`,
  `QuantumInformation.isLocallyCommutatorInjective_xyz_fin2`: concrete spin-`1/2` XYZ
  nearest-neighbor interaction and its local commutator injectivity proof.

## References

* Shunsuke Sengoku, Haruki Watanabe, *Absence of nontrivial local conserved quantities in a
  class of $U(1)$-symmetric spin-1 chains*, arXiv:2608.17548 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace QuantumInformation

open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma lie_jacobi {A : Type*} [Ring A] (x y z : A) :
    ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆ + ⁅x, ⁅y, z⁆⁆ := by
  simp only [Ring.lie_def]; noncomm_ring

private lemma lie_comm_right {A : Type*} [Ring A] {x y z : A} (h : ⁅y, z⁆ = 0) :
    ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆ := by
  rw [lie_jacobi, h, lie_zero, add_zero]

private lemma lie_four_middle {A : Type*} [Ring A] {a b c : A} (hac : ⁅a, c⁆ = 0) :
    (2 : ℤ) • ⁅⁅⁅a, b⁆, c⁆, b⁆ = ⁅⁅⁅a, b⁆, b⁆, c⁆ - ⁅⁅⁅b, c⁆, b⁆, a⁆ := by
  have h1 : ⁅⁅⁅a, b⁆, c⁆, b⁆ = ⁅⁅⁅a, b⁆, b⁆, c⁆ + ⁅⁅a, b⁆, ⁅c, b⁆⁆ :=
    lie_jacobi ⁅a, b⁆ c b
  have habc : ⁅⁅a, b⁆, c⁆ = -⁅⁅b, c⁆, a⁆ := by
    have h := lie_jacobi a b c
    rw [hac, zero_lie, zero_add] at h
    rw [h, ← lie_skew]
  have hs : ⁅⁅b, c⁆, ⁅a, b⁆⁆ = ⁅⁅a, b⁆, ⁅c, b⁆⁆ := by
    simp only [Ring.lie_def]; noncomm_ring
  have h2 : ⁅⁅⁅a, b⁆, c⁆, b⁆ = -⁅⁅⁅b, c⁆, b⁆, a⁆ - ⁅⁅a, b⁆, ⁅c, b⁆⁆ := by
    rw [habc, neg_lie, lie_jacobi ⁅b, c⁆ a b, neg_add, hs]; abel
  rw [two_zsmul]
  calc
    ⁅⁅⁅a, b⁆, c⁆, b⁆ + ⁅⁅⁅a, b⁆, c⁆, b⁆
      = (⁅⁅⁅a, b⁆, b⁆, c⁆ + ⁅⁅a, b⁆, ⁅c, b⁆⁆) +
          (-⁅⁅⁅b, c⁆, b⁆, a⁆ - ⁅⁅a, b⁆, ⁅c, b⁆⁆) := congrArg₂ (· + ·) h1 h2
    _ = ⁅⁅⁅a, b⁆, b⁆, c⁆ - ⁅⁅⁅b, c⁆, b⁆, a⁆ := by abel

private lemma sum_lie {ι A : Type*} [Ring A] (s : Finset ι) (f : ι → A) (y : A) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma lie_sum {ι A : Type*} [Ring A] (x : A) (s : Finset ι) (f : ι → A) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  simp [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private lemma sum_mem_supportSubmodule {ι σ τ R β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) {s : Finset ι} (t : Finset β)
    (f : β → Matrix (ι → σ) (ι → σ) R) (hf : ∀ x ∈ t, f x ∈ supportSubmodule b s) :
    (∑ x ∈ t, f x) ∈ supportSubmodule b s :=
  Submodule.sum_mem _ hf

private lemma periodicArc_add_mem_of_lt {N : ℕ} (i : ZMod N) {m r : ℕ}
    (hr : r + 1 < m) : periodicArc N (i + (r : ZMod N)) 2 ⊆ periodicArc N i m := by
  intro z hz
  obtain ⟨s, hs, hsz⟩ := mem_periodicArc_iff.mp hz
  refine mem_periodicArc_iff.mpr ⟨r + s, by omega, ?_⟩
  rw [Nat.cast_add, ← add_assoc, hsz]

private lemma comm_H2_H2 {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    {a c : ℕ} (hac : a + 2 ≤ c) (hcN : c + 2 ≤ N) (i : ZMod N) :
    ⁅H2 (i + (a : ZMod N)), H2 (i + (c : ZMod N))⁆ = 0 := by
  have hdisj : Disjoint (periodicArc N (i + (a : ZMod N)) 2)
      (periodicArc N (i + (c : ZMod N)) 2) := by
    rw [Finset.disjoint_left]; intro z hza hzc
    obtain ⟨r₁, hr₁, h₁⟩ := mem_periodicArc_iff.mp hza
    obtain ⟨r₂, hr₂, h₂⟩ := mem_periodicArc_iff.mp hzc
    have heq : i + ((a + r₁ : ℕ) : ZMod N) = i + ((c + r₂ : ℕ) : ZMod N) := by
      rw [Nat.cast_add, Nat.cast_add, ← add_assoc, ← add_assoc, h₁, h₂]
    have := periodicArc_injOn hcN i (by omega : a + r₁ < c + 2) (by omega : c + r₂ < c + 2) heq
    omega
  exact commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one hdisj
    (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _))
    (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _))

private lemma comm_H2_H1 {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j})
    {a c : ℕ} (hsep : c < a ∨ a + 2 ≤ c) (haN : a + 2 ≤ N) (hcN : c < N) (i : ZMod N) :
    ⁅H2 (i + (a : ZMod N)), H1 (i + (c : ZMod N))⁆ = 0 := by
  have hdisj : Disjoint (periodicArc N (i + (a : ZMod N)) 2) {i + (c : ZMod N)} := by
    rw [Finset.disjoint_singleton_right]; intro hc
    obtain ⟨r, hr, hrc⟩ := mem_periodicArc_iff.mp hc
    have heq : i + ((a + r : ℕ) : ZMod N) = i + (c : ZMod N) := by
      rw [Nat.cast_add, ← add_assoc, hrc]
    have := periodicArc_injOn (max_le haN (by omega : c + 1 ≤ N)) i
      (by omega : a + r < max (a + 2) (c + 1)) (by omega : c < max (a + 2) (c + 1)) heq
    omega
  exact commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one hdisj
    (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _)) (hH1 _)

private lemma localPartAt_eq_strictlyLocalProj_of_mem_supported {N : ℕ} [NeZero N]
    {σ τ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) {m : ℕ} (hm1 : 1 ≤ m) (hmN : 2 * m ≤ N)
    {i : ZMod N} {X : Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hX : X ∈ supportSubmodule b (periodicArc N i m)) :
    localPartAt b m i X = strictlyLocalProj b m X := by
  apply (piKroneckerBasis b).repr.injective
  ext α
  by_cases hstr : IsStringAt N m i α
  · rw [repr_localPartAt_of_isStringAt b m i X hstr,
      repr_strictlyLocalProj_of_eq b m X (hstr.stringLen_eq hmN)]
  · rw [repr_localPartAt_of_not_isStringAt b m i X hstr]
    by_cases hlen : stringLen α = m
    · rw [repr_strictlyLocalProj_of_eq b m X hlen]
      by_contra hnz
      have hsub := (mem_supportSubmodule_iff ..).mp hX α (ne_comm.mp hnz)
      have heq_left : α i ≠ none := by
        intro hi0
        have hsub' : stringSupport α ⊆ periodicArc N (i + 1) (m - 1) := by
          intro z hz
          obtain ⟨r, hr, hrz⟩ := mem_periodicArc_iff.mp (hsub hz)
          rcases Nat.eq_zero_or_pos r with rfl | hrpos
          · simp only [Nat.cast_zero, add_zero] at hrz
            exact absurd (hrz ▸ hi0) ((mem_stringSupport_iff α z).mp hz)
          · refine mem_periodicArc_iff.mpr ⟨r - 1, by omega, ?_⟩
            rw [Nat.cast_sub hrpos]; linear_combination hrz
        have hle := (stringLen_le_iff α (m - 1)).mpr ⟨i + 1, hsub'⟩
        omega
      have heq_right : α (i + ((m - 1 : ℕ) : ZMod N)) ≠ none := by
        intro hrm
        have hsub' : stringSupport α ⊆ periodicArc N i (m - 1) := by
          intro z hz
          obtain ⟨r, hr, hrz⟩ := mem_periodicArc_iff.mp (hsub hz)
          refine mem_periodicArc_iff.mpr ⟨r, ?_, hrz⟩
          by_contra hge
          have hre : r = m - 1 := by omega
          subst hre
          exact (mem_stringSupport_iff α z).mp hz (hrz ▸ hrm)
        have hle := (stringLen_le_iff α (m - 1)).mpr ⟨i, hsub'⟩
        omega
      exact hstr ((isStringAt_def ..).mpr ⟨hm1, hsub, heq_left, heq_right⟩)
    · rw [repr_strictlyLocalProj_of_ne b m X hlen]

private lemma strictlyLocalProj_lt_eq_zero_of_mem_strictlyLocal {N : ℕ} [NeZero N]
    {σ τ R : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) {k l : ℕ} (hkl : k ≠ l)
    {X : Matrix (ZMod N → σ) (ZMod N → σ) R} (hX : X ∈ strictlyLocalSubmodule b k) :
    strictlyLocalProj b l X = 0 := by
  apply (piKroneckerBasis b).repr.injective
  ext α
  simp only [map_zero, zero_apply]
  by_cases hlen : stringLen α = l
  · rw [repr_strictlyLocalProj_of_eq b l X hlen]
    by_contra hnz
    exact hkl (((mem_strictlyLocalSubmodule_iff ..).mp hX α hnz).symm.trans hlen)
  · exact repr_strictlyLocalProj_of_ne b l X hlen

private lemma stringLen_eq_of_isStringAt_succ {N : ℕ} [NeZero N] {τ : Type*}
    {m : ℕ} (hm1 : 1 ≤ m) (hmN : 2 * m ≤ N) {i : ZMod N} {α : ZMod N → Option τ}
    (hα : IsStringAt N (m + 1) i α) : stringLen α = m + 1 := by
  rw [isStringAt_def] at hα
  have hle : stringLen α ≤ m + 1 := (stringLen_le_iff α (m + 1)).mpr ⟨i, hα.2.1⟩
  have hge : m + 1 ≤ stringLen α := by
    obtain ⟨i', hi'⟩ := (stringLen_le_iff α (stringLen α)).mp le_rfl
    have hi0 : i ∈ periodicArc N i' (stringLen α) :=
      hi' ((mem_stringSupport_iff α i).mpr hα.2.2.1)
    have him : i + (m : ZMod N) ∈ periodicArc N i' (stringLen α) := by
      have hm_eq : ((m + 1 - 1 : ℕ) : ZMod N) = (m : ZMod N) := by simp
      exact hi' ((mem_stringSupport_iff α _).mpr (hm_eq ▸ hα.2.2.2))
    obtain ⟨r₁, hr₁, hi1⟩ := mem_periodicArc_iff.mp hi0
    obtain ⟨r₂, hr₂, hi2⟩ := mem_periodicArc_iff.mp him
    have hleN := stringLen_le_card N α
    have hdiff : (m : ZMod N) = (r₂ : ZMod N) - (r₁ : ZMod N) := by
      calc (m : ZMod N) = (i + (m : ZMod N)) - i := by ring
        _ = (i' + (r₂ : ZMod N)) - (i' + (r₁ : ZMod N)) := by rw [hi1, hi2]
        _ = (r₂ : ZMod N) - (r₁ : ZMod N) := by ring
    rcases le_or_gt r₁ r₂ with h12 | h21
    · have hc : ((r₂ - r₁ : ℕ) : ZMod N) = (m : ZMod N) := by
        rw [Nat.cast_sub h12]; exact hdiff.symm
      have hv := congrArg ZMod.val hc
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
    · have hc : ((r₁ - r₂ : ℕ) : ZMod N) = ((N - m : ℕ) : ZMod N) := by
        rw [Nat.cast_sub (le_of_lt h21), Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub,
          hdiff]
        ring
      have hv := congrArg ZMod.val hc
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
  exact le_antisymm hle hge

private lemma sum_Ico_diff {M : Type*} [AddCommGroup M] (v : ℕ → M) {a b : ℕ} (hab : a ≤ b) :
    (∑ s ∈ Finset.Ico a b, (v s - v (s + 1))) = v a - v b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; abel

section DescentIdentities

private lemma iteratedDoublingAt_eq_sub_one {N : ℕ} [NeZero N] {σ R : Type*} [Fintype σ]
    [DecidableEq σ] [CommRing R] (H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R)
    {m : ℕ} (hm : 3 ≤ m) (i : ZMod N) :
    iteratedDoublingAt H2 m i =
      ⁅iteratedDoublingAt H2 (m - 1) i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ := by
  conv_lhs => rw [show m = (m - 1) + 1 by omega]
  rw [iteratedDoublingAt_succ H2 (by omega) i, Nat.sub_sub]

private lemma shift_u_diff_boundary {N : ℕ} [NeZero N] {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) R}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j})
    {m : ℕ} (hm4 : 4 ≤ m) (hmN : m ≤ N) {s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m - 3) (i : ZMod N) :
    ⁅⁅iteratedDoublingAt H2 (m - 1) i, H1 (i + (s : ZMod N))⁆, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ +
      ⁅⁅iteratedDoublingAt H2 (m - 1) (i + 1), H1 (i + ((s + 1 : ℕ) : ZMod N))⁆, H2 i⁆ =
        ⁅iteratedDoublingAt H2 m i, H1 (i + (s : ZMod N)) - H1 (i + ((s + 1 : ℕ) : ZMod N))⁆ := by
  have hc1 : ⁅H1 (i + (s : ZMod N)), H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ = 0 := by
    rw [← lie_skew]
    simpa using neg_eq_zero.mpr (comm_H2_H1 b hb_one hH2 hH1 (a := m - 2) (c := s)
      (Or.inl (by omega)) (by omega) (by omega) i)
  have hc2 : ⁅H1 (i + ((s + 1 : ℕ) : ZMod N)), H2 i⁆ = 0 := by
    rw [← lie_skew]
    simpa using neg_eq_zero.mpr (comm_H2_H1 b hb_one hH2 hH1 (a := 0) (c := s + 1)
      (Or.inr (by omega)) (by omega) (by omega) i)
  have hshift : ⁅iteratedDoublingAt H2 (m - 1) (i + 1), H2 i⁆ = -iteratedDoublingAt H2 m i :=
    neg_eq_iff_eq_neg.mp
      (iteratedDoublingAt_eq_neg_comm_shift b hb_one hH2 hm4 hmN i).symm
  rw [lie_comm_right hc1, lie_comm_right hc2, ← iteratedDoublingAt_eq_sub_one H2 (by omega) i,
    hshift, neg_lie, lie_sub]
  abel

private lemma sum_u_weight_identity {N : ℕ} {σ 𝕜 : Type*} [Field 𝕜] {m : ℕ} (hm5 : 5 ≤ m)
    (v : ℕ → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) :
    ((m - 2 : ℕ) : 𝕜) • (v 0 + (2 : 𝕜) • v 1 + ∑ r ∈ Finset.Ico 2 (m - 1), v r) -
        ((m - 1 : ℕ) : 𝕜) • ∑ r ∈ Finset.range (m - 1), v r =
      -(v 0 - v 1 + v (m - 2)) +
        ∑ s ∈ Finset.Ico 1 (m - 3), ((m - 3 - s : ℕ) : 𝕜) • (v s - v (s + 1)) := by
  have htel :
      (∑ s ∈ Finset.Ico 1 (m - 3), ((m - 3 - s : ℕ) : 𝕜) • (v s - v (s + 1))) =
        ((m - 4 : ℕ) : 𝕜) • v 1 - ∑ r ∈ Finset.Ico 2 (m - 2), v r := by
    induction m, hm5 using Nat.le_induction with
    | base => simp
    | succ m hm5 ih =>
      have hico1 : Finset.Ico 1 (m + 1 - 3) = insert (m - 3) (Finset.Ico 1 (m - 3)) := by
        rw [show m + 1 - 3 = m - 3 + 1 by omega, ← Nat.Ico_succ_right_eq_insert_Ico (by omega)]
      have hico2 : Finset.Ico 2 (m + 1 - 2) = insert (m - 2) (Finset.Ico 2 (m - 2)) := by
        rw [show m + 1 - 2 = m - 2 + 1 by omega, ← Nat.Ico_succ_right_eq_insert_Ico (by omega)]
      rw [hico1, Finset.sum_insert (by simp), hico2, Finset.sum_insert (by simp)]
      have hcongr :
          (∑ s ∈ Finset.Ico 1 (m - 3), ((m + 1 - 3 - s : ℕ) : 𝕜) • (v s - v (s + 1))) =
            (∑ s ∈ Finset.Ico 1 (m - 3), ((m - 3 - s : ℕ) : 𝕜) • (v s - v (s + 1))) +
              ∑ s ∈ Finset.Ico 1 (m - 3), (v s - v (s + 1)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [Finset.mem_Ico] at hs
        rw [show m + 1 - 3 - s = m - 3 - s + 1 by omega, Nat.cast_add, Nat.cast_one, add_smul,
          one_smul]
      rw [hcongr, ih, sum_Ico_diff v (by omega : 1 ≤ m - 3), show m + 1 - 3 - (m - 3) = 1 by omega,
        Nat.cast_one, one_smul, show m - 3 + 1 = m - 2 by omega,
        show ((m + 1 - 4 : ℕ) : 𝕜) • v 1 = ((m - 4 : ℕ) : 𝕜) • v 1 + v 1 by
          rw [show m + 1 - 4 = m - 4 + 1 by omega, Nat.cast_add, Nat.cast_one, add_smul, one_smul]]
      abel
  have heq : (∑ r ∈ Finset.range (m - 1), v r) =
      v 0 + v 1 + ∑ r ∈ Finset.Ico 2 (m - 1), v r := by
    rw [← Finset.sum_range_add_sum_Ico v (m := 2) (by omega), Finset.sum_range_succ,
      Finset.sum_range_one]
  have hico_split : Finset.Ico 2 (m - 1) = insert (m - 2) (Finset.Ico 2 (m - 2)) := by
    rw [show m - 1 = m - 2 + 1 by omega, ← Nat.Ico_succ_right_eq_insert_Ico (by omega)]
  rw [heq, htel, hico_split, Finset.sum_insert (by simp)]
  set T := ∑ r ∈ Finset.Ico 2 (m - 2), v r
  rw [show m - 2 = m - 4 + 2 by omega, show m - 1 = m - 4 + 3 by omega]
  ext a c
  simp only [two_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
  ring

private lemma strictlyLocalProj_iteratedDoubling_comm_H_eq {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j})
    {m : ℕ} (hm3 : 3 ≤ m) (hmN : 2 * m ≤ N) (i : ZMod N) :
    strictlyLocalProj b m ⁅iteratedDoublingAt H2 m i, ∑ j : ZMod N, (H2 j + H1 j)⁆ =
      localPartAt b m i
        ⁅iteratedDoublingAt H2 m i,
          (∑ r ∈ Finset.range (m - 1), H2 (i + (r : ZMod N))) +
            ∑ r ∈ Finset.range m, H1 (i + (r : ZMod N))⁆ := by
  let G := iteratedDoublingAt H2 m i
  have hG_at : G ∈ strictlyLocalAtSubmodule b m i :=
    iteratedDoublingAt_mem_strictlyLocalAt b hb_one hb_tr hH2 (by omega) hmN i
  have hG_supp : G ∈ supportSubmodule b (periodicArc N i m) :=
    strictlyLocalAtSubmodule_le_supportSubmodule b m i hG_at
  have hH2_zero : ∀ j : ZMod N, j ∉ periodicArc N i (m - 1) →
      strictlyLocalProj b m ⁅G, H2 j⁆ = 0 := by
    intro j hj
    by_cases hj_right : j = i + ((m - 1 : ℕ) : ZMod N)
    · subst hj_right
      have hmem := commutator_mem_strictlyLocalAt_of_right_overlap b hb_one hb_tr (by omega) hmN
        hG_at (hH2 _)
      exact strictlyLocalProj_lt_eq_zero_of_mem_strictlyLocal b (k := m + 1) (l := m) (by omega)
        ((mem_strictlyLocalSubmodule_iff ..).mpr fun α hnz ↦
          stringLen_eq_of_isStringAt_succ (by omega) hmN
            ((mem_strictlyLocalAtSubmodule_iff ..).mp hmem α hnz))
    · by_cases hj_left : j = i - 1
      · subst hj_left
        have hG' : G ∈ strictlyLocalAtSubmodule b m ((i - 1) + 1) := by simpa using hG_at
        have hmem := commutator_mem_strictlyLocalAt_of_left_overlap b hb_one hb_tr (by omega) hmN
          hG' (hH2 _)
        exact strictlyLocalProj_lt_eq_zero_of_mem_strictlyLocal b (k := m + 1) (l := m) (by omega)
          ((mem_strictlyLocalSubmodule_iff ..).mpr fun α hnz ↦
            stringLen_eq_of_isStringAt_succ (by omega) hmN
              ((mem_strictlyLocalAtSubmodule_iff ..).mp hmem α hnz))
      · have hdisj : Disjoint (periodicArc N i m) (periodicArc N j 2) := by
          rw [Finset.disjoint_left]; intro z hzi hzj
          obtain ⟨r₁, hr₁, h₁⟩ := mem_periodicArc_iff.mp hzi
          obtain ⟨r₂, hr₂, h₂⟩ := mem_periodicArc_iff.mp hzj
          rcases (by omega : r₂ = 0 ∨ r₂ = 1) with rfl | rfl
          · simp only [Nat.cast_zero, add_zero] at h₂
            have hrm : r₁ = m - 1 := by
              by_contra hne; exact hj (mem_periodicArc_iff.mpr ⟨r₁, by omega, h₁.trans h₂.symm⟩)
            subst hrm; exact hj_right (h₂.trans h₁.symm)
          · simp only [Nat.cast_one] at h₂
            rcases Nat.eq_zero_or_pos r₁ with rfl | hr1pos
            · simp only [Nat.cast_zero, add_zero] at h₁
              exact hj_left (by linear_combination h₂ - h₁)
            · exact hj (mem_periodicArc_iff.mpr ⟨r₁ - 1, by omega, by
                rw [Nat.cast_sub hr1pos]; linear_combination h₁ - h₂⟩)
        rw [commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one hdisj hG_supp
          (strictlyLocalAtSubmodule_le_supportSubmodule b 2 j (hH2 j)), map_zero]
  have hH1_zero : ∀ j : ZMod N, j ∉ periodicArc N i m → strictlyLocalProj b m ⁅G, H1 j⁆ = 0 := by
    intro j hj
    rw [commutator_eq_zero_of_mem_supportSubmodule_disjoint b hb_one
      (Finset.disjoint_singleton_right.mpr hj) hG_supp (hH1 j), map_zero]
  have hsum_arc : ∀ (k : ℕ) (hk : k ≤ N) (f : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜),
      (∀ j, j ∉ periodicArc N i k → f j = 0) →
      (∑ j : ZMod N, f j) = ∑ r ∈ Finset.range k, f (i + (r : ZMod N)) := fun k hk f hf ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ (periodicArc N i k)) fun j _ hj ↦ hf j hj]; symm
    refine Finset.sum_bij (fun r _ ↦ i + (r : ZMod N))
      (fun r hr ↦ mem_periodicArc_iff.mpr ⟨r, Finset.mem_range.mp hr, rfl⟩)
      (fun r₁ hr₁ r₂ hr₂ heq ↦ periodicArc_injOn hk i
        (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂) heq)
      (fun j hj ↦ by
        obtain ⟨r, hr, hrj⟩ := mem_periodicArc_iff.mp hj; exact ⟨r, Finset.mem_range.mpr hr, hrj⟩)
      (fun _ _ ↦ rfl)
  have hsum_H2 :
      (∑ j : ZMod N, strictlyLocalProj b m ⁅G, H2 j⁆) =
        strictlyLocalProj b m ⁅G, ∑ r ∈ Finset.range (m - 1), H2 (i + (r : ZMod N))⁆ := by
    rw [hsum_arc (m - 1) (by omega) _ hH2_zero, ← map_sum, ← lie_sum]
  have hsum_H1 :
      (∑ j : ZMod N, strictlyLocalProj b m ⁅G, H1 j⁆) =
        strictlyLocalProj b m ⁅G, ∑ r ∈ Finset.range m, H1 (i + (r : ZMod N))⁆ := by
    rw [hsum_arc m (by omega) _ hH1_zero, ← map_sum, ← lie_sum]
  have hsupp_in :
      ⁅G, (∑ r ∈ Finset.range (m - 1), H2 (i + (r : ZMod N))) +
          ∑ r ∈ Finset.range m, H1 (i + (r : ZMod N))⁆ ∈
        supportSubmodule b (periodicArc N i m) := by
    have h1 : (∑ r ∈ Finset.range (m - 1), H2 (i + (r : ZMod N))) ∈
        supportSubmodule b (periodicArc N i m) :=
      sum_mem_supportSubmodule b _ _ fun r hr ↦
        supportSubmodule_mono b (periodicArc_add_mem_of_lt i
          (by rw [Finset.mem_range] at hr; omega : r + 1 < m))
          (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _))
    have h2 : (∑ r ∈ Finset.range m, H1 (i + (r : ZMod N))) ∈
        supportSubmodule b (periodicArc N i m) :=
      sum_mem_supportSubmodule b _ _ fun r hr ↦
        supportSubmodule_mono b (Finset.singleton_subset_iff.mpr
          (mem_periodicArc_iff.mpr ⟨r, Finset.mem_range.mp hr, rfl⟩)) (hH1 _)
    have hcomm :=
      commutator_mem_supportSubmodule_union b hb_one hG_supp (Submodule.add_mem _ h1 h2)
    rwa [Finset.union_self] at hcomm
  calc
    strictlyLocalProj b m ⁅iteratedDoublingAt H2 m i, ∑ j : ZMod N, (H2 j + H1 j)⁆
      = (∑ j : ZMod N, strictlyLocalProj b m ⁅G, H2 j⁆) +
          ∑ j : ZMod N, strictlyLocalProj b m ⁅G, H1 j⁆ := by
        change strictlyLocalProj b m ⁅G, ∑ j : ZMod N, (H2 j + H1 j)⁆ = _
        rw [lie_sum, map_sum]; simp_rw [lie_add, map_add, Finset.sum_add_distrib]
    _ = strictlyLocalProj b m
          ⁅G, (∑ r ∈ Finset.range (m - 1), H2 (i + (r : ZMod N))) +
            ∑ r ∈ Finset.range m, H1 (i + (r : ZMod N))⁆ := by
        rw [hsum_H2, hsum_H1, ← map_add, ← lie_add]
    _ = _ := (localPartAt_eq_strictlyLocalProj_of_mem_supported b (by omega) hmN hsupp_in).symm

private lemma localPartAt_comm_right_trunc {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*} [Fintype σ]
    [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    (hb_tr : ∀ a : τ, (b (some a)).trace = 0) {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j) {m : ℕ} (hm3 : 3 ≤ m) (hmN : 2 * m ≤ N)
    (i : ZMod N) {S : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hS : S ∈ supportSubmodule b (periodicArc N i (m - 1))) :
    localPartAt b m i ⁅S, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ =
      ⁅localPartAt b (m - 1) i S, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ := by
  have htr := opLen_commutator_sub_localPartAt_right_le b hb_one hH2 hm3 hmN i hS
  have hproj0 : strictlyLocalProj b m (⁅S, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ -
      ⁅localPartAt b (m - 1) i S, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆) = 0 :=
    strictlyLocalProj_eq_zero_of_opLen_lt b (by omega)
  have hloc_mem : ⁅localPartAt b (m - 1) i S, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ ∈
      strictlyLocalAtSubmodule b m i := by
    have hmem := commutator_mem_strictlyLocalAt_of_right_overlap b hb_one hb_tr (l := m - 1)
      (by omega) (by omega) (localPartAt_mem b (m - 1) i S) (by simpa [Nat.sub_sub] using hH2 _)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hmem
  have hsupp_diff : (⁅S, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ -
      ⁅localPartAt b (m - 1) i S, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆) ∈
      supportSubmodule b (periodicArc N i m) := by
    have hunion : periodicArc N i (m - 1) ∪
        periodicArc N (i + ((m - 2 : ℕ) : ZMod N)) 2 ⊆ periodicArc N i m :=
      Finset.union_subset (periodicArc_mono i (by omega))
        (periodicArc_add_mem_of_lt i (r := m - 2) (by omega))
    exact Submodule.sub_mem _ (supportSubmodule_mono b hunion
      (commutator_mem_supportSubmodule_union b hb_one hS
        (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _))))
      (strictlyLocalAtSubmodule_le_supportSubmodule b m i hloc_mem)
  have hloc0 : localPartAt b m i (⁅S, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ -
      ⁅localPartAt b (m - 1) i S, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆) = 0 := by
    rw [localPartAt_eq_strictlyLocalProj_of_mem_supported b (by omega) hmN hsupp_diff, hproj0]
  rw [map_sub, sub_eq_zero] at hloc0
  have hfix : localPartAt b m i ⁅localPartAt b (m - 1) i S, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ =
      ⁅localPartAt b (m - 1) i S, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ := by
    rw [localPartAt_eq_strictlyLocalProj_of_mem_supported b (by omega) hmN
        (strictlyLocalAtSubmodule_le_supportSubmodule b m i hloc_mem),
      strictlyLocalProj_eq_self_of_mem b ((mem_strictlyLocalSubmodule_iff ..).mpr fun α hnz ↦
        ((mem_strictlyLocalAtSubmodule_iff ..).mp hloc_mem α hnz).stringLen_eq hmN)]
  exact hloc0.trans hfix

private lemma localPartAt_comm_left_trunc {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*} [Fintype σ]
    [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    (hb_tr : ∀ a : τ, (b (some a)).trace = 0) {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j) {m : ℕ} (hm3 : 3 ≤ m) (hmN : 2 * m ≤ N)
    (i : ZMod N) {T : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hT : T ∈ supportSubmodule b (periodicArc N (i + 1) (m - 1))) :
    localPartAt b m i ⁅T, H2 i⁆ = ⁅localPartAt b (m - 1) (i + 1) T, H2 i⁆ := by
  have htr := opLen_commutator_sub_localPartAt_left_le b hb_one hH2 hm3 hmN i hT
  have hproj0 : strictlyLocalProj b m
      (⁅T, H2 i⁆ - ⁅localPartAt b (m - 1) (i + 1) T, H2 i⁆) = 0 :=
    strictlyLocalProj_eq_zero_of_opLen_lt b (by omega)
  have hloc_mem : ⁅localPartAt b (m - 1) (i + 1) T, H2 i⁆ ∈
      strictlyLocalAtSubmodule b m i := by
    have hmem := commutator_mem_strictlyLocalAt_of_left_overlap b hb_one hb_tr (l := m - 1)
      (by omega) (by omega) (localPartAt_mem b (m - 1) (i + 1) T) (hH2 i)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hmem
  have hsupp_diff : (⁅T, H2 i⁆ - ⁅localPartAt b (m - 1) (i + 1) T, H2 i⁆) ∈
      supportSubmodule b (periodicArc N i m) := by
    have hunion : periodicArc N (i + 1) (m - 1) ∪ periodicArc N i 2 ⊆ periodicArc N i m := by
      refine Finset.union_subset (fun z hz ↦ ?_) (periodicArc_mono i (by omega))
      obtain ⟨r, hr, hrz⟩ := mem_periodicArc_iff.mp hz
      refine mem_periodicArc_iff.mpr ⟨1 + r, by omega, ?_⟩
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hrz]
    exact Submodule.sub_mem _ (supportSubmodule_mono b hunion
      (commutator_mem_supportSubmodule_union b hb_one hT
        (strictlyLocalAtSubmodule_le_supportSubmodule b 2 i (hH2 i))))
      (strictlyLocalAtSubmodule_le_supportSubmodule b m i hloc_mem)
  have hloc0 : localPartAt b m i
      (⁅T, H2 i⁆ - ⁅localPartAt b (m - 1) (i + 1) T, H2 i⁆) = 0 := by
    rw [localPartAt_eq_strictlyLocalProj_of_mem_supported b (by omega) hmN hsupp_diff, hproj0]
  rw [map_sub, sub_eq_zero] at hloc0
  have hfix : localPartAt b m i ⁅localPartAt b (m - 1) (i + 1) T, H2 i⁆ =
      ⁅localPartAt b (m - 1) (i + 1) T, H2 i⁆ := by
    rw [localPartAt_eq_strictlyLocalProj_of_mem_supported b (by omega) hmN
        (strictlyLocalAtSubmodule_le_supportSubmodule b m i hloc_mem),
      strictlyLocalProj_eq_self_of_mem b ((mem_strictlyLocalSubmodule_iff ..).mpr fun α hnz ↦
        ((mem_strictlyLocalAtSubmodule_iff ..).mp hloc_mem α hnz).stringLen_eq hmN)]
  exact hloc0.trans hfix

private def descentAh {N : ℕ} [NeZero N] {σ 𝕜 : Type*} [Fintype σ] [DecidableEq σ] [Field 𝕜]
    (H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) (m : ℕ) (i : ZMod N) :
    Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 :=
  if m = 4 then
    ⁅iteratedDoublingAt H2 3 i, H2 i⁆ + ((1 : 𝕜) / 2) • ⁅iteratedDoublingAt H2 3 i, H2 (i + 1)⁆
  else
    ⁅iteratedDoublingAt H2 (m - 1) i, ∑ r ∈ Finset.range (m - 3), H2 (i + (r : ZMod N))⁆

private def descentBh {N : ℕ} [NeZero N] {σ 𝕜 : Type*} [Fintype σ] [DecidableEq σ] [Field 𝕜]
    (H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) (m : ℕ) (i : ZMod N) :
    Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 :=
  if m = 4 then
    ((1 : 𝕜) / 2) • ⁅iteratedDoublingAt H2 3 i, H2 i⁆ + ⁅iteratedDoublingAt H2 3 i, H2 (i + 1)⁆
  else
    ⁅iteratedDoublingAt H2 (m - 1) i,
      H2 (i + ((m - 4 : ℕ) : ZMod N)) + H2 (i + ((m - 3 : ℕ) : ZMod N))⁆

private lemma descentAh_mem_supported {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [Field 𝕜] (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j) {m : ℕ} (hm4 : 4 ≤ m) (i : ZMod N) :
    descentAh H2 m i ∈ supportSubmodule b (periodicArc N i (m - 1)) := by
  by_cases hm4e : m = 4
  · subst hm4e; simp only [descentAh, ↓reduceIte]
    have h0 := supportSubmodule_mono b (periodicArc_mono i (l₂ := 3) (by omega))
      (strictlyLocalAtSubmodule_le_supportSubmodule b 2 i (hH2 i))
    have h1 := supportSubmodule_mono b
      (by simpa using periodicArc_add_mem_of_lt i (m := 3) (r := 1) (by omega))
      (strictlyLocalAtSubmodule_le_supportSubmodule b 2 (i + 1) (hH2 (i + 1)))
    have hg := iteratedDoublingAt_mem_supportSubmodule b hb_one hH2 (m := 3) (by omega) i
    have hm0 := commutator_mem_supportSubmodule_union b hb_one hg h0
    have hm1 := commutator_mem_supportSubmodule_union b hb_one hg h1
    rw [Finset.union_self] at hm0 hm1
    exact Submodule.add_mem _ hm0 (Submodule.smul_mem _ _ hm1)
  · simp only [descentAh, hm4e, ↓reduceIte]
    have hs : (∑ r ∈ Finset.range (m - 3), H2 (i + (r : ZMod N))) ∈
        supportSubmodule b (periodicArc N i (m - 1)) :=
      sum_mem_supportSubmodule b _ _ fun r hr ↦ supportSubmodule_mono b
        (periodicArc_add_mem_of_lt i (by rw [Finset.mem_range] at hr; omega : r + 1 < m - 1))
        (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _))
    have hc := commutator_mem_supportSubmodule_union b hb_one
      (iteratedDoublingAt_mem_supportSubmodule b hb_one hH2 (m := m - 1) (by omega) i) hs
    rwa [Finset.union_self] at hc

private lemma descentBh_mem_supported {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [Field 𝕜] (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j) {m : ℕ} (hm4 : 4 ≤ m) (i : ZMod N) :
    descentBh H2 m i ∈ supportSubmodule b (periodicArc N i (m - 1)) := by
  by_cases hm4e : m = 4
  · subst hm4e; simp only [descentBh, ↓reduceIte]
    have h0 := supportSubmodule_mono b (periodicArc_mono i (l₂ := 3) (by omega))
      (strictlyLocalAtSubmodule_le_supportSubmodule b 2 i (hH2 i))
    have h1 := supportSubmodule_mono b
      (by simpa using periodicArc_add_mem_of_lt i (m := 3) (r := 1) (by omega))
      (strictlyLocalAtSubmodule_le_supportSubmodule b 2 (i + 1) (hH2 (i + 1)))
    have hg := iteratedDoublingAt_mem_supportSubmodule b hb_one hH2 (m := 3) (by omega) i
    have hm0 := commutator_mem_supportSubmodule_union b hb_one hg h0
    have hm1 := commutator_mem_supportSubmodule_union b hb_one hg h1
    rw [Finset.union_self] at hm0 hm1
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hm0) hm1
  · simp only [descentBh, hm4e, ↓reduceIte]
    have hs1 := supportSubmodule_mono b (periodicArc_add_mem_of_lt i (m := m - 1) (r := m - 4)
      (by omega)) (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _))
    have hs2 := supportSubmodule_mono b (periodicArc_add_mem_of_lt i (m := m - 1) (r := m - 3)
      (by omega)) (strictlyLocalAtSubmodule_le_supportSubmodule b 2 _ (hH2 _))
    have hc := commutator_mem_supportSubmodule_union b hb_one
      (iteratedDoublingAt_mem_supportSubmodule b hb_one hH2 (m := m - 1) (by omega) i)
      (Submodule.add_mem _ hs1 hs2)
    rwa [Finset.union_self] at hc

private lemma descent_ABh_eq {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [Field 𝕜] [CharZero 𝕜] (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) {H2 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    {m : ℕ} (hm4 : 4 ≤ m) (hmN : m ≤ N) (i : ZMod N) :
    ⁅descentAh H2 m i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ - ⁅descentBh H2 m (i + 1), H2 i⁆ =
      ⁅iteratedDoublingAt H2 m i, ∑ r ∈ Finset.range (m - 1), H2 (i + (r : ZMod N))⁆ := by
  by_cases hm4e : m = 4
  · subst hm4e; simp only [descentAh, descentBh, ↓reduceIte]
    have hac : ⁅H2 i, H2 (i + ((2 : ℕ) : ZMod N))⁆ = 0 := by
      simpa using comm_H2_H2 b hb_one hH2 (a := 0) (c := 2) (by omega) (by omega) i
    have hcast1 : (i + 1) + 1 = i + ((2 : ℕ) : ZMod N) := by simp only [Nat.cast_ofNat]; ring
    have hg4 : iteratedDoublingAt H2 4 i =
        ⁅iteratedDoublingAt H2 3 i, H2 (i + ((2 : ℕ) : ZMod N))⁆ :=
      iteratedDoublingAt_succ H2 (by omega) i
    have hsum3 : (∑ r ∈ Finset.range 3, H2 (i + (r : ZMod N))) =
        H2 i + H2 (i + 1) + H2 (i + ((2 : ℕ) : ZMod N)) := by
      rw [show Finset.range 3 = {0, 1, 2} from rfl]; simp [Finset.sum_insert, add_assoc]
    rw [hsum3, hcast1]
    have ht0 : ⁅⁅iteratedDoublingAt H2 3 i, H2 i⁆, H2 (i + ((2 : ℕ) : ZMod N))⁆ =
        ⁅iteratedDoublingAt H2 4 i, H2 i⁆ := by rw [hg4]; exact lie_comm_right hac
    have ht2 : -⁅⁅iteratedDoublingAt H2 3 (i + 1), H2 (i + ((2 : ℕ) : ZMod N))⁆, H2 i⁆ =
        ⁅iteratedDoublingAt H2 4 i, H2 (i + ((2 : ℕ) : ZMod N))⁆ := by
      have h3s : ⁅iteratedDoublingAt H2 3 (i + 1), H2 i⁆ = -iteratedDoublingAt H2 4 i :=
        neg_eq_iff_eq_neg.mp
          (iteratedDoublingAt_eq_neg_comm_shift b hb_one hH2 (m := 4) (by omega) (by omega) i).symm
      rw [lie_comm_right (by rw [← lie_skew, hac, neg_zero]), h3s, neg_lie, neg_neg]
    have ht1 :
        ((1 : 𝕜) / 2) • ⁅⁅iteratedDoublingAt H2 3 i, H2 (i + 1)⁆, H2 (i + ((2 : ℕ) : ZMod N))⁆ -
          ((1 : 𝕜) / 2) • ⁅⁅iteratedDoublingAt H2 3 (i + 1), H2 (i + 1)⁆, H2 i⁆ =
          ⁅iteratedDoublingAt H2 4 i, H2 (i + 1)⁆ := by
      rw [← smul_sub, iteratedDoublingAt_succ H2 (by omega) i, iteratedDoublingAt_two,
        iteratedDoublingAt_succ H2 (by omega) (i + 1), iteratedDoublingAt_two, hg4,
        iteratedDoublingAt_succ H2 (by omega) i, iteratedDoublingAt_two]
      simp only [Nat.reduceSub, Nat.cast_one]; rw [hcast1]
      have h4 := lie_four_middle (b := H2 (i + 1)) hac
      have hc : ((2 : ℤ) • ⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + ((2 : ℕ) : ZMod N))⁆, H2 (i + 1)⁆ :
          Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) =
          (2 : 𝕜) • ⁅⁅⁅H2 i, H2 (i + 1)⁆, H2 (i + ((2 : ℕ) : ZMod N))⁆, H2 (i + 1)⁆ := by
        rw [two_zsmul, two_smul]
      rw [hc] at h4; rw [← h4, smul_smul]; norm_num
    simp only [Nat.reduceSub, add_lie, smul_lie, lie_add]
    rw [show ∀ a b c d : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜,
        (a + b) - (c + d) = a + (b - c) + (-d) by intros; abel, ht0, ht1, ht2]
  · simp only [descentAh, descentBh, hm4e, ↓reduceIte]
    have hcomm1 : ⁅∑ r ∈ Finset.range (m - 3), H2 (i + (r : ZMod N)),
        H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ = 0 := by
      rw [sum_lie]; exact Finset.sum_eq_zero fun r hr ↦
        comm_H2_H2 b hb_one hH2 (by rw [Finset.mem_range] at hr; omega) (by omega) i
    have hcast_m3 : (i + 1) + ((m - 4 : ℕ) : ZMod N) = i + ((m - 3 : ℕ) : ZMod N) := by
      rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, show 1 + (m - 4) = m - 3 by omega]
    have hcast_m2 : (i + 1) + ((m - 3 : ℕ) : ZMod N) = i + ((m - 2 : ℕ) : ZMod N) := by
      rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add, show 1 + (m - 3) = m - 2 by omega]
    have hcomm2 : ⁅H2 (i + ((m - 3 : ℕ) : ZMod N)) + H2 (i + ((m - 2 : ℕ) : ZMod N)), H2 i⁆ =
        0 := by
      rw [add_lie, ← lie_skew _ (H2 i), ← lie_skew _ (H2 i)]
      have hc3 : ⁅H2 i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ = 0 := by
        simpa using comm_H2_H2 b hb_one hH2 (a := 0) (c := m - 3) (by omega) (by omega) i
      have hc2 : ⁅H2 i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ = 0 := by
        simpa using comm_H2_H2 b hb_one hH2 (a := 0) (c := m - 2) (by omega) (by omega) i
      rw [hc3, hc2, neg_zero, add_zero]
    have hshift : ⁅iteratedDoublingAt H2 (m - 1) (i + 1), H2 i⁆ = -iteratedDoublingAt H2 m i :=
      neg_eq_iff_eq_neg.mp
        (iteratedDoublingAt_eq_neg_comm_shift b hb_one hH2 hm4 (by omega) i).symm
    rw [hcast_m3, hcast_m2, lie_comm_right hcomm1, lie_comm_right hcomm2,
      ← iteratedDoublingAt_eq_sub_one H2 (by omega) i, hshift, neg_lie, sub_neg_eq_add, ← lie_add]
    congr 1; rw [show m - 1 = m - 3 + 2 by omega, show m - 2 = m - 3 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]; push_cast; abel

private lemma descent_ABu_eq {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [CommRing 𝕜] (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜))
    (hb_one : b none = 1) {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j}) {m : ℕ} (hm4 : 4 ≤ m) (hmN : m ≤ N)
    (i : ZMod N) :
    ⁅⁅iteratedDoublingAt H2 (m - 1) i, H1 i + H1 (i + 1)⁆, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ -
      ⁅⁅iteratedDoublingAt H2 (m - 1) (i + 1),
          ∑ r ∈ Finset.range (m - 2), H1 (i + 1 + ((1 + r : ℕ) : ZMod N))⁆, H2 i⁆ =
      ⁅iteratedDoublingAt H2 m i, ∑ r ∈ Finset.range m, H1 (i + (r : ZMod N))⁆ := by
  have hcomm1 : ⁅H1 i + H1 (i + 1), H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ = 0 := by
    rw [add_lie, ← lie_skew _ (H2 _), ← lie_skew _ (H2 _)]
    have hc0 : ⁅H2 (i + ((m - 2 : ℕ) : ZMod N)), H1 i⁆ = 0 := by
      simpa using comm_H2_H1 b hb_one hH2 hH1 (a := m - 2) (c := 0)
        (Or.inl (by omega)) (by omega) (by omega) i
    have hc1 : ⁅H2 (i + ((m - 2 : ℕ) : ZMod N)), H1 (i + 1)⁆ = 0 := by
      simpa using comm_H2_H1 b hb_one hH2 hH1 (a := m - 2) (c := 1)
        (Or.inl (by omega)) (by omega) (by omega) i
    rw [hc0, hc1, neg_zero, add_zero]
  have hsum_shift : (∑ r ∈ Finset.range (m - 2), H1 (i + 1 + ((1 + r : ℕ) : ZMod N))) =
      ∑ r ∈ Finset.range (m - 2), H1 (i + ((2 + r : ℕ) : ZMod N)) :=
    Finset.sum_congr rfl fun r _ ↦ by
      rw [show i + 1 + ((1 + r : ℕ) : ZMod N) = i + ((2 + r : ℕ) : ZMod N) by push_cast; ring]
  have hcomm2 : ⁅∑ r ∈ Finset.range (m - 2), H1 (i + ((2 + r : ℕ) : ZMod N)), H2 i⁆ = 0 := by
    rw [sum_lie]; refine Finset.sum_eq_zero fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    have hc : ⁅H2 i, H1 (i + ((2 + r : ℕ) : ZMod N))⁆ = 0 := by
      simpa using comm_H2_H1 b hb_one hH2 hH1 (a := 0) (c := 2 + r)
        (Or.inr (by omega)) (by omega) (by omega) i
    rw [← lie_skew _ (H2 i), hc, neg_zero]
  have hshift : ⁅iteratedDoublingAt H2 (m - 1) (i + 1), H2 i⁆ = -iteratedDoublingAt H2 m i :=
    neg_eq_iff_eq_neg.mp (iteratedDoublingAt_eq_neg_comm_shift b hb_one hH2 hm4 (by omega) i).symm
  rw [hsum_shift, lie_comm_right hcomm1, lie_comm_right hcomm2,
    ← iteratedDoublingAt_eq_sub_one H2 (by omega) i, hshift, neg_lie, sub_neg_eq_add, ← lie_add]
  congr 1; symm
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ m), Finset.sum_range_succ,
    Finset.sum_range_one]
  congr 1
  · simp
  · refine Finset.sum_bij (fun r _ ↦ r - 2)
      (fun r hr ↦ by rw [Finset.mem_Ico] at hr; simp; omega)
      (fun r₁ hr₁ r₂ hr₂ _ ↦ by rw [Finset.mem_Ico] at hr₁ hr₂; omega)
      (fun s hs ↦ ⟨2 + s, Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hs; omega⟩,
        by omega⟩)
      (fun r hr ↦ by rw [Finset.mem_Ico] at hr; rw [show 2 + (r - 2) = r by omega])

private lemma descent_bridge_four {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j}) (hmN : 8 ≤ N)
    (A B : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜)
    (hA : ∀ i, A i = descentAh H2 4 i + ⁅iteratedDoublingAt H2 3 i, H1 i + H1 (i + 1)⁆)
    (hB : ∀ i, B i = descentBh H2 4 i +
      ⁅iteratedDoublingAt H2 3 i, ∑ r ∈ Finset.range 2, H1 (i + ((1 + r : ℕ) : ZMod N))⁆) :
    ∃ D : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜,
      (∀ i, D i ∈ supportSubmodule b (periodicArc N i 2)) ∧
      ∀ i, A i + B i = ((3 : 𝕜) / 2) • ⁅iteratedDoublingAt H2 3 i,
          (∑ r ∈ Finset.range 2, H2 (i + (r : ZMod N))) +
            ∑ r ∈ Finset.range 3, H1 (i + (r : ZMod N))⁆ +
        (⁅D i, H2 (i + ((1 : ℕ) : ZMod N))⁆ + ⁅D (i + 1), H2 i⁆) := by
  let D : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 :=
    fun i ↦ (-((1 : 𝕜) / 2)) • oneLocalBridge H2 H1 3 i
  refine ⟨D, fun i ↦ Submodule.smul_mem _ _ (oneLocalBridge_mem_supportSubmodule b hb_one hH2 hH1
      (m := 3) (by omega) i), fun i ↦ ?_⟩
  have hsum2 : (∑ r ∈ Finset.range 2, H2 (i + (r : ZMod N))) = H2 i + H2 (i + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  have hsum3 : (∑ r ∈ Finset.range 3, H1 (i + (r : ZMod N))) =
      H1 i + H1 (i + 1) + H1 (i + ((2 : ℕ) : ZMod N)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp [add_assoc]
  have hAhBh : descentAh H2 4 i + descentBh H2 4 i =
      ((3 : 𝕜) / 2) • ⁅iteratedDoublingAt H2 3 i, H2 i + H2 (i + 1)⁆ := by
    simp only [descentAh, descentBh, ↓reduceIte, lie_add]
    ext a c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hAuBu :
      ⁅iteratedDoublingAt H2 3 i, H1 i + H1 (i + 1)⁆ +
        ⁅iteratedDoublingAt H2 3 i, ∑ r ∈ Finset.range 2, H1 (i + ((1 + r : ℕ) : ZMod N))⁆ =
        ⁅iteratedDoublingAt H2 3 i, H1 i + (2 : 𝕜) • H1 (i + 1) + H1 (i + ((2 : ℕ) : ZMod N))⁆ := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, ← lie_add]; congr 1
    simp only [Nat.cast_one, add_zero, Nat.cast_ofNat]
    rw [show (1 + 1 : ℕ) = 2 from rfl, Nat.cast_ofNat, two_smul]; abel
  have hD4 : ⁅D i, H2 (i + ((1 : ℕ) : ZMod N))⁆ + ⁅D (i + 1), H2 i⁆ =
      (-((1 : 𝕜) / 2)) • ⁅iteratedDoublingAt H2 3 i,
        H1 i - H1 (i + 1) + H1 (i + ((2 : ℕ) : ZMod N))⁆ := by
    have hb3 := oneLocalBridge_boundary b hb_one hH2 hH1 (m := 3) (by omega) (by omega) i
    simp only [Nat.reduceSub, Nat.cast_one] at hb3
    simp only [D, smul_lie]; rw [← smul_add, Nat.cast_one, hb3]
  have hu_lin :
      H1 i + (2 : 𝕜) • H1 (i + 1) + H1 (i + ((2 : ℕ) : ZMod N)) =
        ((3 : 𝕜) / 2) • (H1 i + H1 (i + 1) + H1 (i + ((2 : ℕ) : ZMod N))) -
          ((1 : 𝕜) / 2) • (H1 i - H1 (i + 1) + H1 (i + ((2 : ℕ) : ZMod N))) := by
    ext a c; simp only [two_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  rw [hA i, hB i, show (descentAh H2 4 i + ⁅iteratedDoublingAt H2 3 i, H1 i + H1 (i + 1)⁆) +
      (descentBh H2 4 i + ⁅iteratedDoublingAt H2 3 i,
        ∑ r ∈ Finset.range 2, H1 (i + ((1 + r : ℕ) : ZMod N))⁆) =
      (descentAh H2 4 i + descentBh H2 4 i) + (⁅iteratedDoublingAt H2 3 i, H1 i + H1 (i + 1)⁆ +
        ⁅iteratedDoublingAt H2 3 i, ∑ r ∈ Finset.range 2, H1 (i + ((1 + r : ℕ) : ZMod N))⁆) by
      abel,
    hAhBh, hAuBu, hu_lin, lie_sub, lie_smul, lie_smul, hD4, ← hsum2, ← hsum3]
  simp only [lie_add, smul_add, neg_smul]; abel

private lemma descent_bridge_succ {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j}) {m : ℕ} (hm5 : 5 ≤ m) (hmN : 2 * m ≤ N)
    (A B : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜)
    (hA : ∀ i, A i = descentAh H2 m i + ⁅iteratedDoublingAt H2 (m - 1) i, H1 i + H1 (i + 1)⁆)
    (hB : ∀ i, B i = descentBh H2 m i + ⁅iteratedDoublingAt H2 (m - 1) i,
      ∑ r ∈ Finset.range (m - 2), H1 (i + ((1 + r : ℕ) : ZMod N))⁆) :
    let κ : 𝕜 := ((m - 1 : ℕ) : 𝕜) / ((m - 2 : ℕ) : 𝕜)
    ∃ D : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜,
      (∀ i, D i ∈ supportSubmodule b (periodicArc N i (m - 2))) ∧
      ∀ i, A i + B i = κ • ⁅iteratedDoublingAt H2 (m - 1) i,
          (∑ r ∈ Finset.range (m - 2), H2 (i + (r : ZMod N))) +
            ∑ r ∈ Finset.range (m - 1), H1 (i + (r : ZMod N))⁆ +
        (⁅D i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ + ⁅D (i + 1), H2 i⁆) := by
  let hm2_inv : 𝕜 := (((m - 2 : ℕ) : 𝕜))⁻¹
  have hm2_ne : ((m - 2 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let κ : 𝕜 := ((m - 1 : ℕ) : 𝕜) / ((m - 2 : ℕ) : 𝕜)
  let D : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 := fun i ↦
    hm2_inv • twoLocalDiffBridge H2 m i - hm2_inv • oneLocalBridge H2 H1 (m - 1) i +
      ∑ s ∈ Finset.Ico 1 (m - 3), (hm2_inv * ((m - 3 - s : ℕ) : 𝕜)) •
        ⁅iteratedDoublingAt H2 (m - 2) i, H1 (i + (s : ZMod N))⁆
  refine ⟨D, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (twoLocalDiffBridge_mem_supportSubmodule b hb_one hH2 (by omega) i))
      (Submodule.smul_mem _ _ (oneLocalBridge_mem_supportSubmodule b hb_one hH2 hH1
        (m := m - 1) (by omega) i)))
      (Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_)
    rw [Finset.mem_Ico] at hs
    have hunion : periodicArc N i (m - 2) ∪ {i + (s : ZMod N)} ⊆ periodicArc N i (m - 2) :=
      Finset.union_subset (Finset.Subset.refl _)
        (Finset.singleton_subset_iff.mpr (mem_periodicArc_iff.mpr ⟨s, by omega, rfl⟩))
    exact supportSubmodule_mono b hunion (commutator_mem_supportSubmodule_union b hb_one
      (iteratedDoublingAt_mem_supportSubmodule b hb_one hH2 (m := m - 2) (by omega) i) (hH1 _))
  have hm4e : m ≠ 4 := by omega
  have hAhBh : descentAh H2 m i + descentBh H2 m i =
      ⁅iteratedDoublingAt H2 (m - 1) i,
        (∑ r ∈ Finset.range (m - 3), H2 (i + (r : ZMod N))) +
          H2 (i + ((m - 4 : ℕ) : ZMod N)) + H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ := by
    simp only [descentAh, descentBh, hm4e, ↓reduceIte]; rw [← lie_add]; congr 1; abel
  have hAuBu :
      ⁅iteratedDoublingAt H2 (m - 1) i, H1 i + H1 (i + 1)⁆ +
        ⁅iteratedDoublingAt H2 (m - 1) i,
          ∑ r ∈ Finset.range (m - 2), H1 (i + ((1 + r : ℕ) : ZMod N))⁆ =
        ⁅iteratedDoublingAt H2 (m - 1) i,
          H1 i + (2 : 𝕜) • H1 (i + 1) + ∑ r ∈ Finset.Ico 2 (m - 1), H1 (i + (r : ZMod N))⁆ := by
    rw [← lie_add]; congr 1
    have hs : (∑ r ∈ Finset.range (m - 2), H1 (i + ((1 + r : ℕ) : ZMod N))) =
        H1 (i + 1) + ∑ r ∈ Finset.Ico 2 (m - 1), H1 (i + (r : ZMod N)) := by
      rw [show m - 2 = 1 + (m - 3) by omega, Finset.sum_range_add, Finset.sum_range_one,
        add_zero, Nat.cast_one]
      congr 1; refine Finset.sum_bij (fun r _ ↦ 2 + r)
        (fun r hr ↦ Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun s hs ↦ ⟨s - 2, Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hs; omega),
          by rw [Finset.mem_Ico] at hs; omega⟩)
        (fun r _ ↦ by rw [show 1 + (1 + r) = 2 + r by omega])
    rw [hs, two_smul]; abel
  have hD_bd : ⁅D i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ + ⁅D (i + 1), H2 i⁆ =
      hm2_inv • ⁅iteratedDoublingAt H2 (m - 1) i,
        (∑ r ∈ Finset.range (m - 4), -H2 (i + (r : ZMod N))) +
          ((m - 3 : ℕ) : 𝕜) • H2 (i + ((m - 4 : ℕ) : ZMod N)) -
          H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ -
      hm2_inv • ⁅iteratedDoublingAt H2 (m - 1) i,
        H1 i - H1 (i + 1) + H1 (i + ((m - 2 : ℕ) : ZMod N))⁆ +
      ∑ s ∈ Finset.Ico 1 (m - 3), (hm2_inv * ((m - 3 - s : ℕ) : 𝕜)) •
        ⁅iteratedDoublingAt H2 (m - 1) i,
          H1 (i + (s : ZMod N)) - H1 (i + ((s + 1 : ℕ) : ZMod N))⁆ := by
    have hC := twoLocalDiffBridge_boundary b hb_one hH2 hm5 (by omega) i
    have hT := oneLocalBridge_boundary b hb_one hH2 hH1 (m := m - 1) (by omega) (by omega) i
    rw [show m - 1 - 2 = m - 3 by omega, show m - 1 - 1 = m - 2 by omega] at hT
    simp only [D, add_lie, sub_lie, smul_lie, sum_lie]
    rw [add_add_add_comm, sub_add_sub_comm, ← smul_add, ← smul_add, hC, hT,
      ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [← smul_add]; congr 1
    rw [Finset.mem_Ico] at hs
    have h := shift_u_diff_boundary b hb_one hH2 hH1 (m := m - 1) (by omega) (by omega)
      hs.1 (by omega) i
    simp only [Nat.sub_sub] at h
    rwa [show i + 1 + (s : ZMod N) = i + ((s + 1 : ℕ) : ZMod N) by push_cast; ring]
  have hH2_part : descentAh H2 m i + descentBh H2 m i =
      κ • ⁅iteratedDoublingAt H2 (m - 1) i, ∑ r ∈ Finset.range (m - 2), H2 (i + (r : ZMod N))⁆ +
        hm2_inv • ⁅iteratedDoublingAt H2 (m - 1) i,
          (∑ r ∈ Finset.range (m - 4), -H2 (i + (r : ZMod N))) +
            ((m - 3 : ℕ) : 𝕜) • H2 (i + ((m - 4 : ℕ) : ZMod N)) -
            H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ := by
    let v : ℕ → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 := fun r ↦ H2 (i + (r : ZMod N))
    set S := ∑ r ∈ Finset.range (m - 4), v r
    have hs1 : (∑ r ∈ Finset.range (m - 3), v r) = S + v (m - 4) := by
      rw [show m - 3 = m - 4 + 1 by omega, Finset.sum_range_succ]
    have hs2 : (∑ r ∈ Finset.range (m - 2), v r) = S + v (m - 4) + v (m - 3) := by
      rw [show m - 2 = m - 3 + 1 by omega, Finset.sum_range_succ, hs1]
    have hlin : (∑ r ∈ Finset.range (m - 3), v r) + v (m - 4) + v (m - 3) =
        κ • (∑ r ∈ Finset.range (m - 2), v r) +
          hm2_inv • ((∑ r ∈ Finset.range (m - 4), -v r) +
            ((m - 3 : ℕ) : 𝕜) • v (m - 4) - v (m - 3)) := by
      apply smul_right_injective _ hm2_ne; dsimp only
      rw [smul_add ((m - 2 : ℕ) : 𝕜) (κ • _), smul_smul, smul_smul,
        show ((m - 2 : ℕ) : 𝕜) * κ = ((m - 1 : ℕ) : 𝕜) from mul_div_cancel₀ _ hm2_ne,
        show ((m - 2 : ℕ) : 𝕜) * hm2_inv = 1 from mul_inv_cancel₀ hm2_ne, one_smul,
        hs1, hs2, Finset.sum_neg_distrib, show m - 3 = m - 4 + 1 by omega,
        show m - 2 = m - 4 + 2 by omega, show m - 1 = m - 4 + 3 by omega]
      ext a c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; ring
    dsimp only [v] at hlin; rw [hAhBh, hlin, lie_add, lie_smul, lie_smul]
  have hH1_part : ⁅iteratedDoublingAt H2 (m - 1) i, H1 i + H1 (i + 1)⁆ +
      ⁅iteratedDoublingAt H2 (m - 1) i,
        ∑ r ∈ Finset.range (m - 2), H1 (i + ((1 + r : ℕ) : ZMod N))⁆ =
      κ • ⁅iteratedDoublingAt H2 (m - 1) i, ∑ r ∈ Finset.range (m - 1), H1 (i + (r : ZMod N))⁆ -
        hm2_inv • ⁅iteratedDoublingAt H2 (m - 1) i,
          H1 i - H1 (i + 1) + H1 (i + ((m - 2 : ℕ) : ZMod N))⁆ +
        ∑ s ∈ Finset.Ico 1 (m - 3), (hm2_inv * ((m - 3 - s : ℕ) : 𝕜)) •
          ⁅iteratedDoublingAt H2 (m - 1) i,
            H1 (i + (s : ZMod N)) - H1 (i + ((s + 1 : ℕ) : ZMod N))⁆ := by
    let u : ℕ → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 := fun r ↦ H1 (i + (r : ZMod N))
    have hid : u 0 + (2 : 𝕜) • u 1 + ∑ r ∈ Finset.Ico 2 (m - 1), u r =
        κ • (∑ r ∈ Finset.range (m - 1), u r) - hm2_inv • (u 0 - u 1 + u (m - 2)) +
          ∑ s ∈ Finset.Ico 1 (m - 3), (hm2_inv * ((m - 3 - s : ℕ) : 𝕜)) • (u s - u (s + 1)) := by
      apply smul_right_injective _ hm2_ne; dsimp only
      have hk1 : ((m - 2 : ℕ) : 𝕜) * κ = ((m - 1 : ℕ) : 𝕜) := mul_div_cancel₀ _ hm2_ne
      have hk2 : ((m - 2 : ℕ) : 𝕜) * hm2_inv = 1 := mul_inv_cancel₀ hm2_ne
      rw [eq_add_of_sub_eq (sum_u_weight_identity hm5 u), smul_add, smul_sub, smul_smul, hk1,
        smul_smul, hk2, one_smul, Finset.smul_sum, Finset.smul_sum]
      have hsum : (∑ s ∈ Finset.Ico 1 (m - 3), ((m - 2 : ℕ) : 𝕜) •
          (hm2_inv * ((m - 3 - s : ℕ) : 𝕜)) • (u s - u (s + 1))) =
          ∑ s ∈ Finset.Ico 1 (m - 3), ((m - 3 - s : ℕ) : 𝕜) • (u s - u (s + 1)) :=
        Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul, ← mul_assoc, hk2, one_mul]
      rw [hsum]; abel
    have hGu := congrArg (⁅iteratedDoublingAt H2 (m - 1) i, ·⁆) hid
    simp only [lie_add, lie_sub, lie_smul, lie_sum] at hGu
    dsimp only [u] at hGu; simp only [Nat.cast_zero, add_zero, Nat.cast_one] at hGu
    rw [hAuBu]; simp only [lie_add, lie_sub, lie_smul, lie_sum]; exact hGu
  rw [hA i, hB i, show (descentAh H2 m i + ⁅iteratedDoublingAt H2 (m - 1) i, H1 i + H1 (i + 1)⁆) +
      (descentBh H2 m i + ⁅iteratedDoublingAt H2 (m - 1) i,
        ∑ r ∈ Finset.range (m - 2), H1 (i + ((1 + r : ℕ) : ZMod N))⁆) =
      (descentAh H2 m i + descentBh H2 m i) +
        (⁅iteratedDoublingAt H2 (m - 1) i, H1 i + H1 (i + 1)⁆ + ⁅iteratedDoublingAt H2 (m - 1) i,
          ∑ r ∈ Finset.range (m - 2), H1 (i + ((1 + r : ℕ) : ZMod N))⁆) by abel,
    hH2_part, hH1_part, hD_bd]
  change _ = κ • ⁅iteratedDoublingAt H2 (m - 1) i,
      (∑ r ∈ Finset.range (m - 2), H2 (i + (r : ZMod N))) +
        ∑ r ∈ Finset.range (m - 1), H1 (i + (r : ZMod N))⁆ + _
  conv_rhs => lhs; rw [lie_add, smul_add]
  abel

private lemma descent_bridge_identity {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*} [Fintype σ]
    [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j}) {m : ℕ} (hm4 : 4 ≤ m) (hmN : 2 * m ≤ N)
    (A B : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜)
    (hA : ∀ i, A i = descentAh H2 m i + ⁅iteratedDoublingAt H2 (m - 1) i, H1 i + H1 (i + 1)⁆)
    (hB : ∀ i, B i = descentBh H2 m i + ⁅iteratedDoublingAt H2 (m - 1) i,
      ∑ r ∈ Finset.range (m - 2), H1 (i + ((1 + r : ℕ) : ZMod N))⁆) :
    let κ : 𝕜 := ((m - 1 : ℕ) : 𝕜) / ((m - 2 : ℕ) : 𝕜)
    ∃ D : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜,
      (∀ i, D i ∈ supportSubmodule b (periodicArc N i (m - 2))) ∧
      ∀ i, localPartAt b (m - 1) i (A i + B i) =
        κ • strictlyLocalProj b (m - 1)
            ⁅iteratedDoublingAt H2 (m - 1) i, ∑ j : ZMod N, (H2 j + H1 j)⁆ +
          (⁅localPartAt b (m - 2) i (D i), H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ +
            ⁅localPartAt b (m - 2) (i + 1) (D (i + 1)), H2 i⁆) := by
  have hD_ex :
      let κ : 𝕜 := ((m - 1 : ℕ) : 𝕜) / ((m - 2 : ℕ) : 𝕜)
      ∃ D : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜,
        (∀ i, D i ∈ supportSubmodule b (periodicArc N i (m - 2))) ∧
        ∀ i, A i + B i = κ • ⁅iteratedDoublingAt H2 (m - 1) i,
            (∑ r ∈ Finset.range (m - 2), H2 (i + (r : ZMod N))) +
              ∑ r ∈ Finset.range (m - 1), H1 (i + (r : ZMod N))⁆ +
          (⁅D i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ + ⁅D (i + 1), H2 i⁆) := by
    by_cases hm4e : m = 4
    · subst hm4e
      simpa only [Nat.reduceSub, Nat.cast_ofNat] using
        descent_bridge_four b hb_one hH2 hH1 hmN A B hA hB
    · exact descent_bridge_succ b hb_one hH2 hH1 (by omega) hmN A B hA hB
  obtain ⟨D, hD_supp, hAB_eq⟩ := hD_ex
  refine ⟨D, hD_supp, fun i ↦ ?_⟩
  have hR := localPartAt_comm_right_trunc b hb_one hb_tr hH2 (m := m - 1) (by omega) (by omega) i
    (by simpa [Nat.sub_sub] using hD_supp i)
  have hL := localPartAt_comm_left_trunc b hb_one hb_tr hH2 (m := m - 1) (by omega) (by omega) i
    (by simpa [Nat.sub_sub] using hD_supp (i + 1))
  simp only [show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega] at hR hL
  rw [hAB_eq i, map_add, map_add, map_smul,
    strictlyLocalProj_iteratedDoubling_comm_H_eq b hb_one hb_tr hH2 hH1 (by omega) (by omega) i,
    hR, hL, show m - 1 - 1 = m - 2 by omega]

private lemma descent_scaled_proj_eq {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j}) (hInj : IsLocallyCommutatorInjective H2)
    (hB : ∀ X ∈ commutatorBoundedSubmodule b (∑ j : ZMod N, (H2 j + H1 j)) 2,
      ∃ c : 𝕜, X = c • ∑ j : ZMod N, H2 j)
    {m : ℕ} (hm4 : 4 ≤ m) (hmN : 2 * m ≤ N) {Q : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hQ : opLen b Q = m) (hQH : opLen b ⁅Q, ∑ j : ZMod N, (H2 j + H1 j)⁆ ≤ m - 1) :
    iteratedDoublingSum H2 (m - 1) ≠ 0 ∧ ∃ Xm1 ∈ strictlyLocalSubmodule (N := N) b (m - 1),
      strictlyLocalProj b m ⁅iteratedDoublingSum H2 m, ∑ j : ZMod N, (H2 j + H1 j)⁆ +
        strictlyLocalProj b m ⁅Xm1, ∑ j : ZMod N, (H2 j + H1 j)⁆ = 0 := by
  let H := ∑ j : ZMod N, (H2 j + H1 j)
  have hQ_le : opLen b Q ≤ m := hQ.le
  have hXm_ne : strictlyLocalProj b m Q ≠ 0 :=
    ((opLen_eq_iff_le_and_strictlyLocalProj_ne_zero b (by omega) Q).mp hQ).2
  have hXm_mem : strictlyLocalProj b m Q ∈ commutatorBoundedSubmodule b H m := by
    refine (mem_commutatorBoundedSubmodule_iff b H m _).mpr ⟨strictlyLocalProj_mem b m Q, ?_⟩
    have hrem : opLen b ⁅Q - strictlyLocalProj b m Q, H⁆ ≤ m := by
      simpa [H, Nat.sub_add_cancel (by omega : 1 ≤ m)] using
        opLen_commutator_le_succ b hb_one hH2 hH1 (opLen_sub_strictlyLocalProj_le b hQ_le)
    rw [show ⁅strictlyLocalProj b m Q, H⁆ = ⁅Q, H⁆ + (-1 : 𝕜) • ⁅Q - strictlyLocalProj b m Q, H⁆
      by rw [sub_lie, neg_one_smul]; abel]
    exact (opLen_add_le b _ _).trans (max_le (by dsimp [H] at *; omega)
      ((opLen_smul_le b _ _).trans hrem))
  obtain ⟨c, hc⟩ := eq_smul_iteratedDoublingSum_of_mem_commutatorBounded b hb_one hb_tr hH2 hH1 hInj
    hB (by omega) hmN hXm_mem
  have hc0 : c ≠ 0 := fun h0 ↦ hXm_ne (by rw [h0, zero_smul] at hc; exact hc)
  let Q₁ := c⁻¹ • Q
  have hQ₁_proj : strictlyLocalProj b m Q₁ = iteratedDoublingSum H2 m := by
    rw [map_smul, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hG_ne : iteratedDoublingSum H2 m ≠ 0 :=
    fun h0 ↦ hXm_ne (by rw [h0, smul_zero] at hc; exact hc)
  have hG_prev_ne : iteratedDoublingSum H2 (m - 1) ≠ 0 := by
    intro h0; apply hG_ne; rw [iteratedDoublingSum_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hloc := localPartAt_sum_of_mem_strictlyLocalAtSubmodule b (by omega : 2 * (m - 1) ≤ N)
      (iteratedDoublingAt_mem_strictlyLocalAt b hb_one hb_tr hH2 (by omega) (by omega)) i
    rw [← iteratedDoublingSum_def, h0, map_zero] at hloc
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), iteratedDoublingAt_succ H2 (by omega) i,
      ← hloc, zero_lie]
  let Xm1 := strictlyLocalProj b (m - 1) Q₁
  let R := Q₁ - iteratedDoublingSum H2 m - Xm1
  have hR_le : opLen b R ≤ m - 2 := by
    have hdiff0 : opLen b (Q₁ - iteratedDoublingSum H2 m) ≤ m - 1 := by
      rw [← hQ₁_proj]; exact opLen_sub_strictlyLocalProj_le b ((opLen_smul_le b c⁻¹ Q).trans hQ_le)
    have hGm_strict : iteratedDoublingSum H2 m ∈ strictlyLocalSubmodule b m := by
      rw [iteratedDoublingSum_def]
      exact sum_mem_strictlyLocalSubmodule b hmN
        (iteratedDoublingAt_mem_strictlyLocalAt b hb_one hb_tr hH2 (by omega) hmN)
    have hproj : strictlyLocalProj b (m - 1) (Q₁ - iteratedDoublingSum H2 m) = Xm1 := by
      rw [map_sub, strictlyLocalProj_lt_eq_zero_of_mem_strictlyLocal b (k := m) (l := m - 1)
        (by omega) hGm_strict, sub_zero]
    have hR0 := opLen_sub_strictlyLocalProj_le b hdiff0
    rwa [hproj, Nat.sub_sub] at hR0
  refine ⟨hG_prev_ne, Xm1, strictlyLocalProj_mem b (m - 1) Q₁, ?_⟩
  have h1 : strictlyLocalProj b m ⁅Q₁, H⁆ = 0 := strictlyLocalProj_eq_zero_of_opLen_lt b (by
    rw [smul_lie]; have := opLen_smul_le b c⁻¹ ⁅Q, H⁆; dsimp [H] at this ⊢; omega)
  have h2 : strictlyLocalProj b m ⁅R, H⁆ = 0 := strictlyLocalProj_eq_zero_of_opLen_lt b (by
    have := opLen_commutator_le_succ b hb_one hH2 hH1 hR_le; dsimp [H] at this ⊢; omega)
  rw [show Q₁ = iteratedDoublingSum H2 m + Xm1 + R by dsimp [R]; abel,
    add_lie, add_lie, map_add, map_add, h2, add_zero] at h1
  exact h1

private lemma descent_AB_boundary_eq {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j}) (hInj : IsLocallyCommutatorInjective H2)
    {m : ℕ} (hm4 : 4 ≤ m) (hmN : 2 * m ≤ N)
    {Xm1 : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜} (hXm1 : Xm1 ∈ strictlyLocalSubmodule b (m - 1))
    (hproj_m_eq : strictlyLocalProj b m ⁅iteratedDoublingSum H2 m, ∑ j : ZMod N, (H2 j + H1 j)⁆ +
      strictlyLocalProj b m ⁅Xm1, ∑ j : ZMod N, (H2 j + H1 j)⁆ = 0)
    (A B : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜)
    (hA : ∀ i, A i = descentAh H2 m i + ⁅iteratedDoublingAt H2 (m - 1) i, H1 i + H1 (i + 1)⁆)
    (hB : ∀ i, B i = descentBh H2 m i + ⁅iteratedDoublingAt H2 (m - 1) i,
      ∑ r ∈ Finset.range (m - 2), H1 (i + ((1 + r : ℕ) : ZMod N))⁆) :
    ∃ w : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜,
      (∀ i, w i ∈ strictlyLocalAtSubmodule b (m - 2) i) ∧
      ∀ i, localPartAt b (m - 1) i (A i + B i) =
        -⁅w (i + 1), H2 i⁆ - ⁅w i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ := by
  let H := ∑ j : ZMod N, (H2 j + H1 j)
  have hA_supp : ∀ i, A i ∈ supportSubmodule b (periodicArc N i (m - 1)) := fun i ↦ by
    have hm1 (r : ℕ) (hr : r < m - 1) := supportSubmodule_mono b (Finset.singleton_subset_iff.mpr
      (mem_periodicArc_iff.mpr ⟨r, hr, rfl⟩ : _ ∈ periodicArc N i (m - 1)))
      (hH1 (i + (r : ZMod N)))
    have h1 : H1 i ∈ supportSubmodule b (periodicArc N i (m - 1)) := by
      simpa using hm1 0 (by omega)
    have h2 : H1 (i + 1) ∈ supportSubmodule b (periodicArc N i (m - 1)) := by
      simpa using hm1 1 (by omega)
    have hAu := commutator_mem_supportSubmodule_union b hb_one
      (iteratedDoublingAt_mem_supportSubmodule b hb_one hH2 (m := m - 1) (by omega) i)
      (Submodule.add_mem _ h1 h2)
    rw [Finset.union_self] at hAu
    rw [hA i]; exact Submodule.add_mem _ (descentAh_mem_supported b hb_one hH2 hm4 i) hAu
  have hB_supp : ∀ i, B i ∈ supportSubmodule b (periodicArc N i (m - 1)) := fun i ↦ by
    have hs : (∑ r ∈ Finset.range (m - 2), H1 (i + ((1 + r : ℕ) : ZMod N))) ∈
        supportSubmodule b (periodicArc N i (m - 1)) :=
      sum_mem_supportSubmodule b _ _ fun r hr ↦ supportSubmodule_mono b
        (Finset.singleton_subset_iff.mpr (mem_periodicArc_iff.mpr
          ⟨1 + r, by rw [Finset.mem_range] at hr; omega, rfl⟩)) (hH1 _)
    have hBu := commutator_mem_supportSubmodule_union b hb_one
      (iteratedDoublingAt_mem_supportSubmodule b hb_one hH2 (m := m - 1) (by omega) i) hs
    rw [Finset.union_self] at hBu
    rw [hB i]; exact Submodule.add_mem _ (descentBh_mem_supported b hb_one hH2 hm4 i) hBu
  let a : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 := fun i ↦ localPartAt b (m - 1) i (A i)
  let bL : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 := fun i ↦ localPartAt b (m - 1) i (B i)
  have hGm_loc : ∀ i : ZMod N, strictlyLocalProj b m ⁅iteratedDoublingAt H2 m i, H⁆ =
      ⁅a i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ - ⁅bL (i + 1), H2 i⁆ := fun i ↦ by
    have h1 := descent_ABh_eq b hb_one hH2 hm4 (by omega) i
    have h2 := descent_ABu_eq b hb_one hH2 hH1 hm4 (by omega) i
    have hAB : ⁅A i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ - ⁅B (i + 1), H2 i⁆ =
        ⁅iteratedDoublingAt H2 m i, (∑ r ∈ Finset.range (m - 1), H2 (i + (r : ZMod N))) +
          ∑ r ∈ Finset.range m, H1 (i + (r : ZMod N))⁆ := by
      rw [hA i, hB (i + 1)]; simp only [add_lie]
      rw [show (⁅descentAh H2 m i, _⁆ + ⁅⁅_, H1 i + H1 (i + 1)⁆, _⁆) -
          (⁅descentBh H2 m (i + 1), _⁆ + ⁅⁅_, ∑ r ∈ Finset.range (m - 2), _⁆, _⁆) =
          (⁅descentAh H2 m i, _⁆ - ⁅descentBh H2 m (i + 1), _⁆) +
            (⁅⁅_, H1 i + H1 (i + 1)⁆, _⁆ - ⁅⁅_, ∑ r ∈ Finset.range (m - 2), _⁆, _⁆) by abel,
        h1, h2, ← lie_add]
    rw [strictlyLocalProj_iteratedDoubling_comm_H_eq b hb_one hb_tr hH2 hH1 (by omega) hmN i,
      ← hAB, map_sub, localPartAt_comm_right_trunc b hb_one hb_tr hH2 (by omega) hmN i (hA_supp i),
      localPartAt_comm_left_trunc b hb_one hb_tr hH2 (by omega) hmN i (hB_supp (i + 1))]
  have hbd_m : ∀ i : ZMod N, ⁅localPartAt b (m - 1) i Xm1 + a i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ +
      ⁅localPartAt b (m - 1) (i + 1) Xm1 - bL (i + 1), H2 i⁆ = 0 := by
    have hsum_m : (∑ i : ZMod N,
        (⁅localPartAt b (m - 1) i Xm1 + a i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ +
          ⁅localPartAt b (m - 1) (i + 1) Xm1 - bL (i + 1), H2 i⁆)) = 0 := by
      have h1 : strictlyLocalProj b m ⁅iteratedDoublingSum H2 m, H⁆ =
          ∑ i : ZMod N, (⁅a i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ - ⁅bL (i + 1), H2 i⁆) := by
        rw [iteratedDoublingSum_def, sum_lie, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hGm_loc i
      have h2 := strictlyLocalProj_commutator_eq b hb_one hb_tr hH2 hH1 (l := m - 1) (by omega)
        (by omega) hXm1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.sub_sub] at h2
      rw [h1, h2, ← Finset.sum_add_distrib] at hproj_m_eq
      rw [← hproj_m_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [add_lie, sub_lie]; abel
    have hmem_at : ∀ i : ZMod N,
        (⁅localPartAt b (m - 1) i Xm1 + a i, H2 (i + ((m - 2 : ℕ) : ZMod N))⁆ +
          ⁅localPartAt b (m - 1) (i + 1) Xm1 - bL (i + 1), H2 i⁆) ∈
          strictlyLocalAtSubmodule b m i := fun i ↦ by
      have hr := commutator_mem_strictlyLocalAt_of_right_overlap b hb_one hb_tr (l := m - 1)
        (by omega) (by omega) (Submodule.add_mem _ (localPartAt_mem b (m - 1) i Xm1)
          (localPartAt_mem b (m - 1) i (A i))) (by simpa [Nat.sub_sub] using hH2 _)
      have hl := commutator_mem_strictlyLocalAt_of_left_overlap b hb_one hb_tr (l := m - 1)
        (by omega) (by omega) (Submodule.sub_mem _ (localPartAt_mem b (m - 1) (i + 1) Xm1)
          (localPartAt_mem b (m - 1) (i + 1) (B (i + 1)))) (hH2 i)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hr hl; exact Submodule.add_mem _ hr hl
    intro i; have hloc := localPartAt_sum_of_mem_strictlyLocalAtSubmodule b hmN hmem_at i
    rw [hsum_m, map_zero] at hloc; exact hloc.symm
  have hbr : ∀ j : ZMod N, ∃ W : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜,
      W ∈ strictlyLocalAtSubmodule b (m - 2) (j + 1) ∧
        localPartAt b (m - 1) j Xm1 + a j = -⁅W, H2 j⁆ ∧
        localPartAt b (m - 1) (j + 1) Xm1 - bL (j + 1) =
          ⁅W, H2 (j + ((m - 2 : ℕ) : ZMod N))⁆ := fun j ↦ by
    obtain ⟨W, ⟨hWm, hWA, hWB⟩, _⟩ := exists_unique_bridge_of_boundary_eq b hb_one hb_tr hH2 hInj
      (m := m - 1) (by omega) (by omega) j
      (Submodule.add_mem _ (localPartAt_mem b (m - 1) j Xm1) (localPartAt_mem b (m - 1) j (A j)))
      (Submodule.sub_mem _ (localPartAt_mem b (m - 1) (j + 1) Xm1)
        (localPartAt_mem b (m - 1) (j + 1) (B (j + 1)))) (by simpa [Nat.sub_sub] using hbd_m j)
    exact ⟨W, by simpa [Nat.sub_sub] using hWm, hWA, by simpa [Nat.sub_sub] using hWB⟩
  choose W hW_mem hW_left hW_right using hbr
  refine ⟨fun i ↦ W (i - 1), fun i ↦ by simpa using hW_mem (i - 1), fun i ↦ ?_⟩
  have hR := hW_right (i - 1)
  have hshift : (i - 1) + ((m - 2 : ℕ) : ZMod N) = i + ((m - 3 : ℕ) : ZMod N) := by
    rw [show m - 2 = 1 + (m - 3) by omega, Nat.cast_add, Nat.cast_one]; ring
  simp only [sub_add_cancel, hshift] at hR
  have hL' : localPartAt b (m - 1) i Xm1 + a i = -⁅W (i + 1 - 1), H2 i⁆ := by simpa using hW_left i
  have hsub := congrArg₂ (· - ·) hL' hR
  rw [map_add]; change a i + bL i = _
  rwa [show (localPartAt b (m - 1) i Xm1 + a i) - (localPartAt b (m - 1) i Xm1 - bL i) =
    a i + bL i by abel] at hsub

private lemma one_step_descent {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j}) (hInj : IsLocallyCommutatorInjective H2)
    (hB : ∀ X ∈ commutatorBoundedSubmodule b (∑ j : ZMod N, (H2 j + H1 j)) 2,
      ∃ c : 𝕜, X = c • ∑ j : ZMod N, H2 j)
    {m : ℕ} (hm4 : 4 ≤ m) (hmN : 2 * m ≤ N) {Q : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hQ : opLen b Q = m) (hQH : opLen b ⁅Q, ∑ j : ZMod N, (H2 j + H1 j)⁆ ≤ m - 1) :
    ∃ Q' : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜,
      opLen b Q' = m - 1 ∧ opLen b ⁅Q', ∑ j : ZMod N, (H2 j + H1 j)⁆ ≤ m - 2 := by
  let H := ∑ j : ZMod N, (H2 j + H1 j)
  obtain ⟨hG_prev_ne, Xm1, hXm1, hproj_m_eq⟩ :=
    descent_scaled_proj_eq b hb_one hb_tr hH2 hH1 hInj hB hm4 hmN hQ hQH
  let A : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 :=
    fun i ↦ descentAh H2 m i + ⁅iteratedDoublingAt H2 (m - 1) i, H1 i + H1 (i + 1)⁆
  let B : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 := fun i ↦ descentBh H2 m i +
    ⁅iteratedDoublingAt H2 (m - 1) i, ∑ r ∈ Finset.range (m - 2), H1 (i + ((1 + r : ℕ) : ZMod N))⁆
  obtain ⟨w, hw_mem, hab_w⟩ := descent_AB_boundary_eq b hb_one hb_tr hH2 hH1 hInj hm4 hmN hXm1
    hproj_m_eq A B (fun _ ↦ rfl) (fun _ ↦ rfl)
  obtain ⟨D, _, hD_eq⟩ := descent_bridge_identity b hb_one hb_tr hH2 hH1 hm4 hmN A B
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  let κ : 𝕜 := ((m - 1 : ℕ) : 𝕜) / ((m - 2 : ℕ) : 𝕜)
  have hκ_ne : κ ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  let d : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 := fun i ↦ localPartAt b (m - 2) i (D i)
  let v : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 := fun i ↦ -(κ⁻¹ • (w i + d i))
  let V : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜 := ∑ j : ZMod N, v j
  have hv_mem : ∀ i, v i ∈ strictlyLocalAtSubmodule b (m - 2) i := fun i ↦ Submodule.neg_mem _
    (Submodule.smul_mem _ _ (Submodule.add_mem _ (hw_mem i) (localPartAt_mem b (m - 2) i (D i))))
  have hV_mem : V ∈ strictlyLocalSubmodule b (m - 2) :=
    sum_mem_strictlyLocalSubmodule b (by omega) hv_mem
  have hV_comm : strictlyLocalProj b (m - 1) ⁅V, H⁆ =
      strictlyLocalProj b (m - 1) ⁅iteratedDoublingSum H2 (m - 1), H⁆ := by
    have h1 := strictlyLocalProj_commutator_eq b hb_one hb_tr hH2 hH1 (l := m - 2) (by omega)
      (by omega) hV_mem
    simp only [show m - 2 - 1 = m - 3 by omega, show m - 2 + 1 = m - 1 by omega] at h1; rw [h1]
    have hV_loc : ∀ i, localPartAt b (m - 2) i V = v i := fun i ↦
      localPartAt_sum_of_mem_strictlyLocalAtSubmodule b (by omega) hv_mem i
    have hterm : ∀ i : ZMod N,
        ⁅localPartAt b (m - 2) i V, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ +
          ⁅localPartAt b (m - 2) (i + 1) V, H2 i⁆ =
          strictlyLocalProj b (m - 1) ⁅iteratedDoublingAt H2 (m - 1) i, H⁆ := fun i ↦ by
      rw [hV_loc i, hV_loc (i + 1)]
      have heq := hD_eq i; rw [hab_w i] at heq
      have hκ_step : κ • strictlyLocalProj b (m - 1) ⁅iteratedDoublingAt H2 (m - 1) i, H⁆ =
          -(⁅w i + d i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ + ⁅w (i + 1) + d (i + 1), H2 i⁆) := by
        have := congrArg (· - (⁅d i, H2 (i + ((m - 3 : ℕ) : ZMod N))⁆ + ⁅d (i + 1), H2 i⁆)) heq
        dsimp [d] at *; rw [add_sub_cancel_right] at this
        rw [← this]; simp only [add_lie]; abel
      have hκ_inv := congrArg (κ⁻¹ • ·) hκ_step; rw [inv_smul_smul₀ hκ_ne] at hκ_inv
      rw [hκ_inv]; dsimp [v]; simp only [neg_lie, smul_neg, smul_add, add_lie, smul_lie]; abel
    simp_rw [hterm, ← map_sum, ← sum_lie, ← iteratedDoublingSum_def]
  let Q' := iteratedDoublingSum H2 (m - 1) - V
  have hG_strict : iteratedDoublingSum H2 (m - 1) ∈ strictlyLocalSubmodule b (m - 1) := by
    rw [iteratedDoublingSum_def]; exact sum_mem_strictlyLocalSubmodule b (by omega)
      (iteratedDoublingAt_mem_strictlyLocalAt b hb_one hb_tr hH2 (by omega) (by omega))
  have hV_le : opLen b V ≤ m - 2 :=
    (opLen_le_iff ..).mpr fun α h ↦ ((mem_strictlyLocalSubmodule_iff ..).mp hV_mem α h).le
  have hQ'_le : opLen b Q' ≤ m - 1 := by
    have hG_le : opLen b (iteratedDoublingSum H2 (m - 1)) ≤ m - 1 :=
      (opLen_le_iff ..).mpr fun α h ↦ ((mem_strictlyLocalSubmodule_iff ..).mp hG_strict α h).le
    rw [show Q' = iteratedDoublingSum H2 (m - 1) + (-1 : 𝕜) • V by simp [Q', sub_eq_add_neg]]
    exact (opLen_add_le b _ _).trans (max_le hG_le ((opLen_smul_le b _ _).trans (by omega)))
  have hQ'_proj : strictlyLocalProj b (m - 1) Q' ≠ 0 := by
    rw [show Q' = iteratedDoublingSum H2 (m - 1) + (-1 : 𝕜) • V by simp [Q', sub_eq_add_neg],
      map_add, map_smul, strictlyLocalProj_eq_self_of_mem b hG_strict,
      strictlyLocalProj_lt_eq_zero_of_mem_strictlyLocal b (k := m - 2) (l := m - 1) (by omega)
        hV_mem, smul_zero, add_zero]
    exact hG_prev_ne
  refine ⟨Q',
    (opLen_eq_iff_le_and_strictlyLocalProj_ne_zero b (by omega) Q').mpr ⟨hQ'_le, hQ'_proj⟩, ?_⟩
  have hQ'H_le : opLen b ⁅Q', H⁆ ≤ m - 1 := by
    have h1 : opLen b ⁅iteratedDoublingSum H2 (m - 1), H⁆ ≤ m - 1 :=
      ((mem_commutatorBoundedSubmodule_iff b H (m - 1) _).mp
        (iteratedDoublingSum_mem_commutatorBounded b hb_one hb_tr hH2 hH1 (m := m - 1)
          (by omega) (by omega))).2
    have h2 : opLen b ⁅V, H⁆ ≤ m - 1 := by
      simpa [H, show m - 2 + 1 = m - 1 by omega] using
        opLen_commutator_le_succ b hb_one hH2 hH1 hV_le
    rw [show Q' = iteratedDoublingSum H2 (m - 1) + (-1 : 𝕜) • V by simp [Q', sub_eq_add_neg],
      add_lie, smul_lie]
    exact (opLen_add_le b _ _).trans (max_le h1 ((opLen_smul_le b _ _).trans h2))
  have hQ'H_proj0 : strictlyLocalProj b (m - 1) ⁅Q', H⁆ = 0 := by
    rw [sub_lie, map_sub, hV_comm, sub_self]
  simpa [hQ'H_proj0, show m - 1 - 1 = m - 2 by omega] using opLen_sub_strictlyLocalProj_le b hQ'H_le

end DescentIdentities

section HokkyoReduction

/-- Hokkyo's inductive descent theorem: under local commutator injectivity and one-dimensionality
of `commutatorBoundedSubmodule b H 2`, any operator `Q` of support length `m` (`3 ≤ m`,
`2 * m ≤ N`) satisfying `opLen b ⁅Q, H⁆ ≤ m - 1` yields a `3`-local operator `R` satisfying
`opLen b ⁅R, H⁆ ≤ 2`. -/
theorem exists_three_local_of_commutator_le {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j}) (hInj : IsLocallyCommutatorInjective H2)
    (hB : ∀ X ∈ commutatorBoundedSubmodule b (∑ j : ZMod N, (H2 j + H1 j)) 2,
      ∃ c : 𝕜, X = c • ∑ j : ZMod N, H2 j)
    {m : ℕ} (hm3 : 3 ≤ m) (hmN : 2 * m ≤ N) {Q : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hQ : opLen b Q = m) (hQH : opLen b ⁅Q, ∑ j : ZMod N, (H2 j + H1 j)⁆ ≤ m - 1) :
    ∃ R : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜,
      opLen b R = 3 ∧ opLen b ⁅R, ∑ j : ZMod N, (H2 j + H1 j)⁆ ≤ 2 := by
  induction m, hm3 using Nat.le_induction generalizing Q with
  | base => exact ⟨Q, hQ, hQH⟩
  | succ m hm3 ih =>
    obtain ⟨Q', hQ', hQ'H⟩ := one_step_descent b hb_one hb_tr hH2 hH1 hInj hB (by omega) hmN hQ hQH
    exact ih (by omega) hQ' (by simpa [Nat.add_sub_cancel] using hQ'H)

/-- Hokkyo's non-integrability criterion: under local commutator injectivity and one-dimensionality
of `commutatorBoundedSubmodule b H 2`, absence of `3`-local operators `R` with `opLen b ⁅R, H⁆ ≤ 2`
precludes every `k`-local conserved quantity with `3 ≤ k` and `2 * k ≤ N`. -/
theorem no_local_conserved_of_no_three_local {N : ℕ} [NeZero N] {σ τ 𝕜 : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [Field 𝕜] [CharZero 𝕜]
    (b : Module.Basis (Option τ) 𝕜 (Matrix σ σ 𝕜)) (hb_one : b none = 1)
    (hb_tr : ∀ a : τ, (b (some a)).trace = 0)
    {H2 H1 : ZMod N → Matrix (ZMod N → σ) (ZMod N → σ) 𝕜}
    (hH2 : ∀ j, H2 j ∈ strictlyLocalAtSubmodule b 2 j)
    (hH1 : ∀ j, H1 j ∈ supportSubmodule b {j}) (hInj : IsLocallyCommutatorInjective H2)
    (hB : ∀ X ∈ commutatorBoundedSubmodule b (∑ j : ZMod N, (H2 j + H1 j)) 2,
      ∃ c : 𝕜, X = c • ∑ j : ZMod N, H2 j)
    (hno3 : ∀ R : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜,
      opLen b R = 3 → ¬ opLen b ⁅R, ∑ j : ZMod N, (H2 j + H1 j)⁆ ≤ 2)
    {k : ℕ} (hk3 : 3 ≤ k) (hkN : 2 * k ≤ N) (Q : Matrix (ZMod N → σ) (ZMod N → σ) 𝕜) :
    ¬ (opLen b Q = k ∧ ⁅Q, ∑ j : ZMod N, (H2 j + H1 j)⁆ = 0) := by
  rintro ⟨hQ, hcomm⟩
  have hle : opLen b ⁅Q, ∑ j : ZMod N, (H2 j + H1 j)⁆ ≤ k - 1 := by
    rw [hcomm, opLen_zero]; exact Nat.zero_le _
  obtain ⟨R, hR3, hRH2⟩ := exists_three_local_of_commutator_le b hb_one hb_tr hH2 hH1 hInj hB
    hk3 hkN hQ hle
  exact hno3 R hR3 hRH2

end HokkyoReduction

section SharpnessAndWitnesses

/-- Half-chain bond sharpness (`N ≥ 2`): placing two non-identity basis elements at antipodal
sites `0` and `(N / 2 : ℕ)` gives support length exactly `N / 2 + 1`. -/
theorem opLen_bondOp_half_eq {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) {σ τ R : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype τ] [CommRing R] [Nontrivial R]
    (b : Module.Basis (Option τ) R (Matrix σ σ R)) (hb_one : b none = 1) (a c : τ) :
    opLen b (bondOp (0 : ZMod N) ((N / 2 : ℕ) : ZMod N) (b (some a)) (b (some c))) = N / 2 + 1 := by
  classical
  let j : ZMod N := ((N / 2 : ℕ) : ZMod N)
  have h0j : (0 : ZMod N) ≠ j := by
    intro h
    have hdvd : N ∣ N / 2 := (ZMod.natCast_eq_zero_iff (N / 2) N).mp h.symm
    have hle := Nat.le_of_dvd (Nat.div_pos hN2 (by decide)) hdvd
    omega
  let α₀ : ZMod N → Option τ := fun z ↦ if z = 0 then some a else if z = j then some c else none
  have hpi :
      bondOp (0 : ZMod N) j (b (some a)) (b (some c)) = piKroneckerBasis b α₀ := by
    rw [bondOp_def, subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
      Matrix.piKronecker_mul, piKroneckerBasis_apply]
    congr 1; funext z
    by_cases hz0 : z = 0
    · subst hz0; simp [α₀, h0j]
    · by_cases hzj : z = j
      · subst hzj; simp [α₀, h0j.symm]
      · simp [α₀, hz0, hzj, hb_one]
  have hsupp_eq : stringSupport α₀ = {0, j} := by
    ext z; rw [mem_stringSupport_iff]
    by_cases hz0 : z = 0
    · subst hz0; simp [α₀]
    · by_cases hzj : z = j
      · subst hzj; simp [α₀, h0j.symm]
      · simp [α₀, hz0, hzj]
  have hlen_le : stringLen α₀ ≤ N / 2 + 1 := by
    refine (stringLen_le_iff α₀ (N / 2 + 1)).mpr ⟨0, fun z hz ↦ ?_⟩
    rw [hsupp_eq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_periodicArc_iff.mpr ⟨0, by omega, by simp⟩
    · exact mem_periodicArc_iff.mpr ⟨N / 2, by omega, by simp [j]⟩
  have hlen_ge : N / 2 + 1 ≤ stringLen α₀ := by
    obtain ⟨i, hi⟩ := (stringLen_le_iff α₀ (stringLen α₀)).mp le_rfl
    obtain ⟨r₁, hr₁, hi1⟩ := mem_periodicArc_iff.mp
      (hi (by rw [hsupp_eq]; exact Finset.mem_insert_self _ _))
    obtain ⟨r₂, hr₂, hi2⟩ := mem_periodicArc_iff.mp
      (hi (by rw [hsupp_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hleN := stringLen_le_card N α₀
    have hdiff : j = (r₂ : ZMod N) - (r₁ : ZMod N) := by
      calc j = (i + (r₂ : ZMod N)) - (i + (r₁ : ZMod N)) := by rw [hi1, hi2, sub_zero]
        _ = (r₂ : ZMod N) - (r₁ : ZMod N) := by ring
    rcases le_or_gt r₁ r₂ with h12 | h21
    · have hc : ((r₂ - r₁ : ℕ) : ZMod N) = ((N / 2 : ℕ) : ZMod N) := by
        rw [Nat.cast_sub h12]; exact hdiff.symm
      have hv := congrArg ZMod.val hc
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
    · have hc : ((r₁ - r₂ : ℕ) : ZMod N) = ((N - N / 2 : ℕ) : ZMod N) := by
        rw [Nat.cast_sub (le_of_lt h21), Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
        change _ = -j; rw [hdiff]; ring
      have hv := congrArg ZMod.val hc
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv; omega
  rw [hpi]
  refine le_antisymm ?_ ?_
  · rw [opLen_le_iff]; intro α hnz
    rw [Module.Basis.repr_self, Finsupp.single_apply] at hnz
    split_ifs at hnz with hα
    · subst hα; exact hlen_le
    · contradiction
  · by_contra hlt
    have hα := (opLen_le_iff b _ _).mp (by omega : opLen b (piKroneckerBasis b α₀) ≤ N / 2) α₀
      (by simp)
    omega

/-- Global single-site charge commutator invariance for weight-balanced bond operators: if
`⁅A, B⁆ = c • B` and `⁅A, C⁆ = (-c) • C`, then `bondOp i j B C` commutes with
`∑ k, Matrix.subsystemLift k A` for all `i j : ι` (regardless of whether `i = j` or `i ≠ j`). -/
theorem commutator_bondOp_sum_subsystemLift_eq_zero {ι σ R : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [CommRing R]
    (i j : ι) (A B C : Matrix σ σ R) (c : R)
    (hAB : ⁅A, B⁆ = c • B) (hAC : ⁅A, C⁆ = (-c) • C) :
    ⁅bondOp i j B C, ∑ k : ι, Matrix.subsystemLift (α := fun _ ↦ σ) k A⁆ = 0 := by
  have hBA : ⁅B, A⁆ = (-c) • B := by rw [← lie_skew, hAB, neg_smul]
  have hCA : ⁅C, A⁆ = c • C := by rw [← lie_skew, hAC, neg_smul, neg_neg]
  have hmul : ∀ X Y Z : Matrix (ι → σ) (ι → σ) R, ⁅X * Y, Z⁆ = ⁅X, Z⁆ * Y + X * ⁅Y, Z⁆ := by
    intro X Y Z; simp only [Ring.lie_def]; noncomm_ring
  rw [bondOp_def, lie_sum]
  simp_rw [hmul]
  rw [Finset.sum_add_distrib]
  have hL :
      (∑ k : ι, ⁅Matrix.subsystemLift (α := fun _ ↦ σ) i B,
          Matrix.subsystemLift (α := fun _ ↦ σ) k A⁆ *
          Matrix.subsystemLift (α := fun _ ↦ σ) j C) =
        (-c) • (Matrix.subsystemLift (α := fun _ ↦ σ) i B *
          Matrix.subsystemLift (α := fun _ ↦ σ) j C) := by
    rw [Finset.sum_eq_single i]
    · rw [subsystemLift_commutator (α := fun _ ↦ σ), hBA,
        Matrix.subsystemLift_smul, smul_mul_assoc]
    · intro k _ hki
      rw [commutator_subsystemLift_of_ne (α := fun _ ↦ σ) hki.symm, zero_mul]
    · simp
  have hR :
      (∑ k : ι, Matrix.subsystemLift (α := fun _ ↦ σ) i B *
          ⁅Matrix.subsystemLift (α := fun _ ↦ σ) j C,
            Matrix.subsystemLift (α := fun _ ↦ σ) k A⁆) =
        c • (Matrix.subsystemLift (α := fun _ ↦ σ) i B *
          Matrix.subsystemLift (α := fun _ ↦ σ) j C) := by
    rw [Finset.sum_eq_single j]
    · rw [subsystemLift_commutator (α := fun _ ↦ σ), hCA,
        Matrix.subsystemLift_smul, mul_smul_comm]
    · intro k _ hkj
      rw [commutator_subsystemLift_of_ne (α := fun _ ↦ σ) hkj.symm, mul_zero]
    · simp
  rw [hL, hR, neg_smul, neg_add_cancel]

/-- Concrete nearest-neighbor anisotropic spin-`1/2` XYZ interaction on `Fin 2` sites,
`σˣ ⊗ σˣ + 2 (i σʸ) ⊗ (i σʸ) + 3 σᶻ ⊗ σᶻ` over any commutative ring `𝕜`. -/
def xyzInteraction {N : ℕ} [NeZero N] {𝕜 : Type*} [CommRing 𝕜] (j : ZMod N) :
    Matrix (ZMod N → Fin 2) (ZMod N → Fin 2) 𝕜 :=
  bondOp j (j + 1) (Matrix.of ![![0, 1], ![1, 0]]) (Matrix.of ![![0, 1], ![1, 0]]) +
    (2 : 𝕜) • bondOp j (j + 1) (Matrix.of ![![0, 1], ![-1, 0]])
      (Matrix.of ![![0, 1], ![-1, 0]]) +
    (3 : 𝕜) • bondOp j (j + 1) (Matrix.of ![![1, 0], ![0, -1]])
      (Matrix.of ![![1, 0], ![0, -1]])

private lemma bondOp_fin2_basis_eval {N : ℕ} [NeZero N] {𝕜 : Type*} [CommRing 𝕜]
    {i j : ZMod N} (hij : i ≠ j) (P Q : Matrix (Fin 2) (Fin 2) 𝕜) (a c b d : Fin 2) :
    let x₀ : ZMod N → Fin 2 := fun _ ↦ 0
    bondOp i j P Q (Function.update (Function.update x₀ i a) j b)
        (Function.update (Function.update x₀ i c) j d) = P a c * Q b d := by
  intro x₀
  rw [bondOp_def, subsystemLift_eq_piKronecker_update, subsystemLift_eq_piKronecker_update,
    Matrix.piKronecker_mul, Matrix.piKronecker_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hprod : (∏ k ∈ (Finset.univ.erase i).erase j,
      (Function.update (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) 𝕜)) i P k *
          Function.update (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) 𝕜)) j Q k)
        (Function.update (Function.update x₀ i a) j b k)
        (Function.update (Function.update x₀ i c) j d k)) = 1 :=
    Finset.prod_eq_one fun k hk ↦ by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      simp [Function.update_of_ne hk.1, Function.update_of_ne hk.2]
  rw [hprod, mul_one]
  simp [hij, hij.symm]

private lemma eq_zero_of_comm_xyz_fin2 {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (A : Matrix (Fin 2) (Fin 2) 𝕜) (hA : A.trace = 0)
    (hX : ⁅A, (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) 𝕜)⁆ = 0)
    (hZ : ⁅A, (Matrix.of ![![1, 0], ![0, -1]] : Matrix (Fin 2) (Fin 2) 𝕜)⁆ = 0) : A = 0 := by
  have hZ01 := congrFun (congrFun hZ 0) 1
  have hZ10 := congrFun (congrFun hZ 1) 0
  have hX01 := congrFun (congrFun hX 0) 1
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.zero_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hZ01 hZ10 hX01
  have htr : A 0 0 + A 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hA
  have ha01 : A 0 1 = 0 := by linear_combination -hZ01 / 2
  have ha10 : A 1 0 = 0 := by linear_combination hZ10 / 2
  have ha00 : A 0 0 = 0 := by linear_combination (hX01 + htr) / 2
  have ha11 : A 1 1 = 0 := by linear_combination htr - ha00
  ext r s; fin_cases r <;> fin_cases s <;> assumption

/-- Concrete non-vacuity witness: for any `N ≥ 2` and characteristic-zero field `𝕜`, the
anisotropic spin-`1/2` XYZ interaction `xyzInteraction` satisfies `IsLocallyCommutatorInjective`. -/
theorem isLocallyCommutatorInjective_xyz_fin2 {N : ℕ} [NeZero N] (hN2 : 2 ≤ N) {𝕜 : Type*}
    [Field 𝕜] [CharZero 𝕜] :
    IsLocallyCommutatorInjective (xyzInteraction (N := N) (𝕜 := 𝕜)) := by
  rw [isLocallyCommutatorInjective_def]
  intro j A hA
  let σX : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 1], ![1, 0]]
  let σA : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![0, 1], ![-1, 0]]
  let σZ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 0], ![0, -1]]
  have hij : j ≠ j + 1 := fun h ↦ by
    have h1 : (1 : ZMod N) = 0 := by linear_combination -h
    have hdvd : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp (by simpa using h1)
    have hle := Nat.le_of_dvd Nat.one_pos hdvd; omega
  have hcomm_bond_R : ∀ P Q : Matrix (Fin 2) (Fin 2) 𝕜,
      ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 2) (j + 1) A, bondOp j (j + 1) P Q⁆ =
        bondOp j (j + 1) P ⁅A, Q⁆ := fun P Q ↦ by
    rw [bondOp_def, bondOp_def, Ring.lie_def, Ring.lie_def]
    simp only [Matrix.subsystemLift_sub, Matrix.subsystemLift_mul, mul_sub, ← mul_assoc]
    rw [(Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 2) hij.symm A P).eq,
      mul_assoc (Matrix.subsystemLift (α := fun _ ↦ Fin 2) j P),
      mul_assoc (Matrix.subsystemLift (α := fun _ ↦ Fin 2) j P)]
  have hcomm_bond_L : ∀ P Q : Matrix (Fin 2) (Fin 2) 𝕜,
      ⁅Matrix.subsystemLift (α := fun _ ↦ Fin 2) j A, bondOp j (j + 1) P Q⁆ =
        bondOp j (j + 1) ⁅A, P⁆ Q := fun P Q ↦ by
    rw [bondOp_def, bondOp_def, Ring.lie_def, Ring.lie_def]
    simp only [Matrix.subsystemLift_sub, Matrix.subsystemLift_mul, sub_mul, mul_assoc]
    rw [(Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 2) hij A Q).eq]
  let x₀ : ZMod N → Fin 2 := fun _ ↦ 0
  constructor
  · intro h
    have hexp : bondOp j (j + 1) σX ⁅A, σX⁆ + (2 : 𝕜) • bondOp j (j + 1) σA ⁅A, σA⁆ +
        (3 : 𝕜) • bondOp j (j + 1) σZ ⁅A, σZ⁆ = 0 := by
      simpa [xyzInteraction, lie_add, lie_smul, hcomm_bond_R] using h
    have hev (a c b d : Fin 2) :
        σX a c * ⁅A, σX⁆ b d + 2 * (σA a c * ⁅A, σA⁆ b d) + 3 * (σZ a c * ⁅A, σZ⁆ b d) = 0 := by
      have h0 := congrArg (fun M : Matrix (ZMod N → Fin 2) (ZMod N → Fin 2) 𝕜 ↦
        M (Function.update (Function.update x₀ j a) (j + 1) b)
          (Function.update (Function.update x₀ j c) (j + 1) d)) hexp
      dsimp only [x₀] at h0; simpa [bondOp_fin2_basis_eval hij] using h0
    refine eq_zero_of_comm_xyz_fin2 A hA (by
      ext b d; rw [Matrix.zero_apply]; have h01 := hev 0 1 b d; have h10 := hev 1 0 b d
      simp only [σX, σA, σZ, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h01 h10; linear_combination (h01 + h10) / 2) (by
      ext b d; rw [Matrix.zero_apply]; have h00 := hev 0 0 b d
      simp only [σX, σA, σZ, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero] at h00
      linear_combination h00 / 3)
  · intro h
    have hexp : bondOp j (j + 1) ⁅A, σX⁆ σX + (2 : 𝕜) • bondOp j (j + 1) ⁅A, σA⁆ σA +
        (3 : 𝕜) • bondOp j (j + 1) ⁅A, σZ⁆ σZ = 0 := by
      simpa [xyzInteraction, lie_add, lie_smul, hcomm_bond_L] using h
    have hev (a c b d : Fin 2) :
        ⁅A, σX⁆ a c * σX b d + 2 * (⁅A, σA⁆ a c * σA b d) + 3 * (⁅A, σZ⁆ a c * σZ b d) = 0 := by
      have h0 := congrArg (fun M : Matrix (ZMod N → Fin 2) (ZMod N → Fin 2) 𝕜 ↦
        M (Function.update (Function.update x₀ j a) (j + 1) b)
          (Function.update (Function.update x₀ j c) (j + 1) d)) hexp
      dsimp only [x₀] at h0; simpa [bondOp_fin2_basis_eval hij] using h0
    refine eq_zero_of_comm_xyz_fin2 A hA (by
      ext a c; rw [Matrix.zero_apply]; have h01 := hev a c 0 1; have h10 := hev a c 1 0
      simp only [σX, σA, σZ, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h01 h10; linear_combination (h01 + h10) / 2) (by
      ext a c; rw [Matrix.zero_apply]; have h00 := hev a c 0 0
      simp only [σX, σA, σZ, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero] at h00
      linear_combination h00 / 3)

end SharpnessAndWitnesses

end QuantumInformation

end
