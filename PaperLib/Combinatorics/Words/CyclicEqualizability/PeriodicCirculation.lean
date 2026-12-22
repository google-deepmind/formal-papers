module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Periodic Interval Graphs and Positive Circulations

This module proves that for any two periodic monotone integer step-sequences `(A, B)` of period
`m ≥ 1` with `A t ≤ B t` and `A (t + 1) - B t ∈ {0, 1}`, there exists a cyclic shift `s : Fin m`
for which the induced interval digraph on `Fin m` is strongly connected, and consequently admits a
positive integer circulation supported on all edges.

## Main declarations

- `List.CyclicEq.IsPeriodicIntervalSeq`, `List.CyclicEq.isPeriodicIntervalSeq_def`,
  `List.CyclicEq.isPeriodicIntervalSeq_iff`, `List.CyclicEq.intervalEdge`,
  `List.CyclicEq.intervalEdge_def`, `List.CyclicEq.intervalEdge_iff`:
  periodic monotone interval sequences of period `m` and their shifted directed graph on `Fin m`.
- `List.CyclicEq.periodic_exists_shift_stronglyConnected`:
  existence of a shift `s : Fin m` making the interval digraph strongly connected.
- `List.CyclicEq.exists_pos_circulation_of_stronglyConnected`:
  existence of a positive integer edge weighting balancing in-flow and out-flow at every vertex
  of a strongly connected finite multigraph.

## References

* Kazumasa Shinagawa, Koji Nuida, *Cyclic Equalizability of Words and Its Application to
  Card-Based Cryptography*, arXiv:2507.04916 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List.CyclicEq

private lemma int_mod_lt {m : ℕ} (hm : 0 < m) (t : ℤ) : (t % (m : ℤ)).toNat < m :=
  Int.ofNat_lt.mp (by
    have h0 : (0 : ℤ) < m := Int.natCast_pos.mpr hm
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')]
    exact Int.emod_lt_of_pos _ h0)

private def modFin {m : ℕ} (hm : 0 < m) (t : ℤ) : Fin m :=
  ⟨(t % (m : ℤ)).toNat, int_mod_lt hm t⟩

private lemma modFin_nat {m : ℕ} (hm : 0 < m) (r : Fin m) : modFin hm r.val = r := by
  ext
  simp [modFin, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr r.isLt)]

private lemma modFin_eq_iff {m : ℕ} (hm : 0 < m) (a b : ℤ) :
    modFin hm a = modFin hm b ↔ a % (m : ℤ) = b % (m : ℤ) := by
  have h0 : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  constructor
  · intro h
    have hv : ((modFin hm a).val : ℤ) = (modFin hm b).val :=
      congrArg (fun x : Fin m ↦ (x.val : ℤ)) h
    simpa [modFin, Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')] using hv
  · intro h
    ext
    simp [modFin, h]

private lemma modFin_sub_mod_eq {m : ℕ} (hm : 0 < m) (a b : ℤ) :
    modFin hm (a - ((a - b) % (m : ℤ)).toNat) = modFin hm b := by
  have h0 : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  rw [modFin_eq_iff, Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne'),
    Int.sub_emod, Int.emod_emod, ← Int.sub_emod, show a - (a - b) = b by ring]

private lemma modFin_add_mod_eq {m : ℕ} (hm : 0 < m) (a b : ℤ) :
    modFin hm (a + ((b - a) % (m : ℤ)).toNat) = modFin hm b := by
  have h0 : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  rw [modFin_eq_iff, Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne'),
    Int.add_emod, Int.emod_emod, ← Int.add_emod, show a + (b - a) = b by ring]

/-- A pair of integer sequences `(A, B)` is an `m`-periodic interval sequence if `0 < m`,
`A t ≤ B t`, `A (t + 1) - B t ∈ {0, 1}`, and both sequences shift by `m` under `t ↦ t + m`. -/
def IsPeriodicIntervalSeq (m : ℕ) (A B : ℤ → ℤ) : Prop :=
  0 < m ∧ (∀ t, A t ≤ B t) ∧ (∀ t, A (t + 1) = B t ∨ A (t + 1) = B t + 1) ∧
    (∀ t, A (t + m) = A t + m) ∧ (∀ t, B (t + m) = B t + m)

/-- Defining equation for `IsPeriodicIntervalSeq`. -/
lemma isPeriodicIntervalSeq_def (m : ℕ) (A B : ℤ → ℤ) :
    IsPeriodicIntervalSeq m A B =
      (0 < m ∧ (∀ t, A t ≤ B t) ∧ (∀ t, A (t + 1) = B t ∨ A (t + 1) = B t + 1) ∧
        (∀ t, A (t + m) = A t + m) ∧ (∀ t, B (t + m) = B t + m)) := rfl

/-- Characterization of `IsPeriodicIntervalSeq`. -/
@[simp, grind =]
lemma isPeriodicIntervalSeq_iff {m : ℕ} {A B : ℤ → ℤ} :
    IsPeriodicIntervalSeq m A B ↔
      0 < m ∧ (∀ t, A t ≤ B t) ∧ (∀ t, A (t + 1) = B t ∨ A (t + 1) = B t + 1) ∧
        (∀ t, A (t + m) = A t + m) ∧ (∀ t, B (t + m) = B t + m) := Iff.rfl

private def IsIrredInt (m : ℕ) (A B : ℤ → ℤ) : Prop :=
  IsPeriodicIntervalSeq m A B ∧
    ∀ t, A t < B t → B (t - 1) = A t - 1 ∧ A (t + 1) = B t + 1

/-- Directed edge relation `t → u` in the `s`-shifted interval graph on `Fin m`:
`∃ k ∈ [A t, B t], (k - s) % m = u`. -/
def intervalEdge (m : ℕ) (A B : ℤ → ℤ) (s : ℤ) (t u : Fin m) : Prop :=
  ∃ k : ℤ, A t.val ≤ k ∧ k ≤ B t.val ∧ (k - s) % (m : ℤ) = u.val

/-- Defining equation for `intervalEdge`. -/
lemma intervalEdge_def (m : ℕ) (A B : ℤ → ℤ) (s : ℤ) (t u : Fin m) :
    intervalEdge m A B s t u =
      ∃ k : ℤ, A t.val ≤ k ∧ k ≤ B t.val ∧ (k - s) % (m : ℤ) = u.val := rfl

/-- Characterization of `intervalEdge`. -/
@[simp, grind =]
lemma intervalEdge_iff {m : ℕ} {A B : ℤ → ℤ} {s : ℤ} {t u : Fin m} :
    intervalEdge m A B s t u ↔
      ∃ k : ℤ, A t.val ≤ k ∧ k ≤ B t.val ∧ (k - s) % (m : ℤ) = u.val := Iff.rfl

private lemma per_add_mul {m : ℕ} {F : ℤ → ℤ} {c : ℤ}
    (hper : ∀ t, F (t + m) = F t + c) : ∀ q t : ℤ, F (t + m * q) = F t + c * q := by
  intro q
  induction q using Int.induction_on with
  | zero => intro t; simp
  | succ q ih =>
    intro t
    have h1 : t + (m : ℤ) * (q + 1) = (t + (m : ℤ) * q) + m := by ring
    rw [h1, hper, ih]
    ring
  | pred q ih =>
    intro t
    have h0 := hper (t + (m : ℤ) * (-↑q - 1))
    have h1 : t + (m : ℤ) * (-↑q - 1) + m = t + (m : ℤ) * (-↑q) := by ring
    rw [h1, ih] at h0
    have h4 : F (t + (m : ℤ) * (-↑q - 1)) = F t + c * (-↑q) - c := eq_sub_of_add_eq h0.symm
    have h6 : F t + c * (-↑q - 1) = F t + c * (-↑q) - c := by ring
    rw [h4, h6]

private lemma per_sub_mul {m : ℕ} {F : ℤ → ℤ} {c : ℤ}
    (hper : ∀ t, F (t + m) = F t + c) (q t : ℤ) : F (t - m * q) = F t - c * q := by
  have h := per_add_mul hper (-q) t
  have h1 : t + (m : ℤ) * (-q) = t - m * q := by ring
  have h2 : F t + c * (-q) = F t - c * q := by ring
  rwa [h1, h2] at h

private lemma per_mono {m : ℕ} {A B : ℤ → ℤ} (h : IsPeriodicIntervalSeq m A B) :
    ∀ {a b : ℤ}, a ≤ b → A a ≤ A b ∧ B a ≤ B b := by
  rcases h with ⟨_, hle, hstep, _, _⟩
  have h1 : ∀ t, A t ≤ A (t + 1) ∧ B t ≤ B (t + 1) := fun t ↦ by
    have hA : A t ≤ A (t + 1) := by rcases hstep t with h0 | h0 <;> have := hle t <;> omega
    have hB : B t ≤ B (t + 1) := by
      rcases hstep t with h0 | h0 <;> have := hle (t + 1) <;> omega
    exact ⟨hA, hB⟩
  intro a b hab
  lift (b - a) to ℕ using (by omega) with d hd
  have hb : b = a + d := by omega
  rw [hb]
  clear hd hab hb
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep1 := h1 (a + d)
    have hs : a + (d + 1 : ℕ) = a + d + 1 := by push_cast; ring
    rw [hs]
    exact ⟨le_trans ih.1 hstep1.1, le_trans ih.2 hstep1.2⟩

private lemma irred_mx_succ_stronglyConnected {m : ℕ} {A B : ℤ → ℤ}
    (hm : 0 < m) (hir : IsIrredInt m A B) :
    ∃ s : Fin m, ∀ u v : Fin m, Relation.TransGen (intervalEdge m A B s.val) u v := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨t_mx, _, h_mx⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (fun t : Fin m ↦ B t.val - t.val) hne
  let mx : ℤ := B t_mx.val - t_mx.val
  let sℤ : ℤ := mx + 1
  let s : Fin m := modFin hm sℤ
  refine ⟨s, ?_⟩
  have hper := hir.1
  have hm0 : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  have hs_mod : (s.val : ℤ) = sℤ % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hm0.ne')
  have hB_le_mx : ∀ t : ℤ, B t - t ≤ mx := fun t ↦ by
    let r := modFin hm t
    have hr : (r.val : ℤ) = t % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hm0.ne')
    have hdiv : t = (r.val : ℤ) + (m : ℤ) * (t / m) := by
      rw [hr]; exact (Int.emod_add_mul_ediv t m).symm
    have hB : B t = B r.val + (m : ℤ) * (t / m) := by
      conv_lhs => rw [hdiv]
      exact per_add_mul hper.2.2.2.2 (t / m) r.val
    have h1 := h_mx r (Finset.mem_univ _)
    omega
  let f : ℤ → ℤ := fun t ↦ A t - sℤ
  let g : ℤ → ℤ := fun t ↦ B t - sℤ
  have hf_le_g : ∀ t, f t ≤ g t := fun t ↦ by have := hper.2.1 t; dsimp [f, g]; omega
  have hg_le_pred : ∀ t, g t ≤ t - 1 := fun t ↦ by have := hB_le_mx t; dsimp [g, sℤ]; omega
  have hfg_step : ∀ t, f (t + 1) = g t ∨ f (t + 1) = g t + 1 := fun t ↦ by
    rcases hper.2.2.1 t with h | h <;> [left; right] <;> dsimp [f, g] <;> omega
  have hfg_mono : ∀ {a b : ℤ}, a ≤ b → f a ≤ f b ∧ g a ≤ g b := fun hab ↦ by
    have h1 := per_mono hper hab
    dsimp [f, g]; exact ⟨by omega, by omega⟩
  have hf_edge : ∀ (S : Finset (Fin m)),
      (∀ t ∈ S, ∀ u, intervalEdge m A B s.val t u → u ∈ S) →
      ∀ t : ℤ, modFin hm t ∈ S → ∀ k : ℤ, f t ≤ k → k ≤ g t → modFin hm k ∈ S := by
    intro S hS t ht k hfk hkg
    dsimp [f, g] at hfk hkg
    let r := modFin hm t
    have hr : (r.val : ℤ) = t % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hm0.ne')
    have hdiv : t = (r.val : ℤ) + (m : ℤ) * (t / m) := by
      rw [hr]; exact (Int.emod_add_mul_ediv t m).symm
    let q : ℤ := t / m
    have hAq : A t = A r.val + (m : ℤ) * q := by
      conv_lhs => rw [hdiv]; exact per_add_mul hper.2.2.2.1 q r.val
    have hBq : B t = B r.val + (m : ℤ) * q := by
      conv_lhs => rw [hdiv]; exact per_add_mul hper.2.2.2.2 q r.val
    let k0 : ℤ := k + sℤ - (m : ℤ) * q
    have hk0_lo : A r.val ≤ k0 := by dsimp [k0]; omega
    have hk0_hi : k0 ≤ B r.val := by dsimp [k0]; omega
    let u := modFin hm k
    have hu_eq : (k0 - (s.val : ℤ)) % (m : ℤ) = u.val := by
      have hk_eq : k0 - (s.val : ℤ) = k + (sℤ - sℤ % (m : ℤ)) - (m : ℤ) * q := by
        dsimp [k0]; rw [hs_mod]; ring
      have hmod_s : (sℤ - sℤ % (m : ℤ)) % (m : ℤ) = 0 := by
        have hdiv_s := Int.emod_add_mul_ediv sℤ m
        have heq : sℤ - sℤ % (m : ℤ) = (m : ℤ) * (sℤ / m) := by omega
        rw [heq, Int.mul_emod_right]
      have hmod1 : (k0 - (s.val : ℤ)) % (m : ℤ) = k % (m : ℤ) := by
        rw [hk_eq, Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod,
          Int.add_emod, hmod_s, Int.add_zero, Int.emod_emod]
      rw [hmod1]
      exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hm0.ne')).symm
    exact hS r ht u ⟨k0, hk0_lo, hk0_hi, hu_eq⟩
  have hS_all : ∀ (S : Finset (Fin m)), S.Nonempty →
      (∀ t ∈ S, ∀ u, intervalEdge m A B s.val t u → u ∈ S) → S = Finset.univ := by
    intro S hSne hSclosed
    by_contra hSne_univ
    have hSc : (Finset.univ \ S).Nonempty := Finset.sdiff_nonempty.mpr (by
      intro hsub; exact hSne_univ (Finset.eq_univ_iff_forall.mpr fun x ↦ hsub (Finset.mem_univ x)))
    obtain ⟨u_in, hu_in⟩ := hSne
    obtain ⟨v_out, hv_out⟩ := hSc
    have hv_not : v_out ∉ S := (Finset.mem_sdiff.mp hv_out).2
    let S_tilde : ℤ → Prop := fun t ↦ modFin hm t ∈ S
    have hS_in : S_tilde u_in.val := by dsimp [S_tilde]; rwa [modFin_nat]
    have hS_out : ¬ S_tilde v_out.val := by dsimp [S_tilde]; rwa [modFin_nat]
    have hS_step : ∀ t, S_tilde t → ∀ k, f t ≤ k → k ≤ g t → S_tilde k :=
      fun t ht k hfk hkg ↦ hf_edge S hSclosed t ht k hfk hkg
    have hS_lt : ∀ t : ℤ, S_tilde t → g t ≤ t - 2 := by
      intro t ht
      let K : ℕ := ((t - v_out.val) % (m : ℤ)).toNat
      have hK_ne0 : (t - v_out.val) % (m : ℤ) ≠ 0 := by
        intro h0
        have heq : modFin hm t = modFin hm v_out.val :=
          (modFin_eq_iff hm t v_out.val).mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h0)
        exact hS_out (by dsimp [S_tilde] at ht ⊢; rwa [← heq])
      have hK_pos : 1 ≤ K := by
        have := Int.emod_nonneg (t - v_out.val) hm0.ne'
        omega
      have hK_not : ¬ S_tilde (t - K) := by
        have heq := modFin_sub_mod_eq hm t v_out.val
        dsimp [S_tilde, K]
        rw [heq, modFin_nat]
        exact hv_not
      classical
      have hex : ∃ k : ℕ, ¬ S_tilde (t - (k : ℤ) - 1) :=
        ⟨K - 1, by
          rw [show t - ((K - 1 : ℕ) : ℤ) - 1 = t - K by omega]
          exact hK_not⟩
      let k0 : ℕ := Nat.find hex
      let a : ℤ := t - k0
      have ha_not : ¬ S_tilde (a - 1) := Nat.find_spec hex
      have ha_all : ∀ j : ℤ, a ≤ j → j ≤ t → S_tilde j := by
        intro j hja hjt
        by_cases hj_eq : j = t
        · rwa [hj_eq]
        · lift (t - j) to ℕ using (by omega) with d hd
          have hd_lt : d - 1 < k0 := by omega
          have hSpec := Nat.find_min hex hd_lt
          push Not at hSpec
          have heq : t - ((d - 1 : ℕ) : ℤ) - 1 = j := by omega
          rwa [heq] at hSpec
      have hinter : ∀ u : ℤ, a ≤ u → u ≤ t → ∀ k : ℤ, f a ≤ k → k ≤ g u → S_tilde k := by
        intro u hau hut
        lift (u - a) to ℕ using (by omega) with d hd
        have hu_eq : u = a + d := by omega
        rw [hu_eq] at hut ⊢
        clear hd hau hu_eq
        induction d with
        | zero =>
          intro k hfk hkg
          exact hS_step a (ha_all a le_rfl (by omega)) k hfk (by simpa using hkg)
        | succ d ih =>
          intro k hfk hkg
          have h1 : a + d ≤ t := by omega
          have had : a + (d + 1 : ℕ) = a + d + 1 := by push_cast; ring
          rw [had] at hkg hut
          by_cases hk : k ≤ g (a + d)
          · exact ih h1 k hfk hk
          · have hfk1 : f (a + d + 1) ≤ k := by rcases hfg_step (a + d) with h0 | h0 <;> omega
            exact hS_step (a + d + 1) (ha_all (a + d + 1) (by omega) hut) k hfk1 hkg
      have hfa : f a ≤ a - 1 := le_trans (hf_le_g a) (hg_le_pred a)
      by_contra hgt
      exact ha_not (hinter t (by omega) le_rfl (a - 1) hfa (by omega))
    let t0 : ℤ := t_mx.val
    have ht0_g : g t0 = t0 - 1 := by dsimp [g, sℤ, mx, t0]; ring
    have ht0_not : ¬ S_tilde t0 := fun htm ↦ by have := hS_lt t0 htm; omega
    let K1 : ℕ := ((t0 - u_in.val) % (m : ℤ)).toNat
    have hK1_ne0 : (t0 - u_in.val) % (m : ℤ) ≠ 0 := fun h0 ↦ by
      have heq := (modFin_eq_iff hm t0 u_in.val).mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h0)
      exact ht0_not (by dsimp [S_tilde] at hS_in ⊢; rwa [heq])
    have hK1_pos : 1 ≤ K1 := by have := Int.emod_nonneg (t0 - u_in.val) hm0.ne'; omega
    have hK1_in : S_tilde (t0 - K1) := by
      have heq := modFin_sub_mod_eq hm t0 u_in.val
      dsimp [S_tilde, K1]
      rw [heq, modFin_nat]
      exact hu_in
    classical
    have hex1 : ∃ k : ℕ, S_tilde (t0 - (k : ℤ) - 1) :=
      ⟨K1 - 1, by
        rw [show t0 - ((K1 - 1 : ℕ) : ℤ) - 1 = t0 - K1 by omega]
        exact hK1_in⟩
    let k1 : ℕ := Nat.find hex1
    let p : ℤ := t0 - k1
    have hp_pred : S_tilde (p - 1) := Nat.find_spec hex1
    have hp_not : ∀ j, p ≤ j → j ≤ t0 → ¬ S_tilde j := by
      intro j hpj hjt
      by_cases hj0 : j = t0
      · rwa [hj0]
      · lift (t0 - j) to ℕ using (by omega) with d hd
        have hd_lt : d - 1 < k1 := by omega
        have hSpec := Nat.find_min hex1 hd_lt
        have heq : t0 - ((d - 1 : ℕ) : ℤ) - 1 = j := by omega
        rwa [heq] at hSpec
    let K2 : ℕ := ((u_in.val - t0) % (m : ℤ)).toNat
    have hK2_ne0 : (u_in.val - t0) % (m : ℤ) ≠ 0 := fun h0 ↦ by
      have heq := (modFin_eq_iff hm u_in.val t0).mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h0)
      exact ht0_not (by dsimp [S_tilde] at hS_in ⊢; rwa [← heq])
    have hK2_pos : 1 ≤ K2 := by have := Int.emod_nonneg (u_in.val - t0) hm0.ne'; omega
    have hK2_in : S_tilde (t0 + K2) := by
      have heq := modFin_add_mod_eq hm t0 u_in.val
      dsimp [S_tilde, K2]
      rw [heq, modFin_nat]
      exact hu_in
    have hex2 : ∃ k : ℕ, S_tilde (t0 + (k : ℤ) + 1) :=
      ⟨K2 - 1, by
        rw [show t0 + ((K2 - 1 : ℕ) : ℤ) + 1 = t0 + K2 by omega]
        exact hK2_in⟩
    let k2 : ℕ := Nat.find hex2
    let q : ℤ := t0 + k2
    have hq_succ : S_tilde (q + 1) := Nat.find_spec hex2
    have hq_not : ∀ j, t0 ≤ j → j ≤ q → ¬ S_tilde j := by
      intro j htj hjq
      by_cases hj0 : j = t0
      · rwa [hj0]
      · lift (j - t0) to ℕ using (by omega) with d hd
        have hd_lt : d - 1 < k2 := by omega
        have hSpec := Nat.find_min hex2 hd_lt
        have heq : t0 + ((d - 1 : ℕ) : ℤ) + 1 = j := by omega
        rwa [heq] at hSpec
    have hpq_not : ∀ j, p ≤ j → j ≤ q → ¬ S_tilde j := fun j hpj hjq ↦ by
      by_cases h : j ≤ t0
      · exact hp_not j hpj h
      · exact hq_not j (by omega) hjq
    have hq1_g : g (q + 1) ≤ q - 1 := by have := hS_lt (q + 1) hq_succ; omega
    have hq1_f : f (q + 1) ≤ q - 1 := le_trans (hf_le_g (q + 1)) hq1_g
    have hq1_in : S_tilde (f (q + 1)) := hS_step (q + 1) hq_succ (f (q + 1)) le_rfl (hf_le_g _)
    have hq1_gt_t0 : g t0 ≤ f (q + 1) := by
      have h1 : g t0 ≤ f (t0 + 1) := by rcases hfg_step t0 with h | h <;> omega
      exact le_trans h1 (hfg_mono (by omega : t0 + 1 ≤ q + 1)).1
    have hp_eq_t0 : t0 = p ∧ f (q + 1) = p - 1 := by
      have hlt : f (q + 1) < p := by
        by_contra hge
        exact hpq_not (f (q + 1)) (by omega) (by omega) hq1_in
      omega
    have hp1_g : g (p - 1) ≤ p - 3 := by have := hS_lt (p - 1) hp_pred; omega
    have hfp_lt_gp : f p < g p := by
      have hstep_p := hfg_step (p - 1)
      rw [show p - 1 + 1 = p by ring] at hstep_p
      have h1 : f p ≤ g (p - 1) + 1 := by rcases hstep_p with h | h <;> omega
      have h2 : g p = p - 1 := by rw [← hp_eq_t0.1]; exact ht0_g
      omega
    have hAp_lt_Bp : A p < B p := by simp only [f, g] at hfp_lt_gp; omega
    have hfp1 : f (p + 1) = p := by
      have hirp := (hir.2 p hAp_lt_Bp).2
      have h2 : g p = p - 1 := by rw [← hp_eq_t0.1]; exact ht0_g
      simp only [f, g] at hirp h2 ⊢
      omega
    have hfp1_le : f (p + 1) ≤ f (q + 1) := (hfg_mono (by omega : p + 1 ≤ q + 1)).1
    omega
  intro u v
  classical
  let w0 : Fin m := modFin hm (A u.val - s.val)
  have huw0 : intervalEdge m A B s.val u w0 :=
    ⟨A u.val, le_rfl, hper.2.1 u.val, (Int.toNat_of_nonneg (Int.emod_nonneg _ hm0.ne')).symm⟩
  let S0 : Finset (Fin m) :=
    Finset.univ.filter (fun w ↦ Relation.ReflTransGen (intervalEdge m A B s.val) w0 w)
  have hS0 : S0 = Finset.univ := hS_all S0
    ⟨w0, Finset.mem_filter.mpr ⟨Finset.mem_univ w0, Relation.ReflTransGen.refl⟩⟩
    (fun t ht w htw ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ w, Relation.ReflTransGen.tail (Finset.mem_filter.mp ht).2 htw⟩)
  exact Relation.TransGen.head' huw0 (Finset.mem_filter.mp (hS0 ▸ Finset.mem_univ v)).2

/-- For every `m`-periodic interval sequence `(A, B)`, there exists a cyclic shift `s : Fin m`
such that the shifted interval graph on `Fin m` is strongly connected. -/
theorem periodic_exists_shift_stronglyConnected {m : ℕ} (hm : 0 < m)
    {A B : ℤ → ℤ} (hper : IsPeriodicIntervalSeq m A B) :
    ∃ s : Fin m, ∀ u v : Fin m, Relation.TransGen (intervalEdge m A B s.val) u v := by
  have hmain : ∀ M : ℕ, ∀ A B : ℤ → ℤ, IsPeriodicIntervalSeq m A B →
      (∑ t : Fin m, (B t.val - A t.val).toNat) = M →
      ∃ s : Fin m, ∀ u v : Fin m, Relation.TransGen (intervalEdge m A B s.val) u v := by
    intro M
    induction M using Nat.strongRecOn with
    | ind M ih =>
      intro A B hper hM
      have hm0 : (0 : ℤ) < m := Int.natCast_pos.mpr hm
      by_cases hred : ∃ t : Fin m, A t.val < B t.val ∧
        (A (t.val + 1) = B t.val ∨ B (t.val - 1) = A t.val)
      · rcases hred with ⟨t0, ht0_lt, hcase⟩
        rcases hcase with hR | hL
        · let B' : ℤ → ℤ := fun u ↦ if u % (m : ℤ) = t0.val then B u - 1 else B u
          have hB'_per : IsPeriodicIntervalSeq m A B' := by
            refine ⟨hm, fun u ↦ ?_, fun u ↦ ?_, hper.2.2.2.1, fun u ↦ ?_⟩
            · dsimp [B']; split_ifs with hu
              · have hdiv : u = (t0.val : ℤ) + (m : ℤ) * (u / m) := by
                  rw [← hu]; exact (Int.emod_add_mul_ediv u m).symm
                rw [hdiv, per_add_mul hper.2.2.2.1, per_add_mul hper.2.2.2.2]
                omega
              · exact hper.2.1 u
            · dsimp [B']; split_ifs with hu
              · right
                have hdiv : u = (t0.val : ℤ) + (m : ℤ) * (u / m) := by
                  rw [← hu]; exact (Int.emod_add_mul_ediv u m).symm
                have h1 : u + 1 = (t0.val + 1 : ℤ) + (m : ℤ) * (u / m) := by
                  calc u + 1 = (t0.val : ℤ) + (m : ℤ) * (u / m) + 1 := by rw [← hdiv]
                    _ = (t0.val + 1 : ℤ) + (m : ℤ) * (u / m) := by ring
                have hBu : B u = B t0.val + (m : ℤ) * (u / m) := by
                  conv_lhs => rw [hdiv]
                  exact per_add_mul hper.2.2.2.2 (u / m) t0.val
                have hAu1 : A (u + 1) = A (t0.val + 1) + (m : ℤ) * (u / m) := by
                  conv_lhs => rw [h1]
                  exact per_add_mul hper.2.2.2.1 (u / m) (t0.val + 1)
                rw [hAu1, hBu, hR]
                omega
              · exact hper.2.2.1 u
            · dsimp [B']
              rw [Int.add_emod_right]
              split_ifs <;> [have := hper.2.2.2.2 u; exact hper.2.2.2.2 u]
              omega
          have hM' : (∑ t : Fin m, (B' t.val - A t.val).toNat) < M := by
            rw [← hM]
            have hsum1 := Finset.add_sum_erase Finset.univ (fun t : Fin m ↦ (B' t.val -
              A t.val).toNat)
              (Finset.mem_univ t0)
            have hsum2 := Finset.add_sum_erase Finset.univ (fun t : Fin m ↦ (B t.val -
              A t.val).toNat)
              (Finset.mem_univ t0)
            have hle_rest : (∑ t ∈ Finset.univ.erase t0, (B' t.val - A t.val).toNat) ≤
                ∑ t ∈ Finset.univ.erase t0, (B t.val - A t.val).toNat := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              dsimp [B']; split_ifs <;> [have := hper.2.1 t.val; exact le_rfl]; omega
            have hlt_t0 : (B' t0.val - A t0.val).toNat < (B t0.val - A t0.val).toNat := by
              dsimp [B']
              have hmod : (t0.val : ℤ) % (m : ℤ) = t0.val :=
                Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr t0.isLt)
              simp only [hmod, ↓reduceIte]
              omega
            omega
          obtain ⟨s, hs⟩ := ih _ hM' A B' hB'_per rfl
          refine ⟨s, fun u v ↦
            Relation.TransGen.mono (fun a b ⟨k, hka, hkb, hmod⟩ ↦ ?_) u v (hs u v)⟩
          refine ⟨k, hka, le_trans hkb ?_, hmod⟩
          dsimp [B']; split_ifs <;> omega
        · let A' : ℤ → ℤ := fun u ↦ if u % (m : ℤ) = t0.val then A u + 1 else A u
          have hA'_per : IsPeriodicIntervalSeq m A' B := by
            refine ⟨hm, fun u ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, hper.2.2.2.2⟩
            · dsimp [A']; split_ifs with hu
              · have hdiv : u = (t0.val : ℤ) + (m : ℤ) * (u / m) := by
                  rw [← hu]; exact (Int.emod_add_mul_ediv u m).symm
                rw [hdiv, per_add_mul hper.2.2.2.1, per_add_mul hper.2.2.2.2]
                omega
              · exact hper.2.1 u
            · dsimp [A']; split_ifs with hu
              · right
                have hdiv : u + 1 = (t0.val : ℤ) + (m : ℤ) * ((u + 1) / m) := by
                  rw [← hu]; exact (Int.emod_add_mul_ediv (u + 1) m).symm
                have h0 : u = (t0.val - 1 : ℤ) + (m : ℤ) * ((u + 1) / m) := by
                  calc u = (u + 1) - 1 := by ring
                    _ = ((t0.val : ℤ) + (m : ℤ) * ((u + 1) / m)) - 1 := by
                        conv_lhs => rw [hdiv]
                    _ = (t0.val - 1 : ℤ) + (m : ℤ) * ((u + 1) / m) := by ring
                have hAu1 : A (u + 1) = A t0.val + (m : ℤ) * ((u + 1) / m) := by
                  conv_lhs => rw [hdiv]
                  exact per_add_mul hper.2.2.2.1 ((u + 1) / m) t0.val
                have hBu : B u = B (t0.val - 1) + (m : ℤ) * ((u + 1) / m) := by
                  conv_lhs => rw [h0]
                  exact per_add_mul hper.2.2.2.2 ((u + 1) / m) (t0.val - 1)
                rw [hAu1, hBu, hL]
              · exact hper.2.2.1 u
            · dsimp [A']
              rw [Int.add_emod_right]
              split_ifs
              · have := hper.2.2.2.1 u; omega
              · exact hper.2.2.2.1 u
          have hM' : (∑ t : Fin m, (B t.val - A' t.val).toNat) < M := by
            rw [← hM]
            have hsum1 := Finset.add_sum_erase Finset.univ (fun t : Fin m ↦ (B t.val -
              A' t.val).toNat)
              (Finset.mem_univ t0)
            have hsum2 := Finset.add_sum_erase Finset.univ (fun t : Fin m ↦ (B t.val -
              A t.val).toNat)
              (Finset.mem_univ t0)
            have hle_rest : (∑ t ∈ Finset.univ.erase t0, (B t.val - A' t.val).toNat) ≤
                ∑ t ∈ Finset.univ.erase t0, (B t.val - A t.val).toNat := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              dsimp [A']; split_ifs <;> [have := hper.2.1 t.val; exact le_rfl]; omega
            have hlt_t0 : (B t0.val - A' t0.val).toNat < (B t0.val - A t0.val).toNat := by
              dsimp [A']
              have hmod : (t0.val : ℤ) % (m : ℤ) = t0.val :=
                Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr t0.isLt)
              simp only [hmod, ↓reduceIte]
              omega
            omega
          obtain ⟨s, hs⟩ := ih _ hM' A' B hA'_per rfl
          refine ⟨s, fun u v ↦
            Relation.TransGen.mono (fun a b ⟨k, hka, hkb, hmod⟩ ↦ ?_) u v (hs u v)⟩
          refine ⟨k, le_trans ?_ hka, hkb, hmod⟩
          dsimp [A']; split_ifs <;> omega
      · push Not at hred
        have hir : IsIrredInt m A B := ⟨hper, fun t ht ↦ by
          let r := modFin hm t
          have hr : (r.val : ℤ) = t % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hm0.ne')
          have hdiv : t = (r.val : ℤ) + (m : ℤ) * (t / m) := by
            rw [hr]; exact (Int.emod_add_mul_ediv t m).symm
          have hr_lt_AB : A r.val < B r.val := by
            have hAt : A t = A r.val + (m : ℤ) * (t / m) := by
              conv_lhs => rw [hdiv]
              exact per_add_mul hper.2.2.2.1 (t / m) r.val
            have hBt : B t = B r.val + (m : ℤ) * (t / m) := by
              conv_lhs => rw [hdiv]
              exact per_add_mul hper.2.2.2.2 (t / m) r.val
            omega
          have hno := hred r hr_lt_AB
          have hBpred : B (r.val - 1) = A r.val - 1 := by
            rcases hper.2.2.1 (r.val - 1) with h0 | h0
            · have : (r.val : ℤ) - 1 + 1 = r.val := by ring
              rw [this] at h0
              exact absurd h0.symm hno.2
            · have : (r.val : ℤ) - 1 + 1 = r.val := by ring
              rw [this] at h0
              omega
          have hAsucc : A (r.val + 1) = B r.val + 1 := by
            rcases hper.2.2.1 r.val with h0 | h0
            · exact absurd h0 hno.1
            · exact h0
          constructor
          · have hm1 : t - 1 = (r.val - 1 : ℤ) + (m : ℤ) * (t / m) := by
              calc t - 1 = (r.val : ℤ) + (m : ℤ) * (t / m) - 1 := by rw [← hdiv]
                _ = (r.val - 1 : ℤ) + (m : ℤ) * (t / m) := by ring
            have hBt1 : B (t - 1) = B (r.val - 1) + (m : ℤ) * (t / m) := by
              conv_lhs => rw [hm1]
              exact per_add_mul hper.2.2.2.2 (t / m) (r.val - 1)
            have hAt : A t = A r.val + (m : ℤ) * (t / m) := by
              conv_lhs => rw [hdiv]
              exact per_add_mul hper.2.2.2.1 (t / m) r.val
            omega
          · have hp1 : t + 1 = (r.val + 1 : ℤ) + (m : ℤ) * (t / m) := by
              calc t + 1 = (r.val : ℤ) + (m : ℤ) * (t / m) + 1 := by rw [← hdiv]
                _ = (r.val + 1 : ℤ) + (m : ℤ) * (t / m) := by ring
            have hAt1 : A (t + 1) = A (r.val + 1) + (m : ℤ) * (t / m) := by
              conv_lhs => rw [hp1]
              exact per_add_mul hper.2.2.2.1 (t / m) (r.val + 1)
            have hBt : B t = B r.val + (m : ℤ) * (t / m) := by
              conv_lhs => rw [hdiv]
              exact per_add_mul hper.2.2.2.2 (t / m) r.val
            omega⟩
        exact irred_mx_succ_stronglyConnected hm hir
  exact hmain _ A B hper rfl

private inductive IsWalk {n m : ℕ} (src tgt : Fin n → Fin m) :
    List (Fin n) → Fin m → Fin m → Prop
  | nil (u : Fin m) : IsWalk src tgt [] u u
  | cons {e : Fin n} {es : List (Fin n)} {u v : Fin m} :
      src e = u → IsWalk src tgt es (tgt e) v → IsWalk src tgt (e :: es) u v

private lemma transGen_to_walk {n m : ℕ} (src tgt : Fin n → Fin m) {u v : Fin m}
    (h : Relation.TransGen (fun a b ↦ ∃ e : Fin n, src e = a ∧ tgt e = b) u v) :
    ∃ p : List (Fin n), IsWalk src tgt p u v := by
  induction h with
  | single h1 =>
    rcases h1 with ⟨e, rfl, rfl⟩
    exact ⟨[e], IsWalk.cons rfl (IsWalk.nil _)⟩
  | tail _ h2 ih =>
    rcases ih with ⟨p, hp⟩
    rcases h2 with ⟨e, he1, he2⟩
    have hconc : ∀ {a b c : Fin m} {p1 p2 : List (Fin n)},
        IsWalk src tgt p1 a b → IsWalk src tgt p2 b c → IsWalk src tgt (p1 ++ p2) a c := by
      intro a b c p1 p2 hp1 hp2
      induction hp1 with
      | nil => exact hp2
      | cons hsrc _ ih1 => exact IsWalk.cons hsrc (ih1 hp2)
    exact ⟨p ++ [e], hconc hp (IsWalk.cons he1 (he2 ▸ IsWalk.nil _))⟩

private lemma walk_count_balance {n m : ℕ} (src tgt : Fin n → Fin m) :
    ∀ (p : List (Fin n)) (u v t : Fin m), IsWalk src tgt p u v →
      (∑ e : Fin n, if src e = t then p.count e else 0) + (if v = t then 1 else 0) =
        (∑ e : Fin n, if tgt e = t then p.count e else 0) + (if u = t then 1 else 0)
  | [], _, _, _, .nil _ => by simp
  | e :: es, u, v, t, hp => by
    cases hp with
    | cons hsrc hes =>
      have ih := walk_count_balance src tgt es (tgt e) v t hes
      have hsum_src : (∑ x : Fin n, if src x = t then (e :: es).count x else 0) =
          (∑ x : Fin n, if src x = t then es.count x else 0) + (if src e = t then 1 else 0) := by
        have hcongr : ∀ x : Fin n, (if src x = t then (e :: es).count x else 0) =
            (if src x = t then es.count x else 0) +
              (if x = e then (if src e = t then 1 else 0) else 0) := fun x ↦ by
          by_cases hx : x = e
          · subst hx; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; split_ifs <;> omega
          · simp [hx, Ne.symm hx]
        simp_rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp
      have hsum_tgt : (∑ x : Fin n, if tgt x = t then (e :: es).count x else 0) =
          (∑ x : Fin n, if tgt x = t then es.count x else 0) + (if tgt e = t then 1 else 0) := by
        have hcongr : ∀ x : Fin n, (if tgt x = t then (e :: es).count x else 0) =
            (if tgt x = t then es.count x else 0) +
              (if x = e then (if tgt e = t then 1 else 0) else 0) := fun x ↦ by
          by_cases hx : x = e
          · subst hx; simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; split_ifs <;> omega
          · simp [hx, Ne.symm hx]
        simp_rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
        simp
      rw [hsum_src, hsum_tgt, hsrc]
      omega

/-- In any strongly connected finite directed multigraph `(src, tgt : Fin n → Fin m)`, there exists
a strictly positive edge weighting `y : Fin n → ℕ` (`∀ j, 1 ≤ y j`) balancing out-weight and
in-weight at every vertex `t : Fin m`. -/
theorem exists_pos_circulation_of_stronglyConnected {n m : ℕ} (src tgt : Fin n → Fin m)
    (hsc : ∀ u v : Fin m,
      Relation.TransGen (fun a b ↦ ∃ e : Fin n, src e = a ∧ tgt e = b) u v) :
    ∃ y : Fin n → ℕ, (∀ j, 1 ≤ y j) ∧
      ∀ t : Fin m, (∑ j : Fin n, if src j = t then y j else 0) =
        (∑ j : Fin n, if tgt j = t then y j else 0) := by
  classical
  have hwalk : ∀ e : Fin n, ∃ C : List (Fin n), IsWalk src tgt C (src e) (src e) ∧ e ∈ C := by
    intro e
    obtain ⟨p, hp⟩ := transGen_to_walk src tgt (hsc (tgt e) (src e))
    exact ⟨e :: p, IsWalk.cons rfl hp, List.mem_cons_self⟩
  choose C hC_walk hC_mem using hwalk
  refine ⟨fun j ↦ ∑ e : Fin n, (C e).count j, ?_, ?_⟩
  · intro j
    have hle : (C j).count j ≤ ∑ e : Fin n, (C e).count j :=
      Finset.single_le_sum (f := fun e : Fin n ↦ (C e).count j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hpos : 1 ≤ (C j).count j := List.count_pos_iff.mpr (hC_mem j)
    exact le_trans hpos hle
  · intro t
    have hif : ∀ (P : Prop) [Decidable P] (f : Fin n → ℕ),
        (if P then ∑ e : Fin n, f e else 0) = ∑ e : Fin n, if P then f e else 0 :=
      fun P _ f ↦ by split_ifs <;> simp
    have hl : (∑ j : Fin n, if src j = t then ∑ e : Fin n, (C e).count j else 0) =
        ∑ e : Fin n, ∑ j : Fin n, if src j = t then (C e).count j else 0 := by
      simp_rw [hif]; exact Finset.sum_comm
    have hr : (∑ j : Fin n, if tgt j = t then ∑ e : Fin n, (C e).count j else 0) =
        ∑ e : Fin n, ∑ j : Fin n, if tgt j = t then (C e).count j else 0 := by
      simp_rw [hif]; exact Finset.sum_comm
    rw [hl, hr]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hb := walk_count_balance src tgt (C e) (src e) (src e) t (hC_walk e)
    omega

end List.CyclicEq
