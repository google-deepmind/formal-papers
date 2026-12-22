/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.CapacitaryPotential

import PaperLib.Analysis.EllipticBoundaryContinuity.StampacchiaRegularity.OscillationUpgrade
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.Caccioppoli.Basic
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.PDE.Regularity.Harnack
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Annulus Harnack Lower Bound and Ball Capacity Doubling

This module establishes the quantitative Littman--Stampacchia--Weinberger lower bound for
`TauCeti.PDE.capPotential` in dimension $n \ge 3$, together with ball capacity doubling:

1. **Annulus Harnack + Caccioppoli lower bound**
   (`TauCeti.PDE.exists_mul_cap_div_le_capPotential_ae`): for $K \subseteq \overline{B}_r(x_0)$ in
   $B_{4r}(x_0)$, $c \, \mathrm{cap}_2(K, B_{4r}(x_0)) / r^{n-2} \le w$ a.e. on $B_{2r}(x_0)$.
2. **Ball capacity doubling** (`TauCeti.PDE.exists_dirichletCapacity_ball_two_le_mul_four`):
   $\mathrm{cap}_2(E, B_{2r}(x_0)) \le C_{\mathrm{dbl}} \, \mathrm{cap}_2(E, B_{4r}(x_0))$ for
   $E \subseteq \overline{B}_r(x_0)$.

## References

* W. Littman, G. Stampacchia, H. F. Weinberger, *Regular points for elliptic equations with
  discontinuous coefficients*, Ann. Scuola Norm. Sup. Pisa (3) 17 (1963), 43--77.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### 1. Unit Annulus Harnack Cover -/

/-- The closed unit annulus `closedBall 0 3 \ ball 0 (5 / 4)` is connected in dimension `n ≥ 3`. -/
private lemma isConnected_unitAnnulus {ι : Type*} [Fintype ι] (hcard : 3 ≤ Fintype.card ι) :
    IsConnected (closedBall (0 : EuclideanSpace ℝ ι) 3 \ ball 0 (5 / 4)) := by
  set A : Set (EuclideanSpace ℝ ι) := closedBall 0 3 \ ball 0 (5 / 4)
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ ι) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace]
    exact_mod_cast (by omega : 1 < Fintype.card ι)
  have hsph : IsPathConnected (sphere (0 : EuclideanSpace ℝ ι) 2) :=
    isPathConnected_sphere hrank 0 (by norm_num)
  have hsph_sub : sphere (0 : EuclideanSpace ℝ ι) 2 ⊆ A := fun x hx ↦ by
    rw [mem_sphere_zero_iff_norm] at hx
    exact ⟨by rw [mem_closedBall_zero_iff, hx]; norm_num,
      by rw [mem_ball_zero_iff, hx]; norm_num⟩
  have hpath : IsPathConnected A := by
    obtain ⟨x_base, hx_base⟩ := hsph.nonempty
    refine ⟨x_base, hsph_sub hx_base, fun y hy ↦ ?_⟩
    have hy_norm_ge : (5 / 4 : ℝ) ≤ ‖y‖ := by
      simpa [mem_ball_zero_iff] using hy.2
    have hy_norm_le : ‖y‖ ≤ 3 := by simpa [mem_closedBall_zero_iff] using hy.1
    have hy_pos : 0 < ‖y‖ := by linarith
    let y' : EuclideanSpace ℝ ι := (2 / ‖y‖) • y
    have hy'_sph : y' ∈ sphere (0 : EuclideanSpace ℝ ι) 2 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hy_pos.ne']
    have hjoin1 : JoinedIn A x_base y' := (hsph.joinedIn x_base hx_base y' hy'_sph).mono hsph_sub
    have hjoin2 : JoinedIn A y' y := by
      refine ⟨{
        toFun := fun t ↦ ((1 - (t : ℝ)) * (2 / ‖y‖) + (t : ℝ)) • y
        continuous_toFun := by fun_prop
        source' := by simp [y']
        target' := by simp }, fun t ↦ ?_⟩
      have ht0 : 0 ≤ (t : ℝ) := t.property.1
      have ht1 : (t : ℝ) ≤ 1 := t.property.2
      set α : ℝ := (1 - (t : ℝ)) * (2 / ‖y‖) + (t : ℝ)
      have hα_pos : 0 < α := by
        have : 0 ≤ (1 - (t : ℝ)) * (2 / ‖y‖) := by positivity
        rcases ht0.eq_or_lt with h | h
        · dsimp only [α]; rw [← h]; positivity
        · linarith
      have hnorm : ‖α • y‖ = (1 - (t : ℝ)) * 2 + (t : ℝ) * ‖y‖ := by
        rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
        dsimp only [α]
        field_simp [hy_pos.ne']
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall_zero_iff]
        change ‖α • y‖ ≤ 3
        rw [hnorm]
        nlinarith
      · rw [mem_ball_zero_iff]
        change ¬ ‖α • y‖ < 5 / 4
        rw [hnorm]
        nlinarith
    exact hjoin1.trans hjoin2
  exact hpath.isConnected

/-- Universal finite covering of the unit annulus `closedBall 0 3 \ ball 0 (5 / 4)` by balls of
radius `ρ₁ / 2` where `ρ₁ = 1 / (64 * √n)`, such that every two centers are connected by a chain
of overlapping `ρ₁ / 2`-balls of length at most `s.card`. -/
private lemma exists_unitAnnulus_harnack_cover {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) :
    let ρ₁ : ℝ := 1 / (64 * Real.sqrt (Fintype.card ι))
    ∃ s : Finset (EuclideanSpace ℝ ι),
      (∀ z ∈ s, z ∈ closedBall (0 : EuclideanSpace ℝ ι) 3 \ ball 0 (5 / 4)) ∧
      closedBall (0 : EuclideanSpace ℝ ι) 3 \ ball 0 (5 / 4) ⊆ ⋃ z ∈ s, ball z (ρ₁ / 2) ∧
      ∀ z ∈ s, ∀ z' ∈ s, ∃ (k : ℕ) (c : Fin (k + 1) → EuclideanSpace ℝ ι),
        k ≤ s.card ∧ c 0 = z ∧ c ⟨k, Nat.lt_succ_self k⟩ = z' ∧
        (∀ j, c j ∈ s) ∧
        ∀ j : Fin k, (ball (c j.castSucc) (ρ₁ / 2) ∩ ball (c j.succ) (ρ₁ / 2)).Nonempty := by
  intro ρ₁
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
  have hρ₁_pos : 0 < ρ₁ := by positivity
  set A : Set (EuclideanSpace ℝ ι) := closedBall 0 3 \ ball 0 (5 / 4)
  have hA_cpt : IsCompact A := (isCompact_closedBall 0 3).diff isOpen_ball
  have hA_conn : IsConnected A := isConnected_unitAnnulus hcard
  have hcov : A ⊆ ⋃ z ∈ A, ball z (ρ₁ / 2) := fun z hz ↦
    mem_iUnion₂.mpr ⟨z, hz, mem_ball_self (half_pos hρ₁_pos)⟩
  obtain ⟨s_set, hsA_set, hs_fin, hsub_set⟩ := hA_cpt.elim_finite_subcover_image
    (fun z _ ↦ isOpen_ball (x := z) (ε := ρ₁ / 2)) hcov
  let s : Finset (EuclideanSpace ℝ ι) := hs_fin.toFinset
  have hsA : ∀ z ∈ s, z ∈ A := fun z hz ↦ hsA_set (hs_fin.mem_toFinset.mp hz)
  have hsub : A ⊆ ⋃ z ∈ s, ball z (ρ₁ / 2) := fun x hx ↦ by
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hsub_set hx)
    exact mem_iUnion₂.mpr ⟨z, hs_fin.mem_toFinset.mpr hz, hxz⟩
  let adj (a b : EuclideanSpace ℝ ι) : Prop :=
    (ball a (ρ₁ / 2) ∩ ball b (ρ₁ / 2)).Nonempty
  let reach (z z' : EuclideanSpace ℝ ι) : Prop :=
    ∃ (k : ℕ) (c : Fin (k + 1) → EuclideanSpace ℝ ι),
      c 0 = z ∧ c ⟨k, Nat.lt_succ_self k⟩ = z' ∧
      (∀ j, c j ∈ s) ∧ ∀ j : Fin k, adj (c j.castSucc) (c j.succ)
  have hshort : ∀ {z z'}, reach z z' →
      ∃ (k : ℕ) (c : Fin (k + 1) → EuclideanSpace ℝ ι),
        k ≤ s.card ∧ c 0 = z ∧ c ⟨k, Nat.lt_succ_self k⟩ = z' ∧
        (∀ j, c j ∈ s) ∧ ∀ j : Fin k, adj (c j.castSucc) (c j.succ) := by
    intro z z' hreach
    classical
    let P : ℕ → Prop := fun k ↦ ∃ c : Fin (k + 1) → EuclideanSpace ℝ ι,
      c 0 = z ∧ c ⟨k, Nat.lt_succ_self k⟩ = z' ∧
      (∀ j, c j ∈ s) ∧ ∀ j : Fin k, adj (c j.castSucc) (c j.succ)
    have hP : ∃ k, P k := hreach
    set k := Nat.find hP
    obtain ⟨c, hc0, hck, hcs, hadj⟩ := Nat.find_spec hP
    refine ⟨k, c, ?_, hc0, hck, hcs, hadj⟩
    by_contra hgt
    push Not at hgt
    have hcard_lt : Fintype.card {x // x ∈ s} < Fintype.card (Fin (k + 1)) := by
      rw [Fintype.card_coe, Fintype.card_fin]; omega
    obtain ⟨i, j, hij_ne, hcij⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (f := fun m : Fin (k + 1) ↦ (⟨c m, hcs m⟩ : {x // x ∈ s})) hcard_lt
    have hcij' : c i = c j := congrArg Subtype.val hcij
    wlog hilt : i < j generalizing i j
    · exact this j i hij_ne.symm hcij.symm hcij'.symm
        (lt_of_le_of_ne (not_lt.mp hilt) hij_ne.symm)
    set d : ℕ := j.val - i.val
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hilt
    have hk'_lt : k - d < k := Nat.sub_lt (by omega) hd_pos
    refine Nat.find_min hP hk'_lt ?_
    let c' : Fin (k - d + 1) → EuclideanSpace ℝ ι := fun m ↦
      if hm : m.val ≤ i.val then c ⟨m.val, by omega⟩
      else c ⟨m.val + d, by omega⟩
    refine ⟨c', ?_, ?_, ?_, ?_⟩
    · dsimp only [c']; simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact hc0
    · dsimp only [c']
      by_cases hki : k - d ≤ i.val
      · have hjeq : j.val = k := by omega
        have hi_eq : (⟨k - d, by omega⟩ : Fin (k + 1)) = i := Fin.ext (by simp; omega)
        have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjeq
        simp only [hki, ↓reduceDIte, hi_eq, hcij', hj_eq]
        exact hck
      · simp only [hki, ↓reduceDIte]
        have heq : (⟨k - d + d, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
          Fin.ext (by simp; omega)
        rw [heq, hck]
    · intro m; dsimp only [c']; split_ifs <;> exact hcs _
    · intro m
      dsimp only [c']
      by_cases hm1 : m.val < i.val
      · have h1 : m.val ≤ i.val := hm1.le
        have h2 : m.val + 1 ≤ i.val := hm1
        simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
        exact hadj ⟨m.val, by omega⟩
      · by_cases hm2 : m.val = i.val
        · have h1 : m.val ≤ i.val := hm2.le
          have h2 : ¬ m.val + 1 ≤ i.val := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
          have hmi : (⟨m.val, by omega⟩ : Fin (k + 1)) = i := Fin.ext hm2
          have hm1j : (⟨m.val + 1 + d, by omega⟩ : Fin (k + 1)) =
              (⟨j.val, by omega⟩ : Fin k).succ := Fin.ext (by simp; omega)
          rw [hmi, hcij', hm1j]
          exact hadj ⟨j.val, by omega⟩
        · have h1 : ¬ m.val ≤ i.val := by omega
          have h2 : ¬ m.val + 1 ≤ i.val := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
          have heq1 : (⟨m.val + d, by omega⟩ : Fin (k + 1)) =
              (⟨m.val + d, by omega⟩ : Fin k).castSucc := Fin.ext rfl
          have heq2 : (⟨m.val + 1 + d, by omega⟩ : Fin (k + 1)) =
              (⟨m.val + d, by omega⟩ : Fin k).succ := Fin.ext (by simp; omega)
          rw [heq1, heq2]
          exact hadj ⟨m.val + d, by omega⟩
  refine ⟨s, hsA, hsub, fun z hz z' hz' ↦ hshort ?_⟩
  classical
  let s₁ : Finset (EuclideanSpace ℝ ι) := s.filter (fun w ↦ reach z w)
  let s₂ : Finset (EuclideanSpace ℝ ι) := s.filter (fun w ↦ ¬ reach z w)
  let U₁ : Set (EuclideanSpace ℝ ι) := ⋃ w ∈ s₁, ball w (ρ₁ / 2)
  let U₂ : Set (EuclideanSpace ℝ ι) := ⋃ w ∈ s₂, ball w (ρ₁ / 2)
  have hU₁_open : IsOpen U₁ := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hU₂_open : IsOpen U₂ := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hreach_refl : reach z z := ⟨0, fun _ ↦ z, rfl, rfl, fun _ ↦ hz, fun j ↦ j.elim0⟩
  have hreach_step : ∀ {a b}, reach z a → b ∈ s → adj a b → reach z b := by
    intro a b ⟨k, c, hc0, hck, hcs, hadj⟩ hb hab
    let c' : Fin (k + 2) → EuclideanSpace ℝ ι := fun j ↦
      if hj : j.val ≤ k then c ⟨j.val, by omega⟩ else b
    refine ⟨k + 1, c', ?_, ?_, ?_, ?_⟩
    · dsimp only [c']; simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact hc0
    · dsimp only [c']; simp [show ¬ k + 1 ≤ k by omega]
    · intro j; dsimp only [c']; split_ifs with hj
      · exact hcs _
      · exact hb
    · intro j; dsimp only [c']
      by_cases hj : j.val < k
      · have h1 : j.val ≤ k := hj.le
        have h2 : j.val + 1 ≤ k := hj
        simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
        exact hadj ⟨j.val, hj⟩
      · have hjeq : j.val = k := by omega
        have h1 : j.val ≤ k := hjeq.le
        have h2 : ¬ j.val + 1 ≤ k := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
        have heq : (⟨j.val, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjeq
        rw [heq, hck]; exact hab
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨w₁, hw₁, hx₁⟩ := mem_iUnion₂.mp hx1
    obtain ⟨w₂, hw₂, hx₂⟩ := mem_iUnion₂.mp hx2
    rw [Finset.mem_filter] at hw₁ hw₂
    exact hw₂.2 (hreach_step hw₁.2 hw₂.1 ⟨x, hx₁, hx₂⟩)
  have hA_sub : A ⊆ U₁ ∪ U₂ := fun x hx ↦ by
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp (hsub hx)
    by_cases hr : reach z w
    · exact Or.inl (mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hr⟩, hxw⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hr⟩, hxw⟩)
  have hA_ne1 : (A ∩ U₁).Nonempty :=
    ⟨z, hsA z hz, mem_iUnion₂.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hreach_refl⟩,
      mem_ball_self (half_pos hρ₁_pos)⟩⟩
  have hA_sub1 : A ⊆ U₁ := by
    have hpre := hA_conn.isPreconnected U₁ U₂ hU₁_open hU₂_open hA_sub hA_ne1
    by_contra hnot
    obtain ⟨y, hyA, hy1⟩ := not_subset.mp hnot
    have hy2 : y ∈ U₂ := (hA_sub hyA).resolve_left hy1
    obtain ⟨x, _, hx1, hx2⟩ := hpre ⟨y, hyA, hy2⟩
    exact Set.disjoint_left.mp hdisj hx1 hx2
  obtain ⟨w₁, hw₁, hzw₁⟩ := mem_iUnion₂.mp (hA_sub1 (hsA z' hz'))
  rw [Finset.mem_filter] at hw₁
  exact hreach_step hw₁.2 hz' ⟨z', hzw₁, mem_ball_self (half_pos hρ₁_pos)⟩

/-! ### 2. Annulus Harnack + Caccioppoli Lower Bound Helpers -/

section LowerBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]

/-- Chaining Harnack across the annulus `A_r = closedBall x₀ (3*r) \ ball x₀ (5*r/4)` compares
`capPotential` a.e. on `A_r` to its annulus average `m = ⨍_{A_r} w ∂mu`. -/
private lemma capPotential_annulus_harnack_bounds [Nonempty ι]
    (hcard : 3 ≤ Fintype.card ι) {lam Lam C_H : ℝ}
    (hHarnack : ∀ {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {u : W1p mu Omega 2} {x₀ : EuclideanSpace ℝ ι} {r : ℝ},
      UniformlyEllipticOn (Omega : Set _) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) = 0) →
      (∀ᵐ x ∂mu.restrict Omega, 0 ≤ W1p.value u x) →
      ball x₀ (4 * r) ⊆ (Omega : Set _) →
      ∀ᵐ x ∂mu.restrict (ball x₀ r), ∀ᵐ y ∂mu.restrict (ball x₀ r),
        W1p.value u y ≤ C_H * W1p.value u x)
    {s : Finset (EuclideanSpace ℝ ι)}
    (hsA : ∀ z ∈ s, z ∈ closedBall (0 : EuclideanSpace ℝ ι) 3 \ ball 0 (5 / 4))
    (hscov : closedBall (0 : EuclideanSpace ℝ ι) 3 \ ball 0 (5 / 4) ⊆
      ⋃ z ∈ s, ball z (1 / (64 * Real.sqrt (Fintype.card ι)) / 2))
    (hschain : ∀ z ∈ s, ∀ z' ∈ s, ∃ (k : ℕ) (c : Fin (k + 1) → EuclideanSpace ℝ ι),
      k ≤ s.card ∧ c 0 = z ∧ c ⟨k, Nat.lt_succ_self k⟩ = z' ∧
      (∀ j, c j ∈ s) ∧
      ∀ j : Fin k,
        (ball (c j.castSucc) (1 / (64 * Real.sqrt (Fintype.card ι)) / 2) ∩
          ball (c j.succ) (1 / (64 * Real.sqrt (Fintype.card ι)) / 2)).Nonempty)
    {x₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKr : K ⊆ closedBall x₀ r)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hell : UniformlyEllipticOn (ball x₀ (4 * r)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict (ball x₀ (4 * r))))
    (hsym : ∀ x ∈ ball x₀ (4 * r), (a x).IsSymm) :
    let B₄ : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ (4 * r), isOpen_ball⟩
    have hKB₄ : K ⊆ (B₄ : Set _) := hKr.trans (closedBall_subset_ball (by linarith))
    let w := capPotential (mu := mu) (B := B₄) measure_ball_lt_top.ne hK hKB₄ hell ha hsym
    let A_r : Set (EuclideanSpace ℝ ι) := closedBall x₀ (3 * r) \ ball x₀ (5 * r / 4)
    let K_H : ℝ := (max C_H 1) ^ (s.card + 1)
    let m : ℝ := ⨍ y in A_r, W1p.value (w : W1p mu B₄ 2) y ∂mu
    0 ≤ m ∧
      (∀ᵐ x ∂mu.restrict A_r, m / K_H ≤ W1p.value (w : W1p mu B₄ 2) x) ∧
      (∀ᵐ y ∂mu.restrict A_r, W1p.value (w : W1p mu B₄ 2) y ≤ K_H * m) := by
  intro B₄ hKB₄ w A_r K_H m
  set n : ℕ := Fintype.card ι
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set ρ₁ : ℝ := 1 / (64 * Real.sqrt n)
  have hρ₁_pos : 0 < ρ₁ := by positivity
  set ρ : ℝ := r * ρ₁
  have hρ_pos : 0 < ρ := mul_pos hr hρ₁_pos
  set C_H' : ℝ := max C_H 1
  have hCH'_ge : 1 ≤ C_H' := le_max_right _ _
  have hCH'_pos : 0 < C_H' := zero_lt_one.trans_le hCH'_ge
  have hKH_pos : 0 < K_H := pow_pos hCH'_pos _
  let U : Opens (EuclideanSpace ℝ ι) := ⟨(B₄ : Set _) \ K, B₄.isOpen.sdiff hK.isClosed⟩
  have hU_le : U ≤ B₄ := sdiff_subset
  let wU : W1p mu U 2 := W1p.restrictL hU_le (w : W1p mu B₄ 2)
  have hwU_harm : ∀ v : W1p0 mu U 2, energyFormH1 a 0 0 wU (v : W1p mu U 2) = 0 :=
    capPotential_isHarmonic_sdiff measure_ball_lt_top.ne hK hKB₄ hell ha hsym
  have hwU_nn : ∀ᵐ x ∂mu.restrict U, 0 ≤ W1p.value wU x := by
    filter_upwards [W1p.value_restrictL_ae hU_le (w : W1p mu B₄ 2),
      ae_restrict_of_ae_restrict_of_subset hU_le
        (capPotential_nonneg_ae measure_ball_lt_top.ne hK hKB₄ hell ha hsym)] with x h1 h2
    rwa [h1]
  have hell_U : UniformlyEllipticOn (U : Set _) a lam Lam := hell.mono_set hU_le
  have ha_U : AEStronglyMeasurable a (mu.restrict U) :=
    ha.mono_measure (Measure.restrict_mono hU_le le_rfl)
  have hball_U : ∀ z ∈ s, ball (x₀ + r • z) (16 * Real.sqrt n * ρ) ⊆ (U : Set _) := by
    intro z hz y hy
    have hrad : 16 * Real.sqrt n * ρ = r / 4 := by
      dsimp only [ρ, ρ₁]
      have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      field_simp [hsq]; ring
    rw [hrad, mem_ball, dist_eq_norm] at hy
    have hz_le : ‖z‖ ≤ 3 := by simpa [mem_closedBall_zero_iff] using (hsA z hz).1
    have hz_ge : (5 / 4 : ℝ) ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using (hsA z hz).2
    have hdiff : y - x₀ = (y - (x₀ + r • z)) + r • z := by abel
    have hnorm_le : ‖y - x₀‖ < 4 * r := by
      calc ‖y - x₀‖ ≤ ‖y - (x₀ + r • z)‖ + ‖r • z‖ := by rw [hdiff]; exact norm_add_le _ _
        _ = ‖y - (x₀ + r • z)‖ + r * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
        _ < r / 4 + r * 3 := by nlinarith
        _ < 4 * r := by linarith
    have hnorm_gt : r < ‖y - x₀‖ := by
      have htri : ‖r • z‖ ≤ ‖y - x₀‖ + ‖(x₀ + r • z) - y‖ :=
        calc ‖r • z‖ = ‖(y - x₀) + ((x₀ + r • z) - y)‖ := by congr 1; abel
          _ ≤ ‖y - x₀‖ + ‖(x₀ + r • z) - y‖ := norm_add_le _ _
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_sub_rev (x₀ + r • z) y] at htri
      nlinarith
    refine ⟨?_, fun hyK ↦ not_lt.mpr (by simpa [mem_closedBall, dist_eq_norm] using hKr hyK)
      hnorm_gt⟩
    change y ∈ ball x₀ (4 * r)
    rw [mem_ball, dist_eq_norm]
    exact hnorm_le
  have hsq : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  have hball_4U : ∀ z ∈ s, ball (x₀ + r • z) (4 * ρ) ⊆ (U : Set _) := fun z hz ↦
    (ball_subset_ball (by nlinarith)).trans (hball_U z hz)
  have hball_sub_U : ∀ z ∈ s, ball (x₀ + r • z) ρ ⊆ (U : Set _) := fun z hz ↦
    (ball_subset_ball (by nlinarith)).trans (hball_U z hz)
  have hH_single : ∀ z ∈ s,
      ∀ᵐ x ∂mu.restrict (ball (x₀ + r • z) ρ),
        ∀ᵐ y ∂mu.restrict (ball (x₀ + r • z) ρ),
          W1p.value (w : W1p mu B₄ 2) y ≤ C_H' * W1p.value (w : W1p mu B₄ 2) x := by
    intro z hz
    have h1 := hHarnack hell_U ha_U hwU_harm hwU_nn (hball_4U z hz)
    have hres := ae_restrict_of_ae_restrict_of_subset (hball_sub_U z hz)
      (W1p.value_restrictL_ae hU_le (w : W1p mu B₄ 2))
    have hnn := ae_restrict_of_ae_restrict_of_subset ((hball_sub_U z hz).trans hU_le)
      (capPotential_nonneg_ae measure_ball_lt_top.ne hK hKB₄ hell ha hsym)
    filter_upwards [h1, hres, hnn] with x hx hrx hnx
    filter_upwards [hx, hres] with y hy hry
    rw [← hry, ← hrx]
    exact hy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hrx ▸ hnx))
  have hH_chain : ∀ (k : ℕ) (c : Fin (k + 1) → EuclideanSpace ℝ ι),
      (∀ j, c j ∈ s) →
      (∀ j : Fin k, (ball (c j.castSucc) (ρ₁ / 2) ∩ ball (c j.succ) (ρ₁ / 2)).Nonempty) →
      ∀ᵐ x ∂mu.restrict (ball (x₀ + r • c 0) ρ),
        ∀ᵐ y ∂mu.restrict (ball (x₀ + r • c ⟨k, Nat.lt_succ_self k⟩) ρ),
          W1p.value (w : W1p mu B₄ 2) y ≤ C_H' ^ (k + 1) * W1p.value (w : W1p mu B₄ 2) x := by
    intro k
    induction k with
    | zero =>
      intro c hcs _
      simpa using hH_single (c 0) (hcs 0)
    | succ k ih =>
      intro c hcs hadj
      let c' : Fin (k + 1) → EuclideanSpace ℝ ι := fun j ↦ c j.castSucc
      have hprev := ih c' (fun j ↦ hcs j.castSucc) (fun j ↦ hadj j.castSucc)
      have hlast := hH_single (c ⟨k + 1, Nat.lt_succ_self _⟩) (hcs _)
      set B_mid := ball (x₀ + r • c ⟨k, by omega⟩) ρ
      set B_end := ball (x₀ + r • c ⟨k + 1, Nat.lt_succ_self _⟩) ρ
      have hinter_ne : (B_mid ∩ B_end).Nonempty := by
        obtain ⟨u, hu1, hu2⟩ := hadj ⟨k, Nat.lt_succ_self k⟩
        refine ⟨x₀ + r • u, ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
            Real.norm_of_nonneg hr.le]
          have : ‖u - c ⟨k, by omega⟩‖ < ρ₁ / 2 := by simpa [mem_ball, dist_eq_norm] using hu1
          dsimp only [ρ]; nlinarith
        · rw [mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
            Real.norm_of_nonneg hr.le]
          have : ‖u - c ⟨k + 1, Nat.lt_succ_self _⟩‖ < ρ₁ / 2 := by
            simpa [mem_ball, dist_eq_norm] using hu2
          dsimp only [ρ]; nlinarith
      have hpos : 0 < mu (B_mid ∩ B_end) :=
        (isOpen_ball.inter isOpen_ball).measure_pos mu hinter_ne
      filter_upwards [hprev] with x hx
      have h1 : ∀ᵐ u ∂mu.restrict (B_mid ∩ B_end),
          W1p.value (w : W1p mu B₄ 2) u ≤ C_H' ^ (k + 1) * W1p.value (w : W1p mu B₄ 2) x :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left hx
      have h2 : ∀ᵐ u ∂mu.restrict (B_mid ∩ B_end),
          ∀ᵐ y ∂mu.restrict B_end,
            W1p.value (w : W1p mu B₄ 2) y ≤ C_H' * W1p.value (w : W1p mu B₄ 2) u :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_right hlast
      have _ : NeBot (ae (mu.restrict (B_mid ∩ B_end))) := ae_restrict_neBot.mpr hpos.ne'
      obtain ⟨u₀, hu₀1, hu₀2⟩ := (h1.and h2).exists
      filter_upwards [hu₀2] with y hy
      calc W1p.value (w : W1p mu B₄ 2) y ≤ C_H' * W1p.value (w : W1p mu B₄ 2) u₀ := hy
        _ ≤ C_H' * (C_H' ^ (k + 1) * W1p.value (w : W1p mu B₄ 2) x) :=
            mul_le_mul_of_nonneg_left hu₀1 hCH'_pos.le
        _ = C_H' ^ (k + 1 + 1) * W1p.value (w : W1p mu B₄ 2) x := by ring
  have hAr_cov : A_r ⊆ ⋃ z ∈ s, ball (x₀ + r • z) ρ := by
    intro y hy
    have hscale : r⁻¹ • (y - x₀) ∈ closedBall (0 : EuclideanSpace ℝ ι) 3 \ ball 0 (5 / 4) := by
      have hnorm : ‖r⁻¹ • (y - x₀)‖ = r⁻¹ * ‖y - x₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      have hy1 : ‖y - x₀‖ ≤ 3 * r := by simpa [mem_closedBall, dist_eq_norm] using hy.1
      have hy2 : 5 * r / 4 ≤ ‖y - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy.2
      exact ⟨by rw [mem_closedBall_zero_iff, hnorm, inv_mul_le_iff₀ hr]; linarith,
        by rw [mem_ball_zero_iff, hnorm, not_lt, le_inv_mul_iff₀ hr]; linarith⟩
    obtain ⟨z, hz, hzr⟩ := mem_iUnion₂.mp (hscov hscale)
    refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
    rw [mem_ball, dist_eq_norm] at hzr ⊢
    have heq : y - (x₀ + r • z) = r • (r⁻¹ • (y - x₀) - z) := by
      rw [smul_sub, smul_inv_smul₀ hr.ne']; abel
    rw [heq, norm_smul, Real.norm_of_nonneg hr.le]
    dsimp only [ρ, ρ₁, n] at hzr ⊢; nlinarith
  have hH_pair : ∀ z ∈ s, ∀ z' ∈ s,
      ∀ᵐ x ∂mu.restrict (ball (x₀ + r • z) ρ),
        ∀ᵐ y ∂mu.restrict (ball (x₀ + r • z') ρ),
          W1p.value (w : W1p mu B₄ 2) y ≤ K_H * W1p.value (w : W1p mu B₄ 2) x := by
    intro z hz z' hz'
    obtain ⟨k, c, hkle, hc0, hck, hcs, hadj⟩ := hschain z hz z' hz'
    have hch := hH_chain k c hcs hadj
    rw [hc0, hck] at hch
    have hnn := ae_restrict_of_ae_restrict_of_subset ((hball_sub_U z hz).trans hU_le)
      (capPotential_nonneg_ae measure_ball_lt_top.ne hK hKB₄ hell ha hsym)
    filter_upwards [hch, hnn] with x hx hnx
    filter_upwards [hx] with y hy
    exact hy.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hCH'_ge (Nat.add_le_add_right hkle 1)) hnx)
  have hH_Ar : ∀ᵐ x ∂mu.restrict A_r, ∀ᵐ y ∂mu.restrict A_r,
      W1p.value (w : W1p mu B₄ 2) y ≤ K_H * W1p.value (w : W1p mu B₄ 2) x := by
    have h1 : ∀ z ∈ s, ∀ᵐ x ∂mu.restrict (ball (x₀ + r • z) ρ), ∀ᵐ y ∂mu.restrict A_r,
        W1p.value (w : W1p mu B₄ 2) y ≤ K_H * W1p.value (w : W1p mu B₄ 2) x := by
      intro z hz
      have hall : ∀ᵐ x ∂mu.restrict (ball (x₀ + r • z) ρ),
          ∀ z' ∈ s, ∀ᵐ y ∂mu.restrict (ball (x₀ + r • z') ρ),
            W1p.value (w : W1p mu B₄ 2) y ≤ K_H * W1p.value (w : W1p mu B₄ 2) x :=
        (ae_ball_iff s.countable_toSet).mpr fun z' hz' ↦ hH_pair z hz z' hz'
      filter_upwards [hall] with x hx
      refine ae_restrict_of_ae_restrict_of_subset hAr_cov ?_
      exact (ae_restrict_biUnion_iff _ s.countable_toSet _).mpr fun z' hz' ↦ hx z' hz'
    refine ae_restrict_of_ae_restrict_of_subset hAr_cov ?_
    exact (ae_restrict_biUnion_iff _ s.countable_toSet _).mpr fun z hz ↦ h1 z hz
  have hAr_sub_B₄ : A_r ⊆ (B₄ : Set _) := fun y hy ↦ by
    have : ‖y - x₀‖ ≤ 3 * r := by simpa [mem_closedBall, dist_eq_norm] using hy.1
    change y ∈ ball x₀ (4 * r)
    rw [mem_ball, dist_eq_norm]; linarith
  have hAr_pos : 0 < mu A_r := by
    obtain ⟨z₀, hz₀⟩ := (isConnected_unitAnnulus hcard).nonempty
    have hsub_ball : ball (x₀ + r • (2 / ‖z₀‖) • z₀) (r / 4) ⊆ A_r := by
      intro y hy
      have hz₀_ge : (5 / 4 : ℝ) ≤ ‖z₀‖ := by simpa [mem_ball_zero_iff] using hz₀.2
      have hz₀_pos : 0 < ‖z₀‖ := by linarith
      set u : EuclideanSpace ℝ ι := (2 / ‖z₀‖) • z₀
      have hu_norm : ‖u‖ = 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hz₀_pos.ne']
      rw [mem_ball, dist_eq_norm] at hy
      have hle : ‖y - x₀‖ ≤ 3 * r := by
        calc ‖y - x₀‖ = ‖(y - (x₀ + r • u)) + r • u‖ := by congr 1; abel
          _ ≤ ‖y - (x₀ + r • u)‖ + ‖r • u‖ := norm_add_le _ _
          _ = ‖y - (x₀ + r • u)‖ + 2 * r := by
              rw [norm_smul, Real.norm_of_nonneg hr.le, hu_norm]; ring
          _ ≤ 3 * r := by linarith
      have hge : 5 * r / 4 ≤ ‖y - x₀‖ := by
        have htri : ‖r • u‖ ≤ ‖y - x₀‖ + ‖(x₀ + r • u) - y‖ :=
          calc ‖r • u‖ = ‖(y - x₀) + ((x₀ + r • u) - y)‖ := by congr 1; abel
            _ ≤ ‖y - x₀‖ + ‖(x₀ + r • u) - y‖ := norm_add_le _ _
        rw [norm_smul, Real.norm_of_nonneg hr.le, hu_norm, norm_sub_rev (x₀ + r • u) y] at htri
        linarith
      exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact hle,
        by rw [mem_ball, dist_eq_norm, not_lt]; exact hge⟩
    exact (measure_ball_pos mu _ (by positivity)).trans_le (measure_mono hsub_ball)
  have hAr_lt_top : mu A_r < ∞ := (measure_mono hAr_sub_B₄).trans_lt measure_ball_lt_top
  have _ : IsFiniteMeasure (mu.restrict A_r) := isFiniteMeasure_restrict.mpr hAr_lt_top.ne
  have hw_Ar_int : IntegrableOn (W1p.value (w : W1p mu B₄ 2) : EuclideanSpace ℝ ι → ℝ) A_r mu :=
    ((Lp.memLp (W1p.value (w : W1p mu B₄ 2))).mono_measure
      (Measure.restrict_mono hAr_sub_B₄ le_rfl)).integrable one_le_two
  have hm_nn : 0 ≤ m := by
    dsimp only [m]
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hAr_sub_B₄
        (capPotential_nonneg_ae measure_ball_lt_top.ne hK hKB₄ hell ha hsym)))
  have hm_low : ∀ᵐ x ∂mu.restrict A_r, m / K_H ≤ W1p.value (w : W1p mu B₄ 2) x := by
    filter_upwards [hH_Ar] with x hx
    rw [div_le_iff₀ hKH_pos, mul_comm]
    have havg : m ≤ ⨍ _ in A_r, K_H * W1p.value (w : W1p mu B₄ 2) x ∂mu := by
      dsimp only [m]
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_mono_ae hw_Ar_int (integrableOn_const hAr_lt_top.ne) hx)
        (inv_nonneg.mpr ENNReal.toReal_nonneg)
    rwa [setAverage_const hAr_pos.ne' hAr_lt_top.ne] at havg
  have hm_up : ∀ᵐ y ∂mu.restrict A_r, W1p.value (w : W1p mu B₄ 2) y ≤ K_H * m := by
    have hstep (k : ℕ) : ∀ᵐ y ∂mu.restrict A_r,
        W1p.value (w : W1p mu B₄ 2) y ≤ K_H * (m + 1 / ((k : ℝ) + 1)) := by
      have hpos_set : 0 < mu.restrict A_r
          {x | W1p.value (w : W1p mu B₄ 2) x ≤ m + 1 / ((k : ℝ) + 1)} := by
        by_contra h0
        push Not at h0
        have hgt_ae : ∀ᵐ x ∂mu.restrict A_r,
            m + 1 / ((k : ℝ) + 1) ≤ W1p.value (w : W1p mu B₄ 2) x := by
          have hzero : mu.restrict A_r
              {x | W1p.value (w : W1p mu B₄ 2) x ≤ m + 1 / ((k : ℝ) + 1)} = 0 :=
            le_antisymm h0 zero_le
          have hnot_le : ∀ᵐ x ∂mu.restrict A_r,
              ¬ W1p.value (w : W1p mu B₄ 2) x ≤ m + 1 / ((k : ℝ) + 1) := by
            rw [ae_iff]; simpa only [not_not] using hzero
          filter_upwards [hnot_le] with x hx
          exact (not_le.mp hx).le
        have havg : ⨍ _ in A_r, (m + 1 / ((k : ℝ) + 1)) ∂mu ≤ m := by
          rw [setAverage_eq, smul_eq_mul]
          refine (mul_le_mul_of_nonneg_left
            (integral_mono_ae (integrableOn_const hAr_lt_top.ne) hw_Ar_int hgt_ae)
            (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans_eq ?_
          dsimp only [m]
          rw [setAverage_eq, smul_eq_mul, measureReal_def]
        rw [setAverage_const hAr_pos.ne' hAr_lt_top.ne] at havg
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      have hne_meas : mu.restrict A_r
          ({x | W1p.value (w : W1p mu B₄ 2) x ≤ m + 1 / ((k : ℝ) + 1)} ∩
           {x | ∀ᵐ y ∂mu.restrict A_r,
             W1p.value (w : W1p mu B₄ 2) y ≤ K_H * W1p.value (w : W1p mu B₄ 2) x}) ≠ 0 := by
        intro hzero
        have hcompl0 : mu.restrict A_r
            ({x | ∀ᵐ y ∂mu.restrict A_r,
              W1p.value (w : W1p mu B₄ 2) y ≤ K_H * W1p.value (w : W1p mu B₄ 2) x}ᶜ) = 0 :=
          ae_iff.mp hH_Ar
        have hle : mu.restrict A_r
            {x | W1p.value (w : W1p mu B₄ 2) x ≤ m + 1 / ((k : ℝ) + 1)} ≤ 0 := by
          calc _ ≤ mu.restrict A_r
                  ({x | W1p.value (w : W1p mu B₄ 2) x ≤ m + 1 / ((k : ℝ) + 1)} ∩
                   {x | ∀ᵐ y ∂mu.restrict A_r,
                     W1p.value (w : W1p mu B₄ 2) y ≤ K_H * W1p.value (w : W1p mu B₄ 2) x}) +
                  mu.restrict A_r
                  ({x | ∀ᵐ y ∂mu.restrict A_r,
                    W1p.value (w : W1p mu B₄ 2) y ≤ K_H * W1p.value (w : W1p mu B₄ 2) x}ᶜ) := by
                refine (measure_mono ?_).trans (measure_union_le _ _)
                intro x hx
                by_cases hq : ∀ᵐ y ∂mu.restrict A_r,
                    W1p.value (w : W1p mu B₄ 2) y ≤ K_H * W1p.value (w : W1p mu B₄ 2) x
                · exact Or.inl ⟨hx, hq⟩
                · exact Or.inr hq
            _ = 0 := by rw [hzero, hcompl0, add_zero]
        exact hpos_set.not_ge hle
      let T : Set (EuclideanSpace ℝ ι) :=
        {x | W1p.value (w : W1p mu B₄ 2) x ≤ m + 1 / ((k : ℝ) + 1)} ∩
          {x | ∀ᵐ y ∂mu.restrict A_r,
            W1p.value (w : W1p mu B₄ 2) y ≤ K_H * W1p.value (w : W1p mu B₄ 2) x}
      have hT_ne : T.Nonempty := Set.ne_empty_iff_nonempty.mp fun hemp ↦ by
        apply hne_meas
        change mu.restrict A_r T = 0
        rw [hemp, measure_empty]
      obtain ⟨x₁, hx₁_le, hx₁_ae⟩ := hT_ne
      filter_upwards [hx₁_ae] with y hy
      exact hy.trans (mul_le_mul_of_nonneg_left hx₁_le hKH_pos.le)
    filter_upwards [ae_all_iff.mpr hstep] with y hy
    have hlim : Tendsto (fun k : ℕ ↦ K_H * (m + 1 / ((k : ℝ) + 1))) atTop (𝓝 (K_H * m)) := by
      simpa only [add_zero] using
        ((tendsto_const_nhds (x := m)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).const_mul K_H
    exact ge_of_tendsto' hlim hy
  exact ⟨hm_nn, hm_low, hm_up⟩

/-- Annulus Caccioppoli cutoff and weighted gradient bound on `ball x₀ (4*r) \ K`. -/
private lemma exists_annulus_caccioppoli_cutoff
    (hcard : 3 ≤ Fintype.card ι) {lam Lam c_cut K_H : ℝ}
    (hlam : 0 < lam) (hKH_pos : 0 < K_H)
    (hcutoff : ∀ (x₀ : EuclideanSpace ℝ ι) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ ψ : EuclideanSpace ℝ ι → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ ∧ range ψ ⊆ Icc 0 1 ∧ EqOn ψ 1 (closedBall x₀ r) ∧
        tsupport ψ ⊆ closedBall x₀ R ∧
        (∀ x, ‖∇ ψ x‖ ≤ c_cut / (R - r)) ∧
        (∀ x, ‖fderiv ℝ (∇ ψ) x‖ ≤ c_cut / (R - r) ^ 2))
    {x₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKr : K ⊆ closedBall x₀ r)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hell : UniformlyEllipticOn (ball x₀ (4 * r)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict (ball x₀ (4 * r))))
    {w : W1p0 mu ⟨ball x₀ (4 * r), isOpen_ball⟩ 2}
    (hw_nn : ∀ᵐ x ∂mu.restrict (ball x₀ (4 * r)), 0 ≤ W1p.value w.val x)
    (hwU_harm : ∀ v : W1p0 mu ⟨ball x₀ (4 * r) \ K, isOpen_ball.sdiff hK.isClosed⟩ 2,
      energyFormH1 a 0 0
        (W1p.restrictL (show (⟨ball x₀ (4 * r) \ K, isOpen_ball.sdiff hK.isClosed⟩ :
          Opens (EuclideanSpace ℝ ι)) ≤ ⟨ball x₀ (4 * r), isOpen_ball⟩ from sdiff_subset)
          w.val) v.val = 0)
    {m : ℝ}
    (hm_up : ∀ᵐ y ∂mu.restrict (closedBall x₀ (3 * r) \ ball x₀ (5 * r / 4)),
      W1p.value w.val y ≤ K_H * m) :
    ∃ ζ : EuclideanSpace ℝ ι → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ζ ∧
      (∀ x, |ζ x| ≤ 1) ∧
      (∀ x ∈ closedBall x₀ (5 * r / 2) \ ball x₀ (7 * r / 4), ζ x = 1) ∧
      ∫ x in (⟨ball x₀ (4 * r) \ K, isOpen_ball.sdiff hK.isClosed⟩ : Opens _),
          ζ x ^ 2 * ‖W1p.gradient (W1p.restrictL (show (⟨ball x₀ (4 * r) \ K,
            isOpen_ball.sdiff hK.isClosed⟩ : Opens _) ≤ ⟨ball x₀ (4 * r), isOpen_ball⟩
            from sdiff_subset) w.val) x‖ ^ 2 ∂mu ≤
        ((2 * max Lam lam / lam) ^ 2 * (24 * c_cut) ^ 2 * K_H ^ 2 *
          (4 ^ Fintype.card ι * mu.real (ball (0 : EuclideanSpace ℝ ι) 1))) *
          m ^ 2 * r ^ (Fintype.card ι - 2) := by
  set n : ℕ := Fintype.card ι
  set v₀ : ℝ := mu.real (ball (0 : EuclideanSpace ℝ ι) 1)
  set L_upper : ℝ := max Lam lam
  have hv₀_pos : 0 < v₀ :=
    ENNReal.toReal_pos (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne
  have hL_pos : 0 < L_upper := lt_of_lt_of_le hlam (le_max_right _ _)
  let B₄ : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ (4 * r), isOpen_ball⟩
  let U : Opens (EuclideanSpace ℝ ι) := ⟨(B₄ : Set _) \ K, B₄.isOpen.sdiff hK.isClosed⟩
  have hU_le : U ≤ B₄ := sdiff_subset
  let wU : W1p mu U 2 := W1p.restrictL hU_le w.val
  have hell_U : UniformlyEllipticOn (U : Set _) a lam Lam := hell.mono_set hU_le
  have ha_U : AEStronglyMeasurable a (mu.restrict U) :=
    ha.mono_measure (Measure.restrict_mono hU_le le_rfl)
  set A_r : Set (EuclideanSpace ℝ ι) := closedBall x₀ (3 * r) \ ball x₀ (5 * r / 4)
  have hAr_meas : MeasurableSet A_r :=
    isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
  have hAr_sub_B₄ : A_r ⊆ (B₄ : Set _) := fun y hy ↦ by
    have : ‖y - x₀‖ ≤ 3 * r := by simpa [mem_closedBall, dist_eq_norm] using hy.1
    change y ∈ ball x₀ (4 * r)
    rw [mem_ball, dist_eq_norm]; linarith
  obtain ⟨ψ_out, hψo_cd, hψo_rng, hψo_eq1, hψo_tsupp, hψo_grad, _⟩ :=
    hcutoff x₀ (r := 5 * r / 2) (R := 21 * r / 8) (by positivity) (by linarith)
  obtain ⟨ψ_in, hψi_cd, hψi_rng, hψi_eq1, hψi_tsupp, hψi_grad, _⟩ :=
    hcutoff x₀ (r := 13 * r / 8) (R := 27 * r / 16) (by positivity) (by linarith)
  let ζ : EuclideanSpace ℝ ι → ℝ := fun x ↦ ψ_out x * (1 - ψ_in x)
  have hζ_cd : ContDiff ℝ (⊤ : ℕ∞) ζ := hψo_cd.mul (contDiff_const.sub hψi_cd)
  have hζ_le : ∀ x, |ζ x| ≤ 1 := fun x ↦ by
    have hpo : 0 ≤ ψ_out x ∧ ψ_out x ≤ 1 := hψo_rng ⟨x, rfl⟩
    have hpi : 0 ≤ ψ_in x ∧ ψ_in x ≤ 1 := hψi_rng ⟨x, rfl⟩
    dsimp only [ζ]
    rw [abs_of_nonneg (mul_nonneg hpo.1 (sub_nonneg.mpr hpi.2))]
    nlinarith
  have hζ_one : ∀ x ∈ closedBall x₀ (5 * r / 2) \ ball x₀ (7 * r / 4), ζ x = 1 := by
    intro x hx
    have ho : ψ_out x = 1 := hψo_eq1 hx.1
    have hi : ψ_in x = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦
      hx.2 (closedBall_subset_ball (by linarith) (hψi_tsupp ht))
    simp [ζ, ho, hi]
  have hζ_tsupp : tsupport ζ ⊆ closedBall x₀ (21 * r / 8) \ ball x₀ (13 * r / 8) := by
    have hsub : Function.support ζ ⊆ closedBall x₀ (21 * r / 8) \ closedBall x₀ (13 * r / 8) := by
      intro x hx
      rw [Function.mem_support] at hx
      refine ⟨hψo_tsupp (subset_tsupport _ (fun h0 ↦ hx (by simp [ζ, h0]))), fun hx_in ↦ ?_⟩
      exact hx (by simp [ζ, hψi_eq1 hx_in])
    exact (closure_mono (hsub.trans (sdiff_subset_sdiff_right ball_subset_closedBall))).trans
      (isClosed_closedBall.sdiff isOpen_ball).closure_subset
  have hζ_cpt : HasCompactSupport ζ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (21 * r / 8))
      ((subset_tsupport ζ).trans (hζ_tsupp.trans sdiff_subset))
  have hζ_sub_Ar : tsupport ζ ⊆ A_r := fun x hx ↦
    ⟨closedBall_subset_closedBall (by linarith) (hζ_tsupp hx).1,
      fun hb ↦ (hζ_tsupp hx).2 (ball_subset_ball (by linarith) hb)⟩
  have hζ_sub_U : tsupport ζ ⊆ (U : Set _) := fun x hx ↦
    ⟨hAr_sub_B₄ (hζ_sub_Ar hx), fun hxK ↦
      (hζ_sub_Ar hx).2 (closedBall_subset_ball (by linarith) (hKr hxK))⟩
  have hζ_grad_cont : Continuous (∇ ζ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp
      ((hζ_cd.of_le (by simp)).continuous_fderiv one_ne_zero)
  have hζ_grad : ∀ x, ‖∇ ζ x‖ ≤ 24 * c_cut / r := by
    intro x
    have hd_out := (hψo_cd.differentiable (by simp)) x
    have hd_in := (hψi_cd.differentiable (by simp)) x
    have hfd : fderiv ℝ ζ x = (1 - ψ_in x) • fderiv ℝ ψ_out x - ψ_out x • fderiv ℝ ψ_in x := by
      have hsub : HasFDerivAt (fun y ↦ 1 - ψ_in y) (-fderiv ℝ ψ_in x) x := by
        simpa [Pi.sub_def] using (hasFDerivAt_const (1 : ℝ) x).sub hd_in.hasFDerivAt
      have hmul := hd_out.hasFDerivAt.mul hsub
      change HasFDerivAt ζ _ x at hmul
      rw [hmul.fderiv]
      ext v; simp [sub_eq_add_neg]; ring
    have hgrad_eq : ∇ ζ x = (1 - ψ_in x) • ∇ ψ_out x - ψ_out x • ∇ ψ_in x := by
      rw [gradient, hfd, map_sub, map_smul, map_smul]; rfl
    rw [hgrad_eq]
    have hpo : 0 ≤ ψ_out x ∧ ψ_out x ≤ 1 := hψo_rng ⟨x, rfl⟩
    have hpi : 0 ≤ ψ_in x ∧ ψ_in x ≤ 1 := hψi_rng ⟨x, rfl⟩
    have hg1 : ‖∇ ψ_out x‖ ≤ 8 * c_cut / r := by
      have := hψo_grad x
      rwa [show 21 * r / 8 - 5 * r / 2 = r / 8 by ring, div_div_eq_mul_div, mul_comm c_cut 8]
        at this
    have hg2 : ‖∇ ψ_in x‖ ≤ 16 * c_cut / r := by
      have := hψi_grad x
      rwa [show 27 * r / 16 - 13 * r / 8 = r / 16 by ring, div_div_eq_mul_div, mul_comm c_cut 16]
        at this
    calc ‖(1 - ψ_in x) • ∇ ψ_out x - ψ_out x • ∇ ψ_in x‖
        ≤ ‖(1 - ψ_in x) • ∇ ψ_out x‖ + ‖ψ_out x • ∇ ψ_in x‖ := norm_sub_le _ _
      _ = |1 - ψ_in x| * ‖∇ ψ_out x‖ + |ψ_out x| * ‖∇ ψ_in x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 * (8 * c_cut / r) + 1 * (16 * c_cut / r) := by
          gcongr
          · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonneg hpo.1]; exact hpo.2
      _ = 24 * c_cut / r := by ring
  have hcacc := hell_U.setIntegral_sq_mul_norm_gradient_sq_le ha_U (f := 0) (u := wU)
    (fun v ↦ by
      rw [hwU_harm v]
      symm
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_zero ℝ 2 (mu.restrict U)] with x hx
      rw [hx, Pi.zero_apply, zero_mul])
    hζ_cd hζ_cpt hζ_sub_U
  have hzero_rhs :
      ∫ x in U, ζ x ^ 2 * (0 : Lp ℝ 2 (mu.restrict U)) x * W1p.value wU x ∂mu = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (mu.restrict U)] with x hx
    rw [hx, Pi.zero_apply, mul_zero, zero_mul]
  rw [hzero_rhs, mul_zero, add_zero] at hcacc
  have hmeas_B₄ : mu.real (B₄ : Set _) = 4 ^ n * v₀ * r ^ n := by
    change mu.real (ball x₀ (4 * r)) = _
    rw [measureReal_def, Measure.addHaar_ball_of_pos mu x₀ (by positivity),
      finrank_euclideanSpace, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_pow]
    dsimp only [v₀, n]; rw [measureReal_def]; ring
  refine ⟨ζ, hζ_cd, hζ_le, hζ_one, ?_⟩
  have hrhs : ∫ x in U, ‖∇ ζ x‖ ^ 2 * W1p.value wU x ^ 2 ∂mu ≤
      (24 * c_cut / r) ^ 2 * (K_H * m) ^ 2 * (4 ^ n * v₀ * r ^ n) := by
    have hint_lhs : IntegrableOn (fun x ↦ ‖∇ ζ x‖ ^ 2 * W1p.value wU x ^ 2) U mu := by
      refine ((Lp.memLp (W1p.value wU)).norm.integrable_sq.const_mul
        ((24 * c_cut / r) ^ 2)).mono'
        ((hζ_grad_cont.norm.pow 2).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable (W1p.value wU)).pow 2)) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hζ_grad x) 2) (sq_nonneg _)
    have hdom : ∀ᵐ x ∂mu.restrict U,
        ‖∇ ζ x‖ ^ 2 * W1p.value wU x ^ 2 ≤ (24 * c_cut / r) ^ 2 * (K_H * m) ^ 2 := by
      have hres := W1p.value_restrictL_ae hU_le w.val
      have hup := (ae_restrict_iff' hAr_meas).mp hm_up
      filter_upwards [hres, ae_restrict_of_ae (s := (U : Set _)) hup,
        ae_restrict_of_ae_restrict_of_subset hU_le hw_nn]
        with x hrx hupx hnnx
      by_cases hx_ts : x ∈ tsupport ζ
      · have hle : W1p.value wU x ≤ K_H * m := hrx.symm ▸ hupx (hζ_sub_Ar hx_ts)
        have h0 : 0 ≤ W1p.value wU x := hrx.symm ▸ hnnx
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hζ_grad x) 2)
          (pow_le_pow_left₀ h0 hle 2) (sq_nonneg _) (by positivity)
      · have hgrad0 : ∇ ζ x = 0 := by
          have hev : ζ =ᶠ[𝓝 x] 0 :=
            Filter.eventually_of_mem ((isClosed_tsupport ζ).isOpen_compl.mem_nhds hx_ts)
              fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
          rw [hev.gradient_eq]; simp
        rw [hgrad0, norm_zero, zero_pow two_ne_zero, zero_mul]
        positivity
    have hle_const := integral_mono_ae hint_lhs
      (integrableOn_const ((measure_mono hU_le).trans_lt measure_ball_lt_top).ne) hdom
    rw [setIntegral_const, smul_eq_mul] at hle_const
    refine hle_const.trans ?_
    rw [mul_comm (mu.real (U : Set _))]
    exact mul_le_mul_of_nonneg_left
      ((measureReal_mono hU_le measure_ball_lt_top.ne).trans_eq hmeas_B₄) (by positivity)
  have hpow_r : (24 * c_cut / r) ^ 2 * (K_H * m) ^ 2 * (4 ^ n * v₀ * r ^ n) =
      (24 * c_cut) ^ 2 * K_H ^ 2 * (4 ^ n * v₀) * m ^ 2 * r ^ (n - 2) := by
    have hrn : r ^ n = r ^ (n - 2) * r ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hrn, div_pow]; field_simp [hr.ne']
  have hLam_le : 2 * Lam / lam ≤ 2 * L_upper / lam := by
    gcongr; exact le_max_left _ _
  calc ∫ x in U, ζ x ^ 2 * ‖W1p.gradient wU x‖ ^ 2 ∂mu
      ≤ (2 * Lam / lam) ^ 2 * ∫ x in U, ‖∇ ζ x‖ ^ 2 * W1p.value wU x ^ 2 ∂mu := hcacc
    _ ≤ (2 * L_upper / lam) ^ 2 *
          ((24 * c_cut) ^ 2 * K_H ^ 2 * (4 ^ n * v₀) * m ^ 2 * r ^ (n - 2)) := by
        gcongr
        · exact div_nonneg (mul_nonneg two_pos.le hell.upper_nonneg) hlam.le
        · exact hrhs.trans_eq hpow_r
    _ = ((2 * L_upper / lam) ^ 2 * (24 * c_cut) ^ 2 * K_H ^ 2 * (4 ^ n * v₀)) *
          m ^ 2 * r ^ (n - 2) := by ring

/-- Pure measure-theoretic Young inequality step for the annulus Caccioppoli energy bound. -/
private lemma annulus_young_integral_bound
    {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {U S_η : Set X} {f g ζ : X → ℝ} {L_upper m A B : ℝ}
    (hL_pos : 0 < L_upper) (hm_nn : 0 ≤ m)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_meas : AEStronglyMeasurable f (ν.restrict U))
    (hg_meas : AEStronglyMeasurable g (ν.restrict U))
    (hζ_meas : AEStronglyMeasurable ζ (ν.restrict U))
    (hζ_le : ∀ x, |ζ x| ≤ 1)
    (hζ_one : ∀ x ∈ S_η, ζ x = 1) (hg_zero : ∀ x, x ∉ S_η → g x = 0)
    (hf_sq : IntegrableOn (fun x ↦ f x ^ 2) U ν)
    (hg_sq : IntegrableOn (fun x ↦ g x ^ 2) U ν)
    (hA : ∫ x in U, ζ x ^ 2 * f x ^ 2 ∂ν ≤ A * m ^ 2)
    (hB : ∫ x in U, g x ^ 2 ∂ν ≤ B) :
    ∫ x in U, L_upper * f x * g x ∂ν ≤ L_upper / 2 * (A + B) * m := by
  have hgrad_sq_int : IntegrableOn (fun x ↦ ζ x ^ 2 * f x ^ 2) U ν := by
    refine hf_sq.mono' ((hζ_meas.pow 2).mul (hf_meas.pow 2)) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq : ζ x ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hζ_le x)]
    nlinarith [sq_nonneg (f x)]
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · rw [← hm0, zero_pow two_ne_zero, mul_zero] at hA
    have hzero_int : ∫ x in U, ζ x ^ 2 * f x ^ 2 ∂ν = 0 :=
      le_antisymm hA (integral_nonneg fun _ ↦ by positivity)
    have hzero_ae : ∀ᵐ x ∂ν.restrict U, ζ x ^ 2 * f x ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hgrad_sq_int).mp hzero_int
    have h0 : ∫ x in U, L_upper * f x * g x ∂ν = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hzero_ae] with x hx
      by_cases hxS : x ∈ S_η
      · rw [hζ_one x hxS, one_pow, one_mul, sq_eq_zero_iff] at hx
        simp [hx]
      · simp [hg_zero x hxS]
    rw [h0, ← hm0, mul_zero]
  · have hpoint : ∀ x, L_upper * f x * g x ≤
        L_upper / (2 * m) * (ζ x ^ 2 * f x ^ 2) + L_upper * m / 2 * g x ^ 2 := by
      intro x
      by_cases hxS : x ∈ S_η
      · rw [hζ_one x hxS, one_pow, one_mul]
        have hsq : 0 ≤ (f x / Real.sqrt m - Real.sqrt m * g x) ^ 2 := sq_nonneg _
        have hsm : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
        have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
        have hyoung : f x * g x ≤ f x ^ 2 / (2 * m) + m / 2 * g x ^ 2 := by
          have hexp : (f x / Real.sqrt m - Real.sqrt m * g x) ^ 2 =
              f x ^ 2 / m - 2 * (f x * g x) + m * g x ^ 2 := by
            have h1 : (f x / Real.sqrt m) ^ 2 = f x ^ 2 / m := by rw [div_pow, hsm]
            have h2 : (Real.sqrt m * g x) ^ 2 = m * g x ^ 2 := by rw [mul_pow, hsm]
            have h3 : 2 * (f x / Real.sqrt m) * (Real.sqrt m * g x) =
                2 * (f x * g x) := by field_simp [hsm_pos.ne']
            calc (f x / Real.sqrt m - Real.sqrt m * g x) ^ 2
                = (f x / Real.sqrt m) ^ 2 -
                    2 * (f x / Real.sqrt m) * (Real.sqrt m * g x) +
                    (Real.sqrt m * g x) ^ 2 := by ring
              _ = f x ^ 2 / m - 2 * (f x * g x) + m * g x ^ 2 := by rw [h1, h2, h3]
          have hdiv : f x ^ 2 / m = 2 * (f x ^ 2 / (2 * m)) := by field_simp [hm_pos.ne']
          linarith
        have hmul := mul_le_mul_of_nonneg_left hyoung hL_pos.le
        have hrew_r : L_upper * (f x ^ 2 / (2 * m) + m / 2 * g x ^ 2) =
            L_upper / (2 * m) * f x ^ 2 + L_upper * m / 2 * g x ^ 2 := by ring
        linarith
      · rw [hg_zero x hxS, mul_zero]; positivity
    have hint_L : IntegrableOn (fun x ↦ L_upper * f x * g x) U ν := by
      refine ((hgrad_sq_int.const_mul (L_upper / (2 * m))).add
        (hg_sq.const_mul (L_upper * m / 2))).mono'
        ((hf_meas.const_mul L_upper).mul hg_meas) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (by have := hf_nn x; have := hg_nn x; positivity)]
      exact hpoint x
    have hint_mono := integral_mono hint_L
      ((hgrad_sq_int.const_mul (L_upper / (2 * m))).add (hg_sq.const_mul (L_upper * m / 2)))
      hpoint
    dsimp only [Pi.add_apply] at hint_mono
    rw [integral_add (hgrad_sq_int.const_mul _) (hg_sq.const_mul _),
      integral_const_mul, integral_const_mul] at hint_mono
    refine hint_mono.trans ?_
    have h1 : L_upper / (2 * m) * ∫ x in U, ζ x ^ 2 * f x ^ 2 ∂ν ≤ L_upper / 2 * A * m := by
      calc _ ≤ L_upper / (2 * m) * (A * m ^ 2) := mul_le_mul_of_nonneg_left hA (by positivity)
        _ = L_upper / 2 * A * m := by field_simp [hm_pos.ne']
    have h2 : L_upper * m / 2 * ∫ x in U, g x ^ 2 ∂ν ≤ L_upper / 2 * B * m := by
      calc _ ≤ L_upper * m / 2 * B := mul_le_mul_of_nonneg_left hB (by positivity)
        _ = L_upper / 2 * B * m := by ring
    linarith

/-- Annulus Caccioppoli + variational test gives `a(w, w) ≤ C_tot * m * r^{n-2}` whenever
`w ≤ K_H * m` a.e. on the annulus `A_r = closedBall x₀ (3*r) \ ball x₀ (5*r/4)`. -/
private lemma capPotential_energy_le_mul_annulus_avg
    (hcard : 3 ≤ Fintype.card ι) {lam Lam c_cut K_H : ℝ}
    (hlam : 0 < lam) (hKH_pos : 0 < K_H)
    (hcutoff : ∀ (x₀ : EuclideanSpace ℝ ι) {r R : ℝ}, 0 ≤ r → r < R →
      ∃ ψ : EuclideanSpace ℝ ι → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ ∧ range ψ ⊆ Icc 0 1 ∧ EqOn ψ 1 (closedBall x₀ r) ∧
        tsupport ψ ⊆ closedBall x₀ R ∧
        (∀ x, ‖∇ ψ x‖ ≤ c_cut / (R - r)) ∧
        (∀ x, ‖fderiv ℝ (∇ ψ) x‖ ≤ c_cut / (R - r) ^ 2))
    {x₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKr : K ⊆ closedBall x₀ r)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hell : UniformlyEllipticOn (ball x₀ (4 * r)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict (ball x₀ (4 * r))))
    {w : W1p0 mu ⟨ball x₀ (4 * r), isOpen_ball⟩ 2}
    (hw_nn : ∀ᵐ x ∂mu.restrict (ball x₀ (4 * r)), 0 ≤ W1p.value w.val x)
    (hwU_harm : ∀ v : W1p0 mu ⟨ball x₀ (4 * r) \ K, isOpen_ball.sdiff hK.isClosed⟩ 2,
      energyFormH1 a 0 0
        (W1p.restrictL (show (⟨ball x₀ (4 * r) \ K, isOpen_ball.sdiff hK.isClosed⟩ :
          Opens (EuclideanSpace ℝ ι)) ≤ ⟨ball x₀ (4 * r), isOpen_ball⟩ from sdiff_subset)
          w.val) v.val = 0)
    (hw_var : ∀ v ∈ capAdmissibleSet mu K ⟨ball x₀ (4 * r), isOpen_ball⟩,
      0 ≤ energyFormH1 a 0 0 w.val (v - w).val)
    {m : ℝ} (hm_nn : 0 ≤ m)
    (hm_up : ∀ᵐ y ∂mu.restrict (closedBall x₀ (3 * r) \ ball x₀ (5 * r / 4)),
      W1p.value w.val y ≤ K_H * m) :
    let n : ℕ := Fintype.card ι
    let v₀ : ℝ := mu.real (ball (0 : EuclideanSpace ℝ ι) 1)
    let L_upper : ℝ := max Lam lam
    let C_cac : ℝ := (2 * L_upper / lam) ^ 2 * (24 * c_cut) ^ 2 * K_H ^ 2 * (4 ^ n * v₀)
    let C_eta : ℝ := (4 * c_cut / 3) ^ 2 * (4 ^ n * v₀)
    let C_tot : ℝ := L_upper / 2 * (C_cac + C_eta) + 1
    energyFormH1 a 0 0 w.val w.val ≤ C_tot * m * r ^ (n - 2) := by
  intro n v₀ L_upper C_cac C_eta C_tot
  let B₄ : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ (4 * r), isOpen_ball⟩
  have hL_pos : 0 < L_upper := lt_of_lt_of_le hlam (le_max_right _ _)
  let U : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ (4 * r) \ K, isOpen_ball.sdiff hK.isClosed⟩
  have hU_le : U ≤ B₄ := sdiff_subset
  let wU : W1p mu U 2 := W1p.restrictL hU_le w.val
  have hell_U : UniformlyEllipticOn (U : Set _) a lam Lam := hell.mono_set hU_le
  obtain ⟨ζ, hζ_cd, hζ_le, hζ_one_on_Sη, hcacc_bound⟩ :=
    exists_annulus_caccioppoli_cutoff hcard hlam hKH_pos hcutoff hr hK hKr hell ha
      hw_nn hwU_harm hm_up
  have hmeas_B₄ : mu.real (B₄ : Set _) = 4 ^ n * v₀ * r ^ n := by
    change mu.real (ball x₀ (4 * r)) = _
    rw [measureReal_def, Measure.addHaar_ball_of_pos mu x₀ (by positivity),
      finrank_euclideanSpace, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_pow]
    dsimp only [v₀, n]; rw [measureReal_def]; ring
  obtain ⟨η, hη_cd, _, hη_eq1, hη_tsupp, hη_grad, _⟩ :=
    hcutoff x₀ (r := 7 * r / 4) (R := 5 * r / 2) (by positivity) (by linarith)
  have hη_grad_cont : Continuous (∇ η) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp
      ((hη_cd.of_le (by simp)).continuous_fderiv one_ne_zero)
  have hη_cpt : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (5 * r / 2))
      ((subset_tsupport η).trans hη_tsupp)
  have hη_tsupp_B₄ : tsupport η ⊆ (B₄ : Set _) :=
    hη_tsupp.trans (closedBall_subset_ball (by linarith))
  let φ_η : 𝓓(B₄, ℝ) := ⟨η, hη_cd, hη_cpt, hη_tsupp_B₄⟩
  let v_η : W1p0 mu B₄ 2 := ⟨W1p.ofTestFunctionₗ mu B₄ 2 φ_η,
    W1p.ofTestFunctionₗ_mem_w1p0Submodule φ_η⟩
  have hv_η_mem : v_η ∈ capAdmissibleSet mu K B₄ := by
    rw [capAdmissibleSet_def]
    exact subset_closure (by
      rw [capSmoothSet_def]
      exact ⟨φ_η, rfl, ball x₀ (7 * r / 4), isOpen_ball,
        hKr.trans (closedBall_subset_ball (by linarith)),
        fun x hx ↦ (hη_eq1 (ball_subset_closedBall hx)).ge⟩)
  have hvar := hw_var v_η hv_η_mem
  have hcoeff := memLp_energyIntegrand_of_elliptic (B := B₄) hell ha
  rw [show ((v_η - w : W1p0 mu B₄ 2) : W1p mu B₄ 2) = (v_η : W1p mu B₄ 2) - (w : W1p mu B₄ 2)
      from rfl, energyFormH1_sub_right_capacitary_potential hcoeff] at hvar
  have hE_le_η : energyFormH1 a 0 0 (w : W1p mu B₄ 2) (w : W1p mu B₄ 2) ≤
      energyFormH1 a 0 0 (w : W1p mu B₄ 2) (v_η : W1p mu B₄ 2) := by linarith
  set S_η : Set (EuclideanSpace ℝ ι) := closedBall x₀ (5 * r / 2) \ ball x₀ (7 * r / 4)
  have hη_grad_zero : ∀ x, x ∉ S_η → ∇ η x = 0 := by
    intro x hx
    by_cases hx1 : x ∈ ball x₀ (7 * r / 4)
    · have hev : η =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hx1) fun y hy ↦
          hη_eq1 (ball_subset_closedBall hy)
      rw [hev.gradient_eq]; simp
    · have hx2 : x ∉ closedBall x₀ (5 * r / 2) := fun hc ↦ hx ⟨hc, hx1⟩
      have hev : η =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds hx2) fun y hy ↦
          image_eq_zero_of_notMem_tsupport fun ht ↦ hy (hη_tsupp ht)
      rw [hev.gradient_eq]; simp
  have hSη_sub_U : S_η ⊆ (U : Set _) := fun x hx ↦
    ⟨closedBall_subset_ball (by linarith) hx.1, fun hxK ↦
      hx.2 (closedBall_subset_ball (by linarith) (hKr hxK))⟩
  have hgrad_η_bound : ∀ x, ‖∇ η x‖ ≤ 4 * c_cut / (3 * r) := by
    intro x
    have := hη_grad x
    rwa [show 5 * r / 2 - 7 * r / 4 = 3 * r / 4 by ring, div_div_eq_mul_div,
      mul_comm c_cut 4] at this
  have hE_int : energyFormH1 a 0 0 (w : W1p mu B₄ 2) (v_η : W1p mu B₄ 2) ≤
      ∫ x in U, L_upper * ‖W1p.gradient wU x‖ * ‖∇ η x‖ ∂mu := by
    rw [energyFormH1_zero_zero_eq_setIntegral]
    have hgrad_η_ae : ∀ᵐ x ∂mu.restrict B₄, W1p.gradient (v_η : W1p mu B₄ 2) x = ∇ η x := by
      have h1 := W1p.gradient_ofTestFunctionₗ (mu := mu) (Omega := B₄) (p := 2) φ_η ▸
        gradientTestFunctionLp_apply_ae (mu := mu) 2 φ_η
      filter_upwards [h1] with x hx
      exact hx
    have hrew : ∫ x in B₄,
          matrixBilinearForm (a x) (W1p.gradient (v_η : W1p mu B₄ 2) x)
            (W1p.gradient (w : W1p mu B₄ 2) x) ∂mu =
        ∫ x in U, matrixBilinearForm (a x) (∇ η x) (W1p.gradient wU x) ∂mu := by
      have h1 : ∀ᵐ x ∂mu.restrict B₄,
          matrixBilinearForm (a x) (W1p.gradient (v_η : W1p mu B₄ 2) x)
            (W1p.gradient (w : W1p mu B₄ 2) x) =
          (U : Set _).indicator (fun y ↦
            matrixBilinearForm (a y) (∇ η y) (W1p.gradient (w : W1p mu B₄ 2) y)) x := by
        filter_upwards [hgrad_η_ae] with x hx
        rw [hx]
        by_cases hxU : x ∈ (U : Set _)
        · rw [indicator_of_mem hxU]
        · rw [indicator_of_notMem hxU]
          have h0 : ∇ η x = 0 := hη_grad_zero x fun hS ↦ hxU (hSη_sub_U hS)
          rw [h0, map_zero]; simp
      rw [integral_congr_ae h1, integral_indicator U.isOpen.measurableSet,
        Measure.restrict_restrict U.isOpen.measurableSet, inter_eq_left.mpr hU_le]
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_restrictL_ae hU_le (w : W1p mu B₄ 2)] with x hx
      rw [hx]
    rw [hrew]
    have hint_L : IntegrableOn (fun x ↦ matrixBilinearForm (a x) (∇ η x) (W1p.gradient wU x))
        U mu := by
      have h1 := (integrable_energyIntegrand_jetField hcoeff (w : W1p mu B₄ 2)
        (v_η : W1p mu B₄ 2)).mono_measure (Measure.restrict_mono hU_le le_rfl)
      refine h1.congr ?_
      filter_upwards [W1p.gradient_restrictL_ae hU_le (w : W1p mu B₄ 2),
        ae_restrict_of_ae_restrict_of_subset hU_le hgrad_η_ae] with x hxw hxη
      simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply,
        Pi.zero_apply, inner_zero_left, zero_mul, add_zero, hxη]
      rw [← hxw]
    have _ : IsFiniteMeasure (mu.restrict (U : Set _)) :=
      isFiniteMeasure_restrict.mpr ((measure_mono hU_le).trans_lt measure_ball_lt_top).ne
    have hint_R : IntegrableOn (fun x ↦ L_upper * ‖W1p.gradient wU x‖ * ‖∇ η x‖) U mu := by
      have h1 : IntegrableOn (fun x ↦ ‖W1p.gradient wU x‖) U mu :=
        ((Lp.memLp (W1p.gradient wU)).norm.integrable one_le_two)
      refine (h1.const_mul (L_upper * (4 * c_cut / (3 * r)))).mono'
        (((Lp.aestronglyMeasurable (W1p.gradient wU)).norm.const_mul L_upper).mul
          hη_grad_cont.norm.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (by positivity)]
      calc L_upper * ‖W1p.gradient wU x‖ * ‖∇ η x‖
          ≤ L_upper * ‖W1p.gradient wU x‖ * (4 * c_cut / (3 * r)) := by
            gcongr; exact hgrad_η_bound x
        _ = L_upper * (4 * c_cut / (3 * r)) * ‖W1p.gradient wU x‖ := by ring
    refine integral_mono_ae hint_L hint_R ?_
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    have hup := hell_U.upper_bound hx (∇ η x) (W1p.gradient wU x)
    calc matrixBilinearForm (a x) (∇ η x) (W1p.gradient wU x)
        ≤ |matrixBilinearForm (a x) (∇ η x) (W1p.gradient wU x)| := le_abs_self _
      _ ≤ Lam * ‖∇ η x‖ * ‖W1p.gradient wU x‖ := by simpa [matrixBilinearForm_apply] using hup
      _ = Lam * ‖W1p.gradient wU x‖ * ‖∇ η x‖ := by ring
      _ ≤ L_upper * ‖W1p.gradient wU x‖ * ‖∇ η x‖ := by gcongr; exact le_max_left _ _
  have hη_sq_int : IntegrableOn (fun x ↦ ‖∇ η x‖ ^ 2) U mu := by
    refine (integrableOn_const (C := (4 * c_cut / (3 * r)) ^ 2)
        ((measure_mono hU_le).trans_lt measure_ball_lt_top).ne).mono'
      (hη_grad_cont.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgrad_η_bound x) 2
  have hη_sq_bound : ∫ x in U, ‖∇ η x‖ ^ 2 ∂mu ≤ C_eta * r ^ (n - 2) := by
    have hle := integral_mono_ae hη_sq_int
      (integrableOn_const ((measure_mono hU_le).trans_lt measure_ball_lt_top).ne)
      (Eventually.of_forall fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hgrad_η_bound x) 2)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
    refine hle.trans ?_
    have hle2 := mul_le_mul_of_nonneg_left
      ((measureReal_mono hU_le measure_ball_lt_top.ne).trans_eq hmeas_B₄)
      (by positivity : (0 : ℝ) ≤ (4 * c_cut / (3 * r)) ^ 2)
    refine hle2.trans_eq ?_
    have hrn : r ^ n = r ^ (n - 2) * r ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hrn]; dsimp only [C_eta]; field_simp [hr.ne']
  have hA : ∫ x in U, ζ x ^ 2 * ‖W1p.gradient wU x‖ ^ 2 ∂mu ≤ (C_cac * r ^ (n - 2)) * m ^ 2 := by
    refine hcacc_bound.trans_eq ?_
    dsimp only [C_cac, L_upper, v₀, n]; ring
  have hyoung := annulus_young_integral_bound hL_pos hm_nn
    (fun x ↦ norm_nonneg (W1p.gradient wU x)) (fun x ↦ norm_nonneg (∇ η x))
    (Lp.aestronglyMeasurable (W1p.gradient wU)).norm hη_grad_cont.norm.aestronglyMeasurable
    hζ_cd.continuous.aestronglyMeasurable hζ_le hζ_one_on_Sη
    (fun x hx ↦ by rw [hη_grad_zero x hx, norm_zero])
    (Lp.memLp (W1p.gradient wU)).norm.integrable_sq hη_sq_int hA hη_sq_bound
  refine hE_le_η.trans (hE_int.trans (hyoung.trans ?_))
  have hrew_tot : L_upper / 2 * (C_cac * r ^ (n - 2) + C_eta * r ^ (n - 2)) * m =
      (L_upper / 2 * (C_cac + C_eta)) * m * r ^ (n - 2) := by ring
  rw [hrew_tot]
  dsimp only [C_tot]
  nlinarith [pow_pos hr (n - 2)]

omit [DecidableEq ι] in
/-- The energy form with a constant left argument vanishes. -/
private lemma energyFormH1_const_left
    {B : Opens (EuclideanSpace ℝ ι)} [IsFiniteMeasure (mu.restrict (B : Set _))]
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (c_val : ℝ) (v : W1p mu B 2) :
    energyFormH1 a 0 0 (W1p.const c_val : W1p mu B 2) v = 0 := by
  rw [energyFormH1_zero_zero_eq_setIntegral]
  refine integral_eq_zero_of_ae ?_
  have hgrad0 : (W1p.gradient (W1p.const c_val : W1p mu B 2) :
      EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =ᵐ[mu.restrict B] 0 := by
    rw [W1p.gradient_const]
    exact Lp.coeFn_zero (EuclideanSpace ℝ ι) 2 (mu.restrict B)
  filter_upwards [hgrad0] with x hx
  rw [hx]; simp

/-- Weak maximum principle propagation on an abstract open subset `B₂ ≤ B₄`: if a weak
`a`-supersolution `w` on `B₄` satisfies `c_val ≤ w` a.e. on `B₂ \ C` for a compact `C ⊆ B₂`,
then `c_val ≤ w` a.e. on `B₂`. -/
private lemma ge_const_on_open_of_supersolution [Nonempty ι]
    {B₂ B₄ : Opens (EuclideanSpace ℝ ι)} (hB₂₄ : B₂ ≤ B₄)
    (hB₂_fin : mu (B₂ : Set _) ≠ ∞) [IsFiniteMeasure (mu.restrict (B₂ : Set _))]
    {C : Set (EuclideanSpace ℝ ι)} (hC : IsCompact C) (hCB₂ : C ⊆ (B₂ : Set _))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (B₄ : Set _) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict B₄))
    {w : W1p mu B₄ 2}
    (hsuper : ∀ v : W1p0 mu B₄ 2,
      (∀ᵐ x ∂mu.restrict B₄, 0 ≤ W1p.value v.val x) → 0 ≤ energyFormH1 a 0 0 w v.val)
    {c_val : ℝ}
    (hlow : ∀ᵐ x ∂mu.restrict B₂, x ∉ C → c_val ≤ W1p.value w x) :
    ∀ᵐ x ∂mu.restrict B₂, c_val ≤ W1p.value w x := by
  have hc_ae : (W1p.value (W1p.const c_val : W1p mu B₂ 2) : EuclideanSpace ℝ ι → ℝ) =ᵐ[
      mu.restrict (B₂ : Set _)] Function.const _ c_val := by
    rw [W1p.value_const]
    exact Lp.coeFn_const 2 (mu.restrict (B₂ : Set _)) c_val
  have hu_bd : W1p.posPart (by norm_num)
      ((W1p.const c_val : W1p mu B₂ 2) - W1p.restrictL hB₂₄ w) ∈ w1p0Submodule mu B₂ 2 := by
    refine W1p.mem_w1p0Submodule_of_isCompact (by norm_num) hC hCB₂ ?_
    have hpos_ae : ∀ᵐ x ∂mu.restrict B₂,
        W1p.value (W1p.posPart (by norm_num)
          ((W1p.const c_val : W1p mu B₂ 2) - W1p.restrictL hB₂₄ w)) x =
        max (W1p.value ((W1p.const c_val : W1p mu B₂ 2) - W1p.restrictL hB₂₄ w) x) 0 := by
      rw [W1p.value_posPart]
      exact Lp.coeFn_posPart _
    filter_upwards [hpos_ae,
      W1p.value_sub_ae (W1p.const c_val : W1p mu B₂ 2) (W1p.restrictL hB₂₄ w),
      hc_ae, W1p.value_restrictL_ae hB₂₄ w, hlow] with x hp hsub hc hrw hlowx hxC
    rw [hp, hsub, Pi.sub_apply, hc, Function.const_apply, hrw]
    exact max_eq_right (sub_nonpos.mpr (hlowx hxC))
  have hell_B₂ : UniformlyEllipticOn (B₂ : Set _) a lam Lam := hell.mono_set hB₂₄
  have ha_B₂ : AEStronglyMeasurable a (mu.restrict B₂) :=
    ha.mono_measure (Measure.restrict_mono hB₂₄ le_rfl)
  have hcoeff_B₂ := memLp_energyIntegrand_of_elliptic (B := B₂) hell_B₂ ha_B₂
  obtain ⟨c_coerc, hc_coerc, hcoerc⟩ :=
    exists_poincare_coercive_constant (mu := mu) (Omega := B₂) hB₂_fin hell.pos
  have hle_ae : ∀ᵐ x ∂mu.restrict B₂,
      W1p.value (W1p.const c_val : W1p mu B₂ 2) x ≤ W1p.value (W1p.restrictL hB₂₄ w) x := by
    refine value_le_of_energyFormH1_le hcoeff_B₂ hu_bd hc_coerc
      (fun v ↦ hcoerc (gamma := 0) hell_B₂ ha_B₂ aestronglyMeasurable_const
        (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) v) (fun v hv ↦ ?_)
    rw [energyFormH1_const_left, energyFormH1_restrictL a 0 0 hB₂₄ w v]
    have hv_ext_nn : ∀ᵐ x ∂mu.restrict B₄,
        0 ≤ W1p.value (W1p0.extendByZeroL hB₂₄ v : W1p mu B₄ 2) x := by
      rw [W1p0.value_extendByZeroL hB₂₄ v]
      have h2 := coeFn_extendByZeroLpₗᵢ ℝ B₂.isOpen.measurableSet.nullMeasurableSet hB₂₄
        (W1p.value (v : W1p mu B₂ 2))
      have h3 := (ae_restrict_iff' B₂.isOpen.measurableSet).mp hv
      filter_upwards [h2, ae_restrict_of_ae (s := (B₄ : Set _)) h3] with x hx1 hx2
      rw [hx1]
      by_cases hxB : x ∈ (B₂ : Set _)
      · rw [indicator_of_mem hxB]; exact hx2 hxB
      · rw [indicator_of_notMem hxB]
    exact hsuper (W1p0.extendByZeroL hB₂₄ v) hv_ext_nn
  filter_upwards [hle_ae, hc_ae, W1p.value_restrictL_ae hB₂₄ w] with x hle hc hrw
  rw [hc, Function.const_apply, hrw] at hle
  exact hle

/-- Weak maximum principle propagation: if a weak `a`-supersolution `w` on `ball x₀ (4*r)`
satisfies `c_val ≤ w` a.e. on the annulus `closedBall x₀ (3*r) \ ball x₀ (5*r/4)`, then
`c_val ≤ w` a.e. on `ball x₀ (2*r)`. -/
private lemma capPotential_ge_const_on_ball_two [Nonempty ι]
    {x₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (ball x₀ (4 * r)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict (ball x₀ (4 * r))))
    {w : W1p mu ⟨ball x₀ (4 * r), isOpen_ball⟩ 2}
    (hsuper : ∀ v : W1p0 mu ⟨ball x₀ (4 * r), isOpen_ball⟩ 2,
      (∀ᵐ x ∂mu.restrict (ball x₀ (4 * r)), 0 ≤ W1p.value v.val x) →
        0 ≤ energyFormH1 a 0 0 w v.val)
    {c_val : ℝ}
    (hlow : ∀ᵐ x ∂mu.restrict (closedBall x₀ (3 * r) \ ball x₀ (5 * r / 4)),
      c_val ≤ W1p.value w x) :
    ∀ᵐ x ∂mu.restrict (ball x₀ (2 * r)), c_val ≤ W1p.value w x := by
  let B₂ : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ (2 * r), isOpen_ball⟩
  let B₄ : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ (4 * r), isOpen_ball⟩
  have hB₂₄ : B₂ ≤ B₄ := ball_subset_ball (by linarith)
  have _ : IsFiniteMeasure (mu.restrict (B₂ : Set _)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hAr_meas : MeasurableSet (closedBall x₀ (3 * r) \ ball x₀ (5 * r / 4)) :=
    isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
  refine ge_const_on_open_of_supersolution hB₂₄ measure_ball_lt_top.ne
    (isCompact_closedBall x₀ (3 * r / 2)) (closedBall_subset_ball (by linarith))
    hell ha hsuper ?_
  have hlow_ae := (ae_restrict_iff' hAr_meas).mp hlow
  filter_upwards [ae_restrict_of_ae (s := (B₂ : Set _)) hlow_ae,
    ae_restrict_mem B₂.isOpen.measurableSet] with x hlowx hxB₂ hxC
  exact hlowx ⟨closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hxB₂),
    fun hb ↦ hxC (ball_subset_closedBall (ball_subset_ball (by linarith) hb))⟩

/-- **Annulus Harnack + Caccioppoli lower bound** for the `a`-capacitary potential in dimension
`n ≥ 3`: there is `c_low > 0` depending only on `ι, mu, lam, Lam` such that for any compact
`K ⊆ closedBall x₀ r` inside `B₄ = ball x₀ (4 * r)` (`r > 0`),
`c_low · cap₂(K, B₄) / r^{n-2} ≤ w` a.e. on `ball x₀ (2 * r)`. -/
theorem exists_mul_cap_div_le_capPotential_ae [Nonempty ι] (hcard : 3 ≤ Fintype.card ι)
    (lam Lam : ℝ) (hlam : 0 < lam) :
    ∃ c_low : ℝ, 0 < c_low ∧
      ∀ {x₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
        {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKr : K ⊆ closedBall x₀ r)
        {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        (hell : UniformlyEllipticOn (ball x₀ (4 * r)) a lam Lam)
        (ha : AEStronglyMeasurable a (mu.restrict (ball x₀ (4 * r))))
        (hsym : ∀ x ∈ ball x₀ (4 * r), (a x).IsSymm),
        let B₄ : Opens (EuclideanSpace ℝ ι) := ⟨ball x₀ (4 * r), isOpen_ball⟩
        have hKB₄ : K ⊆ (B₄ : Set _) :=
          hKr.trans (closedBall_subset_ball (by linarith))
        ∀ᵐ x ∂mu.restrict (ball x₀ (2 * r)),
          c_low * (dirichletCapacity mu K B₄).toReal / r ^ (Fintype.card ι - 2) ≤
            W1p.value (capPotential (mu := mu) (B := B₄)
              measure_ball_lt_top.ne hK hKB₄ hell ha hsym : W1p mu B₄ 2) x := by
  obtain ⟨C_H, _, hHarnack⟩ :=
    exists_ae_ae_value_le_mul_value (mu := mu) (lam := lam) (Lam := Lam)
  obtain ⟨c_cut, _, hcutoff⟩ :=
    exists_forall_contDiff_cutoff_closedBall (E := EuclideanSpace ℝ ι)
  obtain ⟨s, hsA, hscov, hschain⟩ := exists_unitAnnulus_harnack_cover (ι := ι) hcard
  set n : ℕ := Fintype.card ι
  set K_H : ℝ := (max C_H 1) ^ (s.card + 1)
  have hKH_pos : 0 < K_H := pow_pos (zero_lt_one.trans_le (le_max_right _ _)) _
  set v₀ : ℝ := mu.real (ball (0 : EuclideanSpace ℝ ι) 1)
  have hv₀_pos : 0 < v₀ :=
    ENNReal.toReal_pos (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne
  set L_upper : ℝ := max Lam lam
  have hL_pos : 0 < L_upper := lt_of_lt_of_le hlam (le_max_right _ _)
  set C_cac : ℝ := (2 * L_upper / lam) ^ 2 * (24 * c_cut) ^ 2 * K_H ^ 2 * (4 ^ n * v₀)
  set C_eta : ℝ := (4 * c_cut / 3) ^ 2 * (4 ^ n * v₀)
  set C_tot : ℝ := L_upper / 2 * (C_cac + C_eta) + 1
  have hC_tot_pos : 0 < C_tot := by positivity
  set c_low : ℝ := lam / (C_tot * K_H)
  refine ⟨c_low, by positivity, ?_⟩
  intro x₀ r hr K hK hKr a hell ha hsym B₄ hKB₄
  obtain ⟨hm_nn, hm_low, hm_up⟩ := capPotential_annulus_harnack_bounds hcard hHarnack
    hsA hscov hschain hr hK hKr hell ha hsym
  have hE_bound := capPotential_energy_le_mul_annulus_avg hcard hlam hKH_pos hcutoff
    hr hK hKr hell ha
    (capPotential_nonneg_ae measure_ball_lt_top.ne hK hKB₄ hell ha hsym)
    (capPotential_isHarmonic_sdiff measure_ball_lt_top.ne hK hKB₄ hell ha hsym)
    (fun _ hv ↦ capPotential_variational_ineq measure_ball_lt_top.ne hK hKB₄ hell ha hsym hv)
    hm_nn hm_up
  have hlam_cap :=
    (capPotential_energy_comparable_dirichletCapacity measure_ball_lt_top.ne hK hKB₄
      hell ha hsym).1
  have hcap_le_m : c_low * (dirichletCapacity mu K B₄).toReal / r ^ (n - 2) ≤
      (⨍ y in closedBall x₀ (3 * r) \ ball x₀ (5 * r / 4),
        W1p.value (capPotential (mu := mu) (B := B₄) measure_ball_lt_top.ne hK hKB₄
          hell ha hsym : W1p mu B₄ 2) y ∂mu) / K_H := by
    change energyFormH1 a 0 0 _ _ ≤ C_tot * _ * r ^ (n - 2) at hE_bound
    have h1 := hlam_cap.trans hE_bound
    dsimp only [c_low]
    rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) hKH_pos]
    nlinarith
  have hball_low := capPotential_ge_const_on_ball_two hr hell ha
    (capPotential_isSupersolution measure_ball_lt_top.ne hK hKB₄ hell ha hsym) hm_low
  filter_upwards [hball_low] with x hx
  exact hcap_le_m.trans hx

end LowerBounds

/-! ### 3. Ball Capacity Doubling -/

section CapacityDoubling

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
  {mu : Measure E} [mu.IsAddHaarMeasure]

/-- **Ball capacity doubling**: there exists `C_dbl > 0` depending only on `E` and `mu` such that
for any `x₀ : E`, `r > 0`, and `S ⊆ closedBall x₀ r`,
`dirichletCapacity mu S (ball x₀ (2 * r)) ≤ C_dbl * dirichletCapacity mu S (ball x₀ (4 * r))`. -/
theorem exists_dirichletCapacity_ball_two_le_mul_four :
    ∃ C_dbl : ℝ, 0 < C_dbl ∧
      ∀ (x₀ : E) {r : ℝ}, 0 < r → ∀ {S : Set E}, S ⊆ closedBall x₀ r →
        dirichletCapacity mu S ⟨ball x₀ (2 * r), isOpen_ball⟩ ≤
          ENNReal.ofReal C_dbl * dirichletCapacity mu S ⟨ball x₀ (4 * r), isOpen_ball⟩ := by
  obtain ⟨c_cut, hc_cut_nn, hcutoff⟩ := exists_forall_contDiff_cutoff_closedBall (E := E)
  set C_dbl : ℝ := 2 + 128 * c_cut ^ 2
  have hCdbl_pos : 0 < C_dbl := by positivity
  refine ⟨C_dbl, hCdbl_pos, fun x₀ r hr S hSr ↦ ?_⟩
  obtain ⟨η, hη_cd, hη_rng, hη_eq1, hη_tsupp, hη_grad, _⟩ :=
    hcutoff x₀ (r := r) (R := 3 * r / 2) hr.le (by linarith)
  have hη_grad_bd : ∀ x, ‖∇ η x‖ ≤ 2 * c_cut / r := fun x ↦ by
    have := hη_grad x
    rwa [show 3 * r / 2 - r = r / 2 by ring, div_div_eq_mul_div, mul_comm c_cut 2] at this
  have hC0 : ENNReal.ofReal C_dbl ≠ 0 := (ENNReal.ofReal_pos.mpr hCdbl_pos).ne'
  have hCT : ENNReal.ofReal C_dbl ≠ ∞ := ENNReal.ofReal_ne_top
  suffices h : dirichletCapacity mu S ⟨ball x₀ (2 * r), isOpen_ball⟩ / ENNReal.ofReal C_dbl ≤
      dirichletCapacity mu S ⟨ball x₀ (4 * r), isOpen_ball⟩ by
    calc dirichletCapacity mu S ⟨ball x₀ (2 * r), isOpen_ball⟩
        = ENNReal.ofReal C_dbl *
            (dirichletCapacity mu S ⟨ball x₀ (2 * r), isOpen_ball⟩ / ENNReal.ofReal C_dbl) :=
          (ENNReal.mul_div_cancel hC0 hCT).symm
      _ ≤ ENNReal.ofReal C_dbl *
            dirichletCapacity mu S ⟨ball x₀ (4 * r), isOpen_ball⟩ := by
          gcongr
  conv_rhs => rw [dirichletCapacity_def]
  refine le_sInf ?_
  rintro _ ⟨φ, hφS, rfl⟩
  rw [ENNReal.div_le_iff_le_mul (Or.inl hC0) (Or.inl hCT), mul_comm _ (ENNReal.ofReal C_dbl)]
  let ψ_fun : E → ℝ := fun x ↦ η x * (φ : E → ℝ) x
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ_fun := hη_cd.mul φ.contDiff
  have hψ_tsupp : tsupport ψ_fun ⊆ ball x₀ (2 * r) := by
    have hsub : Function.support ψ_fun ⊆ closedBall x₀ (3 * r / 2) := fun x hx ↦
      hη_tsupp (subset_tsupport η fun h0 ↦ hx (by simp [ψ_fun, h0]))
    exact (closure_mono hsub).trans
      (isClosed_closedBall.closure_subset.trans (closedBall_subset_ball (by linarith)))
  have hψ_cpt : HasCompactSupport ψ_fun :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (3 * r / 2))
      (fun x hx ↦ hη_tsupp (subset_tsupport η fun h0 ↦ hx (by simp [ψ_fun, h0])))
  let ψ : 𝓓((⟨ball x₀ (2 * r), isOpen_ball⟩ : Opens E), ℝ) :=
    ⟨ψ_fun, hψ_cd, hψ_cpt, hψ_tsupp⟩
  have hψS : ∀ x ∈ S, 1 ≤ (ψ : E → ℝ) x := fun x hx ↦ by
    change 1 ≤ η x * (φ : E → ℝ) x
    rw [hη_eq1 (hSr hx), Pi.one_apply, one_mul]
    exact hφS x hx
  refine (dirichletCapacity_le_of_testFunction ψ hψS).trans ?_
  have hpoin := TauCeti.eLpNorm_le_mul_measure_rpow_mul_eLpNorm_fderiv_of_lt (μ := mu)
    (u := (φ : E → ℝ)) (Ω := ball x₀ (4 * r)) (p := 2) (q := 2) (δ := 0)
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport φ.tsupport_subset
    (by norm_num) le_rfl (by simp) (inv_pos.mpr (Nat.cast_pos.mpr finrank_pos))
  set n : ℕ := finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr finrank_pos
  set v₀ : ℝ := mu.real (ball (0 : E) 1)
  have hv₀_pos : 0 < v₀ :=
    ENNReal.toReal_pos (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne
  have hconst_simp : ENNReal.ofReal ((n : ℝ)⁻¹ * v₀ ^ (-(n : ℝ)⁻¹) *
      ((1 - 0) / ((n : ℝ)⁻¹ - 0)) ^ (1 - (0 : ℝ))) *
      mu (ball x₀ (4 * r)) ^ ((n : ℝ)⁻¹ - 0) = ENNReal.ofReal (4 * r) := by
    have hmeas : mu (ball x₀ (4 * r)) = ENNReal.ofReal ((4 * r) ^ n * v₀) := by
      rw [Measure.addHaar_ball_of_pos mu x₀ (by positivity),
        ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
    rw [hmeas]
    simp only [sub_zero, Real.rpow_one, one_div, inv_inv]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow (by positivity) hv₀_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    have hv₀_cancel : v₀ ^ (-(n : ℝ)⁻¹) * v₀ ^ ((n : ℝ)⁻¹) = 1 := by
      rw [← Real.rpow_add hv₀_pos, neg_add_cancel, Real.rpow_zero]
    calc (n : ℝ)⁻¹ * v₀ ^ (-(n : ℝ)⁻¹) * n * (4 * r * v₀ ^ (n : ℝ)⁻¹)
        = ((n : ℝ)⁻¹ * n) * (v₀ ^ (-(n : ℝ)⁻¹) * v₀ ^ (n : ℝ)⁻¹) * (4 * r) := by ring
      _ = 1 * 1 * (4 * r) := by rw [inv_mul_cancel₀ hn_pos.ne', hv₀_cancel]
      _ = 4 * r := by ring
  rw [hconst_simp] at hpoin
  have hL2_phi : eLpNorm (φ : E → ℝ) ((2 : ℝ≥0) : ℝ≥0∞) mu =
      (∫⁻ x in ball x₀ (4 * r), ‖(φ : E → ℝ) x‖ₑ ^ (2 : ℝ) ∂mu) ^ (2 : ℝ)⁻¹ := by
    rw [← eLpNorm_restrict_eq_of_support_subset φ.contDiff.continuous.aestronglyMeasurable
      ((subset_tsupport _).trans φ.tsupport_subset),
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.coe_ne_top
        φ.contDiff.continuous.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm]
    simp
  have hL2_df : eLpNorm (fderiv ℝ (φ : E → ℝ)) ((2 : ℝ≥0) : ℝ≥0∞) mu =
      (∫⁻ x in ball x₀ (4 * r), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ (2 : ℝ) ∂mu) ^ (2 : ℝ)⁻¹ := by
    have hcont_df : Continuous (fderiv ℝ (φ : E → ℝ)) :=
      (φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero
    rw [← eLpNorm_restrict_eq_of_support_subset hcont_df.aestronglyMeasurable
      ((support_fderiv_subset ℝ).trans φ.tsupport_subset),
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.coe_ne_top
        hcont_df.aestronglyMeasurable, eLpNorm'_eq_lintegral_eNorm]
    simp
  rw [hL2_phi, hL2_df] at hpoin
  have hpoin_sq : ∫⁻ x in ball x₀ (4 * r), ‖(φ : E → ℝ) x‖ₑ ^ 2 ∂mu ≤
      ENNReal.ofReal (16 * r ^ 2) *
        ∫⁻ x in ball x₀ (4 * r), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu := by
    have hpow := ENNReal.rpow_le_rpow hpoin (show (0 : ℝ) ≤ 2 by norm_num)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_one,
      ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity),
      show (4 * r) ^ 2 = 16 * r ^ 2 by ring] at hpow
    simpa only [ENNReal.rpow_two] using hpow
  have hpt : ∀ x, ‖fderiv ℝ (ψ : E → ℝ) x‖ₑ ^ 2 ≤
      ENNReal.ofReal 2 * ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 +
        ENNReal.ofReal (8 * c_cut ^ 2 / r ^ 2) * ‖(φ : E → ℝ) x‖ₑ ^ 2 := by
    intro x
    have hle_real : ‖fderiv ℝ (ψ : E → ℝ) x‖ ^ 2 ≤
        2 * ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2 + (8 * c_cut ^ 2 / r ^ 2) * ‖(φ : E → ℝ) x‖ ^ 2 := by
      have hd1 := (hη_cd.differentiable (by simp)) x
      have hd2 := (φ.contDiff.differentiable (by simp)) x
      have hfd : fderiv ℝ (ψ : E → ℝ) x =
          η x • fderiv ℝ (φ : E → ℝ) x + (φ : E → ℝ) x • fderiv ℝ η x := by
        have hmul := hd1.hasFDerivAt.mul hd2.hasFDerivAt
        change HasFDerivAt (ψ : E → ℝ) _ x at hmul
        exact hmul.fderiv
      have hη01 : 0 ≤ η x ∧ η x ≤ 1 := hη_rng ⟨x, rfl⟩
      have hfd_η : ‖fderiv ℝ η x‖ ≤ 2 * c_cut / r := by
        have hgn : ‖∇ η x‖ = ‖fderiv ℝ η x‖ := by
          rw [_root_.gradient, LinearIsometryEquiv.norm_map]
        rw [← hgn]; exact hη_grad_bd x
      have htri : ‖fderiv ℝ (ψ : E → ℝ) x‖ ≤
          ‖fderiv ℝ (φ : E → ℝ) x‖ + (2 * c_cut / r) * ‖(φ : E → ℝ) x‖ := by
        rw [hfd]
        calc ‖η x • fderiv ℝ (φ : E → ℝ) x + (φ : E → ℝ) x • fderiv ℝ η x‖
            ≤ ‖η x • fderiv ℝ (φ : E → ℝ) x‖ + ‖(φ : E → ℝ) x • fderiv ℝ η x‖ :=
              norm_add_le _ _
          _ = ‖η x‖ * ‖fderiv ℝ (φ : E → ℝ) x‖ + ‖(φ : E → ℝ) x‖ * ‖fderiv ℝ η x‖ := by
              rw [norm_smul, norm_smul]
          _ ≤ 1 * ‖fderiv ℝ (φ : E → ℝ) x‖ + ‖(φ : E → ℝ) x‖ * (2 * c_cut / r) := by
              gcongr
              rw [Real.norm_of_nonneg hη01.1]; exact hη01.2
          _ = ‖fderiv ℝ (φ : E → ℝ) x‖ + (2 * c_cut / r) * ‖(φ : E → ℝ) x‖ := by ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hab : (‖fderiv ℝ (φ : E → ℝ) x‖ + (2 * c_cut / r) * ‖(φ : E → ℝ) x‖) ^ 2 ≤
          2 * ‖fderiv ℝ (φ : E → ℝ) x‖ ^ 2 +
            2 * ((2 * c_cut / r) * ‖(φ : E → ℝ) x‖) ^ 2 := by
        nlinarith [sq_nonneg (‖fderiv ℝ (φ : E → ℝ) x‖ - (2 * c_cut / r) * ‖(φ : E → ℝ) x‖)]
      refine hsq.trans (hab.trans_eq ?_)
      ring
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
      ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 8 * c_cut ^ 2 / r ^ 2 by positivity)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hle_real
  have hmono_ball : ∫⁻ x in ball x₀ (2 * r), ‖fderiv ℝ (ψ : E → ℝ) x‖ₑ ^ 2 ∂mu ≤
      ∫⁻ x in ball x₀ (4 * r), ‖fderiv ℝ (ψ : E → ℝ) x‖ₑ ^ 2 ∂mu :=
    lintegral_mono_set (ball_subset_ball (by linarith))
  refine hmono_ball.trans ?_
  calc ∫⁻ x in ball x₀ (4 * r), ‖fderiv ℝ (ψ : E → ℝ) x‖ₑ ^ 2 ∂mu
      ≤ ∫⁻ x in ball x₀ (4 * r),
          (ENNReal.ofReal 2 * ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 +
            ENNReal.ofReal (8 * c_cut ^ 2 / r ^ 2) * ‖(φ : E → ℝ) x‖ₑ ^ 2) ∂mu :=
        lintegral_mono hpt
    _ = ENNReal.ofReal 2 * ∫⁻ x in ball x₀ (4 * r), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu +
          ENNReal.ofReal (8 * c_cut ^ 2 / r ^ 2) *
            ∫⁻ x in ball x₀ (4 * r), ‖(φ : E → ℝ) x‖ₑ ^ 2 ∂mu := by
        rw [lintegral_add_left, lintegral_const_mul, lintegral_const_mul]
        · exact φ.contDiff.continuous.eNorm.measurable.pow_const 2
        · exact ((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).eNorm.measurable
            |>.pow_const 2
        · exact ((((φ.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).eNorm.measurable
            |>.pow_const 2)).const_mul _
    _ ≤ ENNReal.ofReal 2 * ∫⁻ x in ball x₀ (4 * r), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu +
          ENNReal.ofReal (8 * c_cut ^ 2 / r ^ 2) *
            (ENNReal.ofReal (16 * r ^ 2) *
              ∫⁻ x in ball x₀ (4 * r), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu) := by
        gcongr
    _ = ENNReal.ofReal C_dbl *
          ∫⁻ x in ball x₀ (4 * r), ‖fderiv ℝ (φ : E → ℝ) x‖ₑ ^ 2 ∂mu := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← add_mul,
          ← ENNReal.ofReal_add (by norm_num) (by positivity)]
        congr 2
        dsimp only [C_dbl]
        field_simp [hr.ne']
        ring

end CapacityDoubling

end TauCeti.PDE

end
