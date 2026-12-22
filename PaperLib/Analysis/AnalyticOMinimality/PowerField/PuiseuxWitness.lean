/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.Puiseux
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniform-Denominator Semialgebraic Puiseux Witness Selection

Extracts finite Puiseux witness selection for 1-variable semialgebraic sets over Puiseux
parameters with an explicit uniform multiplicative ramification bound `K > 0` depending only on the
semialgebraic set `S` (and independent of the parameter curve `g`).

## Main declarations

* `Real.exists_uniform_puiseux_witness_of_semialgebraic`: uniform-denominator semialgebraic witness
  selection over `IsPuiseuxWith p` parameters.
* `Real.exists_puiseux_witness_of_semialgebraic`: existential-denominator wrapper over
  `IsPuiseuxAtZero` parameters.
-/

@[expose] public section

open Filter Topology

namespace Real

private lemma sign_eq_of_no_root_Icc {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a ≤ b) (hno : ∀ u ∈ Set.Icc a b, f u ≠ 0) :
    SignType.sign (f a) = SignType.sign (f b) := by
  have ha_ne : f a ≠ 0 := hno a (Set.left_mem_Icc.mpr hab)
  have hb_ne : f b ≠ 0 := hno b (Set.right_mem_Icc.mpr hab)
  rcases lt_or_gt_of_ne ha_ne with ha | ha <;> rcases lt_or_gt_of_ne hb_ne with hb | hb
  · rw [sign_eq_neg_one_iff.mpr ha, sign_eq_neg_one_iff.mpr hb]
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hab hf.continuousOn ⟨ha.le, hb.le⟩
    exact absurd hfc (hno c hc)
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hab hf.continuousOn ⟨hb.le, ha.le⟩
    exact absurd hfc (hno c hc)
  · rw [sign_eq_one_iff.mpr ha, sign_eq_one_iff.mpr hb]

private lemma sign_eq_of_no_root_uIcc {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hno : ∀ u ∈ Set.uIcc a b, f u ≠ 0) :
    SignType.sign (f a) = SignType.sign (f b) := by
  rcases le_total a b with hab | hba
  · refine sign_eq_of_no_root_Icc hf hab fun u hu ↦ hno u ?_
    rwa [Set.uIcc_of_le hab]
  · refine (sign_eq_of_no_root_Icc hf hba fun u hu ↦ hno u ?_).symm
    rwa [Set.uIcc_of_ge hba]

private lemma exists_sample_same_signs {N K : ℕ} {f : Fin N → ℝ → ℝ}
    (hf : ∀ j, Continuous (f j)) (R : Fin K → ℝ)
    (hroots : ∀ j : Fin N, (∀ u, f j u = 0) ∨ ∀ u, f j u = 0 → ∃ l : Fin K, u = R l)
    (u : ℝ) :
    ∃ v : ℝ,
      (v = 0 ∨ (∃ l, v = R l) ∨ (∃ l, v = R l - 1) ∨ (∃ l, v = R l + 1) ∨
        (∃ l₁ l₂, v = (R l₁ + R l₂) / 2)) ∧
      ∀ j : Fin N, SignType.sign (f j v) = SignType.sign (f j u) := by
  classical
  have hsame : ∀ v : ℝ, (∀ l : Fin K, R l ∉ Set.uIcc v u) →
      ∀ j : Fin N, SignType.sign (f j v) = SignType.sign (f j u) := by
    intro v hno j
    rcases hroots j with h0 | hroot
    · rw [h0 v, h0 u]
    · refine sign_eq_of_no_root_uIcc (hf j) fun x hx hfx ↦ ?_
      obtain ⟨l, rfl⟩ := hroot x hfx
      exact hno l hx
  let S : Finset ℝ := Finset.univ.image R
  by_cases huS : u ∈ S
  · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp huS
    exact ⟨R l, Or.inr (Or.inl ⟨l, rfl⟩), fun _ ↦ rfl⟩
  · by_cases hS : S.Nonempty
    · by_cases hall_gt : ∀ r ∈ S, u < r
      · let rmin := S.min' hS
        have hrmin_mem : rmin ∈ S := Finset.min'_mem S hS
        obtain ⟨l, -, hl⟩ := Finset.mem_image.mp hrmin_mem
        refine ⟨rmin - 1, Or.inr (Or.inr (Or.inl ⟨l, by rw [hl]⟩)),
          hsame (rmin - 1) fun l' hl' ↦ ?_⟩
        have hle_max : R l' ≤ max (rmin - 1) u := hl'.2
        have hmin_le : rmin ≤ R l' :=
          Finset.min'_le S (R l') (Finset.mem_image_of_mem R (Finset.mem_univ l'))
        have hu_lt : u < rmin := hall_gt rmin hrmin_mem
        have : max (rmin - 1) u < rmin := max_lt (by linarith) hu_lt
        linarith
      · by_cases hall_lt : ∀ r ∈ S, r < u
        · let rmax := S.max' hS
          have hrmax_mem : rmax ∈ S := Finset.max'_mem S hS
          obtain ⟨l, -, hl⟩ := Finset.mem_image.mp hrmax_mem
          refine ⟨rmax + 1, Or.inr (Or.inr (Or.inr (Or.inl ⟨l, by rw [hl]⟩))),
            hsame (rmax + 1) fun l' hl' ↦ ?_⟩
          have hmin_le : min (rmax + 1) u ≤ R l' := hl'.1
          have hle_max : R l' ≤ rmax :=
            Finset.le_max' S (R l') (Finset.mem_image_of_mem R (Finset.mem_univ l'))
          have hlt_u : rmax < u := hall_lt rmax hrmax_mem
          have : rmax < min (rmax + 1) u := lt_min (by linarith) hlt_u
          linarith
        · push Not at hall_gt hall_lt
          let Slt : Finset ℝ := S.filter (· < u)
          let Sgt : Finset ℝ := S.filter (u < ·)
          have hSlt_ne : Slt.Nonempty := by
            obtain ⟨r, hrS, hru⟩ := hall_gt
            refine ⟨r, Finset.mem_filter.mpr ⟨hrS, lt_of_le_of_ne hru ?_⟩⟩
            exact fun h ↦ huS (h ▸ hrS)
          have hSgt_ne : Sgt.Nonempty := by
            obtain ⟨r, hrS, hur⟩ := hall_lt
            refine ⟨r, Finset.mem_filter.mpr ⟨hrS, lt_of_le_of_ne hur ?_⟩⟩
            exact fun h ↦ huS (h.symm ▸ hrS)
          let r₁ := Slt.max' hSlt_ne
          let r₂ := Sgt.min' hSgt_ne
          have hr₁_mem : r₁ ∈ Slt := Finset.max'_mem Slt hSlt_ne
          have hr₂_mem : r₂ ∈ Sgt := Finset.min'_mem Sgt hSgt_ne
          obtain ⟨l₁, -, hl₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr₁_mem).1
          obtain ⟨l₂, -, hl₂⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr₂_mem).1
          have hr₁_lt : r₁ < u := (Finset.mem_filter.mp hr₁_mem).2
          have hu_lt : u < r₂ := (Finset.mem_filter.mp hr₂_mem).2
          let v : ℝ := (r₁ + r₂) / 2
          refine ⟨v, Or.inr (Or.inr (Or.inr (Or.inr ⟨l₁, l₂, ?_⟩))),
            hsame v fun l' hl' ↦ ?_⟩
          · simp only [v, hl₁, hl₂]
          have hl'S : R l' ∈ S := Finset.mem_image_of_mem R (Finset.mem_univ l')
          have hne : R l' ≠ u := fun h ↦ huS (h ▸ hl'S)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : R l' ≤ r₁ :=
              Finset.le_max' Slt _ (Finset.mem_filter.mpr ⟨hl'S, hlt⟩)
            have hlt_min : r₁ < min v u := lt_min (by dsimp only [v]; linarith) hr₁_lt
            linarith [hl'.1]
          · have hle : r₂ ≤ R l' :=
              Finset.min'_le Sgt _ (Finset.mem_filter.mpr ⟨hl'S, hgt⟩)
            have hmax_lt : max v u < r₂ := max_lt (by dsimp only [v]; linarith) hu_lt
            linarith [hl'.2]
    · refine ⟨0, Or.inl rfl, hsame 0 fun l _ ↦ ?_⟩
      exact hS ⟨R l, Finset.mem_image_of_mem R (Finset.mem_univ l)⟩

private lemma mvPoly_eval_sum_elim {m : ℕ} (p : MvPolynomial (Fin m ⊕ Unit) ℝ)
    (a : Fin m → ℝ) (u : ℝ) :
    let D : ℕ := p.support.sup fun f ↦ f (Sum.inr ())
    MvPolynomial.eval (Sum.elim a (fun _ ↦ u)) p =
      ∑ k : Fin (D + 1),
        (∑ f ∈ p.support.filter (fun f ↦ f (Sum.inr ()) = (k : ℕ)),
          p.coeff f * ∏ i : Fin m, a i ^ (f (Sum.inl i))) * u ^ (k : ℕ) := by
  classical
  intro D
  rw [MvPolynomial.eval_eq']
  have hpart : p.support = Finset.univ.biUnion
      (fun k : Fin (D + 1) ↦ p.support.filter fun f ↦ f (Sum.inr ()) = (k : ℕ)) := by
    ext f
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun hf ↦ ?_, fun ⟨_, hf, _⟩ ↦ hf⟩
    have hle : f (Sum.inr ()) ≤ D := Finset.le_sup (f := fun f ↦ f (Sum.inr ())) hf
    exact ⟨⟨f (Sum.inr ()), Nat.lt_succ_of_le hle⟩, hf, rfl⟩
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hfk : f (Sum.inr ()) = (k : ℕ) := (Finset.mem_filter.mp hf).2
    have hprod : ∏ i : Fin m ⊕ Unit, (Sum.elim a (fun _ ↦ u) i) ^ f i =
        (∏ i : Fin m, a i ^ f (Sum.inl i)) * u ^ (k : ℕ) := by
      rw [Fintype.prod_sum_type]; simp [hfk]
    rw [hprod, mul_assoc]
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro f h1 h2
    exact hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))

/-- **Uniform-Denominator Semialgebraic Witness Selection over Puiseux Parameters**:
for every semialgebraic `S ⊆ ℝ^m × ℝ`, there exists `K > 0` depending only on `S` such that for
every `p > 0` and `IsPuiseuxWith p` curves `g₁, ..., g_m` eventually admitting a witness in `S`,
there exists an `IsPuiseuxWith (p * K)` witness `y` at `0⁺`. -/
theorem exists_uniform_puiseux_witness_of_semialgebraic {m : ℕ}
    {S : Set ((Fin m ⊕ Unit) → ℝ)} (hS : TauCeti.IsSemialgebraic S) :
    ∃ K : ℕ, 0 < K ∧ ∀ (p : ℕ), 0 < p → ∀ {g : Fin m → ℝ → ℝ},
      (∀ i, IsPuiseuxWith p (g i)) →
      (∀ᶠ t : ℝ in 𝓝[>] 0, ∃ y : ℝ, Sum.elim (fun i ↦ g i t) (fun _ ↦ y) ∈ S) →
      ∃ y : ℝ → ℝ, IsPuiseuxWith (p * K) y ∧
        ∀ᶠ t : ℝ in 𝓝[>] 0, Sum.elim (fun i ↦ g i t) (fun _ ↦ y t) ∈ S := by
  classical
  obtain ⟨N, P, Φ, rfl⟩ := hS.exists_eq_setOf_sign_eval
  let D : Fin N → ℕ := fun j ↦ (P j).support.sup fun f ↦ f (Sum.inr ())
  let Dmax : ℕ := Finset.univ.sup D
  let K : ℕ := puiseuxRootFactor Dmax
  refine ⟨K, puiseuxRootFactor_pos Dmax, ?_⟩
  intro p hp g hg hex
  have hpK : 0 < p * K := Nat.mul_pos hp (puiseuxRootFactor_pos Dmax)
  let c : ∀ j : Fin N, Fin (D j + 1) → ℝ → ℝ := fun j k t ↦
    ∑ f ∈ (P j).support.filter (fun f ↦ f (Sum.inr ()) = (k : ℕ)),
      (P j).coeff f * ∏ i : Fin m, (g i t) ^ (f (Sum.inl i))
  have hc_puis : ∀ j k, IsPuiseuxWith p (c j k) := fun j k ↦
    IsPuiseuxWith.sum hp _ fun f _ ↦
      (isPuiseuxWith_const hp _).mul
        (IsPuiseuxWith.prod hp Finset.univ fun i _ ↦ (hg i).pow _)
  have hP_eval : ∀ j t u,
      MvPolynomial.eval (Sum.elim (fun i ↦ g i t) (fun _ ↦ u)) (P j) =
        ∑ k : Fin (D j + 1), c j k t * u ^ (k : ℕ) := fun j t u ↦
    mvPoly_eval_sum_elim (P j) (fun i ↦ g i t) u
  have hroot_each : ∀ j : Fin N, ∃ (M : ℕ) (r : Fin M → ℝ → ℝ),
      (∀ l, IsPuiseuxWith (p * K) (r l)) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0,
        (∀ u, ∑ k : Fin (D j + 1), c j k t * u ^ (k : ℕ) = 0) ∨
        ∀ u, ∑ k : Fin (D j + 1), c j k t * u ^ (k : ℕ) = 0 → ∃ l : Fin M, u = r l t := by
    intro j
    let act : Finset (Fin (D j + 1)) :=
      Finset.univ.filter fun k ↦ ¬ c j k =ᶠ[𝓝[>] 0] 0
    by_cases hact : act.Nonempty
    · let kmax : Fin (D j + 1) := act.max' hact
      have hkmax_mem : kmax ∈ act := Finset.max'_mem act hact
      have hkmax_ne : ¬ c j kmax =ᶠ[𝓝[>] 0] 0 := (Finset.mem_filter.mp hkmax_mem).2
      have habove : ∀ k : Fin (D j + 1), kmax < k → c j k =ᶠ[𝓝[>] 0] 0 := by
        intro k hgt
        by_contra hne
        have hmem : k ∈ act := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
        exact not_lt_of_ge (Finset.le_max' act k hmem) hgt
      have habove_ev :
          ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k : Fin (D j + 1), kmax < k → c j k t = 0 := by
        rw [Filter.eventually_all]
        intro k
        by_cases hgt : kmax < k
        · exact (habove k hgt).mono fun _ h _ ↦ h
        · exact Eventually.of_forall fun _ h ↦ absurd h hgt
      have htrunc : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u : ℝ,
          ∑ k : Fin (D j + 1), c j k t * u ^ (k : ℕ) =
            ∑ i : Fin ((kmax : ℕ) + 1),
              c j ⟨i, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt kmax.isLt)⟩ t * u ^ (i : ℕ) := by
        filter_upwards [habove_ev] with t ht u
        have hlhs : ∑ k : Fin (D j + 1), c j k t * u ^ (k : ℕ) =
            ∑ k ∈ Finset.range (D j + 1),
              if hk : k < D j + 1 then c j ⟨k, hk⟩ t * u ^ k else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun k _ ↦ by simp only [k.isLt, ↓reduceDIte]
        have hrhs : ∑ i : Fin ((kmax : ℕ) + 1),
              c j ⟨i, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt kmax.isLt)⟩ t * u ^ (i : ℕ) =
            ∑ k ∈ Finset.range ((kmax : ℕ) + 1),
              if hk : k < D j + 1 then c j ⟨k, hk⟩ t * u ^ k else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : (i : ℕ) < D j + 1 := lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt kmax.isLt)
          simp only [hi, ↓reduceDIte]
        rw [hlhs, hrhs]
        refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt kmax.isLt)) ?_).symm
        intro k hk hknot
        have hk1 : k < D j + 1 := Finset.mem_range.mp hk
        have hgt : kmax < ⟨k, hk1⟩ := by
          change (kmax : ℕ) < k
          have : ¬ k < (kmax : ℕ) + 1 := fun h ↦ hknot (Finset.mem_range.mpr h)
          omega
        simp only [hk1, ↓reduceDIte, ht ⟨k, hk1⟩ hgt, zero_mul]
      by_cases hd0 : (kmax : ℕ) = 0
      · refine ⟨0, Fin.elim0, fun l ↦ l.elim0, ?_⟩
        have hc0_ne : ∀ᶠ t : ℝ in 𝓝[>] 0, c j kmax t ≠ 0 := by
          rcases (hc_puis j kmax).toIsPuiseuxAtZero.eventually_sign_const with h0 | hpos | hneg
          · exact absurd h0 hkmax_ne
          · exact hpos.mono fun _ h ↦ h.ne'
          · exact hneg.mono fun _ h ↦ h.ne
        filter_upwards [htrunc, hc0_ne] with t ht hne
        right
        intro u hu
        rw [ht u] at hu
        have hsum1 : ∑ i : Fin ((kmax : ℕ) + 1),
            c j ⟨i, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt kmax.isLt)⟩ t * u ^ (i : ℕ) =
            c j kmax t := by
          rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
          · simp only [pow_zero, mul_one]
            exact congrArg (fun k ↦ c j k t) (Fin.ext hd0.symm)
          · intro i _ hi
            have hi2 := i.isLt
            exact absurd (Fin.ext (show (i : ℕ) = 0 by omega)) hi
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [hsum1] at hu
        exact absurd hu hne
      · have hd_pos : 0 < (kmax : ℕ) := Nat.pos_of_ne_zero hd0
        let c' : Fin ((kmax : ℕ) + 1) → ℝ → ℝ := fun i ↦
          c j ⟨i, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt kmax.isLt)⟩
        have hc'_puis : ∀ i, IsPuiseuxWith p (c' i) := fun i ↦ hc_puis j _
        have hc'_lead : ¬ c' (Fin.last (kmax : ℕ)) =ᶠ[𝓝[>] 0] 0 := by
          have heq : c' (Fin.last (kmax : ℕ)) = c j kmax := rfl
          rwa [heq]
        obtain ⟨M, r, hr_puis, hr_iff⟩ :=
          exists_finset_puiseux_roots_with (kmax : ℕ) hd_pos p c' hc'_puis hc'_lead
        have hkmax_le : (kmax : ℕ) ≤ Dmax :=
          (Nat.le_of_lt_succ kmax.isLt).trans (Finset.le_sup (f := D) (Finset.mem_univ j))
        have hdvdK : p * puiseuxRootFactor (kmax : ℕ) ∣ p * K :=
          mul_dvd_mul_left p (puiseuxRootFactor_dvd_of_le hkmax_le)
        refine ⟨M, r, fun l ↦ (hr_puis l).of_dvd hdvdK hpK, ?_⟩
        filter_upwards [htrunc, hr_iff] with t ht hiff
        right
        intro u hu
        rw [ht u] at hu
        exact (hiff u).mp hu
    · refine ⟨0, Fin.elim0, fun l ↦ l.elim0, ?_⟩
      have hall0 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k : Fin (D j + 1), c j k t = 0 := by
        rw [Filter.eventually_all]
        intro k
        by_contra hne
        exact hact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩⟩
      filter_upwards [hall0] with t ht
      left
      intro u
      exact Finset.sum_eq_zero fun k _ ↦ by rw [ht k, zero_mul]
  choose M r hr_puis hr_ev using hroot_each
  let RIdx := Σ j : Fin N, Fin (M j)
  let eR : RIdx ≃ Fin (Fintype.card RIdx) := Fintype.equivFin RIdx
  let R : Fin (Fintype.card RIdx) → ℝ → ℝ := fun l t ↦
    let idx := eR.symm l
    r idx.1 idx.2 t
  have hR_puis : ∀ l, IsPuiseuxWith (p * K) (R l) := fun l ↦ hr_puis (eR.symm l).1 (eR.symm l).2
  let KR := Fintype.card RIdx
  let Cand := Unit ⊕ Fin KR ⊕ Fin KR ⊕ Fin KR ⊕ (Fin KR × Fin KR)
  let candFun : Cand → ℝ → ℝ := fun idx t ↦ match idx with
    | Sum.inl () => 0
    | Sum.inr (Sum.inl l) => R l t
    | Sum.inr (Sum.inr (Sum.inl l)) => R l t - 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl l))) => R l t + 1
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (l₁, l₂)))) => (R l₁ t + R l₂ t) / 2
  have hcand_puis : ∀ idx : Cand, IsPuiseuxWith (p * K) (candFun idx) := fun idx ↦ by
    rcases idx with ⟨⟩ | l | l | l | ⟨l₁, l₂⟩
    · exact isPuiseuxWith_zero hpK
    · exact hR_puis l
    · exact (hR_puis l).sub (isPuiseuxWith_const hpK 1)
    · exact (hR_puis l).add (isPuiseuxWith_const hpK 1)
    · exact ((hR_puis l₁).add (hR_puis l₂)).div (isPuiseuxWith_const hpK 2)
  have hcand_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ idx : Cand, Φ fun j ↦
        SignType.sign (MvPolynomial.eval (Sum.elim (fun i ↦ g i t) (fun _ ↦ candFun idx t))
          (P j)) := by
    have hall_r : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j : Fin N,
        (∀ u, ∑ k : Fin (D j + 1), c j k t * u ^ (k : ℕ) = 0) ∨
        ∀ u, ∑ k : Fin (D j + 1), c j k t * u ^ (k : ℕ) = 0 →
          ∃ l : Fin (M j), u = r j l t :=
      Filter.eventually_all.mpr hr_ev
    filter_upwards [hex, hall_r] with t ⟨u, hu⟩ hrt
    have hcont : ∀ j : Fin N, Continuous (fun v : ℝ ↦
        MvPolynomial.eval (Sum.elim (fun i ↦ g i t) (fun _ ↦ v)) (P j)) := fun j ↦ by
      simp_rw [hP_eval j t]
      fun_prop
    have hroots_all : ∀ j : Fin N,
        (∀ v, MvPolynomial.eval (Sum.elim (fun i ↦ g i t) (fun _ ↦ v)) (P j) = 0) ∨
        ∀ v, MvPolynomial.eval (Sum.elim (fun i ↦ g i t) (fun _ ↦ v)) (P j) = 0 →
          ∃ l : Fin KR, v = R l t := by
      intro j
      simp_rw [hP_eval j t]
      rcases hrt j with h0 | hroot
      · exact Or.inl h0
      · right
        intro v hv
        obtain ⟨l, hl⟩ := hroot v hv
        refine ⟨eR ⟨j, l⟩, ?_⟩
        dsimp only [R]
        rw [Equiv.symm_apply_apply]
        exact hl
    obtain ⟨v, hv_case, hv_sign⟩ :=
      exists_sample_same_signs hcont (fun l ↦ R l t) hroots_all u
    have hΦv : Φ fun j ↦
        SignType.sign (MvPolynomial.eval (Sum.elim (fun i ↦ g i t) (fun _ ↦ v)) (P j)) := by
      have heq : (fun j ↦ SignType.sign (MvPolynomial.eval
          (Sum.elim (fun i ↦ g i t) (fun _ ↦ v)) (P j))) =
          (fun j ↦ SignType.sign (MvPolynomial.eval
            (Sum.elim (fun i ↦ g i t) (fun _ ↦ u)) (P j))) :=
        funext hv_sign
      rw [heq]
      exact hu
    rcases hv_case with rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l₁, l₂, rfl⟩
    · exact ⟨Sum.inl (), hΦv⟩
    · exact ⟨Sum.inr (Sum.inl l), hΦv⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl l)), hΦv⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl l))), hΦv⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr (l₁, l₂)))), hΦv⟩
  have hconst_cand : ∀ idx : Cand,
      (∀ᶠ t : ℝ in 𝓝[>] 0, Φ fun j ↦ SignType.sign
        (MvPolynomial.eval (Sum.elim (fun i ↦ g i t) (fun _ ↦ candFun idx t)) (P j))) ∨
      (∀ᶠ t : ℝ in 𝓝[>] 0, ¬ Φ fun j ↦ SignType.sign
        (MvPolynomial.eval (Sum.elim (fun i ↦ g i t) (fun _ ↦ candFun idx t)) (P j))) := by
    intro idx
    have hsign_ev : ∀ j : Fin N, ∃ s : SignType, ∀ᶠ t : ℝ in 𝓝[>] 0,
        SignType.sign (MvPolynomial.eval
          (Sum.elim (fun i ↦ g i t) (fun _ ↦ candFun idx t)) (P j)) = s := by
      intro j
      have hpuis : IsPuiseuxAtZero (fun t ↦ MvPolynomial.eval
          (Sum.elim (fun i ↦ g i t) (fun _ ↦ candFun idx t)) (P j)) := by
        simp_rw [hP_eval j]
        exact IsPuiseuxAtZero.sum Finset.univ fun k _ ↦
          (hc_puis j k).toIsPuiseuxAtZero.mul ((hcand_puis idx).toIsPuiseuxAtZero.pow (k : ℕ))
      rcases hpuis.eventually_sign_const with h0 | hpos | hneg
      · exact ⟨0, h0.mono fun t ht ↦ by simp [ht]⟩
      · exact ⟨1, hpos.mono fun t ht ↦ sign_eq_one_iff.mpr ht⟩
      · exact ⟨-1, hneg.mono fun t ht ↦ sign_eq_neg_one_iff.mpr ht⟩
    choose sv hsv using hsign_ev
    have hall_sv : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (fun j ↦ SignType.sign (MvPolynomial.eval
          (Sum.elim (fun i ↦ g i t) (fun _ ↦ candFun idx t)) (P j))) = sv := by
      filter_upwards [Filter.eventually_all.mpr hsv] with t ht
      exact funext ht
    by_cases hΦ : Φ sv
    · left; exact hall_sv.mono fun t ht ↦ by rwa [ht]
    · right; exact hall_sv.mono fun t ht ↦ by rwa [ht]
  by_contra hnone
  have hall_neg : ∀ idx : Cand, ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ Φ fun j ↦ SignType.sign
      (MvPolynomial.eval (Sum.elim (fun i ↦ g i t) (fun _ ↦ candFun idx t)) (P j)) := by
    intro idx
    refine (hconst_cand idx).resolve_left fun hpos ↦ hnone ⟨candFun idx, hcand_puis idx, ?_⟩
    simpa only [Set.mem_ofPred_eq] using hpos
  have hcontra : ∀ᶠ t : ℝ in 𝓝[>] 0, False := by
    filter_upwards [hcand_ev, Filter.eventually_all.mpr hall_neg] with t ⟨idx, hidx⟩ hneg
    exact hneg idx hidx
  obtain ⟨_, hf⟩ := hcontra.exists
  exact hf

/-- **Semialgebraic Witness Selection over Puiseux Parameters**: if `S ⊆ ℝ^m × ℝ` is
semialgebraic, `g₁, ..., g_m` are real Puiseux germs at `0⁺`, and for all sufficiently small
`t > 0` there exists `y ∈ ℝ` with `(g(t), y) ∈ S`, then there exists a real Puiseux germ `y`
at `0⁺` such that `(g(t), y(t)) ∈ S` for all sufficiently small `t > 0`. -/
theorem exists_puiseux_witness_of_semialgebraic {m : ℕ} {S : Set ((Fin m ⊕ Unit) → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) {g : Fin m → ℝ → ℝ}
    (hg : ∀ i, IsPuiseuxAtZero (g i))
    (hex : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∃ y : ℝ, Sum.elim (fun i ↦ g i t) (fun _ ↦ y) ∈ S) :
    ∃ y : ℝ → ℝ, IsPuiseuxAtZero y ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, Sum.elim (fun i ↦ g i t) (fun _ ↦ y t) ∈ S := by
  obtain ⟨K, _, hK⟩ := exists_uniform_puiseux_witness_of_semialgebraic hS
  obtain ⟨p, hp, m₀, h, hh, hev⟩ := exists_common_ramification g hg
  have hg' : ∀ i, IsPuiseuxWith p (g i) := fun i ↦ ⟨hp, m₀ i, h i, hh i, hev i⟩
  obtain ⟨y, hy, hy_ev⟩ := hK p hp hg' hex
  exact ⟨y, hy.toIsPuiseuxAtZero, hy_ev⟩

end Real
