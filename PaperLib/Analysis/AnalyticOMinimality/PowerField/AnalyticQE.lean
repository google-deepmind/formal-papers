/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.AnalyticIdeal
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.WeierstrassStep

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

/-!
# Denef–van den Dries Analytic Quantifier Elimination and Puiseux Witness Selection

Proves simultaneous quantifier-free definability in `Real.restrictedAnalyticDivFamily` and
Puiseux witness selection for compact-cube analytic sign projections `Real.CubeAnalyticProj`
(`Real.cubeAnalyticProj_qe_and_puiseux`).

## Main declarations

* `Real.cubeAnalyticProj_qe_and_puiseux`: every compact-cube analytic sign projection is
  quantifier-free definable in `Real.restrictedAnalyticDivFamily` and admits Puiseux witness
  selection along any Puiseux curve at `0⁺`.
-/

@[expose] public section

open Filter FirstOrder FirstOrder.Language Set Topology

namespace Real

private lemma isCompact_unitCube' (n : ℕ) : IsCompact (unitCube n) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma pos_inf'_of_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) : 0 < s.inf' hs f := by
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hs f
  rw [heq]
  exact hf i hi

/-! ### 1. Local Box Reduction via Denef–van den Dries Factorization -/

private lemma local_box_qe_and_puiseux {n k' M : ℕ}
    (ih : ∀ {n' M' : ℕ} (F : Fin M' → (Fin n' → ℝ) × (Fin k' → ℝ) → ℝ)
      (Φ : (Fin M' → SignType) → Prop),
      (∀ j, AnalyticOnNhd ℝ (F j) (unitCube n' ×ˢ unitCube k')) →
      IsQFDefinableIn restrictedAnalyticDivFamily (CubeAnalyticProj F Φ) ∧
      ∃ K : ℕ, 0 < K ∧ ∀ (p : ℕ), 0 < p → ∀ (g : Fin n' → ℝ → ℝ),
        (∀ i, IsPuiseuxWith p (g i)) →
        (∀ᶠ t : ℝ in 𝓝[>] 0, (fun i ↦ g i t) ∈ CubeAnalyticProj F Φ) →
        ∃ y : Fin k' → ℝ → ℝ, (∀ l, IsPuiseuxWith (p * K) (y l)) ∧
          ∀ᶠ t : ℝ in 𝓝[>] 0, (fun l ↦ y l t) ∈ unitCube k' ∧
            Φ (fun j ↦ SignType.sign (F j (fun i ↦ g i t, fun l ↦ y l t))))
    (F : Fin M → (Fin n → ℝ) × (Fin (k' + 1) → ℝ) → ℝ)
    (Φ : (Fin M → SignType) → Prop)
    (hF_an : ∀ j, AnalyticOnNhd ℝ (F j) (unitCube n ×ˢ unitCube (k' + 1)))
    {x₀ : Fin n → ℝ} {y₀ : Fin (k' + 1) → ℝ}
    (hx₀ : x₀ ∈ unitCube n) (hy₀ : y₀ ∈ unitCube (k' + 1)) :
    ∃ (r_x r_y : ℝ), 0 < r_x ∧ 0 < r_y ∧
      let LocalProj : Set (Fin n → ℝ) :=
        {x : Fin n → ℝ | x ∈ unitCube n ∩ Metric.closedBall x₀ r_x ∧
          ∃ y : Fin (k' + 1) → ℝ,
            y ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y ∧
            Φ (fun j ↦ SignType.sign (F j (x, y)))}
      IsQFDefinableIn restrictedAnalyticDivFamily LocalProj ∧
      ∃ K : ℕ, 0 < K ∧ ∀ (p : ℕ), 0 < p → ∀ (g : Fin n → ℝ → ℝ),
        (∀ i, IsPuiseuxWith p (g i)) →
        (∀ᶠ s : ℝ in 𝓝[>] 0, (fun i ↦ g i s) ∈ LocalProj) →
        ∃ y : Fin (k' + 1) → ℝ → ℝ, (∀ l, IsPuiseuxWith (p * K) (y l)) ∧
          ∀ᶠ s : ℝ in 𝓝[>] 0,
            (fun l ↦ y l s) ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y ∧
            Φ (fun j ↦ SignType.sign (F j (fun i ↦ g i s, fun l ↦ y l s))) := by
  classical
  choose N a u ha_an hu_an hfac hlin using fun j : Fin M ↦
    exists_analytic_factorization_denef_vdd (hF_an j (x₀, y₀) ⟨hx₀, hy₀⟩)
  have hr₀_ex : ∃ r₀ > 0,
      (∀ j ν, AnalyticOnNhd ℝ (a j ν) (Metric.closedBall x₀ r₀)) ∧
      (∀ j ν, AnalyticOnNhd ℝ (u j ν)
        (Metric.closedBall x₀ r₀ ×ˢ Metric.closedBall y₀ r₀)) ∧
      (∀ j x y, x ∈ Metric.closedBall x₀ r₀ → y ∈ Metric.closedBall y₀ r₀ →
        F j (x, y) = ∑ ν : Fin (N j), a j ν x * u j ν (x, y)) := by
    have ha_ev : ∀ᶠ x in 𝓝 x₀, ∀ j ν, AnalyticAt ℝ (a j ν) x :=
      eventually_all.mpr fun j ↦ eventually_all.mpr fun ν ↦ (ha_an j ν).eventually_analyticAt
    have hu_ev : ∀ᶠ p in 𝓝 (x₀, y₀), ∀ j ν, AnalyticAt ℝ (u j ν) p :=
      eventually_all.mpr fun j ↦ eventually_all.mpr fun ν ↦ (hu_an j ν).eventually_analyticAt
    have hfac_ev : ∀ᶠ p in 𝓝 (x₀, y₀),
        ∀ j, F j p = ∑ ν : Fin (N j), a j ν p.1 * u j ν p :=
      eventually_all.mpr hfac
    obtain ⟨r₁, hr₁, h1⟩ := Metric.eventually_nhds_iff.mp ha_ev
    obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff.mp hu_ev
    obtain ⟨r₃, hr₃, h3⟩ := Metric.eventually_nhds_iff.mp hfac_ev
    let r₀ : ℝ := min r₁ (min r₂ r₃) / 2
    have hr₀ : 0 < r₀ := half_pos (lt_min hr₁ (lt_min hr₂ hr₃))
    have hr₀_lt1 : r₀ < r₁ :=
      lt_of_lt_of_le (half_lt_self (lt_min hr₁ (lt_min hr₂ hr₃))) (min_le_left _ _)
    have hr₀_lt2 : r₀ < r₂ :=
      lt_of_lt_of_le (half_lt_self (lt_min hr₁ (lt_min hr₂ hr₃)))
        (le_trans (min_le_right _ _) (min_le_left _ _))
    have hr₀_lt3 : r₀ < r₃ :=
      lt_of_lt_of_le (half_lt_self (lt_min hr₁ (lt_min hr₂ hr₃)))
        (le_trans (min_le_right _ _) (min_le_right _ _))
    refine ⟨r₀, hr₀, fun j ν x hx ↦ h1 (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hr₀_lt1) j ν,
      fun j ν p hp ↦ h2 ?_ j ν, fun j x y hx hy ↦ h3 ?_ j⟩
    · rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hp.1) hr₀_lt2,
        lt_of_le_of_lt (Metric.mem_closedBall.mp hp.2) hr₀_lt2⟩
    · rw [Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hr₀_lt3,
        lt_of_le_of_lt (Metric.mem_closedBall.mp hy) hr₀_lt3⟩
  obtain ⟨r₀, hr₀, ha_on, hu_on, hfac_on⟩ := hr₀_ex
  have ha_box : ∀ j ν, AnalyticOnNhd ℝ (a j ν) (ClosedBox x₀ (fun _ ↦ r₀)) := fun j ν ↦
    (ha_on j ν).mono (closedBox_subset_closedBall hr₀.le fun _ ↦ le_rfl)
  choose aTerm haTerm_tf haTerm_eq using fun j ν ↦
    exists_isTermFun_eqOn_closedBox (fun _ ↦ hr₀) (ha_box j ν)
  have haTerm_eq_ball : ∀ j ν x, x ∈ Metric.closedBall x₀ r₀ → aTerm j ν x = a j ν x :=
    fun j ν x hx ↦ haTerm_eq j ν x fun i ↦ by
      simpa only [Real.dist_eq] using (dist_pi_le_iff hr₀.le).mp (Metric.mem_closedBall.mp hx) i
  let DomChoice := ∀ j : Fin M, Option (Fin (N j) × Bool)
  let DomCond (σ : DomChoice) (x : Fin n → ℝ) : Prop :=
    ∀ j : Fin M, match σ j with
      | none => ∀ ν : Fin (N j), aTerm j ν x = 0
      | some (ν₀, pos) =>
          (if pos then 0 < aTerm j ν₀ x else aTerm j ν₀ x < 0) ∧
          ∀ ν : Fin (N j), |aTerm j ν x| ≤ |aTerm j ν₀ x|
  have hDomCond_qf : ∀ σ : DomChoice,
      IsQFDefinableIn restrictedAnalyticDivFamily {x | DomCond σ x} := by
    intro σ
    have heq : {x : Fin n → ℝ | DomCond σ x} =
        ⋂ j : Fin M, {x : Fin n → ℝ | match σ j with
          | none => ∀ ν : Fin (N j), aTerm j ν x = 0
          | some (ν₀, pos) =>
              (if pos then 0 < aTerm j ν₀ x else aTerm j ν₀ x < 0) ∧
              ∀ ν : Fin (N j), |aTerm j ν x| ≤ |aTerm j ν₀ x|} := by
      ext x; simp [DomCond]
    rw [heq]
    refine isQFDefinableIn_iInter fun j ↦ ?_
    cases hσ : σ j with
    | none =>
      have h1 : {x : Fin n → ℝ | ∀ ν : Fin (N j), aTerm j ν x = 0} =
          ⋂ ν : Fin (N j), {x | aTerm j ν x ≤ 0} ∩ {x | 0 ≤ aTerm j ν x} := by
        ext x; simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff]
        exact forall_congr' fun ν ↦ ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩
      rw [h1]
      exact isQFDefinableIn_iInter fun ν ↦
        (IsQFDefinableIn.sublevel (haTerm_tf j ν) (IsTermFun.const 0)).inter
          (IsQFDefinableIn.sublevel (IsTermFun.const 0) (haTerm_tf j ν))
    | some p =>
      rcases p with ⟨ν₀, pos⟩
      have h1 : {x : Fin n → ℝ | (if pos then 0 < aTerm j ν₀ x else aTerm j ν₀ x < 0) ∧
            ∀ ν : Fin (N j), |aTerm j ν x| ≤ |aTerm j ν₀ x|} =
          {x | if pos then 0 < aTerm j ν₀ x else aTerm j ν₀ x < 0} ∩
          ⋂ ν : Fin (N j),
            {x | aTerm j ν x * aTerm j ν x ≤ aTerm j ν₀ x * aTerm j ν₀ x} := by
        ext x
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
        refine and_congr_right fun _ ↦ forall_congr' fun ν ↦ ?_
        rw [← sq, ← sq, sq_le_sq]
      rw [h1]
      refine IsQFDefinableIn.inter ?_ (isQFDefinableIn_iInter fun ν ↦
        IsQFDefinableIn.sublevel ((haTerm_tf j ν).mul (haTerm_tf j ν))
          ((haTerm_tf j ν₀).mul (haTerm_tf j ν₀)))
      cases pos
      · exact (IsQFDefinableIn.ltLocus (haTerm_tf j ν₀) (IsTermFun.const 0)).of_eq
          (Set.ext fun x ↦ by simp)
      · exact (IsQFDefinableIn.ltLocus (IsTermFun.const 0) (haTerm_tf j ν₀)).of_eq
          (Set.ext fun x ↦ by simp)
  have hDomCond_cover : ∀ x : Fin n → ℝ, ∃ σ : DomChoice, DomCond σ x := by
    intro x
    have hex_j : ∀ j : Fin M, ∃ opt : Option (Fin (N j) × Bool),
        match opt with
        | none => ∀ ν : Fin (N j), aTerm j ν x = 0
        | some (ν₀, pos) =>
            (if pos then 0 < aTerm j ν₀ x else aTerm j ν₀ x < 0) ∧
            ∀ ν : Fin (N j), |aTerm j ν x| ≤ |aTerm j ν₀ x| := by
      intro j
      by_cases hall : ∀ ν : Fin (N j), aTerm j ν x = 0
      · exact ⟨none, hall⟩
      · push Not at hall
        obtain ⟨ν₁, hν₁⟩ := hall
        have hne : (Finset.univ : Finset (Fin (N j))).Nonempty := ⟨ν₁, Finset.mem_univ _⟩
        obtain ⟨ν₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun ν ↦ |aTerm j ν x|) hne
        have hν₀_ne : aTerm j ν₀ x ≠ 0 := by
          intro h0
          have h1 := hmax ν₁ (Finset.mem_univ _)
          rw [h0, abs_zero] at h1
          exact hν₁ (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))
        rcases lt_or_gt_of_ne hν₀_ne with hneg | hpos
        · exact ⟨some (ν₀, false), by simpa using ⟨hneg, fun ν ↦ hmax ν (Finset.mem_univ _)⟩⟩
        · exact ⟨some (ν₀, true), by simpa using ⟨hpos, fun ν ↦ hmax ν (Finset.mem_univ _)⟩⟩
    choose σ hσ using hex_j
    exact ⟨σ, hσ⟩
  have hσ_piece : ∀ σ : DomChoice, ∃ (rx ry : ℝ), 0 < rx ∧ 0 < ry ∧ rx ≤ r₀ ∧ ry ≤ r₀ ∧
      ∀ (r_x' r_y' : ℝ), 0 < r_x' → r_x' ≤ rx → 0 < r_y' → r_y' ≤ ry →
        let Piece : Set (Fin n → ℝ) :=
          {x : Fin n → ℝ | x ∈ unitCube n ∩ Metric.closedBall x₀ r_x' ∧ DomCond σ x ∧
            ∃ y : Fin (k' + 1) → ℝ,
              y ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y' ∧
              Φ (fun j ↦ SignType.sign (F j (x, y)))}
        IsQFDefinableIn restrictedAnalyticDivFamily Piece ∧
        ∃ K : ℕ, 0 < K ∧ ∀ (p : ℕ), 0 < p → ∀ (g : Fin n → ℝ → ℝ),
          (∀ i, IsPuiseuxWith p (g i)) →
          (∀ᶠ s : ℝ in 𝓝[>] 0, (fun i ↦ g i s) ∈ Piece) →
          ∃ y : Fin (k' + 1) → ℝ → ℝ, (∀ l, IsPuiseuxWith (p * K) (y l)) ∧
            ∀ᶠ s : ℝ in 𝓝[>] 0,
              (fun l ↦ y l s) ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y' ∧
              Φ (fun j ↦ SignType.sign (F j (fun i ↦ g i s, fun l ↦ y l s))) := by
    intro σ
    let Active := {j : Fin M // (σ j).isSome}
    let domPair (α : Active) : Fin (N α.val) × Bool := Option.get (σ α.val) α.property
    have hdom_eq : ∀ α : Active, σ α.val = some (domPair α) :=
        fun α ↦ (Option.some_get α.property).symm
    let RatioIdx := {p : Σ j : Fin M, Fin (N j) //
      ∃ ν₀ pos, σ p.1 = some (ν₀, pos) ∧ p.2 ≠ ν₀}
    let L : ℕ := Fintype.card RatioIdx
    let eL : Fin L ≃ RatioIdx := (Fintype.equivFin RatioIdx).symm
    let wOf : Fin L → (Fin n → ℝ) → ℝ := fun l x ↦
      let p := (eL l).val
      let ν₀ := (domPair ⟨p.1, by
        rcases (eL l).property with ⟨ν₀, pos, hσ, _⟩; rw [hσ]; rfl⟩).1
      restrictedDiv (aTerm p.1 p.2 x) (aTerm p.1 ν₀ x)
    have hwOf_tf : ∀ l, IsTermFun restrictedAnalyticDivFamily (wOf l) := fun l ↦
      isTermFun_restrictedDiv (haTerm_tf _ _) (haTerm_tf _ _)
    have hwOf_cube : ∀ x, (fun l ↦ wOf l x) ∈ unitCube L := fun x ↦
      mem_unitCube_iff.mpr fun l ↦ abs_le.mp (abs_restrictedDiv_le_one _ _)
    let coeffW (w : Fin L → ℝ) (α : Active) (ν : Fin (N α.val)) : ℝ :=
      if h : ν = (domPair α).1 then 1
      else w (eL.symm ⟨⟨α.val, ν⟩, ⟨(domPair α).1, (domPair α).2, hdom_eq α, h⟩⟩)
    let Ftilde : Active → (Fin (n + L) → ℝ) × (Fin (k' + 1) → ℝ) → ℝ := fun α p ↦
      ∑ ν : Fin (N α.val),
        coeffW (fun l ↦ p.1 (Fin.natAdd n l)) α ν *
          u α.val ν (fun i ↦ p.1 (Fin.castAdd L i), p.2)
    let Φ_σ : (Active → SignType) → Prop := fun sv ↦
      Φ fun j ↦
        if h : (σ j).isSome then
          if (domPair ⟨j, h⟩).2 then sv ⟨j, h⟩ else -(sv ⟨j, h⟩)
        else 0
    have hΦ_σ_iff : ∀ x y, x ∈ Metric.closedBall x₀ r₀ → y ∈ Metric.closedBall y₀ r₀ →
        DomCond σ x →
        (Φ (fun j ↦ SignType.sign (F j (x, y))) ↔
          Φ_σ (fun α ↦ SignType.sign (Ftilde α (Fin.append x (fun l ↦ wOf l x), y)))) := by
      intro x y hx hy hdom
      dsimp only [Φ_σ]
      have hsign_eq : (fun j : Fin M ↦ SignType.sign (F j (x, y))) =
          fun j ↦ if h : (σ j).isSome then
            if (domPair ⟨j, h⟩).2 then
              SignType.sign (Ftilde ⟨j, h⟩ (Fin.append x (fun l ↦ wOf l x), y))
            else
              -(SignType.sign (Ftilde ⟨j, h⟩ (Fin.append x (fun l ↦ wOf l x), y)))
          else 0 := by
        ext j
        rw [hfac_on j x y hx hy]
        have hj := hdom j
        by_cases hsome : (σ j).isSome
        · simp only [hsome, ↓reduceDIte]
          let α : Active := ⟨j, hsome⟩
          have hσ : σ j = some (domPair α) := hdom_eq α
          obtain ⟨ν₀, pos, hpair⟩ : ∃ ν₀ pos, domPair α = (ν₀, pos) :=
            ⟨(domPair α).1, (domPair α).2, rfl⟩
          have hν₀ : (domPair α).1 = ν₀ := congrArg Prod.fst hpair
          have hpos_eq : (domPair α).2 = pos := congrArg Prod.snd hpair
          rw [hσ, hpair] at hj
          rcases hj with ⟨hsign_a, hmax_a⟩
          have ha_ne : aTerm j ν₀ x ≠ 0 := by
            cases pos
            · simp only [Bool.false_eq_true, ↓reduceIte] at hsign_a; linarith
            · simp only [↓reduceIte] at hsign_a; linarith
          have hfactor : ∑ ν : Fin (N j), a j ν x * u j ν (x, y) =
              aTerm j ν₀ x * Ftilde α (Fin.append x (fun l ↦ wOf l x), y) := by
            dsimp only [Ftilde]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ν _ ↦ ?_
            have hx_app : (fun i ↦ Fin.append x (fun l ↦ wOf l x) (Fin.castAdd L i)) = x :=
              funext fun i ↦ Fin.append_left _ _ i
            rw [hx_app, ← haTerm_eq_ball j ν x hx, ← mul_assoc]
            congr 1
            dsimp only [coeffW]
            by_cases hν : ν = (domPair α).1
            · simp only [hν, ↓reduceDIte, mul_one, hν₀]
            · simp only [hν, ↓reduceDIte, Fin.append_right]
              dsimp only [wOf]
              rw [Equiv.apply_symm_apply]
              change aTerm j ν x =
                aTerm j ν₀ x * restrictedDiv (aTerm j ν x) (aTerm j (domPair α).1 x)
              rw [hν₀, restrictedDiv_of_abs_le (hmax_a ν) ha_ne, mul_div_cancel₀ _ ha_ne]
          rw [hfactor, sign_mul]
          change SignType.sign (aTerm j ν₀ x) * _ =
            if (domPair α).2 = true then _ else _
          rw [hpos_eq]
          cases pos
          · simp only [Bool.false_eq_true, ↓reduceIte] at hsign_a ⊢
            rw [sign_neg hsign_a, neg_one_mul]
          · simp only [↓reduceIte] at hsign_a ⊢
            rw [sign_pos hsign_a, one_mul]
        · have hnone : σ j = none := Option.not_isSome_iff_eq_none.mp hsome
          rw [hnone] at hj
          have hsum0 : ∑ ν : Fin (N j), a j ν x * u j ν (x, y) = 0 :=
            Finset.sum_eq_zero fun ν _ ↦ by rw [← haTerm_eq_ball j ν x hx, hj ν, zero_mul]
          rw [hsum0, sign_zero]
          simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte]
      rw [hsign_eq]
    have hFtilde_an : ∀ (w₀ : Fin L → ℝ) (α : Active),
        AnalyticAt ℝ (Ftilde α) (Fin.append x₀ w₀, y₀) := by
      intro w₀ α
      have heq : Ftilde α =
          ∑ ν : Fin (N α.val), fun p : (Fin (n + L) → ℝ) × (Fin (k' + 1) → ℝ) ↦
            coeffW (fun l ↦ p.1 (Fin.natAdd n l)) α ν *
              u α.val ν (fun i ↦ p.1 (Fin.castAdd L i), p.2) := by
        ext p
        simp only [Ftilde, Finset.sum_apply]
      rw [heq]
      refine Finset.analyticAt_sum Finset.univ fun ν _ ↦ AnalyticAt.mul ?_ ?_
      · dsimp only [coeffW]
        by_cases hν : ν = (domPair α).1
        · simp only [hν, ↓reduceDIte]; exact analyticAt_const
        · simp only [hν, ↓reduceDIte]
          exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + L) ↦ ℝ)
            (Fin.natAdd n _)).analyticAt _).comp analyticAt_fst
      · have hx_an : AnalyticAt ℝ
            (fun p : (Fin (n + L) → ℝ) × (Fin (k' + 1) → ℝ) ↦
              fun i : Fin n ↦ p.1 (Fin.castAdd L i)) (Fin.append x₀ w₀, y₀) :=
          (analyticAt_pi_iff.2 fun i ↦
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + L) ↦ ℝ)
              (Fin.castAdd L i)).analyticAt _).comp analyticAt_fst
        exact (hu_an α.val ν).comp_of_eq (hx_an.prod analyticAt_snd) (by simp)
    have hFtilde_nz : ∀ (w₀ : Fin L → ℝ) (α : Active),
        ¬ (fun y ↦ Ftilde α (Fin.append x₀ w₀, y)) =ᶠ[𝓝 y₀] 0 := by
      intro w₀ α
      have hslice : (fun y ↦ Ftilde α (Fin.append x₀ w₀, y)) =
          fun y ↦ ∑ ν : Fin (N α.val), coeffW w₀ α ν * u α.val ν (x₀, y) := by
        ext y
        dsimp only [Ftilde]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        have h1 : (fun l ↦ Fin.append x₀ w₀ (Fin.natAdd n l)) = w₀ :=
          funext fun l ↦ Fin.append_right _ _ l
        have h2 : (fun i ↦ Fin.append x₀ w₀ (Fin.castAdd L i)) = x₀ :=
          funext fun i ↦ Fin.append_left _ _ i
        rw [h1, h2]
      rw [hslice]
      refine hlin α.val (coeffW w₀ α) ⟨(domPair α).1, ?_⟩
      simp [coeffW]
    choose δ_xw ry_w hδ_xw_pos hry_w_pos hstep_w using fun w₀ : Fin L → ℝ ↦
      weierstrass_step_qe_and_puiseux ih Φ_σ (hFtilde_an w₀) (hFtilde_nz w₀)
    have hcov : unitCube L ⊆ ⋃ w₀ : Fin L → ℝ, Metric.ball w₀ (δ_xw w₀) := fun w _ ↦
      Set.mem_iUnion.mpr ⟨w, Metric.mem_ball_self (hδ_xw_pos w)⟩
    obtain ⟨W, hW_cov⟩ :=
      (isCompact_unitCube' L).elim_finite_subcover (fun w₀ ↦ Metric.ball w₀ (δ_xw w₀))
        (fun _ ↦ Metric.isOpen_ball) hcov
    have hW_ne : W.Nonempty := by
      have h0 : (0 : Fin L → ℝ) ∈ unitCube L :=
        mem_unitCube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
      obtain ⟨w₀, hw₀, _⟩ := Set.mem_iUnion₂.mp (hW_cov h0)
      exact ⟨w₀, hw₀⟩
    let rx : ℝ := min r₀ (W.inf' hW_ne δ_xw)
    let ry : ℝ := min r₀ (W.inf' hW_ne ry_w)
    have hrx_pos : 0 < rx := lt_min hr₀ (pos_inf'_of_pos hW_ne fun w₀ _ ↦ hδ_xw_pos w₀)
    have hry_pos : 0 < ry := lt_min hr₀ (pos_inf'_of_pos hW_ne fun w₀ _ ↦ hry_w_pos w₀)
    refine ⟨rx, ry, hrx_pos, hry_pos, min_le_left _ _, min_le_left _ _,
      fun r_x' r_y' hr_x' hr_x'_le hr_y' hr_y'_le ↦ ?_⟩
    let SubPiece (w₀ : Fin L → ℝ) : Set (Fin n → ℝ) :=
      {x : Fin n → ℝ | x ∈ unitCube n ∩ Metric.closedBall x₀ r_x' ∧ DomCond σ x ∧
        (fun l ↦ wOf l x) ∈ Metric.closedBall w₀ (δ_xw w₀) ∧
        ∃ y : Fin (k' + 1) → ℝ,
          y ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y' ∧
          Φ (fun j ↦ SignType.sign (F j (x, y)))}
    have hPiece_eq :
        {x : Fin n → ℝ | x ∈ unitCube n ∩ Metric.closedBall x₀ r_x' ∧ DomCond σ x ∧
          ∃ y : Fin (k' + 1) → ℝ,
            y ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y' ∧
            Φ (fun j ↦ SignType.sign (F j (x, y)))} =
        ⋃ w₀ ∈ W, SubPiece w₀ := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, SubPiece]
      constructor
      · rintro ⟨hx, hdom, hy⟩
        obtain ⟨w₀, hw₀W, hw_ball⟩ := Set.mem_iUnion₂.mp (hW_cov (hwOf_cube x))
        exact ⟨w₀, hw₀W, hx, hdom, Metric.ball_subset_closedBall hw_ball, hy⟩
      · rintro ⟨w₀, _, hx, hdom, _, hy⟩
        exact ⟨hx, hdom, hy⟩
    have hSub_ok : ∀ w₀ ∈ W,
        IsQFDefinableIn restrictedAnalyticDivFamily (SubPiece w₀) ∧
        ∃ K : ℕ, 0 < K ∧ ∀ (p : ℕ), 0 < p → ∀ (g : Fin n → ℝ → ℝ),
          (∀ i, IsPuiseuxWith p (g i)) →
          (∀ᶠ s : ℝ in 𝓝[>] 0, (fun i ↦ g i s) ∈ SubPiece w₀) →
          ∃ y : Fin (k' + 1) → ℝ → ℝ, (∀ l, IsPuiseuxWith (p * K) (y l)) ∧
            ∀ᶠ s : ℝ in 𝓝[>] 0,
              (fun l ↦ y l s) ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y' ∧
              Φ (fun j ↦ SignType.sign (F j (fun i ↦ g i s, fun l ↦ y l s))) := by
      intro w₀ hw₀W
      let ρw : Fin (n + L) → ℝ := Fin.append (fun _ : Fin n ↦ r_x') (fun _ : Fin L ↦ δ_xw w₀)
      have hrx_le_δ : r_x' ≤ δ_xw w₀ :=
        le_trans hr_x'_le (le_trans (min_le_right _ _) (Finset.inf'_le δ_xw hw₀W))
      have hry_le_ry : r_y' ≤ ry_w w₀ :=
        le_trans hr_y'_le (le_trans (min_le_right _ _) (Finset.inf'_le ry_w hw₀W))
      have hρw_ok : ∀ r, 0 < ρw r ∧ ρw r ≤ δ_xw w₀ := fun r ↦ by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
        · simp only [ρw, Fin.append_left]; exact ⟨hr_x', hrx_le_δ⟩
        · simp only [ρw, Fin.append_right]; exact ⟨hδ_xw_pos w₀, le_rfl⟩
      obtain ⟨hS_qf, K_w, hK_w_pos, hS_puis⟩ := hstep_w w₀ ρw r_y' hρw_ok hr_y' hry_le_ry
      let liftMap : Fin (n + L) → (Fin n → ℝ) → ℝ := fun r x ↦
        Fin.append x (fun l ↦ wOf l x) r
      have hlift_tf : ∀ r, IsTermFun restrictedAnalyticDivFamily (liftMap r) := fun r ↦ by
        refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) r
        · simpa only [liftMap, Fin.append_left] using IsTermFun.proj i
        · simpa only [liftMap, Fin.append_right] using hwOf_tf l
      have hbox_iff : ∀ x : Fin n → ℝ,
          (fun r ↦ liftMap r x) ∈ ClosedBox (Fin.append x₀ w₀) ρw ↔
            x ∈ Metric.closedBall x₀ r_x' ∧
            (fun l ↦ wOf l x) ∈ Metric.closedBall w₀ (δ_xw w₀) := by
        intro x
        rw [mem_closedBox_iff, Metric.mem_closedBall, dist_pi_le_iff hr_x'.le,
          Metric.mem_closedBall, dist_pi_le_iff (hδ_xw_pos w₀).le]
        constructor
        · intro h
          refine ⟨fun i ↦ ?_, fun l ↦ ?_⟩
          · simpa only [liftMap, ρw, Fin.append_left, Real.dist_eq] using h (Fin.castAdd L i)
          · simpa only [liftMap, ρw, Fin.append_right, Real.dist_eq] using h (Fin.natAdd n l)
        · rintro ⟨hx, hw⟩ r
          refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) r
          · simpa only [liftMap, ρw, Fin.append_left, Real.dist_eq] using hx i
          · simpa only [liftMap, ρw, Fin.append_right, Real.dist_eq] using hw l
      have hSub_eq : SubPiece w₀ =
          unitCube n ∩ {x | DomCond σ x} ∩
          {x | (fun r ↦ liftMap r x) ∈
            {z : Fin (n + L) → ℝ | z ∈ ClosedBox (Fin.append x₀ w₀) ρw ∧
              ∃ y : Fin (k' + 1) → ℝ,
                y ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y' ∧
                Φ_σ (fun α ↦ SignType.sign (Ftilde α (z, y)))}} := by
        ext x
        simp only [SubPiece, mem_ofPred_eq, mem_inter_iff, hbox_iff]
        constructor
        · rintro ⟨⟨hx_cube, hx_ball⟩, hdom, hw_ball, y, hy, hΦ⟩
          have hx0 : x ∈ Metric.closedBall x₀ r₀ :=
            Metric.closedBall_subset_closedBall (le_trans hr_x'_le (min_le_left _ _)) hx_ball
          have hy0 : y ∈ Metric.closedBall y₀ r₀ :=
            Metric.closedBall_subset_closedBall (le_trans hr_y'_le (min_le_left _ _)) hy.2
          exact ⟨⟨hx_cube, hdom⟩, ⟨hx_ball, hw_ball⟩, y, hy,
            (hΦ_σ_iff x y hx0 hy0 hdom).mp hΦ⟩
        · rintro ⟨⟨hx_cube, hdom⟩, ⟨hx_ball, hw_ball⟩, y, hy, hΦ⟩
          have hx0 : x ∈ Metric.closedBall x₀ r₀ :=
            Metric.closedBall_subset_closedBall (le_trans hr_x'_le (min_le_left _ _)) hx_ball
          have hy0 : y ∈ Metric.closedBall y₀ r₀ :=
            Metric.closedBall_subset_closedBall (le_trans hr_y'_le (min_le_left _ _)) hy.2
          exact ⟨⟨hx_cube, hx_ball⟩, hdom, hw_ball, y, hy,
            (hΦ_σ_iff x y hx0 hy0 hdom).mpr hΦ⟩
      constructor
      · rw [hSub_eq]
        exact ((isQFDefinableIn_unitCube _ n).inter (hDomCond_qf σ)).inter
          (isQFDefinableIn_preimage_isTermFun hS_qf hlift_tf)
      · refine ⟨K_w, hK_w_pos, fun p hp g hg hev ↦ ?_⟩
        rw [hSub_eq] at hev
        have hlift_puis : ∀ r, IsPuiseuxWith p (fun s ↦ liftMap r (fun i ↦ g i s)) := fun r ↦
          IsPuiseuxWith.comp_isTermFun_anDiv hp (hlift_tf r) hg
        have hev' : ∀ᶠ s : ℝ in 𝓝[>] 0, (fun r ↦ liftMap r (fun i ↦ g i s)) ∈
            {z : Fin (n + L) → ℝ | z ∈ ClosedBox (Fin.append x₀ w₀) ρw ∧
              ∃ y : Fin (k' + 1) → ℝ,
                y ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y' ∧
                Φ_σ (fun α ↦ SignType.sign (Ftilde α (z, y)))} :=
          hev.mono fun s hs ↦ hs.2
        obtain ⟨y, hy_puis, hy_ev⟩ :=
          hS_puis p hp (fun r s ↦ liftMap r (fun i ↦ g i s)) hlift_puis hev'
        refine ⟨y, hy_puis, ?_⟩
        filter_upwards [hev, hy_ev] with s hs ⟨hy_mem, hΦ⟩
        have hx_ball : (fun i ↦ g i s) ∈ Metric.closedBall x₀ r_x' :=
          ((hbox_iff _).mp hs.2.1).1
        have hx0 : (fun i ↦ g i s) ∈ Metric.closedBall x₀ r₀ :=
          Metric.closedBall_subset_closedBall (le_trans hr_x'_le (min_le_left _ _)) hx_ball
        have hy0 : (fun l ↦ y l s) ∈ Metric.closedBall y₀ r₀ :=
          Metric.closedBall_subset_closedBall (le_trans hr_y'_le (min_le_left _ _)) hy_mem.2
        exact ⟨hy_mem, (hΦ_σ_iff _ _ hx0 hy0 hs.1.2).mpr hΦ⟩
    choose Kw hKw_pos hKw_puis using fun w : W ↦ (hSub_ok w.val w.property).2
    let K_W : ℕ := ∏ w : W, Kw w
    have hK_W_pos : 0 < K_W := Finset.prod_pos fun w _ ↦ hKw_pos w
    constructor
    · rw [hPiece_eq]
      exact isQFDefinableIn_biUnion W fun w₀ hw₀ ↦ (hSub_ok w₀ hw₀).1
    · refine ⟨K_W, hK_W_pos, fun p hp g hg hev ↦ ?_⟩
      rw [hPiece_eq] at hev
      have hev_sub : ∀ᶠ s : ℝ in 𝓝[>] 0,
          (fun i ↦ g i s) ∈ ⋃ w₀ : W, SubPiece w₀.val :=
        hev.mono fun s hs ↦ by
          obtain ⟨w₀, hw₀, hmem⟩ := Set.mem_iUnion₂.mp hs
          exact Set.mem_iUnion.mpr ⟨⟨w₀, hw₀⟩, hmem⟩
      obtain ⟨w, hmem_ev⟩ := eventually_mem_exists_of_iUnion_isQF (ι := W)
        (fun w' ↦ (hSub_ok w'.val w'.property).1) (fun i ↦ (hg i).toIsPuiseuxAtZero) hev_sub
      obtain ⟨y, hy_puis, hy_ev⟩ := hKw_puis w p hp g hg hmem_ev
      have hdvd : p * Kw w ∣ p * K_W :=
        mul_dvd_mul_left p (Finset.dvd_prod_of_mem Kw (Finset.mem_univ w))
      exact ⟨y, fun l ↦ (hy_puis l).of_dvd hdvd (Nat.mul_pos hp hK_W_pos), hy_ev⟩
  choose rx ry hrx_pos hry_pos hrx_le hry_le hpiece_ok using hσ_piece
  have hDom_ne : (Finset.univ : Finset DomChoice).Nonempty :=
    ⟨fun _ ↦ none, Finset.mem_univ _⟩
  let r_x : ℝ := (Finset.univ : Finset DomChoice).inf' hDom_ne rx
  let r_y : ℝ := (Finset.univ : Finset DomChoice).inf' hDom_ne ry
  have hr_x_pos : 0 < r_x := pos_inf'_of_pos hDom_ne fun σ _ ↦ hrx_pos σ
  have hr_y_pos : 0 < r_y := pos_inf'_of_pos hDom_ne fun σ _ ↦ hry_pos σ
  let PieceOf (σ : DomChoice) : Set (Fin n → ℝ) :=
    {x : Fin n → ℝ | x ∈ unitCube n ∩ Metric.closedBall x₀ r_x ∧ DomCond σ x ∧
      ∃ y : Fin (k' + 1) → ℝ,
        y ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y ∧
        Φ (fun j ↦ SignType.sign (F j (x, y)))}
  have hPiece_each : ∀ σ : DomChoice,
      IsQFDefinableIn restrictedAnalyticDivFamily (PieceOf σ) ∧
      ∃ K : ℕ, 0 < K ∧ ∀ (p : ℕ), 0 < p → ∀ (g : Fin n → ℝ → ℝ),
        (∀ i, IsPuiseuxWith p (g i)) →
        (∀ᶠ s : ℝ in 𝓝[>] 0, (fun i ↦ g i s) ∈ PieceOf σ) →
        ∃ y : Fin (k' + 1) → ℝ → ℝ, (∀ l, IsPuiseuxWith (p * K) (y l)) ∧
          ∀ᶠ s : ℝ in 𝓝[>] 0,
            (fun l ↦ y l s) ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y ∧
            Φ (fun j ↦ SignType.sign (F j (fun i ↦ g i s, fun l ↦ y l s))) := fun σ ↦
    hpiece_ok σ r_x r_y hr_x_pos (Finset.inf'_le rx (Finset.mem_univ σ))
      hr_y_pos (Finset.inf'_le ry (Finset.mem_univ σ))
  have hLocal_eq :
      {x : Fin n → ℝ | x ∈ unitCube n ∩ Metric.closedBall x₀ r_x ∧
        ∃ y : Fin (k' + 1) → ℝ,
          y ∈ unitCube (k' + 1) ∩ Metric.closedBall y₀ r_y ∧
          Φ (fun j ↦ SignType.sign (F j (x, y)))} =
      ⋃ σ : DomChoice, PieceOf σ := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, PieceOf]
    constructor
    · rintro ⟨hx, hy⟩
      obtain ⟨σ, hσ⟩ := hDomCond_cover x
      exact ⟨σ, hx, hσ, hy⟩
    · rintro ⟨σ, hx, _, hy⟩
      exact ⟨hx, hy⟩
  choose Kσ hKσ_pos hKσ_puis using fun σ : DomChoice ↦ (hPiece_each σ).2
  let K_loc : ℕ := ∏ σ : DomChoice, Kσ σ
  have hK_loc_pos : 0 < K_loc := Finset.prod_pos fun σ _ ↦ hKσ_pos σ
  refine ⟨r_x, r_y, hr_x_pos, hr_y_pos, ?_, K_loc, hK_loc_pos, fun p hp g hg hev ↦ ?_⟩
  · rw [hLocal_eq]
    exact isQFDefinableIn_iUnion fun σ ↦ (hPiece_each σ).1
  · rw [hLocal_eq] at hev
    obtain ⟨σ, hσ_ev⟩ := eventually_mem_exists_of_iUnion_isQF
      (fun σ ↦ (hPiece_each σ).1) (fun i ↦ (hg i).toIsPuiseuxAtZero) hev
    obtain ⟨y, hy_puis, hy_ev⟩ := hKσ_puis σ p hp g hg hσ_ev
    have hdvd : p * Kσ σ ∣ p * K_loc :=
      mul_dvd_mul_left p (Finset.dvd_prod_of_mem Kσ (Finset.mem_univ σ))
    exact ⟨y, fun l ↦ (hy_puis l).of_dvd hdvd (Nat.mul_pos hp hK_loc_pos), hy_ev⟩

/-! ### 2. Main Analytic Quantifier Elimination & Puiseux Selection Theorem -/

/-- **Denef–van den Dries Analytic Quantifier Elimination and Uniform Puiseux Witness Selection**:
for every `k, n, M : ℕ`, every family `F : Fin M → (Fin n → ℝ) × (Fin k → ℝ) → ℝ` analytic on
`unitCube n ×ˢ unitCube k`, and every sign condition `Φ : (Fin M → SignType) → Prop`:
1. the compact-cube projection `CubeAnalyticProj F Φ` is quantifier-free definable in
   `Real.restrictedAnalyticDivFamily`;
2. there exists a uniform positive integer factor `K` (independent of the input curve) such that
   whenever a tuple of `IsPuiseuxWith p` germs `g` eventually lies in `CubeAnalyticProj F Φ` as
   `t → 0⁺`, there exists an `IsPuiseuxWith (p * K)` witness `y` eventually lying in `unitCube k`
   and satisfying `Φ`. -/
theorem cubeAnalyticProj_qe_and_puiseux (k : ℕ) :
    ∀ {n M : ℕ} (F : Fin M → (Fin n → ℝ) × (Fin k → ℝ) → ℝ)
      (Φ : (Fin M → SignType) → Prop),
      (∀ j, AnalyticOnNhd ℝ (F j) (unitCube n ×ˢ unitCube k)) →
      IsQFDefinableIn restrictedAnalyticDivFamily (CubeAnalyticProj F Φ) ∧
      ∃ K : ℕ, 0 < K ∧ ∀ (p : ℕ), 0 < p → ∀ (g : Fin n → ℝ → ℝ),
        (∀ i, IsPuiseuxWith p (g i)) →
        (∀ᶠ t : ℝ in 𝓝[>] 0, (fun i ↦ g i t) ∈ CubeAnalyticProj F Φ) →
        ∃ y : Fin k → ℝ → ℝ, (∀ l, IsPuiseuxWith (p * K) (y l)) ∧
          ∀ᶠ t : ℝ in 𝓝[>] 0, (fun l ↦ y l t) ∈ unitCube k ∧
            Φ (fun j ↦ SignType.sign (F j (fun i ↦ g i t, fun l ↦ y l t))) := by
  induction k with
  | zero =>
    intro n M F Φ hF_an
    have hcube0 : (Fin.elim0 : Fin 0 → ℝ) ∈ unitCube 0 :=
      mem_unitCube_iff.mpr fun i ↦ Fin.elim0 i
    let f₀ : Fin M → (Fin n → ℝ) → ℝ := fun j x ↦ F j (x, Fin.elim0)
    have hf₀_an : ∀ j, AnalyticOnNhd ℝ (f₀ j) (unitCube n) := fun j x hx ↦
      (hF_an j (x, Fin.elim0) ⟨hx, hcube0⟩).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    let fTerm : Fin M → (Fin n → ℝ) → ℝ := fun j x ↦ (unitCube n).indicator (f₀ j) x
    have hfTerm_tf : ∀ j, IsTermFun restrictedAnalyticDivFamily (fTerm j) := fun j ↦
      isTermFun_restrictedAnalytic (hf₀_an j) (fun i ↦ IsTermFun.proj i)
    have heq : CubeAnalyticProj F Φ =
        unitCube n ∩ {x : Fin n → ℝ | Φ fun j ↦ SignType.sign (fTerm j x)} := by
      ext x
      simp only [mem_cubeAnalyticProj_iff, mem_inter_iff, mem_ofPred_eq]
      refine and_congr_right fun hx ↦ ?_
      have hval : (fun j ↦ SignType.sign (fTerm j x)) =
          fun j ↦ SignType.sign (F j (x, Fin.elim0)) := by
        ext j; simp [fTerm, f₀, Set.indicator_of_mem hx]
      rw [hval]
      exact ⟨fun ⟨y, _, hy⟩ ↦ by rwa [Subsingleton.elim y Fin.elim0] at hy,
        fun h ↦ ⟨Fin.elim0, hcube0, h⟩⟩
    constructor
    · rw [heq]
      exact (isQFDefinableIn_unitCube _ n).inter (isQFDefinableIn_signCondition hfTerm_tf Φ)
    · refine ⟨1, one_pos, fun _ _ _ _ hev ↦ ⟨fun l _ ↦ Fin.elim0 l, fun l ↦ Fin.elim0 l, ?_⟩⟩
      refine hev.mono fun t ht ↦ ?_
      obtain ⟨_, y, hy_cube, hy⟩ := ht
      have hy_eq : (fun l : Fin 0 ↦ Fin.elim0 l) = y := Subsingleton.elim _ _
      rw [hy_eq]
      exact ⟨hy_cube, hy⟩
  | succ k' ih =>
    intro n M F Φ hF_an
    let K_box : Set ((Fin n → ℝ) × (Fin (k' + 1) → ℝ)) := unitCube n ×ˢ unitCube (k' + 1)
    have hK_comp : IsCompact K_box := (isCompact_unitCube' n).prod (isCompact_unitCube' (k' + 1))
    choose rx ry hrx_pos hry_pos hloc_qf hloc_puis using fun p : {p // p ∈ K_box} ↦
      local_box_qe_and_puiseux ih F Φ hF_an p.property.1 p.property.2
    let openBox (p : {p // p ∈ K_box}) : Set ((Fin n → ℝ) × (Fin (k' + 1) → ℝ)) :=
      Metric.ball p.val.1 (rx p) ×ˢ Metric.ball p.val.2 (ry p)
    have hcov : K_box ⊆ ⋃ p : {p // p ∈ K_box}, openBox p := fun q hq ↦
      Set.mem_iUnion.mpr ⟨⟨q, hq⟩,
        Metric.mem_ball_self (hrx_pos ⟨q, hq⟩), Metric.mem_ball_self (hry_pos ⟨q, hq⟩)⟩
    obtain ⟨I, hI_cov⟩ := hK_comp.elim_finite_subcover openBox
      (fun p ↦ Metric.isOpen_ball.prod Metric.isOpen_ball) hcov
    let LocSet (p : {p // p ∈ K_box}) : Set (Fin n → ℝ) :=
      {x : Fin n → ℝ | x ∈ unitCube n ∩ Metric.closedBall p.val.1 (rx p) ∧
        ∃ y : Fin (k' + 1) → ℝ,
          y ∈ unitCube (k' + 1) ∩ Metric.closedBall p.val.2 (ry p) ∧
          Φ (fun j ↦ SignType.sign (F j (x, y)))}
    have hProj_eq : CubeAnalyticProj F Φ = ⋃ p ∈ I, LocSet p := by
      ext x
      simp only [mem_cubeAnalyticProj_iff, mem_iUnion, LocSet, mem_ofPred_eq]
      constructor
      · rintro ⟨hx, y, hy, hΦ⟩
        have hxy : (x, y) ∈ K_box := ⟨hx, hy⟩
        obtain ⟨p, hpI, hp_ball⟩ := Set.mem_iUnion₂.mp (hI_cov hxy)
        exact ⟨p, hpI, ⟨hx, Metric.ball_subset_closedBall hp_ball.1⟩,
          y, ⟨hy, Metric.ball_subset_closedBall hp_ball.2⟩, hΦ⟩
      · rintro ⟨p, _, ⟨hx, _⟩, y, ⟨hy, _⟩, hΦ⟩
        exact ⟨hx, y, hy, hΦ⟩
    choose Kp hKp_pos hKp_puis using fun q : I ↦ hloc_puis q.val
    let K_all : ℕ := ∏ q : I, Kp q
    have hK_all_pos : 0 < K_all := Finset.prod_pos fun q _ ↦ hKp_pos q
    constructor
    · rw [hProj_eq]
      exact isQFDefinableIn_biUnion I fun p _ ↦ hloc_qf p
    · refine ⟨K_all, hK_all_pos, fun p hp g hg hev ↦ ?_⟩
      rw [hProj_eq] at hev
      have hev_sub : ∀ᶠ t : ℝ in 𝓝[>] 0,
          (fun i ↦ g i t) ∈ ⋃ q : I, LocSet q.val :=
        hev.mono fun t ht ↦ by
          obtain ⟨q, hqI, hmem⟩ := Set.mem_iUnion₂.mp ht
          exact Set.mem_iUnion.mpr ⟨⟨q, hqI⟩, hmem⟩
      obtain ⟨q, hq_ev⟩ := eventually_mem_exists_of_iUnion_isQF (ι := I)
        (fun q' ↦ hloc_qf q'.val) (fun i ↦ (hg i).toIsPuiseuxAtZero) hev_sub
      obtain ⟨y, hy_puis, hy_ev⟩ := hKp_puis q p hp g hg hq_ev
      have hdvd : p * Kp q ∣ p * K_all :=
        mul_dvd_mul_left p (Finset.dvd_prod_of_mem Kp (Finset.mem_univ q))
      exact ⟨y, fun l ↦ (hy_puis l).of_dvd hdvd (Nat.mul_pos hp hK_all_pos),
        hy_ev.mono fun t ht ↦ ⟨ht.1.1, ht.2⟩⟩

end Real
