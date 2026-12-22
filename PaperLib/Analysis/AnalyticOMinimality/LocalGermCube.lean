module

public import PaperLib.Analysis.AnalyticOMinimality.WeierstrassCube

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition

/-!
# Local Germ Decomposition Cube Elimination (Denef–van den Dries)

Implements Sub-lemma B (`FirstOrder.Language.exists_qf_local_germ_step`) of the Denef–van den Dries
inductive analytic cube projection elimination:

1. `exists_fin_closedBall_cover_unitCube`: compactness covering of `Real.unitCube L` by finitely
   many closed balls of pointwise positive radii.
2. `exists_qf_local_germ_step`: given `HasCubeElim m` and a finite system of analytic germs at
   `(0, 0)`, apply `Real.exists_denefDries_germ_decomp`, branch on the dominant coefficient of
   maximum absolute value (splitting via `anDiv`), cover the resulting compact ratio cube
   $[-1, 1]^L$, and apply `exists_qf_weierstrass_step` at each cover point to obtain a uniform
   quantifier-free elimination formula on any sufficiently small box around `(0, 0)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Filter Topology

namespace FirstOrder.Language

section LocalGermStep

attribute [local instance] anDivInvField anDivInvLinearOrder

/-- In any linearly ordered field, a nonempty finite tuple is either identically zero or has a
nonzero entry of maximum absolute value (with definite strict sign). -/
private lemma exists_dom_or_all_zero {M : Type*} [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    {K : ℕ} (hK : 0 < K) (a : Fin K → M) :
    (∀ k, a k = 0) ∨
      ∃ (l : Fin K) (b : Bool),
        (if b then 0 < a l ∧ ∀ k, -a l ≤ a k ∧ a k ≤ a l
         else a l < 0 ∧ ∀ k, a l ≤ a k ∧ a k ≤ -a l) := by
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image Finset.univ (fun k : Fin K ↦ |a k|)
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  rcases lt_trichotomy (a l) 0 with hneg | hzero | hpos
  · refine Or.inr ⟨l, false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hneg, fun k ↦ ?_⟩
    have hk : |a k| ≤ -a l := by simpa only [abs_of_neg hneg] using hl k (Finset.mem_univ k)
    have ⟨h1, h2⟩ := abs_le.mp hk
    exact ⟨by linarith, h2⟩
  · refine Or.inl fun k ↦ ?_
    have hk : |a k| ≤ 0 := by simpa only [hzero, abs_zero] using hl k (Finset.mem_univ k)
    exact abs_eq_zero.mp (le_antisymm hk (abs_nonneg _))
  · refine Or.inr ⟨l, true, ?_⟩
    simp only [↓reduceIte]
    refine ⟨hpos, fun k ↦ ?_⟩
    have hk : |a k| ≤ a l := by simpa only [abs_of_pos hpos] using hl k (Finset.mem_univ k)
    exact abs_le.mp hk

/-- Compactness covering of `Real.unitCube L` by finitely many closed balls of pointwise positive
radii. -/
lemma exists_fin_closedBall_cover_unitCube {L : ℕ} {r : (Fin L → ℝ) → ℝ}
    (hr : ∀ z ∈ Real.unitCube L, 0 < r z) :
    ∃ (S : Finset (Fin L → ℝ)), (∀ z ∈ S, z ∈ Real.unitCube L) ∧
      ∀ z ∈ Real.unitCube L, ∃ z₀ ∈ S, ∀ j, z₀ j - r z₀ ≤ z j ∧ z j ≤ z₀ j + r z₀ := by
  obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ := (isCompact_unitCube L).elim_finite_subcover_image
    (c := fun z ↦ Metric.ball z (r z)) (fun _ _ ↦ Metric.isOpen_ball)
    (fun z hz ↦ Set.mem_biUnion hz (Metric.mem_ball_self (hr z hz)))
  refine ⟨hS_fin.toFinset, fun z hz ↦ hS_sub (hS_fin.mem_toFinset.mp hz), fun z hz ↦ ?_⟩
  obtain ⟨z₀, hz₀, hball⟩ := Set.mem_iUnion₂.mp (hS_cov hz)
  have hcb : z ∈ Metric.closedBall z₀ (r z₀) := Metric.ball_subset_closedBall hball
  exact ⟨z₀, hS_fin.mem_toFinset.mpr hz₀, (mem_closedBall_pi_iff (hr z₀ (hS_sub hz₀)).le).mp hcb⟩

/-- Auxiliary QF guard asserting all terms `ts k` are zero. -/
private noncomputable def anAllZero {n K : ℕ}
    (ts : Fin K → anDivInvLang.Term (Fin n ⊕ Fin 0)) : anDivInvLang.Formula (Fin n) :=
  BoundedFormula.listInf ((List.finRange K).map fun k ↦ ts k =' anConst 0)

/-- Auxiliary QF guard asserting `ts l` dominates all `ts k` in absolute value with sign `b`. -/
private noncomputable def anDomSign {n K : ℕ}
    (ts : Fin K → anDivInvLang.Term (Fin n ⊕ Fin 0)) (l : Fin K) (b : Bool) :
    anDivInvLang.Formula (Fin n) :=
  if b then
    anLt (anConst 0) (ts l) ⊓
      BoundedFormula.listInf ((List.finRange K).map fun k ↦
        anLe (anNeg (ts l)) (ts k) ⊓ anLe (ts k) (ts l))
  else
    anLt (ts l) (anConst 0) ⊓
      BoundedFormula.listInf ((List.finRange K).map fun k ↦
        anLe (ts l) (ts k) ⊓ anLe (ts k) (anNeg (ts l)))

private lemma isQF_anAllZero {n K : ℕ} (ts : Fin K → anDivInvLang.Term (Fin n ⊕ Fin 0)) :
    (anAllZero ts).IsQF := by
  refine isQF_listInf fun φ hφ ↦ ?_
  rcases List.mem_map.mp hφ with ⟨k, _, rfl⟩
  exact isQF_equal _ _

private lemma isQF_anDomSign {n K : ℕ} (ts : Fin K → anDivInvLang.Term (Fin n ⊕ Fin 0))
    (l : Fin K) (b : Bool) : (anDomSign ts l b).IsQF := by
  dsimp only [anDomSign]
  cases b <;> refine BoundedFormula.IsQF.inf (isQF_anLt _ _) (isQF_listInf fun φ hφ ↦ ?_) <;>
    (rcases List.mem_map.mp hφ with ⟨k, _, rfl⟩
     exact BoundedFormula.IsQF.inf (isQF_anLe _ _) (isQF_anLe _ _))

private lemma realize_anAllZero_model (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {n K : ℕ} (ts : Fin K → anDivInvLang.Term (Fin n ⊕ Fin 0)) (u : Fin n → M) :
    Formula.Realize (anAllZero ts) u ↔
      ∀ k, (ts k).realize (Sum.elim u Fin.elim0) = 0 := by
  have h : ∀ xs : Fin 0 → M, BoundedFormula.Realize (anAllZero ts) u xs ↔
      ∀ k, (ts k).realize (Sum.elim u Fin.elim0) = 0 := fun xs ↦ by
    obtain rfl : xs = Fin.elim0 := Subsingleton.elim _ _
    simp only [anAllZero, BoundedFormula.realize_listInf, List.mem_map,
      List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
      BoundedFormula.realize_bdEqual, anDivInv_realize_anConst_zero]
  exact h _

private lemma realize_anDomSign_model (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {n K : ℕ} (ts : Fin K → anDivInvLang.Term (Fin n ⊕ Fin 0)) (l : Fin K) (b : Bool)
    (u : Fin n → M) :
    Formula.Realize (anDomSign ts l b) u ↔
      let v : Fin K → M := fun k ↦ (ts k).realize (Sum.elim u Fin.elim0)
      if b then 0 < v l ∧ ∀ k, -v l ≤ v k ∧ v k ≤ v l
      else v l < 0 ∧ ∀ k, v l ≤ v k ∧ v k ≤ -v l := by
  have h : ∀ xs : Fin 0 → M, BoundedFormula.Realize (anDomSign ts l b) u xs ↔
      let v : Fin K → M := fun k ↦ (ts k).realize (Sum.elim u Fin.elim0)
      if b then 0 < v l ∧ ∀ k, -v l ≤ v k ∧ v k ≤ v l
      else v l < 0 ∧ ∀ k, v l ≤ v k ∧ v k ≤ -v l := fun xs ↦ by
    obtain rfl : xs = Fin.elim0 := Subsingleton.elim _ _
    cases b <;>
      simp only [anDomSign, Bool.false_eq_true, ↓reduceIte,
        BoundedFormula.realize_inf, BoundedFormula.realize_listInf, List.mem_map,
        List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
        anDivInv_realize_anLt, anDivInv_realize_anLe, anDivInv_realize_anNeg,
        anDivInv_realize_anConst_zero]
  exact h _

private lemma realize_anDomSign_real {n K : ℕ}
    (ts : Fin K → anDivInvLang.Term (Fin n ⊕ Fin 0)) (l : Fin K) (b : Bool) (u : Fin n → ℝ) :
    Formula.Realize (anDomSign ts l b) u ↔
      let v : Fin K → ℝ := fun k ↦ (ts k).realize (Sum.elim u Fin.elim0)
      if b then 0 < v l ∧ ∀ k, -v l ≤ v k ∧ v k ≤ v l
      else v l < 0 ∧ ∀ k, v l ≤ v k ∧ v k ≤ -v l := by
  have h : ∀ xs : Fin 0 → ℝ, BoundedFormula.Realize (anDomSign ts l b) u xs ↔
      let v : Fin K → ℝ := fun k ↦ (ts k).realize (Sum.elim u Fin.elim0)
      if b then 0 < v l ∧ ∀ k, -v l ≤ v k ∧ v k ≤ v l
      else v l < 0 ∧ ∀ k, v l ≤ v k ∧ v k ≤ -v l := fun xs ↦ by
    obtain rfl : xs = Fin.elim0 := Subsingleton.elim _ _
    cases b <;>
      simp only [anDomSign, Bool.false_eq_true, ↓reduceIte,
        BoundedFormula.realize_inf, BoundedFormula.realize_listInf, List.mem_map,
        List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
        realize_anLt_real, realize_anLe_real, realize_anNeg_real, realize_anConst_real]
  exact h _

/-- Helper: scaling a point of `Real.unitCube (n + m)` by `ρ ∈ (0, r]` lands in
`Metric.closedBall (0, 0) r`. -/
private lemma mem_closedBall_zero_scaled {n m : ℕ} {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    {p : Fin (n + m) → ℝ} (hp : p ∈ Real.unitCube (n + m)) :
    ((fun i : Fin n ↦ ρ * p (Fin.castAdd m i)), (fun j : Fin m ↦ ρ * p (Fin.natAdd n j))) ∈
      Metric.closedBall ((0 : Fin n → ℝ), (0 : Fin m → ℝ)) r := by
  rw [Real.mem_unitCube_iff] at hp
  rw [← closedBall_prod_same]
  have hr : 0 ≤ r := hρ.le.trans hρr
  refine ⟨(mem_closedBall_pi_iff hr).mpr fun i ↦ ?_, (mem_closedBall_pi_iff hr).mpr fun j ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hp (Fin.castAdd m i)
    simp only [Pi.zero_apply, zero_sub, zero_add]
    exact ⟨by nlinarith, by nlinarith⟩
  · obtain ⟨h1, h2⟩ := hp (Fin.natAdd n j)
    simp only [Pi.zero_apply, zero_sub, zero_add]
    exact ⟨by nlinarith, by nlinarith⟩

/-- **Sub-lemma B (Local Germ Decomposition Step)**:
Assuming `HasCubeElim m`, any finite system of analytic functions at `(0, 0)` admits a positive
radius `ρ₀ > 0` such that for every `ρ ∈ (0, ρ₀]`, projecting out `v ∈ [-1, 1]^{m+1}` (scaling
`y = ρ • v`) over `u ∈ [-1, 1]^n` (scaling `x = ρ • u`) is uniformly equivalent to a
quantifier-free `anDivInvLang`-formula across all models of `anDivInvTheory`. -/
theorem exists_qf_local_germ_step {m : ℕ} (ih : HasCubeElim m)
    {n r₁ r₂ : ℕ}
    (f_eq : Fin r₁ → (Fin n → ℝ) × (Fin (m + 1) → ℝ) → ℝ)
    (f_pos : Fin r₂ → (Fin n → ℝ) × (Fin (m + 1) → ℝ) → ℝ)
    (hf_eq : ∀ α, AnalyticAt ℝ (f_eq α) (0, 0))
    (hf_pos : ∀ β, AnalyticAt ℝ (f_pos β) (0, 0)) :
    ∃ (ρ₀ : ℝ) (_ : 0 < ρ₀)
      (h_eq_on : ∀ α, AnalyticOnNhd ℝ (f_eq α)
        (Metric.closedBall 0 ρ₀ ×ˢ Metric.closedBall 0 ρ₀))
      (h_pos_on : ∀ β, AnalyticOnNhd ℝ (f_pos β)
        (Metric.closedBall 0 ρ₀ ×ˢ Metric.closedBall 0 ρ₀)),
      ∀ (ρ : ℝ) (hρ : 0 < ρ) (hρ_le : ρ ≤ ρ₀),
        ∃ ψ : anDivInvLang.Formula (Fin n), ψ.IsQF ∧
          ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (u : Fin n → M),
            InUnitCubeM M u →
            (Formula.Realize ψ u ↔
              ∃ v : Fin (m + 1) → M, InUnitCubeM M v ∧
                (∀ α, evalAn M (rescalePair 0 0 ρ ρ (f_eq α))
                  (analyticOnNhd_rescalePair hρ.le hρ.le
                    ((h_eq_on α).mono (Set.prod_mono
                      (Metric.closedBall_subset_closedBall hρ_le)
                      (Metric.closedBall_subset_closedBall hρ_le))))
                  (Fin.append u v) = 0) ∧
                (∀ β, 0 < evalAn M (rescalePair 0 0 ρ ρ (f_pos β))
                  (analyticOnNhd_rescalePair hρ.le hρ.le
                    ((h_pos_on β).mono (Set.prod_mono
                      (Metric.closedBall_subset_closedBall hρ_le)
                      (Metric.closedBall_subset_closedBall hρ_le))))
                  (Fin.append u v))) := by
  classical
  -- Step 1: Common analyticity radius for f_eq, f_pos
  have hall_an : ∀ᶠ q in 𝓝 ((0 : Fin n → ℝ), (0 : Fin (m + 1) → ℝ)),
      (∀ α, AnalyticAt ℝ (f_eq α) q) ∧ (∀ β, AnalyticAt ℝ (f_pos β) q) :=
    Filter.Eventually.and
      (Filter.eventually_all.mpr fun α ↦ (hf_eq α).eventually_analyticAt)
      (Filter.eventually_all.mpr fun β ↦ (hf_pos β).eventually_analyticAt)
  obtain ⟨r_base, hr_base, hsub_base⟩ := exists_closedBall_subset_of_mem_nhds hall_an
  -- Corner case: some f_pos β vanishes identically near (0, 0)
  by_cases hpos_zero : ∃ β, f_pos β =ᶠ[𝓝 ((0 : Fin n → ℝ), (0 : Fin (m + 1) → ℝ))] 0
  · obtain ⟨β₀, hβ₀⟩ := hpos_zero
    obtain ⟨r_z, hr_z, hsub_z⟩ := exists_closedBall_subset_of_mem_nhds hβ₀
    let ρ₀ := min r_base r_z
    have hρ₀ : 0 < ρ₀ := lt_min hr_base hr_z
    have h_eq_on : ∀ α, AnalyticOnNhd ℝ (f_eq α)
        (Metric.closedBall 0 ρ₀ ×ˢ Metric.closedBall 0 ρ₀) := fun α q hq ↦ by
      have hq' : q ∈ Metric.closedBall ((0 : Fin n → ℝ), (0 : Fin (m + 1) → ℝ)) r_base := by
        rw [← closedBall_prod_same]
        exact ⟨Metric.closedBall_subset_closedBall (min_le_left _ _) hq.1,
               Metric.closedBall_subset_closedBall (min_le_left _ _) hq.2⟩
      exact (hsub_base hq').1 α
    have h_pos_on : ∀ β, AnalyticOnNhd ℝ (f_pos β)
        (Metric.closedBall 0 ρ₀ ×ˢ Metric.closedBall 0 ρ₀) := fun β q hq ↦ by
      have hq' : q ∈ Metric.closedBall ((0 : Fin n → ℝ), (0 : Fin (m + 1) → ℝ)) r_base := by
        rw [← closedBall_prod_same]
        exact ⟨Metric.closedBall_subset_closedBall (min_le_left _ _) hq.1,
               Metric.closedBall_subset_closedBall (min_le_left _ _) hq.2⟩
      exact (hsub_base hq').2 β
    refine ⟨ρ₀, hρ₀, h_eq_on, h_pos_on, fun ρ hρ hρ_le ↦ ⟨⊥, BoundedFormula.IsQF.falsum, ?_⟩⟩
    intro M _ _ u hu
    simp only [Formula.Realize, BoundedFormula.realize_bot, false_iff, not_exists]
    intro v ⟨hv, _, hpos⟩
    have hβ := hpos β₀
    have hres0 : Set.EqOn (rescalePair 0 0 ρ ρ (f_pos β₀)) (fun _ ↦ 0)
        (Real.unitCube (n + (m + 1))) := fun p hp ↦ by
      have h0 : f_pos β₀ ((fun i ↦ ρ * p (Fin.castAdd (m + 1) i)),
          (fun j ↦ ρ * p (Fin.natAdd n j))) = 0 :=
        hsub_z (mem_closedBall_zero_scaled hρ (hρ_le.trans (min_le_right _ _)) hp)
      simpa only [rescalePair_apply, Pi.zero_apply, zero_add] using h0
    have huv := inUnitCubeM_append.mpr ⟨hu, hv⟩
    have hzero : evalAn M (rescalePair 0 0 ρ ρ (f_pos β₀))
        (analyticOnNhd_rescalePair hρ.le hρ.le
          ((h_pos_on β₀).mono (Set.prod_mono
            (Metric.closedBall_subset_closedBall hρ_le)
            (Metric.closedBall_subset_closedBall hρ_le)))) (Fin.append u v) = 0 := by
      rw [evalAn_congr_of_eqOn _ (fun _ _ ↦ analyticAt_const) hres0 M huv,
        evalAn_const 0 (fun _ _ ↦ analyticAt_const) M huv, map_zero]
    rw [hzero] at hβ
    exact lt_irrefl (0 : M) hβ
  -- Main case: every f_pos β has nonzero germ; filter nonzero f_eq α
  push Not at hpos_zero
  let NZEq := {α : Fin r₁ // ¬ f_eq α =ᶠ[𝓝 ((0 : Fin n → ℝ), (0 : Fin (m + 1) → ℝ))] 0}
  let r₁' : ℕ := Fintype.card NZEq
  let eNZ : Fin r₁' ≃ NZEq := (Fintype.equivFin NZEq).symm
  -- Germ decomposition for each nonzero f_eq and each f_pos
  choose K_eq hK_eq a_eq u_eq ha_eq_an hu_eq_an hfac_eq hnz_eq using
    fun α' : Fin r₁' ↦ Real.exists_denefDries_germ_decomp (hf_eq (eNZ α').val) (eNZ α').property
  choose K_pos hK_pos a_pos u_pos ha_pos_an hu_pos_an hfac_pos hnz_pos using
    fun β : Fin r₂ ↦ Real.exists_denefDries_germ_decomp (hf_pos β) (hpos_zero β)
  -- Common radius r_dec where locally-zero f_eq vanish, a/u are analytic, and factorizations hold
  have hnhds_dec : ∀ᶠ q in 𝓝 ((0 : Fin n → ℝ), (0 : Fin (m + 1) → ℝ)),
      (∀ α : Fin r₁, f_eq α =ᶠ[𝓝 ((0 : Fin n → ℝ), (0 : Fin (m + 1) → ℝ))] 0 →
        f_eq α q = 0) ∧
      (∀ α' k, AnalyticAt ℝ (a_eq α' k) q.1 ∧ AnalyticAt ℝ (u_eq α' k) q) ∧
      (∀ β k, AnalyticAt ℝ (a_pos β k) q.1 ∧ AnalyticAt ℝ (u_pos β k) q) ∧
      (∀ α', f_eq (eNZ α').val q = ∑ k : Fin (K_eq α'), a_eq α' k q.1 * u_eq α' k q) ∧
      (∀ β, f_pos β q = ∑ k : Fin (K_pos β), a_pos β k q.1 * u_pos β k q) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and ?_
      (Filter.Eventually.and ?_ ?_)))
    · refine Filter.eventually_all.mpr fun α ↦ ?_
      by_cases hz : f_eq α =ᶠ[𝓝 ((0 : Fin n → ℝ), (0 : Fin (m + 1) → ℝ))] 0
      · filter_upwards [hz] with q hq _; exact hq
      · exact Filter.Eventually.of_forall fun _ h ↦ (hz h).elim
    · refine Filter.eventually_all.mpr fun α' ↦ Filter.eventually_all.mpr fun k ↦
        Filter.Eventually.and
          (continuous_fst.continuousAt.eventually (ha_eq_an α' k).eventually_analyticAt)
          (hu_eq_an α' k).eventually_analyticAt
    · refine Filter.eventually_all.mpr fun β ↦ Filter.eventually_all.mpr fun k ↦
        Filter.Eventually.and
          (continuous_fst.continuousAt.eventually (ha_pos_an β k).eventually_analyticAt)
          (hu_pos_an β k).eventually_analyticAt
    · exact Filter.eventually_all.mpr hfac_eq
    · exact Filter.eventually_all.mpr hfac_pos
  obtain ⟨r_dec, hr_dec, hsub_dec⟩ := exists_closedBall_subset_of_mem_nhds hnhds_dec
  -- Index type for auxiliary ratio variables and branch choices
  let AuxIdx := (Σ α' : Fin r₁', Fin (K_eq α')) ⊕ (Σ β : Fin r₂, Fin (K_pos β))
  let L : ℕ := Fintype.card AuxIdx
  let eL : AuxIdx ≃ Fin L := Fintype.equivFin AuxIdx
  let Branch := ((α' : Fin r₁') → Option (Fin (K_eq α') × Bool)) ×
    ((β : Fin r₂) → Fin (K_pos β) × Bool)
  -- For each branch σ, define H_eq_σ / H_pos_σ, apply Sub-lemma A at every z₀, and cover unitCube L
  let H_eq_raw : (σ : Branch) → (α' : Fin r₁') → (σ.1 α').isSome →
      (Fin (n + L) → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun σ α' hs p ↦
    let l := ((σ.1 α').get hs).1
    ∑ k : Fin (K_eq α'),
      (if k = l then 1 else p.1 (Fin.natAdd n (eL (Sum.inl ⟨α', k⟩)))) *
        u_eq α' k (fun i ↦ p.1 (Fin.castAdd L i), p.2)
  let H_pos_raw : (σ : Branch) → Fin r₂ →
      (Fin (n + L) → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun σ β p ↦
    let lb := σ.2 β
    (if lb.2 then (1 : ℝ) else -1) *
      ∑ k : Fin (K_pos β),
        (if k = lb.1 then 1 else p.1 (Fin.natAdd n (eL (Sum.inr ⟨β, k⟩)))) *
          u_pos β k (fun i ↦ p.1 (Fin.castAdd L i), p.2)
  have hbranch_data : ∀ σ : Branch,
      let ActEq := {α' : Fin r₁' // (σ.1 α').isSome}
      let eA : Fin (Fintype.card ActEq) ≃ ActEq := (Fintype.equivFin ActEq).symm
      let H_eq_σ : Fin (Fintype.card ActEq) → (Fin (n + L) → ℝ) × (Fin (m + 1) → ℝ) → ℝ :=
        fun α'' ↦ H_eq_raw σ (eA α'').val (eA α'').property
      let H_pos_σ : Fin r₂ → (Fin (n + L) → ℝ) × (Fin (m + 1) → ℝ) → ℝ := H_pos_raw σ
      ∃ (S : Finset (Fin L → ℝ)) (η ε₀ : (Fin L → ℝ) → ℝ) (ρ_σ : ℝ),
        0 < ρ_σ ∧
        (∀ z₀ ∈ S, z₀ ∈ Real.unitCube L ∧ 0 < η z₀ ∧ 0 < ε₀ z₀ ∧
          ρ_σ ≤ η z₀ ∧ ρ_σ ≤ ε₀ z₀) ∧
        (∀ z ∈ Real.unitCube L, ∃ z₀ ∈ S, ∀ j, z₀ j - η z₀ ≤ z j ∧ z j ≤ z₀ j + η z₀) ∧
        (∀ z₀ ∈ S, ∀ (hη : 0 < η z₀),
          ∃ (h_eq_on : ∀ α'', AnalyticOnNhd ℝ (H_eq_σ α'')
              (Metric.closedBall (Fin.append 0 z₀) (η z₀) ×ˢ Metric.closedBall 0 (ε₀ z₀)))
            (h_pos_on : ∀ β, AnalyticOnNhd ℝ (H_pos_σ β)
              (Metric.closedBall (Fin.append 0 z₀) (η z₀) ×ˢ Metric.closedBall 0 (ε₀ z₀))),
            ∀ (ε : ℝ) (hε : 0 < ε) (hε_le : ε ≤ ε₀ z₀),
              ∃ ψ : anDivInvLang.Formula (Fin (n + L)), ψ.IsQF ∧
                ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
                  (w : Fin (n + L) → M),
                  InUnitCubeM M w →
                  (Formula.Realize ψ w ↔
                    ∃ v : Fin (m + 1) → M, InUnitCubeM M v ∧
                      (∀ α'', evalAn M (rescalePair (Fin.append 0 z₀) 0 (η z₀) ε (H_eq_σ α''))
                        (analyticOnNhd_rescalePair hη.le hε.le
                          ((h_eq_on α'').mono (Set.prod_mono le_rfl
                            (Metric.closedBall_subset_closedBall hε_le))))
                        (Fin.append w v) = 0) ∧
                      (∀ β, 0 < evalAn M (rescalePair (Fin.append 0 z₀) 0 (η z₀) ε (H_pos_σ β))
                        (analyticOnNhd_rescalePair hη.le hε.le
                          ((h_pos_on β).mono (Set.prod_mono le_rfl
                            (Metric.closedBall_subset_closedBall hε_le))))
                        (Fin.append w v)))) := by
    intro σ ActEq eA H_eq_σ H_pos_σ
    have hpt : ∀ z₀ : Fin L → ℝ,
        ∃ (η : ℝ) (hη : 0 < η) (ε₀ : ℝ) (_ : 0 < ε₀)
          (h_eq_on : ∀ α'', AnalyticOnNhd ℝ (H_eq_σ α'')
            (Metric.closedBall (Fin.append 0 z₀) η ×ˢ Metric.closedBall 0 ε₀))
          (h_pos_on : ∀ β, AnalyticOnNhd ℝ (H_pos_σ β)
            (Metric.closedBall (Fin.append 0 z₀) η ×ˢ Metric.closedBall 0 ε₀)),
          ∀ (ε : ℝ) (hε : 0 < ε) (hε_le : ε ≤ ε₀),
            ∃ ψ : anDivInvLang.Formula (Fin (n + L)), ψ.IsQF ∧
              ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
                (w : Fin (n + L) → M),
                InUnitCubeM M w →
                (Formula.Realize ψ w ↔
                  ∃ v : Fin (m + 1) → M, InUnitCubeM M v ∧
                    (∀ α'', evalAn M (rescalePair (Fin.append 0 z₀) 0 η ε (H_eq_σ α''))
                      (analyticOnNhd_rescalePair hη.le hε.le
                        ((h_eq_on α'').mono (Set.prod_mono le_rfl
                          (Metric.closedBall_subset_closedBall hε_le))))
                      (Fin.append w v) = 0) ∧
                    (∀ β, 0 < evalAn M (rescalePair (Fin.append 0 z₀) 0 η ε (H_pos_σ β))
                      (analyticOnNhd_rescalePair hη.le hε.le
                        ((h_pos_on β).mono (Set.prod_mono le_rfl
                          (Metric.closedBall_subset_closedBall hε_le))))
                      (Fin.append w v))) := by
      intro z₀
      have hproj_an : AnalyticAt ℝ
          (fun p : (Fin (n + L) → ℝ) × (Fin (m + 1) → ℝ) ↦
            ((fun i : Fin n ↦ p.1 (Fin.castAdd L i)), p.2))
          (Fin.append 0 z₀, 0) := by
        refine AnalyticAt.prod ?_ analyticAt_snd
        rw [analyticAt_pi_iff]
        intro i
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + L) ↦ ℝ)
          (Fin.castAdd L i)).analyticAt _).comp analyticAt_fst
      have hproj_eq : ((fun i : Fin n ↦ (Fin.append (0 : Fin n → ℝ) z₀) (Fin.castAdd L i)),
          (0 : Fin (m + 1) → ℝ)) = (0, 0) :=
        Prod.ext (funext fun i ↦ by simp) rfl
      have hHeq_an : ∀ α'', AnalyticAt ℝ (H_eq_σ α'') (Fin.append 0 z₀, 0) := fun α'' ↦ by
        refine Finset.univ.analyticAt_fun_sum fun k _ ↦ AnalyticAt.mul ?_ ?_
        · split_ifs
          · exact analyticAt_const
          · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + L) ↦ ℝ)
              _).analyticAt _).comp analyticAt_fst
        · exact (hu_eq_an (eA α'').val k).comp_of_eq hproj_an hproj_eq
      have hHpos_an : ∀ β, AnalyticAt ℝ (H_pos_σ β) (Fin.append 0 z₀, 0) := fun β ↦ by
        refine AnalyticAt.mul analyticAt_const (Finset.univ.analyticAt_fun_sum fun k _ ↦
          AnalyticAt.mul ?_ ?_)
        · split_ifs
          · exact analyticAt_const
          · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + L) ↦ ℝ)
              _).analyticAt _).comp analyticAt_fst
        · exact (hu_pos_an β k).comp_of_eq hproj_an hproj_eq
      have hHeq_nz : ∀ α'', ¬ (fun y ↦ H_eq_σ α'' (Fin.append 0 z₀, y)) =ᶠ[𝓝 0] 0 := fun α'' ↦ by
        let α' := (eA α'').val
        let l := ((σ.1 α').get (eA α'').property).1
        let z' : Fin (K_eq α') → ℝ := fun k ↦ if k = l then 1 else z₀ (eL (Sum.inl ⟨α', k⟩))
        have hslice : (fun y ↦ H_eq_σ α'' (Fin.append 0 z₀, y)) =
            fun y ↦ ∑ k : Fin (K_eq α'), z' k * u_eq α' k (0, y) := by
          ext y
          dsimp only [H_eq_σ, H_eq_raw]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have h0 : (fun i : Fin n ↦ (Fin.append (0 : Fin n → ℝ) z₀) (Fin.castAdd L i)) = 0 := by
            ext i; simp
          simp only [z', Fin.append_right, h0]; rfl
        rw [hslice]
        exact hnz_eq α' l z' (by simp [z'])
      have hHpos_nz : ∀ β, ¬ (fun y ↦ H_pos_σ β (Fin.append 0 z₀, y)) =ᶠ[𝓝 0] 0 := fun β ↦ by
        let lb := σ.2 β
        let z' : Fin (K_pos β) → ℝ := fun k ↦ if k = lb.1 then 1 else z₀ (eL (Sum.inr ⟨β, k⟩))
        have hslice : (fun y ↦ H_pos_σ β (Fin.append 0 z₀, y)) =
            fun y ↦ (if lb.2 then (1 : ℝ) else -1) *
              ∑ k : Fin (K_pos β), z' k * u_pos β k (0, y) := by
          ext y
          dsimp only [H_pos_σ, H_pos_raw]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have h0 : (fun i : Fin n ↦ (Fin.append (0 : Fin n → ℝ) z₀) (Fin.castAdd L i)) = 0 := by
            ext i; simp
          simp only [z', Fin.append_right, h0]; rfl
        rw [hslice]
        intro h0
        apply hnz_pos β lb.1 z' (by simp [z'])
        filter_upwards [h0] with y hy
        have hsgn : (if lb.2 then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
        exact (mul_eq_zero.mp hy).resolve_left hsgn
      exact exists_qf_weierstrass_step ih (Fin.append 0 z₀) H_eq_σ H_pos_σ
        hHeq_an hHpos_an hHeq_nz hHpos_nz
    choose η hη ε₀ hε₀ h_eq_on h_pos_on hstep using hpt
    obtain ⟨S, hS_mem, hS_cov⟩ := exists_fin_closedBall_cover_unitCube (fun z _ ↦ hη z)
    let ρ_σ : ℝ := S.fold min 1 (fun z₀ ↦ min (η z₀) (ε₀ z₀))
    have hρ_σ_pos : 0 < ρ_σ := finset_fold_min_pos S fun z₀ _ ↦ lt_min (hη z₀) (hε₀ z₀)
    have hρ_σ_le : ∀ z₀ ∈ S, ρ_σ ≤ min (η z₀) (ε₀ z₀) := fun z₀ hz₀ ↦
      finset_fold_min_le S _ hz₀
    refine ⟨S, η, ε₀, ρ_σ, hρ_σ_pos, fun z₀ hz₀ ↦
      ⟨hS_mem z₀ hz₀, hη z₀, hε₀ z₀, (hρ_σ_le z₀ hz₀).trans (min_le_left _ _),
        (hρ_σ_le z₀ hz₀).trans (min_le_right _ _)⟩,
      hS_cov, fun z₀ _ _ ↦ ⟨h_eq_on z₀, h_pos_on z₀, hstep z₀⟩⟩
  choose S_br η_br ε₀_br ρ_br hρ_br_pos hS_br_prop hS_br_cov hbr_step using hbranch_data
  -- Global radius ρ₀ ≤ min(r_base, r_dec, min_σ ρ_br σ)
  let ρ_all_br : ℝ := Finset.univ.fold min 1 ρ_br
  have hρ_all_pos : 0 < ρ_all_br := finset_fold_min_pos Finset.univ fun σ _ ↦ hρ_br_pos σ
  have hρ_all_le : ∀ σ : Branch, ρ_all_br ≤ ρ_br σ := fun σ ↦
    finset_fold_min_le Finset.univ ρ_br (Finset.mem_univ σ)
  let ρ₀ : ℝ := min (min r_base r_dec) ρ_all_br
  have hρ₀ : 0 < ρ₀ := lt_min (lt_min hr_base hr_dec) hρ_all_pos
  have hρ₀_base : ρ₀ ≤ r_base := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₀_dec : ρ₀ ≤ r_dec := (min_le_left _ _).trans (min_le_right _ _)
  have h_eq_on : ∀ α, AnalyticOnNhd ℝ (f_eq α)
      (Metric.closedBall 0 ρ₀ ×ˢ Metric.closedBall 0 ρ₀) := fun α q hq ↦ by
    have hq' : q ∈ Metric.closedBall ((0 : Fin n → ℝ), (0 : Fin (m + 1) → ℝ)) r_base := by
      rw [← closedBall_prod_same]
      exact ⟨Metric.closedBall_subset_closedBall hρ₀_base hq.1,
             Metric.closedBall_subset_closedBall hρ₀_base hq.2⟩
    exact (hsub_base hq').1 α
  have h_pos_on : ∀ β, AnalyticOnNhd ℝ (f_pos β)
      (Metric.closedBall 0 ρ₀ ×ˢ Metric.closedBall 0 ρ₀) := fun β q hq ↦ by
    have hq' : q ∈ Metric.closedBall ((0 : Fin n → ℝ), (0 : Fin (m + 1) → ℝ)) r_base := by
      rw [← closedBall_prod_same]
      exact ⟨Metric.closedBall_subset_closedBall hρ₀_base hq.1,
             Metric.closedBall_subset_closedBall hρ₀_base hq.2⟩
    exact (hsub_base hq').2 β
  refine ⟨ρ₀, hρ₀, h_eq_on, h_pos_on, ?_⟩
  -- Fix any ρ ∈ (0, ρ₀] and construct the QF formula ψ
  intro ρ hρ hρ_le
  have hρ_dec : ρ ≤ r_dec := hρ_le.trans hρ₀_dec
  have hf_eq_res : ∀ α, AnalyticOnNhd ℝ (rescalePair 0 0 ρ ρ (f_eq α))
      (Real.unitCube (n + (m + 1))) := fun α ↦
    analyticOnNhd_rescalePair hρ.le hρ.le
      ((h_eq_on α).mono (Set.prod_mono
        (Metric.closedBall_subset_closedBall hρ_le)
        (Metric.closedBall_subset_closedBall hρ_le)))
  have hf_pos_res : ∀ β, AnalyticOnNhd ℝ (rescalePair 0 0 ρ ρ (f_pos β))
      (Real.unitCube (n + (m + 1))) := fun β ↦
    analyticOnNhd_rescalePair hρ.le hρ.le
      ((h_pos_on β).mono (Set.prod_mono
        (Metric.closedBall_subset_closedBall hρ_le)
        (Metric.closedBall_subset_closedBall hρ_le)))
  -- Rescaled coefficient functions aEqRes, aPosRes on unitCube n
  let aEqRes : (α' : Fin r₁') → Fin (K_eq α') → (Fin n → ℝ) → ℝ :=
    fun α' k u ↦ a_eq α' k (fun i ↦ ρ * u i)
  let aPosRes : (β : Fin r₂) → Fin (K_pos β) → (Fin n → ℝ) → ℝ :=
    fun β k u ↦ a_pos β k (fun i ↦ ρ * u i)
  have hscale_an : ∀ u : Fin n → ℝ, AnalyticAt ℝ (fun u' : Fin n → ℝ ↦ fun i ↦ ρ * u' i) u :=
    fun u ↦ by
      rw [analyticAt_pi_iff]
      intro i
      exact analyticAt_const.mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).analyticAt u)
  have hscale_mem : ∀ u ∈ Real.unitCube n,
      ((fun i ↦ ρ * u i), (0 : Fin (m + 1) → ℝ)) ∈
        Metric.closedBall ((0 : Fin n → ℝ), (0 : Fin (m + 1) → ℝ)) r_dec := fun u hu ↦ by
    rw [Real.mem_unitCube_iff] at hu
    rw [← closedBall_prod_same]
    refine ⟨(mem_closedBall_pi_iff hr_dec.le).mpr fun i ↦ ?_,
            Metric.mem_closedBall_self hr_dec.le⟩
    obtain ⟨h1, h2⟩ := hu i
    simp only [Pi.zero_apply, zero_sub, zero_add]
    exact ⟨by nlinarith, by nlinarith⟩
  have haEqRes_an : ∀ α' k, AnalyticOnNhd ℝ (aEqRes α' k) (Real.unitCube n) := fun α' k u hu ↦ by
    have ha : AnalyticAt ℝ (a_eq α' k) (fun i ↦ ρ * u i) :=
      ((hsub_dec (hscale_mem u hu)).2.1 α' k).1
    exact ha.comp (hscale_an u)
  have haPosRes_an : ∀ β k, AnalyticOnNhd ℝ (aPosRes β k) (Real.unitCube n) := fun β k u hu ↦ by
    have ha : AnalyticAt ℝ (a_pos β k) (fun i ↦ ρ * u i) :=
      ((hsub_dec (hscale_mem u hu)).2.2.1 β k).1
    exact ha.comp (hscale_an u)
  -- Terms for aEqRes, aPosRes in Fin n ⊕ Fin 0 and Fin n
  let varsN : Fin n → anDivInvLang.Term (Fin n ⊕ Fin 0) := fun i ↦ Term.var (Sum.inl i)
  let varsN' : Fin n → anDivInvLang.Term (Fin n) := fun i ↦ Term.var i
  let aEqT : (α' : Fin r₁') → Fin (K_eq α') → anDivInvLang.Term (Fin n ⊕ Fin 0) :=
    fun α' k ↦ anAnalyticFun (aEqRes α' k) (haEqRes_an α' k) varsN
  let aPosT : (β : Fin r₂) → Fin (K_pos β) → anDivInvLang.Term (Fin n ⊕ Fin 0) :=
    fun β k ↦ anAnalyticFun (aPosRes β k) (haPosRes_an β k) varsN
  -- Branch guard formula and quotient terms for each branch σ
  let branchGuard : Branch → anDivInvLang.Formula (Fin n) := fun σ ↦
    BoundedFormula.listInf ((List.finRange r₁').map fun α' ↦
      match σ.1 α' with
      | none => anAllZero (aEqT α')
      | some (l, b) => anDomSign (aEqT α') l b) ⊓
    BoundedFormula.listInf ((List.finRange r₂).map fun β ↦
      anDomSign (aPosT β) (σ.2 β).1 (σ.2 β).2)
  have isQF_branchGuard : ∀ σ, (branchGuard σ).IsQF := fun σ ↦ by
    refine BoundedFormula.IsQF.inf (isQF_listInf fun φ hφ ↦ ?_) (isQF_listInf fun φ hφ ↦ ?_)
    · rcases List.mem_map.mp hφ with ⟨α', _, rfl⟩
      cases σ.1 α' with
      | none => exact isQF_anAllZero _
      | some lb => exact isQF_anDomSign _ lb.1 lb.2
    · rcases List.mem_map.mp hφ with ⟨β, _, rfl⟩
      exact isQF_anDomSign _ _ _
  let qTerm0_raw : Branch → AuxIdx → anDivInvLang.Term (Fin n) := fun σ x ↦
    match x with
    | Sum.inl ⟨α', k⟩ =>
        match σ.1 α' with
        | none => anConst 0
        | some (l, _) => anDiv (anAnalyticFun (aEqRes α' k) (haEqRes_an α' k) varsN')
            (anAnalyticFun (aEqRes α' l) (haEqRes_an α' l) varsN')
    | Sum.inr ⟨β, k⟩ =>
        anDiv (anAnalyticFun (aPosRes β k) (haPosRes_an β k) varsN')
          (anAnalyticFun (aPosRes β (σ.2 β).1) (haPosRes_an β (σ.2 β).1) varsN')
  let qTerm0 : Branch → Fin L → anDivInvLang.Term (Fin n) := fun σ idx ↦
    qTerm0_raw σ (eL.symm idx)
  have hqTerm0_eL : ∀ σ x, qTerm0 σ (eL x) = qTerm0_raw σ x := fun σ x ↦
    congrArg (qTerm0_raw σ) (eL.symm_apply_apply x)
  let qTerm : Branch → Fin L → anDivInvLang.Term (Fin n ⊕ Fin 0) :=
    fun σ idx ↦ (qTerm0 σ idx).relabel Sum.inl
  -- For each branch σ and cover point z₀ ∈ S_br σ, instantiate Sub-lemma A at ε = ρ
  have hpiece : ∀ (σ : Branch) (z₀ : {z // z ∈ S_br σ}),
      ∃ φ : anDivInvLang.Formula (Fin n), φ.IsQF ∧
        ∀ (M : Type) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (u : Fin n → M),
          InUnitCubeM M u →
          Formula.Realize (branchGuard σ) u →
          InClosedBoxM M z₀.val (η_br σ z₀.val) (fun idx ↦ (qTerm0 σ idx).realize u) →
          (Formula.Realize φ u ↔
            ∃ v : Fin (m + 1) → M, InUnitCubeM M v ∧
              (∀ α, evalAn M (rescalePair 0 0 ρ ρ (f_eq α)) (hf_eq_res α)
                (Fin.append u v) = 0) ∧
              (∀ β, 0 < evalAn M (rescalePair 0 0 ρ ρ (f_pos β)) (hf_pos_res β)
                (Fin.append u v))) := by
    intro σ ⟨z₀, hz₀⟩
    obtain ⟨_, hη_pos, _, hρ_le_η, hρ_le_ε⟩ := hS_br_prop σ z₀ hz₀
    have hρ_le_ε' : ρ ≤ ε₀_br σ z₀ := (hρ_le.trans (min_le_right _ _)).trans
      ((hρ_all_le σ).trans hρ_le_ε)
    have hρ_le_η' : ρ ≤ η_br σ z₀ := (hρ_le.trans (min_le_right _ _)).trans
      ((hρ_all_le σ).trans hρ_le_η)
    obtain ⟨hHeq_on, hHpos_on, hstep⟩ := hbr_step σ z₀ hz₀ hη_pos
    obtain ⟨ψW, hψW_qf, hψW_iff⟩ := hstep ρ hρ hρ_le_ε'
    let subT : Fin (n + L) → anDivInvLang.Term (Fin n) :=
      Fin.append (fun i ↦ anMul (anConst (ρ / η_br σ z₀)) (Term.var i))
        (fun idx ↦ anMul (anConst (η_br σ z₀)⁻¹) (anSub (qTerm0 σ idx) (anConst (z₀ idx))))
    let φ : anDivInvLang.Formula (Fin n) := ψW.subst subT
    refine ⟨φ, isQF_subst hψW_qf subT, fun M _ _ u hu hguard hbox ↦ ?_⟩
    have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
    let wM : Fin (n + L) → M := fun idx ↦ (subT idx).realize u
    have hwM_cube : InUnitCubeM M wM := by
      have hratio_le : anConstHom M (ρ / η_br σ z₀) ≤ 1 := by
        rw [← map_one (anConstHom M)]
        exact anConstHom_mono M ((div_le_one hη_pos).mpr hρ_le_η')
      have hratio_nn : (0 : M) ≤ anConstHom M (ρ / η_br σ z₀) := by
        rw [← map_zero (anConstHom M)]
        exact anConstHom_mono M (div_nonneg hρ.le hη_pos.le)
      have hq_cube : InUnitCubeM M (fun idx ↦ anConstHom M (η_br σ z₀)⁻¹ *
          ((qTerm0 σ idx).realize u - anConstHom M (z₀ idx))) :=
        mem_unitCube_of_closedBox_affine hη_pos hbox
      intro idx
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · simp only [wM, subT, Fin.append_left, anDivInv_realize_anMul, anDivInv_realize_anConst,
          Term.realize]
        obtain ⟨hlo, hhi⟩ := hu i
        have h1 : -(anConstHom M (ρ / η_br σ z₀)) ≤ anConstHom M (ρ / η_br σ z₀) * u i := by
          simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hlo hratio_nn
        have h2 : anConstHom M (ρ / η_br σ z₀) * u i ≤ anConstHom M (ρ / η_br σ z₀) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hhi hratio_nn
        exact ⟨by linarith, by linarith⟩
      · simpa only [wM, subT, Fin.append_right, anDivInv_realize_anMul, anDivInv_realize_anSub,
          anDivInv_realize_anConst] using hq_cube j
    have hφ_real : Formula.Realize φ u ↔ Formula.Realize ψW wM := by
      simpa only [φ, Formula.Realize, wM] using
        BoundedFormula.realize_subst (φ := ψW) (tf := subT) (v := u) (xs := default)
    rw [hφ_real, hψW_iff M wM hwM_cube]
    let ActEq := {α' : Fin r₁' // (σ.1 α').isSome}
    let eA : Fin (Fintype.card ActEq) ≃ ActEq := (Fintype.equivFin ActEq).symm
    let H_eq_σ : Fin (Fintype.card ActEq) → (Fin (n + L) → ℝ) × (Fin (m + 1) → ℝ) → ℝ :=
      fun α'' ↦ H_eq_raw σ (eA α'').val (eA α'').property
    let H_pos_σ : Fin r₂ → (Fin (n + L) → ℝ) × (Fin (m + 1) → ℝ) → ℝ := H_pos_raw σ
    -- Prepare terms in Fin (n + (m + 1)) for universal transfer of the factorization
    let varsUV : Fin (n + (m + 1)) → anDivInvLang.Term (Fin (n + (m + 1)) ⊕ Fin 0) :=
      fun idx ↦ Term.var (Sum.inl idx)
    let liftV : Fin (m + 1) → anDivInvLang.Term (Fin (n + (m + 1)) ⊕ Fin 0) :=
      fun j ↦ Term.var (Sum.inl (Fin.natAdd n j))
    let liftSub : Fin (n + L) → anDivInvLang.Term (Fin (n + (m + 1)) ⊕ Fin 0) :=
      fun idx ↦ (subT idx).relabel (fun i ↦ Sum.inl (Fin.castAdd (m + 1) i))
    let wvTerms : Fin ((n + L) + (m + 1)) → anDivInvLang.Term (Fin (n + (m + 1)) ⊕ Fin 0) :=
      Fin.append liftSub liftV
    let guardUV : anDivInvLang.Formula (Fin (n + (m + 1))) :=
      BoundedFormula.relabel (fun i ↦ Sum.inl (Fin.castAdd (m + 1) i)) (branchGuard σ)
    let qTermsUV : Fin L → anDivInvLang.Term (Fin (n + (m + 1)) ⊕ Fin 0) :=
      fun idx ↦ (qTerm0 σ idx).relabel (fun i ↦ Sum.inl (Fin.castAdd (m + 1) i))
    let premUV : anDivInvLang.Formula (Fin (n + (m + 1))) :=
      anInCube varsUV ⊓ guardUV ⊓ anInClosedBox z₀ (η_br σ z₀) qTermsUV
    have hprem_qf : premUV.IsQF := BoundedFormula.IsQF.inf
      (BoundedFormula.IsQF.inf (isQF_anInCube _) ((isQF_branchGuard σ).relabel _))
      (isQF_anInClosedBox _ _ _)
    have hprem_M : ∀ v : Fin (m + 1) → M, InUnitCubeM M v →
        Formula.Realize premUV (Fin.append u v) := fun v hv ↦ by
      simp only [premUV, Formula.Realize, BoundedFormula.realize_inf, anDivInv_realize_anInCube,
        guardUV, anDivInv_realize_anInClosedBox, varsUV, Term.realize, Sum.elim_inl]
      have hqUV : ∀ (xs : Fin 0 → M) (idx : Fin L),
          (qTermsUV idx).realize (Sum.elim (Fin.append u v) xs) = (qTerm0 σ idx).realize u :=
        fun xs idx ↦ by
          simp only [qTermsUV, Term.realize_relabel]
          congr 1; ext i; simp
      have hgrUV : ∀ xs : Fin 0 → M, BoundedFormula.Realize
          (BoundedFormula.relabel
            (fun i ↦ (Sum.inl (Fin.castAdd (m + 1) i) : Fin (n + (m + 1)) ⊕ Fin 0))
            (branchGuard σ))
          (Fin.append u v) xs ↔ Formula.Realize (branchGuard σ) u := fun xs ↦ by
        rw [BoundedFormula.realize_relabel]
        exact iff_of_eq (congrArg₂ (BoundedFormula.Realize (branchGuard σ))
          (funext fun i ↦ by simp) (Subsingleton.elim _ _))
      simp only [hqUV, hgrUV]
      exact ⟨⟨inUnitCubeM_append.mpr ⟨hu, hv⟩, hguard⟩, hbox⟩
    have hwv_M : ∀ (v : Fin (m + 1) → M) (xs : Fin 0 → M),
        (fun idx ↦ (wvTerms idx).realize (Sum.elim (Fin.append u v) xs)) =
          Fin.append wM v := fun v xs ↦ by
      ext idx
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · simp only [wvTerms, Fin.append_left, liftSub, Term.realize_relabel, wM]
        congr 1; ext a; simp
      · simp [wvTerms, liftV]
    -- Helper: extract real-model properties from premUV holding at pR
    have hprem_real : ∀ pR : Fin (n + (m + 1)) → ℝ, Formula.Realize premUV pR →
        let uR : Fin n → ℝ := fun i ↦ pR (Fin.castAdd (m + 1) i)
        let vR : Fin (m + 1) → ℝ := fun j ↦ pR (Fin.natAdd n j)
        pR ∈ Real.unitCube (n + (m + 1)) ∧ uR ∈ Real.unitCube n ∧
        ((fun i ↦ ρ * uR i), (fun j ↦ ρ * vR j)) ∈
          Metric.closedBall ((0 : Fin n → ℝ), (0 : Fin (m + 1) → ℝ)) r_dec ∧
        Formula.Realize (branchGuard σ) uR ∧
        (∀ xs : Fin 0 → ℝ, (fun idx ↦ (wvTerms idx).realize (Sum.elim pR xs)) ∈
          Real.unitCube ((n + L) + (m + 1))) ∧
        (∀ (xs : Fin 0 → ℝ) (i : Fin n),
          η_br σ z₀ * (liftSub (Fin.castAdd L i)).realize (Sum.elim pR xs) = ρ * uR i) ∧
        (∀ (xs : Fin 0 → ℝ) (idx : Fin L),
          z₀ idx + η_br σ z₀ * (liftSub (Fin.natAdd n idx)).realize (Sum.elim pR xs) =
            (qTerm0 σ idx).realize uR) := by
      intro pR hpR
      simp only [premUV, Formula.Realize, BoundedFormula.realize_inf, realize_anInCube_real,
        guardUV, realize_anInClosedBox_real, varsUV, Term.realize, Sum.elim_inl] at hpR
      obtain ⟨⟨hpR_cube, hgrR⟩, hboxR⟩ := hpR
      have huR_cube : (fun i ↦ pR (Fin.castAdd (m + 1) i)) ∈ Real.unitCube n :=
        Real.mem_unitCube_iff.mpr fun i ↦
          (Real.mem_unitCube_iff.mp hpR_cube) (Fin.castAdd (m + 1) i)
      have hmem_dec := mem_closedBall_zero_scaled hρ hρ_dec hpR_cube
      have hgr_uR : Formula.Realize (branchGuard σ) (fun i ↦ pR (Fin.castAdd (m + 1) i)) := by
        rw [BoundedFormula.realize_relabel] at hgrR
        exact (congrArg₂ (BoundedFormula.Realize (branchGuard σ))
          (funext fun i ↦ rfl) (Subsingleton.elim _ _)).mp hgrR
      have hcompR : ∀ xs : Fin 0 → ℝ,
          (Sum.elim pR xs ∘ fun i ↦ Sum.inl (Fin.castAdd (m + 1) i)) =
            fun i ↦ pR (Fin.castAdd (m + 1) i) := fun _ ↦ rfl
      have hqR : ∀ (xs : Fin 0 → ℝ) (idx : Fin L),
          (qTermsUV idx).realize (Sum.elim pR xs) =
          (qTerm0 σ idx).realize (fun i ↦ pR (Fin.castAdd (m + 1) i)) := fun xs idx ↦ by
        simp only [qTermsUV, Term.realize_relabel, hcompR]
      have hwv_cube : ∀ xs : Fin 0 → ℝ,
          (fun idx ↦ (wvTerms idx).realize (Sum.elim pR xs)) ∈
            Real.unitCube ((n + L) + (m + 1)) := fun xs ↦ by
        rw [Real.mem_unitCube_iff]
        intro idx
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
        · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
          · simp only [wvTerms, Fin.append_left, liftSub, subT, Term.realize_relabel, hcompR,
              realize_anMul_real, realize_anConst_real, Term.realize]
            obtain ⟨h1, h2⟩ := (Real.mem_unitCube_iff.mp hpR_cube) (Fin.castAdd (m + 1) a)
            have hr1 : 0 ≤ ρ / η_br σ z₀ := div_nonneg hρ.le hη_pos.le
            have hr2 : ρ / η_br σ z₀ ≤ 1 := (div_le_one hη_pos).mpr hρ_le_η'
            exact ⟨by nlinarith, by nlinarith⟩
          · simp only [wvTerms, Fin.append_left, Fin.append_right, liftSub, subT,
              Term.realize_relabel, hcompR, realize_anMul_real, realize_anSub_real,
              realize_anConst_real]
            obtain ⟨hlo, hhi⟩ := hboxR b
            rw [hqR _ b] at hlo hhi
            have hinv : 0 < (η_br σ z₀)⁻¹ := inv_pos.mpr hη_pos
            have hmul : (η_br σ z₀)⁻¹ * η_br σ z₀ = 1 := inv_mul_cancel₀ hη_pos.ne'
            exact ⟨by nlinarith, by nlinarith⟩
        · simpa only [wvTerms, Fin.append_right, liftV, Term.realize, Sum.elim_inl] using
            (Real.mem_unitCube_iff.mp hpR_cube) (Fin.natAdd n j)
      refine ⟨hpR_cube, huR_cube, hmem_dec, hgr_uR, hwv_cube, fun xs i ↦ ?_, fun xs idx ↦ ?_⟩
      · simp only [liftSub, subT, Fin.append_left, Term.realize_relabel, hcompR,
          realize_anMul_real, realize_anConst_real, Term.realize]
        field_simp [hη_pos.ne']
      · simp only [liftSub, subT, Fin.append_right, Term.realize_relabel, hcompR,
          realize_anMul_real, realize_anSub_real, realize_anConst_real]
        field_simp [hη_pos.ne']
        ring
    -- Universal transfer of f_eq and f_pos factorizations on M
    have hfac_eq_M : ∀ (v : Fin (m + 1) → M), InUnitCubeM M v →
        ∀ α : Fin r₁,
          evalAn M (rescalePair 0 0 ρ ρ (f_eq α)) (hf_eq_res α) (Fin.append u v) = 0 ↔
            ∀ hnz : ¬ f_eq α =ᶠ[𝓝 ((0 : Fin n → ℝ), (0 : Fin (m + 1) → ℝ))] 0,
              ∀ hsome : (σ.1 (eNZ.symm ⟨α, hnz⟩)).isSome,
                evalAn M (rescalePair (Fin.append 0 z₀) 0 (η_br σ z₀) ρ
                    (H_eq_σ (eA.symm ⟨eNZ.symm ⟨α, hnz⟩, hsome⟩)))
                  (analyticOnNhd_rescalePair hη_pos.le hρ.le
                    ((hHeq_on _).mono (Set.prod_mono le_rfl
                      (Metric.closedBall_subset_closedBall hρ_le_ε'))))
                  (Fin.append wM v) = 0 := by
      intro v hv α
      by_cases hnz : f_eq α =ᶠ[𝓝 ((0 : Fin n → ℝ), (0 : Fin (m + 1) → ℝ))] 0
      · -- Locally zero f_eq α vanishes identically on unitCube
        have hf0_res : Set.EqOn (rescalePair 0 0 ρ ρ (f_eq α)) (fun _ ↦ 0)
            (Real.unitCube (n + (m + 1))) := fun p hp ↦ by
          simpa only [rescalePair_apply, Pi.zero_apply, zero_add] using
            (hsub_dec (mem_closedBall_zero_scaled hρ hρ_dec hp)).1 α hnz
        have huv := inUnitCubeM_append.mpr ⟨hu, hv⟩
        have hzeroM : evalAn M (rescalePair 0 0 ρ ρ (f_eq α)) (hf_eq_res α)
            (Fin.append u v) = 0 := by
          rw [evalAn_congr_of_eqOn _ (fun _ _ ↦ analyticAt_const) hf0_res M huv,
            evalAn_const 0 (fun _ _ ↦ analyticAt_const) M huv, map_zero]
        simp [hzeroM, hnz]
      · let α' : Fin r₁' := eNZ.symm ⟨α, hnz⟩
        have hα_eq : (eNZ α').val = α := by simp [α']
        cases hσ : σ.1 α' with
        | none =>
          -- All a_eq α' k vanish on branch σ, so f_eq α vanishes identically under premUV
          have hzeroM : evalAn M (rescalePair 0 0 ρ ρ (f_eq α)) (hf_eq_res α)
              (Fin.append u v) = 0 := by
            let φ0 : anDivInvLang.Formula (Fin (n + (m + 1))) :=
              premUV ⟹ (anAnalyticFun (rescalePair 0 0 ρ ρ (f_eq α)) (hf_eq_res α) varsUV ='
                anConst 0)
            have hR0 : ∀ pR : Fin (n + (m + 1)) → ℝ, Formula.Realize φ0 pR := fun pR ↦ by
              simp only [φ0, Formula.Realize, BoundedFormula.realize_imp,
                BoundedFormula.realize_bdEqual, realize_anAnalyticFun_real, realize_anConst_real,
                varsUV, Term.realize, Sum.elim_inl]
              intro hpR
              obtain ⟨hpR_cube, huR_cube, hmem_dec, hgrR, _, _, _⟩ := hprem_real pR hpR
              rw [Set.indicator_of_mem hpR_cube]
              simp only [rescalePair_apply, Pi.zero_apply, zero_add]
              rw [← hα_eq, (hsub_dec hmem_dec).2.2.2.1 α']
              simp only [branchGuard, Formula.Realize, BoundedFormula.realize_inf,
                BoundedFormula.realize_listInf, List.mem_map, List.mem_finRange, true_and,
                forall_exists_index, forall_apply_eq_imp_iff] at hgrR
              have hall0 := hgrR.1 α'
              rw [hσ] at hall0
              simp only [anAllZero, BoundedFormula.realize_listInf, List.mem_map, List.mem_finRange,
                true_and, forall_exists_index, forall_apply_eq_imp_iff,
                BoundedFormula.realize_bdEqual, aEqT, realize_anAnalyticFun_real,
                realize_anConst_real, varsN, Term.realize, Sum.elim_inl] at hall0
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              have hk0 := hall0 k
              rw [Set.indicator_of_mem huR_cube] at hk0
              simp only [aEqRes] at hk0
              rw [hk0, zero_mul]
            have hM0 := realize_formula_of_realize_real_of_isQF
              (BoundedFormula.IsQF.imp hprem_qf (isQF_equal _ _)) hR0 M (Fin.append u v)
            simp only [Formula.Realize, BoundedFormula.realize_imp,
              BoundedFormula.realize_bdEqual, realize_anAnalyticFun_model,
              anDivInv_realize_anConst_zero, varsUV, Term.realize, Sum.elim_inl] at hM0
            exact hM0 (hprem_M v hv)
          simp [hzeroM, hnz, α', hσ]
        | some lb =>
          have hsome : (σ.1 α').isSome := by simp [hσ]
          let α'' : Fin (Fintype.card ActEq) := eA.symm ⟨α', hsome⟩
          have heA_eq : eA α'' = ⟨α', hsome⟩ := eA.apply_symm_apply ⟨α', hsome⟩
          have hH_eq_α'' : H_eq_σ α'' = H_eq_raw σ α' hsome := by
            dsimp only [H_eq_σ]; rw [heA_eq]
          have hfacM :
              evalAn M (rescalePair 0 0 ρ ρ (f_eq α)) (hf_eq_res α) (Fin.append u v) = 0 ↔
                evalAn M (rescalePair (Fin.append 0 z₀) 0 (η_br σ z₀) ρ (H_eq_σ α''))
                  (analyticOnNhd_rescalePair hη_pos.le hρ.le
                    ((hHeq_on α'').mono (Set.prod_mono le_rfl
                      (Metric.closedBall_subset_closedBall hρ_le_ε'))))
                  (Fin.append wM v) = 0 := by
            let φeq : anDivInvLang.Formula (Fin (n + (m + 1))) :=
              premUV ⟹
                ((anAnalyticFun (rescalePair 0 0 ρ ρ (f_eq α)) (hf_eq_res α) varsUV ='
                    anConst 0) ⇔
                  (anAnalyticFun (rescalePair (Fin.append 0 z₀) 0 (η_br σ z₀) ρ (H_eq_σ α''))
                    (analyticOnNhd_rescalePair hη_pos.le hρ.le
                      ((hHeq_on α'').mono (Set.prod_mono le_rfl
                        (Metric.closedBall_subset_closedBall hρ_le_ε'))))
                    wvTerms =' anConst 0))
            have hReq : ∀ pR : Fin (n + (m + 1)) → ℝ, Formula.Realize φeq pR := fun pR ↦ by
              simp only [φeq, Formula.Realize, BoundedFormula.realize_imp,
                BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
                realize_anAnalyticFun_real, realize_anConst_real, varsUV, Term.realize,
                Sum.elim_inl]
              intro hpR
              obtain ⟨hpR_cube, huR_cube, hmem_dec, hgrR, hwv_cube, hlinX, hlinZ⟩ :=
                hprem_real pR hpR
              rw [Set.indicator_of_mem hpR_cube, Set.indicator_of_mem (hwv_cube _)]
              simp only [branchGuard, Formula.Realize, BoundedFormula.realize_inf,
                BoundedFormula.realize_listInf, List.mem_map, List.mem_finRange, true_and,
                forall_exists_index, forall_apply_eq_imp_iff] at hgrR
              have hdom := hgrR.1 α'
              rw [hσ] at hdom
              dsimp only at hdom
              change Formula.Realize (anDomSign (aEqT α') lb.1 lb.2) _ at hdom
              rw [realize_anDomSign_real] at hdom
              have ha_val : ∀ k, (aEqT α' k).realize
                  (Sum.elim (fun i ↦ pR (Fin.castAdd (m + 1) i)) Fin.elim0) =
                  a_eq α' k (fun i ↦ ρ * pR (Fin.castAdd (m + 1) i)) := fun k ↦ by
                simp only [aEqT, realize_anAnalyticFun_real, varsN, Term.realize, Sum.elim_inl,
                  Set.indicator_of_mem huR_cube, aEqRes]
              simp only [ha_val] at hdom
              have hal_ne : a_eq α' lb.1 (fun i ↦ ρ * pR (Fin.castAdd (m + 1) i)) ≠ 0 := by
                cases hlb : lb.2 <;> simp only [hlb, Bool.false_eq_true, ↓reduceIte] at hdom
                · exact hdom.1.ne
                · exact hdom.1.ne'
              have hle_abs : ∀ k, |a_eq α' k (fun i ↦ ρ * pR (Fin.castAdd (m + 1) i))| ≤
                  |a_eq α' lb.1 (fun i ↦ ρ * pR (Fin.castAdd (m + 1) i))| := fun k ↦ by
                cases hlb : lb.2 <;> simp only [hlb, Bool.false_eq_true, ↓reduceIte] at hdom
                · rw [abs_of_neg hdom.1, abs_le]
                  obtain ⟨h1, h2⟩ := hdom.2 k
                  exact ⟨by linarith, h2⟩
                · rw [abs_of_pos hdom.1, abs_le]
                  exact hdom.2 k
              have hget_eq : ((σ.1 α').get hsome).1 = lb.1 := by simp [hσ]
              have hH_val : ∀ xs : Fin 0 → ℝ,
                  rescalePair (Fin.append 0 z₀) 0 (η_br σ z₀) ρ (H_eq_σ α'')
                    (fun idx ↦ (wvTerms idx).realize (Sum.elim pR xs)) =
                  (a_eq α' lb.1 (fun i ↦ ρ * pR (Fin.castAdd (m + 1) i)))⁻¹ *
                    rescalePair 0 0 ρ ρ (f_eq α) pR := fun xs ↦ by
                rw [hH_eq_α'']
                simp only [rescalePair_apply, Pi.zero_apply, zero_add]
                rw [← hα_eq, (hsub_dec hmem_dec).2.2.2.1 α', Finset.mul_sum]
                dsimp only [H_eq_raw]
                simp only [Fin.append_left, Fin.append_right, wvTerms, liftV, Term.realize,
                  Sum.elim_inl, Pi.zero_apply, zero_add, hlinX, hlinZ, hget_eq]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                split_ifs with hkl
                · subst hkl; field_simp [hal_ne]
                · rw [hqTerm0_eL]
                  simp only [qTerm0_raw, hσ, realize_anDiv_real, realize_anAnalyticFun_real,
                    varsN', Term.realize, Set.indicator_of_mem huR_cube, aEqRes]
                  rw [Real.restrictedDivFun_of_le_of_ne_zero (hle_abs k) hal_ne]
                  ring
              rw [hH_val, mul_eq_zero, or_iff_right (inv_ne_zero hal_ne)]
            have hMeq := realize_formula_of_realize_real_of_isQF
              (BoundedFormula.IsQF.imp hprem_qf
                (isQF_iff (isQF_equal _ _) (isQF_equal _ _))) hReq M (Fin.append u v)
            simp only [Formula.Realize, BoundedFormula.realize_imp,
              BoundedFormula.realize_iff, BoundedFormula.realize_bdEqual,
              realize_anAnalyticFun_model, anDivInv_realize_anConst_zero, hwv_M v, varsUV,
              Term.realize, Sum.elim_inl] at hMeq
            exact hMeq (hprem_M v hv)
          constructor
          · intro h0 _ _
            exact hfacM.mp h0
          · intro h0
            exact hfacM.mpr (h0 hnz hsome)
    have hfac_pos_M : ∀ (v : Fin (m + 1) → M), InUnitCubeM M v →
        ∀ β : Fin r₂,
          0 < evalAn M (rescalePair 0 0 ρ ρ (f_pos β)) (hf_pos_res β) (Fin.append u v) ↔
            0 < evalAn M (rescalePair (Fin.append 0 z₀) 0 (η_br σ z₀) ρ (H_pos_σ β))
              (analyticOnNhd_rescalePair hη_pos.le hρ.le
                ((hHpos_on β).mono (Set.prod_mono le_rfl
                  (Metric.closedBall_subset_closedBall hρ_le_ε'))))
              (Fin.append wM v) := by
      intro v hv β
      let φpos : anDivInvLang.Formula (Fin (n + (m + 1))) :=
        premUV ⟹
          (anLt (anConst 0)
              (anAnalyticFun (rescalePair 0 0 ρ ρ (f_pos β)) (hf_pos_res β) varsUV) ⇔
            anLt (anConst 0)
              (anAnalyticFun (rescalePair (Fin.append 0 z₀) 0 (η_br σ z₀) ρ (H_pos_σ β))
                (analyticOnNhd_rescalePair hη_pos.le hρ.le
                  ((hHpos_on β).mono (Set.prod_mono le_rfl
                    (Metric.closedBall_subset_closedBall hρ_le_ε'))))
                wvTerms))
      have hRpos : ∀ pR : Fin (n + (m + 1)) → ℝ, Formula.Realize φpos pR := fun pR ↦ by
        simp only [φpos, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
          realize_anLt_real, realize_anAnalyticFun_real, realize_anConst_real, varsUV,
          Term.realize, Sum.elim_inl]
        intro hpR
        obtain ⟨hpR_cube, huR_cube, hmem_dec, hgrR, hwv_cube, hlinX, hlinZ⟩ := hprem_real pR hpR
        rw [Set.indicator_of_mem hpR_cube, Set.indicator_of_mem (hwv_cube _)]
        simp only [branchGuard, Formula.Realize, BoundedFormula.realize_inf,
          BoundedFormula.realize_listInf, List.mem_map, List.mem_finRange, true_and,
          forall_exists_index, forall_apply_eq_imp_iff] at hgrR
        have hdom := hgrR.2 β
        change Formula.Realize (anDomSign (aPosT β) (σ.2 β).1 (σ.2 β).2) _ at hdom
        rw [realize_anDomSign_real] at hdom
        have ha_val : ∀ k, (aPosT β k).realize
            (Sum.elim (fun i ↦ pR (Fin.castAdd (m + 1) i)) Fin.elim0) =
            a_pos β k (fun i ↦ ρ * pR (Fin.castAdd (m + 1) i)) := fun k ↦ by
          simp only [aPosT, realize_anAnalyticFun_real, varsN, Term.realize, Sum.elim_inl,
            Set.indicator_of_mem huR_cube, aPosRes]
        simp only [ha_val] at hdom
        have hpos_scale : 0 < (if (σ.2 β).2 then (1 : ℝ) else -1) *
            a_pos β (σ.2 β).1 (fun i ↦ ρ * pR (Fin.castAdd (m + 1) i)) := by
          cases hlb : (σ.2 β).2 <;>
            simp only [hlb, Bool.false_eq_true, ↓reduceIte] at hdom ⊢ <;> linarith [hdom.1]
        have hal_ne : a_pos β (σ.2 β).1 (fun i ↦ ρ * pR (Fin.castAdd (m + 1) i)) ≠ 0 := by
          cases hlb : (σ.2 β).2 <;> simp only [hlb, Bool.false_eq_true, ↓reduceIte] at hdom
          · exact hdom.1.ne
          · exact hdom.1.ne'
        have hle_abs : ∀ k, |a_pos β k (fun i ↦ ρ * pR (Fin.castAdd (m + 1) i))| ≤
            |a_pos β (σ.2 β).1 (fun i ↦ ρ * pR (Fin.castAdd (m + 1) i))| := fun k ↦ by
          cases hlb : (σ.2 β).2 <;> simp only [hlb, Bool.false_eq_true, ↓reduceIte] at hdom
          · rw [abs_of_neg hdom.1, abs_le]
            obtain ⟨h1, h2⟩ := hdom.2 k
            exact ⟨by linarith, h2⟩
          · rw [abs_of_pos hdom.1, abs_le]
            exact hdom.2 k
        have hH_val : ∀ xs : Fin 0 → ℝ,
            rescalePair (Fin.append 0 z₀) 0 (η_br σ z₀) ρ (H_pos_σ β)
              (fun idx ↦ (wvTerms idx).realize (Sum.elim pR xs)) =
            ((if (σ.2 β).2 then (1 : ℝ) else -1) *
              a_pos β (σ.2 β).1 (fun i ↦ ρ * pR (Fin.castAdd (m + 1) i)))⁻¹ *
              rescalePair 0 0 ρ ρ (f_pos β) pR := fun xs ↦ by
          simp only [rescalePair_apply, Pi.zero_apply, zero_add]
          rw [(hsub_dec hmem_dec).2.2.2.2 β]
          dsimp only [H_pos_σ, H_pos_raw]
          simp only [Fin.append_left, Fin.append_right, wvTerms, liftV, Term.realize,
            Sum.elim_inl, Pi.zero_apply, zero_add, hlinX, hlinZ]
          have hsgn_inv : ((if (σ.2 β).2 then (1 : ℝ) else -1))⁻¹ =
              if (σ.2 β).2 then 1 else -1 := by split_ifs <;> norm_num
          rw [mul_inv, hsgn_inv, mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs with hkl
          · subst hkl; field_simp [hal_ne]
          · rw [hqTerm0_eL]
            simp only [qTerm0_raw, realize_anDiv_real, realize_anAnalyticFun_real, varsN',
              Term.realize, Set.indicator_of_mem huR_cube, aPosRes]
            rw [Real.restrictedDivFun_of_le_of_ne_zero (hle_abs k) hal_ne]
            ring
        rw [hH_val]
        exact (mul_pos_iff_of_pos_left (inv_pos.mpr hpos_scale)).symm
      have hMpos := realize_formula_of_realize_real_of_isQF
        (BoundedFormula.IsQF.imp hprem_qf (isQF_iff (isQF_anLt _ _) (isQF_anLt _ _)))
        hRpos M (Fin.append u v)
      simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_iff,
        anDivInv_realize_anLt, realize_anAnalyticFun_model, anDivInv_realize_anConst_zero,
        hwv_M v, varsUV, Term.realize, Sum.elim_inl] at hMpos
      exact hMpos (hprem_M v hv)
    -- Close the existential equivalence
    refine exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun α ↦ (hfac_eq_M v hv α).mpr fun hnz hsome ↦ h1 _,
              fun β ↦ (hfac_pos_M v hv β).mpr (h2 β)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun α'' ↦ ?_, fun β ↦ (hfac_pos_M v hv β).mp (h2 β)⟩
      have hα := (hfac_eq_M v hv (eNZ (eA α'').val).val).mp (h1 (eNZ (eA α'').val).val)
      have hnz := (eNZ (eA α'').val).property
      have heNZ_eq : eNZ.symm ⟨(eNZ (eA α'').val).val, hnz⟩ = (eA α'').val :=
        eNZ.symm_apply_apply (eA α'').val
      have hsome : (σ.1 (eNZ.symm ⟨(eNZ (eA α'').val).val, hnz⟩)).isSome := by
        rw [heNZ_eq]; exact (eA α'').property
      have hα'' : eA.symm ⟨eNZ.symm ⟨(eNZ (eA α'').val).val, hnz⟩, hsome⟩ = α'' := by
        apply eA.injective
        rw [eA.apply_symm_apply]
        exact Subtype.ext heNZ_eq
      exact (evalAn_congr_of_eqOn _ _ (fun p _ ↦ by rw [hα'']) M
        (inUnitCubeM_append.mpr ⟨hwM_cube, hv⟩)).symm.trans (hα hnz hsome)
  choose φ_piece hφ_piece_qf hφ_piece_iff using hpiece
  -- Assemble global QF disjunction over all branches σ and cover points z₀ ∈ S_br σ
  let branchFormula : Branch → anDivInvLang.Formula (Fin n) := fun σ ↦
    branchGuard σ ⊓
      BoundedFormula.listSup ((S_br σ).attach.toList.map fun z₀ ↦
        anInClosedBox z₀.val (η_br σ z₀.val) (qTerm σ) ⊓ φ_piece σ z₀)
  let eBr := Fintype.equivFin Branch
  let ψ : anDivInvLang.Formula (Fin n) :=
    BoundedFormula.listSup ((List.finRange (Fintype.card Branch)).map fun k ↦
      branchFormula (eBr.symm k))
  have hψ_qf : ψ.IsQF := isQF_listSup fun φ hφ ↦ by
    rcases List.mem_map.mp hφ with ⟨k, _, rfl⟩
    refine BoundedFormula.IsQF.inf (isQF_branchGuard _) (isQF_listSup fun φ' hφ' ↦ ?_)
    rcases List.mem_map.mp hφ' with ⟨z₀, _, rfl⟩
    exact BoundedFormula.IsQF.inf (isQF_anInClosedBox _ _ _) (hφ_piece_qf _ _)
  refine ⟨ψ, hψ_qf, fun M _ _ u hu ↦ ?_⟩
  have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
  have hqTerm_eq : ∀ (σ : Branch) (xs : Fin 0 → M) (idx : Fin L),
      (qTerm σ idx).realize (Sum.elim u xs) = (qTerm0 σ idx).realize u := fun σ xs idx ↦ by
    simp only [qTerm, Term.realize_relabel]; rfl
  constructor
  · intro hψM
    simp only [ψ, Formula.Realize, BoundedFormula.realize_listSup, List.mem_map, List.mem_finRange,
      true_and, exists_exists_eq_and, branchFormula, BoundedFormula.realize_inf, Finset.mem_toList,
      Finset.mem_attach, anDivInv_realize_anInClosedBox, hqTerm_eq] at hψM
    obtain ⟨k, hguard, z₀, hbox, hreal⟩ := hψM
    exact (hφ_piece_iff (eBr.symm k) z₀ M u hu hguard hbox).mp hreal
  · intro hex
    -- First show that for every β, not all aPosRes β k u are zero (else f_pos β (u, v) = 0)
    have hpos_not_all0 : ∀ β : Fin r₂,
        ¬ ∀ k : Fin (K_pos β), evalAn M (aPosRes β k) (haPosRes_an β k) u = 0 := by
      intro β hall0
      obtain ⟨v, hv, _, hpos⟩ := hex
      let varsUV : Fin (n + (m + 1)) → anDivInvLang.Term (Fin (n + (m + 1)) ⊕ Fin 0) :=
        fun idx ↦ Term.var (Sum.inl idx)
      let liftU : Fin n → anDivInvLang.Term (Fin (n + (m + 1)) ⊕ Fin 0) :=
        fun i ↦ Term.var (Sum.inl (Fin.castAdd (m + 1) i))
      let φz : anDivInvLang.Formula (Fin (n + (m + 1))) :=
        (anInCube varsUV ⊓
          BoundedFormula.listInf ((List.finRange (K_pos β)).map fun k ↦
            anAnalyticFun (aPosRes β k) (haPosRes_an β k) liftU =' anConst 0)) ⟹
        (anAnalyticFun (rescalePair 0 0 ρ ρ (f_pos β)) (hf_pos_res β) varsUV =' anConst 0)
      have hqf_z : φz.IsQF := BoundedFormula.IsQF.imp
        (BoundedFormula.IsQF.inf (isQF_anInCube _) (isQF_listInf fun φ' hφ' ↦ by
          rcases List.mem_map.mp hφ' with ⟨k, _, rfl⟩
          exact isQF_equal _ _))
        (isQF_equal _ _)
      have hRz : ∀ pR : Fin (n + (m + 1)) → ℝ, Formula.Realize φz pR := fun pR ↦ by
        simp only [φz, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          realize_anInCube_real, BoundedFormula.realize_listInf, List.mem_map, List.mem_finRange,
          true_and, forall_exists_index, forall_apply_eq_imp_iff, BoundedFormula.realize_bdEqual,
          realize_anAnalyticFun_real, realize_anConst_real, varsUV, liftU, Term.realize,
          Sum.elim_inl]
        rintro ⟨hpR_cube, hk0⟩
        have huR_cube : (fun i ↦ pR (Fin.castAdd (m + 1) i)) ∈ Real.unitCube n :=
          Real.mem_unitCube_iff.mpr fun i ↦
            (Real.mem_unitCube_iff.mp hpR_cube) (Fin.castAdd (m + 1) i)
        have hmem_dec := mem_closedBall_zero_scaled hρ hρ_dec hpR_cube
        rw [Set.indicator_of_mem hpR_cube]
        simp only [rescalePair_apply, Pi.zero_apply, zero_add]
        rw [(hsub_dec hmem_dec).2.2.2.2 β]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have h := hk0 k
        rw [Set.indicator_of_mem huR_cube] at h
        simp only [aPosRes] at h
        rw [h, zero_mul]
      have hMz := realize_formula_of_realize_real_of_isQF hqf_z hRz M (Fin.append u v)
      simp only [φz, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
        anDivInv_realize_anInCube, BoundedFormula.realize_listInf, List.mem_map, List.mem_finRange,
        true_and, forall_exists_index, forall_apply_eq_imp_iff, BoundedFormula.realize_bdEqual,
        realize_anAnalyticFun_model, anDivInv_realize_anConst_zero, varsUV, liftU, Term.realize,
        Sum.elim_inl, Fin.append_left] at hMz
      have h0 : evalAn M (rescalePair 0 0 ρ ρ (f_pos β)) (hf_pos_res β) (Fin.append u v) = 0 :=
        hMz ⟨inUnitCubeM_append.mpr ⟨hu, hv⟩, hall0⟩
      have hgt := hpos β
      rw [h0] at hgt
      exact lt_irrefl (0 : M) hgt
    -- Pick a branch σ holding at u
    have hch_eq : ∀ α' : Fin r₁', ∃ o : Option (Fin (K_eq α') × Bool),
        Formula.Realize (match o with
          | none => anAllZero (aEqT α')
          | some (l, b) => anDomSign (aEqT α') l b) u := fun α' ↦ by
      rcases exists_dom_or_all_zero (hK_eq α')
          (fun k ↦ evalAn M (aEqRes α' k) (haEqRes_an α' k) u) with hall0 | ⟨l, b, hlb⟩
      · refine ⟨none, (realize_anAllZero_model M _ u).mpr fun k ↦ ?_⟩
        simpa only [aEqT, realize_anAnalyticFun_model, varsN, Term.realize, Sum.elim_inl] using
          hall0 k
      · refine ⟨some (l, b), (realize_anDomSign_model M _ l b u).mpr ?_⟩
        simpa only [aEqT, realize_anAnalyticFun_model, varsN, Term.realize, Sum.elim_inl] using hlb
    have hch_pos : ∀ β : Fin r₂, ∃ lb : Fin (K_pos β) × Bool,
        Formula.Realize (anDomSign (aPosT β) lb.1 lb.2) u := fun β ↦ by
      rcases exists_dom_or_all_zero (hK_pos β)
          (fun k ↦ evalAn M (aPosRes β k) (haPosRes_an β k) u) with hall0 | ⟨l, b, hlb⟩
      · exact (hpos_not_all0 β hall0).elim
      · refine ⟨(l, b), (realize_anDomSign_model M _ l b u).mpr ?_⟩
        simpa only [aPosT, realize_anAnalyticFun_model, varsN, Term.realize, Sum.elim_inl] using hlb
    choose σ₁ hσ₁ using hch_eq
    choose σ₂ hσ₂ using hch_pos
    let σ : Branch := (σ₁, σ₂)
    have hguard : Formula.Realize (branchGuard σ) u := by
      simp only [branchGuard, Formula.Realize, BoundedFormula.realize_inf,
        BoundedFormula.realize_listInf, List.mem_map, List.mem_finRange, true_and,
        forall_exists_index, forall_apply_eq_imp_iff]
      exact ⟨hσ₁, hσ₂⟩
    -- qTerm0 σ idx lies in [-1, 1] for all idx, hence is covered by some z₀ ∈ S_br σ
    have hq_cube : InUnitCubeM M (fun idx ↦ (qTerm0 σ idx).realize u) := fun idx ↦ by
      cases hidx : eL.symm idx with
      | inl p =>
        rcases p with ⟨α', k⟩
        simp only [qTerm0, qTerm0_raw, hidx]
        cases hσ : σ.1 α' with
        | none =>
          rw [anDivInv_realize_anConst_zero]
          exact ⟨by linarith, zero_le_one⟩
        | some lb => exact anDivInv_realize_anDiv_in_cube M _ _ u
      | inr p =>
        rcases p with ⟨β, k⟩
        simp only [qTerm0, qTerm0_raw, hidx]
        exact anDivInv_realize_anDiv_in_cube M _ _ u
    let eS := Fintype.equivFin {z // z ∈ S_br σ}
    obtain ⟨j₀, hbox⟩ := inClosedBoxM_cover_of_real_cover
      (c := fun j ↦ (eS.symm j).val) (ρ := fun j ↦ η_br σ (eS.symm j).val)
      (fun z hz ↦ let ⟨z₀, hz₀, h⟩ := hS_br_cov σ z hz
        ⟨eS ⟨z₀, hz₀⟩, by simpa only [eS.symm_apply_apply] using h⟩) M hq_cube
    let z₀ : {z // z ∈ S_br σ} := eS.symm j₀
    simp only [ψ, Formula.Realize, BoundedFormula.realize_listSup, List.mem_map, List.mem_finRange,
      true_and, exists_exists_eq_and, branchFormula, BoundedFormula.realize_inf, Finset.mem_toList,
      Finset.mem_attach, anDivInv_realize_anInClosedBox, hqTerm_eq]
    refine ⟨eBr σ, ?_⟩
    rw [eBr.symm_apply_apply]
    exact ⟨hguard, z₀, hbox, (hφ_piece_iff σ z₀ M u hu hguard hbox).mpr hex⟩

end LocalGermStep

end FirstOrder.Language
