module

public import PaperLib.Analysis.EllipticCriticalSet.DiscreteReifenberg
public import PaperLib.Analysis.EllipticCriticalSet.EllipticFrequency
public import PaperLib.Analysis.EllipticCriticalSet.HolderBound

import PaperLib.Analysis.EllipticCriticalSet.Counterexample

/-!
# Proof of the Huang–Jiang Hölder Critical-Set Bound

This module proves `huangJiang_holder_criticalSet_bound_proof`, establishing the scale-normalized
codimension-two Hausdorff measure bound
$$\mathcal{H}^{d-2}(\mathcal{C}(u, B_4(0)) \cap B_1(0)) \le C(d, \lambda_0, \alpha, M, N_0)$$
for non-constant weak divergence-form elliptic solutions with $\alpha$-Hölder uniformly elliptic
coefficients and normalized ball $L^2$-oscillation doubling, combining the adapted frequency
monotonicity (`AdaptedFrequency.lean`), elliptic Jones $\beta^2$ and off-plane stability estimates
(`EllipticFrequency.lean`), and the discrete Reifenberg packing theorem
(`DiscreteReifenberg.lean`).

## Main declarations

- `huangJiang_holder_criticalSet_bound_proof`: complete proof under standard Lean axioms of the
  Huang–Jiang
  codimension-two critical-set bound for all $d \ge 2$, $\lambda_0 \in (0, 1]$,
  $\alpha \in (0, 1)$, $M \ge 0$, and $N_0 \ge 0$.
-/

noncomputable section

open MeasureTheory Metric Set Finset
open PaperLib.Analysis.EllipticCriticalSet PaperLib.Analysis.EllipticCriticalSet.Internal
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

section GeometricCoveringHelpers

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private def HasFineBallCover {d : ℕ} (k : ℕ) (S : Set (Euc d)) (r_min B : ℝ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → Euc d) (r : Fin m → ℝ),
    (∀ j, 0 < r j ∧ r j ≤ r_min) ∧
    S ⊆ ⋃ j, ball (c j) (r j) ∧
    ∑ j : Fin m, r j ^ k ≤ B

private lemma hasFineBallCover_empty {d k : ℕ} {r_min B : ℝ} (hB : 0 ≤ B) :
    HasFineBallCover (d := d) k ∅ r_min B :=
  ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, empty_subset _, by simpa using hB⟩

private lemma hasFineBallCover_single {d k : ℕ} {S : Set (Euc d)} {z : Euc d} {s r_min B : ℝ}
    (hs : 0 < s) (hs_le : s ≤ r_min) (hS : S ⊆ ball z s) (hB : s ^ k ≤ B) :
    HasFineBallCover k S r_min B :=
  ⟨1, fun _ ↦ z, fun _ ↦ s, fun _ ↦ ⟨hs, hs_le⟩,
    hS.trans (subset_iUnion (fun _ : Fin 1 ↦ ball z s) 0), by simpa using hB⟩

private lemma hasFineBallCover_mono {d k : ℕ} {S T : Set (Euc d)} {r_min B₁ B₂ : ℝ}
    (hTS : T ⊆ S) (hB : B₁ ≤ B₂) (h : HasFineBallCover k S r_min B₁) :
    HasFineBallCover k T r_min B₂ := by
  obtain ⟨m, c, r, hr, hcov, hsum⟩ := h
  exact ⟨m, c, r, hr, hTS.trans hcov, hsum.trans hB⟩

private lemma hasFineBallCover_union {d k : ℕ} {S₁ S₂ : Set (Euc d)} {r_min B₁ B₂ : ℝ}
    (h₁ : HasFineBallCover k S₁ r_min B₁) (h₂ : HasFineBallCover k S₂ r_min B₂) :
    HasFineBallCover k (S₁ ∪ S₂) r_min (B₁ + B₂) := by
  obtain ⟨m₁, c₁, r₁, hr₁, hcov₁, hsum₁⟩ := h₁
  obtain ⟨m₂, c₂, r₂, hr₂, hcov₂, hsum₂⟩ := h₂
  let c : Fin (m₁ + m₂) → Euc d := fun j ↦
    if h : j.val < m₁ then c₁ ⟨j.val, h⟩ else c₂ ⟨j.val - m₁, by omega⟩
  let r : Fin (m₁ + m₂) → ℝ := fun j ↦
    if h : j.val < m₁ then r₁ ⟨j.val, h⟩ else r₂ ⟨j.val - m₁, by omega⟩
  refine ⟨m₁ + m₂, c, r, ?_, ?_, ?_⟩
  · intro j; dsimp only [r]
    split_ifs with h
    · exact hr₁ ⟨j.val, h⟩
    · exact hr₂ ⟨j.val - m₁, by omega⟩
  · rintro x (hx | hx)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov₁ hx)
      exact mem_iUnion.mpr ⟨Fin.castAdd m₂ j, by
        simpa only [c, r, Fin.val_castAdd, j.isLt, ↓reduceDIte, Fin.eta] using hj⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov₂ hx)
      exact mem_iUnion.mpr ⟨Fin.natAdd m₁ j, by
        simpa only [c, r, Fin.val_natAdd, not_lt.mpr (Nat.le_add_right m₁ j.val), ↓reduceDIte,
          Nat.add_sub_cancel_left, Fin.eta] using hj⟩
  · rw [Fin.sum_univ_add]
    have h1eq : ∑ j : Fin m₁, r (Fin.castAdd m₂ j) ^ k = ∑ j : Fin m₁, r₁ j ^ k :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [r, Fin.val_castAdd, j.isLt, ↓reduceDIte, Fin.eta]
    have h2eq : ∑ j : Fin m₂, r (Fin.natAdd m₁ j) ^ k = ∑ j : Fin m₂, r₂ j ^ k :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [r, Fin.val_natAdd, not_lt.mpr (Nat.le_add_right m₁ j.val), ↓reduceDIte,
          Nat.add_sub_cancel_left, Fin.eta]
    rw [h1eq, h2eq]; exact add_le_add hsum₁ hsum₂

private lemma hasFineBallCover_biUnion {d k : ℕ} {ι : Type*} (Z : Finset ι)
    (S : ι → Set (Euc d)) (r_min : ℝ) (B : ι → ℝ)
    (h : ∀ i ∈ Z, HasFineBallCover k (S i) r_min (B i)) :
    HasFineBallCover k (⋃ i ∈ (Z : Set ι), S i) r_min (∑ i ∈ Z, B i) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    simpa only [Finset.coe_empty, biUnion_empty, Finset.sum_empty] using
      hasFineBallCover_empty (d := d) (k := k) (r_min := r_min) le_rfl
  | insert a Z ha ih =>
    rw [Finset.coe_insert, biUnion_insert, Finset.sum_insert ha]
    exact hasFineBallCover_union (h a (Finset.mem_insert_self a Z))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma exists_separated_ball_cover {d : ℕ} {S : Set (Euc d)} {z : Euc d} {s r' : ℝ}
    (hs : 0 < s) (hr' : 0 < r') (hS : S ⊆ ball z s) :
    ∃ Z : Finset (Euc d),
      (∀ c ∈ Z, c ∈ S) ∧
      (∀ c₁ ∈ Z, ∀ c₂ ∈ Z, c₁ ≠ c₂ → r' ≤ ‖c₁ - c₂‖) ∧
      (Z.card : ℝ) ≤ (2 * s / r' + 1) ^ d ∧
      S ⊆ ⋃ c ∈ (Z : Set (Euc d)), ball c (2 * r') := by
  classical
  have hcomp : IsCompact (closedBall z s) := isCompact_closedBall z s
  obtain ⟨T, -, hT_fin, hT_cov⟩ := hcomp.elim_finite_subcover_image
    (fun _ _ ↦ isOpen_ball)
    (fun x hx ↦ mem_biUnion hx (mem_ball_self (half_pos hr')))
  let T_fin : Finset (Euc d) := hT_fin.toFinset
  let T_hit : Finset (Euc d) := T_fin.filter (fun x ↦ (S ∩ ball x (r' / 2)).Nonempty)
  let rep : Euc d → Euc d := fun x ↦
    if h : (S ∩ ball x (r' / 2)).Nonempty then h.choose else 0
  let F : Finset (Euc d) := T_hit.image rep
  have hF_sub : ∀ w ∈ F, w ∈ S := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
    have hne : (S ∩ ball x (r' / 2)).Nonempty := (Finset.mem_filter.mp hx).2
    simpa only [rep, hne, ↓reduceDIte] using hne.choose_spec.1
  have hF_cov : ∀ y ∈ S, ∃ w ∈ F, ‖y - w‖ < r' := by
    intro y hy
    have hy_cl : y ∈ closedBall z s := ball_subset_closedBall (hS hy)
    obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.mp (hT_cov hy_cl)
    have hne : (S ∩ ball x (r' / 2)).Nonempty := ⟨y, hy, hyx⟩
    have hx_hit : x ∈ T_hit := Finset.mem_filter.mpr ⟨hT_fin.mem_toFinset.mpr hxT, hne⟩
    refine ⟨rep x, Finset.mem_image_of_mem rep hx_hit, ?_⟩
    have hrep_ball : rep x ∈ ball x (r' / 2) := by
      simpa only [rep, hne, ↓reduceDIte] using hne.choose_spec.2
    rw [mem_ball, dist_eq_norm] at hyx hrep_ball
    have htri := norm_sub_le_norm_sub_add_norm_sub y x (rep x)
    rw [norm_sub_rev x (rep x)] at htri
    linarith only [htri, hyx, hrep_ball]
  obtain ⟨Z, hZF, hZsep, hZcov⟩ := exists_maximal_separated_subset F hr'
  have hZ_S : ∀ c ∈ Z, c ∈ S := fun c hc ↦ hF_sub c (hZF hc)
  have hZ_card : (Z.card : ℝ) ≤ (2 * s / r' + 1) ^ d :=
    card_separated_in_ball_le hr' hs.le hZsep fun c hc ↦ by
      rw [norm_sub_rev]; simpa only [mem_ball, dist_eq_norm] using hS (hZ_S c hc)
  refine ⟨Z, hZ_S, hZsep, hZ_card, fun y hy ↦ ?_⟩
  obtain ⟨w, hwF, hyw⟩ := hF_cov y hy
  obtain ⟨c, hcZ, hwc⟩ := hZcov w hwF
  refine mem_iUnion₂.mpr ⟨c, hcZ, ?_⟩
  rw [mem_ball, dist_eq_norm]
  linarith only [norm_sub_le_norm_sub_add_norm_sub y w c, hyw, hwc]

private def sepBallCover {d : ℕ} (S : Set (Euc d)) (z : Euc d) (s r' : ℝ) : Finset (Euc d) := by
  classical
  exact if h : 0 < s ∧ 0 < r' ∧ S ⊆ ball z s then
    Classical.choose (exists_separated_ball_cover h.1 h.2.1 h.2.2)
  else ∅

private lemma sepBallCover_spec {d : ℕ} {S : Set (Euc d)} {z : Euc d} {s r' : ℝ}
    (hs : 0 < s) (hr' : 0 < r') (hS : S ⊆ ball z s) :
    (∀ c ∈ sepBallCover S z s r', c ∈ S) ∧
    (∀ c₁ ∈ sepBallCover S z s r', ∀ c₂ ∈ sepBallCover S z s r',
      c₁ ≠ c₂ → r' ≤ ‖c₁ - c₂‖) ∧
    ((sepBallCover S z s r').card : ℝ) ≤ (2 * s / r' + 1) ^ d ∧
    S ⊆ ⋃ c ∈ (sepBallCover S z s r' : Set (Euc d)), ball c (2 * r') := by
  classical
  have hval : sepBallCover S z s r' =
      Classical.choose (exists_separated_ball_cover hs hr' hS) := by
    simp only [sepBallCover, hs, hr', hS, and_self, ↓reduceDIte]
  rw [hval]
  exact Classical.choose_spec (exists_separated_ball_cover hs hr' hS)

private lemma exists_tube_subset_cover {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    {S : Set (Euc d)} {z p₀ : Euc d} {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (hγ_half : γ ≤ 1 / 2) {u : Fin (d - (k - 1)) → Euc d} (hu : Orthonormal ℝ u)
    (hS_ball : S ⊆ ball z s)
    (hS_tube : ∀ y ∈ S, ‖normalProjCLM u (y - p₀)‖ ≤ 2 * γ * s) :
    ∃ C : Finset (Euc d),
      (∀ c ∈ C, c ∈ S) ∧
      (C.card : ℝ) ≤ (1 / γ) ^ (k - 1) ∧
      S ⊆ ⋃ c ∈ (C : Set (Euc d)), ball c (16 * γ * s) := by
  obtain ⟨F, hF_S, -, -, hF_cov⟩ := exists_separated_ball_cover hs (mul_pos hγ hs) hS_ball
  obtain ⟨C, hCF, hC_card, hC_cov⟩ := exists_tube_net_cover hk1 hkd hs
    (by positivity : 0 < 2 * γ) (by linarith only [hγ_half]) hu F
    (fun w hw ↦ ⟨hS_ball (hF_S w hw), hS_tube w (hF_S w hw)⟩)
  have hdiv : 2 / (2 * γ) = 1 / γ := by field_simp [hγ.ne']
  rw [hdiv] at hC_card
  refine ⟨C, fun c hc ↦ hF_S c (hCF hc), hC_card, fun y hy ↦ ?_⟩
  obtain ⟨w, hwF, hyw⟩ := mem_iUnion₂.mp (hF_cov hy)
  obtain ⟨c, hcC, hwc⟩ := hC_cov w hwF
  refine mem_iUnion₂.mpr ⟨c, hcC, ?_⟩
  rw [mem_ball] at hyw hwc ⊢
  have hγs : 0 < γ * s := mul_pos hγ hs
  linarith only [dist_triangle y w c, hyw, hwc, hγs]

private def HasAffIndep {d : ℕ} (H : Set (Euc d)) (t : ℝ) (m : ℕ) : Prop :=
  ∃ p : Fin m → Euc d,
    (∀ i, p i ∈ H) ∧
    (∀ j : Fin (m - 1), ∀ c : Fin j.val → ℝ,
      t ≤ ‖(p ⟨j.val + 1, by have := j.isLt; omega⟩ - p ⟨0, by have := j.isLt; omega⟩) -
        ∑ l : Fin j.val, c l •
          (p ⟨l.val + 1, by have := j.isLt; have := l.isLt; omega⟩ -
            p ⟨0, by have := j.isLt; omega⟩)‖)

private lemma exists_lowDim_tube_of_not_affineIndep {d : ℕ} (hd : 3 ≤ d)
    {H : Set (Euc d)} {t : ℝ} (hH_ne : H.Nonempty) (hnot : ¬ HasAffIndep H t (d - 1)) :
    ∃ (p₀ : Euc d) (u : Fin (d - ((d - 2) - 1)) → Euc d),
      p₀ ∈ H ∧ Orthonormal ℝ u ∧ ∀ y ∈ H, ‖normalProjCLM u (y - p₀)‖ < t := by
  classical
  let P : ℕ → Prop := fun m ↦ HasAffIndep H t (m + 1)
  have hP0 : P 0 := by
    obtain ⟨x₀, hx₀⟩ := hH_ne
    exact ⟨fun _ ↦ x₀, fun _ ↦ hx₀, fun j ↦ j.elim0⟩
  have hnot_top : ¬ P (d - 2) := by
    dsimp only [P]
    rwa [show d - 2 + 1 = d - 1 by omega]
  let Snat : Finset ℕ := (Finset.range (d - 1)).filter (fun m ↦ P m)
  have h0_mem : 0 ∈ Snat := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hP0⟩
  let m : ℕ := Snat.max' ⟨0, h0_mem⟩
  have hm_mem : m ∈ Snat := Finset.max'_mem Snat ⟨0, h0_mem⟩
  have hm_lt : m < d - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
  have hm_P : P m := (Finset.mem_filter.mp hm_mem).2
  have hm_le : m ≤ d - 3 := by
    by_contra hgt
    have heq : m = d - 2 := by omega
    exact hnot_top (heq ▸ hm_P)
  have hnot_succ : ¬ P (m + 1) := by
    intro hsucc
    have hmem : m + 1 ∈ Snat := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc⟩
    have hle := Finset.le_max' Snat (m + 1) hmem
    omega
  obtain ⟨q, hq_H, hq_ind⟩ := hm_P
  let p₀ : Euc d := q ⟨0, by omega⟩
  let v : Fin m → Euc d := fun l ↦ q ⟨l.val + 1, by omega⟩ - p₀
  let W : Submodule ℝ (Euc d) := Submodule.span ℝ (Set.range v)
  have hW_dim : Module.finrank ℝ W ≤ m := by
    have hrange : W = LinearMap.range (Fintype.linearCombination ℝ v) := by
      rw [Fintype.range_linearCombination]
    rw [hrange]
    have h1 := LinearMap.finrank_range_le (Fintype.linearCombination ℝ v)
    simpa only [Module.finrank_pi, Fintype.card_fin] using h1
  have hW_orth_dim : d - ((d - 2) - 1) ≤ Module.finrank ℝ Wᗮ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal W
    rw [finrank_euclideanSpace_fin] at hadd
    omega
  let b : OrthonormalBasis (Fin (Module.finrank ℝ Wᗮ)) ℝ Wᗮ :=
    (stdOrthonormalBasis ℝ Wᗮ).reindex (Fintype.equivOfCardEq (by simp))
  let u : Fin (d - ((d - 2) - 1)) → Euc d := fun a ↦ (b ⟨a.val, by omega⟩ : Euc d)
  have hu_orth : Orthonormal ℝ u := by
    have hli : Orthonormal ℝ (fun i : Fin (Module.finrank ℝ Wᗮ) ↦ (b i : Euc d)) :=
      Wᗮ.subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal
    exact hli.comp (fun a : Fin (d - ((d - 2) - 1)) ↦ (⟨a.val, by omega⟩ : Fin _))
      (fun a₁ a₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  have hu_mem : ∀ a, u a ∈ Wᗮ := fun a ↦ (b ⟨a.val, by omega⟩).property
  refine ⟨p₀, u, hq_H ⟨0, by omega⟩, hu_orth, fun y hy ↦ ?_⟩
  have hex_c : ∃ c : Fin m → ℝ, ‖(y - p₀) - ∑ l : Fin m, c l • v l‖ < t := by
    by_contra hno
    push Not at hno
    apply hnot_succ
    let q' : Fin (m + 2) → Euc d := fun i ↦ if h : i.val < m + 1 then q ⟨i.val, h⟩ else y
    refine ⟨q', fun i ↦ ?_, fun j c ↦ ?_⟩
    · dsimp only [q']
      split_ifs with h
      · exact hq_H ⟨i.val, h⟩
      · exact hy
    · have hq'0 : q' ⟨0, by omega⟩ = p₀ := by
        simp only [q', Nat.zero_lt_succ, ↓reduceDIte, p₀]
      have hq'l : ∀ l : Fin j.val,
          q' ⟨l.val + 1, by omega⟩ = q ⟨l.val + 1, by omega⟩ := fun l ↦ by
        have hl : l.val + 1 < m + 1 := by omega
        simp only [q', hl, ↓reduceDIte]
      by_cases hjm : j.val < m
      · have hj1 : j.val + 1 < m + 1 := by omega
        have hq'j : q' ⟨j.val + 1, by omega⟩ = q ⟨j.val + 1, hj1⟩ := by
          simp only [q', hj1, ↓reduceDIte]
        rw [hq'j, hq'0]
        simpa only [hq'l, hq'0, p₀] using hq_ind ⟨j.val, hjm⟩ c
      · have hj_eq : j.val = m := by omega
        have hq'j : q' ⟨j.val + 1, by omega⟩ = y := by
          have hnotlt : ¬ j.val + 1 < m + 1 := by omega
          simp only [q', hnotlt, ↓reduceDIte]
        rw [hq'j, hq'0]
        let c' : Fin m → ℝ := fun l ↦ c ⟨l.val, by omega⟩
        have hsum_eq : ∑ l : Fin j.val, c l • (q' ⟨l.val + 1, by omega⟩ - p₀) =
            ∑ l : Fin m, c' l • v l := by
          refine Finset.sum_bij (fun l _ ↦ (⟨l.val, by omega⟩ : Fin m))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun l₁ _ l₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun l _ ↦ ⟨⟨l.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            fun l _ ↦ ?_
          dsimp only [c', v]
          rw [hq'l l]
        rw [hsum_eq]
        exact hno c'
  obtain ⟨c, hc⟩ := hex_c
  let w : Euc d := ∑ l : Fin m, c l • v l
  have hw_W : w ∈ W :=
    Submodule.sum_mem W fun l _ ↦ Submodule.smul_mem W (c l) (Submodule.subset_span ⟨l, rfl⟩)
  have hproj_w : normalProjCLM u w = 0 := by
    rw [normalProjCLM_apply]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [real_inner_comm, hu_mem a w hw_W, zero_smul]
  have hproj_eq : normalProjCLM u (y - p₀) = normalProjCLM u ((y - p₀) - w) := by
    symm; rw [map_sub, hproj_w, sub_zero]
  rw [hproj_eq]
  exact (norm_normalProjCLM_le hu_orth _).trans_lt hc

private lemma hausdorffMeasure_zero_le_of_covers {S : Set (Euc 2)} {B : ℝ} (hB : 0 ≤ B)
    (hcov : ∀ r_min : ℝ, 0 < r_min → HasFineBallCover 0 S r_min B) :
    μH[(2 - 2 : ℝ)] S ≤ ENNReal.ofReal B := by
  classical
  have hcard_le : ∀ A : Finset (Euc 2), (A : Set (Euc 2)) ⊆ S → (A.card : ℝ) ≤ B := by
    intro A hAS
    by_contra hgt; push Not at hgt
    by_cases hA1 : A.card ≤ 1
    · obtain ⟨m, c, r, -, hm_cov, hm_sum⟩ := hcov 1 zero_lt_one
      simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hm_sum
      have hm0 : m = 0 := by
        have hlt_nat : m < A.card := Nat.cast_lt.mp (lt_of_le_of_lt hm_sum hgt); omega
      obtain ⟨x, hxA⟩ := Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_le_of_lt hB hgt))
      obtain ⟨j, -⟩ := mem_iUnion.mp (hm_cov (hAS hxA))
      exact absurd j.isLt (by omega)
    · let P : Finset (Euc 2 × Euc 2) := (A ×ˢ A).filter (fun p ↦ p.1 ≠ p.2)
      obtain ⟨a₁, ha₁, a₂, ha₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
      have hP_ne : P.Nonempty := ⟨(a₁, a₂), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨ha₁, ha₂⟩, hne12⟩⟩
      obtain ⟨p₀, hp₀, hp₀_min⟩ := P.exists_min_image (fun p ↦ dist p.1 p.2) hP_ne
      let d_min : ℝ := dist p₀.1 p₀.2
      have hd_pos : 0 < d_min := dist_pos.mpr (Finset.mem_filter.mp hp₀).2
      obtain ⟨m, c, r, hr, hm_cov, hm_sum⟩ := hcov (d_min / 3) (by positivity)
      simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hm_sum
      have hm_lt : m < A.card := Nat.cast_lt.mp (lt_of_le_of_lt hm_sum hgt)
      have hex_j : ∀ a ∈ A, ∃ j : Fin m, a ∈ ball (c j) (r j) := fun a ha ↦
        mem_iUnion.mp (hm_cov (hAS ha))
      have hm_pos : 0 < m := by
        obtain ⟨j, -⟩ := hex_j a₁ ha₁; exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      let f : Euc 2 → Fin m := fun a ↦
        if ha : a ∈ A then (hex_j a ha).choose else ⟨0, hm_pos⟩
      have hcard_lt : (Finset.univ : Finset (Fin m)).card < A.card := by
        simpa only [Finset.card_univ, Fintype.card_fin] using hm_lt
      obtain ⟨x₁, hx₁, x₂, hx₂, hne, hfeq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to
          hcard_lt (fun a _ ↦ Finset.mem_univ (f a))
      let j : Fin m := f x₁
      have hx₁_ball : x₁ ∈ ball (c j) (r j) := by
        simpa only [j, f, hx₁, ↓reduceDIte] using (hex_j x₁ hx₁).choose_spec
      have hx₂_ball : x₂ ∈ ball (c j) (r j) := by
        have hfj : (hex_j x₂ hx₂).choose = j := by
          simpa only [j, f, hx₂, ↓reduceDIte] using hfeq.symm
        rw [← hfj]; exact (hex_j x₂ hx₂).choose_spec
      have hdist_ge : d_min ≤ dist x₁ x₂ := hp₀_min (x₁, x₂) (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx₁, hx₂⟩, hne⟩)
      rw [mem_ball] at hx₁_ball hx₂_ball
      have htri := dist_triangle x₁ (c j) x₂
      rw [dist_comm (c j) x₂] at htri
      linarith only [hdist_ge, htri, hx₁_ball, hx₂_ball, (hr j).2, hd_pos]
  have hS_fin : S.Finite := by
    by_contra hinf
    obtain ⟨A, hAS, hAcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Nat.floor B + 1)
    have hle := hcard_le A hAS; rw [hAcard] at hle; push_cast at hle
    linarith only [hle, Nat.lt_floor_add_one B]
  rw [hausdorffMeasure_planar_codim_two_eq_count, Measure.count_apply_finite S hS_fin,
    ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal
    (hcard_le hS_fin.toFinset fun _ hx ↦ hS_fin.mem_toFinset.mp hx)

private lemma hausdorffMeasure_le_of_fine_covers {d : ℕ} (hd : 3 ≤ d)
    {S : Set (Euc d)} {B : ℝ}
    (hcov : ∀ r_min : ℝ, 0 < r_min → HasFineBallCover (d - 2) S r_min B) :
    μH[(d - 2 : ℝ)] S ≤ ENNReal.ofReal ((2 : ℝ) ^ (d - 2) * B) := by
  let k : ℕ := d - 2
  have hk_pos : 1 ≤ k := by omega
  have hk_cast : ((k : ℕ) : ℝ) = (d : ℝ) - 2 := by
    dsimp only [k]
    rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]
  rw [← hk_cast, Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun δ hδ ↦ ?_
  obtain ⟨ρ, -, hρ_pos_enn, hρ_lt⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp (lt_min hδ (zero_lt_one : (0 : ℝ≥0∞) < 1))
  have hρ_pos : 0 < ρ := ENNReal.ofReal_pos.mp hρ_pos_enn
  have hρ_le_δ : ENNReal.ofReal ρ ≤ δ := (lt_min_iff.mp hρ_lt).1.le
  obtain ⟨m, c, r, hr, hm_cov, hm_sum⟩ := hcov (ρ / 2) (half_pos hρ_pos)
  let t : ℕ → Set (Euc d) := fun n ↦
    if h : n < m then ball (c ⟨n, h⟩) (r ⟨n, h⟩) else ∅
  have hdiam_ball : ∀ j : Fin m, Metric.ediam (ball (c j) (r j)) ≤ ENNReal.ofReal (2 * r j) :=
    fun j ↦ Metric.ediam_le fun x hx y hy ↦ by
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by linarith only [(hr j).1])]
      have hx' : dist x (c j) < r j := mem_ball.mp hx
      have hy' : dist (c j) y < r j := by rw [dist_comm]; exact mem_ball.mp hy
      linarith only [dist_triangle x (c j) y, hx', hy']
  have hcov_t : S ⊆ ⋃ n : ℕ, t n := fun x hx ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hm_cov hx)
    refine mem_iUnion.mpr ⟨j.val, ?_⟩
    simpa only [t, j.isLt, ↓reduceDIte, Fin.eta] using hj
  have hdiam_t : ∀ n : ℕ, Metric.ediam (t n) ≤ δ := fun n ↦ by
    dsimp only [t]
    split_ifs with h
    · exact (hdiam_ball ⟨n, h⟩).trans
        ((ENNReal.ofReal_le_ofReal (by linarith only [(hr ⟨n, h⟩).2])).trans hρ_le_δ)
    · simp
  refine (iInf₂_le t hcov_t).trans ((iInf_le _ hdiam_t).trans ?_)
  have hle_tsum : (∑' n : ℕ, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (k : ℝ)) ≤
      ∑' n : ℕ, Metric.ediam (t n) ^ (k : ℝ) :=
    tsum_le_tsum fun n ↦ iSup_le fun _ ↦ le_rfl
  refine hle_tsum.trans ?_
  have htsum_eq : ∑' n : ℕ, Metric.ediam (t n) ^ (k : ℝ) =
      ∑ j : Fin m, Metric.ediam (ball (c j) (r j)) ^ k := by
    rw [tsum_eq_sum (s := Finset.range m)]
    · rw [← Fin.sum_univ_eq_sum_range (fun n ↦ Metric.ediam (t n) ^ (k : ℝ)) m]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [t, j.isLt, ↓reduceDIte, Fin.eta, ENNReal.rpow_natCast]
    · intro n hn
      have hge : ¬ n < m := by simpa [Finset.mem_range] using hn
      simp only [t, hge, ↓reduceDIte, Metric.ediam_empty, ENNReal.rpow_natCast,
        zero_pow (by omega : k ≠ 0)]
  rw [htsum_eq]
  calc ∑ j : Fin m, Metric.ediam (ball (c j) (r j)) ^ k
      ≤ ∑ j : Fin m, ENNReal.ofReal (2 * r j) ^ k :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left (hdiam_ball j) k
    _ = ∑ j : Fin m, ENNReal.ofReal ((2 : ℝ) ^ k * r j ^ k) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [← ENNReal.ofReal_pow (by linarith only [(hr j).1]), mul_pow]
    _ = ENNReal.ofReal (∑ j : Fin m, (2 : ℝ) ^ k * r j ^ k) :=
        (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by
          exact mul_nonneg (by positivity) (pow_nonneg (hr j).1.le k)).symm
    _ = ENNReal.ofReal ((2 : ℝ) ^ k * ∑ j : Fin m, r j ^ k) := by rw [← Finset.mul_sum]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ k * B) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm_sum (by positivity))

private lemma dyadic_mono_pow {f : ℝ → ℝ} {r_max : ℝ}
    (hf : ∀ r : ℝ, 0 < r → r ≤ r_max → f r ≤ f (2 * r))
    {r : ℝ} (hr : 0 < r) (m : ℕ) (hm : (2 : ℝ) ^ m * r ≤ 2 * r_max) :
    f r ≤ f ((2 : ℝ) ^ m * r) := by
  induction m with
  | zero => rw [pow_zero, one_mul]
  | succ m ih =>
    have hpow : (2 : ℝ) ^ (m + 1) * r = 2 * ((2 : ℝ) ^ m * r) := by rw [pow_succ]; ring
    have hhalf : (2 : ℝ) ^ m * r ≤ r_max := by linarith only [hm, hpow]
    have hpos : 0 < (2 : ℝ) ^ m * r := mul_pos (pow_pos zero_lt_two m) hr
    exact (ih (by linarith only [hhalf, hpos])).trans (hpow ▸ hf _ hpos hhalf)

private lemma two_pow_three_mul_le_half {kL : ℕ} {r_freq s : ℝ}
    (hs : s ≤ r_freq / (2 : ℝ) ^ (kL + 4)) :
    (2 : ℝ) ^ (kL + 3) * s ≤ r_freq / 2 := by
  have h2 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (kL + 3))
  have hpow : (2 : ℝ) ^ (kL + 3) * (r_freq / (2 : ℝ) ^ (kL + 4)) = r_freq / 2 := by
    have h4 : (2 : ℝ) ^ (kL + 4) = (2 : ℝ) ^ (kL + 3) * 2 := by rw [pow_succ]
    rw [h4]
    field_simp [(pow_pos (zero_lt_two (α := ℝ)) (kL + 3)).ne']
  linarith only [h2, hpow]

private lemma lt_half_add_ceil_mul {Θ_max η₂ : ℝ} (hη₂ : 0 < η₂) :
    Θ_max < 1 / 2 + ((Nat.ceil ((Θ_max - 1 / 2) / η₂) + 1 : ℕ) : ℝ) * η₂ := by
  have h1 := Nat.le_ceil ((Θ_max - 1 / 2) / η₂)
  have h2 : (Θ_max - 1 / 2) / η₂ < ((Nat.ceil ((Θ_max - 1 / 2) / η₂) + 1 : ℕ) : ℝ) := by
    push_cast; linarith only [h1]
  linarith only [(div_lt_iff₀ hη₂).mp h2]

private lemma halfBall_fineCover_of_local {d k : ℕ} {D : Set (Euc d)} {z : Euc d}
    {s r_min B₀ : ℝ} (hs : 0 < s) (hB₀ : 0 ≤ B₀) (hD : D ⊆ ball z s)
    (hloc : ∀ c ∈ D, HasFineBallCover k (D ∩ ball c (s / 2)) r_min B₀) :
    HasFineBallCover k D r_min ((9 : ℝ) ^ d * B₀) := by
  obtain ⟨Z, hZ_D, -, hZ_card, hZ_cov⟩ :=
    exists_separated_ball_cover hs (by positivity : 0 < s / 4) hD
  have hZ_9d : (Z.card : ℝ) ≤ (9 : ℝ) ^ d := by
    have hrat : 2 * s / (s / 4) + 1 = 9 := by field_simp [hs.ne']; ring
    rwa [hrat] at hZ_card
  have hD_sub : D ⊆ ⋃ c ∈ (Z : Set (Euc d)), D ∩ ball c (s / 2) := fun y hy ↦ by
    obtain ⟨c, hcZ, hyc⟩ := mem_iUnion₂.mp (hZ_cov hy)
    rw [show 2 * (s / 4) = s / 2 by ring] at hyc
    exact mem_iUnion₂.mpr ⟨c, hcZ, hy, hyc⟩
  refine hasFineBallCover_mono hD_sub ?_
    (hasFineBallCover_biUnion Z (fun c ↦ D ∩ ball c (s / 2)) r_min (fun _ ↦ B₀)
      fun c hc ↦ hloc c (hZ_D c hc))
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hZ_9d hB₀

private lemma unitBall_fineCover_of_local {d k : ℕ} {S_tot : Set (Euc d)}
    {r_init r_min B₀ : ℝ} (hr_init : 0 < r_init) (hB₀ : 0 ≤ B₀)
    (hS : S_tot ⊆ ball (0 : Euc d) 1)
    (hloc : ∀ c ∈ S_tot, HasFineBallCover k (S_tot ∩ ball c r_init) r_min B₀) :
    HasFineBallCover k S_tot r_min ((4 / r_init + 1) ^ d * B₀) := by
  obtain ⟨Z, hZ_S, -, hZ_card, hZ_cov⟩ := exists_separated_ball_cover
    (S := S_tot) (z := (0 : Euc d)) (s := 1) (r' := r_init / 2) zero_lt_one
    (half_pos hr_init) hS
  have hZ_bd : (Z.card : ℝ) ≤ (4 / r_init + 1) ^ d := by
    have hrat : 2 * 1 / (r_init / 2) + 1 = 4 / r_init + 1 := by
      field_simp [hr_init.ne']; ring
    rwa [hrat] at hZ_card
  have hS_sub : S_tot ⊆ ⋃ c ∈ (Z : Set (Euc d)), S_tot ∩ ball c r_init := fun y hy ↦ by
    obtain ⟨c, hcZ, hyc⟩ := mem_iUnion₂.mp (hZ_cov hy)
    rw [show 2 * (r_init / 2) = r_init by ring] at hyc
    exact mem_iUnion₂.mpr ⟨c, hcZ, hy, hyc⟩
  refine hasFineBallCover_mono hS_sub ?_
    (hasFineBallCover_biUnion Z (fun c ↦ S_tot ∩ ball c r_init) r_min (fun _ ↦ B₀)
      fun c hc ↦ hloc c (hZ_S c hc))
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hZ_bd hB₀

end GeometricCoveringHelpers

section PlanarCase

private def planarCoverConst : ℕ → ℕ
  | 0 => 0
  | n + 1 => 81 * planarCoverConst n + 1

private lemma normalProjCLM_eq_self_dim_two {w : Fin (2 - (2 - 2)) → Euc 2}
    (hw : Orthonormal ℝ w) (v : Euc 2) : normalProjCLM w v = v := by
  obtain ⟨ι, -, hsurj⟩ :=
    exists_orthonormal_tangent_isometry (d := 2) (k := 2 - 2) (by omega) hw
  obtain ⟨u, hu⟩ := hsurj (tangentProjCLM w v) (normalProjCLM_tangentProjCLM hw v)
  have htan0 : tangentProjCLM w v = 0 := by
    have hu0 : u = 0 := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) u 0
    rw [← hu, hu0, map_zero]
  rw [tangentProjCLM_apply] at htan0
  exact (sub_eq_zero.mp htan0).symm

private lemma huangJiang_case_two {lam α M N₀ : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (hα_pos : 0 < α) (hα_lt : α < 1)
    (hM : 0 ≤ M) (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : Euc 2 → Matrix (Fin 2) (Fin 2) ℝ) (u : Euc 2 → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : Euc 2) 4, ∃ y ∈ ball (0 : Euc 2) 4, u x ≠ u y) →
        μH[(2 - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤
          ENNReal.ofReal C := by
  classical
  let kL : ℕ := ellipticDyadicShift lam
  obtain ⟨C_mod, Θ_max, r_freq, hC_mod_pos, _, hr_freq_pos, _, hfreq_all⟩ :=
    exists_monotone_adapted_freq (d := 2) le_rfl hlam_pos hlam_le hα_pos hα_lt hM hN₀
  obtain ⟨η₂, r_off, hη₂_pos, hr_off_pos, _, hoff_all⟩ :=
    exists_elliptic_offPlane_and_freq_close (d := 2) le_rfl hlam_pos hlam_le hα_pos hα_lt hM hN₀
      hC_mod_pos (γ := 1 / 4) (ρ := 1 / 4) (ε := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let r_init : ℝ := min (r_freq / (2 : ℝ) ^ (kL + 4)) (min r_off (1 / 16))
  have hr_init_pos : 0 < r_init :=
    lt_min (div_pos hr_freq_pos (by positivity)) (lt_min hr_off_pos (by norm_num))
  have hr_init_freq : ∀ s : ℝ, s ≤ r_init → (2 : ℝ) ^ (kL + 3) * s ≤ r_freq / 2 :=
    fun s hs ↦ two_pow_three_mul_le_half (hs.trans (min_le_left _ _))
  let n_max : ℕ := Nat.ceil ((Θ_max - 1 / 2) / η₂) + 1
  let C : ℝ := (4 / r_init + 1) ^ 2 * (planarCoverConst n_max : ℝ) + 1
  refine ⟨C, by positivity, fun A u hA hM_hol hsol hdoub hnc ↦ ?_⟩
  let Θ : Euc 2 → ℝ → ℝ := fun x r ↦ modFreq C_mod (freqErrExp 2 α) A u x r
  have hfreq := hfreq_all A u hA hM_hol hsol hdoub hnc
  have hoff := hoff_all A u hA hM_hol hsol hdoub hnc
  have hind : ∀ n : ℕ, ∀ (z : Euc 2) (s : ℝ) (S : Set (Euc 2)),
      z ∈ ball (0 : Euc 2) (5 / 4) → 0 < s → s ≤ r_init →
      S ⊆ ellipticCriticalSet u (ball 0 4) ∩ ball 0 1 ∩ ball z s →
      (∀ y ∈ S, Θ y ((2 : ℝ) ^ (kL + 3) * s) < 1 / 2 + (n : ℝ) * η₂) →
      ∀ r_min : ℝ, 0 < r_min → HasFineBallCover 0 S r_min (planarCoverConst n : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro z s S _ hs hs_le hS hcap r_min _
      have hS_emp : S = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
        have hy32 : y ∈ ball (0 : Euc 2) (3 / 2) := ball_subset_ball (by norm_num) (hS hy).1.2
        have hrad_le : (2 : ℝ) ^ (kL + 3) * s ≤ r_freq := by
          linarith only [hr_init_freq s hs_le, hr_freq_pos]
        have hge : 1 / 2 ≤ Θ y ((2 : ℝ) ^ (kL + 3) * s) :=
          (hfreq y hy32 _ (by positivity) hrad_le).2.2.1
        have hlt := hcap y hy
        simp only [Nat.cast_zero, zero_mul, add_zero] at hlt
        linarith only [hge, hlt]
      rw [hS_emp]
      exact hasFineBallCover_empty (Nat.cast_nonneg _)
    | succ n ih_n =>
      intro z s S hz hs hs_le hS hcap r_min hr_min
      obtain ⟨a, ha⟩ :=
        exists_pow_lt_of_lt_one (div_pos hr_min hs) (by norm_num : (1 / 2 : ℝ) < 1)
      have ha_le : (1 / 2 : ℝ) ^ a * s ≤ r_min :=
        (mul_le_mul_of_nonneg_right ha.le hs.le).trans_eq (div_mul_cancel₀ r_min hs.ne')
      have hinner : ∀ a : ℕ, ∀ (z : Euc 2) (s : ℝ) (S : Set (Euc 2)),
          z ∈ ball (0 : Euc 2) (5 / 4) → 0 < s → s ≤ r_init →
          (1 / 2 : ℝ) ^ a * s ≤ r_min →
          S ⊆ ellipticCriticalSet u (ball 0 4) ∩ ball 0 1 ∩ ball z s →
          (∀ y ∈ S, Θ y ((2 : ℝ) ^ (kL + 3) * s) < 1 / 2 + ((n + 1 : ℕ) : ℝ) * η₂) →
          HasFineBallCover 0 S r_min (planarCoverConst (n + 1) : ℝ) := by
        intro a
        induction a with
        | zero =>
          intro z s S _ hs _ ha0 hS _
          rw [pow_zero, one_mul] at ha0
          refine hasFineBallCover_single hs ha0 (fun y hy ↦ (hS hy).2) ?_
          rw [pow_zero, planarCoverConst]; push_cast
          linarith only [Nat.cast_nonneg (α := ℝ) (planarCoverConst n)]
        | succ a ih_a =>
          intro z s S hz hs hs_le ha_s hS hcap
          let H : Set (Euc 2) :=
            {y ∈ S | 1 / 2 + (n : ℝ) * η₂ ≤ Θ y ((2 : ℝ) ^ (kL + 2) * s)}
          have hpow_half : (2 : ℝ) ^ (kL + 3) * (s / 2) = (2 : ℝ) ^ (kL + 2) * s := by
            rw [pow_succ]; ring
          by_cases hH_ne : H.Nonempty
          · obtain ⟨p₀, hp₀_S, hp₀_lb⟩ := hH_ne
            have hz32 : z ∈ ball (0 : Euc 2) (3 / 2) := ball_subset_ball (by norm_num) hz
            have hs_off : s ≤ r_off := hs_le.trans ((min_le_right _ _).trans (min_le_left _ _))
            let p : Fin (2 - 1) → Euc 2 := fun _ ↦ p₀
            have hp_pinch : ∀ i : Fin (2 - 1),
                Θ (p i) ((2 : ℝ) ^ (kL + 3) * s) -
                  Θ (p i) ((2 : ℝ) ^ (kL + 2) * s) ≤ η₂ := fun _ ↦ by
              have hlt := hcap p₀ hp₀_S
              push_cast at hlt; dsimp only [p]; linarith only [hlt, hp₀_lb]
            obtain ⟨w, hw_orth, -, hoff_w, -⟩ := hoff z p hz32 hs hs_off
              (fun _ ↦ (hS hp₀_S).2) (fun j ↦ j.elim0) hp_pinch
            have hS_sub :
                S ⊆ ellipticCriticalSet u (ball 0 4) ∩ ball 0 1 ∩ ball p₀ (s / 2) := by
              intro y hy
              refine ⟨(hS hy).1, ?_⟩
              have hy2s : y ∈ ellipticCriticalSet u (ball 0 4) ∩ ball z (2 * s) :=
                ⟨(hS hy).1.1, ball_subset_ball (by linarith only [hs]) (hS hy).2⟩
              have hdist := hoff_w y hy2s
              dsimp only [p] at hdist
              rw [normalProjCLM_eq_self_dim_two hw_orth] at hdist
              rw [mem_ball, dist_eq_norm]; linarith only [hdist, hs]
            have hp₀_54 : p₀ ∈ ball (0 : Euc 2) (5 / 4) :=
              ball_subset_ball (by norm_num) (hS hp₀_S).1.2
            have ha'_le : (1 / 2 : ℝ) ^ a * (s / 2) ≤ r_min := by
              have heq : (1 / 2 : ℝ) ^ a * (s / 2) = (1 / 2 : ℝ) ^ (a + 1) * s := by
                rw [pow_succ]; ring
              linarith only [ha_s, heq]
            have hcap' : ∀ y ∈ S,
                Θ y ((2 : ℝ) ^ (kL + 3) * (s / 2)) < 1 / 2 + ((n + 1 : ℕ) : ℝ) * η₂ := by
              intro y hy
              rw [hpow_half]
              have hy32 : y ∈ ball (0 : Euc 2) (3 / 2) :=
                ball_subset_ball (by norm_num) (hS hy).1.2
              have h2r : 2 * ((2 : ℝ) ^ (kL + 2) * s) = (2 : ℝ) ^ (kL + 3) * s := by
                rw [pow_succ]; ring
              have hle_rf : (2 : ℝ) ^ (kL + 2) * s ≤ r_freq := by
                linarith only [hr_init_freq s hs_le, h2r, hr_freq_pos]
              have hmono :=
                (hfreq y hy32 ((2 : ℝ) ^ (kL + 2) * s) (by positivity) hle_rf).2.2.2.2
              rw [h2r] at hmono
              exact hmono.trans_lt (hcap y hy)
            exact ih_a p₀ (s / 2) S hp₀_54 (half_pos hs) (by linarith only [hs, hs_le]) ha'_le
              hS_sub hcap'
          · have hcov := halfBall_fineCover_of_local (k := 0) hs
              (Nat.cast_nonneg (planarCoverConst n)) (fun y hy ↦ (hS hy).2) fun c hc ↦
              ih_n c (s / 2) (S ∩ ball c (s / 2))
                (ball_subset_ball (by norm_num) (hS hc).1.2)
                (half_pos hs) (by linarith only [hs, hs_le])
                (fun y hy ↦ ⟨(hS hy.1).1, hy.2⟩)
                (fun y hy ↦ by
                  rw [hpow_half]
                  by_contra hge; push Not at hge
                  exact hH_ne ⟨y, hy.1, hge⟩) r_min hr_min
            refine hasFineBallCover_mono Subset.rfl ?_ hcov
            rw [planarCoverConst]; push_cast; norm_num
      exact hinner a z s S hz hs hs_le ha_le hS hcap
  let S_tot : Set (Euc 2) := ellipticCriticalSet u (ball 0 4) ∩ ball 0 1
  have hΘ_lt : Θ_max < 1 / 2 + (n_max : ℝ) * η₂ := lt_half_add_ceil_mul hη₂_pos
  refine hausdorffMeasure_zero_le_of_covers (by positivity : 0 ≤ C) fun r_min hr_min ↦ ?_
  have hcov := unitBall_fineCover_of_local (S_tot := S_tot) (k := 0) hr_init_pos
    (Nat.cast_nonneg (planarCoverConst n_max)) (fun _ hy ↦ hy.2) fun c hc ↦
    hind n_max c r_init (S_tot ∩ ball c r_init)
      (ball_subset_ball (by norm_num) hc.2) hr_init_pos le_rfl
      (fun _ hy ↦ ⟨hy.1, hy.2⟩)
      (fun y hy ↦ ((hfreq y (ball_subset_ball (by norm_num) hy.1.2) _ (by positivity)
        (by linarith only [hr_init_freq r_init le_rfl, hr_freq_pos])).2.2.2.1).trans_lt hΘ_lt)
      r_min hr_min
  exact hasFineBallCover_mono Subset.rfl (by dsimp only [C]; linarith only []) hcov

end PlanarCase

section HighDimCase

private def highDimCoverConst (d : ℕ) (C_Reif : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 2 * C_Reif * (1 + (9 : ℝ) ^ d * highDimCoverConst d C_Reif n)

private lemma highDimCoverConst_nonneg (d : ℕ) {C_Reif : ℝ} (hC : 0 ≤ C_Reif) (n : ℕ) :
    0 ≤ highDimCoverConst d C_Reif n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [highDimCoverConst]
    exact mul_nonneg (by positivity) (by positivity)

private lemma telescoping_diff_sum (f : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ ℓ ∈ Finset.Icc 1 K, (f ℓ - f (ℓ + 1)) = f 1 - f (K + 1) := by
  induction K with
  | zero => omega
  | succ K ih =>
    rcases Nat.eq_zero_or_pos K with rfl | hK_pos
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), ih hK_pos]
      ring

private def neckUncovered {d : ℕ} (S : Set (Euc d)) (z₀ : Euc d) (R ρ : ℝ) (b : ℕ)
    (isTypeII : Euc d → ℝ → Prop) : ℕ → Set (Euc d)
  | 0 => S
  | j + 1 =>
    let Uj := neckUncovered S z₀ R ρ b isTypeII j
    let σj := ρ ^ (j + 1) * R
    let Wj := sepBallCover Uj z₀ R (σj / 2)
    Uj \ ⋃ c ∈ {c : Euc d | c ∈ Wj ∧ (j = b ∨ ¬ isTypeII c σj)}, ball c σj

private lemma neck_decomp_packing {d kL k_ρ : ℕ} (hd : 3 ≤ d)
    {Θ : Euc d → ℝ → ℝ} {r_freq C_β r_β C_Reif η₁ E_cap R : ℝ}
    (hr_freq_pos : 0 < r_freq) (hC_β_pos : 0 < C_β) (hReif : reifenbergPackConst d ≤ C_Reif)
    (hη₁_eq : C_β * η₁ = (reifenbergDelta d) ^ 2)
    (hR_pos : 0 < R) (hR_freq : (2 : ℝ) ^ (kL + 3) * R ≤ r_freq / 2)
    (hR_β : R ≤ r_β) (hR_16 : R ≤ 1 / 16)
    {z₀ : Euc d} (hz₀ : z₀ ∈ ball (0 : Euc d) (5 / 4))
    {S : Set (Euc d)} (hS_ball : S ⊆ ball z₀ R)
    (hmono : ∀ y ∈ S, ∀ r : ℝ, 0 < r → r ≤ r_freq → Θ y r ≤ Θ y (2 * r))
    (hbeta_ell : ∀ {m : ℕ} (x : Fin m → Euc d) (r : Fin m → ℝ)
      (J : Finset (Fin m)) (w : Euc d) {s : ℝ},
      w ∈ ball (0 : Euc d) (3 / 2) → 0 < s → s ≤ r_β →
      (∀ i ∈ J, 0 ≤ r i) → (∀ i ∈ J, x i ∈ S) →
      jonesBetaSq (d - 2) x r J w s ≤ C_β * s⁻¹ ^ (d - 2) *
        ∑ i ∈ J, (ball w s).indicator
          (fun _ ↦ r i ^ (d - 2) *
            (Θ (x i) ((2 : ℝ) ^ (kL + 3) * s) - Θ (x i) ((2 : ℝ) ^ (kL + 2) * s))) (x i))
    (b : ℕ) (isTypeII : Euc d → ℝ → Prop)
    (hcap : ∀ y ∈ S, Θ y ((2 : ℝ) ^ (kL + 3) * R) < E_cap)
    (hroot_lb : ∀ y ∈ S, E_cap - η₁ ≤ Θ y (((1 / 2 : ℝ) ^ k_ρ) * R))
    (hstep_lb : ∀ c ∈ S, ∀ j < b, isTypeII c (((1 / 2 : ℝ) ^ k_ρ) ^ (j + 1) * R) →
      ∀ y ∈ S ∩ ball c (((1 / 2 : ℝ) ^ k_ρ) ^ (j + 1) * R),
        E_cap - η₁ ≤ Θ y (((1 / 2 : ℝ) ^ k_ρ) ^ (j + 2) * R)) :
    let ρ : ℝ := (1 / 2 : ℝ) ^ k_ρ
    ∃ (N : ℕ) (j_of : Fin N → ℕ) (x : Fin N → Euc d),
      (∀ i, j_of i ≤ b ∧ x i ∈ S ∧
        (j_of i < b → ¬ isTypeII (x i) (ρ ^ (j_of i + 1) * R))) ∧
      S ⊆ ⋃ i : Fin N, ball (x i) (ρ ^ (j_of i + 1) * R) ∧
      ∑ i : Fin N, (ρ ^ (j_of i + 1) * R) ^ (d - 2) ≤ C_Reif * R ^ (d - 2) := by
  classical
  let ρ : ℝ := (1 / 2 : ℝ) ^ k_ρ
  have hρ_pos : 0 < ρ := by positivity
  have hρ_le1 : ρ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let σ : ℕ → ℝ := fun j ↦ ρ ^ (j + 1) * R
  have hσ_pos : ∀ j, 0 < σ j := fun j ↦ by positivity
  have hσ_le : ∀ j, σ j ≤ R := fun j ↦ by
    have hpow : ρ ^ (j + 1) ≤ 1 := pow_le_one₀ hρ_pos.le hρ_le1
    dsimp only [σ]; nlinarith only [hpow, hR_pos]
  have hσ_anti : ∀ {j₁ j₂}, j₁ ≤ j₂ → σ j₂ ≤ σ j₁ := fun hle ↦ by
    dsimp only [σ]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hρ_pos.le hρ_le1 (Nat.add_le_add_right hle 1)) hR_pos.le
  let U : ℕ → Set (Euc d) := neckUncovered S z₀ R ρ b isTypeII
  let W : ℕ → Finset (Euc d) := fun j ↦ sepBallCover (U j) z₀ R (σ j / 2)
  let L : ℕ → Finset (Euc d) := fun j ↦
    (W j).filter (fun c ↦ j = b ∨ ¬ isTypeII c (σ j))
  have hU_succ : ∀ j,
      U (j + 1) = U j \ ⋃ c ∈ (L j : Set (Euc d)), ball c (σ j) := fun j ↦ by
    change U j \ ⋃ c ∈ {c : Euc d | c ∈ W j ∧ (j = b ∨ ¬ isTypeII c (σ j))},
      ball c (σ j) = _
    congr 1; ext y; simp [L]
  have hU_sub : ∀ j, U j ⊆ S := by
    intro j; induction j with
    | zero => exact Subset.rfl
    | succ j ih => rw [hU_succ]; exact sdiff_subset.trans ih
  have hU_anti : ∀ {j₁ j₂}, j₁ ≤ j₂ → U j₂ ⊆ U j₁ := by
    intro j₁ j₂ hle
    induction hle with
    | refl => exact Subset.rfl
    | step _ ih => rw [hU_succ]; exact sdiff_subset.trans ih
  have hW_spec : ∀ j,
      (∀ c ∈ W j, c ∈ U j) ∧
      (∀ c₁ ∈ W j, ∀ c₂ ∈ W j, c₁ ≠ c₂ → σ j / 2 ≤ ‖c₁ - c₂‖) ∧
      U j ⊆ ⋃ c ∈ (W j : Set (Euc d)), ball c (σ j) := fun j ↦ by
    have hsp := sepBallCover_spec hR_pos (half_pos (hσ_pos j)) ((hU_sub j).trans hS_ball)
    refine ⟨hsp.1, hsp.2.1, ?_⟩
    simpa only [show 2 * (σ j / 2) = σ j by ring] using hsp.2.2.2
  have hU_lb : ∀ j, j ≤ b → ∀ y ∈ U j, E_cap - η₁ ≤ Θ y (σ j) := by
    intro j
    induction j with
    | zero =>
      intro _ y hy
      dsimp only [σ]; rw [pow_one]
      exact hroot_lb y hy
    | succ j ih =>
      intro hjb y hy
      rw [hU_succ] at hy
      obtain ⟨c, hcW, hyc⟩ := mem_iUnion₂.mp ((hW_spec j).2.2 hy.1)
      have hc_notL : c ∉ L j := fun hcL ↦ hy.2 (mem_iUnion₂.mpr ⟨c, hcL, hyc⟩)
      have hc_II : isTypeII c (σ j) := by
        by_contra hno
        exact hc_notL (Finset.mem_filter.mpr ⟨hcW, Or.inr hno⟩)
      exact hstep_lb c (hU_sub j ((hW_spec j).1 c hcW)) j (by omega) hc_II y
        ⟨hU_sub j hy.1, hyc⟩
  have hS_cov_m : ∀ m : ℕ, S ⊆ U m ∪
      ⋃ j ∈ (Finset.range m : Set ℕ), ⋃ c ∈ (L j : Set (Euc d)), ball c (σ j) := by
    intro m; induction m with
    | zero => simp [U, neckUncovered]
    | succ m ih =>
      intro y hy
      rcases ih hy with hyU | hycov
      · by_cases hyL : y ∈ ⋃ c ∈ (L m : Set (Euc d)), ball c (σ m)
        · exact Or.inr (mem_iUnion₂.mpr ⟨m, by simp, hyL⟩)
        · exact Or.inl (by rw [hU_succ]; exact ⟨hyU, hyL⟩)
      · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hycov
        refine Or.inr (mem_iUnion₂.mpr ⟨j, ?_, hyj⟩)
        simp only [Finset.mem_coe, Finset.mem_range] at hj ⊢; omega
  have hU_top_emp : U (b + 1) = ∅ := by
    rw [hU_succ, sdiff_eq_empty]
    have hLb : L b = W b := Finset.filter_true_of_mem fun _ _ ↦ Or.inl rfl
    rw [hLb]; exact (hW_spec b).2.2
  have hS_cov_all : S ⊆
      ⋃ j ∈ (Finset.range (b + 1) : Set ℕ), ⋃ c ∈ (L j : Set (Euc d)), ball c (σ j) := by
    have h := hS_cov_m (b + 1)
    rwa [hU_top_emp, Set.empty_union] at h
  let Leaves : Finset (ℕ × Euc d) :=
    (Finset.range (b + 1)).biUnion (fun j ↦ (L j).image (fun c ↦ (j, c)))
  let N : ℕ := Leaves.card
  let e : Fin N ≃ {p : ℕ × Euc d // p ∈ Leaves} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Leaves)).symm
  let j_of : Fin N → ℕ := fun i ↦ (e i).val.1
  let x : Fin N → Euc d := fun i ↦ (e i).val.2
  let r : Fin N → ℝ := fun i ↦ σ (j_of i)
  have hi_mem : ∀ i : Fin N, j_of i ≤ b ∧ x i ∈ L (j_of i) := fun i ↦ by
    have hp := (e i).property
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj_rng, hp_img⟩
    rcases Finset.mem_image.mp hp_img with ⟨c, hcL, heq⟩
    have hj_eq : j_of i = j := by dsimp only [j_of]; rw [← heq]
    have hx_eq : x i = c := by dsimp only [x]; rw [← heq]
    rw [hj_eq, hx_eq]
    exact ⟨by have := Finset.mem_range.mp hj_rng; omega, hcL⟩
  have hx_U : ∀ i : Fin N, x i ∈ U (j_of i) := fun i ↦
    (hW_spec (j_of i)).1 (x i) (Finset.mem_filter.mp (hi_mem i).2).1
  have hx_S : ∀ i : Fin N, x i ∈ S := fun i ↦ hU_sub (j_of i) (hx_U i)
  have hsep : ∀ i₁ ∈ (Finset.univ : Finset (Fin N)),
      ∀ i₂ ∈ (Finset.univ : Finset (Fin N)),
      i₁ ≠ i₂ → r i₁ / 5 + r i₂ / 5 ≤ ‖x i₁ - x i₂‖ := by
    intro i₁ _ i₂ _ hne
    have hpair_ne : (j_of i₁, x i₁) ≠ (j_of i₂, x i₂) := fun heq ↦ by
      apply hne
      apply e.injective
      exact Subtype.ext heq
    rcases lt_trichotomy (j_of i₁) (j_of i₂) with hlt | heq | hgt
    · have hx₂_in : x i₂ ∈ U (j_of i₁ + 1) := hU_anti (by omega) (hx_U i₂)
      rw [hU_succ] at hx₂_in
      have hnot_ball : x i₂ ∉ ball (x i₁) (σ (j_of i₁)) := fun hb ↦
        hx₂_in.2 (mem_iUnion₂.mpr ⟨x i₁, (hi_mem i₁).2, hb⟩)
      rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at hnot_ball
      have hle := hσ_anti hlt.le
      dsimp only [r]; linarith only [hnot_ball, hle, hσ_pos (j_of i₁)]
    · have hc_ne : x i₁ ≠ x i₂ := fun hc ↦ hpair_ne (Prod.ext heq hc)
      have hc₁ : x i₁ ∈ W (j_of i₁) := (Finset.mem_filter.mp (hi_mem i₁).2).1
      have hc₂ : x i₂ ∈ W (j_of i₁) := by
        rw [heq]; exact (Finset.mem_filter.mp (hi_mem i₂).2).1
      have hdist := (hW_spec (j_of i₁)).2.1 (x i₁) hc₁ (x i₂) hc₂ hc_ne
      dsimp only [r]; rw [heq] at hdist ⊢
      linarith only [hdist, hσ_pos (j_of i₂)]
    · have hx₁_in : x i₁ ∈ U (j_of i₂ + 1) := hU_anti (by omega) (hx_U i₁)
      rw [hU_succ] at hx₁_in
      have hnot_ball : x i₁ ∉ ball (x i₂) (σ (j_of i₂)) := fun hb ↦
        hx₁_in.2 (mem_iUnion₂.mpr ⟨x i₂, (hi_mem i₂).2, hb⟩)
      rw [mem_ball, dist_eq_norm, not_lt] at hnot_ball
      have hle := hσ_anti hgt.le
      dsimp only [r]; linarith only [hnot_ball, hle, hσ_pos (j_of i₂)]
  let P : Fin N → ℕ → ℝ := fun i ℓ ↦
    C_β * (Θ (x i) ((2 : ℝ) ^ (kL + 3) * ((1 / 2 : ℝ) ^ ℓ * R)) -
      Θ (x i) ((2 : ℝ) ^ (kL + 2) * ((1 / 2 : ℝ) ^ ℓ * R)))
  have hP_nn : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ ℓ : ℕ, 0 ≤ P i ℓ := by
    intro i _ ℓ
    have hs_pos : 0 < (2 : ℝ) ^ (kL + 2) * ((1 / 2 : ℝ) ^ ℓ * R) := by positivity
    have hhalf_le1 : (1 / 2 : ℝ) ^ ℓ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2eq : 2 * ((2 : ℝ) ^ (kL + 2) * ((1 / 2 : ℝ) ^ ℓ * R)) =
        (2 : ℝ) ^ (kL + 3) * ((1 / 2 : ℝ) ^ ℓ * R) := by rw [pow_succ]; ring
    have hs_le : (2 : ℝ) ^ (kL + 2) * ((1 / 2 : ℝ) ^ ℓ * R) ≤ r_freq := by
      have h1 : (2 : ℝ) ^ (kL + 2) * ((1 / 2 : ℝ) ^ ℓ * R) ≤ (2 : ℝ) ^ (kL + 2) * R :=
        mul_le_mul_of_nonneg_left (by nlinarith only [hhalf_le1, hR_pos]) (by positivity)
      have h2 : 2 * ((2 : ℝ) ^ (kL + 2) * R) = (2 : ℝ) ^ (kL + 3) * R := by rw [pow_succ]; ring
      linarith only [h1, h2, hR_freq, hr_freq_pos]
    have hm := hmono (x i) (hx_S i) _ hs_pos hs_le
    rw [h2eq] at hm
    dsimp only [P]
    exact mul_nonneg hC_β_pos.le (sub_nonneg.mpr hm)
  have hP_sum : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ Lmax : ℕ,
      ∑ ℓ ∈ (Finset.Icc 1 Lmax).filter (fun ℓ ↦ r i ≤ (1 / 2 : ℝ) ^ ℓ * R),
        P i ℓ ≤ (reifenbergDelta d) ^ 2 := by
    intro i _ Lmax
    let M_i : ℕ := (j_of i + 1) * k_ρ
    have hr_eq : r i = (1 / 2 : ℝ) ^ M_i * R := by
      dsimp only [r, σ, ρ, M_i]; rw [← pow_mul, mul_comm k_ρ]
    have hfilt : (Finset.Icc 1 Lmax).filter (fun ℓ ↦ r i ≤ (1 / 2 : ℝ) ^ ℓ * R) =
        Finset.Icc 1 (min Lmax M_i) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
      rw [hr_eq, mul_le_mul_iff_left₀ hR_pos]
      have hiff : (1 / 2 : ℝ) ^ M_i ≤ (1 / 2 : ℝ) ^ ℓ ↔ ℓ ≤ M_i := by
        constructor
        · intro hle
          by_contra hgt; push Not at hgt
          have hlt : (1 / 2 : ℝ) ^ ℓ < (1 / 2 : ℝ) ^ M_i :=
            pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hgt
          linarith only [hle, hlt]
        · exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      rw [hiff]; tauto
    rw [hfilt]
    set K : ℕ := min Lmax M_i
    rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
    · rw [hK0]
      have hemp : Finset.Icc 1 0 = ∅ := by decide
      rw [hemp, Finset.sum_empty]; exact sq_nonneg _
    · let f : ℕ → ℝ := fun ℓ ↦
        Θ (x i) ((2 : ℝ) ^ (kL + 3) * ((1 / 2 : ℝ) ^ ℓ * R))
      have hP_eq : ∀ ℓ : ℕ, P i ℓ = C_β * (f ℓ - f (ℓ + 1)) := fun ℓ ↦ by
        dsimp only [P, f]
        have hstep : (2 : ℝ) ^ (kL + 3) * ((1 / 2 : ℝ) ^ (ℓ + 1) * R) =
            (2 : ℝ) ^ (kL + 2) * ((1 / 2 : ℝ) ^ ℓ * R) := by
          have h2 : (2 : ℝ) ^ (kL + 3) = (2 : ℝ) ^ (kL + 2) * 2 := by rw [pow_succ]
          rw [h2, pow_succ (1 / 2 : ℝ)]; ring
        rw [hstep]
      simp_rw [hP_eq, ← Finset.mul_sum]
      rw [telescoping_diff_sum f hK_pos]
      have hf1_le : f 1 ≤ E_cap := by
        dsimp only [f]
        have h1eq : (2 : ℝ) ^ (kL + 3) * ((1 / 2 : ℝ) ^ 1 * R) = (2 : ℝ) ^ (kL + 2) * R := by
          rw [pow_one, pow_succ]; ring
        have h2eq : 2 * ((2 : ℝ) ^ (kL + 2) * R) = (2 : ℝ) ^ (kL + 3) * R := by
          rw [pow_succ]; ring
        rw [h1eq]
        have hm := hmono (x i) (hx_S i) ((2 : ℝ) ^ (kL + 2) * R) (by positivity)
          (by linarith only [h2eq, hR_freq, hr_freq_pos])
        rw [h2eq] at hm
        exact hm.trans (hcap (x i) (hx_S i)).le
      have hfK_ge : E_cap - η₁ ≤ f (K + 1) := by
        have hlb : E_cap - η₁ ≤ Θ (x i) (r i) := hU_lb (j_of i) (hi_mem i).1 (x i) (hx_U i)
        have hKM : K ≤ M_i := min_le_right Lmax M_i
        let q : ℕ := kL + 2 + (M_i - K)
        have hrad_eq : (2 : ℝ) ^ q * r i =
            (2 : ℝ) ^ (kL + 3) * ((1 / 2 : ℝ) ^ (K + 1) * R) := by
          rw [hr_eq]
          have hM_split : (1 / 2 : ℝ) ^ M_i = (1 / 2 : ℝ) ^ (M_i - K) * (1 / 2 : ℝ) ^ K := by
            rw [← pow_add, Nat.sub_add_cancel hKM]
          have hcancel : (2 : ℝ) ^ (M_i - K) * (1 / 2 : ℝ) ^ (M_i - K) = 1 := by
            rw [← mul_pow]; norm_num
          dsimp only [q]
          rw [pow_add (2 : ℝ), hM_split, pow_succ (2 : ℝ), pow_succ (1 / 2 : ℝ)]
          calc (2 : ℝ) ^ (kL + 2) * (2 : ℝ) ^ (M_i - K) *
                ((1 / 2 : ℝ) ^ (M_i - K) * (1 / 2 : ℝ) ^ K * R)
              = (2 : ℝ) ^ (kL + 2) * ((2 : ℝ) ^ (M_i - K) * (1 / 2 : ℝ) ^ (M_i - K)) *
                  ((1 / 2 : ℝ) ^ K * R) := by ring
            _ = (2 : ℝ) ^ (kL + 2) * ((1 / 2 : ℝ) ^ K * R) := by rw [hcancel, mul_one]
            _ = (2 : ℝ) ^ (kL + 2) * 2 * ((1 / 2 : ℝ) ^ K * (1 / 2) * R) := by ring
        have hrad_le : (2 : ℝ) ^ q * r i ≤ 2 * r_freq := by
          rw [hrad_eq]
          have hpow_le : (1 / 2 : ℝ) ^ (K + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have h1 : (2 : ℝ) ^ (kL + 3) * ((1 / 2 : ℝ) ^ (K + 1) * R) ≤
              (2 : ℝ) ^ (kL + 3) * R :=
            mul_le_mul_of_nonneg_left (by nlinarith only [hpow_le, hR_pos]) (by positivity)
          linarith only [h1, hR_freq, hr_freq_pos]
        have hup := dyadic_mono_pow (hmono (x i) (hx_S i)) (hσ_pos (j_of i)) q hrad_le
        rw [hrad_eq] at hup
        exact hlb.trans hup
      have hdiff_le : f 1 - f (K + 1) ≤ η₁ := by linarith only [hf1_le, hfK_ge]
      rw [← hη₁_eq]
      exact mul_le_mul_of_nonneg_left hdiff_le hC_β_pos.le
  have hbeta_pack : ∀ w ∈ ball z₀ (4 * R), ∀ ℓ : ℕ, 1 ≤ ℓ →
      ∀ J ⊆ (Finset.univ : Finset (Fin N)).filter (fun i ↦ r i ≤ (1 / 2 : ℝ) ^ ℓ * R),
        jonesBetaSq (d - 2) x r J w ((1 / 2 : ℝ) ^ ℓ * R) ≤
          ((1 / 2 : ℝ) ^ ℓ * R)⁻¹ ^ (d - 2) *
            ∑ i ∈ J, (ball w ((1 / 2 : ℝ) ^ ℓ * R)).indicator
              (fun _ ↦ r i ^ (d - 2) * P i ℓ) (x i) := by
    intro w hw ℓ _ J _
    have hw32 : w ∈ ball (0 : Euc d) (3 / 2) := by
      rw [mem_ball, dist_zero_right]
      rw [mem_ball, dist_eq_norm] at hw
      rw [mem_ball, dist_zero_right] at hz₀
      have htri : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by
        calc ‖w‖ = ‖(w - z₀) + z₀‖ := by congr 1; abel
          _ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_add_le _ _
      linarith only [htri, hw, hz₀, hR_16]
    have hs_pos : 0 < (1 / 2 : ℝ) ^ ℓ * R := by positivity
    have hs_le : (1 / 2 : ℝ) ^ ℓ * R ≤ r_β := by
      have hpow : (1 / 2 : ℝ) ^ ℓ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith only [hpow, hR_pos, hR_β]
    have hb := hbeta_ell x r J w hw32 hs_pos hs_le
      (fun i _ ↦ (hσ_pos (j_of i)).le) (fun i _ ↦ hx_S i)
    refine hb.trans (le_of_eq ?_)
    rw [mul_comm C_β, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i ∈ ball w ((1 / 2 : ℝ) ^ ℓ * R)
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi]; dsimp only [P]; ring
    · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi, mul_zero]
  have hpack := discrete_reifenberg_packing (d := d) (k := d - 2) (by omega) (by omega)
    x r Finset.univ z₀ R hR_pos
    (fun i _ ↦ ⟨hS_ball (hx_S i), hσ_pos (j_of i), hσ_le (j_of i)⟩)
    hsep P hP_nn hP_sum hbeta_pack
  refine ⟨N, j_of, x, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(hi_mem i).1, hx_S i, fun hlt ↦ ?_⟩
    rcases (Finset.mem_filter.mp (hi_mem i).2).2 with heq | hno
    · omega
    · exact hno
  · intro y hy
    obtain ⟨j, hj_rng, hy_j⟩ := mem_iUnion₂.mp (hS_cov_all hy)
    obtain ⟨c, hcL, hyc⟩ := mem_iUnion₂.mp hy_j
    have hmem : (j, c) ∈ Leaves := Finset.mem_biUnion.mpr
      ⟨j, hj_rng, Finset.mem_image.mpr ⟨c, hcL, rfl⟩⟩
    let i : Fin N := e.symm ⟨(j, c), hmem⟩
    have hj_eq : j_of i = j := by dsimp only [j_of, i]; simp
    have hx_eq : x i = c := by dsimp only [x, i]; simp
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rwa [hj_eq, hx_eq]
  · exact hpack.trans (mul_le_mul_of_nonneg_right hReif (pow_nonneg hR_pos.le _))

private lemma huangJiang_case_ge_three {d : ℕ} (hd : 3 ≤ d) {lam α M N₀ : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (hα_pos : 0 < α) (hα_lt : α < 1)
    (hM : 0 ≤ M) (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : Euc d → Matrix (Fin d) (Fin d) ℝ) (u : Euc d → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : Euc d) 4, ∃ y ∈ ball (0 : Euc d) 4, u x ≠ u y) →
        μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤
          ENNReal.ofReal C := by
  classical
  let k : ℕ := d - 2
  have hk1 : 1 ≤ k := by omega
  have hkd : k ≤ d := by omega
  let kL : ℕ := ellipticDyadicShift lam
  obtain ⟨C_mod, Θ_max, r_freq, hC_mod_pos, _, hr_freq_pos, _, hfreq_all⟩ :=
    exists_monotone_adapted_freq (d := d) (by omega) hlam_pos hlam_le hα_pos hα_lt hM hN₀
  obtain ⟨C_β, r_β, hC_β_pos, hr_β_pos, _, hbeta_all⟩ :=
    exists_elliptic_jonesBetaSq_le (d := d) (by omega) hlam_pos hlam_le hα_pos hα_lt hM hN₀
      hC_mod_pos
  let C_Reif : ℝ := max 1 (reifenbergPackConst d)
  have hC_Reif_ge1 : 1 ≤ C_Reif := le_max_left _ _
  have hC_Reif_pos : 0 < C_Reif := zero_lt_one.trans_le hC_Reif_ge1
  have hReif_le : reifenbergPackConst d ≤ C_Reif := le_max_right _ _
  let δ_Reif : ℝ := reifenbergDelta d
  have hδ_Reif_pos : 0 < δ_Reif := reifenbergDelta_pos d
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one
    (inv_pos.mpr (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hC_Reif_pos)
      (pow_pos (by norm_num : (0 : ℝ) < 16) k))) (by norm_num : (1 / 2 : ℝ) < 1)
  let k_γ : ℕ := max 8 k₀
  let k_ρ : ℕ := k_γ - 4
  have hk_γ_ge8 : 8 ≤ k_γ := le_max_left _ _
  have hk_ρ_ge4 : 4 ≤ k_ρ := by omega
  let γ : ℝ := (1 / 2 : ℝ) ^ k_γ
  let ρ : ℝ := (1 / 2 : ℝ) ^ k_ρ
  have hγ_pos : 0 < γ := by positivity
  have hγ_half : γ ≤ 1 / 2 := by
    have h1 : (1 / 2 : ℝ) ^ k_γ ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simpa only [pow_one] using h1
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt1 : ρ < 1 := by
    have h1 : (1 / 2 : ℝ) ^ k_ρ ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_one] at h1
    dsimp only [ρ]; linarith only [h1]
  have hρ_eq_16γ : 16 * γ = ρ := by
    dsimp only [γ, ρ]
    rw [show k_γ = k_ρ + 4 by omega, pow_add]
    norm_num; ring
  have h16γ_le : (16 : ℝ) ^ k * γ ≤ (4 * C_Reif)⁻¹ := by
    have hγ_le_k0 : γ ≤ (1 / 2 : ℝ) ^ k₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right 8 k₀)
    have h1 := mul_le_mul_of_nonneg_left (hγ_le_k0.trans hk₀.le)
      (by positivity : (0 : ℝ) ≤ (16 : ℝ) ^ k)
    refine h1.trans_eq ?_
    rw [mul_inv, ← mul_assoc, mul_comm ((16 : ℝ) ^ k), mul_assoc,
      mul_inv_cancel₀ (pow_pos (by norm_num : (0 : ℝ) < 16) k).ne', mul_one]
  let η₁ : ℝ := δ_Reif ^ 2 / C_β
  have hη₁_pos : 0 < η₁ := div_pos (sq_pos_of_pos hδ_Reif_pos) hC_β_pos
  have hη₁_eq : C_β * η₁ = δ_Reif ^ 2 := mul_div_cancel₀ _ hC_β_pos.ne'
  let ε_off : ℝ := min γ (η₁ / 2)
  have hε_off_pos : 0 < ε_off := lt_min hγ_pos (half_pos hη₁_pos)
  obtain ⟨δ_off, r_off, hδ_off_pos, hr_off_pos, _, hoff_all⟩ :=
    exists_elliptic_offPlane_and_freq_close (d := d) (by omega) hlam_pos hlam_le hα_pos hα_lt
      hM hN₀ hC_mod_pos hγ_pos hρ_pos hρ_lt1.le hε_off_pos
  let η₂ : ℝ := min δ_off (η₁ / 2)
  have hη₂_pos : 0 < η₂ := lt_min hδ_off_pos (half_pos hη₁_pos)
  let r_init : ℝ := min (r_freq / (2 : ℝ) ^ (kL + 4)) (min r_β (min r_off (1 / 16)))
  have hr_init_pos : 0 < r_init :=
    lt_min (div_pos hr_freq_pos (by positivity))
      (lt_min hr_β_pos (lt_min hr_off_pos (by norm_num)))
  have hr_init_freq : ∀ s : ℝ, s ≤ r_init → (2 : ℝ) ^ (kL + 3) * s ≤ r_freq / 2 :=
    fun s hs ↦ two_pow_three_mul_le_half (hs.trans (min_le_left _ _))
  let M_cov : ℕ → ℝ := highDimCoverConst d C_Reif
  have hM_nn : ∀ n, 0 ≤ M_cov n := highDimCoverConst_nonneg d hC_Reif_pos.le
  let n_max : ℕ := Nat.ceil ((Θ_max - 1 / 2) / η₂) + 1
  let B_tot : ℝ := (4 / r_init + 1) ^ d * (M_cov n_max * r_init ^ k)
  let C : ℝ := (2 : ℝ) ^ k * B_tot + 1
  have hB_tot_nn : 0 ≤ B_tot :=
    mul_nonneg (by positivity) (mul_nonneg (hM_nn n_max) (pow_nonneg hr_init_pos.le k))
  refine ⟨C, by positivity, fun A u hA hM_hol hsol hdoub hnc ↦ ?_⟩
  let Θ : Euc d → ℝ → ℝ := fun x r ↦ modFreq C_mod (freqErrExp d α) A u x r
  have hfreq := hfreq_all A u hA hM_hol hsol hdoub hnc
  have hoff := hoff_all A u hA hM_hol hsol hdoub hnc
  have hΘ_rho_le : ∀ {y : Euc d} {s : ℝ} (m : ℕ),
      y ∈ ball (0 : Euc d) 1 → 0 < s → s ≤ r_init →
      Θ y ((2 : ℝ) ^ (kL + 3) * (ρ ^ m * s)) ≤ Θ y ((2 : ℝ) ^ (kL + 3) * s) := by
    intro y s m hy hs hs_le
    have hy32 : y ∈ ball (0 : Euc d) (3 / 2) := ball_subset_ball (by norm_num) hy
    have hrad_eq : (2 : ℝ) ^ (m * k_ρ) * ((2 : ℝ) ^ (kL + 3) * (ρ ^ m * s)) =
        (2 : ℝ) ^ (kL + 3) * s := by
      dsimp only [ρ]
      rw [← pow_mul, mul_comm k_ρ m]
      have hcancel : (2 : ℝ) ^ (m * k_ρ) * (1 / 2 : ℝ) ^ (m * k_ρ) = 1 := by
        rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (m * k_ρ) * ((2 : ℝ) ^ (kL + 3) * ((1 / 2 : ℝ) ^ (m * k_ρ) * s))
          = ((2 : ℝ) ^ (m * k_ρ) * (1 / 2 : ℝ) ^ (m * k_ρ)) *
              ((2 : ℝ) ^ (kL + 3) * s) := by ring
        _ = (2 : ℝ) ^ (kL + 3) * s := by rw [hcancel, one_mul]
    have hrad_le :
        (2 : ℝ) ^ (m * k_ρ) * ((2 : ℝ) ^ (kL + 3) * (ρ ^ m * s)) ≤ 2 * r_freq := by
      rw [hrad_eq]; linarith only [hr_init_freq s hs_le, hr_freq_pos]
    have hm := dyadic_mono_pow (fun r hr hr_f ↦ (hfreq y hy32 r hr hr_f).2.2.2.2)
      (by positivity : 0 < (2 : ℝ) ^ (kL + 3) * (ρ ^ m * s)) (m * k_ρ) hrad_le
    rwa [hrad_eq] at hm
  have hind : ∀ n : ℕ, ∀ (r_min : ℝ), 0 < r_min →
      ∀ (a : ℕ) (z : Euc d) (s : ℝ) (S : Set (Euc d)),
        z ∈ ball (0 : Euc d) (5 / 4) → 0 < s → s ≤ r_init → ρ ^ a * s ≤ r_min →
        S ⊆ ellipticCriticalSet u (ball 0 4) ∩ ball 0 1 ∩ ball z s →
        (∀ y ∈ S, Θ y ((2 : ℝ) ^ (kL + 3) * s) < 1 / 2 + (n : ℝ) * η₂) →
        HasFineBallCover k S r_min (M_cov n * s ^ k) := by
    intro n
    induction n with
    | zero =>
      intro r_min _ _ z s S _ hs hs_le _ hS hcap
      have hS_emp : S = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
        have hy32 : y ∈ ball (0 : Euc d) (3 / 2) :=
          ball_subset_ball (by norm_num) (hS hy).1.2
        have hrad_le : (2 : ℝ) ^ (kL + 3) * s ≤ r_freq := by
          linarith only [hr_init_freq s hs_le, hr_freq_pos]
        have hge : 1 / 2 ≤ Θ y ((2 : ℝ) ^ (kL + 3) * s) :=
          (hfreq y hy32 _ (by positivity) hrad_le).2.2.1
        have hlt := hcap y hy
        simp only [Nat.cast_zero, zero_mul, add_zero] at hlt
        linarith only [hge, hlt]
      rw [hS_emp]
      exact hasFineBallCover_empty (mul_nonneg (hM_nn 0) (pow_nonneg hs.le k))
    | succ n ih_n =>
      intro r_min hr_min a
      induction a using Nat.strong_induction_on with
      | _ a ih_a =>
        intro z₀ R S hz₀ hR hR_le ha_R hS hcap
        have hMn1_ge1 : 1 ≤ M_cov (n + 1) := by
          dsimp only [M_cov]; rw [highDimCoverConst]
          have hnn : 0 ≤ (9 : ℝ) ^ d * highDimCoverConst d C_Reif n :=
            mul_nonneg (by positivity) (hM_nn n)
          nlinarith only [hC_Reif_ge1, hnn]
        rcases Nat.eq_zero_or_pos a with rfl | ha_pos
        · rw [pow_zero, one_mul] at ha_R
          refine hasFineBallCover_single hR ha_R (fun y hy ↦ (hS hy).2) ?_
          nlinarith only [hMn1_ge1, pow_nonneg hR.le k]
        · let b : ℕ := a - 1
          have ha_eq : a = b + 1 := by omega
          have htypeI_cover : ∀ (z : Euc d) (s : ℝ) (S' : Set (Euc d)) (a' : ℕ),
              z ∈ ball (0 : Euc d) (5 / 4) → 0 < s → s ≤ r_init →
              1 ≤ a' → a' ≤ a → ρ ^ a' * s ≤ r_min →
              S' ⊆ ellipticCriticalSet u (ball 0 4) ∩ ball 0 1 ∩ ball z s →
              (∀ y ∈ S',
                Θ y ((2 : ℝ) ^ (kL + 3) * s) < 1 / 2 + ((n + 1 : ℕ) : ℝ) * η₂) →
              ¬ HasAffIndep
                  {y ∈ S' | 1 / 2 + (n : ℝ) * η₂ ≤ Θ y ((2 : ℝ) ^ (kL + 2) * s)}
                  (γ * s) (d - 1) →
              HasFineBallCover k S' r_min
                (((9 : ℝ) ^ d * M_cov n + (4 * C_Reif)⁻¹ * M_cov (n + 1)) * s ^ k) := by
            intro z s S' a' hz hs hs_le ha'1 ha'_le ha'_r hS' hcap' hnot_II
            have hpow_half : (2 : ℝ) ^ (kL + 3) * (s / 2) = (2 : ℝ) ^ (kL + 2) * s := by
              rw [pow_succ]; ring
            have hcover_low : ∀ D : Set (Euc d), D ⊆ S' →
                (∀ y ∈ D, Θ y ((2 : ℝ) ^ (kL + 2) * s) < 1 / 2 + (n : ℝ) * η₂) →
                HasFineBallCover k D r_min ((9 : ℝ) ^ d * M_cov n * s ^ k) := by
              intro D hDS' hD_lt
              obtain ⟨a_low, ha_low⟩ :=
                exists_pow_lt_of_lt_one (div_pos hr_min (half_pos hs)) hρ_lt1
              have ha_low_le : ρ ^ a_low * (s / 2) ≤ r_min :=
                (mul_le_mul_of_nonneg_right ha_low.le (half_pos hs).le).trans_eq
                  (div_mul_cancel₀ r_min (half_pos hs).ne')
              have hcov := halfBall_fineCover_of_local (k := k) hs
                (mul_nonneg (hM_nn n) (pow_nonneg (half_pos hs).le k))
                (fun y hy ↦ (hS' (hDS' hy)).2) fun c hc ↦
                  ih_n r_min hr_min a_low c (s / 2) (D ∩ ball c (s / 2))
                    (ball_subset_ball (by norm_num) (hS' (hDS' hc)).1.2)
                    (half_pos hs) (by linarith only [hs, hs_le]) ha_low_le
                    (fun y hy ↦ ⟨(hS' (hDS' hy.1)).1, hy.2⟩)
                    (fun y hy ↦ by rw [hpow_half]; exact hD_lt y hy.1)
              refine hasFineBallCover_mono Subset.rfl ?_ hcov
              have hhalf_pow : (s / 2) ^ k ≤ s ^ k :=
                pow_le_pow_left₀ (half_pos hs).le (by linarith only [hs]) k
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hhalf_pow (hM_nn n)) (by positivity)
            let H : Set (Euc d) :=
              {y ∈ S' | 1 / 2 + (n : ℝ) * η₂ ≤ Θ y ((2 : ℝ) ^ (kL + 2) * s)}
            by_cases hH_ne : H.Nonempty
            · obtain ⟨p₀, u_t, -, hu_t_orth, hH_tube⟩ :=
                exists_lowDim_tube_of_not_affineIndep hd hH_ne hnot_II
              let T : Set (Euc d) := {y ∈ S' | ‖normalProjCLM u_t (y - p₀)‖ ≤ 2 * γ * s}
              let D : Set (Euc d) := {y ∈ S' | 2 * γ * s < ‖normalProjCLM u_t (y - p₀)‖}
              have hD_cov : HasFineBallCover k D r_min ((9 : ℝ) ^ d * M_cov n * s ^ k) :=
                hcover_low D (fun _ hy ↦ hy.1) fun y hy ↦ by
                  by_contra hge; push Not at hge
                  have hlt := hH_tube y ⟨hy.1, hge⟩
                  have hγs : 0 < γ * s := mul_pos hγ_pos hs
                  linarith only [hy.2, hlt, hγs]
              obtain ⟨C_t, hC_t_T, hC_t_card, hC_t_cov⟩ := exists_tube_subset_cover (S := T)
                hk1 hkd hs hγ_pos hγ_half hu_t_orth
                (fun y hy ↦ (hS' hy.1).2) (fun _ hy ↦ hy.2)
              have hT_cov_Z : HasFineBallCover k
                  (⋃ c ∈ (C_t : Set (Euc d)), T ∩ ball c (ρ * s)) r_min
                  (∑ _c ∈ C_t, M_cov (n + 1) * (ρ * s) ^ k) := by
                refine hasFineBallCover_biUnion C_t (fun c ↦ T ∩ ball c (ρ * s)) r_min
                  (fun _ ↦ M_cov (n + 1) * (ρ * s) ^ k) fun c hc ↦ ?_
                have hρs_pos : 0 < ρ * s := mul_pos hρ_pos hs
                have hρs_le : ρ * s ≤ r_init := by nlinarith only [hρ_lt1, hs, hs_le]
                have ha'm : ρ ^ (a' - 1) * (ρ * s) ≤ r_min := by
                  have heq : ρ ^ (a' - 1) * (ρ * s) = ρ ^ a' * s := by
                    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel ha'1]
                  linarith only [ha'_r, heq]
                refine ih_a (a' - 1) (by omega) c (ρ * s) (T ∩ ball c (ρ * s))
                  (ball_subset_ball (by norm_num) (hS' (hC_t_T c hc).1).1.2)
                  hρs_pos hρs_le ha'm (fun y hy ↦ ⟨(hS' hy.1.1).1, hy.2⟩) fun y hy ↦ ?_
                have hm := hΘ_rho_le 1 (hS' hy.1.1).1.2 hs hs_le
                rw [pow_one] at hm
                exact hm.trans_lt (hcap' y hy.1.1)
              have hT_sub :
                  T ⊆ ⋃ c ∈ (C_t : Set (Euc d)), T ∩ ball c (ρ * s) := fun y hy ↦ by
                obtain ⟨c, hcC, hyc⟩ := mem_iUnion₂.mp (hC_t_cov hy)
                rw [hρ_eq_16γ] at hyc
                exact mem_iUnion₂.mpr ⟨c, hcC, hy, hyc⟩
              have hT_cov : HasFineBallCover k T r_min
                  ((4 * C_Reif)⁻¹ * M_cov (n + 1) * s ^ k) := by
                refine hasFineBallCover_mono hT_sub ?_ hT_cov_Z
                rw [Finset.sum_const, nsmul_eq_mul]
                have hpow_alg :
                    (1 / γ) ^ (k - 1) * (ρ * s) ^ k = (16 : ℝ) ^ k * γ * s ^ k := by
                  rw [← hρ_eq_16γ, mul_assoc, mul_pow, mul_pow]
                  have hγ_split : γ ^ k = γ ^ (k - 1) * γ := by
                    conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
                  have hcancel : (1 / γ) ^ (k - 1) * γ ^ (k - 1) = 1 := by
                    rw [← mul_pow, one_div_mul_cancel hγ_pos.ne', one_pow]
                  rw [hγ_split]
                  calc (1 / γ) ^ (k - 1) * ((16 : ℝ) ^ k * (γ ^ (k - 1) * γ * s ^ k))
                      = ((1 / γ) ^ (k - 1) * γ ^ (k - 1)) *
                          ((16 : ℝ) ^ k * γ * s ^ k) := by ring
                    _ = (16 : ℝ) ^ k * γ * s ^ k := by rw [hcancel, one_mul]
                calc (C_t.card : ℝ) * (M_cov (n + 1) * (ρ * s) ^ k)
                    ≤ (1 / γ) ^ (k - 1) * (M_cov (n + 1) * (ρ * s) ^ k) :=
                      mul_le_mul_of_nonneg_right hC_t_card
                        (mul_nonneg (hM_nn (n + 1)) (pow_nonneg (mul_pos hρ_pos hs).le k))
                  _ = M_cov (n + 1) * ((1 / γ) ^ (k - 1) * (ρ * s) ^ k) := by ring
                  _ = ((16 : ℝ) ^ k * γ) * (M_cov (n + 1) * s ^ k) := by rw [hpow_alg]; ring
                  _ ≤ (4 * C_Reif)⁻¹ * (M_cov (n + 1) * s ^ k) :=
                      mul_le_mul_of_nonneg_right h16γ_le
                        (mul_nonneg (hM_nn (n + 1)) (pow_nonneg hs.le k))
                  _ = (4 * C_Reif)⁻¹ * M_cov (n + 1) * s ^ k := by ring
              refine hasFineBallCover_mono (fun y hy ↦ ?_) (le_of_eq (by ring))
                (hasFineBallCover_union hD_cov hT_cov)
              rcases le_or_gt ‖normalProjCLM u_t (y - p₀)‖ (2 * γ * s) with hle | hgt
              · exact Or.inr ⟨hy, hle⟩
              · exact Or.inl ⟨hy, hgt⟩
            · have hS'_cov := hcover_low S' Subset.rfl fun y hy ↦ by
                by_contra hge; push Not at hge
                exact hH_ne ⟨y, hy, hge⟩
              refine hasFineBallCover_mono Subset.rfl ?_ hS'_cov
              have hnn : 0 ≤ (4 * C_Reif)⁻¹ * M_cov (n + 1) * s ^ k :=
                mul_nonneg (mul_nonneg (by positivity) (hM_nn (n + 1))) (pow_nonneg hs.le k)
              linarith only [hnn]
          let isTypeII : Euc d → ℝ → Prop := fun z s ↦
            HasAffIndep {y ∈ S ∩ ball z s |
              1 / 2 + (n : ℝ) * η₂ ≤ Θ y ((2 : ℝ) ^ (kL + 2) * s)} (γ * s) (d - 1)
          by_cases hroot_II : isTypeII z₀ R
          · have hII_lb : ∀ (z : Euc d) (s : ℝ),
                z ∈ ball (0 : Euc d) (5 / 4) → 0 < s → s ≤ r_init →
                (∀ y ∈ S ∩ ball z s, Θ y ((2 : ℝ) ^ (kL + 3) * s) <
                  1 / 2 + ((n + 1 : ℕ) : ℝ) * η₂) →
                isTypeII z s →
                ∀ y ∈ S ∩ ball z s,
                  1 / 2 + ((n + 1 : ℕ) : ℝ) * η₂ - η₁ ≤ Θ y (ρ * s) := by
              intro z s hz hs hs_le hcap_zs hII y hy
              obtain ⟨p, hp_H, hp_ind⟩ := hII
              have hz32 : z ∈ ball (0 : Euc d) (3 / 2) := ball_subset_ball (by norm_num) hz
              have hs_off : s ≤ r_off :=
                hs_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
              have hp_pinch : ∀ i : Fin (d - 1),
                  Θ (p i) ((2 : ℝ) ^ (kL + 3) * s) - Θ (p i) ((2 : ℝ) ^ (kL + 2) * s) ≤
                    δ_off := fun i ↦ by
                have hlt := hcap_zs (p i) (hp_H i).1
                have hlb := (hp_H i).2
                have hη₂_le : η₂ ≤ δ_off := min_le_left _ _
                push_cast at hlt
                linarith only [hlt, hlb, hη₂_le]
              obtain ⟨-, -, -, -, hfreq_cl⟩ := hoff z p hz32 hs hs_off
                (fun i ↦ (hp_H i).1.2) hp_ind hp_pinch
              have hcl := hfreq_cl y ⟨(hS hy.1).1.1, hy.2⟩
              have hlo := (abs_le.mp hcl).1
              have hp0_lb := (hp_H ⟨0, by omega⟩).2
              have hη₂_half : η₂ ≤ η₁ / 2 := min_le_right _ _
              have hε_half : ε_off ≤ η₁ / 2 := min_le_right _ _
              push_cast
              linarith only [hlo, hp0_lb, hη₂_half, hε_half]
            obtain ⟨N, j_of, x, hleaves, hS_cov_N, hpack_N⟩ :=
              neck_decomp_packing (d := d) (kL := kL) (k_ρ := k_ρ) hd
                hr_freq_pos hC_β_pos hReif_le hη₁_eq hR (hr_init_freq R hR_le)
                (hR_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
                (hR_le.trans ((min_le_right _ _).trans
                  ((min_le_right _ _).trans (min_le_right _ _))))
                hz₀ (fun y hy ↦ (hS hy).2)
                (fun y hy r hr hr_f ↦ (hfreq y (ball_subset_ball (by norm_num) (hS hy).1.2)
                  r hr hr_f).2.2.2.2)
                (fun x' r' J w _ hw_b hw_pos hw_le hr' hx' ↦
                  hbeta_all A u hA hM_hol hsol hdoub hnc x' r' J w hw_b hw_pos hw_le hr'
                    (fun i hi _ ↦ (hS (hx' i hi)).1.1))
                b isTypeII hcap
                (fun y hy ↦ hII_lb z₀ R hz₀ hR hR_le (fun w hw ↦ hcap w hw.1) hroot_II y
                  ⟨hy, (hS hy).2⟩)
                (fun c hc j _ hc_II y hy ↦ by
                  have hpow_le : ρ ^ (j + 1) * R ≤ r_init := by
                    have h1 : ρ ^ (j + 1) ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt1.le
                    nlinarith only [h1, hR, hR_le]
                  have hstep_eq : ρ * (ρ ^ (j + 1) * R) = ρ ^ (j + 2) * R := by
                    rw [pow_succ]; ring
                  rw [← hstep_eq]
                  exact hII_lb c (ρ ^ (j + 1) * R)
                    (ball_subset_ball (by norm_num) (hS hc).1.2) (by positivity) hpow_le
                    (fun w hw ↦
                      (hΘ_rho_le (j + 1) (hS hw.1).1.2 hR hR_le).trans_lt (hcap w hw.1))
                    hc_II y hy)
            let K_leaf : ℝ := 1 + (9 : ℝ) ^ d * M_cov n + (4 * C_Reif)⁻¹ * M_cov (n + 1)
            have hK_ge1 : 1 ≤ K_leaf := by
              have hnn1 : 0 ≤ (9 : ℝ) ^ d * M_cov n := mul_nonneg (by positivity) (hM_nn n)
              have hnn2 : 0 ≤ (4 * C_Reif)⁻¹ * M_cov (n + 1) :=
                mul_nonneg (by positivity) (hM_nn (n + 1))
              dsimp only [K_leaf]; linarith only [hnn1, hnn2]
            have hcov_N : HasFineBallCover k
                (⋃ i ∈ ((Finset.univ : Finset (Fin N)) : Set (Fin N)),
                  S ∩ ball (x i) (ρ ^ (j_of i + 1) * R)) r_min
                (∑ i ∈ (Finset.univ : Finset (Fin N)),
                  K_leaf * (ρ ^ (j_of i + 1) * R) ^ k) := by
              refine hasFineBallCover_biUnion Finset.univ
                (fun i ↦ S ∩ ball (x i) (ρ ^ (j_of i + 1) * R)) r_min
                (fun i ↦ K_leaf * (ρ ^ (j_of i + 1) * R) ^ k) fun i _ ↦ ?_
              let s_i : ℝ := ρ ^ (j_of i + 1) * R
              have hs_i_pos : 0 < s_i := by positivity
              have hs_i_le : s_i ≤ r_init := by
                have h1 : ρ ^ (j_of i + 1) ≤ 1 := pow_le_one₀ hρ_pos.le hρ_lt1.le
                dsimp only [s_i]; nlinarith only [h1, hR, hR_le]
              rcases (hleaves i).1.eq_or_lt with hjb | hlt
              · have hs_rmin : s_i ≤ r_min := by
                  dsimp only [s_i]; rwa [hjb, ← ha_eq]
                refine hasFineBallCover_single hs_i_pos hs_rmin (fun _ hy ↦ hy.2) ?_
                nlinarith only [hK_ge1, pow_nonneg hs_i_pos.le k]
              · have ha'_r : ρ ^ (b - j_of i) * s_i ≤ r_min := by
                  have heq : ρ ^ (b - j_of i) * s_i = ρ ^ a * R := by
                    dsimp only [s_i]
                    rw [← mul_assoc, ← pow_add, show b - j_of i + (j_of i + 1) = a by omega]
                  linarith only [ha_R, heq]
                have hcov_i := htypeI_cover (x i) s_i (S ∩ ball (x i) s_i) (b - j_of i)
                  (ball_subset_ball (by norm_num) (hS (hleaves i).2.1).1.2)
                  hs_i_pos hs_i_le (by omega) (by omega) ha'_r
                  (fun y hy ↦ ⟨(hS hy.1).1, hy.2⟩)
                  (fun y hy ↦ (hΘ_rho_le (j_of i + 1) (hS hy.1).1.2 hR hR_le).trans_lt
                    (hcap y hy.1))
                  ((hleaves i).2.2 hlt)
                refine hasFineBallCover_mono Subset.rfl ?_ hcov_i
                have hle : (9 : ℝ) ^ d * M_cov n + (4 * C_Reif)⁻¹ * M_cov (n + 1) ≤
                    K_leaf := by dsimp only [K_leaf]; linarith only []
                exact mul_le_mul_of_nonneg_right hle (pow_nonneg hs_i_pos.le k)
            have hS_sub_N : S ⊆ ⋃ i ∈ ((Finset.univ : Finset (Fin N)) : Set (Fin N)),
                S ∩ ball (x i) (ρ ^ (j_of i + 1) * R) := fun y hy ↦ by
              obtain ⟨i, hyi⟩ := mem_iUnion.mp (hS_cov_N hy)
              exact mem_iUnion₂.mpr ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), hy, hyi⟩
            refine hasFineBallCover_mono hS_sub_N ?_ hcov_N
            rw [← Finset.mul_sum]
            have h1 := mul_le_mul_of_nonneg_left hpack_N
              (by linarith only [hK_ge1] : 0 ≤ K_leaf)
            have hM_eq : M_cov (n + 1) = 2 * C_Reif * (1 + (9 : ℝ) ^ d * M_cov n) := by
              dsimp only [M_cov]; rw [highDimCoverConst]
            have halg : K_leaf * C_Reif = (3 / 4 : ℝ) * M_cov (n + 1) := by
              have hcancel : (4 * C_Reif)⁻¹ * M_cov (n + 1) * C_Reif =
                  (1 / 4 : ℝ) * M_cov (n + 1) := by field_simp [hC_Reif_pos.ne']
              dsimp only [K_leaf]; linarith only [hM_eq, hcancel]
            have h2 : K_leaf * (C_Reif * R ^ k) ≤ M_cov (n + 1) * R ^ k := by
              rw [← mul_assoc, halg]
              nlinarith only [hM_nn (n + 1), pow_nonneg hR.le k]
            exact h1.trans h2
          · have hnot_II' : ¬ HasAffIndep
                {y ∈ S | 1 / 2 + (n : ℝ) * η₂ ≤ Θ y ((2 : ℝ) ^ (kL + 2) * R)}
                (γ * R) (d - 1) := by
              have heq : S ∩ ball z₀ R = S := inter_eq_left.mpr (fun y hy ↦ (hS hy).2)
              simpa only [isTypeII, heq] using hroot_II
            have hcov_I :=
              htypeI_cover z₀ R S a hz₀ hR hR_le ha_pos le_rfl ha_R hS hcap hnot_II'
            refine hasFineBallCover_mono Subset.rfl ?_ hcov_I
            have hM_eq : M_cov (n + 1) = 2 * C_Reif * (1 + (9 : ℝ) ^ d * M_cov n) := by
              dsimp only [M_cov]; rw [highDimCoverConst]
            have hinv : (4 * C_Reif)⁻¹ ≤ 1 / 4 := by
              rw [inv_le_comm₀ (by positivity) (by norm_num)]
              linarith only [hC_Reif_ge1]
            have hpart1 : (9 : ℝ) ^ d * M_cov n ≤ (1 / 2 : ℝ) * M_cov (n + 1) := by
              have hnn : 0 ≤ (9 : ℝ) ^ d * M_cov n := mul_nonneg (by positivity) (hM_nn n)
              nlinarith only [hM_eq, hC_Reif_ge1, hnn]
            have hpart2 : (4 * C_Reif)⁻¹ * M_cov (n + 1) ≤ (1 / 4 : ℝ) * M_cov (n + 1) :=
              mul_le_mul_of_nonneg_right hinv (hM_nn (n + 1))
            have hcoef : (9 : ℝ) ^ d * M_cov n + (4 * C_Reif)⁻¹ * M_cov (n + 1) ≤
                M_cov (n + 1) := by linarith only [hpart1, hpart2, hM_nn (n + 1)]
            exact mul_le_mul_of_nonneg_right hcoef (pow_nonneg hR.le k)
  let S_tot : Set (Euc d) := ellipticCriticalSet u (ball 0 4) ∩ ball 0 1
  have hΘ_lt : Θ_max < 1 / 2 + (n_max : ℝ) * η₂ := lt_half_add_ceil_mul hη₂_pos
  have hmeas_B : μH[(d - 2 : ℝ)] S_tot ≤ ENNReal.ofReal ((2 : ℝ) ^ k * B_tot) := by
    refine hausdorffMeasure_le_of_fine_covers hd fun r_min hr_min ↦ ?_
    obtain ⟨a_tot, ha_tot⟩ := exists_pow_lt_of_lt_one (div_pos hr_min hr_init_pos) hρ_lt1
    have ha_tot_le : ρ ^ a_tot * r_init ≤ r_min :=
      (mul_le_mul_of_nonneg_right ha_tot.le hr_init_pos.le).trans_eq
        (div_mul_cancel₀ r_min hr_init_pos.ne')
    exact unitBall_fineCover_of_local (S_tot := S_tot) (k := k) hr_init_pos
      (mul_nonneg (hM_nn n_max) (pow_nonneg hr_init_pos.le k)) (fun _ hy ↦ hy.2) fun c hc ↦
      hind n_max r_min hr_min a_tot c r_init (S_tot ∩ ball c r_init)
        (ball_subset_ball (by norm_num) hc.2) hr_init_pos le_rfl ha_tot_le
        (fun _ hy ↦ ⟨hy.1, hy.2⟩) fun y hy ↦
        ((hfreq y (ball_subset_ball (by norm_num) hy.1.2) _ (by positivity)
          (by linarith only [hr_init_freq r_init le_rfl, hr_freq_pos])).2.2.2.1).trans_lt hΘ_lt
  exact hmeas_B.trans (ENNReal.ofReal_le_ofReal (by dsimp only [C]; linarith only []))

end HighDimCase

public section

/-- Complete proof under standard Lean axioms of the Huang–Jiang Hölder critical-set bound
(`huangJiang_holder_criticalSet_bound`). -/
theorem huangJiang_holder_criticalSet_bound_proof {d : ℕ} (hd : 2 ≤ d)
    {lam α M N₀ : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hα_pos : 0 < α) (hα_lt : α < 1) (hM : 0 ≤ M) (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u x ≠ u y) →
        μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤
          ENNReal.ofReal C := by
  rcases eq_or_lt_of_le hd with rfl | h2lt
  · simpa only [Nat.cast_ofNat] using
      huangJiang_case_two hlam_pos hlam_le hα_pos hα_lt hM hN₀
  · exact huangJiang_case_ge_three h2lt hlam_pos hlam_le hα_pos hα_lt hM hN₀

end

end
