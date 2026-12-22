module

public import PaperLib.InformationTheory.Cryptography.SecretSharing.MasseyScheme

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The Ding–Yuan Access-Structure Enumeration Theorem

This module proves the Ding–Yuan enumeration formulas for linear-code secret-sharing schemes on
$C^\perp$ whenever every nonzero codeword of $C$ is minimal: the $q^{k-1}$ total count of minimal
access sets under non-vanishing dealer evaluation (automatic for $d(C^\perp) \ge 2$), the dictator
vs. $(q - 1) q^{k-2}$ dichotomy for $d(C^\perp) \ge 2$, and the democratic $(q - 1)^t q^{k-(t+1)}$
coalition involvement formula for $d(C^\perp) \ge 3$, proved under standard Lean axioms.

## Main results

(All declarations below live in `PaperLib.InformationTheory.Cryptography`.)

- `PaperLib.InformationTheory.Cryptography.card_minimalDualAccessSets_of_all_minimal`: sharp
  top-level count $|K|^{k - 1}$ under `∃ c ∈ C, c i₀ ≠ 0`.
- `PaperLib.InformationTheory.Cryptography.exists_eval_ne_zero_of_two_le_dual_minDist`,
  `PaperLib.InformationTheory.Cryptography.col_mem_span_singleton_iff_forall_eval_eq`: automatic
  dealer non-vanishing when $d(C^\perp) \ge 2$ and generator-matrix column proportionality
  characterization.
- `PaperLib.InformationTheory.Cryptography.mem_every_minimalDualAccessSet_of_col_multiple`,
  `card_minimalDualAccessSets_containing_of_not_col_multiple`: dictator and non-dictator
  coalition counts for $d(C^\perp) \ge 2$.
- `card_minimalDualAccessSets_containing_subset_of_three_le_dual_minDist`: democratic
  $(|K| - 1)^t |K|^{k - (t + 1)}$ coalition formula for $d(C^\perp) \ge 3$.
- `PaperLib.InformationTheory.Cryptography.LinearCode.IsMinimalCode.card_minimalDualAccessSets`,
  `LinearCode.IsMinimalCode.card_minimalDualAccessSets_containing_of_not_col_multiple`,
  `LinearCode.IsMinimalCode.card_minimalDualAccessSets_containing_subset_of_three_le_dual_minDist`:
  versions phrased directly for $1$-minimal linear codes (`C.IsMinimalCode 1`).

## References

- C. Ding and J. Yuan, *Covering and Secret Sharing with Linear Codes*, Lecture Notes in Computer
  Science (2003), doi:10.1007/3-540-45066-1_2, OpenAlex:W1578199253.
- J. L. Massey, *Minimal Codewords and Secret Sharing*, Proceedings of the 6th Joint
  Swedish-Russian International Workshop on Information Theory (1999), OpenAlex:W1533708960.
-/

public section

namespace PaperLib.InformationTheory.Cryptography

open Finset
open PaperLib.InformationTheory.Coding
open TauCeti

section DingYuanTheorem

private lemma card_fiber_of_surjective_linearMap {K V W : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup W] [Module K W] [DecidableEq W]
    (L : V →ₗ[K] W) (hsurj : Function.Surjective L) (w : W) :
    ((univ : Finset V).filter fun v ↦ L v = w).card =
      (Fintype.card K) ^ (Module.finrank K V - Module.finrank K W) := by
  let _ : DecidablePred (· ∈ LinearMap.ker L) := Classical.decPred (· ∈ LinearMap.ker L)
  obtain ⟨v₀, hv₀⟩ := hsurj w
  have hbij : ((univ : Finset V).filter fun v ↦ L v = w).card =
      Fintype.card (LinearMap.ker L) := by
    rw [← card_univ]
    symm
    refine card_bij (fun (z : LinearMap.ker L) _ ↦ v₀ + z.val) ?_ ?_ ?_
    · intro z _
      rw [mem_filter]
      exact ⟨mem_univ _, by rw [map_add, hv₀, LinearMap.mem_ker.mp z.property, add_zero]⟩
    · intro z₁ _ z₂ _ hEq
      exact Subtype.ext (add_left_cancel hEq)
    · intro v hv
      have hLv : L v = w := (mem_filter.mp hv).2
      have hker : v - v₀ ∈ LinearMap.ker L := by
        rw [LinearMap.mem_ker, map_sub, hLv, hv₀, sub_self]
      exact ⟨⟨v - v₀, hker⟩, mem_univ _, add_sub_cancel v₀ v⟩
  have hdim_sum := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hdim_sum
  have hker_dim : Module.finrank K (LinearMap.ker L) =
      Module.finrank K V - Module.finrank K W := by omega
  rw [hbij, Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker L), hker_dim]

/-- Bijection between `{c ∈ C | c i₀ = 1}` and minimal access sets of $\mathcal{C}^\perp$ whenever
every nonzero codeword of $\mathcal{C}$ is minimal. -/
private lemma card_minimalDualAccessSets_filter_eq_card_codewords {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [Field K] [DecidableEq K] {C : LinearCode K ι} [Fintype C]
    {i₀ : ι} (hmin : ∀ c ∈ C, c ≠ 0 → IsMinimalCodeword C c)
    (Pred : Finset {i : ι // i ≠ i₀} → Prop) [DecidablePred Pred]
    [DecidablePred (IsMinimalDualAccessSet C i₀)] :
    (((univ : Finset (Finset {i : ι // i ≠ i₀})).filter (IsMinimalDualAccessSet C i₀)).filter
      Pred).card =
      ((univ : Finset C).filter fun c : C ↦
        c.val i₀ = 1 ∧ Pred (univ.filter fun p : {i : ι // i ≠ i₀} ↦ c.val p.val ≠ 0)).card := by
  symm
  refine card_bij (fun (c : C) _ ↦ univ.filter fun p : {i : ι // i ≠ i₀} ↦ c.val p.val ≠ 0) ?_ ?_ ?_
  · intro c hc
    rcases (mem_filter.mp hc).2 with ⟨hci0, hpred⟩
    have hc_ne : c.val ≠ 0 := fun h0 ↦ one_ne_zero (hci0 ▸ congrFun h0 i₀)
    have hmin_acc : IsMinimalDualAccessSet C i₀
        (univ.filter fun p : {i : ι // i ≠ i₀} ↦ c.val p.val ≠ 0) :=
      (isMinimalDualAccessSet_iff_exists_minimalCodeword C i₀ _).mpr
        ⟨c.val, c.property, hmin c.val c.property hc_ne, hci0, rfl⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hmin_acc⟩, hpred⟩
  · intro c₁ hc₁ c₂ hc₂ hEq
    rcases (mem_filter.mp hc₁).2 with ⟨hc₁0, _⟩
    rcases (mem_filter.mp hc₂).2 with ⟨hc₂0, _⟩
    have h1_ne : c₁.val ≠ 0 := fun h0 ↦ one_ne_zero (hc₁0 ▸ congrFun h0 i₀)
    have h2_ne : c₂.val ≠ 0 := fun h0 ↦ one_ne_zero (hc₂0 ▸ congrFun h0 i₀)
    exact Subtype.ext (eq_of_isMinimalCodeword_same_participant_support
      (hmin c₁.val c₁.property h1_ne) hc₁0 (hmin c₂.val c₂.property h2_ne) hc₂0 hEq)
  · intro P hP
    rcases mem_filter.mp hP with ⟨hP_min, hpred⟩
    obtain ⟨c, hcC, _, hci0, rfl⟩ :=
      (isMinimalDualAccessSet_iff_exists_minimalCodeword C i₀ P).mp (mem_filter.mp hP_min).2
    exact ⟨⟨c, hcC⟩, mem_filter.mpr ⟨mem_univ _, hci0, hpred⟩, rfl⟩

/-- Top-level minimal access set count: if every nonzero codeword of $\mathcal{C}$ is minimal and
$\exists c \in \mathcal{C},\, c(i_0) \neq 0$, then $\mathcal{C}^\perp$ has exactly
$\lvert K \rvert^{k - 1}$ minimal access sets. -/
theorem card_minimalDualAccessSets_of_all_minimal {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [Fintype K] [DecidableEq K] {C : LinearCode K ι} {i₀ : ι}
    (hmin : ∀ c ∈ C, c ≠ 0 → IsMinimalCodeword C c) (hex : ∃ c ∈ C, c i₀ ≠ 0)
    [DecidablePred (IsMinimalDualAccessSet C i₀)] :
    ((univ : Finset (Finset {i : ι // i ≠ i₀})).filter (IsMinimalDualAccessSet C i₀)).card =
      (Fintype.card K) ^ (Module.finrank K C - 1) := by
  let _ : DecidablePred (· ∈ C) := Classical.decPred (· ∈ C)
  have heq := card_minimalDualAccessSets_filter_eq_card_codewords (C := C) (i₀ := i₀) hmin
    (fun _ ↦ True)
  rw [filter_true_of_mem (fun _ _ ↦ trivial)] at heq
  simp only [and_true] at heq
  rw [heq]
  let L : C →ₗ[K] K :=
    { toFun := fun c ↦ c.val i₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective L := by
    obtain ⟨c₀, hc₀C, hc₀⟩ := hex
    intro b
    exact ⟨(b * (c₀ i₀)⁻¹) • ⟨c₀, hc₀C⟩, by simp [L, mul_assoc, inv_mul_cancel₀ hc₀]⟩
  simpa [L, Module.finrank_self] using card_fiber_of_surjective_linearMap L hsurj 1

/-- Whenever $d(\mathcal{C}^\perp) \ge 2$, every coordinate
$i \in \iota$ is nonzero on at least one codeword of $\mathcal{C}$. -/
theorem exists_eval_ne_zero_of_two_le_dual_minDist {ι K : Type*} [Fintype ι]
    [Field K] [DecidableEq K] {C : LinearCode K ι}
    (hd2 : 2 ≤ (Submodule.euclideanDual C : Set (ι → K)).hammingMinDist) (i : ι) :
    ∃ c ∈ C, c i ≠ 0 := by
  let _ : DecidableEq ι := Classical.decEq ι
  by_contra! hall0
  let y : ι → K := Pi.single i 1
  have hy_mem : y ∈ Submodule.euclideanDual C := by
    rw [Submodule.mem_euclideanDual]
    intro c hc
    simp [y, dotProduct_single, hall0 c hc]
  have hy_ne : y ≠ 0 := fun h0 ↦ (one_ne_zero (α := K)) (by simpa [y] using congrFun h0 i)
  have hwt1 : hammingNorm y = 1 := by
    have hset : wordSupport y = {i} := by
      ext j
      rw [mem_wordSupport, mem_singleton]
      by_cases hij : j = i <;> simp [y, hij]
    rw [← card_wordSupport, hset, card_singleton]
  have hle := Set.hammingMinDist_le_hammingNorm (Submodule.euclideanDual C).zero_mem hy_mem hy_ne
  omega

/-- Column-multiple equivalence between any generator matrix $G$ of $\mathcal{C}$ and coordinate
proportionality on $\mathcal{C}$. -/
theorem col_mem_span_singleton_iff_forall_eval_eq {ρ ι K : Type*} [Field K]
    {C : LinearCode K ι} {G : Matrix ρ ι K} (hG : Submodule.span K (Set.range G) = C)
    (i₀ j : ι) :
    (fun r ↦ G r j) ∈ Submodule.span K {fun r ↦ G r i₀} ↔
      ∃ a : K, ∀ c ∈ C, c j = a * c i₀ := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, fun c hc ↦ ?_⟩, fun ⟨a, hall⟩ ↦ ⟨a, ?_⟩⟩
  · rw [← hG] at hc
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨r, rfl⟩
      simpa [smul_eq_mul] using (congrFun ha r).symm
    · simp
    · intro x y _ _ hx hy
      simp [hx, hy, mul_add]
    · intro b x _ hx
      simp [hx]; ring
  · ext r
    have hr : G r ∈ C := hG ▸ Submodule.subset_span ⟨r, rfl⟩
    simpa [smul_eq_mul] using (hall (G r) hr).symm

/-- First subcase of $d^\perp = 2$ (dictator case): if $d(\mathcal{C}^\perp) \ge 2$ and coordinate
$p$ is a scalar multiple of the dealer coordinate $i_0$ on $\mathcal{C}$, then participant $p$
belongs to every minimal access set of $\mathcal{C}^\perp$. -/
theorem mem_every_minimalDualAccessSet_of_col_multiple {ι K : Type*} [Fintype ι]
    [Field K] [DecidableEq K] {C : LinearCode K ι} {i₀ : ι}
    (hd2 : 2 ≤ (Submodule.euclideanDual C : Set (ι → K)).hammingMinDist)
    {p : {i : ι // i ≠ i₀}} (hmult : ∃ a : K, ∀ c ∈ C, c p.val = a * c i₀)
    {P : Finset {i : ι // i ≠ i₀}} (hP : IsMinimalDualAccessSet C i₀ P) :
    p ∈ P := by
  let _ : DecidableEq ι := Classical.decEq ι
  obtain ⟨a, ha⟩ := hmult
  have ha_ne : a ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc, hcp⟩ := exists_eval_ne_zero_of_two_le_dual_minDist hd2 p.val
    exact hcp (by simpa using ha c hc)
  obtain ⟨c, hcC, _, hci0, rfl⟩ :=
    (isMinimalDualAccessSet_iff_exists_minimalCodeword C i₀ P).mp hP
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  rw [ha c hcC, hci0, mul_one]
  exact ha_ne

/-- Second subcase of $d^\perp = 2$ (non-multiple case): if every nonzero codeword of
$\mathcal{C}$ is minimal, $d(\mathcal{C}^\perp) \ge 2$, and participant $p$'s coordinate is not a
scalar multiple of the dealer coordinate $i_0$ on $\mathcal{C}$, then $p$ belongs to exactly
$(\lvert K \rvert - 1) \lvert K \rvert^{k - 2}$ minimal access sets of $\mathcal{C}^\perp$. -/
theorem card_minimalDualAccessSets_containing_of_not_col_multiple {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [Field K] [Fintype K] [DecidableEq K] {C : LinearCode K ι} {i₀ : ι}
    (hmin : ∀ c ∈ C, c ≠ 0 → IsMinimalCodeword C c)
    (hd2 : 2 ≤ (Submodule.euclideanDual C : Set (ι → K)).hammingMinDist)
    {p : {i : ι // i ≠ i₀}} (hnot_mult : ¬ ∃ a : K, ∀ c ∈ C, c p.val = a * c i₀)
    [DecidablePred (IsMinimalDualAccessSet C i₀)] :
    (((univ : Finset (Finset {i : ι // i ≠ i₀})).filter (IsMinimalDualAccessSet C i₀)).filter
      (fun P ↦ p ∈ P)).card =
      (Fintype.card K - 1) * (Fintype.card K) ^ (Module.finrank K C - 2) := by
  let _ : DecidablePred (· ∈ C) := Classical.decPred (· ∈ C)
  have heq := card_minimalDualAccessSets_filter_eq_card_codewords (C := C) (i₀ := i₀) hmin
    (fun P ↦ p ∈ P)
  rw [heq]
  let L : C →ₗ[K] K × K :=
    { toFun := fun c ↦ (c.val i₀, c.val p.val)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective L := by
    obtain ⟨c₀, hc₀C, hc₀⟩ := exists_eval_ne_zero_of_two_le_dual_minDist hd2 i₀
    let c₁ : C := (c₀ i₀)⁻¹ • ⟨c₀, hc₀C⟩
    have hc₁0 : c₁.val i₀ = 1 := by simp [c₁, inv_mul_cancel₀ hc₀]
    have hex_ker : ∃ d : C, d.val i₀ = 0 ∧ d.val p.val ≠ 0 := by
      by_contra! hall
      apply hnot_mult
      refine ⟨c₁.val p.val, fun c hcC ↦ ?_⟩
      let d : C := ⟨c, hcC⟩ - (c i₀) • c₁
      have hd0 : d.val i₀ = 0 := by simp [d, hc₁0]
      have hdp := hall d hd0
      simp only [d, AddSubgroupClass.coe_sub, SetLike.val_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, sub_eq_zero] at hdp
      rw [hdp, mul_comm]
    obtain ⟨d₀, hd₀0, hd₀p⟩ := hex_ker
    let d₁ : C := (d₀.val p.val)⁻¹ • d₀
    have hd₁0 : d₁.val i₀ = 0 := by simp [d₁, hd₀0]
    have hd₁p : d₁.val p.val = 1 := by simp [d₁, inv_mul_cancel₀ hd₀p]
    rintro ⟨u, v⟩
    refine ⟨u • c₁ + (v - u * c₁.val p.val) • d₁, Prod.ext ?_ ?_⟩
    · simp [L, hc₁0, hd₁0]
    · simp [L, hd₁p]
  have hbiu : ((univ : Finset C).filter fun c : C ↦
      c.val i₀ = 1 ∧ p ∈ univ.filter (fun q : {i : ι // i ≠ i₀} ↦ c.val q.val ≠ 0)) =
      (univ : Finset Kˣ).biUnion (fun u : Kˣ ↦ (univ : Finset C).filter fun c : C ↦
        L c = (1, (u : K))) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, L, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hc0, hcp⟩
      exact ⟨Units.mk0 (c.val p.val) hcp, hc0, rfl⟩
    · rintro ⟨u, hc0, hcp⟩
      exact ⟨hc0, hcp ▸ u.ne_zero⟩
  rw [hbiu, card_biUnion]
  · have hconst : ∀ u ∈ (univ : Finset Kˣ),
        ((univ : Finset C).filter fun c : C ↦ L c = (1, (u : K))).card =
          (Fintype.card K) ^ (Module.finrank K C - 2) := by
      intro u _
      have hf := card_fiber_of_surjective_linearMap L hsurj (1, (u : K))
      rwa [Module.finrank_prod, Module.finrank_self] at hf
    rw [sum_congr rfl hconst, sum_const, card_univ, Fintype.card_units, smul_eq_mul]
  · intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro c hc1 hc2
    have h1 := (mem_filter.mp hc1).2
    have h2 := (mem_filter.mp hc2).2
    exact hne (Units.ext (Prod.mk.inj (h1.symm.trans h2)).2)

private lemma puncture_eq_top_of_card_lt_dual_minDist {ι K : Type*} [Fintype ι]
    [Field K] [DecidableEq K] {C : LinearCode K ι} {S : Finset ι}
    (hlt : S.card < (Submodule.euclideanDual C : Set (ι → K)).hammingMinDist) :
    puncture C (S : Set ι) = ⊤ := by
  let _ : DecidableEq ι := Classical.decEq ι
  rw [← Submodule.euclideanDual_euclideanDual (puncture C (S : Set ι))]
  suffices hbot : Submodule.euclideanDual (puncture C (S : Set ι)) = ⊥ by
    rw [hbot, Submodule.euclideanDual_bot_eq_top]
  rw [Submodule.eq_bot_iff]
  intro w hw
  by_contra hw_ne
  let w_ext : ι → K := fun i ↦ if hi : i ∈ S then w ⟨i, hi⟩ else 0
  have hw_ext_ne : w_ext ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j : ↥(S : Set ι), w j ≠ 0 := Function.ne_iff.mp hw_ne
    intro h0
    have hj0 : w_ext j.val = 0 := congrFun h0 j.val
    have hjS : j.val ∈ S := mem_coe.mp j.property
    dsimp only [w_ext] at hj0
    rw [dite_eq_left_of_eq_true (eq_true hjS)] at hj0
    exact hj hj0
  have hw_ext_dual : w_ext ∈ Submodule.euclideanDual C := by
    rw [Submodule.mem_euclideanDual]
    intro c hcC
    have hres : (fun j : ↥(S : Set ι) ↦ c j.val) ∈ puncture C (S : Set ι) :=
      mem_puncture.mpr ⟨c, hcC, fun _ ↦ rfl⟩
    have hdot := Submodule.mem_euclideanDual.mp hw _ hres
    change (∑ i : ι, c i * w_ext i) = 0
    rw [← sum_subset (subset_univ S)]
    · rw [← sum_coe_sort S]
      convert hdot using 1
      refine sum_congr rfl fun j _ ↦ ?_
      dsimp only [w_ext]
      rw [dite_eq_left_of_eq_true (eq_true j.property)]
      rfl
    · intro i _ hiS
      dsimp only [w_ext]
      rw [dite_eq_right_of_eq_false (eq_false hiS), mul_zero]
  have hwt_le : hammingNorm w_ext ≤ S.card := by
    rw [← card_wordSupport]
    refine card_le_card fun i hi ↦ ?_
    by_contra hiS
    have hw0 : w_ext i = 0 := by
      dsimp only [w_ext]
      rw [dite_eq_right_of_eq_false (eq_false hiS)]
    exact mem_wordSupport.mp hi hw0
  have hdist_le := Set.hammingMinDist_le_hammingNorm
    (Submodule.euclideanDual C).zero_mem hw_ext_dual hw_ext_ne
  omega

/-- Democratic case ($d^\perp \ge 3$): if every nonzero codeword of $\mathcal{C}$ is minimal
and $d^\perp = d(\mathcal{C}^\perp) \ge 3$, then for every
$t \le \min(k - 1, d^\perp - 2)$ and every subset $T$ of $t$ participants, exactly
$(\lvert K \rvert - 1)^t \lvert K \rvert^{k - (t + 1)}$ minimal access sets contain $T$. -/
theorem card_minimalDualAccessSets_containing_subset_of_three_le_dual_minDist
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K] [DecidableEq K]
    {C : LinearCode K ι} {i₀ : ι}
    (hmin : ∀ c ∈ C, c ≠ 0 → IsMinimalCodeword C c)
    (hd3 : 3 ≤ (Submodule.euclideanDual C : Set (ι → K)).hammingMinDist)
    {t : ℕ}
    (ht_le : t ≤ min (Module.finrank K C - 1)
      ((Submodule.euclideanDual C : Set (ι → K)).hammingMinDist - 2))
    {T : Finset {i : ι // i ≠ i₀}} (hT : T.card = t)
    [DecidablePred (IsMinimalDualAccessSet C i₀)] :
    (((univ : Finset (Finset {i : ι // i ≠ i₀})).filter (IsMinimalDualAccessSet C i₀)).filter
      (fun P ↦ T ⊆ P)).card =
      (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Module.finrank K C - (t + 1)) := by
  let _ : DecidablePred (· ∈ C) := Classical.decPred (· ∈ C)
  have heq := card_minimalDualAccessSets_filter_eq_card_codewords (C := C) (i₀ := i₀) hmin
    (fun P ↦ T ⊆ P)
  rw [heq]
  -- Evaluation map `Ψ : C →ₗ[K] K × (T → K)` sending `c ↦ (c i₀, fun p ↦ c p.1.1)`
  let S : Finset ι := insert i₀ (T.image Subtype.val)
  have hi0_notMem : i₀ ∉ T.image Subtype.val := by
    rw [mem_image]
    rintro ⟨p, _, hp0⟩
    exact p.property hp0
  have hS_card : S.card = t + 1 := by
    rw [card_insert_of_notMem hi0_notMem, card_image_of_injective _ Subtype.val_injective, hT,
      add_comm]
  have ht_dual : t + 1 < (Submodule.euclideanDual C : Set (ι → K)).hammingMinDist := by
    have := le_min_iff.mp ht_le
    omega
  have hpunc_top : puncture C (S : Set ι) = ⊤ :=
    puncture_eq_top_of_card_lt_dual_minDist (hS_card ▸ ht_dual)
  let Ψ : C →ₗ[K] K × (T → K) :=
    { toFun := fun c ↦ (c.val i₀, fun p ↦ c.val p.val.val)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hΨ_surj : Function.Surjective Ψ := by
    rintro ⟨a₀, f⟩
    let y : ↥(S : Set ι) → K := fun j ↦
      if hj0 : j.val = i₀ then a₀
      else
        have hex : ∃ p ∈ T, p.val = j.val := by
          have hj_mem : j.val ∈ S := j.property
          rcases mem_insert.mp hj_mem with hEq | himg
          · exact absurd hEq hj0
          · exact mem_image.mp himg
        f ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
    have hy_mem : y ∈ puncture C (S : Set ι) := by rw [hpunc_top]; exact Submodule.mem_top
    obtain ⟨c, hcC, hcy⟩ := mem_puncture.mp hy_mem
    refine ⟨⟨c, hcC⟩, Prod.ext ?_ ?_⟩
    · have hi0S : i₀ ∈ (S : Set ι) := mem_insert_self i₀ _
      have h := hcy ⟨i₀, hi0S⟩
      change c i₀ = a₀
      simpa [y] using h
    · ext p
      have hpS : p.val.val ∈ (S : Set ι) :=
        mem_insert_of_mem (mem_image.mpr ⟨p.val, p.property, rfl⟩)
      have h := hcy ⟨p.val.val, hpS⟩
      have hp_ne0 : p.val.val ≠ i₀ := p.val.property
      simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [h]
      dsimp only [y]
      rw [dite_eq_right_of_eq_false (eq_false hp_ne0)]
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      have hex : ∃ q ∈ T, q.val = p.val.val := ⟨p.val, p.property, rfl⟩
      exact (Classical.choose_spec hex).2
  have hbiu : ((univ : Finset C).filter fun c : C ↦
      c.val i₀ = 1 ∧ T ⊆ univ.filter (fun p : {i : ι // i ≠ i₀} ↦ c.val p.val ≠ 0)) =
      (univ : Finset (T → Kˣ)).biUnion (fun u : T → Kˣ ↦
        (univ : Finset C).filter fun c : C ↦ Ψ c = (1, fun p ↦ (u p : K))) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, Ψ, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hc0, hTsub⟩
      refine ⟨fun p ↦ Units.mk0 (c.val p.val.val) (mem_filter.mp (hTsub p.property)).2, hc0, ?_⟩
      ext p; rfl
    · rintro ⟨u, hc0, hfun⟩
      refine ⟨hc0, fun p hpT ↦ mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      have hp_eq := congrFun hfun ⟨p, hpT⟩
      dsimp only at hp_eq
      rw [hp_eq]
      exact (u ⟨p, hpT⟩).ne_zero
  rw [hbiu, card_biUnion]
  · have hconst : ∀ u ∈ (univ : Finset (T → Kˣ)),
        ((univ : Finset C).filter fun c : C ↦ Ψ c = (1, fun p ↦ (u p : K))).card =
          (Fintype.card K) ^ (Module.finrank K C - (t + 1)) := by
      intro u _
      have hf := card_fiber_of_surjective_linearMap Ψ hΨ_surj (1, fun p ↦ (u p : K))
      rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_coe, hT,
        add_comm 1 t] at hf
      exact hf
    rw [sum_congr rfl hconst, sum_const, card_univ, Fintype.card_fun, Fintype.card_units,
      Fintype.card_coe, hT, smul_eq_mul]
  · intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro c hc1 hc2
    have h1 := (mem_filter.mp hc1).2
    have h2 := (mem_filter.mp hc2).2
    have hfun := (Prod.mk.inj (h1.symm.trans h2)).2
    apply hne
    ext p
    exact congrFun hfun p

/-- Ding–Yuan minimal access-set count phrased for `C.IsMinimalCode 1`. -/
theorem LinearCode.IsMinimalCode.card_minimalDualAccessSets {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [Field K] [Fintype K] {C : LinearCode K ι} {i₀ : ι}
    (hmin : C.IsMinimalCode 1) (hex : ∃ c ∈ C, c i₀ ≠ 0)
    [DecidablePred (IsMinimalDualAccessSet C i₀)] :
    ((univ : Finset (Finset {i : ι // i ≠ i₀})).filter (IsMinimalDualAccessSet C i₀)).card =
      (Fintype.card K) ^ (Module.finrank K C - 1) := by
  classical
  exact card_minimalDualAccessSets_of_all_minimal
    ((LinearCode.isMinimalCode_one_iff_forall_isMinimalCodeword C).mp hmin) hex

/-- Ding–Yuan non-multiple participant count phrased for `C.IsMinimalCode 1`. -/
theorem LinearCode.IsMinimalCode.card_minimalDualAccessSets_containing_of_not_col_multiple
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K] [DecidableEq K]
    {C : LinearCode K ι} {i₀ : ι} (hmin : C.IsMinimalCode 1)
    (hd2 : 2 ≤ (Submodule.euclideanDual C : Set (ι → K)).hammingMinDist)
    {p : {i : ι // i ≠ i₀}} (hnot_mult : ¬ ∃ a : K, ∀ c ∈ C, c p.val = a * c i₀)
    [DecidablePred (IsMinimalDualAccessSet C i₀)] :
    (((univ : Finset (Finset {i : ι // i ≠ i₀})).filter (IsMinimalDualAccessSet C i₀)).filter
      (fun P ↦ p ∈ P)).card =
      (Fintype.card K - 1) * (Fintype.card K) ^ (Module.finrank K C - 2) :=
  Cryptography.card_minimalDualAccessSets_containing_of_not_col_multiple
    ((LinearCode.isMinimalCode_one_iff_forall_isMinimalCodeword C).mp hmin) hd2 hnot_mult

/-- Ding–Yuan democratic $t$-coalition count phrased for `C.IsMinimalCode 1`. -/
theorem
    LinearCode.IsMinimalCode.card_minimalDualAccessSets_containing_subset_of_three_le_dual_minDist
    {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Fintype K] [DecidableEq K]
    {C : LinearCode K ι} {i₀ : ι} (hmin : C.IsMinimalCode 1)
    (hd3 : 3 ≤ (Submodule.euclideanDual C : Set (ι → K)).hammingMinDist) {t : ℕ}
    (ht_le : t ≤ min (Module.finrank K C - 1)
      ((Submodule.euclideanDual C : Set (ι → K)).hammingMinDist - 2))
    {T : Finset {i : ι // i ≠ i₀}} (hT : T.card = t)
    [DecidablePred (IsMinimalDualAccessSet C i₀)] :
    (((univ : Finset (Finset {i : ι // i ≠ i₀})).filter (IsMinimalDualAccessSet C i₀)).filter
      (fun P ↦ T ⊆ P)).card =
      (Fintype.card K - 1) ^ t * (Fintype.card K) ^ (Module.finrank K C - (t + 1)) :=
  Cryptography.card_minimalDualAccessSets_containing_subset_of_three_le_dual_minDist
    ((LinearCode.isMinimalCode_one_iff_forall_isMinimalCodeword C).mp hmin) hd3 ht_le hT

end DingYuanTheorem

end PaperLib.InformationTheory.Cryptography
