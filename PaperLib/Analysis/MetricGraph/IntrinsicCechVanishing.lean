module

public import PaperLib.Analysis.MetricGraph.IntrinsicCechNerve
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree

import PaperLib.Analysis.MetricGraph.RealTree

/-!
# Intrinsic Čech Homology Vanishing on Metric Trees and Discrete-Cycle Non-Vanishing

This module establishes the vanishing criteria for the degree-$1$ intrinsic Čech homology module
`Metric.IntrinsicCechH1 X r` over $\mathbb{F}_2$ (`ZMod 2`), proves global homological vanishing at
every scale $r \in \mathbb{R}$ on every nonempty metric tree (`Metric.IsRealTree`), and constructs
an explicit nontrivial perimeter-$8$ discrete cycle space witnessing non-vanishing at scale $r = 1$:

1. **Negative-scale and closed-ball cone vanishing**:
   `Metric.subsingleton_intrinsicCechH1_of_neg` shows $H_1(\check{C}_r(X); \mathbb{F}_2) = 0$ when
   $r < 0$, and `Metric.subsingleton_intrinsicCechH1_of_exists_closedBall` constructs the simplicial
   cone chain homotopy $\partial_2 K + S \partial_1 = \mathrm{id}_{C_1}$ whenever some closed ball
   $\overline{B}(x_0, r)$ covers $X$.
2. **Global $\mathbb{R}$-tree vanishing** (`Metric.IsRealTree.subsingleton_intrinsicCechH1`):
   on any nonempty metric tree $T$ and any $r > 0$, midpoint subdivision along $[a, w]_T$ and
   $[b, w]_T$ reduces any $1$-cycle modulo $\partial_2$ to mesh $\le r / 2$, and iterated prism
   homotopies along the $1$-Lipschitz geodesic contraction `Metric.realTreeContract` contract every
   bounded-support half-mesh $1$-cycle to $0$.
3. **Perimeter-$8$ discrete cycle witness** (`Metric.DiscreteCycleEight`,
   `Metric.nontrivial_intrinsicCechH1_discreteCycleEight`):
   equips an $8$-point discrete cycle with shortest-path combinatorial metric and proves via a
   $\mathbb{Z}/2\mathbb{Z}$-valued cocycle vanishing on $\mathrm{im}(\partial_2)$ that
   `Metric.IntrinsicCechH1 DiscreteCycleEight 1` is nontrivial.

## Main declarations

- `Metric.subsingleton_intrinsicCechH1_of_neg`,
  `Metric.subsingleton_intrinsicCechH1_of_exists_closedBall`: negative-scale and single-ball cone
  vanishing of `Metric.IntrinsicCechH1`.
- `Metric.IsRealTree.subsingleton_intrinsicCechH1`: global vanishing
  $H_1(\check{C}_r(T); \mathbb{F}_2) = 0$ at every scale $r \in \mathbb{R}$ on every nonempty
  metric tree.
- `Metric.DiscreteCycleEight`, `Metric.discreteCycleEightNatDist`,
  `Metric.instMetricSpaceDiscreteCycleEight`,
  `Metric.nontrivial_intrinsicCechH1_discreteCycleEight`: nontrivial perimeter-$8$ cycle metric
  space witnessing `Nontrivial (IntrinsicCechH1 DiscreteCycleEight 1)`.
-/

@[expose] public section

open scoped ENNReal

namespace Metric

/-! ### 1. Negative-Scale, Cone, and Global $\mathbb{R}$-Tree Homological Vanishing -/

section Vanishing

/-- For $r < 0$, $\check{C}_r(X)$ has no $1$-simplices and `Metric.IntrinsicCechH1 X r` is a
subsingleton. -/
theorem subsingleton_intrinsicCechH1_of_neg {X : Type*} [PseudoMetricSpace X] {r : ℝ}
    (hr : r < 0) : Subsingleton (IntrinsicCechH1 X r) := by
  have : IsEmpty (IntrinsicCechSimplex X r 1) :=
    ⟨fun e ↦ not_isIntrinsicCechSimplex_of_neg hr e.val e.property.2⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨z₁, rfl⟩ := intrinsicCechH1Mk_surjective X r u
  obtain ⟨z₂, rfl⟩ := intrinsicCechH1Mk_surjective X r v
  exact congrArg (intrinsicCechH1Mk X r) (Subtype.ext (Subsingleton.elim z₁.val z₂.val))

/-- Cone vanishing: if some closed ball $\overline{B}(x_0, r)$ covers $X$
($\exists x_0 \in X, \forall x \in X, \mathrm{dist}(x, x_0) \le r$), then
`Metric.IntrinsicCechH1 X r` is a subsingleton. -/
theorem subsingleton_intrinsicCechH1_of_exists_closedBall {X : Type*} [PseudoMetricSpace X]
    {r : ℝ} (h : ∃ x₀ : X, ∀ x : X, dist x x₀ ≤ r) : Subsingleton (IntrinsicCechH1 X r) := by
  classical
  obtain ⟨x₀, hx₀⟩ := h
  have hzero : ∀ u : IntrinsicCechH1 X r, u = 0 := fun u ↦ by
    obtain ⟨z, rfl⟩ := intrinsicCechH1Mk_surjective X r u
    rw [intrinsicCechH1Mk_eq_zero_iff]
    have hr0 : 0 ≤ r := dist_nonneg.trans (hx₀ x₀)
    let cone2 : IntrinsicCechSimplex X r 1 → (IntrinsicCechSimplex X r 2 →₀ ZMod 2) := fun e ↦
      if hmem : x₀ ∈ e.val then 0
      else Finsupp.single ⟨insert x₀ e.val, by rw [Finset.card_insert_of_notMem hmem, e.property.1],
        isIntrinsicCechSimplex_iff_exists.mpr ⟨Finset.insert_nonempty x₀ e.val, x₀,
          fun x _ ↦ hx₀ x⟩⟩ 1
    let K : (IntrinsicCechSimplex X r 1 →₀ ZMod 2) →ₗ[ZMod 2]
        (IntrinsicCechSimplex X r 2 →₀ ZMod 2) :=
      Finsupp.linearCombination (ZMod 2) cone2
    let star1 : X → (IntrinsicCechSimplex X r 1 →₀ ZMod 2) := fun x ↦
      if hx : x = x₀ then 0
      else Finsupp.single
        (mkIntrinsicCech1Simplex hx ⟨x₀, hx₀ x, (dist_self x₀).trans_le hr0⟩) 1
    let S : (X →₀ ZMod 2) →ₗ[ZMod 2] (IntrinsicCechSimplex X r 1 →₀ ZMod 2) :=
      Finsupp.linearCombination (ZMod 2) star1
    have hhom : ∀ e : IntrinsicCechSimplex X r 1,
        intrinsicCechBoundary2 X r (K (Finsupp.single e 1)) +
          S (intrinsicCechBoundary1 X r (Finsupp.single e 1)) = Finsupp.single e 1 := fun e ↦ by
      obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp e.property.1
      by_cases hx₀e : x₀ ∈ e.val
      · have hK0 : K (Finsupp.single e 1) = 0 := by simp [K, cone2, hx₀e]
        rw [hK0, map_zero, zero_add, intrinsicCechBoundary1_single, one_smul, he_eq,
          Finset.sum_pair hab, map_add]
        rcases Finset.mem_insert.mp (he_eq ▸ hx₀e) with rfl | hx₀b
        · have hbx₀ : b ≠ x₀ := hab.symm
          simp only [S, Finsupp.linearCombination_single, one_smul, star1, ↓reduceDIte, hbx₀]
          rw [zero_add]
          congr 1; apply Subtype.ext; rw [coe_mkIntrinsicCech1Simplex, he_eq, Finset.pair_comm]
        · have hbx₀ : x₀ = b := Finset.mem_singleton.mp hx₀b
          subst hbx₀
          simp only [S, Finsupp.linearCombination_single, one_smul, star1, ↓reduceDIte, hab]
          rw [add_zero]
          congr 1; apply Subtype.ext; rw [coe_mkIntrinsicCech1Simplex, he_eq]
      · have hax₀ : a ≠ x₀ := fun ha ↦ hx₀e (he_eq ▸ ha ▸ by simp)
        have hbx₀ : b ≠ x₀ := fun hb ↦ hx₀e (he_eq ▸ hb ▸ by simp)
        have hx₀a : x₀ ≠ a := hax₀.symm
        have hx₀b : x₀ ≠ b := hbx₀.symm
        have hwa : ∃ w : X, dist x₀ w ≤ r ∧ dist a w ≤ r ∧ dist b w ≤ r :=
          ⟨x₀, (dist_self x₀).trans_le hr0, hx₀ a, hx₀ b⟩
        have hK : K (Finsupp.single e 1) =
            Finsupp.single (mkIntrinsicCech2Simplex hx₀a hx₀b hab hwa) 1 := by
          simp only [K, Finsupp.linearCombination_single, one_smul, cone2, hx₀e, ↓reduceDIte]
          congr 1; apply Subtype.ext
          change insert x₀ e.val = (mkIntrinsicCech2Simplex hx₀a hx₀b hab hwa).val
          rw [coe_mkIntrinsicCech2Simplex, he_eq]
        rw [hK, intrinsicCechBoundary2_mkIntrinsicCech2Simplex,
          intrinsicCechBoundary1_single, one_smul, he_eq, Finset.sum_pair hab, map_add]
        simp only [S, Finsupp.linearCombination_single, one_smul, star1, hax₀, hbx₀, ↓reduceDIte]
        have he_mk : mkIntrinsicCech1Simplex hab ⟨x₀, hx₀ a, hx₀ b⟩ = e := by
          apply Subtype.ext; rw [coe_mkIntrinsicCech1Simplex, he_eq]
        rw [he_mk, mkIntrinsicCech1Simplex_comm hx₀a, mkIntrinsicCech1Simplex_comm hx₀b]
        set E := Finsupp.single e (1 : ZMod 2)
        set SA := Finsupp.single
          (mkIntrinsicCech1Simplex hax₀ ⟨x₀, hx₀ a, (dist_self x₀).trans_le hr0⟩) (1 : ZMod 2)
        set SB := Finsupp.single
          (mkIntrinsicCech1Simplex hbx₀ ⟨x₀, hx₀ b, (dist_self x₀).trans_le hr0⟩) (1 : ZMod 2)
        calc (E + SB + SA) + (SA + SB) = E + (SA + SA) + (SB + SB) := by abel
          _ = E := by ext x; simp [CharTwo.add_self_eq_zero]
    have hhom_lin : ∀ c : IntrinsicCechSimplex X r 1 →₀ ZMod 2,
        intrinsicCechBoundary2 X r (K c) + S (intrinsicCechBoundary1 X r c) = c := fun c ↦ by
      refine Finsupp.induction_linear c (by simp) (fun c₁ c₂ h₁ h₂ ↦ ?_) fun e a ↦ ?_
      · calc intrinsicCechBoundary2 X r (K (c₁ + c₂)) + S (intrinsicCechBoundary1 X r (c₁ + c₂))
            = (intrinsicCechBoundary2 X r (K c₁) + S (intrinsicCechBoundary1 X r c₁)) +
                (intrinsicCechBoundary2 X r (K c₂) + S (intrinsicCechBoundary1 X r c₂)) := by
              simp only [map_add]; abel
          _ = c₁ + c₂ := by rw [h₁, h₂]
      · have hsmul : Finsupp.single e a = a • Finsupp.single e 1 := by simp
        rw [hsmul, map_smul, map_smul, map_smul, map_smul, ← smul_add, hhom e]
    refine ⟨K z.val, ?_⟩
    have hz_eq := hhom_lin z.val
    rw [mem_intrinsicCechCycles1_iff.mp z.property, map_zero, add_zero] at hz_eq
    exact hz_eq
  exact ⟨fun u v ↦ (hzero u).trans (hzero v).symm⟩

private noncomputable def cechStep1 {X : Type*} [PseudoMetricSpace X] {r : ℝ} (a b : X)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) :
    IntrinsicCechSimplex X r 1 →₀ ZMod 2 := by
  classical
  exact if hab : a ≠ b then Finsupp.single (mkIntrinsicCech1Simplex hab hw) 1 else 0

private lemma cechStep1_self {X : Type*} [PseudoMetricSpace X] {r : ℝ} (a : X)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist a w ≤ r) : cechStep1 a a hw = 0 := by
  simp [cechStep1]

private lemma cechStep1_of_ne {X : Type*} [PseudoMetricSpace X] {r : ℝ} {a b : X} (hab : a ≠ b)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) :
    cechStep1 a b hw = Finsupp.single (mkIntrinsicCech1Simplex hab hw) 1 := by
  simp [cechStep1, hab]

private lemma cechStep1_comm {X : Type*} [PseudoMetricSpace X] {r : ℝ} (a b : X)
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) :
    cechStep1 a b hw = cechStep1 b a (let ⟨w, haw, hbw⟩ := hw; ⟨w, hbw, haw⟩) := by
  by_cases hab : a ≠ b
  · rw [cechStep1_of_ne hab, cechStep1_of_ne hab.symm, mkIntrinsicCech1Simplex_comm]
  · push Not at hab; subst hab; simp [cechStep1]

private lemma cechStep1_congr {X : Type*} [PseudoMetricSpace X] {r : ℝ} {a b a' b' : X}
    (ha : a = a') (hb : b = b')
    (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r)
    (hw' : ∃ w : X, dist a' w ≤ r ∧ dist b' w ≤ r) :
    cechStep1 a b hw = cechStep1 a' b' hw' := by
  subst ha; subst hb; rfl

private lemma intrinsicCechBoundary1_cechStep1 {X : Type*} [PseudoMetricSpace X] {r : ℝ}
    (a b : X) (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) :
    intrinsicCechBoundary1 X r (cechStep1 a b hw) =
      Finsupp.single a 1 + Finsupp.single b 1 := by
  by_cases hab : a ≠ b
  · rw [cechStep1_of_ne hab, intrinsicCechBoundary1_mkIntrinsicCech1Simplex]
  · push Not at hab; subst hab
    rw [cechStep1_self, map_zero]; ext x; exact (CharTwo.add_self_eq_zero _).symm

private lemma eq_pair_of_mem_support_cechStep1 {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    {r : ℝ} {a b : X} (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r)
    {s : IntrinsicCechSimplex X r 1} (hs : s ∈ (cechStep1 a b hw).support) :
    s.val = ({a, b} : Finset X) := by
  by_cases hab : a ≠ b
  · rw [cechStep1_of_ne hab, Finsupp.mem_support_iff] at hs
    have hs_eq : s = mkIntrinsicCech1Simplex hab hw := by
      by_contra hne_s
      exact hs (Finsupp.single_eq_of_ne' (Ne.symm hne_s))
    rw [hs_eq, coe_mkIntrinsicCech1Simplex]
  · push Not at hab; subst hab; simp [cechStep1] at hs

private lemma dist_le_of_mem_support_cechStep1 {X : Type*} [PseudoMetricSpace X] {r δ : ℝ}
    (hδ : 0 ≤ δ) {a b : X} (hw : ∃ w : X, dist a w ≤ r ∧ dist b w ≤ r) (hab : dist a b ≤ δ)
    {s : IntrinsicCechSimplex X r 1} (hs : s ∈ (cechStep1 a b hw).support)
    {x y : X} (hx : x ∈ s.val) (hy : y ∈ s.val) : dist x y ≤ δ := by
  classical
  rw [eq_pair_of_mem_support_cechStep1 hw hs] at hx hy
  rcases Finset.mem_insert.mp hx with rfl | hx' <;>
    rcases Finset.mem_insert.mp hy with rfl | hy'
  · rw [dist_self]; exact hδ
  · rw [Finset.mem_singleton.mp hy']; exact hab
  · rw [Finset.mem_singleton.mp hx', dist_comm]; exact hab
  · rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy', dist_self]; exact hδ

private lemma exists_boundary2_cechStep1_split {X : Type*} [PseudoMetricSpace X] {r : ℝ}
    (hr : 0 ≤ r) {a q b : X} (haq : dist a q ≤ r) (hbq : dist b q ≤ r) :
    ∃ d : IntrinsicCechSimplex X r 2 →₀ ZMod 2,
      intrinsicCechBoundary2 X r d =
        cechStep1 a b ⟨q, haq, hbq⟩ +
          (cechStep1 a q ⟨q, haq, (dist_self q).trans_le hr⟩ +
            cechStep1 q b ⟨q, (dist_self q).trans_le hr, hbq⟩) := by
  have hqq : dist q q ≤ r := (dist_self q).trans_le hr
  by_cases haq_eq : a = q
  · subst haq_eq
    exact ⟨0, by
      rw [map_zero, cechStep1_self, zero_add]
      ext x; exact (CharTwo.add_self_eq_zero _).symm⟩
  · by_cases hbq_eq : b = q
    · subst hbq_eq
      exact ⟨0, by
        rw [map_zero, cechStep1_self, add_zero]
        ext x; exact (CharTwo.add_self_eq_zero _).symm⟩
    · by_cases hab_eq : a = b
      · subst hab_eq
        exact ⟨0, by
          rw [map_zero, cechStep1_self, zero_add, cechStep1_comm q a]
          ext x; exact (CharTwo.add_self_eq_zero _).symm⟩
      · refine ⟨Finsupp.single
          (mkIntrinsicCech2Simplex haq_eq hab_eq (Ne.symm hbq_eq) ⟨q, haq, hqq, hbq⟩) 1, ?_⟩
        rw [intrinsicCechBoundary2_mkIntrinsicCech2Simplex, cechStep1_of_ne hab_eq,
          cechStep1_of_ne haq_eq, cechStep1_of_ne (Ne.symm hbq_eq)]
        abel

private lemma exists_half_mesh_cycle {T : Type*} [MetricSpace T] [IsRealTree T] {r : ℝ}
    (hr : 0 < r) (z : intrinsicCechCycles1 T r) :
    ∃ (z' : intrinsicCechCycles1 T r) (d : IntrinsicCechSimplex T r 2 →₀ ZMod 2),
      (∀ e ∈ z'.val.support, ∀ x ∈ e.val, ∀ y ∈ e.val, dist x y ≤ r / 2) ∧
      intrinsicCechBoundary2 T r d = z.val + z'.val := by
  classical
  have hex_sub : ∀ e : IntrinsicCechSimplex T r 1,
      ∃ (c_e : IntrinsicCechSimplex T r 1 →₀ ZMod 2)
        (d_e : IntrinsicCechSimplex T r 2 →₀ ZMod 2),
        intrinsicCechBoundary1 T r c_e = intrinsicCechBoundary1 T r (Finsupp.single e 1) ∧
        (∀ s ∈ c_e.support, ∀ x ∈ s.val, ∀ y ∈ s.val, dist x y ≤ r / 2) ∧
        intrinsicCechBoundary2 T r d_e = Finsupp.single e 1 + c_e := fun e ↦ by
    obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp e.property.1
    obtain ⟨w, hw⟩ := e.property.2.exists_witness
    have haw : dist a w ≤ r := hw a (he_eq ▸ by simp)
    have hbw : dist b w ≤ r := hw b (he_eq ▸ by simp)
    obtain ⟨ma, _, hd_ma, hmaw⟩ := IsRealTree.exists_mem_metricSegment_dist_eq a w
      ⟨by positivity, half_le_self dist_nonneg⟩
    obtain ⟨mb, _, hd_mb, hmbw⟩ := IsRealTree.exists_mem_metricSegment_dist_eq b w
      ⟨by positivity, half_le_self dist_nonneg⟩
    have h_am : dist a ma ≤ r / 2 := by linarith
    have h_mw_a : dist ma w ≤ r / 2 := by linarith
    have h_bm : dist b mb ≤ r / 2 := by linarith
    have h_mw_b : dist mb w ≤ r / 2 := by linarith
    have h_am_r : dist a ma ≤ r := by linarith
    have h_wm_a_r : dist w ma ≤ r := by rw [dist_comm]; linarith
    have h_wb_r : dist w mb ≤ r := by rw [dist_comm]; linarith
    have h_bm_r : dist b mb ≤ r := by linarith
    obtain ⟨q₀, hq₀⟩ := exists_boundary2_cechStep1_split hr.le haw hbw
    obtain ⟨q₁, hq₁⟩ := exists_boundary2_cechStep1_split hr.le h_am_r h_wm_a_r
    obtain ⟨q₂, hq₂⟩ := exists_boundary2_cechStep1_split hr.le h_wb_r h_bm_r
    let s₁ := cechStep1 a ma ⟨ma, h_am_r, (dist_self ma).trans_le hr.le⟩
    let s₂ := cechStep1 ma w ⟨ma, (dist_self ma).trans_le hr.le, h_wm_a_r⟩
    let s₃ := cechStep1 w mb ⟨mb, h_wb_r, (dist_self mb).trans_le hr.le⟩
    let s₄ := cechStep1 mb b ⟨mb, (dist_self mb).trans_le hr.le, h_bm_r⟩
    let c_e := (s₁ + s₂) + (s₃ + s₄)
    have hbd_ce : intrinsicCechBoundary1 T r c_e =
        intrinsicCechBoundary1 T r (Finsupp.single e 1) := by
      dsimp [c_e, s₁, s₂, s₃, s₄]
      simp only [map_add, intrinsicCechBoundary1_cechStep1]
      rw [intrinsicCechBoundary1_single, one_smul, he_eq, Finset.sum_pair hab]
      set va := Finsupp.single a (1 : ZMod 2)
      set vma := Finsupp.single ma (1 : ZMod 2)
      set vw := Finsupp.single w (1 : ZMod 2)
      set vmb := Finsupp.single mb (1 : ZMod 2)
      set vb := Finsupp.single b (1 : ZMod 2)
      calc ((va + vma) + (vma + vw)) + ((vw + vmb) + (vmb + vb))
          = (va + vb) + (vma + vma) + (vw + vw) + (vmb + vmb) := by abel
        _ = va + vb := by ext x; simp [CharTwo.add_self_eq_zero]
    have hmesh : ∀ s ∈ c_e.support, ∀ x ∈ s.val, ∀ y ∈ s.val, dist x y ≤ r / 2 := by
      intro s hs x hx y hy
      have hmem4 : s ∈ s₁.support ∨ s ∈ s₂.support ∨ s ∈ s₃.support ∨ s ∈ s₄.support := by
        by_contra! hall
        rcases hall with ⟨h1, h2, h3, h4⟩
        rw [Finsupp.notMem_support_iff] at h1 h2 h3 h4
        exact (Finsupp.mem_support_iff.mp hs) (by dsimp only [c_e]; simp [h1, h2, h3, h4])
      have hr2 : 0 ≤ r / 2 := by positivity
      rcases hmem4 with hs1 | hs2 | hs3 | hs4
      · exact dist_le_of_mem_support_cechStep1 hr2 _ h_am hs1 hx hy
      · exact dist_le_of_mem_support_cechStep1 hr2 _ h_mw_a hs2 hx hy
      · exact dist_le_of_mem_support_cechStep1 hr2 _ (by rw [dist_comm]; exact h_mw_b) hs3 hx hy
      · exact dist_le_of_mem_support_cechStep1 hr2 _ (by rw [dist_comm]; exact h_bm) hs4 hx hy
    have he_step : Finsupp.single e (1 : ZMod 2) = cechStep1 a b ⟨w, haw, hbw⟩ := by
      rw [cechStep1_of_ne hab]
      congr 1; apply Subtype.ext; rw [he_eq, coe_mkIntrinsicCech1Simplex]
    refine ⟨c_e, q₀ + q₁ + q₂, hbd_ce, hmesh, ?_⟩
    rw [map_add, map_add, hq₀, hq₁, hq₂, ← he_step]
    set E := Finsupp.single e (1 : ZMod 2)
    set AW := cechStep1 a w ⟨w, haw, (dist_self w).trans_le hr.le⟩
    set WB := cechStep1 w b ⟨w, (dist_self w).trans_le hr.le, hbw⟩
    change (E + (AW + WB)) + (AW + (s₁ + s₂)) + (WB + (s₃ + s₄)) = E + c_e
    dsimp [c_e]
    calc (E + (AW + WB)) + (AW + (s₁ + s₂)) + (WB + (s₃ + s₄))
        = E + ((s₁ + s₂) + (s₃ + s₄)) + (AW + AW) + (WB + WB) := by abel
      _ = E + ((s₁ + s₂) + (s₃ + s₄)) := by ext x; simp [CharTwo.add_self_eq_zero]
  choose c_sub d_sub hc_bd hc_mesh hd_sub using hex_sub
  let CMap : (IntrinsicCechSimplex T r 1 →₀ ZMod 2) →ₗ[ZMod 2]
      (IntrinsicCechSimplex T r 1 →₀ ZMod 2) := Finsupp.linearCombination (ZMod 2) c_sub
  let DMap : (IntrinsicCechSimplex T r 1 →₀ ZMod 2) →ₗ[ZMod 2]
      (IntrinsicCechSimplex T r 2 →₀ ZMod 2) := Finsupp.linearCombination (ZMod 2) d_sub
  have hC_cycle : CMap z.val ∈ intrinsicCechCycles1 T r := by
    rw [mem_intrinsicCechCycles1_iff]
    have hcomm : ∀ c : IntrinsicCechSimplex T r 1 →₀ ZMod 2,
        intrinsicCechBoundary1 T r (CMap c) = intrinsicCechBoundary1 T r c := fun c ↦ by
      refine Finsupp.induction_linear c (by simp)
        (fun c₁ c₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]) fun e a ↦ ?_
      have hsmul : Finsupp.single e a = a • Finsupp.single e 1 := by simp
      rw [hsmul, map_smul, map_smul, map_smul]; simp [CMap, hc_bd e]
    rw [hcomm, mem_intrinsicCechCycles1_iff.mp z.property]
  have hd_lin : ∀ c : IntrinsicCechSimplex T r 1 →₀ ZMod 2,
      intrinsicCechBoundary2 T r (DMap c) = c + CMap c := fun c ↦ by
    refine Finsupp.induction_linear c (by simp)
      (fun c₁ c₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]; abel) fun e a ↦ ?_
    have hsmul : Finsupp.single e a = a • Finsupp.single e 1 := by simp
    rw [hsmul, map_smul, map_smul, map_smul, ← smul_add]
    simp [DMap, CMap, hd_sub e]
  refine ⟨⟨CMap z.val, hC_cycle⟩, DMap z.val, ?_, hd_lin z.val⟩
  intro s hs
  dsimp only [CMap] at hs
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hs
  have hsup : (∑ x ∈ z.val.support, z.val x • c_sub x).support ⊆
      z.val.support.biUnion fun x ↦ (c_sub x).support :=
    Finsupp.support_finsetSum.trans (Finset.biUnion_mono fun _ _ ↦ Finsupp.support_smul)
  obtain ⟨e, _, hse⟩ := Finset.mem_biUnion.mp (hsup hs)
  exact hc_mesh e s hse

private lemma exists_boundary2_prism_pair {T : Type*} [MetricSpace T] [DecidableEq T] {r : ℝ}
    (hr : 0 < r) (f : T → T) (hf_lip : ∀ x y : T, dist (f x) (f y) ≤ dist x y)
    {e : IntrinsicCechSimplex T r 1} {a b : T} (hab : a ≠ b) (he_eq : e.val = {a, b})
    (hab_r : dist a b ≤ r) (ha_fa_r : dist a (f a) ≤ r) (hb_fb_r : dist b (f b) ≤ r) :
    ∃ q : IntrinsicCechSimplex T r 2 →₀ ZMod 2,
      intrinsicCechBoundary2 T r q =
        Finsupp.single e 1 +
          cechStep1 (f a) (f b) ⟨f b, (hf_lip a b).trans hab_r, (dist_self (f b)).trans_le hr.le⟩ +
          (cechStep1 a (f a) ⟨f a, ha_fa_r, (dist_self (f a)).trans_le hr.le⟩ +
            cechStep1 b (f b) ⟨f b, hb_fb_r, (dist_self (f b)).trans_le hr.le⟩) := by
  have hfb_b : dist (f b) b ≤ r := by rw [dist_comm]; exact hb_fb_r
  have hfb_fa : dist (f b) (f a) ≤ r := by rw [dist_comm]; exact (hf_lip a b).trans hab_r
  obtain ⟨q₁, hq₁⟩ := exists_boundary2_cechStep1_split hr.le (q := b) hab_r hfb_b
  obtain ⟨q₂, hq₂⟩ := exists_boundary2_cechStep1_split hr.le (q := f a) ha_fa_r hfb_fa
  refine ⟨q₁ + q₂, ?_⟩
  have he_step : Finsupp.single e (1 : ZMod 2) =
      cechStep1 a b ⟨b, hab_r, (dist_self b).trans_le hr.le⟩ := by
    rw [cechStep1_of_ne hab]
    congr 1; apply Subtype.ext; rw [he_eq, coe_mkIntrinsicCech1Simplex]
  rw [map_add, hq₁, hq₂, ← he_step]
  set E := Finsupp.single e (1 : ZMod 2)
  set Diag := cechStep1 a (f b) ⟨f a, ha_fa_r, hfb_fa⟩
  set Ca := cechStep1 a (f a) ⟨f a, ha_fa_r, (dist_self (f a)).trans_le hr.le⟩
  set Cb := cechStep1 b (f b) ⟨f b, hb_fb_r, (dist_self (f b)).trans_le hr.le⟩
  set FE := cechStep1 (f a) (f b)
    ⟨f b, (hf_lip a b).trans hab_r, (dist_self (f b)).trans_le hr.le⟩
  change (Diag + (E + Cb)) + (Diag + (Ca + FE)) = E + FE + (Ca + Cb)
  calc (Diag + (E + Cb)) + (Diag + (Ca + FE))
      = E + FE + (Ca + Cb) + (Diag + Diag) := by abel
    _ = E + FE + (Ca + Cb) := by ext x; simp [CharTwo.add_self_eq_zero]

private lemma exists_push_half_mesh_cycle {T : Type*} [MetricSpace T] {r : ℝ} (hr : 0 < r)
    (f : T → T) (hf_lip : ∀ x y : T, dist (f x) (f y) ≤ dist x y)
    (z : intrinsicCechCycles1 T r)
    (hmesh : ∀ e ∈ z.val.support, ∀ x ∈ e.val, ∀ y ∈ e.val, dist x y ≤ r / 2)
    (hf_move : ∀ e ∈ z.val.support, ∀ x ∈ e.val, dist x (f x) ≤ r / 2) :
    ∃ (z' : intrinsicCechCycles1 T r) (d : IntrinsicCechSimplex T r 2 →₀ ZMod 2),
      (∀ e' ∈ z'.val.support, ∀ x ∈ e'.val, ∀ y ∈ e'.val, dist x y ≤ r / 2) ∧
      (∀ e' ∈ z'.val.support, ∀ y ∈ e'.val, ∃ e ∈ z.val.support, ∃ x ∈ e.val, y = f x) ∧
      intrinsicCechBoundary2 T r d = z.val + z'.val := by
  classical
  let V_supp : Finset T := z.val.support.biUnion fun e ↦ e.val
  have hV_move : ∀ x ∈ V_supp, dist x (f x) ≤ r / 2 := fun x hx ↦ by
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
    exact hf_move e he x hxe
  have hex_pair : ∀ e : IntrinsicCechSimplex T r 1,
      ∃ a b : T, a ≠ b ∧ e.val = {a, b} := fun e ↦ Finset.card_eq_two.mp e.property.1
  let pushSimplex : IntrinsicCechSimplex T r 1 → (IntrinsicCechSimplex T r 1 →₀ ZMod 2) := fun e ↦
    if he : e ∈ z.val.support then
      let a := (hex_pair e).choose
      let b := (hex_pair e).choose_spec.choose
      have hspec : a ≠ b ∧ e.val = {a, b} := (hex_pair e).choose_spec.choose_spec
      have hab_le : dist a b ≤ r / 2 :=
        hmesh e he a (hspec.2 ▸ Finset.mem_insert_self a {b})
          b (hspec.2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      cechStep1 (f a) (f b) ⟨f b, (hf_lip a b).trans (by linarith),
        (dist_self (f b)).trans_le hr.le⟩
    else 0
  have hpush_pair : ∀ {e : IntrinsicCechSimplex T r 1} (he : e ∈ z.val.support)
      {a b : T} (he_eq : e.val = {a, b}) (hfab : dist (f a) (f b) ≤ r),
      pushSimplex e =
        cechStep1 (f a) (f b) ⟨f b, hfab, (dist_self (f b)).trans_le hr.le⟩ := by
    intro e he a b he_eq hfab
    simp only [pushSimplex, he, ↓reduceDIte]
    let x := (hex_pair e).choose
    let y := (hex_pair e).choose_spec.choose
    have hxy : x ≠ y ∧ e.val = {x, y} := (hex_pair e).choose_spec.choose_spec
    have hx_mem : x ∈ ({a, b} : Finset T) := he_eq ▸ hxy.2 ▸ Finset.mem_insert_self x {y}
    have hy_mem : y ∈ ({a, b} : Finset T) :=
      he_eq ▸ hxy.2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hx : x = a ∨ x = b := by simpa using hx_mem
    have hy : y = a ∨ y = b := by simpa using hy_mem
    rcases hx with hxa | hxb <;> rcases hy with hya | hyb
    · exact False.elim (hxy.1 (hxa.trans hya.symm))
    · exact cechStep1_congr (congrArg f hxa) (congrArg f hyb) _ _
    · rw [cechStep1_comm]
      exact cechStep1_congr (congrArg f hya) (congrArg f hxb) _ _
    · exact False.elim (hxy.1 (hxb.trans hyb.symm))
  let z'_raw : IntrinsicCechSimplex T r 1 →₀ ZMod 2 :=
    ∑ e ∈ z.val.support, z.val e • pushSimplex e
  have hz'_cycle : z'_raw ∈ intrinsicCechCycles1 T r := by
    rw [mem_intrinsicCechCycles1_iff]
    let push0 : (T →₀ ZMod 2) →ₗ[ZMod 2] (T →₀ ZMod 2) :=
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) f
    have hbd_eq : intrinsicCechBoundary1 T r z'_raw =
        push0 (intrinsicCechBoundary1 T r z.val) := by
      dsimp [z'_raw]
      rw [map_sum]
      conv_rhs => rw [← Finsupp.sum_single z.val]
      rw [Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp e.property.1
      have hab_le : dist a b ≤ r / 2 := hmesh e he a (he_eq ▸ by simp) b (he_eq ▸ by simp)
      have hfab : dist (f a) (f b) ≤ r := (hf_lip a b).trans (by linarith)
      have hsmul : Finsupp.single e (z.val e) = z.val e • Finsupp.single e 1 := by simp
      rw [map_smul, hpush_pair he he_eq hfab, intrinsicCechBoundary1_cechStep1,
        hsmul, map_smul, map_smul, intrinsicCechBoundary1_single, one_smul, he_eq,
        Finset.sum_pair hab, map_add]
      simp [push0]
    rw [hbd_eq, mem_intrinsicCechCycles1_iff.mp z.property, map_zero]
  let vertChord : T → (IntrinsicCechSimplex T r 1 →₀ ZMod 2) := fun x ↦
    if hx : x ∈ V_supp then
      cechStep1 x (f x) ⟨f x, by linarith [hV_move x hx], (dist_self (f x)).trans_le hr.le⟩
    else 0
  let S : (T →₀ ZMod 2) →ₗ[ZMod 2] (IntrinsicCechSimplex T r 1 →₀ ZMod 2) :=
    Finsupp.linearCombination (ZMod 2) vertChord
  have hprism : ∀ e ∈ z.val.support, ∃ q : IntrinsicCechSimplex T r 2 →₀ ZMod 2,
      intrinsicCechBoundary2 T r q =
        Finsupp.single e 1 + pushSimplex e +
          S (intrinsicCechBoundary1 T r (Finsupp.single e 1)) := fun e he ↦ by
    obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp e.property.1
    have haV : a ∈ V_supp := Finset.mem_biUnion.mpr ⟨e, he, he_eq ▸ by simp⟩
    have hbV : b ∈ V_supp := Finset.mem_biUnion.mpr ⟨e, he, he_eq ▸ by simp⟩
    have hab_r : dist a b ≤ r := by linarith [hmesh e he a (he_eq ▸ by simp) b (he_eq ▸ by simp)]
    have ha_fa_r : dist a (f a) ≤ r := by linarith [hV_move a haV]
    have hb_fb_r : dist b (f b) ≤ r := by linarith [hV_move b hbV]
    obtain ⟨q, hq⟩ := exists_boundary2_prism_pair hr f hf_lip hab he_eq hab_r ha_fa_r hb_fb_r
    refine ⟨q, hq.trans ?_⟩
    rw [hpush_pair he he_eq ((hf_lip a b).trans hab_r), intrinsicCechBoundary1_single, one_smul,
      he_eq, Finset.sum_pair hab, map_add]
    simp [S, vertChord, haV, hbV]
  choose q_map hq_map using hprism
  let d_att : IntrinsicCechSimplex T r 2 →₀ ZMod 2 :=
    z.val.support.attach.sum fun e ↦ z.val e.val • q_map e.val e.property
  have hmem_push : ∀ e' ∈ z'_raw.support,
      ∃ e ∈ z.val.support, e' ∈ (pushSimplex e).support := fun e' he' ↦
    Finset.mem_biUnion.mp (Finsupp.support_finsetSum.trans
      (Finset.biUnion_mono fun _ _ ↦ Finsupp.support_smul) he')
  refine ⟨⟨z'_raw, hz'_cycle⟩, d_att, ?_, ?_, ?_⟩
  · intro e' he' x hx y hy
    obtain ⟨e, he_z, he'_p⟩ := hmem_push e' he'
    obtain ⟨a, b, _, he_eq⟩ := Finset.card_eq_two.mp e.property.1
    have hfab_half : dist (f a) (f b) ≤ r / 2 :=
      (hf_lip a b).trans (hmesh e he_z a (he_eq ▸ by simp) b (he_eq ▸ by simp))
    have hfab_r : dist (f a) (f b) ≤ r := by linarith
    rw [hpush_pair he_z he_eq hfab_r] at he'_p
    exact dist_le_of_mem_support_cechStep1 (by positivity) _ hfab_half he'_p hx hy
  · intro e' he' y hy
    obtain ⟨e, he_z, he'_p⟩ := hmem_push e' he'
    obtain ⟨a, b, _, he_eq⟩ := Finset.card_eq_two.mp e.property.1
    have hfab_r : dist (f a) (f b) ≤ r :=
      (hf_lip a b).trans (by linarith [hmesh e he_z a (he_eq ▸ by simp) b (he_eq ▸ by simp)])
    rw [hpush_pair he_z he_eq hfab_r] at he'_p
    rw [eq_pair_of_mem_support_cechStep1 _ he'_p] at hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact ⟨e, he_z, a, he_eq ▸ by simp, rfl⟩
    · exact ⟨e, he_z, b, he_eq ▸ by simp, Finset.mem_singleton.mp hy'⟩
  · dsimp [d_att, z'_raw]
    rw [map_sum]
    have hsum_eq : (z.val.support.attach.sum fun e ↦
        intrinsicCechBoundary2 T r (z.val e.val • q_map e.val e.property)) =
        ∑ e ∈ z.val.support,
          z.val e • (Finsupp.single e 1 + pushSimplex e +
            S (intrinsicCechBoundary1 T r (Finsupp.single e 1))) := by
      rw [← Finset.sum_attach z.val.support]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [map_smul, hq_map e.val e.property]
    rw [hsum_eq]
    simp only [smul_add, Finset.sum_add_distrib]
    have h1 : (∑ e ∈ z.val.support, z.val e • Finsupp.single e (1 : ZMod 2)) = z.val := by
      conv_rhs => rw [← Finsupp.sum_single z.val]
      rw [Finsupp.sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    have h3 : (∑ e ∈ z.val.support,
        z.val e • S (intrinsicCechBoundary1 T r (Finsupp.single e 1))) = 0 := by
      have hlin : (∑ e ∈ z.val.support,
          z.val e • S (intrinsicCechBoundary1 T r (Finsupp.single e 1))) =
          S (intrinsicCechBoundary1 T r (∑ e ∈ z.val.support, z.val e • Finsupp.single e 1)) := by
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, map_smul]
      rw [hlin, h1, mem_intrinsicCechCycles1_iff.mp z.property, map_zero]
    rw [h1, h3, add_zero]

private lemma intrinsicCechH1Mk_eq_of_boundary2_eq_add {T : Type*} [MetricSpace T] {r : ℝ}
    {z₁ z₂ : intrinsicCechCycles1 T r} {d : IntrinsicCechSimplex T r 2 →₀ ZMod 2}
    (hd : intrinsicCechBoundary2 T r d = z₁.val + z₂.val) :
    intrinsicCechH1Mk T r z₁ = intrinsicCechH1Mk T r z₂ := by
  rw [← sub_eq_zero, ← map_sub, intrinsicCechH1Mk_eq_zero_iff]
  refine ⟨d, hd.trans ?_⟩
  ext σ
  change z₁.val σ + z₂.val σ = z₁.val σ - z₂.val σ
  generalize z₁.val σ = a, z₂.val σ = b
  revert a b; decide

/-- Global $\mathbb{R}$-tree vanishing: on every nonempty metric tree `T` (`Metric.IsRealTree T`)
and at every scale $r \in \mathbb{R}$, `Metric.IntrinsicCechH1 T r` is a subsingleton. -/
theorem IsRealTree.subsingleton_intrinsicCechH1 (T : Type*) [MetricSpace T] [IsRealTree T]
    [Nonempty T] (r : ℝ) : Subsingleton (IntrinsicCechH1 T r) := by
  classical
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · exact subsingleton_intrinsicCechH1_of_neg hr_neg
  · have : IsEmpty (IntrinsicCechSimplex T 0 1) := ⟨fun e ↦ by
      obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp e.property.1
      have hd := dist_le_two_mul_of_isIntrinsicCechSimplex e.property.2 (x := a) (y := b)
        (he_eq ▸ by simp) (he_eq ▸ by simp)
      rw [mul_zero] at hd
      exact hab (dist_le_zero.mp hd)⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨z₁, rfl⟩ := intrinsicCechH1Mk_surjective T 0 u
    obtain ⟨z₂, rfl⟩ := intrinsicCechH1Mk_surjective T 0 v
    exact congrArg (intrinsicCechH1Mk T 0) (Subtype.ext (Subsingleton.elim z₁.val z₂.val))
  · obtain ⟨x₀⟩ := (inferInstance : Nonempty T)
    have hzero : ∀ u : IntrinsicCechH1 T r, u = 0 := fun u ↦ by
      obtain ⟨z₀, rfl⟩ := intrinsicCechH1Mk_surjective T r u
      obtain ⟨z₁, d₀, hmesh₁, hd₀⟩ := exists_half_mesh_cycle hr_pos z₀
      have hcontract : ∀ (k : ℕ) (z : intrinsicCechCycles1 T r),
          (∀ e ∈ z.val.support, ∀ x ∈ e.val, ∀ y ∈ e.val, dist x y ≤ r / 2) →
          (∀ e ∈ z.val.support, ∀ x ∈ e.val, dist x₀ x ≤ (k : ℝ) * (r / 2)) →
          intrinsicCechH1Mk T r z = 0 := by
        intro k
        induction k with
        | zero =>
          intro z _ hk0
          rw [intrinsicCechH1Mk_eq_zero_iff]
          have hz_empty : z.val = 0 := by
            by_contra hne
            obtain ⟨e, he⟩ := Finsupp.support_nonempty_iff.mpr hne
            obtain ⟨a, b, hab, he_eq⟩ := Finset.card_eq_two.mp e.property.1
            have ha : a = x₀ :=
              (dist_le_zero.mp (by simpa using hk0 e he a (he_eq ▸ by simp))).symm
            have hb : b = x₀ :=
              (dist_le_zero.mp (by simpa using hk0 e he b (he_eq ▸ by simp))).symm
            exact hab (ha.trans hb.symm)
          exact ⟨0, by simp [hz_empty]⟩
        | succ k ih =>
          intro z hmesh hbound
          let t : ℝ := (k : ℝ) / ((k : ℝ) + 1)
          have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
              (by positivity)⟩
          let f : T → T := realTreeContract x₀ t
          have hf_move : ∀ e ∈ z.val.support, ∀ x ∈ e.val, dist x (f x) ≤ r / 2 := by
            intro e he x hx
            rw [dist_comm, dist_realTreeContract_right_of_mem_Icc x₀ ht x]
            have h1t : 1 - t = 1 / ((k : ℝ) + 1) := by dsimp [t]; field_simp; ring
            rw [h1t]
            calc (1 / ((k : ℝ) + 1)) * dist x₀ x
                ≤ (1 / ((k : ℝ) + 1)) * (((k + 1 : ℕ) : ℝ) * (r / 2)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  simpa [Nat.cast_add, Nat.cast_one] using hbound e he x hx
              _ = r / 2 := by push_cast; field_simp
          obtain ⟨z', d, hmesh', himg', hd⟩ :=
            exists_push_half_mesh_cycle hr_pos f (dist_realTreeContract_le x₀ t) z hmesh hf_move
          have hbound' : ∀ e' ∈ z'.val.support, ∀ y ∈ e'.val, dist x₀ y ≤ (k : ℝ) * (r / 2) := by
            intro e' he' y hy
            obtain ⟨e, he, x, hx, rfl⟩ := himg' e' he' y hy
            rw [dist_left_realTreeContract_of_mem_Icc x₀ ht x]
            calc t * dist x₀ x
                ≤ ((k : ℝ) / ((k : ℝ) + 1)) * (((k + 1 : ℕ) : ℝ) * (r / 2)) := by
                  refine mul_le_mul_of_nonneg_left ?_ ht.1
                  simpa [Nat.cast_add, Nat.cast_one] using hbound e he x hx
              _ = (k : ℝ) * (r / 2) := by push_cast; field_simp
          rw [intrinsicCechH1Mk_eq_of_boundary2_eq_add hd]
          exact ih z' hmesh' hbound'
      let V₁ : Finset T := z₁.val.support.biUnion fun e ↦ e.val
      let boundR : ℝ := (insert x₀ V₁).sup' (Finset.insert_nonempty x₀ V₁) fun x ↦ dist x₀ x
      obtain ⟨K, hK⟩ := exists_nat_gt (boundR / (r / 2))
      have hz₁_bound : ∀ e ∈ z₁.val.support, ∀ x ∈ e.val, dist x₀ x ≤ (K : ℝ) * (r / 2) := by
        intro e he x hx
        have hxV : x ∈ insert x₀ V₁ := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, he, hx⟩)
        have hle_b : dist x₀ x ≤ boundR := Finset.le_sup' (fun u ↦ dist x₀ u) hxV
        have hlt : boundR < (K : ℝ) * (r / 2) := (div_lt_iff₀ (half_pos hr_pos)).mp hK
        linarith
      rw [intrinsicCechH1Mk_eq_of_boundary2_eq_add hd₀]
      exact hcontract K z₁ hmesh₁ hz₁_bound
    exact ⟨fun u v ↦ (hzero u).trans (hzero v).symm⟩

end Vanishing

/-! ### 2. Non-Tautology Witness: Discrete Perimeter-$8$ Cycle at Scale $r = 1$ -/

/-- Discrete $8$-point cycle carrier used to witness nontrivial `Metric.IntrinsicCechH1` at scale
$r = 1$. -/
@[ext]
structure DiscreteCycleEight where
  /-- Underlying residue index in `Fin 8`. -/
  val : Fin 8
  deriving DecidableEq

/-- Finite type instance on `Metric.DiscreteCycleEight`. -/
instance instFintypeDiscreteCycleEight : Fintype DiscreteCycleEight :=
  Fintype.ofEquiv (Fin 8)
    ⟨DiscreteCycleEight.mk, DiscreteCycleEight.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Metric.DiscreteCycleEight` is nontrivial. -/
instance instNontrivialDiscreteCycleEight : Nontrivial DiscreteCycleEight :=
  ⟨⟨0⟩, ⟨1⟩, by decide⟩

/-- Combinatorial shortest-path cycle distance on `Metric.DiscreteCycleEight` of perimeter $8$. -/
def discreteCycleEightNatDist (i j : DiscreteCycleEight) : ℕ :=
  min ((i.val.val + 8 - j.val.val) % 8) ((j.val.val + 8 - i.val.val) % 8)

/-- Definitional unfolding of `Metric.discreteCycleEightNatDist`. -/
theorem discreteCycleEightNatDist_def (i j : DiscreteCycleEight) :
    discreteCycleEightNatDist i j =
      min ((i.val.val + 8 - j.val.val) % 8) ((j.val.val + 8 - i.val.val) % 8) := rfl

/-- Perimeter-$8$ cycle `MetricSpace` structure on `Metric.DiscreteCycleEight`. -/
noncomputable instance instMetricSpaceDiscreteCycleEight : MetricSpace DiscreteCycleEight where
  dist i j := (discreteCycleEightNatDist i j : ℝ)
  dist_self i := by
    exact_mod_cast (by dsimp [discreteCycleEightNatDist]; omega : discreteCycleEightNatDist i i = 0)
  dist_comm i j := by
    exact_mod_cast (by dsimp [discreteCycleEightNatDist]; omega :
      discreteCycleEightNatDist i j = discreteCycleEightNatDist j i)
  dist_triangle i j k := by
    exact_mod_cast (by dsimp [discreteCycleEightNatDist]; omega :
      discreteCycleEightNatDist i k ≤
        discreteCycleEightNatDist i j + discreteCycleEightNatDist j k)
  edist i j := (discreteCycleEightNatDist i j : ℝ≥0∞)
  edist_dist _ _ := by simp
  eq_of_dist_eq_zero {i j} h := by
    have h0 : discreteCycleEightNatDist i j = 0 := by exact_mod_cast h
    dsimp [discreteCycleEightNatDist] at h0
    ext; omega

/-- Distance on `Metric.DiscreteCycleEight` equals the real cast of
`Metric.discreteCycleEightNatDist`. -/
@[simp, grind =]
theorem discreteCycleEight_dist_eq (i j : DiscreteCycleEight) :
    dist i j = (discreteCycleEightNatDist i j : ℝ) := rfl

private def isCutPair (σ : Finset DiscreteCycleEight) : Bool :=
  (decide (⟨0⟩ ∈ σ) && decide (⟨1⟩ ∈ σ)) ||
  (decide (⟨7⟩ ∈ σ) && decide (⟨1⟩ ∈ σ)) ||
  (decide (⟨0⟩ ∈ σ) && decide (⟨2⟩ ∈ σ))

private def cycleCutEdgeVal (σ : Finset DiscreteCycleEight) : ZMod 2 :=
  if isCutPair σ then 1 else 0

private lemma cycleCutEdgeVal_triple :
    ∀ w : DiscreteCycleEight,
      let a : DiscreteCycleEight := w
      let b : DiscreteCycleEight := ⟨⟨(w.val.val + 1) % 8, by omega⟩⟩
      let p7 : DiscreteCycleEight := ⟨⟨(w.val.val + 7) % 8, by omega⟩⟩
      cycleCutEdgeVal {b, p7} + (cycleCutEdgeVal {a, p7} + cycleCutEdgeVal {a, b}) = 0 := by
  decide

/-- Non-tautology witness: on the nontrivial perimeter-$8$ cycle metric space
`Metric.DiscreteCycleEight`, the first intrinsic Čech homology module
`Metric.IntrinsicCechH1 DiscreteCycleEight 1` is nontrivial. -/
theorem nontrivial_intrinsicCechH1_discreteCycleEight :
    Nontrivial (IntrinsicCechH1 DiscreteCycleEight 1) := by
  let v0 : DiscreteCycleEight := ⟨0⟩
  let v1 : DiscreteCycleEight := ⟨1⟩
  let v2 : DiscreteCycleEight := ⟨2⟩
  let v3 : DiscreteCycleEight := ⟨3⟩
  let v4 : DiscreteCycleEight := ⟨4⟩
  let v5 : DiscreteCycleEight := ⟨5⟩
  let v6 : DiscreteCycleEight := ⟨6⟩
  let v7 : DiscreteCycleEight := ⟨7⟩
  have he02 : ∃ w : DiscreteCycleEight, dist v0 w ≤ 1 ∧ dist v2 w ≤ 1 :=
    ⟨v1, by simp [v0, v1, discreteCycleEightNatDist], by simp [v2, v1, discreteCycleEightNatDist]⟩
  have he24 : ∃ w : DiscreteCycleEight, dist v2 w ≤ 1 ∧ dist v4 w ≤ 1 :=
    ⟨v3, by simp [v2, v3, discreteCycleEightNatDist], by simp [v4, v3, discreteCycleEightNatDist]⟩
  have he46 : ∃ w : DiscreteCycleEight, dist v4 w ≤ 1 ∧ dist v6 w ≤ 1 :=
    ⟨v5, by simp [v4, v5, discreteCycleEightNatDist], by simp [v6, v5, discreteCycleEightNatDist]⟩
  have he60 : ∃ w : DiscreteCycleEight, dist v6 w ≤ 1 ∧ dist v0 w ≤ 1 :=
    ⟨v7, by simp [v6, v7, discreteCycleEightNatDist], by simp [v0, v7, discreteCycleEightNatDist]⟩
  let e02 := mkIntrinsicCech1Simplex (by decide : v0 ≠ v2) he02
  let e24 := mkIntrinsicCech1Simplex (by decide : v2 ≠ v4) he24
  let e46 := mkIntrinsicCech1Simplex (by decide : v4 ≠ v6) he46
  let e60 := mkIntrinsicCech1Simplex (by decide : v6 ≠ v0) he60
  let c : IntrinsicCechSimplex DiscreteCycleEight 1 1 →₀ ZMod 2 :=
    Finsupp.single e02 1 + Finsupp.single e24 1 + Finsupp.single e46 1 + Finsupp.single e60 1
  have hc : c ∈ intrinsicCechCycles1 DiscreteCycleEight 1 := by
    rw [mem_intrinsicCechCycles1_iff]
    dsimp [c]
    simp only [map_add, intrinsicCechBoundary1_single, one_smul, e02, e24, e46, e60,
      coe_mkIntrinsicCech1Simplex]
    rw [Finset.sum_pair (by decide : v0 ≠ v2), Finset.sum_pair (by decide : v2 ≠ v4),
      Finset.sum_pair (by decide : v4 ≠ v6), Finset.sum_pair (by decide : v6 ≠ v0)]
    ext u
    simp only [add_apply, zero_apply, Finsupp.single_apply]
    rcases u with ⟨u⟩
    fin_cases u <;> decide
  let φ : (IntrinsicCechSimplex DiscreteCycleEight 1 1 →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    Finsupp.linearCombination (ZMod 2) fun e ↦ cycleCutEdgeVal e.val
  have hφ_bd2 : ∀ d : IntrinsicCechSimplex DiscreteCycleEight 1 2 →₀ ZMod 2,
      φ (intrinsicCechBoundary2 DiscreteCycleEight 1 d) = 0 := by
    intro d
    refine Finsupp.induction_linear d (by simp)
      (fun x₁ x₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂, add_zero]) fun τ r ↦ ?_
    rw [intrinsicCechBoundary2_single, map_smul, map_sum]
    suffices h0 : (∑ x ∈ τ.val.attach, φ (Finsupp.single (eraseIntrinsicCechFace2 τ x) 1)) = 0 by
      rw [h0, smul_zero]
    have hterm : ∀ x : {u : DiscreteCycleEight // u ∈ τ.val},
        φ (Finsupp.single (eraseIntrinsicCechFace2 τ x) 1) =
            cycleCutEdgeVal (τ.val.erase x.val) := by
      intro x; simp [φ]
    simp_rw [hterm]
    rw [Finset.sum_attach τ.val (fun x ↦ cycleCutEdgeVal (τ.val.erase x))]
    obtain ⟨_, w, hw⟩ := isIntrinsicCechSimplex_iff_exists.mp τ.property.2
    let a : DiscreteCycleEight := w
    let b : DiscreteCycleEight := ⟨⟨(w.val.val + 1) % 8, by omega⟩⟩
    let p7 : DiscreteCycleEight := ⟨⟨(w.val.val + 7) % 8, by omega⟩⟩
    have hab : a ≠ b := by
      intro h; have := congrArg (fun z ↦ z.val.val) h; dsimp [a, b] at this; omega
    have hap7 : a ≠ p7 := by
      intro h; have := congrArg (fun z ↦ z.val.val) h; dsimp [a, p7] at this; omega
    have hbp7 : b ≠ p7 := by
      intro h; have := congrArg (fun z ↦ z.val.val) h; dsimp [b, p7] at this; omega
    have hτ_eq : τ.val = ({a, b, p7} : Finset DiscreteCycleEight) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        have hwx0 : dist x w ≤ (1 : ℝ) := hw x hx
        rw [discreteCycleEight_dist_eq] at hwx0
        have hwx : discreteCycleEightNatDist x w ≤ 1 := by exact_mod_cast hwx0
        rw [discreteCycleEightNatDist_def] at hwx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have h3 : x.val.val = w.val.val ∨ x.val.val = (w.val.val + 1) % 8 ∨
            x.val.val = (w.val.val + 7) % 8 := by omega
        rcases h3 with h0 | h1 | h7
        · left; ext; exact h0
        · right; left; ext; exact h1
        · right; right; ext; exact h7
      · rw [Finset.card_insert_of_notMem (by simp [hab, hap7]), Finset.card_pair hbp7, τ.property.1]
    rw [hτ_eq, Finset.sum_insert (by simp [hab, hap7]), Finset.sum_insert (by simp [hbp7]),
      Finset.sum_singleton]
    have hea : ({a, b, p7} : Finset DiscreteCycleEight).erase a = {b, p7} :=
      Finset.erase_insert (by simp [hab, hap7])
    have heb : ({a, b, p7} : Finset DiscreteCycleEight).erase b = {a, p7} := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      grind
    have hep7 : ({a, b, p7} : Finset DiscreteCycleEight).erase p7 = {a, b} := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      grind
    rw [hea, heb, hep7]
    exact cycleCutEdgeVal_triple w
  have hφ_c : φ c = 1 := by
    dsimp [c, φ]
    simp only [map_add, Finsupp.linearCombination_single, one_smul, e02, e24, e46, e60,
      coe_mkIntrinsicCech1Simplex, cycleCutEdgeVal, isCutPair, v0, v2, v4, v6]
    decide
  refine ⟨⟨intrinsicCechH1Mk DiscreteCycleEight 1 ⟨c, hc⟩, 0, fun hzero ↦ ?_⟩⟩
  obtain ⟨d, hd⟩ := (intrinsicCechH1Mk_eq_zero_iff ⟨c, hc⟩).mp hzero
  have := congrArg φ hd
  rw [hφ_bd2 d, hφ_c] at this
  exact zero_ne_one this

end Metric
