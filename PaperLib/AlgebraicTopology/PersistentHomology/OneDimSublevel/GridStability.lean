module

public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.Grid
import Mathlib.Order.Prod.Lex.Basic

/-!
# Bottleneck Stability, Monotone Refinement, and Realizability of Discrete 1D Grid Diagrams

This module proves three foundational properties of the discrete 1D sublevel persistence diagram
`AlgebraicTopology.gridDiagram` under standard Lean axioms:

- `AlgebraicTopology.exists_homotopy_step_common_sort`,
  `AlgebraicTopology.isBottleneckMatched_gridDiagram`: linear-homotopy root-partition lemma
  producing a shared sorting permutation on each root-free interval and discrete $\ell_\infty$
  bottleneck stability: $|v(i) - w(i)| \le \delta$ implies
  `IsBottleneckMatched (gridDiagram v) (gridDiagram w) δ`.
- `AlgebraicTopology.gridDiagram_refine_eq`: invariance of `gridDiagram` under monotone grid
  refinements interpolating monotonically between coarse grid vertices.
- `AlgebraicTopology.rectCount_gridDiagram_alternating`,
  `AlgebraicTopology.gridDiagram_alternating_eq`,
  `AlgebraicTopology.exists_gridDiagram_eq_of_finite_supp`: exact realization of any finite-support
  planar persistence diagram possessing a global extremum pair $(b_0, d_0)$ as the discrete
  persistence diagram of an explicit alternating sawtooth sequence.

## Main declarations

- `AlgebraicTopology.exists_homotopy_step_common_sort`
- `AlgebraicTopology.isBottleneckMatched_gridDiagram`
- `AlgebraicTopology.gridDiagram_refine_eq`
- `AlgebraicTopology.rectCount_gridDiagram_alternating`,
  `AlgebraicTopology.gridDiagram_alternating_eq`,
  `AlgebraicTopology.exists_gridDiagram_eq_of_finite_supp`

## References

* Thomas Bonis, Frédéric Chazal, Bertrand Michel, Wojciech Reise, *Topological phase estimation
  method for reparameterized periodic functions*, arXiv:2205.14390 (2022) (source licensed under
  CC BY 4.0).
-/

public section

namespace AlgebraicTopology

/-! ### Linear-homotopy common sorting and discrete bottleneck stability -/

private lemma fin_le_of_val' {n : ℕ} {a b : Fin n} (h : a.val ≤ b.val) : a ≤ b := h

/-- Along the linear homotopy $v_t(i) = (1 - t) v(i) + t w(i)$ between $v, w : \mathrm{Fin}(m + 1)
\to \mathbb{R}$, there is a strictly increasing partition $0 = s_0 < s_1 < \dots < s_K = 1$ such
that on every subinterval $[s_k, s_{k + 1}]$ a single permutation $\sigma$ sorts both $v_{s_k}$
and $v_{s_{k + 1}}$ simultaneously. -/
theorem exists_homotopy_step_common_sort {m : ℕ} (v w : Fin (m + 1) → ℝ) :
    ∃ (K : ℕ) (s : Fin (K + 1) → ℝ),
      s 0 = 0 ∧ s (Fin.last K) = 1 ∧ StrictMono s ∧
        ∀ k : Fin K, ∃ σ : Fin (m + 1) ≃ Fin (m + 1),
          Monotone ((fun i ↦ (1 - s k.castSucc) * v i + s k.castSucc * w i) ∘ σ) ∧
            Monotone ((fun i ↦ (1 - s k.succ) * v i + s k.succ * w i) ∘ σ) := by
  classical
  let H : ℝ → Fin (m + 1) → ℝ := fun t i ↦ (1 - t) * v i + t * w i
  let roots : Finset ℝ :=
    insert 0 (insert 1
      (((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).image
        fun p ↦ (v p.1 - v p.2) / ((v p.1 - v p.2) - (w p.1 - w p.2))).filter
        fun t ↦ 0 < t ∧ t < 1))
  have h0_mem : (0 : ℝ) ∈ roots := Finset.mem_insert_self 0 _
  have h1_mem : (1 : ℝ) ∈ roots := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hcard_ge : 2 ≤ roots.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ roots := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact h0_mem
      · exact Finset.mem_singleton.mp hx1 ▸ h1_mem
    have hc : ({0, 1} : Finset ℝ).card = 2 := Finset.card_pair zero_ne_one
    exact hc ▸ Finset.card_le_card hsub
  let K : ℕ := roots.card - 1
  have hcard : roots.card = K + 1 := by omega
  have hz : 0 < K + 1 := by omega
  let emb := roots.orderEmbOfFin hcard
  let s : Fin (K + 1) → ℝ := emb
  have hroots_Icc : ∀ x ∈ roots, 0 ≤ x ∧ x ≤ 1 := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact ⟨le_rfl, zero_le_one⟩
    · rcases Finset.mem_insert.mp hx1 with rfl | hxf
      · exact ⟨zero_le_one, le_rfl⟩
      · obtain ⟨_, ht0, ht1⟩ := Finset.mem_filter.mp hxf
        exact ⟨ht0.le, ht1.le⟩
  have hs0 : s 0 = 0 := by
    change emb ⟨0, hz⟩ = 0
    rw [Finset.orderEmbOfFin_zero hcard hz]
    exact le_antisymm (Finset.min'_le _ 0 h0_mem)
      (Finset.le_min' _ _ 0 fun x hx ↦ (hroots_Icc x hx).1)
  have hsK : s (Fin.last K) = 1 := by
    have hlast : Fin.last K = ⟨K + 1 - 1, Nat.sub_lt hz Nat.one_pos⟩ := rfl
    change emb (Fin.last K) = 1
    rw [hlast, Finset.orderEmbOfFin_last hcard hz]
    exact le_antisymm (Finset.max'_le _ _ 1 fun x hx ↦ (hroots_Icc x hx).2)
      (Finset.le_max' _ 1 h1_mem)
  have hs_strict : StrictMono s := emb.strictMono
  have hno_root : ∀ (k : Fin K) {x : ℝ}, x ∈ roots → ¬ (s k.castSucc < x ∧ x < s k.succ) := by
    intro k x hx ⟨h1, h2⟩
    have hx_range : x ∈ Set.range s := by
      change x ∈ Set.range emb
      rw [Finset.range_orderEmbOfFin]; exact hx
    rcases hx_range with ⟨q, rfl⟩
    have hq1 : k.castSucc < q := hs_strict.lt_iff_lt.mp h1
    have hq2 : q < k.succ := hs_strict.lt_iff_lt.mp h2
    change k.val < q.val at hq1
    change q.val < k.val + 1 at hq2
    omega
  refine ⟨K, s, hs0, hsK, hs_strict, fun k ↦ ?_⟩
  have hk_lt : s k.castSucc < s k.succ := hs_strict Fin.castSucc_lt_succ
  have hk_ge0 : 0 ≤ s k.castSucc := hs0 ▸ hs_strict.monotone (Fin.zero_le _)
  have hk_le1 : s k.succ ≤ 1 := hsK ▸ hs_strict.monotone (Fin.le_last _)
  let tm : ℝ := (s k.castSucc + s k.succ) / 2
  have htm_gt : s k.castSucc < tm := by dsimp only [tm]; linarith
  have htm_lt : tm < s k.succ := by dsimp only [tm]; linarith
  let σ := Tuple.sort (H tm)
  have hσ_tm : Monotone (H tm ∘ σ) := Tuple.monotone_sort (H tm)
  have hmono_on : ∀ t : ℝ, s k.castSucc ≤ t → t ≤ s k.succ → Monotone (H t ∘ σ) := by
    intro t ht1 ht2 a b hab
    dsimp only [Function.comp_apply]
    let i := σ a
    let j := σ b
    have htm_ij : H tm i ≤ H tm j := hσ_tm hab
    let d₀ : ℝ := v i - v j
    let slope : ℝ := (v i - v j) - (w i - w j)
    have hdiff : ∀ τ : ℝ, H τ i - H τ j = d₀ - τ * slope := fun τ ↦ by
      dsimp only [H, d₀, slope]; ring
    suffices H t i - H t j ≤ 0 by linarith
    rw [hdiff t]
    have htm_diff : d₀ - tm * slope ≤ 0 := by linarith [hdiff tm]
    by_cases hslope : slope = 0
    · simpa [hslope] using htm_diff
    · let r₀ : ℝ := d₀ / slope
      have hd₀_eq : d₀ = r₀ * slope := (div_mul_cancel₀ d₀ hslope).symm
      have hr₀_mem_of_Ioo : 0 < r₀ → r₀ < 1 → r₀ ∈ roots := fun hr0 hr1 ↦
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩,
            hr0, hr1⟩))
      have hr₀_ne_tm : r₀ ≠ tm := fun heq ↦
        hno_root k (hr₀_mem_of_Ioo (by linarith) (by linarith)) ⟨heq ▸ htm_gt, heq ▸ htm_lt⟩
      by_contra hpos
      push Not at hpos
      rw [hd₀_eq] at htm_diff hpos
      have hbetween : s k.castSucc < r₀ ∧ r₀ < s k.succ := by
        rcases lt_or_gt_of_ne hslope with hsl_neg | hsl_pos
        · have h1 : tm < r₀ := by
            rcases lt_or_gt_of_ne hr₀_ne_tm with hlt | hgt
            · exfalso; nlinarith
            · exact hgt
          have h2 : r₀ < t := by nlinarith
          exact ⟨by linarith, by linarith⟩
        · have h1 : r₀ < tm := by
            rcases lt_or_gt_of_ne hr₀_ne_tm with hlt | hgt
            · exact hlt
            · exfalso; nlinarith
          have h2 : t < r₀ := by nlinarith
          exact ⟨by linarith, by linarith⟩
      exact hno_root k (hr₀_mem_of_Ioo (by linarith) (by linarith)) hbetween
  exact ⟨σ, hmono_on (s k.castSucc) le_rfl hk_lt.le, hmono_on (s k.succ) hk_lt.le le_rfl⟩

/-- Discrete $\ell_\infty$ bottleneck stability of `gridDiagram`: if $|v(i) - w(i)| \le \delta$
for all $i \in \mathrm{Fin}(m + 1)$ with $\delta \ge 0$, then `gridDiagram v` and `gridDiagram w`
are $\delta$-bottleneck matched. -/
theorem isBottleneckMatched_gridDiagram {m : ℕ} {v w : Fin (m + 1) → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hvw : ∀ i : Fin (m + 1), |v i - w i| ≤ δ) :
    IsBottleneckMatched (gridDiagram v) (gridDiagram w) δ := by
  obtain ⟨K, s, hs0, hsK, hs_strict, hstep⟩ := exists_homotopy_step_common_sort v w
  let H : ℝ → Fin (m + 1) → ℝ := fun t i ↦ (1 - t) * v i + t * w i
  have hind : ∀ q : ℕ, (hq : q ≤ K) →
      IsBottleneckMatched (gridDiagram (H (s 0)))
        (gridDiagram (H (s ⟨q, Nat.lt_succ_of_le hq⟩)))
        ((s ⟨q, Nat.lt_succ_of_le hq⟩ - s 0) * δ) := by
    intro q
    induction q with
    | zero =>
      intro _
      have heq0 : (⟨0, Nat.succ_pos K⟩ : Fin (K + 1)) = 0 := rfl
      rw [heq0, sub_self, zero_mul]
      exact IsBottleneckMatched.refl _
    | succ q ih =>
      intro hq
      let k : Fin K := ⟨q, Nat.lt_of_succ_le hq⟩
      obtain ⟨σ, hσ1, hσ2⟩ := hstep k
      have hk_le : s k.castSucc ≤ s k.succ := hs_strict.monotone (Fin.castSucc_le_succ k)
      have hδ_step : 0 ≤ (s k.succ - s k.castSucc) * δ :=
        mul_nonneg (sub_nonneg.mpr hk_le) hδ
      have hdiff_step : ∀ i : Fin (m + 1),
          |H (s k.castSucc) i - H (s k.succ) i| ≤ (s k.succ - s k.castSucc) * δ := fun i ↦ by
        have hid : H (s k.castSucc) i - H (s k.succ) i =
            (s k.succ - s k.castSucc) * (v i - w i) := by
          dsimp only [H]; ring
        rw [hid, abs_mul, abs_of_nonneg (sub_nonneg.mpr hk_le)]
        exact mul_le_mul_of_nonneg_left (hvw i) (sub_nonneg.mpr hk_le)
      have hm_step : IsBottleneckMatched (gridDiagram (H (s k.castSucc)))
          (gridDiagram (H (s k.succ))) ((s k.succ - s k.castSucc) * δ) := by
        rw [← gridDiagramWithPerm_eq_of_monotone hσ1, ← gridDiagramWithPerm_eq_of_monotone hσ2,
          gridDiagramWithPerm_eq_diagramOfPairs, gridDiagramWithPerm_eq_diagramOfPairs]
        exact isBottleneckMatched_diagramOfPairs (gridIndexPairs m σ) hδ_step hdiff_step
      have hm_prev := ih (Nat.le_of_succ_le hq)
      have hcast : (⟨q, Nat.lt_succ_of_le (Nat.le_of_succ_le hq)⟩ : Fin (K + 1)) = k.castSucc := rfl
      have hsucc : (⟨q + 1, Nat.lt_succ_of_le hq⟩ : Fin (K + 1)) = k.succ := rfl
      rw [hcast] at hm_prev
      rw [hsucc]
      have hsum : (s k.castSucc - s 0) * δ + (s k.succ - s k.castSucc) * δ =
          (s k.succ - s 0) * δ := by ring
      exact hsum ▸ hm_prev.trans hm_step
  have htop := hind K le_rfl
  have hlast : (⟨K, Nat.lt_succ_of_le le_rfl⟩ : Fin (K + 1)) = Fin.last K := rfl
  rw [hlast, hs0, hsK, sub_zero, one_mul] at htop
  have hH0 : H 0 = v := funext fun i ↦ by dsimp only [H]; ring
  have hH1 : H 1 = w := funext fun i ↦ by dsimp only [H]; ring
  rwa [hH0, hH1] at htop

/-! ### Invariance under monotone grid refinement -/

private lemma exists_seg_of_pos {n m : ℕ} {φ : Fin (n + 1) → Fin (m + 1)}
    (hφ0 : φ 0 = 0) (hφ_last : φ (Fin.last n) = Fin.last m)
    {i : Fin (m + 1)} (hi : 0 < i.val) :
    ∃ a : Fin n, φ a.castSucc < i ∧ i ≤ φ a.succ := by
  classical
  let B : Finset (Fin (n + 1)) := Finset.univ.filter fun b ↦ i ≤ φ b
  have hlast_mem : Fin.last n ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_last.symm ▸ Fin.le_last i⟩
  let b := B.min' ⟨Fin.last n, hlast_mem⟩
  have hb_le : i ≤ φ b := (Finset.mem_filter.mp (Finset.min'_mem B ⟨Fin.last n, hlast_mem⟩)).2
  have hb_pos : 0 < b.val := by
    by_contra h0
    have hb0 : b = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
    have : i.val ≤ 0 := by simpa [hb0, hφ0] using hb_le
    omega
  have := b.isLt
  let a : Fin n := ⟨b.val - 1, by omega⟩
  have ha_succ : a.succ = b := Fin.ext (by dsimp only [a, Fin.val_succ]; omega)
  refine ⟨a, ?_, ha_succ ▸ hb_le⟩
  by_contra hge
  push Not at hge
  have hmem : a.castSucc ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
  have hmin : b ≤ a.castSucc := Finset.min'_le B _ hmem
  change b.val ≤ b.val - 1 at hmin
  omega

private lemma seg_unique_of_monotone {n m : ℕ} {φ : Fin (n + 1) → Fin (m + 1)}
    (hφ_mono : Monotone φ) {i : Fin (m + 1)} {a₁ a₂ : Fin n}
    (h1 : φ a₁.castSucc < i ∧ i ≤ φ a₁.succ) (h2 : φ a₂.castSucc < i ∧ i ≤ φ a₂.succ) :
    a₁ = a₂ := by
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · have hsucc_le : a₁.succ ≤ a₂.castSucc :=
      fin_le_of_val' (by change a₁.val + 1 ≤ a₂.val; exact hlt)
    exact absurd (h1.2.trans_lt ((hφ_mono hsucc_le).trans_lt h2.1)) (lt_irrefl i)
  · rfl
  · have hsucc_le : a₂.succ ≤ a₁.castSucc :=
      fin_le_of_val' (by change a₂.val + 1 ≤ a₁.val; exact hgt)
    exact absurd (h2.2.trans_lt ((hφ_mono hsucc_le).trans_lt h1.1)) (lt_irrefl i)

/-- Invariance of `gridDiagram` under monotone grid refinement: if $\varphi : \mathrm{Fin}(n + 1)
\to \mathrm{Fin}(m + 1)$ is monotone with $\varphi(0) = 0$ and $\varphi(n) = m$, $w(\varphi(a)) =
v(a)$ for all $a$, and $w$ is monotone (either non-decreasing or non-increasing) on each refined
block $[\varphi(a), \varphi(a + 1)]$, then `gridDiagram w = gridDiagram v`. -/
theorem gridDiagram_refine_eq {n m : ℕ} {v : Fin (n + 1) → ℝ} {w : Fin (m + 1) → ℝ}
    {φ : Fin (n + 1) → Fin (m + 1)} (hφ0 : φ 0 = 0) (hφ_last : φ (Fin.last n) = Fin.last m)
    (hφ_mono : Monotone φ) (hwφ : ∀ a : Fin (n + 1), w (φ a) = v a)
    (hw_seg : ∀ a : Fin n,
      (∀ i j : Fin (m + 1), φ a.castSucc ≤ i → i ≤ j → j ≤ φ a.succ → w i ≤ w j) ∨
        (∀ i j : Fin (m + 1), φ a.castSucc ≤ i → i ≤ j → j ≤ φ a.succ → w j ≤ w i)) :
    gridDiagram w = gridDiagram v := by
  classical
  have hseg_bound : ∀ (a : Fin n) {k : Fin (m + 1)} {t : ℝ},
      φ a.castSucc ≤ k → k ≤ φ a.succ → v a.castSucc ≤ t → v a.succ ≤ t → w k ≤ t := by
    intro a k t hk1 hk2 hv1 hv2
    rcases hw_seg a with hinc | hdec
    · exact (hinc k (φ a.succ) hk1 hk2 le_rfl).trans (by rwa [hwφ])
    · exact (hdec (φ a.castSucc) k le_rfl hk1 hk2).trans (by rwa [hwφ])
  have hbridge : ∀ {c d : Fin (n + 1)} {t : ℝ}, c ≤ d →
      (∀ b : Fin (n + 1), c ≤ b → b ≤ d → v b ≤ t) →
      ∀ k : Fin (m + 1), φ c ≤ k → k ≤ φ d → w k ≤ t := by
    intro c d t hcd hvb k hk1 hk2
    rcases lt_or_eq_of_le hk1 with hlt | heq
    · have hk_pos : 0 < k.val := lt_of_le_of_lt (Nat.zero_le _) hlt
      obtain ⟨a, ha1, ha2⟩ := exists_seg_of_pos hφ0 hφ_last hk_pos
      have hca : c ≤ a.castSucc := by
        by_contra hgt; push Not at hgt
        have hle : a.succ ≤ c := fin_le_of_val' (by change a.val + 1 ≤ c.val; exact hgt)
        exact not_lt_of_ge (ha2.trans (hφ_mono hle)) hlt
      have had : a.succ ≤ d := by
        by_contra hgt; push Not at hgt
        have hgt_val : d.val < a.val + 1 := hgt
        have hle : d ≤ a.castSucc := fin_le_of_val' (Nat.le_of_lt_succ hgt_val)
        exact not_lt_of_ge (hk2.trans (hφ_mono hle)) ha1
      exact hseg_bound a ha1.le ha2 (hvb a.castSucc hca (had.trans' (Fin.castSucc_le_succ a)))
        (hvb a.succ (hca.trans (Fin.castSucc_le_succ a)) had)
    · rw [← heq, hwφ]; exact hvb c le_rfl hcd
  have hsup : Finset.univ.sup' Finset.univ_nonempty w =
      Finset.univ.sup' Finset.univ_nonempty v :=
    le_antisymm
      (Finset.sup'_le _ _ fun k _ ↦ hbridge (Fin.zero_le (Fin.last n))
        (fun b _ _ ↦ Finset.le_sup' v (Finset.mem_univ b)) k
        (hφ0.symm ▸ Fin.zero_le k) (hφ_last.symm ▸ Fin.le_last k))
      (Finset.sup'_le _ _ fun a _ ↦ hwφ a ▸ Finset.le_sup' w (Finset.mem_univ (φ a)))
  apply eq_of_rectCount_eq
  intro r s hrs
  rw [rectCount_gridDiagram w hrs, rectCount_gridDiagram v hrs, gridRectCount_eq, gridRectCount_eq,
    hsup]
  split_ifs with hs
  · simp only [isLeftEndMeeting_iff]
    have hfind_d : ∀ {c : Fin (n + 1)} {l j : Fin (m + 1)},
        l ≤ φ c → φ c < j → (∀ k : Fin (m + 1), l ≤ k → k ≤ j → w k ≤ s) → w j ≤ r →
        ∃ d : Fin (n + 1), c ≤ d ∧ (∀ b : Fin (n + 1), c ≤ b → b ≤ d → v b ≤ s) ∧ v d ≤ r := by
      intro c l j hlφ hφj hws hwjr
      have hj_pos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hφj
      obtain ⟨aj, haj1, haj2⟩ := exists_seg_of_pos hφ0 hφ_last hj_pos
      have hc_aj : c ≤ aj.castSucc := by
        by_contra hgt; push Not at hgt
        have hle : aj.succ ≤ c := fin_le_of_val' (by change aj.val + 1 ≤ c.val; exact hgt)
        exact not_lt_of_ge (haj2.trans (hφ_mono hle)) hφj
      rcases hw_seg aj with hinc | hdec
      · refine ⟨aj.castSucc, hc_aj, fun b hb1 hb2 ↦ ?_, ?_⟩
        · rw [← hwφ b]
          exact hws (φ b) (hlφ.trans (hφ_mono hb1)) ((hφ_mono hb2).trans haj1.le)
        · rw [← hwφ aj.castSucc]
          exact (hinc (φ aj.castSucc) j le_rfl haj1.le haj2).trans hwjr
      · refine ⟨aj.succ, hc_aj.trans (Fin.castSucc_le_succ aj), fun b hb1 hb2 ↦ ?_, ?_⟩
        · rcases lt_or_eq_of_le hb2 with hblt | rfl
          · have hb_cs : b ≤ aj.castSucc := fin_le_of_val' (by
              have : b.val < aj.val + 1 := hblt; exact Nat.le_of_lt_succ this)
            rw [← hwφ b]
            exact hws (φ b) (hlφ.trans (hφ_mono hb1)) ((hφ_mono hb_cs).trans haj1.le)
          · rw [← hwφ aj.succ]
            exact ((hdec j (φ aj.succ) haj1.le haj2 le_rfl).trans hwjr).trans hrs.le
        · rw [← hwφ aj.succ]
          exact (hdec j (φ aj.succ) haj1.le haj2 le_rfl).trans hwjr
    let stepMin (a : Fin n) (hva : v a.succ ≤ s) : Fin (m + 1) :=
      let F := Finset.univ.filter fun q : Fin (m + 1) ↦
        φ a.castSucc ≤ q ∧ q ≤ φ a.succ ∧ w q ≤ s
      F.min' ⟨φ a.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hφ_mono (Fin.castSucc_le_succ a), le_rfl, by rwa [hwφ]⟩⟩
    have hstepMin_spec : ∀ (a : Fin n) (hva : v a.succ ≤ s) (hv_prev : s < v a.castSucc),
        φ a.castSucc < stepMin a hva ∧ stepMin a hva ≤ φ a.succ ∧
          (∀ hl : 0 < (stepMin a hva).val, s < w ⟨(stepMin a hva).val - 1, by omega⟩) ∧
          (∀ k : Fin (m + 1), stepMin a hva ≤ k → k ≤ φ a.succ → w k ≤ s) := by
      intro a hva hv_prev
      let F := Finset.univ.filter fun q : Fin (m + 1) ↦
        φ a.castSucc ≤ q ∧ q ≤ φ a.succ ∧ w q ≤ s
      have hne : F.Nonempty := ⟨φ a.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hφ_mono (Fin.castSucc_le_succ a), le_rfl, by rwa [hwφ]⟩⟩
      obtain ⟨h1, h2, hws_min⟩ := (Finset.mem_filter.mp (Finset.min'_mem F hne)).2
      change φ a.castSucc ≤ stepMin a hva at h1
      change stepMin a hva ≤ φ a.succ at h2
      change w (stepMin a hva) ≤ s at hws_min
      have hlt1 : φ a.castSucc < stepMin a hva := lt_of_le_of_ne h1 fun heq ↦ by
        rw [← heq, hwφ] at hws_min
        exact not_lt_of_ge hws_min hv_prev
      have hdec : ∀ i j : Fin (m + 1),
          φ a.castSucc ≤ i → i ≤ j → j ≤ φ a.succ → w j ≤ w i := by
        rcases hw_seg a with hinc | hdec
        · exfalso
          have := hinc (φ a.castSucc) (φ a.succ) le_rfl (hφ_mono (Fin.castSucc_le_succ a)) le_rfl
          rw [hwφ, hwφ] at this
          linarith
        · exact hdec
      refine ⟨hlt1, h2, fun hl ↦ ?_, fun k hk1 hk2 ↦ (hdec _ k h1 hk1 hk2).trans hws_min⟩
      by_contra hle; push Not at hle
      have hlt1_val : (φ a.castSucc).val < (stepMin a hva).val := hlt1
      have h2_val : (stepMin a hva).val ≤ (φ a.succ).val := h2
      have hmem_prev : (⟨(stepMin a hva).val - 1, by omega⟩ : Fin (m + 1)) ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fin_le_of_val' (by dsimp only; omega),
          fin_le_of_val' (by dsimp only; omega), hle⟩
      have hmin_le := Finset.min'_le F _ hmem_prev
      change (stepMin a hva).val ≤ (stepMin a hva).val - 1 at hmin_le
      omega
    have hdec_of_drop : ∀ (a : Fin n) {l : Fin (m + 1)} (hl_pos : 0 < l.val),
        φ a.castSucc < l → l ≤ φ a.succ → w l ≤ s → s < w ⟨l.val - 1, by omega⟩ →
        ∀ p q : Fin (m + 1), φ a.castSucc ≤ p → p ≤ q → q ≤ φ a.succ → w q ≤ w p := by
      intro a l _ hal1 hal2 hwl hwprev
      have hal1_val : (φ a.castSucc).val < l.val := hal1
      rcases hw_seg a with hinc | hdec
      · exfalso
        have := hinc ⟨l.val - 1, by omega⟩ l (fin_le_of_val' (by dsimp only; omega))
          (fin_le_of_val' (by dsimp only; omega)) hal2
        linarith
      · exact hdec
    refine (Nat.card_congr ?_).symm
    refine
      { toFun := fun ⟨c, hc⟩ ↦
          if hc0 : c.val = 0 then
            ⟨0, ⟨fun h ↦ absurd h (Nat.not_lt_zero _), by
              obtain ⟨_, d, hcd, hvs, hvr⟩ := hc
              have hc_eq0 : c = 0 := Fin.ext hc0
              subst hc_eq0
              exact ⟨φ d, Fin.zero_le _, fun k _ hk2 ↦
                hbridge hcd hvs k (hφ0.symm ▸ Fin.zero_le k) hk2, by rwa [hwφ]⟩⟩⟩
          else
            let a : Fin n := ⟨c.val - 1, by have := c.isLt; omega⟩
            have ha_succ : a.succ = c := Fin.ext (by dsimp only [a, Fin.val_succ]; omega)
            have hva : v a.succ ≤ s := by
              obtain ⟨_, d, hcd, hvs, _⟩ := hc
              exact ha_succ.symm ▸ hvs c le_rfl hcd
            have hv_prev : s < v a.castSucc := hc.1 (Nat.pos_of_ne_zero hc0)
            let l := stepMin a hva
            have hspec := hstepMin_spec a hva hv_prev
            ⟨l, ⟨hspec.2.2.1, by
              obtain ⟨_, d, hcd, hvs, hvr⟩ := hc
              have hld : l ≤ φ d := hspec.2.1.trans (ha_succ ▸ hφ_mono hcd)
              refine ⟨φ d, hld, fun k hk1 hk2 ↦ ?_, by rwa [hwφ]⟩
              rcases le_total k (φ a.succ) with hk_le | hk_ge
              · exact hspec.2.2.2 k hk1 hk_le
              · exact hbridge hcd hvs k (ha_succ ▸ hk_ge) hk2⟩⟩
        invFun := fun ⟨l, hl⟩ ↦
          if hl0 : l.val = 0 then
            ⟨0, ⟨fun h ↦ absurd h (Nat.not_lt_zero _), by
              obtain ⟨_, j, hlj, hws, hwjr⟩ := hl
              have hl_eq0 : l = 0 := Fin.ext hl0
              subst hl_eq0
              rcases eq_or_lt_of_le (Fin.zero_le j) with rfl | hj_pos
              · exact ⟨0, le_rfl, fun b _ hb2 ↦ by
                  have hb0 : b = 0 := le_antisymm hb2 (Fin.zero_le b)
                  subst hb0; rw [← hwφ 0, hφ0]; exact hwjr.trans hrs.le, by rwa [← hwφ 0, hφ0]⟩
              · exact hfind_d (hφ0.symm ▸ le_rfl) (hφ0.symm ▸ hj_pos) hws hwjr⟩⟩
          else
            let al : Fin n :=
              Classical.choose (exists_seg_of_pos hφ0 hφ_last (Nat.pos_of_ne_zero hl0))
            have hal : φ al.castSucc < l ∧ l ≤ φ al.succ :=
              Classical.choose_spec (exists_seg_of_pos hφ0 hφ_last (Nat.pos_of_ne_zero hl0))
            ⟨al.succ, ⟨fun _ ↦ by
              obtain ⟨hl_prev, j, hlj, hws, _⟩ := hl
              have hl_pos := Nat.pos_of_ne_zero hl0
              have hdec := hdec_of_drop al hl_pos hal.1 hal.2 (hws l le_rfl hlj) (hl_prev hl_pos)
              have hal1_val : (φ al.castSucc).val < l.val := hal.1
              have hal2_val : l.val ≤ (φ al.succ).val := hal.2
              have hge := hdec (φ al.castSucc) ⟨l.val - 1, by omega⟩ le_rfl
                (fin_le_of_val' (by dsimp only; omega)) (fin_le_of_val' (by dsimp only; omega))
              change s < v ⟨al.val, by omega⟩
              have hcs : (⟨al.val, by omega⟩ : Fin (n + 1)) = al.castSucc := rfl
              rw [hcs, ← hwφ al.castSucc]
              exact (hl_prev hl_pos).trans_le hge, by
              obtain ⟨hl_prev, j, hlj, hws, hwjr⟩ := hl
              have hl_pos := Nat.pos_of_ne_zero hl0
              have hdec := hdec_of_drop al hl_pos hal.1 hal.2 (hws l le_rfl hlj) (hl_prev hl_pos)
              rcases le_or_gt j (φ al.succ) with hj_le | hj_gt
              · have hv_succ_r : v al.succ ≤ r := by
                  rw [← hwφ al.succ]
                  exact (hdec j (φ al.succ) (hal.1.le.trans hlj) hj_le le_rfl).trans hwjr
                exact ⟨al.succ, le_rfl, fun b hb1 hb2 ↦ by
                  have : b = al.succ := le_antisymm hb2 hb1
                  subst b; exact hv_succ_r.trans hrs.le, hv_succ_r⟩
              · exact hfind_d hal.2 hj_gt hws hwjr⟩⟩
        left_inv := fun ⟨c, hc⟩ ↦ by
          by_cases hc0 : c.val = 0
          · simp only [hc0, ↓reduceDIte]
            exact Subtype.ext (Fin.ext hc0.symm)
          · let a : Fin n := ⟨c.val - 1, by have := c.isLt; omega⟩
            have ha_succ : a.succ = c := Fin.ext (by dsimp only [a, Fin.val_succ]; omega)
            have hva : v a.succ ≤ s := by
              obtain ⟨_, d, hcd, hvs, _⟩ := hc
              exact ha_succ.symm ▸ hvs c le_rfl hcd
            have hv_prev : s < v a.castSucc := hc.1 (Nat.pos_of_ne_zero hc0)
            have hspec := hstepMin_spec a hva hv_prev
            have hl_pos : 0 < (stepMin a hva).val := lt_of_le_of_lt (Nat.zero_le _) hspec.1
            have hl_ne0 : (stepMin a hva).val ≠ 0 := Nat.ne_of_gt hl_pos
            simp only [hc0, ↓reduceDIte]
            rw [dite_eq_right hl_ne0]
            apply Subtype.ext
            have hal_spec := Classical.choose_spec (exists_seg_of_pos hφ0 hφ_last hl_pos)
            have hal_eq : Classical.choose (exists_seg_of_pos hφ0 hφ_last hl_pos) = a :=
              seg_unique_of_monotone hφ_mono hal_spec ⟨hspec.1, hspec.2.1⟩
            exact (congrArg Fin.succ hal_eq).trans ha_succ
        right_inv := fun ⟨l, hl⟩ ↦ by
          by_cases hl0 : l.val = 0
          · simp only [hl0, ↓reduceDIte]
            exact Subtype.ext (Fin.ext hl0.symm)
          · let al : Fin n :=
              Classical.choose (exists_seg_of_pos hφ0 hφ_last (Nat.pos_of_ne_zero hl0))
            have hal : φ al.castSucc < l ∧ l ≤ φ al.succ :=
              Classical.choose_spec (exists_seg_of_pos hφ0 hφ_last (Nat.pos_of_ne_zero hl0))
            have hsucc_ne0 : (al.succ).val ≠ 0 := Nat.succ_ne_zero _
            simp only [hl0, ↓reduceDIte]
            rw [dite_eq_right hsucc_ne0]
            apply Subtype.ext
            obtain ⟨hl_prev, j, hlj, hws, _⟩ := hl
            have hl_pos := Nat.pos_of_ne_zero hl0
            have hwl : w l ≤ s := hws l le_rfl hlj
            have hwprev : s < w ⟨l.val - 1, by omega⟩ := hl_prev hl_pos
            have hal2_val : l.val ≤ (φ al.succ).val := hal.2
            have hdec := hdec_of_drop al hl_pos hal.1 hal.2 hwl hwprev
            have hva : v al.succ ≤ s := by
              rw [← hwφ al.succ]
              exact (hdec l (φ al.succ) hal.1.le hal.2 le_rfl).trans hwl
            change stepMin al hva = l
            let F := Finset.univ.filter fun q : Fin (m + 1) ↦
              φ al.castSucc ≤ q ∧ q ≤ φ al.succ ∧ w q ≤ s
            have hne : F.Nonempty := ⟨φ al.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hφ_mono (Fin.castSucc_le_succ al), le_rfl, by rwa [hwφ]⟩⟩
            have hlF : l ∈ F :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal.1.le, hal.2, hwl⟩
            refine le_antisymm (Finset.min'_le F l hlF) (Finset.le_min' F hne l fun q hq ↦ ?_)
            obtain ⟨hq1, _, hqw⟩ := (Finset.mem_filter.mp hq).2
            by_contra hlt; push Not at hlt
            have hq_val : q.val < l.val := hlt
            have hge := hdec q ⟨l.val - 1, by omega⟩ hq1 (fin_le_of_val' (by dsimp only; omega))
              (fin_le_of_val' (by dsimp only; omega))
            linarith }
  · rfl

/-! ### Exact realization of finite-support persistence diagrams via alternating grids -/

/-- Rectangle count of the discrete persistence diagram of an alternating sawtooth sequence
$v = (d_0, b_0, d_1, b_1, \dots, d_K, b_K, d_0)$ with $b_k < d_k \le d_0$ and $b_0 \le b_1 \le
\dots \le b_K$ equals the number of indices $k$ with $b_k \le r$ and $s < d_k$. -/
theorem rectCount_gridDiagram_alternating {K : ℕ} {pts : Fin (K + 1) → ℝ × ℝ}
    {v : Fin (2 * (K + 1) + 1) → ℝ}
    (h_lt : ∀ k : Fin (K + 1), (pts k).1 < (pts k).2)
    (h_mono : Monotone fun k : Fin (K + 1) ↦ (pts k).1)
    (h_max : ∀ k : Fin (K + 1), (pts k).2 ≤ (pts 0).2)
    (hv_even : ∀ k : Fin (K + 1), v ⟨2 * k.val, by omega⟩ = (pts k).2)
    (hv_odd : ∀ k : Fin (K + 1), v ⟨2 * k.val + 1, by omega⟩ = (pts k).1)
    (hv_last : v ⟨2 * (K + 1), by omega⟩ = (pts 0).2)
    {r s : ℝ} (hrs : r < s) :
    (gridDiagram v).rectCount r s =
      Nat.card {k : Fin (K + 1) // (pts k).1 ≤ r ∧ s < (pts k).2} := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty v = (pts 0).2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (hv_even 0 ▸ Finset.le_sup' v (Finset.mem_univ ⟨0, by omega⟩))
    have hi2 := i.isLt
    by_cases htop : i.val = 2 * (K + 1)
    · rw [show i = ⟨2 * (K + 1), by omega⟩ from Fin.ext htop, hv_last]
    · let k : Fin (K + 1) := ⟨i.val / 2, by omega⟩
      rcases Nat.mod_two_eq_zero_or_one i.val with hmod0 | hmod1
      · rw [show i = ⟨2 * k.val, by omega⟩ from Fin.ext (by dsimp only [k]; omega), hv_even]
        exact h_max k
      · rw [show i = ⟨2 * k.val + 1, by omega⟩ from Fin.ext (by dsimp only [k]; omega), hv_odd]
        exact (h_lt k).le.trans (h_max k)
  have hsuffix_ge : ∀ (k : Fin (K + 1)) (i : Fin (2 * (K + 1) + 1)),
      2 * k.val + 1 ≤ i.val → (pts k).1 ≤ v i := by
    intro k i hki
    have hi2 := i.isLt
    by_cases htop : i.val = 2 * (K + 1)
    · rw [show i = ⟨2 * (K + 1), by omega⟩ from Fin.ext htop, hv_last]
      exact (h_lt k).le.trans (h_max k)
    · let q : Fin (K + 1) := ⟨i.val / 2, by omega⟩
      have hkq : k ≤ q := fin_le_of_val' (by dsimp only [q]; omega)
      rcases Nat.mod_two_eq_zero_or_one i.val with hmod0 | hmod1
      · rw [show i = ⟨2 * q.val, by omega⟩ from Fin.ext (by dsimp only [q]; omega), hv_even]
        exact (h_mono hkq).trans (h_lt q).le
      · rw [show i = ⟨2 * q.val + 1, by omega⟩ from Fin.ext (by dsimp only [q]; omega), hv_odd]
        exact h_mono hkq
  rw [rectCount_gridDiagram v hrs, gridRectCount_eq, hsup]
  split_ifs with hs
  · simp only [isLeftEndMeeting_iff]
    have hodd_of_left : ∀ {l : Fin (2 * (K + 1) + 1)},
        (∀ hl : 0 < l.val, s < v ⟨l.val - 1, by omega⟩) → v l ≤ s → l.val ≠ 2 * (K + 1) →
        l.val % 2 = 1 := by
      intro l hl_prev hvl hnot_top
      have hl2 := l.isLt
      let k : Fin (K + 1) := ⟨l.val / 2, by omega⟩
      have hk_val : k.val = l.val / 2 := rfl
      rcases Nat.mod_two_eq_zero_or_one l.val with hmod0 | hmod1
      · exfalso
        have hl_even : l = ⟨2 * k.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hvk : (pts k).2 ≤ s := hv_even k ▸ hl_even ▸ hvl
        by_cases hk0 : k.val = 0
        · have hk_eq0 : k = 0 := Fin.ext hk0
          linarith [hk_eq0 ▸ hvk]
        · let k' : Fin (K + 1) := ⟨k.val - 1, by omega⟩
          have hk'_val : k'.val = k.val - 1 := rfl
          have hprev_eq : (⟨l.val - 1, by omega⟩ : Fin (2 * (K + 1) + 1)) =
              ⟨2 * k'.val + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hgt := hl_prev (by omega)
          rw [hprev_eq, hv_odd] at hgt
          have hmono_k : (pts k').1 ≤ (pts k).1 := h_mono (fin_le_of_val' (by omega))
          linarith [h_lt k]
      · exact hmod1
    refine Nat.card_congr
      { toFun := fun ⟨l, hl⟩ ↦ by
          have hl2 := l.isLt
          have hvl : v l ≤ s := by
            obtain ⟨_, j, hlj, hvs, _⟩ := hl; exact hvs l le_rfl hlj
          have hnot_top : l.val ≠ 2 * (K + 1) := fun htop ↦ by
            have hl_eq : l = ⟨2 * (K + 1), by omega⟩ := Fin.ext htop
            rw [hl_eq, hv_last] at hvl
            exact not_lt_of_ge hvl hs
          exact ⟨⟨l.val / 2, by omega⟩, by
            obtain ⟨hl_prev, j, hlj, _, hvjr⟩ := hl
            let k : Fin (K + 1) := ⟨l.val / 2, by omega⟩
            have hk_val : k.val = l.val / 2 := rfl
            have hodd : l.val % 2 = 1 := hodd_of_left hl_prev hvl hnot_top
            have hprev_eq : (⟨l.val - 1, by omega⟩ : Fin (2 * (K + 1) + 1)) =
                ⟨2 * k.val, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hsk : s < (pts k).2 := by
              have hgt := hl_prev (by omega)
              rwa [hprev_eq, hv_even] at hgt
            have hlj_val : 2 * k.val + 1 ≤ j.val := by
              have : l.val ≤ j.val := hlj; omega
            exact ⟨(hsuffix_ge k j hlj_val).trans hvjr, hsk⟩⟩
        invFun := fun ⟨k, hk_r, hk_s⟩ ↦
          ⟨⟨2 * k.val + 1, by omega⟩, ⟨fun _ ↦ by
            have hprev_eq : (⟨(2 * k.val + 1) - 1, by omega⟩ : Fin (2 * (K + 1) + 1)) =
                ⟨2 * k.val, by omega⟩ := Fin.ext (by dsimp only; omega)
            rwa [hprev_eq, hv_even],
            ⟨⟨2 * k.val + 1, by omega⟩, le_rfl, fun q hq1 hq2 ↦ by
              have hq_eq : q = ⟨2 * k.val + 1, by omega⟩ := le_antisymm hq2 hq1
              rw [hq_eq, hv_odd]; exact hk_r.trans hrs.le, by rwa [hv_odd]⟩⟩⟩
        left_inv := fun ⟨l, hl⟩ ↦ by
          obtain ⟨hl_prev, j, hlj, hvs, _⟩ := hl
          have hvl : v l ≤ s := hvs l le_rfl hlj
          have hl2 := l.isLt
          have hnot_top : l.val ≠ 2 * (K + 1) := fun htop ↦ by
            have hl_eq : l = ⟨2 * (K + 1), by omega⟩ := Fin.ext htop
            rw [hl_eq, hv_last] at hvl
            exact not_lt_of_ge hvl hs
          have hodd : l.val % 2 = 1 := hodd_of_left hl_prev hvl hnot_top
          exact Subtype.ext (Fin.ext (by dsimp only; omega))
        right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (Fin.ext (by dsimp only; omega)) }
  · symm
    have hempty : IsEmpty {k : Fin (K + 1) // (pts k).1 ≤ r ∧ s < (pts k).2} :=
      ⟨fun ⟨k, _, hks⟩ ↦ hs ((hks.trans_le (h_max k)))⟩
    exact @Nat.card_of_isEmpty _ hempty

/-- Exact realization of a persistence diagram $D$ via an alternating sawtooth grid sequence: if
`e : Fin (K + 1) ≃ D.Slot` enumerates the slots of $D$ with non-decreasing birth coordinates and
maximal death coordinate at index $0$, then the alternating sequence $v$ taking values
$d_k$ at $2k$, $b_k$ at $2k + 1$, and $d_0$ at $2K + 2$ satisfies `gridDiagram v = D`. -/
theorem gridDiagram_alternating_eq {K : ℕ} {D : LocallyFiniteDiagram} (e : Fin (K + 1) ≃ D.Slot)
    {v : Fin (2 * (K + 1) + 1) → ℝ}
    (h_mono : Monotone fun k : Fin (K + 1) ↦ (D.point (e k)).1)
    (h_max : ∀ k : Fin (K + 1), (D.point (e k)).2 ≤ (D.point (e 0)).2)
    (hv_even : ∀ k : Fin (K + 1), v ⟨2 * k.val, by omega⟩ = (D.point (e k)).2)
    (hv_odd : ∀ k : Fin (K + 1), v ⟨2 * k.val + 1, by omega⟩ = (D.point (e k)).1)
    (hv_last : v ⟨2 * (K + 1), by omega⟩ = (D.point (e 0)).2) :
    gridDiagram v = D := by
  classical
  apply eq_of_rectCount_eq
  intro r s hrs
  rw [rectCount_gridDiagram_alternating (fun k ↦ D.point_fst_lt_snd (e k)) h_mono h_max
    hv_even hv_odd hv_last hrs]
  let S : Finset (ℝ × ℝ) := Finset.univ.image fun k : Fin (K + 1) ↦ D.point (e k)
  have hsub : {p ∈ D.supp | p.1 ≤ r ∧ s < p.2} ⊆ (S : Set (ℝ × ℝ)) := fun p ⟨hp, _, _⟩ ↦ by
    let x : D.Slot := ⟨p, ⟨0, hp⟩⟩
    exact Finset.mem_image.mpr ⟨e.symm x, Finset.mem_univ _, by rw [e.apply_symm_apply]; rfl⟩
  rw [D.rectCount_eq_sum_of_subset hrs hsub]
  let S' : Finset (ℝ × ℝ) := S.filter fun p ↦ p.1 ≤ r ∧ s < p.2
  have hsum_filter : (∑ p ∈ S, if p.1 ≤ r ∧ s < p.2 then D.mult p else 0) =
      ∑ p ∈ S', Fintype.card {x : D.Slot // D.point x = p} := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [D.card_fiberSlot]
  rw [hsum_filter, ← Finset.sum_coe_sort S' (fun p ↦ Fintype.card {x : D.Slot // D.point x = p}),
    ← Fintype.card_sigma, Nat.card_eq_fintype_card]
  have sigma_ext : ∀ (u w : Σ q : S', {y : D.Slot // D.point y = q.val}),
      u.2.val = w.2.val → u = w := by
    rintro ⟨⟨q₁, hq₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨q₂, hq₂⟩, ⟨y₂, hy₂⟩⟩ (rfl : y₁ = y₂)
    have hq : q₁ = q₂ := hy₁.symm.trans hy₂
    subst hq
    rfl
  refine Fintype.card_congr
    { toFun := fun ⟨k, hk⟩ ↦
        ⟨⟨D.point (e k), Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk⟩⟩, ⟨e k, rfl⟩⟩
      invFun := fun ⟨⟨p, hp⟩, ⟨x, hx⟩⟩ ↦
        ⟨e.symm x, by
          rw [e.apply_symm_apply, hx]
          exact (Finset.mem_filter.mp hp).2⟩
      left_inv := fun ⟨k, _⟩ ↦ Subtype.ext (e.symm_apply_apply k)
      right_inv := fun ⟨⟨p, hp⟩, ⟨x, hx⟩⟩ ↦ sigma_ext _ _ (e.apply_symm_apply x) }

/-- Every finite-support persistence diagram $D$ containing a global extremum pair $(b_0, d_0) \in
\mathrm{supp}(D)$ (with $b_0 \le b$ and $d \le d_0$ for all $(b, d) \in \mathrm{supp}(D)$) is the
discrete sublevel persistence diagram of an explicit alternating grid sequence bounded in
$[b_0, d_0]$ with both endpoints equal to $d_0$. -/
theorem exists_gridDiagram_eq_of_finite_supp {D : LocallyFiniteDiagram} (hfin : D.supp.Finite)
    {b₀ d₀ : ℝ} (hp₀ : (b₀, d₀) ∈ D.supp)
    (hbnd : ∀ p ∈ D.supp, b₀ ≤ p.1 ∧ p.2 ≤ d₀) :
    ∃ (K : ℕ) (v : Fin (2 * (K + 1) + 1) → ℝ),
      v 0 = d₀ ∧ v (Fin.last (2 * (K + 1))) = d₀ ∧
        (∀ i, b₀ ≤ v i ∧ v i ≤ d₀) ∧ gridDiagram v = D := by
  classical
  have hslot_fin : Finite D.Slot := by
    let eSlot : D.Slot ≃ Σ p : hfin.toFinset, Fin (D.mult p.val) :=
      { toFun := fun ⟨p, k⟩ ↦ ⟨⟨p, hfin.mem_toFinset.mpr (Fin.pos k)⟩, k⟩
        invFun := fun ⟨⟨p, _⟩, k⟩ ↦ ⟨p, k⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    exact Finite.of_equiv _ eSlot.symm
  let _ : Fintype D.Slot := Fintype.ofFinite D.Slot
  let x₀ : D.Slot := ⟨(b₀, d₀), ⟨0, hp₀⟩⟩
  have hcard_pos : 0 < Fintype.card D.Slot := Fintype.card_pos_iff.mpr ⟨x₀⟩
  let K : ℕ := Fintype.card D.Slot - 1
  have hcard_eq : Fintype.card D.Slot = K + 1 := by omega
  let e₀ : Fin (K + 1) ≃ D.Slot := (Fintype.equivFinOfCardEq hcard_eq).symm
  let key : Fin (K + 1) → ℝ ×ₗ ℝ := fun k ↦ toLex ((D.point (e₀ k)).1, -(D.point (e₀ k)).2)
  let σ := Tuple.sort key
  let e : Fin (K + 1) ≃ D.Slot := σ.trans e₀
  have he0 : D.point (e 0) = (b₀, d₀) := by
    have hσ_apply : Tuple.sort key (σ.symm (e₀.symm x₀)) = e₀.symm x₀ :=
      σ.apply_symm_apply (e₀.symm x₀)
    have hk₀ : key (σ 0) ≤ key (e₀.symm x₀) := by
      simpa only [Function.comp_apply, hσ_apply] using
        Tuple.monotone_sort key (Fin.zero_le (σ.symm (e₀.symm x₀)))
    have hx₀_pt : D.point (e₀ (e₀.symm x₀)) = (b₀, d₀) := by
      rw [e₀.apply_symm_apply]; rfl
    dsimp only [key] at hk₀
    rw [hx₀_pt] at hk₀
    obtain ⟨hle1, hle2⟩ := Prod.Lex.toLex_le_toLex'.mp hk₀
    change (D.point (e 0)).1 ≤ b₀ at hle1
    change (D.point (e 0)).1 = b₀ → -(D.point (e 0)).2 ≤ -d₀ at hle2
    obtain ⟨hge1, hle_d⟩ := hbnd _ (D.point_mem_supp (e 0))
    have hb_eq : (D.point (e 0)).1 = b₀ := le_antisymm hle1 hge1
    have hd_eq : (D.point (e 0)).2 = d₀ := by linarith [hle2 hb_eq]
    exact Prod.ext hb_eq hd_eq
  have h_mono : Monotone fun k : Fin (K + 1) ↦ (D.point (e k)).1 := fun a b hab ↦
    (Prod.Lex.toLex_le_toLex'.mp (Tuple.monotone_sort key hab)).1
  have h_max : ∀ k : Fin (K + 1), (D.point (e k)).2 ≤ (D.point (e 0)).2 := fun k ↦ by
    rw [he0]; exact (hbnd _ (D.point_mem_supp (e k))).2
  let v : Fin (2 * (K + 1) + 1) → ℝ := fun i ↦
    if htop : i.val = 2 * (K + 1) then d₀
    else if i.val % 2 = 0 then (D.point (e ⟨i.val / 2, by have := i.isLt; omega⟩)).2
    else (D.point (e ⟨i.val / 2, by have := i.isLt; omega⟩)).1
  have hv_even : ∀ k : Fin (K + 1), v ⟨2 * k.val, by omega⟩ = (D.point (e k)).2 := fun k ↦ by
    have hk2 := k.isLt
    have h1 : 2 * k.val ≠ 2 * (K + 1) := by omega
    have h2 : (2 * k.val) % 2 = 0 := by omega
    dsimp only [v]
    rw [dite_eq_right h1, ite_eq_left h2]
    have hfin : (⟨2 * k.val / 2, by omega⟩ : Fin (K + 1)) = k := Fin.ext (by dsimp only; omega)
    rw [hfin]
  have hv_odd : ∀ k : Fin (K + 1), v ⟨2 * k.val + 1, by omega⟩ = (D.point (e k)).1 := fun k ↦ by
    have hk2 := k.isLt
    have h1 : 2 * k.val + 1 ≠ 2 * (K + 1) := by omega
    have h2 : ¬ (2 * k.val + 1) % 2 = 0 := by omega
    dsimp only [v]
    rw [dite_eq_right h1, ite_eq_right h2]
    have hfin : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin (K + 1)) = k :=
      Fin.ext (by dsimp only; omega)
    rw [hfin]
  have hv_last : v ⟨2 * (K + 1), by omega⟩ = (D.point (e 0)).2 := by
    dsimp only [v]; rw [dite_eq_left rfl, he0]
  refine ⟨K, v, ?_, ?_, fun i ↦ ?_,
    gridDiagram_alternating_eq e h_mono h_max hv_even hv_odd hv_last⟩
  · have h0 : v 0 = (D.point (e 0)).2 := hv_even 0
    rw [h0, he0]
  · rw [show Fin.last (2 * (K + 1)) = ⟨2 * (K + 1), by omega⟩ from rfl, hv_last, he0]
  · have hi2 := i.isLt
    by_cases htop : i.val = 2 * (K + 1)
    · rw [show i = ⟨2 * (K + 1), by omega⟩ from Fin.ext htop, hv_last, he0]
      exact ⟨(D.lt_of_mem_supp hp₀).le, le_rfl⟩
    · let k : Fin (K + 1) := ⟨i.val / 2, by omega⟩
      obtain ⟨hbk, hdk⟩ := hbnd _ (D.point_mem_supp (e k))
      have hlt_k := D.point_fst_lt_snd (e k)
      rcases Nat.mod_two_eq_zero_or_one i.val with hmod0 | hmod1
      · rw [show i = ⟨2 * k.val, by omega⟩ from Fin.ext (by dsimp only [k]; omega), hv_even]
        exact ⟨hbk.trans hlt_k.le, hdk⟩
      · rw [show i = ⟨2 * k.val + 1, by omega⟩ from Fin.ext (by dsimp only [k]; omega), hv_odd]
        exact ⟨hbk, hlt_k.le.trans hdk⟩

end AlgebraicTopology
