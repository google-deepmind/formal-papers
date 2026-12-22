module

public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.StoppingWords
public import TauCeti.Probability.Renewal.Lattice.Basic

/-!
# Strong Open Set Condition, Schief's Theorem, Lalley's Boundary Decay, and Lattice Dichotomy

This module develops Schief's theorem (OSC implies SOSC in 1D), Lalley's polynomial boundary-decay
estimate for branch overlaps, the renewal-theoretic lattice vs. non-lattice dichotomy via
`Dynamics.logStepLaw`, and concrete positive and negative witnesses:
1. **Strong Open Set Condition and Schief's Theorem**: `Dynamics.SatisfiesSOSC`,
   `Dynamics.SatisfiesSOSC.satisfiesOSC`, and `Dynamics.satisfiesSOSC_of_satisfiesOSC`.
2. **Lalley's Boundary-Decay Estimate**: `Dynamics.exists_boundary_mass_decay_of_satisfiesOSC`,
   proving polynomial $\mu$-mass decay $O(\delta^\gamma)$ near branch intersections $S_j(K)$ for
   $0 < s < 1$ via block-avoidance on the symbolic Bernoulli measure.
3. **Lattice vs. Non-Lattice Dichotomy**: `Dynamics.logStepLaw`, `Dynamics.IsLatticeSpanIFS`,
   `Dynamics.IsLatticeIFS`, `Dynamics.IsNonLatticeIFS`, and characterizations via dense additive
   subgroups and `AddSubgroup.zmultiples`.
4. **Base Cases and Sharpness Counterexamples**: middle-third Cantor IFS (`Dynamics.cantorBoolIFS`,
   `Dynamics.cantorRatio`), non-lattice $(1/2, 1/3)$ ratios (`Dynamics.twoSlopeRatio`), and
   overlapping $(2/3, 2/3)$ IFS failing OSC (`Dynamics.overlapFin2IFS`).

## Main declarations

- `Dynamics.SatisfiesSOSC`, `Dynamics.satisfiesSOSC_def`, `Dynamics.satisfiesSOSC_iff`,
  `Dynamics.SatisfiesSOSC.satisfiesOSC`, `Dynamics.satisfiesSOSC_of_satisfiesOSC`,
  `Dynamics.exists_boundary_mass_decay_of_satisfiesOSC`.
- `Dynamics.logStepLaw`, `Dynamics.logStepLaw_def`, `Dynamics.isProbabilityMeasure_logStepLaw`,
  `Dynamics.IsLatticeSpanIFS`, `Dynamics.isLatticeSpanIFS_def`, `Dynamics.isLatticeSpanIFS_iff`,
  `Dynamics.IsLatticeIFS`, `Dynamics.isLatticeIFS_def`, `Dynamics.isLatticeIFS_iff`,
  `Dynamics.IsNonLatticeIFS`, `Dynamics.isNonLatticeIFS_def`, `Dynamics.isNonLatticeIFS_iff`,
  `Dynamics.isNonLatticeIFS_iff_dense_addSubgroupClosure`,
  `Dynamics.isLatticeSpanIFS_iff_subset_zmultiples`,
  `Dynamics.isLatticeIFS_iff_exists_zmultiples`.
- `Dynamics.cantorBoolIFS`, `Dynamics.cantorRatio`, `Dynamics.satisfiesOSC_cantorBoolIFS`,
  `Dynamics.isContractingSimilarity_cantorBoolIFS`, `Dynamics.satisfiesSOSC_cantorBoolIFS`,
  `Dynamics.isLatticeIFS_cantorRatio`, `Dynamics.twoSlopeRatio`,
  `Dynamics.isNonLatticeIFS_twoSlopeRatio`, `Dynamics.overlapFin2IFS`,
  `Dynamics.isContractingSimilarity_overlapFin2IFS`, `Dynamics.not_satisfiesOSC_overlapFin2IFS`.

## References

* Céline Esser, Béatrice Vedel, *Constructing self-similar subsets within the fractal support of
  Lacunary Wavelet Series for their multifractal analysis*, arXiv:2501.17712 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Section 1: Schief's Theorem and Lalley's Boundary-Decay Estimate -/

section SchiefAndLalley

variable {ι : Type*}

/-- The **Strong Open Set Condition (SOSC)** relative to a set $K \subseteq \mathbb{R}$: there
exists a bounded open set $U$ with $U \cap K \ne \emptyset$, $S_i(U) \subseteq U$ for all $i$,
and pairwise disjoint images $S_i(U)$. -/
def SatisfiesSOSC (S : ι → ℝ → ℝ) (K : Set ℝ) : Prop :=
  ∃ U : Set ℝ, IsOpen U ∧ Bornology.IsBounded U ∧ (U ∩ K).Nonempty ∧
    (∀ i : ι, S i '' U ⊆ U) ∧ Pairwise fun i j ↦ Disjoint (S i '' U) (S j '' U)

/-- Definitional unfolding of `Dynamics.SatisfiesSOSC`. -/
lemma satisfiesSOSC_def (S : ι → ℝ → ℝ) (K : Set ℝ) :
    SatisfiesSOSC S K =
      (∃ U : Set ℝ, IsOpen U ∧ Bornology.IsBounded U ∧ (U ∩ K).Nonempty ∧
        (∀ i : ι, S i '' U ⊆ U) ∧ Pairwise fun i j ↦ Disjoint (S i '' U) (S j '' U)) := rfl

/-- Characterization of `Dynamics.SatisfiesSOSC`. -/
@[simp, grind =]
theorem satisfiesSOSC_iff {S : ι → ℝ → ℝ} {K : Set ℝ} :
    SatisfiesSOSC S K ↔
      ∃ U : Set ℝ, IsOpen U ∧ Bornology.IsBounded U ∧ (U ∩ K).Nonempty ∧
        (∀ i : ι, S i '' U ⊆ U) ∧
        Pairwise fun i j ↦ Disjoint (S i '' U) (S j '' U) := Iff.rfl

/-- Every system satisfying `Dynamics.SatisfiesSOSC` also satisfies `Dynamics.SatisfiesOSC`. -/
theorem SatisfiesSOSC.satisfiesOSC {S : ι → ℝ → ℝ} {K : Set ℝ} (h : SatisfiesSOSC S K) :
    SatisfiesOSC S :=
  let ⟨U, hU1, hU2, ⟨x, hx, _⟩, hU4, hU5⟩ := h; ⟨U, hU1, hU2, ⟨x, hx⟩, hU4, hU5⟩

private lemma wordMap_image_attractor_subset [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i)) (w : Word ι) :
    wordMap S w '' ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) ⊆
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) := by
  rintro y ⟨x, hx, rfl⟩
  rw [← range_simCodingMap_eq_attractor hsim] at hx ⊢
  obtain ⟨ω, rfl⟩ := hx
  exact ⟨seqAppendWord w ω, simCodingMap_seqAppendWord hsim w ω⟩

private lemma tendsto_wordMap_seqRestrict_eq [Finite ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    (ω : ℕ → ι) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ wordMap S (seqRestrict ω n) y) atTop (𝓝 (simCodingMap S ω)) := by
  cases nonempty_fintype ι
  let ρ := Finset.univ.sup' Finset.univ_nonempty r
  have hρ0 : 0 ≤ ρ := (hsim (Classical.arbitrary ι)).pos.le.trans
    (Finset.le_sup' r (Finset.mem_univ _))
  have h1 : Tendsto (fun n ↦ dist (wordMap S (seqRestrict ω n) y)
      (wordMap S (seqRestrict ω n) 0)) atTop (𝓝 0) := by
    simp_rw [IsContractingSimilarity.dist_wordMap hsim]
    have hρ : Tendsto (fun n ↦ ρ ^ n * dist y 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0
        (sup_r_lt_one fun i ↦ (hsim i).lt_one)).mul_const (dist y 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hρ
      (fun n ↦ mul_nonneg (wordProd_nonneg (fun i ↦ (hsim i).pos.le) _) dist_nonneg)
      fun n ↦ mul_le_mul_of_nonneg_right ((wordProd_le_pow_sup (fun i ↦ (hsim i).pos.le)
        (seqRestrict ω n)).trans_eq (by rw [length_seqRestrict])) dist_nonneg
  have h2 := tendsto_iff_dist_tendsto_zero.mp (tendsto_wordMap_zero_simCodingMap hsim ω)
  refine tendsto_iff_dist_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h1.add h2)
      (fun _ ↦ dist_nonneg) fun n ↦ dist_triangle _ _ _

private lemma stoppingWords_append_mem [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) {p w₀ v : Word ι} (hp : p ≠ [])
    (hw₀ : wordProd r w₀ ≤ 1) (hv : v ∈ stoppingWords r (wordProd r w₀)) :
    p ++ v ∈ stoppingWords r (wordProd r (p ++ w₀)) := by
  have hp_lt : wordProd r p < 1 := by
    cases p with
    | nil => exact (hp rfl).elim
    | cons i t =>
      rw [wordProd_cons]
      exact (mul_le_of_le_one_right (hr0 i).le (by
        simpa using wordProd_take_le (fun j ↦ (hr0 j).le) (fun j ↦ (hr1 j).le) t 0)).trans_lt
        (hr1 i)
  have hpw₀_pos : 0 < wordProd r (p ++ w₀) := wordProd_pos hr0 _
  have hpw₀_lt : wordProd r (p ++ w₀) < 1 := by
    rw [wordProd_append]
    exact (mul_le_of_le_one_right (wordProd_pos hr0 p).le hw₀).trans_lt hp_lt
  refine (mem_stoppingWords_iff hr0 hr1 ⟨hpw₀_pos, hpw₀_lt⟩ (p ++ v)).mpr ?_
  rcases eq_or_lt_of_le hw₀ with hw₀1 | hw₀_lt
  · rw [hw₀1, stoppingWords_one, Finset.mem_singleton] at hv; subst hv
    refine ⟨by simpa using hp, by simp [wordProd_append, hw₀1], ?_⟩
    rw [List.append_nil, wordProd_append, hw₀1, mul_one]
    conv_lhs => rw [← List.dropLast_append_getLast hp, wordProd_append, wordProd_singleton]
    simpa using mul_lt_mul_of_pos_left (hr1 _) (wordProd_pos hr0 _)
  · obtain ⟨hv_ne, hv_le, hv_gt⟩ :=
      (mem_stoppingWords_iff hr0 hr1 ⟨wordProd_pos hr0 w₀, hw₀_lt⟩ v).mp hv
    refine ⟨by simp [hv_ne], ?_, ?_⟩
    · rw [wordProd_append, wordProd_append]
      exact mul_le_mul_of_nonneg_left hv_le (wordProd_pos hr0 p).le
    · rw [List.dropLast_append_of_ne_nil hv_ne, wordProd_append, wordProd_append]
      exact mul_lt_mul_of_pos_left hv_gt (wordProd_pos hr0 p)

/-- **Schief's Theorem (1994, 1D)**: every finite 1D contracting-similarity IFS satisfying the
Open Set Condition also satisfies the Strong Open Set Condition on its attractor $K$. -/
theorem satisfiesSOSC_of_satisfiesOSC [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    (hosc : SatisfiesOSC S) :
    SatisfiesSOSC S
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) := by
  classical
  obtain ⟨U₀, hU₀_open, hU₀_bdd, hU₀_ne, hU₀_sub, hU₀_disj⟩ := hosc
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let K : Set ℝ := (hhyp.attractor : Set ℝ)
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
  obtain ⟨R₀, hR₀⟩ :=
    (hU₀_bdd.union hhyp.attractor.isCompact.isBounded).subset_closedBall 0
  have hR₀_pos : 0 ≤ R₀ :=
    let ⟨y₀, hy₀⟩ := hU₀_ne; dist_nonneg.trans (mem_closedBall.mp (hR₀ (Or.inl hy₀)))
  let R := 2 * R₀ + 2
  have hR_pos : 0 < R := by linarith
  have hU₀_ball : U₀ ⊆ ball 0 (R / 2) := fun z hz ↦ by
    rw [mem_ball]; exact (mem_closedBall.mp (hR₀ (Or.inl hz))).trans_lt (by linarith)
  have hK_ball : K ⊆ ball 0 (R / 2) := fun z hz ↦ by
    rw [mem_ball]; exact (mem_closedBall.mp (hR₀ (Or.inr hz))).trans_lt (by linarith)
  have hU₀_vol_pos : 0 < (volume U₀).toReal := ENNReal.toReal_pos
    (hU₀_open.measure_pos volume hU₀_ne).ne'
    ((measure_mono (fun z hz ↦ (hR₀ (Or.inl hz)))).trans_lt
      (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_lt_top)).ne
  let N : Word ι → ℕ := fun w ↦
    ((stoppingWords r (wordProd r w)).filter fun v ↦
      (wordMap S v '' U₀ ∩ wordMap S w '' ball 0 R).Nonempty).card
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * R / (rmin * (volume U₀).toReal))
  have hN_le : ∀ w : Word ι, N w ≤ M := fun w ↦ by
    have hw_ioc : wordProd r w ∈ Ioc (0 : ℝ) 1 := ⟨wordProd_pos (fun i ↦ (hsim i).pos) w, by
      simpa using wordProd_take_le (fun i ↦ (hsim i).pos.le) (fun i ↦ (hsim i).lt_one.le) w 0⟩
    have hcov : ∀ v ∈ (stoppingWords r (wordProd r w)).filter (fun v ↦
        (wordMap S v '' U₀ ∩ wordMap S w '' ball 0 R).Nonempty),
        wordMap S v '' U₀ ⊆ closedBall (wordMap S w 0) (wordProd r w * (2 * R)) := by
      rintro v hv z' ⟨y', hy', rfl⟩
      obtain ⟨z, ⟨y, hy, rfl⟩, ⟨x, hx, hzx⟩⟩ := (Finset.mem_filter.mp hv).2
      have hvw := (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos)
        (fun i ↦ (hsim i).lt_one) hw_ioc (Finset.mem_filter.mp hv).1).2
      have h1 : dist (wordMap S v y') (wordMap S v y) ≤ wordProd r w * R := by
        rw [IsContractingSimilarity.dist_wordMap hsim]
        have hdy' : dist y' 0 < R / 2 := mem_ball.mp (hU₀_ball hy')
        have hdy0 : dist y 0 < R / 2 := mem_ball.mp (hU₀_ball hy)
        have hdy : dist y' y < R := by
          calc dist y' y ≤ dist y' 0 + dist 0 y := dist_triangle y' 0 y
            _ = dist y' 0 + dist y 0 := by rw [dist_comm 0 y]
            _ < R / 2 + R / 2 := add_lt_add hdy' hdy0
            _ = R := by ring
        exact (mul_le_mul_of_nonneg_left hdy.le (wordProd_pos (fun i ↦ (hsim i).pos) v).le).trans
          (mul_le_mul_of_nonneg_right hvw hR_pos.le)
      have h2 : dist (wordMap S v y) (wordMap S w 0) < wordProd r w * R := by
        rw [← hzx, IsContractingSimilarity.dist_wordMap hsim]
        exact mul_lt_mul_of_pos_left (mem_ball.mp hx) (wordProd_pos (fun i ↦ (hsim i).pos) w)
      rw [mem_closedBall]
      calc dist (wordMap S v y') (wordMap S w 0)
          ≤ dist (wordMap S v y') (wordMap S v y) + dist (wordMap S v y) (wordMap S w 0) :=
            dist_triangle _ _ _
        _ ≤ wordProd r w * R + wordProd r w * R := add_le_add h1 h2.le
        _ = wordProd r w * (2 * R) := by ring
    have hbd := card_stoppingWords_filter_subset_closedBall_le hsim hU₀_open hU₀_bdd hU₀_sub
      hU₀_disj hw_ioc (Finset.filter_subset _ _) (mul_nonneg hw_ioc.1.le (by positivity)) hcov
    have hreal : (N w : ℝ) ≤ 4 * R / (rmin * (volume U₀).toReal) := by
      rw [le_div_iff₀ (mul_pos hrmin0 hU₀_vol_pos)]
      exact le_of_mul_le_mul_right (by linarith) hw_ioc.1
    exact Nat.cast_le.mp (hreal.trans hM.le)
  let SN : Finset ℕ := (Finset.range (M + 1)).filter fun m ↦ ∃ w : Word ι, N w = m
  have hSN_ne : SN.Nonempty := ⟨N [], Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hN_le [])), [], rfl⟩⟩
  obtain ⟨w₀, hw₀_eq⟩ := (Finset.mem_filter.mp (SN.max'_mem hSN_ne)).2
  have hw₀_max : ∀ w : Word ι, N w ≤ N w₀ := fun w ↦ hw₀_eq.symm ▸ SN.le_max' (N w)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hN_le w)), w, rfl⟩)
  let a : ℝ := simCodingMap S (fun _ ↦ Classical.arbitrary ι)
  have ha_K : a ∈ K := by
    change a ∈ (hhyp.attractor : Set ℝ)
    rw [← range_simCodingMap_eq_attractor hsim]; exact ⟨_, rfl⟩
  let x₀ : ℝ := wordMap S w₀ a
  have hx₀_K : x₀ ∈ K := wordMap_image_attractor_subset hsim w₀ ⟨a, ha_K, rfl⟩
  let ε : ℝ := wordProd r w₀ * (R / 4)
  have hε_pos : 0 < ε := mul_pos (wordProd_pos (fun i ↦ (hsim i).pos) w₀) (by positivity)
  let U : Set ℝ := ⋃ u : Word ι, wordMap S u '' ball x₀ ε
  have hball_eq : ball x₀ ε = wordMap S w₀ '' ball a (R / 4) := by
    ext y; refine ⟨fun hy ↦ ?_, fun ⟨y', hy', hy⟩ ↦ ?_⟩
    · obtain ⟨y', rfl⟩ := IsContractingSimilarity.surjective_wordMap hsim w₀ y
      refine ⟨y', ?_, rfl⟩
      rw [mem_ball, show x₀ = wordMap S w₀ a from rfl,
        IsContractingSimilarity.dist_wordMap hsim] at hy
      exact mem_ball.mpr (lt_of_mul_lt_mul_left hy (wordProd_pos (fun i ↦ (hsim i).pos) w₀).le)
    · rw [← hy, mem_ball, show x₀ = wordMap S w₀ a from rfl,
        IsContractingSimilarity.dist_wordMap hsim]
      exact mul_lt_mul_of_pos_left (mem_ball.mp hy') (wordProd_pos (fun i ↦ (hsim i).pos) w₀)
  refine ⟨U,
    isOpen_iUnion fun u ↦ IsContractingSimilarity.isOpen_wordMap_image hsim u isOpen_ball,
    ?_, ⟨x₀, mem_iUnion.mpr ⟨[], ⟨x₀, mem_ball_self hε_pos, rfl⟩⟩, hx₀_K⟩,
    fun i z ⟨y, hyU, hzy⟩ ↦ ?_, fun i j hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
  · refine (Metric.isBounded_closedBall (α := ℝ) (x := 0) (r := R / 2 + ε)).subset ?_
    intro z hz
    obtain ⟨u, y, hy, rfl⟩ := mem_iUnion.mp hz
    have hux₀ : wordMap S u x₀ ∈ K :=
      wordMap_image_attractor_subset hsim u ⟨x₀, hx₀_K, rfl⟩
    have hdu : wordProd r u ≤ 1 := by
      simpa using wordProd_take_le (fun i ↦ (hsim i).pos.le) (fun i ↦ (hsim i).lt_one.le) u 0
    rw [mem_closedBall]
    calc dist (wordMap S u y) 0
        ≤ dist (wordMap S u y) (wordMap S u x₀) + dist (wordMap S u x₀) 0 :=
          dist_triangle _ _ _
      _ ≤ 1 * ε + R / 2 := by
          rw [IsContractingSimilarity.dist_wordMap hsim]
          exact add_le_add (mul_le_mul hdu (mem_ball.mp hy).le dist_nonneg zero_le_one)
            (mem_ball.mp (hK_ball hux₀)).le
      _ = R / 2 + ε := by ring
  · obtain ⟨u, y, hy, rfl⟩ := mem_iUnion.mp hyU
    exact mem_iUnion.mpr ⟨i :: u, y, hy, by simpa [wordMap_cons] using hzy⟩
  · obtain ⟨y₁, hy₁U, rfl⟩ := hzi
    obtain ⟨y₂, hy₂U, hy₂_eq⟩ := hzj
    obtain ⟨u₁, z₁, hz₁, rfl⟩ := mem_iUnion.mp hy₁U
    obtain ⟨u₂, z₂, hz₂, rfl⟩ := mem_iUnion.mp hy₂U
    rw [hball_eq] at hz₁ hz₂
    obtain ⟨t₁, ht₁, rfl⟩ := hz₁
    obtain ⟨t₂, ht₂, rfl⟩ := hz₂
    have hstep : ∀ {i₁ i₂ : ι} {v₁ v₂ : Word ι} {a₁ a₂ : ℝ}, i₁ ≠ i₂ →
        a₁ ∈ ball a (R / 4) → a₂ ∈ ball a (R / 4) →
        wordMap S ((i₁ :: v₁) ++ w₀) a₁ = wordMap S ((i₂ :: v₂) ++ w₀) a₂ →
        wordProd r ((i₂ :: v₂) ++ w₀) ≤ wordProd r ((i₁ :: v₁) ++ w₀) → False := by
      intro i₁ i₂ v₁ v₂ a₁ a₂ hne ha₁ ha₂ heq hle
      let p := i₁ :: v₁; let q := i₂ :: v₂
      let xq := wordMap S (q ++ w₀) a
      have hxq_mem : xq ∈ wordMap S (p ++ w₀) '' ball 0 R := by
        obtain ⟨y₀, hy₀⟩ := IsContractingSimilarity.surjective_wordMap hsim (p ++ w₀) xq
        refine ⟨y₀, ?_, hy₀⟩
        have hdz : dist xq (wordMap S (p ++ w₀) a₁) < wordProd r (p ++ w₀) * (R / 4) := by
          rw [heq, show xq = wordMap S (q ++ w₀) a from rfl,
            IsContractingSimilarity.dist_wordMap hsim, dist_comm]
          exact (mul_lt_mul_of_pos_left (mem_ball.mp ha₂)
            (wordProd_pos (fun i ↦ (hsim i).pos) _)).trans_le
            (mul_le_mul_of_nonneg_right hle (by positivity))
        rw [← hy₀, IsContractingSimilarity.dist_wordMap hsim] at hdz
        have hy₀a₁ : dist y₀ a₁ < R / 4 :=
          lt_of_mul_lt_mul_left hdz (wordProd_pos (fun i ↦ (hsim i).pos) _).le
        rw [mem_ball]
        calc dist y₀ 0 ≤ dist y₀ a₁ + dist a₁ a + dist a 0 := by
              linarith [dist_triangle y₀ a₁ 0, dist_triangle a₁ a 0]
          _ < R / 4 + R / 4 + R / 2 := add_lt_add (add_lt_add hy₀a₁ (mem_ball.mp ha₁))
              (mem_ball.mp (hK_ball ha_K))
          _ = R := by ring
      let F₀ := (stoppingWords r (wordProd r w₀)).filter fun v ↦
        (wordMap S v '' U₀ ∩ wordMap S w₀ '' ball 0 R).Nonempty
      let Fp := (stoppingWords r (wordProd r (p ++ w₀))).filter fun v ↦
        (wordMap S v '' U₀ ∩ wordMap S (p ++ w₀) '' ball 0 R).Nonempty
      have hsub_img : F₀.image (p ++ ·) ⊆ Fp := by
        rintro _ hv
        obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨hv_sw, z, ⟨y, hyU₀, hzy⟩, ⟨x, hxR, hzx⟩⟩ := Finset.mem_filter.mp hvF
        refine Finset.mem_filter.mpr ⟨stoppingWords_append_mem (fun i ↦ (hsim i).pos)
          (fun i ↦ (hsim i).lt_one) (by simp [p]) (by
            simpa using wordProd_take_le (fun i ↦ (hsim i).pos.le)
              (fun i ↦ (hsim i).lt_one.le) w₀ 0) hv_sw,
          wordMap S p z, ⟨y, hyU₀, by simp [wordMap_append, hzy]⟩,
          ⟨x, hxR, by simp [wordMap_append, hzx]⟩⟩
      let ω := seqAppendWord (q ++ w₀) (fun _ ↦ Classical.arbitrary ι)
      have hω_eq : simCodingMap S ω = xq := by
        dsimp [ω, xq]; rw [simCodingMap_seqAppendWord hsim]
      have hpw₀_ioc : wordProd r (p ++ w₀) ∈ Ioc (0 : ℝ) 1 := by
        refine ⟨wordProd_pos (fun i ↦ (hsim i).pos) _, ?_⟩
        simpa using wordProd_take_le (fun i ↦ (hsim i).pos.le)
          (fun i ↦ (hsim i).lt_one.le) (p ++ w₀) 0
      obtain ⟨v₀, ⟨hv₀_sw, hv₀_seq⟩, _⟩ := existsUnique_stoppingWords_prefix
        (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hpw₀_ioc ω
      have hpw₀_lt : wordProd r (p ++ w₀) < 1 := by
        have h1 : wordProd r (v₁ ++ w₀) ≤ 1 := by
          simpa using wordProd_take_le (fun i ↦ (hsim i).pos.le)
            (fun i ↦ (hsim i).lt_one.le) (v₁ ++ w₀) 0
        rw [show p ++ w₀ = i₁ :: (v₁ ++ w₀) from rfl, wordProd_cons]
        exact (mul_le_of_le_one_right (hsim i₁).pos.le h1).trans_lt (hsim i₁).lt_one
      have hv₀_ne : v₀ ≠ [] := fun h ↦ by
        have hbd := (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos)
          (fun i ↦ (hsim i).lt_one) hpw₀_ioc hv₀_sw).2
        rw [h, wordProd_nil] at hbd; linarith
      have hv₀_mem : v₀ ∈ Fp := by
        refine Finset.mem_filter.mpr ⟨hv₀_sw, ?_⟩
        obtain ⟨y₀, hy₀⟩ := hU₀_ne
        have htend : Tendsto (fun n ↦ wordMap S (seqRestrict ω n) y₀) atTop (𝓝 xq) :=
          hω_eq ▸ tendsto_wordMap_seqRestrict_eq hsim ω y₀
        obtain ⟨N, hN⟩ := eventually_atTop.mp <| htend.eventually <|
          (IsContractingSimilarity.isOpen_wordMap_image hsim (p ++ w₀) isOpen_ball).mem_nhds
            hxq_mem
        let n := max N v₀.length
        obtain ⟨t, ht⟩ := seqRestrict_prefix_of_le ω (le_max_right N v₀.length)
        rw [hv₀_seq] at ht
        refine ⟨wordMap S (seqRestrict ω n) y₀, ?_, hN n (le_max_left N v₀.length)⟩
        rw [show seqRestrict ω n = v₀ ++ t from ht.symm, wordMap_append]
        exact ⟨wordMap S t y₀,
          wordMap_image_subset_of_maps hU₀_sub t ⟨y₀, hy₀, rfl⟩, rfl⟩
      have hv₀_not : v₀ ∉ F₀.image (p ++ ·) := fun hmem ↦ by
        obtain ⟨v, _, hv_eq⟩ := Finset.mem_image.mp hmem
        have hv₀_pos : 0 < v₀.length := List.length_pos_of_ne_nil hv₀_ne
        have h0a : v₀[0]'hv₀_pos = i₁ := by
          have : (p ++ v)[0]'(by simp [p]) = i₁ := rfl
          simpa [hv_eq] using this
        have h0b : v₀[0]'hv₀_pos = i₂ := by
          have hget := seqRestrict_getElem (ω := ω) hv₀_pos
          have hEq : v₀[0]'hv₀_pos = (seqRestrict ω v₀.length)[0]'(by simp [hv₀_pos]) := by
            simp [hv₀_seq]
          exact hEq.trans hget
        exact hne (h0a.symm.trans h0b)
      have hcard_lt : N w₀ < N (p ++ w₀) := by
        change F₀.card < Fp.card
        rw [← Finset.card_image_of_injective F₀ (List.append_right_injective p),
          ← Nat.add_one_le_iff, ← Finset.card_insert_of_notMem hv₀_not]
        exact Finset.card_le_card (Finset.insert_subset hv₀_mem hsub_img)
      exact absurd (hw₀_max (p ++ w₀)) (not_le_of_gt hcard_lt)
    rcases le_total (wordProd r ((j :: u₂) ++ w₀)) (wordProd r ((i :: u₁) ++ w₀)) with
      hle | hle
    · exact hstep hij ht₁ ht₂ (by simpa [wordMap_cons, wordMap_append] using hy₂_eq.symm) hle
    · exact hstep hij.symm ht₂ ht₁ (by simpa [wordMap_cons, wordMap_append] using hy₂_eq) hle

/-- **Lalley's Boundary-Decay Estimate (1988, 1D)**: under the Open Set Condition with
$0 < s < 1$, the $\mu$-mass of points in $K$ whose $S_i$-image lies within $\delta$ of
$S_j(K)$ ($i \ne j$) decays as $O(\delta^\gamma)$ for some $\gamma \in (0, 1 - s)$. -/
theorem exists_boundary_mass_decay_of_satisfiesOSC [Fintype ι] [Nonempty ι]
    {r : ι → ℝ} {S : ι → ℝ → ℝ} (hsim : ∀ i, IsContractingSimilarity (r i) (S i))
    (hmap : ∀ i, MapsTo (S i) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hdim : ∑ i : ι, (r i) ^ s = 1)
    (hosc : SatisfiesOSC S) :
    ∃ C > (0 : ℝ), ∃ γ ∈ Ioo (0 : ℝ) (1 - s), ∀ i j : ι, i ≠ j →
      ∀ δ ∈ Ioc (0 : ℝ) 1,
        (naturalSelfSimilarMeasure S r s).real
          {x ∈ ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set ℝ) |
            Metric.infDist (S i x) (S j '' ((isHyperbolicIFSWith_of_isContractingSimilarity
              hsim).attractor : Set ℝ)) ≤ δ} ≤ C * δ ^ γ := by
  classical
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let K : Set ℝ := (hhyp.attractor : Set ℝ)
  let μ := naturalSelfSimilarMeasure S r s
  have hμ_prob := isProbabilityMeasure_naturalSelfSimilarMeasure hsim hdim
  obtain ⟨U, hU_open, _, ⟨z₀, hz₀_U, hz₀_K⟩, hU_sub, hU_disj⟩ :=
    satisfiesSOSC_of_satisfiesOSC hsim hosc
  obtain ⟨η, hη_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀_U
  have hK_clos : K ⊆ closure U := fun x hx ↦ by
    dsimp only [K] at hx
    rw [← range_simCodingMap_eq_attractor hsim] at hx
    obtain ⟨ω, rfl⟩ := hx
    exact mem_closure_of_tendsto (tendsto_wordMap_seqRestrict_eq hsim ω z₀)
      (Eventually.of_forall fun n ↦
        wordMap_image_subset_of_maps hU_sub _ ⟨z₀, hz₀_U, rfl⟩)
  have hdisj_K : ∀ i j : ι, i ≠ j → Disjoint (S i '' U) (S j '' K) := fun i j hij ↦ by
    have hopen_i : IsOpen (S i '' U) := by
      simpa [wordMap_singleton] using
        IsContractingSimilarity.isOpen_wordMap_image hsim [i] hU_open
    exact ((hU_disj hij).closure_right hopen_i).mono_right <|
      (image_mono hK_clos).trans (image_closure_subset_closure_image (hsim j).continuous)
  obtain ⟨ω₀, hω₀⟩ := (range_simCodingMap_eq_attractor hsim).symm ▸ hz₀_K
  let ρ := Finset.univ.sup' Finset.univ_nonempty r
  have hρ0 : 0 < ρ :=
    (hsim (Classical.arbitrary ι)).pos.trans_le (Finset.le_sup' r (Finset.mem_univ _))
  obtain ⟨N₀, hN₀⟩ :=
    exists_pow_lt_of_lt_one (half_pos hη_pos) (sup_r_lt_one fun i ↦ (hsim i).lt_one)
  let L := N₀ + 1
  let w₀ := seqRestrict ω₀ L
  have hw₀_len : w₀.length = L := length_seqRestrict ω₀ L
  have hρL_lt : ρ ^ L < η / 2 :=
    (pow_le_pow_of_le_one hρ0.le (sup_r_lt_one fun i ↦ (hsim i).lt_one).le
      (Nat.le_succ N₀)).trans_lt hN₀
  have hw₀_lt_η : wordProd r w₀ < η / 2 :=
    ((wordProd_le_pow_sup (fun i ↦ (hsim i).pos.le) w₀).trans_eq
      (by rw [hw₀_len])).trans_lt hρL_lt
  have hw₀_pos : 0 < wordProd r w₀ := wordProd_pos (fun i ↦ (hsim i).pos) w₀
  have hw₀_lt1 : wordProd r w₀ < 1 :=
    ((wordProd_le_pow_sup (fun i ↦ (hsim i).pos.le) w₀).trans_eq
      (by rw [hw₀_len])).trans_lt <|
      pow_lt_one₀ hρ0.le (sup_r_lt_one fun i ↦ (hsim i).lt_one) (Nat.succ_ne_zero N₀)
  have hz₀_eq : z₀ = wordMap S w₀ (simCodingMap S (seqShift^[L] ω₀)) := by
    conv_lhs => rw [← hω₀, ← seqAppendWord_seqRestrict_seqShift ω₀ L]
    exact simCodingMap_seqAppendWord hsim w₀ (seqShift^[L] ω₀)
  have hK_Icc : K ⊆ Icc (0 : ℝ) 1 := by
    rw [show K = (hhyp.attractor : Set ℝ) from rfl, IsHyperbolicIFSWith.attractor_eq]
    exact attractor_subset_of_mapsTo (isHyperbolicIFS_of_isContractingSimilarity hsim)
      isClosed_Icc (nonempty_Icc.mpr zero_le_one) hmap
  have hw₀_ball : ∀ y ∈ Icc (0 : ℝ) 1, wordMap S w₀ y ∈ ball z₀ (η / 2) := by
    intro y hy
    have hτ_Icc : simCodingMap S (seqShift^[L] ω₀) ∈ Icc (0 : ℝ) 1 :=
      hK_Icc (show simCodingMap S (seqShift^[L] ω₀) ∈ (hhyp.attractor : Set ℝ) by
        rw [← range_simCodingMap_eq_attractor hsim]; exact ⟨_, rfl⟩)
    rw [mem_ball, hz₀_eq, IsContractingSimilarity.dist_wordMap hsim]
    have hd1 : dist y (simCodingMap S (seqShift^[L] ω₀)) ≤ 1 := by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [hy.1, hτ_Icc.2], by linarith [hy.2, hτ_Icc.1]⟩
    calc wordProd r w₀ * dist y (simCodingMap S (seqShift^[L] ω₀))
        ≤ wordProd r w₀ * 1 := mul_le_mul_of_nonneg_left hd1 hw₀_pos.le
      _ = wordProd r w₀ := mul_one _
      _ < η / 2 := hw₀_lt_η
  let q : ℝ := 1 - (wordProd r w₀) ^ s
  have hpw₀_pos : 0 < (wordProd r w₀) ^ s := Real.rpow_pos_of_pos hw₀_pos s
  have hpw₀_lt1 : (wordProd r w₀) ^ s < 1 := Real.rpow_lt_one hw₀_pos.le hw₀_lt1 hs0
  have hq0 : 0 < q := sub_pos.mpr hpw₀_lt1
  have hq1 : q < 1 := sub_lt_self 1 hpw₀_pos
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
  have hrmin1 : rmin < 1 := (Finset.inf'_lt_iff Finset.univ_nonempty).mpr
    ⟨Classical.arbitrary ι, Finset.mem_univ _, (hsim _).lt_one⟩
  let B : ℝ := rmin ^ L
  have hB0 : 0 < B := pow_pos hrmin0 L
  have hB1 : B < 1 := pow_lt_one₀ hrmin0.le hrmin1 (Nat.succ_ne_zero N₀)
  let α : ℝ := Real.log (1 / q) / Real.log (1 / B)
  have hα0 : 0 < α := div_pos (Real.log_pos (one_lt_one_div hq0 hq1))
    (Real.log_pos (one_lt_one_div hB0 hB1))
  let γ : ℝ := min ((1 - s) / 2) (α / 2)
  have hγ_mem : γ ∈ Ioo (0 : ℝ) (1 - s) :=
    ⟨lt_min (half_pos (sub_pos.mpr hs1)) (half_pos hα0),
      (min_le_left _ _).trans_lt (by linarith)⟩
  have hγα : γ ≤ α := (min_le_right _ _).trans (by linarith)
  have hqB : q = B ^ α := by
    have hlogB_pos : 0 < Real.log (1 / B) := Real.log_pos (one_lt_one_div hB0 hB1)
    have hlogB_neg : Real.log B = -Real.log (1 / B) := by
      rw [one_div, Real.log_inv, neg_neg]
    have hlogq_neg : Real.log q = -Real.log (1 / q) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [Real.rpow_def_of_pos hB0, hlogB_neg]
    dsimp [α]
    rw [neg_mul, mul_div_cancel₀ _ hlogB_pos.ne', ← hlogq_neg, Real.exp_log hq0]
  let c₀ : ℝ := rmin * (η / 2)
  have hc₀ : 0 < c₀ := mul_pos hrmin0 (half_pos hη_pos)
  let C : ℝ := max (q⁻¹ * c₀ ^ (-α)) (c₀ ^ (-γ))
  have hC0 : 0 < C := lt_of_lt_of_le (Real.rpow_pos_of_pos hc₀ (-γ)) (le_max_right _ _)
  refine ⟨C, hC0, γ, hγ_mem, fun i j hij δ hδ ↦ ?_⟩
  by_cases hcδ : c₀ ≤ δ
  · have hprob1 : μ.real {x ∈ K | Metric.infDist (S i x) (S j '' K) ≤ δ} ≤ 1 := by
      rw [Measure.real_def]
      exact (ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ _))).trans_eq
        (by rw [measure_univ, ENNReal.toReal_one])
    calc μ.real {x ∈ K | Metric.infDist (S i x) (S j '' K) ≤ δ}
        ≤ 1 := hprob1
      _ = c₀ ^ (-γ) * c₀ ^ γ := by
          rw [← Real.rpow_add hc₀, neg_add_cancel, Real.rpow_zero]
      _ ≤ c₀ ^ (-γ) * δ ^ γ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hc₀.le hcδ hγ_mem.1.le) (Real.rpow_nonneg hc₀.le _)
      _ ≤ C * δ ^ γ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.1.le _)
  · have hδc : δ < c₀ := not_le.mp hcδ
    let t : ℝ := Real.log (δ / c₀) / Real.log B
    have ht0 : 0 < t := div_pos_of_neg_of_neg (Real.log_neg (div_pos hδ.1 hc₀)
      ((div_lt_one hc₀).mpr hδc)) (Real.log_neg hB0 hB1)
    let k : ℕ := Nat.floor t
    let block : ℕ → (ℕ → ι) → Word ι := fun m ω ↦ seqRestrict (seqShift^[m * L] ω) L
    let A : ℕ → Set (ℕ → ι) := fun n ↦ {ω | ∀ m < n, block m ω ≠ w₀}
    let _ : MeasurableSpace ι := ⊤
    let ℙ := bernoulliSymMeasure fun i : ι ↦ (r i) ^ s
    have hℙ_prob : IsProbabilityMeasure ℙ := by
      have hprob0 :
          IsProbabilityMeasure (∑ l : ι, ENNReal.ofReal ((r l) ^ s) • Measure.dirac l) :=
        ⟨by rw [finset_sum_measure_apply]; simp [← ENNReal.ofReal_sum_of_nonneg
          (fun l _ ↦ Real.rpow_nonneg (hsim l).pos.le s), hdim]⟩
      dsimp only [ℙ]; rw [bernoulliSymMeasure_def]; infer_instance
    have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦ by
      have hcyl : A n = ⋂ m : Fin n, (fun ω ↦ block m.val ω) ⁻¹' {w₀}ᶜ := by
        ext ω; simp [A, Fin.forall_iff]
      rw [hcyl]
      refine MeasurableSet.iInter fun m ↦ ?_
      have hm_eq : (fun ω : ℕ → ι ↦ block m.val ω) ⁻¹' {w₀}ᶜ =
          (⋂ a : Fin L, (fun ω ↦ ω (a.val + m.val * L)) ⁻¹' {w₀[a.val]'(by omega)})ᶜ := by
        ext ω
        simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, mem_iInter]
        refine not_congr ⟨fun h a ↦ ?_, fun hall ↦ ?_⟩
        · have hget := seqRestrict_getElem (ω := seqShift^[m.val * L] ω) a.isLt
          rw [seqShift_iterate] at hget
          have hw_eq : (block m.val ω)[a.val]'(by simp [block, a.isLt]) = w₀[a.val]'(by omega) := by
            simp [h]
          exact hget.symm.trans hw_eq
        · refine List.ext_getElem (by simp [block, hw₀_len]) fun a ha _ ↦ ?_
          have haL : a < L := by simpa [block] using ha
          have hget := seqRestrict_getElem (ω := seqShift^[m.val * L] ω) haL
          rw [seqShift_iterate] at hget
          exact hget.trans (hall ⟨a, haL⟩)
      rw [hm_eq]
      exact (MeasurableSet.iInter fun a : Fin L ↦
        (measurable_pi_apply (a.val + m.val * L)) MeasurableSet.of_discrete).compl
    have hℙ_avoid : ∀ n : ℕ, ℙ (A n) = ENNReal.ofReal (q ^ n) := fun n ↦ by
      induction n with
      | zero =>
        have hA0 : A 0 = univ := by ext ω; simp [A]
        rw [hA0, measure_univ, pow_zero, ENNReal.ofReal_one]
      | succ n ih =>
        have hsumL := bernoulliSymMeasure_eq_sum_wordsOfLength
          (fun l ↦ Real.rpow_nonneg (hsim l).pos.le s) hdim L
        have heq_set : ∀ v ∈ wordsOfLengthFinset ι L,
            seqAppendWord v ⁻¹' A (n + 1) = if v = w₀ then ∅ else A n := fun v hv ↦ by
          have hvL : v.length = L := mem_wordsOfLengthFinset_iff.mp hv
          have hblk0 : ∀ ω, block 0 (seqAppendWord v ω) = v := fun ω ↦ by
            simp [block, ← hvL, seqRestrict_seqAppendWord]
          have hblkS : ∀ m ω, block (m + 1) (seqAppendWord v ω) = block m ω := fun m ω ↦ by
            dsimp [block]
            rw [Nat.add_mul, one_mul, Function.iterate_add_apply, ← hvL,
              seqShift_iter_seqAppendWord]
          ext ω; by_cases hvw : v = w₀
          · simp only [hvw, ↓reduceIte, mem_preimage, mem_empty_iff_false, iff_false, A,
              mem_ofPred_eq, not_forall, not_not]
            exact ⟨0, Nat.zero_lt_succ n, by rw [← hvw]; exact hblk0 ω⟩
          · simp only [hvw, ↓reduceIte, mem_preimage, A, mem_ofPred_eq]
            refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
            · simpa [hblkS m ω] using h (m + 1) (Nat.succ_lt_succ hm)
            · cases m with
              | zero => simpa [hblk0 ω] using hvw
              | succ m => simpa [hblkS m ω] using h m (Nat.succ_lt_succ_iff.mp hm)
        have hterm : ∀ v ∈ wordsOfLengthFinset ι L,
            (ENNReal.ofReal (wordProd (fun l ↦ (r l) ^ s) v) • ℙ.map (seqAppendWord v))
              (A (n + 1)) =
            (if v = w₀ then 0 else ENNReal.ofReal ((wordProd r v) ^ s)) * ℙ (A n) := by
          intro v hv
          rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_seqAppendWord v) (hA_meas _),
            heq_set v hv, ← wordProd_rpow (fun l ↦ (hsim l).pos.le) s v]
          split_ifs <;> simp
        have hsum_eq : ∑ v ∈ wordsOfLengthFinset ι L,
              (if v = w₀ then (0 : ℝ≥0∞) else ENNReal.ofReal ((wordProd r v) ^ s)) =
            ENNReal.ofReal q := by
          have hw₀_mem : w₀ ∈ wordsOfLengthFinset ι L :=
            mem_wordsOfLengthFinset_iff.mpr hw₀_len
          have htot :
              ∑ v ∈ wordsOfLengthFinset ι L, ENNReal.ofReal ((wordProd r v) ^ s) = 1 := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦
                Real.rpow_nonneg (wordProd_nonneg (fun l ↦ (hsim l).pos.le) v) s]
            have h1 : ∑ v ∈ wordsOfLengthFinset ι L, (wordProd r v) ^ s = 1 := by
              rw [Finset.sum_congr rfl fun v _ ↦ wordProd_rpow (fun l ↦ (hsim l).pos.le) s v,
                sum_wordsOfLengthFinset_wordProd, hdim, one_pow]
            rw [h1, ENNReal.ofReal_one]
          have hsplit : ENNReal.ofReal ((wordProd r w₀) ^ s) + ∑ v ∈ wordsOfLengthFinset ι L,
              (if v = w₀ then (0 : ℝ≥0∞) else ENNReal.ofReal ((wordProd r v) ^ s)) = 1 := by
            rw [← Finset.sum_erase_add _ _ hw₀_mem] at htot
            rw [add_comm, ← Finset.sum_erase_add _ _ hw₀_mem, ite_eq_left rfl, add_zero]
            have hcongr : ∑ v ∈ (wordsOfLengthFinset ι L).erase w₀,
                  (if v = w₀ then (0 : ℝ≥0∞) else ENNReal.ofReal ((wordProd r v) ^ s)) =
                ∑ v ∈ (wordsOfLengthFinset ι L).erase w₀,
                  ENNReal.ofReal ((wordProd r v) ^ s) :=
              Finset.sum_congr rfl fun v hv ↦ ite_eq_right (Finset.ne_of_mem_erase hv)
            rw [hcongr, htot]
          have hq_add : ENNReal.ofReal ((wordProd r w₀) ^ s) + ENNReal.ofReal q = 1 := by
            rw [← ENNReal.ofReal_add hpw₀_pos.le hq0.le,
              show (wordProd r w₀) ^ s + q = 1 by dsimp [q]; ring, ENNReal.ofReal_one]
          exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hsplit.trans hq_add.symm)
        calc ℙ (A (n + 1))
            = ∑ v ∈ wordsOfLengthFinset ι L,
                (ENNReal.ofReal (wordProd (fun l ↦ (r l) ^ s) v) • ℙ.map (seqAppendWord v))
                  (A (n + 1)) := by
              dsimp only [ℙ]; conv_lhs => rw [hsumL, finset_sum_measure_apply]
          _ = ∑ v ∈ wordsOfLengthFinset ι L,
                (if v = w₀ then (0 : ℝ≥0∞) else ENNReal.ofReal ((wordProd r v) ^ s)) *
                  ℙ (A n) := Finset.sum_congr rfl hterm
          _ = (∑ v ∈ wordsOfLengthFinset ι L,
                if v = w₀ then (0 : ℝ≥0∞) else ENNReal.ofReal ((wordProd r v) ^ s)) *
                  ℙ (A n) := by rw [Finset.sum_mul]
          _ = ENNReal.ofReal q * ENNReal.ofReal (q ^ n) := by rw [hsum_eq, ih]
          _ = ENNReal.ofReal (q ^ (n + 1)) := by
              rw [← ENNReal.ofReal_mul hq0.le, pow_succ']
    let E : Set ℝ := {x ∈ K | Metric.infDist (S i x) (S j '' K) ≤ δ}
    have hE_meas : MeasurableSet E := by
      have hK_meas : MeasurableSet K := hhyp.attractor.isCompact.isClosed.measurableSet
      have hcont : Continuous fun x : ℝ ↦ Metric.infDist (S i x) (S j '' K) :=
        (Metric.continuous_infDist_pt (S j '' K)).comp (hsim i).continuous
      exact hK_meas.inter (isClosed_Iic.preimage hcont).measurableSet
    have hpre_sub : simCodingMap S ⁻¹' E ⊆ A k := by
      intro ω hω m hm hblk
      have hinf_le : Metric.infDist (S i (simCodingMap S ω)) (S j '' K) ≤ δ := hω.2
      let u := seqRestrict ω (m * L)
      let τ := seqShift^[(m + 1) * L] ω
      have hω_split : ω = seqAppendWord (u ++ w₀) τ := by
        have h1 : seqRestrict ω ((m + 1) * L) = u ++ w₀ := by
          have hmL_eq : (m + 1) * L = m * L + L := by ring
          have hmL : m * L ≤ (m + 1) * L := by omega
          have htake : (seqRestrict ω ((m + 1) * L)).take (m * L) = u := by
            rw [← wordTruncate_def, wordTruncate_seqRestrict hmL]
          have hdrop : (seqRestrict ω ((m + 1) * L)).drop (m * L) = w₀ := by
            rw [← hblk]
            have hlen_drop : ((seqRestrict ω ((m + 1) * L)).drop (m * L)).length =
                (block m ω).length := by
              rw [List.length_drop, length_seqRestrict, show (block m ω).length = L by
                simp [block], hmL_eq]
              omega
            refine List.ext_getElem hlen_drop fun a ha _ ↦ ?_
            have haL : a < L := by
              rw [List.length_drop, length_seqRestrict, hmL_eq] at ha; omega
            rw [List.getElem_drop, seqRestrict_getElem (by omega), seqRestrict_getElem haL,
              seqShift_iterate, add_comm]
          rw [← List.take_append_drop (m * L) (seqRestrict ω ((m + 1) * L)), htake, hdrop]
        have h2 := seqAppendWord_seqRestrict_seqShift ω ((m + 1) * L)
        rw [h1] at h2
        exact h2.symm
      have hτ_Icc : simCodingMap S τ ∈ Icc (0 : ℝ) 1 :=
        hK_Icc (show simCodingMap S τ ∈ (hhyp.attractor : Set ℝ) by
          rw [← range_simCodingMap_eq_attractor hsim]; exact ⟨_, rfl⟩)
      have hx_eq : simCodingMap S ω = wordMap S u (wordMap S w₀ (simCodingMap S τ)) := by
        conv_lhs => rw [hω_split]
        rw [simCodingMap_seqAppendWord hsim, wordMap_append, Function.comp_apply]
      have hball_sub : ball (S i (simCodingMap S ω)) (r i * wordProd r u * (η / 2)) ⊆
          S i '' U := by
        intro y hy
        obtain ⟨z, rfl⟩ := IsContractingSimilarity.surjective_wordMap hsim (i :: u) y
        refine ⟨wordMap S u z, wordMap_image_subset_of_maps hU_sub u ⟨z, ?_, rfl⟩, rfl⟩
        have hdist : dist z (wordMap S w₀ (simCodingMap S τ)) < η / 2 := by
          rw [mem_ball, hx_eq, show S i (wordMap S u (wordMap S w₀ (simCodingMap S τ))) =
              wordMap S (i :: u) (wordMap S w₀ (simCodingMap S τ)) from rfl,
            IsContractingSimilarity.dist_wordMap hsim, wordProd_cons] at hy
          exact lt_of_mul_lt_mul_left hy (mul_pos (hsim i).pos
            (wordProd_pos (fun l ↦ (hsim l).pos) u)).le
        have hdist_z0 : dist z z₀ < η := by
          calc dist z z₀
              ≤ dist z (wordMap S w₀ (simCodingMap S τ)) +
                  dist (wordMap S w₀ (simCodingMap S τ)) z₀ := dist_triangle _ _ _
            _ < η / 2 + η / 2 := add_lt_add hdist (mem_ball.mp (hw₀_ball _ hτ_Icc))
            _ = η := by ring
        exact hball_U (mem_ball.mpr hdist_z0)
      have hrad_gt : δ < r i * wordProd r u * (η / 2) := by
        have hru_ge : rmin ^ (m * L) ≤ wordProd r u := by
          have hpow : ∀ v : Word ι, rmin ^ v.length ≤ wordProd r v := fun v ↦ by
            induction v with
            | nil => simp
            | cons a v' ih =>
              rw [List.length_cons, pow_succ', wordProd_cons]
              exact mul_le_mul (Finset.inf'_le r (Finset.mem_univ a)) ih
                (pow_nonneg hrmin0.le _) (hsim a).pos.le
          simpa [u] using hpow u
        have hm_lt_t : (m : ℝ) < t := lt_of_lt_of_le (Nat.cast_lt.mpr hm) (Nat.floor_le ht0.le)
        have hB_pow : δ / c₀ < B ^ m := by
          rw [← Real.rpow_natCast B m, Real.rpow_def_of_pos hB0]
          have hlog_lt : Real.log (δ / c₀) < Real.log B * m := by
            have h1 := mul_lt_mul_of_neg_left hm_lt_t (Real.log_neg hB0 hB1)
            dsimp [t] at h1
            rwa [mul_div_cancel₀ _ (Real.log_neg hB0 hB1).ne] at h1
          have hexp := Real.exp_strictMono hlog_lt
          rwa [Real.exp_log (div_pos hδ.1 hc₀)] at hexp
        have hδ_lt : δ < c₀ * B ^ m := by
          have h1 := (div_lt_iff₀ hc₀).mp hB_pow
          linarith [mul_comm (B ^ m) c₀]
        have hBm : B ^ m = rmin ^ (m * L) := by dsimp [B]; rw [← pow_mul, mul_comm]
        calc δ < c₀ * B ^ m := hδ_lt
          _ = rmin * rmin ^ (m * L) * (η / 2) := by dsimp [c₀]; rw [hBm]; ring
          _ ≤ r i * wordProd r u * (η / 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (Finset.inf'_le r (Finset.mem_univ i)) hru_ge
                  (pow_nonneg hrmin0.le _) (hsim i).pos.le) (half_pos hη_pos).le
      have hSjK_ne : (S j '' K).Nonempty := hhyp.attractor.nonempty.image (S j)
      obtain ⟨y, hy_SjK, hy_dist⟩ :=
        (Metric.infDist_lt_iff hSjK_ne).mp (hinf_le.trans_lt hrad_gt)
      rw [dist_comm] at hy_dist
      exact Set.disjoint_left.mp (hdisj_K i j hij) (hball_sub (mem_ball.mpr hy_dist)) hy_SjK
    have hμE_le : μ E ≤ ENNReal.ofReal (q ^ k) := by
      calc μ E = ℙ (simCodingMap S ⁻¹' E) := by
            dsimp only [μ, ℙ]
            rw [naturalSelfSimilarMeasure_def,
              Measure.map_apply (measurable_simCodingMap hsim) hE_meas]
        _ ≤ ℙ (A k) := measure_mono hpre_sub
        _ = ENNReal.ofReal (q ^ k) := hℙ_avoid k
    have hμE_real : μ.real E ≤ q ^ k := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hμE_le
      rwa [← Measure.real_def, ENNReal.toReal_ofReal (pow_nonneg hq0.le k)] at hto
    have hqk_le : q ^ k ≤ q⁻¹ * (δ / c₀) ^ α := by
      have hkt : t - 1 ≤ (k : ℝ) := by
        have := Nat.lt_floor_add_one t
        linarith
      have hq_rpow : q ^ (k : ℝ) ≤ q ^ (t - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hkt
      have hqt : q ^ t = (δ / c₀) ^ α := by
        rw [hqB, ← Real.rpow_mul hB0.le, mul_comm α t, Real.rpow_mul hB0.le]
        have hBt : B ^ t = δ / c₀ := by
          rw [Real.rpow_def_of_pos hB0]
          dsimp [t]
          rw [mul_div_cancel₀ _ (Real.log_neg hB0 hB1).ne, Real.exp_log (div_pos hδ.1 hc₀)]
        rw [hBt]
      calc q ^ k = q ^ (k : ℝ) := (Real.rpow_natCast q k).symm
        _ ≤ q ^ (t - 1) := hq_rpow
        _ = q ^ t * q ^ (-1 : ℝ) := by rw [sub_eq_add_neg, Real.rpow_add hq0]
        _ = q⁻¹ * (δ / c₀) ^ α := by rw [hqt, Real.rpow_neg_one, mul_comm]
    have hδ_pow : δ ^ α ≤ δ ^ γ := Real.rpow_le_rpow_of_exponent_ge hδ.1 hδ.2 hγα
    calc μ.real E ≤ q ^ k := hμE_real
      _ ≤ q⁻¹ * (δ / c₀) ^ α := hqk_le
      _ = (q⁻¹ * c₀ ^ (-α)) * δ ^ α := by
          rw [Real.div_rpow hδ.1.le hc₀.le, div_eq_mul_inv, ← Real.rpow_neg hc₀.le]; ring
      _ ≤ (q⁻¹ * c₀ ^ (-α)) * δ ^ γ :=
          mul_le_mul_of_nonneg_left hδ_pow (mul_nonneg (inv_nonneg.mpr hq0.le)
            (Real.rpow_nonneg hc₀.le _))
      _ ≤ C * δ ^ γ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.1.le _)

end SchiefAndLalley

/-! ### Section 2: Lattice vs Non-Lattice Dichotomy -/

section LatticeDichotomy

variable {ι : Type*}

/-- The logarithmic step distribution $\vartheta = \sum_{i \in \iota} r_i^s \delta_{\log(1/r_i)}$
on $\mathbb{R}_{\ge 0}$. -/
noncomputable def logStepLaw [Fintype ι] (r : ι → ℝ) (s : ℝ) : Measure ℝ≥0 :=
  ∑ i : ι, ENNReal.ofReal ((r i) ^ s) • Measure.dirac (Real.toNNReal (Real.log (1 / r i)))

/-- Definitional unfolding of `Dynamics.logStepLaw`. -/
lemma logStepLaw_def [Fintype ι] (r : ι → ℝ) (s : ℝ) :
    logStepLaw r s = ∑ i : ι, ENNReal.ofReal ((r i) ^ s) •
      Measure.dirac (Real.toNNReal (Real.log (1 / r i))) := rfl

/-- `Dynamics.logStepLaw` is a probability measure whenever $\sum_i r_i^s = 1$. -/
theorem isProbabilityMeasure_logStepLaw [Fintype ι] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i)
    {s : ℝ} (hdim : ∑ i : ι, (r i) ^ s = 1) :
    IsProbabilityMeasure (logStepLaw r s) :=
  ⟨by rw [logStepLaw_def, finset_sum_measure_apply]
      simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Real.rpow_nonneg (hr0 i).le s), hdim]⟩

/-- Lattice span predicate for a self-similar IFS. -/
def IsLatticeSpanIFS [Fintype ι] (r : ι → ℝ) (s : ℝ) (ℓ : ℝ≥0) : Prop :=
  (logStepLaw r s).IsLatticeSpan ℓ

/-- Definitional unfolding of `Dynamics.IsLatticeSpanIFS`. -/
lemma isLatticeSpanIFS_def [Fintype ι] (r : ι → ℝ) (s : ℝ) (ℓ : ℝ≥0) :
    IsLatticeSpanIFS r s ℓ = (logStepLaw r s).IsLatticeSpan ℓ := rfl

/-- Characterization of `Dynamics.IsLatticeSpanIFS`. -/
@[simp, grind =]
theorem isLatticeSpanIFS_iff [Fintype ι] {r : ι → ℝ} {s : ℝ} {ℓ : ℝ≥0} :
    IsLatticeSpanIFS r s ℓ ↔ (logStepLaw r s).IsLatticeSpan ℓ := Iff.rfl

/-- Lattice predicate for a self-similar IFS. -/
def IsLatticeIFS [Fintype ι] (r : ι → ℝ) (s : ℝ) : Prop := (logStepLaw r s).IsLattice

/-- Definitional unfolding of `Dynamics.IsLatticeIFS`. -/
lemma isLatticeIFS_def [Fintype ι] (r : ι → ℝ) (s : ℝ) :
    IsLatticeIFS r s = (logStepLaw r s).IsLattice := rfl

/-- Characterization of `Dynamics.IsLatticeIFS`. -/
@[simp, grind =]
theorem isLatticeIFS_iff [Fintype ι] {r : ι → ℝ} {s : ℝ} :
    IsLatticeIFS r s ↔ ∃ ℓ : ℝ≥0, IsLatticeSpanIFS r s ℓ := Measure.isLattice_iff

/-- Non-lattice predicate for a self-similar IFS. -/
def IsNonLatticeIFS [Fintype ι] (r : ι → ℝ) (s : ℝ) : Prop := ¬ IsLatticeIFS r s

/-- Definitional unfolding of `Dynamics.IsNonLatticeIFS`. -/
lemma isNonLatticeIFS_def [Fintype ι] (r : ι → ℝ) (s : ℝ) :
    IsNonLatticeIFS r s = ¬ IsLatticeIFS r s := rfl

/-- Characterization of `Dynamics.IsNonLatticeIFS`. -/
@[simp, grind =]
theorem isNonLatticeIFS_iff [Fintype ι] {r : ι → ℝ} {s : ℝ} :
    IsNonLatticeIFS r s ↔ ¬ IsLatticeIFS r s := Iff.rfl

private lemma support_map_coe_logStepLaw [Fintype ι] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i)
    (hr1 : ∀ i, r i < 1) (s : ℝ) :
    ((logStepLaw r s).map ((↑) : ℝ≥0 → ℝ)).support =
      Set.range fun i : ι ↦ Real.log (1 / r i) := by
  have hcoe : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  have hmap_eq : (logStepLaw r s).map ((↑) : ℝ≥0 → ℝ) =
      ∑ i : ι, ENNReal.ofReal ((r i) ^ s) • Measure.dirac (Real.log (1 / r i)) := by
    ext A hA
    rw [Measure.map_apply hcoe hA, logStepLaw_def, finset_sum_measure_apply,
      finset_sum_measure_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlog : 0 ≤ Real.log (1 / r i) := (Real.log_pos (one_lt_one_div (hr0 i) (hr1 i))).le
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hA,
      Measure.dirac_apply' _ (hcoe hA)]
    congr 1
    by_cases hmem : Real.log (1 / r i) ∈ A
    · have hmem' : Real.toNNReal (Real.log (1 / r i)) ∈ ((↑) : ℝ≥0 → ℝ) ⁻¹' A := by
        rw [mem_preimage, Real.coe_toNNReal _ hlog]; exact hmem
      rw [indicator_of_mem hmem', indicator_of_mem hmem]; rfl
    · have hmem' : Real.toNNReal (Real.log (1 / r i)) ∉ ((↑) : ℝ≥0 → ℝ) ⁻¹' A := by
        rw [mem_preimage, Real.coe_toNNReal _ hlog]; exact hmem
      rw [indicator_of_notMem hmem', indicator_of_notMem hmem]
  rw [hmap_eq]
  apply Set.Subset.antisymm
  · refine Measure.support_subset_of_isClosed (Set.finite_range _).isClosed ?_
    rw [mem_ae_iff, finset_sum_measure_apply, Finset.sum_eq_zero_iff]
    intro i _
    simp [smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (Set.finite_range _).isClosed.measurableSet.compl]
  · rintro _ ⟨i, rfl⟩
    rw [Measure.mem_support_iff]
    intro hne
    obtain ⟨U, hU_nhds, hU0⟩ := Filter.eventually_smallSets.mp hne
    obtain ⟨V, hVU, hVo, hiV⟩ := _root_.mem_nhds_iff.mp hU_nhds
    have hpos : 0 < ENNReal.ofReal ((r i) ^ s) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hr0 i) s)
    have hle : ENNReal.ofReal ((r i) ^ s) ≤
        (∑ j : ι, ENNReal.ofReal ((r j) ^ s) • Measure.dirac (Real.log (1 / r j))) V := by
      rw [finset_sum_measure_apply]
      have hs := Finset.single_le_sum (f := fun j : ι ↦
        (ENNReal.ofReal ((r j) ^ s) • Measure.dirac (Real.log (1 / r j))) V)
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)
      have hterm : (ENNReal.ofReal ((r i) ^ s) • Measure.dirac (Real.log (1 / r i))) V =
          ENNReal.ofReal ((r i) ^ s) := by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hVo.measurableSet,
          indicator_of_mem hiV, Pi.one_apply, mul_one]
      exact hterm.symm.trans_le hs
    exact hU0 V hVU (hpos.trans_le hle)

/-- An IFS is non-lattice iff the additive subgroup of $\mathbb{R}$ generated by
$\{\log(1/r_i)\}_{i \in \iota}$ is dense. -/
theorem isNonLatticeIFS_iff_dense_addSubgroupClosure [Fintype ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (s : ℝ) :
    IsNonLatticeIFS r s ↔
      Dense (AddSubgroup.closure (Set.range fun i : ι ↦ Real.log (1 / r i)) : Set ℝ) := by
  rw [isNonLatticeIFS_iff, isLatticeIFS_def,
    ← Measure.dense_addSubgroupClosure_support_map_coe_iff, support_map_coe_logStepLaw hr0 hr1 s]

/-- Characterization of `Dynamics.IsLatticeSpanIFS` via `AddSubgroup.zmultiples`. -/
theorem isLatticeSpanIFS_iff_subset_zmultiples [Fintype ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (s : ℝ) (ℓ : ℝ≥0) :
    IsLatticeSpanIFS r s ℓ ↔
      0 < ℓ ∧ AddSubgroup.closure (Set.range fun i : ι ↦ Real.log (1 / r i)) ≤
        AddSubgroup.zmultiples (ℓ : ℝ) := by
  rw [isLatticeSpanIFS_iff]
  constructor
  · intro h; refine ⟨h.pos, (AddSubgroup.closure_le _).mpr ?_⟩
    rintro _ ⟨i, rfl⟩
    have hlog : 0 ≤ Real.log (1 / r i) := (Real.log_pos (one_lt_one_div (hr0 i) (hr1 i))).le
    have hne : logStepLaw r s {Real.toNNReal (Real.log (1 / r i))} ≠ 0 := by
      rw [logStepLaw_def, finset_sum_measure_apply]
      have hs := Finset.single_le_sum (f := fun j : ι ↦ (ENNReal.ofReal ((r j) ^ s) •
          Measure.dirac (Real.toNNReal (Real.log (1 / r j))))
          {Real.toNNReal (Real.log (1 / r i))}) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
      have hterm : (ENNReal.ofReal ((r i) ^ s) •
          Measure.dirac (Real.toNNReal (Real.log (1 / r i))))
          {Real.toNNReal (Real.log (1 / r i))} = ENNReal.ofReal ((r i) ^ s) := by
        simp [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _)]
      rw [hterm] at hs
      have hpos : 0 < ENNReal.ofReal ((r i) ^ s) :=
        ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (hr0 i) s)
      exact (hpos.trans_le hs).ne'
    obtain ⟨n, hn⟩ := h.exists_nat_mul_eq_of_measure_singleton_ne_zero hne
    refine ⟨n, ?_⟩
    have hcoe := congrArg ((↑) : ℝ≥0 → ℝ) hn
    rw [Real.coe_toNNReal _ hlog] at hcoe
    simpa [zsmul_eq_mul] using hcoe
  · rintro ⟨hℓ, hsub⟩
    refine (Measure.isLatticeSpan_iff_ae_mem_zmultiples hℓ).mpr ?_
    rw [ae_iff, logStepLaw_def, finset_sum_measure_apply, Finset.sum_eq_zero_iff]
    intro i _
    have hlog : 0 ≤ Real.log (1 / r i) := (Real.log_pos (one_lt_one_div (hr0 i) (hr1 i))).le
    have hmem : ((Real.toNNReal (Real.log (1 / r i)) : ℝ≥0) : ℝ) ∈
        AddSubgroup.zmultiples (ℓ : ℝ) := by
      rw [Real.coe_toNNReal _ hlog]
      exact hsub (AddSubgroup.subset_closure ⟨i, rfl⟩)
    have hcl : IsClosed (AddSubgroup.zmultiples (ℓ : ℝ) : Set ℝ) := by
      have hset : (AddSubgroup.zmultiples (ℓ : ℝ) : Set ℝ) =
          (· * (ℓ : ℝ)) '' Set.range ((↑) : ℤ → ℝ) := by
        ext x; simp [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul]
      rw [hset]
      exact (Homeomorph.mulRight₀ (ℓ : ℝ) (by exact_mod_cast hℓ.ne')).isClosedMap _
        Real.isClosed_range_intCast
    have hmset : MeasurableSet
        {a : ℝ≥0 | ¬ (a : ℝ) ∈ AddSubgroup.zmultiples (ℓ : ℝ)} :=
      (hcl.measurableSet.preimage NNReal.continuous_coe.measurable).compl
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmset]
    have hnot : Real.toNNReal (Real.log (1 / r i)) ∉
        {a : ℝ≥0 | ¬ (a : ℝ) ∈ AddSubgroup.zmultiples (ℓ : ℝ)} := by
      simpa using hmem
    rw [indicator_of_notMem hnot, mul_zero]

/-- Characterization of `Dynamics.IsLatticeIFS` via `AddSubgroup.zmultiples`. -/
theorem isLatticeIFS_iff_exists_zmultiples [Fintype ι] [Nonempty ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (s : ℝ) :
    IsLatticeIFS r s ↔
      ∃ ℓ : ℝ, 0 < ℓ ∧ AddSubgroup.closure (Set.range fun i : ι ↦ Real.log (1 / r i)) =
        AddSubgroup.zmultiples ℓ := by
  constructor
  · intro hlat
    have hnd :
        ¬ Dense (AddSubgroup.closure (Set.range fun i : ι ↦ Real.log (1 / r i)) : Set ℝ) :=
      fun hd ↦ ((isNonLatticeIFS_iff_dense_addSubgroupClosure hr0 hr1 s).mpr hd) hlat
    let S := AddSubgroup.closure (Set.range fun i : ι ↦ Real.log (1 / r i))
    have hbot : S ≠ ⊥ := fun h ↦ by
      have hi : Real.log (1 / r (Classical.arbitrary ι)) ∈ S :=
        AddSubgroup.subset_closure ⟨Classical.arbitrary ι, rfl⟩
      rw [h] at hi
      exact (Real.log_pos (one_lt_one_div (hr0 _) (hr1 _))).ne' hi
    obtain ⟨ℓ, hℓ⟩ := not_not.mp (mt (S.dense_of_no_min hbot) hnd)
    exact ⟨ℓ, hℓ.1.2, (AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos hℓ).symm⟩
  · rintro ⟨ℓ, hℓ, heq⟩
    exact isLatticeIFS_iff.mpr ⟨⟨ℓ, hℓ.le⟩,
      (isLatticeSpanIFS_iff_subset_zmultiples hr0 hr1 s ⟨ℓ, hℓ.le⟩).mpr
        ⟨hℓ, heq.le⟩⟩

end LatticeDichotomy

/-! ### Section 3: Base Cases and Sharpness Counterexamples -/

section Witnesses

/-- Middle-third Cantor IFS on `Bool`. -/
noncomputable def cantorBoolIFS : Bool → ℝ → ℝ :=
  fun b x ↦ if b then x / 3 + 2 / 3 else x / 3

/-- Middle-third Cantor contraction ratios on `Bool`. -/
noncomputable def cantorRatio : Bool → ℝ := fun _ ↦ 1 / 3

/-- The middle-third Cantor IFS satisfies the Open Set Condition. -/
theorem satisfiesOSC_cantorBoolIFS : SatisfiesOSC cantorBoolIFS := by
  refine ⟨Ioo 0 1, isOpen_Ioo, isBounded_Ioo 0 1, ⟨1 / 2, by norm_num⟩, ?_, ?_⟩
  · rintro b _ ⟨x, hx, rfl⟩
    cases b <;> simp [cantorBoolIFS] <;> constructor <;> linarith [hx.1, hx.2]
  · intro b₁ b₂ hne; cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · refine Set.disjoint_left.mpr ?_; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      simp [cantorBoolIFS] at hyx; linarith [hx.2, hy.1]
    · refine Set.disjoint_left.mpr ?_; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      simp [cantorBoolIFS] at hyx; linarith [hx.1, hy.2]
    · exact absurd rfl hne

/-- Each branch of `Dynamics.cantorBoolIFS` is a $(1/3)$-contracting similarity. -/
lemma isContractingSimilarity_cantorBoolIFS (b : Bool) :
    IsContractingSimilarity (cantorRatio b) (cantorBoolIFS b) :=
  ⟨by norm_num [cantorRatio], by norm_num [cantorRatio], fun x y ↦ by
    cases b <;>
      simp only [cantorBoolIFS, cantorRatio, Real.dist_eq, Bool.false_eq_true, ↓reduceIte]
    · rw [show x / 3 - y / 3 = (1 / 3) * (x - y) by ring, abs_mul, abs_of_pos (by norm_num)]
    · rw [show x / 3 + 2 / 3 - (y / 3 + 2 / 3) = (1 / 3) * (x - y) by ring, abs_mul,
        abs_of_pos (by norm_num)]⟩

/-- The middle-third Cantor IFS satisfies the Strong Open Set Condition on its attractor. -/
theorem satisfiesSOSC_cantorBoolIFS :
    SatisfiesSOSC cantorBoolIFS
      ((isHyperbolicIFSWith_of_isContractingSimilarity
        isContractingSimilarity_cantorBoolIFS).attractor : Set ℝ) :=
  satisfiesSOSC_of_satisfiesOSC isContractingSimilarity_cantorBoolIFS satisfiesOSC_cantorBoolIFS

/-- The middle-third Cantor IFS is lattice with span $\log 3$. -/
theorem isLatticeIFS_cantorRatio (s : ℝ) : IsLatticeIFS cantorRatio s := by
  refine isLatticeIFS_iff.mpr ⟨⟨Real.log 3, (Real.log_pos (by norm_num)).le⟩,
    (isLatticeSpanIFS_iff_subset_zmultiples (fun _ ↦ by norm_num [cantorRatio])
      (fun _ ↦ by norm_num [cantorRatio]) s _).mpr ⟨Real.log_pos (by norm_num), ?_⟩⟩
  rw [AddSubgroup.closure_le]
  rintro _ ⟨_, rfl⟩
  exact ⟨1, by simp [cantorRatio]; rfl⟩

/-- Non-lattice contraction ratios $(1/2, 1/3)$ on `Bool`. -/
noncomputable def twoSlopeRatio : Bool → ℝ := fun b ↦ if b then 1 / 3 else 1 / 2

/-- The $(1/2, 1/3)$ system is non-lattice because $\log 2$ and $\log 3$ are incommensurable. -/
theorem isNonLatticeIFS_twoSlopeRatio (s : ℝ) : IsNonLatticeIFS twoSlopeRatio s := by
  rw [isNonLatticeIFS_iff, isLatticeIFS_iff]
  rintro ⟨ℓ, hℓ⟩
  obtain ⟨hℓ0, hsub⟩ := (isLatticeSpanIFS_iff_subset_zmultiples
    (fun b ↦ by cases b <;> norm_num [twoSlopeRatio])
    (fun b ↦ by cases b <;> norm_num [twoSlopeRatio]) s ℓ).mp hℓ
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (hsub (AddSubgroup.subset_closure ⟨false, rfl⟩))
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (hsub (AddSubgroup.subset_closure ⟨true, rfl⟩))
  simp only [twoSlopeRatio, Bool.false_eq_true, ↓reduceIte, one_div, inv_inv,
    zsmul_eq_mul] at hm hn
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hm_pos : 0 < m := by
    have : (0 : ℝ) < m := pos_of_mul_pos_left (hm.symm ▸ hlog2) (by exact_mod_cast hℓ0.le)
    exact_mod_cast this
  have hn_pos : 0 < n := by
    have : (0 : ℝ) < n := pos_of_mul_pos_left (hn.symm ▸ hlog3) (by exact_mod_cast hℓ0.le)
    exact_mod_cast this
  have heq_log : Real.log ((2 : ℝ) ^ n.toNat) = Real.log ((3 : ℝ) ^ m.toNat) := by
    rw [Real.log_pow, Real.log_pow]
    have h1 : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn_pos.le
    have h2 : ((m.toNat : ℕ) : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg hm_pos.le
    rw [h1, h2, ← hm, ← hn]; ring
  have heq_real : (2 : ℝ) ^ n.toNat = (3 : ℝ) ^ m.toNat :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) heq_log
  have heq_nat : 2 ^ n.toNat = 3 ^ m.toNat := by exact_mod_cast heq_real
  have hdvd : 2 ∣ 3 ^ m.toNat := heq_nat ▸ dvd_pow_self 2 (by omega : n.toNat ≠ 0)
  have h2dvd3 : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow hdvd
  omega

/-- Overlapping two-branch IFS on `Fin 2` with ratio $2/3$ failing the Open Set Condition. -/
noncomputable def overlapFin2IFS : Fin 2 → ℝ → ℝ := fun i x ↦ 2 / 3 * x + (i : ℝ) / 3

/-- Each branch of `Dynamics.overlapFin2IFS` is a $(2/3)$-contracting similarity mapping $[0, 1]$
into $[0, 1]$. -/
lemma isContractingSimilarity_overlapFin2IFS (i : Fin 2) :
    IsContractingSimilarity (2 / 3) (overlapFin2IFS i) :=
  ⟨by norm_num, by norm_num, fun x y ↦ by
    simp only [overlapFin2IFS, Real.dist_eq]
    rw [show (2 : ℝ) / 3 * x + (i : ℝ) / 3 - (2 / 3 * y + (i : ℝ) / 3) =
      2 / 3 * (x - y) by ring, abs_mul, abs_of_pos (by norm_num)]⟩

/-- `Dynamics.overlapFin2IFS` fails the Open Set Condition. -/
theorem not_satisfiesOSC_overlapFin2IFS : ¬ SatisfiesOSC overlapFin2IFS := by
  rintro ⟨U, hU_open, hU_bdd, hU_ne, hU_sub, hU_disj⟩
  obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall 0
  have hvol_lt : volume U < ⊤ :=
    (measure_mono hR).trans_lt (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_lt_top)
  have hvol_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have himg_vol : ∀ i : Fin 2,
      volume (overlapFin2IFS i '' U) = ENNReal.ofReal (2 / 3) * volume U := fun i ↦ by
    simpa [wordMap_singleton] using
      IsContractingSimilarity.volume_wordMap_image isContractingSimilarity_overlapFin2IFS [i] U
  have hsum_le : ∑ i : Fin 2, volume (overlapFin2IFS i '' U) ≤ volume U := by
    rw [← measure_biUnion_finset (fun i _ j _ hij ↦ hU_disj hij)
      fun i _ ↦ (IsContractingSimilarity.isOpen_wordMap_image
        isContractingSimilarity_overlapFin2IFS [i] hU_open).measurableSet]
    exact measure_mono (iUnion₂_subset fun i _ ↦ hU_sub i)
  simp_rw [himg_vol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  have hto := ENNReal.toReal_mono hvol_lt.ne hsum_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by norm_num)] at hto
  have hvr_pos : 0 < (volume U).toReal := ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  linarith

end Witnesses

end Dynamics
