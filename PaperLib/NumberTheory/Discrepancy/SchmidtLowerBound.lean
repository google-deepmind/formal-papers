module

public import PaperLib.NumberTheory.Discrepancy.MeasureDiscrepancy

/-!
# Schmidt's Two-Dimensional $L_\infty$ Discrepancy Lower Bound

Unconditional two-dimensional $L_\infty$ discrepancy lower bounds proved in Lean with standard
axioms via Halász's Riesz-product method over empty dyadic boxes:
* $D_N^*(\mathcal{P}) \ge \frac{1}{8192} \log N$ for every $N \ge 1$ and every $N$-point
  configuration $\mathcal{P}$ in $\mathbb{R}^2$;
* analogous lower bounds for extreme discrepancy, normalized sequence discrepancies, closed
  anchored boxes $[0, t_1] \times [0, t_2] \subseteq [0, 1]^2$, and closed-box measure star and
  rectangular discrepancies `measureStarDiscrepancy` and `measureRectDiscrepancy`.

## Main declarations

* `NumberTheory.Discrepancy.schmidt_lower_bound_linfStarDiscrepancy_two_explicit`,
  `NumberTheory.Discrepancy.schmidt_lower_bound_linfStarDiscrepancy_two`,
  `NumberTheory.Discrepancy.schmidt_lower_bound_linfExtremeDiscrepancy_two`,
  `NumberTheory.Discrepancy.schmidt_lower_bound_seqStarDiscrepancy_two`,
  `NumberTheory.Discrepancy.schmidt_lower_bound_seqExtremeDiscrepancy_two`:
  Schmidt's two-dimensional $L_\infty$ discrepancy lower bounds of order $\log N$ (unnormalized)
  and $(\log N) / N$ (normalized).
* `NumberTheory.Discrepancy.schmidt_lower_bound_closedBox_two`,
  `NumberTheory.Discrepancy.schmidt_lower_bound_measureStarDiscrepancy_two`,
  `NumberTheory.Discrepancy.schmidt_lower_bound_measureRectDiscrepancy_two`:
  closed-box and measure-discrepancy versions of Schmidt's lower bound valid for all point
  configurations in $\mathbb{R}^2$.

## References

* Balázs Maga, *On the approximation of permutons*, arXiv:2605.02298 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal

namespace NumberTheory.Discrepancy

/-! ### 1. Empty Dyadic Boxes and Interior Closed-Box Approximation -/

private def allPositions {d : ℕ} (s : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun i : Fin d ↦ Finset.range (2 ^ (s i))

private lemma card_allPositions {d : ℕ} (s : Fin d → ℕ) :
    (allPositions s).card = 2 ^ (∑ i : Fin d, s i) := by
  simp [allPositions, Fintype.card_piFinset, Finset.prod_pow_eq_pow_sum]

private noncomputable def emptyPositions {d N : ℕ} (P : Fin N → Fin d → ℝ)
    (s : Fin d → ℕ) : Finset (Fin d → ℕ) := by
  classical
  exact (allPositions s).filter fun p ↦
    ∀ k : Fin N, P k ∉ (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox d).toSet

private lemma mem_emptyPositions {d N : ℕ} {P : Fin N → Fin d → ℝ} {s p : Fin d → ℕ} :
    p ∈ emptyPositions P s ↔
      p ∈ allPositions s ∧ ∀ k : Fin N, P k ∉ (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox d).toSet := by
  classical simp [emptyPositions]

private lemma emptyPositions_subset_allPositions {d N : ℕ} (P : Fin N → Fin d → ℝ)
    (s : Fin d → ℕ) : emptyPositions P s ⊆ allPositions s := fun _ hp ↦ (mem_emptyPositions.mp hp).1

private lemma emptyPositions_card_add_ge {d N : ℕ} (P : Fin N → Fin d → ℝ) (s : Fin d → ℕ) :
    2 ^ (∑ i : Fin d, s i) ≤ (emptyPositions P s).card + N := by
  classical
  let pred (p : Fin d → ℕ) : Prop :=
    ∀ k : Fin N, P k ∉ (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox d).toSet
  have hempty_eq : emptyPositions P s = (allPositions s).filter pred := by
    ext p; simp [mem_emptyPositions, pred]
  let hitPos := (allPositions s).filter fun p ↦ ¬ pred p
  have hpart : (emptyPositions P s).card + hitPos.card = (allPositions s).card := by
    rw [hempty_eq]; exact Finset.card_filter_add_card_filter_not pred
  have hhit_le : hitPos.card ≤ N := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have hempty_hit : hitPos = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by simp [hitPos, pred] at hp
      simp [hempty_hit]
    · let pick (p : Fin d → ℕ) : Fin N :=
        if h : ∃ k : Fin N, P k ∈ (⟨s, fun i ↦ (p i : ℤ)⟩ : DyadicBox d).toSet then
          Classical.choose h
        else ⟨0, hNpos⟩
      have hinj : Set.InjOn pick (hitPos : Set (Fin d → ℕ)) := by
        intro p₁ hp₁ p₂ hp₂ hEq
        have h1 : ∃ k : Fin N, P k ∈ (⟨s, fun i ↦ (p₁ i : ℤ)⟩ : DyadicBox d).toSet := by
          have := (Finset.mem_filter.mp hp₁).2; dsimp only [pred] at this; push Not at this
          exact this
        have h2 : ∃ k : Fin N, P k ∈ (⟨s, fun i ↦ (p₂ i : ℤ)⟩ : DyadicBox d).toSet := by
          have := (Finset.mem_filter.mp hp₂).2; dsimp only [pred] at this; push Not at this
          exact this
        have hk1 : P (pick p₁) ∈ (⟨s, fun i ↦ (p₁ i : ℤ)⟩ : DyadicBox d).toSet := by
          simpa only [pick, h1, ↓reduceDIte] using Classical.choose_spec h1
        have hk2 : P (pick p₂) ∈ (⟨s, fun i ↦ (p₂ i : ℤ)⟩ : DyadicBox d).toSet := by
          simpa only [pick, h2, ↓reduceDIte] using Classical.choose_spec h2
        rw [← hEq] at hk2
        ext i; by_contra hne
        exact Set.disjoint_left.mp
          (disjoint_dyadicInterval1D_of_ne (ℓ := (s i : ℤ))
            (show (p₁ i : ℤ) ≠ (p₂ i : ℤ) from by exact_mod_cast hne))
          (DyadicBox.mem_toSet.mp hk1 i) (DyadicBox.mem_toSet.mp hk2 i)
      simpa using Finset.card_le_card_of_injOn pick (fun _ _ ↦ Finset.mem_univ _) hinj
  rw [card_allPositions] at hpart; omega

private lemma tendsto_closedBox_discrepancy_axisBox {d N : ℕ} (P : Fin N → Fin d → ℝ)
    (μ : Measure (Fin d → ℝ)) {t : Fin d → ℝ} (_ht : t ∈ Set.Icc (0 : Fin d → ℝ) 1)
    (hpos : ∀ i, 0 < t i) (hfin : μ (axisBox 0 t) ≠ ⊤) :
    Filter.Tendsto (fun m : ℕ ↦
      |((Finset.univ.filter fun k ↦ P k ∈
          Set.Icc (0 : Fin d → ℝ) (fun i ↦ max 0 (t i - 1 / ((m : ℝ) + 1)))).card : ℝ) / (N : ℝ) -
        μ.real (Set.Icc (0 : Fin d → ℝ) (fun i ↦ max 0 (t i - 1 / ((m : ℝ) + 1))))|)
      Filter.atTop
      (nhds |(pointCount P (axisBox 0 t) : ℝ) / (N : ℝ) - μ.real (axisBox 0 t)|) := by
  let u (m : ℕ) : Fin d → ℝ := fun i ↦ max 0 (t i - 1 / ((m : ℝ) + 1))
  let B (m : ℕ) : Set (Fin d → ℝ) := Set.Icc (0 : Fin d → ℝ) (u m)
  have hB_mono : Monotone B := by
    intro m₁ m₂ hm z hz
    refine ⟨hz.1, fun i ↦ (hz.2 i).trans (max_le_max_left 0 ?_)⟩
    have hle : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    linarith
  have hB_sub (m : ℕ) : B m ⊆ axisBox 0 t := by
    intro z hz; rw [mem_axisBox]
    intro i; refine ⟨hz.1 i, (hz.2 i).trans_lt ?_⟩
    have hpos_m : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact max_lt (hpos i) (by linarith)
  have hUnion : (⋃ m : ℕ, B m) = axisBox 0 t := by
    apply Set.Subset.antisymm (Set.iUnion_subset hB_sub)
    intro z hz; rw [mem_axisBox] at hz
    choose m_of hm_of using fun i : Fin d ↦
      exists_nat_one_div_lt (sub_pos.mpr (hz i).2)
    let M : ℕ := Finset.univ.sup m_of
    refine Set.mem_iUnion.mpr ⟨M, fun i ↦ (hz i).1, fun i ↦ ?_⟩
    have hleM : m_of i ≤ M := Finset.le_sup (Finset.mem_univ i)
    have hdiv : 1 / ((M : ℝ) + 1) ≤ 1 / ((m_of i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hleM 1)
    exact le_trans (by linarith [hm_of i]) (le_max_right 0 _)
  have hμ_tendsto : Filter.Tendsto (fun m ↦ μ.real (B m)) Filter.atTop
      (nhds (μ.real (axisBox 0 t))) := by
    have hm := hUnion ▸ MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hB_mono
    simp_rw [measureReal_def]
    exact (ENNReal.tendsto_toReal hfin).comp hm
  have hcnt_ev : ∀ᶠ m in Filter.atTop,
      (Finset.univ.filter fun k ↦ P k ∈ B m).card = pointCount P (axisBox 0 t) := by
    classical
    let S : Finset (Fin N) := Finset.univ.filter fun k ↦ P k ∈ axisBox 0 t
    have hex : ∀ k ∈ S, ∃ m : ℕ, P k ∈ B m := fun k hk ↦
      Set.mem_iUnion.mp (hUnion.symm ▸ (Finset.mem_filter.mp hk).2)
    choose m_pt hm_pt using hex
    let M₀ : ℕ := S.attach.sup fun k ↦ m_pt k.val k.property
    refine Filter.eventually_atTop.mpr ⟨M₀, fun m hm ↦ ?_⟩
    rw [pointCount_eq_card_filter]
    congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ hB_sub m h, fun h ↦ ?_⟩
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩
    have hle : m_pt k hkS ≤ M₀ := Finset.le_sup (f := fun x : {x // x ∈ S} ↦ m_pt x.val x.property)
      (Finset.mem_attach S ⟨k, hkS⟩)
    exact hB_mono (hle.trans hm) (hm_pt k hkS)
  have hcnt_tendsto : Filter.Tendsto
      (fun m ↦ ((Finset.univ.filter fun k ↦ P k ∈ B m).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds ((pointCount P (axisBox 0 t) : ℝ) / (N : ℝ))) :=
    tendsto_const_nhds.congr' (hcnt_ev.mono fun m hm ↦ by dsimp only; rw [hm])
  exact (hcnt_tendsto.sub hμ_tendsto).abs

private lemma volume_real_Icc_zero {d : ℕ} {t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i) :
    volume.real (Set.Icc (0 : Fin d → ℝ) t) = ∏ i : Fin d, t i := by
  have hpi : Set.Icc (0 : Fin d → ℝ) t = Set.pi Set.univ fun i ↦ Set.Icc (0 : ℝ) (t i) := by
    ext z; simp [Pi.le_def]
  rw [hpi, measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (ht i)]

/-! ### 2. 2D Haar Wavelet Products and Halász's Riesz Product (Schmidt 1972) -/

private lemma dyadicInterval1D_subset_div {a b : ℕ} (hab : a ≤ b) (p : ℕ) :
    dyadicInterval1D (b : ℤ) (p : ℤ) ⊆
      dyadicInterval1D (a : ℤ) ((p / 2 ^ (b - a) : ℕ) : ℤ) := by
  intro x hx; rw [mem_dyadicInterval1D] at hx ⊢
  set q : ℕ := p / 2 ^ (b - a)
  set rem : ℕ := p % 2 ^ (b - a)
  have hdiv : 2 ^ (b - a) * q + rem = p := Nat.div_add_mod p (2 ^ (b - a))
  have hrem : rem < 2 ^ (b - a) := Nat.mod_lt p (by positivity)
  have hp_ge : 2 ^ (b - a) * q ≤ p := by omega
  have hp_le : p + 1 ≤ 2 ^ (b - a) * (q + 1) := by
    calc p + 1 = 2 ^ (b - a) * q + (rem + 1) := by omega
      _ ≤ 2 ^ (b - a) * q + 2 ^ (b - a) := Nat.add_le_add_left hrem _
      _ = 2 ^ (b - a) * (q + 1) := by ring
  have hpow : ((2 ^ (b - a) : ℕ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) = (2 : ℝ) ^ (-(a : ℤ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 1; omega
  have hb_pos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := zpow_pos two_pos _
  have h1 : (q : ℝ) * (2 : ℝ) ^ (-(a : ℤ)) ≤ (p : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
    rw [← hpow, ← mul_assoc, mul_comm (q : ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp_ge) hb_pos.le
  have h2 : ((p : ℝ) + 1) * (2 : ℝ) ^ (-(b : ℤ)) ≤ ((q : ℝ) + 1) * (2 : ℝ) ^ (-(a : ℤ)) := by
    rw [← hpow, ← mul_assoc, mul_comm ((q : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp_le) hb_pos.le
  exact ⟨h1.trans hx.1, hx.2.trans_le h2⟩

private lemma haar1D_const_on_finer {a b : ℕ} (hab : a < b) (q p : ℕ) {x : ℝ}
    (hx : x ∈ dyadicInterval1D (b : ℤ) (p : ℤ)) :
    haar1D (a + 1) q x = haar1D (a + 1) q ((p : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) := by
  have hleft : (p : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) ∈ dyadicInterval1D (b : ℤ) (p : ℤ) := by
    rw [mem_dyadicInterval1D]; refine ⟨by push_cast; rfl, ?_⟩
    have : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := zpow_pos two_pos _
    push_cast; nlinarith
  have hle : (a : ℤ) + 1 ≤ (b : ℤ) := by omega
  have hind (r : ℤ) :
      (dyadicInterval1D ((a : ℤ) + 1) r).indicator (1 : ℝ → ℝ) x =
        (dyadicInterval1D ((a : ℤ) + 1) r).indicator (1 : ℝ → ℝ)
          ((p : ℝ) * (2 : ℝ) ^ (-(b : ℤ))) := by
    rcases dyadicInterval1D_subset_or_disjoint (a := r) (a' := (p : ℤ)) hle with hsub | hdisj
    · rw [Set.indicator_of_mem (hsub hx), Set.indicator_of_mem (hsub hleft), Pi.one_apply,
        Pi.one_apply]
    · rw [Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hx),
        Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hleft)]
  rw [haar1D_succ, haar1D_succ, hind (2 * (q : ℤ)), hind (2 * (q : ℤ) + 1)]

private noncomputable def dyadicPosOf {d : ℕ} (s : Fin d → ℕ) (y : Fin d → ℝ) : Fin d → ℕ :=
  fun i ↦ ⌊y i * (2 : ℝ) ^ (s i)⌋₊

private lemma dyadicPosOf_mem_and_toSet {d : ℕ} (s : Fin d → ℕ) {y : Fin d → ℝ}
    (hy : y ∈ unitCube d) :
    dyadicPosOf s y ∈ allPositions s ∧
      y ∈ (⟨s, fun i ↦ (dyadicPosOf s y i : ℤ)⟩ : DyadicBox d).toSet := by
  refine ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_,
    DyadicBox.mem_toSet.mpr fun i ↦ ?_⟩
  · have hyi := mem_unitCube.mp hy i
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (s i) := by positivity
    rw [dyadicPosOf, Nat.floor_lt (mul_nonneg hyi.1 h2pos.le)]
    simpa using mul_lt_mul_of_pos_right hyi.2 h2pos
  · have hyi := mem_unitCube.mp hy i
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (s i) := by positivity
    rw [mem_dyadicInterval1D, zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_le_iff₀ h2pos, lt_div_iff₀ h2pos]
    exact ⟨Nat.floor_le (mul_nonneg hyi.1 h2pos.le), Nat.lt_floor_add_one _⟩

private lemma dyadicPosOf_coarse_eq_div {a b : ℕ} (hab : a ≤ b) {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ⌊t * (2 : ℝ) ^ a⌋₊ = ⌊t * (2 : ℝ) ^ b⌋₊ / 2 ^ (b - a) := by
  have hmem_a : t ∈ dyadicInterval1D (a : ℤ) (⌊t * (2 : ℝ) ^ a⌋₊ : ℤ) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
    rw [mem_dyadicInterval1D, zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_le_iff₀ h2pos, lt_div_iff₀ h2pos]
    exact ⟨Nat.floor_le (mul_nonneg ht.1 h2pos.le), Nat.lt_floor_add_one _⟩
  have hmem_b : t ∈ dyadicInterval1D (b : ℤ) (⌊t * (2 : ℝ) ^ b⌋₊ : ℤ) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    rw [mem_dyadicInterval1D, zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_le_iff₀ h2pos, lt_div_iff₀ h2pos]
    exact ⟨Nat.floor_le (mul_nonneg ht.1 h2pos.le), Nat.lt_floor_add_one _⟩
  have hmem_div := dyadicInterval1D_subset_div hab ⌊t * (2 : ℝ) ^ b⌋₊ hmem_b
  by_contra hne
  exact Set.disjoint_left.mp
    (disjoint_dyadicInterval1D_of_ne (ℓ := (a : ℤ)) (by exact_mod_cast hne)) hmem_a hmem_div

private lemma sum_haarPacket_apply_of_mem {d : ℕ} (s : Fin d → ℕ) {E : Finset (Fin d → ℕ)}
    (_hE : E ⊆ allPositions s) (σ : (Fin d → ℕ) → ℝ) {y : Fin d → ℝ} (hy : y ∈ unitCube d) :
    ∑ p ∈ E, σ p * (⟨fun i ↦ s i + 1, p⟩ : HaarIndex d).haarFun y =
      if dyadicPosOf s y ∈ E then
        σ (dyadicPosOf s y) * (⟨fun i ↦ s i + 1, dyadicPosOf s y⟩ : HaarIndex d).haarFun y
      else 0 := by
  classical
  have hy_pos := (dyadicPosOf_mem_and_toSet s hy).2
  have hzero_of_ne {p : Fin d → ℕ} (hpne : p ≠ dyadicPosOf s y) :
      σ p * (⟨fun i ↦ s i + 1, p⟩ : HaarIndex d).haarFun y = 0 := by
    have ⟨i, hi⟩ : ∃ i, p i ≠ dyadicPosOf s y i := by
      by_contra hall; push Not at hall; exact hpne (funext hall)
    have hnot : y i ∉ dyadicInterval1D (s i : ℤ) (p i : ℤ) := fun hpi ↦
      Set.disjoint_left.mp
        (disjoint_dyadicInterval1D_of_ne (ℓ := (s i : ℤ))
          (show (p i : ℤ) ≠ (dyadicPosOf s y i : ℤ) from by exact_mod_cast hi))
        hpi (DyadicBox.mem_toSet.mp hy_pos i)
    rw [HaarIndex.haarFun_def,
      Finset.prod_eq_zero (Finset.mem_univ i) (haar1D_succ_eq_zero_of_notMem hnot), mul_zero]
  split_ifs with hmem
  · exact Finset.sum_eq_single (dyadicPosOf s y) (fun _ _ hpne ↦ hzero_of_ne hpne)
      fun hnot ↦ (hnot hmem).elim
  · exact Finset.sum_eq_zero fun _ hp ↦ hzero_of_ne fun hEq ↦ hmem (hEq ▸ hp)

private lemma sum_haarPacket_apply_of_notMem {d : ℕ} (s : Fin d → ℕ) {E : Finset (Fin d → ℕ)}
    (hE : E ⊆ allPositions s) (σ : (Fin d → ℕ) → ℝ) {y : Fin d → ℝ} (hy : y ∉ unitCube d) :
    ∑ p ∈ E, σ p * (⟨fun i ↦ s i + 1, p⟩ : HaarIndex d).haarFun y = 0 := by
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hIn : (⟨fun i ↦ s i + 1, p⟩ : HaarIndex d).InUnitCube := fun i ↦ by
    change p i < haarPosBound (s i + 1); rw [haarPosBound_succ]
    exact Finset.mem_range.mp (Fintype.mem_piFinset.mp (hE hp) i)
  rw [HaarIndex.haarFun_eq_zero_of_notMem_unitCube hIn hy, mul_zero]

private def IsEmptyBoxHaarSum {N : ℕ} (P : Fin N → Fin 2 → ℝ) (s : Fin 2 → ℕ)
    (F : (Fin 2 → ℝ) → ℝ) : Prop :=
  ∃ σ : (Fin 2 → ℕ) → ℝ, (∀ p ∈ emptyPositions P s, |σ p| ≤ 1) ∧
    ∀ y, F y = ∑ p ∈ emptyPositions P s, σ p * (⟨fun i ↦ s i + 1, p⟩ : HaarIndex 2).haarFun y

private lemma IsEmptyBoxHaarSum.abs_le_one {N : ℕ} {P : Fin N → Fin 2 → ℝ} {s : Fin 2 → ℕ}
    {F : (Fin 2 → ℝ) → ℝ} (hF : IsEmptyBoxHaarSum P s F) (y : Fin 2 → ℝ) : |F y| ≤ 1 := by
  obtain ⟨σ, hσ, hEq⟩ := hF; rw [hEq y]
  by_cases hy : y ∈ unitCube 2
  · rw [sum_haarPacket_apply_of_mem s (emptyPositions_subset_allPositions P s) σ hy]
    split_ifs with hmem
    · rw [abs_mul]
      exact (mul_le_mul (hσ _ hmem) (HaarIndex.abs_haarFun_le_one _ y)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · simp
  · rw [sum_haarPacket_apply_of_notMem s (emptyPositions_subset_allPositions P s) σ hy, abs_zero]
    exact zero_le_one

private lemma IsEmptyBoxHaarSum.measurable {N : ℕ} {P : Fin N → Fin 2 → ℝ} {s : Fin 2 → ℕ}
    {F : (Fin 2 → ℝ) → ℝ} (hF : IsEmptyBoxHaarSum P s F) : Measurable F := by
  obtain ⟨σ, _, hEq⟩ := hF
  rw [show F = fun y ↦ ∑ p ∈ emptyPositions P s,
      σ p * (⟨fun i ↦ s i + 1, p⟩ : HaarIndex 2).haarFun y from funext hEq]
  exact Finset.measurable_sum _ fun p _ ↦
    measurable_const.mul (HaarIndex.measurable_haarFun _)

private lemma IsEmptyBoxHaarSum.setIntegral_eq_zero {N : ℕ} {P : Fin N → Fin 2 → ℝ}
    {s : Fin 2 → ℕ} {F : (Fin 2 → ℝ) → ℝ} (hF : IsEmptyBoxHaarSum P s F) :
    ∫ y in unitCube 2, F y = 0 := by
  obtain ⟨σ, _, hEq⟩ := hF
  rw [show F = fun y ↦ ∑ p ∈ emptyPositions P s,
      σ p * (⟨fun i ↦ s i + 1, p⟩ : HaarIndex 2).haarFun y from funext hEq]
  have hint (p : Fin 2 → ℕ) :
      IntegrableOn (fun y ↦ σ p * (⟨fun i ↦ s i + 1, p⟩ : HaarIndex 2).haarFun y)
        (unitCube 2) volume := by
    refine (IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
      (HaarIndex.measurable_haarFun _).aestronglyMeasurable 1 ?_).const_mul (σ p)
    filter_upwards with y; rw [Real.norm_eq_abs]; exact HaarIndex.abs_haarFun_le_one _ y
  rw [integral_finsetSum _ fun p _ ↦ hint p]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hIn : (⟨fun i ↦ s i + 1, p⟩ : HaarIndex 2).InUnitCube := fun i ↦ by
    change p i < haarPosBound (s i + 1); rw [haarPosBound_succ]
    exact Finset.mem_range.mp (Fintype.mem_piFinset.mp (mem_emptyPositions.mp hp).1 i)
  have hord : 1 ≤ (⟨fun i ↦ s i + 1, p⟩ : HaarIndex 2).totalOrder := by
    simp [HaarIndex.totalOrder_def, Fin.sum_univ_two]; omega
  rw [integral_const_mul, setIntegral_haarFun_eq_zero hIn hord, mul_zero]

private lemma integrableOn_localDiscrepancy_zero {d N : ℕ} (P : Fin N → Fin d → ℝ) :
    IntegrableOn (fun y ↦ localDiscrepancy P (axisBox 0 y)) (unitCube d) volume ∧
      AEStronglyMeasurable (fun y ↦ localDiscrepancy P (axisBox 0 y))
        (volume.restrict (unitCube d)) := by
  let g (y : Fin d → ℝ) : ℝ :=
    (∑ k : Fin N, ∏ i : Fin d, (Set.Ico (0 : ℝ) (y i)).indicator (1 : ℝ → ℝ) (P k i)) -
      (N : ℝ) * ∏ i : Fin d, y i
  have hg_meas : Measurable g := by
    refine (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_prod _ fun i _ ↦ ?_).sub
      (measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i))
    have hfun : (fun t : ℝ ↦ (Set.Ico (0 : ℝ) t).indicator (1 : ℝ → ℝ) (P k i)) =
        if 0 ≤ P k i then (Set.Ioi (P k i)).indicator (fun _ ↦ (1 : ℝ)) else fun _ ↦ 0 := by
      ext t; split_ifs with h0
      · by_cases hpt : P k i < t <;> simp [Set.mem_Ico, Set.mem_Ioi, h0, hpt]
      · simp [Set.mem_Ico, h0]
    rw [show (fun y : Fin d → ℝ ↦ (Set.Ico (0 : ℝ) (y i)).indicator (1 : ℝ → ℝ) (P k i)) =
        (fun t : ℝ ↦ (Set.Ico (0 : ℝ) t).indicator (1 : ℝ → ℝ) (P k i)) ∘ (fun y ↦ y i) from rfl,
      hfun]
    split_ifs
    · exact (measurable_const.indicator measurableSet_Ioi).comp (measurable_pi_apply i)
    · exact measurable_const
  have hfm : AEStronglyMeasurable (fun y ↦ localDiscrepancy P (axisBox 0 y))
      (volume.restrict (unitCube d)) :=
    hg_meas.aestronglyMeasurable.congr ((ae_restrict_mem (measurableSet_unitCube d)).mono
      fun y hy ↦ by
        dsimp only [g]
        rw [localDiscrepancy_def, volume_real_axisBox_zero fun i ↦ (mem_unitCube.mp hy i).1,
          cast_pointCount_eq_sum_indicator, axisBox_def]
        simp only [Pi.zero_apply]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : P k ∈ Set.pi Set.univ fun i ↦ Set.Ico (0 : ℝ) (y i)
        · rw [Set.indicator_of_mem hk, Pi.one_apply]
          exact Finset.prod_eq_one fun i _ ↦ by
            rw [Set.indicator_of_mem (hk i (Set.mem_univ i)), Pi.one_apply]
        · rw [Set.indicator_of_notMem hk]; simp only [Set.mem_pi, Set.mem_univ, true_implies,
            not_forall] at hk
          obtain ⟨i, hi⟩ := hk
          exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _))
  refine ⟨IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
    hfm (N : ℝ) ?_, hfm⟩
  filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with y hy
  rw [Real.norm_eq_abs]
  exact abs_localDiscrepancy_le P (by
    rw [volume_real_axisBox_zero fun i ↦ (mem_unitCube.mp hy i).1]
    exact Finset.prod_le_one₀ (fun i _ ↦ (mem_unitCube.mp hy i).1)
      fun i _ ↦ (mem_unitCube.mp hy i).2.le)

private lemma haarInner_localDiscrepancy_zero_two {N : ℕ} (P : Fin N → Fin 2 → ℝ)
    {s p : Fin 2 → ℕ} (hp : p ∈ emptyPositions P s) :
    haarInner (fun y ↦ localDiscrepancy P (axisBox 0 y)) ⟨fun i ↦ s i + 1, p⟩ =
      -((N : ℝ) / 16 * (2 : ℝ) ^ (-2 * ((s 0 + s 1 : ℕ) : ℤ))) := by
  have hp_mem := mem_emptyPositions.mp hp
  have hp_lt (i : Fin 2) : p i < 2 ^ (s i) :=
    Finset.mem_range.mp (Fintype.mem_piFinset.mp hp_mem.1 i)
  have hx0 (i : Fin 2) : (0 : ℝ) ≤ (p i : ℝ) * (2 : ℝ) ^ (-(s i : ℤ)) :=
    mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg zero_le_two _)
  rw [haarInner_localDiscrepancy_axisBox_eq P 0 hp_lt hx0 hp_mem.2, Fin.prod_univ_two]
  have hpow : (2 : ℝ) ^ (-2 * (s 0 : ℤ) - 2) * (2 : ℝ) ^ (-2 * (s 1 : ℤ) - 2) =
      (1 / 16 : ℝ) * (2 : ℝ) ^ (-2 * ((s 0 + s 1 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ two_ne_zero,
      show (-2 : ℤ) * (s 0 : ℤ) - 2 + (-2 * (s 1 : ℤ) - 2) =
        (-4 : ℤ) + (-2 * ((s 0 + s 1 : ℕ) : ℤ)) by push_cast; ring,
      zpow_add₀ two_ne_zero, show (2 : ℝ) ^ (-4 : ℤ) = 1 / 16 by norm_num]
  rw [hpow]; norm_num; ring

private lemma IsEmptyBoxHaarSum.abs_integral_localDiscrepancy_mul_le {N : ℕ}
    {P : Fin N → Fin 2 → ℝ} {s : Fin 2 → ℕ} {F : (Fin 2 → ℝ) → ℝ}
    (hF : IsEmptyBoxHaarSum P s F) :
    |∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) * F y| ≤
      (N : ℝ) / 16 * (2 : ℝ) ^ (-((s 0 + s 1 : ℕ) : ℤ)) := by
  obtain ⟨σ, hσ, hEq⟩ := hF
  have hΔ := integrableOn_localDiscrepancy_zero P
  have hint (p : Fin 2 → ℕ) :
      IntegrableOn
        (fun y ↦ σ p * (localDiscrepancy P (axisBox 0 y) *
          (⟨fun i ↦ s i + 1, p⟩ : HaarIndex 2).haarFun y))
        (unitCube 2) volume := by
    refine (IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
      (hΔ.2.mul (HaarIndex.measurable_haarFun _).aestronglyMeasurable) (N : ℝ) ?_).const_mul (σ p)
    filter_upwards [ae_restrict_mem (measurableSet_unitCube 2)] with y hy
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |localDiscrepancy P (axisBox 0 y)| ≤ (N : ℝ) :=
      abs_localDiscrepancy_le P (by
        rw [volume_real_axisBox_zero fun i ↦ (mem_unitCube.mp hy i).1]
        exact Finset.prod_le_one₀ (fun i _ ↦ (mem_unitCube.mp hy i).1)
          fun i _ ↦ (mem_unitCube.mp hy i).2.le)
    exact (mul_le_mul h1 (HaarIndex.abs_haarFun_le_one _ y)
      (abs_nonneg _) (Nat.cast_nonneg N)).trans_eq (mul_one _)
  have hfun : (fun y ↦ localDiscrepancy P (axisBox 0 y) * F y) =
      fun y ↦ ∑ p ∈ emptyPositions P s,
        σ p * (localDiscrepancy P (axisBox 0 y) *
          (⟨fun i ↦ s i + 1, p⟩ : HaarIndex 2).haarFun y) := by
    ext y; rw [hEq y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hfun, integral_finsetSum _ fun p _ ↦ hint p]
  set m : ℕ := s 0 + s 1
  have hterm_nonneg : 0 ≤ (N : ℝ) / 16 * (2 : ℝ) ^ (-2 * (m : ℤ)) :=
    mul_nonneg (by positivity) (zpow_nonneg zero_le_two _)
  calc |∑ p ∈ emptyPositions P s, ∫ y in unitCube 2,
          σ p * (localDiscrepancy P (axisBox 0 y) *
            (⟨fun i ↦ s i + 1, p⟩ : HaarIndex 2).haarFun y)|
      ≤ ∑ p ∈ emptyPositions P s, |∫ y in unitCube 2,
          σ p * (localDiscrepancy P (axisBox 0 y) *
            (⟨fun i ↦ s i + 1, p⟩ : HaarIndex 2).haarFun y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ emptyPositions P s, (N : ℝ) / 16 * (2 : ℝ) ^ (-2 * (m : ℤ)) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rw [integral_const_mul, ← haarInner_def, haarInner_localDiscrepancy_zero_two P hp,
          abs_mul, abs_neg, abs_of_nonneg hterm_nonneg]
        exact (mul_le_mul_of_nonneg_right (hσ p hp) hterm_nonneg).trans_eq (one_mul _)
    _ = ((emptyPositions P s).card : ℝ) * ((N : ℝ) / 16 * (2 : ℝ) ^ (-2 * (m : ℤ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ m * ((N : ℝ) / 16 * (2 : ℝ) ^ (-2 * (m : ℤ))) := by
        have hcard : (emptyPositions P s).card ≤ 2 ^ m :=
          (Finset.card_le_card (emptyPositions_subset_allPositions P s)).trans_eq
            (by simp [card_allPositions, Fin.sum_univ_two, m])
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hterm_nonneg
    _ = (N : ℝ) / 16 * (2 : ℝ) ^ (-(m : ℤ)) := by
        rw [← zpow_natCast, mul_comm ((2 : ℝ) ^ (m : ℤ)), mul_assoc, ← zpow_add₀ two_ne_zero]
        congr 2; ring

private lemma isEmptyBoxHaarSum_mul {N a₀ b₀ a₁ b₁ : ℕ} {P : Fin N → Fin 2 → ℝ}
    (h0 : a₀ < b₀) (h1 : a₁ < b₁) {F₁ F₂ : (Fin 2 → ℝ) → ℝ}
    (hF₁ : IsEmptyBoxHaarSum P ![a₀, b₁] F₁) (hF₂ : IsEmptyBoxHaarSum P ![b₀, a₁] F₂) :
    IsEmptyBoxHaarSum P ![b₀, b₁] (fun y ↦ F₁ y * F₂ y) := by
  classical
  obtain ⟨σ₁, hσ₁, hEq₁⟩ := hF₁
  obtain ⟨σ₂, hσ₂, hEq₂⟩ := hF₂
  let p₁_of (p : Fin 2 → ℕ) : Fin 2 → ℕ := ![p 0 / 2 ^ (b₀ - a₀), p 1]
  let p₂_of (p : Fin 2 → ℕ) : Fin 2 → ℕ := ![p 0, p 1 / 2 ^ (b₁ - a₁)]
  let σ (p : Fin 2 → ℕ) : ℝ :=
    if p₁_of p ∈ emptyPositions P ![a₀, b₁] ∧ p₂_of p ∈ emptyPositions P ![b₀, a₁] then
      σ₁ (p₁_of p) * σ₂ (p₂_of p) *
        haar1D (a₀ + 1) (p₁_of p 0) ((p 0 : ℝ) * (2 : ℝ) ^ (-(b₀ : ℤ))) *
        haar1D (a₁ + 1) (p₂_of p 1) ((p 1 : ℝ) * (2 : ℝ) ^ (-(b₁ : ℤ)))
    else 0
  refine ⟨σ, fun p _ ↦ ?_, fun y ↦ ?_⟩
  · dsimp only [σ]; split_ifs with hmem
    · rw [abs_mul, abs_mul, abs_mul]
      have h_ab : |σ₁ (p₁_of p)| * |σ₂ (p₂_of p)| ≤ 1 :=
        (mul_le_mul (hσ₁ _ hmem.1) (hσ₂ _ hmem.2) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h_abc : |σ₁ (p₁_of p)| * |σ₂ (p₂_of p)| *
          |haar1D (a₀ + 1) (p₁_of p 0) ((p 0 : ℝ) * (2 : ℝ) ^ (-(b₀ : ℤ)))| ≤ 1 :=
        (mul_le_mul h_ab (abs_haar1D_le_one _ _ _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul h_abc (abs_haar1D_le_one _ _ _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
    · simp
  · dsimp only; rw [hEq₁ y, hEq₂ y]
    by_cases hy : y ∈ unitCube 2
    · rw [sum_haarPacket_apply_of_mem ![a₀, b₁] (emptyPositions_subset_allPositions P _) σ₁ hy,
        sum_haarPacket_apply_of_mem ![b₀, a₁] (emptyPositions_subset_allPositions P _) σ₂ hy,
        sum_haarPacket_apply_of_mem ![b₀, b₁] (emptyPositions_subset_allPositions P _) σ hy]
      set p := dyadicPosOf ![b₀, b₁] y
      have hp_box := dyadicPosOf_mem_and_toSet ![b₀, b₁] hy
      have hp₁_eq : dyadicPosOf ![a₀, b₁] y = p₁_of p := by
        ext i; fin_cases i
        · simpa [dyadicPosOf, p₁_of, p] using
            dyadicPosOf_coarse_eq_div h0.le (mem_unitCube.mp hy 0)
        · rfl
      have hp₂_eq : dyadicPosOf ![b₀, a₁] y = p₂_of p := by
        ext i; fin_cases i
        · rfl
        · simpa [dyadicPosOf, p₂_of, p] using
            dyadicPosOf_coarse_eq_div h1.le (mem_unitCube.mp hy 1)
      rw [hp₁_eq, hp₂_eq]
      by_cases h1_emp : p₁_of p ∈ emptyPositions P ![a₀, b₁] <;>
        by_cases h2_emp : p₂_of p ∈ emptyPositions P ![b₀, a₁]
      · have hp_emp : p ∈ emptyPositions P ![b₀, b₁] := by
          refine mem_emptyPositions.mpr ⟨hp_box.1, fun k hk ↦ (mem_emptyPositions.mp h1_emp).2 k ?_⟩
          rw [DyadicBox.mem_toSet] at hk ⊢; intro i; fin_cases i
          · exact dyadicInterval1D_subset_div h0.le (p 0) (hk 0)
          · exact hk 1
        simp only [h1_emp, h2_emp, hp_emp, and_self, ↓reduceIte, σ, HaarIndex.haarFun_def,
          Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hc0 := haar1D_const_on_finer h0 (p₁_of p 0) (p 0)
          (DyadicBox.mem_toSet.mp hp_box.2 0)
        have hc1 := haar1D_const_on_finer h1 (p₂_of p 1) (p 1)
          (DyadicBox.mem_toSet.mp hp_box.2 1)
        rw [hc0, hc1]
        dsimp only [p₁_of, p₂_of]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; ring
      all_goals simp only [h1_emp, h2_emp, and_false, false_and, ↓reduceIte, σ, zero_mul,
        mul_zero, ite_self]
    · rw [sum_haarPacket_apply_of_notMem _ (emptyPositions_subset_allPositions P _) σ₁ hy,
        sum_haarPacket_apply_of_notMem _ (emptyPositions_subset_allPositions P _) σ hy, zero_mul]

private noncomputable def rieszFactor {N : ℕ} (P : Fin N → Fin 2 → ℝ) (r k : ℕ)
    (y : Fin 2 → ℝ) : ℝ :=
  ∑ p ∈ emptyPositions P ![k, r + 1 - k],
    (⟨fun i ↦ ![k, r + 1 - k] i + 1, p⟩ : HaarIndex 2).haarFun y

private lemma isEmptyBoxHaarSum_rieszFactor {N : ℕ} (P : Fin N → Fin 2 → ℝ) (r k : ℕ) :
    IsEmptyBoxHaarSum P ![k, r + 1 - k] (rieszFactor P r k) :=
  ⟨fun _ ↦ 1, fun _ _ ↦ by norm_num, fun y ↦ by simp [rieszFactor]⟩

private lemma isEmptyBoxHaarSum_prod_rieszFactor {N r : ℕ} (P : Fin N → Fin 2 → ℝ) :
    ∀ (A : Finset ℕ) (hA : A.Nonempty), (∀ k ∈ A, k ∈ Finset.Icc 1 r) →
      IsEmptyBoxHaarSum P ![A.max' hA, r + 1 - A.min' hA]
        (fun y ↦ ∏ k ∈ A, rieszFactor P r k y) := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hA hsub
    set b := A.max' hA
    have hb_mem : b ∈ A := Finset.max'_mem A hA
    let A' := A.erase b
    by_cases hA' : A'.Nonempty
    · have hA'_lt : A' ⊂ A := Finset.erase_ssubset hb_mem
      have hsub' : ∀ k ∈ A', k ∈ Finset.Icc 1 r := fun k hk ↦ hsub k (Finset.mem_of_mem_erase hk)
      have hIH := ih A' hA'_lt hA' hsub'
      set b' := A'.max' hA'
      have hb'_mem : b' ∈ A' := Finset.max'_mem A' hA'
      have hb'_lt : b' < b := lt_of_le_of_ne (Finset.le_max' A b' (Finset.mem_of_mem_erase hb'_mem))
        (Finset.ne_of_mem_erase hb'_mem)
      have hmin_eq : A'.min' hA' = A.min' hA := by
        apply le_antisymm
        · have hmin_ne : A.min' hA ≠ b := by
            intro hEq
            obtain ⟨x, hx⟩ := hA'
            have hx_ne : x ≠ b := Finset.ne_of_mem_erase hx
            have hx_ge : b ≤ x := hEq ▸ Finset.min'_le A x (Finset.mem_of_mem_erase hx)
            have hx_le : x ≤ b := Finset.le_max' A x (Finset.mem_of_mem_erase hx)
            omega
          exact Finset.min'_le A' _ (Finset.mem_erase.mpr ⟨hmin_ne, Finset.min'_mem A hA⟩)
        · exact (Finset.le_min'_iff A' hA').mpr fun x hx ↦
            Finset.min'_le A x (Finset.mem_of_mem_erase hx)
      have hb_le_r : b ≤ r := (Finset.mem_Icc.mp (hsub b hb_mem)).2
      have hmin_lt_b : A.min' hA < b := (hmin_eq ▸ Finset.min'_le A' b' hb'_mem).trans_lt hb'_lt
      have h1_lt : r + 1 - b < r + 1 - A.min' hA := by omega
      rw [hmin_eq] at hIH
      have hprod_eq : (fun y ↦ ∏ k ∈ A, rieszFactor P r k y) =
          fun y ↦ (∏ k ∈ A', rieszFactor P r k y) * rieszFactor P r b y := by
        ext y; rw [← Finset.prod_erase_mul A _ hb_mem, mul_comm]
      rw [hprod_eq]
      exact isEmptyBoxHaarSum_mul hb'_lt h1_lt hIH (isEmptyBoxHaarSum_rieszFactor P r b)
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hA'
      have hA_eq : A = {b} := hA'.resolve_left hA.ne_empty
      have hmin : A.min' hA = b := by
        apply le_antisymm (Finset.min'_le A b hb_mem)
        have hmem_min : A.min' hA ∈ ({b} : Finset ℕ) := hA_eq ▸ Finset.min'_mem A hA
        rw [Finset.mem_singleton.mp hmem_min]
      rw [hmin]
      have hprod_eq : (fun y ↦ ∏ k ∈ A, rieszFactor P r k y) = rieszFactor P r b := by
        ext y; rw [hA_eq, Finset.prod_singleton]
      rw [hprod_eq]
      exact isEmptyBoxHaarSum_rieszFactor P r b

private lemma sum_powerset_min_max_eq {a b : ℕ} (hab : a < b) (r : ℕ) (ha1 : 1 ≤ a) (hbr : b ≤ r)
    (η : ℝ) :
    ∑ A ∈ ((Finset.Icc 1 r).powerset.filter fun A : Finset ℕ ↦
        ∃ hA : A.Nonempty, A.min' hA = a ∧ A.max' hA = b), η ^ A.card =
      η ^ 2 * (1 + η) ^ (b - a - 1) := by
  classical
  let T := ((Finset.Icc 1 r).powerset.filter fun A : Finset ℕ ↦
    ∃ hA : A.Nonempty, A.min' hA = a ∧ A.max' hA = b)
  let emb (B : Finset ℕ) : Finset ℕ := insert a (insert b B)
  have hT_eq : T = (Finset.Ioo a b).powerset.image emb := by
    ext A; simp only [T, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    refine ⟨fun ⟨_, hAne, hmin, hmax⟩ ↦ ?_, fun ⟨B, hB, hEq⟩ ↦ ?_⟩
    · let B := (A.erase a).erase b
      refine ⟨B, fun x hx ↦ ?_, ?_⟩
      · have hxb : x ≠ b := Finset.ne_of_mem_erase hx
        have hx' := Finset.mem_of_mem_erase hx
        have hxa : x ≠ a := Finset.ne_of_mem_erase hx'
        have hxA := Finset.mem_of_mem_erase hx'
        exact Finset.mem_Ioo.mpr
          ⟨lt_of_le_of_ne (hmin ▸ Finset.min'_le A x hxA) hxa.symm,
           lt_of_le_of_ne (hmax ▸ Finset.le_max' A x hxA) hxb⟩
      · have haA : a ∈ A := hmin ▸ Finset.min'_mem A hAne
        have hbA : b ∈ A := hmax ▸ Finset.max'_mem A hAne
        ext x; simp only [emb, B, Finset.mem_insert, Finset.mem_erase]
        refine ⟨fun h ↦ ?_, fun hxA ↦ ?_⟩
        · rcases h with rfl | rfl | ⟨_, _, hxA⟩ <;> assumption
        · by_cases hxa : x = a
          · exact Or.inl hxa
          · by_cases hxb : x = b
            · exact Or.inr (Or.inl hxb)
            · exact Or.inr (Or.inr ⟨hxb, hxa, hxA⟩)
    · subst hEq
      have hne_emb : (emb B).Nonempty := ⟨a, Finset.mem_insert_self a _⟩
      refine ⟨fun x hx ↦ ?_, hne_emb, ?_, ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_Icc.mpr ⟨ha1, hab.le.trans hbr⟩
        · rcases Finset.mem_insert.mp hx' with rfl | hxB
          · exact Finset.mem_Icc.mpr ⟨ha1.trans hab.le, hbr⟩
          · have hxI := Finset.mem_Ioo.mp (hB hxB)
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · apply le_antisymm (Finset.min'_le _ a (Finset.mem_insert_self a _))
        refine (Finset.le_min'_iff (emb B) hne_emb).mpr fun x hx ↦ ?_
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact le_rfl
        · rcases Finset.mem_insert.mp hx' with rfl | hxB
          · exact hab.le
          · exact (Finset.mem_Ioo.mp (hB hxB)).1.le
      · apply le_antisymm
        · refine (Finset.max'_le_iff (emb B) hne_emb).mpr fun x hx ↦ ?_
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hab.le
          · rcases Finset.mem_insert.mp hx' with rfl | hxB
            · exact le_rfl
            · exact (Finset.mem_Ioo.mp (hB hxB)).2.le
        · exact Finset.le_max' _ b (Finset.mem_insert_of_mem (Finset.mem_insert_self b B))
  have hinj : Set.InjOn emb ((Finset.Ioo a b).powerset : Set (Finset ℕ)) := by
    intro B₁ hB₁ B₂ hB₂ hEq
    rw [Finset.mem_coe, Finset.mem_powerset] at hB₁ hB₂
    ext x; refine ⟨fun hx₁ ↦ ?_, fun hx₂ ↦ ?_⟩
    · have hxI := Finset.mem_Ioo.mp (hB₁ hx₁)
      have hmem : x ∈ emb B₂ := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx₁)
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · omega
      · rcases Finset.mem_insert.mp hmem' with rfl | hx₂
        · omega
        · exact hx₂
    · have hxI := Finset.mem_Ioo.mp (hB₂ hx₂)
      have hmem : x ∈ emb B₁ := hEq.symm ▸
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx₂)
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · omega
      · rcases Finset.mem_insert.mp hmem' with rfl | hx₁
        · omega
        · exact hx₁
  change ∑ A ∈ T, η ^ A.card = _
  rw [hT_eq, Finset.sum_image hinj]
  have hcard_emb : ∀ B ∈ (Finset.Ioo a b).powerset, (emb B).card = 2 + B.card := by
    intro B hB; rw [Finset.mem_powerset] at hB
    have hb_not : b ∉ B := fun hb ↦ (Finset.mem_Ioo.mp (hB hb)).2.false
    have ha_not : a ∉ insert b B := fun ha ↦ by
      rcases Finset.mem_insert.mp ha with hEq | haB
      · exact hab.ne hEq
      · exact (Finset.mem_Ioo.mp (hB haB)).1.false
    dsimp only [emb]
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not]; omega
  calc ∑ B ∈ (Finset.Ioo a b).powerset, η ^ (emb B).card
      = ∑ B ∈ (Finset.Ioo a b).powerset, η ^ 2 * η ^ B.card :=
        Finset.sum_congr rfl fun B hB ↦ by rw [hcard_emb B hB, pow_add]
    _ = η ^ 2 * ∑ B ∈ (Finset.Ioo a b).powerset, η ^ B.card := (Finset.mul_sum _ _ _).symm
    _ = η ^ 2 * ∑ B ∈ (Finset.Ioo a b).powerset, ∏ _x ∈ B, η := by
        congr 1; exact Finset.sum_congr rfl fun B _ ↦ (Finset.prod_const η).symm
    _ = η ^ 2 * ∏ _x ∈ Finset.Ioo a b, (1 + η) := by rw [← Finset.prod_one_add]
    _ = η ^ 2 * (1 + η) ^ (b - a - 1) := by rw [Finset.prod_const, Nat.card_Ioo]

/-- Explicit form of Schmidt's two-dimensional $L_\infty$ star discrepancy lower bound:
for every $N \ge 1$ and every $N$-point configuration $\mathcal{P}$ in $\mathbb{R}^2$,
$D_N^*(\mathcal{P}) \ge \frac{1}{8192} \log N$. -/
theorem schmidt_lower_bound_linfStarDiscrepancy_two_explicit {N : ℕ} (hN : 1 ≤ N)
    (P : Fin N → Fin 2 → ℝ) :
    (1 / 8192 : ℝ) * Real.log (N : ℝ) ≤ linfStarDiscrepancy P := by
  classical
  rcases eq_or_lt_of_le hN with rfl | hN2
  · simp [linfStarDiscrepancy_nonneg]
  · set r : ℕ := Nat.log 2 (2 * N)
    have hr_ge : 2 ≤ r := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hr_le : 2 ^ r ≤ 2 * N := Nat.pow_log_le_self 2 (by omega)
    have hr_lt : 2 * N < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) (2 * N)
    have hN_lt_pow : N < 2 ^ r := by rw [pow_succ] at hr_lt; omega
    have hlog_le_r : Real.log (N : ℝ) ≤ (r : ℝ) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hN_lt_pow.le
      calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ r) := Real.log_le_log hN_pos hN_le
        _ = (r : ℝ) * Real.log 2 := Real.log_pow 2 r
        _ ≤ (r : ℝ) * 1 := mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)) (Nat.cast_nonneg r)
        _ = (r : ℝ) := mul_one _
    let η : ℝ := 1 / 16
    let R (y : Fin 2 → ℝ) : ℝ :=
      (∏ k ∈ Finset.Icc 1 r, (1 + (-η * rieszFactor P r k y))) - 1
    let S : Finset (Finset ℕ) := (Finset.Icc 1 r).powerset.erase ∅
    have hR_expand (y : Fin 2 → ℝ) :
        R y = ∑ A ∈ S, (-η) ^ A.card * ∏ k ∈ A, rieszFactor P r k y := by
      dsimp only [R, S]
      rw [Finset.prod_one_add, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _),
        Finset.prod_empty, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hA_packet (A : Finset ℕ) (hA : A ∈ S) :
        ∃ hAne : A.Nonempty, IsEmptyBoxHaarSum P ![A.max' hAne, r + 1 - A.min' hAne]
          (fun y ↦ ∏ k ∈ A, rieszFactor P r k y) := by
      have hne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hA)
      have hsub : ∀ k ∈ A, k ∈ Finset.Icc 1 r :=
        Finset.mem_powerset.mp (Finset.mem_of_mem_erase hA)
      exact ⟨hne, isEmptyBoxHaarSum_prod_rieszFactor P A hne hsub⟩
    have hint_R_term (A : Finset ℕ) (hA : A ∈ S) :
        IntegrableOn (fun y ↦ (-η) ^ A.card * ∏ k ∈ A, rieszFactor P r k y)
          (unitCube 2) volume := by
      obtain ⟨_, hpkt⟩ := hA_packet A hA
      refine (IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
        hpkt.measurable.aestronglyMeasurable 1 ?_).const_mul _
      filter_upwards with y; rw [Real.norm_eq_abs]; exact hpkt.abs_le_one y
    have hint_R_zero : ∫ y in unitCube 2, R y = 0 := by
      rw [show R = fun y ↦ ∑ A ∈ S, (-η) ^ A.card * ∏ k ∈ A, rieszFactor P r k y from
        funext hR_expand, integral_finsetSum S hint_R_term]
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      obtain ⟨_, hpkt⟩ := hA_packet A hA
      rw [integral_const_mul, hpkt.setIntegral_eq_zero, mul_zero]
    have hR_add_one_nonneg (y : Fin 2 → ℝ) : 0 ≤ R y + 1 := by
      dsimp only [R]; rw [sub_add_cancel]
      refine Finset.prod_nonneg fun k _ ↦ ?_
      have habs := (isEmptyBoxHaarSum_rieszFactor P r k).abs_le_one y
      rw [abs_le] at habs; dsimp only [η]; linarith
    have hR_abs_le (y : Fin 2 → ℝ) : |R y| ≤ R y + 2 := by
      have h0 := hR_add_one_nonneg y
      rw [abs_le]; constructor <;> linarith
    have hint_R : IntegrableOn R (unitCube 2) volume := by
      rw [show R = fun y ↦ ∑ A ∈ S, (-η) ^ A.card * ∏ k ∈ A, rieszFactor P r k y from
        funext hR_expand]
      exact integrable_finsetSum S hint_R_term
    have hint_abs_R_le : ∫ y in unitCube 2, |R y| ≤ 2 := by
      have hint_2 : IntegrableOn (fun _ : Fin 2 → ℝ ↦ (2 : ℝ)) (unitCube 2) volume :=
        integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
      calc ∫ y in unitCube 2, |R y|
          ≤ ∫ y in unitCube 2, (R y + 2) :=
            setIntegral_mono hint_R.abs (hint_R.add hint_2) hR_abs_le
        _ = (∫ y in unitCube 2, R y) + ∫ _y in unitCube 2, (2 : ℝ) :=
            integral_add hint_R hint_2
        _ = 2 := by rw [hint_R_zero, zero_add, setIntegral_const, volume_real_unitCube,
            smul_eq_mul, one_mul]
    have hΔ := integrableOn_localDiscrepancy_zero P
    have hint_Δ_term (A : Finset ℕ) (hA : A ∈ S) :
        IntegrableOn
          (fun y ↦ (-η) ^ A.card *
            (localDiscrepancy P (axisBox 0 y) * ∏ k ∈ A, rieszFactor P r k y))
          (unitCube 2) volume := by
      obtain ⟨_, hpkt⟩ := hA_packet A hA
      refine (IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
        (hΔ.2.mul hpkt.measurable.aestronglyMeasurable) (N : ℝ) ?_).const_mul _
      filter_upwards [ae_restrict_mem (measurableSet_unitCube 2)] with y hy
      dsimp only [Pi.mul_apply]
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |localDiscrepancy P (axisBox 0 y)| ≤ (N : ℝ) :=
        abs_localDiscrepancy_le P (by
          rw [volume_real_axisBox_zero fun i ↦ (mem_unitCube.mp hy i).1]
          exact Finset.prod_le_one₀ (fun i _ ↦ (mem_unitCube.mp hy i).1)
            fun i _ ↦ (mem_unitCube.mp hy i).2.le)
      exact (mul_le_mul h1 (hpkt.abs_le_one y) (abs_nonneg _) (Nat.cast_nonneg N)).trans_eq
        (mul_one _)
    have hΔR_eq : ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) * R y =
        ∑ A ∈ S, (-η) ^ A.card *
          ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) *
            ∏ k ∈ A, rieszFactor P r k y := by
      have hfun : (fun y ↦ localDiscrepancy P (axisBox 0 y) * R y) =
          fun y ↦ ∑ A ∈ S, (-η) ^ A.card *
            (localDiscrepancy P (axisBox 0 y) * ∏ k ∈ A, rieszFactor P r k y) := by
        ext y; rw [hR_expand y, Finset.mul_sum]
        exact Finset.sum_congr rfl fun A _ ↦ by ring
      rw [hfun, integral_finsetSum S hint_Δ_term]
      exact Finset.sum_congr rfl fun A _ ↦ integral_const_mul _ _
    have hupper : ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) * R y ≤
        2 * linfStarDiscrepancy P := by
      have hint_prod : IntegrableOn (fun y ↦ localDiscrepancy P (axisBox 0 y) * R y)
          (unitCube 2) volume := by
        have hfun : (fun y ↦ localDiscrepancy P (axisBox 0 y) * R y) =
            fun y ↦ ∑ A ∈ S, (-η) ^ A.card *
              (localDiscrepancy P (axisBox 0 y) * ∏ k ∈ A, rieszFactor P r k y) := by
          ext y; rw [hR_expand y, Finset.mul_sum]
          exact Finset.sum_congr rfl fun A _ ↦ by ring
        rw [hfun]; exact integrable_finsetSum S hint_Δ_term
      calc ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) * R y
          ≤ ∫ y in unitCube 2, |localDiscrepancy P (axisBox 0 y) * R y| :=
            setIntegral_mono hint_prod hint_prod.abs fun y ↦ le_abs_self _
        _ ≤ ∫ y in unitCube 2, linfStarDiscrepancy P * |R y| := by
            refine setIntegral_mono_on hint_prod.abs (hint_R.abs.const_mul _)
              (measurableSet_unitCube 2) fun y hy ↦ ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              (abs_localDiscrepancy_le_linfStarDiscrepancy P
                ⟨fun i ↦ (mem_unitCube.mp hy i).1, fun i ↦ (mem_unitCube.mp hy i).2.le⟩)
              (abs_nonneg _)
        _ = linfStarDiscrepancy P * ∫ y in unitCube 2, |R y| := integral_const_mul _ _
        _ ≤ 2 * linfStarDiscrepancy P := by
            nlinarith [linfStarDiscrepancy_nonneg P, hint_abs_R_le]
    -- Split `S` into singletons (`A.card = 1`) and higher-order terms (`2 ≤ A.card`)
    let S₁ := S.filter fun A ↦ A.card = 1
    let S₂ := S.filter fun A ↦ 2 ≤ A.card
    have hS_union : S = S₁ ∪ S₂ := by
      ext A; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hA ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      have hpos : 1 ≤ A.card := Finset.one_le_card.mpr
        (Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hA))
      by_cases h1 : A.card = 1
      · exact Or.inl ⟨hA, h1⟩
      · exact Or.inr ⟨hA, by omega⟩
    have hS_disj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro A h1 h2
      have hc1 := (Finset.mem_filter.mp h1).2
      have hc2 := (Finset.mem_filter.mp h2).2; omega
    -- Lower bound on the linear sum `S₁`
    have hS₁_ge : (r : ℝ) / 2048 ≤
        ∑ A ∈ S₁, (-η) ^ A.card *
          ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) *
            ∏ k ∈ A, rieszFactor P r k y := by
      have hS₁_eq : S₁ = (Finset.Icc 1 r).image (fun k ↦ ({k} : Finset ℕ)) := by
        ext A; simp only [S₁, S, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
          Finset.mem_image]
        refine ⟨fun ⟨⟨_, hsub⟩, hcard⟩ ↦ ?_, fun ⟨k, hk, hEq⟩ ↦ ?_⟩
        · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hcard
          exact ⟨k, hsub (Finset.mem_singleton_self k), rfl⟩
        · subst hEq
          exact ⟨⟨(Finset.singleton_nonempty k).ne_empty, Finset.singleton_subset_iff.mpr hk⟩,
            Finset.card_singleton k⟩
      rw [hS₁_eq, Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
      have hterm_ge : ∀ k ∈ Finset.Icc 1 r,
          (1 / 2048 : ℝ) ≤ (-η) ^ ({k} : Finset ℕ).card *
            ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) *
              ∏ j ∈ ({k} : Finset ℕ), rieszFactor P r j y := by
        intro k hk
        rw [Finset.card_singleton, pow_one]
        simp_rw [Finset.prod_singleton]
        have hfun : (fun y ↦ localDiscrepancy P (axisBox 0 y) * rieszFactor P r k y) =
            fun y ↦ ∑ p ∈ emptyPositions P ![k, r + 1 - k],
              localDiscrepancy P (axisBox 0 y) *
                (⟨fun i ↦ ![k, r + 1 - k] i + 1, p⟩ : HaarIndex 2).haarFun y := by
          ext y; simp [rieszFactor, Finset.mul_sum]
        have hint_p' (p : Fin 2 → ℕ) :
            IntegrableOn
              (fun y ↦ localDiscrepancy P (axisBox 0 y) *
                (⟨fun i ↦ ![k, r + 1 - k] i + 1, p⟩ : HaarIndex 2).haarFun y)
              (unitCube 2) volume := by
          refine IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
            (hΔ.2.mul (HaarIndex.measurable_haarFun _).aestronglyMeasurable) (N : ℝ) ?_
          filter_upwards [ae_restrict_mem (measurableSet_unitCube 2)] with y hy
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |localDiscrepancy P (axisBox 0 y)| ≤ (N : ℝ) :=
            abs_localDiscrepancy_le P (by
              rw [volume_real_axisBox_zero fun i ↦ (mem_unitCube.mp hy i).1]
              exact Finset.prod_le_one₀ (fun i _ ↦ (mem_unitCube.mp hy i).1)
                fun i _ ↦ (mem_unitCube.mp hy i).2.le)
          exact (mul_le_mul h1 (HaarIndex.abs_haarFun_le_one _ y)
            (abs_nonneg _) (Nat.cast_nonneg N)).trans_eq (mul_one _)
        rw [hfun, integral_finsetSum _ fun p _ ↦ hint_p' p]
        have hk_le : k ≤ r := (Finset.mem_Icc.mp hk).2
        have hsum_ord : k + (r + 1 - k) = r + 1 := by omega
        have hp_eq : ∀ p ∈ emptyPositions P ![k, r + 1 - k],
            ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) *
                (⟨fun i ↦ ![k, r + 1 - k] i + 1, p⟩ : HaarIndex 2).haarFun y =
              -((N : ℝ) / 16 * (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ))) := by
          intro p hp
          rw [← haarInner_def, haarInner_localDiscrepancy_zero_two P hp]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsum_ord]
        rw [Finset.sum_congr rfl hp_eq, Finset.sum_const, nsmul_eq_mul]
        have hcard_ge : 2 ^ r ≤ (emptyPositions P ![k, r + 1 - k]).card := by
          have h1 := emptyPositions_card_add_ge P ![k, r + 1 - k]
          have hsum2 : (∑ i : Fin 2, (![k, r + 1 - k] : Fin 2 → ℕ) i) = r + 1 := by
            rw [Fin.sum_univ_two]; exact hsum_ord
          rw [hsum2, pow_succ] at h1
          omega
        have hN_ge : (2 : ℝ) ^ r ≤ 2 * (N : ℝ) := by exact_mod_cast hr_le
        have hpow_simp : (2 : ℝ) ^ r * (2 : ℝ) ^ r * (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ)) =
            1 / 4 := by
          rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero,
            show (r : ℤ) + (r : ℤ) + (-2 * ((r + 1 : ℕ) : ℤ)) = -2 by push_cast; ring]
          norm_num
        dsimp only [η]
        have hcard_cast : (2 : ℝ) ^ r ≤ ((emptyPositions P ![k, r + 1 - k]).card : ℝ) := by
          exact_mod_cast hcard_ge
        have hz_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ)) := zpow_nonneg zero_le_two _
        have hcard_nonneg : (0 : ℝ) ≤ ((emptyPositions P ![k, r + 1 - k]).card : ℝ) :=
          Nat.cast_nonneg _
        have h2r_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ r := pow_nonneg zero_le_two r
        calc (1 / 2048 : ℝ)
            = (1 / 16) * ((2 : ℝ) ^ r * (((2 : ℝ) ^ r / 32) *
                (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ)))) := by
              rw [show (1 / 16 : ℝ) * ((2 : ℝ) ^ r * (((2 : ℝ) ^ r / 32) *
                    (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ)))) =
                  (1 / 512) * ((2 : ℝ) ^ r * (2 : ℝ) ^ r *
                    (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ))) by ring, hpow_simp]; norm_num
          _ ≤ (1 / 16) * (((emptyPositions P ![k, r + 1 - k]).card : ℝ) *
                ((N : ℝ) / 16 * (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ)))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact mul_le_mul hcard_cast
                (mul_le_mul_of_nonneg_right (by linarith) hz_nonneg)
                (mul_nonneg (div_nonneg h2r_nonneg (by norm_num)) hz_nonneg) hcard_nonneg
          _ = -(1 / 16 : ℝ) * (((emptyPositions P ![k, r + 1 - k]).card : ℝ) *
                -((N : ℝ) / 16 * (2 : ℝ) ^ (-2 * ((r + 1 : ℕ) : ℤ)))) := by ring
      calc (r : ℝ) / 2048
          = ∑ _k ∈ Finset.Icc 1 r, (1 / 2048 : ℝ) := by
              rw [Finset.sum_const, Nat.card_Icc, show r + 1 - 1 = r by omega, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum hterm_ge
    -- Upper bound on the higher-order sum `S₂`
    have hS₂_le :
        |∑ A ∈ S₂, (-η) ^ A.card *
          ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) *
            ∏ k ∈ A, rieszFactor P r k y| ≤ (r : ℝ) / 7680 := by
      let pairs : Finset (ℕ × ℕ) :=
        (Finset.Icc 1 r).biUnion fun a ↦ (Finset.Ioc a r).map
          ⟨fun b ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      let fiber (q : ℕ × ℕ) : Finset (Finset ℕ) :=
        (Finset.Icc 1 r).powerset.filter fun A : Finset ℕ ↦
          ∃ hA : A.Nonempty, A.min' hA = q.1 ∧ A.max' hA = q.2
      have hS₂_bi : S₂ = pairs.biUnion fiber := by
        ext A; simp only [S₂, S, pairs, fiber, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map,
          Finset.mem_Ioc]
        refine ⟨fun ⟨⟨hne, hsub⟩, hcard⟩ ↦ ?_, fun ⟨⟨a, b⟩, hp, hsub, hAne, hmin, hmax⟩ ↦ ?_⟩
        · have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hne
          set a := A.min' hAne; set b := A.max' hAne
          have ha_mem := hsub (Finset.min'_mem A hAne)
          have hb_mem := hsub (Finset.max'_mem A hAne)
          have hab : a < b := by
            obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
            rcases lt_or_gt_of_ne hxy with hlt | hgt
            · exact (Finset.min'_le A x hx).trans_lt (hlt.trans_le (Finset.le_max' A y hy))
            · exact (Finset.min'_le A y hy).trans_lt (hgt.trans_le (Finset.le_max' A x hx))
          exact ⟨(a, b), ⟨a, Finset.mem_Icc.mp ha_mem, b, ⟨hab, (Finset.mem_Icc.mp hb_mem).2⟩, rfl⟩,
            hsub, hAne, rfl, rfl⟩
        · rcases hp with ⟨a', _, b', ⟨hab, _⟩, hEq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          dsimp only at hmin hmax
          have haA : a' ∈ A := hmin ▸ Finset.min'_mem A hAne
          have hbA : b' ∈ A := hmax ▸ Finset.max'_mem A hAne
          refine ⟨⟨hAne.ne_empty, hsub⟩, Finset.one_lt_card.mpr ⟨a', haA, b', hbA, hab.ne⟩⟩
      have hfib_disj : Set.PairwiseDisjoint (pairs : Set (ℕ × ℕ)) fiber := by
        intro q₁ _ q₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro A h1 h2
        obtain ⟨_, _, hm1, hM1⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, _, hm2, hM2⟩ := Finset.mem_filter.mp h2
        exact hne (Prod.ext (hm1.symm.trans hm2) (hM1.symm.trans hM2))
      have hfiber_le : ∀ q ∈ pairs,
          ∑ A ∈ fiber q,
            |(-η) ^ A.card * ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) *
                ∏ k ∈ A, rieszFactor P r k y| ≤
            (1 / 16384 : ℝ) * (17 / 32 : ℝ) ^ (q.2 - q.1 - 1) := by
        intro q hq
        simp only [pairs, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map, Finset.mem_Ioc] at hq
        rcases hq with ⟨a, ⟨ha1, _⟩, b, ⟨hab, hbr⟩, rfl⟩
        have hA_le : ∀ A ∈ fiber (a, b),
            |(-η) ^ A.card * ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) *
                ∏ k ∈ A, rieszFactor P r k y| ≤
              η ^ A.card * ((1 / 32 : ℝ) * (2 : ℝ) ^ (-((b - a : ℕ) : ℤ))) := by
          intro A hA
          obtain ⟨hsub, hAne, hmin, hmax⟩ := Finset.mem_filter.mp hA
          have hpkt := isEmptyBoxHaarSum_prod_rieszFactor P A hAne (Finset.mem_powerset.mp hsub)
          rw [hmin, hmax] at hpkt
          rw [abs_mul, abs_pow, abs_neg, abs_of_pos (by dsimp only [η]; norm_num)]
          refine mul_le_mul_of_nonneg_left (hpkt.abs_integral_localDiscrepancy_mul_le.trans ?_)
            (by dsimp only [η]; positivity)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          have hord : b + (r + 1 - a) = (r + 1) + (b - a) := by omega
          rw [hord,
            show -(((r + 1) + (b - a) : ℕ) : ℤ) =
              -((r + 1 : ℕ) : ℤ) + -((b - a : ℕ) : ℤ) by push_cast; ring,
            zpow_add₀ two_ne_zero, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg zero_le_two _)
          have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hN_lt_pow.le
          have hz : (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) = 1 / (2 * (2 : ℝ) ^ r) := by
            rw [zpow_neg, zpow_natCast, pow_succ, mul_comm, one_div]
          rw [hz]; have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
          rw [div_mul_div_comm, div_le_iff₀ (by positivity)]; linarith
        calc ∑ A ∈ fiber (a, b),
                |(-η) ^ A.card * ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) *
                    ∏ k ∈ A, rieszFactor P r k y|
            ≤ ∑ A ∈ fiber (a, b),
                η ^ A.card * ((1 / 32 : ℝ) * (2 : ℝ) ^ (-((b - a : ℕ) : ℤ))) :=
              Finset.sum_le_sum hA_le
          _ = (∑ A ∈ fiber (a, b), η ^ A.card) *
                ((1 / 32 : ℝ) * (2 : ℝ) ^ (-((b - a : ℕ) : ℤ))) := (Finset.sum_mul _ _ _).symm
          _ = (η ^ 2 * (1 + η) ^ (b - a - 1)) *
                ((1 / 32 : ℝ) * (2 : ℝ) ^ (-((b - a : ℕ) : ℤ))) := by
              rw [sum_powerset_min_max_eq hab r ha1 hbr η]
          _ = (1 / 16384 : ℝ) * (17 / 32 : ℝ) ^ (b - a - 1) := by
              set m : ℕ := b - a - 1
              have hba : b - a = m + 1 := by omega
              rw [hba, zpow_neg, zpow_natCast]
              change η ^ 2 * (1 + η) ^ m * (1 / 32 * ((2 : ℝ) ^ (m + 1))⁻¹) =
                (1 / 16384 : ℝ) * (17 / 32 : ℝ) ^ m
              rw [pow_succ (2 : ℝ) m, mul_inv, ← inv_pow]
              dsimp only [η]
              have hm_pow : (1 + (1 / 16 : ℝ)) ^ m * (2⁻¹ : ℝ) ^ m = (17 / 32 : ℝ) ^ m := by
                rw [← mul_pow]; norm_num
              calc (1 / 16 : ℝ) ^ 2 * (1 + 1 / 16) ^ m * (1 / 32 * ((2⁻¹ : ℝ) ^ m * 2⁻¹))
                  = (1 / 16384 : ℝ) * ((1 + (1 / 16 : ℝ)) ^ m * (2⁻¹ : ℝ) ^ m) := by ring
                _ = (1 / 16384 : ℝ) * (17 / 32 : ℝ) ^ m := by rw [hm_pow]
      have hgeom (K : ℕ) : ∑ m ∈ Finset.range K, (17 / 32 : ℝ) ^ m ≤ 32 / 15 := by
        rw [geom_sum_eq (x := (17 / 32 : ℝ)) (by norm_num) K]
        have hnonneg : (0 : ℝ) ≤ (17 / 32 : ℝ) ^ K := by positivity
        have heq : ((17 / 32 : ℝ) ^ K - 1) / ((17 / 32 : ℝ) - 1) =
            (1 - (17 / 32 : ℝ) ^ K) * (32 / 15) := by ring
        linarith
      have hpairs_disj : Set.PairwiseDisjoint (Finset.Icc 1 r : Set ℕ)
          fun a ↦ (Finset.Ioc a r).map ⟨fun b ↦ (a, b), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        intro a₁ _ a₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
        intro q h1 h2; rw [Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
      calc |∑ A ∈ S₂, (-η) ^ A.card *
              ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) *
                ∏ k ∈ A, rieszFactor P r k y|
          ≤ ∑ A ∈ S₂, |(-η) ^ A.card *
              ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) *
                ∏ k ∈ A, rieszFactor P r k y| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ q ∈ pairs, ∑ A ∈ fiber q, |(-η) ^ A.card *
              ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) *
                ∏ k ∈ A, rieszFactor P r k y| := by
            rw [hS₂_bi, Finset.sum_biUnion hfib_disj]
        _ ≤ ∑ q ∈ pairs, (1 / 16384 : ℝ) * (17 / 32 : ℝ) ^ (q.2 - q.1 - 1) :=
            Finset.sum_le_sum hfiber_le
        _ = ∑ a ∈ Finset.Icc 1 r, ∑ b ∈ Finset.Ioc a r,
              (1 / 16384 : ℝ) * (17 / 32 : ℝ) ^ (b - a - 1) := by
            dsimp only [pairs]; rw [Finset.sum_biUnion hpairs_disj]
            exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_map]; rfl
        _ ≤ ∑ _a ∈ Finset.Icc 1 r, (1 / 7680 : ℝ) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [← Finset.mul_sum]
            have hbij_range : ∑ b ∈ Finset.Ioc a r, (17 / 32 : ℝ) ^ (b - a - 1) =
                ∑ m ∈ Finset.range (r - a), (17 / 32 : ℝ) ^ m := by
              refine Finset.sum_bij (fun b _ ↦ b - a - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
              · intro b hb; rw [Finset.mem_Ioc] at hb; rw [Finset.mem_range]; omega
              · intro b₁ hb₁ b₂ hb₂ hEq; rw [Finset.mem_Ioc] at hb₁ hb₂; omega
              · intro m hm; rw [Finset.mem_range] at hm
                exact ⟨a + 1 + m, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
            rw [hbij_range]
            exact (mul_le_mul_of_nonneg_left (hgeom (r - a)) (by norm_num)).trans (by norm_num)
        _ = (r : ℝ) / 7680 := by
            rw [Finset.sum_const, Nat.card_Icc, show r + 1 - 1 = r by omega, nsmul_eq_mul]; ring
    -- Combine `S₁`, `S₂`, and `hupper`
    have hsplit_S : ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) * R y =
        (∑ A ∈ S₁, (-η) ^ A.card *
          ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) *
            ∏ k ∈ A, rieszFactor P r k y) +
        (∑ A ∈ S₂, (-η) ^ A.card *
          ∫ y in unitCube 2, localDiscrepancy P (axisBox 0 y) *
            ∏ k ∈ A, rieszFactor P r k y) := by
      rw [hΔR_eq, hS_union, Finset.sum_union hS_disj]
    have hS₂_neg := (abs_le.mp hS₂_le).1
    have hr_pos : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith

/-- Schmidt's two-dimensional $L_\infty$ star discrepancy lower bound: there exists an absolute
constant $c > 0$ such that $D_N^*(\mathcal{P}) \ge c \log N$ for all $N \ge 1$ and all
$N$-point configurations $\mathcal{P}$ in $\mathbb{R}^2$. -/
theorem schmidt_lower_bound_linfStarDiscrepancy_two :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → ∀ P : Fin N → Fin 2 → ℝ,
      c * Real.log (N : ℝ) ≤ linfStarDiscrepancy P :=
  ⟨1 / 8192, by norm_num, fun _ hN P ↦ schmidt_lower_bound_linfStarDiscrepancy_two_explicit hN P⟩

/-- Schmidt's two-dimensional $L_\infty$ extreme discrepancy lower bound. -/
theorem schmidt_lower_bound_linfExtremeDiscrepancy_two :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → ∀ P : Fin N → Fin 2 → ℝ,
      c * Real.log (N : ℝ) ≤ linfExtremeDiscrepancy P :=
  ⟨1 / 8192, by norm_num, fun _ hN P ↦
    (schmidt_lower_bound_linfStarDiscrepancy_two_explicit hN P).trans
      (linfStarDiscrepancy_le_extreme P)⟩

/-- Schmidt's normalized $L_\infty$ star discrepancy lower bound for two-dimensional sequences. -/
theorem schmidt_lower_bound_seqStarDiscrepancy_two :
    ∃ c : ℝ, 0 < c ∧ ∀ (ω : ℕ → Fin 2 → ℝ) (N : ℕ), 1 ≤ N →
      c * Real.log (N : ℝ) / (N : ℝ) ≤ seqStarDiscrepancy ω N :=
  ⟨1 / 8192, by norm_num, fun ω N hN ↦ div_le_div_of_nonneg_right
    (schmidt_lower_bound_linfStarDiscrepancy_two_explicit hN (seqPrefix ω N))
    (Nat.cast_nonneg N)⟩

/-- Schmidt's normalized $L_\infty$ extreme discrepancy lower bound for two-dimensional
sequences. -/
theorem schmidt_lower_bound_seqExtremeDiscrepancy_two :
    ∃ c : ℝ, 0 < c ∧ ∀ (ω : ℕ → Fin 2 → ℝ) (N : ℕ), 1 ≤ N →
      c * Real.log (N : ℝ) / (N : ℝ) ≤ seqExtremeDiscrepancy ω N :=
  ⟨1 / 8192, by norm_num, fun ω N hN ↦
    (div_le_div_of_nonneg_right
      (schmidt_lower_bound_linfStarDiscrepancy_two_explicit hN (seqPrefix ω N))
      (Nat.cast_nonneg N)).trans (seqStarDiscrepancy_le_extreme ω N)⟩

/-- Closed-box form of Schmidt's two-dimensional discrepancy lower bound, valid for arbitrary
$N$-point configurations $\mathcal{P}$ in $\mathbb{R}^2$ (including points on the upper boundary
of $[0, 1]^2$). -/
theorem schmidt_lower_bound_closedBox_two :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → ∀ P : Fin N → Fin 2 → ℝ,
      ∃ t ∈ Set.Icc (0 : Fin 2 → ℝ) 1,
        c * Real.log (N : ℝ) / (N : ℝ) ≤
          |((Finset.univ.filter fun k ↦ P k ∈ Set.Icc 0 t).card : ℝ) / (N : ℝ) -
            ∏ i : Fin 2, t i| := by
  obtain ⟨c₀, hc₀, hschmidt⟩ := schmidt_lower_bound_linfStarDiscrepancy_two
  refine ⟨c₀ / 2, by positivity, fun N hN P ↦ ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hN2
  · exact ⟨0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, by simp⟩
  · have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast hN2 : (1 : ℝ) < (N : ℝ))
    have hlt_sup : (3 / 4 : ℝ) * c₀ * Real.log (N : ℝ) < linfStarDiscrepancy P :=
      (by nlinarith : (3 / 4 : ℝ) * c₀ * Real.log (N : ℝ) < c₀ * Real.log (N : ℝ)).trans_le
        (hschmidt N hN P)
    rw [linfStarDiscrepancy_def] at hlt_sup
    obtain ⟨_, ⟨t, ht, rfl⟩, ht_gt⟩ :=
      (lt_csSup_iff (bddAbove_abs_localDiscrepancy_star P)
        ⟨|localDiscrepancy P (axisBox 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩).mp hlt_sup
    have ht_pos : ∀ i : Fin 2, 0 < t i := by
      intro i
      refine lt_of_le_of_ne (ht.1 i) fun h0 ↦ ?_
      have hempty : axisBox 0 t = ∅ := by
        ext z; simp only [mem_axisBox, Set.mem_Ico, Pi.zero_apply, Set.mem_empty_iff_false,
          iff_false]
        intro hz; linarith [(hz i).1, (hz i).2, h0]
      dsimp only at ht_gt
      rw [hempty, localDiscrepancy_empty, abs_zero] at ht_gt
      nlinarith
    have hfin_vol : (volume : Measure (Fin 2 → ℝ)) (axisBox 0 t) ≠ ⊤ := by
      rw [axisBox_def, Real.volume_pi_Ico]
      exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
    have htend := tendsto_closedBox_discrepancy_axisBox P volume ht ht_pos hfin_vol
    have hlim_gt : (c₀ / 2) * Real.log (N : ℝ) / (N : ℝ) <
        |(pointCount P (axisBox 0 t) : ℝ) / (N : ℝ) - volume.real (axisBox 0 t)| := by
      have hrew : (pointCount P (axisBox 0 t) : ℝ) / (N : ℝ) - volume.real (axisBox 0 t) =
          localDiscrepancy P (axisBox 0 t) / (N : ℝ) := by
        rw [localDiscrepancy_def]; field_simp [hNpos.ne']
      rw [hrew, abs_div, abs_of_pos hNpos, div_lt_div_iff_of_pos_right hNpos]
      nlinarith
    obtain ⟨m, hm⟩ := ((tendsto_order.mp htend).1 _ hlim_gt).exists
    let u : Fin 2 → ℝ := fun i ↦ max 0 (t i - 1 / ((m : ℝ) + 1))
    have hu_mem : u ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
      ⟨fun _ ↦ le_max_left 0 _, fun i ↦ by
        change max 0 (t i - 1 / ((m : ℝ) + 1)) ≤ 1
        refine max_le zero_le_one ?_
        have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
        have hti : t i ≤ 1 := ht.2 i
        linarith⟩
    refine ⟨u, hu_mem, ?_⟩
    rw [volume_real_Icc_zero hu_mem.1] at hm
    exact hm.le

/-- **Schmidt's lower bound for closed-box measure star discrepancy**: for every `N ≥ 1` and every
$N$-point configuration `P : Fin N → Fin 2 → ℝ`,
$\frac{1}{8192} \frac{\log N}{N} \le D^*(\mu_{\mathcal{P}}, \mu_{[0, 1]^2})$. -/
theorem schmidt_lower_bound_measureStarDiscrepancy_two_explicit {N : ℕ} (hN : 1 ≤ N)
    (P : Fin N → Fin 2 → ℝ) :
    (1 / 8192 : ℝ) * Real.log (N : ℝ) / (N : ℝ) ≤
      measureStarDiscrepancy (empiricalPointMeasure P) (unitCubeMeasure 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  exact (div_le_div_of_nonneg_right
    (schmidt_lower_bound_linfStarDiscrepancy_two_explicit hN P) hNpos.le).trans
    (linfStarDiscrepancy_div_le_measureStarDiscrepancy P hN)

/-- Existential-constant form of `schmidt_lower_bound_measureStarDiscrepancy_two_explicit`. -/
theorem schmidt_lower_bound_measureStarDiscrepancy_two :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → ∀ P : Fin N → Fin 2 → ℝ,
      c * Real.log (N : ℝ) / (N : ℝ) ≤
        measureStarDiscrepancy (empiricalPointMeasure P) (unitCubeMeasure 2) :=
  ⟨1 / 8192, by norm_num, fun _ hN P ↦ schmidt_lower_bound_measureStarDiscrepancy_two_explicit hN P⟩

/-- **Schmidt's lower bound for closed-box rectangular discrepancy** on $[0, 1]^2$. -/
theorem schmidt_lower_bound_measureRectDiscrepancy_two :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 1 ≤ N → ∀ P : Fin N → Fin 2 → ℝ,
      c * Real.log (N : ℝ) / (N : ℝ) ≤
        measureRectDiscrepancy (empiricalPointMeasure P) (unitCubeMeasure 2) :=
  ⟨1 / 8192, by norm_num, fun _ hN P ↦
    (schmidt_lower_bound_measureStarDiscrepancy_two_explicit hN P).trans
      (measureStarDiscrepancy_le_measureRectDiscrepancy _ _)⟩

end NumberTheory.Discrepancy
