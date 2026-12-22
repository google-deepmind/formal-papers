module

public import PaperLib.Analysis.Real.RadixExpansion
public import PaperLib.NumberTheory.Equidistribution.Discrepancy
public import PaperLib.NumberTheory.NormalNumber.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.PathLaw.Basic
public import TauCeti.Topology.Instances.CantorSpace

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.MeasureTheory.Constructions.Basic
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Probability.Ergodic.Bernoulli.Action
import TauCeti.Probability.Ergodic.Bernoulli.Shift

/-!
# Normal Numbers, Wall's Theorem, Rational Affine Invariance, and Borel's Theorem
This module develops universal (disjunctive) and normal base-$m$ digit expansions of real numbers,
Wall's equidistribution theorem and Weyl/periodic criteria for `Real.IsNormalInBase`, base-power
and full rational affine invariance, Borel's normal number theorem (via Birkhoff's pointwise ergodic
theorem on uniform infinite-product spaces, both on $[0, 1)$ and globally on $\mathbb{R}$), and
simultaneous almost-everywhere normality of $t \in (0, 1)$ and $\{t^{-1}\}$.

## Main declarations
- `Real.IsUniversalDigits`, `Real.HasUniversalDigits`: universal base-$m$ digit sequences and reals,
  with orbit density and nowhere-dense avoidance.
- `Real.radixVal`, `Real.ofDigits_of_mem_wordCylinder`,
  `Real.digits_mem_wordCylinder_iff_of_mem_Ico`: big-endian base-$m$ word values and cylinders.
- `Real.IsNormalDigits`, `Real.IsNormalInBase.isNormalDigits_digits`,
  `Real.IsNormalInBase.hasUniversalDigits_of_mem_Ico`,
  `Real.IsNormalInBase.isEquidistributedModOne`,
  `Real.isNormalInBase_of_isEquidistributedModOne_pow_mul`,
  `Real.isNormalInBase_iff_isEquidistributedModOne_pow_mul`,
  `Real.isNormalInBase_iff_tendsto_stdExp_int`, `Real.isNormalInBase_iff_tendsto_stdExp_nat`,
  `Real.isNormalInBase_iff_forall_periodic`: Wall's equidistribution theorem and Weyl/periodic
  criteria for `Real.IsNormalInBase`.
- `Real.isNormalInBase_pow_iff`, `Real.isNormalInBase_iff_of_pow_eq_pow`,
  `Real.isNormalInBase_add_ratCast`, `Real.isNormalInBase_add_ratCast_iff`,
  `Real.isNormalInBase_intCast_mul`, `Real.isNormalInBase_div_natCast`,
  `Real.isNormalInBase_ratCast_mul_iff`, `Real.isNormalInBase_ratCast_mul_add_iff`,
  `Real.isAbsolutelyNormal_ratCast_mul_add_iff`: base-power and full rational affine invariance.
- `Real.radixUniformPMF`, `Real.radixUniformMeasure`, `Real.measurable_digits`,
  `Real.map_digits_volume_restrict_Ico`, `Real.map_ofDigits_radixUniformMeasure`,
  `Real.ae_radixUniformMeasure_isNormalDigits`, `Real.ae_restrict_Ico_isNormalInBase`,
  `Real.ae_restrict_Ioo_isNormalInBase`, `Real.ae_restrict_Ioo_hasUniversalDigits`,
  `Real.ae_isNormalInBase`, `Real.ae_isAbsolutelyNormal`, `Real.volume_not_isAbsolutelyNormal`,
  `Real.exists_isAbsolutelyNormal_in_Ioo`, `Real.exists_isAbsolutelyNormal`,
  `Real.not_isEquidistributedModOne_pow_two_mul_one_third`: Borel's normal number theorem on
  $[0, 1)$ and $\mathbb{R}$ and concrete witnesses.
- `Real.volume_preimage_inv_Ioo_eq_zero`, `Real.volume_preimage_fract_inv_Ioo_eq_zero`,
  `Real.ae_restrict_Ioo_isNormalInBase_and_inv`, `Real.ae_restrict_Ioo_hasUniversalDigits_and_inv`,
  `Real.exists_mem_Ioo_isNormalInBase_and_inv`: Lebesgue-null preimage invariance under
  $t \mapsto \{t^{-1}\}$ and joint normality of $t$ and $\{t^{-1}\}$ on $(0, 1)$.

## References
* Kan Jiang, *On some fractal sets only containing irrationals*, arXiv:2103.12914 (2021) (source
  licensed under CC BY 4.0). -/

public section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Real

/-! ### Universal base-$m$ digit sequences and real numbers -/

section UniversalDigits

/-- A base-$m$ digit sequence $a : \mathbb{N} \to \mathrm{Fin}\, m$ is *universal* if every nonempty
finite word $w : \mathrm{List}\, (\mathrm{Fin}\, m)$ occurs as a contiguous block in $a$. -/
@[expose]
def IsUniversalDigits {m : ℕ} (a : ℕ → Fin m) : Prop :=
  ∀ w : List (Fin m), w ≠ [] → ∃ k₀ : ℕ, ∀ i : Fin w.length, a (k₀ + i.val) = w[i.val]

/-- Definitional equality for `Real.IsUniversalDigits`. -/
theorem isUniversalDigits_def {m : ℕ} (a : ℕ → Fin m) :
    IsUniversalDigits a =
      ∀ w : List (Fin m), w ≠ [] → ∃ k₀ : ℕ, ∀ i : Fin w.length, a (k₀ + i.val) = w[i.val] := rfl

/-- Characterization of `Real.IsUniversalDigits` by occurrence of all nonempty finite words. -/
theorem isUniversalDigits_iff {m : ℕ} {a : ℕ → Fin m} :
    IsUniversalDigits a ↔
      ∀ w : List (Fin m), w ≠ [] → ∃ k₀ : ℕ, ∀ i : Fin w.length, a (k₀ + i.val) = w[i.val] :=
          Iff.rfl

/-- Every nonempty finite word $w$ occurs at arbitrarily large indices $k_0 \ge N$ in a universal
digit sequence $a$. -/
theorem IsUniversalDigits.frequently_word {m : ℕ} {a : ℕ → Fin m} (ha : IsUniversalDigits a)
    (w : List (Fin m)) (hw : w ≠ []) (N : ℕ) :
    ∃ k₀ ≥ N, ∀ i : Fin w.length, a (k₀ + i.val) = w[i.val] := by
  let u : List (Fin m) := List.replicate N (w.head hw) ++ w
  obtain ⟨k₁, hk₁⟩ := ha u (List.append_ne_nil_of_right_ne_nil _ hw)
  refine ⟨k₁ + N, Nat.le_add_left N k₁, fun i ↦ ?_⟩
  have hlen : N + i.val < u.length := by
    simp only [u, List.length_append, List.length_replicate]; omega
  have hmatch := hk₁ ⟨N + i.val, hlen⟩
  simp only [Nat.add_assoc] at hmatch ⊢
  have hge : (List.replicate N (w.head hw)).length ≤ N + i.val := by
    simp only [List.length_replicate]; omega
  rw [hmatch]
  simp only [u, List.getElem_append_right hge, List.length_replicate, Nat.add_sub_cancel_left]

/-- In any base $m > 1$, every universal digit sequence is proper. -/
theorem IsUniversalDigits.isProperDigits {m : ℕ} (hm : 1 < m) {a : ℕ → Fin m}
    (ha : IsUniversalDigits a) : IsProperDigits a := by
  rw [isProperDigits_iff]; intro N
  let d₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨k₀, hk₀, hmatch⟩ := ha.frequently_word [d₀] (List.cons_ne_nil _ _) N
  have h0 := hmatch ⟨0, by simp⟩
  simp only [Nat.add_zero, List.getElem_cons_zero, d₀] at h0
  exact ⟨k₀, hk₀, by rw [h0]; omega⟩

/-- If a shifted digit sequence $i \mapsto a(i + k)$ is universal, then $a$ itself is universal. -/
theorem IsUniversalDigits.shift_add {m : ℕ} {a : ℕ → Fin m} {k : ℕ}
    (h : IsUniversalDigits (fun i ↦ a (i + k))) : IsUniversalDigits a := fun w hw ↦ by
  obtain ⟨k₀, hk₀⟩ := h w hw
  exact ⟨k₀ + k, fun i ↦ by simpa only [show k₀ + k + i.val = k₀ + i.val + k by omega] using hk₀ i⟩

/-- Shifting a universal digit sequence $a$ by $k \in \mathbb{N}$ preserves universality. -/
theorem IsUniversalDigits.shift {m : ℕ} {a : ℕ → Fin m} (ha : IsUniversalDigits a) (k : ℕ) :
    IsUniversalDigits (fun i ↦ a (i + k)) := fun w hw ↦ by
  obtain ⟨k₀, _, hk₀⟩ := ha.frequently_word w hw k
  exact ⟨k₀ - k, fun i ↦ by simpa only [show k₀ - k + i.val + k = k₀ + i.val by omega] using hk₀ i⟩

/-- Universality of a base-$m$ digit sequence is invariant under index shifts. -/
theorem isUniversalDigits_shift_iff {m : ℕ} {a : ℕ → Fin m} {k : ℕ} :
    IsUniversalDigits (fun i ↦ a (i + k)) ↔ IsUniversalDigits a :=
  ⟨IsUniversalDigits.shift_add, fun ha ↦ ha.shift k⟩

/-- In any base $m > 1$, no universal digit sequence is eventually periodic. -/
theorem IsUniversalDigits.not_isEventuallyPeriodicDigits {m : ℕ} (hm : 1 < m) {a : ℕ → Fin m}
    (ha : IsUniversalDigits a) : ¬ IsEventuallyPeriodicDigits a := by
  rw [isEventuallyPeriodicDigits_iff]; rintro ⟨N, p, hp, hper⟩
  let d₀ : Fin m := ⟨0, by omega⟩; let w₀ : List (Fin m) := List.replicate p d₀
  have hw₀ : w₀ ≠ [] := fun h ↦ hp.ne' (by simpa [w₀] using congrArg List.length h)
  obtain ⟨k₀, hk₀_ge, hk₀⟩ := ha.frequently_word w₀ hw₀ N
  have hzero_all (q r : ℕ) (hr : r < p) : a (k₀ + p * q + r) = d₀ := by
    induction q with
    | zero => simpa [w₀] using hk₀ ⟨r, by simpa [w₀] using hr⟩
    | succ q ih =>
      have hstep := hper (k₀ + p * q + r) (by omega)
      rw [show k₀ + p * q + r + p = k₀ + p * (q + 1) + r by ring] at hstep; exact hstep.trans ih
  obtain ⟨k₁, hk₁_ge, hk₁⟩ := ha.frequently_word [⟨1, hm⟩] (List.cons_ne_nil _ _) k₀
  have hk₁_eq : a k₁ = ⟨1, hm⟩ := by simpa using hk₁ ⟨0, by simp⟩
  have hdiv := Nat.div_add_mod (k₁ - k₀) p
  have hk₁_zero : a k₁ = d₀ := by
    rw [← show k₀ + p * ((k₁ - k₀) / p) + (k₁ - k₀) % p = k₁ by omega]
    exact hzero_all _ _ (Nat.mod_lt _ hp)
  exact Nat.zero_ne_one (congrArg Fin.val (hk₁_zero.symm.trans hk₁_eq))

/-- In any base $m > 1$, a universal digit sequence evaluates under `Real.ofDigits` to $(0, 1)$. -/
theorem IsUniversalDigits.ofDigits_mem_Ioo {m : ℕ} (hm : 1 < m) {a : ℕ → Fin m}
    (ha : IsUniversalDigits a) : ofDigits a ∈ Set.Ioo (0 : ℝ) 1 := by
  have hIco := (ha.isProperDigits hm).ofDigits_mem_Ico hm
  refine ⟨lt_of_le_of_ne hIco.1 fun h0 ↦ ?_, hIco.2⟩
  obtain ⟨k₀, hk₀⟩ := ha [⟨1, hm⟩] (List.cons_ne_nil _ _)
  have hk₀_one : a k₀ = ⟨1, hm⟩ := by simpa using hk₀ ⟨0, by simp⟩
  have hval := ofDigits_eq_zero_iff.mp h0.symm k₀
  rw [hk₀_one] at hval; exact Nat.one_ne_zero hval

/-- A real number $x$ *has universal base-$m$ digits* if $x = \mathrm{ofDigits}(a)$ for some
universal digit sequence $a : \mathbb{N} \to \mathrm{Fin}\, m$. -/
@[expose]
def HasUniversalDigits (m : ℕ) (x : ℝ) : Prop :=
  ∃ a : ℕ → Fin m, ofDigits a = x ∧ IsUniversalDigits a

/-- Definitional equality for `Real.HasUniversalDigits`. -/
theorem hasUniversalDigits_def (m : ℕ) (x : ℝ) :
    HasUniversalDigits m x = ∃ a : ℕ → Fin m, ofDigits a = x ∧ IsUniversalDigits a := rfl

/-- Characterization of `Real.HasUniversalDigits` via a universal base-$m$ digit sequence. -/
theorem hasUniversalDigits_iff {m : ℕ} {x : ℝ} :
    HasUniversalDigits m x ↔ ∃ a : ℕ → Fin m, ofDigits a = x ∧ IsUniversalDigits a := Iff.rfl

/-- For $m > 1$, every real number with universal base-$m$ digits lies strictly in $(0, 1)$. -/
theorem HasUniversalDigits.mem_Ioo {m : ℕ} (hm : 1 < m) {x : ℝ}
    (hx : HasUniversalDigits m x) : x ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨a, rfl, ha⟩ := hx; exact ha.ofDigits_mem_Ioo hm

/-- For $m > 1$, if $x$ has universal base-$m$ digits, then every base-$m$ digit expansion $a$ with
`ofDigits a = x` is proper. -/
theorem HasUniversalDigits.isProperDigits {m : ℕ} (hm : 1 < m) {x : ℝ}
    (hx : HasUniversalDigits m x) {a : ℕ → Fin m} (ha : ofDigits a = x) :
    IsProperDigits a := by
  obtain ⟨a₀, ha₀_eq, ha₀_univ⟩ := hx
  rcases (ofDigits_eq_ofDigits_iff hm).mp (ha.trans ha₀_eq.symm) with
      rfl | ⟨n, _, ⟨_, _, ha₀_zero⟩ | ⟨_, ha₀_full, _⟩⟩
  · exact ha₀_univ.isProperDigits hm
  · obtain ⟨k₀, hk₀_ge, hk₀⟩ := ha₀_univ.frequently_word [⟨1, hm⟩] (List.cons_ne_nil _ _) (n + 1)
    have : a₀ k₀ = ⟨1, hm⟩ := by simpa using hk₀ ⟨0, by simp⟩
    have := ha₀_zero k₀ (by omega); simp_all
  · obtain ⟨k₀, hk₀_ge, hk₀⟩ :=
      ha₀_univ.frequently_word [⟨0, by omega⟩] (List.cons_ne_nil _ _) (n + 1)
    have : a₀ k₀ = ⟨0, by omega⟩ := by simpa using hk₀ ⟨0, by simp⟩
    have := ha₀_full k₀ (by omega); simp_all; omega

/-- For $m > 1$, if $x$ has universal base-$m$ digits, then `digits x m` coincides with every digit
sequence $a$ satisfying `ofDigits a = x`. -/
theorem HasUniversalDigits.digits_eq {m : ℕ} [NeZero m] (hm : 1 < m) {x : ℝ}
    (hx : HasUniversalDigits m x) {a : ℕ → Fin m} (ha : ofDigits a = x) :
    digits x m = a :=
  ha ▸ digits_ofDigits_of_isProperDigits hm (hx.isProperDigits hm ha)

/-- For $m > 1$ and $x \in [0, 1)$, $x$ has universal base-$m$ digits iff `digits x m` is
universal. -/
theorem hasUniversalDigits_iff_isUniversalDigits_digits {m : ℕ} [NeZero m] (hm : 1 < m) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    HasUniversalDigits m x ↔ IsUniversalDigits (digits x m) := by
  refine ⟨fun ⟨a, ha_eq, ha⟩ ↦ ?_, fun h ↦ ⟨digits x m, ofDigits_digits hm hx, h⟩⟩
  rw [← ha_eq, digits_ofDigits_of_isProperDigits hm (ha.isProperDigits hm)]; exact ha

/-- Every real number having universal digits in base $m > 1$ is irrational. -/
theorem HasUniversalDigits.irrational {m : ℕ} (hm : 1 < m) {x : ℝ}
    (hx : HasUniversalDigits m x) : Irrational x := by
  obtain ⟨a, rfl, ha⟩ := hx
  rw [Irrational, Set.mem_range, ofDigits_mem_range_ratCast_iff hm]
  exact ha.not_isEventuallyPeriodicDigits hm

/-- No rational number has universal digits in any base $m > 1$. -/
theorem not_hasUniversalDigits_ratCast {m : ℕ} (hm : 1 < m) (q : ℚ) :
    ¬ HasUniversalDigits m (q : ℝ) := fun h ↦ h.irrational hm ⟨q, rfl⟩

/-! ### Orbit density and nowhere-dense avoidance -/

private lemma denseRange_unitAddCircle_of_forall_Ioo {s : ℕ → ℝ}
    (hIoo : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ k : ℕ, Int.fract (s k) ∈ Set.Ioo a b) :
    DenseRange (fun k : ℕ ↦ (s k : UnitAddCircle)) := by
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]; intro z
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hcoe_fract (y : ℝ) : ((Int.fract y : ℝ) : UnitAddCircle) = (y : UnitAddCircle) :=
    QuotientAddGroup.eq.mpr ⟨⌊y⌋, by dsimp only; rw [zsmul_one, Int.fract]; ring⟩
  rw [← hcoe_fract r, _root_.mem_closure_iff]; intro U hU hrU
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.mp (hU.preimage continuous_quotient_mk') (Int.fract r) hrU
  obtain ⟨k, hk⟩ := hIoo (Int.fract r) (min (Int.fract r + δ / 2) 1) (Int.fract_nonneg r)
    (lt_min (by linarith) (Int.fract_lt_one r)) (min_le_right _ _)
  have hmem_ball : Int.fract (s k) ∈ Metric.ball (Int.fract r) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hk.1)]
    linarith [hk.2, min_le_left (Int.fract r + δ / 2) 1]
  exact ⟨(s k : UnitAddCircle), by rw [← hcoe_fract (s k)]; exact hball hmem_ball, k, rfl⟩

private lemma Icc_subset_closure_range_fract_of_forall_Ioo {s : ℕ → ℝ}
    (hIoo : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ k : ℕ, Int.fract (s k) ∈ Set.Ioo a b) :
    Set.Icc (0 : ℝ) 1 ⊆ closure (Set.range fun k : ℕ ↦ Int.fract (s k)) := by
  intro y hy; rw [Metric.mem_closure_iff]; intro ε hε
  have hab : max 0 (y - ε / 2) < min 1 (y + ε / 2) := by
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith⟩⟩
  obtain ⟨k, hk⟩ := hIoo _ _ (le_max_left _ _) hab (min_le_left _ _)
  refine ⟨Int.fract (s k), ⟨k, rfl⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hk.2, min_le_right 1 (y + ε / 2)],
    by linarith [hk.1, le_max_right 0 (y - ε / 2)]⟩

private lemma not_range_fract_subset_of_isNowhereDense_of_forall_Ioo {s : ℕ → ℝ}
    (hIoo : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ k : ℕ, Int.fract (s k) ∈ Set.Ioo a b)
    {S : Set ℝ} (hS : IsNowhereDense S) :
    ¬ Set.range (fun k : ℕ ↦ Int.fract (s k)) ⊆ S := fun hsub ↦ by
  have hIoo_sub : Set.Ioo (0 : ℝ) 1 ⊆ interior (closure S) :=
    interior_maximal (Set.Ioo_subset_Icc_self.trans
      ((Icc_subset_closure_range_fract_of_forall_Ioo hIoo).trans (closure_mono hsub))) isOpen_Ioo
  have hmem : (1 / 2 : ℝ) ∈ interior (closure S) := hIoo_sub ⟨by norm_num, by norm_num⟩
  rw [hS] at hmem; exact Set.notMem_empty _ hmem

/-- If $x$ has universal digits in base $m > 1$, then every open subinterval $(a, b) \subseteq
[0, 1]$ contains $\{m^k x\}$ for some $k \in \mathbb{N}$. -/
theorem HasUniversalDigits.exists_fract_pow_mul_mem_Ioo {m : ℕ} (hm : 1 < m) {x : ℝ}
    (hx : HasUniversalDigits m x) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ k : ℕ, Int.fract ((m : ℝ) ^ k * x) ∈ Set.Ioo a b := by
  have : NeZero m := ⟨by omega⟩; obtain ⟨u, rfl, hu⟩ := hx
  let y : ℝ := (a + b) / 2
  have hy_Ico : y ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hm_lt : |(m : ℝ)⁻¹| < 1 := by
    rw [abs_of_nonneg (by positivity)]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hm)
  have htend : Tendsto (fun L : ℕ ↦ ((m : ℝ) ^ L)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_abs_lt_one hm_lt
  obtain ⟨L₀, hL₀⟩ :=
    (htend.eventually (gt_mem_nhds (by linarith : 0 < (b - a) / 2))).exists_forall_of_atTop
  let L : ℕ := max L₀ 1
  let w : List (Fin m) := List.ofFn fun i : Fin L ↦ digits y m i
  have hw : w ≠ [] := fun hnil ↦ by
    have hlen := congrArg List.length hnil
    simp only [w, List.length_ofFn, List.length_nil] at hlen; omega
  obtain ⟨k, hk⟩ := hu w hw
  have hagree : ∀ i < L, (fun j ↦ u (j + k)) i = digits y m i := fun i hi ↦ by
    simpa only [w, List.getElem_ofFn, Nat.add_comm k i] using hk ⟨i, by simp [w, hi]⟩
  have hclose : |Int.fract ((m : ℝ) ^ k * ofDigits u) - y| < (b - a) / 2 := by
    rw [fract_pow_mul_ofDigits hm (hu.isProperDigits hm) k, ← ofDigits_digits hm hy_Ico]
    exact (abs_ofDigits_sub_ofDigits_le hagree).trans_lt (hL₀ L (le_max_left L₀ 1))
  rw [abs_lt] at hclose
  exact ⟨k, by dsimp [y] at hclose; linarith, by dsimp [y] at hclose; linarith⟩

/-- If $x$ has universal digits in base $m > 1$, then $k \mapsto m^k x \bmod 1$ is dense in
`UnitAddCircle`. -/
theorem HasUniversalDigits.denseRange_fract_pow_mul {m : ℕ} (hm : 1 < m) {x : ℝ}
    (hx : HasUniversalDigits m x) :
    DenseRange (fun k : ℕ ↦ ((m : ℝ) ^ k * x : UnitAddCircle)) :=
  denseRange_unitAddCircle_of_forall_Ioo fun _ _ ha hab hb ↦
    hx.exists_fract_pow_mul_mem_Ioo hm ha hab hb

/-- If $x$ has universal digits in base $m > 1$, then $[0, 1] \subseteq \overline{\{\{m^k x\} :
k \in \mathbb{N}\}}$. -/
theorem HasUniversalDigits.Icc_subset_closure_range_fract_pow_mul {m : ℕ} (hm : 1 < m) {x : ℝ}
    (hx : HasUniversalDigits m x) :
    Set.Icc (0 : ℝ) 1 ⊆ closure (Set.range fun k : ℕ ↦ Int.fract ((m : ℝ) ^ k * x)) :=
  Icc_subset_closure_range_fract_of_forall_Ioo fun _ _ ha hab hb ↦
    hx.exists_fract_pow_mul_mem_Ioo hm ha hab hb

/-- If $x$ has universal digits in base $m > 1$, then $\{\{m^k x\} : k \in \mathbb{N}\}$ cannot be
contained in any nowhere-dense subset $S \subseteq \mathbb{R}$. -/
theorem HasUniversalDigits.not_subset_of_isNowhereDense {m : ℕ} (hm : 1 < m) {x : ℝ}
    (hx : HasUniversalDigits m x) {S : Set ℝ} (hS : IsNowhereDense S) :
    ¬ Set.range (fun k : ℕ ↦ Int.fract ((m : ℝ) ^ k * x)) ⊆ S :=
  not_range_fract_subset_of_isNowhereDense_of_forall_Ioo
    (fun _ _ ha hab hb ↦ hx.exists_fract_pow_mul_mem_Ioo hm ha hab hb) hS

end UniversalDigits

/-! ### Big-endian radix word values and word cylinders -/

section RadixVal

/-- Big-endian natural-number value $\sum_{i < |w|} w_i m^{|w| - 1 - i}$ of a finite base-$m$
digit word $w : \mathrm{List}\, (\mathrm{Fin}\, m)$. -/
@[expose]
def radixVal {m : ℕ} : List (Fin m) → ℕ
  | [] => 0
  | d :: w => (d : ℕ) * m ^ w.length + radixVal w

/-- Definitional recursion formula for `Real.radixVal`. -/
theorem radixVal_def {m : ℕ} (w : List (Fin m)) :
    radixVal w = match w with
      | [] => 0
      | d :: u => (d : ℕ) * m ^ u.length + radixVal u := by cases w <;> rfl

@[simp, grind =]
theorem radixVal_nil {m : ℕ} : radixVal ([] : List (Fin m)) = 0 := rfl

@[simp, grind =]
theorem radixVal_cons {m : ℕ} (d : Fin m) (w : List (Fin m)) :
    radixVal (d :: w) = (d : ℕ) * m ^ w.length + radixVal w := rfl

@[simp, grind =]
theorem radixVal_append_singleton {m : ℕ} (w : List (Fin m)) (d : Fin m) :
    radixVal (w ++ [d]) = m * radixVal w + (d : ℕ) := by
  induction w with
  | nil => simp
  | cons c u ih =>
    simp only [List.cons_append, radixVal_cons, List.length_append, List.length_singleton, ih,
      pow_succ]; ring

/-- For every finite base-$m$ word $w$, `radixVal w < m ^ w.length`. -/
theorem radixVal_lt_pow {m : ℕ} : ∀ w : List (Fin m), radixVal w < m ^ w.length
  | [] => by simp
  | d :: w => by
    have ih := radixVal_lt_pow w
    have hd : (d : ℕ) + 1 ≤ m := d.isLt
    calc radixVal (d :: w) = (d : ℕ) * m ^ w.length + radixVal w := rfl
      _ < ((d : ℕ) + 1) * m ^ w.length := by nlinarith
      _ ≤ m ^ (d :: w).length := by
        rw [List.length_cons, pow_succ']; exact Nat.mul_le_mul_right _ hd

private lemma sum_ofDigitsTerm_eq_radixVal_div {m : ℕ} (a : ℕ → Fin m) :
    ∀ k : ℕ, ∑ i ∈ Finset.range k, ofDigitsTerm a i =
      (radixVal (List.ofFn fun i : Fin k ↦ a i) : ℝ) / (m : ℝ) ^ k
  | 0 => by simp
  | k + 1 => by
    have hm0 : 0 < m := Fin.pos (a 0)
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hpow_ne : (m : ℝ) ^ k ≠ 0 := by positivity
    rw [Finset.sum_range_succ, sum_ofDigitsTerm_eq_radixVal_div a k, List.ofFn_succ',
      List.concat_eq_append, radixVal_append_singleton, Nat.cast_add, Nat.cast_mul, pow_succ,
      Fin.val_last]
    simp_rw [Fin.val_castSucc]; simp only [ofDigitsTerm, pow_succ]; field_simp [hm_ne, hpow_ne]

/-- Decomposition of `Real.ofDigits` on `PiNat.wordCylinder w`. -/
theorem ofDigits_of_mem_wordCylinder {m : ℕ} {w : List (Fin m)} {a : ℕ → Fin m}
    (ha : a ∈ PiNat.wordCylinder w) :
    ofDigits a = (radixVal w : ℝ) / (m : ℝ) ^ w.length +
      ofDigits (fun i ↦ a (i + w.length)) / (m : ℝ) ^ w.length := by
  have hw_eq : (List.ofFn fun i : Fin w.length ↦ a i) = w :=
    List.ext_getElem (by simp) fun i _ hi ↦ by
      rw [List.getElem_ofFn, PiNat.mem_wordCylinder_iff.mp ha i hi]
  rw [ofDigits_eq_sum_add_ofDigits a w.length, sum_ofDigitsTerm_eq_radixVal_div a w.length, hw_eq]
  ring

private lemma natFloor_mul_div {m : ℕ} (hm : 0 < m) {y : ℝ} (hy : 0 ≤ y) :
    ⌊(m : ℝ) * y⌋₊ / m = ⌊y⌋₊ := by
  have hlo : ⌊y⌋₊ * m ≤ ⌊(m : ℝ) * y⌋₊ := Nat.le_floor <| by
    push_cast; rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Nat.floor_le hy) (Nat.cast_nonneg m)
  have hhi : ⌊(m : ℝ) * y⌋₊ < (⌊y⌋₊ + 1) * m := by
    rw [← @Nat.cast_lt ℝ]; push_cast; rw [mul_comm _ (m : ℝ)]
    exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) hy)).trans_lt
      (mul_lt_mul_of_pos_left (Nat.lt_floor_add_one y) (Nat.cast_pos.mpr hm))
  exact Nat.div_eq_of_lt_le hlo hhi

private lemma wordCylinder_append_singleton_eq {α : Type*} (u : List α) (d : α) :
    PiNat.wordCylinder (u ++ [d]) = PiNat.wordCylinder u ∩ {x : ℕ → α | x u.length = d} := by
  ext x
  simp only [PiNat.mem_wordCylinder_iff, mem_inter_iff, Set.mem_ofPred_eq, List.length_append,
    List.length_singleton]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, ?_⟩, fun ⟨hu, hd⟩ i hi ↦ ?_⟩
  · rw [h i (Nat.lt_succ_of_lt hi), List.getElem_append_left hi]
  · simpa using h u.length (Nat.lt_succ_self u.length)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [hu i hlt, List.getElem_append_left hlt]
    · simpa using hd

/-- For $x \in [0, 1)$ and base $m \ne 0$, `digits x m ∈ PiNat.wordCylinder w` iff
$x \in [\mathrm{radixVal}(w) / m^{|w|},\, (\mathrm{radixVal}(w) + 1) / m^{|w|})$. -/
theorem digits_mem_wordCylinder_iff_of_mem_Ico {m : ℕ} [NeZero m] {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (w : List (Fin m)) :
    digits x m ∈ PiNat.wordCylinder w ↔
      x ∈ Set.Ico ((radixVal w : ℝ) / (m : ℝ) ^ w.length)
        ((radixVal w + 1 : ℝ) / (m : ℝ) ^ w.length) := by
  induction w using List.reverseRecOn with
  | nil => simp [hx]
  | append_singleton u d ih =>
    have hm0 : 0 < m := NeZero.pos m
    have hpos_u : (0 : ℝ) < (m : ℝ) ^ u.length := by positivity
    have hpos_d : (0 : ℝ) < (m : ℝ) ^ (u.length + 1) := by positivity
    have hnn_u : 0 ≤ x * (m : ℝ) ^ u.length := mul_nonneg hx.1 hpos_u.le
    have hnn_d : 0 ≤ x * (m : ℝ) ^ (u.length + 1) := mul_nonneg hx.1 hpos_d.le
    have hdig : digits x m u.length = d ↔ ⌊x * (m : ℝ) ^ (u.length + 1)⌋₊ % m = (d : ℕ) := by
      simp only [digits, Fin.ext_iff, Fin.val_ofNat]
    simp only [wordCylinder_append_singleton_eq, mem_inter_iff, ih, Set.mem_ofPred_eq,
      List.length_append, List.length_singleton, radixVal_append_singleton, hdig]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hmod⟩
      have hfl_u : ⌊x * (m : ℝ) ^ u.length⌋₊ = radixVal u :=
        (Nat.floor_eq_iff hnn_u).mpr ⟨(div_le_iff₀ hpos_u).mp hlo, (lt_div_iff₀ hpos_u).mp hhi⟩
      have hdiv : ⌊x * (m : ℝ) ^ (u.length + 1)⌋₊ / m = radixVal u := by
        rw [show x * (m : ℝ) ^ (u.length + 1) = (m : ℝ) * (x * (m : ℝ) ^ u.length) by
          rw [pow_succ]; ring, natFloor_mul_div hm0 hnn_u, hfl_u]
      have hfl_next : ⌊x * (m : ℝ) ^ (u.length + 1)⌋₊ = m * radixVal u + (d : ℕ) := by
        have hdm := Nat.div_add_mod ⌊x * (m : ℝ) ^ (u.length + 1)⌋₊ m
        rwa [hdiv, hmod, eq_comm] at hdm
      obtain ⟨h1, h2⟩ := (Nat.floor_eq_iff hnn_d).mp hfl_next
      exact ⟨(div_le_iff₀ hpos_d).mpr (by exact_mod_cast h1),
        (lt_div_iff₀ hpos_d).mpr (by push_cast at h2 ⊢; exact h2)⟩
    · rintro ⟨hlo, hhi⟩
      have hmul_lo := (div_le_iff₀ hpos_d).mp hlo
      have hmul_hi := (lt_div_iff₀ hpos_d).mp hhi
      have hfl_next : ⌊x * (m : ℝ) ^ (u.length + 1)⌋₊ = m * radixVal u + (d : ℕ) :=
        (Nat.floor_eq_iff hnn_d).mpr ⟨hmul_lo, hmul_hi⟩
      have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
      have hd_leR : (d : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast d.isLt
      have hpow_eq : x * (m : ℝ) ^ (u.length + 1) = (m : ℝ) * (x * (m : ℝ) ^ u.length) := by
        rw [pow_succ]; ring
      have hu_lo : (radixVal u : ℝ) ≤ x * (m : ℝ) ^ u.length :=
        le_of_mul_le_mul_left (by push_cast at hmul_lo ⊢; nlinarith [Nat.cast_nonneg (α := ℝ) d])
          hm_posR
      have hu_hi : x * (m : ℝ) ^ u.length < (radixVal u : ℝ) + 1 :=
        lt_of_mul_lt_mul_left (by push_cast at hmul_hi ⊢; nlinarith) hm_posR.le
      exact ⟨⟨(div_le_iff₀ hpos_u).mpr hu_lo, (lt_div_iff₀ hpos_u).mpr hu_hi⟩,
        hfl_next ▸ by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt d.isLt]⟩

end RadixVal

/-! ### Normal base-$m$ digit sequences, normal numbers, and equidistribution modulo $1$ -/

section NormalNumbers

/-- A base-$m$ digit sequence $a : \mathbb{N} \to \mathrm{Fin}\, m$ is *normal* if every nonempty
finite word $w$ occurs in $a$ with asymptotic frequency $m^{-|w|}$. -/
@[expose]
def IsNormalDigits {m : ℕ} (a : ℕ → Fin m) : Prop :=
  ∀ w : List (Fin m), w ≠ [] → Tendsto
    (fun N : ℕ ↦ (((Finset.range N).filter fun k ↦
      ∀ i : Fin w.length, a (k + i.val) = w[i.val]).card : ℝ) / (N : ℝ))
    atTop (𝓝 (((m : ℝ) ^ w.length)⁻¹))

/-- Definitional equality for `Real.IsNormalDigits`. -/
theorem isNormalDigits_def {m : ℕ} (a : ℕ → Fin m) :
    IsNormalDigits a = ∀ w : List (Fin m), w ≠ [] → Tendsto
      (fun N : ℕ ↦ (((Finset.range N).filter fun k ↦
        ∀ i : Fin w.length, a (k + i.val) = w[i.val]).card : ℝ) / (N : ℝ))
      atTop (𝓝 (((m : ℝ) ^ w.length)⁻¹)) := rfl

/-- Characterization of `Real.IsNormalDigits` by asymptotic word frequencies $m^{-|w|}$. -/
theorem isNormalDigits_iff {m : ℕ} {a : ℕ → Fin m} :
    IsNormalDigits a ↔ ∀ w : List (Fin m), w ≠ [] → Tendsto
      (fun N : ℕ ↦ (((Finset.range N).filter fun k ↦
        ∀ i : Fin w.length, a (k + i.val) = w[i.val]).card : ℝ) / (N : ℝ))
      atTop (𝓝 (((m : ℝ) ^ w.length)⁻¹)) := Iff.rfl

/-- Every normal base-$m$ digit sequence is universal. -/
theorem IsNormalDigits.isUniversalDigits {m : ℕ} {a : ℕ → Fin m}
    (ha : IsNormalDigits a) : IsUniversalDigits a := by
  intro w hw; by_contra hno; push Not at hno
  have hm0 : 0 < m := Fin.pos (w.head hw)
  have hpos : (0 : ℝ) < ((m : ℝ) ^ w.length)⁻¹ := by positivity
  have hempty : ∀ N : ℕ,
      ((Finset.range N).filter fun k ↦ ∀ i : Fin w.length, a (k + i.val) = w[i.val]) = ∅ := fun N ↦
    Finset.filter_eq_empty_iff.mpr fun k _ hall ↦ by obtain ⟨i, hi⟩ := hno k; exact hi (hall i)
  have ht0 : Tendsto (fun N : ℕ ↦ (((Finset.range N).filter fun k ↦
      ∀ i : Fin w.length, a (k + i.val) = w[i.val]).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simp_rw [hempty]; simp
  exact hpos.ne' (tendsto_nhds_unique (ha w hw) ht0)

/-- In any base $m > 1$, every normal digit sequence is proper. -/
theorem IsNormalDigits.isProperDigits {m : ℕ} (hm : 1 < m) {a : ℕ → Fin m}
    (ha : IsNormalDigits a) : IsProperDigits a := ha.isUniversalDigits.isProperDigits hm

private lemma card_filter_eq_sum_ite {s : Finset ℕ} (P : ℕ → Prop) [DecidablePred P] :
    ((s.filter P).card : ℝ) = ∑ n ∈ s, if P n then (1 : ℝ) else 0 := by
  rw [Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp

private lemma abs_card_filter_range_shift_one_sub_le (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    |(((Finset.range N).filter fun n ↦ P (n + 1)).card : ℝ) -
      (((Finset.range N).filter P).card : ℝ)| ≤ 1 := by
  let f : ℕ → ℝ := fun n ↦ if P n then 1 else 0
  rw [card_filter_eq_sum_ite (fun n ↦ P (n + 1)), card_filter_eq_sum_ite P]
  change |(∑ n ∈ Finset.range N, f (n + 1)) - ∑ n ∈ Finset.range N, f n| ≤ 1
  have h1 := Finset.sum_range_succ f N; have h2 := Finset.sum_range_succ' f N
  rw [show (∑ n ∈ Finset.range N, f (n + 1)) - ∑ n ∈ Finset.range N, f n = f N - f 0 by linarith]
  dsimp only [f]; split_ifs <;> norm_num

private lemma abs_card_filter_Icc_sub_range (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    |(((Finset.Icc 1 N).filter P).card : ℝ) - (((Finset.range N).filter P).card : ℝ)| ≤ 1 := by
  have heq : (((Finset.Icc 1 N).filter P).card : ℝ) =
      (((Finset.range N).filter fun n ↦ P (n + 1)).card : ℝ) := by
    rw [card_filter_eq_sum_ite P, card_filter_eq_sum_ite (fun n ↦ P (n + 1))]
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), ih, Finset.sum_range_succ]
  rw [heq]; exact abs_card_filter_range_shift_one_sub_le P N

private lemma tendsto_of_abs_sub_le_const_div_nat {f g : ℕ → ℝ} {L C : ℝ}
    (hg : Tendsto g atTop (𝓝 L)) (hfg : ∀ N : ℕ, |f N - g N| ≤ C / (N : ℝ)) :
    Tendsto f atTop (𝓝 L) := by
  have h0 : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using tendsto_one_div_atTop_nhds_zero_nat.const_mul C
  have hdiff : Tendsto (fun N : ℕ ↦ f N - g N) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ norm_nonneg _) fun N ↦ by simpa only [sub_zero, Real.norm_eq_abs] using hfg N
  simpa only [add_zero, add_sub_cancel] using hg.add hdiff

/-- Normality of a base-$m$ digit sequence is invariant under index shifts. -/
theorem isNormalDigits_shift_iff {m : ℕ} {a : ℕ → Fin m} {k : ℕ} :
    IsNormalDigits (fun i ↦ a (i + k)) ↔ IsNormalDigits a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    have hstep (b : ℕ → Fin m) : IsNormalDigits (fun i ↦ b (i + 1)) ↔ IsNormalDigits b := by
      have hdiff (w : List (Fin m)) (N : ℕ) :
          |(((Finset.range N).filter fun n ↦ ∀ i : Fin w.length, b (n + i.val + 1) = w[i.val]).card
              : ℝ) / (N : ℝ) - (((Finset.range N).filter fun n ↦
              ∀ i : Fin w.length, b (n + i.val) = w[i.val]).card : ℝ) / (N : ℝ)| ≤
            1 / (N : ℝ) := by
        rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        rw [← sub_div, abs_div, abs_of_pos hNpos]
        simp_rw [show ∀ (n : ℕ) (i : Fin w.length), n + i.val + 1 = n + 1 + i.val by omega]
        exact div_le_div_of_nonneg_right (abs_card_filter_range_shift_one_sub_le
          (fun n ↦ ∀ i : Fin w.length, b (n + i.val) = w[i.val]) N) hNpos.le
      exact ⟨fun hb w hw ↦ tendsto_of_abs_sub_le_const_div_nat (hb w hw) fun N ↦
          (abs_sub_comm _ _).trans_le (hdiff w N),
        fun hb w hw ↦ tendsto_of_abs_sub_le_const_div_nat (hb w hw) (hdiff w)⟩
    simpa only [Nat.add_assoc, Nat.add_comm 1 k] using (ih (a := fun i ↦ a (i + 1))).trans (hstep a)

/-- For $x \in [0, 1)$ normal in base $m$, its greedy base-$m$ digit sequence is normal. -/
theorem IsNormalInBase.isNormalDigits_digits {m : ℕ} [NeZero m] {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hx_norm : IsNormalInBase m x) :
    IsNormalDigits (digits x m) := by
  intro w hw
  let w' : Fin w.length → Fin m := fun i ↦ w[i.val]
  have hlim := hx_norm.tendsto_wordCount_div w'
  rw [one_div] at hlim
  refine hlim.congr fun N ↦ ?_
  congr 2; rw [wordCount_eq_card_digits, Int.fract_eq_self.mpr hx]

/-- Every $x \in [0, 1)$ normal in base $m$ has universal base-$m$ digits. -/
theorem IsNormalInBase.hasUniversalDigits_of_mem_Ico {m : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hx_norm : IsNormalInBase m x) :
    HasUniversalDigits m x := by
  have : NeZero m := ⟨by have := hx_norm.one_lt; omega⟩
  exact ⟨digits x m, ofDigits_digits hx_norm.one_lt hx,
    (hx_norm.isNormalDigits_digits hx).isUniversalDigits⟩

/-- No rational number is normal in any base $m$. -/
theorem not_isNormalInBase_ratCast {m : ℕ} (q : ℚ) :
    ¬ IsNormalInBase m (q : ℝ) := not_isNormalInBase_of_rat ⟨q, rfl⟩

/-! ### Equidistribution modulo $1$ and integer-dilation consequences -/

private def wordOfNat (m : ℕ) [NeZero m] : ℕ → ℕ → List (Fin m)
  | 0, _ => []
  | L + 1, j => wordOfNat m L (j / m) ++ [Fin.ofNat m j]

private lemma length_wordOfNat (m : ℕ) [NeZero m] :
    ∀ L j : ℕ, (wordOfNat m L j).length = L
  | 0, _ => rfl
  | L + 1, _ => by simp [wordOfNat, length_wordOfNat m L]

private lemma radixVal_wordOfNat (m : ℕ) [NeZero m] :
    ∀ {L j : ℕ}, j < m ^ L → radixVal (wordOfNat m L j) = j
  | 0, j, hj => by simp at hj; simp [wordOfNat, hj]
  | L + 1, j, hj => by
    have hdiv : j / m < m ^ L := by rw [Nat.div_lt_iff_lt_mul (NeZero.pos m), ← pow_succ]; exact hj
    rw [wordOfNat, radixVal_append_singleton, radixVal_wordOfNat m hdiv, Fin.val_ofNat,
      Nat.div_add_mod]

private lemma digits_match_iff_fract_mem_Ico {m : ℕ} [NeZero m] (hm : 1 < m) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (w : List (Fin m)) (k : ℕ) :
    (∀ i : Fin w.length, digits x m (k + i.val) = w[i.val]) ↔
      (radixVal w : ℝ) / (m : ℝ) ^ w.length ≤ Int.fract ((m : ℝ) ^ k * x) ∧
        Int.fract ((m : ℝ) ^ k * x) < (radixVal w + 1 : ℝ) / (m : ℝ) ^ w.length := by
  have hfract : Int.fract ((m : ℝ) ^ k * x) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rw [← Set.mem_Ico, ← digits_mem_wordCylinder_iff_of_mem_Ico hfract w,
    PiNat.mem_wordCylinder_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · rw [← digits_add hm hx i k, Nat.add_comm i k]; exact h ⟨i, hi⟩
  · rw [Nat.add_comm k i.val, digits_add hm hx i.val k]; exact h i.val i.isLt

private lemma isEquidistributedModOne_of_isNormalDigits_digits {m : ℕ} [NeZero m] (hm : 1 < m)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hnorm : IsNormalDigits (digits x m)) :
    IsEquidistributedModOne (fun k : ℕ ↦ (m : ℝ) ^ k * x) := by
  set s : ℕ → ℝ := fun k ↦ (m : ℝ) ^ k * x
  rw [isEquidistributedModOne_iff_range]; intro u v hu huv hv
  rw [Metric.tendsto_atTop]; intro ε hε
  have hm_lt : |(m : ℝ)⁻¹| < 1 := by
    rw [abs_of_nonneg (by positivity)]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hm)
  have htend_pow : Tendsto (fun L : ℕ ↦ 3 * ((m : ℝ) ^ L)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hm_lt).const_mul 3
  obtain ⟨L₀, hL₀⟩ := (htend_pow.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  let L : ℕ := max L₀ 1
  have hgrid_err : 3 * ((m : ℝ) ^ L)⁻¹ < ε / 2 := hL₀ L (le_max_left L₀ 1)
  let M : ℕ := m ^ L
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (pow_pos (by omega) L)
  have hMR_eq : (M : ℝ) = (m : ℝ) ^ L := by simp [M]
  let g : ℕ → ℕ := fun k ↦ ⌊(M : ℝ) * Int.fract (s k)⌋₊
  have hg_slice (j : ℕ) (hj : j < M) :
      Tendsto (fun N : ℕ ↦ (((Finset.range N).filter fun k ↦ g k = j).card : ℝ) / (N : ℝ))
        atTop (𝓝 ((M : ℝ)⁻¹)) := by
    let w := wordOfNat m L j
    have hw_len : w.length = L := length_wordOfNat m L j
    have hw_ne : w ≠ [] := fun hnil ↦ by
      have h0 := congrArg List.length hnil; rw [hw_len, List.length_nil] at h0; omega
    rw [hMR_eq, ← hw_len]; refine (hnorm w hw_ne).congr fun N ↦ ?_
    congr 2; apply congrArg Finset.card; refine Finset.filter_congr fun k _ ↦ ?_
    rw [digits_match_iff_fract_mem_Ico hm hx w k, radixVal_wordOfNat m hj, hw_len, ← hMR_eq]
    have hnn := mul_nonneg hMR_pos.le (Int.fract_nonneg (s k)); dsimp only [g, s]
    rw [Nat.floor_eq_iff hnn, div_le_iff₀ hMR_pos, lt_div_iff₀ hMR_pos, mul_comm _ (M : ℝ)]
  have hg_finset (J : Finset ℕ) (hJ : ∀ j ∈ J, j < M) :
      Tendsto (fun N : ℕ ↦ (((Finset.range N).filter fun k ↦ g k ∈ J).card : ℝ) / (N : ℝ))
        atTop (𝓝 ((J.card : ℝ) / (M : ℝ))) := by
    have hsum_tend := tendsto_finsetSum J fun j hj ↦ hg_slice j (hJ j hj)
    rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at hsum_tend
    refine hsum_tend.congr fun N ↦ ?_; rw [← Finset.sum_div, ← Nat.cast_sum]
    congr 2; exact Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) J g
  let J_in : Finset ℕ := Finset.Ico ⌈(M : ℝ) * u⌉₊ ⌊(M : ℝ) * v⌋₊
  have hJ_in_lt : ∀ j ∈ J_in, j < M := fun j hj ↦ (Finset.mem_Ico.mp hj).2.trans_le
    ((Nat.floor_mono (mul_le_of_le_one_right hMR_pos.le hv)).trans_eq (Nat.floor_natCast M))
  let J_out : Finset ℕ := Finset.Ico ⌊(M : ℝ) * u⌋₊ (min M (⌈(M : ℝ) * v⌉₊ + 1))
  have hJ_out_lt : ∀ j ∈ J_out, j < M := fun j hj ↦
    (Finset.mem_Ico.mp hj).2.trans_le (min_le_left _ _)
  have hcard_in : v - u - 3 * ((m : ℝ) ^ L)⁻¹ ≤ (J_in.card : ℝ) / (M : ℝ) := by
    have ha_lt := Nat.ceil_lt_add_one (mul_nonneg hMR_pos.le hu)
    have hb_gt := Nat.sub_one_lt_floor ((M : ℝ) * v)
    have hdiff : (M : ℝ) * (v - u) - 3 ≤ (J_in.card : ℝ) := by
      dsimp only [J_in]; rw [Nat.card_Ico]
      rcases le_or_gt ⌈(M : ℝ) * u⌉₊ ⌊(M : ℝ) * v⌋₊ with hle | hgt
      · rw [Nat.cast_sub hle]; linarith
      · have : (⌊(M : ℝ) * v⌋₊ : ℝ) < (⌈(M : ℝ) * u⌉₊ : ℝ) := Nat.cast_lt.mpr hgt
        rw [Nat.sub_eq_zero_of_le hgt.le, Nat.cast_zero]; linarith
    rw [le_div_iff₀ hMR_pos, ← hMR_eq]
    exact (show (v - u - 3 * (M : ℝ)⁻¹) * (M : ℝ) = (M : ℝ) * (v - u) - 3 by
      field_simp [hMR_pos.ne']).trans_le hdiff
  have hcard_out : (J_out.card : ℝ) / (M : ℝ) ≤ v - u + 3 * ((m : ℝ) ^ L)⁻¹ := by
    have ha_gt := Nat.sub_one_lt_floor ((M : ℝ) * u)
    have h1R : ((min M (⌈(M : ℝ) * v⌉₊ + 1) : ℕ) : ℝ) ≤ (⌈(M : ℝ) * v⌉₊ : ℝ) + 1 := by
      exact_mod_cast min_le_right M (⌈(M : ℝ) * v⌉₊ + 1)
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hMR_pos.le (hu.trans huv.le))
    have hdiff : (J_out.card : ℝ) ≤ (M : ℝ) * (v - u) + 3 := by
      dsimp only [J_out]; rw [Nat.card_Ico]
      rcases le_or_gt ⌊(M : ℝ) * u⌋₊ (min M (⌈(M : ℝ) * v⌉₊ + 1)) with hle | hgt
      · rw [Nat.cast_sub hle]; linarith
      · rw [Nat.sub_eq_zero_of_le hgt.le, Nat.cast_zero]
        linarith [mul_nonneg hMR_pos.le (sub_nonneg.mpr huv.le)]
    rw [div_le_iff₀ hMR_pos, ← hMR_eq]; exact hdiff.trans_eq (by field_simp [hMR_pos.ne'])
  have h_in_sub (k : ℕ) (hk : g k ∈ J_in) : u ≤ Int.fract (s k) ∧ Int.fract (s k) ≤ v := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
    have hnn := mul_nonneg hMR_pos.le (Int.fract_nonneg (s k))
    have hloR : (M : ℝ) * u ≤ (g k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hlo)
    have hhiR : (g k : ℝ) + 1 ≤ (M : ℝ) * v := by
      have : ((g k + 1 : ℕ) : ℝ) ≤ (⌊(M : ℝ) * v⌋₊ : ℝ) := Nat.cast_le.mpr hhi
      push_cast at this; exact this.trans (Nat.floor_le (mul_nonneg hMR_pos.le (hu.trans huv.le)))
    exact ⟨le_of_mul_le_mul_left (hloR.trans (Nat.floor_le hnn)) hMR_pos,
      le_of_mul_le_mul_left ((Nat.lt_floor_add_one _).le.trans hhiR) hMR_pos⟩
  have h_out_sup (k : ℕ) (hk : u ≤ Int.fract (s k) ∧ Int.fract (s k) ≤ v) : g k ∈ J_out := by
    rw [Finset.mem_Ico]
    refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left hk.1 hMR_pos.le), lt_min ?_ ?_⟩
    · rw [← @Nat.cast_lt ℝ]
      exact (Nat.floor_le (mul_nonneg hMR_pos.le (Int.fract_nonneg _))).trans_lt
        (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (s k)) hMR_pos)
    · have hle : g k ≤ ⌈(M : ℝ) * v⌉₊ :=
        (Nat.floor_mono (mul_le_mul_of_nonneg_left hk.2 hMR_pos.le)).trans (Nat.floor_le_ceil _)
      omega
  set δ : ℝ := ε - 3 * ((m : ℝ) ^ L)⁻¹
  have hδ_pos : 0 < δ := sub_pos.mpr (hgrid_err.trans (half_lt_self hε))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hg_finset J_in hJ_in_lt) δ hδ_pos
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hg_finset J_out hJ_out_lt) δ hδ_pos
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  have h1 := hN₁ N (le_of_max_le_left hN); have h2 := hN₂ N (le_of_max_le_right hN)
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  have hle_in : (((Finset.range N).filter fun k ↦ g k ∈ J_in).card : ℝ) / (N : ℝ) ≤
      (((Finset.range N).filter fun k ↦ u ≤ Int.fract (s k) ∧ Int.fract (s k) ≤ v).card : ℝ) /
        (N : ℝ) := by gcongr with k; exact h_in_sub k
  have hle_out : (((Finset.range N).filter fun k ↦ u ≤ Int.fract (s k) ∧ Int.fract (s k) ≤ v).card :
      ℝ) / (N : ℝ) ≤ (((Finset.range N).filter fun k ↦ g k ∈ J_out).card : ℝ) / (N : ℝ) := by
    gcongr with k; exact h_out_sup k
  refine ⟨lt_sub_iff_add_lt.mpr ?_, sub_lt_iff_lt_add.mpr ?_⟩
  · exact ((add_lt_add_of_lt_of_le h1.1 hcard_in).trans_le
      (by rw [sub_add_cancel]; exact hle_in)).trans_eq' (by dsimp [δ]; ring)
  · exact (hle_out.trans_lt (by
      simpa [sub_add_cancel] using add_lt_add_of_lt_of_le h2.2 hcard_out)).trans_eq
      (by dsimp [δ]; ring)

/-- If $x$ is normal in base $m$, then $k \mapsto m^k x$ is equidistributed modulo $1$. -/
theorem IsNormalInBase.isEquidistributedModOne {m : ℕ} {x : ℝ}
    (hx : IsNormalInBase m x) : IsEquidistributedModOne (fun k : ℕ ↦ (m : ℝ) ^ k * x) := by
  have hm : 1 < m := hx.one_lt; have : NeZero m := ⟨by omega⟩
  let y : ℝ := Int.fract x
  have hy : y ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have hy_norm : IsNormalInBase m y := by
    have hx_eq : y + (⌊x⌋ : ℝ) = x := Int.fract_add_floor x
    rw [← hx_eq] at hx; exact (isNormalInBase_add_intCast_iff ⌊x⌋).mp hx
  refine (isEquidistributedModOne_of_isNormalDigits_digits hm hy
    (hy_norm.isNormalDigits_digits hy)).congr_eventually (Eventually.of_forall fun k ↦ ?_)
  have hexp : (m : ℝ) ^ k * x = (m : ℝ) ^ k * y + (((m : ℤ) ^ k * ⌊x⌋ : ℤ) : ℝ) := by
    dsimp only [y]; conv_lhs => rw [← Int.fract_add_floor x]
    push_cast; ring
  rw [hexp, Int.fract_add_intCast]

/-- If $x$ is normal in base $m$ and $s \in \mathbb{Z}$ is nonzero, then $k \mapsto m^k (s x)$
is equidistributed modulo $1$. -/
theorem IsNormalInBase.int_mul_isEquidistributedModOne {m : ℕ} {x : ℝ}
    (hx : IsNormalInBase m x) {s : ℤ} (hs : s ≠ 0) :
    IsEquidistributedModOne (fun k : ℕ ↦ (m : ℝ) ^ k * ((s : ℝ) * x)) := by
  simpa only [mul_left_comm (s : ℝ)] using hx.isEquidistributedModOne.int_mul hs

private lemma exists_fract_mem_Ioo_of_isEquidistributedModOne {u : ℕ → ℝ}
    (hu : IsEquidistributedModOne u) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ k : ℕ, Int.fract (u k) ∈ Set.Ioo a b := by
  by_contra hno; push Not at hno
  have hlim := (isEquidistributedModOne_iff_Ioo u).mp hu a b ha hab hb
  have hempty : ∀ N : ℕ,
      ((Finset.Icc 1 N).filter fun n ↦ a < Int.fract (u n) ∧ Int.fract (u n) < b) = ∅ := fun N ↦
    Finset.filter_eq_empty_iff.mpr fun n _ hn ↦ absurd hn (hno n)
  have ht0 : Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦
      a < Int.fract (u n) ∧ Int.fract (u n) < b).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simp_rw [hempty]; simp
  exact (sub_pos.mpr hab).ne' (tendsto_nhds_unique hlim ht0)

/-- If $x$ is normal in base $m$ and $s \in \mathbb{Z} \setminus \{0\}$, then every open
subinterval $(a, b) \subseteq [0, 1]$ contains $\{m^k (s x)\}$ for some $k \in \mathbb{N}$. -/
theorem IsNormalInBase.exists_fract_int_mul_pow_mem_Ioo {m : ℕ} {x : ℝ}
    (hx : IsNormalInBase m x) {s : ℤ} (hs : s ≠ 0) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ k : ℕ, Int.fract ((m : ℝ) ^ k * ((s : ℝ) * x)) ∈ Set.Ioo a b :=
  exists_fract_mem_Ioo_of_isEquidistributedModOne
    (hx.int_mul_isEquidistributedModOne hs) ha hab hb

/-- If $x$ is normal in base $m$ and $s \in \mathbb{Z} \setminus \{0\}$, then
$k \mapsto m^k (s x) \bmod 1$ is dense in `UnitAddCircle`. -/
theorem IsNormalInBase.denseRange_int_mul_pow {m : ℕ} {x : ℝ}
    (hx : IsNormalInBase m x) {s : ℤ} (hs : s ≠ 0) :
    DenseRange (fun k : ℕ ↦ ((m : ℝ) ^ k * ((s : ℝ) * x) : UnitAddCircle)) :=
  denseRange_unitAddCircle_of_forall_Ioo fun _ _ ha hab hb ↦
    hx.exists_fract_int_mul_pow_mem_Ioo hs ha hab hb

/-- If $x$ is normal in base $m$ and $s \in \mathbb{Z} \setminus \{0\}$, then
$\{\{m^k (s x)\} : k \in \mathbb{N}\}$ cannot be contained in any nowhere-dense set $S$. -/
theorem IsNormalInBase.not_subset_int_mul_pow_of_isNowhereDense {m : ℕ} {x : ℝ}
    (hx : IsNormalInBase m x) {s : ℤ} (hs : s ≠ 0) {S : Set ℝ} (hS : IsNowhereDense S) :
    ¬ Set.range (fun k : ℕ ↦ Int.fract ((m : ℝ) ^ k * ((s : ℝ) * x))) ⊆ S :=
  not_range_fract_subset_of_isNowhereDense_of_forall_Ioo
    (fun _ _ ha hab hb ↦ hx.exists_fract_int_mul_pow_mem_Ioo hs ha hab hb) hS

end NormalNumbers

/-! ### Uniform radix product measure, Borel's theorem, and reciprocal null transfer -/

section BorelNormalNumber

/-- Uniform `PMF` on $\mathrm{Fin}\, m$ ($m \ne 0$) assigning mass $m^{-1}$ to each digit. -/
@[expose]
noncomputable def radixUniformPMF (m : ℕ) [NeZero m] : PMF (Fin m) :=
  PMF.ofFintype (fun _ : Fin m ↦ ((m : ℝ≥0∞)⁻¹)) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m)])

/-- Definitional formula for `Real.radixUniformPMF`. -/
theorem radixUniformPMF_def (m : ℕ) [NeZero m] :
    radixUniformPMF m = PMF.ofFintype (fun _ : Fin m ↦ ((m : ℝ≥0∞)⁻¹)) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.mul_inv_cancel
          (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m)]) := rfl

@[simp, grind =]
theorem radixUniformPMF_apply {m : ℕ} [NeZero m] (d : Fin m) :
    radixUniformPMF m d = (m : ℝ≥0∞)⁻¹ := by rw [radixUniformPMF_def, PMF.ofFintype_apply]

/-- Uniform i.i.d. product probability measure on $\mathbb{N} \to \mathrm{Fin}\, m$ ($m \ne 0$). -/
@[expose]
noncomputable def radixUniformMeasure (m : ℕ) [NeZero m] : Measure (ℕ → Fin m) :=
  Measure.infinitePi fun _ : ℕ ↦ (radixUniformPMF m).toMeasure

/-- Definitional formula for `Real.radixUniformMeasure`. -/
theorem radixUniformMeasure_def (m : ℕ) [NeZero m] :
    radixUniformMeasure m = Measure.infinitePi fun _ : ℕ ↦ (radixUniformPMF m).toMeasure := rfl

/-- `Real.radixUniformMeasure m` is a probability measure on `ℕ → Fin m`. -/
instance instIsProbabilityMeasureRadixUniform (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (radixUniformMeasure m) := by rw [radixUniformMeasure_def]; infer_instance

@[simp, grind =]
theorem radixUniformMeasure_wordCylinder {m : ℕ} [NeZero m] (w : List (Fin m)) :
    radixUniformMeasure m (PiNat.wordCylinder w) = ((m : ℝ≥0∞)⁻¹) ^ w.length := by
  rw [radixUniformMeasure_def, MeasureTheory.infinitePi_wordCylinder]
  have h1 : ∀ i : Fin w.length, (radixUniformPMF m).toMeasure {w[i.val]'i.isLt} = (m : ℝ≥0∞)⁻¹ :=
    fun _ ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), radixUniformPMF_apply]
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Borel measurability of the greedy base-$m$ digit map `x ↦ digits x m` ($m \ne 0$). -/
@[fun_prop]
theorem measurable_digits {m : ℕ} [NeZero m] : Measurable (fun x : ℝ ↦ digits x m) :=
  Measurable.of_eval fun i ↦ (Measurable.of_discrete (f := Fin.ofNat m)).comp
    (Nat.measurable_floor.comp (measurable_id.mul (measurable_const (a := (m : ℝ) ^ (i + 1)))))

/-- Pushing restricted Lebesgue measure on $[0, 1)$ forward along `x ↦ digits x m` yields
`Real.radixUniformMeasure m`. -/
theorem map_digits_volume_restrict_Ico {m : ℕ} [NeZero m] :
    (volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun x : ℝ ↦ digits x m) = radixUniformMeasure m := by
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ((volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun x : ℝ ↦ digits x m)) :=
    Measure.isFiniteMeasure_map _ _
  refine MeasureTheory.measure_ext_of_wordCylinder fun w ↦ ?_
  rw [Measure.map_apply measurable_digits (PiNat.measurableSet_wordCylinder w),
    Measure.restrict_apply' measurableSet_Ico, radixUniformMeasure_wordCylinder]
  have hset : (fun x : ℝ ↦ digits x m) ⁻¹' PiNat.wordCylinder w ∩ Set.Ico (0 : ℝ) 1 =
      Set.Ico ((radixVal w : ℝ) / (m : ℝ) ^ w.length)
        ((radixVal w + 1 : ℝ) / (m : ℝ) ^ w.length) := by
    ext x
    refine ⟨fun ⟨hxw, hxI⟩ ↦ (digits_mem_wordCylinder_iff_of_mem_Ico hxI w).mp hxw, fun hxI ↦ ?_⟩
    have hm0 : 0 < m := NeZero.pos m
    have hpos : (0 : ℝ) < (m : ℝ) ^ w.length := by positivity
    have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg _) hpos.le).trans hxI.1
    have hx1 : x < 1 := hxI.2.trans_le ((div_le_one hpos).mpr (by exact_mod_cast radixVal_lt_pow w))
    exact ⟨(digits_mem_wordCylinder_iff_of_mem_Ico ⟨hx0, hx1⟩ w).mpr hxI, hx0, hx1⟩
  rw [hset, Real.volume_Ico]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hsub : ((radixVal w + 1 : ℝ) / (m : ℝ) ^ w.length) -
      ((radixVal w : ℝ) / (m : ℝ) ^ w.length) = ((m : ℝ)⁻¹) ^ w.length := by
    rw [inv_pow]; field_simp [hm_pos.ne']; ring
  rw [hsub, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hm_pos,
    ENNReal.ofReal_natCast]

/-- For $m > 1$, pushing `Real.radixUniformMeasure m` forward along `Real.ofDigits` yields
restricted Lebesgue measure on $[0, 1)$. -/
theorem map_ofDigits_radixUniformMeasure {m : ℕ} [NeZero m] (hm : 1 < m) :
    (radixUniformMeasure m).map (ofDigits (b := m)) = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  rw [← map_digits_volume_restrict_Ico (m := m),
    Measure.map_map continuous_ofDigits.measurable measurable_digits]
  refine (Measure.map_congr ?_).trans Measure.map_id
  exact ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ ofDigits_digits hm hx

/-- `Real.radixUniformMeasure m` is ergodic for `TauCeti.Probability.shift (Fin m)`. -/
theorem ergodic_shift_radixUniformMeasure (m : ℕ) [NeZero m] :
    Ergodic (TauCeti.Probability.shift (Fin m)) (radixUniformMeasure m) := by
  rw [radixUniformMeasure_def]; exact Measure.ergodic_shift_infinitePi_const _

private lemma birkhoffAverage_wordCylinder_eq_freq {m : ℕ} (w : List (Fin m)) (N : ℕ)
    (a : ℕ → Fin m) :
    birkhoffAverage ℝ (TauCeti.Probability.shift (Fin m))
      ((PiNat.wordCylinder w).indicator 1) N a =
      (((Finset.range N).filter fun k ↦
        ∀ i : Fin w.length, a (k + i.val) = w[i.val]).card : ℝ) / (N : ℝ) := by
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul]; congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmem : (TauCeti.Probability.shift (Fin m))^[k] a ∈ PiNat.wordCylinder w ↔
      ∀ i : Fin w.length, a (k + i.val) = w[i.val] := by
    rw [PiNat.mem_wordCylinder_iff]
    refine ⟨fun h i ↦ ?_, fun h i hi ↦ ?_⟩
    · simpa only [TauCeti.Probability.shift_iterate_apply, Nat.add_comm i.val k] using h i.val
        i.isLt
    · simpa only [TauCeti.Probability.shift_iterate_apply, Nat.add_comm i k] using h ⟨i, hi⟩
  by_cases hk : ∀ i : Fin w.length, a (k + i.val) = w[i.val]
  · simp [hmem.mpr hk, hk]
  · simp [mt hmem.mp hk, hk]

private lemma measurableSet_isNormalDigits {m : ℕ} :
    MeasurableSet {a : ℕ → Fin m | IsNormalDigits a} := by
  have heq : {a : ℕ → Fin m | IsNormalDigits a} =
      ⋂ (w : List (Fin m)) (_ : w ≠ []), {a : ℕ → Fin m | Tendsto
        (fun N : ℕ ↦ birkhoffAverage ℝ (TauCeti.Probability.shift (Fin m))
          ((PiNat.wordCylinder w).indicator 1) N a) atTop (𝓝 (((m : ℝ) ^ w.length)⁻¹))} := by
    ext a; simp only [Set.mem_ofPred_eq, isNormalDigits_iff, mem_iInter,
      birkhoffAverage_wordCylinder_eq_freq]
  rw [heq]; refine MeasurableSet.iInter fun w ↦ MeasurableSet.iInter fun _ ↦ ?_
  refine measurableSet_tendsto (𝓝 (((m : ℝ) ^ w.length)⁻¹)) fun N ↦ ?_
  have hfun : birkhoffAverage ℝ (TauCeti.Probability.shift (Fin m))
      ((PiNat.wordCylinder w).indicator (1 : (ℕ → Fin m) → ℝ)) N =
      fun a ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        (((PiNat.wordCylinder w).indicator (1 : (ℕ → Fin m) → ℝ)) ∘
          (TauCeti.Probability.shift (Fin m))^[k]) a := by
    ext a; simp [birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [hfun]
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    (measurable_const.indicator (PiNat.measurableSet_wordCylinder w)).comp
      (TauCeti.Probability.measurable_shift_iterate k))

/-- Almost every base-$m$ digit sequence under `Real.radixUniformMeasure m` is normal. -/
theorem ae_radixUniformMeasure_isNormalDigits (m : ℕ) [NeZero m] :
    ∀ᵐ a ∂(radixUniformMeasure m), IsNormalDigits a := by
  simp_rw [isNormalDigits_iff]; rw [ae_all_iff]; intro w
  have hae := (ergodic_shift_radixUniformMeasure m).ae_tendsto_birkhoffAverage_indicator_prob
    (PiNat.measurableSet_wordCylinder w)
  have hreal : (radixUniformMeasure m).real (PiNat.wordCylinder w) = ((m : ℝ) ^ w.length)⁻¹ := by
    rw [Measure.real, radixUniformMeasure_wordCylinder, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, inv_pow]
  rw [hreal] at hae
  filter_upwards [hae] with a ha _; simpa only [birkhoffAverage_wordCylinder_eq_freq] using ha

private def unpackBlockList {m n : ℕ} [NeZero m] [NeZero (m ^ n)] :
    List (Fin (m ^ n)) → List (Fin m)
  | [] => []
  | d :: U => List.ofFn ((Fin.radixBlockEquiv m n).symm d) ++ unpackBlockList U

private lemma length_unpackBlockList {m n : ℕ} [NeZero m] [NeZero (m ^ n)] :
    ∀ W : List (Fin (m ^ n)), (unpackBlockList W).length = W.length * n
  | [] => by simp [unpackBlockList]
  | _ :: U => by simp [unpackBlockList, length_unpackBlockList U, Nat.succ_mul, Nat.add_comm]

private lemma mem_blockDigits_wordCylinder_iff {m n : ℕ} [NeZero m] [NeZero (m ^ n)] :
    ∀ (W : List (Fin (m ^ n))) (a : ℕ → Fin m),
      blockDigits n a ∈ PiNat.wordCylinder W ↔ a ∈ PiNat.wordCylinder (unpackBlockList W)
  | [], _ => by simp [unpackBlockList]
  | d :: U, a => by
    have hshift : (fun j ↦ blockDigits n a (j + 1)) = blockDigits n (fun i ↦ a (i + n)) := by
      ext j; simp only [val_blockDigits_apply]; congr 1; ext t
      rw [show (j + 1) * n + (t : ℕ) = j * n + (t : ℕ) + n by ring]
    let w₀ := List.ofFn ((Fin.radixBlockEquiv m n).symm d)
    have hw₀ : List.ofFn ((Fin.radixBlockEquiv m n).symm d) = w₀ := rfl
    have hlen : w₀.length = n := by simp [w₀]
    have hhead : blockDigits n a 0 = d ↔ ∀ (i : ℕ) (hi : i < n), a i = w₀[i]'(by omega) := by
      rw [blockDigits_apply, ← Equiv.eq_symm_apply]
      simp only [w₀, Nat.zero_mul, Nat.zero_add, List.getElem_ofFn]
      exact ⟨fun h i hi ↦ congrFun h ⟨i, hi⟩, fun h ↦ funext fun t ↦ h t.val t.isLt⟩
    have hcons : blockDigits n a ∈ PiNat.wordCylinder (d :: U) ↔
        blockDigits n a 0 = d ∧ blockDigits n (fun i ↦ a (i + n)) ∈ PiNat.wordCylinder U := by
      rw [← hshift, PiNat.mem_wordCylinder_iff, PiNat.mem_wordCylinder_iff]
      refine ⟨fun h ↦ ⟨h 0 (Nat.zero_lt_succ _), fun j hj ↦ h (j + 1) (Nat.succ_lt_succ hj)⟩,
        fun ⟨h0, hU⟩ j hj ↦ ?_⟩
      cases j with | zero => exact h0 | succ j' => exact hU j' (Nat.lt_of_succ_lt_succ hj)
    have happ : a ∈ PiNat.wordCylinder (unpackBlockList (d :: U)) ↔
        (∀ (i : ℕ) (hi : i < n), a i = w₀[i]'(by omega)) ∧
          (fun i ↦ a (i + n)) ∈ PiNat.wordCylinder (unpackBlockList U) := by
      simp only [unpackBlockList, hw₀, PiNat.mem_wordCylinder_iff, List.length_append, hlen]
      refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨h1, h2⟩ i hi ↦ ?_⟩
      · have h' := h i (by omega); rwa [List.getElem_append_left (by omega)] at h'
      · have h' := h (n + j) (by omega)
        simp only [List.getElem_append_right (by omega : w₀.length ≤ n + j), hlen,
          Nat.add_sub_cancel_left] at h'
        simpa only [Nat.add_comm n j] using h'
      · by_cases hin : i < n
        · rw [List.getElem_append_left (by omega)]; exact h1 i hin
        · simp only [List.getElem_append_right (by omega : w₀.length ≤ i), hlen]
          simpa only [Nat.sub_add_cancel (by omega : n ≤ i)] using h2 (i - n) (by omega)
    rw [hcons, hhead, mem_blockDigits_wordCylinder_iff U, happ]

private lemma measurable_blockDigits {m : ℕ} [NeZero m] (n : ℕ) :
    Measurable (blockDigits n : (ℕ → Fin m) → (ℕ → Fin (m ^ n))) :=
  Measurable.of_eval fun j ↦ (Measurable.of_discrete (f := Fin.radixBlockEquiv m n)).comp
    (Measurable.of_eval fun t ↦ measurable_pi_apply (j * n + (t : ℕ)))

private lemma map_blockDigits_radixUniformMeasure {m n : ℕ} [NeZero m] [NeZero (m ^ n)] :
    (radixUniformMeasure m).map (blockDigits n) = radixUniformMeasure (m ^ n) := by
  have : IsFiniteMeasure ((radixUniformMeasure m).map (blockDigits n)) :=
    Measure.isFiniteMeasure_map _ _
  refine MeasureTheory.measure_ext_of_wordCylinder fun W ↦ ?_
  rw [Measure.map_apply (measurable_blockDigits n) (PiNat.measurableSet_wordCylinder W)]
  have hpre : (blockDigits n : (ℕ → Fin m) → (ℕ → Fin (m ^ n))) ⁻¹' PiNat.wordCylinder W =
      PiNat.wordCylinder (unpackBlockList W) := by
    ext a; exact mem_blockDigits_wordCylinder_iff W a
  rw [hpre, radixUniformMeasure_wordCylinder, radixUniformMeasure_wordCylinder,
    length_unpackBlockList]; push_cast; rw [mul_comm W.length n, pow_mul, ENNReal.inv_pow]

private lemma ae_radixUniformMeasure_forall_blockDigits (m : ℕ) [NeZero m] :
    ∀ᵐ a ∂(radixUniformMeasure m),
      ∀ n : ℕ, 0 < n → ∀ k : ℕ, IsNormalDigits (blockDigits n (fun i ↦ a (i + k))) := by
  rw [ae_all_iff]; intro n
  by_cases hn : 0 < n
  · simp only [hn, forall_true_left]
    have : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
    rw [ae_all_iff]; intro k
    let shiftK : (ℕ → Fin m) → (ℕ → Fin m) := fun a i ↦ a (i + k)
    have hshift_meas : Measurable shiftK := Measurable.of_eval fun i ↦ measurable_pi_apply (i + k)
    have hshift_map : (radixUniformMeasure m).map shiftK = radixUniformMeasure m := by
      rw [radixUniformMeasure_def]
      exact Measure.map_infinitePi_infinitePi_of_inj (add_left_injective k)
    have hcomp_map : (radixUniformMeasure m).map (blockDigits n ∘ shiftK) =
        radixUniformMeasure (m ^ n) := by
      rw [← Measure.map_map (measurable_blockDigits n) hshift_meas, hshift_map,
        map_blockDigits_radixUniformMeasure]
    have hae : ∀ᵐ b ∂((radixUniformMeasure m).map (blockDigits n ∘ shiftK)), IsNormalDigits b := by
      rw [hcomp_map]; exact ae_radixUniformMeasure_isNormalDigits (m ^ n)
    exact (ae_map_iff ((measurable_blockDigits n).comp hshift_meas).aemeasurable
      measurableSet_isNormalDigits).mp hae
  · exact Eventually.of_forall fun _ h ↦ (hn h).elim

private lemma measurableSet_forall_blockDigits (m : ℕ) [NeZero m] :
    MeasurableSet {a : ℕ → Fin m |
      ∀ n : ℕ, 0 < n → ∀ k : ℕ, IsNormalDigits (blockDigits n (fun i ↦ a (i + k)))} := by
  have heq : {a : ℕ → Fin m |
      ∀ n : ℕ, 0 < n → ∀ k : ℕ, IsNormalDigits (blockDigits n (fun i ↦ a (i + k)))} =
      ⋂ (n : ℕ) (_ : 0 < n) (k : ℕ), (fun a : ℕ → Fin m ↦ blockDigits n (fun i ↦ a (i + k))) ⁻¹'
        {b : ℕ → Fin (m ^ n) | IsNormalDigits b} := by ext a; simp
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun k ↦ ?_
  have : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
  exact ((measurable_blockDigits n).comp
    (Measurable.of_eval fun i ↦ measurable_pi_apply (i + k))) measurableSet_isNormalDigits

/-- **Borel's Normal Number Theorem (`Set.Ico 0 1` form)**: for $m > 1$, almost every $x \in [0, 1)$
is normal in base $m$. -/
theorem ae_restrict_Ico_isNormalInBase {m : ℕ} (hm : 1 < m) :
    ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), IsNormalInBase m x := by
  have : NeZero m := ⟨by omega⟩
  have hmap : ∀ᵐ a ∂((volume.restrict (Set.Ico (0 : ℝ) 1)).map (fun x : ℝ ↦ digits x m)),
      ∀ n : ℕ, 0 < n → ∀ k : ℕ, IsNormalDigits (blockDigits n (fun i ↦ a (i + k))) := by
    rw [map_digits_volume_restrict_Ico]; exact ae_radixUniformMeasure_forall_blockDigits m
  have hpull := (ae_map_iff measurable_digits.aemeasurable
    (measurableSet_forall_blockDigits m)).mp hmap
  filter_upwards [hpull, ae_restrict_mem measurableSet_Ico] with x hblk hx
  refine ⟨hm, fun n hn k ↦ ⟨Nat.one_lt_pow hn.ne' hm, fun b hb ↦ ?_⟩⟩
  have : NeZero (m ^ n) := ⟨pow_ne_zero n (NeZero.ne m)⟩
  let d : Fin (m ^ n) := ⟨b, hb⟩
  have hfreq := hblk n hn k [d] (List.cons_ne_nil d [])
  simp only [List.length_singleton, pow_one, Fin.forall_fin_one, Fin.val_zero, add_zero,
    List.getElem_cons_zero] at hfreq
  rw [one_div]; refine hfreq.congr fun N ↦ ?_; congr 2
  change ((Finset.range N).filter fun j ↦ blockDigits n (fun i ↦ digits x m (i + k)) j = d).card =
    digitCount (m ^ n) ((m : ℝ) ^ k * x) (d : ℕ) N
  rw [digitCount_eq_card_digits]
  refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
  rw [digits_fract_pow_mul_pow hm hn x k j, Int.fract_eq_self.mpr hx, blockDigits_apply]
  exact iff_of_eq (congrArg (· = d) (congrArg (Fin.radixBlockEquiv m n)
    (funext fun t ↦ congrArg (digits x m) (Nat.add_right_comm _ _ _))))

/-- **Borel's Normal Number Theorem (`Set.Ioo 0 1` form)**: for $m > 1$, almost every $x \in (0, 1)$
is normal in base $m$. -/
theorem ae_restrict_Ioo_isNormalInBase {m : ℕ} (hm : 1 < m) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), IsNormalInBase m x := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico]; exact ae_restrict_Ico_isNormalInBase hm

/-- For $m > 1$, almost every $x \in (0, 1)$ has universal base-$m$ digits. -/
theorem ae_restrict_Ioo_hasUniversalDigits {m : ℕ} (hm : 1 < m) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), HasUniversalDigits m x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_Ioo_isNormalInBase hm] with
    x hx hnorm
  exact hnorm.hasUniversalDigits_of_mem_Ico (Set.Ioo_subset_Ico_self hx)

/-! ### Reciprocal and fractional-reciprocal Lebesgue-null preimages on $(0, 1)$ -/

/-- If $S \subseteq \mathbb{R}$ has Lebesgue measure zero, then $\{t \in (0, 1) \mid t^{-1} \in S\}$
has Lebesgue measure zero. -/
theorem volume_preimage_inv_Ioo_eq_zero {S : Set ℝ} (hS : volume S = 0) :
    volume {t ∈ Set.Ioo (0 : ℝ) 1 | t⁻¹ ∈ S} = 0 := by
  let A : Set ℝ := S ∩ Set.Ici 1
  have hlip : LipschitzOnWith 1 (fun u : ℝ ↦ u⁻¹) A :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.2
      have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy.2
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, inv_sub_inv hx0.ne' hy0.ne',
        abs_div, abs_of_pos (mul_pos hx0 hy0), abs_sub_comm]
      exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hx.2 hy.2)
  have hsub : {t ∈ Set.Ioo (0 : ℝ) 1 | t⁻¹ ∈ S} ⊆ (fun u : ℝ ↦ u⁻¹) '' A :=
    fun t ⟨⟨ht0, ht1⟩, htS⟩ ↦ ⟨t⁻¹, ⟨htS, ((one_lt_inv₀ ht0).mpr ht1).le⟩, inv_inv t⟩
  exact measure_mono_null hsub
    (hlip.addHaar_image_eq_zero volume volume le_rfl (measure_mono_null Set.inter_subset_left hS))

/-- If $S \subseteq \mathbb{R}$ has Lebesgue measure zero, then
$\{t \in (0, 1) \mid \{t^{-1}\} \in S\}$ has Lebesgue measure zero. -/
theorem volume_preimage_fract_inv_Ioo_eq_zero {S : Set ℝ} (hS : volume S = 0) :
    volume {t ∈ Set.Ioo (0 : ℝ) 1 | Int.fract t⁻¹ ∈ S} = 0 := by
  have hsub : {u : ℝ | Int.fract u ∈ S} ⊆ ⋃ k : ℤ, (fun y : ℝ ↦ y + (k : ℝ)) '' S :=
    fun u hu ↦ mem_iUnion.mpr ⟨⌊u⌋, Int.fract u, hu, Int.fract_add_floor u⟩
  have hfract_null : volume {u : ℝ | Int.fract u ∈ S} = 0 :=
    measure_mono_null hsub (measure_iUnion_null fun k ↦ by
      rw [image_add_right, measure_preimage_add_right]; exact hS)
  exact volume_preimage_inv_Ioo_eq_zero hfract_null

/-- For $m > 1$, almost every $t \in (0, 1)$ satisfies `IsNormalInBase m (Int.fract t⁻¹)`. -/
theorem ae_restrict_Ioo_isNormalInBase_fract_inv {m : ℕ} (hm : 1 < m) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), IsNormalInBase m (Int.fract t⁻¹) := by
  have hIco := ae_restrict_Ico_isNormalInBase hm
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ico] at hIco
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
  have hsub : {a : ℝ | ¬ IsNormalInBase m (Int.fract a⁻¹)} ∩ Set.Ioo 0 1 ⊆
      {t ∈ Set.Ioo (0 : ℝ) 1 | Int.fract t⁻¹ ∈ {y : ℝ | ¬ IsNormalInBase m y} ∩ Set.Ico 0 1} :=
    fun t ht ↦ ⟨ht.2, ht.1, Int.fract_nonneg _, Int.fract_lt_one _⟩
  exact measure_mono_null hsub (volume_preimage_fract_inv_Ioo_eq_zero hIco)

/-- For $m > 1$, almost every $t \in (0, 1)$ is normal in base $m$ together with $\{t^{-1}\}$. -/
theorem ae_restrict_Ioo_isNormalInBase_and_inv {m : ℕ} (hm : 1 < m) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      IsNormalInBase m t ∧ IsNormalInBase m (Int.fract t⁻¹) :=
  (ae_restrict_Ioo_isNormalInBase hm).and (ae_restrict_Ioo_isNormalInBase_fract_inv hm)

/-- For $m > 1$, almost every $t \in (0, 1)$ and $\{t^{-1}\}$ both have universal base-$m$
digits. -/
theorem ae_restrict_Ioo_hasUniversalDigits_and_inv {m : ℕ} (hm : 1 < m) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      HasUniversalDigits m t ∧ HasUniversalDigits m (Int.fract t⁻¹) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_Ioo_isNormalInBase_and_inv hm] with t ht ⟨h1, h2⟩
  exact ⟨h1.hasUniversalDigits_of_mem_Ico (Set.Ioo_subset_Ico_self ht),
    h2.hasUniversalDigits_of_mem_Ico ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩

/-- For every base $m > 1$, there exists $t \in (0, 1)$ such that both $t$ and $\{t^{-1}\}$ are
normal in base $m$. -/
theorem exists_mem_Ioo_isNormalInBase_and_inv {m : ℕ} (hm : 1 < m) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, IsNormalInBase m t ∧ IsNormalInBase m (Int.fract t⁻¹) := by
  have hne : volume.restrict (Set.Ioo (0 : ℝ) 1) ≠ 0 := fun h0 ↦ by
    have h1 : (volume.restrict (Set.Ioo (0 : ℝ) 1)) Set.univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at h1; norm_num at h1
  have : NeBot (ae (volume.restrict (Set.Ioo (0 : ℝ) 1))) := ae_neBot.mpr hne
  exact ((ae_restrict_mem measurableSet_Ioo).and (ae_restrict_Ioo_isNormalInBase_and_inv hm)).exists

end BorelNormalNumber

/-! ### Wall's converse, Weyl/periodic criteria, and rational affine invariance -/

section WallTheoremAndWeyl

/-- If `s : ℕ → ℝ` is equidistributed modulo one, then the asymptotic frequency with which
`Int.fract (s n)` lies in `[u, v) ⊆ [0, 1]` over `Finset.range N` equals `v - u`. -/
theorem tendsto_card_filter_fract_Ico_range_of_isEquidistributedModOne
    {s : ℕ → ℝ} (hs : IsEquidistributedModOne s)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    Tendsto (fun N : ℕ ↦ (((Finset.range N).filter fun n ↦
        u ≤ Int.fract (s n) ∧ Int.fract (s n) < v).card : ℝ) / (N : ℝ))
      atTop (𝓝 (v - u)) := by
  refine tendsto_of_abs_sub_le_const_div_nat (C := 1)
    ((isEquidistributedModOne_iff_Ico s).mp hs u v hu huv hv) fun N ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN; · simp
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [← sub_div, abs_div, abs_of_pos hNp, abs_sub_comm]
  exact div_le_div_of_nonneg_right
    (abs_card_filter_Icc_sub_range (fun n ↦ u ≤ Int.fract (s n) ∧ Int.fract (s n) < v) N) hNp.le

private lemma forall_digits_add_iff_fract_pow_mul_mem_Ico {b : ℕ} [NeZero b] (hb : 1 < b)
    (x : ℝ) {k : ℕ} (w : Fin k → Fin b) (i : ℕ) :
    (∀ t : Fin k, digits (Int.fract x) b (i + (t : ℕ)) = w t) ↔
      (Fin.radixBlockToNat w : ℝ) / (b : ℝ) ^ k ≤ Int.fract ((b : ℝ) ^ i * x) ∧
        Int.fract ((b : ℝ) ^ i * x) < ((Fin.radixBlockToNat w : ℝ) + 1) / (b : ℝ) ^ k := by
  have h1 : (∀ t : Fin k, digits (Int.fract x) b (i + (t : ℕ)) = w t) ↔
      Int.fract ((b : ℝ) ^ i * x) ∈ radixCylinder b w := by
    rw [mem_radixCylinder_iff]
    refine ⟨fun h ↦ ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun t ↦ ?_⟩, fun h t ↦ ?_⟩
    · rw [digits_fract_pow_mul hb x i t.val, add_comm]; exact h t
    · have ht := h.2 t; rwa [digits_fract_pow_mul hb x i t.val, add_comm] at ht
  rw [h1, radixCylinder_eq_Ico]; rfl

private lemma wordCount_eq_card_filter_fract_pow_mul_Ico {b : ℕ} [NeZero b] (hb : 1 < b)
    (x : ℝ) {k : ℕ} (w : Fin k → Fin b) (N : ℕ) :
    wordCount b x w N = ((Finset.range N).filter fun i ↦
      (Fin.radixBlockToNat w : ℝ) / (b : ℝ) ^ k ≤ Int.fract ((b : ℝ) ^ i * x) ∧
        Int.fract ((b : ℝ) ^ i * x) < ((Fin.radixBlockToNat w : ℝ) + 1) / (b : ℝ) ^ k).card := by
  rw [wordCount_eq_card_digits]; congr 1; ext i; simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ forall_digits_add_iff_fract_pow_mul_mem_Ico hb x w i

/-- **Converse of Wall's theorem**: if `n ↦ b ^ n * x` is equidistributed modulo one (`b > 1`),
then `x` is normal in base `b`. -/
theorem isNormalInBase_of_isEquidistributedModOne_pow_mul {b : ℕ} (hb : 1 < b) {x : ℝ}
    (heq : IsEquidistributedModOne (fun n : ℕ ↦ (b : ℝ) ^ n * x)) : IsNormalInBase b x := by
  have : NeZero b := ⟨by omega⟩
  refine (isNormalInBase_iff_wordCount_of_one_lt hb x).mpr fun k _ w ↦ ?_
  let u : ℝ := (Fin.radixBlockToNat w : ℝ) / (b : ℝ) ^ k
  let v : ℝ := ((Fin.radixBlockToNat w : ℝ) + 1) / (b : ℝ) ^ k
  have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (by positivity) k
  have hv : v ≤ 1 := (div_le_one hbk_pos).mpr (by exact_mod_cast Fin.radixBlockToNat_lt w)
  have hlim := tendsto_card_filter_fract_Ico_range_of_isEquidistributedModOne heq
    (div_nonneg (Nat.cast_nonneg _) hbk_pos.le) (div_lt_div_of_pos_right (by linarith) hbk_pos) hv
  rw [show v - u = 1 / (b : ℝ) ^ k by dsimp only [u, v]; rw [← sub_div, add_sub_cancel_left]]
    at hlim
  exact hlim.congr fun N ↦ by rw [wordCount_eq_card_filter_fract_pow_mul_Ico hb x w N]

/-- **Wall's theorem (1949)**: for `b > 1`, `x` is normal in base `b` iff the geometric orbit
`n ↦ b ^ n * x` is equidistributed modulo one. -/
theorem isNormalInBase_iff_isEquidistributedModOne_pow_mul {b : ℕ} (hb : 1 < b) (x : ℝ) :
    IsNormalInBase b x ↔ IsEquidistributedModOne (fun n : ℕ ↦ (b : ℝ) ^ n * x) :=
  ⟨IsNormalInBase.isEquidistributedModOne, isNormalInBase_of_isEquidistributedModOne_pow_mul hb⟩

/-- **Weyl exponential-sum criterion for base-`b` normality (integer frequencies)**: `x` is normal
in base `b > 1` iff for every nonzero `h : ℤ`, the Cesàro averages of `e(h · b ^ n · x)`
converge to `0`. -/
theorem isNormalInBase_iff_tendsto_stdExp_int {b : ℕ} (hb : 1 < b) (x : ℝ) :
    IsNormalInBase b x ↔
      ∀ h : ℤ, h ≠ 0 → Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * x)))
        atTop (𝓝 0) :=
  (isNormalInBase_iff_isEquidistributedModOne_pow_mul hb x).trans
    (isEquidistributedModOne_iff_tendsto_stdExp_int _)

/-- **Weyl exponential-sum criterion for base-`b` normality (positive natural frequencies)**: `x` is
normal in base `b > 1` iff for every `h ≥ 1`, the Cesàro averages of `e(h · b ^ n · x)`
converge to `0`. -/
theorem isNormalInBase_iff_tendsto_stdExp_nat {b : ℕ} (hb : 1 < b) (x : ℝ) :
    IsNormalInBase b x ↔
      ∀ h : ℕ, 1 ≤ h → Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * x)))
        atTop (𝓝 0) :=
  (isNormalInBase_iff_isEquidistributedModOne_pow_mul hb x).trans
    (isEquidistributedModOne_iff_tendsto_stdExp _)

/-- Continuous `1`-periodic observable characterization of base-`b` normality (`b > 1`). -/
theorem isNormalInBase_iff_forall_periodic {b : ℕ} (hb : 1 < b) (x : ℝ) :
    IsNormalInBase b x ↔
      ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f ((b : ℝ) ^ n * x))
          atTop (𝓝 (∫ t in (0 : ℝ)..1, f t)) :=
  (isNormalInBase_iff_isEquidistributedModOne_pow_mul hb x).trans
    (isEquidistributedModOne_iff_forall_periodic _)

end WallTheoremAndWeyl

section RationalAffineInvariance
/-- **Base-power invariance (Pillai–Maxfield–Wall)**: for `b > 1` and `r ≥ 1`, `x` is normal in
base `b ^ r` iff `x` is normal in base `b`. -/
theorem isNormalInBase_pow_iff {b r : ℕ} (hb : 1 < b) (hr : 1 ≤ r) (x : ℝ) :
    IsNormalInBase (b ^ r) x ↔ IsNormalInBase b x := by
  refine ⟨fun hbr ↦ ?_, fun hbn ↦ ?_⟩
  · rw [isNormalInBase_iff_isEquidistributedModOne_pow_mul hb]
    refine isEquidistributedModOne_of_arithProg (M := r) hr fun j _ ↦ ?_
    have hbj : ((b ^ j : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero j (by omega : b ≠ 0)
    refine (hbr.isEquidistributedModOne.int_mul hbj).congr fun k ↦ ?_
    congr 1; push_cast; rw [pow_add, pow_mul]; ring
  · rw [isNormalInBase_iff]; refine ⟨one_lt_pow₀ hb (by omega), fun n hn m ↦ ?_⟩
    have h1 : (b ^ r) ^ n = b ^ (r * n) := by rw [← pow_mul]
    have h2 : ((b ^ r : ℕ) : ℝ) ^ m = (b : ℝ) ^ (r * m) := by push_cast; rw [← pow_mul]
    rw [h1, h2]; exact hbn.isSimplyNormal_pow_mul (Nat.mul_pos (by omega : 0 < r) hn) (r * m)

/-- **Multiplicatively dependent base equivalence**: if `b₁, b₂ > 1` satisfy `b₁ ^ r = b₂ ^ s`
for `r, s ≥ 1`, then normality in base `b₁` is equivalent to normality in base `b₂`. -/
theorem isNormalInBase_iff_of_pow_eq_pow {b₁ b₂ r s : ℕ}
    (hb₁ : 1 < b₁) (hb₂ : 1 < b₂) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hpow : b₁ ^ r = b₂ ^ s) (x : ℝ) : IsNormalInBase b₁ x ↔ IsNormalInBase b₂ x := by
  rw [← isNormalInBase_pow_iff hb₁ hr x, hpow, isNormalInBase_pow_iff hb₂ hs x]

private lemma exists_pow_mul_rat_eventually_periodic (b : ℕ) (r : ℚ) :
    ∃ k₀ P : ℕ, 1 ≤ P ∧ ∀ k : ℕ, k₀ ≤ k → ∀ m : ℕ,
      ∃ z : ℤ, (b : ℝ) ^ (k + m * P) * (r : ℝ) = (b : ℝ) ^ k * (r : ℝ) + (z : ℝ) := by
  let d : ℕ := r.den; have hd_pos : 0 < d := r.pos
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (d + 1) ↦ (⟨b ^ (i : ℕ) % d, Nat.mod_lt _ hd_pos⟩ : Fin d)) (by simp)
  have hmod : b ^ (i : ℕ) % d = b ^ (j : ℕ) % d := congrArg Fin.val hfij
  wlog hlt : (i : ℕ) < (j : ℕ)
  · exact this b r hd_pos j i hij.symm hfij.symm hmod.symm
      (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hij (Fin.ext h.symm)))
  refine ⟨i.val, j.val - i.val, by omega, fun k hk m ↦ ?_⟩
  have hmi : ((b : ℤ) ^ i.val) ≡ ((b : ℤ) ^ j.val) [ZMOD (d : ℤ)] := by
    have hmn : b ^ i.val ≡ b ^ j.val [MOD d] := hmod; rwa [← Int.natCast_modEq_iff] at hmn
  have hstep (n : ℕ) (hn : i.val ≤ n) :
      ∃ z : ℤ, (b : ℝ) ^ (n + (j.val - i.val)) * (r : ℝ) = (b : ℝ) ^ n * (r : ℝ) + (z : ℝ) := by
    have hdvd : (d : ℤ) ∣ (b : ℤ) ^ (n + (j.val - i.val)) - (b : ℤ) ^ n := by
      rw [show (b : ℤ) ^ (n + (j.val - i.val)) - (b : ℤ) ^ n =
          (b : ℤ) ^ (n - i.val) * ((b : ℤ) ^ j.val - (b : ℤ) ^ i.val) by
        rw [mul_sub, ← pow_add, ← pow_add, show n - i.val + j.val = n + (j.val - i.val) by omega,
          Nat.sub_add_cancel hn]]
      exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp hmi) _
    obtain ⟨q, hq⟩ := hdvd; refine ⟨q * r.num, ?_⟩
    have hqR : (b : ℝ) ^ (n + (j.val - i.val)) - (b : ℝ) ^ n = (d : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    have hdiff : ((b : ℝ) ^ (n + (j.val - i.val)) - (b : ℝ) ^ n) * (r : ℝ) =
        ((q * r.num : ℤ) : ℝ) := by
      rw [hqR, Rat.cast_def]; dsimp only [d]; push_cast
      field_simp [Nat.cast_ne_zero.mpr hd_pos.ne']
    linarith
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨z₁, hz₁⟩ := ih; obtain ⟨z₂, hz₂⟩ := hstep (k + m * (j.val - i.val)) (by omega)
    refine ⟨z₁ + z₂, ?_⟩
    rw [show k + (m + 1) * (j.val - i.val) = k + m * (j.val - i.val) + (j.val - i.val) by ring,
      hz₂, hz₁]
    push_cast; ring

/-- **Rational translation preserves base-`b` normality (Wall)**: if `x` is normal in base `b > 1`
and `r : ℚ`, then `x + r` is normal in base `b`. -/
theorem isNormalInBase_add_ratCast {b : ℕ} (hb : 1 < b) {x : ℝ}
    (hx : IsNormalInBase b x) (r : ℚ) : IsNormalInBase b (x + (r : ℝ)) := by
  obtain ⟨k₀, P, hP, hper⟩ := exists_pow_mul_rat_eventually_periodic b r
  rw [isNormalInBase_iff_isEquidistributedModOne_pow_mul hb, ← isEquidistributedModOne_shift_iff k₀]
  refine isEquidistributedModOne_of_arithProg (M := P) hP fun j _ ↦ ?_
  have heq_br := ((isNormalInBase_pow_iff hb hP x).mpr hx).isEquidistributedModOne
  have hbkj : ((b ^ (k₀ + j) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero (k₀ + j) (by omega)
  have hbase : IsEquidistributedModOne (fun m : ℕ ↦
      (b : ℝ) ^ (k₀ + j) * (((b ^ P : ℕ) : ℝ) ^ m * x) + (b : ℝ) ^ (k₀ + j) * (r : ℝ)) :=
    ((heq_br.int_mul hbkj).add_const ((b : ℝ) ^ (k₀ + j) * (r : ℝ))).congr fun m ↦ by
      congr 1; push_cast; ring
  have hex : ∀ m : ℕ, ∃ z : ℤ,
      (b : ℝ) ^ (P * m + j + k₀) * (r : ℝ) = (b : ℝ) ^ (k₀ + j) * (r : ℝ) + (z : ℝ) := fun m ↦ by
    have h1 := hper (k₀ + j) (by omega) m; convert h1 using 3; ring
  choose z hz using hex
  refine ((isEquidistributedModOne_add_int_iff _ z).mpr hbase).congr fun m ↦ ?_; congr 1
  have hpow : (b : ℝ) ^ (k₀ + j) * (((b ^ P : ℕ) : ℝ) ^ m * x) =
      (b : ℝ) ^ (P * m + j + k₀) * x := by
    push_cast; rw [← pow_mul, ← mul_assoc, ← pow_add]; congr 2; ring
  rw [add_assoc, ← hz m, hpow, ← mul_add]

/-- **Rational translation invariance**: for `b > 1` and `r : ℚ`, `x + r` is normal in base `b` iff
`x` is normal in base `b`. -/
theorem isNormalInBase_add_ratCast_iff {b : ℕ} (hb : 1 < b) (x : ℝ) (r : ℚ) :
    IsNormalInBase b (x + (r : ℝ)) ↔ IsNormalInBase b x :=
  ⟨fun h ↦ by simpa [Rat.cast_neg] using isNormalInBase_add_ratCast hb h (-r),
    fun h ↦ isNormalInBase_add_ratCast hb h r⟩

/-- **Nonzero integer scaling preserves base-`b` normality**: if `x` is normal in base `b > 1`
and `m : ℤ` is nonzero, then `m * x` is normal in base `b`. -/
theorem isNormalInBase_intCast_mul {b : ℕ} (hb : 1 < b) {x : ℝ}
    (hx : IsNormalInBase b x) {m : ℤ} (hm : m ≠ 0) : IsNormalInBase b ((m : ℝ) * x) :=
  isNormalInBase_of_isEquidistributedModOne_pow_mul hb
    ((hx.isEquidistributedModOne.int_mul hm).congr fun n ↦ by congr 1; ring)

private lemma fract_mul_div_rel {b d : ℕ} (hd_pos : (0 : ℝ) < d) (x : ℝ) (i : ℕ) :
    Int.fract ((b : ℝ) ^ i * x) =
      Int.fract ((d : ℝ) * Int.fract ((b : ℝ) ^ i * (x / (d : ℝ)))) := by
  have hmul : (b : ℝ) ^ i * x = (d : ℝ) * Int.fract ((b : ℝ) ^ i * (x / (d : ℝ))) +
      ((d * ⌊(b : ℝ) ^ i * (x / (d : ℝ))⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; field_simp [hd_pos.ne']; ring
  rw [hmul, Int.fract_add_intCast]

/-- **Positive natural division preserves base-`b` normality**: if `x` is normal in base `b > 1`
and `d > 0`, then `x / d` is normal in base `b`. -/
theorem isNormalInBase_div_natCast {b : ℕ} (hb : 1 < b) {x : ℝ}
    (hx : IsNormalInBase b x) {d : ℕ} (hd : 0 < d) : IsNormalInBase b (x / (d : ℝ)) := by
  have : NeZero b := ⟨by omega⟩; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine piatetskiShapiro_isNormalInBase hb (by positivity : (0 : ℝ) < (d : ℝ) + 1) fun k _ w ↦ ?_
  have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := pow_pos (by positivity) k
  by_cases hlarge : 1 ≤ (d : ℝ) / (b : ℝ) ^ k
  · refine eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hle1 : (wordCount b (x / (d : ℝ)) w N : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast wordCount_le _ _ w N)
    exact hle1.trans (hlarge.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      hbk_pos.le))
  · push Not at hlarge
    let L : ℝ := (d : ℝ) * ((Fin.radixBlockToNat w : ℝ) / (b : ℝ) ^ k)
    let R : ℝ := (d : ℝ) * (((Fin.radixBlockToNat w : ℝ) + 1) / (b : ℝ) ^ k)
    have hRL : R - L = (d : ℝ) / (b : ℝ) ^ k := by dsimp only [R, L]; field_simp [hbk_pos.ne']; ring
    have hRL_pos : 0 < R - L := by rw [hRL]; positivity
    let n : ℤ := ⌊L⌋; have hn_le := Int.floor_le L; have hL_lt := Int.lt_floor_add_one L
    have heq := hx.isEquidistributedModOne; have heps : (0 : ℝ) < 1 / (b : ℝ) ^ k := by positivity
    have h_split : ∀ i : ℕ, ((Fin.radixBlockToNat w : ℝ) / (b : ℝ) ^ k ≤
          Int.fract ((b : ℝ) ^ i * (x / (d : ℝ))) ∧ Int.fract ((b : ℝ) ^ i * (x / (d : ℝ))) <
          ((Fin.radixBlockToNat w : ℝ) + 1) / (b : ℝ) ^ k) →
        (R ≤ (n : ℝ) + 1 → L - n ≤ Int.fract ((b : ℝ) ^ i * x) ∧
          Int.fract ((b : ℝ) ^ i * x) < R - n) ∧
        ((n : ℝ) + 1 < R → (L - n ≤ Int.fract ((b : ℝ) ^ i * x) ∧ Int.fract ((b : ℝ) ^ i * x) < 1)
          ∨ (0 ≤ Int.fract ((b : ℝ) ^ i * x) ∧ Int.fract ((b : ℝ) ^ i * x) < R - (n + 1))) := by
      intro i hi; rw [fract_mul_div_rel hd_pos x i]
      let t := (d : ℝ) * Int.fract ((b : ℝ) ^ i * (x / (d : ℝ)))
      have htL : L ≤ t := mul_le_mul_of_nonneg_left hi.1 hd_pos.le
      have htR : t < R := mul_lt_mul_of_pos_left hi.2 hd_pos
      refine ⟨fun hR ↦ ?_, fun hR ↦ ?_⟩
      · rw [Int.fract, Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩]
        exact ⟨by linarith, by linarith⟩
      · by_cases ht1 : t < (n : ℝ) + 1
        · left; rw [Int.fract, Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩]
          exact ⟨by linarith, by linarith⟩
        · right; push Not at ht1
          have hfl : ⌊t⌋ = n + 1 := by rw [Int.floor_eq_iff]; push_cast; exact ⟨ht1, by linarith⟩
          rw [Int.fract, hfl]; push_cast; exact ⟨by linarith, by linarith⟩
    by_cases hR : R ≤ (n : ℝ) + 1
    · have hlim := tendsto_card_filter_fract_Ico_range_of_isEquidistributedModOne heq
        (u := L - n) (v := R - n) (by linarith) (by linarith) (by linarith)
      rw [show (R - n) - (L - n) = (d : ℝ) / (b : ℝ) ^ k by rw [← hRL]; ring] at hlim
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim (1 / (b : ℝ) ^ k) heps
      refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
      have hcard_le : wordCount b (x / (d : ℝ)) w N ≤ ((Finset.range N).filter fun i ↦
          L - n ≤ Int.fract ((b : ℝ) ^ i * x) ∧ Int.fract ((b : ℝ) ^ i * x) < R - n).card := by
        rw [wordCount_eq_card_filter_fract_pow_mul_Ico hb]; refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, (h_split i hi.2).1 hR⟩
      have hdist := hN₀ N hN; rw [Real.dist_eq, abs_lt] at hdist
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Nat.cast_nonneg N)).trans
        (by rw [add_div]; exact (sub_lt_iff_lt_add'.mp hdist.2).le)
    · push Not at hR; have hRL_lt : R - L < 1 := by rw [hRL]; exact hlarge
      have hlim_sum := (tendsto_card_filter_fract_Ico_range_of_isEquidistributedModOne heq
          (u := L - n) (v := 1) (by linarith) (by linarith) le_rfl).add
        (tendsto_card_filter_fract_Ico_range_of_isEquidistributedModOne heq
          (u := 0) (v := R - (n + 1)) le_rfl (by linarith) (by linarith))
      rw [show (1 - (L - n)) + (R - (n + 1) - 0) = (d : ℝ) / (b : ℝ) ^ k by
        rw [← hRL]; ring] at hlim_sum
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim_sum (1 / (b : ℝ) ^ k) heps
      refine eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
      have hcard_le : wordCount b (x / (d : ℝ)) w N ≤ ((Finset.range N).filter fun i ↦
          L - n ≤ Int.fract ((b : ℝ) ^ i * x) ∧ Int.fract ((b : ℝ) ^ i * x) < 1).card +
          ((Finset.range N).filter fun i ↦ 0 ≤ Int.fract ((b : ℝ) ^ i * x) ∧
            Int.fract ((b : ℝ) ^ i * x) < R - (n + 1)).card := by
        rw [wordCount_eq_card_filter_fract_pow_mul_Ico hb]
        refine le_trans (Finset.card_le_card fun i hi ↦ ?_) (Finset.card_union_le _ _)
        simp only [Finset.mem_filter, Finset.mem_union] at hi ⊢
        rcases (h_split i hi.2).2 hR with h | h
        · exact Or.inl ⟨hi.1, h⟩
        · exact Or.inr ⟨hi.1, h⟩
      have hdiv_le := (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le)
        (Nat.cast_nonneg (α := ℝ) N)).trans_eq (by push_cast; rw [add_div])
      have hdist := hN₀ N hN; rw [Real.dist_eq, abs_lt] at hdist
      exact hdiv_le.trans (by rw [add_div]; exact (sub_lt_iff_lt_add'.mp hdist.2).le)

/-- **Nonzero rational scaling invariance**: for `b > 1` and `q ≠ 0` (`q : ℚ`), `q * x` is normal
in base `b` iff `x` is normal in base `b`. -/
theorem isNormalInBase_ratCast_mul_iff {b : ℕ} (hb : 1 < b) (x : ℝ) {q : ℚ} (hq : q ≠ 0) :
    IsNormalInBase b ((q : ℝ) * x) ↔ IsNormalInBase b x := by
  have hfwd (y : ℝ) (c : ℚ) (hc : c ≠ 0) (hy : IsNormalInBase b y) :
      IsNormalInBase b ((c : ℝ) * y) := by
    have hdiv := isNormalInBase_div_natCast hb
      (isNormalInBase_intCast_mul hb hy (Rat.num_ne_zero.mpr hc)) c.pos
    rwa [show ((c.num : ℝ) * y) / (c.den : ℝ) = (c : ℝ) * y by
      rw [Rat.cast_def, div_mul_eq_mul_div]] at hdiv
  refine ⟨fun hqx ↦ ?_, hfwd x q hq⟩
  have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
  simpa [Rat.cast_inv, inv_mul_cancel_left₀ hqR] using hfwd _ q⁻¹ (inv_ne_zero hq) hqx

/-- **Full rational affine invariance (base-`b` normality)**: for `b > 1`, `q ≠ 0`, and `r : ℚ`,
`q * x + r` is normal in base `b` iff `x` is normal in base `b`. -/
theorem isNormalInBase_ratCast_mul_add_iff {b : ℕ} (hb : 1 < b) (x : ℝ) {q : ℚ} (hq : q ≠ 0)
    (r : ℚ) : IsNormalInBase b ((q : ℝ) * x + (r : ℝ)) ↔ IsNormalInBase b x := by
  rw [isNormalInBase_add_ratCast_iff hb ((q : ℝ) * x) r, isNormalInBase_ratCast_mul_iff hb x hq]

/-- **Full rational affine invariance (absolute normality)**: for `q ≠ 0` and `r : ℚ`, `q * x + r`
is absolutely normal iff `x` is absolutely normal. -/
theorem isAbsolutelyNormal_ratCast_mul_add_iff (x : ℝ) {q : ℚ} (hq : q ≠ 0) (r : ℚ) :
    IsAbsolutelyNormal ((q : ℝ) * x + (r : ℝ)) ↔ IsAbsolutelyNormal x :=
  isAbsolutelyNormal_iff.trans <| (forall₂_congr fun _ hb ↦
    isNormalInBase_ratCast_mul_add_iff hb x hq r).trans isAbsolutelyNormal_iff.symm
end RationalAffineInvariance

section GlobalBorelNormality
/-- **Borel's normal number theorem (single base `b > 1`, global `ℝ`)**: Lebesgue almost every
real number is normal in base `b`. -/
theorem ae_isNormalInBase {b : ℕ} (hb : 1 < b) : ∀ᵐ x : ℝ ∂volume, IsNormalInBase b x := by
  have hIco := ae_restrict_Ico_isNormalInBase hb
  rw [ae_iff, Measure.restrict_apply' measurableSet_Ico, Set.inter_comm] at hIco
  have hsub : {x : ℝ | ¬ IsNormalInBase b x} ⊆
      ⋃ k : ℤ, (fun y : ℝ ↦ y + (k : ℝ)) '' {y ∈ Set.Ico (0 : ℝ) 1 | ¬ IsNormalInBase b y} :=
    fun x hx ↦ mem_iUnion.mpr ⟨⌊x⌋, Int.fract x, ⟨⟨Int.fract_nonneg x, Int.fract_lt_one x⟩,
      fun h ↦ hx ((Int.fract_add_floor x) ▸ (isNormalInBase_add_intCast_iff ⌊x⌋).mpr h)⟩,
      Int.fract_add_floor x⟩
  rw [ae_iff]; refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  rw [image_add_right, measure_preimage_add_right]; exact hIco

/-- **Émile Borel's normal number theorem (1909, global `ℝ`)**: Lebesgue almost every real number
is absolutely normal. -/
theorem ae_isAbsolutelyNormal : ∀ᵐ x : ℝ ∂volume, IsAbsolutelyNormal x := by
  have hall : ∀ᵐ x : ℝ ∂volume, ∀ b : ℕ, 1 < b → IsNormalInBase b x := by
    rw [ae_all_iff]; exact fun b ↦ if hb : 1 < b then
      (ae_isNormalInBase hb).mono fun _ h _ ↦ h else Eventually.of_forall fun _ h ↦ absurd h hb
  filter_upwards [hall] with x hx using isAbsolutelyNormal_iff.mpr hx

/-- The set of real numbers failing absolute normality has Lebesgue measure zero. -/
theorem volume_not_isAbsolutelyNormal : volume {x : ℝ | ¬ IsAbsolutelyNormal x} = 0 :=
  ae_iff.mp ae_isAbsolutelyNormal

/-- Every nonempty open interval `(a, b) ⊆ ℝ` contains an absolutely normal real number. -/
theorem exists_isAbsolutelyNormal_in_Ioo {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, IsAbsolutelyNormal x := by
  by_contra hnone; push Not at hnone
  have hzero : volume (Set.Ioo a b) = 0 :=
    measure_mono_null (fun x hx ↦ hnone x hx) volume_not_isAbsolutelyNormal
  rw [Real.volume_Ioo] at hzero; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hzero

/-- There exists an absolutely normal real number. -/
theorem exists_isAbsolutelyNormal : ∃ x : ℝ, IsAbsolutelyNormal x :=
  let ⟨x, _, hx⟩ := exists_isAbsolutelyNormal_in_Ioo (zero_lt_one' ℝ); ⟨x, hx⟩

/-- Concrete negative Wall witness at `1 / 3`: `n ↦ 2 ^ n * (1 / 3)` is not equidistributed modulo
one. -/
theorem not_isEquidistributedModOne_pow_two_mul_one_third :
    ¬ IsEquidistributedModOne (fun n : ℕ ↦ (2 : ℝ) ^ n * (1 / 3 : ℝ)) :=
  fun heq ↦ not_isNormalInBase_two_one_third
    ((isNormalInBase_iff_isEquidistributedModOne_pow_mul one_lt_two (1 / 3 : ℝ)).mpr heq)
end GlobalBorelNormality
end Real
