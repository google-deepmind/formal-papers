module

public import PaperLib.Analysis.Gabor.Basic

import TauCeti.Analysis.MeanInequalities

/-!
# Gabor Shift-Invariant Spaces: Continuous Wiener Space, Synthesis, and Stability Definitions

Foundational definitions and upper `L^p` mapping properties for shift-invariant spaces on `ℝ`:

- Continuous Wiener amalgam space `W₀ = C(ℝ) ∩ W(L∞, ℓ¹)` (`IsContWiener`) and its `L^∞(k, k+1)`
  characterization (`isContWiener_iff_summable_iSup`).
- Single- and multi-generator synthesis series (`shiftSeries`, `multiShiftSeries`), shift-invariant
  subspaces `V^p(g)`, `V^∞(g)`, `V^∞(g₀, ..., g_{N-1})`, and uniqueness sets
  (`IsUniquenessSetInfty`, `IsMultiUniquenessSetInfty`).
- Continuity of `shiftSeries` for `g ∈ W₀`, `c ∈ ℓ^∞(ℤ)` (`continuous_shiftSeries`) and uniform
  simultaneous `ℓ^p(ℤ) → L^p(ℝ)` upper bounds (`exists_upper_bound_shiftSeries_lp`).
- Stability predicates (`HasStableShiftsLp`, `HasStableIntegerShifts`, `HasStableScaledShifts`),
  continuous `L^∞` supremum identity (`eLpNorm_top_toReal_eq_iSup`), and
  `HasStableShiftsLp.iSup_bounds_of_top`.

## References

* Alexander Ulanovskii, Ilya Zlotnikov, *Periodic Non-uniqueness Sets for Shift-invariant Spaces
  and Parity-Based Obstructions to the Frame Property for Gabor Systems*, arXiv:2606.31450
  (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexOrder

namespace Gabor

/-! ### Helper partition and exponent lemmas -/

private lemma iUnion_Ico_int_si : (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.univ := by
  ext x
  exact ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩⟩

private lemma pairwiseDisjoint_Ico_int_si :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  intro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have h1 : j < k + 1 := by exact_mod_cast hj1.trans_lt hk2
  have h2 : k < j + 1 := by exact_mod_cast hk1.trans_lt hj2
  omega

private lemma lintegral_eq_tsum_Ico_int_si (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, f x ∂volume =
      ∑' k : ℤ, ∫⁻ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), f x ∂volume := by
  rw [← setLIntegral_univ, ← iUnion_Ico_int_si,
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) pairwiseDisjoint_Ico_int_si]

private lemma setLIntegral_Ico_int_shift_si (f : ℝ → ℝ≥0∞) (k : ℤ) :
    ∫⁻ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), f x ∂volume =
      ∫⁻ x in Set.Ico (0 : ℝ) 1, f (x + k) ∂volume := by
  have hpre : (fun x : ℝ ↦ x + (k : ℝ)) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) = Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_preimage, mem_Ico]
    constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
  have hmp := measurePreserving_add_right (volume : Measure ℝ) (k : ℝ)
  rw [← hpre, ← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (k : ℝ)) f]

private lemma sub_floor_mem_Ico_si (x : ℝ) : x - (⌊x⌋ : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩

private lemma bddAbove_image_norm_of_mem_range {c : ℤ → ℂ}
    (hc : BddAbove (Set.range fun n : ℤ ↦ ‖c n‖)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℤ, ‖c n‖ ≤ M := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨max 0 C, le_max_left 0 C, fun n ↦ (hC ⟨n, rfl⟩).trans (le_max_right 0 C)⟩

private lemma uniform_shift_bound_of_majorant {g : ℝ → ℂ} {w : ℤ → ℝ}
    (hwsum : Summable w)
    (hbound : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖g (x + k)‖ ≤ w k) (t : ℝ) :
    Summable (fun k : ℤ ↦ ‖g (t - k)‖) ∧ (∑' k : ℤ, ‖g (t - k)‖) ≤ ∑' m : ℤ, w m := by
  let n : ℤ := ⌊t⌋
  have hshift : Summable (fun k : ℤ ↦ w (n - k)) := (Equiv.subLeft n).summable_iff.mpr hwsum
  have hle : ∀ k : ℤ, ‖g (t - k)‖ ≤ w (n - k) := fun k ↦ by
    simpa only [show (t - (n : ℝ)) + ((n - k : ℤ) : ℝ) = t - (k : ℝ) by push_cast; ring] using
      hbound (n - k) (t - n) (sub_floor_mem_Ico_si t)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hshift
  exact ⟨hsum, (hsum.tsum_le_tsum hle hshift).trans_eq ((Equiv.subLeft n).tsum_eq w)⟩

private lemma lintegral_enorm_le_majorant {g : ℝ → ℂ} {w : ℤ → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hwsum : Summable w)
    (hbound : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖g (x + k)‖ ≤ w k) :
    ∫⁻ x : ℝ, ‖g x‖ₑ ∂volume ≤ ENNReal.ofReal (∑' k : ℤ, w k) := by
  rw [lintegral_eq_tsum_Ico_int_si]
  refine (tsum_le_tsum fun k : ℤ ↦ ?_).trans_eq
    (ENNReal.ofReal_tsum_of_nonneg hw0 hwsum).symm
  rw [setLIntegral_Ico_int_shift_si]
  refine (setLIntegral_mono' measurableSet_Ico fun x hx ↦ ?_).trans_eq (by
    rw [setLIntegral_const, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one])
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hbound k x hx)

/-! ### Continuous Wiener space `W₀` and shift-invariant subspaces `V^p` -/

/-- Continuous Wiener amalgam space `W₀ = C(ℝ) ∩ W(L∞, ℓ¹)`. -/
def IsContWiener (g : ℝ → ℂ) : Prop :=
  Continuous g ∧ MemWienerShiftSpace g

/-- Definitional equation for `Gabor.IsContWiener`. -/
theorem isContWiener_def (g : ℝ → ℂ) :
    IsContWiener g = (Continuous g ∧ MemWienerShiftSpace g) := by rfl

/-- Characterization of `Gabor.IsContWiener`. -/
@[simp, grind =]
theorem isContWiener_iff {g : ℝ → ℂ} :
    IsContWiener g ↔ Continuous g ∧ MemWienerShiftSpace g := by rfl

/-- Continuity projection from `IsContWiener`. -/
theorem IsContWiener.continuous {g : ℝ → ℂ} (hg : IsContWiener g) : Continuous g := hg.1

/-- Wiener shift space projection from `IsContWiener`. -/
theorem IsContWiener.memWienerShiftSpace {g : ℝ → ℂ} (hg : IsContWiener g) :
    MemWienerShiftSpace g := hg.2

/-- Characterization of `MemWienerShiftSpace g` for continuous `g` via the `L^∞(k, k + 1)` norms:
`‖g‖_{W₀} = ∑_{k ∈ ℤ} ‖g‖_{L^∞(k, k + 1)} < ∞`. -/
theorem isContWiener_iff_summable_iSup {g : ℝ → ℂ} (hg : Continuous g) :
    MemWienerShiftSpace g ↔
      Summable (fun k : ℤ ↦ sSup ((fun x ↦ ‖g x‖) '' Set.Ioo (k : ℝ) ((k : ℝ) + 1))) := by
  let M : ℤ → ℝ := fun k ↦ sSup ((fun x ↦ ‖g x‖) '' Set.Ioo (k : ℝ) ((k : ℝ) + 1))
  have hne : ∀ k : ℤ, ((fun x ↦ ‖g x‖) '' Set.Ioo (k : ℝ) ((k : ℝ) + 1)).Nonempty := fun k ↦
    ⟨‖g ((k : ℝ) + 1 / 2)‖, (k : ℝ) + 1 / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hbdd : ∀ k : ℤ, BddAbove ((fun x ↦ ‖g x‖) '' Set.Ioo (k : ℝ) ((k : ℝ) + 1)) := fun k ↦
    (isCompact_Icc.bddAbove_image hg.norm.continuousOn).mono
      (Set.image_mono Set.Ioo_subset_Icc_self)
  have hM0 : ∀ k : ℤ, 0 ≤ M k := fun k ↦
    (norm_nonneg (g ((k : ℝ) + 1 / 2))).trans
      (le_csSup (hbdd k) ⟨(k : ℝ) + 1 / 2, ⟨by linarith, by linarith⟩, rfl⟩)
  constructor
  · intro hmem
    obtain ⟨_, w, _, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hmem
    refine Summable.of_nonneg_of_le hM0 (fun k ↦ csSup_le (hne k) ?_) hwsum
    rintro _ ⟨y, hy, rfl⟩
    have hy01 : y - (k : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simpa only [sub_add_cancel] using hbound k (y - k) hy01
  · intro hsum
    refine memWienerShiftSpace_iff.mpr ⟨hg.aestronglyMeasurable, M, hM0, hsum, fun k x hx ↦ ?_⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · rw [zero_add]
      let u : ℕ → ℝ := fun n ↦ (k : ℝ) + (1 : ℝ) / ((n + 1 : ℕ) + 1 : ℝ)
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hu_tend : Tendsto u atTop (nhds (k : ℝ)) := by
        simpa only [u, add_zero, Function.comp_apply, Nat.cast_add, Nat.cast_one] using
          (tendsto_const_nhds (x := (k : ℝ))).add (hdiv.comp (tendsto_add_atTop_nat 1))
      have hgu : Tendsto (fun n ↦ ‖g (u n)‖) atTop (nhds ‖g k‖) :=
        (hg.norm.continuousAt).tendsto.comp hu_tend
      refine le_of_tendsto hgu (.of_forall fun n ↦ le_csSup (hbdd k) ⟨u n, ?_, rfl⟩)
      have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
      have hlt : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) < 1 :=
        (div_lt_one hn).mpr (by push_cast; linarith)
      exact ⟨by simp only [u]; linarith [div_pos one_pos hn],
        by simp only [u, Nat.cast_add, Nat.cast_one] at *; linarith⟩
    · exact le_csSup (hbdd k) ⟨x + k, ⟨by linarith, by linarith [hx.2]⟩, rfl⟩

/-- Shift-invariant synthesis series `(c * g)(x) = ∑' n : ℤ, c n * g (x - n)`. -/
def shiftSeries (g : ℝ → ℂ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, c n * g (x - n)

/-- Definitional equation for `Gabor.shiftSeries`. -/
theorem shiftSeries_def (g : ℝ → ℂ) (c : ℤ → ℂ) (x : ℝ) :
    shiftSeries g c x = ∑' n : ℤ, c n * g (x - n) := by rfl

/-- Evaluation formula for `Gabor.shiftSeries`. -/
@[simp, grind =]
theorem shiftSeries_apply (g : ℝ → ℂ) (c : ℤ → ℂ) (x : ℝ) :
    shiftSeries g c x = ∑' n : ℤ, c n * g (x - n) := by rfl

theorem shiftSeries_zero_left (c : ℤ → ℂ) (x : ℝ) : shiftSeries (0 : ℝ → ℂ) c x = 0 := by
  simp [shiftSeries]

theorem shiftSeries_zero_right (g : ℝ → ℂ) (x : ℝ) : shiftSeries g (0 : ℤ → ℂ) x = 0 := by
  simp [shiftSeries]

theorem shiftSeries_const_mul_right (g : ℝ → ℂ) (a : ℂ) (c : ℤ → ℂ) (x : ℝ) :
    shiftSeries g (fun n ↦ a * c n) x = a * shiftSeries g c x := by
  simp only [shiftSeries_apply, mul_assoc, tsum_mul_left]

theorem shiftSeries_const_mul_left (a : ℂ) (g : ℝ → ℂ) (c : ℤ → ℂ) (x : ℝ) :
    shiftSeries (fun t ↦ a * g t) c x = a * shiftSeries g c x := by
  simp only [shiftSeries_apply, mul_left_comm, tsum_mul_left]

theorem shiftSeries_add_right {g : ℝ → ℂ} {c₁ c₂ : ℤ → ℂ} {x : ℝ}
    (h₁ : Summable fun n : ℤ ↦ c₁ n * g (x - n))
    (h₂ : Summable fun n : ℤ ↦ c₂ n * g (x - n)) :
    shiftSeries g (fun n ↦ c₁ n + c₂ n) x = shiftSeries g c₁ x + shiftSeries g c₂ x := by
  simp only [shiftSeries_apply, add_mul]
  exact h₁.tsum_add h₂

theorem shiftSeries_sub_right {g : ℝ → ℂ} {c₁ c₂ : ℤ → ℂ} {x : ℝ}
    (h₁ : Summable fun n : ℤ ↦ c₁ n * g (x - n))
    (h₂ : Summable fun n : ℤ ↦ c₂ n * g (x - n)) :
    shiftSeries g (fun n ↦ c₁ n - c₂ n) x = shiftSeries g c₁ x - shiftSeries g c₂ x := by
  simp only [shiftSeries_apply, sub_mul]
  exact h₁.tsum_sub h₂

theorem shiftSeries_add_left {g₁ g₂ : ℝ → ℂ} {c : ℤ → ℂ} {x : ℝ}
    (h₁ : Summable fun n : ℤ ↦ c n * g₁ (x - n))
    (h₂ : Summable fun n : ℤ ↦ c n * g₂ (x - n)) :
    shiftSeries (fun t ↦ g₁ t + g₂ t) c x = shiftSeries g₁ c x + shiftSeries g₂ c x := by
  simp only [shiftSeries_apply, mul_add]
  exact h₁.tsum_add h₂

theorem shiftSeries_sub_left {g₁ g₂ : ℝ → ℂ} {c : ℤ → ℂ} {x : ℝ}
    (h₁ : Summable fun n : ℤ ↦ c n * g₁ (x - n))
    (h₂ : Summable fun n : ℤ ↦ c n * g₂ (x - n)) :
    shiftSeries (fun t ↦ g₁ t - g₂ t) c x = shiftSeries g₁ c x - shiftSeries g₂ c x := by
  simp only [shiftSeries_apply, mul_sub]
  exact h₁.tsum_sub h₂

theorem summable_shiftSeries_of_bdd {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) {c : ℤ → ℂ}
    (hc : BddAbove (Set.range fun n : ℤ ↦ ‖c n‖)) (x : ℝ) :
    Summable fun n : ℤ ↦ c n * g (x - n) := by
  obtain ⟨M, _, hM⟩ := bddAbove_image_norm_of_mem_range hc
  refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((hg.summable_norm_shift x).mul_left M)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)

theorem summable_shiftSeries_of_memℓp {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (c : lp (fun _ : ℤ ↦ ℂ) p) (x : ℝ) :
    Summable fun n : ℤ ↦ c n * g (x - n) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine summable_shiftSeries_of_bdd hg ?_ x
  exact memℓp_infty_iff.mp ((lp.memℓp c).of_exponent_ge le_top)

/-- Membership in the `p`-shift-invariant space `V^p(g)` generated by integer shifts of `g`. -/
def memShiftInvariantLp (g : ℝ → ℂ) (p : ℝ≥0∞) (f : ℝ → ℂ) : Prop :=
  ∃ c : ℤ → ℂ, Memℓp c p ∧ ∀ x : ℝ, f x = shiftSeries g c x

theorem memShiftInvariantLp_def (g : ℝ → ℂ) (p : ℝ≥0∞) (f : ℝ → ℂ) :
    memShiftInvariantLp g p f = (∃ c : ℤ → ℂ, Memℓp c p ∧ ∀ x : ℝ, f x = shiftSeries g c x) := by
  rfl

@[simp, grind =]
theorem memShiftInvariantLp_iff {g : ℝ → ℂ} {p : ℝ≥0∞} {f : ℝ → ℂ} :
    memShiftInvariantLp g p f ↔
      ∃ c : ℤ → ℂ, Memℓp c p ∧ ∀ x : ℝ, f x = shiftSeries g c x := by rfl

/-- Membership in the bounded-coefficient shift-invariant space `V^∞(g)`. -/
def memShiftInvariantInfty (g : ℝ → ℂ) (f : ℝ → ℂ) : Prop :=
  ∃ c : ℤ → ℂ, BddAbove (Set.range fun n : ℤ ↦ ‖c n‖) ∧ ∀ x : ℝ, f x = shiftSeries g c x

theorem memShiftInvariantInfty_def (g : ℝ → ℂ) (f : ℝ → ℂ) :
    memShiftInvariantInfty g f =
      (∃ c : ℤ → ℂ, BddAbove (Set.range fun n : ℤ ↦ ‖c n‖) ∧
        ∀ x : ℝ, f x = shiftSeries g c x) := by rfl

@[simp, grind =]
theorem memShiftInvariantInfty_iff {g : ℝ → ℂ} {f : ℝ → ℂ} :
    memShiftInvariantInfty g f ↔
      ∃ c : ℤ → ℂ, BddAbove (Set.range fun n : ℤ ↦ ‖c n‖) ∧
        ∀ x : ℝ, f x = shiftSeries g c x := by rfl

/-- `memShiftInvariantInfty g f` coincides with `memShiftInvariantLp g ⊤ f`. -/
theorem memShiftInvariantInfty_iff_top (g f : ℝ → ℂ) :
    memShiftInvariantInfty g f ↔ memShiftInvariantLp g ⊤ f := by
  simp only [memShiftInvariantInfty_iff, memShiftInvariantLp_iff, memℓp_infty_iff]

/-- Multi-generator shift-invariant synthesis series `∑ j, shiftSeries (g j) (c j) x`. -/
def multiShiftSeries {N : ℕ} (g : Fin N → ℝ → ℂ) (c : Fin N → ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ j : Fin N, shiftSeries (g j) (c j) x

theorem multiShiftSeries_def {N : ℕ} (g : Fin N → ℝ → ℂ) (c : Fin N → ℤ → ℂ) (x : ℝ) :
    multiShiftSeries g c x = ∑ j : Fin N, shiftSeries (g j) (c j) x := by rfl

@[simp, grind =]
theorem multiShiftSeries_apply {N : ℕ} (g : Fin N → ℝ → ℂ) (c : Fin N → ℤ → ℂ) (x : ℝ) :
    multiShiftSeries g c x = ∑ j : Fin N, shiftSeries (g j) (c j) x := by rfl

/-- Membership in the multi-generator `V^∞(g₀, ..., g_{N-1})` space. -/
def memMultiShiftInvariantInfty {N : ℕ} (g : Fin N → ℝ → ℂ) (f : ℝ → ℂ) : Prop :=
  ∃ c : Fin N → ℤ → ℂ, (∀ j, BddAbove (Set.range fun n : ℤ ↦ ‖c j n‖)) ∧
    ∀ x : ℝ, f x = multiShiftSeries g c x

theorem memMultiShiftInvariantInfty_def {N : ℕ} (g : Fin N → ℝ → ℂ) (f : ℝ → ℂ) :
    memMultiShiftInvariantInfty g f =
      (∃ c : Fin N → ℤ → ℂ, (∀ j, BddAbove (Set.range fun n : ℤ ↦ ‖c j n‖)) ∧
        ∀ x : ℝ, f x = multiShiftSeries g c x) := by rfl

@[simp, grind =]
theorem memMultiShiftInvariantInfty_iff {N : ℕ} {g : Fin N → ℝ → ℂ} {f : ℝ → ℂ} :
    memMultiShiftInvariantInfty g f ↔
      ∃ c : Fin N → ℤ → ℂ, (∀ j, BddAbove (Set.range fun n : ℤ ↦ ‖c j n‖)) ∧
        ∀ x : ℝ, f x = multiShiftSeries g c x := by rfl

/-- Sampling uniqueness set for the single-generator shift-invariant space `V^∞(g)`. -/
def IsUniquenessSetInfty (g : ℝ → ℂ) (Λ : Set ℝ) : Prop :=
  ∀ f : ℝ → ℂ, memShiftInvariantInfty g f → (∀ t ∈ Λ, f t = 0) → f = 0

theorem isUniquenessSetInfty_def (g : ℝ → ℂ) (Λ : Set ℝ) :
    IsUniquenessSetInfty g Λ =
      (∀ f : ℝ → ℂ, memShiftInvariantInfty g f → (∀ t ∈ Λ, f t = 0) → f = 0) := by rfl

@[simp, grind =]
theorem isUniquenessSetInfty_iff {g : ℝ → ℂ} {Λ : Set ℝ} :
    IsUniquenessSetInfty g Λ ↔
      ∀ f : ℝ → ℂ, memShiftInvariantInfty g f → (∀ t ∈ Λ, f t = 0) → f = 0 := by rfl

/-- Sampling uniqueness set for the multi-generator shift-invariant space `V^∞(g₀, ..., g_{N-1})`.
-/
def IsMultiUniquenessSetInfty {N : ℕ} (g : Fin N → ℝ → ℂ) (Λ : Set ℝ) : Prop :=
  ∀ f : ℝ → ℂ, memMultiShiftInvariantInfty g f → (∀ t ∈ Λ, f t = 0) → f = 0

theorem isMultiUniquenessSetInfty_def {N : ℕ} (g : Fin N → ℝ → ℂ) (Λ : Set ℝ) :
    IsMultiUniquenessSetInfty g Λ =
      (∀ f : ℝ → ℂ, memMultiShiftInvariantInfty g f → (∀ t ∈ Λ, f t = 0) → f = 0) := by rfl

@[simp, grind =]
theorem isMultiUniquenessSetInfty_iff {N : ℕ} {g : Fin N → ℝ → ℂ} {Λ : Set ℝ} :
    IsMultiUniquenessSetInfty g Λ ↔
      ∀ f : ℝ → ℂ, memMultiShiftInvariantInfty g f → (∀ t ∈ Λ, f t = 0) → f = 0 := by rfl

/-! ### Continuity and upper `L^p` bounds for `shiftSeries` -/

/-- If `g ∈ W₀` and `c ∈ ℓ^∞(ℤ)`, then `shiftSeries g c` is continuous on `ℝ`. -/
theorem continuous_shiftSeries {g : ℝ → ℂ} (hcont : Continuous g) (hg : MemWienerShiftSpace g)
    {c : ℤ → ℂ} (hc : BddAbove (Set.range fun n : ℤ ↦ ‖c n‖)) :
    Continuous (shiftSeries g c) := by
  obtain ⟨M, hM0, hM⟩ := bddAbove_image_norm_of_mem_range hc
  obtain ⟨_, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  rw [continuous_iff_continuousAt]
  intro t₀
  let k₀ : ℤ := ⌊t₀⌋
  let U : Set ℝ := Set.Ioo (t₀ - 1) (t₀ + 1)
  let u : ℤ → ℝ := fun m ↦ M * (w (k₀ - 1 - m) + w (k₀ - m) + w (k₀ + 1 - m))
  have hu_sum : Summable u := by
    have hs := fun a : ℤ ↦ (Equiv.subLeft a).summable_iff.mpr hwsum
    exact (((hs (k₀ - 1)).add (hs k₀)).add (hs (k₀ + 1))).mul_left M
  refine (continuousOn_tsum (s := U) (u := u)
    (fun m ↦ (by fun_prop : Continuous fun x : ℝ ↦ c m * g (x - m)).continuousOn) hu_sum
    fun m x hx ↦ ?_).continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  rw [norm_mul]
  let n : ℤ := ⌊x⌋
  have hgn : ‖g (x - m)‖ ≤ w (n - m) := by
    simpa only [show (x - (n : ℝ)) + ((n - m : ℤ) : ℝ) = x - (m : ℝ) by push_cast; ring] using
      hbound (n - m) (x - n) (sub_floor_mem_Ico_si x)
  have hlo : k₀ - 2 < n := by
    exact_mod_cast (show ((k₀ - 2 : ℤ) : ℝ) < (n : ℝ) by
      push_cast; linarith [Int.floor_le t₀, Int.lt_floor_add_one x, hx.1])
  have hhi : n < k₀ + 2 := by
    exact_mod_cast (show (n : ℝ) < ((k₀ + 2 : ℤ) : ℝ) by
      push_cast; linarith [Int.lt_floor_add_one t₀, Int.floor_le x, hx.2])
  have hw_le : ‖g (x - m)‖ ≤ w (k₀ - 1 - m) + w (k₀ - m) + w (k₀ + 1 - m) := by
    rcases (show n = k₀ - 1 ∨ n = k₀ ∨ n = k₀ + 1 by omega) with h | h | h <;> rw [h] at hgn
    · exact hgn.trans (by linarith [hw0 (k₀ - m), hw0 (k₀ + 1 - m)])
    · exact hgn.trans (by linarith [hw0 (k₀ - 1 - m), hw0 (k₀ + 1 - m)])
    · exact hgn.trans (by linarith [hw0 (k₀ - 1 - m), hw0 (k₀ - m)])
  exact mul_le_mul (hM m) hw_le (norm_nonneg _) hM0

private lemma aestronglyMeasurable_shiftSeries {g : ℝ → ℂ} (hg : MemWienerShiftSpace g)
    {c : ℤ → ℂ} (hc : BddAbove (Set.range fun n : ℤ ↦ ‖c n‖)) :
    AEStronglyMeasurable (shiftSeries g c) volume := by
  have hmeas_term : ∀ n : ℤ, AEStronglyMeasurable (fun x : ℝ ↦ c n * g (x - n)) volume :=
    fun n ↦ aestronglyMeasurable_const.mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume (n : ℝ)).quasiMeasurePreserving)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun N : ℕ ↦ Finset.aestronglyMeasurable_fun_sum (Finset.Icc (-(N : ℤ)) N) fun n _ ↦
      hmeas_term n)
    (.of_forall fun x ↦ ?_)
  refine (summable_shiftSeries_of_bdd hg hc x).hasSum.comp
    (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun N hN k hk ↦ ?_⟩)
  have hle : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma tsum_mul_rpow_le_enorm {ι : Type*} (a u : ι → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    (∑' i, a i * u i) ^ q ≤ (∑' i, a i) ^ (q - 1) * ∑' i, a i * u i ^ q := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp
  · have hq0 : 0 < q := zero_lt_one.trans hq1
    let r : ℝ := q / (q - 1)
    have hr1 : q⁻¹ + r⁻¹ = 1 := by
      have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne'
      simp only [r, inv_div]; field_simp [hq0.ne']; ring
    have hconj : q.HolderConjugate r := Real.holderConjugate_iff.mpr ⟨hq1, hr1⟩
    have hr0 : 0 < r := hconj.symm.pos
    have hinvq : 0 < 1 / q := one_div_pos.mpr hq0
    have hinvr : 0 < 1 / r := one_div_pos.mpr hr0
    have hH := ENNReal.inner_le_Lp_mul_Lq_tsum (fun i ↦ a i ^ (1 / q) * u i)
      (fun i ↦ a i ^ (1 / r)) hconj
    have hlhs : (∑' i, (a i ^ (1 / q) * u i) * a i ^ (1 / r)) = ∑' i, a i * u i :=
      tsum_congr fun i ↦ by
        rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ hinvq.le hinvr.le,
          one_div, one_div, hr1, ENNReal.rpow_one]
    have hf : (∑' i, (a i ^ (1 / q) * u i) ^ q) = ∑' i, a i * u i ^ q :=
      tsum_congr fun i ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
          ENNReal.rpow_one]
    have hg : (∑' i, (a i ^ (1 / r)) ^ r) = ∑' i, a i :=
      tsum_congr fun i ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
    rw [hlhs, hf, hg] at hH
    have hpow := ENNReal.rpow_le_rpow hH hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
      show (1 / r) * q = q - 1 by
        have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1.ne'
        simp only [r, one_div_div]; field_simp [hq1_ne],
      mul_comm] at hpow
    exact hpow

private lemma norm_shiftSeries_le {g : ℝ → ℂ} {w : ℤ → ℝ} (hwsum : Summable w)
    (hbound : ∀ (k : ℤ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖g (x + k)‖ ≤ w k)
    {c : ℤ → ℂ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ n : ℤ, ‖c n‖ ≤ M) (x : ℝ) :
    ‖shiftSeries g c x‖ ≤ M * ∑' k : ℤ, w k := by
  have hsub := uniform_shift_bound_of_majorant hwsum hbound x
  have hterm : Summable fun n : ℤ ↦ ‖c n‖ * ‖g (x - n)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)) (hsub.1.mul_left M)
  have hterm' : Summable fun n : ℤ ↦ ‖c n * g (x - n)‖ := by simpa only [norm_mul] using hterm
  calc ‖shiftSeries g c x‖
      ≤ ∑' n : ℤ, ‖c n * g (x - n)‖ := norm_tsum_le_tsum_norm hterm'
    _ = ∑' n : ℤ, ‖c n‖ * ‖g (x - n)‖ := tsum_congr fun _ ↦ norm_mul _ _
    _ ≤ ∑' n : ℤ, M * ‖g (x - n)‖ := hterm.tsum_le_tsum
        (fun n ↦ mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)) (hsub.1.mul_left M)
    _ = M * ∑' n : ℤ, ‖g (x - n)‖ := tsum_mul_left
    _ ≤ M * ∑' k : ℤ, w k := mul_le_mul_of_nonneg_left hsub.2 hM0

private lemma ofReal_lp_norm_rpow {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    (c : lp (fun _ : ℤ ↦ ℂ) p) :
    (∑' n : ℤ, ‖c n‖ₑ ^ p.toReal) = ENNReal.ofReal (‖c‖ ^ p.toReal) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hptop
  have hhas := lp.hasSum_norm hq0 c
  rw [← hhas.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hhas.summable]
  exact tsum_congr fun n ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]

/-- Every window `g ∈ W(L∞, ℓ¹)` defines a bounded synthesis operator `ℓ^p(ℤ) → L^p(ℝ)`
simultaneously across all `1 ≤ p ≤ ∞`. -/
theorem exists_upper_bound_shiftSeries_lp {g : ℝ → ℂ} (hg : MemWienerShiftSpace g) :
    ∃ B : ℝ, 0 < B ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ c : lp (fun _ : ℤ ↦ ℂ) p,
      MemLp (shiftSeries g c) p volume ∧
        (eLpNorm (shiftSeries g c) p volume).toReal ≤ B * ‖c‖ := by
  obtain ⟨_, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
  let S : ℝ := ∑' k : ℤ, w k
  have hS0 : 0 ≤ S := tsum_nonneg hw0
  refine ⟨max 1 S, lt_of_lt_of_le zero_lt_one (le_max_left 1 S), fun p hp c ↦ ?_⟩
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hB0 : 0 ≤ max 1 S := le_trans zero_le_one (le_max_left 1 S)
  have hSB : S ≤ max 1 S := le_max_right 1 S
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hc_top : Memℓp (c : ℤ → ℂ) ⊤ := (lp.memℓp c).of_exponent_ge le_top
  have hmeas : AEStronglyMeasurable (shiftSeries g c) volume :=
    aestronglyMeasurable_shiftSeries hg (memℓp_infty_iff.mp hc_top)
  rcases eq_or_ne p ⊤ with rfl | hptop
  · have hpt_bound : ∀ x : ℝ, ‖shiftSeries g c x‖ ≤ max 1 S * ‖c‖ := fun x ↦
      (norm_shiftSeries_le hwsum hbound (norm_nonneg c)
        (lp.norm_apply_le_norm ENNReal.top_ne_zero c) x).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hSB (norm_nonneg c))
    refine ⟨memLp_top_of_bound hmeas (max 1 S * ‖c‖) (.of_forall hpt_bound), ?_⟩
    have hel : eLpNorm (shiftSeries g c) ⊤ volume ≤ ENNReal.ofReal (max 1 S * ‖c‖) := by
      rw [eLpNorm_exponent_top hmeas]
      exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpt_bound x))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hel).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hB0 (norm_nonneg c)))
  · let q : ℝ := p.toReal
    have hq1 : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hptop hp
    have hq0 : 0 < q := zero_lt_one.trans_le hq1
    have hpt_enorm : ∀ x : ℝ, ‖shiftSeries g c x‖ₑ ^ q ≤
        ENNReal.ofReal S ^ (q - 1) * ∑' n : ℤ, ‖g (x - n)‖ₑ * ‖c n‖ₑ ^ q := fun x ↦ by
      have hsub := uniform_shift_bound_of_majorant hwsum hbound x
      have h1 : ‖shiftSeries g c x‖ₑ ≤ ∑' n : ℤ, ‖g (x - n)‖ₑ * ‖c n‖ₑ :=
        eNorm_tsum_le_tsum_eNorm.trans_eq (tsum_congr fun n ↦ by rw [eNorm_mul, mul_comm])
      have h3 := tsum_mul_rpow_le_enorm (fun n : ℤ ↦ ‖g (x - n)‖ₑ) (fun n : ℤ ↦ ‖c n‖ₑ) hq1
      have h4 : (∑' n : ℤ, ‖g (x - n)‖ₑ) ≤ ENNReal.ofReal S := by
        rw [show (∑' n : ℤ, ‖g (x - n)‖ₑ) = ENNReal.ofReal (∑' n : ℤ, ‖g (x - n)‖) from by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsub.1]
          exact tsum_congr fun n ↦ (ofReal_norm (g (x - n))).symm]
        exact ENNReal.ofReal_le_ofReal hsub.2
      exact ((ENNReal.rpow_le_rpow h1 hq0.le).trans h3).trans (by gcongr)
    have hmeas_g : ∀ n : ℤ, AEMeasurable (fun x : ℝ ↦ ‖g (x - n)‖ₑ * ‖c n‖ₑ ^ q) volume :=
      fun n ↦ ((hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_right volume (n : ℝ)).quasiMeasurePreserving).eNorm).mul_const _
    have hint_g : ∀ n : ℤ, ∫⁻ x : ℝ, ‖g (x - n)‖ₑ ∂volume ≤ ENNReal.ofReal S := fun n ↦ by
      rw [lintegral_sub_right_eq_self (fun x ↦ ‖g x‖ₑ) (n : ℝ)]
      exact lintegral_enorm_le_majorant hw0 hwsum hbound
    have hlint : ∫⁻ x : ℝ, ‖shiftSeries g c x‖ₑ ^ q ∂volume ≤
        ENNReal.ofReal S ^ q * ENNReal.ofReal (‖c‖ ^ q) := by
      calc ∫⁻ x : ℝ, ‖shiftSeries g c x‖ₑ ^ q ∂volume
          ≤ ∫⁻ x : ℝ, ENNReal.ofReal S ^ (q - 1) *
              ∑' n : ℤ, ‖g (x - n)‖ₑ * ‖c n‖ₑ ^ q ∂volume := lintegral_mono hpt_enorm
        _ = ENNReal.ofReal S ^ (q - 1) *
              ∑' n : ℤ, (∫⁻ x : ℝ, ‖g (x - n)‖ₑ ∂volume) * ‖c n‖ₑ ^ q := by
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq1)
              ENNReal.ofReal_ne_top), lintegral_tsum hmeas_g]
            congr 1; exact tsum_congr fun n ↦ lintegral_mul_const' _ _
              (ENNReal.rpow_ne_top_of_nonneg hq0.le eNorm_lt_top.ne)
        _ ≤ ENNReal.ofReal S ^ (q - 1) * ∑' n : ℤ, ENNReal.ofReal S * ‖c n‖ₑ ^ q := by
            gcongr with n; exact hint_g n
        _ = (ENNReal.ofReal S ^ (q - 1) * ENNReal.ofReal S) * ∑' n : ℤ, ‖c n‖ₑ ^ q := by
            rw [ENNReal.tsum_mul_left, mul_assoc]
        _ = ENNReal.ofReal S ^ q * ENNReal.ofReal (‖c‖ ^ q) := by
            rw [ofReal_lp_norm_rpow hp hptop c]; congr 1
            rw [show ENNReal.ofReal S ^ (q - 1) * ENNReal.ofReal S =
                ENNReal.ofReal S ^ (q - 1) * ENNReal.ofReal S ^ (1 : ℝ) by rw [ENNReal.rpow_one],
              ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq1) zero_le_one, sub_add_cancel]
    have hel : eLpNorm (shiftSeries g c) p volume ≤ ENNReal.ofReal (max 1 S * ‖c‖) := by
      rw [eLpNorm_eq_eLpNorm' hp0 hptop hmeas, eLpNorm']
      refine (ENNReal.rpow_le_rpow hlint (by positivity)).trans ?_
      change (ENNReal.ofReal S ^ q * ENNReal.ofReal (‖c‖ ^ q)) ^ (1 / q) ≤
        ENNReal.ofReal (max 1 S * ‖c‖)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg c) q) (by positivity),
        ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hq0.ne', Real.rpow_one,
        ← ENNReal.ofReal_mul hS0]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hSB (norm_nonneg c))
    exact ⟨(memLp_iff_eLpNorm_of_ne_zero hp0).mpr (hel.trans_lt ENNReal.ofReal_lt_top),
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hel).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hB0 (norm_nonneg c)))⟩

/-! ### Stability of integer shifts and `L^∞` supremum characterization -/

/-- Stability of integer shifts of `g` in `L^p`: the synthesis operator `c ↦ shiftSeries g c`
is a bounded two-sided isomorphism from `ℓ^p(ℤ)` onto `V^p(g) ⊆ L^p(ℝ)`. -/
def HasStableShiftsLp (g : ℝ → ℂ) (p : ℝ≥0∞) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ c : lp (fun _ : ℤ ↦ ℂ) p,
    MemLp (shiftSeries g c) p volume ∧
      A * ‖c‖ ≤ (eLpNorm (shiftSeries g c) p volume).toReal ∧
      (eLpNorm (shiftSeries g c) p volume).toReal ≤ B * ‖c‖

theorem hasStableShiftsLp_def (g : ℝ → ℂ) (p : ℝ≥0∞) :
    HasStableShiftsLp g p =
      (∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ c : lp (fun _ : ℤ ↦ ℂ) p,
        MemLp (shiftSeries g c) p volume ∧
          A * ‖c‖ ≤ (eLpNorm (shiftSeries g c) p volume).toReal ∧
          (eLpNorm (shiftSeries g c) p volume).toReal ≤ B * ‖c‖) := by rfl

@[simp, grind =]
theorem hasStableShiftsLp_iff {g : ℝ → ℂ} {p : ℝ≥0∞} :
    HasStableShiftsLp g p ↔
      ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ c : lp (fun _ : ℤ ↦ ℂ) p,
        MemLp (shiftSeries g c) p volume ∧
          A * ‖c‖ ≤ (eLpNorm (shiftSeries g c) p volume).toReal ∧
          (eLpNorm (shiftSeries g c) p volume).toReal ≤ B * ‖c‖ := by rfl

/-- `g` has stable integer shifts across all `1 ≤ p ≤ ∞`. -/
def HasStableIntegerShifts (g : ℝ → ℂ) : Prop :=
  ∀ p : ℝ≥0∞, 1 ≤ p → HasStableShiftsLp g p

theorem hasStableIntegerShifts_def (g : ℝ → ℂ) :
    HasStableIntegerShifts g = (∀ p : ℝ≥0∞, 1 ≤ p → HasStableShiftsLp g p) := by rfl

@[simp, grind =]
theorem hasStableIntegerShifts_iff {g : ℝ → ℂ} :
    HasStableIntegerShifts g ↔ ∀ p : ℝ≥0∞, 1 ≤ p → HasStableShiftsLp g p := by rfl

theorem HasStableIntegerShifts.hasStableShiftsLp {g : ℝ → ℂ} (hg : HasStableIntegerShifts g)
    {p : ℝ≥0∞} (hp : 1 ≤ p) : HasStableShiftsLp g p := hg p hp

/-- `g` has stable `b`-scaled integer shifts if `x ↦ g (b * x)` has stable integer shifts. -/
def HasStableScaledShifts (g : ℝ → ℂ) (b : ℝ) : Prop :=
  HasStableIntegerShifts (fun x ↦ g (b * x))

theorem hasStableScaledShifts_def (g : ℝ → ℂ) (b : ℝ) :
    HasStableScaledShifts g b = HasStableIntegerShifts (fun x ↦ g (b * x)) := by rfl

@[simp, grind =]
theorem hasStableScaledShifts_iff {g : ℝ → ℂ} {b : ℝ} :
    HasStableScaledShifts g b ↔ HasStableIntegerShifts (fun x ↦ g (b * x)) := by rfl

/-- For a bounded continuous function `f : ℝ → ℂ`, its `L^∞` norm equals `⨆ x : ℝ, ‖f x‖`. -/
theorem eLpNorm_top_toReal_eq_iSup {f : ℝ → ℂ} (hcont : Continuous f)
    (hbdd : BddAbove (Set.range fun x : ℝ ↦ ‖f x‖)) :
    (eLpNorm f ⊤ volume).toReal = ⨆ x : ℝ, ‖f x‖ := by
  have hmeas : AEStronglyMeasurable f volume := hcont.aestronglyMeasurable
  have hM0 : 0 ≤ ⨆ x : ℝ, ‖f x‖ := le_trans (norm_nonneg (f 0)) (le_ciSup hbdd 0)
  have hle : eLpNorm f ⊤ volume ≤ ENNReal.ofReal (⨆ x : ℝ, ‖f x‖) := by
    rw [eLpNorm_exponent_top hmeas]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd x))
  have hlt : eLpNorm f ⊤ volume < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
  refine le_antisymm ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal hM0)) (ciSup_le fun x ↦ ?_)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hle_x : ‖f x‖ - ε / 2 ≤ (eLpNorm f ⊤ volume).toReal := by
    by_cases hpos : ‖f x‖ - ε / 2 ≤ 0
    · exact hpos.trans ENNReal.toReal_nonneg
    · push Not at hpos
      let r : ℝ := ‖f x‖ - ε / 2
      let U : Set ℝ := {y : ℝ | ENNReal.ofReal r < ‖f y‖ₑ}
      have hU_open : IsOpen U := isOpen_lt continuous_const hcont.eNorm
      have hxU : x ∈ U := by
        change ENNReal.ofReal r < ‖f x‖ₑ
        rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (norm_pos_iff.mpr (by
          intro h0; rw [h0, norm_zero] at hpos; linarith))]
        dsimp only [r]; linarith
      have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x, hxU⟩
      have hnot_ae : ¬ ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ ENNReal.ofReal r := fun hae ↦
        hU_pos.ne' (measure_mono_null (fun y hy ↦ not_le.mpr hy) (ae_iff.mp hae))
      have hr_le : ENNReal.ofReal r ≤ eLpNorm f ⊤ volume := by
        rw [eLpNorm_exponent_top hmeas]
        by_contra hlt_e
        exact hnot_ae (ae_le_eLpNormEssSup.mono fun y hy ↦ hy.trans (not_le.mp hlt_e).le)
      exact (ENNReal.toReal_ofReal hpos.le).symm.trans_le (ENNReal.toReal_mono hlt.ne hr_le)
  linarith

/-- Translates `HasStableShiftsLp g ⊤` for `g ∈ W₀` directly into two-sided
`⨆ x, ‖shiftSeries g c x‖` bounds. -/
theorem HasStableShiftsLp.iSup_bounds_of_top {g : ℝ → ℂ} (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) (hstab : HasStableShiftsLp g ⊤) :
    ∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ ∀ c : lp (fun _ : ℤ ↦ ℂ) ⊤,
      A * ‖c‖ ≤ (⨆ x : ℝ, ‖shiftSeries g c x‖) ∧
        (⨆ x : ℝ, ‖shiftSeries g c x‖) ≤ B * ‖c‖ := by
  obtain ⟨A, B, hA, hAB, h⟩ := hstab
  refine ⟨A, B, hA, hAB, fun c ↦ ?_⟩
  obtain ⟨_, hlow, hupp⟩ := h c
  have hc_bdd : BddAbove (Set.range fun n : ℤ ↦ ‖c n‖) := memℓp_infty_iff.mp (lp.memℓp c)
  have hf_bdd : BddAbove (Set.range fun x : ℝ ↦ ‖shiftSeries g c x‖) := by
    obtain ⟨M, hM0, hM⟩ := bddAbove_image_norm_of_mem_range hc_bdd
    obtain ⟨_, w, _, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hg
    exact ⟨M * ∑' k : ℤ, w k, by rintro _ ⟨x, rfl⟩; exact norm_shiftSeries_le hwsum hbound hM0 hM x⟩
  rw [← eLpNorm_top_toReal_eq_iSup (continuous_shiftSeries hcont hg hc_bdd) hf_bdd]
  exact ⟨hlow, hupp⟩

end Gabor
