module

public import PaperLib.InformationTheory.Entropy.Nonstochastic.MaximinInfo
public import PaperLib.InformationTheory.Entropy.Nonstochastic.StochasticBridge

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Channel Suprema Comparison and Post-Processing Monotonicity

Comparison of channel suprema across stochastic maximal leakage, non-stochastic maximin
information, and non-stochastic maximal guessing leakage over finite nonempty alphabets, together
with post-processing and uniform-quantizer monotonicity for maximin information and stochastic
maximal leakage:

- Hartley entropy upper bounds and post-processing data processing for maximin information
  (`PaperLib.InformationTheory.maximinInfoBase_le_hartleyEntropyBase`,
  `PaperLib.InformationTheory.maximinInfo_le_hartleyEntropy`,
  `PaperLib.InformationTheory.maximinInfoBase_le_min_hartleyEntropyBase`,
  `PaperLib.InformationTheory.maximinInfo_le_min_hartleyEntropy`,
  `PaperLib.InformationTheory.maximinInfoBase_comp_right_le`,
  `PaperLib.InformationTheory.maximinInfo_comp_right_le`).
- Uniform scalar quantizer and coarse-to-fine step-size monotonicity for maximin information
  (`PaperLib.InformationTheory.maximinInfoBase_uniformQuantizer_le`,
  `PaperLib.InformationTheory.maximinInfo_uniformQuantizer_le`,
  `PaperLib.InformationTheory.maximinInfoBase_uniformQuantizer_mul_le`,
  `PaperLib.InformationTheory.maximinInfo_uniformQuantizer_mul_le`).
- Post-processing data processing and uniform scalar quantizer monotonicity for stochastic maximal
  leakage (`PaperLib.InformationTheory.stochasticMaximalLeakageBase_map_snd_le`,
  `PaperLib.InformationTheory.stochasticMaximalLeakage_map_snd_le`,
  `PaperLib.InformationTheory.quantizedSupport`, `PaperLib.InformationTheory.quantizePMF`,
  `PaperLib.InformationTheory.stochasticMaximalLeakageBase_quantizePMF_le`,
  `PaperLib.InformationTheory.stochasticMaximalLeakage_quantizePMF_le`,
  `PaperLib.InformationTheory.stochasticMaximalLeakageBase_quantizePMF_mul_le`,
  `PaperLib.InformationTheory.stochasticMaximalLeakage_quantizePMF_mul_le`).
- Exact channel suprema for fixed-input stochastic transition kernels, non-stochastic
  maximin information, and non-stochastic maximal guessing leakage and the unified channel
  suprema comparison theorem (`PaperLib.InformationTheory.jointPMFOfKernel`,
  `PaperLib.InformationTheory.sup_stochasticMaximalLeakageBase_kernel_eq`,
  `PaperLib.InformationTheory.sup_stochasticMaximalLeakage_kernel_eq`,
  `PaperLib.InformationTheory.sup_stochasticMaximalLeakageBase_kernel_eq_of_fullSupport`,
  `PaperLib.InformationTheory.sup_stochasticMaximalLeakage_kernel_eq_of_fullSupport`,
  `PaperLib.InformationTheory.sup_uncertainChannel_maximinInfoBase_eq`,
  `PaperLib.InformationTheory.sup_uncertainChannel_maximinInfo_eq`,
  `PaperLib.InformationTheory.sup_uncertainChannel_maximalGuessingLeakageBase_eq`,
  `PaperLib.InformationTheory.sup_uncertainChannel_maximalGuessingLeakage_eq`,
  `PaperLib.InformationTheory.channel_suprema_comparisonBase`,
  `PaperLib.InformationTheory.channel_suprema_comparison`).

## Main declarations

- `PaperLib.InformationTheory.maximinInfoBase_le_hartleyEntropyBase`,
  `PaperLib.InformationTheory.maximinInfo_le_hartleyEntropy`,
  `PaperLib.InformationTheory.maximinInfoBase_comp_right_le`,
  `PaperLib.InformationTheory.maximinInfo_comp_right_le`,
  `PaperLib.InformationTheory.maximinInfoBase_uniformQuantizer_le`,
  `PaperLib.InformationTheory.maximinInfo_uniformQuantizer_le`,
  `PaperLib.InformationTheory.maximinInfoBase_uniformQuantizer_mul_le`,
  `PaperLib.InformationTheory.maximinInfo_uniformQuantizer_mul_le`.
- `PaperLib.InformationTheory.stochasticMaximalLeakageBase_map_snd_le`,
  `PaperLib.InformationTheory.stochasticMaximalLeakage_map_snd_le`,
  `PaperLib.InformationTheory.quantizedSupport`, `PaperLib.InformationTheory.quantizePMF`,
  `PaperLib.InformationTheory.stochasticMaximalLeakageBase_quantizePMF_le`,
  `PaperLib.InformationTheory.stochasticMaximalLeakage_quantizePMF_le`,
  `PaperLib.InformationTheory.stochasticMaximalLeakageBase_quantizePMF_mul_le`,
  `PaperLib.InformationTheory.stochasticMaximalLeakage_quantizePMF_mul_le`.
- `PaperLib.InformationTheory.jointPMFOfKernel`,
  `PaperLib.InformationTheory.sup_stochasticMaximalLeakageBase_kernel_eq`,
  `PaperLib.InformationTheory.sup_stochasticMaximalLeakage_kernel_eq`,
  `PaperLib.InformationTheory.sup_stochasticMaximalLeakageBase_kernel_eq_of_fullSupport`,
  `PaperLib.InformationTheory.sup_stochasticMaximalLeakage_kernel_eq_of_fullSupport`,
  `PaperLib.InformationTheory.sup_uncertainChannel_maximinInfoBase_eq`,
  `PaperLib.InformationTheory.sup_uncertainChannel_maximinInfo_eq`,
  `PaperLib.InformationTheory.sup_uncertainChannel_maximalGuessingLeakageBase_eq`,
  `PaperLib.InformationTheory.sup_uncertainChannel_maximalGuessingLeakage_eq`,
  `PaperLib.InformationTheory.channel_suprema_comparisonBase`,
  `PaperLib.InformationTheory.channel_suprema_comparison`.

## References

* Ni Ding, Farhad Farokhi, *Measuring Information Leakage in Non-stochastic Brute-Force
  Guessing*, arXiv:2107.01113 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace PaperLib.InformationTheory

section MaximinAndQuantizerMonotonicity

variable {Ω α β γ : Type*}

/-- The overlap partition finset `overlapPartitionFinset X Y hX` is the image of
`marginalFinset X hX` under `overlapClass X Y`. -/
lemma overlapPartitionFinset_eq_image (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) :
    overlapPartitionFinset X Y hX = (marginalFinset X hX).image (overlapClass X Y) := by
  classical
  rw [← Finset.coe_inj, coe_overlapPartitionFinset, Finset.coe_image, coe_marginalFinset]
  ext A
  simp only [mem_overlapPartition, Set.mem_image]
  exact ⟨fun ⟨x, hx, hA⟩ ↦ ⟨x, hx, hA.symm⟩, fun ⟨x, hx, hA⟩ ↦ ⟨x, hx, hA.symm⟩⟩

/-- The number of blocks in the overlap partition $\llbracket X \mid Y \rrbracket_\star$ is at
most $|\llbracket X \rrbracket|$. -/
theorem card_overlapPartitionFinset_le_card_marginalFinset
    (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) :
    (overlapPartitionFinset X Y hX).card ≤ (marginalFinset X hX).card := by
  classical
  rw [overlapPartitionFinset_eq_image]
  exact Finset.card_image_le

/-- By symmetry of the overlap partition, $|\llbracket X \mid Y \rrbracket_\star| \le
|\llbracket Y \rrbracket|$. -/
theorem card_overlapPartitionFinset_le_card_marginalFinset_right
    (X : Ω → α) (Y : Ω → β) (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    (overlapPartitionFinset X Y hX).card ≤ (marginalFinset Y hY).card := by
  rw [card_overlapPartitionFinset_symm X Y hX hY]
  exact card_overlapPartitionFinset_le_card_marginalFinset Y X hY

/-- Base-$b$ maximin information is bounded above by base-$b$ Hartley entropy ($b > 1$):
$I_{\star, b}(X; Y) \le H_{0, b}(X)$. -/
theorem maximinInfoBase_le_hartleyEntropyBase {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω] (hX : (marginalRange X).Finite) :
    maximinInfoBase b X Y hX ≤ hartleyEntropyBase b X hX := by
  rw [maximinInfoBase_def, hartleyEntropyBase_def]
  have hpos : (0 : ℝ) < (overlapPartitionFinset X Y hX).card := by
    exact_mod_cast card_overlapPartitionFinset_pos X Y hX
  have hle : ((overlapPartitionFinset X Y hX).card : ℝ) ≤ (marginalFinset X hX).card := by
    exact_mod_cast card_overlapPartitionFinset_le_card_marginalFinset X Y hX
  exact (Real.logb_le_logb hb hpos (by linarith)).mpr hle

/-- Maximin information is bounded above by Hartley entropy:
$I_\star(X; Y) \le H_0(X)$. -/
theorem maximinInfo_le_hartleyEntropy
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω] (hX : (marginalRange X).Finite) :
    maximinInfo X Y hX ≤ hartleyEntropy X hX := by
  have h := maximinInfoBase_le_hartleyEntropyBase (Real.one_lt_exp_iff.mpr zero_lt_one) X Y hX
  rw [maximinInfoBase_exp_one, hartleyEntropyBase_def, Real.logb, Real.log_exp, div_one] at h
  rw [hartleyEntropy_def]
  exact h

/-- Base-$b$ maximin information is bounded above by the minimum of the two marginal Hartley
entropies ($b > 1$): $I_{\star, b}(X; Y) \le \min\{H_{0, b}(X), H_{0, b}(Y)\}$. -/
theorem maximinInfoBase_le_min_hartleyEntropyBase {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximinInfoBase b X Y hX ≤ min (hartleyEntropyBase b X hX) (hartleyEntropyBase b Y hY) := by
  refine le_min (maximinInfoBase_le_hartleyEntropyBase hb X Y hX) ?_
  rw [maximinInfoBase_symm b X Y hX hY]
  exact maximinInfoBase_le_hartleyEntropyBase hb Y X hY

/-- Maximin information is bounded above by the minimum of the two marginal Hartley entropies:
$I_\star(X; Y) \le \min\{H_0(X), H_0(Y)\}$. -/
theorem maximinInfo_le_min_hartleyEntropy
    (X : Ω → α) (Y : Ω → β) [Nonempty Ω]
    (hX : (marginalRange X).Finite) (hY : (marginalRange Y).Finite) :
    maximinInfo X Y hX ≤ min (hartleyEntropy X hX) (hartleyEntropy Y hY) := by
  have h := maximinInfoBase_le_min_hartleyEntropyBase
    (Real.one_lt_exp_iff.mpr zero_lt_one) X Y hX hY
  simp only [maximinInfoBase_exp_one, hartleyEntropyBase_def, Real.logb, Real.log_exp,
    div_one] at h
  rw [hartleyEntropy_def, hartleyEntropy_def]
  exact h

/-- Post-composing $Y$ with a deterministic function $f : \beta \to \gamma$ preserves
$\llbracket X \mid Y \rrbracket$-overlap connectedness. -/
lemma overlapConnected_comp_right (X : Ω → α) (Y : Ω → β) (f : β → γ) {x x' : α}
    (h : OverlapConnected X Y x x') : OverlapConnected X (f ∘ Y) x x' := by
  rcases (overlapConnected_def X Y x x').mp h with ⟨n, y, hy, hx, hx', hchain⟩
  refine (overlapConnected_def X (f ∘ Y) x x').mpr ⟨n, f ∘ y, fun i ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
  · rcases (mem_marginalRange Y (y i)).mp (hy i) with ⟨ω, hω⟩
    exact ⟨ω, congrArg f hω⟩
  · rcases (mem_condRange X Y (y 0) x).mp hx with ⟨ω, hxω, hyω⟩
    exact ⟨ω, hxω, congrArg f hyω⟩
  · rcases (mem_condRange X Y (y ⟨n, Nat.lt_succ_self n⟩) x').mp hx' with ⟨ω, hxω, hyω⟩
    exact ⟨ω, hxω, congrArg f hyω⟩
  · obtain ⟨w, hw₁, hw₂⟩ := hchain i
    rcases (mem_condRange X Y (y i.castSucc) w).mp hw₁ with ⟨ω₁, hx₁, hy₁⟩
    rcases (mem_condRange X Y (y i.succ) w).mp hw₂ with ⟨ω₂, hx₂, hy₂⟩
    exact ⟨w, ⟨ω₁, hx₁, congrArg f hy₁⟩, ⟨ω₂, hx₂, congrArg f hy₂⟩⟩

private lemma overlapClass_eq_of_conn {X : Ω → α} {Y : Ω → β} {x x' : α}
    (h : OverlapConnected X Y x x') : overlapClass X Y x = overlapClass X Y x' := by
  ext z
  simp only [mem_overlapClass]
  exact ⟨fun hxz ↦ overlapConnected_trans (overlapConnected_symm h) hxz,
    fun hx'z ↦ overlapConnected_trans h hx'z⟩

/-- Post-composing $Y$ cannot increase the cardinality of the overlap partition:
$|\llbracket X \mid f \circ Y \rrbracket_\star| \le |\llbracket X \mid Y \rrbracket_\star|$. -/
theorem card_overlapPartitionFinset_comp_right_le
    (X : Ω → α) (Y : Ω → β) (f : β → γ) (hX : (marginalRange X).Finite) :
    (overlapPartitionFinset X (f ∘ Y) hX).card ≤ (overlapPartitionFinset X Y hX).card := by
  classical
  let φ : Set α → Set α := fun A ↦
    if hA : A.Nonempty then overlapClass X (f ∘ Y) hA.some else ∅
  have hsub : overlapPartitionFinset X (f ∘ Y) hX ⊆ (overlapPartitionFinset X Y hX).image φ := by
    intro B hB
    rcases (mem_overlapPartition X (f ∘ Y) B).mp
      ((mem_overlapPartitionFinset X (f ∘ Y) hX B).mp hB) with ⟨x, hx, rfl⟩
    let A := overlapClass X Y x
    have hA_mem : A ∈ overlapPartitionFinset X Y hX :=
      (mem_overlapPartitionFinset X Y hX A).mpr ((mem_overlapPartition X Y A).mpr ⟨x, hx, rfl⟩)
    have hA_ne : A.Nonempty := ⟨x, (mem_overlapClass X Y x x).mpr (overlapConnected_self hx)⟩
    have hx₀ : OverlapConnected X Y x hA_ne.some :=
      (mem_overlapClass X Y x hA_ne.some).mp hA_ne.some_mem
    have hφ : φ A = overlapClass X (f ∘ Y) x := by
      dsimp only [φ]
      rw [dite_eq_left hA_ne]
      exact (overlapClass_eq_of_conn (overlapConnected_comp_right X Y f hx₀)).symm
    exact Finset.mem_image.mpr ⟨A, hA_mem, hφ⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- **Post-processing monotonicity for base-$b$ maximin information** ($b > 1$):
$I_{\star, b}(X; f \circ Y) \le I_{\star, b}(X; Y)$. -/
theorem maximinInfoBase_comp_right_le {b : ℝ} (hb : 1 < b)
    (X : Ω → α) (Y : Ω → β) (f : β → γ) [Nonempty Ω] (hX : (marginalRange X).Finite) :
    maximinInfoBase b X (f ∘ Y) hX ≤ maximinInfoBase b X Y hX := by
  rw [maximinInfoBase_def, maximinInfoBase_def]
  have hpos : (0 : ℝ) < (overlapPartitionFinset X (f ∘ Y) hX).card := by
    exact_mod_cast card_overlapPartitionFinset_pos X (f ∘ Y) hX
  have hle : ((overlapPartitionFinset X (f ∘ Y) hX).card : ℝ) ≤
      (overlapPartitionFinset X Y hX).card := by
    exact_mod_cast card_overlapPartitionFinset_comp_right_le X Y f hX
  exact (Real.logb_le_logb hb hpos (by linarith)).mpr hle

/-- **Post-processing monotonicity for maximin information**:
$I_\star(X; f \circ Y) \le I_\star(X; Y)$. -/
theorem maximinInfo_comp_right_le
    (X : Ω → α) (Y : Ω → β) (f : β → γ) [Nonempty Ω] (hX : (marginalRange X).Finite) :
    maximinInfo X (f ∘ Y) hX ≤ maximinInfo X Y hX := by
  rw [← maximinInfoBase_exp_one, ← maximinInfoBase_exp_one]
  exact maximinInfoBase_comp_right_le (Real.one_lt_exp_iff.mpr zero_lt_one) X Y f hX

/-- **Maximin-information monotonicity under uniform scalar quantization** ($b > 1$):
$I_{\star, b}(X; \hat{c}_\delta \circ Y) \le I_{\star, b}(X; Y)$. -/
theorem maximinInfoBase_uniformQuantizer_le {b : ℝ} (hb : 1 < b)
    (δ : ℝ) (X : Ω → α) (Y : Ω → ℝ) [Nonempty Ω] (hX : (marginalRange X).Finite) :
    maximinInfoBase b X (uniformQuantizer δ ∘ Y) hX ≤ maximinInfoBase b X Y hX :=
  maximinInfoBase_comp_right_le hb X Y (uniformQuantizer δ) hX

/-- **Maximin-information monotonicity under uniform scalar quantization** (natural logarithm):
$I_\star(X; \hat{c}_\delta \circ Y) \le I_\star(X; Y)$. -/
theorem maximinInfo_uniformQuantizer_le
    (δ : ℝ) (X : Ω → α) (Y : Ω → ℝ) [Nonempty Ω] (hX : (marginalRange X).Finite) :
    maximinInfo X (uniformQuantizer δ ∘ Y) hX ≤ maximinInfo X Y hX :=
  maximinInfo_comp_right_le X Y (uniformQuantizer δ) hX

/-- **Coarse-to-fine maximin-information monotonicity** ($b > 1$): for any integer multiple
$\delta' = m \delta$ ($m : \mathbb{N}$),
$I_{\star, b}(X; \hat{c}_{m\delta} \circ Y) \le I_{\star, b}(X; \hat{c}_\delta \circ Y)$. -/
theorem maximinInfoBase_uniformQuantizer_mul_le {b : ℝ} (hb : 1 < b)
    (m : ℕ) (δ : ℝ) (X : Ω → α) (Y : Ω → ℝ) [Nonempty Ω] (hX : (marginalRange X).Finite) :
    maximinInfoBase b X (uniformQuantizer ((m : ℝ) * δ) ∘ Y) hX ≤
      maximinInfoBase b X (uniformQuantizer δ ∘ Y) hX := by
  have hcomp : uniformQuantizer ((m : ℝ) * δ) ∘ Y =
      uniformQuantizer ((m : ℝ) * δ) ∘ (uniformQuantizer δ ∘ Y) := by
    rw [← Function.comp_assoc, uniformQuantizer_mul_nat_eq_comp]
  rw [hcomp]
  exact maximinInfoBase_uniformQuantizer_le hb ((m : ℝ) * δ) X (uniformQuantizer δ ∘ Y) hX

/-- **Coarse-to-fine maximin-information monotonicity** (natural logarithm): for any integer
multiple $\delta' = m \delta$ ($m : \mathbb{N}$),
$I_\star(X; \hat{c}_{m\delta} \circ Y) \le I_\star(X; \hat{c}_\delta \circ Y)$. -/
theorem maximinInfo_uniformQuantizer_mul_le
    (m : ℕ) (δ : ℝ) (X : Ω → α) (Y : Ω → ℝ) [Nonempty Ω] (hX : (marginalRange X).Finite) :
    maximinInfo X (uniformQuantizer ((m : ℝ) * δ) ∘ Y) hX ≤
      maximinInfo X (uniformQuantizer δ ∘ Y) hX := by
  rw [← maximinInfoBase_exp_one, ← maximinInfoBase_exp_one]
  exact maximinInfoBase_uniformQuantizer_mul_le
    (Real.one_lt_exp_iff.mpr zero_lt_one) m δ X Y hX

end MaximinAndQuantizerMonotonicity

section StochasticPostProcessingAndQuantizer

/-- **Post-processing data processing inequality for base-$b$ stochastic maximal leakage**
($b > 1$): for any joint probability mass function $P_{XY}$ on finite types $\alpha \times \beta$
and any deterministic map $f : \beta \to \gamma$,
$\widetilde{\mathcal{L}}_{\star, b}(X \to f(Y)) \le \widetilde{\mathcal{L}}_{\star, b}(X \to Y)$. -/
theorem stochasticMaximalLeakageBase_map_snd_le {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] {b : ℝ} (hb : 1 < b)
    (P : PMF (α × β)) (f : β → γ) :
    stochasticMaximalLeakageBase b (P.map fun p ↦ (p.1, f p.2)) ≤
      stochasticMaximalLeakageBase b P := by
  classical
  have : Nonempty α := ⟨P.support_nonempty.choose.1⟩
  let Q : PMF (α × γ) := P.map fun p ↦ (p.1, f p.2)
  change stochasticMaximalLeakageBase b Q ≤ stochasticMaximalLeakageBase b P
  rw [stochasticMaximalLeakageBase_eq hb Q, stochasticMaximalLeakageBase_eq hb P]
  have hfst : Q.map Prod.fst = P.map Prod.fst := by
    rw [PMF.map_comp]
    rfl
  have hQ_apply : ∀ (x : α) (z : γ),
      Q (x, z) = ∑ y : β, if z = f y then P (x, y) else 0 := by
    intro x z
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : z = f y
      · subst hy
        simp
      · have hne : (x, z) ≠ (x, f y) := fun h ↦ hy (congrArg Prod.snd h)
        simp [hy, hne]
    · intro a _ hax
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hne : (x, z) ≠ (a, f y) := fun h ↦ hax (congrArg Prod.fst h).symm
      simp [hne]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  let cP : α → β → ℝ := fun x y ↦
    if P.map Prod.fst x = 0 then 0 else (P (x, y)).toReal / (P.map Prod.fst x).toReal
  let cQ : α → γ → ℝ := fun x z ↦
    if Q.map Prod.fst x = 0 then 0 else (Q (x, z)).toReal / (Q.map Prod.fst x).toReal
  have hcP_nn : ∀ x y, 0 ≤ cP x y := fun x y ↦ by
    dsimp only [cP]
    split_ifs <;> positivity
  have hsupP_nn : ∀ y : β, 0 ≤ ⨆ x : α, cP x y := fun y ↦ by
    obtain ⟨⟨x₀, _⟩, _⟩ := P.support_nonempty
    exact (hcP_nn x₀ y).trans
      (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun x : α ↦ cP x y)) x₀)
  have hcQ_le : ∀ (x : α) (z : γ),
      cQ x z ≤ ∑ y : β, if z = f y then ⨆ x' : α, cP x' y else 0 := by
    intro x z
    dsimp only [cQ]
    rw [hfst]
    by_cases hx : P.map Prod.fst x = 0
    · rw [ite_eq_left hx]
      exact Finset.sum_nonneg fun y _ ↦ by split_ifs <;> [exact hsupP_nn y; exact le_rfl]
    · rw [ite_eq_right hx, hQ_apply x z,
        ENNReal.toReal_sum (fun y _ ↦ by split_ifs <;> [exact P.apply_ne_top _; simp]),
        Finset.sum_div]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy : z = f y
      · rw [ite_eq_left hy, ite_eq_left hy]
        have hterm : (P (x, y)).toReal / (P.map Prod.fst x).toReal = cP x y := by
          dsimp only [cP]
          rw [ite_eq_right hx]
        exact hterm ▸ le_ciSup (Set.Finite.bddAbove (Set.finite_range fun x' : α ↦ cP x' y)) x
      · rw [ite_eq_right hy, ENNReal.toReal_zero, zero_div, ite_eq_right hy]
  have hsupQ_le : ∀ z : γ,
      (⨆ x : α, cQ x z) ≤ ∑ y : β, if z = f y then ⨆ x' : α, cP x' y else 0 :=
    fun z ↦ ciSup_le fun x ↦ hcQ_le x z
  have hsum_le : (∑ z : γ, ⨆ x : α, cQ x z) ≤ ∑ y : β, ⨆ x' : α, cP x' y := by
    calc
      (∑ z : γ, ⨆ x : α, cQ x z)
          ≤ ∑ z : γ, ∑ y : β, if z = f y then ⨆ x' : α, cP x' y else 0 :=
            Finset.sum_le_sum fun z _ ↦ hsupQ_le z
      _ = ∑ y : β, ∑ z : γ, if z = f y then ⨆ x' : α, cP x' y else 0 := Finset.sum_comm
      _ = ∑ y : β, ⨆ x' : α, cP x' y := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ (f y))]
  have hsumQ_pos : 0 < ∑ z : γ, ⨆ x : α, cQ x z := by
    obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := Q.support_nonempty
    have hx₀ : Q.map Prod.fst x₀ ≠ 0 := by
      rw [PMF.map_fst_apply_fintype]
      intro h0
      have hle0 : Q (x₀, y₀) ≤ 0 :=
        h0 ▸ Finset.single_le_sum (f := fun y : γ ↦ Q (x₀, y))
          (fun _ _ ↦ zero_le) (Finset.mem_univ y₀)
      exact (PMF.mem_support_iff Q (x₀, y₀)).mp hxy₀ (le_antisymm hle0 zero_le)
    have hpx_pos : 0 < (Q.map Prod.fst x₀).toReal :=
      ENNReal.toReal_pos hx₀ (PMF.apply_ne_top _ _)
    have hsum1 : (∑ z : γ, cQ x₀ z) = 1 := by
      have hterm : ∀ z : γ, cQ x₀ z = (Q (x₀, z)).toReal / (Q.map Prod.fst x₀).toReal := fun z ↦ by
        dsimp only [cQ]
        rw [ite_eq_right hx₀]
      simp_rw [hterm, ← Finset.sum_div, ← ENNReal.toReal_sum fun z _ ↦ Q.apply_ne_top (x₀, z),
        ← PMF.map_fst_apply_fintype Q x₀]
      exact div_self hpx_pos.ne'
    have h1_le : (1 : ℝ) ≤ ∑ z : γ, ⨆ x : α, cQ x z := by
      rw [← hsum1]
      exact Finset.sum_le_sum fun z _ ↦
        le_ciSup (Set.Finite.bddAbove (Set.finite_range fun x : α ↦ cQ x z)) x₀
    linarith
  exact (Real.logb_le_logb hb hsumQ_pos (by linarith)).mpr hsum_le

/-- **Post-processing data processing inequality for stochastic maximal leakage**:
$\widetilde{\mathcal{L}}_\star(X \to f(Y)) \le \widetilde{\mathcal{L}}_\star(X \to Y)$. -/
theorem stochasticMaximalLeakage_map_snd_le {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (P : PMF (α × β)) (f : β → γ) :
    stochasticMaximalLeakage (P.map fun p ↦ (p.1, f p.2)) ≤ stochasticMaximalLeakage P := by
  rw [stochasticMaximalLeakage_def, stochasticMaximalLeakage_def]
  exact stochasticMaximalLeakageBase_map_snd_le (Real.one_lt_exp_iff.mpr zero_lt_one) P f

/-- Finite support $\{\hat{c}_\delta(\mathrm{val}(y)) : y \in \beta\} \subset \mathbb{R}$ of the
uniformly quantized observable $\hat{Y}_\delta = \hat{c}_\delta \circ \mathrm{val}$. -/
def quantizedSupport (δ : ℝ) {β : Type*} [Fintype β] (val : β → ℝ) : Finset ℝ :=
  Finset.univ.image (uniformQuantizer δ ∘ val)

/-- Definitional unfolding of `quantizedSupport`. -/
lemma quantizedSupport_def (δ : ℝ) {β : Type*} [Fintype β] (val : β → ℝ) :
    quantizedSupport δ val = Finset.univ.image (uniformQuantizer δ ∘ val) := (rfl)

/-- Membership characterization for `quantizedSupport`. -/
@[simp, grind =]
lemma mem_quantizedSupport (δ : ℝ) {β : Type*} [Fintype β] (val : β → ℝ) (z : ℝ) :
    z ∈ quantizedSupport δ val ↔ ∃ y : β, uniformQuantizer δ (val y) = z := by
  simp [quantizedSupport_def]

/-- Joint probability mass function $P_{X \hat{Y}_\delta}$ induced by quantizing a real-valued
observable `val : β → ℝ` with uniform step size $\delta$. -/
def quantizePMF (δ : ℝ) {α β : Type*} [Fintype β]
    (P : PMF (α × β)) (val : β → ℝ) : PMF (α × quantizedSupport δ val) :=
  P.map fun p ↦ (p.1, ⟨uniformQuantizer δ (val p.2),
    (mem_quantizedSupport δ val _).mpr ⟨p.2, rfl⟩⟩)

/-- Definitional unfolding of `quantizePMF`. -/
lemma quantizePMF_def (δ : ℝ) {α β : Type*} [Fintype β]
    (P : PMF (α × β)) (val : β → ℝ) :
    quantizePMF δ P val = P.map fun p ↦ (p.1, ⟨uniformQuantizer δ (val p.2),
      (mem_quantizedSupport δ val _).mpr ⟨p.2, rfl⟩⟩) := (rfl)

/-- **Stochastic maximal-leakage monotonicity under uniform scalar quantization** ($b > 1$):
$\widetilde{\mathcal{L}}_{\star, b}(X \to \hat{Y}_\delta) \le
\widetilde{\mathcal{L}}_{\star, b}(X \to Y)$. -/
theorem stochasticMaximalLeakageBase_quantizePMF_le {α β : Type*}
    [Fintype α] [Fintype β] {b : ℝ} (hb : 1 < b)
    (δ : ℝ) (P : PMF (α × β)) (val : β → ℝ) :
    stochasticMaximalLeakageBase b (quantizePMF δ P val) ≤
      stochasticMaximalLeakageBase b P := by
  rw [quantizePMF_def]
  exact stochasticMaximalLeakageBase_map_snd_le hb P
    fun y : β ↦ (⟨uniformQuantizer δ (val y), (mem_quantizedSupport δ val _).mpr ⟨y, rfl⟩⟩ :
      quantizedSupport δ val)

/-- **Stochastic maximal-leakage monotonicity under uniform scalar quantization** (natural
logarithm): $\widetilde{\mathcal{L}}_\star(X \to \hat{Y}_\delta) \le
\widetilde{\mathcal{L}}_\star(X \to Y)$. -/
theorem stochasticMaximalLeakage_quantizePMF_le {α β : Type*}
    [Fintype α] [Fintype β] (δ : ℝ) (P : PMF (α × β)) (val : β → ℝ) :
    stochasticMaximalLeakage (quantizePMF δ P val) ≤ stochasticMaximalLeakage P := by
  rw [stochasticMaximalLeakage_def, stochasticMaximalLeakage_def]
  exact stochasticMaximalLeakageBase_quantizePMF_le
    (Real.one_lt_exp_iff.mpr zero_lt_one) δ P val

/-- **Coarse-to-fine stochastic maximal-leakage monotonicity** ($b > 1$): for any integer
multiple $\delta' = m \delta$ ($m : \mathbb{N}$),
$\widetilde{\mathcal{L}}_{\star, b}(X \to \hat{Y}_{m\delta}) \le
\widetilde{\mathcal{L}}_{\star, b}(X \to \hat{Y}_\delta)$. -/
theorem stochasticMaximalLeakageBase_quantizePMF_mul_le {α β : Type*}
    [Fintype α] [Fintype β] {b : ℝ} (hb : 1 < b)
    (m : ℕ) (δ : ℝ) (P : PMF (α × β)) (val : β → ℝ) :
    stochasticMaximalLeakageBase b (quantizePMF ((m : ℝ) * δ) P val) ≤
      stochasticMaximalLeakageBase b (quantizePMF δ P val) := by
  let ψ : quantizedSupport δ val → quantizedSupport ((m : ℝ) * δ) val := fun z ↦
    ⟨uniformQuantizer ((m : ℝ) * δ) z.val, by
      rcases (mem_quantizedSupport δ val z.val).mp z.property with ⟨y, hy⟩
      have heq : uniformQuantizer ((m : ℝ) * δ) (uniformQuantizer δ (val y)) =
          uniformQuantizer ((m : ℝ) * δ) (val y) :=
        congrFun (uniformQuantizer_mul_nat_eq_comp m δ) (val y)
      rw [← hy, heq]
      exact (mem_quantizedSupport ((m : ℝ) * δ) val _).mpr ⟨y, rfl⟩⟩
  have hmap : (quantizePMF δ P val).map (fun p ↦ (p.1, ψ p.2)) =
      quantizePMF ((m : ℝ) * δ) P val := by
    rw [quantizePMF_def, quantizePMF_def, PMF.map_comp]
    refine congrArg (fun f ↦ P.map f) (funext fun p ↦ Prod.ext rfl (Subtype.ext ?_))
    exact congrFun (uniformQuantizer_mul_nat_eq_comp m δ) (val p.2)
  rw [← hmap]
  exact stochasticMaximalLeakageBase_map_snd_le hb (quantizePMF δ P val) ψ

/-- **Coarse-to-fine stochastic maximal-leakage monotonicity** (natural logarithm): for any integer
multiple $\delta' = m \delta$ ($m : \mathbb{N}$),
$\widetilde{\mathcal{L}}_\star(X \to \hat{Y}_{m\delta}) \le
\widetilde{\mathcal{L}}_\star(X \to \hat{Y}_\delta)$. -/
theorem stochasticMaximalLeakage_quantizePMF_mul_le {α β : Type*}
    [Fintype α] [Fintype β] (m : ℕ) (δ : ℝ) (P : PMF (α × β)) (val : β → ℝ) :
    stochasticMaximalLeakage (quantizePMF ((m : ℝ) * δ) P val) ≤
      stochasticMaximalLeakage (quantizePMF δ P val) := by
  rw [stochasticMaximalLeakage_def, stochasticMaximalLeakage_def]
  exact stochasticMaximalLeakageBase_quantizePMF_mul_le
    (Real.one_lt_exp_iff.mpr zero_lt_one) m δ P val

end StochasticPostProcessingAndQuantizer

section NonstochasticChannelSuprema

variable {α β : Type*}

/-- Alphabet-cardinality upper bound on base-$b$ maximin information ($b > 1$):
$I_{\star, b}(X; Y) \le \min\{\log_b |\alpha|, \log_b |\beta|\}$ for any uncertain variables
$X : \Omega \to \alpha$ and $Y : \Omega \to \beta$ on a nonempty uncertainty space. -/
theorem maximinInfoBase_le_min_logb_card {Ω : Type*} [Nonempty Ω]
    [Fintype α] [Fintype β] {b : ℝ} (hb : 1 < b) (X : Ω → α) (Y : Ω → β) :
    maximinInfoBase b X Y (Set.toFinite _) ≤
      min (Real.logb b (Fintype.card α)) (Real.logb b (Fintype.card β)) := by
  have hX : (marginalRange X).Finite := Set.toFinite _
  have hY : (marginalRange Y).Finite := Set.toFinite _
  have h1 := maximinInfoBase_le_min_hartleyEntropyBase hb X Y hX hY
  have hHX : hartleyEntropyBase b X hX ≤ Real.logb b (Fintype.card α) := by
    rw [hartleyEntropyBase_def]
    have hpos : (0 : ℝ) < (marginalFinset X hX).card := by
      exact_mod_cast card_marginalFinset_pos X hX
    have hle : ((marginalFinset X hX).card : ℝ) ≤ Fintype.card α := by
      exact_mod_cast Finset.card_le_univ (marginalFinset X hX)
    exact (Real.logb_le_logb hb hpos (by linarith)).mpr hle
  have hHY : hartleyEntropyBase b Y hY ≤ Real.logb b (Fintype.card β) := by
    rw [hartleyEntropyBase_def]
    have hpos : (0 : ℝ) < (marginalFinset Y hY).card := by
      exact_mod_cast card_marginalFinset_pos Y hY
    have hle : ((marginalFinset Y hY).card : ℝ) ≤ Fintype.card β := by
      exact_mod_cast Finset.card_le_univ (marginalFinset Y hY)
    exact (Real.logb_le_logb hb hpos (by linarith)).mpr hle
  exact h1.trans (min_le_min hHX hHY)

/-- Alphabet-cardinality upper bound on base-$b$ maximal guessing leakage ($b > 1$):
$\mathcal{L}_{\star, b}(X \to Y) \le \log_b |\alpha|$, and if $|\beta| = 1$ then
$\mathcal{L}_{\star, b}(X \to Y) = 0$. -/
theorem maximalGuessingLeakageBase_le_channel_bound {Ω : Type*} [Nonempty Ω]
    [Fintype α] [Fintype β] {b : ℝ} (hb : 1 < b) (X : Ω → α) (Y : Ω → β) :
    maximalGuessingLeakageBase b X Y (Set.toFinite _) (Set.toFinite _) ≤
      if 2 ≤ Fintype.card β then Real.logb b (Fintype.card α) else 0 := by
  have hX : (marginalRange X).Finite := Set.toFinite _
  have hY : (marginalRange Y).Finite := Set.toFinite _
  by_cases hβ : 2 ≤ Fintype.card β
  · rw [ite_eq_left hβ]
    have h1 := maximalGuessingLeakageBase_le_hartleyEntropyBase hb X Y hX hY
    rw [hartleyEntropyBase_def] at h1
    have hpos : (0 : ℝ) < (marginalFinset X hX).card := by
      exact_mod_cast card_marginalFinset_pos X hX
    have hle : ((marginalFinset X hX).card : ℝ) ≤ Fintype.card α := by
      exact_mod_cast Finset.card_le_univ (marginalFinset X hX)
    exact h1.trans ((Real.logb_le_logb hb hpos (by linarith)).mpr hle)
  · rw [ite_eq_right hβ]
    have hcardY_le : Fintype.card β ≤ 1 := by omega
    have hsub : Subsingleton β := Fintype.card_le_one_iff_subsingleton.mp hcardY_le
    have hunrel : Unrelated X Y := by
      rw [unrelated_def]
      intro y _
      ext x
      simp only [mem_condRange, mem_marginalRange]
      exact ⟨fun ⟨ω, hx, _⟩ ↦ ⟨ω, hx⟩, fun ⟨ω, hx⟩ ↦ ⟨ω, hx, Subsingleton.elim (Y ω) y⟩⟩
    exact ((maximalGuessingLeakageBase_eq_zero_iff hb X Y hX hY).mpr hunrel).le

private lemma overlapConnected_eq_of_singleton_condRange
    {Ω : Type*} (X : Ω → α) (Y : Ω → β)
    (hsingle : ∀ y ∈ marginalRange Y, ∀ x₁ ∈ condRange X Y y, ∀ x₂ ∈ condRange X Y y, x₁ = x₂)
    {x x' : α} (h : OverlapConnected X Y x x') : x = x' := by
  rw [overlapConnected_def] at h
  rcases h with ⟨n, y, hy, hx, hx', hchain⟩
  induction n generalizing x x' with
  | zero =>
      have h0 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := (rfl)
      rw [h0] at hx'
      exact hsingle (y 0) (hy 0) x hx x' hx'
  | succ n ih =>
      obtain ⟨z, hz1, hz2⟩ := hchain ⟨n, Nat.lt_succ_self n⟩
      have hxz : x = z :=
        ih (fun i ↦ y i.castSucc) (fun i ↦ hy i.castSucc) hx hz1
          (fun i ↦ hchain i.castSucc)
      have hzx' : z = x' :=
        hsingle (y ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) (hy ⟨n + 1, Nat.lt_succ_self (n + 1)⟩)
          z hz2 x' hx'
      exact hxz.trans hzx'

/-- Attainment of $\min\{\log_b |\alpha|, \log_b |\beta|\}$ for base-$b$ maximin information over
discrete memoryless uncertain channels $K : \alpha \to \mathrm{Finset}\,\beta$ ($b > 1$). -/
theorem exists_uncertainChannel_maximinInfoBase_eq
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {b : ℝ} (hb : 1 < b) :
    ∃ (K : α → Finset β) (hK : ∀ x, (K x).Nonempty),
      let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
      maximinInfoBase b (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ) =
        min (Real.logb b (Fintype.card α)) (Real.logb b (Fintype.card β)) := by
  classical
  let eA : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eB : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  rcases le_total (Fintype.card α) (Fintype.card β) with hle | hle
  · let x₀ : α := eA.symm ⟨0, Fintype.card_pos⟩
    let f : α → β := fun x ↦ eB.symm (Fin.castLE hle (eA x))
    have hf_inj : Function.Injective f :=
      eB.symm.injective.comp ((Fin.castLE_injective hle).comp eA.injective)
    let K : α → Finset β := fun x ↦
      if x = x₀ then insert (f x₀) (Finset.univ.filter fun y ↦ y ∉ Finset.univ.image f) else {f x}
    have hK : ∀ x, (K x).Nonempty := fun x ↦ by
      dsimp only [K]
      split_ifs
      · exact Finset.insert_nonempty _ _
      · exact Finset.singleton_nonempty _
    let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
    let X := uncertainChannelInput K Finset.univ
    let Y := uncertainChannelOutput K Finset.univ
    have hX := uncertainChannelInput_finite K Finset.univ
    have hsingle : ∀ y ∈ marginalRange Y,
        ∀ x₁ ∈ condRange X Y y, ∀ x₂ ∈ condRange X Y y, x₁ = x₂ := by
      intro y _ x₁ hx₁ x₂ hx₂
      rcases (mem_condRange X Y y x₁).mp hx₁ with ⟨p₁, rfl, hy₁⟩
      rcases (mem_condRange X Y y x₂).mp hx₂ with ⟨p₂, rfl, hy₂⟩
      have hm₁ : Y p₁ ∈ K (X p₁) := uncertainChannelOutput_mem p₁
      have hm₂ : Y p₁ ∈ K (X p₂) := (hy₁.trans hy₂.symm) ▸ uncertainChannelOutput_mem p₂
      have huniq : ∀ x, Y p₁ ∈ K x → (∃ x', f x' = Y p₁) ∧
          (∀ x', f x' = Y p₁ → x = x') ∨ (¬ ∃ x', f x' = Y p₁) ∧ x = x₀ := by
        intro x hxK
        dsimp only [K] at hxK
        split_ifs at hxK with hx0
        · subst hx0
          rcases Finset.mem_insert.mp hxK with hfx₀ | hfilt
          · exact Or.inl ⟨⟨x₀, hfx₀.symm⟩, fun x' hx' ↦ (hf_inj (hx'.trans hfx₀)).symm⟩
          · have hnot : Y p₁ ∉ Finset.univ.image f := (Finset.mem_filter.mp hfilt).2
            exact Or.inr ⟨fun ⟨x', hx'⟩ ↦ hnot (Finset.mem_image.mpr ⟨x', Finset.mem_univ x', hx'⟩),
              rfl⟩
        · have hfx : Y p₁ = f x := Finset.mem_singleton.mp hxK
          exact Or.inl ⟨⟨x, hfx.symm⟩, fun x' hx' ↦ (hf_inj (hx'.trans hfx)).symm⟩
      rcases huniq (X p₁) hm₁ with ⟨⟨x', hx'⟩, h1⟩ | ⟨hnot, hx1⟩
      · rcases huniq (X p₂) hm₂ with ⟨_, h2⟩ | ⟨hnot, _⟩
        · exact (h1 x' hx').trans (h2 x' hx').symm
        · exact absurd ⟨x', hx'⟩ hnot
      · rcases huniq (X p₂) hm₂ with ⟨⟨x', hx'⟩, _⟩ | ⟨_, hx2⟩
        · exact absurd ⟨x', hx'⟩ hnot
        · exact hx1.trans hx2.symm
    have hset : overlapPartitionFinset X Y hX =
        Finset.univ.image (fun x : α ↦ ({x} : Set α)) := by
      rw [overlapPartitionFinset_eq_image]
      have hmarg : marginalFinset X hX = Finset.univ := by
        ext x
        simp only [mem_marginalFinset, mem_marginalRange, Finset.mem_univ, iff_true]
        obtain ⟨y, hy⟩ := hK x
        exact ⟨uncertainChannelMk x y (Finset.mem_univ x) hy,
          uncertainChannelInput_mk x y (Finset.mem_univ x) hy⟩
      rw [hmarg]
      refine Finset.image_congr fun x _ ↦ ?_
      ext x'
      rw [mem_overlapClass]
      refine ⟨fun h ↦ (overlapConnected_eq_of_singleton_condRange X Y hsingle h).symm, ?_⟩
      intro hx'
      rw [hx']
      obtain ⟨y, hy⟩ := hK x
      exact overlapConnected_self ⟨uncertainChannelMk x y (Finset.mem_univ x) hy,
        uncertainChannelInput_mk x y (Finset.mem_univ x) hy⟩
    have hcard : (overlapPartitionFinset X Y hX).card = Fintype.card α := by
      rw [hset, Finset.card_image_of_injective Finset.univ
        (fun x₁ x₂ h ↦ Set.eq_of_mem_singleton (h ▸ Set.mem_singleton x₁)), Finset.card_univ]
    have hleR : (Fintype.card α : ℝ) ≤ Fintype.card β := Nat.cast_le.mpr hle
    refine ⟨K, hK, ?_⟩
    rw [maximinInfoBase_def, hcard, min_eq_left ((Real.logb_le_logb hb
      (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)).mpr hleR)]
  · let f : α → β := fun x ↦
      if h : (eA x : ℕ) < Fintype.card β then eB.symm ⟨eA x, h⟩
      else eB.symm ⟨0, Fintype.card_pos⟩
    have hf_surj : Function.Surjective f := by
      intro y
      let i : Fin (Fintype.card β) := eB y
      have hi : (i : ℕ) < Fintype.card α := lt_of_lt_of_le i.isLt hle
      refine ⟨eA.symm ⟨i, hi⟩, ?_⟩
      dsimp only [f]
      simp [i]
    let K : α → Finset β := fun x ↦ {f x}
    have hK : ∀ x, (K x).Nonempty := fun x ↦ Finset.singleton_nonempty (f x)
    let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
    let X := uncertainChannelInput K Finset.univ
    let Y := uncertainChannelOutput K Finset.univ
    have hX := uncertainChannelInput_finite K Finset.univ
    have hY := uncertainChannelOutput_finite K Finset.univ
    have hsingle : ∀ x ∈ marginalRange X,
        ∀ y₁ ∈ condRange Y X x, ∀ y₂ ∈ condRange Y X x, y₁ = y₂ := by
      intro x _ y₁ hy₁ y₂ hy₂
      rcases (mem_condRange Y X x y₁).mp hy₁ with ⟨p₁, rfl, hx₁⟩
      rcases (mem_condRange Y X x y₂).mp hy₂ with ⟨p₂, rfl, hx₂⟩
      have hm₁ : Y p₁ = f x := Finset.mem_singleton.mp (hx₁ ▸ uncertainChannelOutput_mem p₁)
      have hm₂ : Y p₂ = f x := Finset.mem_singleton.mp (hx₂ ▸ uncertainChannelOutput_mem p₂)
      exact hm₁.trans hm₂.symm
    have hset : overlapPartitionFinset Y X hY =
        Finset.univ.image (fun y : β ↦ ({y} : Set β)) := by
      rw [overlapPartitionFinset_eq_image]
      have hmarg : marginalFinset Y hY = Finset.univ := by
        ext y
        simp only [mem_marginalFinset, mem_marginalRange, Finset.mem_univ, iff_true]
        obtain ⟨x, hx⟩ := hf_surj y
        exact ⟨uncertainChannelMk x y (Finset.mem_univ x) (hx ▸ Finset.mem_singleton_self _),
          uncertainChannelOutput_mk x y (Finset.mem_univ x) (hx ▸ Finset.mem_singleton_self _)⟩
      rw [hmarg]
      refine Finset.image_congr fun y _ ↦ ?_
      ext y'
      rw [mem_overlapClass]
      refine ⟨fun h ↦ (overlapConnected_eq_of_singleton_condRange Y X hsingle h).symm, ?_⟩
      intro hy'
      rw [hy']
      obtain ⟨x, hx⟩ := hf_surj y
      exact overlapConnected_self
        ⟨uncertainChannelMk x y (Finset.mem_univ x) (hx ▸ Finset.mem_singleton_self _),
          uncertainChannelOutput_mk x y (Finset.mem_univ x) (hx ▸ Finset.mem_singleton_self _)⟩
    have hcard : (overlapPartitionFinset X Y hX).card = Fintype.card β := by
      rw [card_overlapPartitionFinset_symm X Y hX hY, hset,
        Finset.card_image_of_injective Finset.univ
          (fun y₁ y₂ h ↦ Set.eq_of_mem_singleton (h ▸ Set.mem_singleton y₁)),
        Finset.card_univ]
    have hleR : (Fintype.card β : ℝ) ≤ Fintype.card α := Nat.cast_le.mpr hle
    refine ⟨K, hK, ?_⟩
    rw [maximinInfoBase_def, hcard, min_eq_right ((Real.logb_le_logb hb
      (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)).mpr hleR)]

/-- **Non-stochastic channel supremum for base-$b$ maximin information** ($b > 1$):
$\sup_{K : \alpha \to \mathrm{Finset}\,\beta} I_{\star, b}(X_K; Y_K) =
\min\{\log_b |\alpha|, \log_b |\beta|\}$. -/
theorem sup_uncertainChannel_maximinInfoBase_eq
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {b : ℝ} (hb : 1 < b) :
    sSup { r : ℝ | ∃ (K : α → Finset β) (hK : ∀ x, (K x).Nonempty),
      let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
      r = maximinInfoBase b (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ) } =
      min (Real.logb b (Fintype.card α)) (Real.logb b (Fintype.card β)) := by
  obtain ⟨K₀, hK₀, hmax₀⟩ := exists_uncertainChannel_maximinInfoBase_eq (α := α) (β := β) hb
  let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK₀ x)
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨K₀, hK₀, rfl⟩⟩ ?_
    rintro r ⟨K, hK, rfl⟩
    let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
    exact (maximinInfoBase_le_min_logb_card hb
      (uncertainChannelInput K Finset.univ) (uncertainChannelOutput K Finset.univ)).trans_eq
      rfl
  · refine hmax₀ ▸ le_csSup
      ⟨min (Real.logb b (Fintype.card α)) (Real.logb b (Fintype.card β)),
        fun _ ⟨K, hK, h⟩ ↦ ?_⟩ ⟨K₀, hK₀, rfl⟩
    let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
    exact h ▸ maximinInfoBase_le_min_logb_card hb
      (uncertainChannelInput K Finset.univ) (uncertainChannelOutput K Finset.univ)

/-- **Non-stochastic channel supremum for natural-logarithm maximin information**:
$\sup_{K : \alpha \to \mathrm{Finset}\,\beta} I_\star(X_K; Y_K) =
\min\{\log |\alpha|, \log |\beta|\}$. -/
theorem sup_uncertainChannel_maximinInfo_eq
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    sSup { r : ℝ | ∃ (K : α → Finset β) (hK : ∀ x, (K x).Nonempty),
      let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
      r = maximinInfo (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ) } =
      min (Real.log (Fintype.card α)) (Real.log (Fintype.card β)) := by
  have h := sup_uncertainChannel_maximinInfoBase_eq (α := α) (β := β)
    (Real.one_lt_exp_iff.mpr zero_lt_one)
  simp_rw [maximinInfoBase_exp_one] at h
  simpa [Real.logb, Real.log_exp] using h

/-- Attainment of the channel supremum for base-$b$ maximal guessing leakage ($b > 1$):
$\log_b |\alpha|$ when $|\beta| \ge 2$ (or $|\alpha| = 1$), and $0$ when $|\beta| = 1$. -/
theorem exists_uncertainChannel_maximalGuessingLeakageBase_eq
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {b : ℝ} (hb : 1 < b) :
    ∃ (K : α → Finset β) (hK : ∀ x, (K x).Nonempty),
      let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
      maximalGuessingLeakageBase b (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ)
        (uncertainChannelOutput_finite K Finset.univ) =
        if 2 ≤ Fintype.card β then Real.logb b (Fintype.card α) else 0 := by
  classical
  by_cases hβ : 2 ≤ Fintype.card β
  · rw [ite_eq_left hβ]
    let x₀ : α := Classical.arbitrary α
    let y₀ : β := Classical.arbitrary β
    let K : α → Finset β := fun x ↦ if x = x₀ then {y₀} else Finset.univ.erase y₀
    have hK : ∀ x, (K x).Nonempty := fun x ↦ by
      dsimp only [K]
      split_ifs
      · exact Finset.singleton_nonempty y₀
      · rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ y₀), Finset.card_univ]
        omega
    let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
    let X := uncertainChannelInput K Finset.univ
    let Y := uncertainChannelOutput K Finset.univ
    have hX := uncertainChannelInput_finite K Finset.univ
    have hY := uncertainChannelOutput_finite K Finset.univ
    have hmarg : (marginalFinset X hX).card = Fintype.card α := by
      have hset : marginalFinset X hX = Finset.univ := by
        ext x
        simp only [mem_marginalFinset, mem_marginalRange, Finset.mem_univ, iff_true]
        obtain ⟨y, hy⟩ := hK x
        exact ⟨uncertainChannelMk x y (Finset.mem_univ x) hy,
          uncertainChannelInput_mk x y (Finset.mem_univ x) hy⟩
      rw [hset, Finset.card_univ]
    have hmin : minCondCard X Y hX hY = 1 := by
      have hcond : condFinset X Y hX y₀ = {x₀} := by
        ext x
        rw [mem_condFinset, mem_condRange, Finset.mem_singleton]
        constructor
        · rintro ⟨p, rfl, hy⟩
          have hm : y₀ ∈ K (X p) := hy ▸ uncertainChannelOutput_mem p
          dsimp only [K] at hm
          split_ifs at hm with hx0
          · exact hx0
          · exact absurd hm (Finset.notMem_erase y₀ _)
        · rintro rfl
          exact ⟨uncertainChannelMk x₀ y₀ (Finset.mem_univ x₀) (by simp [K]),
            uncertainChannelInput_mk x₀ y₀ (Finset.mem_univ x₀) (by simp [K]),
            uncertainChannelOutput_mk x₀ y₀ (Finset.mem_univ x₀) (by simp [K])⟩
      have hy₀_mem : y₀ ∈ marginalRange Y :=
        ⟨uncertainChannelMk x₀ y₀ (Finset.mem_univ x₀) (by simp [K]),
          uncertainChannelOutput_mk x₀ y₀ (Finset.mem_univ x₀) (by simp [K])⟩
      exact le_antisymm
        ((minCondCard_le X Y hX hY hy₀_mem).trans_eq (by rw [hcond, Finset.card_singleton]))
        (one_le_minCondCard X Y hX hY)
    refine ⟨K, hK, ?_⟩
    dsimp only
    rw [maximalGuessingLeakageBase_eq hb, hmarg, hmin]
    norm_num
  · rw [ite_eq_right hβ]
    let K : α → Finset β := fun _ ↦ Finset.univ
    have hK : ∀ x, (K x).Nonempty := fun _ ↦ Finset.univ_nonempty
    let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
    let X := uncertainChannelInput K Finset.univ
    let Y := uncertainChannelOutput K Finset.univ
    have hle := maximalGuessingLeakageBase_le_channel_bound hb X Y
    rw [ite_eq_right hβ] at hle
    exact ⟨K, hK, le_antisymm hle (maximalGuessingLeakageBase_nonneg hb X Y _ _)⟩

/-- **Non-stochastic channel supremum for base-$b$ maximal guessing leakage** ($b > 1$):
$\sup_{K : \alpha \to \mathrm{Finset}\,\beta} \mathcal{L}_{\star, b}(X_K \to Y_K) = \log_b |\alpha|$
when $|\beta| \ge 2$ (or $|\alpha| = 1$), and $0$ when $|\beta| = 1$. -/
theorem sup_uncertainChannel_maximalGuessingLeakageBase_eq
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {b : ℝ} (hb : 1 < b) :
    sSup { r : ℝ | ∃ (K : α → Finset β) (hK : ∀ x, (K x).Nonempty),
      let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
      r = maximalGuessingLeakageBase b (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ)
        (uncertainChannelOutput_finite K Finset.univ) } =
      if 2 ≤ Fintype.card β then Real.logb b (Fintype.card α) else 0 := by
  obtain ⟨K₀, hK₀, hmax₀⟩ :=
    exists_uncertainChannel_maximalGuessingLeakageBase_eq (α := α) (β := β) hb
  let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK₀ x)
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨K₀, hK₀, rfl⟩⟩ ?_
    rintro r ⟨K, hK, rfl⟩
    let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
    exact maximalGuessingLeakageBase_le_channel_bound hb
      (uncertainChannelInput K Finset.univ) (uncertainChannelOutput K Finset.univ)
  · refine hmax₀ ▸ le_csSup
      ⟨if 2 ≤ Fintype.card β then Real.logb b (Fintype.card α) else 0,
        fun _ ⟨K, hK, h⟩ ↦ ?_⟩ ⟨K₀, hK₀, rfl⟩
    let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
    exact h ▸ maximalGuessingLeakageBase_le_channel_bound hb
      (uncertainChannelInput K Finset.univ) (uncertainChannelOutput K Finset.univ)

/-- When the output alphabet has cardinality at least $2$,
$\sup_K \mathcal{L}_{\star, b}(X_K \to Y_K) = \log_b |\alpha|$ ($b > 1$). -/
theorem sup_uncertainChannel_maximalGuessingLeakageBase_eq_of_two_le
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {b : ℝ} (hb : 1 < b)
    (hβ : 2 ≤ Fintype.card β) :
    sSup { r : ℝ | ∃ (K : α → Finset β) (hK : ∀ x, (K x).Nonempty),
      let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
      r = maximalGuessingLeakageBase b (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ)
        (uncertainChannelOutput_finite K Finset.univ) } =
      Real.logb b (Fintype.card α) := by
  rw [sup_uncertainChannel_maximalGuessingLeakageBase_eq hb, ite_eq_left hβ]

/-- **Non-stochastic channel supremum for natural-logarithm maximal guessing leakage**:
$\sup_{K : \alpha \to \mathrm{Finset}\,\beta} \mathcal{L}_\star(X_K \to Y_K) = \log |\alpha|$
when $|\beta| \ge 2$ (or $|\alpha| = 1$), and $0$ when $|\beta| = 1$. -/
theorem sup_uncertainChannel_maximalGuessingLeakage_eq
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    sSup { r : ℝ | ∃ (K : α → Finset β) (hK : ∀ x, (K x).Nonempty),
      let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
      r = maximalGuessingLeakage (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ)
        (uncertainChannelOutput_finite K Finset.univ) } =
      if 2 ≤ Fintype.card β then Real.log (Fintype.card α) else 0 := by
  have h := sup_uncertainChannel_maximalGuessingLeakageBase_eq (α := α) (β := β)
    (Real.one_lt_exp_iff.mpr zero_lt_one)
  simp_rw [maximalGuessingLeakage_def]
  simpa [Real.logb, Real.log_exp] using h

end NonstochasticChannelSuprema

section StochasticKernelSupremum

variable {α β : Type*}

/-- Joint probability mass function $P_{XY}(x, y) = P_X(x) W(y \mid x)$ formed from an
input distribution $P_X : \mathrm{PMF}\,\alpha$ and a transition kernel
$W : \alpha \to \mathrm{PMF}\,\beta$. -/
def jointPMFOfKernel (PX : PMF α) (W : α → PMF β) : PMF (α × β) :=
  PX.bind fun x ↦ (W x).map fun y ↦ (x, y)

/-- Definitional unfolding of `jointPMFOfKernel`. -/
lemma jointPMFOfKernel_def (PX : PMF α) (W : α → PMF β) :
    jointPMFOfKernel PX W = PX.bind fun x ↦ (W x).map fun y ↦ (x, y) :=
  (rfl)

/-- Pointwise evaluation of `jointPMFOfKernel`:
$(P_X \otimes W)(x, y) = P_X(x) W(y \mid x)$. -/
@[simp]
theorem jointPMFOfKernel_apply (PX : PMF α) (W : α → PMF β) (x : α) (y : β) :
    jointPMFOfKernel PX W (x, y) = PX x * W x y := by
  rw [jointPMFOfKernel_def, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y]
    · exact congrArg (PX x * ·) (ite_eq_left rfl)
    · intro y' hy'
      exact ite_eq_right fun h ↦ hy' (congrArg Prod.snd h).symm
  · intro x' hx'
    rw [PMF.map_apply, tsum_eq_single y]
    · rw [ite_eq_right fun h ↦ hx' (congrArg Prod.fst h).symm, mul_zero]
    · intro y' _
      exact ite_eq_right fun h ↦ hx' (congrArg Prod.fst h).symm

/-- The first marginal of `jointPMFOfKernel PX W` is `PX`. -/
@[simp]
theorem jointPMFOfKernel_map_fst (PX : PMF α) (W : α → PMF β) :
    (jointPMFOfKernel PX W).map Prod.fst = PX := by
  rw [jointPMFOfKernel_def, PMF.map_bind]
  have hfn : (fun x : α ↦ ((W x).map (fun y : β ↦ (x, y))).map Prod.fst) = PMF.pure := by
    ext x p
    rw [PMF.map_comp]
    have hconst : Prod.fst ∘ (fun y : β ↦ (x, y)) = Function.const β x := (rfl)
    rw [hconst, PMF.map_const]
  rw [hfn, PMF.bind_pure]

/-- Closed-form evaluation of base-$b$ stochastic maximal leakage for a joint law
$P_X \otimes W$ induced by an input distribution $P_X$ and transition kernel $W$ ($b > 1$). -/
theorem stochasticMaximalLeakageBase_jointPMFOfKernel_eq
    [Fintype α] [Fintype β] {b : ℝ} (hb : 1 < b) (PX : PMF α) (W : α → PMF β) :
    stochasticMaximalLeakageBase b (jointPMFOfKernel PX W) =
      Real.logb b (∑ y : β, ⨆ x : α, if PX x = 0 then 0 else (W x y).toReal) := by
  rw [stochasticMaximalLeakageBase_eq hb (jointPMFOfKernel PX W)]
  simp only [jointPMFOfKernel_map_fst, jointPMFOfKernel_apply]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ iSup_congr fun x ↦ ?_
  by_cases hx : PX x = 0
  · simp [hx]
  · rw [ite_eq_right hx, ite_eq_right hx, ENNReal.toReal_mul]
    have hpx_pos : 0 < (PX x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top PX x)
    exact mul_div_cancel_left₀ _ hpx_pos.ne'

/-- Upper bound $\widetilde{\mathcal{L}}_{\star, b}(P_X \otimes W) \le
\min\{\log_b |\mathrm{supp}(P_X)|, \log_b |\beta|\}$ for any input distribution $P_X$ and
transition kernel $W$ ($b > 1$). -/
theorem stochasticMaximalLeakageBase_jointPMFOfKernel_le
    [Fintype α] [Fintype β] [Nonempty β] {b : ℝ} (hb : 1 < b)
    (PX : PMF α) [DecidablePred (fun x : α ↦ PX x ≠ 0)] (W : α → PMF β) :
    stochasticMaximalLeakageBase b (jointPMFOfKernel PX W) ≤
      min (Real.logb b (Finset.univ.filter (fun x : α ↦ PX x ≠ 0)).card)
        (Real.logb b (Fintype.card β)) := by
  have : Nonempty α := ⟨PX.support_nonempty.choose⟩
  rw [stochasticMaximalLeakageBase_jointPMFOfKernel_eq hb PX W]
  let S : Finset α := Finset.univ.filter (fun x : α ↦ PX x ≠ 0)
  have hmem_S : ∀ x : α, x ∈ S ↔ PX x ≠ 0 := fun x ↦ by simp [S]
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := PX.support_nonempty
    exact ⟨x₀, (hmem_S x₀).mpr ((PMF.mem_support_iff PX x₀).mp hx₀)⟩
  let c : α → β → ℝ := fun x y ↦ if PX x = 0 then 0 else (W x y).toReal
  set M : ℝ := ∑ y : β, ⨆ x : α, c x y
  change Real.logb b M ≤ min (Real.logb b S.card) (Real.logb b (Fintype.card β))
  have hc_le_one : ∀ x y, c x y ≤ 1 := fun x y ↦ by
    dsimp only [c]
    split_ifs
    · exact zero_le_one
    · have hle : W x y ≤ 1 := PMF.coe_le_one (W x) y
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
  have hM_pos : 0 < M := by
    obtain ⟨x₀, hx₀⟩ := hS_ne
    have hx₀_ne : PX x₀ ≠ 0 := (hmem_S x₀).mp hx₀
    have hsum1 : (∑ y : β, c x₀ y) = 1 := by
      have hterm : ∀ y : β, c x₀ y = (W x₀ y).toReal := fun y ↦ by
        dsimp only [c]
        rw [ite_eq_right hx₀_ne]
      simp_rw [hterm, PMF.sum_toReal_eq_one (W x₀)]
    have h1_le : (1 : ℝ) ≤ M := by
      rw [← hsum1]
      exact Finset.sum_le_sum fun y _ ↦
        le_ciSup (Set.Finite.bddAbove (Set.finite_range fun x : α ↦ c x y)) x₀
    linarith
  have hM_le_B : M ≤ Fintype.card β := by
    calc
      M ≤ ∑ _y : β, (1 : ℝ) := Finset.sum_le_sum fun y _ ↦
        ciSup_le fun x ↦ hc_le_one x y
      _ = Fintype.card β := by simp
  have hM_le_S : M ≤ S.card := by
    have hsup_le : ∀ y : β, (⨆ x : α, c x y) ≤ ∑ x' ∈ S, (W x' y).toReal := by
      intro y
      refine ciSup_le fun x ↦ ?_
      dsimp only [c]
      by_cases hx : PX x = 0
      · rw [ite_eq_left hx]
        exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      · rw [ite_eq_right hx]
        exact Finset.single_le_sum (f := fun x' : α ↦ (W x' y).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg) ((hmem_S x).mpr hx)
    calc
      M ≤ ∑ y : β, ∑ x' ∈ S, (W x' y).toReal := Finset.sum_le_sum fun y _ ↦ hsup_le y
      _ = ∑ x' ∈ S, ∑ y : β, (W x' y).toReal := Finset.sum_comm
      _ = ∑ _x' ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun x' _ ↦ PMF.sum_toReal_eq_one (W x')
      _ = S.card := by simp
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  have hB_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  refine le_min ?_ ?_
  · exact (Real.logb_le_logb hb hM_pos hS_pos).mpr hM_le_S
  · exact (Real.logb_le_logb hb hM_pos hB_pos).mpr hM_le_B

/-- Attainment of $\min\{\log_b |\mathrm{supp}(P_X)|, \log_b |\beta|\}$ by a deterministic
transition kernel $W : \alpha \to \mathrm{PMF}\,\beta$ for any input distribution $P_X$
($b > 1$). -/
theorem exists_kernel_stochasticMaximalLeakageBase_eq
    [Fintype α] [Fintype β] [Nonempty β] {b : ℝ} (hb : 1 < b)
    (PX : PMF α) [DecidablePred (fun x : α ↦ PX x ≠ 0)] :
    ∃ W : α → PMF β,
      stochasticMaximalLeakageBase b (jointPMFOfKernel PX W) =
        min (Real.logb b (Finset.univ.filter (fun x : α ↦ PX x ≠ 0)).card)
          (Real.logb b (Fintype.card β)) := by
  have : Nonempty α := ⟨PX.support_nonempty.choose⟩
  let S : Finset α := Finset.univ.filter (fun x : α ↦ PX x ≠ 0)
  have hmem_S : ∀ x : α, x ∈ S ↔ PX x ≠ 0 := fun x ↦ by simp [S]
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := PX.support_nonempty
    exact ⟨x₀, (hmem_S x₀).mpr ((PMF.mem_support_iff PX x₀).mp hx₀)⟩
  classical
  obtain ⟨f₀, hf₀⟩ := exists_map_card_image_eq_min (α := ↥S) (β := β)
  let f : α → β := fun x ↦ if hx : x ∈ S then f₀ ⟨x, hx⟩ else Classical.arbitrary β
  have himg : S.image f = Finset.univ.image f₀ := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      dsimp only [f]
      rw [dite_eq_left hx]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      dsimp only [f]
      rw [dite_eq_left hx]
  let W : α → PMF β := fun x ↦ PMF.pure (f x)
  have hW_val : ∀ (x : α) (y : β),
      (W x y).toReal = if y = f x then (1 : ℝ) else 0 := fun x y ↦ by
    dsimp only [W]
    rw [PMF.pure_apply]
    split_ifs <;> simp
  have hsup_y : ∀ y : β,
      (⨆ x : α, if PX x = 0 then (0 : ℝ) else (W x y).toReal) =
        if y ∈ S.image f then 1 else 0 := by
    intro y
    simp_rw [hW_val]
    by_cases hy : y ∈ S.image f
    · rw [ite_eq_left hy]
      rcases Finset.mem_image.mp hy with ⟨x₀, hx₀, hx₀_eq⟩
      have hx₀_ne : PX x₀ ≠ 0 := (hmem_S x₀).mp hx₀
      refine le_antisymm (ciSup_le fun x ↦ by split_ifs <;> norm_num) ?_
      have h1 : (1 : ℝ) = if PX x₀ = 0 then 0 else if y = f x₀ then 1 else 0 := by
        simp [hx₀_ne, hx₀_eq]
      nth_rw 1 [h1]
      exact le_ciSup (Set.Finite.bddAbove (Set.finite_range
        fun x : α ↦ if PX x = 0 then (0 : ℝ) else if y = f x then 1 else 0)) x₀
    · rw [ite_eq_right hy]
      have h0 : ∀ x : α,
          (if PX x = 0 then (0 : ℝ) else if y = f x then 1 else 0) = 0 := by
        intro x
        by_cases hx : PX x = 0
        · simp [hx]
        · have hyx : y ≠ f x :=
            fun h ↦ hy (Finset.mem_image.mpr ⟨x, (hmem_S x).mpr hx, h.symm⟩)
          simp [hx, hyx]
      simp [h0]
  have hsum : (∑ y : β, ⨆ x : α, if PX x = 0 then (0 : ℝ) else (W x y).toReal) =
      (min S.card (Fintype.card β) : ℝ) := by
    simp_rw [hsup_y, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      himg, hf₀, Fintype.card_coe]
    simp
  refine ⟨W, ?_⟩
  rw [stochasticMaximalLeakageBase_jointPMFOfKernel_eq hb PX W, hsum]
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  have hB_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  rcases le_total S.card (Fintype.card β) with hle | hle
  · have hleR : (S.card : ℝ) ≤ Fintype.card β := Nat.cast_le.mpr hle
    rw [min_eq_left hleR, min_eq_left ((Real.logb_le_logb hb hS_pos hB_pos).mpr hleR)]
  · have hleR : (Fintype.card β : ℝ) ≤ S.card := Nat.cast_le.mpr hle
    rw [min_eq_right hleR, min_eq_right ((Real.logb_le_logb hb hB_pos hS_pos).mpr hleR)]

/-- **Fixed-input stochastic channel kernel supremum** ($b > 1$): for any input distribution
$P_X : \mathrm{PMF}\,\alpha$, maximizing $\widetilde{\mathcal{L}}_{\star, b}(P_X \otimes W)$ over
all stochastic transition kernels $W : \alpha \to \mathrm{PMF}\,\beta$ yields
$\min\{\log_b |\mathrm{supp}(P_X)|, \log_b |\beta|\}$. -/
theorem sup_stochasticMaximalLeakageBase_kernel_eq
    [Fintype α] [Fintype β] [Nonempty β] {b : ℝ} (hb : 1 < b)
    (PX : PMF α) [DecidablePred (fun x : α ↦ PX x ≠ 0)] :
    sSup { r : ℝ | ∃ W : α → PMF β,
      r = stochasticMaximalLeakageBase b (jointPMFOfKernel PX W) } =
      min (Real.logb b (Finset.univ.filter (fun x : α ↦ PX x ≠ 0)).card)
        (Real.logb b (Fintype.card β)) := by
  obtain ⟨W₀, hW₀⟩ := exists_kernel_stochasticMaximalLeakageBase_eq (α := α) (β := β) hb PX
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨stochasticMaximalLeakageBase b (jointPMFOfKernel PX W₀), ⟨W₀, rfl⟩⟩ ?_
    rintro r ⟨W, rfl⟩
    exact stochasticMaximalLeakageBase_jointPMFOfKernel_le hb PX W
  · exact hW₀ ▸ le_csSup
      ⟨min (Real.logb b (Finset.univ.filter (fun x : α ↦ PX x ≠ 0)).card)
          (Real.logb b (Fintype.card β)),
        fun _ ⟨W, h⟩ ↦ h ▸ stochasticMaximalLeakageBase_jointPMFOfKernel_le hb PX W⟩
      ⟨W₀, rfl⟩

/-- **Fixed-input stochastic channel kernel supremum** (natural logarithm): for any input
distribution $P_X : \mathrm{PMF}\,\alpha$, maximizing $\widetilde{\mathcal{L}}_\star(P_X \otimes W)$
over all stochastic transition kernels $W : \alpha \to \mathrm{PMF}\,\beta$ yields
$\min\{\log |\mathrm{supp}(P_X)|, \log |\beta|\}$. -/
theorem sup_stochasticMaximalLeakage_kernel_eq
    [Fintype α] [Fintype β] [Nonempty β]
    (PX : PMF α) [DecidablePred (fun x : α ↦ PX x ≠ 0)] :
    sSup { r : ℝ | ∃ W : α → PMF β,
      r = stochasticMaximalLeakage (jointPMFOfKernel PX W) } =
      min (Real.log (Finset.univ.filter (fun x : α ↦ PX x ≠ 0)).card)
        (Real.log (Fintype.card β)) := by
  have h := sup_stochasticMaximalLeakageBase_kernel_eq (α := α) (β := β)
    (Real.one_lt_exp_iff.mpr zero_lt_one) PX
  simp_rw [stochasticMaximalLeakage_def]
  simpa [Real.logb, Real.log_exp] using h

/-- **Full-support fixed-input stochastic channel kernel supremum** ($b > 1$): whenever
$\mathrm{supp}(P_X) = \alpha$, maximizing $\widetilde{\mathcal{L}}_{\star, b}(P_X \otimes W)$ over
all transition kernels $W : \alpha \to \mathrm{PMF}\,\beta$ yields
$\min\{\log_b |\alpha|, \log_b |\beta|\}$. -/
theorem sup_stochasticMaximalLeakageBase_kernel_eq_of_fullSupport
    [Fintype α] [Fintype β] [Nonempty β] {b : ℝ} (hb : 1 < b)
    (PX : PMF α) (hsupp : PX.support = Set.univ) :
    sSup { r : ℝ | ∃ W : α → PMF β,
      r = stochasticMaximalLeakageBase b (jointPMFOfKernel PX W) } =
      min (Real.logb b (Fintype.card α)) (Real.logb b (Fintype.card β)) := by
  classical
  have h := sup_stochasticMaximalLeakageBase_kernel_eq (α := α) (β := β) hb PX
  have hfilt : Finset.univ.filter (fun x : α ↦ PX x ≠ 0) = Finset.univ := by
    ext x
    simp [← PMF.mem_support_iff, hsupp]
  rwa [hfilt, Finset.card_univ] at h

/-- **Full-support fixed-input stochastic channel kernel supremum** (natural logarithm): whenever
$\mathrm{supp}(P_X) = \alpha$, maximizing $\widetilde{\mathcal{L}}_\star(P_X \otimes W)$ over
all transition kernels $W : \alpha \to \mathrm{PMF}\,\beta$ yields
$\min\{\log |\alpha|, \log |\beta|\}$. -/
theorem sup_stochasticMaximalLeakage_kernel_eq_of_fullSupport
    [Fintype α] [Fintype β] [Nonempty β]
    (PX : PMF α) (hsupp : PX.support = Set.univ) :
    sSup { r : ℝ | ∃ W : α → PMF β,
      r = stochasticMaximalLeakage (jointPMFOfKernel PX W) } =
      min (Real.log (Fintype.card α)) (Real.log (Fintype.card β)) := by
  have h := sup_stochasticMaximalLeakageBase_kernel_eq_of_fullSupport (α := α) (β := β)
    (Real.one_lt_exp_iff.mpr zero_lt_one) PX hsupp
  simp_rw [stochasticMaximalLeakage_def]
  simpa [Real.logb, Real.log_exp] using h

/-- **Channel suprema comparison between stochastic and non-stochastic leakages** ($b > 1$):
$$\sup_{P_{XY}} \widetilde{\mathcal{L}}_{\star, b}(P_{XY})
  = \sup_{P_{XY} : \mathrm{supp}(P_X) = \alpha} \widetilde{\mathcal{L}}_{\star, b}(P_{XY})
  = \sup_{W} \widetilde{\mathcal{L}}_{\star, b}(P_X \otimes W)
  = \sup_K I_{\star, b}(X_K; Y_K)
  \le \sup_K \mathcal{L}_{\star, b}(X_K \to Y_K),$$
for every full-support input law $P_X$, with equality
$\sup_K I_{\star, b}(X_K; Y_K) = \sup_K \mathcal{L}_{\star, b}(X_K \to Y_K)$
if and only if $|\alpha| \le |\beta|$ or $|\beta| = 1$. -/
theorem channel_suprema_comparisonBase
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {b : ℝ} (hb : 1 < b) :
    let supStoch := sSup { r : ℝ | ∃ P : PMF (α × β), r = stochasticMaximalLeakageBase b P }
    let supStochFull := sSup { r : ℝ | ∃ P : PMF (α × β),
      (P.map Prod.fst).support = Set.univ ∧ r = stochasticMaximalLeakageBase b P }
    let supMaximin := sSup { r : ℝ | ∃ (K : α → Finset β) (hK : ∀ x, (K x).Nonempty),
      let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
      r = maximinInfoBase b (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ) }
    let supMaximal := sSup { r : ℝ | ∃ (K : α → Finset β) (hK : ∀ x, (K x).Nonempty),
      let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
      r = maximalGuessingLeakageBase b (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ)
        (uncertainChannelOutput_finite K Finset.univ) }
    supStoch = supStochFull ∧
      (∀ PX : PMF α, PX.support = Set.univ →
        sSup { r : ℝ | ∃ W : α → PMF β,
          r = stochasticMaximalLeakageBase b (jointPMFOfKernel PX W) } = supStochFull) ∧
      supStochFull = supMaximin ∧
      supMaximin ≤ supMaximal ∧
      (supMaximin = supMaximal ↔ Fintype.card α ≤ Fintype.card β ∨ Fintype.card β = 1) := by
  dsimp only
  rw [sup_stochasticMaximalLeakageBase_eq hb,
    sup_stochasticMaximalLeakageBase_fullSupport_eq hb,
    sup_uncertainChannel_maximinInfoBase_eq hb,
    sup_uncertainChannel_maximalGuessingLeakageBase_eq hb]
  have hA_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hB_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  have hlogA_nn : 0 ≤ Real.logb b (Fintype.card α) :=
    Real.logb_nonneg hb (by exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos))
  refine ⟨rfl,
    fun PX hsupp ↦ sup_stochasticMaximalLeakageBase_kernel_eq_of_fullSupport hb PX hsupp,
    rfl, ?_, ?_⟩
  · by_cases hβ : 2 ≤ Fintype.card β
    · rw [ite_eq_left hβ]
      exact min_le_left _ _
    · rw [ite_eq_right hβ]
      have hB1 : Fintype.card β = 1 := by have := Fintype.card_pos (α := β); omega
      rw [hB1, Nat.cast_one, Real.logb_one, min_eq_right hlogA_nn]
  · by_cases hβ : 2 ≤ Fintype.card β
    · rw [ite_eq_left hβ, min_eq_left_iff, Real.logb_le_logb hb hA_pos hB_pos, Nat.cast_le]
      have hne1 : Fintype.card β ≠ 1 := by omega
      simp [hne1]
    · have hB1 : Fintype.card β = 1 := by have := Fintype.card_pos (α := β); omega
      rw [ite_eq_right hβ, hB1, Nat.cast_one, Real.logb_one, min_eq_right hlogA_nn]
      simp

/-- **Channel suprema comparison between stochastic and non-stochastic leakages** (natural
logarithm):
$$\sup_{P_{XY}} \widetilde{\mathcal{L}}_\star(P_{XY})
  = \sup_{P_{XY} : \mathrm{supp}(P_X) = \alpha} \widetilde{\mathcal{L}}_\star(P_{XY})
  = \sup_{W} \widetilde{\mathcal{L}}_\star(P_X \otimes W)
  = \sup_K I_\star(X_K; Y_K)
  \le \sup_K \mathcal{L}_\star(X_K \to Y_K),$$
for every full-support input law $P_X$, with equality
$\sup_K I_\star(X_K; Y_K) = \sup_K \mathcal{L}_\star(X_K \to Y_K)$
if and only if $|\alpha| \le |\beta|$ or $|\beta| = 1$. -/
theorem channel_suprema_comparison
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    let supStoch := sSup { r : ℝ | ∃ P : PMF (α × β), r = stochasticMaximalLeakage P }
    let supStochFull := sSup { r : ℝ | ∃ P : PMF (α × β),
      (P.map Prod.fst).support = Set.univ ∧ r = stochasticMaximalLeakage P }
    let supMaximin := sSup { r : ℝ | ∃ (K : α → Finset β) (hK : ∀ x, (K x).Nonempty),
      let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
      r = maximinInfo (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ) }
    let supMaximal := sSup { r : ℝ | ∃ (K : α → Finset β) (hK : ∀ x, (K x).Nonempty),
      let _ := nonempty_uncertainChannelOmega Finset.univ_nonempty (fun x _ ↦ hK x)
      r = maximalGuessingLeakage (uncertainChannelInput K Finset.univ)
        (uncertainChannelOutput K Finset.univ) (uncertainChannelInput_finite K Finset.univ)
        (uncertainChannelOutput_finite K Finset.univ) }
    supStoch = supStochFull ∧
      (∀ PX : PMF α, PX.support = Set.univ →
        sSup { r : ℝ | ∃ W : α → PMF β,
          r = stochasticMaximalLeakage (jointPMFOfKernel PX W) } = supStochFull) ∧
      supStochFull = supMaximin ∧
      supMaximin ≤ supMaximal ∧
      (supMaximin = supMaximal ↔ Fintype.card α ≤ Fintype.card β ∨ Fintype.card β = 1) := by
  have h := channel_suprema_comparisonBase (α := α) (β := β)
    (Real.one_lt_exp_iff.mpr zero_lt_one)
  simp_rw [stochasticMaximalLeakage_def, maximinInfoBase_exp_one, maximalGuessingLeakage_def] at h ⊢
  exact h

end StochasticKernelSupremum

end PaperLib.InformationTheory
