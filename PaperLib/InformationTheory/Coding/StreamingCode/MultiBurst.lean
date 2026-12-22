module

public import PaperLib.InformationTheory.Coding.StreamingCode.DiagonalEmbedding

/-!
# Multi-Burst Sliding-Window Streaming Codes and Punctured Parity-Check Recovery

This module develops multi-burst erasure and error patterns, `(z, b, w, τ)` multiple
burst-erasure and burst-error sliding-window (`MBSW`) streaming codes, and punctured parity-check
delay recoverability for systematic linear block codes:

1. **Multi-burst patterns and `(z, b, w)`-MBSW channels**:
   `PaperLib.InformationTheory.IsMultiBurstPattern` and
   `PaperLib.InformationTheory.IsMBSWChannelPattern` formalize sets covered by at most `z` bursts
   of length `b` globally and on every length-`w` sliding window `[t, t + w)`, together with
   monotonicity, subset closure, union (`z₁ + z₂` bursts), right/left translation, and additive
   preimage.
2. **Multi-burst erasure and error streaming codes**:
   `PaperLib.InformationTheory.IsMBSWStreamingCode` and
   `PaperLib.InformationTheory.IsMBSWErrorStreamingCode` formalize `(z, b, w, τ)`-SC and
   `(z, b, w, τ)`-`SC_ERR` packet encoders and their parameter monotonicity laws.
3. **Block-code multi-burst decodability, punctured parity-check criterion, and diagonal
   embedding**: `PaperLib.InformationTheory.IsBlockMultiBurst`,
   `PaperLib.InformationTheory.IsCoordDelayRecoverable`,
   `PaperLib.InformationTheory.systematicParityCheckLeft`,
   `PaperLib.InformationTheory.systematicGeneratorMatrix`, and
   `PaperLib.InformationTheory.puncturedParityCheck` formalize delay-`τ` block recovery and the
   punctured parity-check column-span criterion
   `PaperLib.InformationTheory.isCoordDelayRecoverable_checkedBy_systematicParityCheckLeft_iff`,
   followed by `PaperLib.InformationTheory.isMBSWStreamingCode_diagonalEmbed_of_delayDecodable`
   and a concrete `(2, 1, 3, 2)` witness.

## Main declarations

* `PaperLib.InformationTheory.IsMultiBurstPattern`,
  `PaperLib.InformationTheory.isMultiBurstPattern_def`,
  `PaperLib.InformationTheory.isMultiBurstPattern_empty`,
  `PaperLib.InformationTheory.isMultiBurstPattern_Ico`,
  `PaperLib.InformationTheory.isMultiBurstPattern_singleton`,
  `PaperLib.InformationTheory.IsMultiBurstPattern.mono_z`,
  `PaperLib.InformationTheory.IsMultiBurstPattern.mono_b`,
  `PaperLib.InformationTheory.IsMultiBurstPattern.subset`,
  `PaperLib.InformationTheory.IsMultiBurstPattern.union`,
  `PaperLib.InformationTheory.IsMultiBurstPattern.translate`,
  `PaperLib.InformationTheory.IsMultiBurstPattern.preimage_add`.
* `PaperLib.InformationTheory.IsMBSWChannelPattern`,
  `PaperLib.InformationTheory.isMBSWChannelPattern_def`,
  `PaperLib.InformationTheory.isMBSWChannelPattern_empty`,
  `PaperLib.InformationTheory.IsMBSWChannelPattern.mono_z`,
  `PaperLib.InformationTheory.IsMBSWChannelPattern.mono_b`,
  `PaperLib.InformationTheory.IsMBSWChannelPattern.anti_w`,
  `PaperLib.InformationTheory.IsMBSWChannelPattern.subset`,
  `PaperLib.InformationTheory.IsMBSWChannelPattern.union`.
* `PaperLib.InformationTheory.IsMBSWStreamingCode`,
  `PaperLib.InformationTheory.isMBSWStreamingCode_def`,
  `PaperLib.InformationTheory.IsMBSWErrorStreamingCode`,
  `PaperLib.InformationTheory.isMBSWErrorStreamingCode_def`.
* `PaperLib.InformationTheory.IsBlockMultiBurst`,
  `PaperLib.InformationTheory.isBlockMultiBurst_def`,
  `PaperLib.InformationTheory.isBlockMultiBurst_empty`,
  `PaperLib.InformationTheory.IsBlockMultiBurst.subset`,
  `PaperLib.InformationTheory.IsBlockMultiBurst.mono_z`,
  `PaperLib.InformationTheory.IsBlockMultiBurst.mono_b`,
  `PaperLib.InformationTheory.isBlockMultiBurst_Ico`,
  `PaperLib.InformationTheory.isBlockMultiBurst_union`.
* `PaperLib.InformationTheory.systematicParityCheckLeft`,
  `PaperLib.InformationTheory.systematicGeneratorMatrix`,
  `PaperLib.InformationTheory.mem_checkedBy_systematicParityCheckLeft_iff`,
  `PaperLib.InformationTheory.systematicGeneratorMatrix_vecMul_mem_checkedBy`,
  `PaperLib.InformationTheory.exists_msg_of_mem_checkedBy_systematicParityCheckLeft`,
  `isSubsetRecoverableFromCompl_checkedBy_systematicParityCheckLeft_parity`
  (in `PaperLib.InformationTheory`).
* `PaperLib.InformationTheory.puncturedParityCheck`,
  `PaperLib.InformationTheory.IsCoordDelayRecoverable`,
  `PaperLib.InformationTheory.isParityCheckMatrix_puncturedParityCheck`,
  `isCoordDelayRecoverable_checkedBy_systematicParityCheckLeft_coord_iff`
  (in `PaperLib.InformationTheory`),
  `PaperLib.InformationTheory.isCoordDelayRecoverable_checkedBy_systematicParityCheckLeft_iff`,
  `PaperLib.InformationTheory.isMBSWStreamingCode_diagonalEmbed_of_delayDecodable`,
  `PaperLib.InformationTheory.exists_mbswStreamingCode_of_delayDecodable`.

## References

* Shobhit Bhatnagar, P. Vijay Kumar, *On Streaming Codes for Burst and Random Errors*,
  arXiv:2405.06606 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace PaperLib.InformationTheory

/-! ### 1. Multi-burst patterns and `(z, b, w)`-MBSW channel patterns -/

section MultiBurstPattern

/-- A subset `E : Set ℕ` is a `(z, b)` multi-burst pattern if `E` is covered by at most `z`
half-open burst intervals `[s i, s i + b)` of length `b`. -/
def IsMultiBurstPattern (z b : ℕ) (E : Set ℕ) : Prop :=
  ∃ m ≤ z, ∃ s : Fin m → ℕ, E ⊆ ⋃ i, Set.Ico (s i) (s i + b)

/-- Explicit unfolding equation for `IsMultiBurstPattern`. -/
theorem isMultiBurstPattern_def (z b : ℕ) (E : Set ℕ) :
    IsMultiBurstPattern z b E =
      (∃ m ≤ z, ∃ s : Fin m → ℕ, E ⊆ ⋃ i, Set.Ico (s i) (s i + b)) := by rfl

/-- The empty erasure set is a `(z, b)` multi-burst pattern for all `z, b : ℕ`. -/
@[simp]
theorem isMultiBurstPattern_empty (z b : ℕ) : IsMultiBurstPattern z b ∅ :=
  ⟨0, Nat.zero_le z, Fin.elim0, Set.empty_subset _⟩

/-- Every single burst interval `[s₀, s₀ + b)` is a `(z, b)` multi-burst pattern when `1 ≤ z`. -/
theorem isMultiBurstPattern_Ico {z : ℕ} (hz : 1 ≤ z) (b s₀ : ℕ) :
    IsMultiBurstPattern z b (Set.Ico s₀ (s₀ + b)) :=
  ⟨1, hz, fun _ ↦ s₀, fun _ h ↦ Set.mem_iUnion.mpr ⟨0, h⟩⟩

/-- Every singleton `{s₀}` is a `(z, b)` multi-burst pattern when `1 ≤ z` and `1 ≤ b`. -/
theorem isMultiBurstPattern_singleton {z b : ℕ} (hz : 1 ≤ z) (hb : 1 ≤ b) (s₀ : ℕ) :
    IsMultiBurstPattern z b {s₀} :=
  ⟨1, hz, fun _ ↦ s₀, fun x hx ↦ Set.mem_iUnion.mpr
    ⟨0, by rw [hx]; dsimp only; exact ⟨le_rfl, by omega⟩⟩⟩

/-- Monotonicity of `IsMultiBurstPattern` in the burst-count budget `z`. -/
theorem IsMultiBurstPattern.mono_z {z₁ z₂ b : ℕ} {E : Set ℕ}
    (h : IsMultiBurstPattern z₁ b E) (hz : z₁ ≤ z₂) : IsMultiBurstPattern z₂ b E :=
  let ⟨m, hm, s, hs⟩ := h; ⟨m, hm.trans hz, s, hs⟩

/-- Monotonicity of `IsMultiBurstPattern` in the burst-length budget `b`. -/
theorem IsMultiBurstPattern.mono_b {z b₁ b₂ : ℕ} {E : Set ℕ}
    (h : IsMultiBurstPattern z b₁ E) (hb : b₁ ≤ b₂) : IsMultiBurstPattern z b₂ E :=
  let ⟨m, hm, s, hs⟩ := h
  ⟨m, hm, s, hs.trans (Set.iUnion_mono fun i ↦
    Set.Ico_subset_Ico_right (Nat.add_le_add_left hb (s i)))⟩

/-- Hereditary closure of `IsMultiBurstPattern` under subsets. -/
theorem IsMultiBurstPattern.subset {z b : ℕ} {E' E : Set ℕ}
    (h : IsMultiBurstPattern z b E) (hsub : E' ⊆ E) : IsMultiBurstPattern z b E' :=
  let ⟨m, hm, s, hs⟩ := h; ⟨m, hm, s, hsub.trans hs⟩

/-- Union of a `(z₁, b)` multi-burst pattern and a `(z₂, b)` multi-burst pattern is a
`(z₁ + z₂, b)` multi-burst pattern. -/
theorem IsMultiBurstPattern.union {z₁ z₂ b : ℕ} {E₁ E₂ : Set ℕ}
    (h₁ : IsMultiBurstPattern z₁ b E₁) (h₂ : IsMultiBurstPattern z₂ b E₂) :
    IsMultiBurstPattern (z₁ + z₂) b (E₁ ∪ E₂) := by
  obtain ⟨m₁, hm₁, s₁, hs₁⟩ := h₁
  obtain ⟨m₂, hm₂, s₂, hs₂⟩ := h₂
  refine ⟨m₁ + m₂, Nat.add_le_add hm₁ hm₂, Fin.addCases s₁ s₂,
    Set.union_subset (hs₁.trans (Set.iUnion_subset fun i ↦
      Set.subset_iUnion_of_subset (Fin.castAdd m₂ i) (by simp)))
      (hs₂.trans (Set.iUnion_subset fun j ↦
        Set.subset_iUnion_of_subset (Fin.natAdd m₁ j) (by simp)))⟩

/-- Right translation `x ↦ x + d` preserves `IsMultiBurstPattern`. -/
theorem IsMultiBurstPattern.translate {z b : ℕ} {E : Set ℕ}
    (h : IsMultiBurstPattern z b E) (d : ℕ) : IsMultiBurstPattern z b ((· + d) '' E) := by
  obtain ⟨m, hm, s, hs⟩ := h
  refine ⟨m, hm, fun i ↦ s i + d, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hi1, hi2⟩ := Set.mem_iUnion.mp (hs hx)
  exact Set.mem_iUnion.mpr ⟨i, by dsimp only; omega, by dsimp only; omega⟩

/-- Left translation `x ↦ d + x` preserves `IsMultiBurstPattern`. -/
theorem IsMultiBurstPattern.translate_left {z b : ℕ} (d : ℕ) {E : Set ℕ}
    (h : IsMultiBurstPattern z b E) : IsMultiBurstPattern z b ((d + ·) '' E) := by
  simpa [add_comm d] using h.translate d

/-- Preimage under left addition `i ↦ t + i` preserves `IsMultiBurstPattern`. -/
theorem IsMultiBurstPattern.preimage_add {z b : ℕ} {E : Set ℕ}
    (h : IsMultiBurstPattern z b E) (t : ℕ) : IsMultiBurstPattern z b {i : ℕ | t + i ∈ E} := by
  obtain ⟨m, hm, s, hs⟩ := h
  refine ⟨m, hm, fun j ↦ s j - t, fun i hi ↦ ?_⟩
  obtain ⟨j, hj1, hj2⟩ := Set.mem_iUnion.mp (hs hi)
  exact Set.mem_iUnion.mpr ⟨j, by dsimp only; omega, by dsimp only; omega⟩

/-- Stream-wide `(z, b, w)` multiple burst-erasure sliding-window (MBSW) channel pattern: every
sliding window `[t, t + w)` of length `w` (`t : ℕ`) satisfies `IsMultiBurstPattern z b`. -/
def IsMBSWChannelPattern (z b w : ℕ) (E : Set ℕ) : Prop :=
  ∀ t : ℕ, IsMultiBurstPattern z b (E ∩ Set.Ico t (t + w))

/-- Explicit unfolding equation for `IsMBSWChannelPattern`. -/
theorem isMBSWChannelPattern_def (z b w : ℕ) (E : Set ℕ) :
    IsMBSWChannelPattern z b w E =
      ∀ t : ℕ, IsMultiBurstPattern z b (E ∩ Set.Ico t (t + w)) := by rfl

/-- The empty erasure set is a `(z, b, w)` MBSW channel pattern for all `z, b, w : ℕ`. -/
@[simp]
theorem isMBSWChannelPattern_empty (z b w : ℕ) : IsMBSWChannelPattern z b w ∅ :=
  fun _ ↦ by simp

/-- Monotonicity of `IsMBSWChannelPattern` in the burst-count budget `z`. -/
theorem IsMBSWChannelPattern.mono_z {z₁ z₂ b w : ℕ} {E : Set ℕ}
    (h : IsMBSWChannelPattern z₁ b w E) (hz : z₁ ≤ z₂) : IsMBSWChannelPattern z₂ b w E :=
  fun t ↦ (h t).mono_z hz

/-- Monotonicity of `IsMBSWChannelPattern` in the burst-length budget `b`. -/
theorem IsMBSWChannelPattern.mono_b {z b₁ b₂ w : ℕ} {E : Set ℕ}
    (h : IsMBSWChannelPattern z b₁ w E) (hb : b₁ ≤ b₂) : IsMBSWChannelPattern z b₂ w E :=
  fun t ↦ (h t).mono_b hb

/-- Antitonicity of `IsMBSWChannelPattern` in the sliding-window length `w`. -/
theorem IsMBSWChannelPattern.anti_w {z b w₁ w₂ : ℕ} {E : Set ℕ}
    (h : IsMBSWChannelPattern z b w₂ E) (hw : w₁ ≤ w₂) : IsMBSWChannelPattern z b w₁ E :=
  fun t ↦ (h t).subset (Set.inter_subset_inter_right E
    (Set.Ico_subset_Ico_right (Nat.add_le_add_left hw t)))

/-- Hereditary closure of `IsMBSWChannelPattern` under subsets. -/
theorem IsMBSWChannelPattern.subset {z b w : ℕ} {E' E : Set ℕ}
    (h : IsMBSWChannelPattern z b w E) (hsub : E' ⊆ E) : IsMBSWChannelPattern z b w E' :=
  fun t ↦ (h t).subset (Set.inter_subset_inter_left _ hsub)

/-- Any global `(z, b)` multi-burst pattern is a `(z, b, w)` MBSW channel pattern for all `w`. -/
theorem IsMultiBurstPattern.isMBSWChannelPattern {z b : ℕ} {E : Set ℕ}
    (h : IsMultiBurstPattern z b E) (w : ℕ) : IsMBSWChannelPattern z b w E :=
  fun _ ↦ h.subset Set.inter_subset_left

/-- Every single burst interval `[s₀, s₀ + b)` is a `(z, b, w)` MBSW channel pattern when
`1 ≤ z`. -/
theorem isMBSWChannelPattern_Ico {z : ℕ} (hz : 1 ≤ z) (b w s₀ : ℕ) :
    IsMBSWChannelPattern z b w (Set.Ico s₀ (s₀ + b)) :=
  (isMultiBurstPattern_Ico hz b s₀).isMBSWChannelPattern w

/-- Every singleton `{s₀}` is a `(z, b, w)` MBSW channel pattern when `1 ≤ z` and `1 ≤ b`. -/
theorem isMBSWChannelPattern_singleton {z b : ℕ} (hz : 1 ≤ z) (hb : 1 ≤ b) (w s₀ : ℕ) :
    IsMBSWChannelPattern z b w {s₀} :=
  (isMultiBurstPattern_singleton hz hb s₀).isMBSWChannelPattern w

/-- Union of a `(z₁, b, w)` MBSW channel pattern and a `(z₂, b, w)` MBSW channel pattern is a
`(z₁ + z₂, b, w)` MBSW channel pattern. -/
theorem IsMBSWChannelPattern.union {z₁ z₂ b w : ℕ} {E₁ E₂ : Set ℕ}
    (h₁ : IsMBSWChannelPattern z₁ b w E₁) (h₂ : IsMBSWChannelPattern z₂ b w E₂) :
    IsMBSWChannelPattern (z₁ + z₂) b w (E₁ ∪ E₂) := fun t ↦ by
  rw [Set.union_inter_distrib_right]; exact (h₁ t).union (h₂ t)

end MultiBurstPattern

/-! ### 2. Multi-burst erasure and error streaming codes -/

section MBSWCodes

/-- A `(z, b, w, τ)` streaming code (`(z, b, w, τ)`-SC) is a causal packet-stream encoder that
is delay-`τ` recoverable against every `(z, b, w)` MBSW channel pattern. -/
def IsMBSWStreamingCode {M X : Type*} (z b w τ : ℕ) (enc : (ℕ → M) → (ℕ → X)) : Prop :=
  IsCausalPacketEncoder enc ∧
    ∀ E : Set ℕ, IsMBSWChannelPattern z b w E → IsDelayRecoverable τ E enc

/-- Explicit unfolding equation for `IsMBSWStreamingCode`. -/
theorem isMBSWStreamingCode_def {M X : Type*} (z b w τ : ℕ) (enc : (ℕ → M) → (ℕ → X)) :
    IsMBSWStreamingCode z b w τ enc =
      (IsCausalPacketEncoder enc ∧
        ∀ E : Set ℕ, IsMBSWChannelPattern z b w E → IsDelayRecoverable τ E enc) := by rfl

/-- Causal-encoder projection of `IsMBSWStreamingCode`. -/
theorem IsMBSWStreamingCode.causal {M X : Type*} {z b w τ : ℕ} {enc : (ℕ → M) → (ℕ → X)}
    (h : IsMBSWStreamingCode z b w τ enc) : IsCausalPacketEncoder enc := h.1

/-- Delay-`τ` recoverability projection of `IsMBSWStreamingCode`. -/
theorem IsMBSWStreamingCode.delayRecoverable {M X : Type*} {z b w τ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsMBSWStreamingCode z b w τ enc) {E : Set ℕ}
    (hE : IsMBSWChannelPattern z b w E) : IsDelayRecoverable τ E enc := h.2 E hE

/-- Antitonicity of `IsMBSWStreamingCode` in the burst-count parameter `z`. -/
theorem IsMBSWStreamingCode.anti_z {M X : Type*} {z₁ z₂ b w τ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsMBSWStreamingCode z₂ b w τ enc) (hz : z₁ ≤ z₂) :
    IsMBSWStreamingCode z₁ b w τ enc := ⟨h.1, fun E hE ↦ h.2 E (hE.mono_z hz)⟩

/-- Antitonicity of `IsMBSWStreamingCode` in the burst-length parameter `b`. -/
theorem IsMBSWStreamingCode.anti_b {M X : Type*} {z b₁ b₂ w τ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsMBSWStreamingCode z b₂ w τ enc) (hb : b₁ ≤ b₂) :
    IsMBSWStreamingCode z b₁ w τ enc := ⟨h.1, fun E hE ↦ h.2 E (hE.mono_b hb)⟩

/-- Monotonicity of `IsMBSWStreamingCode` in the sliding-window length `w`. -/
theorem IsMBSWStreamingCode.mono_w {M X : Type*} {z b w₁ w₂ τ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsMBSWStreamingCode z b w₁ τ enc) (hw : w₁ ≤ w₂) :
    IsMBSWStreamingCode z b w₂ τ enc := ⟨h.1, fun E hE ↦ h.2 E (hE.anti_w hw)⟩

/-- Monotonicity of `IsMBSWStreamingCode` in the decoding delay `τ`. -/
theorem IsMBSWStreamingCode.mono_τ {M X : Type*} {z b w τ₁ τ₂ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsMBSWStreamingCode z b w τ₁ enc) (hτ : τ₁ ≤ τ₂) :
    IsMBSWStreamingCode z b w τ₂ enc := ⟨h.1, fun E hE ↦ (h.2 E hE).mono_τ hτ⟩

/-- A `(z, b, w, τ)` error-correcting streaming code (`(z, b, w, τ)`-`SC_ERR`) is a causal
packet-stream encoder that uniquely recovers every message packet `u t` within delay `τ` whenever
the packet error stream `e` has support `{s | e s ≠ 0}` forming a `(z, b, w)` MBSW channel
pattern. -/
def IsMBSWErrorStreamingCode {M X : Type*} [Add X] [Zero X] (z b w τ : ℕ)
    (enc : (ℕ → M) → (ℕ → X)) : Prop :=
  IsCausalPacketEncoder enc ∧
    ∀ (t : ℕ) (u₁ u₂ : ℕ → M) (e₁ e₂ : ℕ → X),
      IsMBSWChannelPattern z b w {s | e₁ s ≠ 0} →
      IsMBSWChannelPattern z b w {s | e₂ s ≠ 0} →
      (∀ s ≤ t + τ, enc u₁ s + e₁ s = enc u₂ s + e₂ s) →
      u₁ t = u₂ t

/-- Explicit unfolding equation for `IsMBSWErrorStreamingCode`. -/
theorem isMBSWErrorStreamingCode_def {M X : Type*} [Add X] [Zero X] (z b w τ : ℕ)
    (enc : (ℕ → M) → (ℕ → X)) :
    IsMBSWErrorStreamingCode z b w τ enc =
      (IsCausalPacketEncoder enc ∧
        ∀ (t : ℕ) (u₁ u₂ : ℕ → M) (e₁ e₂ : ℕ → X),
          IsMBSWChannelPattern z b w {s | e₁ s ≠ 0} →
          IsMBSWChannelPattern z b w {s | e₂ s ≠ 0} →
          (∀ s ≤ t + τ, enc u₁ s + e₁ s = enc u₂ s + e₂ s) →
          u₁ t = u₂ t) := by rfl

/-- Causal-encoder projection of `IsMBSWErrorStreamingCode`. -/
theorem IsMBSWErrorStreamingCode.causal {M X : Type*} [Add X] [Zero X] {z b w τ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsMBSWErrorStreamingCode z b w τ enc) :
    IsCausalPacketEncoder enc := h.1

/-- Antitonicity of `IsMBSWErrorStreamingCode` in the burst-count parameter `z`. -/
theorem IsMBSWErrorStreamingCode.anti_z {M X : Type*} [Add X] [Zero X] {z₁ z₂ b w τ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsMBSWErrorStreamingCode z₂ b w τ enc) (hz : z₁ ≤ z₂) :
    IsMBSWErrorStreamingCode z₁ b w τ enc :=
  ⟨h.1, fun t u₁ u₂ e₁ e₂ he₁ he₂ ↦ h.2 t u₁ u₂ e₁ e₂ (he₁.mono_z hz) (he₂.mono_z hz)⟩

/-- Antitonicity of `IsMBSWErrorStreamingCode` in the burst-length parameter `b`. -/
theorem IsMBSWErrorStreamingCode.anti_b {M X : Type*} [Add X] [Zero X] {z b₁ b₂ w τ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsMBSWErrorStreamingCode z b₂ w τ enc) (hb : b₁ ≤ b₂) :
    IsMBSWErrorStreamingCode z b₁ w τ enc :=
  ⟨h.1, fun t u₁ u₂ e₁ e₂ he₁ he₂ ↦ h.2 t u₁ u₂ e₁ e₂ (he₁.mono_b hb) (he₂.mono_b hb)⟩

/-- Monotonicity of `IsMBSWErrorStreamingCode` in the sliding-window length `w`. -/
theorem IsMBSWErrorStreamingCode.mono_w {M X : Type*} [Add X] [Zero X] {z b w₁ w₂ τ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsMBSWErrorStreamingCode z b w₁ τ enc) (hw : w₁ ≤ w₂) :
    IsMBSWErrorStreamingCode z b w₂ τ enc :=
  ⟨h.1, fun t u₁ u₂ e₁ e₂ he₁ he₂ ↦ h.2 t u₁ u₂ e₁ e₂ (he₁.anti_w hw) (he₂.anti_w hw)⟩

/-- Monotonicity of `IsMBSWErrorStreamingCode` in the decoding delay `τ`. -/
theorem IsMBSWErrorStreamingCode.mono_τ {M X : Type*} [Add X] [Zero X] {z b w τ₁ τ₂ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsMBSWErrorStreamingCode z b w τ₁ enc) (hτ : τ₁ ≤ τ₂) :
    IsMBSWErrorStreamingCode z b w τ₂ enc :=
  ⟨h.1, fun t u₁ u₂ e₁ e₂ he₁ he₂ hobs ↦
    h.2 t u₁ u₂ e₁ e₂ he₁ he₂ fun s hs ↦ hobs s (hs.trans (Nat.add_le_add_left hτ t))⟩

end MBSWCodes

/-! ### 3. Block-code multi-burst decodability, punctured parity-check criterion, and DE -/

section BlockMultiBurst

/-- A subset `E : Set (Fin n)` is a `(z, b)` block multi-burst if its image in `ℕ` under `Fin.val`
is a `(z, b)` multi-burst pattern. -/
def IsBlockMultiBurst (z b n : ℕ) (E : Set (Fin n)) : Prop :=
  IsMultiBurstPattern z b ((Fin.val : Fin n → ℕ) '' E)

/-- Explicit unfolding equation for `IsBlockMultiBurst`. -/
theorem isBlockMultiBurst_def (z b n : ℕ) (E : Set (Fin n)) :
    IsBlockMultiBurst z b n E = IsMultiBurstPattern z b ((Fin.val : Fin n → ℕ) '' E) := by rfl

/-- The empty block erasure set is a `(z, b)` block multi-burst for all `z, b, n : ℕ`. -/
@[simp]
theorem isBlockMultiBurst_empty (z b n : ℕ) : IsBlockMultiBurst z b n ∅ := by
  simp [IsBlockMultiBurst]

/-- Hereditary closure of `IsBlockMultiBurst` under subsets. -/
theorem IsBlockMultiBurst.subset {z b n : ℕ} {E' E : Set (Fin n)}
    (h : IsBlockMultiBurst z b n E) (hsub : E' ⊆ E) : IsBlockMultiBurst z b n E' :=
  IsMultiBurstPattern.subset h (Set.image_mono hsub)

/-- Monotonicity of `IsBlockMultiBurst` in the burst-count budget `z`. -/
theorem IsBlockMultiBurst.mono_z {z₁ z₂ b n : ℕ} {E : Set (Fin n)}
    (h : IsBlockMultiBurst z₁ b n E) (hz : z₁ ≤ z₂) : IsBlockMultiBurst z₂ b n E :=
  IsMultiBurstPattern.mono_z h hz

/-- Monotonicity of `IsBlockMultiBurst` in the burst-length budget `b`. -/
theorem IsBlockMultiBurst.mono_b {z b₁ b₂ n : ℕ} {E : Set (Fin n)}
    (h : IsBlockMultiBurst z b₁ n E) (hb : b₁ ≤ b₂) : IsBlockMultiBurst z b₂ n E :=
  IsMultiBurstPattern.mono_b h hb

/-- Every contiguous block interval `{i : Fin n | s₀ ≤ i.1 ∧ i.1 < s₀ + b}` is a `(z, b)` block
multi-burst when `1 ≤ z`. -/
theorem isBlockMultiBurst_Ico {z : ℕ} (hz : 1 ≤ z) (b n s₀ : ℕ) :
    IsBlockMultiBurst z b n {i : Fin n | s₀ ≤ i.val ∧ i.val < s₀ + b} :=
  (isMultiBurstPattern_Ico hz b s₀).subset (fun _ ⟨_, hi, h⟩ ↦ h ▸ hi)

/-- Union of a `(z₁, b)` block multi-burst and a `(z₂, b)` block multi-burst is a `(z₁ + z₂, b)`
block multi-burst. -/
theorem isBlockMultiBurst_union {z₁ z₂ b n : ℕ} {E₁ E₂ : Set (Fin n)}
    (h₁ : IsBlockMultiBurst z₁ b n E₁) (h₂ : IsBlockMultiBurst z₂ b n E₂) :
    IsBlockMultiBurst (z₁ + z₂) b n (E₁ ∪ E₂) := by
  rw [isBlockMultiBurst_def, Set.image_union]; exact h₁.union h₂

end BlockMultiBurst

section SystematicParityCheckLeft

/-- Systematic parity-check matrix `H = [-Pᵀ | I_r] : Matrix (Fin r) (Fin (k + r)) F`
associated to a parity matrix `P : Matrix (Fin k) (Fin r) F`. -/
def systematicParityCheckLeft {F : Type*} [Ring F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) : Matrix (Fin r) (Fin (k + r)) F :=
  Matrix.of fun a j ↦
    if h : j.val < k then -P ⟨j.val, h⟩ a
    else (1 : Matrix (Fin r) (Fin r) F) a ⟨j.val - k, by omega⟩

/-- Explicit unfolding equation for `systematicParityCheckLeft`. -/
theorem systematicParityCheckLeft_def {F : Type*} [Ring F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) :
    systematicParityCheckLeft P = Matrix.of fun a j ↦
      if h : j.val < k then -P ⟨j.val, h⟩ a
      else (1 : Matrix (Fin r) (Fin r) F) a ⟨j.val - k, by omega⟩ := by rfl

@[simp, grind =]
theorem systematicParityCheckLeft_apply_lt {F : Type*} [Ring F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) (a : Fin r) {j : Fin (k + r)} (h : j.val < k) :
    systematicParityCheckLeft P a j = -P ⟨j.val, h⟩ a := by simp [systematicParityCheckLeft, h]

@[simp, grind =]
theorem systematicParityCheckLeft_apply_ge {F : Type*} [Ring F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) (a : Fin r) {j : Fin (k + r)} (h : k ≤ j.val) :
    systematicParityCheckLeft P a j = if a.val = j.val - k then 1 else 0 := by
  simp [systematicParityCheckLeft, show ¬ j.val < k by omega, Matrix.one_apply, Fin.ext_iff]

theorem systematicParityCheckLeft_apply_castAdd {F : Type*} [Ring F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) (a : Fin r) (i : Fin k) :
    systematicParityCheckLeft P a (Fin.castAdd r i) = -P i a := by
  simp [systematicParityCheckLeft_apply_lt]

theorem systematicParityCheckLeft_apply_natAdd {F : Type*} [Ring F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) (a b : Fin r) :
    systematicParityCheckLeft P a (Fin.natAdd k b) = if a = b then 1 else 0 := by
  simp [systematicParityCheckLeft_apply_ge, Fin.ext_iff]

/-- Systematic generator matrix `G = [I_k | P] : Matrix (Fin k) (Fin (k + r)) F`
associated to a parity matrix `P : Matrix (Fin k) (Fin r) F`. -/
def systematicGeneratorMatrix {F : Type*} [Zero F] [One F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) : Matrix (Fin k) (Fin (k + r)) F :=
  Matrix.of fun i j ↦
    if h : j.val < k then (1 : Matrix (Fin k) (Fin k) F) i ⟨j.val, h⟩ else P i ⟨j.val - k, by omega⟩

/-- Explicit unfolding equation for `systematicGeneratorMatrix`. -/
theorem systematicGeneratorMatrix_def {F : Type*} [Zero F] [One F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) :
    systematicGeneratorMatrix P = Matrix.of fun i j ↦
      if h : j.val < k then (1 : Matrix (Fin k) (Fin k) F) i ⟨j.val, h⟩
      else P i ⟨j.val - k, by omega⟩ := by rfl

@[simp, grind =]
theorem systematicGeneratorMatrix_apply_lt {F : Type*} [Zero F] [One F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) (i : Fin k) {j : Fin (k + r)} (h : j.val < k) :
    systematicGeneratorMatrix P i j = if i.val = j.val then 1 else 0 := by
  simp [systematicGeneratorMatrix, h, Matrix.one_apply, Fin.ext_iff]

@[simp, grind =]
theorem systematicGeneratorMatrix_apply_ge {F : Type*} [Zero F] [One F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) (i : Fin k) {j : Fin (k + r)} (h : k ≤ j.val) :
    systematicGeneratorMatrix P i j = P i ⟨j.val - k, by omega⟩ := by
  simp [systematicGeneratorMatrix, show ¬ j.val < k by omega]

theorem systematicGeneratorMatrix_apply_castAdd {F : Type*} [Zero F] [One F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) (i i' : Fin k) :
    systematicGeneratorMatrix P i (Fin.castAdd r i') = if i = i' then 1 else 0 := by
  simp [systematicGeneratorMatrix_apply_lt, Fin.ext_iff]

theorem systematicGeneratorMatrix_apply_natAdd {F : Type*} [Zero F] [One F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) (i : Fin k) (a : Fin r) :
    systematicGeneratorMatrix P i (Fin.natAdd k a) = P i a := by
  simp [systematicGeneratorMatrix_apply_ge]

@[simp]
theorem systematicGeneratorMatrix_vecMul_castAdd {F : Type*} [Semiring F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) (m : Fin k → F) (i : Fin k) :
    (m ᵥ* systematicGeneratorMatrix P) (Fin.castAdd r i) = m i := by
  simp [Matrix.vecMul, dotProduct, ← Fin.ext_iff]

@[simp]
theorem systematicGeneratorMatrix_vecMul_castLE {F : Type*} [Semiring F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) (m : Fin k → F) (i : Fin k) :
    (m ᵥ* systematicGeneratorMatrix P) (Fin.castLE (Nat.le_add_right k r) i) = m i :=
  systematicGeneratorMatrix_vecMul_castAdd P m i

@[simp]
theorem systematicGeneratorMatrix_vecMul_natAdd {F : Type*} [Semiring F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) (m : Fin k → F) (a : Fin r) :
    (m ᵥ* systematicGeneratorMatrix P) (Fin.natAdd k a) = ∑ i : Fin k, m i * P i a := by
  simp [Matrix.vecMul, dotProduct]

/-- Parity-check equation characterization of `(systematicParityCheckLeft P).checkedBy`: `c` is a
codeword iff each parity symbol `c (Fin.natAdd k a)` equals `∑ i, c (Fin.castAdd r i) * P i a`. -/
theorem mem_checkedBy_systematicParityCheckLeft_iff {F : Type*} [Field F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) (c : Fin (k + r) → F) :
    c ∈ (systematicParityCheckLeft P).checkedBy ↔
      ∀ a : Fin r, c (Fin.natAdd k a) = ∑ i : Fin k, c (Fin.castAdd r i) * P i a := by
  rw [Matrix.mem_checkedBy_iff]
  simp only [funext_iff, Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Pi.zero_apply,
    Fin.sum_univ_add]
  refine forall_congr' fun a ↦ ?_
  have hleft : (∑ i : Fin k, systematicParityCheckLeft P a (Fin.castAdd r i) *
      c (Fin.castAdd r i)) = -∑ i : Fin k, c (Fin.castAdd r i) * P i a := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hright : (∑ b : Fin r, systematicParityCheckLeft P a (Fin.natAdd k b) *
      c (Fin.natAdd k b)) = c (Fin.natAdd k a) := by simp [← Fin.ext_iff]
  rw [hleft, hright, neg_add_eq_zero, eq_comm]

/-- Every message vector `m : Fin k → F` encoded by `systematicGeneratorMatrix P` belongs to
`(systematicParityCheckLeft P).checkedBy`. -/
theorem systematicGeneratorMatrix_vecMul_mem_checkedBy {F : Type*} [Field F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) (m : Fin k → F) :
    m ᵥ* systematicGeneratorMatrix P ∈ (systematicParityCheckLeft P).checkedBy := by
  rw [mem_checkedBy_systematicParityCheckLeft_iff]; intro a; simp

/-- Every codeword `c ∈ (systematicParityCheckLeft P).checkedBy` is the encoding
`m ᵥ* systematicGeneratorMatrix P` of its systematic prefix `m i = c (Fin.castAdd r i)`. -/
theorem exists_msg_of_mem_checkedBy_systematicParityCheckLeft {F : Type*} [Field F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) {c : Fin (k + r) → F}
    (hc : c ∈ (systematicParityCheckLeft P).checkedBy) :
    ∃ m : Fin k → F, m ᵥ* systematicGeneratorMatrix P = c := by
  refine ⟨fun i ↦ c (Fin.castAdd r i), ?_⟩
  ext j
  by_cases hj : j.val < k
  · obtain ⟨i, rfl⟩ : ∃ i : Fin k, j = Fin.castAdd r i := ⟨⟨j.val, hj⟩, Fin.ext rfl⟩; simp
  · obtain ⟨a, rfl⟩ : ∃ a : Fin r, j = Fin.natAdd k a :=
      ⟨⟨j.val - k, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [systematicGeneratorMatrix_vecMul_natAdd,
      (mem_checkedBy_systematicParityCheckLeft_iff P c).mp hc a]

/-- The code generated by `systematicGeneratorMatrix P` coincides with
`(systematicParityCheckLeft P).checkedBy`. -/
theorem generatedBy_systematicGeneratorMatrix {F : Type*} [Field F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) :
    (systematicGeneratorMatrix P).generatedBy = (systematicParityCheckLeft P).checkedBy := by
  ext c; rw [Matrix.mem_generatedBy_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ systematicGeneratorMatrix_vecMul_mem_checkedBy P m,
    exists_msg_of_mem_checkedBy_systematicParityCheckLeft P⟩

/-- The parity coordinates `{j : Fin (k + r) | k ≤ j.1}` are always recoverable from the
systematic coordinates in `(systematicParityCheckLeft P).checkedBy`. -/
theorem isSubsetRecoverableFromCompl_checkedBy_systematicParityCheckLeft_parity
    {F : Type*} [Field F] {k r : ℕ} (P : Matrix (Fin k) (Fin r) F) :
    IsSubsetRecoverableFromCompl (systematicParityCheckLeft P).checkedBy
      {j : Fin (k + r) | k ≤ j.val} := by
  rw [isSubsetRecoverableFromCompl_iff_ker]
  intro c hc hcompl
  ext j
  by_cases hj : j.val < k
  · exact hcompl j (by simpa using hj)
  · obtain ⟨a, rfl⟩ : ∃ a : Fin r, j = Fin.natAdd k a :=
      ⟨⟨j.val - k, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [(mem_checkedBy_systematicParityCheckLeft_iff P c).mp hc a, Pi.zero_apply,
      Finset.sum_eq_zero]
    intro i _; rw [hcompl (Fin.castAdd r i) (by simp), zero_mul]

/-- The rows of `systematicParityCheckLeft P` are linearly independent over `F`. -/
theorem linearIndependent_row_systematicParityCheckLeft {F : Type*} [Field F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) : LinearIndependent F (systematicParityCheckLeft P).row := by
  rw [Fintype.linearIndependent_iff]; intro g hg a
  simpa [Finset.sum_apply, Matrix.row_apply, smul_eq_mul, ← Fin.ext_iff] using
    congr_fun hg (Fin.natAdd k a)

/-- The code `(systematicParityCheckLeft P).checkedBy` has dimension `k` over `F`. -/
theorem finrank_checkedBy_systematicParityCheckLeft {F : Type*} [Field F] {k r : ℕ}
    (P : Matrix (Fin k) (Fin r) F) :
    Module.finrank F (systematicParityCheckLeft P).checkedBy = k := by
  rw [Matrix.finrank_checkedBy, Fintype.card_fin,
    (linearIndependent_row_systematicParityCheckLeft P).rank_matrix, Fintype.card_fin]
  omega

/-- On `(systematicParityCheckLeft P).checkedBy`, `systematicScalarEncoder` agrees with
vector-matrix multiplication `m ↦ m ᵥ* systematicGeneratorMatrix P`. -/
theorem systematicScalarEncoder_checkedBy_systematicParityCheckLeft {F : Type*} [Field F]
    {k r : ℕ} (P : Matrix (Fin k) (Fin r) F) (m : Fin k → F) :
    systematicScalarEncoder (Nat.le_add_right k r)
      (finrank_checkedBy_systematicParityCheckLeft P).ge
      (isSubsetRecoverableFromCompl_checkedBy_systematicParityCheckLeft_parity P) m =
      m ᵥ* systematicGeneratorMatrix P :=
  DFunLike.congr_fun (eq_systematicScalarEncoder_linearMap (Nat.le_add_right k r)
    (finrank_checkedBy_systematicParityCheckLeft P).ge
    (isSubsetRecoverableFromCompl_checkedBy_systematicParityCheckLeft_parity P)
    (σ' := (systematicGeneratorMatrix P).vecMulLinear)
    (systematicGeneratorMatrix_vecMul_mem_checkedBy P)
    (systematicGeneratorMatrix_vecMul_castLE P)).symm m

end SystematicParityCheckLeft

section PuncturedParityCheck

/-- Punctured parity-check matrix `H^{(i)}` retaining the first `min (τ - k + i + 1) m` rows and
first `min (τ + i + 1) n` columns of `H : Matrix (Fin m) (Fin n) F`. -/
@[expose] def puncturedParityCheck {F : Type*} {m n k : ℕ} (H : Matrix (Fin m) (Fin n) F)
    (τ i : ℕ) : Matrix (Fin (min (τ - k + i + 1) m)) (Fin (min (τ + i + 1) n)) F :=
  H.submatrix (Fin.castLE (min_le_right _ _)) (Fin.castLE (min_le_right _ _))

/-- Explicit unfolding equation for `puncturedParityCheck`. -/
theorem puncturedParityCheck_def {F : Type*} {m n k : ℕ} (H : Matrix (Fin m) (Fin n) F)
    (τ i : ℕ) :
    puncturedParityCheck (k := k) H τ i =
      H.submatrix (Fin.castLE (min_le_right _ _)) (Fin.castLE (min_le_right _ _)) := by rfl

@[simp, grind =]
theorem puncturedParityCheck_apply {F : Type*} {m n k : ℕ} (H : Matrix (Fin m) (Fin n) F)
    (τ i : ℕ) (a : Fin (min (τ - k + i + 1) m)) (j : Fin (min (τ + i + 1) n)) :
    puncturedParityCheck (k := k) H τ i a j =
      H (Fin.castLE (min_le_right _ _) a) (Fin.castLE (min_le_right _ _) j) := by rfl

/-- Coordinate `i : Fin n` is recoverable from erasure pattern `E : Set (Fin n)` within delay
`τ : ℕ` in `C` if it is recoverable from the non-erased symbols `{j : Fin n | j.1 ≤ min (i.1 + τ)
(n - 1) ∧ j ∉ E}` in the prefix window `[0, min (i.1 + τ) (n - 1)]`. -/
def IsCoordDelayRecoverable {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) (τ : ℕ) (i : Fin n) (E : Set (Fin n)) : Prop :=
  IsCoordRecoverableFrom C i {j : Fin n | j.val ≤ min (i.val + τ) (n - 1) ∧ j ∉ E}

/-- Explicit unfolding equation for `IsCoordDelayRecoverable`. -/
theorem isCoordDelayRecoverable_def {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) (τ : ℕ) (i : Fin n) (E : Set (Fin n)) :
    IsCoordDelayRecoverable C τ i E =
      IsCoordRecoverableFrom C i {j : Fin n | j.val ≤ min (i.val + τ) (n - 1) ∧ j ∉ E} := by rfl

/-- Linear kernel characterization of `IsCoordDelayRecoverable`. -/
theorem isCoordDelayRecoverable_iff_ker {F : Type*} [Field F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {τ : ℕ} {i : Fin n} {E : Set (Fin n)} :
    IsCoordDelayRecoverable C τ i E ↔
      ∀ ⦃c : Fin n → F⦄, c ∈ C →
        (∀ j : Fin n, j.val ≤ min (i.val + τ) (n - 1) → j ∉ E → c j = 0) → c i = 0 := by
  rw [isCoordDelayRecoverable_def, isCoordRecoverableFrom_iff_ker]; simp

/-- Kernel elimination rule for `IsCoordDelayRecoverable`. -/
theorem IsCoordDelayRecoverable.eq_zero {F : Type*} [Field F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {τ : ℕ} {i : Fin n} {E : Set (Fin n)}
    (h : IsCoordDelayRecoverable C τ i E) {c : Fin n → F} (hc : c ∈ C)
    (hobs : ∀ j : Fin n, j.val ≤ min (i.val + τ) (n - 1) → j ∉ E → c j = 0) : c i = 0 :=
  isCoordDelayRecoverable_iff_ker.mp h hc hobs

/-- Monotonicity of `IsCoordDelayRecoverable` in the decoding delay `τ`. -/
theorem IsCoordDelayRecoverable.mono_τ {F : Type*} [Field F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {τ₁ τ₂ : ℕ} {i : Fin n} {E : Set (Fin n)}
    (h : IsCoordDelayRecoverable C τ₁ i E) (hτ : τ₁ ≤ τ₂) :
    IsCoordDelayRecoverable C τ₂ i E :=
  IsCoordRecoverableFrom.mono h fun _ ⟨hj1, hj2⟩ ↦
    ⟨hj1.trans (min_le_min_right (n - 1) (Nat.add_le_add_left hτ i.val)), hj2⟩

/-- Antitonicity of `IsCoordDelayRecoverable` with respect to smaller erasure sets. -/
theorem IsCoordDelayRecoverable.anti_erasure {F : Type*} [Field F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {τ : ℕ} {i : Fin n} {E' E : Set (Fin n)}
    (h : IsCoordDelayRecoverable C τ i E) (hsub : E' ⊆ E) :
    IsCoordDelayRecoverable C τ i E' :=
  IsCoordRecoverableFrom.mono h fun _ ⟨hj1, hj2⟩ ↦ ⟨hj1, fun hjE ↦ hj2 (hsub hjE)⟩

/-- When `n - 1 ≤ i.1 + τ`, delay-`τ` recoverability from `E` coincides with standard block
recoverability from `Eᶜ`. -/
theorem isCoordDelayRecoverable_iff_isCoordRecoverableFrom_compl {F : Type*} [Field F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {τ : ℕ} {i : Fin n} (hτ : n - 1 ≤ i.val + τ)
    (E : Set (Fin n)) :
    IsCoordDelayRecoverable C τ i E ↔ IsCoordRecoverableFrom C i Eᶜ := by
  have hset : {j : Fin n | j.val ≤ min (i.val + τ) (n - 1) ∧ j ∉ E} = Eᶜ := by
    ext j; have hj : j.val ≤ n - 1 := by have := j.isLt; omega
    simp [min_eq_right hτ, hj]
  rw [isCoordDelayRecoverable_def, hset]

private lemma sum_fin_split {M : Type*} [AddCommMonoid M] {m n : ℕ} (hmn : m ≤ n)
    (f : Fin n → M) :
    (∑ j : Fin n, f j) =
      (∑ j : Fin m, f (Fin.castLE hmn j)) + ∑ j : Fin (n - m), f ⟨m + j.val, by omega⟩ := by
  have hcongr : (∑ j : Fin n, f j) = ∑ j : Fin (m + (n - m)), f (Fin.castLE (by omega) j) :=
    Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
  rw [hcongr, Fin.sum_univ_add]
  rfl

private lemma restrict_mem_checkedBy_puncturedParityCheck {F : Type*} [Field F]
    {k r τ i : ℕ} (P : Matrix (Fin k) (Fin r) F) (hkτ : k ≤ τ)
    {c : Fin (k + r) → F} (hc : c ∈ (systematicParityCheckLeft P).checkedBy) :
    (fun j : Fin (min (τ + i + 1) (k + r)) ↦ c (Fin.castLE (min_le_right _ _) j)) ∈
      (puncturedParityCheck (k := k) (systematicParityCheckLeft P) τ i).checkedBy := by
  rw [Matrix.mem_checkedBy_iff] at hc ⊢
  ext a
  have ha_full := congr_fun hc (Fin.castLE (min_le_right _ _) a)
  simp only [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Pi.zero_apply,
    puncturedParityCheck_apply] at ha_full ⊢
  rw [sum_fin_split (min_le_right (τ + i + 1) (k + r))] at ha_full
  have htail : (∑ j : Fin (k + r - min (τ + i + 1) (k + r)),
      systematicParityCheckLeft P (Fin.castLE (min_le_right _ _) a)
        ⟨min (τ + i + 1) (k + r) + j.val, by omega⟩ *
      c ⟨min (τ + i + 1) (k + r) + j.val, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj_ge : k ≤ (⟨min (τ + i + 1) (k + r) + j.val, by omega⟩ : Fin (k + r)).val := by
      dsimp only; omega
    have hne : (Fin.castLE (min_le_right _ _) a : Fin r).val ≠
        (⟨min (τ + i + 1) (k + r) + j.val, by omega⟩ : Fin (k + r)).val - k := by
      simp only [Fin.val_castLE]; omega
    rw [systematicParityCheckLeft_apply_ge P _ hj_ge,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
  rwa [htail, add_zero] at ha_full

private lemma exists_extend_mem_checkedBy_of_puncturedParityCheck {F : Type*} [Field F]
    {k r τ i : ℕ} (P : Matrix (Fin k) (Fin r) F) (hkτ : k ≤ τ)
    {c₀ : Fin (min (τ + i + 1) (k + r)) → F}
    (hc₀ : c₀ ∈ (puncturedParityCheck (k := k) (systematicParityCheckLeft P) τ i).checkedBy) :
    ∃ c : Fin (k + r) → F, c ∈ (systematicParityCheckLeft P).checkedBy ∧
      ∀ j : Fin (min (τ + i + 1) (k + r)), c (Fin.castLE (min_le_right _ _) j) = c₀ j := by
  let n_i := min (τ + i + 1) (k + r)
  let m_i := min (τ - k + i + 1) r
  have hk_le_ni : k ≤ n_i := by omega
  let c : Fin (k + r) → F := fun j ↦
    if hj : j.val < n_i then c₀ ⟨j.val, hj⟩
    else ∑ x : Fin k, c₀ ⟨x.val, by omega⟩ * P x ⟨j.val - k, by omega⟩
  have hc_castLE : ∀ j : Fin n_i, c (Fin.castLE (min_le_right _ _) j) = c₀ j :=
    fun j ↦ by simp [c, j.isLt]
  have hc_castAdd : ∀ x : Fin k, c (Fin.castAdd r x) = c₀ ⟨x.val, by omega⟩ :=
    fun x ↦ hc_castLE ⟨x.val, by omega⟩
  refine ⟨c, ?_, hc_castLE⟩
  rw [mem_checkedBy_systematicParityCheckLeft_iff]
  intro a
  by_cases ha : a.val < m_i
  · have hka_lt : k + a.val < n_i := by omega
    rw [show c (Fin.natAdd k a) = c₀ ⟨k + a.val, hka_lt⟩ by simp [c, hka_lt]]
    simp_rw [hc_castAdd]
    rw [Matrix.mem_checkedBy_iff] at hc₀
    have ha₀ := congr_fun hc₀ ⟨a.val, ha⟩
    simp only [Matrix.mulVec_apply, Matrix.row_apply, dotProduct, Pi.zero_apply,
      puncturedParityCheck_apply] at ha₀
    rw [sum_fin_split (m := k) (n := n_i) hk_le_ni] at ha₀
    have hleft : (∑ x : Fin k,
        systematicParityCheckLeft P (Fin.castLE (min_le_right _ _) ⟨a.val, ha⟩)
          (Fin.castLE (min_le_right _ _) (Fin.castLE hk_le_ni x)) *
        c₀ (Fin.castLE hk_le_ni x)) = -∑ x : Fin k, c₀ ⟨x.val, by omega⟩ * P x a := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx_lt : (Fin.castLE (min_le_right _ _) (Fin.castLE hk_le_ni x) :
          Fin (k + r)).val < k := by simp
      rw [systematicParityCheckLeft_apply_lt P _ hx_lt]
      have hx1 : (⟨(Fin.castLE (min_le_right _ _) (Fin.castLE hk_le_ni x)).val, hx_lt⟩ :
          Fin k) = x := Fin.ext rfl
      have hx2 : (Fin.castLE (min_le_right _ _) ⟨a.val, ha⟩ : Fin r) = a := Fin.ext rfl
      have hx3 : Fin.castLE hk_le_ni x = (⟨x.val, by omega⟩ : Fin n_i) := Fin.ext rfl
      rw [hx1, hx2, hx3, mul_comm, mul_neg]
    have ha_sub : a.val < n_i - k := by omega
    have hb_lt : ∀ b : Fin (n_i - k), k + b.val < n_i :=
      fun b ↦ Nat.add_comm k b.val ▸ Nat.add_lt_of_lt_sub b.isLt
    have hright : (∑ b : Fin (n_i - k),
        systematicParityCheckLeft P (Fin.castLE (min_le_right _ _) ⟨a.val, ha⟩)
          (Fin.castLE (min_le_right _ _) ⟨k + b.val, hb_lt b⟩) *
        c₀ ⟨k + b.val, hb_lt b⟩) = c₀ ⟨k + a.val, hka_lt⟩ := by
      rw [Finset.sum_eq_single ⟨a.val, ha_sub⟩]
      · have hb_ge : k ≤ (Fin.castLE (min_le_right _ _)
            (⟨k + a.val, hka_lt⟩ : Fin n_i) : Fin (k + r)).val := by simp
        rw [systematicParityCheckLeft_apply_ge P _ hb_ge]
        simp only [Fin.val_castLE, add_tsub_cancel_left, ↓reduceIte, one_mul]
      · intro b _ hba
        have hb_ge : k ≤ (Fin.castLE (min_le_right _ _)
            (⟨k + b.val, hb_lt b⟩ : Fin n_i) : Fin (k + r)).val := by simp
        have hne : (Fin.castLE (min_le_right _ _) ⟨a.val, ha⟩ : Fin r).val ≠
            (Fin.castLE (min_le_right _ _)
              (⟨k + b.val, hb_lt b⟩ : Fin n_i) : Fin (k + r)).val - k := by
          simp only [Fin.val_castLE, add_tsub_cancel_left]; exact fun h ↦ hba (Fin.ext h.symm)
        rw [systematicParityCheckLeft_apply_ge P _ hb_ge,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]
      · simp
    rw [hleft, hright, neg_add_eq_zero] at ha₀; exact ha₀.symm
  · have hka_ge : ¬ k + a.val < n_i := by omega
    simp only [c, Fin.val_natAdd, hka_ge, ↓reduceDIte, hc_castAdd]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [show (⟨k + a.val - k, by omega⟩ : Fin r) = a from
        Fin.ext (Nat.add_sub_cancel_left k a.val)]

/-- **Parity-check matrix of the punctured systematic code**: for a systematic `[k + r, k]` code
`Matrix.checkedBy (systematicParityCheckLeft P)` and decoding delay `k ≤ τ`, the punctured parity
check matrix `puncturedParityCheck (systematicParityCheckLeft P) τ i` is a parity-check matrix for
the code obtained by puncturing all coordinates beyond `min (τ + i) (k + r - 1)` (projecting onto
the prefix `Fin (min (τ + i + 1) (k + r))`). -/
theorem isParityCheckMatrix_puncturedParityCheck {F : Type*} [Field F] {k r τ : ℕ}
    (P : Matrix (Fin k) (Fin r) F) (hkτ : k ≤ τ) (i : ℕ) :
    TauCeti.LinearCode.IsParityCheckMatrix
      ((systematicParityCheckLeft P).checkedBy.map
        (LinearMap.funLeft F F (Fin.castLE (min_le_right (τ + i + 1) (k + r)))))
      (puncturedParityCheck (k := k) (systematicParityCheckLeft P) τ i) := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_def]
  ext c₀
  simp only [Submodule.mem_map]
  constructor
  · intro hc₀
    obtain ⟨c, hc, hc_eq⟩ := exists_extend_mem_checkedBy_of_puncturedParityCheck P hkτ hc₀
    exact ⟨c, hc, funext hc_eq⟩
  · rintro ⟨c, hc, rfl⟩
    exact restrict_mem_checkedBy_puncturedParityCheck P hkτ hc

/-- **Punctured parity-check criterion for arbitrary codeword coordinates**: for
`H = systematicParityCheckLeft P`, `k ≤ τ`, any coordinate `i : Fin (k + r)`, and
`E : Set (Fin (k + r))` with `i ∈ E`, coordinate `i` is recoverable from `E` within delay `τ` in
`H.checkedBy` iff column `i` of `puncturedParityCheck H τ i.1` does not lie in the `F`-span of the
columns indexed by
`{j : Fin (min (τ + i.1 + 1) (k + r)) | Fin.castLE (min_le_right _ _) j ∈ E \ {i}}`. -/
theorem isCoordDelayRecoverable_checkedBy_systematicParityCheckLeft_coord_iff
    {F : Type*} [Field F] {k r τ : ℕ} (P : Matrix (Fin k) (Fin r) F)
    (hkτ : k ≤ τ) (i : Fin (k + r)) {E : Set (Fin (k + r))} (hiE : i ∈ E) :
    IsCoordDelayRecoverable (systematicParityCheckLeft P).checkedBy τ i E ↔
      (puncturedParityCheck (k := k) (systematicParityCheckLeft P) τ i.val).col
        ⟨i.val, lt_min (by omega) i.isLt⟩ ∉
        Submodule.span F
          ((puncturedParityCheck (k := k) (systematicParityCheckLeft P) τ i.val).col ''
            {j : Fin (min (τ + i.val + 1) (k + r)) |
              Fin.castLE (min_le_right _ _) j ∈ E \ {i}}) := by
  let i_col : Fin (min (τ + i.val + 1) (k + r)) := ⟨i.val, lt_min (by omega) i.isLt⟩
  let S_i : Set (Fin (min (τ + i.val + 1) (k + r))) := {j | Fin.castLE (min_le_right _ _) j ∉ E}
  have hi_cast : Fin.castLE (min_le_right _ _) i_col = i := Fin.ext rfl
  have hi_not_Si : i_col ∉ S_i := fun h ↦ h (hi_cast.symm ▸ hiE)
  have hcompl : (S_i ∪ {i_col})ᶜ =
      {j : Fin (min (τ + i.val + 1) (k + r)) |
        Fin.castLE (min_le_right _ _) j ∈ E \ {i}} := by
    ext j
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Set.mem_sdiff, S_i, i_col, Fin.ext_iff, Fin.val_castLE, not_or, not_not]
  rw [← hcompl, ← isCoordRecoverableFrom_checkedBy_iff_col_notMem_span hi_not_Si,
    isCoordDelayRecoverable_iff_ker, isCoordRecoverableFrom_iff_ker]
  constructor
  · intro hfull c₀ hc₀ hSi
    obtain ⟨c, hc, hc_eq⟩ := exists_extend_mem_checkedBy_of_puncturedParityCheck P hkτ hc₀
    have hci : c i = 0 := by
      refine hfull hc fun j hj_le hjE ↦ ?_
      have hj_le' : j.val ≤ i.val + τ := hj_le.trans (min_le_left _ _)
      have hj_lt : j.val < min (τ + i.val + 1) (k + r) := lt_min (by omega) j.isLt
      have hj_eq : j = Fin.castLE (min_le_right _ _) ⟨j.val, hj_lt⟩ := Fin.ext rfl
      rw [hj_eq, hc_eq]; exact hSi ⟨j.val, hj_lt⟩ hjE
    simpa [← hc_eq i_col, hi_cast] using hci
  · intro hpunc c hc hobs
    refine hpunc (restrict_mem_checkedBy_puncturedParityCheck P hkτ hc) fun j hj ↦ ?_
    have hj1 : j.val ≤ i.val + τ := by have := j.isLt.trans_le (min_le_left _ _); omega
    have hj2 : j.val ≤ k + r - 1 := by have := j.isLt.trans_le (min_le_right _ _); omega
    exact hobs (Fin.castLE (min_le_right _ _) j) (le_min hj1 hj2) hj

/-- **Punctured parity-check criterion for systematic codes**: for
`H = systematicParityCheckLeft P`, `k ≤ τ`, `i < k`, and `E : Set (Fin (k + r))` with
`⟨i, by omega⟩ ∈ E`, coordinate `i` is recoverable from `E` within delay `τ` in `H.checkedBy` iff
column `i` of `puncturedParityCheck H τ i` does not lie in the `F`-span of the columns indexed by
`{j : Fin (min (τ + i + 1) (k + r)) | Fin.castLE (min_le_right _ _) j ∈ E \ {⟨i, by omega⟩}}`. -/
theorem isCoordDelayRecoverable_checkedBy_systematicParityCheckLeft_iff
    {F : Type*} [Field F] {k r τ i : ℕ} (P : Matrix (Fin k) (Fin r) F)
    (hkτ : k ≤ τ) (hik : i < k) {E : Set (Fin (k + r))}
    (hiE : (⟨i, by omega⟩ : Fin (k + r)) ∈ E) :
    IsCoordDelayRecoverable (systematicParityCheckLeft P).checkedBy τ ⟨i, by omega⟩ E ↔
      (puncturedParityCheck (k := k) (systematicParityCheckLeft P) τ i).col ⟨i, by omega⟩ ∉
        Submodule.span F
          ((puncturedParityCheck (k := k) (systematicParityCheckLeft P) τ i).col ''
            {j : Fin (min (τ + i + 1) (k + r)) |
              Fin.castLE (min_le_right _ _) j ∈ E \ {⟨i, by omega⟩}}) :=
  isCoordDelayRecoverable_checkedBy_systematicParityCheckLeft_coord_iff P hkτ ⟨i, by omega⟩ hiE

end PuncturedParityCheck

section DiagonalEmbeddingSufficiency

/-- **Diagonal Embedding of a Delay-`(w - 1)` `(z, b)`-Burst Linear Block Code**: if `0 < w` and
every systematic coordinate `i < k` of `C` is recoverable within delay `w - 1` against every
`(z, b)` block multi-burst `E : Set (Fin n)`, then `diagonalEmbed σ` is an `F`-linear, causal,
systematic `(z, b, w, w - 1)` MBSW streaming code. -/
theorem isMBSWStreamingCode_diagonalEmbed {F : Type*} [Field F] {k n z b w : ℕ}
    (hw : 0 < w) {hkn : k ≤ n} {C : TauCeti.LinearCode F (Fin n)}
    {σ : (Fin k → F) →ₗ[F] (Fin n → F)}
    (hdec : ∀ E : Set (Fin n), IsBlockMultiBurst z b n E →
      ∀ i : Fin n, i.val < k → IsCoordDelayRecoverable C (w - 1) i E)
    (hmem : ∀ m, σ m ∈ C)
    (hsys : ∀ (m : Fin k → F) (i : Fin k), σ m (Fin.castLE hkn i) = m i) :
    IsMBSWStreamingCode z b w (w - 1) (diagonalEmbed σ) := by
  have hcausal := isCausalPacketEncoder_diagonalEmbed hsys
  have hsys_pkt := isSystematicPacketEncoder_diagonalEmbed hsys
  rw [isMBSWStreamingCode_def]
  refine ⟨hcausal, fun E hE ↦ ?_⟩
  rw [isDelayRecoverable_linear_iff]
  intro T u hobs
  suffices h_all : ∀ t ≤ T, u t = 0 ∧ diagonalEmbed σ u t = 0 from (h_all T le_rfl).1
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htT
    suffices hu_t : u t = 0 by
      refine ⟨hu_t, ?_⟩
      simpa using hcausal t u 0 fun s hst ↦
        hst.eq_or_lt.elim (fun h ↦ h ▸ hu_t) (fun hlt ↦ (ih s hlt (hlt.le.trans htT)).1)
    ext r
    let r' : Fin n := Fin.castLE hkn r
    let d : ℤ := (t : ℤ) - (r.val : ℤ)
    let c : Fin n → F := diagonalCodeword σ d u
    have hc_mem : c ∈ C := diagonalCodeword_mem hmem d u
    have hcr_eq : u t r = c r' := by
      have h1 := diagonalCodeword_apply_eq_diagonalEmbed σ d u (i := r')
        (by dsimp only [d, r', Fin.val_castLE]; omega)
      rw [show (d + (r'.val : ℤ)).toNat = t by dsimp only [d, r', Fin.val_castLE]; omega,
        hsys_pkt t u r] at h1
      exact h1.symm
    rw [Pi.zero_apply, hcr_eq]
    let E_blk : Set (Fin n) :=
      {j : Fin n | r.val ≤ j.val ∧ j.val ≤ min (r.val + (w - 1)) (n - 1) ∧ t + (j.val - r.val) ∈ E}
    have hE_blk : IsBlockMultiBurst z b n E_blk := by
      rw [isBlockMultiBurst_def]
      refine ((hE t).preimage_add t |>.translate r.val).subset ?_
      rintro m ⟨j, ⟨hj_ge, hj_le, hj_E⟩, rfl⟩
      exact ⟨j.val - r.val, ⟨hj_E, Nat.le_add_right t _, by omega⟩, by dsimp only; omega⟩
    refine (hdec E_blk hE_blk r' r.isLt).eq_zero hc_mem fun j hj_le hj_not_E ↦ ?_
    by_cases hj_lt : j.val < r.val
    · by_cases hd_j : 0 ≤ d + (j.val : ℤ)
      · have hs_lt : (d + (j.val : ℤ)).toNat < t := by dsimp only [d] at hd_j ⊢; omega
        rw [show c j = diagonalCodeword σ d u j from rfl,
          diagonalCodeword_apply_eq_diagonalEmbed σ d u hd_j,
          (ih _ hs_lt (hs_lt.le.trans htT)).2, Pi.zero_apply]
      · push Not at hd_j
        rw [show c j = diagonalCodeword σ d u j from rfl,
          show j = Fin.castLE hkn ⟨j.val, hj_lt.trans r.isLt⟩ from Fin.ext rfl]
        exact diagonalCodeword_apply_castLE_of_lt hsys u hd_j
    · have hj_le' : j.val ≤ min (r.val + (w - 1)) (n - 1) := hj_le
      have hj_notE : t + (j.val - r.val) ∉ E := fun hmemE ↦ hj_not_E ⟨by omega, hj_le', hmemE⟩
      rw [show c j = diagonalCodeword σ d u j from rfl,
        diagonalCodeword_apply_eq_diagonalEmbed σ d u (by dsimp only [d]; omega),
        show (d + (j.val : ℤ)).toNat = t + (j.val - r.val) by dsimp only [d]; omega,
        hobs (t + (j.val - r.val)) (by omega) hj_notE, Pi.zero_apply]

/-- Causality of the diagonal-embedded systematic encoder attached to
`systematicParityCheckLeft P`. -/
theorem isCausalPacketEncoder_diagonalEmbed_systematicParityCheckLeft {F : Type*} [Field F]
    {k r : ℕ} (P : Matrix (Fin k) (Fin r) F) :
    IsCausalPacketEncoder (diagonalEmbed (systematicScalarEncoder (Nat.le_add_right k r)
      (finrank_checkedBy_systematicParityCheckLeft P).ge
      (isSubsetRecoverableFromCompl_checkedBy_systematicParityCheckLeft_parity P))) :=
  isCausalPacketEncoder_diagonalEmbed (systematicScalarEncoder_apply_castLE _ _ _)

/-- Systematicity of the diagonal-embedded systematic encoder attached to
`systematicParityCheckLeft P`. -/
theorem isSystematicPacketEncoder_diagonalEmbed_systematicParityCheckLeft {F : Type*} [Field F]
    {k r : ℕ} (P : Matrix (Fin k) (Fin r) F) :
    IsSystematicPacketEncoder (Nat.le_add_right k r)
      (diagonalEmbed (systematicScalarEncoder (Nat.le_add_right k r)
        (finrank_checkedBy_systematicParityCheckLeft P).ge
        (isSubsetRecoverableFromCompl_checkedBy_systematicParityCheckLeft_parity P))) :=
  isSystematicPacketEncoder_diagonalEmbed (systematicScalarEncoder_apply_castLE _ _ _)

/-- **Diagonal Embedding of a Delay-`(w - 1)` `(z, b)`-Burst Systematic Code**: if `0 < w` and
every systematic coordinate `i < k` of `(systematicParityCheckLeft P).checkedBy` is recoverable
within delay `w - 1` against every `(z, b)` block multi-burst `E : Set (Fin (k + r))`, then
`diagonalEmbed (systematicScalarEncoder ...)` is an `F`-linear, causal, systematic
`(z, b, w, w - 1)` MBSW streaming code. -/
theorem isMBSWStreamingCode_diagonalEmbed_of_delayDecodable {F : Type*} [Field F]
    {k r z b w : ℕ} (hw : 0 < w) (P : Matrix (Fin k) (Fin r) F)
    (hdec : ∀ E : Set (Fin (k + r)), IsBlockMultiBurst z b (k + r) E →
      ∀ i : Fin (k + r), i.val < k →
        IsCoordDelayRecoverable (systematicParityCheckLeft P).checkedBy (w - 1) i E) :
    IsMBSWStreamingCode z b w (w - 1)
      (diagonalEmbed (systematicScalarEncoder (Nat.le_add_right k r)
        (finrank_checkedBy_systematicParityCheckLeft P).ge
        (isSubsetRecoverableFromCompl_checkedBy_systematicParityCheckLeft_parity P))) :=
  isMBSWStreamingCode_diagonalEmbed hw hdec (systematicScalarEncoder_mem _ _ _)
    (systematicScalarEncoder_apply_castLE _ _ _)

/-- Existential bundle producing an `F`-linear, causal, systematic `(z, b, w, w - 1)` MBSW
streaming code from a delay-`(w - 1)` `(z, b)`-burst decodable systematic parity-check matrix
`systematicParityCheckLeft P`. -/
theorem exists_mbswStreamingCode_of_delayDecodable {F : Type*} [Field F]
    {k r z b w : ℕ} (hw : 0 < w) (P : Matrix (Fin k) (Fin r) F)
    (hdec : ∀ E : Set (Fin (k + r)), IsBlockMultiBurst z b (k + r) E →
      ∀ i : Fin (k + r), i.val < k →
        IsCoordDelayRecoverable (systematicParityCheckLeft P).checkedBy (w - 1) i E) :
    ∃ enc : (ℕ → Fin k → F) →ₗ[F] (ℕ → Fin (k + r) → F),
      IsCausalPacketEncoder enc ∧
      IsSystematicPacketEncoder (Nat.le_add_right k r) enc ∧
      IsMBSWStreamingCode z b w (w - 1) enc :=
  ⟨_, isCausalPacketEncoder_diagonalEmbed_systematicParityCheckLeft P,
    isSystematicPacketEncoder_diagonalEmbed_systematicParityCheckLeft P,
    isMBSWStreamingCode_diagonalEmbed_of_delayDecodable hw P hdec⟩

end DiagonalEmbeddingSufficiency

section NonVacuityWitness

/-- Separation witness between `z = 2` and `z = 1` MBSW channels: `{0, 1}` is a `(2, 1, 3)` MBSW
channel pattern but not a `(1, 1, 3)` MBSW channel pattern. -/
theorem isMBSWChannelPattern_two_one_three_pair_and_not_one :
    IsMBSWChannelPattern 2 1 3 {0, 1} ∧ ¬ IsMBSWChannelPattern 1 1 3 {0, 1} := by
  refine ⟨?_, fun h ↦ ?_⟩
  · have h0 := isMultiBurstPattern_singleton le_rfl le_rfl 0
    have h1 := isMultiBurstPattern_singleton le_rfl le_rfl 1
    exact (Set.singleton_union : ({0} : Set ℕ) ∪ {1} = {0, 1}) ▸
      (h0.union h1).isMBSWChannelPattern 3
  · obtain ⟨m, hm, s, hs⟩ := h 0
    obtain ⟨i0, hi01, hi02⟩ := Set.mem_iUnion.mp (hs (by simp : 0 ∈ ({0, 1} : Set ℕ) ∩ Set.Ico 0 3))
    obtain ⟨i1, hi11, hi12⟩ := Set.mem_iUnion.mp (hs (by simp : 1 ∈ ({0, 1} : Set ℕ) ∩ Set.Ico 0 3))
    have hm1 : m = 1 := by have := i0.isLt; omega
    subst hm1; rw [Fin.eq_zero i0] at hi01 hi02; rw [Fin.eq_zero i1] at hi11 hi12; omega

/-- Non-vacuity witness for multi-burst diagonal embedding: over any field `F`, the `[3, 1]`
repetition parity matrix `![![1, 1]]` yields a causal, systematic, `F`-linear `(2, 1, 3, 2)` MBSW
streaming code. -/
private theorem exists_mbswStreamingCode_two_one_three_witness (F : Type*) [Field F] :
    ∃ enc : (ℕ → Fin 1 → F) →ₗ[F] (ℕ → Fin 3 → F),
      IsCausalPacketEncoder enc ∧
      IsSystematicPacketEncoder (by decide : 1 ≤ 3) enc ∧
      IsMBSWStreamingCode 2 1 3 2 enc := by
  let P : Matrix (Fin 1) (Fin 2) F := Matrix.of ![![1, 1]]
  have hdec : ∀ E : Set (Fin 3), IsBlockMultiBurst 2 1 3 E →
      ∀ i : Fin 3, i.val < 1 →
        IsCoordDelayRecoverable (systematicParityCheckLeft P).checkedBy (3 - 1) i E := by
    intro E ⟨m, hm, s, hs⟩ i hi
    obtain rfl : i = 0 := Fin.ext (by omega)
    rw [isCoordDelayRecoverable_iff_ker]
    intro c hc hobs
    have hnot_all : ¬ ((0 : Fin 3) ∈ E ∧ (1 : Fin 3) ∈ E ∧ (2 : Fin 3) ∈ E) := by
      rintro ⟨h0, h1, h2⟩
      obtain ⟨j0, hj01, hj02⟩ := Set.mem_iUnion.mp (hs ⟨0, h0, rfl⟩)
      obtain ⟨j1, hj11, hj12⟩ := Set.mem_iUnion.mp (hs ⟨1, h1, rfl⟩)
      obtain ⟨j2, hj21, hj22⟩ := Set.mem_iUnion.mp (hs ⟨2, h2, rfl⟩)
      have hne_idx : ∀ {x y : ℕ} {jx jy : Fin m},
          x ∈ Set.Ico (s jx) (s jx + 1) → y ∈ Set.Ico (s jy) (s jy + 1) →
          x ≠ y → jx.val ≠ jy.val := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ hxy h ↦ by
        have : _ = _ := Fin.ext h; rw [this] at hx1 hx2; omega
      have := hne_idx ⟨hj01, hj02⟩ ⟨hj11, hj12⟩ (by omega)
      have := hne_idx ⟨hj01, hj02⟩ ⟨hj21, hj22⟩ (by omega)
      have := hne_idx ⟨hj11, hj12⟩ ⟨hj21, hj22⟩ (by omega)
      have := j0.isLt; have := j1.isLt; have := j2.isLt; omega
    have hmem := (mem_checkedBy_systematicParityCheckLeft_iff P c).mp hc
    have hc1 : c 1 = c 0 := by simpa [P] using hmem 0
    have hc2 : c 2 = c 0 := by simpa [P] using hmem 1
    by_cases h0E : (0 : Fin 3) ∈ E
    · by_cases h1E : (1 : Fin 3) ∈ E
      · rw [← hc2]; exact hobs 2 (by decide) (fun h2 ↦ hnot_all ⟨h0E, h1E, h2⟩)
      · rw [← hc1]; exact hobs 1 (by decide) h1E
    · exact hobs 0 (by decide) h0E
  exact ⟨_, isCausalPacketEncoder_diagonalEmbed_systematicParityCheckLeft P,
    isSystematicPacketEncoder_diagonalEmbed_systematicParityCheckLeft P,
    isMBSWStreamingCode_diagonalEmbed_of_delayDecodable (by decide) P hdec⟩

end NonVacuityWitness

end PaperLib.InformationTheory
