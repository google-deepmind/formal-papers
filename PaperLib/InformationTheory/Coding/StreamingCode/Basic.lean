module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Streaming Codes over Delay-Constrained Sliding-Window Erasure Channels

This module develops the channel-level and packet-stream foundations of streaming codes over the
Badr–Patil–Khisti delay-constrained sliding-window (DCSW) erasure channel:

1. **Sliding-window erasure patterns**: `PaperLib.InformationTheory.IsDCSWWindowPattern` and
   `PaperLib.InformationTheory.IsDCSWChannelPattern` formalize single-window and stream-wide
   `(a, b, τ)` erasure patterns `E : Set ℕ` in which every window `[s, s + τ]` suffers either a
   contiguous burst erasure contained in `[s₀, s₀ + b)` or at most `a` arbitrary erasures, together
   with monotonicity, elementary burst/finite patterns, and left-aligned burst confinement
   `PaperLib.InformationTheory.IsDCSWWindowPattern.burst_subset_Ico_of_mem` when `s ∈ E`.
2. **Packet-stream encoders and delay-`τ` recoverability**:
   `PaperLib.InformationTheory.IsCausalPacketEncoder`,
   `PaperLib.InformationTheory.IsSystematicPacketEncoder`,
   `PaperLib.InformationTheory.IsDelayRecoverable`, and
   `PaperLib.InformationTheory.IsStreamingCode` model causal and systematic packet encoders
   `(ℕ → M) → (ℕ → X)` and delay-`τ` recovery, including the constructive window-decoder
   characterization `PaperLib.InformationTheory.isDelayRecoverable_iff_exists_decoder`, the
   additive/linear kernel criterion `PaperLib.InformationTheory.isDelayRecoverable_linear_iff`,
   prior message and coded-packet recovery
   `PaperLib.InformationTheory.IsDelayRecoverable.enc_eq_of_lt`, and necessity of `b ≤ τ`
   (`PaperLib.InformationTheory.IsStreamingCode.le_delay_of_nontrivial`).
3. **Periodic burst schedule and universal rate upper bound**:
   `PaperLib.InformationTheory.streamingOptRate` defines the optimal streaming rate
   `(τ + 1 - a) / (τ + 1 - a + b)`, `PaperLib.InformationTheory.periodicBurstPattern` constructs
   the periodic burst-erasure schedule,
   `PaperLib.InformationTheory.isDCSWChannelPattern_periodicBurstPattern` proves its `(a, b, τ)`
   admissibility whenever `a ≤ b`, and the Badr–Patil–Khisti rate bound is proved both for
   arbitrary nonlinear codes over finite alphabets
   (`PaperLib.InformationTheory.IsStreamingCode.mul_le_of_finite`,
   `PaperLib.InformationTheory.IsStreamingCode.rate_le_streamingOptRate`) and for linear codes over
   arbitrary (possibly infinite) fields
   (`PaperLib.InformationTheory.IsStreamingCode.mul_le_of_linear`,
   `PaperLib.InformationTheory.IsStreamingCode.linear_rate_le_streamingOptRate`), culminating in
   `PaperLib.InformationTheory.IsRateOptimalStreamingCode`.
4. **Non-vacuity and sharpness witnesses**: for `(a, b, τ) = (1, 1, 1)`, the repetition-delay
   encoder `PaperLib.InformationTheory.repetitionDelayEncoder` (and its linear bundling
   `PaperLib.InformationTheory.repetitionDelayLinearEncoder`) is causal, systematic, and
   rate-optimal of rate `1 / 2`, whereas the uncoded identity encoder over any nontrivial alphabet
   `A` fails to be a `(1, 1, 1)` streaming code
   (`PaperLib.InformationTheory.not_isStreamingCode_one_one_one_id`, with `Bool` specialization
   `PaperLib.InformationTheory.not_isStreamingCode_one_one_one_id_bool`).

## Main declarations

* `PaperLib.InformationTheory.IsDCSWWindowPattern`,
  `PaperLib.InformationTheory.IsDCSWChannelPattern`,
  `PaperLib.InformationTheory.IsDCSWWindowPattern.burst_subset_Ico_of_mem`,
  `PaperLib.InformationTheory.IsDCSWChannelPattern.burst_subset_Ico_of_mem`.
* `PaperLib.InformationTheory.IsCausalPacketEncoder`,
  `PaperLib.InformationTheory.IsSystematicPacketEncoder`,
  `PaperLib.InformationTheory.IsDelayRecoverable`,
  `PaperLib.InformationTheory.isDelayRecoverable_iff_exists_decoder`,
  `PaperLib.InformationTheory.isDelayRecoverable_linear_iff`,
  `PaperLib.InformationTheory.IsDelayRecoverable.enc_eq_of_lt`,
  `PaperLib.InformationTheory.IsStreamingCode`.
* `PaperLib.InformationTheory.streamingOptRate`,
  `PaperLib.InformationTheory.periodicBurstPattern`,
  `PaperLib.InformationTheory.isDCSWChannelPattern_periodicBurstPattern`,
  `PaperLib.InformationTheory.IsStreamingCode.mul_le_of_finite`,
  `PaperLib.InformationTheory.IsStreamingCode.rate_le_streamingOptRate`,
  `PaperLib.InformationTheory.IsStreamingCode.mul_le_of_linear`,
  `PaperLib.InformationTheory.IsStreamingCode.linear_rate_le_streamingOptRate`,
  `PaperLib.InformationTheory.IsRateOptimalStreamingCode`,
  `PaperLib.InformationTheory.isRateOptimalStreamingCode_of_streamingCode`.
* `PaperLib.InformationTheory.repetitionDelayEncoder`,
  `PaperLib.InformationTheory.repetitionDelayLinearEncoder`,
  `PaperLib.InformationTheory.isRateOptimalStreamingCode_repetitionDelayEncoder`,
  `PaperLib.InformationTheory.isRateOptimalStreamingCode_repetitionDelayLinearEncoder`,
  `PaperLib.InformationTheory.not_isStreamingCode_one_one_one_id`,
  `PaperLib.InformationTheory.not_isStreamingCode_one_one_one_id_bool`.

## References

* Myna Vajha, Vinayak Ramkumar, M. Nikhil Krishnan, P. Vijay Kumar, *Explicit Rate-Optimal
  Streaming Codes with Smaller Field Size*, arXiv:2105.04432 (2021) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.InformationTheory

/-! ### Delay-constrained sliding-window erasure patterns -/

section DCSWPattern

/-- Single-window `(a, b, τ)` erasure condition at start time `s : ℕ`: within `[s, s + τ]`, the
erased set `E` either lies in a contiguous burst `[s₀, s₀ + b)` of length at most `b` or has
cardinality at most `a`. -/
@[expose]
def IsDCSWWindowPattern (a b τ s : ℕ) (E : Set ℕ) : Prop :=
  (∃ s₀ : ℕ, E ∩ Set.Icc s (s + τ) ⊆ Set.Ico s₀ (s₀ + b)) ∨ (E ∩ Set.Icc s (s + τ)).ncard ≤ a

/-- Explicit unfolding equation for `IsDCSWWindowPattern`. -/
theorem isDCSWWindowPattern_def (a b τ s : ℕ) (E : Set ℕ) :
    IsDCSWWindowPattern a b τ s E =
      ((∃ s₀ : ℕ, E ∩ Set.Icc s (s + τ) ⊆ Set.Ico s₀ (s₀ + b)) ∨
        (E ∩ Set.Icc s (s + τ)).ncard ≤ a) :=
  rfl

/-- The empty erasure set satisfies `IsDCSWWindowPattern a b τ s` at every window start `s`. -/
@[simp]
theorem isDCSWWindowPattern_empty (a b τ s : ℕ) : IsDCSWWindowPattern a b τ s ∅ :=
  Or.inr (by simp)

/-- Monotonicity of `IsDCSWWindowPattern` in the random-erasure budget `a`. -/
theorem IsDCSWWindowPattern.mono_a {a₁ a₂ b τ s : ℕ} {E : Set ℕ}
    (h : IsDCSWWindowPattern a₁ b τ s E) (ha : a₁ ≤ a₂) :
    IsDCSWWindowPattern a₂ b τ s E :=
  h.imp id fun hc ↦ hc.trans ha

/-- Monotonicity of `IsDCSWWindowPattern` in the burst-length budget `b`. -/
theorem IsDCSWWindowPattern.mono_b {a b₁ b₂ τ s : ℕ} {E : Set ℕ}
    (h : IsDCSWWindowPattern a b₁ τ s E) (hb : b₁ ≤ b₂) :
    IsDCSWWindowPattern a b₂ τ s E :=
  h.imp (fun ⟨s₀, hs₀⟩ ↦ ⟨s₀, hs₀.trans (Set.Ico_subset_Ico_right (Nat.add_le_add_left hb s₀))⟩) id

/-- Antitonicity of `IsDCSWWindowPattern` in the window parameter `τ`. -/
theorem IsDCSWWindowPattern.anti_τ {a b τ₁ τ₂ s : ℕ} {E : Set ℕ}
    (h : IsDCSWWindowPattern a b τ₂ s E) (hτ : τ₁ ≤ τ₂) :
    IsDCSWWindowPattern a b τ₁ s E := by
  have hsub : E ∩ Set.Icc s (s + τ₁) ⊆ E ∩ Set.Icc s (s + τ₂) :=
    Set.inter_subset_inter_right E (Set.Icc_subset_Icc_right (Nat.add_le_add_left hτ s))
  exact h.imp (fun ⟨s₀, hs₀⟩ ↦ ⟨s₀, hsub.trans hs₀⟩) fun hc ↦
    (Set.ncard_le_ncard hsub ((Set.finite_Icc s (s + τ₂)).subset Set.inter_subset_right)).trans hc

/-- Hereditary closure of `IsDCSWWindowPattern` under subsets of the erasure pattern. -/
theorem IsDCSWWindowPattern.subset {a b τ s : ℕ} {E' E : Set ℕ}
    (h : IsDCSWWindowPattern a b τ s E) (hsub : E' ⊆ E) :
    IsDCSWWindowPattern a b τ s E' := by
  have hinter : E' ∩ Set.Icc s (s + τ) ⊆ E ∩ Set.Icc s (s + τ) :=
    Set.inter_subset_inter_left _ hsub
  exact h.imp (fun ⟨s₀, hs₀⟩ ↦ ⟨s₀, hinter.trans hs₀⟩) fun hc ↦
    (Set.ncard_le_ncard hinter ((Set.finite_Icc s (s + τ)).subset Set.inter_subset_right)).trans hc

/-- Left-aligned burst confinement at an erased window start: if `s ∈ E` and `E` satisfies the
`(a, b, τ)` window condition at `s`, then either `E ∩ [s, s + τ] ⊆ [s, s + b)` or at most `a`
erasures occur in `[s, s + τ]`. -/
theorem IsDCSWWindowPattern.burst_subset_Ico_of_mem {a b τ s : ℕ} {E : Set ℕ}
    (h : IsDCSWWindowPattern a b τ s E) (hs : s ∈ E) :
    (E ∩ Set.Icc s (s + τ) ⊆ Set.Ico s (s + b)) ∨ (E ∩ Set.Icc s (s + τ)).ncard ≤ a := by
  rcases h with ⟨s₀, hs₀⟩ | hcard
  · left
    rcases hs₀ ⟨hs, Set.left_mem_Icc.mpr (Nat.le_add_right s τ)⟩ with ⟨hs₁, _⟩
    intro x hx
    rcases hs₀ hx with ⟨_, hx₂⟩
    exact ⟨hx.2.1, by omega⟩
  · exact Or.inr hcard

/-- Stream-wide `(a, b, τ)` delay-constrained sliding-window (DCSW) channel pattern: every sliding
window `[s, s + τ]` (`s : ℕ`) satisfies `IsDCSWWindowPattern a b τ s E`. -/
@[expose]
def IsDCSWChannelPattern (a b τ : ℕ) (E : Set ℕ) : Prop :=
  ∀ s : ℕ, IsDCSWWindowPattern a b τ s E

/-- Explicit unfolding equation for `IsDCSWChannelPattern`. -/
theorem isDCSWChannelPattern_def (a b τ : ℕ) (E : Set ℕ) :
    IsDCSWChannelPattern a b τ E = ∀ s : ℕ, IsDCSWWindowPattern a b τ s E :=
  rfl

/-- The empty erasure set is an `(a, b, τ)` DCSW channel pattern for all `a, b, τ`. -/
@[simp]
theorem isDCSWChannelPattern_empty (a b τ : ℕ) : IsDCSWChannelPattern a b τ ∅ :=
  fun s ↦ isDCSWWindowPattern_empty a b τ s

/-- Every single burst interval `[s₀, s₀ + b)` is an `(a, b, τ)` DCSW channel pattern. -/
@[simp]
theorem isDCSWChannelPattern_Ico (a b τ s₀ : ℕ) :
    IsDCSWChannelPattern a b τ (Set.Ico s₀ (s₀ + b)) :=
  fun _ ↦ Or.inl ⟨s₀, Set.inter_subset_left⟩

/-- Monotonicity of `IsDCSWChannelPattern` in `a`. -/
theorem IsDCSWChannelPattern.mono_a {a₁ a₂ b τ : ℕ} {E : Set ℕ}
    (h : IsDCSWChannelPattern a₁ b τ E) (ha : a₁ ≤ a₂) :
    IsDCSWChannelPattern a₂ b τ E :=
  fun s ↦ (h s).mono_a ha

/-- Monotonicity of `IsDCSWChannelPattern` in `b`. -/
theorem IsDCSWChannelPattern.mono_b {a b₁ b₂ τ : ℕ} {E : Set ℕ}
    (h : IsDCSWChannelPattern a b₁ τ E) (hb : b₁ ≤ b₂) :
    IsDCSWChannelPattern a b₂ τ E :=
  fun s ↦ (h s).mono_b hb

/-- Antitonicity of `IsDCSWChannelPattern` in `τ`. -/
theorem IsDCSWChannelPattern.anti_τ {a b τ₁ τ₂ : ℕ} {E : Set ℕ}
    (h : IsDCSWChannelPattern a b τ₂ E) (hτ : τ₁ ≤ τ₂) :
    IsDCSWChannelPattern a b τ₁ E :=
  fun s ↦ (h s).anti_τ hτ

/-- Hereditary closure of `IsDCSWChannelPattern` under subsets. -/
theorem IsDCSWChannelPattern.subset {a b τ : ℕ} {E' E : Set ℕ}
    (h : IsDCSWChannelPattern a b τ E) (hsub : E' ⊆ E) :
    IsDCSWChannelPattern a b τ E' :=
  fun s ↦ (h s).subset hsub

/-- Any single-packet erasure `{s₀}` is an `(a, b, τ)` DCSW channel pattern when `0 < b`. -/
theorem isDCSWChannelPattern_singleton (a : ℕ) {b : ℕ} (hb : 0 < b) (τ s₀ : ℕ) :
    IsDCSWChannelPattern a b τ {s₀} :=
  (isDCSWChannelPattern_Ico a b τ s₀).subset (Set.singleton_subset_iff.mpr ⟨le_rfl, by omega⟩)

/-- Every finite erasure set of cardinality at most `a` is an `(a, b, τ)` DCSW channel pattern. -/
theorem isDCSWChannelPattern_of_ncard_le {a : ℕ} (b τ : ℕ) {E : Set ℕ}
    (hfin : E.Finite) (hcard : E.ncard ≤ a) :
    IsDCSWChannelPattern a b τ E :=
  fun _ ↦ Or.inr ((Set.ncard_le_ncard Set.inter_subset_left hfin).trans hcard)

/-- Left-aligned burst confinement at an erased time `s ∈ E` for a stream-wide `(a, b, τ)` DCSW
channel pattern. -/
theorem IsDCSWChannelPattern.burst_subset_Ico_of_mem {a b τ s : ℕ} {E : Set ℕ}
    (h : IsDCSWChannelPattern a b τ E) (hs : s ∈ E) :
    (E ∩ Set.Icc s (s + τ) ⊆ Set.Ico s (s + b)) ∨ (E ∩ Set.Icc s (s + τ)).ncard ≤ a :=
  (h s).burst_subset_Ico_of_mem hs

end DCSWPattern

/-! ### Packet-stream encoders, delay-`τ` recoverability, and streaming codes -/

section Encoders

/-- A packet-stream encoder `enc : (ℕ → M) → (ℕ → X)` is causal if the coded packet at time `t`
depends only on message packets at times `s ≤ t`. -/
@[expose]
def IsCausalPacketEncoder {M X : Type*} (enc : (ℕ → M) → (ℕ → X)) : Prop :=
  ∀ (t : ℕ) (u₁ u₂ : ℕ → M), (∀ s ≤ t, u₁ s = u₂ s) → enc u₁ t = enc u₂ t

/-- Explicit unfolding equation for `IsCausalPacketEncoder`. -/
theorem isCausalPacketEncoder_def {M X : Type*} (enc : (ℕ → M) → (ℕ → X)) :
    IsCausalPacketEncoder enc =
      ∀ (t : ℕ) (u₁ u₂ : ℕ → M), (∀ s ≤ t, u₁ s = u₂ s) → enc u₁ t = enc u₂ t :=
  rfl

@[simp]
theorem isCausalPacketEncoder_id (M : Type*) :
    IsCausalPacketEncoder (id : (ℕ → M) → (ℕ → M)) :=
  fun t _ _ h ↦ h t le_rfl

/-- Prefix preservation of a causal packet encoder on `[0, t]`. -/
theorem IsCausalPacketEncoder.eq_of_eq_le {M X : Type*} {enc : (ℕ → M) → (ℕ → X)}
    (hc : IsCausalPacketEncoder enc) {t : ℕ} {u₁ u₂ : ℕ → M} (hu : ∀ s ≤ t, u₁ s = u₂ s) :
    ∀ s ≤ t, enc u₁ s = enc u₂ s :=
  fun s hst ↦ hc s u₁ u₂ fun r hrs ↦ hu r (hrs.trans hst)

/-- Strict-prefix preservation of a causal packet encoder on `[0, T)`. -/
theorem IsCausalPacketEncoder.apply_eq_of_lt {M X : Type*} {enc : (ℕ → M) → (ℕ → X)}
    (hc : IsCausalPacketEncoder enc) {T : ℕ} {u₁ u₂ : ℕ → M} (hu : ∀ s < T, u₁ s = u₂ s)
    {t : ℕ} (ht : t < T) :
    enc u₁ t = enc u₂ t :=
  hc t u₁ u₂ fun s hst ↦ hu s (Nat.lt_of_le_of_lt hst ht)

/-- A packet-expansion encoder `enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)` with `k ≤ n` is
systematic if the first `k` coordinates of `enc u t` coincide with `u t`. -/
@[expose]
def IsSystematicPacketEncoder {A : Type*} {k n : ℕ} (hkn : k ≤ n)
    (enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)) : Prop :=
  ∀ (t : ℕ) (u : ℕ → Fin k → A) (i : Fin k), enc u t (Fin.castLE hkn i) = u t i

/-- Explicit unfolding equation for `IsSystematicPacketEncoder`. -/
theorem isSystematicPacketEncoder_def {A : Type*} {k n : ℕ} (hkn : k ≤ n)
    (enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)) :
    IsSystematicPacketEncoder hkn enc =
      ∀ (t : ℕ) (u : ℕ → Fin k → A) (i : Fin k), enc u t (Fin.castLE hkn i) = u t i :=
  rfl

@[simp]
theorem isSystematicPacketEncoder_id (A : Type*) (k : ℕ) :
    IsSystematicPacketEncoder (le_refl k) (id : (ℕ → Fin k → A) → (ℕ → Fin k → A)) :=
  fun _ _ _ ↦ rfl

/-- For a systematic packet encoder, equality of coded packets at time `t` implies equality of
message packets at time `t`. -/
theorem IsSystematicPacketEncoder.msg_eq_of_enc_eq {A : Type*} {k n : ℕ} {hkn : k ≤ n}
    {enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)} (hsys : IsSystematicPacketEncoder hkn enc)
    {t : ℕ} {u₁ u₂ : ℕ → Fin k → A} (h : enc u₁ t = enc u₂ t) :
    u₁ t = u₂ t := by
  ext i
  rw [← hsys t u₁ i, ← hsys t u₂ i, h]

/-- Delay-`τ` recoverability against an erasure set `E : Set ℕ`: each message packet `u t` is
uniquely determined by the non-erased coded packets `{enc u s | s ≤ t + τ ∧ s ∉ E}`. -/
@[expose]
def IsDelayRecoverable {M X : Type*} (τ : ℕ) (E : Set ℕ) (enc : (ℕ → M) → (ℕ → X)) : Prop :=
  ∀ (t : ℕ) (u₁ u₂ : ℕ → M), (∀ s ≤ t + τ, s ∉ E → enc u₁ s = enc u₂ s) → u₁ t = u₂ t

/-- Explicit unfolding equation for `IsDelayRecoverable`. -/
theorem isDelayRecoverable_def {M X : Type*} (τ : ℕ) (E : Set ℕ) (enc : (ℕ → M) → (ℕ → X)) :
    IsDelayRecoverable τ E enc =
      ∀ (t : ℕ) (u₁ u₂ : ℕ → M), (∀ s ≤ t + τ, s ∉ E → enc u₁ s = enc u₂ s) → u₁ t = u₂ t :=
  rfl

@[simp]
theorem isDelayRecoverable_empty_id (M : Type*) (τ : ℕ) :
    IsDelayRecoverable τ ∅ (id : (ℕ → M) → (ℕ → M)) :=
  fun t _ _ h ↦ h t (Nat.le_add_right t τ) (Set.notMem_empty t)

/-- Monotonicity of `IsDelayRecoverable` in the decoding delay `τ`. -/
theorem IsDelayRecoverable.mono_τ {M X : Type*} {τ₁ τ₂ : ℕ} {E : Set ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsDelayRecoverable τ₁ E enc) (hτ : τ₁ ≤ τ₂) :
    IsDelayRecoverable τ₂ E enc :=
  fun t u₁ u₂ hobs ↦ h t u₁ u₂ fun s hs hsE ↦ hobs s (hs.trans (Nat.add_le_add_left hτ t)) hsE

/-- Antitonicity of `IsDelayRecoverable` with respect to smaller erasure sets. -/
theorem IsDelayRecoverable.anti_erasure {M X : Type*} {τ : ℕ} {E' E : Set ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsDelayRecoverable τ E enc) (hsub : E' ⊆ E) :
    IsDelayRecoverable τ E' enc :=
  fun t u₁ u₂ hobs ↦ h t u₁ u₂ fun s hs hsE ↦ hobs s hs fun hsE' ↦ hsE (hsub hsE')

/-- Constructive window-decoder characterization of `IsDelayRecoverable` for nonempty message
alphabets. -/
theorem isDelayRecoverable_iff_exists_decoder {M X : Type*} [Nonempty M] (τ : ℕ) (E : Set ℕ)
    (enc : (ℕ → M) → (ℕ → X)) :
    IsDelayRecoverable τ E enc ↔
      ∃ dec : ∀ t : ℕ, ({s : ℕ // s ≤ t + τ ∧ s ∉ E} → X) → M,
        ∀ (t : ℕ) (u : ℕ → M), dec t (fun s ↦ enc u s.val) = u t := by
  classical
  constructor
  · intro hrec
    obtain ⟨m₀⟩ := ‹Nonempty M›
    refine ⟨fun t y ↦
      if h : ∃ u : ℕ → M, (fun s : {s : ℕ // s ≤ t + τ ∧ s ∉ E} ↦ enc u s.val) = y then
        (Classical.choose h) t
      else m₀, fun t u ↦ ?_⟩
    dsimp only
    split_ifs with hex
    · have hspec := Classical.choose_spec hex
      exact hrec t (Classical.choose hex) u fun s hs hsE ↦
        congr_fun hspec ⟨s, hs, hsE⟩
    · exact absurd ⟨u, rfl⟩ hex
  · rintro ⟨dec, hdec⟩ t u₁ u₂ hobs
    have heq : (fun s : {s : ℕ // s ≤ t + τ ∧ s ∉ E} ↦ enc u₁ s.val) = fun s ↦ enc u₂ s.val :=
      funext fun s ↦ hobs s.val s.property.1 s.property.2
    rw [← hdec t u₁, heq, hdec t u₂]

/-- Linear kernel criterion for delay-`τ` recoverability of an `R`-linear packet encoder over a
ring `R`. -/
theorem isDelayRecoverable_linear_iff {R M X : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup X] [Module R X]
    (τ : ℕ) (E : Set ℕ) (enc : (ℕ → M) →ₗ[R] (ℕ → X)) :
    IsDelayRecoverable τ E enc ↔
      ∀ (t : ℕ) (u : ℕ → M), (∀ s ≤ t + τ, s ∉ E → enc u s = 0) → u t = 0 := by
  constructor
  · intro hrec t u hu
    simpa using hrec t u 0 fun s hs hsE ↦ by simp [hu s hs hsE]
  · intro hker t u₁ u₂ hobs
    refine sub_eq_zero.mp (hker t (u₁ - u₂) fun s hs hsE ↦ ?_)
    simp [map_sub, hobs s hs hsE]

/-- Prior message and coded-packet recovery: for a causal, delay-`τ` recoverable encoder, if two
streams have identical non-erased coded packets on `[0, T + τ]`, then both their message packets
and their coded packets agree at every time `t ≤ T`. -/
theorem IsDelayRecoverable.enc_eq_of_lt {M X : Type*} {τ : ℕ} {E : Set ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (hrec : IsDelayRecoverable τ E enc)
    (hc : IsCausalPacketEncoder enc) {T : ℕ} {u₁ u₂ : ℕ → M}
    (hobs : ∀ s ≤ T + τ, s ∉ E → enc u₁ s = enc u₂ s) {t : ℕ} (ht : t ≤ T) :
    u₁ t = u₂ t ∧ enc u₁ t = enc u₂ t := by
  have hu : ∀ s ≤ t, u₁ s = u₂ s := fun s hst ↦
    hrec s u₁ u₂ fun r hr hrE ↦ hobs r (by omega) hrE
  exact ⟨hu t le_rfl, hc t u₁ u₂ hu⟩

/-- An `(a, b, τ)` streaming code is a causal packet-stream encoder that is delay-`τ` recoverable
against every `(a, b, τ)` DCSW channel pattern. -/
@[expose]
def IsStreamingCode {M X : Type*} (a b τ : ℕ) (enc : (ℕ → M) → (ℕ → X)) : Prop :=
  IsCausalPacketEncoder enc ∧ ∀ E : Set ℕ, IsDCSWChannelPattern a b τ E → IsDelayRecoverable τ E enc

/-- Explicit unfolding equation for `IsStreamingCode`. -/
theorem isStreamingCode_def {M X : Type*} (a b τ : ℕ) (enc : (ℕ → M) → (ℕ → X)) :
    IsStreamingCode a b τ enc =
      (IsCausalPacketEncoder enc ∧
        ∀ E : Set ℕ, IsDCSWChannelPattern a b τ E → IsDelayRecoverable τ E enc) :=
  rfl

/-- Causal-encoder projection of `IsStreamingCode`. -/
theorem IsStreamingCode.causal {M X : Type*} {a b τ : ℕ} {enc : (ℕ → M) → (ℕ → X)}
    (h : IsStreamingCode a b τ enc) : IsCausalPacketEncoder enc :=
  h.1

/-- Delay-`τ` recoverability projection of `IsStreamingCode` on an admissible pattern. -/
theorem IsStreamingCode.delayRecoverable {M X : Type*} {a b τ : ℕ} {enc : (ℕ → M) → (ℕ → X)}
    (h : IsStreamingCode a b τ enc) {E : Set ℕ} (hE : IsDCSWChannelPattern a b τ E) :
    IsDelayRecoverable τ E enc :=
  h.2 E hE

/-- Antitonicity of `IsStreamingCode` in the random-erasure parameter `a`. -/
theorem IsStreamingCode.anti_a {M X : Type*} {a₁ a₂ b τ : ℕ} {enc : (ℕ → M) → (ℕ → X)}
    (h : IsStreamingCode a₂ b τ enc) (ha : a₁ ≤ a₂) :
    IsStreamingCode a₁ b τ enc :=
  ⟨h.1, fun E hE ↦ h.2 E (hE.mono_a ha)⟩

/-- Antitonicity of `IsStreamingCode` in the burst-length parameter `b`. -/
theorem IsStreamingCode.anti_b {M X : Type*} {a b₁ b₂ τ : ℕ} {enc : (ℕ → M) → (ℕ → X)}
    (h : IsStreamingCode a b₂ τ enc) (hb : b₁ ≤ b₂) :
    IsStreamingCode a b₁ τ enc :=
  ⟨h.1, fun E hE ↦ h.2 E (hE.mono_b hb)⟩

/-- Over any nontrivial message-packet alphabet, existence of an `(a, b, τ)` streaming code forces
`b ≤ τ`, because otherwise `[0, b)` erases the entire decoding window `[0, τ]`. -/
theorem IsStreamingCode.le_delay_of_nontrivial {M X : Type*} [Nontrivial M] {a b τ : ℕ}
    {enc : (ℕ → M) → (ℕ → X)} (h : IsStreamingCode a b τ enc) :
    b ≤ τ := by
  by_contra hlt
  obtain ⟨m₁, m₂, hne⟩ := exists_pair_ne M
  have hrec := h.delayRecoverable (isDCSWChannelPattern_Ico a b τ 0)
  have heq : (fun _ : ℕ ↦ m₁) 0 = (fun _ : ℕ ↦ m₂) 0 :=
    hrec 0 (fun _ ↦ m₁) (fun _ ↦ m₂) fun s hs hsE ↦ (hsE ⟨Nat.zero_le s, by omega⟩).elim
  exact hne heq

end Encoders

/-! ### Periodic burst pattern and Badr–Patil–Khisti universal rate upper bound -/

section RateBound

/-- Optimal rate `(τ + 1 - a) / (τ + 1 - a + b)` (in `ℚ`, with `ℕ` truncated subtraction on
`τ + 1 - a`) of an `(a, b, τ)` streaming code. -/
@[expose]
def streamingOptRate (a b τ : ℕ) : ℚ :=
  ((τ + 1 - a : ℕ) : ℚ) / ((τ + 1 - a + b : ℕ) : ℚ)

/-- Explicit unfolding equation for `streamingOptRate`. -/
theorem streamingOptRate_def (a b τ : ℕ) :
    streamingOptRate a b τ = ((τ + 1 - a : ℕ) : ℚ) / ((τ + 1 - a + b : ℕ) : ℚ) :=
  rfl

/-- Nonnegativity of `streamingOptRate`. -/
theorem streamingOptRate_nonneg (a b τ : ℕ) : 0 ≤ streamingOptRate a b τ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound `streamingOptRate a b τ ≤ 1` for all `a b τ : ℕ`. -/
theorem streamingOptRate_le_one (a b τ : ℕ) : streamingOptRate a b τ ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_right (τ + 1 - a) b) (Nat.cast_nonneg _)

/-- Strict positivity `0 < streamingOptRate a b τ` whenever `a ≤ τ`. -/
theorem streamingOptRate_pos {a b τ : ℕ} (haτ : a ≤ τ) : 0 < streamingOptRate a b τ := by
  rw [streamingOptRate_def]
  exact div_pos (by exact_mod_cast (show 0 < τ + 1 - a by omega))
    (by exact_mod_cast (show 0 < τ + 1 - a + b by omega))

/-- Strict upper bound `streamingOptRate a b τ < 1` whenever `0 < b`. -/
theorem streamingOptRate_lt_one {a b τ : ℕ} (hb : 0 < b) : streamingOptRate a b τ < 1 := by
  rw [streamingOptRate_def, div_lt_one (by exact_mod_cast (show 0 < τ + 1 - a + b by omega))]
  exact_mod_cast (show τ + 1 - a < τ + 1 - a + b by omega)

@[simp]
theorem streamingOptRate_zero_b {a τ : ℕ} (haτ : a ≤ τ) : streamingOptRate a 0 τ = 1 := by
  rw [streamingOptRate_def, add_zero, div_self]
  exact_mod_cast (show τ + 1 - a ≠ 0 by omega)

@[simp]
theorem streamingOptRate_of_lt {a b τ : ℕ} (h : τ < a) : streamingOptRate a b τ = 0 := by
  rw [streamingOptRate_def, Nat.sub_eq_zero_of_le (by omega : τ + 1 ≤ a), Nat.cast_zero, zero_div]

/-- Periodic burst-erasure pattern of burst length `b` and error-free guard gap `g` (period
`g + b`), erasing all time indices `t` with `t % (g + b) < b`. -/
@[expose]
def periodicBurstPattern (b g : ℕ) : Set ℕ :=
  {t : ℕ | t % (g + b) < b}

/-- Explicit unfolding equation for `periodicBurstPattern`. -/
theorem periodicBurstPattern_def (b g : ℕ) :
    periodicBurstPattern b g = {t : ℕ | t % (g + b) < b} :=
  rfl

/-- Membership criterion for `periodicBurstPattern b g`: `t` is erased iff `t % (g + b) < b`. -/
@[simp]
theorem mem_periodicBurstPattern_iff {b g t : ℕ} :
    t ∈ periodicBurstPattern b g ↔ t % (g + b) < b :=
  Iff.rfl

@[simp]
theorem periodicBurstPattern_zero_left (g : ℕ) : periodicBurstPattern 0 g = ∅ := by
  ext t
  simp

/-- Periodicity of membership in `periodicBurstPattern b g` under shifts by `g + b`. -/
theorem add_period_mem_periodicBurstPattern_iff (b g t : ℕ) :
    t + (g + b) ∈ periodicBurstPattern b g ↔ t ∈ periodicBurstPattern b g := by
  simp [Nat.add_mod_right]

/-- Admissibility of the periodic burst-erasure schedule `periodicBurstPattern b (τ + 1 - a)` as
an `(a, b, τ)` DCSW channel pattern whenever `a ≤ b`. -/
theorem isDCSWChannelPattern_periodicBurstPattern {a b τ : ℕ} (hab : a ≤ b) :
    IsDCSWChannelPattern a b τ (periodicBurstPattern b (τ + 1 - a)) := by
  let g := τ + 1 - a
  let P := g + b
  have hτP : τ < P := by
    dsimp only [P, g]
    omega
  have hPpos : 0 < P := by omega
  intro s
  let q₀ := s / P
  let r₀ := s % P
  let B₀ := P * q₀
  have hs_decomp : B₀ + r₀ = s := Nat.div_add_mod s P
  have hr₀ : r₀ < P := Nat.mod_lt s hPpos
  have hB1 : P * (q₀ + 1) = B₀ + P := Nat.mul_succ P q₀
  have hB2 : P * (q₀ + 2) = B₀ + P + P := by rw [Nat.mul_succ, hB1]
  by_cases hbr : b ≤ r₀
  · left
    refine ⟨B₀ + P, fun t ⟨htE, hts, htτ⟩ ↦ ?_⟩
    have ht_mod : t % P < b := htE
    have ht_decomp : P * (t / P) + t % P = t := Nat.div_add_mod t P
    have hqt : t / P = q₀ + 1 := by
      have hdiv_ge : q₀ ≤ t / P := Nat.div_le_div_right hts
      have hdiv_lt : t / P < q₀ + 2 := Nat.div_lt_of_lt_mul (by omega)
      by_contra hne
      have hBeq : P * (t / P) = B₀ := by rw [show t / P = q₀ by omega]
      omega
    have hBeq : P * (t / P) = B₀ + P := by rw [hqt, hB1]
    exact ⟨by omega, by omega⟩
  · push Not at hbr
    by_cases hspan : r₀ + τ < P
    · left
      refine ⟨B₀, fun t ⟨htE, hts, htτ⟩ ↦ ?_⟩
      have ht_mod : t % P < b := htE
      have ht_decomp : P * (t / P) + t % P = t := Nat.div_add_mod t P
      have hqt : t / P = q₀ := by
        have hdiv_ge : q₀ ≤ t / P := Nat.div_le_div_right hts
        have hdiv_lt : t / P < q₀ + 1 := Nat.div_lt_of_lt_mul (by omega)
        omega
      have hBeq : P * (t / P) = B₀ := by rw [hqt]
      exact ⟨by omega, by omega⟩
    · right
      push Not at hspan
      let W : Finset ℕ := Finset.Icc s (s + τ)
      let G : Finset ℕ := Finset.Ico (B₀ + b) (B₀ + P)
      have hGW : G ⊆ W := fun t ht ↦ by
        simp only [G, W, Finset.mem_Ico, Finset.mem_Icc] at ht ⊢
        omega
      have hsub : periodicBurstPattern b g ∩ Set.Icc s (s + τ) ⊆ ((W \ G : Finset ℕ) : Set ℕ) := by
        intro t ⟨htE, htIcc⟩
        rw [Finset.coe_sdiff, Set.mem_sdiff]
        refine ⟨by simpa [W] using htIcc, fun htG ↦ ?_⟩
        simp only [G, Finset.coe_Ico, Set.mem_Ico] at htG
        have ht_mod : t % P < b := htE
        have ht_decomp : P * (t / P) + t % P = t := Nat.div_add_mod t P
        have hqt : t / P = q₀ := by
          have hdiv_ge : q₀ ≤ t / P := (Nat.le_div_iff_mul_le hPpos).mpr <| by
            rw [Nat.mul_comm]
            omega
          have hdiv_lt : t / P < q₀ + 1 := Nat.div_lt_of_lt_mul (by omega)
          omega
        have hBeq : P * (t / P) = B₀ := by rw [hqt]
        omega
      have hncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset hGW] at hncard
      simp only [W, G, Nat.card_Icc, Nat.card_Ico] at hncard
      dsimp only [g, P] at hncard ⊢
      omega

private lemma mul_le_of_forall_horizon {x y : ℕ}
    (h : ∀ M : ℕ, M * x ≤ (M + 1) * y) : x ≤ y := by
  have hM := h (y + 1)
  by_contra hlt
  have h1 : (y + 1) * (y + 1) ≤ (y + 1) * x := Nat.mul_le_mul_left (y + 1) (by omega)
  have h2 : (y + 1 + 1) * y < (y + 1) * (y + 1) := by
    rw [Nat.succ_mul, Nat.mul_succ]
    omega
  omega

private lemma windowEval_injective {A : Type*} {k n a b τ : ℕ} (a₀ : A)
    (hab : a ≤ b) {enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)}
    (hcode : IsStreamingCode a b τ enc) (M : ℕ) :
    Function.Injective (fun (v : Fin (M * (τ + 1 - a + b)) → Fin k → A)
      (p : Fin (M + 1) × Fin (τ + 1 - a)) ↦
      enc (fun t ↦ if h : t < M * (τ + 1 - a + b) then v ⟨t, h⟩ else fun _ ↦ a₀)
        (p.1.val * (τ + 1 - a + b) + b + p.2.val)) := by
  let g := τ + 1 - a
  let P := g + b
  have hτP : τ < P := by
    dsimp only [P, g]
    omega
  have hPpos : 0 < P := by omega
  have hrec := hcode.delayRecoverable (isDCSWChannelPattern_periodicBurstPattern (τ := τ) hab)
  intro v₁ v₂ hEq
  ext t i
  let ext₁ : ℕ → Fin k → A := fun s ↦ if h : s < M * P then v₁ ⟨s, h⟩ else fun _ ↦ a₀
  let ext₂ : ℕ → Fin k → A := fun s ↦ if h : s < M * P then v₂ ⟨s, h⟩ else fun _ ↦ a₀
  have ht_eq : ext₁ t.val = ext₂ t.val := by
    refine hrec t.val ext₁ ext₂ fun s hs hsE ↦ ?_
    have hs_bound : s < P * (M + 1) := by
      have ht_lt : t.val < M * P := t.isLt
      calc
        s ≤ t.val + τ := hs
        _ < M * P + P := by omega
        _ = P * (M + 1) := by ring
    have hm_lt : s / P < M + 1 := Nat.div_lt_of_lt_mul hs_bound
    have hs_not_lt : ¬ s % P < b := hsE
    have hs_mod : s % P < P := Nat.mod_lt s hPpos
    have _hPg : P = g + b := rfl
    have hr_lt : s % P - b < g := by omega
    have hval := congr_fun hEq (⟨s / P, hm_lt⟩, ⟨s % P - b, hr_lt⟩)
    have hslot : (s / P) * P + b + (s % P - b) = s := by
      have hdm : (s / P) * P + s % P = s := by
        simpa [Nat.mul_comm] using Nat.div_add_mod s P
      omega
    dsimp only at hval
    rwa [hslot] at hval
  have ht_lt : t.val < M * P := t.isLt
  simp only [ext₁, ext₂, ht_lt, ↓reduceDIte] at ht_eq
  exact congr_fun ht_eq i

/-- **Badr–Patil–Khisti universal rate upper bound** (cross-multiplied finite-alphabet form): for
any finite alphabet `A` with `|A| ≥ 2` and any `(a, b, τ)` streaming code
`enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)` with `a ≤ b`, one has
`k * (τ + 1 - a + b) ≤ n * (τ + 1 - a)`. -/
theorem IsStreamingCode.mul_le_of_finite {A : Type*} [Finite A] [Nontrivial A]
    {k n a b τ : ℕ} {enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)}
    (hcode : IsStreamingCode a b τ enc) (hab : a ≤ b) :
    k * (τ + 1 - a + b) ≤ n * (τ + 1 - a) := by
  cases nonempty_fintype A
  obtain ⟨a₀, _, _⟩ := exists_pair_ne A
  have hcardA : 1 < Fintype.card A := Fintype.one_lt_card
  refine mul_le_of_forall_horizon fun M ↦ ?_
  have hinj := windowEval_injective a₀ hab hcode M
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_prod, ← pow_mul] at hcard
  have hexp := (Nat.pow_le_pow_iff_right hcardA).mp hcard
  calc
    M * (k * (τ + 1 - a + b)) = k * (M * (τ + 1 - a + b)) := by ring
    _ ≤ n * ((M + 1) * (τ + 1 - a)) := hexp
    _ = (M + 1) * (n * (τ + 1 - a)) := by ring

/-- **Badr–Patil–Khisti universal rate upper bound** (rational rate form for finite alphabets):
for `[Finite A] [Nontrivial A]`, `a ≤ b`, and `0 < n`, any `(a, b, τ)` streaming code satisfies
`(k : ℚ) / (n : ℚ) ≤ streamingOptRate a b τ`. -/
theorem IsStreamingCode.rate_le_streamingOptRate {A : Type*} [Finite A] [Nontrivial A]
    {k n a b τ : ℕ} {enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)}
    (hcode : IsStreamingCode a b τ enc) (hab : a ≤ b) (hn : 0 < n) :
    (k : ℚ) / (n : ℚ) ≤ streamingOptRate a b τ := by
  rw [streamingOptRate_def, div_le_div_iff₀ (by exact_mod_cast hn)
    (by exact_mod_cast (show 0 < τ + 1 - a + b by omega)), mul_comm _ (n : ℚ)]
  exact_mod_cast hcode.mul_le_of_finite hab

/-- **Badr–Patil–Khisti universal rate upper bound** (cross-multiplied linear form over an
arbitrary field): for any field `F` (finite or infinite) and any `F`-linear `(a, b, τ)` streaming
code `enc : (ℕ → Fin k → F) →ₗ[F] (ℕ → Fin n → F)` with `a ≤ b`, one has
`k * (τ + 1 - a + b) ≤ n * (τ + 1 - a)`. -/
theorem IsStreamingCode.mul_le_of_linear {F : Type*} [Field F]
    {k n a b τ : ℕ} {enc : (ℕ → Fin k → F) →ₗ[F] (ℕ → Fin n → F)}
    (hcode : IsStreamingCode a b τ enc) (hab : a ≤ b) :
    k * (τ + 1 - a + b) ≤ n * (τ + 1 - a) := by
  refine mul_le_of_forall_horizon fun M ↦ ?_
  let P := τ + 1 - a + b
  let g := τ + 1 - a
  let φ : (Fin (M * P) → Fin k → F) →ₗ[F] (Fin (M + 1) × Fin g → Fin n → F) :=
    { toFun := fun v p ↦
        enc (fun t ↦ if h : t < M * P then v ⟨t, h⟩ else 0) (p.1.val * P + b + p.2.val)
      map_add' := fun v₁ v₂ ↦ by
        ext p j
        have hadd : (fun t ↦ if h : t < M * P then (v₁ + v₂) ⟨t, h⟩ else (0 : Fin k → F)) =
            (fun t ↦ if h : t < M * P then v₁ ⟨t, h⟩ else 0) +
              (fun t ↦ if h : t < M * P then v₂ ⟨t, h⟩ else 0) := by
          ext t i
          by_cases h : t < M * P <;> simp [h]
        rw [hadd, map_add]
        rfl
      map_smul' := fun c v ↦ by
        ext p j
        have hsmul : (fun t ↦ if h : t < M * P then (c • v) ⟨t, h⟩ else (0 : Fin k → F)) =
            c • (fun t ↦ if h : t < M * P then v ⟨t, h⟩ else 0) := by
          ext t i
          by_cases h : t < M * P <;> simp [h]
        rw [hsmul, map_smul]
        rfl }
  have hinj : Function.Injective φ := windowEval_injective (0 : F) hab hcode M
  have hfinrank : Module.finrank F (Fin (M * P) → Fin k → F) ≤
      Module.finrank F (Fin (M + 1) × Fin g → Fin n → F) :=
    (LinearMap.finrank_range_of_inj hinj).symm.trans_le (Submodule.finrank_le (LinearMap.range φ))
  simp only [Module.finrank_pi_fintype, CommSemiring.finrank_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_prod, smul_eq_mul, mul_one] at hfinrank
  calc
    M * (k * P) = M * P * k := by ring
    _ ≤ (M + 1) * g * n := hfinrank
    _ = (M + 1) * (n * g) := by ring

/-- **Badr–Patil–Khisti universal rate upper bound** (rational rate form over an arbitrary field):
for any field `F`, `a ≤ b`, and `0 < n`, any `F`-linear `(a, b, τ)` streaming code satisfies
`(k : ℚ) / (n : ℚ) ≤ streamingOptRate a b τ`. -/
theorem IsStreamingCode.linear_rate_le_streamingOptRate {F : Type*} [Field F]
    {k n a b τ : ℕ} {enc : (ℕ → Fin k → F) →ₗ[F] (ℕ → Fin n → F)}
    (hcode : IsStreamingCode a b τ enc) (hab : a ≤ b) (hn : 0 < n) :
    (k : ℚ) / (n : ℚ) ≤ streamingOptRate a b τ := by
  rw [streamingOptRate_def, div_le_div_iff₀ (by exact_mod_cast hn)
    (by exact_mod_cast (show 0 < τ + 1 - a + b by omega)), mul_comm _ (n : ℚ)]
  exact_mod_cast hcode.mul_le_of_linear hab

/-- Rate-optimal `(a, b, τ)` streaming code: an `(a, b, τ)` streaming code with `0 < n` achieving
rate `(k : ℚ) / (n : ℚ) = streamingOptRate a b τ`. -/
@[expose]
def IsRateOptimalStreamingCode {A : Type*} {k n : ℕ} (a b τ : ℕ)
    (enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)) : Prop :=
  0 < n ∧ IsStreamingCode a b τ enc ∧ (k : ℚ) / (n : ℚ) = streamingOptRate a b τ

/-- Explicit unfolding equation for `IsRateOptimalStreamingCode`. -/
theorem isRateOptimalStreamingCode_def {A : Type*} {k n : ℕ} (a b τ : ℕ)
    (enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)) :
    IsRateOptimalStreamingCode a b τ enc =
      (0 < n ∧ IsStreamingCode a b τ enc ∧ (k : ℚ) / (n : ℚ) = streamingOptRate a b τ) :=
  rfl

/-- Positive packet-length projection of `IsRateOptimalStreamingCode`. -/
theorem IsRateOptimalStreamingCode.pos_n {A : Type*} {k n a b τ : ℕ}
    {enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)} (h : IsRateOptimalStreamingCode a b τ enc) :
    0 < n :=
  h.1

/-- Underlying `IsStreamingCode` projection of `IsRateOptimalStreamingCode`. -/
theorem IsRateOptimalStreamingCode.streamingCode {A : Type*} {k n a b τ : ℕ}
    {enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)} (h : IsRateOptimalStreamingCode a b τ enc) :
    IsStreamingCode a b τ enc :=
  h.2.1

/-- Rate-equality projection of `IsRateOptimalStreamingCode`. -/
theorem IsRateOptimalStreamingCode.rate_eq {A : Type*} {k n a b τ : ℕ}
    {enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)} (h : IsRateOptimalStreamingCode a b τ enc) :
    (k : ℚ) / (n : ℚ) = streamingOptRate a b τ :=
  h.2.2

/-- Constructor for `IsRateOptimalStreamingCode` from the cross-multiplied integer rate identity
`k * (τ + 1 - a + b) = n * (τ + 1 - a)`. -/
theorem isRateOptimalStreamingCode_of_streamingCode {A : Type*} {k n a b τ : ℕ}
    {enc : (ℕ → Fin k → A) → (ℕ → Fin n → A)} (hn : 0 < n) (hP : 0 < τ + 1 - a + b)
    (hrate : k * (τ + 1 - a + b) = n * (τ + 1 - a)) (hcode : IsStreamingCode a b τ enc) :
    IsRateOptimalStreamingCode a b τ enc := by
  refine ⟨hn, hcode, ?_⟩
  rw [streamingOptRate_def, div_eq_div_iff (by exact_mod_cast hn.ne') (by exact_mod_cast hP.ne'),
    mul_comm _ (n : ℚ)]
  exact_mod_cast hrate

end RateBound

/-! ### Concrete `(1, 1, 1)` non-vacuity and converse witnesses -/

section Witnesses

/-- For `(a, b, τ) = (1, 1, 1)`, the optimal streaming rate `streamingOptRate 1 1 1` is `1 / 2`. -/
@[simp]
theorem streamingOptRate_one_one_one : streamingOptRate 1 1 1 = 1 / 2 := by
  norm_num [streamingOptRate_def]

/-- Repetition-delay packet encoder `(ℕ → Fin 1 → A) → (ℕ → Fin 2 → A)` with startup fill symbol
`a₀ : A`, emitting `![u t 0, if t = 0 then a₀ else u (t - 1) 0]` at time `t`. -/
@[expose]
def repetitionDelayEncoder {A : Type*} (a₀ : A) (u : ℕ → Fin 1 → A) (t : ℕ) : Fin 2 → A :=
  ![u t 0, if t = 0 then a₀ else u (t - 1) 0]

/-- Explicit unfolding equation for `repetitionDelayEncoder`. -/
theorem repetitionDelayEncoder_def {A : Type*} (a₀ : A) (u : ℕ → Fin 1 → A) (t : ℕ) :
    repetitionDelayEncoder a₀ u t = ![u t 0, if t = 0 then a₀ else u (t - 1) 0] :=
  rfl

@[simp]
theorem repetitionDelayEncoder_apply_zero {A : Type*} (a₀ : A) (u : ℕ → Fin 1 → A) (t : ℕ) :
    repetitionDelayEncoder a₀ u t 0 = u t 0 :=
  rfl

@[simp]
theorem repetitionDelayEncoder_apply_one {A : Type*} (a₀ : A) (u : ℕ → Fin 1 → A) (t : ℕ) :
    repetitionDelayEncoder a₀ u t 1 = if t = 0 then a₀ else u (t - 1) 0 :=
  rfl

/-- Causality of `repetitionDelayEncoder`. -/
theorem isCausalPacketEncoder_repetitionDelayEncoder {A : Type*} (a₀ : A) :
    IsCausalPacketEncoder (repetitionDelayEncoder a₀) := by
  intro t u₁ u₂ hu
  ext j
  fin_cases j
  · simp [hu t le_rfl]
  · simp only [Fin.mk_one, repetitionDelayEncoder_apply_one]
    split_ifs with ht
    · rfl
    · rw [hu (t - 1) (Nat.sub_le t 1)]

/-- Systematicity of `repetitionDelayEncoder` on its first packet symbol. -/
theorem isSystematicPacketEncoder_repetitionDelayEncoder {A : Type*} (a₀ : A) :
    IsSystematicPacketEncoder (by decide : 1 ≤ 2) (repetitionDelayEncoder a₀) := by
  intro t u i
  rw [Fin.eq_zero i]
  rfl

/-- `repetitionDelayEncoder a₀` is a `(1, 1, 1)` streaming code over every alphabet `A`. -/
theorem isStreamingCode_repetitionDelayEncoder {A : Type*} (a₀ : A) :
    IsStreamingCode 1 1 1 (repetitionDelayEncoder a₀) := by
  refine ⟨isCausalPacketEncoder_repetitionDelayEncoder a₀, fun E hE t u₁ u₂ hobs ↦ ?_⟩
  ext i
  rw [Fin.eq_zero i]
  by_cases htE : t ∈ E
  · have ht1_not_mem : t + 1 ∉ E := by
      intro ht1E
      rcases hE.burst_subset_Ico_of_mem htE with hburst | hcard
      · have hmem : t + 1 ∈ Set.Ico t (t + 1) :=
          hburst ⟨ht1E, Nat.le_succ t, le_rfl⟩
        exact (lt_irrefl (t + 1)) hmem.2
      · have hpair : ({t, t + 1} : Set ℕ) ⊆ E ∩ Set.Icc t (t + 1) :=
          Set.insert_subset_iff.mpr ⟨⟨htE, le_rfl, Nat.le_succ t⟩,
            Set.singleton_subset_iff.mpr ⟨ht1E, Nat.le_succ t, le_rfl⟩⟩
        have hle := (Set.ncard_le_ncard hpair
          ((Set.finite_Icc t (t + 1)).subset Set.inter_subset_right)).trans hcard
        rw [Set.ncard_pair (by omega : t ≠ t + 1)] at hle
        omega
    have heq := congr_fun (hobs (t + 1) le_rfl ht1_not_mem) 1
    simpa [Nat.add_eq_zero_iff] using heq
  · exact congr_fun (hobs t (Nat.le_succ t) htE) 0

/-- `repetitionDelayEncoder a₀` is a rate-optimal `(1, 1, 1)` streaming code over every alphabet
`A`. -/
theorem isRateOptimalStreamingCode_repetitionDelayEncoder {A : Type*} (a₀ : A) :
    IsRateOptimalStreamingCode 1 1 1 (repetitionDelayEncoder a₀) :=
  isRateOptimalStreamingCode_of_streamingCode (by decide) (by decide) rfl
    (isStreamingCode_repetitionDelayEncoder a₀)

/-- `R`-linear bundling of the `(1, 1, 1)` repetition-delay encoder over any semiring `R`. -/
@[expose]
def repetitionDelayLinearEncoder (R : Type*) [Semiring R] :
    (ℕ → Fin 1 → R) →ₗ[R] (ℕ → Fin 2 → R) where
  toFun := repetitionDelayEncoder 0
  map_add' u₁ u₂ := by
    ext t j
    fin_cases j
    · rfl
    · simp only [Fin.mk_one, repetitionDelayEncoder_apply_one, Pi.add_apply]
      split_ifs <;> simp
  map_smul' c u := by
    ext t j
    fin_cases j
    · rfl
    · simp only [Fin.mk_one, repetitionDelayEncoder_apply_one, RingHom.id_apply, Pi.smul_apply]
      split_ifs <;> simp

/-- Explicit linear-map constructor equation for `repetitionDelayLinearEncoder`. -/
theorem repetitionDelayLinearEncoder_def (R : Type*) [Semiring R] :
    repetitionDelayLinearEncoder R =
      { toFun := repetitionDelayEncoder 0
        map_add' := (repetitionDelayLinearEncoder R).map_add'
        map_smul' := (repetitionDelayLinearEncoder R).map_smul' } :=
  rfl

@[simp]
theorem coe_repetitionDelayLinearEncoder (R : Type*) [Semiring R] :
    ⇑(repetitionDelayLinearEncoder R) = repetitionDelayEncoder (0 : R) :=
  rfl

/-- Causality of `repetitionDelayLinearEncoder R`. -/
theorem isCausalPacketEncoder_repetitionDelayLinearEncoder (R : Type*) [Semiring R] :
    IsCausalPacketEncoder (repetitionDelayLinearEncoder R) :=
  isCausalPacketEncoder_repetitionDelayEncoder 0

/-- Systematicity of `repetitionDelayLinearEncoder R`. -/
theorem isSystematicPacketEncoder_repetitionDelayLinearEncoder (R : Type*) [Semiring R] :
    IsSystematicPacketEncoder (by decide : 1 ≤ 2) (repetitionDelayLinearEncoder R) :=
  isSystematicPacketEncoder_repetitionDelayEncoder 0

/-- `repetitionDelayLinearEncoder R` is a `(1, 1, 1)` streaming code over every semiring `R`. -/
theorem isStreamingCode_repetitionDelayLinearEncoder (R : Type*) [Semiring R] :
    IsStreamingCode 1 1 1 (repetitionDelayLinearEncoder R) :=
  isStreamingCode_repetitionDelayEncoder 0

/-- `repetitionDelayLinearEncoder R` is a rate-optimal `(1, 1, 1)` streaming code over every
semiring `R` (and in particular over every field `F`). -/
theorem isRateOptimalStreamingCode_repetitionDelayLinearEncoder (R : Type*) [Semiring R] :
    IsRateOptimalStreamingCode 1 1 1 (repetitionDelayLinearEncoder R) :=
  isRateOptimalStreamingCode_repetitionDelayEncoder 0

/-- Negative sharpness witness: over any nontrivial alphabet `A` (finite or infinite), the uncoded
rate-`1` identity encoder on `A` is not a `(1, 1, 1)` streaming code, because the singleton erasure
`{0}` is an admissible `(1, 1, 1)` DCSW channel pattern under which `u 0` cannot be recovered by
time `1`. -/
theorem not_isStreamingCode_one_one_one_id (A : Type*) [Nontrivial A] :
    ¬ IsStreamingCode 1 1 1 (id : (ℕ → Fin 1 → A) → (ℕ → Fin 1 → A)) := by
  intro h
  obtain ⟨a₁, a₂, hne⟩ := exists_pair_ne A
  have hrec := h.delayRecoverable (isDCSWChannelPattern_singleton 1 (by decide) 1 0)
  have heq := congr_fun (hrec 0 (fun t _ ↦ if t = 0 then a₁ else a₂) (fun _ _ ↦ a₂)
    fun s _ hsE ↦ by
      have hs0 : s ≠ 0 := Set.notMem_singleton_iff.mp hsE
      simp [hs0]) 0
  exact hne (by simpa using heq)

/-- Negative sharpness witness over `Bool`: specialization of
`PaperLib.InformationTheory.not_isStreamingCode_one_one_one_id` to `Bool`. -/
theorem not_isStreamingCode_one_one_one_id_bool :
    ¬ IsStreamingCode 1 1 1 (id : (ℕ → Fin 1 → Bool) → (ℕ → Fin 1 → Bool)) :=
  not_isStreamingCode_one_one_one_id Bool

end Witnesses

end PaperLib.InformationTheory
