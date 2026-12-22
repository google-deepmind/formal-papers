module

public import PaperLib.InformationTheory.QuantumChannel.Defs

import PaperLib.LinearAlgebra.Matrix.Kronecker

/-!
# Compatibility of Quantum Meters, Channels, and Instruments

Compatibility (joint realizability) for finite-dimensional quantum devices over `ℂ`: joint meters
and compatibility of quantum meters, joint broadcast channels and compatibility of quantum channels,
joint instruments and meter–channel compatibility, partial-trace duality, device reductions (cloner
meters, sequential meters, cloner instruments), swap symmetry of channel compatibility, channel
postprocessing of instruments, the canonical Lüders instrument, and convexity of all compatibility
relations.

## Main declarations

- Compatibility definitions: `Matrix.IsJointMeter`, `Matrix.AreCompatibleMeters`,
  `Matrix.AreCompatibleMeters.symm`, `Matrix.IsJointChannel`, `Matrix.AreCompatibleChannels`,
  `Matrix.IsJointInstrument`, `Matrix.IsCompatibleMeterChannel`.
- Partial-trace duality & reductions: `Matrix.trace_partialTraceRight_mul_semiring`,
  `Matrix.trace_partialTraceLeft_mul`, `Matrix.adjointMap_partialTraceRightLinearMap`,
  `Matrix.adjointMap_partialTraceLeftLinearMap`, `Matrix.clonerMeter`,
  `Matrix.IsJointChannel.isJointMeter_clonerMeter`, `Matrix.sequentialMeter`,
  `Matrix.IsJointInstrument.isJointMeter_sequentialMeter`, `Matrix.clonerInstrument`,
  `Matrix.IsJointChannel.isJointInstrument_clonerInstrument`,
  `Matrix.sequentialMeter_clonerInstrument`.
- Hierarchy, swap symmetry & postprocessing:
  `Matrix.AreCompatibleChannels.isCompatibleMeterChannel`,
  `Matrix.IsCompatibleMeterChannel.areCompatibleMeters`, `Matrix.swapChannel`,
  `Matrix.IsJointChannel.swapChannel`, `Matrix.areCompatibleChannels_comm`,
  `Matrix.postprocessInstrument`, `Matrix.isQuantumInstrument_postprocessInstrument`,
  `Matrix.IsJointInstrument.postprocess_const`, `Matrix.IsCompatibleMeterChannel.comp_channel`.
- Lüders instrument & convexity: `Matrix.ludersInstrument`,
  `Matrix.ludersInstrument_adjointMap`, `Matrix.ludersInstrument_adjointMap_one`,
  `Matrix.isQuantumInstrument_ludersInstrument`, `Matrix.isJointInstrument_ludersInstrument`,
  `Matrix.IsJointMeter.convex`, `Matrix.AreCompatibleMeters.convex`, `Matrix.IsJointChannel.convex`,
  `Matrix.AreCompatibleChannels.convex`, `Matrix.IsJointInstrument.convex`,
  `Matrix.IsCompatibleMeterChannel.convex`.

## References

* C. Carmeli, T. Heinosaari, A. Toigo, *Postponing the choice: advantage of deferred
  measurements in quantum information processing*, arXiv:2502.19871 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker MatrixOrder

namespace Matrix

/-! ### 1. Compatibility of Quantum Meters, Channels, and Instruments -/

section CompatibilityDefs

section MeterCompat

variable {X Y n : Type*} [Fintype X] [Fintype Y] [DecidableEq n]

/-- A product POVM `G : X × Y → Matrix n n ℂ` is a **joint meter** for `(M, N)` if its
first and second marginals equal `M` and `N`. -/
def IsJointMeter (G : X × Y → Matrix n n ℂ) (M : X → Matrix n n ℂ) (N : Y → Matrix n n ℂ) :
    Prop :=
  IsPOVM G ∧ (∀ x, ∑ y, G (x, y) = M x) ∧ (∀ y, ∑ x, G (x, y) = N y)

/-- Definitional expansion of `Matrix.IsJointMeter`. -/
theorem isJointMeter_def (G : X × Y → Matrix n n ℂ) (M : X → Matrix n n ℂ)
    (N : Y → Matrix n n ℂ) : IsJointMeter G M N =
      (IsPOVM G ∧ (∀ x, ∑ y, G (x, y) = M x) ∧ (∀ y, ∑ x, G (x, y) = N y)) := by rfl

/-- Characterization of `Matrix.IsJointMeter`. -/
theorem isJointMeter_iff (G : X × Y → Matrix n n ℂ) (M : X → Matrix n n ℂ)
    (N : Y → Matrix n n ℂ) : IsJointMeter G M N ↔
      IsPOVM G ∧ (∀ x, ∑ y, G (x, y) = M x) ∧ (∀ y, ∑ x, G (x, y) = N y) := by rfl

/-- A joint meter `G` for `(M, N)` is a POVM on `X × Y`. -/
theorem IsJointMeter.isPOVM {G : X × Y → Matrix n n ℂ} {M : X → Matrix n n ℂ}
    {N : Y → Matrix n n ℂ} (h : IsJointMeter G M N) : IsPOVM G := h.1

/-- Summing a joint meter over its second coordinate recovers its first marginal `M`. -/
theorem IsJointMeter.sum_fst {G : X × Y → Matrix n n ℂ} {M : X → Matrix n n ℂ}
    {N : Y → Matrix n n ℂ} (h : IsJointMeter G M N) (x : X) : ∑ y, G (x, y) = M x := h.2.1 x

/-- Summing a joint meter over its first coordinate recovers its second marginal `N`. -/
theorem IsJointMeter.sum_snd {G : X × Y → Matrix n n ℂ} {M : X → Matrix n n ℂ}
    {N : Y → Matrix n n ℂ} (h : IsJointMeter G M N) (y : Y) : ∑ x, G (x, y) = N y := h.2.2 y

/-- The first marginal of a joint meter is a POVM. -/
theorem IsJointMeter.isPOVM_fst {G : X × Y → Matrix n n ℂ} {M : X → Matrix n n ℂ}
    {N : Y → Matrix n n ℂ} (h : IsJointMeter G M N) : IsPOVM M := by
  refine isPOVM_iff.mpr
    ⟨fun x ↦ h.sum_fst x ▸ posSemidef_sum _ fun y _ ↦ h.isPOVM.posSemidef (x, y), ?_⟩
  simp_rw [← h.sum_fst, ← Fintype.sum_prod_type]
  exact h.isPOVM.sum_eq_one

/-- The second marginal of a joint meter is a POVM. -/
theorem IsJointMeter.isPOVM_snd {G : X × Y → Matrix n n ℂ} {M : X → Matrix n n ℂ}
    {N : Y → Matrix n n ℂ} (h : IsJointMeter G M N) : IsPOVM N := by
  refine isPOVM_iff.mpr
    ⟨fun y ↦ h.sum_snd y ▸ posSemidef_sum _ fun x _ ↦ h.isPOVM.posSemidef (x, y), ?_⟩
  calc ∑ y, N y = ∑ y, ∑ x, G (x, y) := by simp_rw [h.sum_snd]
    _ = ∑ x, ∑ y, G (x, y) := Finset.sum_comm
    _ = ∑ xy, G xy := (Fintype.sum_prod_type G).symm
    _ = 1 := h.isPOVM.sum_eq_one

/-- Swapping the coordinates of a joint meter for `(M, N)` gives a joint meter for `(N, M)`. -/
theorem IsJointMeter.swap {G : X × Y → Matrix n n ℂ} {M : X → Matrix n n ℂ}
    {N : Y → Matrix n n ℂ} (h : IsJointMeter G M N) :
    IsJointMeter (fun yx : Y × X ↦ G yx.swap) N M := by
  refine ⟨isPOVM_iff.mpr ⟨fun yx ↦ h.isPOVM.posSemidef yx.swap, ?_⟩,
    fun y ↦ h.sum_snd y, fun x ↦ h.sum_fst x⟩
  change ∑ yx : Y × X, G (Equiv.prodComm Y X yx) = 1
  rw [Equiv.sum_comp (Equiv.prodComm Y X)]
  exact h.isPOVM.sum_eq_one

/-- Two POVMs `M` and `N` on `Matrix n n ℂ` are **compatible** (jointly measurable) if
there exists a joint meter `G` having `M` and `N` as marginals. -/
def AreCompatibleMeters (M : X → Matrix n n ℂ) (N : Y → Matrix n n ℂ) : Prop :=
  ∃ G, IsJointMeter G M N

/-- Definitional expansion of `Matrix.AreCompatibleMeters`. -/
theorem areCompatibleMeters_def (M : X → Matrix n n ℂ) (N : Y → Matrix n n ℂ) :
    AreCompatibleMeters M N = ∃ G, IsJointMeter G M N := by rfl

/-- Characterization of `Matrix.AreCompatibleMeters`. -/
theorem areCompatibleMeters_iff (M : X → Matrix n n ℂ) (N : Y → Matrix n n ℂ) :
    AreCompatibleMeters M N ↔ ∃ G, IsJointMeter G M N := by rfl

/-- Meter compatibility is symmetric. -/
theorem AreCompatibleMeters.symm {M : X → Matrix n n ℂ} {N : Y → Matrix n n ℂ}
    (h : AreCompatibleMeters M N) : AreCompatibleMeters N M :=
  let ⟨_, hG⟩ := h
  ⟨_, hG.swap⟩

/-- Symmetry equivalence for meter compatibility. -/
theorem areCompatibleMeters_comm (M : X → Matrix n n ℂ) (N : Y → Matrix n n ℂ) :
    AreCompatibleMeters M N ↔ AreCompatibleMeters N M :=
  ⟨AreCompatibleMeters.symm, AreCompatibleMeters.symm⟩

end MeterCompat

section ChannelCompat

variable {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]

/-- A bipartite quantum channel `Γ` into `Matrix (m₁ × m₂) (m₁ × m₂) ℂ` is a **joint channel**
for `(Φ₁, Φ₂)` if its right and left partial traces equal `Φ₁` and `Φ₂`. -/
def IsJointChannel (Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ)
    (Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ) (Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ) : Prop :=
  IsQuantumChannel Γ ∧
    partialTraceRightLinearMap m₁ m₂ ∘ₗ Γ = Φ₁ ∧
    partialTraceLeftLinearMap m₁ m₂ ∘ₗ Γ = Φ₂

/-- Definitional expansion of `Matrix.IsJointChannel`. -/
theorem isJointChannel_def (Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ)
    (Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ) (Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ) :
    IsJointChannel Γ Φ₁ Φ₂ = (IsQuantumChannel Γ ∧
      partialTraceRightLinearMap m₁ m₂ ∘ₗ Γ = Φ₁ ∧
      partialTraceLeftLinearMap m₁ m₂ ∘ₗ Γ = Φ₂) := by rfl

/-- Characterization of `Matrix.IsJointChannel`. -/
theorem isJointChannel_iff (Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ)
    (Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ) (Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ) :
    IsJointChannel Γ Φ₁ Φ₂ ↔ IsQuantumChannel Γ ∧
      partialTraceRightLinearMap m₁ m₂ ∘ₗ Γ = Φ₁ ∧
      partialTraceLeftLinearMap m₁ m₂ ∘ₗ Γ = Φ₂ := by rfl

/-- Every joint channel is a quantum channel. -/
theorem IsJointChannel.isQuantumChannel {Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ}
    {Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ} {Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    (h : IsJointChannel Γ Φ₁ Φ₂) : IsQuantumChannel Γ := h.1

/-- Tracing out the second subsystem of a joint channel recovers `Φ₁`. -/
theorem IsJointChannel.partialTraceRight {Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ}
    {Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ} {Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    (h : IsJointChannel Γ Φ₁ Φ₂) : partialTraceRightLinearMap m₁ m₂ ∘ₗ Γ = Φ₁ := h.2.1

/-- Tracing out the first subsystem of a joint channel recovers `Φ₂`. -/
theorem IsJointChannel.partialTraceLeft {Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ}
    {Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ} {Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    (h : IsJointChannel Γ Φ₁ Φ₂) : partialTraceLeftLinearMap m₁ m₂ ∘ₗ Γ = Φ₂ := h.2.2

/-- Pointwise evaluation of the first marginal of a joint channel. -/
theorem IsJointChannel.partialTraceRight_apply
    {Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ}
    {Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ} {Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    (h : IsJointChannel Γ Φ₁ Φ₂) (A : Matrix n n ℂ) :
    Matrix.partialTraceRight (Γ A) = Φ₁ A := by
  simpa [partialTraceRightLinearMap_apply] using LinearMap.congr_fun h.partialTraceRight A

/-- Pointwise evaluation of the second marginal of a joint channel. -/
theorem IsJointChannel.partialTraceLeft_apply
    {Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ}
    {Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ} {Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    (h : IsJointChannel Γ Φ₁ Φ₂) (A : Matrix n n ℂ) :
    Matrix.partialTraceLeft (Γ A) = Φ₂ A := by
  simpa [partialTraceLeftLinearMap_apply] using LinearMap.congr_fun h.partialTraceLeft A

/-- The first marginal `Φ₁` of a joint channel is a quantum channel. -/
theorem IsJointChannel.isQuantumChannel_fst
    {Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ}
    {Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ} {Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    (h : IsJointChannel Γ Φ₁ Φ₂) : IsQuantumChannel Φ₁ :=
  h.partialTraceRight ▸ (isQuantumChannel_partialTraceRightLinearMap m₁ m₂).comp h.isQuantumChannel

/-- The second marginal `Φ₂` of a joint channel is a quantum channel. -/
theorem IsJointChannel.isQuantumChannel_snd
    {Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ}
    {Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ} {Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    (h : IsJointChannel Γ Φ₁ Φ₂) : IsQuantumChannel Φ₂ :=
  h.partialTraceLeft ▸ (isQuantumChannel_partialTraceLeftLinearMap m₁ m₂).comp h.isQuantumChannel

/-- Two quantum channels `Φ₁` and `Φ₂` with common input `Matrix n n ℂ` are **compatible** if there
exists a joint broadcast channel `Γ` having `Φ₁` and `Φ₂` as partial-trace marginals. -/
def AreCompatibleChannels (Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ)
    (Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ) : Prop :=
  ∃ Γ, IsJointChannel Γ Φ₁ Φ₂

/-- Definitional expansion of `Matrix.AreCompatibleChannels`. -/
theorem areCompatibleChannels_def (Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ)
    (Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ) :
    AreCompatibleChannels Φ₁ Φ₂ = ∃ Γ, IsJointChannel Γ Φ₁ Φ₂ := by rfl

/-- Characterization of `Matrix.AreCompatibleChannels`. -/
theorem areCompatibleChannels_iff (Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ)
    (Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ) :
    AreCompatibleChannels Φ₁ Φ₂ ↔ ∃ Γ, IsJointChannel Γ Φ₁ Φ₂ := by rfl

end ChannelCompat

section InstrumentCompat

variable {X n m : Type*} [Fintype X] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- A quantum instrument `J` is a **joint instrument** for the meter–channel pair `(M, Φ)` if its
implemented POVM is `M` and its total map `∑ x, J x` equals `Φ`. -/
def IsJointInstrument (J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)) (M : X → Matrix n n ℂ)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : Prop :=
  IsQuantumInstrument J ∧ (∀ x, adjointMap (J x) 1 = M x) ∧ ∑ x, J x = Φ

/-- Definitional expansion of `Matrix.IsJointInstrument`. -/
theorem isJointInstrument_def (J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)) (M : X → Matrix n n ℂ)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : IsJointInstrument J M Φ =
      (IsQuantumInstrument J ∧ (∀ x, adjointMap (J x) 1 = M x) ∧ ∑ x, J x = Φ) := by rfl

/-- Characterization of `Matrix.IsJointInstrument`. -/
theorem isJointInstrument_iff (J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)) (M : X → Matrix n n ℂ)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : IsJointInstrument J M Φ ↔
      IsQuantumInstrument J ∧ (∀ x, adjointMap (J x) 1 = M x) ∧ ∑ x, J x = Φ := by rfl

/-- Every joint instrument is a quantum instrument. -/
theorem IsJointInstrument.isQuantumInstrument
    {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)} {M : X → Matrix n n ℂ}
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (h : IsJointInstrument J M Φ) :
    IsQuantumInstrument J := h.1

/-- Each effect of `M` equals `adjointMap (J x) 1` for a joint instrument `J`. -/
theorem IsJointInstrument.adjointMap_one
    {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)} {M : X → Matrix n n ℂ}
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (h : IsJointInstrument J M Φ) (x : X) :
    adjointMap (J x) 1 = M x := h.2.1 x

/-- The sum `∑ x, J x` of a joint instrument equals the channel `Φ`. -/
theorem IsJointInstrument.sum_eq
    {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)} {M : X → Matrix n n ℂ}
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (h : IsJointInstrument J M Φ) : ∑ x, J x = Φ := h.2.2

/-- The total map `Φ` of a joint instrument is a quantum channel. -/
theorem IsJointInstrument.isQuantumChannel
    {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)} {M : X → Matrix n n ℂ}
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (h : IsJointInstrument J M Φ) :
    IsQuantumChannel Φ :=
  h.sum_eq ▸ h.isQuantumInstrument.sum_isQuantumChannel

/-- The implemented meter `M` of a joint instrument is a POVM. -/
theorem IsJointInstrument.isPOVM
    {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)} {M : X → Matrix n n ℂ}
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (h : IsJointInstrument J M Φ) :
    IsPOVM M := by
  simpa only [funext h.adjointMap_one] using h.isQuantumInstrument.meter

/-- A POVM `M` and a quantum channel `Φ` are **compatible** if there exists a joint
instrument `J` simultaneously implementing `M` and summing to `Φ`. -/
def IsCompatibleMeterChannel (M : X → Matrix n n ℂ) (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    Prop :=
  ∃ J, IsJointInstrument J M Φ

/-- Definitional expansion of `Matrix.IsCompatibleMeterChannel`. -/
theorem isCompatibleMeterChannel_def (M : X → Matrix n n ℂ)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    IsCompatibleMeterChannel M Φ = ∃ J, IsJointInstrument J M Φ := by rfl

/-- Characterization of `Matrix.IsCompatibleMeterChannel`. -/
theorem isCompatibleMeterChannel_iff (M : X → Matrix n n ℂ)
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    IsCompatibleMeterChannel M Φ ↔ ∃ J, IsJointInstrument J M Φ := by rfl

end InstrumentCompat

end CompatibilityDefs

/-! ### 2. Partial-Trace Duality, Device Reductions, and Compatibility Hierarchy -/

section DeviceReductions

/-- Trace duality for `partialTraceRight`: `Tr((Tr₂ Y) * A) = Tr(Y * (A ⊗ₖ 1))`. -/
theorem trace_partialTraceRight_mul_semiring {R m₁ m₂ : Type*} [Semiring R] [Fintype m₁]
    [Fintype m₂] [DecidableEq m₂] (Y : Matrix (m₁ × m₂) (m₁ × m₂) R) (A : Matrix m₁ m₁ R) :
    (partialTraceRight Y * A).trace = (Y * (A ⊗ₖ (1 : Matrix m₂ m₂ R))).trace := by
  rw [← partialTraceRight_mul_kronecker_one, trace_partialTraceRight]

/-- Trace duality for `partialTraceLeft`: `Tr((Tr₁ Y) * B) = Tr(Y * (1 ⊗ₖ B))`. -/
theorem trace_partialTraceLeft_mul {R m₁ m₂ : Type*} [Semiring R] [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] (Y : Matrix (m₁ × m₂) (m₁ × m₂) R) (B : Matrix m₂ m₂ R) :
    (partialTraceLeft Y * B).trace = (Y * ((1 : Matrix m₁ m₁ R) ⊗ₖ B)).trace := by
  rw [← partialTraceLeft_mul_one_kronecker, trace_partialTraceLeft]

/-- The Hilbert–Schmidt adjoint of `partialTraceRightLinearMap m₁ m₂` sends `A` to `A ⊗ₖ 1`. -/
@[simp] theorem adjointMap_partialTraceRightLinearMap {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] (A : Matrix m₁ m₁ ℂ) :
    adjointMap (partialTraceRightLinearMap m₁ m₂) A = A ⊗ₖ (1 : Matrix m₂ m₂ ℂ) := by
  symm
  refine Matrix.ext_iff_trace_mul_left.mpr fun Y ↦ ?_
  rw [trace_adjointMap_mul, partialTraceRightLinearMap_apply, trace_partialTraceRight_mul_semiring]

/-- The Hilbert–Schmidt adjoint of `partialTraceLeftLinearMap m₁ m₂` sends `B` to `1 ⊗ₖ B`. -/
@[simp] theorem adjointMap_partialTraceLeftLinearMap {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] (B : Matrix m₂ m₂ ℂ) :
    adjointMap (partialTraceLeftLinearMap m₁ m₂) B = (1 : Matrix m₁ m₁ ℂ) ⊗ₖ B := by
  symm
  refine Matrix.ext_iff_trace_mul_left.mpr fun Y ↦ ?_
  rw [trace_adjointMap_mul, partialTraceLeftLinearMap_apply, trace_partialTraceLeft_mul]

private lemma kronecker_sum_right {R X m₁ m₂ : Type*} [Semiring R] [Fintype X]
    (A : Matrix m₁ m₁ R) (B : X → Matrix m₂ m₂ R) :
    ∑ x, A ⊗ₖ B x = A ⊗ₖ ∑ x, B x := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

private lemma sum_kronecker_left {R X m₁ m₂ : Type*} [Semiring R] [Fintype X]
    (A : X → Matrix m₁ m₁ R) (B : Matrix m₂ m₂ R) :
    ∑ x, A x ⊗ₖ B = (∑ x, A x) ⊗ₖ B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

/-- The product meter induced by applying product effects `M x ⊗ₖ N y` after a bipartite map
`Γ` in the Heisenberg picture. -/
def clonerMeter {X Y n m₁ m₂ : Type*} [DecidableEq n] [Fintype m₁] [Fintype m₂]
    (Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ) (M : X → Matrix m₁ m₁ ℂ)
    (N : Y → Matrix m₂ m₂ ℂ) : X × Y → Matrix n n ℂ :=
  fun xy ↦ adjointMap Γ (M xy.1 ⊗ₖ N xy.2)

/-- Definitional expansion of `Matrix.clonerMeter`. -/
theorem clonerMeter_def {X Y n m₁ m₂ : Type*} [DecidableEq n] [Fintype m₁] [Fintype m₂]
    (Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ) (M : X → Matrix m₁ m₁ ℂ)
    (N : Y → Matrix m₂ m₂ ℂ) :
    clonerMeter Γ M N = fun xy ↦ adjointMap Γ (M xy.1 ⊗ₖ N xy.2) := by rfl

/-- Pointwise evaluation of `Matrix.clonerMeter`. -/
@[simp, grind =] theorem clonerMeter_apply {X Y n m₁ m₂ : Type*} [DecidableEq n] [Fintype m₁]
    [Fintype m₂] (Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ)
    (M : X → Matrix m₁ m₁ ℂ) (N : Y → Matrix m₂ m₂ ℂ) (xy : X × Y) :
    clonerMeter Γ M N xy = adjointMap Γ (M xy.1 ⊗ₖ N xy.2) := by rfl

/-- A joint channel `Γ` for `(Φ₁, Φ₂)` and POVMs `M`, `N` induce a joint meter
`clonerMeter Γ M N` for `(adjointMap Φ₁ ∘ M, adjointMap Φ₂ ∘ N)`. -/
theorem IsJointChannel.isJointMeter_clonerMeter {X Y n m₁ m₂ : Type*} [Fintype X] [Fintype Y]
    [Fintype n] [Fintype m₁] [Fintype m₂] [DecidableEq n] [DecidableEq m₁] [DecidableEq m₂]
    {Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ}
    {Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ} {Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    {M : X → Matrix m₁ m₁ ℂ} {N : Y → Matrix m₂ m₂ ℂ} (hΓ : IsJointChannel Γ Φ₁ Φ₂)
    (hM : IsPOVM M) (hN : IsPOVM N) :
    IsJointMeter (clonerMeter Γ M N) (fun x ↦ adjointMap Φ₁ (M x))
      (fun y ↦ adjointMap Φ₂ (N y)) := by
  have h1 : ∀ x, ∑ y, clonerMeter Γ M N (x, y) = adjointMap Φ₁ (M x) := fun x ↦ by
    simp only [clonerMeter_apply, ← map_sum, kronecker_sum_right, hN.sum_eq_one,
      ← adjointMap_partialTraceRightLinearMap, ← LinearMap.comp_apply, ← adjointMap_comp,
      hΓ.partialTraceRight]
  have h2 : ∀ y, ∑ x, clonerMeter Γ M N (x, y) = adjointMap Φ₂ (N y) := fun y ↦ by
    simp only [clonerMeter_apply, ← map_sum, sum_kronecker_left, hM.sum_eq_one,
      ← adjointMap_partialTraceLeftLinearMap, ← LinearMap.comp_apply, ← adjointMap_comp,
      hΓ.partialTraceLeft]
  refine ⟨isPOVM_iff.mpr ⟨fun xy ↦
      hΓ.isQuantumChannel.isCompletelyPositiveMap.adjointMap.isPositiveMap
        ((hM.posSemidef xy.1).kronecker (hN.posSemidef xy.2)), ?_⟩, h1, h2⟩
  rw [Fintype.sum_prod_type]
  simp only [h1, ← map_sum, hM.sum_eq_one]
  exact (isTracePreservingMap_iff_adjointMap_one Φ₁).mp
    hΓ.isQuantumChannel_fst.isTracePreservingMap

/-- The sequential joint meter `xy ↦ adjointMap (J xy.1) (N xy.2)` obtained by measuring `N` on
the post-measurement output of an instrument `J`. -/
def sequentialMeter {X Y n m : Type*} [DecidableEq n] [Fintype m]
    (J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)) (N : Y → Matrix m m ℂ) : X × Y → Matrix n n ℂ :=
  fun xy ↦ adjointMap (J xy.1) (N xy.2)

/-- Definitional expansion of `Matrix.sequentialMeter`. -/
theorem sequentialMeter_def {X Y n m : Type*} [DecidableEq n] [Fintype m]
    (J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)) (N : Y → Matrix m m ℂ) :
    sequentialMeter J N = fun xy ↦ adjointMap (J xy.1) (N xy.2) := by rfl

/-- Pointwise evaluation of `Matrix.sequentialMeter`. -/
@[simp, grind =] theorem sequentialMeter_apply {X Y n m : Type*} [DecidableEq n] [Fintype m]
    (J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)) (N : Y → Matrix m m ℂ) (xy : X × Y) :
    sequentialMeter J N xy = adjointMap (J xy.1) (N xy.2) := by rfl

/-- A joint instrument `J` for `(M, Φ)` and a POVM `N` induce a joint meter
`sequentialMeter J N` for `(M, adjointMap Φ ∘ N)`. -/
theorem IsJointInstrument.isJointMeter_sequentialMeter {X Y n m : Type*} [Fintype X] [Fintype Y]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)} {M : X → Matrix n n ℂ}
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} {N : Y → Matrix m m ℂ}
    (hJ : IsJointInstrument J M Φ) (hN : IsPOVM N) :
    IsJointMeter (sequentialMeter J N) M (fun y ↦ adjointMap Φ (N y)) := by
  have h1 : ∀ x, ∑ y, sequentialMeter J N (x, y) = M x := fun x ↦ by
    simp only [sequentialMeter_apply, ← map_sum, hN.sum_eq_one, hJ.adjointMap_one x]
  have h2 : ∀ y, ∑ x, sequentialMeter J N (x, y) = adjointMap Φ (N y) := fun y ↦ by
    simp only [sequentialMeter_apply, ← LinearMap.sum_apply, ← adjointMap_sum, hJ.sum_eq]
  refine ⟨isPOVM_iff.mpr ⟨fun xy ↦
      (hJ.isQuantumInstrument.isCompletelyPositiveMap xy.1).adjointMap.isPositiveMap
        (hN.posSemidef xy.2), ?_⟩, h1, h2⟩
  rw [Fintype.sum_prod_type]
  simp only [h1]
  exact hJ.isPOVM.sum_eq_one

/-- The conditional post-measurement instrument `x ↦ (ρ ↦ Tr₁ ((M x ⊗ₖ 1) * Γ ρ))` induced by
measuring `M` on the first register of a bipartite map `Γ`. -/
def clonerInstrument {X n m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ) (M : X → Matrix m₁ m₁ ℂ) :
    X → (Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ) :=
  fun x ↦
    { toFun := fun ρ ↦ partialTraceLeft ((M x ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) * Γ ρ)
      map_add' := fun ρ₁ ρ₂ ↦ by simp only [map_add, Matrix.mul_add, partialTraceLeft_add]
      map_smul' := fun c ρ ↦ by
        simp only [map_smul, RingHom.id_apply, Matrix.mul_smul, partialTraceLeft_smul] }

/-- Definitional expansion of `Matrix.clonerInstrument`. -/
theorem clonerInstrument_def {X n m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ) (M : X → Matrix m₁ m₁ ℂ) (x : X) :
    ⇑(clonerInstrument Γ M x) =
      fun ρ ↦ partialTraceLeft ((M x ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) * Γ ρ) := by rfl

/-- Pointwise evaluation of `Matrix.clonerInstrument`. -/
@[simp, grind =] theorem clonerInstrument_apply {X n m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₂] (Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ)
    (M : X → Matrix m₁ m₁ ℂ) (x : X) (ρ : Matrix n n ℂ) :
    clonerInstrument Γ M x ρ = partialTraceLeft ((M x ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) * Γ ρ) := by rfl

private lemma partialTraceLeft_unitaryChannel_mul_self {m₁ m₂ : Type*} [Fintype m₁]
    [Fintype m₂] [DecidableEq m₂] {S : Matrix m₁ m₁ ℂ} (hS : S.IsHermitian)
    (Y : Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    partialTraceLeft (((S * S) ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) * Y) =
      partialTraceLeft (unitaryChannel (S ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) Y) := by
  classical
  refine Matrix.ext_iff_trace_mul_left.mpr fun B ↦ ?_
  rw [trace_mul_comm B, trace_mul_comm B, trace_partialTraceLeft_mul, trace_partialTraceLeft_mul,
    unitaryChannel_apply, conjTranspose_kronecker, hS.eq, conjTranspose_one]
  set A : Matrix (m₁ × m₂) (m₁ × m₂) ℂ := S ⊗ₖ (1 : Matrix m₂ m₂ ℂ)
  set C : Matrix (m₁ × m₂) (m₁ × m₂) ℂ := (1 : Matrix m₁ m₁ ℂ) ⊗ₖ B
  have hAA : A * A = (S * S) ⊗ₖ (1 : Matrix m₂ m₂ ℂ) := by
    simp only [A, ← mul_kronecker_mul, Matrix.mul_one]
  have hcomm : C * A = A * C := by
    simp only [A, C, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  calc (((S * S) ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) * Y * C).trace
      = (A * Y * C * A).trace := by
        rw [← hAA, Matrix.mul_assoc A A Y, Matrix.mul_assoc A (A * Y) C,
          trace_mul_comm A (A * Y * C)]
    _ = (A * Y * (C * A)).trace := by rw [Matrix.mul_assoc]
    _ = (A * Y * A * C).trace := by rw [hcomm, ← Matrix.mul_assoc]

/-- Hilbert–Schmidt adjoint of `clonerInstrument Γ M x` evaluated at `Y` equals
`adjointMap Γ (M x ⊗ₖ Y)`. -/
@[simp] theorem adjointMap_clonerInstrument {X n m₁ m₂ : Type*} [DecidableEq n] [Fintype m₁]
    [Fintype m₂] [DecidableEq m₂] (Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ)
    (M : X → Matrix m₁ m₁ ℂ) (x : X) (Y : Matrix m₂ m₂ ℂ) :
    adjointMap (clonerInstrument Γ M x) Y = adjointMap Γ (M x ⊗ₖ Y) := by
  classical
  ext i j
  rw [adjointMap_apply, adjointMap_apply, clonerInstrument_apply, trace_mul_comm Y,
    trace_partialTraceLeft_mul, trace_mul_comm _ ((1 : Matrix m₁ m₁ ℂ) ⊗ₖ Y),
    ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- A joint channel `Γ` for `(Φ₁, Φ₂)` and a POVM `M` induce a joint instrument
`clonerInstrument Γ M` for `(adjointMap Φ₁ ∘ M, Φ₂)`. -/
theorem IsJointChannel.isJointInstrument_clonerInstrument {X n m₁ m₂ : Type*} [Fintype X]
    [Fintype n] [Fintype m₁] [Fintype m₂] [DecidableEq n] [DecidableEq m₁] [DecidableEq m₂]
    {Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ}
    {Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ} {Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    {M : X → Matrix m₁ m₁ ℂ} (hΓ : IsJointChannel Γ Φ₁ Φ₂) (hM : IsPOVM M) :
    IsJointInstrument (clonerInstrument Γ M) (fun x ↦ adjointMap Φ₁ (M x)) Φ₂ := by
  have hsum : ∑ x, clonerInstrument Γ M x = Φ₂ := by
    ext ρ i j
    have hpt : (∑ x, clonerInstrument Γ M x) ρ = Φ₂ ρ := by
      calc (∑ x, clonerInstrument Γ M x) ρ
          = ∑ x, partialTraceLeftLinearMap m₁ m₂
              ((M x ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) * Γ ρ) := by
            simp only [LinearMap.sum_apply, clonerInstrument_apply,
              partialTraceLeftLinearMap_apply]
        _ = Matrix.partialTraceLeft (((∑ x, M x) ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) * Γ ρ) := by
            rw [← map_sum, ← sum_kronecker_left, ← Matrix.sum_mul,
              partialTraceLeftLinearMap_apply]
        _ = Φ₂ ρ := by
            rw [hM.sum_eq_one, one_kronecker_one, Matrix.one_mul]
            exact hΓ.partialTraceLeft_apply ρ
    rw [hpt]
  refine ⟨(isQuantumInstrument_iff _).mpr
    ⟨fun x ↦ ?_, hsum ▸ hΓ.isQuantumChannel_snd.isTracePreservingMap⟩, fun x ↦ ?_, hsum⟩
  · have hS : (CFC.sqrt (M x)).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M x))).isHermitian
    have hS_sq : CFC.sqrt (M x) * CFC.sqrt (M x) = M x :=
      CFC.sqrt_mul_sqrt_self (M x) (hM.posSemidef x).nonneg
    have hcomp : clonerInstrument Γ M x = partialTraceLeftLinearMap m₁ m₂ ∘ₗ
        unitaryChannel (CFC.sqrt (M x) ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) ∘ₗ Γ := by
      ext ρ i j
      have heq : clonerInstrument Γ M x ρ = (partialTraceLeftLinearMap m₁ m₂ ∘ₗ
          unitaryChannel (CFC.sqrt (M x) ⊗ₖ (1 : Matrix m₂ m₂ ℂ)) ∘ₗ Γ) ρ := by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, partialTraceLeftLinearMap_apply,
          clonerInstrument_apply]
        nth_rw 1 [← hS_sq]
        rw [partialTraceLeft_unitaryChannel_mul_self hS]
      rw [heq]
    rw [hcomp]
    exact (IsCompletelyPositiveMap.partialTraceLeft m₁ m₂).comp
      ((IsCompletelyPositiveMap.unitaryChannel _).comp
        hΓ.isQuantumChannel.isCompletelyPositiveMap)
  · rw [adjointMap_clonerInstrument, ← adjointMap_partialTraceRightLinearMap,
      ← LinearMap.comp_apply, ← adjointMap_comp, hΓ.partialTraceRight]

/-- Applying `sequentialMeter` to `clonerInstrument Γ M` and `N` coincides with `clonerMeter Γ M N`.
-/
@[simp] theorem sequentialMeter_clonerInstrument {X Y n m₁ m₂ : Type*} [DecidableEq n]
    [Fintype m₁] [Fintype m₂] [DecidableEq m₂]
    (Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ)
    (M : X → Matrix m₁ m₁ ℂ) (N : Y → Matrix m₂ m₂ ℂ) :
    sequentialMeter (clonerInstrument Γ M) N = clonerMeter Γ M N := by
  funext xy
  simp

/-- If channels `Φ₁` and `Φ₂` are compatible, then for any POVM `M`, the pulled-back
meter `adjointMap Φ₁ ∘ M` is compatible with `Φ₂`. -/
theorem AreCompatibleChannels.isCompatibleMeterChannel {X n m₁ m₂ : Type*} [Fintype X]
    [Fintype n] [Fintype m₁] [Fintype m₂] [DecidableEq n] [DecidableEq m₁] [DecidableEq m₂]
    {Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ} {Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    (hΦ : AreCompatibleChannels Φ₁ Φ₂) {M : X → Matrix m₁ m₁ ℂ} (hM : IsPOVM M) :
    IsCompatibleMeterChannel (fun x ↦ adjointMap Φ₁ (M x)) Φ₂ :=
  let ⟨Γ, hΓ⟩ := hΦ
  ⟨clonerInstrument Γ M, hΓ.isJointInstrument_clonerInstrument hM⟩

/-- If a meter `M` and a channel `Φ` are compatible, then for any POVM `N`, `M` is
compatible with the pulled-back meter `adjointMap Φ ∘ N`. -/
theorem IsCompatibleMeterChannel.areCompatibleMeters {X Y n m : Type*} [Fintype X] [Fintype Y]
    [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    {M : X → Matrix n n ℂ} {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (hMΦ : IsCompatibleMeterChannel M Φ) {N : Y → Matrix m m ℂ} (hN : IsPOVM N) :
    AreCompatibleMeters M (fun y ↦ adjointMap Φ (N y)) :=
  let ⟨J, hJ⟩ := hMΦ
  ⟨sequentialMeter J N, hJ.isJointMeter_sequentialMeter hN⟩

/-- Swapping the two output registers of a bipartite linear map `Γ` via `Prod.swap`. -/
def swapChannel {n m₁ m₂ : Type*} (Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix (m₂ × m₁) (m₂ × m₁) ℂ where
  toFun A := (Γ A).submatrix Prod.swap Prod.swap
  map_add' A B := by ext i j; simp
  map_smul' c A := by ext i j; simp

/-- Definitional expansion of `Matrix.swapChannel`. -/
theorem swapChannel_def {n m₁ m₂ : Type*}
    (Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    ⇑(swapChannel Γ) = fun A ↦ (Γ A).submatrix Prod.swap Prod.swap := by rfl

/-- Pointwise evaluation of `Matrix.swapChannel`. -/
@[simp, grind =] theorem swapChannel_apply {n m₁ m₂ : Type*}
    (Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ) (A : Matrix n n ℂ) :
    swapChannel Γ A = (Γ A).submatrix Prod.swap Prod.swap := by rfl

/-- Swapping a bipartite map twice recovers the original map. -/
@[simp] theorem swapChannel_swapChannel {n m₁ m₂ : Type*}
    (Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ) :
    swapChannel (swapChannel Γ) = Γ := by
  ext A i j
  simp [swapChannel_apply]

/-- Swapping the output registers of a quantum channel yields a quantum channel. -/
theorem isQuantumChannel_swapChannel {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]
    {Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ} (hΓ : IsQuantumChannel Γ) :
    IsQuantumChannel (swapChannel Γ) := by
  classical
  let S : Matrix (m₂ × m₁) (m₁ × m₂) ℂ := kroneckerComm ℂ m₂ m₁
  have hS : Sᴴ * S = 1 := by
    simp only [S, conjTranspose_kroneckerComm, kroneckerComm_mul_self_swap]
  have hswap : swapChannel Γ = unitaryChannel S ∘ₗ Γ := by
    ext A i j
    simp only [swapChannel_apply, LinearMap.comp_apply, unitaryChannel_apply, S,
      conjTranspose_kroneckerComm, kroneckerComm_mul_mul_kroneckerComm,
      submatrix_apply, Equiv.prodComm_apply]
  rw [hswap]
  exact (isQuantumChannel_unitaryChannel hS).comp hΓ

/-- Swapping the output registers of a joint channel for `(Φ₁, Φ₂)` gives a joint channel for
`(Φ₂, Φ₁)`. -/
theorem IsJointChannel.swapChannel {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]
    {Γ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ}
    {Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ} {Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    (hΓ : IsJointChannel Γ Φ₁ Φ₂) : IsJointChannel (Matrix.swapChannel Γ) Φ₂ Φ₁ := by
  refine ⟨isQuantumChannel_swapChannel hΓ.isQuantumChannel, ?_, ?_⟩
  · ext A i j
    simpa [partialTraceRightLinearMap_apply, swapChannel_apply, partialTraceRight_apply,
      partialTraceLeft_apply] using congrFun (congrFun (hΓ.partialTraceLeft_apply A) i) j
  · ext A i j
    simpa [partialTraceLeftLinearMap_apply, swapChannel_apply, partialTraceLeft_apply,
      partialTraceRight_apply] using congrFun (congrFun (hΓ.partialTraceRight_apply A) i) j

/-- Channel compatibility is symmetric. -/
theorem AreCompatibleChannels.symm {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]
    {Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ} {Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    (h : AreCompatibleChannels Φ₁ Φ₂) : AreCompatibleChannels Φ₂ Φ₁ :=
  let ⟨_, hΓ⟩ := h
  ⟨_, hΓ.swapChannel⟩

/-- Symmetry equivalence for channel compatibility. -/
theorem areCompatibleChannels_comm {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]
    (Φ₁ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ) (Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ) :
    AreCompatibleChannels Φ₁ Φ₂ ↔ AreCompatibleChannels Φ₂ Φ₁ :=
  ⟨AreCompatibleChannels.symm, AreCompatibleChannels.symm⟩

/-- Postprocessing each branch `J x` of an instrument by a branch-dependent map `Λ x`. -/
def postprocessInstrument {X n m₁ m₂ : Type*}
    (J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ))
    (Λ : X → (Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ)) :
    X → (Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ) :=
  fun x ↦ Λ x ∘ₗ J x

/-- Definitional expansion of `Matrix.postprocessInstrument`. -/
theorem postprocessInstrument_def {X n m₁ m₂ : Type*}
    (J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ))
    (Λ : X → (Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ)) :
    postprocessInstrument J Λ = fun x ↦ Λ x ∘ₗ J x := by rfl

/-- Pointwise evaluation of `Matrix.postprocessInstrument`. -/
@[simp, grind =] theorem postprocessInstrument_apply {X n m₁ m₂ : Type*}
    (J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ))
    (Λ : X → (Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ)) (x : X) (ρ : Matrix n n ℂ) :
    postprocessInstrument J Λ x ρ = Λ x (J x ρ) := by rfl

/-- Postprocessing each branch by trace-preserving maps preserves the implemented POVM. -/
theorem adjointMap_postprocessInstrument_one {X n m₁ m₂ : Type*} [DecidableEq n]
    [Fintype m₁] [Fintype m₂] [DecidableEq m₁] [DecidableEq m₂]
    {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ)}
    {Λ : X → (Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ)}
    (hΛ : ∀ x, IsTracePreservingMap (Λ x)) (x : X) :
    adjointMap (postprocessInstrument J Λ x) 1 = adjointMap (J x) 1 := by
  rw [postprocessInstrument, adjointMap_comp, LinearMap.comp_apply,
    (isTracePreservingMap_iff_adjointMap_one (Λ x)).mp (hΛ x)]

/-- Postprocessing a quantum instrument by branch-wise quantum channels yields a quantum instrument.
-/
theorem isQuantumInstrument_postprocessInstrument {X n m₁ m₂ : Type*} [Fintype X] [Fintype n]
    [Fintype m₁] [Fintype m₂] {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ)}
    {Λ : X → (Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ)} (hJ : IsQuantumInstrument J)
    (hΛ : ∀ x, IsQuantumChannel (Λ x)) :
    IsQuantumInstrument (postprocessInstrument J Λ) := by
  refine (isQuantumInstrument_iff _).mpr ⟨fun x ↦
    (hΛ x).isCompletelyPositiveMap.comp (hJ.isCompletelyPositiveMap x),
    isTracePreservingMap_iff.mpr fun A ↦ ?_⟩
  simp only [LinearMap.sum_apply, postprocessInstrument_apply, trace_sum]
  calc ∑ x, (Λ x (J x A)).trace = ∑ x, (J x A).trace :=
        Finset.sum_congr rfl fun x _ ↦ (hΛ x).isTracePreservingMap.trace_eq (J x A)
    _ = ((∑ x, J x) A).trace := by simp only [LinearMap.sum_apply, trace_sum]
    _ = A.trace := hJ.sum_isTracePreserving.trace_eq A

/-- Postprocessing every branch of a joint instrument for `(M, Φ)` by a fixed quantum channel `Ψ`
gives a joint instrument for `(M, Ψ ∘ₗ Φ)`. -/
theorem IsJointInstrument.postprocess_const {X n m₁ m₂ : Type*} [Fintype X] [Fintype n]
    [Fintype m₁] [Fintype m₂] [DecidableEq n] [DecidableEq m₁] [DecidableEq m₂]
    {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ)} {M : X → Matrix n n ℂ}
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ} {Ψ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    (hJ : IsJointInstrument J M Φ) (hΨ : IsQuantumChannel Ψ) :
    IsJointInstrument (postprocessInstrument J fun _ ↦ Ψ) M (Ψ ∘ₗ Φ) := by
  refine ⟨isQuantumInstrument_postprocessInstrument hJ.isQuantumInstrument fun _ ↦ hΨ,
    fun x ↦ ?_, ?_⟩
  · rw [adjointMap_postprocessInstrument_one fun _ ↦ hΨ.isTracePreservingMap,
      hJ.adjointMap_one x]
  · ext A i j
    have hsum : (∑ x, postprocessInstrument J (fun _ ↦ Ψ) x) A = (Ψ ∘ₗ Φ) A := by
      simp only [LinearMap.sum_apply, postprocessInstrument_apply, ← map_sum]
      rw [← LinearMap.sum_apply, hJ.sum_eq, LinearMap.comp_apply]
    exact congrFun (congrFun hsum i) j

/-- Postprocessing a compatible channel by a quantum channel preserves meter–channel compatibility.
-/
theorem IsCompatibleMeterChannel.comp_channel {X n m₁ m₂ : Type*} [Fintype X] [Fintype n]
    [Fintype m₁] [Fintype m₂] [DecidableEq n] [DecidableEq m₁] [DecidableEq m₂]
    {M : X → Matrix n n ℂ} {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ}
    {Ψ : Matrix m₁ m₁ ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    (hMΦ : IsCompatibleMeterChannel M Φ) (hΨ : IsQuantumChannel Ψ) :
    IsCompatibleMeterChannel M (Ψ ∘ₗ Φ) :=
  let ⟨J, hJ⟩ := hMΦ
  ⟨postprocessInstrument J fun _ ↦ Ψ, hJ.postprocess_const hΨ⟩

end DeviceReductions

/-! ### 3. Lüders Instrument and Convexity of Compatibility -/

section LudersAndConvexity

/-- The canonical **Lüders instrument** `x ↦ unitaryChannel (CFC.sqrt (M x))` associated to a
measurement family `M : X → Matrix n n ℂ`. -/
def ludersInstrument {X n : Type*} [Fintype n] [DecidableEq n] (M : X → Matrix n n ℂ) :
    X → (Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) :=
  fun x ↦ unitaryChannel (CFC.sqrt (M x))

/-- Definitional expansion of `Matrix.ludersInstrument`. -/
theorem ludersInstrument_def {X n : Type*} [Fintype n] [DecidableEq n] (M : X → Matrix n n ℂ) :
    ludersInstrument M = fun x ↦ unitaryChannel (CFC.sqrt (M x)) := by rfl

/-- Pointwise evaluation of `Matrix.ludersInstrument` as `CFC.sqrt (M x) * ρ * CFC.sqrt (M x)`. -/
@[simp, grind =] theorem ludersInstrument_apply {X n : Type*} [Fintype n] [DecidableEq n]
    (M : X → Matrix n n ℂ) (x : X) (ρ : Matrix n n ℂ) :
    ludersInstrument M x ρ = CFC.sqrt (M x) * ρ * CFC.sqrt (M x) := by
  have hH : (CFC.sqrt (M x)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M x))).isHermitian
  rw [ludersInstrument, unitaryChannel_apply, hH.eq]

/-- Every branch of the Lüders instrument is self-adjoint with respect to `adjointMap`. -/
@[simp] theorem ludersInstrument_adjointMap {X n : Type*} [Fintype n] [DecidableEq n]
    (M : X → Matrix n n ℂ) (x : X) :
    adjointMap (ludersInstrument M x) = ludersInstrument M x := by
  have hH : (CFC.sqrt (M x)).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M x))).isHermitian
  rw [ludersInstrument, adjointMap_unitaryChannel, hH.eq]

/-- For positive semidefinite `M x`, `adjointMap (ludersInstrument M x) 1 = M x`. -/
theorem ludersInstrument_adjointMap_one {X n : Type*} [Fintype n] [DecidableEq n]
    {M : X → Matrix n n ℂ} {x : X} (hMx : (M x).PosSemidef) :
    adjointMap (ludersInstrument M x) 1 = M x := by
  rw [ludersInstrument_adjointMap, ludersInstrument_apply, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self (M x) hMx.nonneg]

/-- The Lüders instrument of a POVM is a quantum instrument. -/
theorem isQuantumInstrument_ludersInstrument {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    {M : X → Matrix n n ℂ} (hM : IsPOVM M) :
    IsQuantumInstrument (ludersInstrument M) := by
  refine (isQuantumInstrument_iff _).mpr ⟨fun x ↦ IsCompletelyPositiveMap.unitaryChannel _, ?_⟩
  rw [isTracePreservingMap_iff_adjointMap_one, adjointMap_sum, LinearMap.sum_apply]
  calc ∑ x, adjointMap (ludersInstrument M x) 1 = ∑ x, M x :=
        Finset.sum_congr rfl fun x _ ↦ ludersInstrument_adjointMap_one (hM.posSemidef x)
    _ = 1 := hM.sum_eq_one

/-- The Lüders instrument of a POVM `M` is a joint instrument for `M` and its total
Lüders channel `∑ x, ludersInstrument M x`. -/
theorem isJointInstrument_ludersInstrument {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    {M : X → Matrix n n ℂ} (hM : IsPOVM M) :
    IsJointInstrument (ludersInstrument M) M (∑ x, ludersInstrument M x) :=
  ⟨isQuantumInstrument_ludersInstrument hM,
    fun x ↦ ludersInstrument_adjointMap_one (hM.posSemidef x), Eq.refl _⟩

/-- Every POVM is compatible with its Lüders channel. -/
theorem IsPOVM.isCompatibleMeterChannel_luders {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {M : X → Matrix n n ℂ} (hM : IsPOVM M) :
    IsCompatibleMeterChannel M (∑ x, ludersInstrument M x) :=
  ⟨ludersInstrument M, isJointInstrument_ludersInstrument hM⟩

/-- Every POVM `M` is compatible with `adjointMap (∑ x, ludersInstrument M x) ∘ N`. -/
theorem IsPOVM.areCompatibleMeters_luders {X Y n : Type*} [Fintype X] [Fintype Y]
    [Fintype n] [DecidableEq n] {M : X → Matrix n n ℂ} (hM : IsPOVM M)
    {N : Y → Matrix n n ℂ} (hN : IsPOVM N) :
    AreCompatibleMeters M (fun y ↦ adjointMap (∑ x, ludersInstrument M x) (N y)) :=
  hM.isCompatibleMeterChannel_luders.areCompatibleMeters hN

/-- Convex combinations of joint meters are joint meters. -/
theorem IsJointMeter.convex {X Y n : Type*} [Fintype X] [Fintype Y] [DecidableEq n]
    {G₁ G₂ : X × Y → Matrix n n ℂ} {M₁ M₂ : X → Matrix n n ℂ} {N₁ N₂ : Y → Matrix n n ℂ}
    (h₁ : IsJointMeter G₁ M₁ N₁) (h₂ : IsJointMeter G₂ M₂ N₂) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) :
    IsJointMeter (a • G₁ + b • G₂) (a • M₁ + b • M₂) (a • N₁ + b • N₂) := by
  refine ⟨h₁.isPOVM.convex h₂.isPOVM ha hb hab, fun x ↦ ?_, fun y ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
      h₁.sum_fst x, h₂.sum_fst x]
  · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
      h₁.sum_snd y, h₂.sum_snd y]

/-- Convex combinations of compatible meter pairs are compatible. -/
theorem AreCompatibleMeters.convex {X Y n : Type*} [Fintype X] [Fintype Y] [DecidableEq n]
    {M₁ M₂ : X → Matrix n n ℂ} {N₁ N₂ : Y → Matrix n n ℂ}
    (h₁ : AreCompatibleMeters M₁ N₁) (h₂ : AreCompatibleMeters M₂ N₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    AreCompatibleMeters (a • M₁ + b • M₂) (a • N₁ + b • N₂) :=
  let ⟨_, hG₁⟩ := h₁
  let ⟨_, hG₂⟩ := h₂
  ⟨_, hG₁.convex hG₂ ha hb hab⟩

/-- Convex combinations of joint channels are joint channels. -/
theorem IsJointChannel.convex {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]
    {Γ₁ Γ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix (m₁ × m₂) (m₁ × m₂) ℂ}
    {Φ₁ Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ} {Ψ₁ Ψ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    (h₁ : IsJointChannel Γ₁ Φ₁ Ψ₁) (h₂ : IsJointChannel Γ₂ Φ₂ Ψ₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsJointChannel (a • Γ₁ + b • Γ₂) (a • Φ₁ + b • Φ₂) (a • Ψ₁ + b • Ψ₂) := by
  refine ⟨h₁.isQuantumChannel.convex h₂.isQuantumChannel ha hb hab, ?_, ?_⟩
  · ext A i j
    have hpt : partialTraceRightLinearMap m₁ m₂ ((a • Γ₁ + b • Γ₂) A) =
        (a • Φ₁ + b • Φ₂) A := by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, partialTraceRightLinearMap_apply,
        partialTraceRight_add, partialTraceRight_smul, h₁.partialTraceRight_apply,
        h₂.partialTraceRight_apply]
    simpa [LinearMap.comp_apply] using congrFun (congrFun hpt i) j
  · ext A i j
    have hpt : partialTraceLeftLinearMap m₁ m₂ ((a • Γ₁ + b • Γ₂) A) =
        (a • Ψ₁ + b • Ψ₂) A := by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, partialTraceLeftLinearMap_apply,
        partialTraceLeft_add, partialTraceLeft_smul, h₁.partialTraceLeft_apply,
        h₂.partialTraceLeft_apply]
    simpa [LinearMap.comp_apply] using congrFun (congrFun hpt i) j

/-- Convex combinations of compatible channel pairs are compatible. -/
theorem AreCompatibleChannels.convex {n m₁ m₂ : Type*} [Fintype n] [Fintype m₁] [Fintype m₂]
    {Φ₁ Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₁ m₁ ℂ} {Ψ₁ Ψ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m₂ m₂ ℂ}
    (h₁ : AreCompatibleChannels Φ₁ Ψ₁) (h₂ : AreCompatibleChannels Φ₂ Ψ₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    AreCompatibleChannels (a • Φ₁ + b • Φ₂) (a • Ψ₁ + b • Ψ₂) :=
  let ⟨_, hΓ₁⟩ := h₁
  let ⟨_, hΓ₂⟩ := h₂
  ⟨_, hΓ₁.convex hΓ₂ ha hb hab⟩

/-- Convex combinations of joint instruments are joint instruments. -/
theorem IsJointInstrument.convex {X n m : Type*} [Fintype X] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {J₁ J₂ : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)}
    {M₁ M₂ : X → Matrix n n ℂ} {Φ₁ Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (h₁ : IsJointInstrument J₁ M₁ Φ₁) (h₂ : IsJointInstrument J₂ M₂ Φ₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsJointInstrument (a • J₁ + b • J₂) (a • M₁ + b • M₂) (a • Φ₁ + b • Φ₂) := by
  refine ⟨h₁.isQuantumInstrument.convex h₂.isQuantumInstrument ha hb hab, fun x ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, adjointMap_add, adjointMap_smul,
      LinearMap.add_apply, LinearMap.smul_apply, h₁.adjointMap_one x, h₂.adjointMap_one x]
  · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
      h₁.sum_eq, h₂.sum_eq]

/-- Convex combinations of compatible meter–channel pairs are compatible. -/
theorem IsCompatibleMeterChannel.convex {X n m : Type*} [Fintype X] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {M₁ M₂ : X → Matrix n n ℂ}
    {Φ₁ Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ}
    (h₁ : IsCompatibleMeterChannel M₁ Φ₁) (h₂ : IsCompatibleMeterChannel M₂ Φ₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsCompatibleMeterChannel (a • M₁ + b • M₂) (a • Φ₁ + b • Φ₂) :=
  let ⟨_, hJ₁⟩ := h₁
  let ⟨_, hJ₂⟩ := h₂
  ⟨_, hJ₁.convex hJ₂ ha hb hab⟩

end LudersAndConvexity

end Matrix
