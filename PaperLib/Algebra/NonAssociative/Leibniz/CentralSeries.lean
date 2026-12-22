module

public import PaperLib.Algebra.NonAssociative.Leibniz.Derivation
public import Mathlib.Algebra.Lie.Nilpotent

/-!
# Upper and Lower D-Central Series, Hypercenter, and Lie Bridges for Left Leibniz Algebras

Transfinite upper and lower `D`-central series of a left Leibniz `R`-algebra `L` relative to a
Lie subalgebra `D ≤ LeftLeibnizDerivation R L` containing `Ad^l(L)`, stabilization to the upper
`D`-hypercenter, quotient shift theorems, `D`-annihilation duality, specialization to the ordinary
central series (`D = Ad^l(L)`), bridges to Mathlib's Lie central series, and concrete witnesses
on `CyclicLeibniz`.

## Main declarations

- `LeftLeibnizAlgebra.upperDCentralStep`, `LeftLeibnizAlgebra.upperDCentralSeries`,
  `LeftLeibnizAlgebra.upperDCentralLength`, `LeftLeibnizAlgebra.upperDHypercenter`: one-step
  `D`-central lift, transfinite upper `D`-central series, upper `D`-central length, and upper
  `D`-hypercenter.
- `LeftLeibnizAlgebra.upperDCentralSeries_quotient_one`,
  `LeftLeibnizAlgebra.quotientUpperDCentralSeriesEquiv`,
  `LeftLeibnizAlgebra.upperDCentralLength_quotient_of_eq_succ`: quotient shift and third
  isomorphism equivalence.
- `LeftLeibnizAlgebra.lowerDCentralSeries`, `LeftLeibnizAlgebra.lowerDCentralSeriesSubalgebra`,
  `LeftLeibnizAlgebra.lowerDCentralSeriesIdeal`,
  `LeftLeibnizAlgebra.dBracket_lowerDCentralSeries_le`,
  `LeftLeibnizAlgebra.lowerDCentralSeries_quotient_nat`: transfinite lower `D`-central series,
  subalgebra/ideal structure, bracket filtration, and quotient compatibility.
- `LeftLeibnizAlgebra.bracketSubmodule_upperDCentralSeries_lowerDCentralSeries_le`,
  `LeftLeibnizAlgebra.bracketSubmodule_lowerDCentralSeries_upperDCentralSeries_le`,
  `LeftLeibnizAlgebra.lowerDCentralSeries_eq_bot_iff_upperDCentralSeries_eq_top`: annihilation
  pairing and finite nilpotency duality.
- `LeftLeibnizAlgebra.upperCentralSeries`, `LeftLeibnizAlgebra.lowerCentralSeries`,
  `LeftLeibnizAlgebra.upperCentralSeries_nat_eq_ucs`,
  `LeftLeibnizAlgebra.lowerCentralSeries_nat_succ_eq_lieLowerCentralSeries`: ordinary central
  series and Lie algebra bridges.
- `CyclicLeibniz.upperCentralSeries_two_eq_top`, `CyclicLeibniz.lowerCentralSeries_three_eq_bot`,
  `CyclicLeibniz.upperDCentralLength_adSubalgebra_eq_two`, `CyclicLeibniz.adScaleSubalgebra`,
  `CyclicLeibniz.upperDCentralLength_adScaleSubalgebra_eq_zero_rat`,
  `CyclicLeibniz.upperDCentralLength_top_eq_zero_rat`: concrete witnesses on `CyclicLeibniz`.

## References

* Aleksandr A. Pypka, *Relationships between the generalized central series of Leibniz
  algebras*, arXiv:2105.02610 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Cardinal

universe u v

/-! ### Helper invariance lemmas for submodules -/

namespace LeftLeibnizDerivation

section InvarianceHelpers

variable {R : Type u} {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Arbitrary infimum of `D`-invariant submodules is `D`-invariant. -/
theorem isDInvariant_iInf {ι : Sort*} {p : ι → Submodule R L}
    {D : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (hp : ∀ i, IsDInvariant (p i) D) : IsDInvariant (⨅ i, p i) D := by
  intro α hα x hx
  rw [Submodule.mem_iInf] at hx ⊢
  exact fun i ↦ hp i α hα x (hx i)

/-- Arbitrary supremum of `D`-invariant submodules is `D`-invariant. -/
theorem isDInvariant_iSup {ι : Sort*} {p : ι → Submodule R L}
    {D : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (hp : ∀ i, IsDInvariant (p i) D) : IsDInvariant (⨆ i, p i) D := fun α hα _ hx ↦
  (iSup_le fun i y hy ↦ Submodule.mem_iSup_of_mem i (hp i α hα y hy) :
    ⨆ i, p i ≤ (⨆ i, p i).comap α.toLinearMap) hx

/-- If `M` is `D`-invariant for a Lie subalgebra `D`, then `dBracket L D M` is `D`-invariant. -/
theorem isDInvariant_dBracket {M : Submodule R L}
    {D : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (hM : IsDInvariant M D) : IsDInvariant (LeftLeibnizAlgebra.dBracket L D M) D := by
  intro α hα w hw
  rw [LeftLeibnizAlgebra.dBracket_def] at hw
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨β, hβ, x, hx, rfl⟩ := h
    rw [show α (β x) = ⁅α, β⁆ x + β (α x) by rw [lie_apply, sub_add_cancel]]
    exact Submodule.add_mem _
      (LeftLeibnizAlgebra.apply_mem_dBracket L (D.lie_mem hα hβ) hx)
      (LeftLeibnizAlgebra.apply_mem_dBracket L hβ (hM α hα x hx))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

end InvarianceHelpers

end LeftLeibnizDerivation

/-! ### Upper `D`-central step, transfinite upper `D`-central series, and hypercenter -/

namespace LeftLeibnizAlgebra

section UpperDCentralStep

variable {R : Type u} (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- One-step upper `D`-central lift of a two-sided ideal `I` with respect to a Lie subalgebra
`D ≤ LeftLeibnizDerivation R L` containing `adSubalgebra R L`. -/
def upperDCentralStep (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hAd : adSubalgebra R L ≤ D) (I : LeftLeibnizIdeal R L) : LeftLeibnizIdeal R L where
  carrier := {x : L | (∀ α ∈ D, α x ∈ I) ∧ (∀ y : L, ⁅x, y⁆ ∈ I)}
  zero_mem' := ⟨fun α _ ↦ by rw [map_zero]; exact zero_mem I,
    fun y ↦ by rw [LeftLeibnizRing.zero_lie]; exact zero_mem I⟩
  add_mem' hx hy := ⟨fun α hα ↦ by rw [map_add]; exact add_mem (hx.1 α hα) (hy.1 α hα),
    fun y ↦ by rw [LeftLeibnizRing.add_lie]; exact add_mem (hx.2 y) (hy.2 y)⟩
  smul_mem' r x hx :=
    ⟨fun α hα ↦ by rw [map_smul]; exact Submodule.smul_mem I.toSubmodule r (hx.1 α hα),
     fun y ↦ by
       rw [LeftLeibnizAlgebra.smul_lie]
       exact Submodule.smul_mem I.toSubmodule r (hx.2 y)⟩
  lie_mem_left' {x y} hx := ⟨fun α hα ↦ by
    rw [LeftLeibnizDerivation.map_lie]
    exact add_mem (I.lie_mem_left (hx.1 α hα)) (hx.2 (α y)), fun _ ↦ I.lie_mem_left (hx.2 y)⟩
  lie_mem_right' {x y} hy := by
    have hxy : ⁅x, y⁆ ∈ I := by
      simpa [leftMulDeriv_apply] using
        hy.1 (leftMulDeriv R L x) (hAd (leftMulDeriv_mem_adIdeal R L x))
    refine ⟨fun α hα ↦ ?_, fun _ ↦ I.lie_mem_left hxy⟩
    rw [LeftLeibnizDerivation.map_lie]
    have hlαx : ⁅α x, y⁆ ∈ I := by
      simpa [leftMulDeriv_apply] using
        hy.1 (leftMulDeriv R L (α x)) (hAd (leftMulDeriv_mem_adIdeal R L (α x)))
    exact add_mem hlαx (I.lie_mem_right (hy.1 α hα))

variable {L}

/-- Definitional carrier formula for `upperDCentralStep L D hAd I`. -/
theorem upperDCentralStep_def (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hAd : adSubalgebra R L ≤ D) (I : LeftLeibnizIdeal R L) :
    (upperDCentralStep L D hAd I : Set L) =
      {x : L | (∀ α ∈ D, α x ∈ I) ∧ (∀ y : L, ⁅x, y⁆ ∈ I)} := rfl

@[simp, grind =] theorem mem_upperDCentralStep_iff
    (D : LieSubalgebra R (LeftLeibnizDerivation R L)) (hAd : adSubalgebra R L ≤ D)
    (I : LeftLeibnizIdeal R L) {x : L} :
    x ∈ upperDCentralStep L D hAd I ↔ (∀ α ∈ D, α x ∈ I) ∧ (∀ y : L, ⁅x, y⁆ ∈ I) := Iff.rfl

/-- Any `D`-invariant two-sided ideal `I` is contained in `upperDCentralStep L D hAd I`. -/
theorem le_upperDCentralStep {D : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (hAd : adSubalgebra R L ≤ D) {I : LeftLeibnizIdeal R L}
    (hI : LeftLeibnizDerivation.IsDInvariant I.toSubmodule D) :
    I ≤ upperDCentralStep L D hAd I := fun _ hx ↦
  ⟨fun α hα ↦ hI α hα _ hx, fun _ ↦ I.lie_mem_left hx⟩

/-- Monotonicity of `upperDCentralStep L D hAd` in the ideal argument. -/
theorem upperDCentralStep_mono (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hAd : adSubalgebra R L ≤ D) : Monotone (upperDCentralStep L D hAd) :=
  fun _ _ h _ hx ↦ ⟨fun α hα ↦ h (hx.1 α hα), fun y ↦ h (hx.2 y)⟩

/-- Antitonicity of `upperDCentralStep` in `D`. -/
theorem upperDCentralStep_antitone_deriv
    {D₁ D₂ : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (hAd₁ : adSubalgebra R L ≤ D₁) (hAd₂ : adSubalgebra R L ≤ D₂)
    (hD : D₁ ≤ D₂) (I : LeftLeibnizIdeal R L) :
    upperDCentralStep L D₂ hAd₂ I ≤ upperDCentralStep L D₁ hAd₁ I :=
  fun _ hx ↦ ⟨fun α hα ↦ hx.1 α (hD hα), hx.2⟩

/-- Lifting `⊥` by `upperDCentralStep` recovers the `D`-center `dCenter L D hAd`. -/
@[simp] theorem upperDCentralStep_bot (D : LieSubalgebra R (LeftLeibnizDerivation R L))
    (hAd : adSubalgebra R L ≤ D) : upperDCentralStep L D hAd ⊥ = dCenter L D hAd := by
  ext x; simp only [mem_upperDCentralStep_iff, LeftLeibnizIdeal.mem_bot, mem_dCenter_iff, and_comm]

/-- If `I` is `D`-invariant, then `upperDCentralStep L D hAd I` is also `D`-invariant. -/
theorem upperDCentralStep_isDInvariant {D : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (hAd : adSubalgebra R L ≤ D) {I : LeftLeibnizIdeal R L}
    (hI : LeftLeibnizDerivation.IsDInvariant I.toSubmodule D) :
    LeftLeibnizDerivation.IsDInvariant (upperDCentralStep L D hAd I).toSubmodule D :=
  fun α hα _ hx ↦ le_upperDCentralStep hAd hI (hx.1 α hα)

/-- Quotient characterization of `upperDCentralStep`. -/
theorem mem_upperDCentralStep_iff_mkQ_mem_dCenter
    {D : LieSubalgebra R (LeftLeibnizDerivation R L)} (hAd : adSubalgebra R L ≤ D)
    {I : LeftLeibnizIdeal R L} (hI : LeftLeibnizDerivation.IsDInvariant I.toSubmodule D)
    {x : L} :
    x ∈ upperDCentralStep L D hAd I ↔
      I.mkQ x ∈ dCenter (L ⧸ I) (I.quotientDerivSubalgebra D hI)
        (I.adSubalgebra_le_quotientDerivSubalgebra D hI hAd) := by
  rw [mem_upperDCentralStep_iff, mem_dCenter_iff]
  constructor
  · rintro ⟨hD, hL⟩
    refine ⟨fun q ↦ ?_, fun β hβ ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := I.mkQ_surjective q
      rw [← I.mkQ.map_lie, I.mkQ_eq_zero_iff]; exact hL y
    · obtain ⟨α, rfl⟩ := (I.mem_quotientDerivSubalgebra_iff D hI).mp hβ
      rw [I.quotientDerivHom_apply_mkQ, I.mkQ_eq_zero_iff]; exact hD α.val α.property
  · rintro ⟨hL, hD⟩
    refine ⟨fun α hα ↦ ?_, fun y ↦ ?_⟩
    · have hm := hD (I.quotientDerivHom D hI ⟨α, hα⟩)
        ((I.mem_quotientDerivSubalgebra_iff D hI).mpr ⟨⟨α, hα⟩, rfl⟩)
      rwa [I.quotientDerivHom_apply_mkQ, I.mkQ_eq_zero_iff] at hm
    · have h0 := hL (I.mkQ y); rwa [← I.mkQ.map_lie, I.mkQ_eq_zero_iff] at h0

end UpperDCentralStep

section UpperDCentralSeries

variable {R : Type u} (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable (D : LieSubalgebra R (LeftLeibnizDerivation R L)) (hAd : adSubalgebra R L ≤ D)

/-- The transfinite upper `D`-central series `(ζ_ν(L, D))` indexed by ordinals `ν : Ordinal.{v}`. -/
noncomputable def upperDCentralSeries (ν : Ordinal.{v}) : LeftLeibnizIdeal R L :=
  Ordinal.limitRecOn ν ⊥ (fun _ IH ↦ upperDCentralStep L D hAd IH)
    fun o _ rec ↦ ⨆ μ : Set.Iio o, rec μ.val μ.property

@[simp] theorem upperDCentralSeries_zero : upperDCentralSeries L D hAd 0 = ⊥ :=
  Ordinal.limitRecOn_zero ..

@[simp] theorem upperDCentralSeries_add_one (ν : Ordinal.{v}) :
    upperDCentralSeries L D hAd (ν + 1) =
      upperDCentralStep L D hAd (upperDCentralSeries L D hAd ν) :=
  Ordinal.limitRecOn_add_one ..

/-- Limit ordinal value of `upperDCentralSeries L D hAd`. -/
theorem upperDCentralSeries_limit {o : Ordinal.{v}} (ho : Order.IsSuccLimit o) :
    upperDCentralSeries L D hAd o = ⨆ μ : Set.Iio o, upperDCentralSeries L D hAd μ.val :=
  Ordinal.limitRecOn_limit _ _ _ _ ho

@[simp] theorem upperDCentralSeries_one : upperDCentralSeries L D hAd 1 = dCenter L D hAd := by
  rw [← zero_add (1 : Ordinal.{v}), upperDCentralSeries_add_one, upperDCentralSeries_zero,
    upperDCentralStep_bot]

/-- Every term `upperDCentralSeries L D hAd ν` is a `D`-invariant two-sided ideal of `L`. -/
theorem upperDCentralSeries_isDInvariant (ν : Ordinal.{v}) :
    LeftLeibnizDerivation.IsDInvariant (upperDCentralSeries L D hAd ν).toSubmodule D := by
  induction ν using Ordinal.limitRecOn with
  | zero => rw [upperDCentralSeries_zero]; exact LeftLeibnizDerivation.isDInvariant_bot D
  | add_one _ ih => rw [upperDCentralSeries_add_one]; exact upperDCentralStep_isDInvariant hAd ih
  | limit o ho ih =>
    rw [upperDCentralSeries_limit L D hAd ho, LeftLeibnizIdeal.iSup_toSubmodule]
    exact LeftLeibnizDerivation.isDInvariant_iSup fun μ ↦ ih μ.val μ.property

/-- Each term of `upperDCentralSeries L D hAd` is contained in the next successor term. -/
theorem upperDCentralSeries_le_add_one (ν : Ordinal.{v}) :
    upperDCentralSeries L D hAd ν ≤ upperDCentralSeries L D hAd (ν + 1) := by
  rw [upperDCentralSeries_add_one]
  exact le_upperDCentralStep hAd (upperDCentralSeries_isDInvariant L D hAd ν)

/-- The upper `D`-central series is monotone in the ordinal index. -/
theorem upperDCentralSeries_mono : Monotone (upperDCentralSeries L D hAd) := by
  intro μ ν hμν
  induction ν using Ordinal.limitRecOn generalizing μ with
  | zero => rw [nonpos_iff_eq_zero.mp hμν]
  | add_one ν ih =>
    rcases eq_or_lt_of_le hμν with rfl | hlt
    · exact le_rfl
    · exact (ih (Order.lt_add_one_iff.mp hlt)).trans (upperDCentralSeries_le_add_one L D hAd ν)
  | limit o ho _ =>
    rcases eq_or_lt_of_le hμν with rfl | hlt
    · exact le_rfl
    · rw [upperDCentralSeries_limit L D hAd ho]
      exact le_iSup (fun x : Set.Iio o ↦ upperDCentralSeries L D hAd x.val) ⟨μ, hlt⟩

/-- Membership at a limit ordinal `o` in `upperDCentralSeries` is the directed union over
`μ < o`. -/
theorem mem_upperDCentralSeries_limit_iff {o : Ordinal.{v}} (ho : Order.IsSuccLimit o) {x : L} :
    x ∈ upperDCentralSeries L D hAd o ↔ ∃ μ < o, x ∈ upperDCentralSeries L D hAd μ := by
  rw [upperDCentralSeries_limit L D hAd ho, ← LeftLeibnizIdeal.mem_toSubmodule,
    LeftLeibnizIdeal.iSup_toSubmodule]
  have hne : Nonempty (Set.Iio o) := ⟨⟨0, ho.bot_lt⟩⟩
  have hdir : Directed (· ≤ ·)
      (fun μ : Set.Iio o ↦ (upperDCentralSeries L D hAd μ.val).toSubmodule) := fun μ₁ μ₂ ↦
    ⟨⟨max μ₁.val μ₂.val, Set.mem_Iio.mpr (max_lt μ₁.property μ₂.property)⟩,
      upperDCentralSeries_mono L D hAd (le_max_left μ₁.val μ₂.val),
      upperDCentralSeries_mono L D hAd (le_max_right μ₁.val μ₂.val)⟩
  rw [Submodule.mem_iSup_of_directed _ hdir]
  simp only [LeftLeibnizIdeal.mem_toSubmodule, Subtype.exists, Set.mem_Iio]
  exact exists_congr fun μ ↦ exists_prop

private lemma mem_map_mkQ_iff_mem {I J : LeftLeibnizIdeal R L} (hIJ : I ≤ J) (x : L) :
    I.mkQ x ∈ J.map I.mkQ ↔ x ∈ J := by
  rw [LeftLeibnizIdeal.mem_map_of_surjective I.mkQ_surjective]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hxy : x - y ∈ I := by rw [← I.mkQ_eq_zero_iff, map_sub, hyx, sub_self]
  exact sub_add_cancel x y ▸ add_mem (hIJ hxy) hy

/-- Quotient shift for `upperDCentralSeries` at any ordinal `μ`:
`ζ_{μ + ν}(L, D) / ζ_μ(L, D) = ζ_ν(L / ζ_μ(L, D), D̄_μ)`. -/
theorem upperDCentralSeries_quotient_add (μ ν : Ordinal.{v}) :
    (upperDCentralSeries L D hAd (μ + ν)).map (upperDCentralSeries L D hAd μ).mkQ =
      upperDCentralSeries (L ⧸ upperDCentralSeries L D hAd μ)
        ((upperDCentralSeries L D hAd μ).quotientDerivSubalgebra D
          (upperDCentralSeries_isDInvariant L D hAd μ))
        ((upperDCentralSeries L D hAd μ).adSubalgebra_le_quotientDerivSubalgebra D
          (upperDCentralSeries_isDInvariant L D hAd μ) hAd)
        ν := by
  let I := upperDCentralSeries L D hAd μ
  let hI := upperDCentralSeries_isDInvariant L D hAd μ
  let D' := I.quotientDerivSubalgebra D hI
  let hAd' := I.adSubalgebra_le_quotientDerivSubalgebra D hI hAd
  induction ν using Ordinal.limitRecOn with
  | zero =>
    rw [add_zero, upperDCentralSeries_zero]
    ext q; obtain ⟨x, rfl⟩ := I.mkQ_surjective q
    rw [mem_map_mkQ_iff_mem L le_rfl x, LeftLeibnizIdeal.mem_bot, I.mkQ_eq_zero_iff]
  | add_one ν ih =>
    rw [← add_assoc, upperDCentralSeries_add_one, upperDCentralSeries_add_one]
    let J := upperDCentralSeries L D hAd (μ + ν)
    have hIJ : I ≤ J := upperDCentralSeries_mono L D hAd le_self_add
    have hIJ1 : I ≤ upperDCentralStep L D hAd J :=
      hIJ.trans (le_upperDCentralStep hAd (upperDCentralSeries_isDInvariant L D hAd (μ + ν)))
    ext q; obtain ⟨x, rfl⟩ := I.mkQ_surjective q
    rw [mem_map_mkQ_iff_mem L hIJ1 x, mem_upperDCentralStep_iff, mem_upperDCentralStep_iff]
    constructor
    · rintro ⟨hD, hL⟩
      refine ⟨fun β hβ ↦ ?_, fun q' ↦ ?_⟩
      · obtain ⟨α, rfl⟩ := (I.mem_quotientDerivSubalgebra_iff D hI).mp hβ
        rw [I.quotientDerivHom_apply_mkQ, ← ih, mem_map_mkQ_iff_mem L hIJ (α.val x)]
        exact hD α.val α.property
      · obtain ⟨y, rfl⟩ := I.mkQ_surjective q'
        rw [← I.mkQ.map_lie, ← ih, mem_map_mkQ_iff_mem L hIJ ⁅x, y⁆]; exact hL y
    · rintro ⟨hD', hL'⟩
      refine ⟨fun α hα ↦ ?_, fun y ↦ ?_⟩
      · have hm := hD' (I.quotientDerivHom D hI ⟨α, hα⟩)
          ((I.mem_quotientDerivSubalgebra_iff D hI).mpr ⟨⟨α, hα⟩, rfl⟩)
        rwa [I.quotientDerivHom_apply_mkQ, ← ih, mem_map_mkQ_iff_mem L hIJ (α x)] at hm
      · have hm := hL' (I.mkQ y)
        rwa [← I.mkQ.map_lie, ← ih, mem_map_mkQ_iff_mem L hIJ ⁅x, y⁆] at hm
  | limit o ho ih =>
    have hIo : I ≤ upperDCentralSeries L D hAd (μ + o) :=
      upperDCentralSeries_mono L D hAd le_self_add
    ext q; obtain ⟨x, rfl⟩ := I.mkQ_surjective q
    rw [mem_map_mkQ_iff_mem L hIo x,
      mem_upperDCentralSeries_limit_iff L D hAd (Ordinal.isSuccLimit_add μ ho),
      mem_upperDCentralSeries_limit_iff (L ⧸ I) D' hAd' ho]
    constructor
    · rintro ⟨α, hα, hxα⟩
      rcases le_or_gt α μ with hle | hlt
      · refine ⟨0, ho.bot_lt, ?_⟩
        rw [← ih 0 ho.bot_lt,
          mem_map_mkQ_iff_mem L (upperDCentralSeries_mono L D hAd le_self_add) x]
        exact upperDCentralSeries_mono L D hAd (hle.trans le_self_add) hxα
      · have hsub : α - μ < o := (Ordinal.sub_lt_of_le hlt.le).mpr hα
        refine ⟨α - μ, hsub, ?_⟩
        rw [← ih (α - μ) hsub,
          mem_map_mkQ_iff_mem L (upperDCentralSeries_mono L D hAd le_self_add) x,
          Ordinal.add_sub_cancel_of_le hlt.le]
        exact hxα
    · rintro ⟨β, hβ, hxβ⟩
      rw [← ih β hβ,
        mem_map_mkQ_iff_mem L (upperDCentralSeries_mono L D hAd le_self_add) x] at hxβ
      exact ⟨μ + β, (add_lt_add_iff_left μ).mpr hβ, hxβ⟩

/-- Successor quotient formula for `upperDCentralSeries`:
`ζ_{ν + 1}(L, D) / ζ_ν(L, D) = A_{L / ζ_ν(L, D)}(D̄_ν)`. -/
theorem upperDCentralSeries_add_one_quotient (ν : Ordinal.{v}) :
    (upperDCentralSeries L D hAd (ν + 1)).map (upperDCentralSeries L D hAd ν).mkQ =
      dCenter (L ⧸ upperDCentralSeries L D hAd ν)
        ((upperDCentralSeries L D hAd ν).quotientDerivSubalgebra D
          (upperDCentralSeries_isDInvariant L D hAd ν))
        ((upperDCentralSeries L D hAd ν).adSubalgebra_le_quotientDerivSubalgebra D
          (upperDCentralSeries_isDInvariant L D hAd ν) hAd) := by
  simpa [upperDCentralSeries_one] using upperDCentralSeries_quotient_add L D hAd ν 1

end UpperDCentralSeries

section UpperDStabilization

variable {R : Type u} (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable (D : LieSubalgebra R (LeftLeibnizDerivation R L)) (hAd : adSubalgebra R L ≤ D)

/-- Cardinality pigeonhole stabilization below `(Order.succ #L).ord`. -/
theorem exists_upperDCentralSeries_eq_add_one_lt :
    ∃ δ : Ordinal.{v}, δ < (Order.succ #L).ord ∧
      upperDCentralSeries L D hAd δ = upperDCentralSeries L D hAd (δ + 1) := by
  classical
  by_contra hno
  push Not at hno
  have hex : ∀ μ : Ordinal.{v}, μ < (Order.succ #L).ord →
      ∃ x : L, x ∈ upperDCentralSeries L D hAd (μ + 1) ∧
        x ∉ upperDCentralSeries L D hAd μ := fun μ hμ ↦ by
    have hlt := lt_of_le_of_ne (upperDCentralSeries_le_add_one L D hAd μ) (hno μ hμ)
    by_contra hnone; push Not at hnone
    exact hlt.not_ge fun x hx ↦ hnone x hx
  let g : Ordinal.{v} → L := fun μ ↦
    if h : μ < (Order.succ #L).ord then (hex μ h).choose else 0
  have hmem : ∀ (μ : Ordinal.{v}) (h : μ < (Order.succ #L).ord),
      g μ ∈ upperDCentralSeries L D hAd (μ + 1) ∧
        g μ ∉ upperDCentralSeries L D hAd μ := fun μ h ↦ by
    simpa only [g, dite_eq_left h] using (hex μ h).choose_spec
  have hinj : Set.InjOn g (Set.Iio (Order.succ #L).ord) := fun μ₁ h₁ μ₂ h₂ heq ↦ by
    rcases lt_trichotomy μ₁ μ₂ with h12 | rfl | h21
    · exfalso; exact (hmem μ₂ h₂).2
        (heq ▸ upperDCentralSeries_mono L D hAd (Order.add_one_le_of_lt h12) (hmem μ₁ h₁).1)
    · rfl
    · exfalso; exact (hmem μ₁ h₁).2
        (heq.symm ▸ upperDCentralSeries_mono L D hAd (Order.add_one_le_of_lt h21) (hmem μ₂ h₂).1)
  have hle := Cardinal.lift_mk_le_lift_mk_of_injective (Set.injOn_iff_injective.mp hinj)
  have hmk : #(Set.Iio (Order.succ #L).ord) = Cardinal.lift.{v + 1} (Order.succ #L) := by
    simpa only [Set.coe_ofPred, Ordinal.card_typein, Cardinal.card_ord] using
      Ordinal.cardinalMk_Iio (Order.succ #L).ord
  rw [hmk, Cardinal.lift_lift, Cardinal.lift_le] at hle
  exact not_le_of_gt (Order.lt_succ #L) hle

/-- Stabilization existence for the upper `D`-central series. -/
theorem exists_upperDCentralSeries_eq_add_one :
    ∃ δ : Ordinal.{v}, upperDCentralSeries L D hAd δ = upperDCentralSeries L D hAd (δ + 1) :=
  let ⟨δ, _, hδ⟩ := exists_upperDCentralSeries_eq_add_one_lt L D hAd; ⟨δ, hδ⟩

/-- The `D`-upper central length `zl(L, D)` as the least ordinal where `upperDCentralSeries`
stabilizes. -/
noncomputable def upperDCentralLength : Ordinal.{v} :=
  sInf {δ : Ordinal.{v} | upperDCentralSeries L D hAd δ = upperDCentralSeries L D hAd (δ + 1)}

/-- Definitional formula for `upperDCentralLength L D hAd`. -/
theorem upperDCentralLength_def :
    upperDCentralLength L D hAd =
      sInf {δ : Ordinal.{v} |
        upperDCentralSeries L D hAd δ = upperDCentralSeries L D hAd (δ + 1)} := rfl

/-- The upper `D`-hypercenter `ζ_∞(L, D)` of `L`. -/
noncomputable def upperDHypercenter : LeftLeibnizIdeal R L :=
  upperDCentralSeries L D hAd (upperDCentralLength L D hAd)

/-- Definitional formula for `upperDHypercenter L D hAd`. -/
theorem upperDHypercenter_def :
    upperDHypercenter L D hAd = upperDCentralSeries L D hAd (upperDCentralLength L D hAd) := rfl

/-- The upper `D`-central length is strictly bounded by `(Order.succ #L).ord`. -/
theorem upperDCentralLength_lt_ord_succ :
    upperDCentralLength L D hAd < (Order.succ #L).ord := by
  obtain ⟨δ, hδlt, hδeq⟩ := exists_upperDCentralSeries_eq_add_one_lt L D hAd
  exact (csInf_le (OrderBot.bddBelow _) hδeq).trans_lt hδlt

/-- At `δ = upperDCentralLength L D hAd`, `ζ_{δ + 1}(L, D) = ζ_δ(L, D)`. -/
theorem upperDCentralSeries_upperDCentralLength_add_one :
    upperDCentralSeries L D hAd (upperDCentralLength L D hAd + 1) =
      upperDHypercenter L D hAd := by
  have hne : {δ : Ordinal.{v} |
      upperDCentralSeries L D hAd δ = upperDCentralSeries L D hAd (δ + 1)}.Nonempty :=
    exists_upperDCentralSeries_eq_add_one L D hAd
  exact (csInf_mem hne).symm

/-- Once `upperDCentralSeries` stabilizes at `δ`, it remains constant at all ordinals `ν ≥ δ`. -/
theorem upperDCentralSeries_eq_of_eq_add_one {δ ν : Ordinal.{v}}
    (hδ : upperDCentralSeries L D hAd δ = upperDCentralSeries L D hAd (δ + 1)) (hδν : δ ≤ ν) :
    upperDCentralSeries L D hAd ν = upperDCentralSeries L D hAd δ := by
  induction ν using Ordinal.limitRecOn with
  | zero => rw [nonpos_iff_eq_zero.mp hδν]
  | add_one μ ih =>
    rcases eq_or_lt_of_le hδν with rfl | hlt
    · rfl
    · rw [upperDCentralSeries_add_one, ih (Order.lt_add_one_iff.mp hlt),
        ← upperDCentralSeries_add_one, ← hδ]
  | limit o ho ih =>
    rcases eq_or_lt_of_le hδν with rfl | hlt
    · rfl
    · rw [upperDCentralSeries_limit L D hAd ho]
      refine le_antisymm (iSup_le fun μ ↦ ?_)
        (le_iSup (fun x : Set.Iio o ↦ upperDCentralSeries L D hAd x.val) ⟨δ, hlt⟩)
      rcases le_total μ.val δ with hle | hge
      · exact upperDCentralSeries_mono L D hAd hle
      · exact (ih μ.val μ.property hge).le

/-- Beyond `upperDCentralLength L D hAd`, `upperDCentralSeries` is constant at
`upperDHypercenter L D hAd`. -/
theorem upperDCentralSeries_eq_upperDHypercenter_of_le {ν : Ordinal.{v}}
    (hν : upperDCentralLength L D hAd ≤ ν) :
    upperDCentralSeries L D hAd ν = upperDHypercenter L D hAd :=
  upperDCentralSeries_eq_of_eq_add_one L D hAd
    (upperDCentralSeries_upperDCentralLength_add_one L D hAd).symm hν

/-- `upperDHypercenter L D hAd` equals the supremum of all `upperDCentralSeries L D hAd ν`. -/
theorem upperDHypercenter_eq_iSup :
    upperDHypercenter L D hAd = ⨆ ν : Ordinal.{v}, upperDCentralSeries L D hAd ν := by
  rw [upperDHypercenter_def]
  refine le_antisymm (le_iSup (fun ν ↦ upperDCentralSeries L D hAd ν) _) (iSup_le fun ν ↦ ?_)
  rcases le_total ν (upperDCentralLength L D hAd) with hle | hge
  · exact upperDCentralSeries_mono L D hAd hle
  · exact (upperDCentralSeries_eq_upperDHypercenter_of_le L D hAd hge).le

/-- `upperDCentralLength L D hAd = 0` if and only if `dCenter L D hAd = ⊥`. -/
theorem upperDCentralLength_eq_zero_iff :
    upperDCentralLength L D hAd = 0 ↔ dCenter L D hAd = ⊥ := by
  constructor
  · intro h0
    have h1 := upperDCentralSeries_upperDCentralLength_add_one L D hAd
    rwa [h0, zero_add, upperDCentralSeries_one, upperDHypercenter_def, h0,
      upperDCentralSeries_zero] at h1
  · intro hbot
    refine le_antisymm (csInf_le (OrderBot.bddBelow _) ?_) bot_le
    change upperDCentralSeries L D hAd 0 = upperDCentralSeries L D hAd (0 + 1)
    rw [zero_add, upperDCentralSeries_zero, upperDCentralSeries_one, hbot]

/-- The upper `D`-hypercenter is `D`-invariant. -/
theorem upperDHypercenter_isDInvariant :
    LeftLeibnizDerivation.IsDInvariant (upperDHypercenter L D hAd).toSubmodule D :=
  upperDCentralSeries_isDInvariant L D hAd _

/-- `upperDHypercenter` is a fixed point of `upperDCentralStep`. -/
theorem upperDCentralStep_upperDHypercenter :
    upperDCentralStep L D hAd (upperDHypercenter L D hAd) = upperDHypercenter L D hAd := by
  rw [upperDHypercenter_def, ← upperDCentralSeries_add_one]
  exact upperDCentralSeries_upperDCentralLength_add_one L D hAd

end UpperDStabilization

section QuotientShift

variable {R : Type u} (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable (D : LieSubalgebra R (LeftLeibnizDerivation R L)) (hAd : adSubalgebra R L ≤ D)

private lemma upperDCentralSeries_quotient_congr
    {I J : LeftLeibnizIdeal R L} (hEq : I = J)
    (hI : LeftLeibnizDerivation.IsDInvariant I.toSubmodule D)
    (hJ : LeftLeibnizDerivation.IsDInvariant J.toSubmodule D) (ν : Ordinal.{v}) (x : L) :
    I.mkQ x ∈ upperDCentralSeries (L ⧸ I) (I.quotientDerivSubalgebra D hI)
        (I.adSubalgebra_le_quotientDerivSubalgebra D hI hAd) ν ↔
      J.mkQ x ∈ upperDCentralSeries (L ⧸ J) (J.quotientDerivSubalgebra D hJ)
        (J.adSubalgebra_le_quotientDerivSubalgebra D hJ hAd) ν := by
  subst hEq; rfl

/-- First-step quotient shift for `upperDCentralSeries`:
`ζ_{1 + ν}(L, D) / ζ_1(L, D) = ζ_ν(L / ζ_1(L, D), D̄_1)`. -/
theorem upperDCentralSeries_quotient_one (ν : Ordinal.{v}) :
    (upperDCentralSeries L D hAd (1 + ν)).map (dCenter L D hAd).mkQ =
      upperDCentralSeries (L ⧸ dCenter L D hAd)
        ((dCenter L D hAd).quotientDerivSubalgebra D
          (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd))
        ((dCenter L D hAd).adSubalgebra_le_quotientDerivSubalgebra D
          (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd) hAd) ν := by
  let Z₁ := dCenter L D hAd
  let J₁ := upperDCentralSeries L D hAd 1
  have hEq : J₁ = Z₁ := upperDCentralSeries_one L D hAd
  have hZ₁_le : Z₁ ≤ upperDCentralSeries L D hAd (1 + ν) := by
    rw [← hEq]; exact upperDCentralSeries_mono L D hAd le_self_add
  have hJ₁_le : J₁ ≤ upperDCentralSeries L D hAd (1 + ν) :=
    upperDCentralSeries_mono L D hAd le_self_add
  ext q; obtain ⟨x, rfl⟩ := Z₁.mkQ_surjective q
  rw [mem_map_mkQ_iff_mem L hZ₁_le x, ← mem_map_mkQ_iff_mem L hJ₁_le x,
    upperDCentralSeries_quotient_add L D hAd 1 ν]
  exact upperDCentralSeries_quotient_congr L D hAd hEq
    (upperDCentralSeries_isDInvariant L D hAd 1)
    (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd) ν x

/-- Comap form of the first-step quotient shift for any ordinal `ν`. -/
theorem upperDCentralSeries_one_add_eq_comap (ν : Ordinal.{v}) :
    upperDCentralSeries L D hAd (1 + ν) =
      (upperDCentralSeries (L ⧸ dCenter L D hAd)
        ((dCenter L D hAd).quotientDerivSubalgebra D
          (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd))
        ((dCenter L D hAd).adSubalgebra_le_quotientDerivSubalgebra D
          (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd) hAd)
        ν).comap (dCenter L D hAd).mkQ := by
  have hZ₁_le : dCenter L D hAd ≤ upperDCentralSeries L D hAd (1 + ν) := by
    rw [← upperDCentralSeries_one L D hAd]; exact upperDCentralSeries_mono L D hAd le_self_add
  ext x
  rw [LeftLeibnizIdeal.mem_comap, ← upperDCentralSeries_quotient_one L D hAd ν]
  exact (mem_map_mkQ_iff_mem L hZ₁_le x).symm

/-- Natural-number comap form of the first-step quotient shift. -/
theorem upperDCentralSeries_nat_succ_eq_comap (n : ℕ) :
    upperDCentralSeries L D hAd ((n + 1 : ℕ) : Ordinal.{v}) =
      (upperDCentralSeries (L ⧸ dCenter L D hAd)
        ((dCenter L D hAd).quotientDerivSubalgebra D
          (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd))
        ((dCenter L D hAd).adSubalgebra_le_quotientDerivSubalgebra D
          (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd) hAd)
        (n : ℕ)).comap (dCenter L D hAd).mkQ := by
  rw [Nat.cast_add_one, Nat.cast_add_one_comm]
  exact upperDCentralSeries_one_add_eq_comap L D hAd n

/-- First-step membership bound: `dCenter L D hAd ≤ upperDCentralSeries L D hAd (n + 1)`. -/
theorem dCenter_le_upperDCentralSeries_nat_succ (n : ℕ) :
    dCenter L D hAd ≤ upperDCentralSeries L D hAd ((n + 1 : ℕ) : Ordinal.{v}) := by
  rw [← upperDCentralSeries_one L D hAd]
  refine upperDCentralSeries_mono L D hAd ?_
  rw [Nat.cast_add_one, Nat.cast_add_one_comm]; exact le_self_add

/-- Image of `upperDCentralSeries L D hAd (n + 1)` under `(dCenter L D hAd).mkQ`. -/
theorem upperDCentralSeries_nat_succ_map_mkQ (n : ℕ) :
    (upperDCentralSeries L D hAd ((n + 1 : ℕ) : Ordinal.{v})).map (dCenter L D hAd).mkQ =
      upperDCentralSeries (L ⧸ dCenter L D hAd)
        ((dCenter L D hAd).quotientDerivSubalgebra D
          (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd))
        ((dCenter L D hAd).adSubalgebra_le_quotientDerivSubalgebra D
          (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd) hAd) (n : ℕ) := by
  rw [Nat.cast_add_one, Nat.cast_add_one_comm]
  exact upperDCentralSeries_quotient_one L D hAd n

/-- Third isomorphism equivalence for the first-step shifted upper `D`-central series:
`(L / ζ_1(L, D)) / ζ_n(L / ζ_1(L, D), D̄_1) ≃ L / ζ_{n + 1}(L, D)`. -/
noncomputable def quotientUpperDCentralSeriesEquiv (n : ℕ) :
    LeibnizEquiv R
      ((L ⧸ dCenter L D hAd) ⧸
        upperDCentralSeries (L ⧸ dCenter L D hAd)
          ((dCenter L D hAd).quotientDerivSubalgebra D
            (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd))
          ((dCenter L D hAd).adSubalgebra_le_quotientDerivSubalgebra D
            (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd) hAd)
          (n : ℕ))
      (L ⧸ upperDCentralSeries L D hAd ((n + 1 : ℕ) : Ordinal.{v})) :=
  let eqv₁ :
      LeibnizEquiv R
        ((L ⧸ dCenter L D hAd) ⧸
          upperDCentralSeries (L ⧸ dCenter L D hAd)
            ((dCenter L D hAd).quotientDerivSubalgebra D
              (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd))
            ((dCenter L D hAd).adSubalgebra_le_quotientDerivSubalgebra D
              (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd) hAd)
            (n : ℕ))
        ((L ⧸ dCenter L D hAd) ⧸
          (upperDCentralSeries L D hAd ((n + 1 : ℕ) : Ordinal.{v})).map
            (dCenter L D hAd).mkQ) :=
    { toLinearEquiv := Submodule.quotEquivOfEq _ _
        (congrArg LeftLeibnizIdeal.toSubmodule
          (upperDCentralSeries_nat_succ_map_mkQ L D hAd n).symm)
      map_lie' := fun a b ↦ by
        induction a, b using Quotient.inductionOn₂ with | _ a' b' => rfl }
  eqv₁.trans
    (LeftLeibnizIdeal.quotientQuotientEquivQuotient
      (dCenter_le_upperDCentralSeries_nat_succ L D hAd n))

@[simp] theorem quotientUpperDCentralSeriesEquiv_mk_mk (n : ℕ) (x : L) :
    quotientUpperDCentralSeriesEquiv L D hAd n
        ((upperDCentralSeries (L ⧸ dCenter L D hAd)
          ((dCenter L D hAd).quotientDerivSubalgebra D
            (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd))
          ((dCenter L D hAd).adSubalgebra_le_quotientDerivSubalgebra D
            (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd) hAd)
          (n : ℕ)).mkQ ((dCenter L D hAd).mkQ x)) =
      (upperDCentralSeries L D hAd ((n + 1 : ℕ) : Ordinal.{v})).mkQ x := rfl

@[simp] theorem quotientUpperDCentralSeriesEquiv_symm_mk (n : ℕ) (x : L) :
    (quotientUpperDCentralSeriesEquiv L D hAd n).symm
        ((upperDCentralSeries L D hAd ((n + 1 : ℕ) : Ordinal.{v})).mkQ x) =
      (upperDCentralSeries (L ⧸ dCenter L D hAd)
        ((dCenter L D hAd).quotientDerivSubalgebra D
          (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd))
        ((dCenter L D hAd).adSubalgebra_le_quotientDerivSubalgebra D
          (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd) hAd)
        (n : ℕ)).mkQ ((dCenter L D hAd).mkQ x) := rfl

/-- If `upperDCentralLength L D hAd = 1 + δ`, then the quotient by `dCenter L D hAd` has upper
central length `δ`. -/
theorem upperDCentralLength_quotient_of_eq_one_add {δ : Ordinal.{v}}
    (hLen : upperDCentralLength L D hAd = 1 + δ) :
    upperDCentralLength (L ⧸ dCenter L D hAd)
        ((dCenter L D hAd).quotientDerivSubalgebra D
          (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd))
        ((dCenter L D hAd).adSubalgebra_le_quotientDerivSubalgebra D
          (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd) hAd) = δ := by
  let Z₁ := dCenter L D hAd
  let hZ₁ := LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd
  let D₁ := Z₁.quotientDerivSubalgebra D hZ₁
  let hAd₁ := Z₁.adSubalgebra_le_quotientDerivSubalgebra D hZ₁ hAd
  have h1 : upperDCentralSeries (L ⧸ Z₁) D₁ hAd₁ δ =
      upperDCentralSeries (L ⧸ Z₁) D₁ hAd₁ (δ + 1) := by
    rw [← upperDCentralSeries_quotient_one L D hAd δ,
      ← upperDCentralSeries_quotient_one L D hAd (δ + 1), ← add_assoc, ← hLen,
      upperDCentralSeries_upperDCentralLength_add_one L D hAd, upperDHypercenter_def]
  have hle : upperDCentralLength (L ⧸ Z₁) D₁ hAd₁ ≤ δ := csInf_le (OrderBot.bddBelow _) h1
  have hge : δ ≤ upperDCentralLength (L ⧸ Z₁) D₁ hAd₁ := by
    let θ' := upperDCentralLength (L ⧸ Z₁) D₁ hAd₁
    have hθ' : upperDCentralSeries (L ⧸ Z₁) D₁ hAd₁ θ' =
        upperDCentralSeries (L ⧸ Z₁) D₁ hAd₁ (θ' + 1) := by
      rw [← upperDHypercenter_def (L ⧸ Z₁) D₁ hAd₁,
        ← upperDCentralSeries_upperDCentralLength_add_one (L ⧸ Z₁) D₁ hAd₁]
    have hup : upperDCentralSeries L D hAd (1 + θ') =
        upperDCentralSeries L D hAd ((1 + θ') + 1) := by
      rw [add_assoc, upperDCentralSeries_one_add_eq_comap L D hAd θ',
        upperDCentralSeries_one_add_eq_comap L D hAd (θ' + 1), hθ']
    have hlen_le : upperDCentralLength L D hAd ≤ 1 + θ' := csInf_le (OrderBot.bddBelow _) hup
    rw [hLen] at hlen_le
    exact (add_le_add_iff_left 1).mp hlen_le
  exact le_antisymm hle hge

/-- Finite successor specialization: if `upperDCentralLength L D hAd = m + 1`, then the quotient
by `dCenter L D hAd` has upper central length `m`. -/
theorem upperDCentralLength_quotient_of_eq_succ (m : ℕ)
    (hLen : upperDCentralLength L D hAd = ((m + 1 : ℕ) : Ordinal.{v})) :
    upperDCentralLength (L ⧸ dCenter L D hAd)
        ((dCenter L D hAd).quotientDerivSubalgebra D
          (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd))
        ((dCenter L D hAd).adSubalgebra_le_quotientDerivSubalgebra D
          (LeftLeibnizDerivation.dCenter_isDInvariant (L := L) hAd) hAd) =
      (m : Ordinal.{v}) := by
  rw [Nat.cast_add_one, Nat.cast_add_one_comm] at hLen
  exact upperDCentralLength_quotient_of_eq_one_add L D hAd hLen

end QuotientShift

/-! ### Lower `D`-central series, filtration, quotients, and annihilation duality -/

section LowerDCentralSeries

variable {R : Type u} (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable (D : LieSubalgebra R (LeftLeibnizDerivation R L))

/-- The transfinite lower `D`-central series `(γ_ν(L, D))` indexed by ordinals `ν : Ordinal.{v}`
in `1`-based convention (`γ_0 = γ_1 = ⊤`, `γ_2 = [L, D]`, `γ_{ν + 1} = [γ_ν, D]` for `1 ≤ ν`, and
infima at limit ordinals). -/
noncomputable def lowerDCentralSeries (ν : Ordinal.{v}) : Submodule R L :=
  Ordinal.limitRecOn ν ⊤ (fun o IH ↦ if o = 0 then ⊤ else dBracket L D IH)
    fun o _ rec ↦ ⨅ μ : Set.Iio o, rec μ.val μ.property

@[simp] theorem lowerDCentralSeries_zero : lowerDCentralSeries L D 0 = ⊤ :=
  Ordinal.limitRecOn_zero ..

@[simp] theorem lowerDCentralSeries_one : lowerDCentralSeries L D 1 = ⊤ := by
  rw [lowerDCentralSeries, ← zero_add (1 : Ordinal.{v}), Ordinal.limitRecOn_add_one]
  simp only [ite_true]

/-- Successor formula for `lowerDCentralSeries L D` when `1 ≤ ν`. -/
theorem lowerDCentralSeries_add_one {ν : Ordinal.{v}} (hν : 1 ≤ ν) :
    lowerDCentralSeries L D (ν + 1) = dBracket L D (lowerDCentralSeries L D ν) := by
  have hne : ν ≠ 0 := (zero_lt_one.trans_le hν).ne'
  rw [lowerDCentralSeries, Ordinal.limitRecOn_add_one]
  simp only [hne, ite_false]
  rfl

/-- At index `2`, `lowerDCentralSeries L D 2` equals `dDerived L D`. -/
theorem lowerDCentralSeries_two : lowerDCentralSeries L D 2 = dDerived L D := by
  rw [← one_add_one_eq_two, lowerDCentralSeries_add_one L D le_rfl, lowerDCentralSeries_one,
    dDerived_def]

/-- Successor formula at finite `n + 2` for `lowerDCentralSeries L D`. -/
theorem lowerDCentralSeries_nat_succ_succ (n : ℕ) :
    lowerDCentralSeries L D ((n + 2 : ℕ) : Ordinal.{v}) =
      dBracket L D (lowerDCentralSeries L D ((n + 1 : ℕ) : Ordinal.{v})) := by
  have h1 : (1 : Ordinal.{v}) ≤ ((n + 1 : ℕ) : Ordinal.{v}) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  rw [Nat.cast_add_one (n + 1), lowerDCentralSeries_add_one L D h1]

/-- Limit ordinal value of `lowerDCentralSeries L D`. -/
theorem lowerDCentralSeries_limit {o : Ordinal.{v}} (ho : Order.IsSuccLimit o) :
    lowerDCentralSeries L D o = ⨅ μ : Set.Iio o, lowerDCentralSeries L D μ.val :=
  Ordinal.limitRecOn_limit _ _ _ _ ho

/-- Every term `lowerDCentralSeries L D ν` is `D`-invariant. -/
theorem lowerDCentralSeries_isDInvariant (ν : Ordinal.{v}) :
    LeftLeibnizDerivation.IsDInvariant (lowerDCentralSeries L D ν) D := by
  induction ν using Ordinal.limitRecOn with
  | zero => rw [lowerDCentralSeries_zero]; exact LeftLeibnizDerivation.isDInvariant_top D
  | add_one o ih =>
    by_cases ho : o = 0
    · subst ho; rw [zero_add, lowerDCentralSeries_one]
      exact LeftLeibnizDerivation.isDInvariant_top D
    · rw [lowerDCentralSeries_add_one L D (Order.one_le_iff_ne_zero.mpr ho)]
      exact LeftLeibnizDerivation.isDInvariant_dBracket ih
  | limit o ho ih =>
    rw [lowerDCentralSeries_limit L D ho]
    exact LeftLeibnizDerivation.isDInvariant_iInf fun μ ↦ ih μ.val μ.property

/-- Every successor step of `lowerDCentralSeries` is contained in the previous term. -/
theorem lowerDCentralSeries_add_one_le (ν : Ordinal.{v}) :
    lowerDCentralSeries L D (ν + 1) ≤ lowerDCentralSeries L D ν := by
  by_cases hν : ν = 0
  · subst hν; rw [zero_add, lowerDCentralSeries_one, lowerDCentralSeries_zero]
  · rw [lowerDCentralSeries_add_one L D (Order.one_le_iff_ne_zero.mpr hν), dBracket_le_iff]
    exact lowerDCentralSeries_isDInvariant L D ν

/-- The lower `D`-central series is antitone in the ordinal index. -/
theorem lowerDCentralSeries_antitone : Antitone (lowerDCentralSeries L D) := by
  intro μ ν hμν
  induction ν using Ordinal.limitRecOn generalizing μ with
  | zero => rw [nonpos_iff_eq_zero.mp hμν]
  | add_one ν ih =>
    rcases eq_or_lt_of_le hμν with rfl | hlt
    · exact le_rfl
    · exact (lowerDCentralSeries_add_one_le L D ν).trans (ih (Order.lt_add_one_iff.mp hlt))
  | limit o ho _ =>
    rcases eq_or_lt_of_le hμν with rfl | hlt
    · exact le_rfl
    · rw [lowerDCentralSeries_limit L D ho]
      exact iInf_le (fun x : Set.Iio o ↦ lowerDCentralSeries L D x.val) ⟨μ, hlt⟩

/-- Monotonicity of `lowerDCentralSeries` in `D`. -/
theorem lowerDCentralSeries_mono_deriv {D₁ D₂ : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (hD : D₁ ≤ D₂) (ν : Ordinal.{v}) :
    lowerDCentralSeries L D₁ ν ≤ lowerDCentralSeries L D₂ ν := by
  induction ν using Ordinal.limitRecOn with
  | zero => rw [lowerDCentralSeries_zero, lowerDCentralSeries_zero]
  | add_one o ih =>
    by_cases ho : o = 0
    · subst ho; rw [zero_add, lowerDCentralSeries_one, lowerDCentralSeries_one]
    · have h1 := Order.one_le_iff_ne_zero.mpr ho
      rw [lowerDCentralSeries_add_one L D₁ h1, lowerDCentralSeries_add_one L D₂ h1]
      exact dBracket_mono L hD ih
  | limit o ho ih =>
    rw [lowerDCentralSeries_limit L D₁ ho, lowerDCentralSeries_limit L D₂ ho]
    exact iInf_mono fun μ ↦ ih μ.val μ.property

/-- Every term `lowerDCentralSeries L D ν` is a left Leibniz subalgebra when
`adSubalgebra R L ≤ D`. -/
noncomputable def lowerDCentralSeriesSubalgebra (hAd : adSubalgebra R L ≤ D)
    (ν : Ordinal.{v}) : LeftLeibnizSubalgebra R L where
  toSubmodule := lowerDCentralSeries L D ν
  lie_mem' {x y} _ hy := by
    simpa [leftMulDeriv_apply] using lowerDCentralSeries_isDInvariant L D ν
      (leftMulDeriv R L x) (hAd (leftMulDeriv_mem_adIdeal R L x)) y hy

@[simp] theorem lowerDCentralSeriesSubalgebra_toSubmodule (hAd : adSubalgebra R L ≤ D)
    (ν : Ordinal.{v}) :
    (lowerDCentralSeriesSubalgebra L D hAd ν).toSubmodule = lowerDCentralSeries L D ν := rfl

@[simp] theorem mem_lowerDCentralSeriesSubalgebra_iff (hAd : adSubalgebra R L ≤ D)
    (ν : Ordinal.{v}) {x : L} :
    x ∈ lowerDCentralSeriesSubalgebra L D hAd ν ↔ x ∈ lowerDCentralSeries L D ν := Iff.rfl

private lemma mem_of_dBracket_linearMap (M N : Submodule R L) (φ : L →ₗ[R] L)
    (hgen : ∀ α ∈ D, ∀ u ∈ M, φ (α u) ∈ N) {w : L} (hw : w ∈ dBracket L D M) :
    φ w ∈ N := by
  rw [dBracket_def] at hw
  induction hw using Submodule.span_induction with
  | mem _ h => obtain ⟨α, hα, u, hu, rfl⟩ := h; exact hgen α hα u hu
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- Bracket filtration `[γ_i(L, D), γ_j(L, D)] ≤ γ_{i + j}(L, D)` for `1 ≤ i, j : ℕ`. -/
theorem dBracket_lowerDCentralSeries_le (hAd : adSubalgebra R L ≤ D)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    bracketSubmodule R L (lowerDCentralSeries L D (i : ℕ))
        (lowerDCentralSeries L D (j : ℕ)) ≤
      lowerDCentralSeries L D ((i + j : ℕ) : Ordinal.{v}) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; clear hi
  induction k generalizing j with
  | zero =>
    rw [zero_add, Nat.cast_one, lowerDCentralSeries_one, bracketSubmodule_le_iff]
    intro a _ v hv
    have hjord : (1 : Ordinal.{v}) ≤ (j : Ordinal.{v}) := by exact_mod_cast hj
    rw [show ((1 + j : ℕ) : Ordinal.{v}) = (j : Ordinal.{v}) + 1 by
      rw [Nat.add_comm 1 j, Nat.cast_add_one], lowerDCentralSeries_add_one L D hjord]
    simpa [leftMulDeriv_apply] using apply_mem_dBracket L (hAd (leftMulDeriv_mem_adIdeal R L a)) hv
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, lowerDCentralSeries_nat_succ_succ L D k,
      bracketSubmodule_le_iff]
    intro w hw v hv
    refine mem_of_dBracket_linearMap L D _ _ (LinearMap.flip (bracketBil R L) v)
      (fun α hα u hu ↦ ?_) hw
    change ⁅α u, v⁆ ∈ _
    rw [show ⁅α u, v⁆ = α ⁅u, v⁆ - ⁅u, α v⁆ by
      rw [LeftLeibnizDerivation.map_lie, add_sub_cancel_right]]
    have h1_term : α ⁅u, v⁆ ∈ lowerDCentralSeries L D ((k + 1 + 1 + j : ℕ) : Ordinal.{v}) := by
      have huv := ih hj (lie_mem_bracketSubmodule hu hv)
      have hord : (1 : Ordinal.{v}) ≤ ((k + 1 + j : ℕ) : Ordinal.{v}) := by
        exact_mod_cast Nat.le_trans hk1 (Nat.le_add_right _ j)
      rw [show ((k + 1 + 1 + j : ℕ) : Ordinal.{v}) = ((k + 1 + j : ℕ) : Ordinal.{v}) + 1 by
        rw [Nat.add_right_comm, Nat.cast_add_one], lowerDCentralSeries_add_one L D hord]
      exact apply_mem_dBracket L hα huv
    have h2_term : ⁅u, α v⁆ ∈ lowerDCentralSeries L D ((k + 1 + 1 + j : ℕ) : Ordinal.{v}) := by
      have hjord : (1 : Ordinal.{v}) ≤ (j : Ordinal.{v}) := by exact_mod_cast hj
      have hαv : α v ∈ lowerDCentralSeries L D ((j + 1 : ℕ) : Ordinal.{v}) := by
        rw [Nat.cast_add_one, lowerDCentralSeries_add_one L D hjord]
        exact apply_mem_dBracket L hα hv
      have huv' := ih (Nat.succ_le_succ (Nat.zero_le j)) (lie_mem_bracketSubmodule hu hαv)
      rwa [show k + 1 + (j + 1) = k + 1 + 1 + j by omega] at huv'
    exact Submodule.sub_mem _ h1_term h2_term

/-- Every finite term `γ_{n + 1}(L, D)` is a two-sided `LeftLeibnizIdeal R L` when
`adSubalgebra R L ≤ D`. -/
noncomputable def lowerDCentralSeriesIdeal (hAd : adSubalgebra R L ≤ D)
    (n : ℕ) : LeftLeibnizIdeal R L where
  toSubmodule := lowerDCentralSeries L D ((n + 1 : ℕ) : Ordinal.{v})
  lie_mem_left' {x y} hx := by
    have hy : y ∈ lowerDCentralSeries L D (1 : ℕ) := by
      rw [Nat.cast_one, lowerDCentralSeries_one]; exact Submodule.mem_top
    have hbr := dBracket_lowerDCentralSeries_le L D hAd (Nat.succ_le_succ (Nat.zero_le n))
      le_rfl (lie_mem_bracketSubmodule hx hy)
    exact lowerDCentralSeries_antitone L D (by exact_mod_cast Nat.le_succ (n + 1)) hbr
  lie_mem_right' {x y} hy := by
    simpa [leftMulDeriv_apply] using lowerDCentralSeries_isDInvariant L D
      ((n + 1 : ℕ) : Ordinal.{v}) (leftMulDeriv R L x) (hAd (leftMulDeriv_mem_adIdeal R L x)) y hy

@[simp] theorem lowerDCentralSeriesIdeal_toSubmodule (hAd : adSubalgebra R L ≤ D) (n : ℕ) :
    (lowerDCentralSeriesIdeal L D hAd n).toSubmodule =
      lowerDCentralSeries L D ((n + 1 : ℕ) : Ordinal.{v}) := rfl

@[simp] theorem mem_lowerDCentralSeriesIdeal_iff (hAd : adSubalgebra R L ≤ D) (n : ℕ) {x : L} :
    x ∈ lowerDCentralSeriesIdeal L D hAd n ↔
      x ∈ lowerDCentralSeries L D ((n + 1 : ℕ) : Ordinal.{v}) := Iff.rfl

private lemma map_dBracket_mkQ (I : LeftLeibnizIdeal R L)
    (hI : LeftLeibnizDerivation.IsDInvariant I.toSubmodule D) (M : Submodule R L) :
    (dBracket L D M).map (I.mkQ : L →ₗ[R] L ⧸ I) =
      dBracket (L ⧸ I) (I.quotientDerivSubalgebra D hI) (M.map (I.mkQ : L →ₗ[R] L ⧸ I)) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, dBracket_le_iff]
    intro α hα x hx
    change I.mkQ (α x) ∈ dBracket (L ⧸ I) (I.quotientDerivSubalgebra D hI)
      (M.map (I.mkQ : L →ₗ[R] L ⧸ I))
    rw [← I.quotientDerivHom_apply_mkQ D hI ⟨α, hα⟩ x]
    exact apply_mem_dBracket (L ⧸ I)
      ((I.mem_quotientDerivSubalgebra_iff D hI).mpr ⟨⟨α, hα⟩, rfl⟩) (Submodule.mem_map_of_mem hx)
  · rw [dBracket_le_iff]
    intro β hβ q hq
    obtain ⟨α, rfl⟩ := (I.mem_quotientDerivSubalgebra_iff D hI).mp hβ
    obtain ⟨x, hx, rfl⟩ := hq
    change I.quotientDerivHom D hI α (I.mkQ x) ∈ (dBracket L D M).map (I.mkQ : L →ₗ[R] L ⧸ I)
    rw [I.quotientDerivHom_apply_mkQ]
    exact Submodule.mem_map_of_mem (apply_mem_dBracket L α.property hx)

/-- Quotient compatibility of the finite lower `D`-central series:
`γ_{n + 1}(L / I, D̄) = (γ_{n + 1}(L, D) + I) / I`. -/
theorem lowerDCentralSeries_quotient_nat (I : LeftLeibnizIdeal R L)
    (hI : LeftLeibnizDerivation.IsDInvariant I.toSubmodule D) (n : ℕ) :
    (lowerDCentralSeries L D ((n + 1 : ℕ) : Ordinal.{v})).map (I.mkQ : L →ₗ[R] L ⧸ I) =
      lowerDCentralSeries (L ⧸ I) (I.quotientDerivSubalgebra D hI)
        ((n + 1 : ℕ) : Ordinal.{v}) := by
  induction n with
  | zero =>
    rw [zero_add, Nat.cast_one, lowerDCentralSeries_one, lowerDCentralSeries_one,
      Submodule.map_top, LinearMap.range_eq_top.mpr I.mkQ_surjective]
  | succ n ih =>
    rw [lowerDCentralSeries_nat_succ_succ L D n,
      lowerDCentralSeries_nat_succ_succ (L ⧸ I) (I.quotientDerivSubalgebra D hI) n,
      map_dBracket_mkQ L D I hI, ih]

private lemma deriv_apply_mem_upper_pred {hAd : adSubalgebra R L ≤ D} {m : ℕ} (hm : 1 ≤ m) {z : L}
    (hz : z ∈ upperDCentralSeries L D hAd (m : ℕ)) {α : LeftLeibnizDerivation R L} (hα : α ∈ D) :
    α z ∈ upperDCentralSeries L D hAd ((m - 1 : ℕ) : Ordinal.{v}) := by
  have hm_eq : (m : Ordinal.{v}) = ((m - 1 : ℕ) : Ordinal.{v}) + 1 := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hm]
  rw [hm_eq, upperDCentralSeries_add_one, mem_upperDCentralStep_iff] at hz
  exact hz.1 α hα

private lemma bracketSubmodule_upper_lower_both (hAd : adSubalgebra R L ≤ D) :
    ∀ k i : ℕ, k + 1 ≤ i →
      bracketSubmodule R L (upperDCentralSeries L D hAd (i : ℕ)).toSubmodule
          (lowerDCentralSeries L D ((k + 1 : ℕ) : Ordinal.{v})) ≤
        (upperDCentralSeries L D hAd ((i - (k + 1) : ℕ) : Ordinal.{v})).toSubmodule ∧
      bracketSubmodule R L (lowerDCentralSeries L D ((k + 1 : ℕ) : Ordinal.{v}))
          (upperDCentralSeries L D hAd (i : ℕ)).toSubmodule ≤
        (upperDCentralSeries L D hAd ((i - (k + 1) : ℕ) : Ordinal.{v})).toSubmodule := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [zero_add, Nat.cast_one, lowerDCentralSeries_one]
    have hi_eq : (i : Ordinal.{v}) = ((i - 1 : ℕ) : Ordinal.{v}) + 1 := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hi]
    constructor <;> rw [bracketSubmodule_le_iff]
    · intro z hz y _
      rw [LeftLeibnizIdeal.mem_toSubmodule, hi_eq, upperDCentralSeries_add_one,
        mem_upperDCentralStep_iff] at hz
      exact hz.2 y
    · intro y _ z hz
      simpa [leftMulDeriv_apply] using
        deriv_apply_mem_upper_pred L D hi hz (hAd (leftMulDeriv_mem_adIdeal R L y))
  | succ k ih =>
    intro i hi
    obtain ⟨ihL, ihR⟩ := ih i (Nat.le_of_succ_le hi)
    obtain ⟨ihL', ihR'⟩ := ih (i - 1) (by omega)
    have h1 : 1 ≤ i := by omega
    have hsub1 : 1 ≤ i - (k + 1) := by omega
    have hsub_eq1 : i - (k + 1) - 1 = i - (k + 2) := by omega
    have hsub_eq2 : i - 1 - (k + 1) = i - (k + 2) := by omega
    rw [lowerDCentralSeries_nat_succ_succ L D k]
    constructor <;> rw [bracketSubmodule_le_iff]
    · intro z hz w hw
      refine mem_of_dBracket_linearMap L D _ _ (leftMul R L z) (fun α hα u hu ↦ ?_) hw
      change ⁅z, α u⁆ ∈ _
      rw [show ⁅z, α u⁆ = α ⁅z, u⁆ - ⁅α z, u⁆ by rw [LeftLeibnizDerivation.map_lie]; abel]
      have hA := deriv_apply_mem_upper_pred L D hsub1 (ihL (lie_mem_bracketSubmodule hz hu)) hα
      have hB := ihL' (lie_mem_bracketSubmodule (deriv_apply_mem_upper_pred L D h1 hz hα) hu)
      rw [hsub_eq1] at hA; rw [LeftLeibnizIdeal.mem_toSubmodule, hsub_eq2] at hB
      exact Submodule.sub_mem _ hA hB
    · intro w hw z hz
      refine mem_of_dBracket_linearMap L D _ _ (LinearMap.flip (bracketBil R L) z)
        (fun α hα u hu ↦ ?_) hw
      change ⁅α u, z⁆ ∈ _
      rw [show ⁅α u, z⁆ = α ⁅u, z⁆ - ⁅u, α z⁆ by
        rw [LeftLeibnizDerivation.map_lie, add_sub_cancel_right]]
      have hA := deriv_apply_mem_upper_pred L D hsub1 (ihR (lie_mem_bracketSubmodule hu hz)) hα
      have hB := ihR' (lie_mem_bracketSubmodule hu (deriv_apply_mem_upper_pred L D h1 hz hα))
      rw [hsub_eq1] at hA; rw [LeftLeibnizIdeal.mem_toSubmodule, hsub_eq2] at hB
      exact Submodule.sub_mem _ hA hB

/-- Annihilation filtration on the left: `[ζ_i(L, D), γ_j(L, D)] ≤ ζ_{i - j}(L, D)`. -/
theorem bracketSubmodule_upperDCentralSeries_lowerDCentralSeries_le
    (hAd : adSubalgebra R L ≤ D) {i j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) :
    bracketSubmodule R L (upperDCentralSeries L D hAd (i : ℕ)).toSubmodule
        (lowerDCentralSeries L D (j : ℕ)) ≤
      (upperDCentralSeries L D hAd ((i - j : ℕ) : Ordinal.{v})).toSubmodule := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact (bracketSubmodule_upper_lower_both L D hAd k i hji).1

/-- Annihilation filtration on the right: `[γ_j(L, D), ζ_i(L, D)] ≤ ζ_{i - j}(L, D)`. -/
theorem bracketSubmodule_lowerDCentralSeries_upperDCentralSeries_le
    (hAd : adSubalgebra R L ≤ D) {i j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i) :
    bracketSubmodule R L (lowerDCentralSeries L D (j : ℕ))
        (upperDCentralSeries L D hAd (i : ℕ)).toSubmodule ≤
      (upperDCentralSeries L D hAd ((i - j : ℕ) : Ordinal.{v})).toSubmodule := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact (bracketSubmodule_upper_lower_both L D hAd k i hji).2

/-- Mutual annihilation at equal index `m ≥ 1`: if `z ∈ ζ_m(L, D)` and `u ∈ γ_m(L, D)`, then
`⁅z, u⁆ = 0`. -/
theorem lie_eq_zero_of_mem_upperDCentralSeries_of_mem_lowerDCentralSeries
    {D : LieSubalgebra R (LeftLeibnizDerivation R L)} (hAd : adSubalgebra R L ≤ D)
    {m : ℕ} (hm : 1 ≤ m) {z u : L}
    (hz : z ∈ upperDCentralSeries L D hAd (m : ℕ))
    (hu : u ∈ lowerDCentralSeries L D (m : ℕ)) : ⁅z, u⁆ = 0 := by
  have hm := bracketSubmodule_upperDCentralSeries_lowerDCentralSeries_le L D hAd hm le_rfl
    (lie_mem_bracketSubmodule hz hu)
  rwa [Nat.sub_self, Nat.cast_zero, upperDCentralSeries_zero, LeftLeibnizIdeal.bot_toSubmodule,
    Submodule.mem_bot] at hm

/-- Mutual annihilation at equal index `m ≥ 1`: if `u ∈ γ_m(L, D)` and `z ∈ ζ_m(L, D)`, then
`⁅u, z⁆ = 0`. -/
theorem lie_eq_zero_of_mem_lowerDCentralSeries_of_mem_upperDCentralSeries
    {D : LieSubalgebra R (LeftLeibnizDerivation R L)} (hAd : adSubalgebra R L ≤ D)
    {m : ℕ} (hm : 1 ≤ m) {u z : L}
    (hu : u ∈ lowerDCentralSeries L D (m : ℕ))
    (hz : z ∈ upperDCentralSeries L D hAd (m : ℕ)) : ⁅u, z⁆ = 0 := by
  have hm := bracketSubmodule_lowerDCentralSeries_upperDCentralSeries_le L D hAd hm le_rfl
    (lie_mem_bracketSubmodule hu hz)
  rwa [Nat.sub_self, Nat.cast_zero, upperDCentralSeries_zero, LeftLeibnizIdeal.bot_toSubmodule,
    Submodule.mem_bot] at hm

/-- If `γ_{m + 1}(L, D) = ⊥`, then `γ_{m + 1 - k}(L, D) ≤ ζ_k(L, D)` for all `k ≤ m`. -/
theorem lowerDCentralSeries_sub_le_upperDCentralSeries_of_eq_bot
    (hAd : adSubalgebra R L ≤ D) {m k : ℕ}
    (hbot : lowerDCentralSeries L D ((m + 1 : ℕ) : Ordinal.{v}) = ⊥) (hk : k ≤ m) :
    lowerDCentralSeries L D ((m + 1 - k : ℕ) : Ordinal.{v}) ≤
      (upperDCentralSeries L D hAd (k : ℕ)).toSubmodule := by
  induction k with
  | zero =>
    rw [Nat.sub_zero, Nat.cast_zero, upperDCentralSeries_zero, LeftLeibnizIdeal.bot_toSubmodule,
      hbot]
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hk)
    intro x hx
    rw [LeftLeibnizIdeal.mem_toSubmodule, Nat.cast_add_one, upperDCentralSeries_add_one,
      mem_upperDCentralStep_iff]
    have hsucc_eq : m + 1 - (k + 1) + 1 = m + 1 - k := by omega
    have hge1 : 1 ≤ m + 1 - (k + 1) := by omega
    refine ⟨fun α hα ↦ ihk ?_, fun y ↦ ihk ?_⟩
    · rw [show ((m + 1 - k : ℕ) : Ordinal.{v}) =
          ((m + 1 - (k + 1) : ℕ) : Ordinal.{v}) + 1 by rw [← Nat.cast_add_one, hsucc_eq],
        lowerDCentralSeries_add_one L D (by exact_mod_cast hge1)]
      exact apply_mem_dBracket L hα hx
    · have hy : y ∈ lowerDCentralSeries L D (1 : ℕ) := by
        rw [Nat.cast_one, lowerDCentralSeries_one]; exact Submodule.mem_top
      have hbr := dBracket_lowerDCentralSeries_le L D hAd hge1 le_rfl
        (lie_mem_bracketSubmodule hx hy)
      rwa [hsucc_eq] at hbr

/-- If `ζ_m(L, D) = ⊤`, then `γ_{k + 1}(L, D) ≤ ζ_{m - k}(L, D)` for all `k ≤ m`. -/
theorem lowerDCentralSeries_le_upperDCentralSeries_sub_of_eq_top
    (hAd : adSubalgebra R L ≤ D) {m k : ℕ}
    (htop : upperDCentralSeries L D hAd (m : ℕ) = ⊤) (hk : k ≤ m) :
    lowerDCentralSeries L D ((k + 1 : ℕ) : Ordinal.{v}) ≤
      (upperDCentralSeries L D hAd ((m - k : ℕ) : Ordinal.{v})).toSubmodule := by
  induction k with
  | zero =>
    rw [zero_add, Nat.sub_zero, Nat.cast_one, lowerDCentralSeries_one, htop,
      LeftLeibnizIdeal.top_toSubmodule]
  | succ k ih =>
    have ihk := ih (Nat.le_of_succ_le hk)
    rw [lowerDCentralSeries_nat_succ_succ L D k, dBracket_le_iff]
    intro α hα x hx
    have ht := deriv_apply_mem_upper_pred L D (by omega : 1 ≤ m - k) (ihk hx) hα
    rwa [show m - k - 1 = m - (k + 1) by omega] at ht

/-- Finite `D`-nilpotency duality: `γ_{m + 1}(L, D) = ⊥ ↔ ζ_m(L, D) = ⊤`. -/
theorem lowerDCentralSeries_eq_bot_iff_upperDCentralSeries_eq_top
    (hAd : adSubalgebra R L ≤ D) (m : ℕ) :
    lowerDCentralSeries L D ((m + 1 : ℕ) : Ordinal.{v}) = ⊥ ↔
      upperDCentralSeries L D hAd (m : ℕ) = ⊤ := by
  constructor
  · intro hbot
    rw [← LeftLeibnizIdeal.toSubmodule_inj, LeftLeibnizIdeal.top_toSubmodule, eq_top_iff]
    have h := lowerDCentralSeries_sub_le_upperDCentralSeries_of_eq_bot L D hAd hbot le_rfl
    rwa [Nat.add_sub_cancel_left, Nat.cast_one, lowerDCentralSeries_one] at h
  · intro htop
    rw [eq_bot_iff]
    have h := lowerDCentralSeries_le_upperDCentralSeries_sub_of_eq_top L D hAd htop le_rfl
    rwa [Nat.sub_self, Nat.cast_zero, upperDCentralSeries_zero,
      LeftLeibnizIdeal.bot_toSubmodule] at h

end LowerDCentralSeries

/-! ### Ordinary central series (`D = Ad^l(L)`) and Lie bridges -/

section OrdinaryCentralSeries

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- The ordinary transfinite upper central series `ζ_ν(L)` (`D = adSubalgebra R L`). -/
noncomputable def upperCentralSeries (ν : Ordinal.{v}) : LeftLeibnizIdeal R L :=
  upperDCentralSeries L (adSubalgebra R L) le_rfl ν

/-- The ordinary transfinite lower central series `γ_ν(L)` (`D = adSubalgebra R L`). -/
noncomputable def lowerCentralSeries (ν : Ordinal.{v}) : Submodule R L :=
  lowerDCentralSeries L (adSubalgebra R L) ν

/-- Definitional formula for `upperCentralSeries R L`. -/
theorem upperCentralSeries_def :
    upperCentralSeries R L = upperDCentralSeries L (adSubalgebra R L) le_rfl := rfl

/-- Definitional formula for `lowerCentralSeries R L`. -/
theorem lowerCentralSeries_def :
    lowerCentralSeries R L = lowerDCentralSeries L (adSubalgebra R L) := rfl

variable {R L}

@[simp] theorem upperCentralSeries_zero : upperCentralSeries R L 0 = ⊥ :=
  upperDCentralSeries_zero L (adSubalgebra R L) le_rfl

@[simp] theorem upperCentralSeries_one : upperCentralSeries R L 1 = center R L := by
  rw [upperCentralSeries_def, upperDCentralSeries_one, dCenter_adSubalgebra_eq_center]

/-- Successor step of `upperCentralSeries R L`. -/
theorem upperCentralSeries_add_one (ν : Ordinal.{v}) :
    upperCentralSeries R L (ν + 1) =
      upperDCentralStep L (adSubalgebra R L) le_rfl (upperCentralSeries R L ν) :=
  upperDCentralSeries_add_one L (adSubalgebra R L) le_rfl ν

/-- Elementwise characterization of `upperCentralSeries R L (ν + 1)`. -/
theorem mem_upperCentralSeries_add_one_iff (ν : Ordinal.{v}) {x : L} :
    x ∈ upperCentralSeries R L (ν + 1) ↔
      (∀ y : L, ⁅y, x⁆ ∈ upperCentralSeries R L ν) ∧
        (∀ y : L, ⁅x, y⁆ ∈ upperCentralSeries R L ν) := by
  rw [upperCentralSeries_add_one, mem_upperDCentralStep_iff]
  refine and_congr ⟨fun h y ↦ ?_, fun h α hα ↦ ?_⟩ Iff.rfl
  · simpa [leftMulDeriv_apply] using h (leftMulDeriv R L y) (leftMulDeriv_mem_adIdeal R L y)
  · obtain ⟨a, rfl⟩ := (mem_adSubalgebra_iff R L).mp hα; exact h a

@[simp] theorem lowerCentralSeries_zero : lowerCentralSeries R L 0 = ⊤ :=
  lowerDCentralSeries_zero L (adSubalgebra R L)

@[simp] theorem lowerCentralSeries_one : lowerCentralSeries R L 1 = ⊤ :=
  lowerDCentralSeries_one L (adSubalgebra R L)

/-- At index `2`, `lowerCentralSeries R L 2` equals `(derivedIdeal R L).toSubmodule`. -/
theorem lowerCentralSeries_two :
    lowerCentralSeries R L 2 = (derivedIdeal R L).toSubmodule := by
  rw [lowerCentralSeries_def, lowerDCentralSeries_two, dDerived_adSubalgebra_eq_derivedIdeal]

private lemma dBracket_adSubalgebra_eq_bracketSubmodule (M : Submodule R L) :
    dBracket L (adSubalgebra R L) M = bracketSubmodule R L ⊤ M := by
  refine le_antisymm ?_ ?_
  · rw [dBracket_le_iff]; intro α hα x hx
    obtain ⟨a, rfl⟩ := (mem_adSubalgebra_iff R L).mp hα
    exact lie_mem_bracketSubmodule Submodule.mem_top hx
  · rw [bracketSubmodule_le_iff]; intro a _ x hx
    simpa [leftMulDeriv_apply] using
      apply_mem_dBracket L (show leftMulDeriv R L a ∈ adSubalgebra R L from
        leftMulDeriv_mem_adIdeal R L a) hx

/-- Successor formula `γ_{ν + 1}(L) = [L, γ_ν(L)]` for `1 ≤ ν`. -/
theorem lowerCentralSeries_add_one {ν : Ordinal.{v}} (hν : 1 ≤ ν) :
    lowerCentralSeries R L (ν + 1) = bracketSubmodule R L ⊤ (lowerCentralSeries R L ν) := by
  rw [lowerCentralSeries_def, lowerDCentralSeries_add_one L (adSubalgebra R L) hν,
    dBracket_adSubalgebra_eq_bracketSubmodule]

/-- Antitonicity of `upperDCentralSeries` in the derivation subalgebra `D`. -/
theorem upperDCentralSeries_antitone_deriv
    {D₁ D₂ : LieSubalgebra R (LeftLeibnizDerivation R L)}
    (hAd₁ : adSubalgebra R L ≤ D₁) (hAd₂ : adSubalgebra R L ≤ D₂) (hD : D₁ ≤ D₂)
    (ν : Ordinal.{v}) :
    upperDCentralSeries L D₂ hAd₂ ν ≤ upperDCentralSeries L D₁ hAd₁ ν := by
  induction ν using Ordinal.limitRecOn with
  | zero => rw [upperDCentralSeries_zero, upperDCentralSeries_zero]
  | add_one _ ih =>
    rw [upperDCentralSeries_add_one, upperDCentralSeries_add_one]
    exact (upperDCentralStep_antitone_deriv hAd₁ hAd₂ hD _).trans
      (upperDCentralStep_mono D₁ hAd₁ ih)
  | limit o ho ih =>
    rw [upperDCentralSeries_limit L D₂ hAd₂ ho, upperDCentralSeries_limit L D₁ hAd₁ ho]
    exact iSup_mono fun μ ↦ ih μ.val μ.property

/-- Every term of `upperDCentralSeries` is contained in `upperCentralSeries`. -/
theorem upperDCentralSeries_le_upperCentralSeries
    {D : LieSubalgebra R (LeftLeibnizDerivation R L)} (hAd : adSubalgebra R L ≤ D)
    (ν : Ordinal.{v}) : upperDCentralSeries L D hAd ν ≤ upperCentralSeries R L ν :=
  upperDCentralSeries_antitone_deriv le_rfl hAd hAd ν

/-- Every term of `lowerCentralSeries` is contained in `lowerDCentralSeries`. -/
theorem lowerCentralSeries_le_lowerDCentralSeries
    {D : LieSubalgebra R (LeftLeibnizDerivation R L)} (hAd : adSubalgebra R L ≤ D)
    (ν : Ordinal.{v}) : lowerCentralSeries R L ν ≤ lowerDCentralSeries L D ν :=
  lowerDCentralSeries_mono_deriv L hAd ν

end OrdinaryCentralSeries

section LieBridges

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- On a Lie `R`-algebra `L`, `upperCentralSeries R L k` agrees with Mathlib's
`(⊥ : LieIdeal R L).ucs k`. -/
theorem upperCentralSeries_nat_eq_ucs (k : ℕ) :
    (upperCentralSeries R L (k : ℕ)).toSubmodule = ((⊥ : LieIdeal R L).ucs k).toSubmodule := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, upperCentralSeries_zero, LeftLeibnizIdeal.bot_toSubmodule,
      LieSubmodule.ucs_zero, LieSubmodule.bot_toSubmodule]
  | succ k ih =>
    rw [Nat.cast_add_one, LieSubmodule.ucs_succ]
    ext x
    rw [LeftLeibnizIdeal.mem_toSubmodule, mem_upperCentralSeries_add_one_iff,
      LieSubmodule.mem_toSubmodule, LieSubmodule.mem_normalizer]
    constructor
    · rintro ⟨hL, _⟩ y
      have hy := hL y
      rwa [← LeftLeibnizIdeal.mem_toSubmodule, ih, LieSubmodule.mem_toSubmodule] at hy
    · intro h
      refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
      · have hy := h y
        rwa [← LieSubmodule.mem_toSubmodule, ← ih, LeftLeibnizIdeal.mem_toSubmodule] at hy
      · rw [← lie_skew]
        have hy := neg_mem (h y)
        rwa [← LieSubmodule.mem_toSubmodule, ← ih, LeftLeibnizIdeal.mem_toSubmodule] at hy

/-- On a Lie `R`-algebra `L`, `lowerCentralSeries R L (k + 1)` agrees with Mathlib's
`LieModule.lowerCentralSeries R L L k`. -/
theorem lowerCentralSeries_nat_succ_eq_lieLowerCentralSeries (k : ℕ) :
    lowerCentralSeries R L ((k + 1 : ℕ) : Ordinal.{v}) =
      (LieModule.lowerCentralSeries R L L k).toSubmodule := by
  induction k with
  | zero =>
    rw [zero_add, Nat.cast_one, lowerCentralSeries_one, LieModule.lowerCentralSeries_zero,
      LieSubmodule.top_toSubmodule]
  | succ k ih =>
    have h1 : (1 : Ordinal.{v}) ≤ ((k + 1 : ℕ) : Ordinal.{v}) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    rw [Nat.cast_add_one (k + 1), lowerCentralSeries_add_one h1, ih,
      LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
      bracketSubmodule_def]
    congr 2

end LieBridges

end LeftLeibnizAlgebra

/-! ### Concrete witnesses on `CyclicLeibniz` -/

namespace CyclicLeibniz

section OrdinaryCentralWitness

variable (R : Type u) [CommRing R]

/-- Membership in the two-sided center of `CyclicLeibniz R` is vanishing of the first coordinate. -/
theorem mem_center_iff {x : CyclicLeibniz R} :
    x ∈ LeftLeibnizAlgebra.center R (CyclicLeibniz R) ↔ x.1 = 0 := by
  rw [LeftLeibnizAlgebra.mem_center_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun y ↦ Prod.ext rfl ?_, fun y ↦ Prod.ext rfl ?_⟩⟩
  · have h1 := congrArg Prod.snd (h.1 (mk 1 0))
    rw [snd_lie, fst_mk, mul_one] at h1
    exact h1
  · simp [snd_lie, h]; rfl
  · simp [snd_lie, h]; rfl

/-- `CyclicLeibniz R` satisfies `upperCentralSeries R (CyclicLeibniz R) 2 = ⊤`. -/
theorem upperCentralSeries_two_eq_top :
    LeftLeibnizAlgebra.upperCentralSeries R (CyclicLeibniz R) 2 = ⊤ := by
  rw [eq_top_iff]; intro x _
  rw [← one_add_one_eq_two, LeftLeibnizAlgebra.mem_upperCentralSeries_add_one_iff,
    LeftLeibnizAlgebra.upperCentralSeries_one]
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩ <;> rw [mem_center_iff] <;> exact fst_lie _ _

/-- `CyclicLeibniz R` satisfies `lowerCentralSeries R (CyclicLeibniz R) 3 = ⊥`. -/
theorem lowerCentralSeries_three_eq_bot :
    LeftLeibnizAlgebra.lowerCentralSeries R (CyclicLeibniz R) 3 = ⊥ := by
  have h3 : (3 : Ordinal.{u}) = 2 + 1 := by norm_num
  have h12 : (1 : Ordinal.{u}) ≤ 2 := by norm_num
  rw [h3, LeftLeibnizAlgebra.lowerCentralSeries_add_one h12,
    LeftLeibnizAlgebra.lowerCentralSeries_two, eq_bot_iff,
    LeftLeibnizAlgebra.bracketSubmodule_le_iff]
  intro u _ v hv
  have hfst : ∀ w ∈ (LeftLeibnizAlgebra.derivedIdeal R (CyclicLeibniz R)).toSubmodule,
      w.1 = 0 := by
    intro w hw
    rw [LeftLeibnizAlgebra.derivedIdeal_toSubmodule, LeftLeibnizAlgebra.bracketSubmodule_def] at hw
    induction hw using Submodule.span_induction with
    | mem _ h => obtain ⟨_, _, _, _, rfl⟩ := h; exact fst_lie _ _
    | zero => rfl
    | add _ _ _ _ ha hb => exact (congrArg₂ (· + ·) ha hb).trans (add_zero 0)
    | smul r _ _ ha => exact (congrArg (r * ·) ha).trans (mul_zero r)
  rw [Submodule.mem_bot]
  exact Prod.ext rfl (by simp [snd_lie, hfst v hv]; rfl)

variable [Nontrivial R]

/-- Over a nontrivial ring `R`, `upperCentralSeries R (CyclicLeibniz R) 1 ≠ ⊥`. -/
theorem upperCentralSeries_one_ne_bot :
    LeftLeibnizAlgebra.upperCentralSeries R (CyclicLeibniz R) 1 ≠ ⊥ := by
  intro hbot
  have hmem : mk (0 : R) 1 ∈ LeftLeibnizAlgebra.upperCentralSeries R (CyclicLeibniz R) 1 := by
    rw [LeftLeibnizAlgebra.upperCentralSeries_one, mem_center_iff, fst_mk]
  rw [hbot, LeftLeibnizIdeal.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.snd hmem)

/-- Over a nontrivial ring `R`, `upperCentralSeries R (CyclicLeibniz R) 1 ≠ ⊤`. -/
theorem upperCentralSeries_one_ne_top :
    LeftLeibnizAlgebra.upperCentralSeries R (CyclicLeibniz R) 1 ≠ ⊤ := by
  intro htop
  have hmem : mk (1 : R) 0 ∈ LeftLeibnizAlgebra.upperCentralSeries R (CyclicLeibniz R) 1 := by
    rw [htop]; exact LeftLeibnizIdeal.mem_top _
  rw [LeftLeibnizAlgebra.upperCentralSeries_one, mem_center_iff, fst_mk] at hmem
  exact one_ne_zero hmem

/-- Over a nontrivial ring `R`, `lowerCentralSeries R (CyclicLeibniz R) 2 ≠ ⊥`. -/
theorem lowerCentralSeries_two_ne_bot :
    LeftLeibnizAlgebra.lowerCentralSeries R (CyclicLeibniz R) 2 ≠ ⊥ := by
  intro hbot
  have hmem : mk (0 : R) 1 ∈ LeftLeibnizAlgebra.lowerCentralSeries R (CyclicLeibniz R) 2 := by
    rw [LeftLeibnizAlgebra.lowerCentralSeries_two, LeftLeibnizIdeal.mem_toSubmodule]
    rw [show mk (0 : R) 1 = ⁅mk (1 : R) 0, mk (1 : R) 0⁆ by rw [mk_lie_mk, mul_one]]
    exact LeftLeibnizAlgebra.lie_mem_derivedIdeal _ _
  rw [hbot, Submodule.mem_bot] at hmem
  exact one_ne_zero (congrArg Prod.snd hmem)

/-- Over any nontrivial commutative ring `R`, the upper central length of `CyclicLeibniz R`
with respect to `adSubalgebra R (CyclicLeibniz R)` is `2`. -/
theorem upperDCentralLength_adSubalgebra_eq_two :
    LeftLeibnizAlgebra.upperDCentralLength (CyclicLeibniz R)
      (LeftLeibnizAlgebra.adSubalgebra R (CyclicLeibniz R)) le_rfl = 2 := by
  have h23 : LeftLeibnizAlgebra.upperCentralSeries R (CyclicLeibniz R) 2 =
      LeftLeibnizAlgebra.upperCentralSeries R (CyclicLeibniz R) (2 + 1) := by
    refine le_antisymm (LeftLeibnizAlgebra.upperDCentralSeries_le_add_one _ _ _ 2) ?_
    rw [upperCentralSeries_two_eq_top R]; exact le_top
  have hle : LeftLeibnizAlgebra.upperDCentralLength (CyclicLeibniz R)
      (LeftLeibnizAlgebra.adSubalgebra R (CyclicLeibniz R)) le_rfl ≤ 2 :=
    csInf_le (OrderBot.bddBelow _) h23
  refine le_antisymm hle (le_of_not_gt fun hlt ↦ ?_)
  have hlt' : LeftLeibnizAlgebra.upperDCentralLength (CyclicLeibniz R)
      (LeftLeibnizAlgebra.adSubalgebra R (CyclicLeibniz R)) le_rfl < ((2 : ℕ) : Ordinal.{u}) :=
    by simpa using hlt
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp (hlt'.trans (Ordinal.natCast_lt_omega0 2))
  have hk2 : k < 2 := by rw [hk] at hlt'; exact_mod_cast hlt'
  have hfix : LeftLeibnizAlgebra.upperCentralSeries R (CyclicLeibniz R) (k : Ordinal.{u}) =
      LeftLeibnizAlgebra.upperCentralSeries R (CyclicLeibniz R) ((k : Ordinal.{u}) + 1) := by
    rw [← hk]; exact (LeftLeibnizAlgebra.upperDCentralSeries_upperDCentralLength_add_one _ _ _).symm
  rcases Nat.lt_succ_iff.mp hk2 with hle1
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [Nat.cast_zero, zero_add, LeftLeibnizAlgebra.upperCentralSeries_zero,
      LeftLeibnizAlgebra.upperCentralSeries_one] at hfix
    have hne := upperCentralSeries_one_ne_bot R
    rw [LeftLeibnizAlgebra.upperCentralSeries_one] at hne; exact hne hfix.symm
  · have hk1 : k = 1 := le_antisymm hle1 hpos; subst hk1
    rw [Nat.cast_one, one_add_one_eq_two, upperCentralSeries_two_eq_top R] at hfix
    exact upperCentralSeries_one_ne_top R hfix

end OrdinaryCentralWitness

section OuterScaleWitness

/-- The Lie subalgebra `Ad^l(CyclicLeibniz R) + R · scaleDeriv R` of
`LeftLeibnizDerivation R (CyclicLeibniz R)`. -/
def adScaleSubalgebra (R : Type u) [CommRing R] :
    LieSubalgebra R (LeftLeibnizDerivation R (CyclicLeibniz R)) where
  carrier := {α | ∃ a : CyclicLeibniz R, ∃ c : R,
    α = LeftLeibnizAlgebra.leftMulDeriv R (CyclicLeibniz R) a + c • scaleDeriv R}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, c₁, rfl⟩ ⟨a₂, c₂, rfl⟩
    exact ⟨a₁ + a₂, c₁ + c₂, by rw [map_add, add_smul]; abel⟩
  smul_mem' := by
    rintro r _ ⟨a, c, rfl⟩
    exact ⟨r • a, r * c, by rw [map_smul, smul_add, mul_smul]⟩
  lie_mem' := by
    rintro _ _ ⟨a₁, c₁, rfl⟩ ⟨a₂, c₂, rfl⟩
    refine ⟨⁅a₁, a₂⁆ - c₂ • a₁ + c₁ • a₂, 0, ?_⟩
    rw [zero_smul, add_zero, map_add, map_sub, map_smul, add_lie, lie_add, lie_add,
      lie_smul, _root_.smul_lie, lie_smul, _root_.smul_lie, lie_self,
      ← (LeftLeibnizAlgebra.leftMulDeriv R (CyclicLeibniz R)).map_lie a₁ a₂,
      ← lie_skew (LeftLeibnizAlgebra.leftMulDeriv R (CyclicLeibniz R) a₁) (scaleDeriv R),
      scaleDeriv_bracket_leftMulDeriv, scaleDeriv_bracket_leftMulDeriv]
    simp only [smul_zero, add_zero, smul_neg, map_smul]
    abel

theorem adSubalgebra_le_adScaleSubalgebra (R : Type u) [CommRing R] :
    LeftLeibnizAlgebra.adSubalgebra R (CyclicLeibniz R) ≤ adScaleSubalgebra R := by
  intro α hα
  obtain ⟨a, rfl⟩ := (LeftLeibnizAlgebra.mem_adSubalgebra_iff R (CyclicLeibniz R)).mp hα
  exact ⟨a, 0, by simp⟩

theorem scaleDeriv_mem_adScaleSubalgebra (R : Type u) [CommRing R] :
    scaleDeriv R ∈ adScaleSubalgebra R := ⟨0, 1, by simp⟩

/-- Over `ℚ`, `dCenter` of `CyclicLeibniz ℚ` with respect to `adScaleSubalgebra ℚ` vanishes. -/
theorem dCenter_adScaleSubalgebra_eq_bot_rat :
    LeftLeibnizAlgebra.dCenter (CyclicLeibniz ℚ) (adScaleSubalgebra ℚ)
      (adSubalgebra_le_adScaleSubalgebra ℚ) = ⊥ := by
  ext x
  rw [LeftLeibnizAlgebra.mem_dCenter_iff, LeftLeibnizIdeal.mem_bot]
  refine ⟨fun ⟨_, hD⟩ ↦ ?_, fun hx ↦ by subst hx; exact ⟨fun _ ↦ by simp, fun _ _ ↦ map_zero _⟩⟩
  have h0 := hD (scaleDeriv ℚ) (scaleDeriv_mem_adScaleSubalgebra ℚ)
  exact Prod.ext ((congrArg Prod.fst h0).trans rfl)
    ((mul_eq_zero.mp ((congrArg Prod.snd h0).trans rfl)).resolve_left two_ne_zero)

/-- Over `ℚ`, the upper `adScaleSubalgebra ℚ`-central length of `CyclicLeibniz ℚ` is `0`. -/
theorem upperDCentralLength_adScaleSubalgebra_eq_zero_rat :
    LeftLeibnizAlgebra.upperDCentralLength (CyclicLeibniz ℚ) (adScaleSubalgebra ℚ)
      (adSubalgebra_le_adScaleSubalgebra ℚ) = 0 :=
  (LeftLeibnizAlgebra.upperDCentralLength_eq_zero_iff (CyclicLeibniz ℚ)
    (adScaleSubalgebra ℚ) (adSubalgebra_le_adScaleSubalgebra ℚ)).mpr
    dCenter_adScaleSubalgebra_eq_bot_rat

/-- Over `ℚ`, the upper `⊤`-central length of `CyclicLeibniz ℚ` is `0`. -/
theorem upperDCentralLength_top_eq_zero_rat :
    LeftLeibnizAlgebra.upperDCentralLength (CyclicLeibniz ℚ)
      (⊤ : LieSubalgebra ℚ (LeftLeibnizDerivation ℚ (CyclicLeibniz ℚ))) le_top = 0 :=
  (LeftLeibnizAlgebra.upperDCentralLength_eq_zero_iff (CyclicLeibniz ℚ) ⊤ le_top).mpr
    dCenter_top_eq_bot_rat

/-- Over `ℚ`, the `adScaleSubalgebra ℚ`-derived submodule of `CyclicLeibniz ℚ` equals `⊤`. -/
theorem dDerived_adScaleSubalgebra_eq_top_rat :
    LeftLeibnizAlgebra.dDerived (CyclicLeibniz ℚ) (adScaleSubalgebra ℚ) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨a, b⟩ _
  have h1 : scaleDeriv ℚ (mk a (b / 2)) = mk a b := by
    rw [scaleDeriv_apply]; exact congrArg (mk a) (mul_div_cancel₀ b two_ne_zero)
  change (mk a b : CyclicLeibniz ℚ) ∈ _; rw [← h1]
  exact LeftLeibnizAlgebra.apply_mem_dDerived (CyclicLeibniz ℚ)
    (D := adScaleSubalgebra ℚ) (scaleDeriv_mem_adScaleSubalgebra ℚ) _

/-- Over `ℚ`, every ordinal term of the lower `adScaleSubalgebra ℚ`-central series of
`CyclicLeibniz ℚ` equals `⊤`. -/
theorem lowerDCentralSeries_adScaleSubalgebra_eq_top_rat (ν : Ordinal.{0}) :
    LeftLeibnizAlgebra.lowerDCentralSeries (CyclicLeibniz ℚ) (adScaleSubalgebra ℚ) ν = ⊤ := by
  induction ν using Ordinal.limitRecOn with
  | zero => exact LeftLeibnizAlgebra.lowerDCentralSeries_zero _ _
  | add_one o ih =>
    by_cases ho : o = 0
    · subst ho; rw [zero_add]; exact LeftLeibnizAlgebra.lowerDCentralSeries_one _ _
    · rw [LeftLeibnizAlgebra.lowerDCentralSeries_add_one _ _ (Order.one_le_iff_ne_zero.mpr ho),
        ih, ← LeftLeibnizAlgebra.dDerived_def, dDerived_adScaleSubalgebra_eq_top_rat]
  | limit o ho ih =>
    rw [LeftLeibnizAlgebra.lowerDCentralSeries_limit _ _ ho, eq_top_iff]
    exact le_iInf fun μ ↦ (ih μ.val μ.property).ge

/-- Over `ℚ`, every ordinal term of the lower `⊤`-central series of `CyclicLeibniz ℚ` equals
`⊤`. -/
theorem lowerDCentralSeries_top_eq_top_rat (ν : Ordinal.{0}) :
    LeftLeibnizAlgebra.lowerDCentralSeries (CyclicLeibniz ℚ)
      (⊤ : LieSubalgebra ℚ (LeftLeibnizDerivation ℚ (CyclicLeibniz ℚ))) ν = ⊤ :=
  top_le_iff.mp <| (lowerDCentralSeries_adScaleSubalgebra_eq_top_rat ν).symm.trans_le <|
    LeftLeibnizAlgebra.lowerDCentralSeries_mono_deriv (CyclicLeibniz ℚ) le_top ν

end OuterScaleWitness

end CyclicLeibniz
