module

public import PaperLib.Analysis.Gabor.Basic

import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Gabor Analysis: General Gabor Set Frames, Semi-Irregular Sets, and Fiberization

General 1D Gabor systems indexed by families `γ : ι → ℝ × ℝ` or arbitrary subsets
`Γ : Set (ℝ × ℝ)`, `(0, β)`-invariant semi-irregular sets `semiIrregularSet β Λ c` with
time-position set `Λ : Set ℝ` and frequency shift profile `c : Λ → ℝ`, the associated Ron--Shen
pre-Gramian matrix `semiIrregularPreGramian`, and the periodization, `L²` Fourier-uniqueness,
Tonelli, slice-test, and rational-approximation machinery needed for the semi-irregular Ron--Shen
frame characterization.

## Main declarations

- General Gabor systems & frames (`Gabor`): `gaborFamilyLp`, `gaborFamilyLp_def`,
  `gaborFamilyLp_apply`, `gaborSetLp`, `gaborSetLp_def`, `gaborSetLp_apply`,
  `IsGaborSetFrameWithBounds`, `isGaborSetFrameWithBounds_def`, `isGaborSetFrameWithBounds_iff`,
  `IsGaborSetFrameWithBounds.memLp_two`, `IsGaborSetFrameWithBounds.isHilbertFrame`,
  `IsGaborSetFrameLp`, `isGaborSetFrameLp_def`, `isGaborSetFrameLp_iff`, `IsGaborSetFrame`,
  `isGaborSetFrame_def`, `isGaborSetFrame_iff`, `IsGaborSetFrame.memLp_two`,
  `isGaborSetFrame_iff_exists_bounds`, `isGaborSetFrameWithBounds_iff_family`,
  `isGaborSetFrameLp_iff_family`, `isGaborSetFrame_iff_family`,
  `isGaborFrame_iff_isGaborSetFrame_range`.
- Semi-irregular sets & pre-Gramian (`Gabor`): `semiIrregularSet`, `semiIrregularSet_def`,
  `mem_semiIrregularSet_iff`, `semiIrregularSet_zero_eq_prod`, `semiIrregularEquiv`,
  `semiIrregularEquiv_apply`, `semiIrregularEquiv_symm_mk`, `semiIrregularPreGramian`,
  `semiIrregularPreGramian_def`, `semiIrregularPreGramian_apply`.
- Fiberization, Fourier uniqueness & approximation (`Gabor`): `lintegral_eq_tsum_Ico_div`,
  `ae_iff_ae_restrict_Ico_div`, `fiber_l2_decomp_div`, `ae_summable_shift_sq_restrict_Ico`,
  `memLp_two_of_integrable_of_summable_fourierCoeffOn`, `periodized_gabor_fourierCoeffOn`,
  `hasSum_inner_sq_of_memLp_periodization`, `norm_sq_periodization_eq_preGramian`,
  `tsum_integral_nonneg_of_summable_integral`, `summable_integral_nonneg_of_integrable_tsum`,
  `RatFinSeq`, `ratFinSeq`, `ratFinSeq_def`, `summable_ratFinSeq_sq`,
  `preGramian_rat_approx_extension`.

## References

* Yurii Belov, Aleksei Kulikov, *Gabor frames for functions supported on a semi-axis*,
  arXiv:2505.14207 (2025) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Gabor

/-! ### General 1D Gabor systems and frames over sets and families -/

/-- The Gabor family `i ↦ M_{(γ i).2} T_{(γ i).1} g` in `L²(ℝ, ℂ)` indexed by `γ : ι → ℝ × ℝ`. -/
def gaborFamilyLp (g : Lp ℂ 2 (volume : Measure ℝ)) {ι : Type*} (γ : ι → ℝ × ℝ) :
    ι → Lp ℂ 2 (volume : Measure ℝ) :=
  fun i ↦ timeFreqShiftLp (γ i).1 (γ i).2 g

theorem gaborFamilyLp_def (g : Lp ℂ 2 (volume : Measure ℝ)) {ι : Type*} (γ : ι → ℝ × ℝ) :
    gaborFamilyLp g γ = fun i ↦ timeFreqShiftLp (γ i).1 (γ i).2 g := by rfl

@[simp, grind =] theorem gaborFamilyLp_apply (g : Lp ℂ 2 (volume : Measure ℝ)) {ι : Type*}
    (γ : ι → ℝ × ℝ) (i : ι) :
    gaborFamilyLp g γ i = timeFreqShiftLp (γ i).1 (γ i).2 g := by rfl

/-- The Gabor system `{ M_b T_a g : (a, b) ∈ Γ }` in `L²(ℝ, ℂ)` indexed by `Γ : Set (ℝ × ℝ)`. -/
def gaborSetLp (g : Lp ℂ 2 (volume : Measure ℝ)) (Γ : Set (ℝ × ℝ)) :
    Γ → Lp ℂ 2 (volume : Measure ℝ) :=
  gaborFamilyLp g Subtype.val

theorem gaborSetLp_def (g : Lp ℂ 2 (volume : Measure ℝ)) (Γ : Set (ℝ × ℝ)) :
    gaborSetLp g Γ = gaborFamilyLp g Subtype.val := by rfl

@[simp, grind =] theorem gaborSetLp_apply (g : Lp ℂ 2 (volume : Measure ℝ))
    (Γ : Set (ℝ × ℝ)) (p : Γ) :
    gaborSetLp g Γ p = timeFreqShiftLp (p : ℝ × ℝ).1 (p : ℝ × ℝ).2 g := by rfl

/-- Predicate that `g : ℝ → ℂ` belongs to `L²(ℝ, ℂ)` and `gaborSetLp (hg.toLp g) Γ` is an
`(A, B)`-Hilbert frame of `L²(ℝ, ℂ)`. -/
def IsGaborSetFrameWithBounds (g : ℝ → ℂ) (Γ : Set (ℝ × ℝ)) (A B : ℝ) : Prop :=
  ∃ hg : MemLp g 2 volume,
    InnerProductSpace.IsHilbertFrame ℂ (gaborSetLp (hg.toLp g) Γ) A B

theorem isGaborSetFrameWithBounds_def (g : ℝ → ℂ) (Γ : Set (ℝ × ℝ)) (A B : ℝ) :
    IsGaborSetFrameWithBounds g Γ A B =
      ∃ hg : MemLp g 2 volume,
        InnerProductSpace.IsHilbertFrame ℂ (gaborSetLp (hg.toLp g) Γ) A B := by rfl

@[simp, grind =] theorem isGaborSetFrameWithBounds_iff {g : ℝ → ℂ} {Γ : Set (ℝ × ℝ)} {A B : ℝ} :
    IsGaborSetFrameWithBounds g Γ A B ↔
      ∃ hg : MemLp g 2 volume,
        InnerProductSpace.IsHilbertFrame ℂ (gaborSetLp (hg.toLp g) Γ) A B := by rfl

/-- Every window generating a Gabor set frame with bounds `(A, B)` lies in `L²(ℝ, ℂ)`. -/
theorem IsGaborSetFrameWithBounds.memLp_two {g : ℝ → ℂ} {Γ : Set (ℝ × ℝ)} {A B : ℝ}
    (hf : IsGaborSetFrameWithBounds g Γ A B) : MemLp g 2 volume := hf.1

/-- Extract the underlying `IsHilbertFrame` witness from `IsGaborSetFrameWithBounds`. -/
theorem IsGaborSetFrameWithBounds.isHilbertFrame {g : ℝ → ℂ} {Γ : Set (ℝ × ℝ)} {A B : ℝ}
    (hf : IsGaborSetFrameWithBounds g Γ A B) :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSetLp (hf.memLp_two.toLp g) Γ) A B := hf.2

/-- Predicate that `gaborSetLp g Γ` forms a Hilbert frame of `L²(ℝ, ℂ)`. -/
def IsGaborSetFrameLp (g : Lp ℂ 2 (volume : Measure ℝ)) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (gaborSetLp g Γ) A B

theorem isGaborSetFrameLp_def (g : Lp ℂ 2 (volume : Measure ℝ)) (Γ : Set (ℝ × ℝ)) :
    IsGaborSetFrameLp g Γ =
      ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (gaborSetLp g Γ) A B := by rfl

@[simp, grind =] theorem isGaborSetFrameLp_iff {g : Lp ℂ 2 (volume : Measure ℝ)}
    {Γ : Set (ℝ × ℝ)} :
    IsGaborSetFrameLp g Γ ↔
      ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (gaborSetLp g Γ) A B := by rfl

/-- Predicate that `g : ℝ → ℂ` lies in `L²(ℝ, ℂ)` and generates a Gabor frame over `Γ`. -/
def IsGaborSetFrame (g : ℝ → ℂ) (Γ : Set (ℝ × ℝ)) : Prop :=
  ∃ hg : MemLp g 2 volume, IsGaborSetFrameLp (hg.toLp g) Γ

theorem isGaborSetFrame_def (g : ℝ → ℂ) (Γ : Set (ℝ × ℝ)) :
    IsGaborSetFrame g Γ = ∃ hg : MemLp g 2 volume, IsGaborSetFrameLp (hg.toLp g) Γ := by rfl

@[simp, grind =] theorem isGaborSetFrame_iff {g : ℝ → ℂ} {Γ : Set (ℝ × ℝ)} :
    IsGaborSetFrame g Γ ↔ ∃ hg : MemLp g 2 volume, IsGaborSetFrameLp (hg.toLp g) Γ := by rfl

/-- Every window generating a Gabor set frame lies in `L²(ℝ, ℂ)`. -/
theorem IsGaborSetFrame.memLp_two {g : ℝ → ℂ} {Γ : Set (ℝ × ℝ)}
    (hf : IsGaborSetFrame g Γ) : MemLp g 2 volume := hf.1

/-- `IsGaborSetFrame g Γ` holds iff there exist `A, B` with `IsGaborSetFrameWithBounds g Γ A B`. -/
theorem isGaborSetFrame_iff_exists_bounds {g : ℝ → ℂ} {Γ : Set (ℝ × ℝ)} :
    IsGaborSetFrame g Γ ↔ ∃ A B : ℝ, IsGaborSetFrameWithBounds g Γ A B :=
  ⟨fun ⟨hg, A, B, hf⟩ ↦ ⟨A, B, hg, hf⟩, fun ⟨A, B, hg, hf⟩ ↦ ⟨hg, A, B, hf⟩⟩

/-- Equivalence of `IsGaborSetFrameWithBounds` under a bijection `σ : ι ≃ Γ` parametrizing `Γ` by
`γ : ι → ℝ × ℝ`. -/
theorem isGaborSetFrameWithBounds_iff_family {g : ℝ → ℂ} {Γ : Set (ℝ × ℝ)} {ι : Type*}
    {γ : ι → ℝ × ℝ} (σ : ι ≃ Γ) (hγ : ∀ i, γ i = (σ i : ℝ × ℝ)) {A B : ℝ} :
    IsGaborSetFrameWithBounds g Γ A B ↔
      ∃ hg : MemLp g 2 volume,
        InnerProductSpace.IsHilbertFrame ℂ (gaborFamilyLp (hg.toLp g) γ) A B := by
  refine exists_congr fun hg ↦ ?_
  have hcomp : gaborFamilyLp (hg.toLp g) γ = gaborSetLp (hg.toLp g) Γ ∘ σ := funext fun i ↦ by
    simp only [gaborFamilyLp_apply, Function.comp_apply, gaborSetLp_apply, hγ i]
  rw [hcomp, InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]

/-- Equivalence of `IsGaborSetFrameLp` under a bijection `σ : ι ≃ Γ` parametrizing `Γ` by
`γ : ι → ℝ × ℝ`. -/
theorem isGaborSetFrameLp_iff_family {g : Lp ℂ 2 (volume : Measure ℝ)} {Γ : Set (ℝ × ℝ)}
    {ι : Type*} {γ : ι → ℝ × ℝ} (σ : ι ≃ Γ) (hγ : ∀ i, γ i = (σ i : ℝ × ℝ)) :
    IsGaborSetFrameLp g Γ ↔
      ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (gaborFamilyLp g γ) A B := by
  have hcomp : gaborFamilyLp g γ = gaborSetLp g Γ ∘ σ := funext fun i ↦ by
    simp only [gaborFamilyLp_apply, Function.comp_apply, gaborSetLp_apply, hγ i]
  simp only [isGaborSetFrameLp_iff, hcomp, InnerProductSpace.isHilbertFrame_comp_equiv_iff σ]

/-- Equivalence of `IsGaborSetFrame` under a bijection `σ : ι ≃ Γ` parametrizing `Γ` by
`γ : ι → ℝ × ℝ`. -/
theorem isGaborSetFrame_iff_family {g : ℝ → ℂ} {Γ : Set (ℝ × ℝ)} {ι : Type*}
    {γ : ι → ℝ × ℝ} (σ : ι ≃ Γ) (hγ : ∀ i, γ i = (σ i : ℝ × ℝ)) :
    IsGaborSetFrame g Γ ↔
      ∃ hg : MemLp g 2 volume, ∃ A B : ℝ,
        InnerProductSpace.IsHilbertFrame ℂ (gaborFamilyLp (hg.toLp g) γ) A B := by
  simp only [isGaborSetFrame_iff, isGaborSetFrameLp_iff_family σ hγ]

/-- Bridge between regular lattice Gabor frames `IsGaborFrame g α β` and set Gabor frames over
`Set.range fun km : ℤ × ℤ ↦ (α * km.1, β * km.2)` when `0 < α` and `0 < β`. -/
theorem isGaborFrame_iff_isGaborSetFrame_range {g : ℝ → ℂ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsGaborFrame g α β ↔
      IsGaborSetFrame g (Set.range fun km : ℤ × ℤ ↦ (α * km.1, β * km.2)) := by
  let γ : ℤ × ℤ → ℝ × ℝ := fun km ↦ (α * km.1, β * km.2)
  have hγ_inj : Function.Injective γ := fun ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ h ↦ by
    simp only [γ, Prod.mk.injEq] at h
    exact Prod.ext (Int.cast_injective (mul_left_cancel₀ hα.ne' h.1))
      (Int.cast_injective (mul_left_cancel₀ hβ.ne' h.2))
  let σ : ℤ × ℤ ≃ Set.range γ := Equiv.ofInjective γ hγ_inj
  rw [isGaborFrame_iff, isGaborSetFrame_iff_family (γ := γ) σ (fun _ ↦ rfl)]
  refine exists_congr fun hg ↦ ?_; rw [isGaborFrameLp_iff]; refine exists₂_congr fun A B ↦ ?_
  have heq : gaborSystemLp (hg.toLp g) α β = gaborFamilyLp (hg.toLp g) γ :=
    funext fun ⟨k, m⟩ ↦ by simp [gaborSystemLp_apply, gaborFamilyLp_apply, γ]
  rw [heq]

/-! ### `(0, β)`-invariant semi-irregular sets and Ron--Shen pre-Gramian -/

/-- The `(0, β)`-invariant semi-irregular time-frequency set
`{(λ, β n + c(λ)) : λ ∈ Λ, n ∈ ℤ}`. -/
def semiIrregularSet (β : ℝ) (Λ : Set ℝ) (c : Λ → ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ (lam : Λ) (n : ℤ), p = ((lam : ℝ), β * n + c lam)}

theorem semiIrregularSet_def (β : ℝ) (Λ : Set ℝ) (c : Λ → ℝ) :
    semiIrregularSet β Λ c = {p | ∃ (lam : Λ) (n : ℤ), p = ((lam : ℝ), β * n + c lam)} := by rfl

@[simp, grind =] theorem mem_semiIrregularSet_iff {β : ℝ} {Λ : Set ℝ} {c : Λ → ℝ}
    {p : ℝ × ℝ} :
    p ∈ semiIrregularSet β Λ c ↔ ∃ (lam : Λ) (n : ℤ), p = ((lam : ℝ), β * n + c lam) := by rfl

/-- At zero frequency shift `c = 0`, `semiIrregularSet β Λ 0` equals the Cartesian product
`Λ ×ˢ Set.range (fun n : ℤ ↦ β * n)`. -/
theorem semiIrregularSet_zero_eq_prod (β : ℝ) (Λ : Set ℝ) :
    semiIrregularSet β Λ 0 = Λ ×ˢ Set.range fun n : ℤ ↦ β * n := by
  ext ⟨a, b⟩
  simp only [mem_semiIrregularSet_iff, Prod.mk.injEq, Pi.zero_apply, add_zero, mem_prod,
    mem_range, Subtype.exists]
  exact ⟨fun ⟨_, hlam, n, ha, hb⟩ ↦ ⟨ha ▸ hlam, n, hb.symm⟩,
    fun ⟨ha, n, hb⟩ ↦ ⟨a, ha, n, rfl, hb.symm⟩⟩

/-- Canonical parametrization `Λ × ℤ ≃ semiIrregularSet β Λ c` when `0 < β`. -/
def semiIrregularEquiv {β : ℝ} (hβ : 0 < β) (Λ : Set ℝ) (c : Λ → ℝ) :
    Λ × ℤ ≃ semiIrregularSet β Λ c :=
  Equiv.ofBijective
    (fun q ↦ ⟨((q.1 : ℝ), β * q.2 + c q.1), ⟨q.1, q.2, rfl⟩⟩)
    ⟨fun ⟨lam₁, n₁⟩ ⟨lam₂, n₂⟩ h ↦ by
      have hp := congrArg Subtype.val h; simp only [Prod.mk.injEq] at hp
      have hlam : lam₁ = lam₂ := Subtype.ext hp.1; subst hlam
      exact Prod.ext rfl (Int.cast_injective (mul_left_cancel₀ hβ.ne' (by linarith [hp.2]))),
    fun ⟨_, lam, n, hp⟩ ↦ ⟨(lam, n), Subtype.ext hp.symm⟩⟩

@[simp, grind =] theorem semiIrregularEquiv_apply {β : ℝ} (hβ : 0 < β) (Λ : Set ℝ) (c : Λ → ℝ)
    (q : Λ × ℤ) : (semiIrregularEquiv hβ Λ c q : ℝ × ℝ) = ((q.1 : ℝ), β * q.2 + c q.1) := by rfl

@[simp, grind =] theorem semiIrregularEquiv_symm_mk {β : ℝ} (hβ : 0 < β) (Λ : Set ℝ)
    (c : Λ → ℝ) (lam : Λ) (n : ℤ) (h : ((lam : ℝ), β * n + c lam) ∈ semiIrregularSet β Λ c) :
    (semiIrregularEquiv hβ Λ c).symm ⟨((lam : ℝ), β * n + c lam), h⟩ = (lam, n) :=
  (semiIrregularEquiv hβ Λ c).injective (Subtype.ext (by simp))

/-- The `(0, β)`-invariant semi-irregular Ron--Shen pre-Gramian matrix action
`(G_x v)_λ = ∑' n : ℤ, g (x + n / β - λ) * exp (2π i c(λ) (n / β)) * v n`. -/
def semiIrregularPreGramian (g : ℝ → ℂ) (β : ℝ) (Λ : Set ℝ) (c : Λ → ℝ)
    (x : ℝ) (v : ℤ → ℂ) (lam : Λ) : ℂ :=
  ∑' n : ℤ, g (x + (n : ℝ) / β - (lam : ℝ)) *
    Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n

theorem semiIrregularPreGramian_def (g : ℝ → ℂ) (β : ℝ) (Λ : Set ℝ) (c : Λ → ℝ)
    (x : ℝ) (v : ℤ → ℂ) (lam : Λ) :
    semiIrregularPreGramian g β Λ c x v lam =
      ∑' n : ℤ, g (x + (n : ℝ) / β - (lam : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n := by rfl

@[simp, grind =] theorem semiIrregularPreGramian_apply (g : ℝ → ℂ) (β : ℝ) (Λ : Set ℝ)
    (c : Λ → ℝ) (x : ℝ) (v : ℤ → ℂ) (lam : Λ) :
    semiIrregularPreGramian g β Λ c x v lam =
      ∑' n : ℤ, g (x + (n : ℝ) / β - (lam : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n := by rfl

/-! ### Partition, fibered `L²`, Tonelli, and Fourier uniqueness helpers -/

private lemma norm_exp_mod' (b x : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (x : ℂ) =
    ((2 * Real.pi * b * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_c_div (b : ℝ) (n : ℤ) (β : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * b * ((n : ℝ) / β))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * b * ((n : ℝ) / β) =
    ((2 * Real.pi * b * ((n : ℝ) / β) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma exp_c_shift_add (b x : ℝ) (n : ℤ) (β : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * b * (x + (n : ℝ) / β)) =
      Complex.exp (2 * Real.pi * Complex.I * b * x) *
        Complex.exp (2 * Real.pi * Complex.I * b * ((n : ℝ) / β)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma exp_two_pi_I_int_mul' (n : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma iUnion_Ico_div {β : ℝ} (hβ : 0 < β) :
    (⋃ k : ℤ, Set.Ico ((k : ℝ) / β) (((k : ℝ) + 1) / β)) = Set.univ := by
  ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨⌊β * x⌋,
    (div_le_iff₀ hβ).mpr (by simpa only [mul_comm x β] using Int.floor_le (β * x)),
    (lt_div_iff₀ hβ).mpr (by simpa only [mul_comm x β] using Int.lt_floor_add_one (β * x))⟩⟩

private lemma pairwiseDisjoint_Ico_div {β : ℝ} (hβ : 0 < β) :
    Pairwise (Function.onFun Disjoint fun k : ℤ ↦ Set.Ico ((k : ℝ) / β) (((k : ℝ) + 1) / β)) := by
  intro j k hjk; rw [Function.onFun, Set.disjoint_left]; intro x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩
  have h1 : j < k + 1 := by exact_mod_cast (div_lt_div_iff_of_pos_right hβ).mp (hj1.trans_lt hk2)
  have h2 : k < j + 1 := by exact_mod_cast (div_lt_div_iff_of_pos_right hβ).mp (hk1.trans_lt hj2)
  omega

private lemma preimage_Ico_add_div {β : ℝ} (hβ : 0 < β) (k : ℤ) :
    (fun x : ℝ ↦ x + (k : ℝ) / β) ⁻¹' Set.Ico ((k : ℝ) / β) (((k : ℝ) + 1) / β) =
      Set.Ico (0 : ℝ) β⁻¹ := by
  ext x; simp only [mem_preimage, mem_Ico]
  have hadd : β⁻¹ + (k : ℝ) / β = ((k : ℝ) + 1) / β := by field_simp [hβ.ne']; ring
  constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith

/-- Partition Lebesgue integral on `ℝ` into period-`β⁻¹` translates over `[0, β⁻¹)`. -/
theorem lintegral_eq_tsum_Ico_div {β : ℝ} (hβ : 0 < β) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, f x ∂volume =
      ∑' k : ℤ, ∫⁻ x in Set.Ico (0 : ℝ) β⁻¹, f (x + (k : ℝ) / β) ∂volume := by
  rw [← setLIntegral_univ, ← iUnion_Ico_div hβ,
    lintegral_iUnion (fun _ ↦ measurableSet_Ico) (pairwiseDisjoint_Ico_div hβ)]
  exact tsum_congr fun k ↦ by
    rw [← preimage_Ico_add_div hβ k,
      ← (measurePreserving_add_right volume ((k : ℝ) / β)).setLIntegral_comp_preimage_emb
        (measurableEmbedding_addRight ((k : ℝ) / β)) f]

private lemma hasSum_integral_Ico_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℝ} (hβ : 0 < β) {f : ℝ → E} (hf : Integrable f volume) :
    HasSum (fun k : ℤ ↦ ∫ x in Set.Ico (0 : ℝ) β⁻¹, f (x + (k : ℝ) / β) ∂volume)
      (∫ x : ℝ, f x ∂volume) := by
  have hs := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ico) (pairwiseDisjoint_Ico_div hβ)
    hf.integrableOn
  rw [iUnion_Ico_div hβ, Measure.restrict_univ] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [← preimage_Ico_add_div hβ k,
    ← (measurePreserving_add_right (volume : Measure ℝ) ((k : ℝ) / β)).setIntegral_preimage_emb
      (measurableEmbedding_addRight ((k : ℝ) / β)) f]

private lemma qmp_add_restrict_Ico {β : ℝ} (c : ℝ) :
    QuasiMeasurePreserving (fun x : ℝ ↦ x + c)
      (volume.restrict (Set.Ico (0 : ℝ) β⁻¹)) volume :=
  (measurePreserving_add_right volume c).quasiMeasurePreserving.comp
    ⟨aemeasurable_id, by rw [Measure.map_id']; exact Measure.restrict_le_self.absolutelyContinuous⟩

private lemma tendsto_sum_Icc_of_hasSum' {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {a : E} (h : HasSum f a) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) N, f k) atTop (nhds a) :=
  h.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun N hN k hk ↦
    have : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)

/-- Periodicity reduction of `∀ᵐ x : ℝ ∂volume` to `volume.restrict (Set.Ico 0 β⁻¹)` for any
`(1 / β)`-periodic predicate. -/
theorem ae_iff_ae_restrict_Ico_div {β : ℝ} (hβ : 0 < β) {P : ℝ → Prop}
    (hper : ∀ (k : ℤ) (x : ℝ), P (x + (k : ℝ) / β) ↔ P x) :
    (∀ᵐ x : ℝ ∂volume, P x) ↔ (∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) β⁻¹)), P x) := by
  refine ⟨fun h ↦ ae_restrict_of_ae h, fun h ↦ ?_⟩
  rw [ae_iff, show {x : ℝ | ¬ P x} =
      ⋃ k : ℤ, ({x : ℝ | ¬ P x} ∩ Set.Ico ((k : ℝ) / β) (((k : ℝ) + 1) / β)) from by
    rw [← Set.inter_iUnion, iUnion_Ico_div hβ, Set.inter_univ]]
  refine measure_iUnion_null fun k ↦ ?_
  have hpre : (fun x : ℝ ↦ x + (k : ℝ) / β) ⁻¹'
      ({x : ℝ | ¬ P x} ∩ Set.Ico ((k : ℝ) / β) (((k : ℝ) + 1) / β)) =
      ({x : ℝ | ¬ P x} ∩ Set.Ico (0 : ℝ) β⁻¹) := by
    rw [Set.preimage_inter, preimage_Ico_add_div hβ k]
    congr 1; ext x; simp only [mem_preimage, Set.mem_ofPred_eq, hper k x]
  have hmp := measurePreserving_add_right (volume : Measure ℝ) ((k : ℝ) / β)
  rw [← hmp.measure_preimage_emb (measurableEmbedding_addRight ((k : ℝ) / β)), hpre,
    ← Measure.restrict_apply' measurableSet_Ico]
  exact ae_iff.mp h

private lemma norm_sq_tsum_le_sq (a b : ℤ → ℂ)
    (ha : Summable (fun n : ℤ ↦ ‖a n‖ ^ 2)) (hb : Summable (fun n : ℤ ↦ ‖b n‖ ^ 2)) :
    Summable (fun n : ℤ ↦ a n * b n) ∧
      ‖∑' n : ℤ, a n * b n‖ ^ 2 ≤ (∑' n : ℤ, ‖a n‖ ^ 2) * (∑' n : ℤ, ‖b n‖ ^ 2) := by
  have hnorm : Summable (fun n : ℤ ↦ ‖a n‖ * ‖b n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun n ↦ by nlinarith [sq_nonneg (‖a n‖ - ‖b n‖)]) ((ha.add hb).mul_left (1 / 2))
  have hab : Summable (fun n : ℤ ↦ ‖a n * b n‖) := by simpa only [norm_mul] using hnorm
  refine ⟨hab.of_norm, (pow_le_pow_left₀ (norm_nonneg _) (by
    simpa only [norm_mul] using norm_tsum_le_tsum_norm hab) 2).trans
    (le_of_tendsto (hnorm.hasSum.pow 2) (.of_forall fun s ↦
      (Finset.sum_mul_sq_le_sq_mul_sq s (fun n ↦ ‖a n‖) (fun n ↦ ‖b n‖)).trans
        (mul_le_mul (ha.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
          (hb.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _))))⟩

private lemma tsum_norm_sq_add_sqrt_le' {ι : Type*} (u v : ι → ℂ)
    (hu : Summable (fun i ↦ ‖u i‖ ^ 2)) (hv : Summable (fun i ↦ ‖v i‖ ^ 2)) :
    Summable (fun i ↦ ‖u i + v i‖ ^ 2) ∧
      Real.sqrt (∑' i, ‖u i + v i‖ ^ 2) ≤
        Real.sqrt (∑' i, ‖u i‖ ^ 2) + Real.sqrt (∑' i, ‖v i‖ ^ 2) := by
  have huv : Summable (fun i ↦ ‖u i + v i‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun i ↦ by nlinarith [norm_add_le (u i) (v i), sq_nonneg (‖u i‖ - ‖v i‖),
        norm_nonneg (u i), norm_nonneg (v i), norm_nonneg (u i + v i)])
      ((hu.mul_left 2).add (hv.mul_left 2))
  have hprod : Summable (fun i ↦ ‖u i‖ * ‖v i‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun i ↦ by nlinarith [sq_nonneg (‖u i‖ - ‖v i‖)]) ((hu.add hv).mul_left (1 / 2))
  have hcs : ∑' i, ‖u i‖ * ‖v i‖ ≤
      Real.sqrt (∑' i, ‖u i‖ ^ 2) * Real.sqrt (∑' i, ‖v i‖ ^ 2) := by
    rw [← Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (le_of_tendsto (hprod.hasSum.pow 2) (.of_forall fun s ↦
      (Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ ‖u i‖) (fun i ↦ ‖v i‖)).trans
        (mul_le_mul (hu.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
          (hv.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _))))
  refine ⟨huv, Real.sqrt_le_iff.mpr ⟨by positivity, (huv.tsum_le_tsum (fun i ↦ by
    nlinarith [norm_add_le (u i) (v i), norm_nonneg (u i), norm_nonneg (v i),
      norm_nonneg (u i + v i)]) ((hu.add (hprod.mul_left 2)).add hv)).trans ?_⟩⟩
  rw [Summable.tsum_add (hu.add (hprod.mul_left 2)) hv,
    Summable.tsum_add hu (hprod.mul_left 2), tsum_mul_left, add_sq,
    Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]; linarith

private lemma abs_sqrt_tsum_norm_sq_sub_le {ι : Type*} (u v w : ι → ℂ)
    (hu : Summable (fun i ↦ ‖u i‖ ^ 2)) (hv : Summable (fun i ↦ ‖v i‖ ^ 2))
    (hw : Summable (fun i ↦ ‖w i‖ ^ 2)) (huv : ∀ i, u i + w i = v i) :
    |Real.sqrt (∑' i, ‖u i‖ ^ 2) - Real.sqrt (∑' i, ‖v i‖ ^ 2)| ≤
      Real.sqrt (∑' i, ‖w i‖ ^ 2) := by
  have h1 := (tsum_norm_sq_add_sqrt_le' u w hu hw).2
  have h2 := (tsum_norm_sq_add_sqrt_le' v (fun i ↦ -w i) hv (by simpa only [norm_neg] using hw)).2
  simp_rw [huv] at h1
  simp_rw [show ∀ i, v i + -w i = u i from fun i ↦ by rw [← huv i]; ring, norm_neg] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Fibered `L²` decomposition of `f ∈ L²(ℝ, ℂ)` at period `β⁻¹` (`β > 0`). -/
theorem fiber_l2_decomp_div {β : ℝ} (hβ : 0 < β) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) β⁻¹)),
      Summable (fun n : ℤ ↦ ‖(f : ℝ → ℂ) (x + (n : ℝ) / β)‖ ^ 2)) ∧
    Integrable (fun x : ℝ ↦ ∑' n : ℤ, ‖(f : ℝ → ℂ) (x + (n : ℝ) / β)‖ ^ 2)
      (volume.restrict (Set.Ico (0 : ℝ) β⁻¹)) ∧
    (∫ x in Set.Ico (0 : ℝ) β⁻¹, ∑' n : ℤ, ‖(f : ℝ → ℂ) (x + (n : ℝ) / β)‖ ^ 2 ∂volume =
      ‖f‖ ^ 2) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) β⁻¹)
  have hf_norm_sq : ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂volume = ‖f‖ ^ 2 := by
    have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (f := f) (g := f))
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner f f)] at h
    simpa only [inner_self_eq_norm_sq] using h.symm
  have hf_lint : ∫⁻ x : ℝ, ‖(f : ℝ → ℂ) x‖ₑ ^ 2 ∂volume = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← hf_norm_sq, ofReal_integral_eq_lintegral_ofReal (Lp.memLp f).norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hmeas_n : ∀ n : ℤ, AEStronglyMeasurable (fun x : ℝ ↦ ‖(f : ℝ → ℂ) (x + (n : ℝ) / β)‖ ^ 2)
      μ₀ := fun _ ↦
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving (qmp_add_restrict_Ico _)).norm.pow 2
  have hmeas_en : ∀ n : ℤ, AEMeasurable (fun x : ℝ ↦ ‖(f : ℝ → ℂ) (x + (n : ℝ) / β)‖ₑ ^ 2)
      μ₀ := fun _ ↦
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
      (qmp_add_restrict_Ico _)).eNorm.pow_const 2
  have hf_lintegral : ∫⁻ x in Set.Ico (0 : ℝ) β⁻¹,
      ∑' n : ℤ, ‖(f : ℝ → ℂ) (x + (n : ℝ) / β)‖ₑ ^ 2 ∂volume = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [lintegral_tsum hmeas_en, ← hf_lint, lintegral_eq_tsum_Ico_div hβ]
  have hfib_sum : ∀ᵐ x ∂μ₀, Summable (fun n : ℤ ↦ ‖(f : ℝ → ℂ) (x + (n : ℝ) / β)‖ ^ 2) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas_en)
      (hf_lintegral.trans_lt ENNReal.ofReal_lt_top).ne] with x hx
    simp_rw [show ∀ n : ℤ, ‖(f : ℝ → ℂ) (x + (n : ℝ) / β)‖ₑ ^ 2 =
        ENNReal.ofReal (‖(f : ℝ → ℂ) (x + (n : ℝ) / β)‖ ^ 2) from fun n ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]] at hx
    exact (ENNReal.summable_toReal hx.ne).congr fun n ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have hlint_eq : ∫⁻ x in Set.Ico (0 : ℝ) β⁻¹,
      ‖∑' n : ℤ, ‖(f : ℝ → ℂ) (x + (n : ℝ) / β)‖ ^ 2‖ₑ ∂volume = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [← hf_lintegral]; refine lintegral_congr_ae (hfib_sum.mono fun x hx ↦ ?_)
    dsimp only; rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hx]
    exact tsum_congr fun _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hfib_int : Integrable (fun x : ℝ ↦ ∑' n : ℤ, ‖(f : ℝ → ℂ) (x + (n : ℝ) / β)‖ ^ 2) μ₀ :=
    ⟨aestronglyMeasurable_of_tendsto_ae atTop
      (fun _ ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hmeas_n n)
      (hfib_sum.mono fun _ hx ↦ tendsto_sum_Icc_of_hasSum' hx.hasSum),
      hlint_eq.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hfib_sum, hfib_int, (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hfib_int
    (.of_forall fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _), ← hlint_eq]
  exact setLIntegral_congr_fun measurableSet_Ico fun _ _ ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _)]

/-- For `g ∈ L²(ℝ, ℂ)` and countable `Λ`, `n ↦ ‖g (x + n / β - λ)‖²` is summable for all
`λ ∈ Λ` at almost every `x ∈ [0, β⁻¹)`. -/
theorem ae_summable_shift_sq_restrict_Ico {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {β : ℝ} (hβ : 0 < β) {Λ : Set ℝ} (hΛ : Λ.Countable) :
    ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) β⁻¹)), ∀ lam : Λ,
      Summable (fun n : ℤ ↦ ‖g (x + (n : ℝ) / β - (lam : ℝ))‖ ^ 2) := by
  have : Countable Λ := hΛ.to_subtype
  rw [ae_all_iff]; intro lam
  have htr : MemLp (fun y : ℝ ↦ g (y - (lam : ℝ))) 2 volume :=
    hg.comp_measurePreserving (measurePreserving_sub_right volume (lam : ℝ))
  obtain ⟨hsum_lp, _, _⟩ := fiber_l2_decomp_div hβ (htr.toLp (fun y ↦ g (y - (lam : ℝ))))
  have hae_shift : ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) β⁻¹)), ∀ n : ℤ,
      ((htr.toLp (fun y ↦ g (y - (lam : ℝ))) : ℝ → ℂ) (x + (n : ℝ) / β)) =
        g (x + (n : ℝ) / β - (lam : ℝ)) := by
    rw [ae_all_iff]; intro n; exact (qmp_add_restrict_Ico _).ae_eq_comp htr.coeFn_toLp
  filter_upwards [hsum_lp, hae_shift] with x hx heq
  exact hx.congr fun n ↦ by rw [heq n]

/-- An integrable function on `[0, T)` whose Fourier coefficients lie in `ℓ²(ℤ)` belongs to
`L²((0, T])`. -/
theorem memLp_two_of_integrable_of_summable_fourierCoeffOn
    {T : ℝ} (hT : 0 < T) {Φ : ℝ → ℂ}
    (hΦ_int : Integrable Φ (volume.restrict (Set.Ico (0 : ℝ) T)))
    (hsum : Summable (fun n : ℤ ↦ ‖AddCircle.fourierCoeffOn hT Φ n‖ ^ 2)) :
    MemLp Φ 2 (volume.restrict (Set.Ioc (0 : ℝ) T)) := by
  have : Fact (0 < T) := ⟨hT⟩
  have hΦ_ioc : MemLp Φ 1 (volume.restrict (Set.Ioc (0 : ℝ) (0 + T))) := by
    rw [zero_add, memLp_one_iff_integrable, ← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact hΦ_int
  let φ : AddCircle T → ℂ := AddCircle.liftIoc T 0 Φ
  have hφ_int : Integrable φ AddCircle.haarAddCircle :=
    memLp_one_iff_integrable.mp hΦ_ioc.memLp_liftIoc.haarAddCircle
  let c : ℤ → ℂ := fun n ↦ AddCircle.fourierCoeffOn hT Φ n
  have hc_mem : Memℓp c 2 := by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    exact memℓp_gen (by simpa [h2, Real.rpow_two] using hsum)
  let ψ : Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) := AddCircle.fourierBasis.repr.symm ⟨c, hc_mem⟩
  have hψ_int : Integrable (⇑ψ) AddCircle.haarAddCircle :=
    memLp_one_iff_integrable.mp ((Lp.memLp ψ).mono_exponent (by norm_num))
  have hcoeff : ∀ n : ℤ, AddCircle.fourierCoeff φ n = AddCircle.fourierCoeff (⇑ψ) n := fun n ↦ by
    have h1 : AddCircle.fourierCoeff φ n = c n := by
      dsimp only [φ, c]; rw [AddCircle.fourierCoeff_liftIoc_eq,
          AddCircle.fourierCoeffOn_eq_integral,
        AddCircle.fourierCoeffOn_eq_integral, zero_add]
    have h2 : AddCircle.fourierCoeff (⇑ψ) n = c n := by
      rw [← AddCircle.fourierBasis_repr ψ n, LinearIsometryEquiv.apply_symm_apply, lp.coe_mk]
    exact h1.trans h2.symm
  have hae_vol : φ =ᵐ[volume] (⇑ψ) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.ae_smul_measure (hφ_int.ae_eq_of_forall_fourierCoeff_eq hψ_int hcoeff)
      (ENNReal.ofReal T)
  have hmp := AddCircle.measurePreserving_mk T 0
  have hψ_comp : MemLp (fun x : ℝ ↦ (⇑ψ) (x : AddCircle T)) 2
      (volume.restrict (Set.Ioc (0 : ℝ) (0 + T))) :=
    (Lp.memLp ψ).of_haarAddCircle.comp_measurePreserving hmp
  have hΦ_eq : (fun x : ℝ ↦ (⇑ψ) (x : AddCircle T)) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (0 + T))]
      Φ := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hae_vol.symm,
      ae_restrict_mem measurableSet_Ioc] with x hx hmem
    simp only [Function.comp_apply] at hx; dsimp only [φ] at hx
    rw [AddCircle.liftIoc_coe_apply hmem] at hx; exact hx
  rw [zero_add] at hψ_comp hΦ_eq; exact hψ_comp.ae_eq hΦ_eq

/-- Periodization of `x ↦ ∑' n : ℤ, g (x + n / β - a₀) * exp (2π i b₀ (x + n / β)) *`
`star (f (x + n / β))` is integrable on `[0, β⁻¹)` and has `(-m)`-th Fourier coefficient
`β * ⟪f, M_{β m + b₀} T_{a₀} g⟫`. -/
theorem periodized_gabor_fourierCoeffOn {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {β : ℝ} (hβ : 0 < β) (a₀ b₀ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    let Φ : ℝ → ℂ := fun x ↦ ∑' n : ℤ, g (x + (n : ℝ) / β - a₀) *
      Complex.exp (2 * Real.pi * Complex.I * b₀ * (x + (n : ℝ) / β)) *
      star ((f : ℝ → ℂ) (x + (n : ℝ) / β))
    Integrable Φ (volume.restrict (Set.Ico (0 : ℝ) β⁻¹)) ∧
    (∀ m : ℤ, AddCircle.fourierCoeffOn (inv_pos.mpr hβ) Φ (-m) =
      (β : ℂ) * ⟪f, timeFreqShiftLp a₀ (β * m + b₀) (hg.toLp g)⟫_ℂ) := by
  intro Φ
  let H : ℝ → ℂ := fun y ↦ g (y - a₀) *
    Complex.exp (2 * Real.pi * Complex.I * b₀ * (y : ℂ)) * star ((f : ℝ → ℂ) y)
  have hΦ_def : Φ = fun x ↦ ∑' n : ℤ, H (x + (n : ℝ) / β) :=
    funext fun x ↦ tsum_congr fun n ↦ by dsimp only [H]; push_cast; rfl
  let μ₀ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) β⁻¹)
  have hH1 : MemLp (fun y : ℝ ↦ g (y - a₀) *
      Complex.exp (2 * Real.pi * Complex.I * b₀ * y)) 2 volume := by
    have htr := hg.comp_measurePreserving (measurePreserving_sub_right volume a₀)
    refine htr.norm.mono' (htr.aestronglyMeasurable.mul
      (by fun_prop : Continuous fun y : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * b₀ * y)).aestronglyMeasurable)
      (.of_forall fun _ ↦ by
        dsimp only [Function.comp_apply]; rw [norm_mul, norm_exp_mod', mul_one])
  have hH2 : MemLp (fun y : ℝ ↦ star ((f : ℝ → ℂ) y)) 2 volume :=
    (Lp.memLp f).norm.mono' (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
      (.of_forall fun _ ↦ by simp)
  have hH_int : Integrable H volume := hH1.integrable_mul hH2
  have hH_meas : ∀ n : ℤ, AEStronglyMeasurable (fun x : ℝ ↦ H (x + (n : ℝ) / β)) μ₀ := fun _ ↦
    hH_int.aestronglyMeasurable.comp_quasiMeasurePreserving (qmp_add_restrict_Ico _)
  have hlint_tsum : ∫⁻ x in Set.Ico (0 : ℝ) β⁻¹, ∑' n : ℤ, ‖H (x + (n : ℝ) / β)‖ₑ ∂volume =
      ∫⁻ y : ℝ, ‖H y‖ₑ ∂volume := by
    rw [lintegral_tsum fun n ↦ (hH_meas n).eNorm]
    exact (lintegral_eq_tsum_Ico_div hβ fun y ↦ ‖H y‖ₑ).symm
  have hsum_ae : ∀ᵐ x ∂μ₀, Summable (fun n : ℤ ↦ H (x + (n : ℝ) / β)) := by
    have hlt : ∫⁻ x in Set.Ico (0 : ℝ) β⁻¹, ∑' n : ℤ, ‖H (x + (n : ℝ) / β)‖ₑ ∂volume < ⊤ := by
      rw [hlint_tsum]; exact hH_int.2
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n ↦ (hH_meas n).eNorm) hlt.ne] with x hx
    exact (ENNReal.summable_toReal hx.ne).of_norm_bounded fun n ↦ by simp
  have hΦ_meas : AEStronglyMeasurable Φ μ₀ := by
    rw [hΦ_def]; exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun _ ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ hH_meas n)
      (hsum_ae.mono fun _ hx ↦ tendsto_sum_Icc_of_hasSum' hx.hasSum)
  refine ⟨⟨hΦ_meas, (lintegral_mono (g := fun x ↦ ∑' n : ℤ, ‖H (x + (n : ℝ) / β)‖ₑ)
    fun x ↦ by rw [hΦ_def]; exact eNorm_tsum_le_tsum_eNorm).trans_lt
      (by rw [hlint_tsum]; exact hH_int.2)⟩, fun m ↦ ?_⟩
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, one_div, inv_inv,
    intervalIntegral.integral_of_le (inv_pos.mpr hβ).le,
    ← Measure.restrict_congr_set Ico_ae_eq_Ioc, Complex.real_smul]
  congr 1; simp_rw [neg_neg, AddCircle.fourier_coe_apply, smul_eq_mul]; rw [hΦ_def]
  have hpow : ∀ (x : ℝ) (n : ℤ),
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) / ((β⁻¹ : ℝ) : ℂ)) *
        H (x + (n : ℝ) / β) =
      Complex.exp (2 * Real.pi * Complex.I * ((β * m : ℝ) : ℂ) * ((x + (n : ℝ) / β : ℝ) : ℂ)) *
        H (x + (n : ℝ) / β) := fun x n ↦ by
    congr 1; rw [← mul_one (Complex.exp _), ← exp_two_pi_I_int_mul' (m * n), ← Complex.exp_add]
    congr 1; have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    push_cast; field_simp [hβc]
  simp_rw [← tsum_mul_left, hpow]
  have htot : ∑' n : ℤ, ∫⁻ x in Set.Ico (0 : ℝ) β⁻¹, ‖Complex.exp
      (2 * Real.pi * Complex.I * ((β * m : ℝ) : ℂ) * ((x + (n : ℝ) / β : ℝ) : ℂ)) *
      H (x + (n : ℝ) / β)‖ₑ ∂volume ≠ ⊤ := by
    rw [show (∑' n : ℤ, ∫⁻ x in Set.Ico (0 : ℝ) β⁻¹, ‖Complex.exp (2 * Real.pi * Complex.I *
        ((β * m : ℝ) : ℂ) * ((x + (n : ℝ) / β : ℝ) : ℂ)) * H (x + (n : ℝ) / β)‖ₑ ∂volume) =
        ∫⁻ y : ℝ, ‖H y‖ₑ ∂volume from by
      rw [lintegral_eq_tsum_Ico_div hβ]; exact tsum_congr fun n ↦
        setLIntegral_congr_fun measurableSet_Ico fun _ _ ↦ by
          rw [← ofReal_norm, norm_mul, norm_exp_mod', one_mul, ofReal_norm]]
    exact hH_int.2.ne
  rw [integral_tsum (f := fun (n : ℤ) (x : ℝ) ↦ Complex.exp
      (2 * Real.pi * Complex.I * ((β * m : ℝ) : ℂ) * ((x + (n : ℝ) / β : ℝ) : ℂ)) *
        H (x + (n : ℝ) / β))
    (fun n : ℤ ↦ (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp
      (2 * Real.pi * Complex.I * ((β * m : ℝ) : ℂ) *
        ((x + (n : ℝ) / β : ℝ) : ℂ))).aestronglyMeasurable.mul (hH_meas n)) htot]
  have hint_prod : Integrable (fun y : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * ((β * m : ℝ) : ℂ) * (y : ℂ)) * H y) volume :=
    hH_int.norm.mono' ((by fun_prop : Continuous fun y : ℝ ↦ Complex.exp
      (2 * Real.pi * Complex.I * ((β * m : ℝ) : ℂ) * (y : ℂ))).aestronglyMeasurable.mul
      hH_int.aestronglyMeasurable) (.of_forall fun _ ↦ by rw [norm_mul, norm_exp_mod', one_mul])
  rw [(hasSum_integral_Ico_div hβ hint_prod).tsum_eq, ← inner_conj_symm, L2.inner_def,
    ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_timeFreqShiftLp_toLp a₀ (β * m + b₀) hg] with y hy
  simp only [RCLike.inner_apply, hy, timeFreqShiftFun_apply, H, map_mul, ← Complex.star_def,
    star_star]
  have he : 2 * (Real.pi : ℂ) * Complex.I * ((β * m : ℝ) : ℂ) * (y : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (b₀ : ℂ) * (y : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((β * m + b₀ : ℝ) : ℂ) * (y : ℂ) := by push_cast; ring
  calc Complex.exp (2 * Real.pi * Complex.I * ((β * m : ℝ) : ℂ) * (y : ℂ)) *
      (g (y - a₀) * Complex.exp (2 * Real.pi * Complex.I * (b₀ : ℂ) * (y : ℂ)) *
        star ((f : ℝ → ℂ) y))
      = g (y - a₀) * (Complex.exp (2 * Real.pi * Complex.I * ((β * m : ℝ) : ℂ) * (y : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (b₀ : ℂ) * (y : ℂ))) * star ((f : ℝ → ℂ) y) := by
          ring
    _ = star ((f : ℝ → ℂ) y) * (Complex.exp (2 * Real.pi * Complex.I *
          ((β * m + b₀ : ℝ) : ℂ) * (y : ℂ)) * g (y - a₀)) := by
          rw [← Complex.exp_add, he]; ring

/-- Parseval identity for the periodized inner product series at frequency step `β`. -/
theorem hasSum_inner_sq_of_memLp_periodization {g : ℝ → ℂ} (hg : MemLp g 2 volume)
    {β : ℝ} (hβ : 0 < β) (a₀ b₀ : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ))
    (hmem : MemLp (fun x : ℝ ↦ ∑' n : ℤ, g (x + (n : ℝ) / β - a₀) *
        Complex.exp (2 * Real.pi * Complex.I * b₀ * (x + (n : ℝ) / β)) *
        star ((f : ℝ → ℂ) (x + (n : ℝ) / β)))
      2 (volume.restrict (Set.Ioc (0 : ℝ) β⁻¹))) :
    HasSum (fun m : ℤ ↦ ‖⟪timeFreqShiftLp a₀ (β * m + b₀) (hg.toLp g), f⟫_ℂ‖ ^ 2)
      (β⁻¹ * ∫ x in Set.Ico (0 : ℝ) β⁻¹,
        ‖∑' n : ℤ, g (x + (n : ℝ) / β - a₀) *
          Complex.exp (2 * Real.pi * Complex.I * b₀ * (x + (n : ℝ) / β)) *
          star ((f : ℝ → ℂ) (x + (n : ℝ) / β))‖ ^ 2 ∂volume) := by
  have hP := AddCircle.hasSum_sq_fourierCoeffOn (inv_pos.mpr hβ) hmem
  rw [sub_zero, inv_inv, smul_eq_mul, intervalIntegral.integral_of_le (inv_pos.mpr hβ).le,
    ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at hP
  have hcoeff := (periodized_gabor_fourierCoeffOn hg hβ a₀ b₀ f).2
  have hneg := (Equiv.neg ℤ).hasSum_iff.mpr hP
  simp_rw [Function.comp_def, Equiv.neg_apply, hcoeff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hβ.le, mul_pow, norm_inner_symm f] at hneg
  have hdiv := hneg.mul_left ((β ^ 2)⁻¹)
  simp_rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hβ.ne'), one_mul] at hdiv
  have hfac : (β ^ 2)⁻¹ * β = β⁻¹ := by field_simp [hβ.ne']
  rwa [hfac] at hdiv

/-- Pointwise norm-square equality between the periodized kernel and `semiIrregularPreGramian`. -/
theorem norm_sq_periodization_eq_preGramian {g : ℝ → ℂ} {β : ℝ} {Λ : Set ℝ} {c : Λ → ℝ}
    {x : ℝ} {v : ℤ → ℂ} {lam : Λ} {f_vals : ℤ → ℂ} (hf_eq : ∀ n : ℤ, f_vals n = v n) :
    ‖∑' n : ℤ, g (x + (n : ℝ) / β - (lam : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * c lam * (x + (n : ℝ) / β)) * f_vals n‖ ^ 2 =
      ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2 := by
  have hterm : ∀ n : ℤ, g (x + (n : ℝ) / β - (lam : ℝ)) *
      Complex.exp (2 * Real.pi * Complex.I * c lam * (x + (n : ℝ) / β)) * f_vals n =
      Complex.exp (2 * Real.pi * Complex.I * c lam * x) *
        (g (x + (n : ℝ) / β - (lam : ℝ)) *
          Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n) := fun n ↦ by
    rw [hf_eq n, exp_c_shift_add]; ring
  simp_rw [hterm, tsum_mul_left, norm_mul, norm_exp_mod', one_mul, semiIrregularPreGramian_apply]

private lemma lintegral_tsum_ofReal_eq {Λ : Type*} [Countable Λ] {μ : Measure ℝ}
    {F : Λ → ℝ → ℝ} (hF_nn : ∀ lam x, 0 ≤ F lam x) (hF_int : ∀ lam, Integrable (F lam) μ) :
    ∫⁻ x, ∑' lam : Λ, ENNReal.ofReal (F lam x) ∂μ =
      ∑' lam : Λ, ENNReal.ofReal (∫ x, F lam x ∂μ) := by
  rw [lintegral_tsum fun lam ↦ ((hF_int lam).aestronglyMeasurable.aemeasurable).ennreal_ofReal]
  exact tsum_congr fun lam ↦
    (ofReal_integral_eq_lintegral_ofReal (hF_int lam) (.of_forall (hF_nn lam))).symm

/-- Tonelli integral-sum swap for a countable family of nonnegative integrable functions whose
integrals are summable. -/
theorem tsum_integral_nonneg_of_summable_integral {Λ : Type*} [Countable Λ]
    {μ : Measure ℝ} {F : Λ → ℝ → ℝ} (hF_nn : ∀ lam x, 0 ≤ F lam x)
    (hF_int : ∀ lam, Integrable (F lam) μ) (hsum : Summable (fun lam ↦ ∫ x, F lam x ∂μ)) :
    (∀ᵐ x ∂μ, Summable (fun lam ↦ F lam x)) ∧
    Integrable (fun x ↦ ∑' lam, F lam x) μ ∧
    ∫ x, (∑' lam, F lam x) ∂μ = ∑' lam, ∫ x, F lam x ∂μ := by
  have hswap := lintegral_tsum_ofReal_eq hF_nn hF_int
  have hfin : ∑' lam : Λ, ENNReal.ofReal (∫ x, F lam x ∂μ) =
      ENNReal.ofReal (∑' lam, ∫ x, F lam x ∂μ) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun lam ↦ integral_nonneg (hF_nn lam)) hsum).symm
  have hlt : ∫⁻ x, ∑' lam : Λ, ENNReal.ofReal (F lam x) ∂μ < ⊤ := by
    rw [hswap, hfin]; exact ENNReal.ofReal_lt_top
  have hae : ∀ᵐ x ∂μ, Summable (fun lam ↦ F lam x) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun lam ↦
      ((hF_int lam).aestronglyMeasurable.aemeasurable).ennreal_ofReal) hlt.ne] with x hx
    exact (ENNReal.summable_toReal hx.ne).congr fun lam ↦ ENNReal.toReal_ofReal (hF_nn lam x)
  have hlint_S : ∫⁻ x, ‖∑' lam, F lam x‖ₑ ∂μ = ENNReal.ofReal (∑' lam, ∫ x, F lam x ∂μ) := by
    rw [← hfin, ← hswap]; refine lintegral_congr_ae (hae.mono fun x hx ↦ ?_)
    dsimp only; rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg (hF_nn · x)),
      ENNReal.ofReal_tsum_of_nonneg (hF_nn · x) hx]
  have hmeas_S : AEStronglyMeasurable (fun x ↦ ∑' lam, F lam x) μ := by
    have h_en : AEMeasurable (fun x ↦ ∑' lam, ENNReal.ofReal (F lam x)) μ :=
      AEMeasurable.tsum fun lam ↦ ((hF_int lam).aestronglyMeasurable.aemeasurable).ennreal_ofReal
    refine (h_en.ennreal_toReal).aestronglyMeasurable.congr (hae.mono fun x hx ↦ ?_)
    dsimp only; rw [← ENNReal.ofReal_tsum_of_nonneg (hF_nn · x) hx,
      ENNReal.toReal_ofReal (tsum_nonneg (hF_nn · x))]
  have hS_int : Integrable (fun x ↦ ∑' lam, F lam x) μ :=
    ⟨hmeas_S, hlint_S.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hae, hS_int, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ tsum_nonneg
    (hF_nn · x)) (tsum_nonneg fun lam ↦ integral_nonneg (hF_nn lam))).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hS_int (.of_forall fun x ↦ tsum_nonneg (hF_nn · x)),
    ← hlint_S]
  exact lintegral_congr fun x ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (tsum_nonneg (hF_nn · x))]

/-- Tonelli sum-integral swap for a countable family of nonnegative integrable functions whose
pointwise sum is integrable. -/
theorem summable_integral_nonneg_of_integrable_tsum {Λ : Type*} [Countable Λ]
    {μ : Measure ℝ} {F : Λ → ℝ → ℝ} (hF_nn : ∀ lam x, 0 ≤ F lam x)
    (hF_int : ∀ lam, Integrable (F lam) μ) (hS_ae : ∀ᵐ x ∂μ, Summable (fun lam ↦ F lam x))
    (hS_int : Integrable (fun x ↦ ∑' lam, F lam x) μ) :
    Summable (fun lam ↦ ∫ x, F lam x ∂μ) ∧
    ∑' lam, ∫ x, F lam x ∂μ = ∫ x, (∑' lam, F lam x) ∂μ := by
  have hswap := lintegral_tsum_ofReal_eq hF_nn hF_int
  have hlint_S : ∫⁻ x, ∑' lam : Λ, ENNReal.ofReal (F lam x) ∂μ =
      ENNReal.ofReal (∫ x, (∑' lam, F lam x) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hS_int (.of_forall fun x ↦ tsum_nonneg (hF_nn · x))]
    exact lintegral_congr_ae (hS_ae.mono fun x hx ↦
      (ENNReal.ofReal_tsum_of_nonneg (hF_nn · x) hx).symm)
  have hsum : Summable (fun lam ↦ ∫ x, F lam x ∂μ) := by
    have hlt : ∑' lam : Λ, ENNReal.ofReal (∫ x, F lam x ∂μ) ≠ ⊤ := by
      rw [← hswap, hlint_S]; exact ENNReal.ofReal_ne_top
    exact (ENNReal.summable_toReal hlt).congr fun lam ↦
      ENNReal.toReal_ofReal (integral_nonneg (hF_nn lam))
  refine ⟨hsum, (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun lam ↦ integral_nonneg (hF_nn lam))
    (integral_nonneg fun x ↦ tsum_nonneg (hF_nn · x))).mp ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (fun lam ↦ integral_nonneg (hF_nn lam)) hsum, ← hswap, hlint_S]

/-! ### Rational `ℓ²` density helpers -/

/-- Countable index type of finitely supported complex-rational sequences on `[-N, N] ∩ ℤ`. -/
abbrev RatFinSeq : Type := Σ N : ℕ, Fin (2 * N + 1) → ℚ × ℚ

/-- Finitely supported sequence `ℤ → ℂ` with complex-rational entries encoded by `d : RatFinSeq`. -/
def ratFinSeq (d : RatFinSeq) (k : ℤ) : ℂ :=
  if h : -(d.1 : ℤ) ≤ k ∧ k ≤ d.1 then
    let p := d.2 ⟨(k + d.1).natAbs, by omega⟩
    (p.1 : ℝ) + (p.2 : ℝ) * Complex.I
  else 0

theorem ratFinSeq_def (d : RatFinSeq) (k : ℤ) :
    ratFinSeq d k = if h : -(d.1 : ℤ) ≤ k ∧ k ≤ d.1 then
      let p := d.2 ⟨(k + d.1).natAbs, by omega⟩
      (p.1 : ℝ) + (p.2 : ℝ) * Complex.I
    else 0 := by rfl

/-- Every `ratFinSeq d` belongs to `ℓ²(ℤ)`. -/
theorem summable_ratFinSeq_sq (d : RatFinSeq) :
    Summable (fun k : ℤ ↦ ‖ratFinSeq d k‖ ^ 2) :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(d.1 : ℤ)) d.1) fun k hk ↦ by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    have hnot : ¬ (-(d.1 : ℤ) ≤ k ∧ k ≤ d.1) := fun ⟨h1, h2⟩ ↦ by omega
    simp [ratFinSeq_def, hnot]

private lemma exists_ratFinSeq_tendsto {v : ℤ → ℂ} (hv : Summable (fun k : ℤ ↦ ‖v k‖ ^ 2)) :
    ∃ d : ℕ → RatFinSeq,
      Tendsto (fun m : ℕ ↦ ∑' k : ℤ, ‖v k - ratFinSeq (d m) k‖ ^ 2) atTop (nhds 0) := by
  have happrox : ∀ ε > 0, ∃ d : RatFinSeq, ∑' k : ℤ, ‖v k - ratFinSeq d k‖ ^ 2 < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_sum_Icc_of_hasSum' hv.hasSum) (ε / 2)
      (half_pos hε)
    let S : Finset ℤ := Finset.Icc (-(N : ℤ)) N
    have hS_pos : (0 : ℝ) < S.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let δ : ℝ := Real.sqrt (ε / (4 * S.card))
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hrat : ∀ i : Fin (2 * N + 1), ∃ pq : ℚ × ℚ,
        |(v ((i : ℤ) - N)).re - (pq.1 : ℝ)| < δ ∧ |(v ((i : ℤ) - N)).im - (pq.2 : ℝ)| < δ :=
      fun i ↦ by
        obtain ⟨p₀, hp1, hp2⟩ := exists_rat_btwn
          (show (v ((i : ℤ) - N)).re - δ < (v ((i : ℤ) - N)).re + δ by linarith)
        obtain ⟨q₀, hq1, hq2⟩ := exists_rat_btwn
          (show (v ((i : ℤ) - N)).im - δ < (v ((i : ℤ) - N)).im + δ by linarith)
        exact ⟨(p₀, q₀), abs_lt.mpr ⟨by linarith, by linarith⟩,
          abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose pq hpq using hrat; let d : RatFinSeq := ⟨N, pq⟩
    have htail_sum : Summable (fun k : ℤ ↦ if k ∈ S then (0 : ℝ) else ‖v k‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> simp) hv
    have htail_lt : ∑' k : ℤ, (if k ∈ S then (0 : ℝ) else ‖v k‖ ^ 2) < ε / 2 := by
      have hadd := (summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk] :
        Summable (fun k : ℤ ↦ if k ∈ S then ‖v k‖ ^ 2 else 0)).tsum_add htail_sum
      simp_rw [show ∀ k : ℤ, (if k ∈ S then ‖v k‖ ^ 2 else 0) +
          (if k ∈ S then 0 else ‖v k‖ ^ 2) = ‖v k‖ ^ 2 from fun k ↦ by split_ifs <;> ring] at hadd
      have hfin_eq : ∑' k : ℤ, (if k ∈ S then ‖v k‖ ^ 2 else 0) = ∑ k ∈ S, ‖v k‖ ^ 2 :=
        (tsum_eq_sum (s := S) fun k hk ↦ by simp [hk]).trans
          (Finset.sum_congr rfl fun k hk ↦ by simp [hk])
      have hdist := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hdist; linarith
    have hhead_lt : ∑ k ∈ S, ‖v k - ratFinSeq d k‖ ^ 2 < ε / 2 := by
      calc ∑ k ∈ S, ‖v k - ratFinSeq d k‖ ^ 2 < ∑ _k ∈ S, ε / (2 * S.card) := by
            refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
              fun k hk ↦ ?_
            have hk_bnd : -(N : ℤ) ≤ k ∧ k ≤ N := Finset.mem_Icc.mp hk
            let i : Fin (2 * N + 1) := ⟨(k + N).natAbs, by omega⟩
            have hi_eq : (i : ℤ) - N = k := by
              change ((k + N).natAbs : ℤ) - N = k; rw [Int.natAbs_of_nonneg (by omega)]; ring
            have hd_eq : ratFinSeq d k = ((pq i).1 : ℝ) + ((pq i).2 : ℝ) * Complex.I := by
              simp [ratFinSeq_def, d, hk_bnd, i]
            have h1 := (hpq i).1; have h2 := (hpq i).2; rw [hi_eq] at h1 h2
            have hre : ((v k - ratFinSeq d k).re) ^ 2 < δ ^ 2 := by
              rw [hd_eq]; simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re,
                Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
                sub_zero, add_zero]
              simpa [sq_abs] using sq_lt_sq' (abs_lt.mp h1).1 (abs_lt.mp h1).2
            have him : ((v k - ratFinSeq d k).im) ^ 2 < δ ^ 2 := by
              rw [hd_eq]; simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im,
                Complex.mul_im, Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero,
                add_zero, zero_add]
              simpa [sq_abs] using sq_lt_sq' (abs_lt.mp h2).1 (abs_lt.mp h2).2
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
            have hsum_d : δ ^ 2 + δ ^ 2 = ε / (2 * S.card) := by
              rw [Real.sq_sqrt (by positivity)]; field_simp; ring
            linarith
        _ = ε / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hS_pos.ne']
    have hsplit : ∑' k : ℤ, ‖v k - ratFinSeq d k‖ ^ 2 = (∑ k ∈ S, ‖v k - ratFinSeq d k‖ ^ 2) +
        ∑' k : ℤ, (if k ∈ S then (0 : ℝ) else ‖v k‖ ^ 2) := by
      have hadd := (summable_of_ne_finset_zero (s := S) fun k hk ↦ by simp [hk] :
        Summable (fun k : ℤ ↦ if k ∈ S then ‖v k - ratFinSeq d k‖ ^ 2 else 0)).tsum_add htail_sum
      have heq_f : (fun k : ℤ ↦ (if k ∈ S then ‖v k - ratFinSeq d k‖ ^ 2 else 0) +
          (if k ∈ S then 0 else ‖v k‖ ^ 2)) = fun k ↦ ‖v k - ratFinSeq d k‖ ^ 2 := funext fun k ↦ by
        by_cases hk : k ∈ S
        · simp [hk]
        · have hnot : ¬ (-(N : ℤ) ≤ k ∧ k ≤ N) := fun h ↦ hk (Finset.mem_Icc.mpr h)
          simp [hk, ratFinSeq_def, d, hnot]
      rw [heq_f] at hadd; rw [hadd]; congr 1
      exact (tsum_eq_sum (s := S) fun k hk ↦ by simp [hk]).trans
        (Finset.sum_congr rfl fun k hk ↦ by simp [hk])
    exact ⟨d, by linarith⟩
  choose d hd using fun m : ℕ ↦ happrox (1 / ((m : ℝ) + 1)) (by positivity)
  exact ⟨d, squeeze_zero (fun m ↦ tsum_nonneg fun _ ↦ sq_nonneg _) (fun m ↦ (hd m).le)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- Density extension of `semiIrregularPreGramian` `ℓ²` frame bounds from `ratFinSeq d` to
all sequences `v ∈ ℓ²(ℤ)`. -/
theorem preGramian_rat_approx_extension {g : ℝ → ℂ} {β : ℝ} {Λ : Set ℝ} {c : Λ → ℝ}
    {A B x : ℝ}
    (hx_row : ∀ lam : Λ, Summable (fun n : ℤ ↦ ‖g (x + (n : ℝ) / β - (lam : ℝ))‖ ^ 2))
    (hx_rat : ∀ d : RatFinSeq,
      Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g β Λ c x (ratFinSeq d) lam‖ ^ 2) ∧
      (β * A) * (∑' k : ℤ, ‖ratFinSeq d k‖ ^ 2) ≤
        (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x (ratFinSeq d) lam‖ ^ 2) ∧
      (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x (ratFinSeq d) lam‖ ^ 2) ≤
        (β * B) * (∑' k : ℤ, ‖ratFinSeq d k‖ ^ 2)) :
    ∀ v : ℤ → ℂ, Summable (fun k : ℤ ↦ ‖v k‖ ^ 2) →
      (∀ lam : Λ, Summable fun n : ℤ ↦ g (x + (n : ℝ) / β - (lam : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n) ∧
      Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
      (β * A) * (∑' k : ℤ, ‖v k‖ ^ 2) ≤
        (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
      (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ≤
        (β * B) * (∑' k : ℤ, ‖v k‖ ^ 2) := by
  have hrow : ∀ (v : ℤ → ℂ), Summable (fun k : ℤ ↦ ‖v k‖ ^ 2) → ∀ lam : Λ,
      Summable (fun n : ℤ ↦ g (x + (n : ℝ) / β - (lam : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n) ∧
      ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2 ≤
        (∑' n : ℤ, ‖g (x + (n : ℝ) / β - (lam : ℝ))‖ ^ 2) * (∑' k : ℤ, ‖v k‖ ^ 2) := by
    intro v hv lam
    have ha : Summable (fun n : ℤ ↦ ‖g (x + (n : ℝ) / β - (lam : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β))‖ ^ 2) :=
      (hx_row lam).congr fun n ↦ by rw [norm_mul, norm_exp_c_div, mul_one]
    obtain ⟨hs, hle⟩ := norm_sq_tsum_le_sq _ v ha hv
    refine ⟨hs, ?_⟩; rw [semiIrregularPreGramian_apply]; refine hle.trans_eq ?_; congr 1
    exact tsum_congr fun n ↦ by rw [norm_mul, norm_exp_c_div, mul_one]
  have hdiff_sum : ∀ {v : ℤ → ℂ} (_ : Summable (fun k : ℤ ↦ ‖v k‖ ^ 2)) (d : RatFinSeq),
      Summable (fun k : ℤ ↦ ‖v k - ratFinSeq d k‖ ^ 2) := fun {v} hv d ↦ by
    simpa only [sub_eq_add_neg] using (tsum_norm_sq_add_sqrt_le' v (fun k ↦ -ratFinSeq d k) hv
      (by simpa only [norm_neg] using summable_ratFinSeq_sq d)).1
  have hnorm_tendsto : ∀ {v : ℤ → ℂ} (hv : Summable (fun k : ℤ ↦ ‖v k‖ ^ 2)) {d : ℕ → RatFinSeq},
      Tendsto (fun m ↦ ∑' k : ℤ, ‖v k - ratFinSeq (d m) k‖ ^ 2) atTop (nhds 0) →
      Tendsto (fun m ↦ ∑' k : ℤ, ‖ratFinSeq (d m) k‖ ^ 2) atTop (nhds (∑' k : ℤ, ‖v k‖ ^ 2)) :=
    fun {v} hv d hlim ↦ by
      have hsqrt : Tendsto (fun m ↦ Real.sqrt (∑' k : ℤ, ‖ratFinSeq (d m) k‖ ^ 2)) atTop
          (nhds (Real.sqrt (∑' k : ℤ, ‖v k‖ ^ 2))) := by
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim.sqrt ε (by simpa using hε)
        refine ⟨M, fun m hm ↦ (Real.dist_eq _ _).trans_lt ((abs_sqrt_tsum_norm_sq_sub_le
          (ratFinSeq (d m)) v (fun k ↦ v k - ratFinSeq (d m) k) (summable_ratFinSeq_sq (d m)) hv
          (hdiff_sum hv (d m)) (fun _ ↦ by ring)).trans_lt (by
            simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hM m hm))⟩
      simpa only [Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)] using hsqrt.pow 2
  have hupper : ∀ v : ℤ → ℂ, Summable (fun k : ℤ ↦ ‖v k‖ ^ 2) →
      Summable (fun lam : Λ ↦ ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ∧
      (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2) ≤
        (β * B) * (∑' k : ℤ, ‖v k‖ ^ 2) := fun v hv ↦ by
    obtain ⟨d, hlim⟩ := exists_ratFinSeq_tendsto hv
    have hpt : ∀ lam : Λ, Tendsto (fun m ↦ ‖semiIrregularPreGramian g β Λ c x
        (ratFinSeq (d m)) lam‖ ^ 2) atTop
        (nhds (‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2)) := fun lam ↦ by
          have hdiff : Tendsto (fun m ↦ ‖semiIrregularPreGramian g β Λ c x v lam -
              semiIrregularPreGramian g β Λ c x (ratFinSeq (d m)) lam‖ ^ 2) atTop (nhds 0) := by
            refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
              (by simpa using hlim.const_mul (∑' n : ℤ, ‖g (x + (n : ℝ) / β - (lam : ℝ))‖ ^ 2))
            rw [semiIrregularPreGramian_def, semiIrregularPreGramian_def,
              ← ((hrow v hv lam).1).tsum_sub ((hrow _ (summable_ratFinSeq_sq (d m)) lam).1)]
            have hsub : (∑' n : ℤ, (g (x + (n : ℝ) / β - (lam : ℝ)) * Complex.exp
                (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * v n -
                g (x + (n : ℝ) / β - (lam : ℝ)) * Complex.exp
                (2 * Real.pi * Complex.I * c lam * ((n : ℝ) / β)) * ratFinSeq (d m) n)) =
                semiIrregularPreGramian g β Λ c x (fun k ↦ v k - ratFinSeq (d m) k) lam := by
              rw [semiIrregularPreGramian_def]; exact tsum_congr fun _ ↦ by ring
            rw [hsub]; exact (hrow _ (hdiff_sum hv (d m)) lam).2
          have h0 : Tendsto (fun m ↦ semiIrregularPreGramian g β Λ c x (ratFinSeq (d m)) lam) atTop
              (nhds (semiIrregularPreGramian g β Λ c x v lam)) := by
            rw [tendsto_iff_norm_sub_tendsto_zero]
            simpa [norm_sub_rev] using hdiff.sqrt.congr fun m ↦ Real.sqrt_sq (norm_nonneg _)
          exact h0.norm.pow 2
    have hfin_lim : ∀ F : Finset Λ, Tendsto (fun m ↦ ∑ lam ∈ F, ‖semiIrregularPreGramian g β Λ c x
        (ratFinSeq (d m)) lam‖ ^ 2) atTop
        (nhds (∑ lam ∈ F, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2)) := fun F ↦ by
      classical
      induction F using Finset.induction_on with
      | empty => simp
      | @insert a F ha ih => simpa only [Finset.sum_insert ha] using (hpt a).add ih
    have hfin : ∀ F : Finset Λ, ∑ lam ∈ F, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2 ≤
        (β * B) * (∑' k : ℤ, ‖v k‖ ^ 2) := fun F ↦
      le_of_tendsto_of_tendsto (hfin_lim F) ((hnorm_tendsto hv hlim).const_mul (β * B))
        (.of_forall fun m ↦ ((hx_rat (d m)).1.sum_le_tsum F fun _ _ ↦ sq_nonneg _).trans
          (hx_rat (d m)).2.2)
    have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩
  intro v hv; obtain ⟨hsum_v, hle_B⟩ := hupper v hv
  refine ⟨fun lam ↦ (hrow v hv lam).1, hsum_v, ?_, hle_B⟩
  obtain ⟨d, hlim⟩ := exists_ratFinSeq_tendsto hv
  have hG_lim : Tendsto (fun m ↦ ∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x
      (ratFinSeq (d m)) lam‖ ^ 2) atTop
      (nhds (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2)) := by
    have hsqrt_G : Tendsto (fun m ↦ Real.sqrt (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x
        (ratFinSeq (d m)) lam‖ ^ 2)) atTop
        (nhds (Real.sqrt (∑' lam : Λ, ‖semiIrregularPreGramian g β Λ c x v lam‖ ^ 2))) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hlim.const_mul (β * B)).sqrt ε (by simpa using hε)
      refine ⟨M, fun m hm ↦ ?_⟩
      obtain ⟨hsum_diff, hle_diff⟩ := hupper (fun k ↦ v k - ratFinSeq (d m) k) (hdiff_sum hv (d m))
      have habs := abs_sqrt_tsum_norm_sq_sub_le
        (fun lam ↦ semiIrregularPreGramian g β Λ c x (ratFinSeq (d m)) lam)
        (fun lam ↦ semiIrregularPreGramian g β Λ c x v lam)
        (fun lam ↦ semiIrregularPreGramian g β Λ c x (fun k ↦ v k - ratFinSeq (d m) k) lam)
        (hx_rat (d m)).1 hsum_v hsum_diff fun lam ↦ by
          rw [semiIrregularPreGramian_def, semiIrregularPreGramian_def, semiIrregularPreGramian_def,
            ← ((hrow _ (summable_ratFinSeq_sq (d m)) lam).1).tsum_add
              ((hrow _ (hdiff_sum hv (d m)) lam).1)]
          exact tsum_congr fun _ ↦ by ring
      exact (Real.dist_eq _ _).trans_lt (habs.trans_lt ((Real.sqrt_le_sqrt hle_diff).trans_lt (by
        simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using hM m hm)))
    simpa only [Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)] using hsqrt_G.pow 2
  exact le_of_tendsto_of_tendsto ((hnorm_tendsto hv hlim).const_mul (β * A)) hG_lim
    (.of_forall fun m ↦ (hx_rat (d m)).2.1)

end Gabor
