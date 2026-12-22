module

public import PaperLib.InformationTheory.RateDistortion.Defs
public import Mathlib.Order.LiminfLimsup

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Operational Rate-Distortion Theory for Direct and Indirect Source Coding

Operational definitions and structural comparisons for finite-alphabet i.i.d. lossy source coding
in both the direct (noiseless) and indirect (remote/noisy) regimes, under general block distortion
sequences $\{d_n : X^n \times Y^n \to \mathbb{R}\}$ and both average-distortion and
excess-distortion criteria.

## Main declarations

- `InformationTheory.LossySourceCode`, `InformationTheory.LossySourceCode.reconstruct`,
  `InformationTheory.LossySourceCode.const`.
- `InformationTheory.iidProdLaw`, `InformationTheory.diagPMF`,
  `InformationTheory.separableBlockDistortion`.
- `InformationTheory.indirectAvgDistortion`, `InformationTheory.indirectExcessProb`,
  `InformationTheory.directAvgDistortion`, `InformationTheory.directExcessProb`,
  `InformationTheory.indirectAvgDistortion_le_add_mul_indirectExcessProb`,
  `InformationTheory.directAvgDistortion_eq_indirectAvgDistortion_diagPMF`,
  `InformationTheory.directExcessProb_eq_indirectExcessProb_diagPMF`.
- `InformationTheory.IsIndirectAvgAchievable`, `InformationTheory.IsIndirectExcessAchievable`,
  `InformationTheory.IsDirectAvgAchievable`, `InformationTheory.IsDirectExcessAchievable`,
  `InformationTheory.isIndirectAvgAchievable_of_isIndirectExcessAchievable`,
  `InformationTheory.isDirectAvgAchievable_of_isDirectExcessAchievable`.
- `InformationTheory.opIndirectRDF`, `InformationTheory.opIndirectExcessRDF`,
  `InformationTheory.opDirectRDF`, `InformationTheory.opDirectExcessRDF`,
  `InformationTheory.opIndirectRDF_le_opIndirectExcessRDF`,
  `InformationTheory.opIndirectRDF_le_opIndirectExcessRDF_of_limsup_lt_top`,
  `InformationTheory.opDirectRDF_le_opDirectExcessRDF`.

## References

* Photios A. Stavrou, Yanina Shkel, Marios Kountouris, *Indirect Rate Distortion Functions with
  $f$-Separable Distortion Criterion*, arXiv:2305.10549 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter Set

namespace InformationTheory

/-! ### Auxiliary `EReal` limsup bounds -/

section ERealLimsup

private lemma limsup_coe_le_iff {u : ℕ → ℝ} {r : ℝ} :
    Filter.limsup (fun n : ℕ ↦ (u n : EReal)) atTop ≤ (r : EReal) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u n ≤ r + ε := by
  constructor
  · intro h ε hε
    have hlt : (r : EReal) < ((r + ε : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
    have hev : ∀ᶠ n in atTop, (u n : EReal) < ((r + ε : ℝ) : EReal) :=
      eventually_lt_of_limsup_lt (h.trans_lt hlt)
    exact hev.mono fun n hn ↦ (EReal.coe_lt_coe_iff.mp hn).le
  · intro h
    rw [Filter.limsup_le_iff]
    intro y hy
    induction y using EReal.rec with
    | bot => exact False.elim ((EReal.bot_lt_coe r).not_gt hy)
    | top => exact Eventually.of_forall fun n ↦ EReal.coe_lt_top (u n)
    | coe b =>
      have hrb : r < b := EReal.coe_lt_coe_iff.mp hy
      have hε : 0 < (b - r) / 2 := by linarith
      refine (h ((b - r) / 2) hε).mono fun n hn ↦ ?_
      exact EReal.coe_lt_coe_iff.mpr (by linarith)

private lemma limsup_coe_le_of_eventually_le {u v : ℕ → ℝ}
    (huv : ∀ᶠ n in atTop, u n ≤ v n) :
    Filter.limsup (fun n : ℕ ↦ (u n : EReal)) atTop ≤
      Filter.limsup (fun n : ℕ ↦ (v n : EReal)) atTop :=
  Filter.limsup_le_limsup (huv.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h)

private lemma limsup_coe_le_zero_iff_tendsto {u : ℕ → ℝ}
    (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Filter.limsup (fun n : ℕ ↦ (u n : EReal)) atTop ≤ 0 ↔
      Tendsto u atTop (nhds 0) := by
  have hzero : (0 : EReal) = ((0 : ℝ) : EReal) := rfl
  rw [hzero, limsup_coe_le_iff]
  constructor
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h (ε / 2) (half_pos hε))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hu
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hle := hN₁ n ((le_max_left N₁ N₂).trans hn)
    have hnn := hN₂ n ((le_max_right N₁ N₂).trans hn)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    linarith
  · intro h ε hε
    rw [Metric.tendsto_atTop] at h
    obtain ⟨N, hN⟩ := h ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero] at hdist
    linarith [(le_abs_self (u n)).trans hdist.le]

end ERealLimsup

/-! ### Lossy source codes, product laws, and block distortion metrics -/

section LossyCodesAndDistortion

/-- Fixed-length `(n, M)` lossy source code from observation alphabet `Z` to reconstruction
alphabet `Y`, consisting of an encoder `encoder : (Fin n → Z) → Fin M` and a decoder
`decoder : Fin M → (Fin n → Y)`. -/
@[ext]
structure LossySourceCode (Z Y : Type*) (n M : ℕ) where
  /-- Block encoder mapping a length-`n` observation word to a message index `Fin M`. -/
  encoder : (Fin n → Z) → Fin M
  /-- Block decoder mapping a message index `Fin M` to a length-`n` reconstruction word. -/
  decoder : Fin M → (Fin n → Y)

/-- End-to-end reconstruction map `z ↦ C.decoder (C.encoder z)` of a lossy source code `C`. -/
def LossySourceCode.reconstruct {Z Y : Type*} {n M : ℕ}
    (C : LossySourceCode Z Y n M) (z : Fin n → Z) : Fin n → Y :=
  C.decoder (C.encoder z)

/-- Definitional unfolding of `LossySourceCode.reconstruct`. -/
lemma LossySourceCode.reconstruct_def {Z Y : Type*} {n M : ℕ}
    (C : LossySourceCode Z Y n M) (z : Fin n → Z) :
    C.reconstruct z = C.decoder (C.encoder z) := rfl

/-- Constant `(n, M)` lossy source code mapping every observation to message `0` and reconstructing
a fixed block `y : Fin n → Y`. -/
def LossySourceCode.const (Z Y : Type*) (n M : ℕ) (hM : 0 < M) (y : Fin n → Y) :
    LossySourceCode Z Y n M where
  encoder := fun _ ↦ ⟨0, hM⟩
  decoder := fun _ ↦ y

@[simp, grind =]
theorem LossySourceCode.reconstruct_const {Z Y : Type*} (n M : ℕ) (hM : 0 < M)
    (y : Fin n → Y) (z : Fin n → Z) :
    (LossySourceCode.const Z Y n M hM y).reconstruct z = y := rfl

/-- `n`-fold i.i.d. product distribution `p^⊗n` on length-`n` blocks `Fin n → X`. -/
def iidProdLaw {X : Type*} (n : ℕ) (p : PMF X) : PMF (Fin n → X) :=
  PMF.pi fun _ : Fin n ↦ p

/-- Definitional unfolding of `iidProdLaw`. -/
lemma iidProdLaw_def {X : Type*} (n : ℕ) (p : PMF X) :
    iidProdLaw n p = PMF.pi fun _ : Fin n ↦ p := rfl

@[simp, grind =]
theorem iidProdLaw_apply {X : Type*} (n : ℕ) (p : PMF X) (x : Fin n → X) :
    iidProdLaw n p x = ∏ i : Fin n, p (x i) :=
  PMF.pi_apply _ x

/-- Real-valued probability weight of a block `x` under `iidProdLaw n p`. -/
theorem toReal_iidProdLaw_apply {X : Type*} (n : ℕ) (p : PMF X) (x : Fin n → X) :
    (iidProdLaw n p x).toReal = ∏ i : Fin n, (p (x i)).toReal := by
  rw [iidProdLaw_apply, ENNReal.toReal_prod]

/-- Diagonal embedding `q.map (fun x ↦ (x, x))` lifting a single source `q : PMF X` to a
noiseless joint source on `X × X`. -/
def diagPMF {X : Type*} (q : PMF X) : PMF (X × X) :=
  q.map fun x ↦ (x, x)

/-- Definitional unfolding of `diagPMF`. -/
lemma diagPMF_def {X : Type*} (q : PMF X) :
    diagPMF q = q.map fun x ↦ (x, x) := rfl

/-- Pointwise evaluation of `diagPMF q` on `X × X`. -/
theorem diagPMF_apply {X : Type*} (q : PMF X) (z : X × X) :
    diagPMF q z = by classical exact if z.1 = z.2 then q z.1 else 0 := by
  classical
  rcases z with ⟨x₁, x₂⟩
  dsimp only
  rw [diagPMF_def, PMF.map_apply]
  split_ifs with h
  · subst h
    refine (tsum_eq_single x₁ fun a ha ↦ ?_).trans (by simp)
    have hne : (x₁, x₁) ≠ (a, a) := fun h' ↦ ha (congrArg Prod.fst h'.symm)
    simp only [hne, ↓reduceIte]
  · refine (tsum_eq_single x₁ fun a _ ↦ ?_).trans ?_
    · have hne : (x₁, x₂) ≠ (a, a) := fun h' ↦
        h (congrArg Prod.fst h' |>.trans (congrArg Prod.snd h').symm)
      simp only [hne, ↓reduceIte]
    · have hne : (x₁, x₂) ≠ (x₁, x₁) := fun h' ↦ h (congrArg Prod.snd h').symm
      simp only [hne, ↓reduceIte]

@[simp, grind =]
theorem diagPMF_apply_diag {X : Type*} (q : PMF X) (x : X) :
    diagPMF q (x, x) = q x := by
  rw [diagPMF_apply]
  simp

@[simp]
theorem diagPMF_apply_ne {X : Type*} (q : PMF X) {x₁ x₂ : X} (hne : x₁ ≠ x₂) :
    diagPMF q (x₁, x₂) = 0 := by
  rw [diagPMF_apply]
  simp [hne]

/-- Separable arithmetic-mean block distortion `n⁻¹ ∑ i, d (x i) (y i)` on blocks of length `n`. -/
def separableBlockDistortion {X Y : Type*} (n : ℕ) (d : X → Y → ℝ)
    (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  (∑ i : Fin n, d (x i) (y i)) / (n : ℝ)

/-- Definitional unfolding of `separableBlockDistortion`. -/
lemma separableBlockDistortion_def {X Y : Type*} (n : ℕ) (d : X → Y → ℝ)
    (x : Fin n → X) (y : Fin n → Y) :
    separableBlockDistortion n d x y = (∑ i : Fin n, d (x i) (y i)) / (n : ℝ) := rfl

@[simp]
theorem separableBlockDistortion_zero {X Y : Type*} (d : X → Y → ℝ)
    (x : Fin 0 → X) (y : Fin 0 → Y) :
    separableBlockDistortion 0 d x y = 0 := by
  simp [separableBlockDistortion_def]

/-- Pointwise nonnegativity of `separableBlockDistortion` when `0 ≤ d`. -/
theorem separableBlockDistortion_nonneg {X Y : Type*} (n : ℕ) {d : X → Y → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (x : Fin n → X) (y : Fin n → Y) :
    0 ≤ separableBlockDistortion n d x y :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ hd (x i) (y i)) (Nat.cast_nonneg n)

/-- Uniform upper bound `separableBlockDistortion n d x y ≤ Δ` for `1 ≤ n` when `d ≤ Δ`. -/
theorem separableBlockDistortion_le_const {X Y : Type*} {n : ℕ} (hn : 1 ≤ n)
    {d : X → Y → ℝ} {Δ : ℝ} (hd : ∀ x y, d x y ≤ Δ)
    (x : Fin n → X) (y : Fin n → Y) :
    separableBlockDistortion n d x y ≤ Δ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [separableBlockDistortion_def, div_le_iff₀ hn_pos]
  calc ∑ i : Fin n, d (x i) (y i)
      ≤ ∑ _i : Fin n, Δ := Finset.sum_le_sum fun i _ ↦ hd (x i) (y i)
    _ = Δ * (n : ℝ) := by simp [mul_comm]

section IndirectAndDirectExpectations

variable {X Z Y : Type*} [Fintype X] [Fintype Z] {n M : ℕ}

/-- Average block distortion $\mathbb{E}[d_n(X^n, g(f(Z^n)))]$ of an indirect lossy source code
`C` for an i.i.d. joint source `p : PMF (X × Z)`. -/
def indirectAvgDistortion (p : PMF (X × Z))
    (dBlock : (Fin n → X) → (Fin n → Y) → ℝ) (C : LossySourceCode Z Y n M) : ℝ :=
  ∑ w : Fin n → X × Z,
    (iidProdLaw n p w).toReal * dBlock (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2)

/-- Definitional unfolding of `indirectAvgDistortion`. -/
lemma indirectAvgDistortion_def (p : PMF (X × Z))
    (dBlock : (Fin n → X) → (Fin n → Y) → ℝ) (C : LossySourceCode Z Y n M) :
    indirectAvgDistortion p dBlock C =
      ∑ w : Fin n → X × Z,
        (iidProdLaw n p w).toReal *
          dBlock (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) := rfl

/-- Excess-distortion probability $\mathbb{P}[d_n(X^n, g(f(Z^n))) > D]$ of an indirect lossy
source code `C` for an i.i.d. joint source `p : PMF (X × Z)`. -/
def indirectExcessProb (p : PMF (X × Z))
    (dBlock : (Fin n → X) → (Fin n → Y) → ℝ) (D : ℝ) (C : LossySourceCode Z Y n M) : ℝ :=
  ∑ w : Fin n → X × Z,
    if D < dBlock (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) then
      (iidProdLaw n p w).toReal
    else 0

/-- Definitional unfolding of `indirectExcessProb`. -/
lemma indirectExcessProb_def (p : PMF (X × Z))
    (dBlock : (Fin n → X) → (Fin n → Y) → ℝ) (D : ℝ) (C : LossySourceCode Z Y n M) :
    indirectExcessProb p dBlock D C =
      ∑ w : Fin n → X × Z,
        if D < dBlock (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) then
          (iidProdLaw n p w).toReal
        else 0 := rfl

/-- Average block distortion $\mathbb{E}[d_n(Z^n, g(f(Z^n)))]$ of a direct (noiseless) lossy
source code `C` for an i.i.d. source `q : PMF Z`. -/
def directAvgDistortion (q : PMF Z)
    (dBlock : (Fin n → Z) → (Fin n → Y) → ℝ) (C : LossySourceCode Z Y n M) : ℝ :=
  ∑ z : Fin n → Z, (iidProdLaw n q z).toReal * dBlock z (C.reconstruct z)

/-- Definitional unfolding of `directAvgDistortion`. -/
lemma directAvgDistortion_def (q : PMF Z)
    (dBlock : (Fin n → Z) → (Fin n → Y) → ℝ) (C : LossySourceCode Z Y n M) :
    directAvgDistortion q dBlock C =
      ∑ z : Fin n → Z, (iidProdLaw n q z).toReal * dBlock z (C.reconstruct z) := rfl

/-- Excess-distortion probability $\mathbb{P}[d_n(Z^n, g(f(Z^n))) > D]$ of a direct (noiseless)
lossy source code `C` for an i.i.d. source `q : PMF Z`. -/
def directExcessProb (q : PMF Z)
    (dBlock : (Fin n → Z) → (Fin n → Y) → ℝ) (D : ℝ) (C : LossySourceCode Z Y n M) : ℝ :=
  ∑ z : Fin n → Z,
    if D < dBlock z (C.reconstruct z) then (iidProdLaw n q z).toReal else 0

/-- Definitional unfolding of `directExcessProb`. -/
lemma directExcessProb_def (q : PMF Z)
    (dBlock : (Fin n → Z) → (Fin n → Y) → ℝ) (D : ℝ) (C : LossySourceCode Z Y n M) :
    directExcessProb q dBlock D C =
      ∑ z : Fin n → Z,
        if D < dBlock z (C.reconstruct z) then (iidProdLaw n q z).toReal else 0 := rfl

theorem indirectExcessProb_nonneg (p : PMF (X × Z))
    (dBlock : (Fin n → X) → (Fin n → Y) → ℝ) (D : ℝ) (C : LossySourceCode Z Y n M) :
    0 ≤ indirectExcessProb p dBlock D C :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

theorem indirectExcessProb_le_one (p : PMF (X × Z))
    (dBlock : (Fin n → X) → (Fin n → Y) → ℝ) (D : ℝ) (C : LossySourceCode Z Y n M) :
    indirectExcessProb p dBlock D C ≤ 1 := by
  refine (Finset.sum_le_sum fun w _ ↦ ?_).trans_eq (iidProdLaw n p).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

theorem directExcessProb_nonneg (q : PMF Z)
    (dBlock : (Fin n → Z) → (Fin n → Y) → ℝ) (D : ℝ) (C : LossySourceCode Z Y n M) :
    0 ≤ directExcessProb q dBlock D C :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

theorem directExcessProb_le_one (q : PMF Z)
    (dBlock : (Fin n → Z) → (Fin n → Y) → ℝ) (D : ℝ) (C : LossySourceCode Z Y n M) :
    directExcessProb q dBlock D C ≤ 1 := by
  refine (Finset.sum_le_sum fun z _ ↦ ?_).trans_eq (iidProdLaw n q).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

theorem indirectAvgDistortion_nonneg (p : PMF (X × Z))
    {dBlock : (Fin n → X) → (Fin n → Y) → ℝ} (hd : ∀ x y, 0 ≤ dBlock x y)
    (C : LossySourceCode Z Y n M) :
    0 ≤ indirectAvgDistortion p dBlock C :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hd _ _)

theorem indirectAvgDistortion_le_const (p : PMF (X × Z))
    {dBlock : (Fin n → X) → (Fin n → Y) → ℝ} {Δ : ℝ} (hd : ∀ x y, dBlock x y ≤ Δ)
    (C : LossySourceCode Z Y n M) :
    indirectAvgDistortion p dBlock C ≤ Δ := by
  calc indirectAvgDistortion p dBlock C
      ≤ ∑ w : Fin n → X × Z, (iidProdLaw n p w).toReal * Δ :=
        Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (hd _ _) ENNReal.toReal_nonneg
    _ = Δ := by rw [← Finset.sum_mul, (iidProdLaw n p).sum_toReal_eq_one, one_mul]

theorem indirectAvgDistortion_mono (p : PMF (X × Z))
    {d₁ d₂ : (Fin n → X) → (Fin n → Y) → ℝ} (hd : ∀ x y, d₁ x y ≤ d₂ x y)
    (C : LossySourceCode Z Y n M) :
    indirectAvgDistortion p d₁ C ≤ indirectAvgDistortion p d₂ C :=
  Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left (hd _ _) ENNReal.toReal_nonneg

theorem indirectExcessProb_mono (p : PMF (X × Z))
    {d₁ d₂ : (Fin n → X) → (Fin n → Y) → ℝ} (hd : ∀ x y, d₁ x y ≤ d₂ x y)
    (D : ℝ) (C : LossySourceCode Z Y n M) :
    indirectExcessProb p d₁ D C ≤ indirectExcessProb p d₂ D C := by
  refine Finset.sum_le_sum fun w _ ↦ ?_
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact False.elim (h₂ (h₁.trans_le (hd _ _)))
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

theorem indirectExcessProb_anti_threshold (p : PMF (X × Z))
    (dBlock : (Fin n → X) → (Fin n → Y) → ℝ) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂)
    (C : LossySourceCode Z Y n M) :
    indirectExcessProb p dBlock D₂ C ≤ indirectExcessProb p dBlock D₁ C := by
  refine Finset.sum_le_sum fun w _ ↦ ?_
  split_ifs with h₂ h₁ h₁
  · exact le_rfl
  · exact False.elim (h₁ (hD.trans_lt h₂))
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Bounded-distortion excess-to-average inequality: if `dBlock x y ≤ Δ` pointwise, then
`indirectAvgDistortion p dBlock C ≤ T + max 0 (Δ - T) * indirectExcessProb p dBlock T C`. -/
theorem indirectAvgDistortion_le_add_mul_indirectExcessProb (p : PMF (X × Z))
    {dBlock : (Fin n → X) → (Fin n → Y) → ℝ} {Δ : ℝ} (hd : ∀ x y, dBlock x y ≤ Δ)
    (T : ℝ) (C : LossySourceCode Z Y n M) :
    indirectAvgDistortion p dBlock C ≤
      T + max 0 (Δ - T) * indirectExcessProb p dBlock T C := by
  have hpt : ∀ w : Fin n → X × Z,
      (iidProdLaw n p w).toReal * dBlock (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) ≤
        (iidProdLaw n p w).toReal * T +
          max 0 (Δ - T) *
            if T < dBlock (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) then
              (iidProdLaw n p w).toReal
            else 0 := fun w ↦ by
    have hp_nn : 0 ≤ (iidProdLaw n p w).toReal := ENNReal.toReal_nonneg
    split_ifs with hgt
    · have hle : dBlock (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) ≤
          T + max 0 (Δ - T) := by
        have hΔ := hd (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2)
        linarith [le_max_right 0 (Δ - T)]
      calc (iidProdLaw n p w).toReal *
            dBlock (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2)
          ≤ (iidProdLaw n p w).toReal * (T + max 0 (Δ - T)) :=
            mul_le_mul_of_nonneg_left hle hp_nn
        _ = (iidProdLaw n p w).toReal * T + max 0 (Δ - T) * (iidProdLaw n p w).toReal := by
            ring
    · rw [mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (not_lt.mp hgt) hp_nn
  calc indirectAvgDistortion p dBlock C
      ≤ ∑ w : Fin n → X × Z, ((iidProdLaw n p w).toReal * T +
          max 0 (Δ - T) *
            if T < dBlock (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) then
              (iidProdLaw n p w).toReal
            else 0) := Finset.sum_le_sum fun w _ ↦ hpt w
    _ = (∑ w : Fin n → X × Z, (iidProdLaw n p w).toReal) * T +
          max 0 (Δ - T) * indirectExcessProb p dBlock T C := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, indirectExcessProb_def]
    _ = T + max 0 (Δ - T) * indirectExcessProb p dBlock T C := by
        rw [(iidProdLaw n p).sum_toReal_eq_one, one_mul]

/-- Markov upper bound on excess probability: if `0 ≤ dBlock`, then
`T * indirectExcessProb p dBlock T C ≤ indirectAvgDistortion p dBlock C`. -/
theorem indirectExcessProb_mul_le_indirectAvgDistortion (p : PMF (X × Z))
    {dBlock : (Fin n → X) → (Fin n → Y) → ℝ} (hd : ∀ x y, 0 ≤ dBlock x y)
    (T : ℝ) (C : LossySourceCode Z Y n M) :
    T * indirectExcessProb p dBlock T C ≤ indirectAvgDistortion p dBlock C := by
  rw [indirectExcessProb_def, Finset.mul_sum, indirectAvgDistortion_def]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  split_ifs with hgt
  · rw [mul_comm T]
    exact mul_le_mul_of_nonneg_left hgt.le ENNReal.toReal_nonneg
  · rw [mul_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (hd _ _)

private lemma sum_iidProdLaw_diagPMF {A : Type*} [Fintype A] (k : ℕ) (q : PMF A)
    (F : (Fin k → A) → (Fin k → A) → ℝ) :
    (∑ w : Fin k → A × A, (iidProdLaw k (diagPMF q) w).toReal *
        F (fun i ↦ (w i).1) (fun i ↦ (w i).2)) =
      ∑ z : Fin k → A, (iidProdLaw k q z).toReal * F z z := by
  classical
  let f : (Fin k → A) → (Fin k → A × A) := fun z i ↦ (z i, z i)
  have hf_inj : Function.Injective f := fun z₁ z₂ h ↦ funext fun i ↦
    congrArg Prod.fst (congrFun h i)
  have hsub :
      (∑ w : Fin k → A × A, (iidProdLaw k (diagPMF q) w).toReal *
          F (fun i ↦ (w i).1) (fun i ↦ (w i).2)) =
        ∑ w ∈ Finset.univ.image f, (iidProdLaw k (diagPMF q) w).toReal *
          F (fun i ↦ (w i).1) (fun i ↦ (w i).2) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
    have hnot : ¬ ∀ i : Fin k, (w i).1 = (w i).2 := by
      intro hall
      apply hw
      rw [Finset.mem_image]
      refine ⟨fun i ↦ (w i).1, Finset.mem_univ _, funext fun i ↦ Prod.ext rfl (hall i)⟩
    rw [not_forall] at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have h0 : iidProdLaw k (diagPMF q) w = 0 := by
      rw [iidProdLaw_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (diagPMF_apply_ne q hi₀)
    simp [h0]
  rw [hsub, Finset.sum_image (fun z₁ _ z₂ _ h ↦ hf_inj h)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hlaw : iidProdLaw k (diagPMF q) (f z) = iidProdLaw k q z := by
    rw [iidProdLaw_apply, iidProdLaw_apply]
    exact Finset.prod_congr rfl fun i _ ↦ diagPMF_apply_diag q (z i)
  rw [hlaw]

/-- **Direct-to-indirect diagonal bridge (average distortion)**: direct average block distortion
for `q : PMF Z` equals indirect average block distortion for `diagPMF q : PMF (Z × Z)`. -/
theorem directAvgDistortion_eq_indirectAvgDistortion_diagPMF (q : PMF Z)
    (dBlock : (Fin n → Z) → (Fin n → Y) → ℝ) (C : LossySourceCode Z Y n M) :
    directAvgDistortion q dBlock C = indirectAvgDistortion (diagPMF q) dBlock C := by
  rw [directAvgDistortion_def, indirectAvgDistortion_def]
  exact (sum_iidProdLaw_diagPMF n q fun x z ↦ dBlock x (C.reconstruct z)).symm

/-- **Direct-to-indirect diagonal bridge (excess probability)**: direct excess-distortion
probability for `q : PMF Z` equals indirect excess-distortion probability for
`diagPMF q : PMF (Z × Z)`. -/
theorem directExcessProb_eq_indirectExcessProb_diagPMF (q : PMF Z)
    (dBlock : (Fin n → Z) → (Fin n → Y) → ℝ) (D : ℝ) (C : LossySourceCode Z Y n M) :
    directExcessProb q dBlock D C = indirectExcessProb (diagPMF q) dBlock D C := by
  rw [directExcessProb_def, indirectExcessProb_def]
  have hL : (∑ z : Fin n → Z,
      if D < dBlock z (C.reconstruct z) then (iidProdLaw n q z).toReal else 0) =
      ∑ z : Fin n → Z, (iidProdLaw n q z).toReal *
        if D < dBlock z (C.reconstruct z) then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp
  have hR : (∑ w : Fin n → Z × Z,
      if D < dBlock (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) then
        (iidProdLaw n (diagPMF q) w).toReal
      else 0) =
      ∑ w : Fin n → Z × Z, (iidProdLaw n (diagPMF q) w).toReal *
        if D < dBlock (fun i ↦ (w i).1) (C.reconstruct fun i ↦ (w i).2) then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp
  rw [hL, hR]
  exact (sum_iidProdLaw_diagPMF n q
    fun x z ↦ if D < dBlock x (C.reconstruct z) then (1 : ℝ) else 0).symm

end IndirectAndDirectExpectations

end LossyCodesAndDistortion

/-! ### Achievable rate-distortion pairs and operational rate-distortion functions -/

section AchievableTuplesAndRDFs

variable {X Z Y : Type*} [Fintype X] [Fintype Z]

/-- Operational achievability under an indirect average distortion constraint for the i.i.d.
joint source `p : PMF (X × Z)` and block distortion sequence `dSeq`. -/
def IsIndirectAvgAchievable (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (R D : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (Dseq : ℕ → ℝ) (C : ∀ n, LossySourceCode Z Y n (M n)),
    (∀ n, 1 ≤ n → 1 ≤ M n ∧ indirectAvgDistortion p (dSeq n) (C n) ≤ Dseq n) ∧
      Filter.limsup (fun n : ℕ ↦ ((Real.log (M n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop ≤
        (R : EReal) ∧
      Filter.limsup (fun n : ℕ ↦ (Dseq n : EReal)) atTop ≤ (D : EReal)

/-- Definitional unfolding of `IsIndirectAvgAchievable`. -/
lemma isIndirectAvgAchievable_def (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (R D : ℝ) :
    IsIndirectAvgAchievable p dSeq R D =
      (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (Dseq : ℕ → ℝ) (C : ∀ n, LossySourceCode Z Y n (M n)),
        (∀ n, 1 ≤ n → 1 ≤ M n ∧ indirectAvgDistortion p (dSeq n) (C n) ≤ Dseq n) ∧
          Filter.limsup (fun n : ℕ ↦ ((Real.log (M n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop ≤
            (R : EReal) ∧
          Filter.limsup (fun n : ℕ ↦ (Dseq n : EReal)) atTop ≤ (D : EReal)) := rfl

/-- Operational achievability under an indirect excess-distortion constraint: for every `γ > 0`,
there exists a sequence of codes `(M n, C n)` with `1 ≤ M n` for `n ≥ 1`, rate `limsup ≤ R`,
and excess probability `P[d_n > D + γ] → 0`. -/
def IsIndirectExcessAchievable (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (R D : ℝ) : Prop :=
  0 ≤ R ∧ ∀ γ : ℝ, 0 < γ →
    ∃ (M : ℕ → ℕ) (C : ∀ n, LossySourceCode Z Y n (M n)),
      (∀ n, 1 ≤ n → 1 ≤ M n) ∧
        Filter.limsup (fun n : ℕ ↦ ((Real.log (M n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop ≤
          (R : EReal) ∧
        Tendsto (fun n : ℕ ↦ indirectExcessProb p (dSeq n) (D + γ) (C n)) atTop (nhds 0)

/-- Definitional unfolding of `IsIndirectExcessAchievable`. -/
lemma isIndirectExcessAchievable_def (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (R D : ℝ) :
    IsIndirectExcessAchievable p dSeq R D =
      (0 ≤ R ∧ ∀ γ : ℝ, 0 < γ →
        ∃ (M : ℕ → ℕ) (C : ∀ n, LossySourceCode Z Y n (M n)),
          (∀ n, 1 ≤ n → 1 ≤ M n) ∧
            Filter.limsup (fun n : ℕ ↦ ((Real.log (M n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop ≤
              (R : EReal) ∧
            Tendsto (fun n : ℕ ↦ indirectExcessProb p (dSeq n) (D + γ) (C n)) atTop (nhds 0)) := rfl

/-- Operational achievability under a direct average distortion constraint for the i.i.d. source
`q : PMF Z` and block distortion sequence `dSeq`. -/
def IsDirectAvgAchievable (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (R D : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M : ℕ → ℕ) (Dseq : ℕ → ℝ) (C : ∀ n, LossySourceCode Z Y n (M n)),
    (∀ n, 1 ≤ n → 1 ≤ M n ∧ directAvgDistortion q (dSeq n) (C n) ≤ Dseq n) ∧
      Filter.limsup (fun n : ℕ ↦ ((Real.log (M n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop ≤
        (R : EReal) ∧
      Filter.limsup (fun n : ℕ ↦ (Dseq n : EReal)) atTop ≤ (D : EReal)

/-- Definitional unfolding of `IsDirectAvgAchievable`. -/
lemma isDirectAvgAchievable_def (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (R D : ℝ) :
    IsDirectAvgAchievable q dSeq R D =
      (0 ≤ R ∧ ∃ (M : ℕ → ℕ) (Dseq : ℕ → ℝ) (C : ∀ n, LossySourceCode Z Y n (M n)),
        (∀ n, 1 ≤ n → 1 ≤ M n ∧ directAvgDistortion q (dSeq n) (C n) ≤ Dseq n) ∧
          Filter.limsup (fun n : ℕ ↦ ((Real.log (M n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop ≤
            (R : EReal) ∧
          Filter.limsup (fun n : ℕ ↦ (Dseq n : EReal)) atTop ≤ (D : EReal)) := rfl

/-- Operational achievability under a direct excess-distortion constraint for `q : PMF Z` and
block distortion sequence `dSeq`. -/
def IsDirectExcessAchievable (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (R D : ℝ) : Prop :=
  0 ≤ R ∧ ∀ γ : ℝ, 0 < γ →
    ∃ (M : ℕ → ℕ) (C : ∀ n, LossySourceCode Z Y n (M n)),
      (∀ n, 1 ≤ n → 1 ≤ M n) ∧
        Filter.limsup (fun n : ℕ ↦ ((Real.log (M n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop ≤
          (R : EReal) ∧
        Tendsto (fun n : ℕ ↦ directExcessProb q (dSeq n) (D + γ) (C n)) atTop (nhds 0)

/-- Definitional unfolding of `IsDirectExcessAchievable`. -/
lemma isDirectExcessAchievable_def (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (R D : ℝ) :
    IsDirectExcessAchievable q dSeq R D =
      (0 ≤ R ∧ ∀ γ : ℝ, 0 < γ →
        ∃ (M : ℕ → ℕ) (C : ∀ n, LossySourceCode Z Y n (M n)),
          (∀ n, 1 ≤ n → 1 ≤ M n) ∧
            Filter.limsup (fun n : ℕ ↦ ((Real.log (M n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop ≤
              (R : EReal) ∧
            Tendsto (fun n : ℕ ↦ directExcessProb q (dSeq n) (D + γ) (C n)) atTop (nhds 0)) := rfl

/-- Diagonal equivalence between direct and `diagPMF` indirect average achievability. -/
theorem isDirectAvgAchievable_iff_indirect_diagPMF (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (R D : ℝ) :
    IsDirectAvgAchievable q dSeq R D ↔ IsIndirectAvgAchievable (diagPMF q) dSeq R D := by
  simp only [isDirectAvgAchievable_def, isIndirectAvgAchievable_def,
    directAvgDistortion_eq_indirectAvgDistortion_diagPMF]

/-- Diagonal equivalence between direct and `diagPMF` indirect excess achievability. -/
theorem isDirectExcessAchievable_iff_indirect_diagPMF (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (R D : ℝ) :
    IsDirectExcessAchievable q dSeq R D ↔ IsIndirectExcessAchievable (diagPMF q) dSeq R D := by
  simp only [isDirectExcessAchievable_def, isIndirectExcessAchievable_def,
    directExcessProb_eq_indirectExcessProb_diagPMF]

/-- Eliminates the auxiliary sequence `Dseq` in `IsIndirectAvgAchievable` and characterizes both
`limsup` bounds via `∀ ε > 0, ∀ᶠ n`. -/
theorem isIndirectAvgAchievable_iff_forall_pos {p : PMF (X × Z)}
    {dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ} {R D : ℝ} :
    IsIndirectAvgAchievable p dSeq R D ↔
      0 ≤ R ∧ ∃ (M : ℕ → ℕ) (C : ∀ n, LossySourceCode Z Y n (M n)),
        (∀ n, 1 ≤ n → 1 ≤ M n) ∧
          (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, Real.log (M n : ℝ) / (n : ℝ) ≤ R + δ) ∧
          (∀ γ : ℝ, 0 < γ → ∀ᶠ n in atTop,
            indirectAvgDistortion p (dSeq n) (C n) ≤ D + γ) := by
  constructor
  · rintro ⟨hR0, M, Dseq, C, hMC, hRlim, hDlim⟩
    refine ⟨hR0, M, C, fun n hn ↦ (hMC n hn).1, limsup_coe_le_iff.mp hRlim, fun γ hγ ↦ ?_⟩
    have hDlim' := limsup_coe_le_iff.mp hDlim γ hγ
    filter_upwards [eventually_ge_atTop 1, hDlim'] with n hn hDn
    exact (hMC n hn).2.trans hDn
  · rintro ⟨hR0, M, C, hM, hRfor, hDfor⟩
    refine ⟨hR0, M, fun n ↦ indirectAvgDistortion p (dSeq n) (C n), C,
      fun n hn ↦ ⟨hM n hn, le_rfl⟩, limsup_coe_le_iff.mpr hRfor, limsup_coe_le_iff.mpr hDfor⟩

/-- Explicit `(∀ δ > 0, ∀ᶠ n)` characterization of `IsIndirectExcessAchievable`. -/
theorem isIndirectExcessAchievable_iff_forall_pos {p : PMF (X × Z)}
    {dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ} {R D : ℝ} :
    IsIndirectExcessAchievable p dSeq R D ↔
      0 ≤ R ∧ ∀ γ : ℝ, 0 < γ →
        ∃ (M : ℕ → ℕ) (C : ∀ n, LossySourceCode Z Y n (M n)),
          (∀ n, 1 ≤ n → 1 ≤ M n) ∧
            (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, Real.log (M n : ℝ) / (n : ℝ) ≤ R + δ) ∧
            Tendsto (fun n : ℕ ↦ indirectExcessProb p (dSeq n) (D + γ) (C n)) atTop (nhds 0) := by
  simp only [isIndirectExcessAchievable_def, limsup_coe_le_iff]

/-- Equivalence between `Tendsto ... (nhds 0)` and the presence of an error-threshold sequence
`ε n ∈ [0, 1)` eventually dominating `indirectExcessProb` with `limsup ε = 0`. -/
theorem isIndirectExcessAchievable_iff_eventually_lt_one {p : PMF (X × Z)}
    {dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ} {R D : ℝ} :
    IsIndirectExcessAchievable p dSeq R D ↔
      0 ≤ R ∧ ∀ γ : ℝ, 0 < γ →
        ∃ (M : ℕ → ℕ) (ε : ℕ → ℝ) (C : ∀ n, LossySourceCode Z Y n (M n)),
          (∀ n, 1 ≤ n → 1 ≤ M n) ∧
            (∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n < 1 ∧
              indirectExcessProb p (dSeq n) (D + γ) (C n) ≤ ε n) ∧
            Filter.limsup (fun n : ℕ ↦ ((Real.log (M n : ℝ) / (n : ℝ) : ℝ) : EReal)) atTop ≤
              (R : EReal) ∧
            Filter.limsup (fun n : ℕ ↦ (ε n : EReal)) atTop = 0 := by
  constructor
  · rintro ⟨hR0, h⟩
    refine ⟨hR0, fun γ hγ ↦ ?_⟩
    obtain ⟨M, C, hM, hR, hprob⟩ := h γ hγ
    let ε : ℕ → ℝ := fun n ↦ indirectExcessProb p (dSeq n) (D + γ) (C n)
    refine ⟨M, ε, C, hM, ?_, hR, le_antisymm ?_ ?_⟩
    · have hlt : ∀ᶠ n in atTop, ε n < 1 := hprob.eventually (Iio_mem_nhds one_pos)
      filter_upwards [hlt] with n hn
      exact ⟨indirectExcessProb_nonneg p (dSeq n) (D + γ) (C n), hn, le_rfl⟩
    · exact (limsup_coe_le_zero_iff_tendsto
        (Eventually.of_forall fun n ↦ indirectExcessProb_nonneg p (dSeq n) (D + γ) (C n))).mpr hprob
    · exact le_limsup_of_frequently_le
        (Frequently.of_forall fun n ↦
          EReal.coe_nonneg.mpr (indirectExcessProb_nonneg p (dSeq n) (D + γ) (C n)))
  · rintro ⟨hR0, h⟩
    refine ⟨hR0, fun γ hγ ↦ ?_⟩
    obtain ⟨M, ε, C, hM, hε, hR, hlim⟩ := h γ hγ
    refine ⟨M, C, hM, hR, ?_⟩
    rw [← limsup_coe_le_zero_iff_tendsto
      (Eventually.of_forall fun n ↦ indirectExcessProb_nonneg p (dSeq n) (D + γ) (C n))]
    refine (limsup_coe_le_of_eventually_le (hε.mono fun _ hn ↦ hn.2.2)).trans hlim.le

theorem IsIndirectAvgAchievable.mono_rate {p : PMF (X × Z)}
    {dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ} {R₁ R₂ D : ℝ}
    (h : IsIndirectAvgAchievable p dSeq R₁ D) (hR : R₁ ≤ R₂) :
    IsIndirectAvgAchievable p dSeq R₂ D := by
  obtain ⟨hR0, M, Dseq, C, hMC, hRlim, hDlim⟩ := h
  exact ⟨hR0.trans hR, M, Dseq, C, hMC, hRlim.trans (EReal.coe_le_coe_iff.mpr hR), hDlim⟩

theorem IsIndirectAvgAchievable.mono_dist {p : PMF (X × Z)}
    {dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ} {R D₁ D₂ : ℝ}
    (h : IsIndirectAvgAchievable p dSeq R D₁) (hD : D₁ ≤ D₂) :
    IsIndirectAvgAchievable p dSeq R D₂ := by
  obtain ⟨hR0, M, Dseq, C, hMC, hRlim, hDlim⟩ := h
  exact ⟨hR0, M, Dseq, C, hMC, hRlim, hDlim.trans (EReal.coe_le_coe_iff.mpr hD)⟩

theorem IsIndirectAvgAchievable.mono_distSeq {p : PMF (X × Z)}
    {d₁ d₂ : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ}
    (hd : ∀ n x y, d₁ n x y ≤ d₂ n x y) {R D : ℝ}
    (h : IsIndirectAvgAchievable p d₂ R D) :
    IsIndirectAvgAchievable p d₁ R D := by
  obtain ⟨hR0, M, Dseq, C, hMC, hRlim, hDlim⟩ := h
  exact ⟨hR0, M, Dseq, C,
    fun n hn ↦ ⟨(hMC n hn).1, (indirectAvgDistortion_mono p (hd n) (C n)).trans (hMC n hn).2⟩,
    hRlim, hDlim⟩

theorem IsIndirectExcessAchievable.mono_rate {p : PMF (X × Z)}
    {dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ} {R₁ R₂ D : ℝ}
    (h : IsIndirectExcessAchievable p dSeq R₁ D) (hR : R₁ ≤ R₂) :
    IsIndirectExcessAchievable p dSeq R₂ D := by
  obtain ⟨hR0, hex⟩ := h
  refine ⟨hR0.trans hR, fun γ hγ ↦ ?_⟩
  obtain ⟨M, C, hM, hRlim, hprob⟩ := hex γ hγ
  exact ⟨M, C, hM, hRlim.trans (EReal.coe_le_coe_iff.mpr hR), hprob⟩

theorem IsIndirectExcessAchievable.mono_dist {p : PMF (X × Z)}
    {dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ} {R D₁ D₂ : ℝ}
    (h : IsIndirectExcessAchievable p dSeq R D₁) (hD : D₁ ≤ D₂) :
    IsIndirectExcessAchievable p dSeq R D₂ := by
  obtain ⟨hR0, hex⟩ := h
  refine ⟨hR0, fun γ hγ ↦ ?_⟩
  obtain ⟨M, C, hM, hRlim, hprob⟩ := hex γ hγ
  refine ⟨M, C, hM, hRlim, squeeze_zero' ?_ ?_ hprob⟩
  · exact Eventually.of_forall fun n ↦ indirectExcessProb_nonneg p (dSeq n) (D₂ + γ) (C n)
  · exact Eventually.of_forall fun n ↦
      indirectExcessProb_anti_threshold p (dSeq n) (by linarith) (C n)

theorem IsIndirectExcessAchievable.mono_distSeq {p : PMF (X × Z)}
    {d₁ d₂ : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ}
    (hd : ∀ n x y, d₁ n x y ≤ d₂ n x y) {R D : ℝ}
    (h : IsIndirectExcessAchievable p d₂ R D) :
    IsIndirectExcessAchievable p d₁ R D := by
  obtain ⟨hR0, hex⟩ := h
  refine ⟨hR0, fun γ hγ ↦ ?_⟩
  obtain ⟨M, C, hM, hRlim, hprob⟩ := hex γ hγ
  refine ⟨M, C, hM, hRlim, squeeze_zero' ?_ ?_ hprob⟩
  · exact Eventually.of_forall fun n ↦ indirectExcessProb_nonneg p (d₁ n) (D + γ) (C n)
  · exact Eventually.of_forall fun n ↦ indirectExcessProb_mono p (hd n) (D + γ) (C n)

/-- **Excess-to-average achievability under eventual uniform upper boundedness**: if block
distortions `dSeq n` are eventually uniformly bounded above by `Δ`, then every excess-distortion
achievable pair `(R, D)` is also average-distortion achievable by a diagonal code sequence. -/
theorem isIndirectAvgAchievable_of_isIndirectExcessAchievable (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) {Δ : ℝ}
    (hΔ : ∀ᶠ n in atTop, ∀ x y, dSeq n x y ≤ Δ) {R D : ℝ}
    (h : IsIndirectExcessAchievable p dSeq R D) :
    IsIndirectAvgAchievable p dSeq R D := by
  obtain ⟨hR0, hex⟩ := isIndirectExcessAchievable_iff_forall_pos.mp h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hΔ
  have hchoice : ∀ k : ℕ, ∃ (M : ℕ → ℕ) (C : ∀ n, LossySourceCode Z Y n (M n)),
      (∀ n, 1 ≤ n → 1 ≤ M n) ∧
        (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, Real.log (M n : ℝ) / (n : ℝ) ≤ R + δ) ∧
        Tendsto (fun n : ℕ ↦ indirectExcessProb p (dSeq n) (D + 1 / ((k : ℝ) + 1)) (C n))
          atTop (nhds 0) :=
    fun k ↦ hex (1 / ((k : ℝ) + 1)) (by positivity)
  choose M C hM_pos hM_rate hC_prob using hchoice
  have hN_exists : ∀ k : ℕ, ∃ N : ℕ, max 1 N₀ ≤ N ∧ ∀ n, N ≤ n →
      Real.log (M k n : ℝ) / (n : ℝ) ≤ R + 1 / ((k : ℝ) + 1) ∧
      indirectExcessProb p (dSeq n) (D + 1 / ((k : ℝ) + 1)) (C k n) ≤
        1 / ((k : ℝ) + 1) := fun k ↦ by
    have hr := eventually_atTop.mp (hM_rate k (1 / ((k : ℝ) + 1)) (by positivity))
    have hp := (Metric.tendsto_atTop.mp (hC_prob k)) (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨N₁, hN₁⟩ := hr
    obtain ⟨N₂, hN₂⟩ := hp
    refine ⟨max (max 1 N₀) (max N₁ N₂), le_max_left _ _, fun n hn ↦ ?_⟩
    have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_right _ _).trans hn)
    have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_right _ _).trans hn)
    have hprob_nn : 0 ≤ indirectExcessProb p (dSeq n) (D + 1 / ((k : ℝ) + 1)) (C k n) :=
      indirectExcessProb_nonneg _ _ _ _
    have hdist := hN₂ n hn₂
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hprob_nn] at hdist
    exact ⟨hN₁ n hn₁, hdist.le⟩
  choose Nraw hNraw_ge hNraw using hN_exists
  let stepN : ℕ → ℕ :=
    Nat.rec (motive := fun _ ↦ ℕ) (Nraw 0) fun k prev ↦ max (prev + 1) (Nraw (k + 1))
  have hstep_mono : StrictMono stepN := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (stepN k)) (le_max_left _ _)
  have hNraw_le_step : ∀ k : ℕ, Nraw k ≤ stepN k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let g : ℕ → ℕ → ℕ := fun n k ↦ @ite ℕ (stepN k ≤ n) (Nat.decLe (stepN k) n) k 0
  let idx : ℕ → ℕ := fun n ↦ (Finset.range (n + 1)).sup (g n)
  have hstep_idx_le : ∀ n : ℕ, stepN 0 ≤ n → stepN (idx n) ≤ n := by
    intro n hn0
    have haux : ∀ s : Finset ℕ, stepN (s.sup (g n)) ≤ n := fun s ↦ by
      induction s using Finset.induction with
      | empty => simpa using hn0
      | insert k s hk ih =>
        rw [Finset.sup_insert, hstep_mono.monotone.map_sup]
        refine sup_le ?_ ih
        dsimp [g]
        split_ifs with hk_le
        · exact hk_le
        · exact hn0
    exact haux (Finset.range (n + 1))
  have hle_idx : ∀ K n : ℕ, stepN K ≤ n → K ≤ idx n := fun K n hKn ↦ by
    have hK_le : K ≤ n := (hstep_mono.id_le K).trans hKn
    have hmem : K ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hK_le)
    have hle : g n K ≤ idx n := Finset.le_sup hmem
    dsimp [g] at hle
    split_ifs at hle
    exact hle
  refine isIndirectAvgAchievable_iff_forall_pos.mpr
    ⟨hR0, fun n ↦ M (idx n) n, fun n ↦ C (idx n) n, fun n hn ↦ hM_pos (idx n) n hn, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
    refine eventually_atTop.mpr ⟨stepN K, fun n hn ↦ ?_⟩
    have hn0 : stepN 0 ≤ n := (hstep_mono.monotone (Nat.zero_le K)).trans hn
    have hk_ge : K ≤ idx n := hle_idx K n hn
    have hN_le : Nraw (idx n) ≤ n := (hNraw_le_step (idx n)).trans (hstep_idx_le n hn0)
    have hrate := (hNraw (idx n) n hN_le).1
    have hinv : (1 : ℝ) / ((idx n : ℝ) + 1) ≤ (1 : ℝ) / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk_ge)
    linarith
  · intro γ hγ
    let c : ℝ := 1 + max 0 (Δ - D)
    have hc_pos : 0 < c := by dsimp [c]; linarith [le_max_left (0 : ℝ) (Δ - D)]
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos hγ hc_pos)
    refine eventually_atTop.mpr ⟨stepN K, fun n hn ↦ ?_⟩
    have hn0 : stepN 0 ≤ n := (hstep_mono.monotone (Nat.zero_le K)).trans hn
    have hk_ge : K ≤ idx n := hle_idx K n hn
    have hN_le : Nraw (idx n) ≤ n := (hNraw_le_step (idx n)).trans (hstep_idx_le n hn0)
    have hn_N0 : N₀ ≤ n := (le_max_right 1 N₀).trans ((hNraw_ge (idx n)).trans hN_le)
    have hprob := (hNraw (idx n) n hN_le).2
    have hdist_le := indirectAvgDistortion_le_add_mul_indirectExcessProb p (hN₀ n hn_N0)
      (D + 1 / ((idx n : ℝ) + 1)) (C (idx n) n)
    have hinv : (1 : ℝ) / ((idx n : ℝ) + 1) ≤ (1 : ℝ) / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk_ge)
    have hmax_le : max 0 (Δ - (D + 1 / ((idx n : ℝ) + 1))) ≤ max 0 (Δ - D) :=
      max_le_max le_rfl (by linarith [(by positivity : (0 : ℝ) ≤ 1 / ((idx n : ℝ) + 1))])
    have hmul_le : max 0 (Δ - (D + 1 / ((idx n : ℝ) + 1))) *
        indirectExcessProb p (dSeq n) (D + 1 / ((idx n : ℝ) + 1)) (C (idx n) n) ≤
        max 0 (Δ - D) * (1 / ((K : ℝ) + 1)) :=
      mul_le_mul hmax_le (hprob.trans hinv) (indirectExcessProb_nonneg _ _ _ _)
        (le_max_left 0 (Δ - D))
    have hcK : c * (1 / ((K : ℝ) + 1)) < γ := by
      have h1 : (1 : ℝ) / ((K : ℝ) + 1) < γ / c := by
        simpa [Nat.cast_add, Nat.cast_one] using hK
      exact (lt_div_iff₀' hc_pos).mp h1
    calc indirectAvgDistortion p (dSeq n) (C (idx n) n)
        ≤ D + 1 / ((idx n : ℝ) + 1) +
            max 0 (Δ - (D + 1 / ((idx n : ℝ) + 1))) *
              indirectExcessProb p (dSeq n) (D + 1 / ((idx n : ℝ) + 1)) (C (idx n) n) := hdist_le
      _ ≤ D + 1 / ((K : ℝ) + 1) + max 0 (Δ - D) * (1 / ((K : ℝ) + 1)) := by linarith
      _ = D + c * (1 / ((K : ℝ) + 1)) := by dsimp [c]; ring
      _ ≤ D + γ := by linarith

/-- Direct specialization of `isIndirectAvgAchievable_of_isIndirectExcessAchievable`: under
eventual uniform upper boundedness, every direct excess-distortion achievable pair `(R, D)` is
direct average-distortion achievable. -/
theorem isDirectAvgAchievable_of_isDirectExcessAchievable (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) {Δ : ℝ}
    (hΔ : ∀ᶠ n in atTop, ∀ x y, dSeq n x y ≤ Δ) {R D : ℝ}
    (h : IsDirectExcessAchievable q dSeq R D) :
    IsDirectAvgAchievable q dSeq R D :=
  (isDirectAvgAchievable_iff_indirect_diagPMF q dSeq R D).mpr
    (isIndirectAvgAchievable_of_isIndirectExcessAchievable (diagPMF q) dSeq hΔ
      ((isDirectExcessAchievable_iff_indirect_diagPMF q dSeq R D).mp h))

/-- Operational indirect rate-distortion function (in nats, `EReal`-valued, taking `⊤` when no
finite rate is achievable) under average distortion. -/
def opIndirectRDF (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (D : ℝ) : EReal :=
  sInf ((fun R : ℝ ↦ (R : EReal)) '' {R : ℝ | IsIndirectAvgAchievable p dSeq R D})

/-- Definitional unfolding of `opIndirectRDF`. -/
lemma opIndirectRDF_def (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (D : ℝ) :
    opIndirectRDF p dSeq D =
      sInf ((fun R : ℝ ↦ (R : EReal)) '' {R : ℝ | IsIndirectAvgAchievable p dSeq R D}) := rfl

/-- Operational indirect excess-distortion rate-distortion function (in nats, `EReal`-valued). -/
def opIndirectExcessRDF (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (D : ℝ) : EReal :=
  sInf ((fun R : ℝ ↦ (R : EReal)) '' {R : ℝ | IsIndirectExcessAchievable p dSeq R D})

/-- Definitional unfolding of `opIndirectExcessRDF`. -/
lemma opIndirectExcessRDF_def (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (D : ℝ) :
    opIndirectExcessRDF p dSeq D =
      sInf ((fun R : ℝ ↦ (R : EReal)) '' {R : ℝ | IsIndirectExcessAchievable p dSeq R D}) := rfl

/-- Operational direct rate-distortion function (in nats, `EReal`-valued) under average
distortion. -/
def opDirectRDF (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (D : ℝ) : EReal :=
  sInf ((fun R : ℝ ↦ (R : EReal)) '' {R : ℝ | IsDirectAvgAchievable q dSeq R D})

/-- Definitional unfolding of `opDirectRDF`. -/
lemma opDirectRDF_def (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (D : ℝ) :
    opDirectRDF q dSeq D =
      sInf ((fun R : ℝ ↦ (R : EReal)) '' {R : ℝ | IsDirectAvgAchievable q dSeq R D}) := rfl

/-- Operational direct excess-distortion rate-distortion function (in nats, `EReal`-valued). -/
def opDirectExcessRDF (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (D : ℝ) : EReal :=
  sInf ((fun R : ℝ ↦ (R : EReal)) '' {R : ℝ | IsDirectExcessAchievable q dSeq R D})

/-- Definitional unfolding of `opDirectExcessRDF`. -/
lemma opDirectExcessRDF_def (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (D : ℝ) :
    opDirectExcessRDF q dSeq D =
      sInf ((fun R : ℝ ↦ (R : EReal)) '' {R : ℝ | IsDirectExcessAchievable q dSeq R D}) := rfl

theorem opIndirectRDF_nonneg (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (D : ℝ) :
    0 ≤ opIndirectRDF p dSeq D := by
  refine le_sInf ?_
  rintro _ ⟨R, hR, rfl⟩
  exact EReal.coe_nonneg.mpr hR.1

theorem opIndirectExcessRDF_nonneg (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) (D : ℝ) :
    0 ≤ opIndirectExcessRDF p dSeq D := by
  refine le_sInf ?_
  rintro _ ⟨R, hR, rfl⟩
  exact EReal.coe_nonneg.mpr hR.1

theorem opDirectRDF_nonneg (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (D : ℝ) :
    0 ≤ opDirectRDF q dSeq D := by
  refine le_sInf ?_
  rintro _ ⟨R, hR, rfl⟩
  exact EReal.coe_nonneg.mpr hR.1

theorem opDirectExcessRDF_nonneg (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (D : ℝ) :
    0 ≤ opDirectExcessRDF q dSeq D := by
  refine le_sInf ?_
  rintro _ ⟨R, hR, rfl⟩
  exact EReal.coe_nonneg.mpr hR.1

theorem opIndirectRDF_le_coe {p : PMF (X × Z)}
    {dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ} {R D : ℝ}
    (h : IsIndirectAvgAchievable p dSeq R D) :
    opIndirectRDF p dSeq D ≤ (R : EReal) :=
  sInf_le ⟨R, h, rfl⟩

theorem opIndirectExcessRDF_le_coe {p : PMF (X × Z)}
    {dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ} {R D : ℝ}
    (h : IsIndirectExcessAchievable p dSeq R D) :
    opIndirectExcessRDF p dSeq D ≤ (R : EReal) :=
  sInf_le ⟨R, h, rfl⟩

theorem opDirectRDF_le_coe {q : PMF Z}
    {dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ} {R D : ℝ}
    (h : IsDirectAvgAchievable q dSeq R D) :
    opDirectRDF q dSeq D ≤ (R : EReal) :=
  sInf_le ⟨R, h, rfl⟩

theorem opDirectExcessRDF_le_coe {q : PMF Z}
    {dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ} {R D : ℝ}
    (h : IsDirectExcessAchievable q dSeq R D) :
    opDirectExcessRDF q dSeq D ≤ (R : EReal) :=
  sInf_le ⟨R, h, rfl⟩

theorem opIndirectRDF_anti (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    opIndirectRDF p dSeq D₂ ≤ opIndirectRDF p dSeq D₁ :=
  sInf_le_sInf (Set.image_mono fun _ hR ↦ hR.mono_dist hD)

theorem opIndirectExcessRDF_anti (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    opIndirectExcessRDF p dSeq D₂ ≤ opIndirectExcessRDF p dSeq D₁ :=
  sInf_le_sInf (Set.image_mono fun _ hR ↦ hR.mono_dist hD)

theorem opIndirectRDF_mono_distSeq (p : PMF (X × Z))
    {d₁ d₂ : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ}
    (hd : ∀ n x y, d₁ n x y ≤ d₂ n x y) (D : ℝ) :
    opIndirectRDF p d₁ D ≤ opIndirectRDF p d₂ D :=
  sInf_le_sInf (Set.image_mono fun _ hR ↦ hR.mono_distSeq hd)

theorem opIndirectExcessRDF_mono_distSeq (p : PMF (X × Z))
    {d₁ d₂ : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ}
    (hd : ∀ n x y, d₁ n x y ≤ d₂ n x y) (D : ℝ) :
    opIndirectExcessRDF p d₁ D ≤ opIndirectExcessRDF p d₂ D :=
  sInf_le_sInf (Set.image_mono fun _ hR ↦ hR.mono_distSeq hd)

/-- Direct operational average RDF equals indirect operational average RDF for `diagPMF q`. -/
theorem opDirectRDF_eq_opIndirectRDF_diagPMF (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (D : ℝ) :
    opDirectRDF q dSeq D = opIndirectRDF (diagPMF q) dSeq D := by
  simp only [opDirectRDF_def, opIndirectRDF_def, isDirectAvgAchievable_iff_indirect_diagPMF]

/-- Direct operational excess RDF equals indirect operational excess RDF for `diagPMF q`. -/
theorem opDirectExcessRDF_eq_opIndirectExcessRDF_diagPMF (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) (D : ℝ) :
    opDirectExcessRDF q dSeq D = opIndirectExcessRDF (diagPMF q) dSeq D := by
  simp only [opDirectExcessRDF_def, opIndirectExcessRDF_def,
    isDirectExcessAchievable_iff_indirect_diagPMF]

theorem opDirectRDF_anti (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    opDirectRDF q dSeq D₂ ≤ opDirectRDF q dSeq D₁ := by
  rw [opDirectRDF_eq_opIndirectRDF_diagPMF, opDirectRDF_eq_opIndirectRDF_diagPMF]
  exact opIndirectRDF_anti (diagPMF q) dSeq hD

theorem opDirectExcessRDF_anti (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂) :
    opDirectExcessRDF q dSeq D₂ ≤ opDirectExcessRDF q dSeq D₁ := by
  rw [opDirectExcessRDF_eq_opIndirectExcessRDF_diagPMF,
    opDirectExcessRDF_eq_opIndirectExcessRDF_diagPMF]
  exact opIndirectExcessRDF_anti (diagPMF q) dSeq hD

/-- When block distortions are eventually uniformly bounded above, the operational average
indirect RDF never exceeds the operational excess-distortion indirect RDF. -/
theorem opIndirectRDF_le_opIndirectExcessRDF (p : PMF (X × Z))
    (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ) {Δ : ℝ}
    (hΔ : ∀ᶠ n in atTop, ∀ x y, dSeq n x y ≤ Δ) (D : ℝ) :
    opIndirectRDF p dSeq D ≤ opIndirectExcessRDF p dSeq D :=
  sInf_le_sInf (Set.image_mono fun _ hR ↦
    isIndirectAvgAchievable_of_isIndirectExcessAchievable p dSeq hΔ hR)

/-- `limsup`-form operational excess-to-average inequality: if
`limsup_{n → ∞} sup_{x, y} d_n(x, y) < ⊤` in `EReal`, then
`opIndirectRDF p dSeq D ≤ opIndirectExcessRDF p dSeq D`. -/
theorem opIndirectRDF_le_opIndirectExcessRDF_of_limsup_lt_top
    (p : PMF (X × Z)) (dSeq : ∀ n, (Fin n → X) → (Fin n → Y) → ℝ)
    (hlim : Filter.limsup (fun n : ℕ ↦
      ⨆ z : (Fin n → X) × (Fin n → Y), (dSeq n z.1 z.2 : EReal)) atTop < ⊤)
    (D : ℝ) :
    opIndirectRDF p dSeq D ≤ opIndirectExcessRDF p dSeq D := by
  let L : EReal := Filter.limsup (fun n : ℕ ↦
    ⨆ z : (Fin n → X) × (Fin n → Y), (dSeq n z.1 z.2 : EReal)) atTop
  have hΔ : ∃ Δ : ℝ, ∀ᶠ n in atTop, ∀ x y, dSeq n x y ≤ Δ := by
    have hex : ∃ Δ : ℝ, L < (Δ : EReal) := by
      cases hL : L using EReal.rec with
      | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
      | coe c => exact ⟨c + 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      | top => exact False.elim ((lt_irrefl (⊤ : EReal)) (hL ▸ hlim))
    obtain ⟨Δ, hLΔ⟩ := hex
    refine ⟨Δ, (eventually_lt_of_limsup_lt hLΔ).mono fun n hn x y ↦ ?_⟩
    have hsup : (dSeq n x y : EReal) ≤
        ⨆ z : (Fin n → X) × (Fin n → Y), (dSeq n z.1 z.2 : EReal) :=
      le_iSup (fun z : (Fin n → X) × (Fin n → Y) ↦ (dSeq n z.1 z.2 : EReal)) (x, y)
    exact EReal.coe_le_coe_iff.mp (hsup.trans hn.le)
  obtain ⟨Δ, hΔ_ev⟩ := hΔ
  exact opIndirectRDF_le_opIndirectExcessRDF p dSeq hΔ_ev D

/-- Direct specialization of `opIndirectRDF_le_opIndirectExcessRDF`: under eventual uniform upper
boundedness, `opDirectRDF q dSeq D ≤ opDirectExcessRDF q dSeq D`. -/
theorem opDirectRDF_le_opDirectExcessRDF (q : PMF Z)
    (dSeq : ∀ n, (Fin n → Z) → (Fin n → Y) → ℝ) {Δ : ℝ}
    (hΔ : ∀ᶠ n in atTop, ∀ x y, dSeq n x y ≤ Δ) (D : ℝ) :
    opDirectRDF q dSeq D ≤ opDirectExcessRDF q dSeq D := by
  rw [opDirectRDF_eq_opIndirectRDF_diagPMF, opDirectExcessRDF_eq_opIndirectExcessRDF_diagPMF]
  exact opIndirectRDF_le_opIndirectExcessRDF (diagPMF q) dSeq hΔ D

end AchievableTuplesAndRDFs

end InformationTheory

end
