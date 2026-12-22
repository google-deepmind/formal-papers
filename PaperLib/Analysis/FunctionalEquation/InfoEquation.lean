/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FunctionalEquation.ConeHom

import PaperLib.Analysis.FunctionalEquation.JessenKarpfThorup

/-!
# Fundamental Equation of Information of Multiplicative Type

This module proves the general algebraic classification of solutions `(μ, h)` to the
**Fundamental Equation of Information of Multiplicative Type (FEIM)**
$$h(x) + \mu(1 - x)\, h\!\left(\frac{y}{1 - x}\right)
  = h(y) + \mu(1 - y)\, h\!\left(\frac{x}{1 - y}\right)$$
for `(x, y) ∈ Real.feimPairs ι`, where `x, y, x + y ∈ Real.unitOpenBox ι` and `μ` is
multiplicative on `Real.unitOpenBox ι`, without any regularity hypotheses (continuity,
measurability, or integrability).

Following Jessen–Karpf–Thorup (1969), Aczél–Daróczy (1975), and Ebanks–Sahoo–Sander (1998),
for finite `ι` we extend `μ` multiplicatively to `Real.openPosOrthant ι` via
`Real.extendMultiplicative`, lift `h` to `f₁ u v = μtilde (u + v) * h (u / (u + v))`, split the
skew-symmetric part into a coboundary to obtain a symmetric 2-cocycle `G` on
`Real.openPosOrthant ι`, and solve the resulting cocycle scaling equation across the four mutually
exclusive regimes of `μ`:
1. `μ ≡ 0` on `Real.unitOpenBox ι`: `h` is constant on `Real.unitOpenBox ι`;
2. `μ` is a nonzero projection (`Real.IsProjectionOn (Real.unitOpenBox ι) μ`):
   `h x = μ (1 - x) * l (1 - x) + μ x * (l x + c)` for a logarithmic map `l` on
   `Real.openPosOrthant ι` and `c : ℝ` (`c = 0` when `h` is symmetric under `x ↦ 1 - x`);
3. `μ ≡ 1` on `Real.unitOpenBox ι`: `h x = l (1 - x) + c` for a logarithmic map `l` on
   `Real.openPosOrthant ι` and `c : ℝ` (`h` is constant when `h` is symmetric);
4. otherwise (`μ` multiplicative, neither `0`, `1`, nor a projection):
   `h x = b * μ (1 - x) + c * μ x - b` for `b, c : ℝ` (`b = c` when `h` is symmetric).

## Main declarations

- `Real.feimPairs`, `Real.feimPairs_def`, `Real.mem_feimPairs_iff`, `Real.feimPairs_symm`,
  `Real.div_one_sub_mem_unitOpenBox_of_mem_feimPairs`:
  admissible pairs `(x, y)` on `Real.unitOpenBox ι` and closure under `y / (1 - x)`.
- `Real.IsFEIMOn`, `Real.isFEIMOn_def`, `Real.isFEIMOn_iff`, `Real.isFEIMOn_unitOpenBox_iff`,
  `Real.isFEIMOn_congr`:
  FEIM predicate, unfolding equivalences, and congruence on `Real.unitOpenBox ι`.
- `Real.isFEIMOn_const_of_eq_zero`, `Real.isFEIMOn_of_isProjectionOn`,
  `Real.isFEIMOn_of_eq_one`, `Real.isFEIMOn_of_isMultiplicativeOn`,
  `Real.not_isFEIMOn_one_coord_fin1`:
  positive solution families and negative witness on `Fin 1`.
- `Real.exists_const_of_isFEIMOn_zero`, `Real.exists_log_of_isFEIMOn_proj`,
  `Real.exists_log_of_isFEIMOn_one`, `Real.exists_linear_of_isFEIMOn_other`:
  general algebraic solution theorems across the four regimes of `μ`.
- `Real.exists_log_of_isFEIMOn_proj_sym`, `Real.exists_const_of_isFEIMOn_one_sym`,
  `Real.exists_linear_of_isFEIMOn_other_sym`, `Real.exists_eq_of_isFEIMOn_sym`:
  specializations for symmetric solutions satisfying `h (1 - x) = h x` on `Real.unitOpenBox ι`.
- `Real.isFEIMOn_iff_of_isMultiplicativeOn`:
  complete `↔` characterization of FEIM solutions when `μ` is multiplicative on
  `Real.unitOpenBox ι`.

## References

* Eszter Gselmann, *On the modified entropy equation*, arXiv:1307.0655 (2013) (source licensed
  under CC BY 3.0).
-/

@[expose] public section

open Set

namespace Real

section Basic

/-- The admissible pair domain `{(x, y) | x, y, x + y ∈ Real.unitOpenBox ι}` for the
fundamental equation of information of multiplicative type. -/
def feimPairs (ι : Type*) : Set ((ι → ℝ) × (ι → ℝ)) :=
  {p | p.1 ∈ unitOpenBox ι ∧ p.2 ∈ unitOpenBox ι ∧ p.1 + p.2 ∈ unitOpenBox ι}

/-- Definitional equality for `Real.feimPairs`. -/
theorem feimPairs_def (ι : Type*) :
    feimPairs ι = {p : (ι → ℝ) × (ι → ℝ) |
      p.1 ∈ unitOpenBox ι ∧ p.2 ∈ unitOpenBox ι ∧ p.1 + p.2 ∈ unitOpenBox ι} :=
  rfl

/-- Membership characterization for `Real.feimPairs`. -/
@[simp, grind =]
theorem mem_feimPairs_iff {ι : Type*} {p : (ι → ℝ) × (ι → ℝ)} :
    p ∈ feimPairs ι ↔
      (∀ i, 0 < p.1 i ∧ p.1 i < 1) ∧ (∀ i, 0 < p.2 i ∧ p.2 i < 1) ∧
        (∀ i, 0 < p.1 i + p.2 i ∧ p.1 i + p.2 i < 1) := by
  simp [feimPairs_def]

/-- Symmetry of `Real.feimPairs`: `(x, y) ∈ Real.feimPairs ι` implies
`(y, x) ∈ Real.feimPairs ι`. -/
theorem feimPairs_symm {ι : Type*} {x y : ι → ℝ} (hxy : (x, y) ∈ feimPairs ι) :
    (y, x) ∈ feimPairs ι :=
  ⟨hxy.2.1, hxy.1, by rw [add_comm]; exact hxy.2.2⟩

/-- For `(x, y) ∈ Real.feimPairs ι`, the quotient `y / (1 - x)` belongs to
`Real.unitOpenBox ι`. -/
theorem div_one_sub_mem_unitOpenBox_of_mem_feimPairs {ι : Type*} {x y : ι → ℝ}
    (hxy : (x, y) ∈ feimPairs ι) : y / (1 - x) ∈ unitOpenBox ι := by
  rw [mem_feimPairs_iff] at hxy
  rw [mem_unitOpenBox_iff]
  intro i
  have h1x : 0 < 1 - x i := sub_pos.mpr (hxy.1 i).2
  exact ⟨div_pos (hxy.2.1 i).1 h1x, (div_lt_one h1x).mpr (by linarith [(hxy.2.2 i).2])⟩

/-- A pair `(μ, h)` satisfies the **fundamental equation of information of multiplicative type**
(`Real.IsFEIMOn`) on `Real.unitOpenBox ι` if
`h x + μ (1 - x) * h (y / (1 - x)) = h y + μ (1 - y) * h (x / (1 - y))`
for all `(x, y) ∈ Real.feimPairs ι`. -/
def IsFEIMOn {ι : Type*} (μ h : (ι → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : ι → ℝ⦄, (x, y) ∈ feimPairs ι →
    h x + μ (1 - x) * h (y / (1 - x)) = h y + μ (1 - y) * h (x / (1 - y))

/-- Definitional equality for `Real.IsFEIMOn`. -/
theorem isFEIMOn_def {ι : Type*} (μ h : (ι → ℝ) → ℝ) :
    IsFEIMOn μ h = ∀ ⦃x y : ι → ℝ⦄, (x, y) ∈ feimPairs ι →
      h x + μ (1 - x) * h (y / (1 - x)) = h y + μ (1 - y) * h (x / (1 - y)) :=
  rfl

/-- Characterization of `Real.IsFEIMOn` by componentwise open-box inequalities. -/
@[simp, grind =]
theorem isFEIMOn_iff {ι : Type*} {μ h : (ι → ℝ) → ℝ} :
    IsFEIMOn μ h ↔
      ∀ ⦃x y : ι → ℝ⦄, (∀ i, 0 < x i ∧ x i < 1) → (∀ i, 0 < y i ∧ y i < 1) →
        (∀ i, 0 < x i + y i ∧ x i + y i < 1) →
        h x + μ (1 - x) * h (y / (1 - x)) = h y + μ (1 - y) * h (x / (1 - y)) := by
  rw [isFEIMOn_def]
  exact ⟨fun H x y hx hy hxy ↦ H (mem_feimPairs_iff.mpr ⟨hx, hy, hxy⟩),
    fun H x y hxy ↦ have hp := mem_feimPairs_iff.mp hxy; H hp.1 hp.2.1 hp.2.2⟩

/-- Characterization of `Real.IsFEIMOn` in terms of membership in `Real.unitOpenBox ι`. -/
theorem isFEIMOn_unitOpenBox_iff {ι : Type*} {μ h : (ι → ℝ) → ℝ} :
    IsFEIMOn μ h ↔
      ∀ ⦃x y : ι → ℝ⦄, x ∈ unitOpenBox ι → y ∈ unitOpenBox ι → x + y ∈ unitOpenBox ι →
        h x + μ (1 - x) * h (y / (1 - x)) = h y + μ (1 - y) * h (x / (1 - y)) :=
  ⟨fun H _ _ hx hy hxy ↦ H ⟨hx, hy, hxy⟩, fun H _ _ hp ↦ H hp.1 hp.2.1 hp.2.2⟩

/-- Congruence for `Real.IsFEIMOn` under pointwise equality on `Real.unitOpenBox ι`. -/
theorem isFEIMOn_congr {ι : Type*} {μ₁ μ₂ h₁ h₂ : (ι → ℝ) → ℝ}
    (hμ : ∀ x ∈ unitOpenBox ι, μ₁ x = μ₂ x) (hh : ∀ x ∈ unitOpenBox ι, h₁ x = h₂ x) :
    IsFEIMOn μ₁ h₁ ↔ IsFEIMOn μ₂ h₂ := by
  simp only [isFEIMOn_unitOpenBox_iff]
  refine ⟨fun H x y hx hy hxy ↦ ?_, fun H x y hx hy hxy ↦ ?_⟩
  · have h1x := one_sub_mem_unitOpenBox hx
    have h1y := one_sub_mem_unitOpenBox hy
    have hyx := div_one_sub_mem_unitOpenBox_of_mem_feimPairs ⟨hx, hy, hxy⟩
    have hxy' := div_one_sub_mem_unitOpenBox_of_mem_feimPairs (feimPairs_symm ⟨hx, hy, hxy⟩)
    rw [← hh x hx, ← hμ (1 - x) h1x, ← hh _ hyx, ← hh y hy, ← hμ (1 - y) h1y, ← hh _ hxy']
    exact H hx hy hxy
  · have h1x := one_sub_mem_unitOpenBox hx
    have h1y := one_sub_mem_unitOpenBox hy
    have hyx := div_one_sub_mem_unitOpenBox_of_mem_feimPairs ⟨hx, hy, hxy⟩
    have hxy' := div_one_sub_mem_unitOpenBox_of_mem_feimPairs (feimPairs_symm ⟨hx, hy, hxy⟩)
    rw [hh x hx, hμ (1 - x) h1x, hh _ hyx, hh y hy, hμ (1 - y) h1y, hh _ hxy']
    exact H hx hy hxy

end Basic

section Witnesses

private lemma feim_pair_sub_identities {ι : Type*} {x y : ι → ℝ}
    (hp : (x, y) ∈ feimPairs ι) :
    1 - (x + y) ∈ unitOpenBox ι ∧
      (1 - x) * (y / (1 - x)) = y ∧
      (1 - x) * (1 - y / (1 - x)) = 1 - (x + y) := by
  have hx := hp.1
  have h1x := one_sub_mem_unitOpenBox hx
  have h1xy := one_sub_mem_unitOpenBox hp.2.2
  rw [mem_unitOpenBox_iff] at h1x
  refine ⟨h1xy, ?_, ?_⟩
  · ext i; have hne : 1 - x i ≠ 0 := (h1x i).1.ne'
    simp only [Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.one_apply] at hne ⊢
    field_simp [hne]
  · ext i; have hne : 1 - x i ≠ 0 := (h1x i).1.ne'
    simp only [Pi.mul_apply, Pi.div_apply, Pi.sub_apply, Pi.one_apply, Pi.add_apply] at hne ⊢
    field_simp [hne]; ring

/-- Positive witness: when `μ ≡ 0` on `Real.unitOpenBox ι`, every constant function solves
`Real.IsFEIMOn`. -/
theorem isFEIMOn_const_of_eq_zero {ι : Type*} {μ : (ι → ℝ) → ℝ}
    (hμ : ∀ x ∈ unitOpenBox ι, μ x = 0) (c : ℝ) : IsFEIMOn μ (fun _ ↦ c) := by
  rw [isFEIMOn_unitOpenBox_iff]
  intro x y hx hy _
  rw [hμ (1 - x) (one_sub_mem_unitOpenBox hx), hμ (1 - y) (one_sub_mem_unitOpenBox hy)]

/-- Positive witness: when `μ` is a projection on `Real.unitOpenBox ι` and `l` is logarithmic on
`Real.openPosOrthant ι`, `x ↦ μ (1 - x) * l (1 - x) + μ x * (l x + c)` solves `Real.IsFEIMOn`. -/
theorem isFEIMOn_of_isProjectionOn {ι : Type*} {μ l : (ι → ℝ) → ℝ}
    (hμ : IsProjectionOn (unitOpenBox ι) μ) (hl : IsLogarithmicOn (openPosOrthant ι) l)
    (c : ℝ) :
    IsFEIMOn μ (fun x ↦ μ (1 - x) * l (1 - x) + μ x * (l x + c)) := by
  have hadd := isAdditiveOn_iff.mp (isAdditiveOn_of_isProjectionOn_unitOpenBox hμ)
  have hmul :=
    isMultiplicativeOn_unitOpenBox_iff.mp (isMultiplicativeOn_of_isProjectionOn_unitOpenBox hμ)
  have hlog := isLogarithmicOn_openPosOrthant_iff.mp hl
  have hside : ∀ ⦃x y : ι → ℝ⦄, (x, y) ∈ feimPairs ι →
      (μ (1 - x) * l (1 - x) + μ x * (l x + c)) +
        μ (1 - x) * (μ (1 - y / (1 - x)) * l (1 - y / (1 - x)) +
          μ (y / (1 - x)) * (l (y / (1 - x)) + c)) =
      μ x * (l x + c) + μ y * (l y + c) + μ (1 - (x + y)) * l (1 - (x + y)) := by
    intro x y hp
    obtain ⟨h1xy, hpy, hp1xy⟩ := feim_pair_sub_identities hp
    have h1x := one_sub_mem_unitOpenBox hp.1
    have hu := div_one_sub_mem_unitOpenBox_of_mem_feimPairs hp
    have h1u := one_sub_mem_unitOpenBox hu
    have hμy : μ (1 - x) * μ (y / (1 - x)) = μ y := by
      rw [← hmul h1x hu, hpy]
    have hμ1xy : μ (1 - x) * μ (1 - y / (1 - x)) = μ (1 - (x + y)) := by
      rw [← hmul h1x h1u, hp1xy]
    have hadd1x : μ (1 - x) = μ y + μ (1 - (x + y)) := by
      have hsum : y + (1 - (x + y)) = 1 - x := by ext i; simp; ring
      rw [← hsum]
      exact hadd (unitOpenBox_subset_posOrthant ι hp.2.1)
        (unitOpenBox_subset_posOrthant ι h1xy) hp.2.1 h1xy (by rw [hsum]; exact h1x)
    have hly : l y = l (1 - x) + l (y / (1 - x)) := by
      have h :=
        hlog (unitOpenBox_subset_openPosOrthant ι h1x) (unitOpenBox_subset_openPosOrthant ι hu)
      rwa [hpy] at h
    have hl1xy : l (1 - (x + y)) = l (1 - x) + l (1 - y / (1 - x)) := by
      have h := hlog (unitOpenBox_subset_openPosOrthant ι h1x)
        (unitOpenBox_subset_openPosOrthant ι h1u)
      rwa [hp1xy] at h
    have hlu : l (y / (1 - x)) = l y - l (1 - x) := by linarith
    have hl1u : l (1 - y / (1 - x)) = l (1 - (x + y)) - l (1 - x) := by linarith
    calc (μ (1 - x) * l (1 - x) + μ x * (l x + c)) +
          μ (1 - x) * (μ (1 - y / (1 - x)) * l (1 - y / (1 - x)) +
            μ (y / (1 - x)) * (l (y / (1 - x)) + c))
        = μ (1 - x) * l (1 - x) + μ x * (l x + c) +
            (μ (1 - x) * μ (1 - y / (1 - x))) * (l (1 - (x + y)) - l (1 - x)) +
            (μ (1 - x) * μ (y / (1 - x))) * (l y - l (1 - x) + c) := by
          rw [hlu, hl1u]; ring
      _ = μ (1 - x) * l (1 - x) + μ x * (l x + c) +
            μ (1 - (x + y)) * (l (1 - (x + y)) - l (1 - x)) +
            μ y * (l y - l (1 - x) + c) := by rw [hμ1xy, hμy]
      _ = μ x * (l x + c) + μ y * (l y + c) + μ (1 - (x + y)) * l (1 - (x + y)) +
            (μ (1 - x) - (μ y + μ (1 - (x + y)))) * l (1 - x) := by ring
      _ = μ x * (l x + c) + μ y * (l y + c) + μ (1 - (x + y)) * l (1 - (x + y)) := by
          rw [hadd1x, sub_self, zero_mul, add_zero]
  intro x y hp
  rw [hside hp, hside (feimPairs_symm hp), add_comm x y]
  ring

/-- Positive witness: when `μ ≡ 1` on `Real.unitOpenBox ι` and `l` is logarithmic on
`Real.openPosOrthant ι`, `x ↦ l (1 - x) + c` solves `Real.IsFEIMOn`. -/
theorem isFEIMOn_of_eq_one {ι : Type*} {μ l : (ι → ℝ) → ℝ}
    (hμ : ∀ x ∈ unitOpenBox ι, μ x = 1) (hl : IsLogarithmicOn (openPosOrthant ι) l) (c : ℝ) :
    IsFEIMOn μ (fun x ↦ l (1 - x) + c) := by
  have hlog := isLogarithmicOn_openPosOrthant_iff.mp hl
  have hside : ∀ ⦃x y : ι → ℝ⦄, (x, y) ∈ feimPairs ι →
      (l (1 - x) + c) + μ (1 - x) * (l (1 - y / (1 - x)) + c) = l (1 - (x + y)) + 2 * c := by
    intro x y hp
    obtain ⟨_, _, hp1xy⟩ := feim_pair_sub_identities hp
    have h1x := one_sub_mem_unitOpenBox hp.1
    have h1u := one_sub_mem_unitOpenBox (div_one_sub_mem_unitOpenBox_of_mem_feimPairs hp)
    rw [hμ (1 - x) h1x, one_mul, ← hp1xy,
      hlog (unitOpenBox_subset_openPosOrthant ι h1x) (unitOpenBox_subset_openPosOrthant ι h1u)]
    ring
  intro x y hp
  rw [hside hp, hside (feimPairs_symm hp), add_comm x y]

/-- Positive witness: for any multiplicative `μ` on `Real.unitOpenBox ι` and constants `b, c : ℝ`,
`x ↦ b * μ (1 - x) + c * μ x - b` solves `Real.IsFEIMOn`. -/
theorem isFEIMOn_of_isMultiplicativeOn {ι : Type*} {μ : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) (b c : ℝ) :
    IsFEIMOn μ (fun x ↦ b * μ (1 - x) + c * μ x - b) := by
  have hmul := isMultiplicativeOn_unitOpenBox_iff.mp hμ
  have hside : ∀ ⦃x y : ι → ℝ⦄, (x, y) ∈ feimPairs ι →
      (b * μ (1 - x) + c * μ x - b) +
        μ (1 - x) * (b * μ (1 - y / (1 - x)) + c * μ (y / (1 - x)) - b) =
      b * μ (1 - (x + y)) + c * μ x + c * μ y - b := by
    intro x y hp
    obtain ⟨_, hpy, hp1xy⟩ := feim_pair_sub_identities hp
    have h1x := one_sub_mem_unitOpenBox hp.1
    have hu := div_one_sub_mem_unitOpenBox_of_mem_feimPairs hp
    have h1u := one_sub_mem_unitOpenBox hu
    calc (b * μ (1 - x) + c * μ x - b) +
          μ (1 - x) * (b * μ (1 - y / (1 - x)) + c * μ (y / (1 - x)) - b)
        = b * (μ (1 - x) * μ (1 - y / (1 - x))) + c * μ x +
            c * (μ (1 - x) * μ (y / (1 - x))) - b := by
          ring
      _ = b * μ (1 - (x + y)) + c * μ x + c * μ y - b := by
          rw [← hmul h1x h1u, hp1xy, ← hmul h1x hu, hpy]
  intro x y hp
  rw [hside hp, hside (feimPairs_symm hp), add_comm x y]
  ring

/-- Negative witness on `Fin 1`: `(μ, h) = (fun _ ↦ 1, fun x ↦ x 0)` does not satisfy
`Real.IsFEIMOn`. -/
theorem not_isFEIMOn_one_coord_fin1 :
    ¬ IsFEIMOn (fun _ : Fin 1 → ℝ ↦ 1) (fun x ↦ x 0) := by
  intro H
  let x : Fin 1 → ℝ := fun _ ↦ 1 / 4
  let y : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hx : x ∈ unitOpenBox (Fin 1) := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hy : y ∈ unitOpenBox (Fin 1) := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hxy : x + y ∈ unitOpenBox (Fin 1) := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have heq := H ⟨hx, hy, hxy⟩
  simp only [Pi.sub_apply, Pi.one_apply, Pi.div_apply] at heq
  norm_num at heq

end Witnesses

section ZeroCase

/-- **Zero-weight case of FEIM**: if `μ ≡ 0` on `Real.unitOpenBox ι` and `(μ, h)` solves FEIM,
then `h` is constant on `Real.unitOpenBox ι`. -/
theorem exists_const_of_isFEIMOn_zero {ι : Type*} {μ h : (ι → ℝ) → ℝ}
    (hμ : ∀ x ∈ unitOpenBox ι, μ x = 0) (hH : IsFEIMOn μ h) :
    ∃ c : ℝ, ∀ x ∈ unitOpenBox ι, h x = c := by
  let p₀ : ι → ℝ := fun _ ↦ 1 / 2
  have hp₀ : p₀ ∈ unitOpenBox ι := half_mem_unitOpenBox ι
  refine ⟨h p₀, fun x hx ↦ ?_⟩
  let z : ι → ℝ := fun i ↦ min (1 - x i) (1 - p₀ i) / 2
  have hbox : z ∈ unitOpenBox ι := by
    rw [mem_unitOpenBox_iff] at hx hp₀ ⊢
    intro i
    have h1x : 0 < 1 - x i := sub_pos.mpr (hx i).2
    have h1p : 0 < 1 - p₀ i := sub_pos.mpr (hp₀ i).2
    have hle : z i ≤ (1 - p₀ i) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    exact ⟨half_pos (lt_min h1x h1p), by linarith [(hp₀ i).1]⟩
  have hxz : x + z ∈ unitOpenBox ι := by
    rw [mem_unitOpenBox_iff] at hx hbox ⊢
    intro i
    have hle : z i ≤ (1 - x i) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    exact ⟨add_pos (hx i).1 (hbox i).1, by change x i + z i < 1; linarith [(hx i).2]⟩
  have hpz : p₀ + z ∈ unitOpenBox ι := by
    rw [mem_unitOpenBox_iff] at hbox ⊢
    intro i
    have hp₀_val : p₀ i = 1 / 2 := rfl
    have hle : z i ≤ (1 - p₀ i) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    change 0 < p₀ i + z i ∧ p₀ i + z i < 1
    rw [hp₀_val] at hle ⊢
    exact ⟨by linarith [(hbox i).1], by linarith⟩
  have hx_eq := hH ⟨hx, hbox, hxz⟩
  have hp_eq := hH ⟨hp₀, hbox, hpz⟩
  rw [hμ (1 - x) (one_sub_mem_unitOpenBox hx), hμ (1 - z) (one_sub_mem_unitOpenBox hbox),
    zero_mul, zero_mul, add_zero, add_zero] at hx_eq
  rw [hμ (1 - p₀) (one_sub_mem_unitOpenBox hp₀), hμ (1 - z) (one_sub_mem_unitOpenBox hbox),
    zero_mul, zero_mul, add_zero, add_zero] at hp_eq
  exact hx_eq.trans hp_eq.symm

end ZeroCase

section CocycleReduction

private noncomputable def feimF1 {ι : Type*} (μ h : (ι → ℝ) → ℝ) (u v : ι → ℝ) : ℝ :=
  extendMultiplicative μ (u + v) * h (u / (u + v))

private lemma feimF1_four_term {ι : Type*} [Finite ι] {μ h : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) (hH : IsFEIMOn μ h)
    {u v w : ι → ℝ} (hu : u ∈ openPosOrthant ι) (hv : v ∈ openPosOrthant ι)
    (hw : w ∈ openPosOrthant ι) :
    feimF1 μ h u (v + w) + feimF1 μ h v w = feimF1 μ h v (u + w) + feimF1 μ h u w := by
  let s : ι → ℝ := u + v + w
  have hs : s ∈ openPosOrthant ι := add_mem_openPosOrthant (add_mem_openPosOrthant hu hv) hw
  let x : ι → ℝ := u / s
  let y : ι → ℝ := v / s
  have hx : x ∈ unitOpenBox ι := by
    rw [mem_unitOpenBox_iff]; intro i
    exact ⟨div_pos (hu i) (hs i), (div_lt_one (hs i)).mpr (by dsimp [s]; linarith [hv i, hw i])⟩
  have hy : y ∈ unitOpenBox ι := by
    rw [mem_unitOpenBox_iff]; intro i
    exact ⟨div_pos (hv i) (hs i), (div_lt_one (hs i)).mpr (by dsimp [s]; linarith [hu i, hw i])⟩
  have hxy : x + y ∈ unitOpenBox ι := by
    rw [mem_unitOpenBox_iff]; intro i
    have hadd : (x + y) i = (u i + v i) / s i := by
      simp only [x, y, Pi.add_apply, Pi.div_apply]; ring
    rw [hadd]
    exact ⟨div_pos (add_pos (hu i) (hv i)) (hs i),
      (div_lt_one (hs i)).mpr (by dsimp [s]; linarith [hw i])⟩
  have hfeim := congrArg (extendMultiplicative μ s * ·) (hH ⟨hx, hy, hxy⟩)
  have h1x_eq : 1 - x = (v + w) / s := by
    ext i; have hne := (hs i).ne'
    simp only [x, s, Pi.sub_apply, Pi.one_apply, Pi.div_apply, Pi.add_apply] at hne ⊢
    field_simp [hne]; ring
  have h1y_eq : 1 - y = (u + w) / s := by
    ext i; have hne := (hs i).ne'
    simp only [y, s, Pi.sub_apply, Pi.one_apply, Pi.div_apply, Pi.add_apply] at hne ⊢
    field_simp [hne]; ring
  have hyx_eq : y / (1 - x) = v / (v + w) := by
    rw [h1x_eq]; ext i; have hne1 := (hs i).ne'; have hne2 := (add_pos (hv i) (hw i)).ne'
    simp only [y, s, Pi.div_apply, Pi.add_apply] at hne1 hne2 ⊢; field_simp [hne1, hne2]
  have hxy_eq : x / (1 - y) = u / (u + w) := by
    rw [h1y_eq]; ext i; have hne1 := (hs i).ne'; have hne2 := (add_pos (hu i) (hw i)).ne'
    simp only [x, s, Pi.div_apply, Pi.add_apply] at hne1 hne2 ⊢; field_simp [hne1, hne2]
  have hmul := isMultiplicativeOn_openPosOrthant_iff.mp (isMultiplicativeOn_extendMultiplicative hμ)
  have hs1x : s * (1 - x) = v + w := by
    rw [h1x_eq]; ext i; have hne := (hs i).ne'
    simp only [Pi.mul_apply, Pi.div_apply]; field_simp [hne]
  have hs1y : s * (1 - y) = u + w := by
    rw [h1y_eq]; ext i; have hne := (hs i).ne'
    simp only [Pi.mul_apply, Pi.div_apply]; field_simp [hne]
  have hμ1x : extendMultiplicative μ s * μ (1 - x) = extendMultiplicative μ (v + w) := by
    rw [← extendMultiplicative_eq_of_mem_unitOpenBox hμ (one_sub_mem_unitOpenBox hx),
      ← hmul hs (unitOpenBox_subset_openPosOrthant ι (one_sub_mem_unitOpenBox hx)), hs1x]
  have hμ1y : extendMultiplicative μ s * μ (1 - y) = extendMultiplicative μ (u + w) := by
    rw [← extendMultiplicative_eq_of_mem_unitOpenBox hμ (one_sub_mem_unitOpenBox hy),
      ← hmul hs (unitOpenBox_subset_openPosOrthant ι (one_sub_mem_unitOpenBox hy)), hs1y]
  have hs_l : s = u + (v + w) := by dsimp [s]; ring
  have hs_r : s = v + (u + w) := by dsimp [s]; ring
  rw [mul_add, mul_add] at hfeim
  calc feimF1 μ h u (v + w) + feimF1 μ h v w
      = extendMultiplicative μ s * h x +
          (extendMultiplicative μ s * μ (1 - x)) * h (y / (1 - x)) := by
        dsimp only [feimF1]; rw [← hs_l, hμ1x, hyx_eq]
    _ = extendMultiplicative μ s * h y +
          (extendMultiplicative μ s * μ (1 - y)) * h (x / (1 - y)) := by
        linarith
    _ = feimF1 μ h v (u + w) + feimF1 μ h u w := by
        dsimp only [feimF1]; rw [← hs_r, hμ1y, hxy_eq]

private lemma feimF1_scale {ι : Type*} {μ h : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) {t u v : ι → ℝ}
    (ht : t ∈ openPosOrthant ι) (hu : u ∈ openPosOrthant ι) (hv : v ∈ openPosOrthant ι) :
    feimF1 μ h (t * u) (t * v) = extendMultiplicative μ t * feimF1 μ h u v := by
  have hmul := isMultiplicativeOn_openPosOrthant_iff.mp (isMultiplicativeOn_extendMultiplicative hμ)
  have hdiv : (t * u) / (t * u + t * v) = u / (u + v) := by
    ext i; have hti := (ht i).ne'; have huv := (add_pos (hu i) (hv i)).ne'
    simp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply]; field_simp [hti, huv]
  dsimp only [feimF1]
  rw [hdiv, ← mul_add t u v, hmul ht (add_mem_openPosOrthant hu hv), mul_assoc]

private noncomputable def feimSkew {ι : Type*} (μ h : (ι → ℝ) → ℝ) (u v : ι → ℝ) : ℝ :=
  feimF1 μ h u v - feimF1 μ h v u

private noncomputable def feimAlpha {ι : Type*} (μ h : (ι → ℝ) → ℝ) (u : ι → ℝ) : ℝ :=
  feimSkew μ h u 1

private noncomputable def feimCocycle {ι : Type*} (μ h : (ι → ℝ) → ℝ) (u v : ι → ℝ) : ℝ :=
  feimF1 μ h u v - feimAlpha μ h u

private lemma feimSkew_cycle {ι : Type*} [Finite ι] {μ h : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) (hH : IsFEIMOn μ h)
    {u v w : ι → ℝ} (hu : u ∈ openPosOrthant ι) (hv : v ∈ openPosOrthant ι)
    (hw : w ∈ openPosOrthant ι) :
    feimSkew μ h u v + feimSkew μ h v w + feimSkew μ h w u = 0 := by
  have h1 := feimF1_four_term hμ hH hu hv hw
  have h2 := feimF1_four_term hμ hH hv hw hu
  have h3 := feimF1_four_term hμ hH hw hu hv
  rw [add_comm w u, add_comm v u] at h2
  rw [add_comm w v] at h3
  dsimp only [feimSkew]
  linarith

private lemma feimSkew_eq_sub_alpha {ι : Type*} [Finite ι] {μ h : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) (hH : IsFEIMOn μ h)
    {u v : ι → ℝ} (hu : u ∈ openPosOrthant ι) (hv : v ∈ openPosOrthant ι) :
    feimSkew μ h u v = feimAlpha μ h u - feimAlpha μ h v := by
  have hc := feimSkew_cycle hμ hH hu hv (one_mem_openPosOrthant ι)
  have h1u : feimSkew μ h 1 u = -feimSkew μ h u 1 := by dsimp only [feimSkew]; ring
  dsimp only [feimAlpha]
  linarith

private lemma isSymmetricCocycleOn_feimCocycle {ι : Type*} [Finite ι] {μ h : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) (hH : IsFEIMOn μ h) :
    IsSymmetricCocycleOn (openPosOrthant ι) (feimCocycle μ h) := by
  have hsym : ∀ ⦃u v : ι → ℝ⦄, u ∈ openPosOrthant ι → v ∈ openPosOrthant ι →
      feimCocycle μ h u v = feimCocycle μ h v u := fun u v hu hv ↦ by
    have hs := feimSkew_eq_sub_alpha hμ hH hu hv
    dsimp only [feimCocycle, feimSkew] at hs ⊢
    linarith
  refine ⟨hsym, fun u v w hu hv hw ↦ ?_⟩
  have h1 := feimF1_four_term hμ hH hw hu hv
  rw [add_comm w v] at h1
  have hguv : feimCocycle μ h (u + v) w = feimCocycle μ h w (u + v) :=
    hsym (add_mem_openPosOrthant hu hv) hw
  have hgwv : feimCocycle μ h w v = feimCocycle μ h v w := hsym hw hv
  dsimp only [feimCocycle] at hguv hgwv ⊢
  linarith

private lemma feimAlpha_scale {ι : Type*} [Finite ι] {μ h : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) (hH : IsFEIMOn μ h)
    {t u : ι → ℝ} (ht : t ∈ openPosOrthant ι) (hu : u ∈ openPosOrthant ι) :
    feimAlpha μ h (t * u) = feimAlpha μ h t + extendMultiplicative μ t * feimAlpha μ h u := by
  have htu := mul_mem_openPosOrthant ht hu
  have ht1 : t * 1 ∈ openPosOrthant ι := by simpa only [mul_one] using ht
  have hs := feimSkew_eq_sub_alpha hμ hH htu ht1
  have hsc : feimSkew μ h (t * u) (t * 1) = extendMultiplicative μ t * feimSkew μ h u 1 := by
    dsimp only [feimSkew]
    rw [feimF1_scale hμ ht hu (one_mem_openPosOrthant ι),
      feimF1_scale hμ ht (one_mem_openPosOrthant ι) hu]
    ring
  rw [mul_one] at hs hsc
  dsimp only [feimAlpha] at hs hsc ⊢
  linarith

private lemma feimCocycle_scale {ι : Type*} [Finite ι] {μ h : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) (hH : IsFEIMOn μ h)
    {t u v : ι → ℝ} (ht : t ∈ openPosOrthant ι) (hu : u ∈ openPosOrthant ι)
    (hv : v ∈ openPosOrthant ι) :
    feimCocycle μ h (t * u) (t * v) =
      extendMultiplicative μ t * feimCocycle μ h u v - feimAlpha μ h t := by
  dsimp only [feimCocycle]
  rw [feimF1_scale hμ ht hu hv, feimAlpha_scale hμ hH ht hu]
  ring

private lemma extendMultiplicative_one_eq_one_of_ne_zero {ι : Type*} [Finite ι]
    {μ : (ι → ℝ) → ℝ} (hμ : IsMultiplicativeOn (unitOpenBox ι) μ)
    (hμ0 : ¬ (∀ x ∈ unitOpenBox ι, μ x = 0)) :
    extendMultiplicative μ 1 = 1 ∧ ∀ x ∈ openPosOrthant ι, extendMultiplicative μ x ≠ 0 := by
  have hmul := isMultiplicativeOn_openPosOrthant_iff.mp (isMultiplicativeOn_extendMultiplicative hμ)
  have hne : ∀ x ∈ openPosOrthant ι, extendMultiplicative μ x ≠ 0 := by
    intro a ha ha0
    apply hμ0
    intro x hx
    have h1 : extendMultiplicative μ 1 = 0 := by
      have hm := hmul ha (inv_mem_openPosOrthant ha)
      have ha_inv : a * a⁻¹ = 1 := by ext i; exact mul_inv_cancel₀ (ha i).ne'
      rwa [ha_inv, ha0, zero_mul] at hm
    have hx0 : extendMultiplicative μ x = 0 := by
      have hm := hmul (one_mem_openPosOrthant ι) (unitOpenBox_subset_openPosOrthant ι hx)
      rwa [one_mul, h1, zero_mul] at hm
    rwa [← extendMultiplicative_eq_of_mem_unitOpenBox hμ hx]
  have hm1 := hmul (one_mem_openPosOrthant ι) (one_mem_openPosOrthant ι)
  rw [one_mul] at hm1
  exact ⟨mul_left_cancel₀ (hne 1 (one_mem_openPosOrthant ι)) (by linarith), hne⟩

private lemma add_one_sub_eq_one {ι : Type*} (x : ι → ℝ) : x + (1 - x) = 1 := by
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]; ring

private lemma feim_eval_unitOpenBox {ι : Type*} {μ h : (ι → ℝ) → ℝ}
    (hm1 : extendMultiplicative μ 1 = 1) (x : ι → ℝ) :
    h x = feimCocycle μ h x (1 - x) + feimAlpha μ h x := by
  have hxdiv : x / 1 = x := by ext i; simp only [Pi.div_apply, Pi.one_apply, div_one]
  dsimp only [feimCocycle, feimF1]
  rw [add_one_sub_eq_one x, hxdiv, hm1, one_mul]
  ring

private lemma exists_shifted_cocycle_of_isFEIMOn {ι : Type*} [Finite ι] {μ h : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ)
    (hμ0 : ¬ (∀ x ∈ unitOpenBox ι, μ x = 0))
    (hμ1 : ¬ (∀ x ∈ unitOpenBox ι, μ x = 1)) (hH : IsFEIMOn μ h) :
    ∃ (Gtilde : (ι → ℝ) → (ι → ℝ) → ℝ) (b₀ : ℝ),
      IsSymmetricCocycleOn (openPosOrthant ι) Gtilde ∧
      (∀ ⦃t u v : ι → ℝ⦄, t ∈ openPosOrthant ι → u ∈ openPosOrthant ι → v ∈ openPosOrthant ι →
        Gtilde (t * u) (t * v) = extendMultiplicative μ t * Gtilde u v) ∧
      ∀ x ∈ unitOpenBox ι, h x = Gtilde x (1 - x) + b₀ * μ x := by
  have hm1 := (extendMultiplicative_one_eq_one_of_ne_zero hμ hμ0).1
  push Not at hμ1
  obtain ⟨s₀, hs₀, hs₀1⟩ := hμ1
  have hs₀o := unitOpenBox_subset_openPosOrthant ι hs₀
  have hμs₀ : extendMultiplicative μ s₀ ≠ 1 := by
    rwa [extendMultiplicative_eq_of_mem_unitOpenBox hμ hs₀]
  let b₀ : ℝ := feimAlpha μ h s₀ / (extendMultiplicative μ s₀ - 1)
  have halpha_eq : ∀ t ∈ openPosOrthant ι,
      feimAlpha μ h t = b₀ * (extendMultiplicative μ t - 1) := fun t ht ↦ by
    have h1 := feimAlpha_scale hμ hH ht hs₀o
    have h2 := feimAlpha_scale hμ hH hs₀o ht
    rw [mul_comm s₀ t] at h2
    have hmul_eq : feimAlpha μ h t * (extendMultiplicative μ s₀ - 1) =
        feimAlpha μ h s₀ * (extendMultiplicative μ t - 1) := by linarith
    have hne : extendMultiplicative μ s₀ - 1 ≠ 0 := sub_ne_zero.mpr hμs₀
    dsimp only [b₀]
    field_simp [hne]
    linarith
  let Gtilde : (ι → ℝ) → (ι → ℝ) → ℝ := fun u v ↦ feimCocycle μ h u v - b₀
  have hC := isSymmetricCocycleOn_feimCocycle hμ hH
  refine ⟨Gtilde, b₀, ⟨fun u v hu hv ↦ ?_, fun u v w hu hv hw ↦ ?_⟩, fun t u v ht hu hv ↦ ?_,
    fun x hx ↦ ?_⟩
  · dsimp only [Gtilde]; rw [hC.1 hu hv]
  · dsimp only [Gtilde]; have hc := hC.2 hu hv hw; linarith
  · dsimp only [Gtilde]; rw [feimCocycle_scale hμ hH ht hu hv, halpha_eq t ht]; ring
  · dsimp only [Gtilde]
    have hfe := feim_eval_unitOpenBox (h := h) hm1 x
    rw [hfe, halpha_eq x (unitOpenBox_subset_openPosOrthant ι hx),
      extendMultiplicative_eq_of_mem_unitOpenBox hμ hx]
    ring

end CocycleReduction

section MainTheorems

/-- **Nonzero projection case of FEIM**: for finite `ι`, if `μ` is a nonzero projection on
`Real.unitOpenBox ι` and `(μ, h)` solves FEIM, then
`h x = μ (1 - x) * l (1 - x) + μ x * (l x + c)` on `Real.unitOpenBox ι` for some logarithmic map
`l` on `Real.openPosOrthant ι` and some `c : ℝ`. -/
theorem exists_log_of_isFEIMOn_proj {ι : Type*} [Finite ι] {μ h : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) (hproj : IsProjectionOn (unitOpenBox ι) μ)
    (hne : ∃ x ∈ unitOpenBox ι, μ x ≠ 0) (hH : IsFEIMOn μ h) :
    ∃ (l : (ι → ℝ) → ℝ) (c : ℝ), IsLogarithmicOn (openPosOrthant ι) l ∧
      ∀ x ∈ unitOpenBox ι, h x = μ (1 - x) * l (1 - x) + μ x * (l x + c) := by
  have hμ0 : ¬ (∀ x ∈ unitOpenBox ι, μ x = 0) := fun hz ↦
    let ⟨x, hx, hxn⟩ := hne; hxn (hz x hx)
  have hμ1 : ¬ (∀ x ∈ unitOpenBox ι, μ x = 1) := fun h1 ↦
    (not_isAdditiveOn_one_unitOpenBox ι).2.2 ((isProjectionOn_congr h1).mp hproj)
  obtain ⟨i₀, hi₀⟩ := (isProjectionOn_unitOpenBox_iff.mp hproj).resolve_left hμ0
  have htilde_eq : ∀ x ∈ openPosOrthant ι, extendMultiplicative μ x = x i₀ := fun x hx ↦
    (extendMultiplicative_eq (isMultiplicativeOn_openPosOrthant_iff.mpr fun _ _ _ _ ↦ by
      simp only [Pi.mul_apply]) (fun y hy ↦ (hi₀ y hy).symm) x hx).symm
  obtain ⟨Gtilde, b₀, hG_coc, hG_hom, hh_eq⟩ :=
    exists_shifted_cocycle_of_isFEIMOn hμ hμ0 hμ1 hH
  have hG_proj : ∀ ⦃t u v : ι → ℝ⦄, t ∈ openPosOrthant ι → u ∈ openPosOrthant ι →
      v ∈ openPosOrthant ι → Gtilde (t * u) (t * v) = t i₀ * Gtilde u v := fun t u v ht hu hv ↦ by
    rw [hG_hom ht hu hv, htilde_eq t ht]
  obtain ⟨l, hl, hGl⟩ := exists_isLogarithmicOn_eq_of_isSymmetricCocycleOn_proj i₀ hG_coc hG_proj
  have hl1 : l 1 = 0 := by
    have hm := (isLogarithmicOn_openPosOrthant_iff.mp hl)
      (one_mem_openPosOrthant ι) (one_mem_openPosOrthant ι)
    rw [one_mul] at hm; linarith
  refine ⟨l, b₀, hl, fun x hx ↦ ?_⟩
  have h1x := one_sub_mem_unitOpenBox hx
  rw [hh_eq x hx, hGl x (unitOpenBox_subset_openPosOrthant ι hx) (1 - x)
    (unitOpenBox_subset_openPosOrthant ι h1x), add_one_sub_eq_one x, hl1, mul_zero, sub_zero,
    ← hi₀ x hx, ← hi₀ (1 - x) h1x]
  ring

/-- **Constant-one weight case of FEIM**: for finite `ι`, if `μ ≡ 1` on `Real.unitOpenBox ι` and
`(μ, h)` solves FEIM, then `h x = l (1 - x) + c` on `Real.unitOpenBox ι` for some logarithmic map
`l` on `Real.openPosOrthant ι` and some `c : ℝ`. -/
theorem exists_log_of_isFEIMOn_one {ι : Type*} [Finite ι] {μ h : (ι → ℝ) → ℝ}
    (hμ1 : ∀ x ∈ unitOpenBox ι, μ x = 1) (hH : IsFEIMOn μ h) :
    ∃ (l : (ι → ℝ) → ℝ) (c : ℝ), IsLogarithmicOn (openPosOrthant ι) l ∧
      ∀ x ∈ unitOpenBox ι, h x = l (1 - x) + c := by
  have hμ : IsMultiplicativeOn (unitOpenBox ι) μ :=
    (isMultiplicativeOn_congr hμ1).mpr (isMultiplicativeOn_one (unitOpenBox ι))
  have htilde_one : ∀ x ∈ openPosOrthant ι, extendMultiplicative μ x = 1 := fun x hx ↦
    (extendMultiplicative_eq (isMultiplicativeOn_openPosOrthant_iff.mpr fun _ _ _ _ ↦ by
      simp only [one_mul]) (fun y hy ↦ (hμ1 y hy).symm) x hx).symm
  have hα_log : IsLogarithmicOn (openPosOrthant ι) (feimAlpha μ h) := by
    rw [isLogarithmicOn_openPosOrthant_iff]
    intro t u ht hu
    rw [feimAlpha_scale hμ hH ht hu, htilde_one t ht, one_mul]
  have hG_coc := isSymmetricCocycleOn_feimCocycle hμ hH
  obtain ⟨φ, hφ⟩ := exists_cauchyDiff_of_isSymmetricCocycleOn_openPosOrthant hG_coc
  let φtilde : (ι → ℝ) → ℝ := fun u ↦ φ u + feimAlpha μ h u
  let δ : (ι → ℝ) → (ι → ℝ) → ℝ := fun t u ↦ φtilde (t * u) - φtilde u
  have hδ_add : ∀ ⦃t u v : ι → ℝ⦄, t ∈ openPosOrthant ι → u ∈ openPosOrthant ι →
      v ∈ openPosOrthant ι → δ t (u + v) = δ t u + δ t v := by
    intro t u v ht hu hv
    have h1 := hφ (t * u) (mul_mem_openPosOrthant ht hu) (t * v) (mul_mem_openPosOrthant ht hv)
    have h2 := hφ u hu v hv
    have hsc := feimCocycle_scale hμ hH ht hu hv
    rw [htilde_one t ht, one_mul] at hsc
    have ha1 := (isLogarithmicOn_openPosOrthant_iff.mp hα_log) ht (add_mem_openPosOrthant hu hv)
    have ha2 := (isLogarithmicOn_openPosOrthant_iff.mp hα_log) ht hu
    have ha3 := (isLogarithmicOn_openPosOrthant_iff.mp hα_log) ht hv
    dsimp only [δ, φtilde]
    rw [← mul_add t u v] at h1
    linarith
  have htwo : (2 : ι → ℝ) ∈ openPosOrthant ι := fun _ ↦ two_pos
  let a : (ι → ℝ) → ℝ := δ 2
  have ha_add : ∀ ⦃u v : ι → ℝ⦄, u ∈ openPosOrthant ι → v ∈ openPosOrthant ι →
      a (u + v) = a u + a v := fun u v hu hv ↦ hδ_add htwo hu hv
  have hδ_eq : ∀ ⦃t u : ι → ℝ⦄, t ∈ openPosOrthant ι → u ∈ openPosOrthant ι →
      δ t u = a (t * u) - a u := by
    intro t u ht hu
    have h2u : (2 : ι → ℝ) * u = u + u := by
      ext i; simp only [Pi.mul_apply, Pi.ofNat_apply, Pi.add_apply]; ring
    have hL : δ (2 * t) u = a (t * u) + δ t u := by dsimp only [a, δ]; rw [mul_assoc]; ring
    have hR : δ (t * 2) u = 2 * δ t u + a u := by
      have hdup := hδ_add ht hu hu; rw [← h2u] at hdup
      dsimp only [a, δ] at hdup ⊢; rw [mul_assoc]; linarith
    rw [mul_comm 2 t] at hL; linarith
  let d₀ : ℝ := φtilde 1 - a 1
  have hφtilde_eq : ∀ t ∈ openPosOrthant ι, φtilde t = a t + d₀ := fun t ht ↦ by
    have h1 := hδ_eq ht (one_mem_openPosOrthant ι); dsimp only [δ] at h1; rw [mul_one] at h1
    dsimp only [d₀]; linarith
  refine ⟨fun u ↦ -feimAlpha μ h u, a 1 + 2 * d₀ - φ 1, ?_, fun x hx ↦ ?_⟩
  · rw [isLogarithmicOn_openPosOrthant_iff]; intro u v hu hv
    rw [(isLogarithmicOn_openPosOrthant_iff.mp hα_log) hu hv]; ring
  · have hxo := unitOpenBox_subset_openPosOrthant ι hx; have h1x := one_sub_mem_unitOpenBox hx
    have h1xo := unitOpenBox_subset_openPosOrthant ι h1x
    have hfe := feim_eval_unitOpenBox (h := h) (htilde_one 1 (one_mem_openPosOrthant ι)) x
    have hGx := hφ x hxo (1 - x) h1xo; rw [add_one_sub_eq_one x] at hGx
    have hpx := hφtilde_eq x hxo; have hp1x := hφtilde_eq (1 - x) h1xo
    dsimp only [φtilde] at hpx hp1x
    have ha1 := ha_add hxo h1xo; rw [add_one_sub_eq_one x] at ha1; linarith

/-- **Non-projection, non-zero, non-one case of FEIM**: for finite `ι`, if `μ` is multiplicative
on `Real.unitOpenBox ι`, neither identically `0`, identically `1`, nor a projection, and `(μ, h)`
solves FEIM, then `h x = b * μ (1 - x) + c * μ x - b` on `Real.unitOpenBox ι` for some
`b, c : ℝ`. -/
theorem exists_linear_of_isFEIMOn_other {ι : Type*} [Finite ι] {μ h : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ)
    (hμ0 : ¬ (∀ x ∈ unitOpenBox ι, μ x = 0))
    (hnproj : ¬ IsProjectionOn (unitOpenBox ι) μ)
    (hμ1 : ¬ (∀ x ∈ unitOpenBox ι, μ x = 1)) (hH : IsFEIMOn μ h) :
    ∃ b c : ℝ, ∀ x ∈ unitOpenBox ι, h x = b * μ (1 - x) + c * μ x - b := by
  let μtilde := extendMultiplicative μ
  have htilde_mul :=
    isMultiplicativeOn_openPosOrthant_iff.mp (isMultiplicativeOn_extendMultiplicative hμ)
  have hnot_add : ¬ IsAdditiveOn (openPosOrthant ι) μtilde := by
    intro hadd; apply hnproj; intro x y hp
    have hx := hp.1.2.2.1; have hy := hp.1.2.2.2.1
    have hxy_a := hp.1.2.2.2.2; have hxy_m := hp.2.2.2.2.2
    have hxo := unitOpenBox_subset_openPosOrthant ι hx
    have hyo := unitOpenBox_subset_openPosOrthant ι hy
    rw [← extendMultiplicative_eq_of_mem_unitOpenBox hμ hxy_a,
      ← extendMultiplicative_eq_of_mem_unitOpenBox hμ hxy_m,
      ← extendMultiplicative_eq_of_mem_unitOpenBox hμ hx,
      ← extendMultiplicative_eq_of_mem_unitOpenBox hμ hy]
    exact ⟨hadd ⟨openPosOrthant_subset_posOrthant ι hxo, openPosOrthant_subset_posOrthant ι hyo,
      hxo, hyo, unitOpenBox_subset_openPosOrthant ι hxy_a⟩, htilde_mul hxo hyo⟩
  have hnt : ∃ t₁ ∈ openPosOrthant ι, ∃ t₂ ∈ openPosOrthant ι,
      μtilde (t₁ + t₂) ≠ μtilde t₁ + μtilde t₂ := by
    by_contra hall; push Not at hall
    exact hnot_add fun t₁ t₂ hp ↦ hall t₁ hp.2.2.1 t₂ hp.2.2.2.1
  obtain ⟨t₁, ht₁, t₂, ht₂, hneq⟩ := hnt
  obtain ⟨Gtilde, b₀, hG_coc, hG_hom, hh_eq⟩ := exists_shifted_cocycle_of_isFEIMOn hμ hμ0 hμ1 hH
  obtain ⟨φ, hφ⟩ := exists_cauchyDiff_of_isSymmetricCocycleOn_openPosOrthant hG_coc
  let A : (ι → ℝ) → (ι → ℝ) → ℝ := fun t u ↦ φ (t * u) - μtilde t * φ u
  have hA_add : ∀ ⦃t u v : ι → ℝ⦄, t ∈ openPosOrthant ι → u ∈ openPosOrthant ι →
      v ∈ openPosOrthant ι → A t (u + v) = A t u + A t v := fun t u v ht hu hv ↦ by
    have h1 := hφ (t * u) (mul_mem_openPosOrthant ht hu) (t * v) (mul_mem_openPosOrthant ht hv)
    have h2 := hφ u hu v hv; have h3 := hG_hom ht hu hv; rw [h1, h2] at h3
    dsimp only [A, μtilde]; rw [← mul_add t u v] at h3; linarith
  have hA_comm : ∀ ⦃s t u : ι → ℝ⦄, s ∈ openPosOrthant ι → t ∈ openPosOrthant ι →
      u ∈ openPosOrthant ι → A s (t * u) - μtilde t * A s u = A t (s * u) - μtilde s * A t u :=
    fun s t u _ _ _ ↦ by
      dsimp only [A]; rw [← mul_assoc s t u, ← mul_assoc t s u, mul_comm s t]; ring
  let B : (ι → ℝ) → ℝ := fun u ↦ A (t₁ + t₂) u - A t₁ u - A t₂ u
  have hB_add : ∀ ⦃u v : ι → ℝ⦄, u ∈ openPosOrthant ι → v ∈ openPosOrthant ι →
      B (u + v) = B u + B v := fun u v hu hv ↦ by
    dsimp only [B]
    rw [hA_add (add_mem_openPosOrthant ht₁ ht₂) hu hv, hA_add ht₁ hu hv, hA_add ht₂ hu hv]; ring
  let k : ℝ := μtilde t₁ + μtilde t₂ - μtilde (t₁ + t₂)
  have hk0 : k ≠ 0 := sub_ne_zero.mpr hneq.symm
  let a : (ι → ℝ) → ℝ := fun u ↦ B u / k
  have ha_add : ∀ ⦃u v : ι → ℝ⦄, u ∈ openPosOrthant ι → v ∈ openPosOrthant ι →
      a (u + v) = a u + a v := fun u v hu hv ↦ by dsimp only [a]; rw [hB_add hu hv]; ring
  have hA_eq : ∀ ⦃s u : ι → ℝ⦄, s ∈ openPosOrthant ι → u ∈ openPosOrthant ι →
      A s u = a (s * u) - μtilde s * a u := fun s u hs hu ↦ by
    have hc1 := hA_comm hs ht₁ hu; have hc2 := hA_comm hs ht₂ hu
    have hc12 := hA_comm hs (add_mem_openPosOrthant ht₁ ht₂) hu; rw [add_mul] at hc12
    rw [hA_add hs (mul_mem_openPosOrthant ht₁ hu) (mul_mem_openPosOrthant ht₂ hu)] at hc12
    have hmul_k : k * A s u = B (s * u) - μtilde s * B u := by dsimp only [k, B]; linarith
    dsimp only [a]; field_simp [hk0]; linarith
  let d₁ : ℝ := φ 1 - a 1
  have hφ_eq : ∀ s ∈ openPosOrthant ι, φ s = a s + d₁ * μtilde s := fun s hs ↦ by
    have hAs := hA_eq hs (one_mem_openPosOrthant ι); dsimp only [A] at hAs; rw [mul_one] at hAs
    dsimp only [d₁]; linarith
  have hm1 : μtilde 1 = 1 := (extendMultiplicative_one_eq_one_of_ne_zero hμ hμ0).1
  refine ⟨d₁, d₁ + b₀, fun x hx ↦ ?_⟩
  have hxo := unitOpenBox_subset_openPosOrthant ι hx; have h1x := one_sub_mem_unitOpenBox hx
  have h1xo := unitOpenBox_subset_openPosOrthant ι h1x
  have hGx := hφ x hxo (1 - x) h1xo; rw [add_one_sub_eq_one x] at hGx
  have ha1 : a x + a (1 - x) = a 1 := by rw [← ha_add hxo h1xo, add_one_sub_eq_one x]
  rw [hh_eq x hx, hGx, hφ_eq x hxo, hφ_eq (1 - x) h1xo, hφ_eq 1 (one_mem_openPosOrthant ι), hm1]
  dsimp only [μtilde]
  rw [extendMultiplicative_eq_of_mem_unitOpenBox hμ hx,
    extendMultiplicative_eq_of_mem_unitOpenBox hμ h1x]
  linarith

end MainTheorems

section SymmetryAndClassification

/-- **Symmetric nonzero projection case of FEIM**: if `μ` is a nonzero projection on
`Real.unitOpenBox ι`, `(μ, h)` solves FEIM, and `h (1 - x) = h x` on `Real.unitOpenBox ι`, then
`h x = μ (1 - x) * l (1 - x) + μ x * l x` on `Real.unitOpenBox ι` for some logarithmic map `l`
on `Real.openPosOrthant ι`. -/
theorem exists_log_of_isFEIMOn_proj_sym {ι : Type*} [Finite ι] {μ h : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) (hproj : IsProjectionOn (unitOpenBox ι) μ)
    (hne : ∃ x ∈ unitOpenBox ι, μ x ≠ 0) (hH : IsFEIMOn μ h)
    (hsym : ∀ x ∈ unitOpenBox ι, h (1 - x) = h x) :
    ∃ l : (ι → ℝ) → ℝ, IsLogarithmicOn (openPosOrthant ι) l ∧
      ∀ x ∈ unitOpenBox ι, h x = μ (1 - x) * l (1 - x) + μ x * l x := by
  obtain ⟨l, c, hl, hh⟩ := exists_log_of_isFEIMOn_proj hμ hproj hne hH
  have hμ0 : ¬ (∀ x ∈ unitOpenBox ι, μ x = 0) := fun hz ↦
    let ⟨x, hx, hxn⟩ := hne; hxn (hz x hx)
  obtain ⟨i₀, hi₀⟩ := (isProjectionOn_unitOpenBox_iff.mp hproj).resolve_left hμ0
  let q : ι → ℝ := fun _ ↦ 1 / 4
  have hq : q ∈ unitOpenBox ι := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have h1q : 1 - q ∈ unitOpenBox ι := one_sub_mem_unitOpenBox hq
  have hsymq := hsym q hq
  rw [hh (1 - q) h1q, hh q hq, sub_sub_cancel] at hsymq
  have hμq : μ q = 1 / 4 := by rw [hi₀ q hq]
  have hμ1q : μ (1 - q) = 3 / 4 := by
    rw [hi₀ (1 - q) h1q]; simp only [Pi.sub_apply, Pi.one_apply, q]; norm_num
  rw [hμq, hμ1q] at hsymq
  have hc0 : c = 0 := by linarith
  refine ⟨l, hl, fun x hx ↦ ?_⟩
  rw [hh x hx, hc0, add_zero]

/-- **Symmetric constant-one case of FEIM**: if `μ ≡ 1` on `Real.unitOpenBox ι`, `(μ, h)` solves
FEIM, and `h (1 - x) = h x` on `Real.unitOpenBox ι`, then `h` is constant on
`Real.unitOpenBox ι`. -/
theorem exists_const_of_isFEIMOn_one_sym {ι : Type*} [Finite ι] {μ h : (ι → ℝ) → ℝ}
    (hμ1 : ∀ x ∈ unitOpenBox ι, μ x = 1) (hH : IsFEIMOn μ h)
    (hsym : ∀ x ∈ unitOpenBox ι, h (1 - x) = h x) :
    ∃ c : ℝ, ∀ x ∈ unitOpenBox ι, h x = c := by
  obtain ⟨l, c, hl, hh⟩ := exists_log_of_isFEIMOn_one hμ1 hH
  have hl_box : IsLogarithmicOn (unitOpenBox ι) l := by
    rw [isLogarithmicOn_unitOpenBox_iff]
    intro x y hx hy
    exact (isLogarithmicOn_openPosOrthant_iff.mp hl)
      (unitOpenBox_subset_openPosOrthant ι hx) (unitOpenBox_subset_openPosOrthant ι hy)
  have hl_sym : ∀ x ∈ unitOpenBox ι, l (1 - x) = l x := fun x hx ↦ by
    have heq := hsym x hx
    rw [hh (1 - x) (one_sub_mem_unitOpenBox hx), hh x hx, sub_sub_cancel] at heq
    linarith
  have hl0 := eq_zero_of_isLogarithmicOn_sym hl_box hl_sym
  exact ⟨c, fun x hx ↦ by rw [hh x hx, hl0 (1 - x) (one_sub_mem_unitOpenBox hx), zero_add]⟩

/-- **Symmetric non-projection, non-zero, non-one case of FEIM**: if `μ` is multiplicative on
`Real.unitOpenBox ι`, neither `0`, `1`, nor a projection, `(μ, h)` solves FEIM, and
`h (1 - x) = h x` on `Real.unitOpenBox ι`, then `h x = b * μ (1 - x) + b * μ x - b` on
`Real.unitOpenBox ι` for some `b : ℝ`. -/
theorem exists_linear_of_isFEIMOn_other_sym {ι : Type*} [Finite ι] {μ h : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ)
    (hμ0 : ¬ (∀ x ∈ unitOpenBox ι, μ x = 0))
    (hnproj : ¬ IsProjectionOn (unitOpenBox ι) μ)
    (hμ1 : ¬ (∀ x ∈ unitOpenBox ι, μ x = 1)) (hH : IsFEIMOn μ h)
    (hsym : ∀ x ∈ unitOpenBox ι, h (1 - x) = h x) :
    ∃ b : ℝ, ∀ x ∈ unitOpenBox ι, h x = b * μ (1 - x) + b * μ x - b := by
  obtain ⟨b, c, hh⟩ := exists_linear_of_isFEIMOn_other hμ hμ0 hnproj hμ1 hH
  have hnot_sym : ¬ (∀ x ∈ unitOpenBox ι, μ (1 - x) = μ x) := fun hms ↦ by
    rcases eq_zero_or_one_of_isMultiplicativeOn_sym hμ hms with h0 | h1
    · exact hμ0 h0
    · exact hμ1 h1
  push Not at hnot_sym
  obtain ⟨x₀, hx₀, hneq⟩ := hnot_sym
  have heq := hsym x₀ hx₀
  rw [hh (1 - x₀) (one_sub_mem_unitOpenBox hx₀), hh x₀ hx₀, sub_sub_cancel] at heq
  have hcb : (c - b) * (μ (1 - x₀) - μ x₀) = 0 := by linarith
  have hc_eq : c = b := sub_eq_zero.mp ((mul_eq_zero.mp hcb).resolve_right (sub_ne_zero.mpr hneq))
  refine ⟨b, fun x hx ↦ ?_⟩
  rw [hh x hx, hc_eq]

/-- **Symmetric solutions of FEIM**: for finite `ι`, if `μ` is multiplicative on
`Real.unitOpenBox ι`, `(μ, h)` solves FEIM, and `h (1 - x) = h x` on `Real.unitOpenBox ι`, then
`h` falls into one of the four symmetric forms corresponding to `μ ≡ 0`, nonzero projections,
`μ ≡ 1`, or other multiplicative weights. -/
theorem exists_eq_of_isFEIMOn_sym {ι : Type*} [Finite ι] {μ h : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) (hH : IsFEIMOn μ h)
    (hsym : ∀ x ∈ unitOpenBox ι, h (1 - x) = h x) :
    ((∀ x ∈ unitOpenBox ι, μ x = 0) ∧ ∃ c : ℝ, ∀ x ∈ unitOpenBox ι, h x = c) ∨
    (IsProjectionOn (unitOpenBox ι) μ ∧ (∃ x ∈ unitOpenBox ι, μ x ≠ 0) ∧
      ∃ l : (ι → ℝ) → ℝ, IsLogarithmicOn (openPosOrthant ι) l ∧
        ∀ x ∈ unitOpenBox ι, h x = μ (1 - x) * l (1 - x) + μ x * l x) ∨
    ((∀ x ∈ unitOpenBox ι, μ x = 1) ∧ ∃ c : ℝ, ∀ x ∈ unitOpenBox ι, h x = c) ∨
    (¬ (∀ x ∈ unitOpenBox ι, μ x = 0) ∧ ¬ IsProjectionOn (unitOpenBox ι) μ ∧
      ¬ (∀ x ∈ unitOpenBox ι, μ x = 1) ∧
      ∃ b : ℝ, ∀ x ∈ unitOpenBox ι, h x = b * μ (1 - x) + b * μ x - b) := by
  by_cases hμ0 : ∀ x ∈ unitOpenBox ι, μ x = 0
  · exact Or.inl ⟨hμ0, exists_const_of_isFEIMOn_zero hμ0 hH⟩
  · by_cases hproj : IsProjectionOn (unitOpenBox ι) μ
    · have hne : ∃ x ∈ unitOpenBox ι, μ x ≠ 0 := by
        push Not at hμ0; exact hμ0
      exact Or.inr (Or.inl ⟨hproj, hne, exists_log_of_isFEIMOn_proj_sym hμ hproj hne hH hsym⟩)
    · by_cases hμ1 : ∀ x ∈ unitOpenBox ι, μ x = 1
      · exact Or.inr (Or.inr (Or.inl ⟨hμ1, exists_const_of_isFEIMOn_one_sym hμ1 hH hsym⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hμ0, hproj, hμ1,
          exists_linear_of_isFEIMOn_other_sym hμ hμ0 hproj hμ1 hH hsym⟩))

/-- **Complete algebraic characterization of FEIM solutions** for finite `ι` and multiplicative
`μ` on `Real.unitOpenBox ι` without regularity assumptions. -/
theorem isFEIMOn_iff_of_isMultiplicativeOn {ι : Type*} [Finite ι] {μ h : (ι → ℝ) → ℝ}
    (hμ : IsMultiplicativeOn (unitOpenBox ι) μ) :
    IsFEIMOn μ h ↔
      ((∀ x ∈ unitOpenBox ι, μ x = 0) ∧ ∃ c : ℝ, ∀ x ∈ unitOpenBox ι, h x = c) ∨
      (IsProjectionOn (unitOpenBox ι) μ ∧ (∃ x ∈ unitOpenBox ι, μ x ≠ 0) ∧
        ∃ (l : (ι → ℝ) → ℝ) (c : ℝ), IsLogarithmicOn (openPosOrthant ι) l ∧
          ∀ x ∈ unitOpenBox ι, h x = μ (1 - x) * l (1 - x) + μ x * (l x + c)) ∨
      ((∀ x ∈ unitOpenBox ι, μ x = 1) ∧
        ∃ (l : (ι → ℝ) → ℝ) (c : ℝ), IsLogarithmicOn (openPosOrthant ι) l ∧
          ∀ x ∈ unitOpenBox ι, h x = l (1 - x) + c) ∨
      (¬ (∀ x ∈ unitOpenBox ι, μ x = 0) ∧ ¬ IsProjectionOn (unitOpenBox ι) μ ∧
        ¬ (∀ x ∈ unitOpenBox ι, μ x = 1) ∧
        ∃ b c : ℝ, ∀ x ∈ unitOpenBox ι, h x = b * μ (1 - x) + c * μ x - b) := by
  constructor
  · intro hH
    by_cases hμ0 : ∀ x ∈ unitOpenBox ι, μ x = 0
    · exact Or.inl ⟨hμ0, exists_const_of_isFEIMOn_zero hμ0 hH⟩
    · by_cases hproj : IsProjectionOn (unitOpenBox ι) μ
      · have hne : ∃ x ∈ unitOpenBox ι, μ x ≠ 0 := by push Not at hμ0; exact hμ0
        exact Or.inr (Or.inl ⟨hproj, hne, exists_log_of_isFEIMOn_proj hμ hproj hne hH⟩)
      · by_cases hμ1 : ∀ x ∈ unitOpenBox ι, μ x = 1
        · exact Or.inr (Or.inr (Or.inl ⟨hμ1, exists_log_of_isFEIMOn_one hμ1 hH⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hμ0, hproj, hμ1,
            exists_linear_of_isFEIMOn_other hμ hμ0 hproj hμ1 hH⟩))
  · rintro (⟨hμ0, c, hh⟩ | ⟨hproj, _, l, c, hl, hh⟩ | ⟨hμ1, l, c, hl, hh⟩ | ⟨_, _, _, b, c, hh⟩)
    · exact (isFEIMOn_congr (fun _ _ ↦ rfl) hh).mpr (isFEIMOn_const_of_eq_zero hμ0 c)
    · exact (isFEIMOn_congr (fun _ _ ↦ rfl) hh).mpr (isFEIMOn_of_isProjectionOn hproj hl c)
    · exact (isFEIMOn_congr (fun _ _ ↦ rfl) hh).mpr (isFEIMOn_of_eq_one hμ1 hl c)
    · exact (isFEIMOn_congr (fun _ _ ↦ rfl) hh).mpr (isFEIMOn_of_isMultiplicativeOn hμ b c)

end SymmetryAndClassification

end Real
