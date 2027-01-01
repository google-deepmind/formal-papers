module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Data.ZMod.Basic

/-!
# Metric Cotype, Optimal Scaling, Moment Variants, and Obstructions

Foundational metric cotype theory in the sense of Mendel and Naor (2008):

1. **Ternary and antipodal discrete-torus shifts**: `PaperLib.Metric.metricCotypeTernaryShift` and
   `PaperLib.Metric.metricCotypeAntipodalShift` on `Fin n → ZMod m`.
2. **Metric cotype at scale `(n, m)` and globally**: `PaperLib.Metric.HasMetricCotypeAt`,
   `PaperLib.Metric.HasMetricCotype`, and the optimal metric cotype constant
   `PaperLib.Metric.metricCotypeConst` in `ℝ≥0∞`, together with constant monotonicity.
3. **Optimal scaling parameter and moment variants**: `PaperLib.Metric.metricCotypeScale`
   (`m_q(ℳ; n, Γ)`), `PaperLib.Metric.HasMetricCotypeMomentAt`,
   `PaperLib.Metric.metricCotypeMomentScale` (`m_q^{(p)}(ℳ; n, Γ)`), the coincidence
   `m_q^{(q)} = m_q` (`PaperLib.Metric.metricCotypeMomentScale_self`), and
   `PaperLib.Metric.HasSharpMetricCotype`.
   The moment-separated formula extends the parameter range of Mendel--Naor (2008),
   Definition 1.3 (`1 ≤ p ≤ q`), to `0 < p ≤ q`. Ordinary metric cotype (Definition 1.1)
   already allows `q > 0`.
4. **Isometric and bi-Lipschitz transport**: invariance and quantitative distortion under isometric
   embeddings and bi-Lipschitz maps.
5. **Mendel--Naor two-point test lower bound**: quantitative lower bounds on `Γ` and
   `metricCotypeScale` for any pseudometric space containing two points at positive distance.
6. **Non-vacuity positive and negative witnesses**: `Subsingleton` spaces (`Γ = 0`), the universal
   `n = 1, m = 2` bound (`hasMetricCotypeAt_one`), and failure of finite metric cotype on
   `ℓ_∞(ℕ, ℝ)` (`not_hasMetricCotype_lp_top`) via the cyclic sawtooth embedding.

## Main declarations

- `PaperLib.Metric.metricCotypeTernaryShift`, `PaperLib.Metric.metricCotypeAntipodalShift`.
- `PaperLib.Metric.HasMetricCotypeAt`, `PaperLib.Metric.hasMetricCotypeAt_iff`,
  `PaperLib.Metric.HasMetricCotypeAt.mk'`, `PaperLib.Metric.HasMetricCotypeAt.ineq`,
  `PaperLib.Metric.HasMetricCotypeAt.mono_const`.
- `PaperLib.Metric.HasMetricCotype`, `PaperLib.Metric.HasMetricCotype.mono_const`,
  `PaperLib.Metric.metricCotypeConst`.
- `PaperLib.Metric.metricCotypeScale`, `PaperLib.Metric.metricCotypeScale_eq_top_iff`,
  `PaperLib.Metric.metricCotypeScale_le`, `PaperLib.Metric.le_metricCotypeScale_iff`,
  `PaperLib.Metric.exists_hasMetricCotypeAt_of_metricCotypeScale_eq_coe`,
  `PaperLib.Metric.exists_hasMetricCotypeAt_of_metricCotypeScale_ne_top`,
  `PaperLib.Metric.metricCotypeScale_antitone_const`.
- `PaperLib.Metric.HasMetricCotypeMomentAt`, `PaperLib.Metric.metricCotypeMomentScale`,
  `PaperLib.Metric.metricCotypeMomentScale_self`.
- `PaperLib.Metric.HasSharpMetricCotype`, `PaperLib.Metric.hasSharpMetricCotype_iff_scale_le`.
- `PaperLib.Metric.hasMetricCotypeAt_of_isometry`, `PaperLib.Metric.hasMetricCotype_of_isometry`,
  `PaperLib.Metric.metricCotypeScale_le_of_isometry`,
  `PaperLib.Metric.metricCotypeConst_le_of_isometry`,
  `PaperLib.Metric.hasSharpMetricCotype_of_isometry`,
  `PaperLib.Metric.hasMetricCotypeAt_of_biLipschitz`,
  `PaperLib.Metric.hasMetricCotype_of_biLipschitz`,
  `PaperLib.Metric.hasSharpMetricCotype_of_biLipschitz`.
- `PaperLib.Metric.HasMetricCotypeAt.const_pos_of_exists_dist_pos`,
  `PaperLib.Metric.HasMetricCotypeAt.natCast_le_of_exists_dist_pos`,
  `PaperLib.Metric.HasMetricCotypeAt.rpow_div_mul_le_of_exists_dist_pos`,
  `PaperLib.Metric.HasMetricCotypeAt.rpow_div_le_of_exists_dist_pos`,
  `PaperLib.Metric.HasMetricCotypeAt.rpow_div_le`,
  `PaperLib.Metric.ceil_rpow_div_le_metricCotypeScale_of_exists_dist_pos`,
  `PaperLib.Metric.ceil_rpow_div_le_metricCotypeScale`.
- `PaperLib.Metric.hasMetricCotype_of_subsingleton`,
  `PaperLib.Metric.hasSharpMetricCotype_of_subsingleton`,
  `PaperLib.Metric.metricCotypeConst_eq_zero_of_subsingleton`,
  `PaperLib.Metric.hasMetricCotypeAt_one`, `PaperLib.Metric.metricCotypeScale_one_two_le`,
  `PaperLib.Metric.not_hasMetricCotype_lp_top`, `PaperLib.Metric.metricCotypeConst_lp_top_eq_top`,
  `PaperLib.Metric.not_hasSharpMetricCotype_lp_top`.

## References

* Manor Mendel and Assaf Naor, *Metric cotype*, Annals of Mathematics 168 (2008), 247–298,
  DOI: 10.4007/annals.2008.168.247.
* Yong Jiao, Sijie Luo, Lian Wu, *The Sharp Scale Inequality for the Schatten Trace Class*,
  arXiv:2610.21445 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped BigOperators ENNReal NNReal

namespace PaperLib.Metric

/-! ### 1. Shifts on discrete tori and metric cotype definitions -/

section Definitions

/-- Ternary shift `(x, ε) ↦ x + ε` on the discrete torus `Fin n → ZMod m` for
`ε : Fin n → ({-1, 0, 1} : Finset ℤ)`. -/
def metricCotypeTernaryShift {n m : ℕ} (x : Fin n → ZMod m)
    (ε : Fin n → ({-1, 0, 1} : Finset ℤ)) : Fin n → ZMod m :=
  fun j ↦ x j + ((ε j : ℤ) : ZMod m)

/-- Definitional expansion of `PaperLib.Metric.metricCotypeTernaryShift`. -/
theorem metricCotypeTernaryShift_def {n m : ℕ} (x : Fin n → ZMod m)
    (ε : Fin n → ({-1, 0, 1} : Finset ℤ)) :
    metricCotypeTernaryShift x ε = fun j ↦ x j + ((ε j : ℤ) : ZMod m) :=
  by rfl

/-- Coordinate evaluation of `PaperLib.Metric.metricCotypeTernaryShift`. -/
@[simp]
theorem metricCotypeTernaryShift_apply {n m : ℕ} (x : Fin n → ZMod m)
    (ε : Fin n → ({-1, 0, 1} : Finset ℤ)) (j : Fin n) :
    metricCotypeTernaryShift x ε j = x j + ((ε j : ℤ) : ZMod m) :=
  by rfl

/-- Antipodal coordinate shift `⌊m / 2⌋ · e_j` in `Fin n → ZMod m`. -/
def metricCotypeAntipodalShift {n m : ℕ} (j : Fin n) : Fin n → ZMod m :=
  Pi.single j ((m / 2 : ℕ) : ZMod m)

/-- Definitional expansion of `PaperLib.Metric.metricCotypeAntipodalShift`. -/
theorem metricCotypeAntipodalShift_def {n m : ℕ} (j : Fin n) :
    (metricCotypeAntipodalShift j : Fin n → ZMod m) = Pi.single j ((m / 2 : ℕ) : ZMod m) :=
  by rfl

/-- Coordinate evaluation of `PaperLib.Metric.metricCotypeAntipodalShift`. -/
@[simp]
theorem metricCotypeAntipodalShift_apply {n m : ℕ} (j i : Fin n) :
    (metricCotypeAntipodalShift j : Fin n → ZMod m) i =
      if i = j then ((m / 2 : ℕ) : ZMod m) else 0 :=
  Pi.single_apply _ _ _

/-- A pseudometric space `ℳ` has *metric cotype `q` with constant `Γ` at dimension `n` and
even side length `m`* if `1 ≤ n`, `2 ≤ m`, `Even m`, `0 < q`, `0 ≤ Γ`, and every map
`f : (Fin n → ZMod m) → ℳ` satisfies the Mendel--Naor discrete-torus cotype inequality. -/
def HasMetricCotypeAt (ℳ : Type*) [PseudoMetricSpace ℳ] (q Γ : ℝ) (n m : ℕ) : Prop :=
  1 ≤ n ∧ 2 ≤ m ∧ Even m ∧ 0 < q ∧ 0 ≤ Γ ∧ ∃ _ : NeZero m,
    ∀ f : (Fin n → ZMod m) → ℳ,
      ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
          dist (f (x + metricCotypeAntipodalShift j)) (f x) ^ q ≤
        Γ ^ q * (m : ℝ) ^ q *
          𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
            dist (f (metricCotypeTernaryShift p.1 p.2)) (f p.1) ^ q

/-- Definitional expansion of `PaperLib.Metric.HasMetricCotypeAt`. -/
theorem hasMetricCotypeAt_def (ℳ : Type*) [PseudoMetricSpace ℳ] (q Γ : ℝ) (n m : ℕ) :
    HasMetricCotypeAt ℳ q Γ n m =
      (1 ≤ n ∧ 2 ≤ m ∧ Even m ∧ 0 < q ∧ 0 ≤ Γ ∧ ∃ _ : NeZero m,
        ∀ f : (Fin n → ZMod m) → ℳ,
          ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
              dist (f (x + metricCotypeAntipodalShift j)) (f x) ^ q ≤
            Γ ^ q * (m : ℝ) ^ q *
              𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
                dist (f (metricCotypeTernaryShift p.1 p.2)) (f p.1) ^ q) :=
  by rfl

section AtAPI

variable {ℳ : Type*} [PseudoMetricSpace ℳ] {q Γ : ℝ} {n m : ℕ}

/-- Characterization of `PaperLib.Metric.HasMetricCotypeAt` when `[NeZero m]` is in scope. -/
theorem hasMetricCotypeAt_iff [NeZero m] :
    HasMetricCotypeAt ℳ q Γ n m ↔
      1 ≤ n ∧ 2 ≤ m ∧ Even m ∧ 0 < q ∧ 0 ≤ Γ ∧
        ∀ f : (Fin n → ZMod m) → ℳ,
          ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
              dist (f (x + metricCotypeAntipodalShift j)) (f x) ^ q ≤
            Γ ^ q * (m : ℝ) ^ q *
              𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
                dist (f (metricCotypeTernaryShift p.1 p.2)) (f p.1) ^ q :=
  ⟨fun ⟨hn, hm, heven, hq, hΓ, _, hf⟩ ↦ ⟨hn, hm, heven, hq, hΓ, hf⟩,
   fun ⟨hn, hm, heven, hq, hΓ, hf⟩ ↦ ⟨hn, hm, heven, hq, hΓ, ⟨inferInstance, hf⟩⟩⟩

/-- Constructor for `PaperLib.Metric.HasMetricCotypeAt` with `[NeZero m]` in the typeclass
context. -/
theorem HasMetricCotypeAt.mk' [NeZero m] (hn : 1 ≤ n) (hm : 2 ≤ m) (hm_even : Even m)
    (hq : 0 < q) (hΓ : 0 ≤ Γ)
    (hf : ∀ f : (Fin n → ZMod m) → ℳ,
      ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
          dist (f (x + metricCotypeAntipodalShift j)) (f x) ^ q ≤
        Γ ^ q * (m : ℝ) ^ q *
          𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
            dist (f (metricCotypeTernaryShift p.1 p.2)) (f p.1) ^ q) :
    HasMetricCotypeAt ℳ q Γ n m :=
  hasMetricCotypeAt_iff.2 ⟨hn, hm, hm_even, hq, hΓ, hf⟩

/-- Dimension lower bound `1 ≤ n` from `PaperLib.Metric.HasMetricCotypeAt`. -/
theorem HasMetricCotypeAt.one_le (h : HasMetricCotypeAt ℳ q Γ n m) : 1 ≤ n := h.1

/-- Side-length lower bound `2 ≤ m` from `PaperLib.Metric.HasMetricCotypeAt`. -/
theorem HasMetricCotypeAt.two_le (h : HasMetricCotypeAt ℳ q Γ n m) : 2 ≤ m := h.2.1

/-- Evenness of the side length `m` from `PaperLib.Metric.HasMetricCotypeAt`. -/
theorem HasMetricCotypeAt.even (h : HasMetricCotypeAt ℳ q Γ n m) : Even m := h.2.2.1

/-- Positivity of the exponent `q` from `PaperLib.Metric.HasMetricCotypeAt`. -/
theorem HasMetricCotypeAt.q_pos (h : HasMetricCotypeAt ℳ q Γ n m) : 0 < q := h.2.2.2.1

/-- Nonnegativity of the constant `Γ` from `PaperLib.Metric.HasMetricCotypeAt`. -/
theorem HasMetricCotypeAt.const_nonneg (h : HasMetricCotypeAt ℳ q Γ n m) : 0 ≤ Γ := h.2.2.2.2.1

/-- `NeZero m` witness extracted from `PaperLib.Metric.HasMetricCotypeAt`. -/
theorem HasMetricCotypeAt.neZero (h : HasMetricCotypeAt ℳ q Γ n m) : NeZero m :=
  ⟨by have := h.two_le; omega⟩

/-- Elimination of the defining discrete-torus inequality from
`PaperLib.Metric.HasMetricCotypeAt`. -/
theorem HasMetricCotypeAt.ineq [NeZero m] (h : HasMetricCotypeAt ℳ q Γ n m)
    (f : (Fin n → ZMod m) → ℳ) :
    ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
        dist (f (x + metricCotypeAntipodalShift j)) (f x) ^ q ≤
      Γ ^ q * (m : ℝ) ^ q *
        𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
          dist (f (metricCotypeTernaryShift p.1 p.2)) (f p.1) ^ q :=
  (hasMetricCotypeAt_iff.1 h).2.2.2.2.2 f

end AtAPI

/-- A pseudometric space `ℳ` has *metric cotype `q` with constant `Γ`* if `0 < q`, `0 ≤ Γ`, and
for every `n ≥ 1` there exists an even `m ≥ 2` witnessing
`PaperLib.Metric.HasMetricCotypeAt ℳ q Γ n m`. -/
def HasMetricCotype (ℳ : Type*) [PseudoMetricSpace ℳ] (q Γ : ℝ) : Prop :=
  0 < q ∧ 0 ≤ Γ ∧ ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, HasMetricCotypeAt ℳ q Γ n m

/-- Definitional expansion of `PaperLib.Metric.HasMetricCotype`. -/
theorem hasMetricCotype_def (ℳ : Type*) [PseudoMetricSpace ℳ] (q Γ : ℝ) :
    HasMetricCotype ℳ q Γ =
      (0 < q ∧ 0 ≤ Γ ∧ ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, HasMetricCotypeAt ℳ q Γ n m) :=
  by rfl

section CotypeAPI

variable {ℳ : Type*} [PseudoMetricSpace ℳ] {q Γ : ℝ}

/-- Logical characterization of `PaperLib.Metric.HasMetricCotype`. -/
theorem hasMetricCotype_iff :
    HasMetricCotype ℳ q Γ ↔
      0 < q ∧ 0 ≤ Γ ∧ ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, HasMetricCotypeAt ℳ q Γ n m :=
  Iff.rfl

/-- Positivity of the exponent `q` from `PaperLib.Metric.HasMetricCotype`. -/
theorem HasMetricCotype.q_pos (h : HasMetricCotype ℳ q Γ) : 0 < q := h.1

/-- Nonnegativity of the constant `Γ` from `PaperLib.Metric.HasMetricCotype`. -/
theorem HasMetricCotype.const_nonneg (h : HasMetricCotype ℳ q Γ) : 0 ≤ Γ := h.2.1

/-- Extraction of a witnessing scale `m` at any dimension `n ≥ 1`. -/
theorem HasMetricCotype.exists_at (h : HasMetricCotype ℳ q Γ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ m : ℕ, HasMetricCotypeAt ℳ q Γ n m :=
  h.2.2 n hn

end CotypeAPI

/-- The optimal metric cotype `q` constant `Γ_q(ℳ) ∈ [0, ∞]` of a pseudometric space `ℳ`. -/
def metricCotypeConst (ℳ : Type*) [PseudoMetricSpace ℳ] (q : ℝ) : ℝ≥0∞ :=
  ⨅ (Γ : ℝ≥0) (_ : HasMetricCotype ℳ q Γ), (Γ : ℝ≥0∞)

/-- Definitional expansion of `PaperLib.Metric.metricCotypeConst`. -/
theorem metricCotypeConst_def (ℳ : Type*) [PseudoMetricSpace ℳ] (q : ℝ) :
    metricCotypeConst ℳ q = ⨅ (Γ : ℝ≥0) (_ : HasMetricCotype ℳ q Γ), (Γ : ℝ≥0∞) :=
  by rfl

section ConstAPI

variable {ℳ : Type*} [PseudoMetricSpace ℳ] {q : ℝ}

/-- Upper bound on `PaperLib.Metric.metricCotypeConst` from an explicit `ℝ≥0` constant. -/
theorem metricCotypeConst_le {Γ : ℝ≥0} (h : HasMetricCotype ℳ q Γ) :
    metricCotypeConst ℳ q ≤ Γ :=
  iInf₂_le Γ h

/-- Upper bound on `PaperLib.Metric.metricCotypeConst` from an explicit `ℝ` constant. -/
theorem metricCotypeConst_le_ofReal {Γ : ℝ} (h : HasMetricCotype ℳ q Γ) :
    metricCotypeConst ℳ q ≤ ENNReal.ofReal Γ := by
  have hnn : ((Real.toNNReal Γ : ℝ≥0) : ℝ) = Γ := Real.coe_toNNReal Γ h.const_nonneg
  exact metricCotypeConst_le (hnn.symm ▸ h)

/-- `PaperLib.Metric.metricCotypeConst ℳ q = ⊤` if and only if no finite `Γ` witnesses
`PaperLib.Metric.HasMetricCotype ℳ q Γ`. -/
theorem metricCotypeConst_eq_top_iff :
    metricCotypeConst ℳ q = ⊤ ↔ ¬ ∃ Γ : ℝ, HasMetricCotype ℳ q Γ := by
  rw [metricCotypeConst_def]
  simp only [iInf_eq_top, ENNReal.coe_ne_top]
  constructor
  · rintro h ⟨Γ, hΓ⟩
    have hnn : ((Real.toNNReal Γ : ℝ≥0) : ℝ) = Γ := Real.coe_toNNReal Γ hΓ.const_nonneg
    exact h (Real.toNNReal Γ) (hnn.symm ▸ hΓ)
  · intro h Γ hΓ
    exact h ⟨Γ, hΓ⟩

/-- Extraction of a witnessing constant `< c` whenever
`PaperLib.Metric.metricCotypeConst ℳ q < c`. -/
theorem exists_hasMetricCotype_of_metricCotypeConst_lt {c : ℝ≥0∞}
    (hc : metricCotypeConst ℳ q < c) :
    ∃ Γ : ℝ≥0, (Γ : ℝ≥0∞) < c ∧ HasMetricCotype ℳ q Γ := by
  rw [metricCotypeConst_def] at hc
  simpa [iInf_lt_iff, and_comm] using hc

end ConstAPI

/-- The metric cotype scaling parameter `m_q(ℳ; n, Γ) ∈ ℕ∞`, defined as the smallest `m : ℕ`
witnessing `PaperLib.Metric.HasMetricCotypeAt ℳ q Γ n m` (or `⊤` if none exists). -/
def metricCotypeScale (ℳ : Type*) [PseudoMetricSpace ℳ] (q : ℝ) (n : ℕ) (Γ : ℝ) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : HasMetricCotypeAt ℳ q Γ n m), (m : ℕ∞)

/-- Definitional expansion of `PaperLib.Metric.metricCotypeScale`. -/
theorem metricCotypeScale_def (ℳ : Type*) [PseudoMetricSpace ℳ] (q : ℝ) (n : ℕ) (Γ : ℝ) :
    metricCotypeScale ℳ q n Γ = ⨅ (m : ℕ) (_ : HasMetricCotypeAt ℳ q Γ n m), (m : ℕ∞) :=
  by rfl

section ScaleAPI

variable {ℳ : Type*} [PseudoMetricSpace ℳ] {q Γ : ℝ} {n m : ℕ}

/-- `PaperLib.Metric.metricCotypeScale ℳ q n Γ = ⊤` if and only if no `m` witnesses
`PaperLib.Metric.HasMetricCotypeAt ℳ q Γ n m`. -/
theorem metricCotypeScale_eq_top_iff :
    metricCotypeScale ℳ q n Γ = ⊤ ↔ ¬ ∃ m : ℕ, HasMetricCotypeAt ℳ q Γ n m := by
  rw [metricCotypeScale_def]
  simp only [iInf_eq_top, ENat.natCast_ne_top, imp_false, not_exists]

/-- Upper bound `metricCotypeScale ℳ q n Γ ≤ m` from a witnessing
`PaperLib.Metric.HasMetricCotypeAt`. -/
theorem metricCotypeScale_le (h : HasMetricCotypeAt ℳ q Γ n m) :
    metricCotypeScale ℳ q n Γ ≤ m :=
  iInf₂_le m h

/-- Characterization of lower bounds `k ≤ metricCotypeScale ℳ q n Γ` in `ℕ∞`. -/
theorem le_metricCotypeScale_iff {k : ℕ∞} :
    k ≤ metricCotypeScale ℳ q n Γ ↔ ∀ m : ℕ, HasMetricCotypeAt ℳ q Γ n m → k ≤ m :=
  le_iInf₂_iff

/-- If `metricCotypeScale ℳ q n Γ = (m : ℕ∞)`, then the infimum is attained at `m`, so
`PaperLib.Metric.HasMetricCotypeAt ℳ q Γ n m` holds. -/
theorem exists_hasMetricCotypeAt_of_metricCotypeScale_eq_coe
    (h : metricCotypeScale ℳ q n Γ = (m : ℕ∞)) :
    HasMetricCotypeAt ℳ q Γ n m := by
  classical
  have hex : ∃ k : ℕ, HasMetricCotypeAt ℳ q Γ n k := by
    by_contra hnone
    have htop := metricCotypeScale_eq_top_iff.2 hnone
    rw [h] at htop
    exact ENat.natCast_ne_top m htop
  let m₀ : ℕ := Nat.find hex
  have hm₀ : HasMetricCotypeAt ℳ q Γ n m₀ := Nat.find_spec hex
  have hle : metricCotypeScale ℳ q n Γ ≤ m₀ := metricCotypeScale_le hm₀
  have hge : (m₀ : ℕ∞) ≤ metricCotypeScale ℳ q n Γ :=
    le_metricCotypeScale_iff.2 fun k hk ↦ Nat.cast_le.2 (Nat.find_min' hex hk)
  have heq : (m₀ : ℕ∞) = (m : ℕ∞) := (le_antisymm hge hle).trans h
  exact ENat.natCast_inj.1 heq ▸ hm₀

/-- If `metricCotypeScale ℳ q n Γ ≠ ⊤`, then there exists `m : ℕ` attaining it. -/
theorem exists_hasMetricCotypeAt_of_metricCotypeScale_ne_top
    (h : metricCotypeScale ℳ q n Γ ≠ ⊤) :
    ∃ m : ℕ, HasMetricCotypeAt ℳ q Γ n m ∧ (m : ℕ∞) = metricCotypeScale ℳ q n Γ := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h
  exact ⟨m, exists_hasMetricCotypeAt_of_metricCotypeScale_eq_coe hm.symm, hm⟩

/-- Monotonicity of `PaperLib.Metric.HasMetricCotypeAt` in the constant `Γ`. -/
theorem HasMetricCotypeAt.mono_const {Γ₁ Γ₂ : ℝ} (h : HasMetricCotypeAt ℳ q Γ₁ n m)
    (hΓ : Γ₁ ≤ Γ₂) : HasMetricCotypeAt ℳ q Γ₂ n m := by
  have hm_nz : NeZero m := h.neZero
  refine HasMetricCotypeAt.mk' h.one_le h.two_le h.even h.q_pos (h.const_nonneg.trans hΓ)
    fun f ↦ ?_
  refine (h.ineq f).trans ?_
  have hrhs_nn :
      0 ≤ 𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
        dist (f (metricCotypeTernaryShift p.1 p.2)) (f p.1) ^ q :=
    expect_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _
  have hpow : Γ₁ ^ q ≤ Γ₂ ^ q := Real.rpow_le_rpow h.const_nonneg hΓ h.q_pos.le
  gcongr

/-- Monotonicity of `PaperLib.Metric.HasMetricCotype` in the constant `Γ`. -/
theorem HasMetricCotype.mono_const {Γ₁ Γ₂ : ℝ} (h : HasMetricCotype ℳ q Γ₁)
    (hΓ : Γ₁ ≤ Γ₂) : HasMetricCotype ℳ q Γ₂ :=
  ⟨h.q_pos, h.const_nonneg.trans hΓ, fun _ hn ↦
    let ⟨m, hm⟩ := h.exists_at hn
    ⟨m, hm.mono_const hΓ⟩⟩

/-- `PaperLib.Metric.metricCotypeScale ℳ q n` is antitone in the constant `Γ`. -/
theorem metricCotypeScale_antitone_const :
    Antitone (metricCotypeScale ℳ q n) :=
  fun _ _ hΓ ↦ le_metricCotypeScale_iff.2 fun _ hm ↦ metricCotypeScale_le (hm.mono_const hΓ)

end ScaleAPI

/-! ### 2. Moment-separated metric cotype and sharp metric cotype -/

/-- A pseudometric space `ℳ` has *`(q, p)`-moment metric cotype with constant `Γ` at dimension `n`
and even side length `m`* (`0 < p ≤ q`) if every `f : (Fin n → ZMod m) → ℳ` satisfies the
moment-separated Mendel--Naor inequality with prefactor `Γ ^ p * m ^ p * n ^ (1 - p / q)`.
This is an extension of Mendel--Naor (2008), Definition 1.3,
which assumes `1 ≤ p ≤ q`, to all `0 < p ≤ q`. -/
def HasMetricCotypeMomentAt (ℳ : Type*) [PseudoMetricSpace ℳ] (q p Γ : ℝ) (n m : ℕ) : Prop :=
  1 ≤ n ∧ 2 ≤ m ∧ Even m ∧ 0 < p ∧ p ≤ q ∧ 0 ≤ Γ ∧ ∃ _ : NeZero m,
    ∀ f : (Fin n → ZMod m) → ℳ,
      ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
          dist (f (x + metricCotypeAntipodalShift j)) (f x) ^ p ≤
        Γ ^ p * (m : ℝ) ^ p * (n : ℝ) ^ (1 - p / q) *
          𝔼 r : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
            dist (f (metricCotypeTernaryShift r.1 r.2)) (f r.1) ^ p

/-- Definitional expansion of `PaperLib.Metric.HasMetricCotypeMomentAt`. -/
theorem hasMetricCotypeMomentAt_def (ℳ : Type*) [PseudoMetricSpace ℳ] (q p Γ : ℝ) (n m : ℕ) :
    HasMetricCotypeMomentAt ℳ q p Γ n m =
      (1 ≤ n ∧ 2 ≤ m ∧ Even m ∧ 0 < p ∧ p ≤ q ∧ 0 ≤ Γ ∧ ∃ _ : NeZero m,
        ∀ f : (Fin n → ZMod m) → ℳ,
          ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
              dist (f (x + metricCotypeAntipodalShift j)) (f x) ^ p ≤
            Γ ^ p * (m : ℝ) ^ p * (n : ℝ) ^ (1 - p / q) *
              𝔼 r : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
                dist (f (metricCotypeTernaryShift r.1 r.2)) (f r.1) ^ p) :=
  by rfl

/-- The moment-separated metric cotype scaling parameter `m_q^{(p)}(ℳ; n, Γ) ∈ ℕ∞`. -/
def metricCotypeMomentScale (ℳ : Type*) [PseudoMetricSpace ℳ]
    (q p : ℝ) (n : ℕ) (Γ : ℝ) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : HasMetricCotypeMomentAt ℳ q p Γ n m), (m : ℕ∞)

/-- Definitional expansion of `PaperLib.Metric.metricCotypeMomentScale`. -/
theorem metricCotypeMomentScale_def (ℳ : Type*) [PseudoMetricSpace ℳ]
    (q p : ℝ) (n : ℕ) (Γ : ℝ) :
    metricCotypeMomentScale ℳ q p n Γ =
      ⨅ (m : ℕ) (_ : HasMetricCotypeMomentAt ℳ q p Γ n m), (m : ℕ∞) :=
  by rfl

section MomentAPI

variable {ℳ : Type*} [PseudoMetricSpace ℳ] {q p Γ : ℝ} {n m : ℕ}

/-- Characterization of `PaperLib.Metric.HasMetricCotypeMomentAt` when `[NeZero m]` is in scope. -/
theorem hasMetricCotypeMomentAt_iff [NeZero m] :
    HasMetricCotypeMomentAt ℳ q p Γ n m ↔
      1 ≤ n ∧ 2 ≤ m ∧ Even m ∧ 0 < p ∧ p ≤ q ∧ 0 ≤ Γ ∧
        ∀ f : (Fin n → ZMod m) → ℳ,
          ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
              dist (f (x + metricCotypeAntipodalShift j)) (f x) ^ p ≤
            Γ ^ p * (m : ℝ) ^ p * (n : ℝ) ^ (1 - p / q) *
              𝔼 r : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
                dist (f (metricCotypeTernaryShift r.1 r.2)) (f r.1) ^ p :=
  ⟨fun ⟨hn, hm, heven, hp, hpq, hΓ, _, hf⟩ ↦ ⟨hn, hm, heven, hp, hpq, hΓ, hf⟩,
   fun ⟨hn, hm, heven, hp, hpq, hΓ, hf⟩ ↦ ⟨hn, hm, heven, hp, hpq, hΓ, ⟨inferInstance, hf⟩⟩⟩

/-- When `p = q`, `PaperLib.Metric.HasMetricCotypeMomentAt ℳ q q Γ n m` coincides with
`PaperLib.Metric.HasMetricCotypeAt ℳ q Γ n m`. -/
theorem hasMetricCotypeMomentAt_self :
    HasMetricCotypeMomentAt ℳ q q Γ n m ↔ HasMetricCotypeAt ℳ q Γ n m := by
  by_cases hq : 0 < q
  · have hpow : (n : ℝ) ^ (1 - q / q) = 1 := by
      rw [div_self hq.ne', sub_self, Real.rpow_zero]
    simp [hasMetricCotypeMomentAt_def, hasMetricCotypeAt_def, hq, hpow]
  · simp [hasMetricCotypeMomentAt_def, hasMetricCotypeAt_def, hq]

/-- Monotonicity of `PaperLib.Metric.HasMetricCotypeMomentAt` in the constant `Γ`. -/
theorem HasMetricCotypeMomentAt.mono_const {Γ₁ Γ₂ : ℝ} (h : HasMetricCotypeMomentAt ℳ q p Γ₁ n m)
    (hΓ : Γ₁ ≤ Γ₂) : HasMetricCotypeMomentAt ℳ q p Γ₂ n m := by
  obtain ⟨hn, hm, heven, hp, hpq, hΓ₁, inst, hf⟩ := h
  refine ⟨hn, hm, heven, hp, hpq, hΓ₁.trans hΓ, ⟨inst, fun f ↦ (hf f).trans ?_⟩⟩
  have hpow : Γ₁ ^ p ≤ Γ₂ ^ p := Real.rpow_le_rpow hΓ₁ hΓ hp.le
  have hrhs_nn :
      0 ≤ 𝔼 r : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
        dist (f (metricCotypeTernaryShift r.1 r.2)) (f r.1) ^ p :=
    expect_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _
  gcongr

/-- `PaperLib.Metric.metricCotypeMomentScale ℳ q p n Γ = ⊤` iff no `m` witnesses
`PaperLib.Metric.HasMetricCotypeMomentAt ℳ q p Γ n m`. -/
theorem metricCotypeMomentScale_eq_top_iff :
    metricCotypeMomentScale ℳ q p n Γ = ⊤ ↔ ¬ ∃ m : ℕ, HasMetricCotypeMomentAt ℳ q p Γ n m := by
  rw [metricCotypeMomentScale_def]
  simp only [iInf_eq_top, ENat.natCast_ne_top, imp_false, not_exists]

/-- Upper bound `metricCotypeMomentScale ℳ q p n Γ ≤ m` from
`PaperLib.Metric.HasMetricCotypeMomentAt`. -/
theorem metricCotypeMomentScale_le (h : HasMetricCotypeMomentAt ℳ q p Γ n m) :
    metricCotypeMomentScale ℳ q p n Γ ≤ m :=
  iInf₂_le m h

/-- Characterization of lower bounds `k ≤ metricCotypeMomentScale ℳ q p n Γ` in `ℕ∞`. -/
theorem le_metricCotypeMomentScale_iff {k : ℕ∞} :
    k ≤ metricCotypeMomentScale ℳ q p n Γ ↔
      ∀ m : ℕ, HasMetricCotypeMomentAt ℳ q p Γ n m → k ≤ m :=
  le_iInf₂_iff

/-- `PaperLib.Metric.metricCotypeMomentScale ℳ q p n` is antitone in the constant `Γ`. -/
theorem metricCotypeMomentScale_antitone_const :
    Antitone (metricCotypeMomentScale ℳ q p n) :=
  fun _ _ hΓ ↦ le_metricCotypeMomentScale_iff.2 fun _ hm ↦
    metricCotypeMomentScale_le (hm.mono_const hΓ)

end MomentAPI

/-- When `p = q`, `m_q^{(q)}(ℳ; n, Γ) = m_q(ℳ; n, Γ)`. -/
theorem metricCotypeMomentScale_self (ℳ : Type*) [PseudoMetricSpace ℳ]
    (q : ℝ) (n : ℕ) (Γ : ℝ) :
    metricCotypeMomentScale ℳ q q n Γ = metricCotypeScale ℳ q n Γ := by
  simp only [metricCotypeMomentScale_def, metricCotypeScale_def, hasMetricCotypeMomentAt_self]

/-- A pseudometric space `ℳ` has *sharp metric cotype `q`* (`0 < q`) if there exist constants
`Γ ≥ 0` and `K ≥ 0` such that for every `n ≥ 1`, some even `m ≥ 2` witnesses
`PaperLib.Metric.HasMetricCotypeAt ℳ q Γ n m` with optimal-order side length
`m ≤ K * n ^ (1 / q)`. -/
def HasSharpMetricCotype (ℳ : Type*) [PseudoMetricSpace ℳ] (q : ℝ) : Prop :=
  0 < q ∧ ∃ Γ ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
    ∃ m : ℕ, HasMetricCotypeAt ℳ q Γ n m ∧ (m : ℝ) ≤ K * (n : ℝ) ^ (1 / q)

/-- Definitional expansion of `PaperLib.Metric.HasSharpMetricCotype`. -/
theorem hasSharpMetricCotype_def (ℳ : Type*) [PseudoMetricSpace ℳ] (q : ℝ) :
    HasSharpMetricCotype ℳ q =
      (0 < q ∧ ∃ Γ ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        ∃ m : ℕ, HasMetricCotypeAt ℳ q Γ n m ∧ (m : ℝ) ≤ K * (n : ℝ) ^ (1 / q)) :=
  by rfl

section SharpAPI

variable {ℳ : Type*} [PseudoMetricSpace ℳ] {q : ℝ}

/-- Logical characterization of `PaperLib.Metric.HasSharpMetricCotype`. -/
theorem hasSharpMetricCotype_iff :
    HasSharpMetricCotype ℳ q ↔
      0 < q ∧ ∃ Γ ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        ∃ m : ℕ, HasMetricCotypeAt ℳ q Γ n m ∧ (m : ℝ) ≤ K * (n : ℝ) ^ (1 / q) :=
  Iff.rfl

/-- Characterization of `PaperLib.Metric.HasSharpMetricCotype` in terms of
`PaperLib.Metric.metricCotypeScale`. -/
theorem hasSharpMetricCotype_iff_scale_le :
    HasSharpMetricCotype ℳ q ↔
      0 < q ∧ ∃ Γ ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        metricCotypeScale ℳ q n Γ ≤ ⌊K * (n : ℝ) ^ (1 / q)⌋₊ := by
  refine and_congr_right fun _ ↦ exists_congr fun Γ ↦ and_congr_right fun _ ↦
    exists_congr fun K ↦ and_congr_right fun hK ↦ forall₂_congr fun n _ ↦ ?_
  have hRHS_nn : 0 ≤ K * (n : ℝ) ^ (1 / q) :=
    mul_nonneg hK (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  constructor
  · rintro ⟨m, hm, hmle⟩
    exact (metricCotypeScale_le hm).trans (Nat.cast_le.2 (Nat.le_floor hmle))
  · intro hle
    have hne : metricCotypeScale ℳ q n Γ ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    obtain ⟨m, hm, hmeq⟩ := exists_hasMetricCotypeAt_of_metricCotypeScale_ne_top hne
    refine ⟨m, hm, ?_⟩
    rw [← hmeq, Nat.cast_le] at hle
    exact (Nat.le_floor_iff hRHS_nn).1 hle

/-- Positivity of the exponent `q` from `PaperLib.Metric.HasSharpMetricCotype`. -/
theorem HasSharpMetricCotype.q_pos (h : HasSharpMetricCotype ℳ q) : 0 < q := h.1

/-- `PaperLib.Metric.HasSharpMetricCotype ℳ q` implies
`∃ Γ, PaperLib.Metric.HasMetricCotype ℳ q Γ`. -/
theorem HasSharpMetricCotype.exists_hasMetricCotype (h : HasSharpMetricCotype ℳ q) :
    ∃ Γ : ℝ, HasMetricCotype ℳ q Γ := by
  obtain ⟨hq, Γ, hΓ, K, _, hbound⟩ := h
  exact ⟨Γ, hq, hΓ, fun n hn ↦ let ⟨m, hm, _⟩ := hbound n hn; ⟨m, hm⟩⟩

/-- Every space with sharp metric cotype `q` has finite `PaperLib.Metric.metricCotypeConst ℳ q`. -/
theorem HasSharpMetricCotype.metricCotypeConst_lt_top (h : HasSharpMetricCotype ℳ q) :
    metricCotypeConst ℳ q < ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, metricCotypeConst_eq_top_iff, not_not]
  exact h.exists_hasMetricCotype

end SharpAPI

end Definitions

/-! ### 3. Isometric and bi-Lipschitz transport -/

section Transport

/-- Bi-Lipschitz transport of `PaperLib.Metric.HasMetricCotypeAt` into a subspace/domain: if
`φ : ℳ → 𝒩`
is `K₁`-antilipschitz and `K₂`-lipschitz, then `HasMetricCotypeAt 𝒩 q Γ n m` pulls back to
`HasMetricCotypeAt ℳ q ((K₁ : ℝ) * K₂ * Γ) n m`. -/
theorem hasMetricCotypeAt_of_biLipschitz {ℳ 𝒩 : Type*} [PseudoMetricSpace ℳ]
    [PseudoMetricSpace 𝒩] {φ : ℳ → 𝒩} {K₁ K₂ : ℝ≥0}
    (h₁ : AntilipschitzWith K₁ φ) (h₂ : LipschitzWith K₂ φ) {q Γ : ℝ} {n m : ℕ}
    (h : HasMetricCotypeAt 𝒩 q Γ n m) :
    HasMetricCotypeAt ℳ q ((K₁ : ℝ) * K₂ * Γ) n m := by
  have hm_nz : NeZero m := h.neZero
  have hΓ_nn : 0 ≤ (K₁ : ℝ) * K₂ * Γ :=
    mul_nonneg (mul_nonneg K₁.coe_nonneg K₂.coe_nonneg) h.const_nonneg
  refine HasMetricCotypeAt.mk' h.one_le h.two_le h.even h.q_pos hΓ_nn fun f ↦ ?_
  have h_anti (a b : Fin n → ZMod m) :
      dist (f a) (f b) ^ q ≤ (K₁ : ℝ) ^ q * dist (φ (f a)) (φ (f b)) ^ q := by
    have hd : dist (f a) (f b) ≤ (K₁ : ℝ) * dist (φ (f a)) (φ (f b)) :=
      h₁.le_mul_dist (f a) (f b)
    calc dist (f a) (f b) ^ q
        ≤ ((K₁ : ℝ) * dist (φ (f a)) (φ (f b))) ^ q :=
          Real.rpow_le_rpow dist_nonneg hd h.q_pos.le
      _ = (K₁ : ℝ) ^ q * dist (φ (f a)) (φ (f b)) ^ q :=
          Real.mul_rpow K₁.coe_nonneg dist_nonneg
  have h_lip (a b : Fin n → ZMod m) :
      dist (φ (f a)) (φ (f b)) ^ q ≤ (K₂ : ℝ) ^ q * dist (f a) (f b) ^ q := by
    have hd : dist (φ (f a)) (φ (f b)) ≤ (K₂ : ℝ) * dist (f a) (f b) :=
      h₂.dist_le_mul (f a) (f b)
    calc dist (φ (f a)) (φ (f b)) ^ q
        ≤ ((K₂ : ℝ) * dist (f a) (f b)) ^ q :=
          Real.rpow_le_rpow dist_nonneg hd h.q_pos.le
      _ = (K₂ : ℝ) ^ q * dist (f a) (f b) ^ q :=
          Real.mul_rpow K₂.coe_nonneg dist_nonneg
  set L₁ : ℝ := ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
    dist (f (x + metricCotypeAntipodalShift j)) (f x) ^ q
  set L₂ : ℝ := ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
    dist (φ (f (x + metricCotypeAntipodalShift j))) (φ (f x)) ^ q
  set R₁ : ℝ := 𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
    dist (f (metricCotypeTernaryShift p.1 p.2)) (f p.1) ^ q
  set R₂ : ℝ := 𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
    dist (φ (f (metricCotypeTernaryShift p.1 p.2))) (φ (f p.1)) ^ q
  have hlhs : L₁ ≤ (K₁ : ℝ) ^ q * L₂ := by
    dsimp [L₁, L₂]
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    rw [mul_expect]
    exact expect_le_expect fun x _ ↦ h_anti _ _
  have hrhs : R₂ ≤ (K₂ : ℝ) ^ q * R₁ := by
    dsimp [R₁, R₂]
    rw [mul_expect]
    exact expect_le_expect fun p _ ↦ h_lip _ _
  have hineq : L₂ ≤ Γ ^ q * (m : ℝ) ^ q * R₂ := h.ineq (φ ∘ f)
  have hK₁q : 0 ≤ (K₁ : ℝ) ^ q := Real.rpow_nonneg K₁.coe_nonneg _
  have hΓm : 0 ≤ Γ ^ q * (m : ℝ) ^ q :=
    mul_nonneg (Real.rpow_nonneg h.const_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc L₁
      ≤ (K₁ : ℝ) ^ q * L₂ := hlhs
    _ ≤ (K₁ : ℝ) ^ q * (Γ ^ q * (m : ℝ) ^ q * R₂) :=
        mul_le_mul_of_nonneg_left hineq hK₁q
    _ ≤ (K₁ : ℝ) ^ q * (Γ ^ q * (m : ℝ) ^ q * ((K₂ : ℝ) ^ q * R₁)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrhs hΓm) hK₁q
    _ = ((K₁ : ℝ) * K₂ * Γ) ^ q * (m : ℝ) ^ q * R₁ := by
        rw [Real.mul_rpow (mul_nonneg K₁.coe_nonneg K₂.coe_nonneg) h.const_nonneg,
          Real.mul_rpow K₁.coe_nonneg K₂.coe_nonneg]
        ring

/-- Bi-Lipschitz transport of `PaperLib.Metric.HasMetricCotype`. -/
theorem hasMetricCotype_of_biLipschitz {ℳ 𝒩 : Type*} [PseudoMetricSpace ℳ]
    [PseudoMetricSpace 𝒩] {φ : ℳ → 𝒩} {K₁ K₂ : ℝ≥0}
    (h₁ : AntilipschitzWith K₁ φ) (h₂ : LipschitzWith K₂ φ) {q Γ : ℝ}
    (h : HasMetricCotype 𝒩 q Γ) :
    HasMetricCotype ℳ q ((K₁ : ℝ) * K₂ * Γ) :=
  ⟨h.q_pos, mul_nonneg (mul_nonneg K₁.coe_nonneg K₂.coe_nonneg) h.const_nonneg, fun _ hn ↦
    let ⟨m, hm⟩ := h.exists_at hn
    ⟨m, hasMetricCotypeAt_of_biLipschitz h₁ h₂ hm⟩⟩

/-- Bi-Lipschitz transport of `PaperLib.Metric.HasSharpMetricCotype` (preserving the scaling bound
`K * n ^ (1 / q)`). -/
theorem hasSharpMetricCotype_of_biLipschitz {ℳ 𝒩 : Type*} [PseudoMetricSpace ℳ]
    [PseudoMetricSpace 𝒩] {φ : ℳ → 𝒩} {K₁ K₂ : ℝ≥0}
    (h₁ : AntilipschitzWith K₁ φ) (h₂ : LipschitzWith K₂ φ) {q : ℝ}
    (h : HasSharpMetricCotype 𝒩 q) :
    HasSharpMetricCotype ℳ q := by
  obtain ⟨hq, Γ, hΓ, K, hK, hbound⟩ := h
  refine ⟨hq, (K₁ : ℝ) * K₂ * Γ,
    mul_nonneg (mul_nonneg K₁.coe_nonneg K₂.coe_nonneg) hΓ, K, hK, fun n hn ↦ ?_⟩
  obtain ⟨m, hm, hmle⟩ := hbound n hn
  exact ⟨m, hasMetricCotypeAt_of_biLipschitz h₁ h₂ hm, hmle⟩

/-- Bi-Lipschitz transport of `PaperLib.Metric.metricCotypeScale`. -/
theorem metricCotypeScale_le_of_biLipschitz {ℳ 𝒩 : Type*} [PseudoMetricSpace ℳ]
    [PseudoMetricSpace 𝒩] {φ : ℳ → 𝒩} {K₁ K₂ : ℝ≥0}
    (h₁ : AntilipschitzWith K₁ φ) (h₂ : LipschitzWith K₂ φ) (q : ℝ) (n : ℕ) (Γ : ℝ) :
    metricCotypeScale ℳ q n ((K₁ : ℝ) * K₂ * Γ) ≤ metricCotypeScale 𝒩 q n Γ :=
  le_metricCotypeScale_iff.2 fun _ hm ↦
    metricCotypeScale_le (hasMetricCotypeAt_of_biLipschitz h₁ h₂ hm)

/-- Bi-Lipschitz transport of `PaperLib.Metric.metricCotypeConst` for `q > 0`. -/
theorem metricCotypeConst_le_of_biLipschitz {ℳ 𝒩 : Type*} [PseudoMetricSpace ℳ]
    [PseudoMetricSpace 𝒩] {φ : ℳ → 𝒩} {K₁ K₂ : ℝ≥0}
    (h₁ : AntilipschitzWith K₁ φ) (h₂ : LipschitzWith K₂ φ) {q : ℝ} (hq : 0 < q) :
    metricCotypeConst ℳ q ≤ (K₁ : ℝ≥0∞) * K₂ * metricCotypeConst 𝒩 q := by
  by_cases hK : K₁ * K₂ = 0
  · have hdist0 (x y : ℳ) : dist x y = 0 := by
      have hd1 : dist x y ≤ (K₁ : ℝ) * dist (φ x) (φ y) := h₁.le_mul_dist x y
      have hd2 : dist (φ x) (φ y) ≤ (K₂ : ℝ) * dist x y := h₂.dist_le_mul x y
      have hmul : dist x y ≤ ((K₁ * K₂ : ℝ≥0) : ℝ) * dist x y := by
        calc dist x y ≤ (K₁ : ℝ) * dist (φ x) (φ y) := hd1
          _ ≤ (K₁ : ℝ) * ((K₂ : ℝ) * dist x y) :=
              mul_le_mul_of_nonneg_left hd2 K₁.coe_nonneg
          _ = ((K₁ * K₂ : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
      rw [hK, NNReal.coe_zero, zero_mul] at hmul
      exact le_antisymm hmul dist_nonneg
    have h0 : HasMetricCotype ℳ q (0 : ℝ≥0) := by
      refine ⟨hq, le_rfl, fun n hn ↦ ⟨2, ?_⟩⟩
      refine HasMetricCotypeAt.mk' hn le_rfl (by decide) hq le_rfl fun f ↦ ?_
      have hfq (a b : Fin n → ZMod 2) : dist (f a) (f b) ^ q = 0 := by
        rw [hdist0, Real.zero_rpow hq.ne']
      simp [hfq]
    exact (metricCotypeConst_le h0).trans (by simp)
  · have hK_ne : ((K₁ * K₂ : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hK
    have hK_top : ((K₁ * K₂ : ℝ≥0) : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    rw [← ENNReal.coe_mul, mul_comm ((K₁ * K₂ : ℝ≥0) : ℝ≥0∞),
      ← ENNReal.div_le_iff_le_mul (Or.inl hK_ne) (Or.inl hK_top)]
    conv_rhs => rw [metricCotypeConst_def]
    refine le_iInf₂ fun Γ hΓ ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl hK_ne) (Or.inl hK_top),
      mul_comm _ ((K₁ * K₂ : ℝ≥0) : ℝ≥0∞)]
    calc metricCotypeConst ℳ q
        ≤ ((K₁ * K₂ * Γ : ℝ≥0) : ℝ≥0∞) :=
          metricCotypeConst_le (by
            simpa [NNReal.coe_mul] using hasMetricCotype_of_biLipschitz h₁ h₂ hΓ)
      _ = ((K₁ * K₂ : ℝ≥0) : ℝ≥0∞) * Γ := by simp [ENNReal.coe_mul]

/-- Isometric transport of `PaperLib.Metric.HasMetricCotypeAt`. -/
theorem hasMetricCotypeAt_of_isometry {ℳ 𝒩 : Type*} [PseudoMetricSpace ℳ]
    [PseudoMetricSpace 𝒩] {φ : ℳ → 𝒩} (hφ : Isometry φ) {q Γ : ℝ} {n m : ℕ}
    (h : HasMetricCotypeAt 𝒩 q Γ n m) : HasMetricCotypeAt ℳ q Γ n m := by
  simpa using hasMetricCotypeAt_of_biLipschitz hφ.antilipschitzWith hφ.lipschitzWith h

/-- Isometric transport of `PaperLib.Metric.HasMetricCotype`. -/
theorem hasMetricCotype_of_isometry {ℳ 𝒩 : Type*} [PseudoMetricSpace ℳ]
    [PseudoMetricSpace 𝒩] {φ : ℳ → 𝒩} (hφ : Isometry φ) {q Γ : ℝ}
    (h : HasMetricCotype 𝒩 q Γ) : HasMetricCotype ℳ q Γ := by
  simpa using hasMetricCotype_of_biLipschitz hφ.antilipschitzWith hφ.lipschitzWith h

/-- Isometric embeddings do not increase the metric cotype scaling parameter
`PaperLib.Metric.metricCotypeScale`. -/
theorem metricCotypeScale_le_of_isometry {ℳ 𝒩 : Type*} [PseudoMetricSpace ℳ]
    [PseudoMetricSpace 𝒩] {φ : ℳ → 𝒩} (hφ : Isometry φ) (q : ℝ) (n : ℕ) (Γ : ℝ) :
    metricCotypeScale ℳ q n Γ ≤ metricCotypeScale 𝒩 q n Γ :=
  le_metricCotypeScale_iff.2 fun _ hm ↦ metricCotypeScale_le (hasMetricCotypeAt_of_isometry hφ hm)

/-- Isometric embeddings do not increase the optimal metric cotype constant
`PaperLib.Metric.metricCotypeConst`. -/
theorem metricCotypeConst_le_of_isometry {ℳ 𝒩 : Type*} [PseudoMetricSpace ℳ]
    [PseudoMetricSpace 𝒩] {φ : ℳ → 𝒩} (hφ : Isometry φ) (q : ℝ) :
    metricCotypeConst ℳ q ≤ metricCotypeConst 𝒩 q :=
  le_iInf₂ fun _ hΓ ↦ metricCotypeConst_le (hasMetricCotype_of_isometry hφ hΓ)

/-- Isometric transport of `PaperLib.Metric.HasSharpMetricCotype`. -/
theorem hasSharpMetricCotype_of_isometry {ℳ 𝒩 : Type*} [PseudoMetricSpace ℳ]
    [PseudoMetricSpace 𝒩] {φ : ℳ → 𝒩} (hφ : Isometry φ) {q : ℝ}
    (h : HasSharpMetricCotype 𝒩 q) : HasSharpMetricCotype ℳ q :=
  hasSharpMetricCotype_of_biLipschitz hφ.antilipschitzWith hφ.lipschitzWith h

end Transport

/-! ### 4. Mendel--Naor two-point test lower bound -/

section TwoPointLower

private lemma zmod_half_ne_zero {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    ((m / 2 : ℕ) : ZMod m) ≠ 0 := by
  obtain ⟨k, rfl⟩ := heven
  have hk_pos : 0 < k := by omega
  have hhalf : (k + k) / 2 = k := by omega
  rw [hhalf, ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hk_pos (by omega)

private lemma pi_single_half_ne_zero {n m : ℕ} (hm : 2 ≤ m) (heven : Even m) (j : Fin n) :
    Pi.single (M := fun _ ↦ ZMod m) j ((m / 2 : ℕ) : ZMod m) ≠ 0 := fun h ↦
  zmod_half_ne_zero hm heven (by simpa using congrFun h j)

private lemma intCast_ternary_eq_zero_iff {m : ℕ} (hm : 2 ≤ m)
    (c : ({-1, 0, 1} : Finset ℤ)) : ((c : ℤ) : ZMod m) = 0 ↔ (c : ℤ) = 0 := by
  rcases c with ⟨c, hc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · constructor
    · intro h
      have h1 : ((1 : ℕ) : ZMod m) = 0 := by
        calc ((1 : ℕ) : ZMod m) = -((-1 : ℤ) : ZMod m) := by norm_num
          _ = 0 := by rw [h, neg_zero]
      rw [ZMod.natCast_eq_zero_iff] at h1
      exact absurd h1 (Nat.not_dvd_of_pos_of_lt one_pos (by omega))
    · intro h; norm_num at h
  · simp
  · constructor
    · intro h
      have h1 : ((1 : ℕ) : ZMod m) = 0 := by simpa using h
      rw [ZMod.natCast_eq_zero_iff] at h1
      exact absurd h1 (Nat.not_dvd_of_pos_of_lt one_pos (by omega))
    · intro h; norm_num at h

private lemma expect_twoPointTest {n m : ℕ} [NeZero m] {ℳ : Type*} [PseudoMetricSpace ℳ]
    (a b : ℳ) {q : ℝ} (hq : 0 < q) (s : Fin n → ZMod m) (hs : s ≠ 0) :
    𝔼 x : Fin n → ZMod m,
        dist ((fun z : Fin n → ZMod m ↦ if z = 0 then a else b) (x + s))
          ((fun z : Fin n → ZMod m ↦ if z = 0 then a else b) x) ^ q =
      2 * dist a b ^ q / (m : ℝ) ^ n := by
  classical
  let f : (Fin n → ZMod m) → ℳ := fun z ↦ if z = 0 then a else b
  have h0_ne : (0 : Fin n → ZMod m) ≠ -s := fun h ↦ hs (neg_eq_zero.1 h.symm)
  have hsum_eq :
      ∑ x : Fin n → ZMod m, dist (f (x + s)) (f x) ^ q =
        dist (f (0 + s)) (f 0) ^ q + dist (f (-s + s)) (f (-s)) ^ q := by
    rw [← Finset.add_sum_erase univ (fun x ↦ dist (f (x + s)) (f x) ^ q) (mem_univ 0),
      ← Finset.add_sum_erase (univ.erase 0) (fun x ↦ dist (f (x + s)) (f x) ^ q)
        (mem_erase.2 ⟨h0_ne.symm, mem_univ (-s)⟩)]
    have hrest :
        ∑ x ∈ (univ.erase 0).erase (-s), dist (f (x + s)) (f x) ^ q = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx_neg : x ≠ -s := (mem_erase.1 hx).1
      have hx0 : x ≠ 0 := (mem_erase.1 (mem_erase.1 hx).2).1
      have hxs0 : x + s ≠ 0 := fun h ↦ hx_neg (eq_neg_of_add_eq_zero_left h)
      simp [f, hx0, hxs0, dist_self, Real.zero_rpow hq.ne']
    rw [hrest, add_zero]
  have hterm0 : dist (f (0 + s)) (f 0) ^ q = dist a b ^ q := by
    simp [f, hs, dist_comm]
  have hterm1 : dist (f (-s + s)) (f (-s)) ^ q = dist a b ^ q := by
    simp [f, h0_ne.symm]
  rw [Fintype.expect_eq_sum_div_card, hsum_eq, hterm0, hterm1, ← two_mul,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]

private lemma card_ternary_fun (n : ℕ) :
    Fintype.card (Fin n → ({-1, 0, 1} : Finset ℤ)) = 3 ^ n := by
  have hcard : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
  rw [Fintype.card_fun, Fintype.card_coe, hcard, Fintype.card_fin]

section TwoPointPseudo

variable {ℳ : Type*} [PseudoMetricSpace ℳ] {q Γ : ℝ} {n m : ℕ}

/-- Quantitative two-point test lower bound (`(n : ℝ) ≤ Γ ^ q * (m : ℝ) ^ q * (1 - 3⁻¹ ^ n)`):
whenever `ℳ` contains two points at strictly positive distance and `HasMetricCotypeAt ℳ q Γ n m`
holds, the scale and constant satisfy Mendel--Naor's two-point inequality. -/
theorem HasMetricCotypeAt.natCast_le_of_exists_dist_pos (hdist : ∃ a b : ℳ, 0 < dist a b)
    (h : HasMetricCotypeAt ℳ q Γ n m) :
    (n : ℝ) ≤ Γ ^ q * (m : ℝ) ^ q * (1 - (3 : ℝ)⁻¹ ^ n) := by
  classical
  obtain ⟨a, b, hab⟩ := hdist
  have hm_nz : NeZero m := h.neZero
  let f : (Fin n → ZMod m) → ℳ := fun z ↦ if z = 0 then a else b
  have hlhs :
      ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
          dist (f (x + metricCotypeAntipodalShift j)) (f x) ^ q =
        (n : ℝ) * (2 * dist a b ^ q / (m : ℝ) ^ n) := by
    have hterm (j : Fin n) :
        𝔼 x : Fin n → ZMod m,
            dist (f (x + metricCotypeAntipodalShift j)) (f x) ^ q =
          2 * dist a b ^ q / (m : ℝ) ^ n :=
      expect_twoPointTest a b h.q_pos (metricCotypeAntipodalShift j)
        (pi_single_half_ne_zero h.two_le h.even j)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let ε₀ : Fin n → ({-1, 0, 1} : Finset ℤ) := fun _ ↦ ⟨0, by simp⟩
  have hrhs :
      𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
          dist (f (metricCotypeTernaryShift p.1 p.2)) (f p.1) ^ q =
        (1 - (3 : ℝ)⁻¹ ^ n) * (2 * dist a b ^ q / (m : ℝ) ^ n) := by
    rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
    have hinner (ε : Fin n → ({-1, 0, 1} : Finset ℤ)) :
        𝔼 x : Fin n → ZMod m, dist (f (metricCotypeTernaryShift x ε)) (f x) ^ q =
          if ε = ε₀ then 0 else 2 * dist a b ^ q / (m : ℝ) ^ n := by
      let s : Fin n → ZMod m := fun j ↦ ((ε j : ℤ) : ZMod m)
      have hshift (x : Fin n → ZMod m) : metricCotypeTernaryShift x ε = x + s := rfl
      simp_rw [hshift]
      by_cases hε : ε = ε₀
      · subst hε
        have hs0 : s = 0 := funext fun j ↦ by simp [s, ε₀]
        simp [hs0, dist_self, Real.zero_rpow h.q_pos.ne']
      · have hs_ne : s ≠ 0 := fun hs0 ↦ hε <| funext fun j ↦ by
          have hj : ((ε j : ℤ) : ZMod m) = 0 := congrFun hs0 j
          exact Subtype.ext ((intCast_ternary_eq_zero_iff h.two_le (ε j)).1 hj)
        simp only [hε, ↓reduceIte]
        exact expect_twoPointTest a b h.q_pos s hs_ne
    simp_rw [hinner, Fintype.expect_eq_sum_div_card]
    rw [← Finset.add_sum_erase univ _ (mem_univ ε₀)]
    simp only [↓reduceIte, zero_add]
    have hsum_erase :
        ∑ ε ∈ univ.erase ε₀, (if ε = ε₀ then (0 : ℝ) else 2 * dist a b ^ q / (m : ℝ) ^ n) =
          (((3 ^ n - 1 : ℕ) : ℝ)) * (2 * dist a b ^ q / (m : ℝ) ^ n) := by
      have hcongr :
          ∑ ε ∈ univ.erase ε₀, (if ε = ε₀ then (0 : ℝ) else 2 * dist a b ^ q / (m : ℝ) ^ n) =
            ∑ _ε ∈ univ.erase ε₀, (2 * dist a b ^ q / (m : ℝ) ^ n) :=
        Finset.sum_congr rfl fun ε hε ↦ by simp only [(mem_erase.1 hε).1, ↓reduceIte]
      rw [hcongr, Finset.sum_const, card_erase_of_mem (mem_univ ε₀), card_univ,
        card_ternary_fun, nsmul_eq_mul]
    rw [hsum_erase, card_ternary_fun, Nat.cast_pow, Nat.cast_ofNat]
    have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    have hpow_ge : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
    rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hfrac : ((3 : ℝ) ^ n - 1) / (3 : ℝ) ^ n = 1 - (3 : ℝ)⁻¹ ^ n := by
      rw [inv_pow, sub_div, div_self h3pow_pos.ne', one_div]
    calc (((3 : ℝ) ^ n - 1) * (2 * dist a b ^ q / (m : ℝ) ^ n)) / (3 : ℝ) ^ n
        = (((3 : ℝ) ^ n - 1) / (3 : ℝ) ^ n) * (2 * dist a b ^ q / (m : ℝ) ^ n) := by ring
      _ = (1 - (3 : ℝ)⁻¹ ^ n) * (2 * dist a b ^ q / (m : ℝ) ^ n) := by rw [hfrac]
  have hineq := h.ineq f
  rw [hlhs, hrhs] at hineq
  have hc_pos : 0 < 2 * dist a b ^ q / (m : ℝ) ^ n := by
    have hdp : 0 < dist a b ^ q := Real.rpow_pos_of_pos hab _
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity [h.two_le]
    positivity
  have hineq' :
      (n : ℝ) * (2 * dist a b ^ q / (m : ℝ) ^ n) ≤
        (Γ ^ q * (m : ℝ) ^ q * (1 - (3 : ℝ)⁻¹ ^ n)) * (2 * dist a b ^ q / (m : ℝ) ^ n) := by
    linarith [hineq]
  exact le_of_mul_le_mul_right hineq' hc_pos

/-- Any space with two points at positive distance and `HasMetricCotypeAt ℳ q Γ n m` must have
strictly positive constant `0 < Γ`. -/
theorem HasMetricCotypeAt.const_pos_of_exists_dist_pos (hdist : ∃ a b : ℳ, 0 < dist a b)
    (h : HasMetricCotypeAt ℳ q Γ n m) : 0 < Γ := by
  refine lt_of_le_of_ne h.const_nonneg (fun hΓ0 ↦ ?_)
  have hle := h.natCast_le_of_exists_dist_pos hdist
  rw [← hΓ0, Real.zero_rpow h.q_pos.ne', zero_mul, zero_mul] at hle
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 h.one_le
  linarith

/-- Sharp Mendel--Naor two-point scale lower bound
`(n : ℝ) ^ (1 / q) / (Γ * (1 - 3⁻¹ ^ n) ^ (1 / q)) ≤ m`. -/
theorem HasMetricCotypeAt.rpow_div_mul_le_of_exists_dist_pos (hdist : ∃ a b : ℳ, 0 < dist a b)
    (h : HasMetricCotypeAt ℳ q Γ n m) :
    (n : ℝ) ^ (1 / q) / (Γ * (1 - (3 : ℝ)⁻¹ ^ n) ^ (1 / q)) ≤ m := by
  have hΓ_pos : 0 < Γ := h.const_pos_of_exists_dist_pos hdist
  have hq_pos : 0 < q := h.q_pos
  have hfac_pos : 0 < 1 - (3 : ℝ)⁻¹ ^ n :=
    sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt h.one_le))
  have hm_pos : (0 : ℝ) < m := by
    have : 2 ≤ m := h.two_le
    positivity
  have hle := h.natCast_le_of_exists_dist_pos hdist
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hle (one_div_nonneg.2 hq_pos.le)
  have hprod_nn : 0 ≤ Γ ^ q * (m : ℝ) ^ q :=
    mul_nonneg (Real.rpow_nonneg hΓ_pos.le _) (Real.rpow_nonneg hm_pos.le _)
  rw [Real.mul_rpow hprod_nn hfac_pos.le,
    Real.mul_rpow (Real.rpow_nonneg hΓ_pos.le _) (Real.rpow_nonneg hm_pos.le _),
    ← Real.rpow_mul hΓ_pos.le, ← Real.rpow_mul hm_pos.le,
    mul_one_div_cancel hq_pos.ne', Real.rpow_one, Real.rpow_one] at hrpow
  have hden_pos : 0 < Γ * (1 - (3 : ℝ)⁻¹ ^ n) ^ (1 / q) :=
    mul_pos hΓ_pos (Real.rpow_pos_of_pos hfac_pos _)
  rw [div_le_iff₀ hden_pos]
  linarith

/-- Mendel--Naor two-point scale lower bound `(n : ℝ) ^ (1 / q) / Γ ≤ m`. -/
theorem HasMetricCotypeAt.rpow_div_le_of_exists_dist_pos (hdist : ∃ a b : ℳ, 0 < dist a b)
    (h : HasMetricCotypeAt ℳ q Γ n m) :
    (n : ℝ) ^ (1 / q) / Γ ≤ m := by
  have hΓ_pos : 0 < Γ := h.const_pos_of_exists_dist_pos hdist
  have hq_pos : 0 < q := h.q_pos
  have h3pow_pos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ n := by positivity
  have hle := h.natCast_le_of_exists_dist_pos hdist
  have hΓm_nn : 0 ≤ Γ ^ q * (m : ℝ) ^ q :=
    mul_nonneg (Real.rpow_nonneg hΓ_pos.le _) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have hle' : (n : ℝ) ≤ Γ ^ q * (m : ℝ) ^ q := by
    have : Γ ^ q * (m : ℝ) ^ q * (1 - (3 : ℝ)⁻¹ ^ n) ≤ Γ ^ q * (m : ℝ) ^ q * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hΓm_nn
    linarith
  have hm_pos : (0 : ℝ) < m := by
    have : 2 ≤ m := h.two_le
    positivity
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hle' (one_div_nonneg.2 hq_pos.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hΓ_pos.le _) (Real.rpow_nonneg hm_pos.le _),
    ← Real.rpow_mul hΓ_pos.le, ← Real.rpow_mul hm_pos.le,
    mul_one_div_cancel hq_pos.ne', Real.rpow_one, Real.rpow_one] at hrpow
  rwa [div_le_iff₀ hΓ_pos, mul_comm]

/-- `PaperLib.Metric.metricCotypeScale` form of the sharp Mendel--Naor two-point lower bound. -/
theorem ceil_rpow_div_mul_le_metricCotypeScale_of_exists_dist_pos
    (hdist : ∃ a b : ℳ, 0 < dist a b) :
    (⌈(n : ℝ) ^ (1 / q) / (Γ * (1 - (3 : ℝ)⁻¹ ^ n) ^ (1 / q))⌉₊ : ℕ∞) ≤
      metricCotypeScale ℳ q n Γ :=
  le_metricCotypeScale_iff.2 fun _ hm ↦
    Nat.cast_le.2 (Nat.ceil_le.2 (hm.rpow_div_mul_le_of_exists_dist_pos hdist))

/-- `PaperLib.Metric.metricCotypeScale` form of Mendel--Naor's two-point lower bound
`n ^ (1 / q) / Γ`. -/
theorem ceil_rpow_div_le_metricCotypeScale_of_exists_dist_pos
    (hdist : ∃ a b : ℳ, 0 < dist a b) :
    (⌈(n : ℝ) ^ (1 / q) / Γ⌉₊ : ℕ∞) ≤ metricCotypeScale ℳ q n Γ :=
  le_metricCotypeScale_iff.2 fun _ hm ↦
    Nat.cast_le.2 (Nat.ceil_le.2 (hm.rpow_div_le_of_exists_dist_pos hdist))

/-- Real-valued `PaperLib.Metric.metricCotypeScale` lower bound `(n : ℝ) ^ (1 / q) / Γ ≤ m` whenever
`metricCotypeScale ℳ q n Γ ≠ ⊤`. -/
theorem rpow_div_le_toNat_metricCotypeScale_of_exists_dist_pos
    (hdist : ∃ a b : ℳ, 0 < dist a b) (hne : metricCotypeScale ℳ q n Γ ≠ ⊤) :
    (n : ℝ) ^ (1 / q) / Γ ≤ ((metricCotypeScale ℳ q n Γ).toNat : ℝ) := by
  obtain ⟨m, hm, hmeq⟩ := exists_hasMetricCotypeAt_of_metricCotypeScale_ne_top hne
  rw [← hmeq, ENat.toNat_natCast]
  exact hm.rpow_div_le_of_exists_dist_pos hdist

end TwoPointPseudo

section TwoPointMetric

variable {ℳ : Type*} [MetricSpace ℳ] [Nontrivial ℳ] {q Γ : ℝ} {n m : ℕ}

private lemma exists_dist_pos_of_nontrivial : ∃ a b : ℳ, 0 < dist a b :=
  let ⟨a, b, hab⟩ := exists_pair_ne ℳ
  ⟨a, b, dist_pos.2 hab⟩

/-- On a nontrivial metric space, `HasMetricCotypeAt ℳ q Γ n m` forces `0 < Γ`. -/
theorem HasMetricCotypeAt.const_pos (h : HasMetricCotypeAt ℳ q Γ n m) : 0 < Γ :=
  h.const_pos_of_exists_dist_pos exists_dist_pos_of_nontrivial

/-- On a nontrivial metric space, `HasMetricCotypeAt ℳ q Γ n m` forces
`(n : ℝ) ≤ Γ ^ q * (m : ℝ) ^ q * (1 - 3⁻¹ ^ n)`. -/
theorem HasMetricCotypeAt.natCast_le (h : HasMetricCotypeAt ℳ q Γ n m) :
    (n : ℝ) ≤ Γ ^ q * (m : ℝ) ^ q * (1 - (3 : ℝ)⁻¹ ^ n) :=
  h.natCast_le_of_exists_dist_pos exists_dist_pos_of_nontrivial

/-- On a nontrivial metric space, `HasMetricCotypeAt ℳ q Γ n m` forces
`(n : ℝ) ^ (1 / q) / (Γ * (1 - 3⁻¹ ^ n) ^ (1 / q)) ≤ m`. -/
theorem HasMetricCotypeAt.rpow_div_mul_le (h : HasMetricCotypeAt ℳ q Γ n m) :
    (n : ℝ) ^ (1 / q) / (Γ * (1 - (3 : ℝ)⁻¹ ^ n) ^ (1 / q)) ≤ m :=
  h.rpow_div_mul_le_of_exists_dist_pos exists_dist_pos_of_nontrivial

/-- On a nontrivial metric space, `HasMetricCotypeAt ℳ q Γ n m` forces `(n : ℝ) ^ (1 / q) / Γ ≤ m`.
-/
theorem HasMetricCotypeAt.rpow_div_le (h : HasMetricCotypeAt ℳ q Γ n m) :
    (n : ℝ) ^ (1 / q) / Γ ≤ m :=
  h.rpow_div_le_of_exists_dist_pos exists_dist_pos_of_nontrivial

/-- `PaperLib.Metric.metricCotypeScale` lower bound on a nontrivial metric space. -/
theorem ceil_rpow_div_le_metricCotypeScale :
    (⌈(n : ℝ) ^ (1 / q) / Γ⌉₊ : ℕ∞) ≤ metricCotypeScale ℳ q n Γ :=
  ceil_rpow_div_le_metricCotypeScale_of_exists_dist_pos exists_dist_pos_of_nontrivial

end TwoPointMetric

end TwoPointLower

/-! ### 5. Non-vacuity positive and negative witnesses -/

section Witnesses

section SubsingletonWitness

private lemma subsingleton_hasMetricCotypeAt {ℳ : Type*} [PseudoMetricSpace ℳ] [Subsingleton ℳ]
    {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 1 ≤ n) : HasMetricCotypeAt ℳ q 0 n 2 := by
  refine HasMetricCotypeAt.mk' hn le_rfl (by decide) hq le_rfl fun f ↦ ?_
  have hdist (x y : Fin n → ZMod 2) : dist (f x) (f y) ^ q = 0 := by
    rw [Subsingleton.elim (f x) (f y), dist_self, Real.zero_rpow hq.ne']
  simp [hdist]

/-- Every subsingleton pseudometric space has metric cotype `q` with constant `0` for every
`q > 0`. -/
theorem hasMetricCotype_of_subsingleton {ℳ : Type*} [PseudoMetricSpace ℳ] [Subsingleton ℳ]
    {q : ℝ} (hq : 0 < q) : HasMetricCotype ℳ q 0 :=
  ⟨hq, le_rfl, fun _ hn ↦ ⟨2, subsingleton_hasMetricCotypeAt hq hn⟩⟩

/-- Every subsingleton pseudometric space has sharp metric cotype `q` for every `q > 0`. -/
theorem hasSharpMetricCotype_of_subsingleton {ℳ : Type*} [PseudoMetricSpace ℳ] [Subsingleton ℳ]
    {q : ℝ} (hq : 0 < q) : HasSharpMetricCotype ℳ q := by
  refine ⟨hq, 0, le_rfl, 2, by norm_num, fun n hn ↦ ⟨2, subsingleton_hasMetricCotypeAt hq hn, ?_⟩⟩
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / q) :=
    Real.one_le_rpow (Nat.one_le_cast.2 hn) (one_div_nonneg.2 hq.le)
  linarith

/-- Every subsingleton pseudometric space has optimal metric cotype constant `0` for every
`q > 0`. -/
theorem metricCotypeConst_eq_zero_of_subsingleton {ℳ : Type*} [PseudoMetricSpace ℳ]
    [Subsingleton ℳ] {q : ℝ} (hq : 0 < q) : metricCotypeConst ℳ q = 0 :=
  nonpos_iff_eq_zero.1 (metricCotypeConst_le (Γ := 0) (hasMetricCotype_of_subsingleton hq))

end SubsingletonWitness

section UniversalOneDimWitness

/-- Universal `n = 1, m = 2` metric cotype witness: every pseudometric space `ℳ` and every `q > 0`
satisfies `HasMetricCotypeAt ℳ q ((3 / 2 : ℝ) ^ (1 / q) / 2) 1 2`. -/
theorem hasMetricCotypeAt_one (ℳ : Type*) [PseudoMetricSpace ℳ] {q : ℝ} (hq : 0 < q) :
    HasMetricCotypeAt ℳ q ((3 / 2 : ℝ) ^ (1 / q) / 2) 1 2 := by
  have hΓ_nn : 0 ≤ (3 / 2 : ℝ) ^ (1 / q) / 2 := by positivity
  refine HasMetricCotypeAt.mk' le_rfl le_rfl (by decide) hq hΓ_nn fun f ↦ ?_
  let z₀ : Fin 1 → ZMod 2 := 0
  let z₁ : Fin 1 → ZMod 2 := fun _ ↦ 1
  let d : ℝ := dist (f z₁) (f z₀)
  have hz_ne : z₀ ≠ z₁ := fun h ↦ zero_ne_one (congrFun h 0)
  have hz_cases (x : Fin 1 → ZMod 2) : x = z₀ ∨ x = z₁ := by
    have hv : (x 0).val = 0 ∨ (x 0).val = 1 := by
      have hlt : (x 0).val < 2 := ZMod.val_lt (x 0)
      omega
    rcases hv with h0 | h1
    · left; ext i; fin_cases i
      exact (ZMod.val_eq_zero (x 0)).1 h0
    · right; ext i; fin_cases i
      exact (ZMod.val_eq_one (by decide) (x 0)).1 h1
  have hlhs_expect (s : Fin 1 → ZMod 2) (hs : s = z₁) :
      𝔼 x : Fin 1 → ZMod 2, dist (f (x + s)) (f x) ^ q = d ^ q := by
    subst hs
    have hsum :
        ∑ x : Fin 1 → ZMod 2, dist (f (x + z₁)) (f x) ^ q =
          dist (f (z₀ + z₁)) (f z₀) ^ q + dist (f (z₁ + z₁)) (f z₁) ^ q := by
      rw [← Finset.add_sum_erase univ _ (mem_univ z₀),
        ← Finset.add_sum_erase (univ.erase z₀) _ (mem_erase.2 ⟨hz_ne.symm, mem_univ z₁⟩)]
      have hrest :
          ∑ x ∈ (univ.erase z₀).erase z₁, dist (f (x + z₁)) (f x) ^ q = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        exfalso
        have hx1 : x ≠ z₁ := (mem_erase.1 hx).1
        have hx0 : x ≠ z₀ := (mem_erase.1 (mem_erase.1 hx).2).1
        exact (hz_cases x).elim hx0 hx1
      rw [hrest, add_zero]
    have hz01 : z₀ + z₁ = z₁ := by ext i; fin_cases i; simp [z₀, z₁]
    have hz11 : z₁ + z₁ = z₀ := by
      ext i; fin_cases i; dsimp [z₀, z₁]; decide
    rw [Fintype.expect_eq_sum_div_card, hsum, hz01, hz11, dist_comm (f z₀) (f z₁)]
    have hcard : (Fintype.card (Fin 1 → ZMod 2) : ℝ) = 2 := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      norm_num
    rw [hcard]
    change (d ^ q + d ^ q) / 2 = d ^ q
    ring
  have hlhs :
      ∑ j : Fin 1, 𝔼 x : Fin 1 → ZMod 2,
          dist (f (x + metricCotypeAntipodalShift j)) (f x) ^ q =
        d ^ q := by
    rw [Fin.sum_univ_one]
    have hpi : (metricCotypeAntipodalShift (0 : Fin 1) : Fin 1 → ZMod 2) = z₁ := by
      ext i; fin_cases i; simp [z₁]
    exact hlhs_expect _ hpi
  let ε_neg : Fin 1 → ({-1, 0, 1} : Finset ℤ) := fun _ ↦ ⟨-1, by simp⟩
  let ε_zero : Fin 1 → ({-1, 0, 1} : Finset ℤ) := fun _ ↦ ⟨0, by simp⟩
  let ε_pos : Fin 1 → ({-1, 0, 1} : Finset ℤ) := fun _ ↦ ⟨1, by simp⟩
  have hε_cases (ε : Fin 1 → ({-1, 0, 1} : Finset ℤ)) :
      ε = ε_neg ∨ ε = ε_zero ∨ ε = ε_pos := by
    have h0 := (ε 0).property
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0
    rcases h0 with h | h | h
    · left; ext i; fin_cases i; exact h
    · right; left; ext i; fin_cases i; exact h
    · right; right; ext i; fin_cases i; exact h
  have hε_ne01 : ε_neg ≠ ε_zero := fun h ↦ by
    have := congrArg Subtype.val (congrFun h 0)
    norm_num [ε_neg, ε_zero] at this
  have hε_ne02 : ε_neg ≠ ε_pos := fun h ↦ by
    have := congrArg Subtype.val (congrFun h 0)
    norm_num [ε_neg, ε_pos] at this
  have hε_ne12 : ε_zero ≠ ε_pos := fun h ↦ by
    have := congrArg Subtype.val (congrFun h 0)
    norm_num [ε_zero, ε_pos] at this
  have hrhs :
      𝔼 p : (Fin 1 → ZMod 2) × (Fin 1 → ({-1, 0, 1} : Finset ℤ)),
          dist (f (metricCotypeTernaryShift p.1 p.2)) (f p.1) ^ q =
        2 * d ^ q / 3 := by
    rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
    have hterm_neg :
        𝔼 x : Fin 1 → ZMod 2, dist (f (metricCotypeTernaryShift x ε_neg)) (f x) ^ q = d ^ q := by
      have hsh (x : Fin 1 → ZMod 2) : metricCotypeTernaryShift x ε_neg = x + z₁ := by
        ext i; fin_cases i; simp [ε_neg, z₁]
      simp_rw [hsh]
      exact hlhs_expect z₁ rfl
    have hterm_zero :
        𝔼 x : Fin 1 → ZMod 2, dist (f (metricCotypeTernaryShift x ε_zero)) (f x) ^ q = 0 := by
      have hsh (x : Fin 1 → ZMod 2) : metricCotypeTernaryShift x ε_zero = x := by
        ext i; fin_cases i; simp [ε_zero]
      simp [hsh, dist_self, Real.zero_rpow hq.ne']
    have hterm_pos :
        𝔼 x : Fin 1 → ZMod 2, dist (f (metricCotypeTernaryShift x ε_pos)) (f x) ^ q = d ^ q := by
      have hsh (x : Fin 1 → ZMod 2) : metricCotypeTernaryShift x ε_pos = x + z₁ := by
        ext i; fin_cases i; simp [ε_pos, z₁]
      simp_rw [hsh]
      exact hlhs_expect z₁ rfl
    rw [Fintype.expect_eq_sum_div_card]
    have hsum :
        ∑ ε : Fin 1 → ({-1, 0, 1} : Finset ℤ),
            𝔼 x : Fin 1 → ZMod 2, dist (f (metricCotypeTernaryShift x ε)) (f x) ^ q =
          2 * d ^ q := by
      rw [← Finset.add_sum_erase univ _ (mem_univ ε_neg),
        ← Finset.add_sum_erase (univ.erase ε_neg) _ (mem_erase.2 ⟨hε_ne01.symm, mem_univ ε_zero⟩),
        ← Finset.add_sum_erase ((univ.erase ε_neg).erase ε_zero) _
          (mem_erase.2 ⟨hε_ne12.symm, mem_erase.2 ⟨hε_ne02.symm, mem_univ ε_pos⟩⟩)]
      have hrest :
          ∑ ε ∈ ((univ.erase ε_neg).erase ε_zero).erase ε_pos,
              𝔼 x : Fin 1 → ZMod 2, dist (f (metricCotypeTernaryShift x ε)) (f x) ^ q = 0 := by
        refine Finset.sum_eq_zero fun ε hε ↦ ?_
        exfalso
        have h3 := (mem_erase.1 hε).1
        have h2 := (mem_erase.1 (mem_erase.1 hε).2).1
        have h1 := (mem_erase.1 (mem_erase.1 (mem_erase.1 hε).2).2).1
        rcases hε_cases ε with rfl | rfl | rfl <;> contradiction
      rw [hrest, add_zero, hterm_neg, hterm_zero, hterm_pos]
      ring
    rw [hsum, card_ternary_fun, pow_one, Nat.cast_ofNat]
  rw [hlhs, hrhs]
  have hconst : ((3 / 2 : ℝ) ^ (1 / q) / 2) ^ q * (2 : ℝ) ^ q = 3 / 2 := by
    rw [← Real.mul_rpow (by positivity) zero_le_two, div_mul_cancel₀ _ two_ne_zero,
      ← Real.rpow_mul (by norm_num), one_div_mul_cancel hq.ne', Real.rpow_one]
  rw [Nat.cast_ofNat, hconst]
  linarith

/-- Universal `n = 1, Γ = 1, q = 2` scaling bound: every pseudometric space `ℳ` satisfies
`metricCotypeScale ℳ 2 1 1 ≤ 2`. -/
theorem metricCotypeScale_one_two_le (ℳ : Type*) [PseudoMetricSpace ℳ] :
    metricCotypeScale ℳ 2 1 1 ≤ 2 := by
  have hle : (3 / 2 : ℝ) ^ (1 / (2 : ℝ)) / 2 ≤ 1 := by
    have hpow : (3 / 2 : ℝ) ^ (1 / (2 : ℝ)) ≤ 2 := by
      have hsq : ((3 / 2 : ℝ) ^ (1 / (2 : ℝ))) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact (sq_le_sq₀ (by positivity) zero_le_two).1 hsq
    linarith
  exact metricCotypeScale_le ((hasMetricCotypeAt_one ℳ two_pos).mono_const hle)

end UniversalOneDimWitness

section LpTopCounterexample

private def sawtooth (m : ℕ) (z : ZMod m) : ℝ :=
  min (z.val : ℝ) ((m : ℝ) - z.val)

private lemma sawtooth_nonneg {m : ℕ} [NeZero m] (z : ZMod m) : 0 ≤ sawtooth m z := by
  have hlt : z.val < m := ZMod.val_lt z
  have hle : (z.val : ℝ) ≤ m := Nat.cast_le.2 hlt.le
  exact le_min (Nat.cast_nonneg _) (sub_nonneg.2 hle)

private lemma sawtooth_le {m : ℕ} [NeZero m] (z : ZMod m) : sawtooth m z ≤ m :=
  (min_le_left _ _).trans (Nat.cast_le.2 (ZMod.val_lt z).le)

private lemma abs_min_unit_step_le (x y : ℝ) :
    |min (x + 1) (y - 1) - min x y| ≤ 1 := by
  rcases le_total x y with hxy | hxy <;> rcases le_total (x + 1) (y - 1) with hxy' | hxy'
  · rw [min_eq_left hxy', min_eq_left hxy]; norm_num
  · rw [min_eq_right hxy', min_eq_left hxy]; rw [abs_le]; constructor <;> linarith
  · rw [min_eq_left hxy', min_eq_right hxy]; rw [abs_le]; constructor <;> linarith
  · rw [min_eq_right hxy', min_eq_right hxy]; norm_num

private lemma abs_sawtooth_add_one_sub_le {m : ℕ} (hm : 2 ≤ m) (z : ZMod m) :
    |sawtooth m (z + 1) - sawtooth m z| ≤ 1 := by
  have hm_nz : NeZero m := ⟨by omega⟩
  have hm_ne1 : m ≠ 1 := by omega
  have hz : z.val < m := ZMod.val_lt z
  have hval : (z + 1).val = (z.val + 1) % m := by
    rw [ZMod.val_add, ZMod.val_one'' hm_ne1]
  by_cases hz1 : z.val + 1 < m
  · have hmod : (z + 1).val = z.val + 1 := by rw [hval, Nat.mod_eq_of_lt hz1]
    simp only [sawtooth, hmod, Nat.cast_add, Nat.cast_one]
    have hsub : (m : ℝ) - ((z.val : ℝ) + 1) = ((m : ℝ) - z.val) - 1 := by ring
    rw [hsub]
    exact abs_min_unit_step_le (z.val : ℝ) ((m : ℝ) - z.val)
  · have hzeq : z.val + 1 = m := by omega
    have hmod : (z + 1).val = 0 := by rw [hval, hzeq, Nat.mod_self]
    have hs1 : sawtooth m (z + 1) = 0 := by
      simp [sawtooth, hmod]
    have hzval : (z.val : ℝ) = (m : ℝ) - 1 := by
      have : (z.val : ℝ) + 1 = m := by exact_mod_cast hzeq
      linarith
    have hm2 : (2 : ℝ) ≤ m := Nat.cast_le.2 hm
    have hs0 : sawtooth m z = 1 := by
      simp only [sawtooth, hzval]
      have h1 : (m : ℝ) - ((m : ℝ) - 1) = 1 := by ring
      rw [h1]
      exact min_eq_right (by linarith)
    rw [hs1, hs0]
    norm_num

private lemma abs_sawtooth_add_ternary_sub_le {m : ℕ} (hm : 2 ≤ m) (z : ZMod m)
    (c : ({-1, 0, 1} : Finset ℤ)) :
    |sawtooth m (z + ((c : ℤ) : ZMod m)) - sawtooth m z| ≤ 1 := by
  rcases c with ⟨c, hc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · let w : ZMod m := z - 1
    have hw1 : z + ((-1 : ℤ) : ZMod m) = w := by simp [w, sub_eq_add_neg]
    have hw2 : w + 1 = z := by simp [w]
    rw [hw1, ← hw2, abs_sub_comm]
    exact abs_sawtooth_add_one_sub_le hm w
  · simp
  · simpa using abs_sawtooth_add_one_sub_le hm z

private lemma sawtooth_half_sub_ge {m : ℕ} (hm : 2 ≤ m) (heven : Even m) {z : ZMod m}
    (hz : 4 * z.val ≤ m / 2) :
    (m : ℝ) / 4 ≤ |sawtooth m (z + ((m / 2 : ℕ) : ZMod m)) - sawtooth m z| := by
  have hm_nz : NeZero m := ⟨by omega⟩
  obtain ⟨r, rfl⟩ := heven
  have hr_pos : 1 ≤ r := by omega
  have hhalf : (r + r) / 2 = r := by omega
  rw [hhalf] at hz ⊢
  have hzr : z.val < r := by omega
  have hval_r : (r : ZMod (r + r)).val = r := ZMod.val_natCast_of_lt (by omega)
  have hval_add : (z + (r : ZMod (r + r))).val = z.val + r := by
    rw [ZMod.val_add, hval_r, Nat.mod_eq_of_lt (by omega)]
  have hs0 : sawtooth (r + r) z = (z.val : ℝ) := by
    rw [sawtooth]
    refine min_eq_left ?_
    have : (z.val : ℝ) ≤ (r : ℝ) := Nat.cast_le.2 hzr.le
    push_cast; linarith
  have hs1 : sawtooth (r + r) (z + (r : ZMod (r + r))) = (r : ℝ) - z.val := by
    rw [sawtooth, hval_add]
    have heq : ((r + r : ℕ) : ℝ) - ((z.val + r : ℕ) : ℝ) = (r : ℝ) - z.val := by
      push_cast; ring
    rw [heq]
    refine min_eq_right ?_
    push_cast
    have : (0 : ℝ) ≤ z.val := Nat.cast_nonneg _
    linarith
  rw [hs1, hs0]
  have hzr_real : 4 * (z.val : ℝ) ≤ r := by exact_mod_cast hz
  have hdiff_nn : 0 ≤ ((r : ℝ) - z.val) - z.val := by linarith
  rw [abs_of_nonneg hdiff_nn]
  push_cast
  linarith

private noncomputable def sawtoothLp (n m : ℕ) [NeZero m] (x : Fin n → ZMod m) :
    lp (fun _ : ℕ ↦ ℝ) ∞ :=
  ⟨fun k ↦ if hk : k < n then sawtooth m (x ⟨k, hk⟩) else 0, by
    refine memℓp_infty ⟨(m : ℝ), Set.forall_mem_range.2 fun k ↦ ?_⟩
    dsimp
    split_ifs with hk
    · rw [abs_of_nonneg (sawtooth_nonneg _)]
      exact sawtooth_le _
    · simp⟩

private lemma sawtoothLp_apply {n m : ℕ} [NeZero m] (x : Fin n → ZMod m) (k : ℕ) :
    (sawtoothLp n m x : ℕ → ℝ) k = if hk : k < n then sawtooth m (x ⟨k, hk⟩) else 0 :=
  rfl

private lemma sawtoothLp_apply_fin {n m : ℕ} [NeZero m] (x : Fin n → ZMod m) (j : Fin n) :
    (sawtoothLp n m x : ℕ → ℝ) (j : ℕ) = sawtooth m (x j) := by
  rw [sawtoothLp_apply, dite_eq_left j.isLt]

private lemma expect_comp_eval {n m : ℕ} [NeZero m] (j : Fin n) (g : ZMod m → ℝ) :
    𝔼 x : Fin n → ZMod m, g (x j) = 𝔼 z : ZMod m, g z := by
  have h := Fintype.expect_equiv (Equiv.funSplitAt j (ZMod m))
    (fun x : Fin n → ZMod m ↦ g (x j)) (fun p : ZMod m × ({k // k ≠ j} → ZMod m) ↦ g p.1)
    fun x ↦ rfl
  rw [h, ← Finset.univ_product_univ, Finset.expect_product]
  simp_rw [Fintype.expect_const]

/-- Quantitative sawtooth obstruction on `ℓ_∞(ℕ, ℝ)`: if
`HasMetricCotypeAt (lp (fun _ : ℕ ↦ ℝ) ∞) q Γ n m`, then `n ≤ 8 * (4 * Γ) ^ q`. -/
theorem natCast_le_of_hasMetricCotypeAt_lp_top {q Γ : ℝ} {n m : ℕ}
    (h : HasMetricCotypeAt (lp (fun _ : ℕ ↦ ℝ) ∞) q Γ n m) :
    (n : ℝ) ≤ 8 * (4 * Γ) ^ q := by
  have hm_nz : NeZero m := h.neZero
  let f : (Fin n → ZMod m) → lp (fun _ : ℕ ↦ ℝ) ∞ := sawtoothLp n m
  have hrhs_pt (x : Fin n → ZMod m) (ε : Fin n → ({-1, 0, 1} : Finset ℤ)) :
      dist (f (metricCotypeTernaryShift x ε)) (f x) ^ q ≤ 1 := by
    have hnorm : ‖f (metricCotypeTernaryShift x ε) - f x‖ ≤ 1 := by
      refine lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_
      rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
      dsimp [f]
      rw [sawtoothLp_apply, sawtoothLp_apply]
      split_ifs with hk
      · simpa [metricCotypeTernaryShift_apply] using
          abs_sawtooth_add_ternary_sub_le h.two_le (x ⟨k, hk⟩) (ε ⟨k, hk⟩)
      · simp
    calc dist (f (metricCotypeTernaryShift x ε)) (f x) ^ q
        = ‖f (metricCotypeTernaryShift x ε) - f x‖ ^ q := by rw [dist_eq_norm]
      _ ≤ (1 : ℝ) ^ q := Real.rpow_le_rpow (norm_nonneg _) hnorm h.q_pos.le
      _ = 1 := Real.one_rpow q
  have hrhs :
      𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
          dist (f (metricCotypeTernaryShift p.1 p.2)) (f p.1) ^ q ≤ 1 :=
    Finset.expect_le ⟨(0, fun _ ↦ ⟨0, by simp⟩), mem_univ _⟩ fun p _ ↦ hrhs_pt p.1 p.2
  have hlhs_coord (j : Fin n) :
      ((m : ℝ) / 4) ^ q / 8 ≤
        𝔼 x : Fin n → ZMod m,
          dist (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m))) (f x) ^ q := by
    let g : ZMod m → ℝ := fun z ↦
      if 4 * z.val ≤ m / 2 then ((m : ℝ) / 4) ^ q else 0
    have hpt (x : Fin n → ZMod m) :
        g (x j) ≤ dist (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m))) (f x) ^ q := by
      dsimp [g]
      split_ifs with hx
      · have hdiff :
            (m : ℝ) / 4 ≤ dist (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m))) (f x) := by
          have hmem :=
            memℓp_infty_iff.1 (lp.memℓp (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x))
          have hcomp :
              ‖(f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x) (j : ℕ)‖ ≤
                ‖f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x‖ := by
            rw [lp.norm_eq_ciSup]
            exact le_ciSup hmem (j : ℕ)
          rw [dist_eq_norm]
          refine le_trans ?_ hcomp
          rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
          dsimp [f]
          rw [sawtoothLp_apply_fin, sawtoothLp_apply_fin, Pi.add_apply, Pi.single_eq_same]
          exact sawtooth_half_sub_ge h.two_le h.even hx
        exact Real.rpow_le_rpow (by positivity) hdiff h.q_pos.le
      · exact Real.rpow_nonneg dist_nonneg _
    have hex_ge : 𝔼 x : Fin n → ZMod m, g (x j) ≤
        𝔼 x : Fin n → ZMod m,
          dist (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m))) (f x) ^ q :=
      expect_le_expect fun x _ ↦ hpt x
    refine le_trans ?_ hex_ge
    rw [expect_comp_eval j g, Fintype.expect_eq_sum_div_card, ZMod.card]
    let s : Finset (ZMod m) := univ.filter fun z : ZMod m ↦ 4 * z.val ≤ m / 2
    have hsum_eq : ∑ z : ZMod m, g z = (#s : ℝ) * ((m : ℝ) / 4) ^ q := by
      rw [← Finset.sum_filter (p := fun z : ZMod m ↦ 4 * z.val ≤ m / 2)
        (f := fun _ ↦ ((m : ℝ) / 4) ^ q)]
      simp [s, nsmul_eq_mul]
    let kmax : ℕ := m / 8 + 1
    have hk_bound : m ≤ 8 * kmax := by omega
    have hm_ge2 : 2 ≤ m := h.two_le
    have hsub : (Finset.range kmax).image (fun k : ℕ ↦ (k : ZMod m)) ⊆ s := by
      intro z hz
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_range] at hk
      have hkm : k < m := by omega
      have hk4 : 4 * k ≤ m / 2 := by omega
      rw [Finset.mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rwa [ZMod.val_natCast_of_lt hkm]
    have hinj : ((Finset.range kmax) : Set ℕ).InjOn (fun k : ℕ ↦ (k : ZMod m)) := by
      intro a ha b hb hab
      have ham : a < m := by
        rw [Finset.mem_coe, Finset.mem_range] at ha; omega
      have hbm : b < m := by
        rw [Finset.mem_coe, Finset.mem_range] at hb; omega
      have := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt ham, ZMod.val_natCast_of_lt hbm] at this
    have hcard_ge : kmax ≤ #s := by
      calc kmax = (Finset.range kmax).card := (Finset.card_range kmax).symm
        _ = ((Finset.range kmax).image (fun k : ℕ ↦ (k : ZMod m))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ #s := Finset.card_le_card hsub
    have hm_le_card : (m : ℝ) ≤ 8 * (#s : ℝ) := by
      have : m ≤ 8 * #s := hk_bound.trans (Nat.mul_le_mul_left 8 hcard_ge)
      exact_mod_cast this
    have hm_pos : (0 : ℝ) < m := by have : 2 ≤ m := h.two_le; positivity
    rw [hsum_eq]
    have hdiv : ((m : ℝ) / 4) ^ q / 8 ≤ (#s : ℝ) * ((m : ℝ) / 4) ^ q / m := by
      rw [div_le_div_iff₀ (by norm_num) hm_pos]
      have hqnn : 0 ≤ ((m : ℝ) / 4) ^ q := Real.rpow_nonneg (by positivity) _
      nlinarith
    exact hdiv
  have hlhs :
      (n : ℝ) * (((m : ℝ) / 4) ^ q / 8) ≤
        ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
          dist (f (x + Pi.single j ((m / 2 : ℕ) : ZMod m))) (f x) ^ q := by
    calc (n : ℝ) * (((m : ℝ) / 4) ^ q / 8)
        = ∑ _j : Fin n, ((m : ℝ) / 4) ^ q / 8 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun j _ ↦ hlhs_coord j
  have hineq := h.ineq f
  have hΓm_nn : 0 ≤ Γ ^ q * (m : ℝ) ^ q :=
    mul_nonneg (Real.rpow_nonneg h.const_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  have hcomb : (n : ℝ) * (((m : ℝ) / 4) ^ q / 8) ≤ Γ ^ q * (m : ℝ) ^ q :=
    hlhs.trans (hineq.trans (mul_le_of_le_one_right hΓm_nn hrhs))
  have hm_pos : (0 : ℝ) < m := by have : 2 ≤ m := h.two_le; positivity
  have hmq_pos : 0 < (m : ℝ) ^ q := Real.rpow_pos_of_pos hm_pos _
  have h4q_pos : (0 : ℝ) < (4 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.div_rpow hm_pos.le (by norm_num)] at hcomb
  have hcancel : (n : ℝ) * ((m : ℝ) ^ q / (4 : ℝ) ^ q / 8) ≤ (Γ ^ q * (4 : ℝ) ^ q * 8) *
      ((m : ℝ) ^ q / (4 : ℝ) ^ q / 8) := by
    calc (n : ℝ) * ((m : ℝ) ^ q / (4 : ℝ) ^ q / 8)
        ≤ Γ ^ q * (m : ℝ) ^ q := hcomb
      _ = (Γ ^ q * (4 : ℝ) ^ q * 8) * ((m : ℝ) ^ q / (4 : ℝ) ^ q / 8) := by
          field_simp [h4q_pos.ne']
  have hfac_pos : 0 < (m : ℝ) ^ q / (4 : ℝ) ^ q / 8 := by positivity
  have hres := le_of_mul_le_mul_right hcancel hfac_pos
  have h4Γ : (4 * Γ) ^ q = (4 : ℝ) ^ q * Γ ^ q := Real.mul_rpow (by norm_num) h.const_nonneg
  linarith

/-- Failure of finite metric cotype on `ℓ_∞(ℕ, ℝ)`: for every `q > 0` and `Γ ≥ 0`,
`lp (fun _ : ℕ ↦ ℝ) ∞` does not have metric cotype `q` with constant `Γ`. -/
theorem not_hasMetricCotype_lp_top :
    ∀ (q Γ : ℝ), 0 < q → 0 ≤ Γ → ¬ HasMetricCotype (lp (fun _ : ℕ ↦ ℝ) ∞) q Γ := by
  intro q Γ _ _ h
  let n : ℕ := ⌈8 * (4 * Γ) ^ q⌉₊ + 1
  have hn : 1 ≤ n := by omega
  obtain ⟨m, hm⟩ := h.exists_at hn
  have hle := natCast_le_of_hasMetricCotypeAt_lp_top hm
  have hlt : 8 * (4 * Γ) ^ q < (n : ℝ) := by
    have hceil : 8 * (4 * Γ) ^ q ≤ ⌈8 * (4 * Γ) ^ q⌉₊ := Nat.le_ceil _
    have : (n : ℝ) = (⌈8 * (4 * Γ) ^ q⌉₊ : ℝ) + 1 := by
      simp [n]
    linarith
  linarith

/-- For every `q > 0`, the optimal metric cotype constant of `ℓ_∞(ℕ, ℝ)` is `⊤`. -/
theorem metricCotypeConst_lp_top_eq_top {q : ℝ} (hq : 0 < q) :
    metricCotypeConst (lp (fun _ : ℕ ↦ ℝ) ∞) q = ⊤ :=
  metricCotypeConst_eq_top_iff.2 fun ⟨Γ, hΓ⟩ ↦
    not_hasMetricCotype_lp_top q Γ hq hΓ.const_nonneg hΓ

/-- For every `q : ℝ`, `ℓ_∞(ℕ, ℝ)` does not have sharp metric cotype `q`. -/
theorem not_hasSharpMetricCotype_lp_top (q : ℝ) :
    ¬ HasSharpMetricCotype (lp (fun _ : ℕ ↦ ℝ) ∞) q := by
  intro h
  obtain ⟨Γ, hΓ⟩ := h.exists_hasMetricCotype
  exact not_hasMetricCotype_lp_top q Γ h.q_pos hΓ.const_nonneg hΓ

end LpTopCounterexample

end Witnesses

end PaperLib.Metric

end
