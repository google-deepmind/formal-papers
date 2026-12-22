/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL

import PaperLib.Analysis.AnalyticOMinimality.DefinableMap

/-!
# O-Minimal Definable Extended-Real Functionals and Subdifferential Skolem Curves

This module defines extended-real functionals definable in an arbitrary geometric o-minimal
structure `D : Real.OMinimalStructure` (`VariationalAnalysis.OMinimalDefinable.IsDefinableEReal`),
establishes their closure calculus, proves `D`-definability of the Fréchet subdifferential graph
(`VariationalAnalysis.OMinimalDefinable.isDefinable_frechetSubdiff_graph`), and constructs
definable Skolem level-fiber curves
(`VariationalAnalysis.OMinimalDefinable.exists_skolem_subdiff_curve_of_isDefinableEReal`) used
in the general and polynomially bounded o-minimal Kurdyka–Łojasiewicz theorems.

## Main declarations

Inside `VariationalAnalysis.OMinimalDefinable`:

- `IsDefinableEReal`, `isDefinableEReal_def`, `isDefinableEReal_iff`, `IsDefinableEReal.ne_bot`,
  `IsDefinableEReal.definable_graph`, `IsDefinableEReal.mono_structure`, `isDefinableEReal_const`,
  `isDefinableEReal_coe`, `isDefinableEReal_coeOn`, `isDefinableEReal_mvPolynomial`,
  `isDefinableEReal_charIndicator`, `isDefinableEReal_add`, `isDefinableEReal_comp_linearMap`,
  `isDefinableEReal_comp_linearEquiv`, `isDefinableEReal_preimage_coord`,
  `isSemialgebraicEReal_iff_isDefinableEReal`.
- `isDefinable_frechetSubdiff_graph`, `exists_skolem_subdiff_curve_of_isDefinableEReal`.

## References

* Fatih Selim Aktas, Christian Kroer, *Strongly Convex Maximization via the Frank-Wolfe
  Algorithm with the Kurdyka-Łojasiewicz Inequality*, arXiv:2505.00221 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set MvPolynomial Real.OMinimalStructure VariationalAnalysis
open scoped Topology NNReal

namespace VariationalAnalysis.OMinimalDefinable

/-! ### Definable Extended-Real Functionals and Closure Calculus -/

section DefinableEReal

/-- An extended-real functional `φ : (Fin n → ℝ) → EReal` is *definable in `D`* if it never takes
`-∞` and its real graph `{(x, t) ∈ ℝ^(n + 1) | φ x = t}` is definable in the geometric
o-minimal structure `D`. -/
@[expose] def IsDefinableEReal (D : Real.OMinimalStructure) {n : ℕ}
    (φ : (Fin n → ℝ) → EReal) : Prop :=
  (∀ x, φ x ≠ ⊥) ∧
    D.IsDefinable {z : Fin (n + 1) → ℝ | φ (Fin.init z) = (z (Fin.last n) : EReal)}

/-- Definitional unfolding of `VariationalAnalysis.OMinimalDefinable.IsDefinableEReal`. -/
theorem isDefinableEReal_def (D : Real.OMinimalStructure) {n : ℕ}
    (φ : (Fin n → ℝ) → EReal) :
    IsDefinableEReal D φ =
      ((∀ x, φ x ≠ ⊥) ∧
        D.IsDefinable {z : Fin (n + 1) → ℝ | φ (Fin.init z) = (z (Fin.last n) : EReal)}) :=
  rfl

/-- Simplification equivalence for `VariationalAnalysis.OMinimalDefinable.IsDefinableEReal`. -/
@[simp, grind =]
theorem isDefinableEReal_iff {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} :
    IsDefinableEReal D φ ↔
      (∀ x, φ x ≠ ⊥) ∧
        D.IsDefinable {z : Fin (n + 1) → ℝ | φ (Fin.init z) = (z (Fin.last n) : EReal)} :=
  Iff.rfl

/-- Every `IsDefinableEReal` functional avoids `⊥`. -/
theorem IsDefinableEReal.ne_bot {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (x : Fin n → ℝ) : φ x ≠ ⊥ :=
  hφ.1 x

/-- The real graph of an `IsDefinableEReal` functional is `D`-definable. -/
theorem IsDefinableEReal.definable_graph {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) :
    D.IsDefinable {z : Fin (n + 1) → ℝ | φ (Fin.init z) = (z (Fin.last n) : EReal)} :=
  hφ.2

/-- Definability in `EReal` transfers upward along inclusions `D₁ ≤ D₂` of o-minimal structures.
-/
theorem IsDefinableEReal.mono_structure {D₁ D₂ : Real.OMinimalStructure} (hD : D₁ ≤ D₂)
    {n : ℕ} {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D₁ φ) :
    IsDefinableEReal D₂ φ :=
  ⟨hφ.1, hD (n + 1) hφ.2⟩

/-- Every finite constant functional `fun _ ↦ (c : EReal)` is `IsDefinableEReal D`. -/
theorem isDefinableEReal_const (D : Real.OMinimalStructure) {n : ℕ} (c : ℝ) :
    IsDefinableEReal D (fun _ : Fin n → ℝ ↦ (c : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot c, ?_⟩
  refine (IsDefinable.poly_zero D (X (Fin.last n) - C c)).of_eq (Set.ext fun z ↦ ?_)
  simp [sub_eq_zero, eq_comm]

/-- Coercion of a globally `D`-definable function `f : (Fin n → ℝ) → ℝ` to `EReal` is
`IsDefinableEReal D`. -/
theorem isDefinableEReal_coe {D : Real.OMinimalStructure} {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun Set.univ f) :
    IsDefinableEReal D (fun x ↦ (f x : EReal)) := by
  refine ⟨fun _ ↦ EReal.coe_ne_bot _, hf.of_eq (Set.ext fun z ↦ ?_)⟩
  simp [eq_comm]

/-- Coercion of a `D`-definable function `f` on a `D`-definable domain `U`, extended by `⊤` outside
`U`, is `IsDefinableEReal D`. -/
theorem isDefinableEReal_coeOn {D : Real.OMinimalStructure} {n : ℕ}
    {U : Set (Fin n → ℝ)} [DecidablePred (· ∈ U)] {f : (Fin n → ℝ) → ℝ}
    (hf : D.IsDefinableFun U f) :
    IsDefinableEReal D (fun x ↦ if x ∈ U then (f x : EReal) else ⊤) := by
  refine ⟨fun x ↦ by dsimp only; split_ifs <;> simp, hf.of_eq (Set.ext fun z ↦ ?_)⟩
  simp only [mem_ofPred_eq]
  by_cases hz : Fin.init z ∈ U
  · simp [hz, eq_comm]
  · simp [hz]

/-- Every multivariate polynomial `MvPolynomial.eval · P` coerced to `EReal` is
`IsDefinableEReal D`. -/
theorem isDefinableEReal_mvPolynomial (D : Real.OMinimalStructure) {n : ℕ}
    (P : MvPolynomial (Fin n) ℝ) :
    IsDefinableEReal D (fun x : Fin n → ℝ ↦ (MvPolynomial.eval x P : EReal)) :=
  isDefinableEReal_coe (IsDefinableFun.of_mvPolynomial D (IsDefinable.univ D n) P)

/-- The characteristic indicator `charIndicator S` of any `D`-definable set `S` is
`IsDefinableEReal D`. -/
theorem isDefinableEReal_charIndicator {D : Real.OMinimalStructure} {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : D.IsDefinable S) :
    IsDefinableEReal D (charIndicator S) := by
  refine ⟨fun x ↦ charIndicator_ne_bot S x, ?_⟩
  refine ((hS.preimage_coord Fin.castSucc).inter
    (IsDefinable.coord_eq_const D (Fin.last n) 0)).of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff]
  by_cases hz : Fin.init z ∈ S
  · have hz' : z ∘ Fin.castSucc ∈ S := hz
    simp only [charIndicator_of_mem hz, hz', true_and]
    rw [← EReal.coe_zero, EReal.coe_eq_coe_iff, eq_comm]
  · have hz' : z ∘ Fin.castSucc ∉ S := hz
    simp [charIndicator_of_notMem hz, hz']

/-- The pointwise sum of two `IsDefinableEReal D` functions is `IsDefinableEReal D`. -/
theorem isDefinableEReal_add {D : Real.OMinimalStructure} {n : ℕ}
    {φ₁ φ₂ : (Fin n → ℝ) → EReal}
    (h₁ : IsDefinableEReal D φ₁) (h₂ : IsDefinableEReal D φ₂) :
    IsDefinableEReal D (fun x ↦ φ₁ x + φ₂ x) := by
  refine ⟨fun x ↦ EReal.add_ne_bot_iff.2 ⟨h₁.1 x, h₂.1 x⟩, ?_⟩
  let σ₁ : Fin (n + 1) → Fin ((n + 1) + 2) :=
    Fin.lastCases (Fin.natAdd (n + 1) 0) (fun i ↦ Fin.castAdd 2 i.castSucc)
  let σ₂ : Fin (n + 1) → Fin ((n + 1) + 2) :=
    Fin.lastCases (Fin.natAdd (n + 1) 1) (fun i ↦ Fin.castAdd 2 i.castSucc)
  let Psum : MvPolynomial (Fin ((n + 1) + 2)) ℝ :=
    X (Fin.natAdd (n + 1) 0) + X (Fin.natAdd (n + 1) 1) - X (Fin.castAdd 2 (Fin.last n))
  refine (((h₁.2.preimage_coord σ₁).inter (h₂.2.preimage_coord σ₂)).inter
    (IsDefinable.poly_zero D Psum)).exists_append.of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_ofPred_eq, mem_inter_iff, Psum, map_sub, map_add, eval_X, sub_eq_zero]
  have hinit₁ (y : Fin 2 → ℝ) : Fin.init (Fin.append z y ∘ σ₁) = Fin.init z :=
    funext fun i ↦ by simp [Fin.init, σ₁, Fin.append_left]
  have hinit₂ (y : Fin 2 → ℝ) : Fin.init (Fin.append z y ∘ σ₂) = Fin.init z :=
    funext fun i ↦ by simp [Fin.init, σ₂, Fin.append_left]
  have hlast₁ (y : Fin 2 → ℝ) : (Fin.append z y ∘ σ₁) (Fin.last n) = y 0 := by
    simp [σ₁, Fin.append_right]
  have hlast₂ (y : Fin 2 → ℝ) : (Fin.append z y ∘ σ₂) (Fin.last n) = y 1 := by
    simp [σ₂, Fin.append_right]
  constructor
  · rintro ⟨y, ⟨h1y, h2y⟩, hsum⟩
    rw [hinit₁, hlast₁] at h1y
    rw [hinit₂, hlast₂] at h2y
    rw [Fin.append_right, Fin.append_right, Fin.append_left] at hsum
    rw [h1y, h2y, ← EReal.coe_add, hsum]
  · intro hadd
    have htop₁ : φ₁ (Fin.init z) ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.top_add_of_ne_bot (h₂.1 _)] at hadd
      exact EReal.coe_ne_top _ hadd.symm
    have htop₂ : φ₂ (Fin.init z) ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.add_top_of_ne_bot (h₁.1 _)] at hadd
      exact EReal.coe_ne_top _ hadd.symm
    refine ⟨![(φ₁ (Fin.init z)).toReal, (φ₂ (Fin.init z)).toReal],
      ⟨by rw [hinit₁, hlast₁]; exact (EReal.coe_toReal htop₁ (h₁.1 _)).symm,
       by rw [hinit₂, hlast₂]; exact (EReal.coe_toReal htop₂ (h₂.1 _)).symm⟩, ?_⟩
    rw [Fin.append_right, Fin.append_right, Fin.append_left]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact EReal.coe_eq_coe_iff.1 <| by
      rw [EReal.coe_add, EReal.coe_toReal htop₁ (h₁.1 _), EReal.coe_toReal htop₂ (h₂.1 _), hadd]

/-- Pullback of an `IsDefinableEReal D` function along any linear map
`L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)` is `IsDefinableEReal D`. -/
theorem isDefinableEReal_comp_linearMap {D : Real.OMinimalStructure} {m n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ)
    (L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    IsDefinableEReal D (fun x ↦ φ (L x)) := by
  refine ⟨fun x ↦ hφ.1 (L x), ?_⟩
  let p : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℝ :=
    Fin.lastCases (X (Fin.last m))
      (fun i ↦ ∑ j : Fin m, C (L (Pi.single j 1) i) * X j.castSucc)
  let f : (Fin (m + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun z k ↦ MvPolynomial.eval z (p k)
  have hf_map : D.IsDefinableMap Set.univ f :=
    ⟨IsDefinable.univ D _, fun k ↦ IsDefinableFun.of_mvPolynomial D (IsDefinable.univ D _) (p k)⟩
  refine (IsDefinable.preimage_map hf_map hφ.2).of_eq (Set.ext fun z ↦ ?_)
  have hinit : Fin.init (f z) = L (Fin.init z) := by
    ext i
    simp only [f, Fin.init, p, Fin.lastCases_castSucc, map_sum, map_mul, eval_C, eval_X]
    have hdecomp : Fin.init z = ∑ j : Fin m, (Fin.init z j) • Pi.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hdecomp, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]; rfl
  have hlast : f z (Fin.last n) = z (Fin.last m) := by simp [f, p]
  simp only [mem_ofPred_eq, mem_univ, true_and, hinit, hlast]

/-- Pullback of an `IsDefinableEReal D` function along a linear equivalence is
`IsDefinableEReal D`. -/
theorem isDefinableEReal_comp_linearEquiv {D : Real.OMinimalStructure} {m n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ)
    (e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    IsDefinableEReal D (φ ∘ e) :=
  isDefinableEReal_comp_linearMap hφ e.toLinearMap

/-- Pullback of an `IsDefinableEReal D` function along a coordinate reindexing `σ : Fin n → Fin m`
is `IsDefinableEReal D`. -/
theorem isDefinableEReal_preimage_coord {D : Real.OMinimalStructure} {m n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (σ : Fin n → Fin m) :
    IsDefinableEReal D (fun x : Fin m → ℝ ↦ φ (x ∘ σ)) :=
  isDefinableEReal_comp_linearMap hφ
    { toFun := fun x ↦ x ∘ σ, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Exact equivalence between `VariationalAnalysis.IsSemialgebraicEReal` and
`VariationalAnalysis.OMinimalDefinable.IsDefinableEReal Real.semialgebraicOMinimalStructure`. -/
theorem isSemialgebraicEReal_iff_isDefinableEReal {n : ℕ} {φ : (Fin n → ℝ) → EReal} :
    IsSemialgebraicEReal φ ↔ IsDefinableEReal Real.semialgebraicOMinimalStructure φ := by
  simp [isSemialgebraicEReal_iff, isDefinableEReal_iff]

end DefinableEReal

/-! ### Coordinate Dual Representation, Fréchet Subdifferential Graph, and Skolem Curves -/

section DefinableSubdiff

private def coordDual {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

private lemma coordDual_apply {n : ℕ} (v y : Fin n → ℝ) :
    coordDual v y = ∑ i : Fin n, v i * y i := by
  simp [coordDual, smul_eq_mul]

private lemma coordDual_of_clm {n : ℕ} (ξ : (Fin n → ℝ) →L[ℝ] ℝ) :
    coordDual (fun i ↦ ξ (Pi.single i 1)) = ξ := by
  ext y
  rw [coordDual_apply]
  have hdecomp : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hdecomp, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

private lemma norm_coordDual {n : ℕ} (v : Fin n → ℝ) :
    ‖coordDual v‖ = ∑ i : Fin n, |v i| := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun y ↦ ?_
    rw [coordDual_apply, Real.norm_eq_abs, Finset.sum_mul]
    calc |∑ i : Fin n, v i * y i|
        ≤ ∑ i : Fin n, |v i * y i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |v i| * |y i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin n, |v i| * ‖y‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i)
            (abs_nonneg _)
  · let y : Fin n → ℝ := fun i ↦ if 0 ≤ v i then 1 else -1
    have hy_norm : ‖y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
      dsimp [y]; split_ifs <;> simp
    have hval : coordDual v y = ∑ i : Fin n, |v i| := by
      rw [coordDual_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [y]; split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (not_le.1 h)]
    calc ∑ i : Fin n, |v i|
        = ‖coordDual v y‖ := by
          rw [hval, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      _ ≤ ‖coordDual v‖ * ‖y‖ := (coordDual v).le_opNorm y
      _ ≤ ‖coordDual v‖ * 1 := mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)
      _ = ‖coordDual v‖ := mul_one _

private lemma isDefinableFun_l1Norm {D : Real.OMinimalStructure} (n : ℕ) :
    D.IsDefinableFun Set.univ (fun v : Fin n → ℝ ↦ ∑ i : Fin n, |v i|) := by
  have hsum : ∀ s : Finset (Fin n),
      D.IsDefinableFun Set.univ (fun v : Fin n → ℝ ↦ ∑ i ∈ s, |v i|) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using IsDefinableFun.const (IsDefinable.univ D n) 0
    | insert a s ha ih =>
      exact ((IsDefinableFun.proj (IsDefinable.univ D n) a).abs.add ih).congr fun v _ ↦ by
        simp [Finset.sum_insert ha]
  exact hsum Finset.univ

private lemma real_le_mul_pi_norm_iff {n : ℕ} {A ε : ℝ} (hε : 0 < ε) (d : Fin n → ℝ) :
    A ≤ ε * ‖d‖ ↔ A ≤ 0 ∨ ∃ i : Fin n, A ≤ ε * d i ∨ A ≤ -(ε * d i) := by
  constructor
  · intro hle
    by_cases h0 : ‖d‖ = 0
    · left; rw [h0, mul_zero] at hle; exact hle
    · right
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        exact h0 (by rw [Pi.norm_def, hempty]; simp)
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j ↦ ‖d j‖₊)
      have hnorm : ‖d‖ = |d i| := by rw [Pi.norm_def, hi, coe_nnNorm, Real.norm_eq_abs]
      rw [hnorm] at hle
      refine ⟨i, ?_⟩
      rcases le_total 0 (d i) with hd | hd
      · left; rwa [abs_of_nonneg hd] at hle
      · right; rw [abs_of_nonpos hd] at hle; linarith
  · rintro (h0 | ⟨i, h1 | h2⟩)
    · exact h0.trans (mul_nonneg hε.le (norm_nonneg d))
    · have hd : d i ≤ ‖d‖ := (le_abs_self (d i)).trans
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i)
      exact h1.trans (mul_le_mul_of_nonneg_left hd hε.le)
    · have hd : -d i ≤ ‖d‖ := (neg_le_abs (d i)).trans
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i)
      calc A ≤ -(ε * d i) := h2
        _ = ε * (-d i) := by ring
        _ ≤ ε * ‖d‖ := mul_le_mul_of_nonneg_left hd hε.le

/-- **Definability of the Fréchet subdifferential graph**: for every `IsDefinableEReal D`
functional `φ : (Fin n → ℝ) → EReal`, the graph
`{(x, v) ∈ ℝⁿ × ℝⁿ | (∑ i, vᵢ · projᵢ) ∈ frechetSubdiff φ x}` is `D`-definable. -/
theorem isDefinable_frechetSubdiff_graph {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) :
    D.IsDefinable {z : Fin (n + n) → ℝ |
      (∑ i : Fin n, splitRight z i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) ∈
          frechetSubdiff φ (splitLeft z)} := by
  let Gφ : Set (Fin (n + 1) → ℝ) := {z | φ (Fin.init z) = (z (Fin.last n) : EReal)}
  have hGφ : D.IsDefinable Gφ := hφ.2
  let N : ℕ := (((n + n) + 1) + 1) + 1
  let ix : Fin n → Fin (N + (n + 1)) :=
    fun i ↦ Fin.castAdd (n + 1) (Fin.castAdd n i).castSucc.castSucc.castSucc
  let iv : Fin n → Fin (N + (n + 1)) :=
    fun i ↦ Fin.castAdd (n + 1) (Fin.natAdd n i).castSucc.castSucc.castSucc
  let ir : Fin (N + (n + 1)) := Fin.castAdd (n + 1) (Fin.last (n + n)).castSucc.castSucc
  let iε : Fin (N + (n + 1)) := Fin.castAdd (n + 1) (Fin.last ((n + n) + 1)).castSucc
  let iδ : Fin (N + (n + 1)) := Fin.castAdd (n + 1) (Fin.last (((n + n) + 1) + 1))
  let iy : Fin n → Fin (N + (n + 1)) := fun i ↦ Fin.natAdd N i.castSucc
  let is' : Fin (N + (n + 1)) := Fin.natAdd N (Fin.last n)
  let σd : Fin ((n + n) + 1) → Fin (N + (n + 1)) := Fin.lastCases iδ (Fin.addCases iy ix)
  let H₁ := {w : Fin (N + (n + 1)) → ℝ | w ∘ σd ∈
    {u : Fin ((n + n) + 1) → ℝ |
      dist (splitLeft (Fin.init u)) (splitRight (Fin.init u)) < u (Fin.last (n + n))}}
  let H₂ := {w : Fin (N + (n + 1)) → ℝ | w ∘ Fin.natAdd N ∈ Gφ}
  let Pdiff : MvPolynomial (Fin (N + (n + 1))) ℝ :=
    X ir + (∑ i : Fin n, X (iv i) * (X (iy i) - X (ix i))) - X is'
  let Q := {w : Fin (N + (n + 1)) → ℝ | MvPolynomial.eval w Pdiff ≤ 0} ∪
    ⋃ i : Fin n,
      ({w | MvPolynomial.eval w Pdiff ≤ MvPolynomial.eval w (X iε * (X (iy i) - X (ix i)))} ∪
       {w | MvPolynomial.eval w Pdiff ≤ MvPolynomial.eval w (-(X iε * (X (iy i) - X (ix i))))})
  have hBody : D.IsDefinable ((H₁ ∩ H₂)ᶜ ∪ Q) :=
    (((IsDefinable.dist_lt D n).preimage_coord σd).inter
      (hGφ.preimage_coord (Fin.natAdd N))).compl.union
      (((IsDefinable.poly_le D Pdiff 0).of_eq (by ext w; simp)).union
        (IsDefinable.iUnion_fin fun i ↦
          (IsDefinable.poly_le D Pdiff (X iε * (X (iy i) - X (ix i)))).union
            (IsDefinable.poly_le D Pdiff (-(X iε * (X (iy i) - X (ix i)))))))
  have hL3 := ((IsDefinable.const_lt_coord D 0 (Fin.last (((n + n) + 1) + 1))).inter
    hBody.forall_append).exists_snoc
  have hL4 :=
    ((IsDefinable.const_lt_coord D 0 (Fin.last ((n + n) + 1))).compl.union hL3).forall_snoc
  let σxr : Fin (n + 1) → Fin ((n + n) + 1) :=
    Fin.lastCases (Fin.last (n + n)) (fun i ↦ (Fin.castAdd n i).castSucc)
  refine ((hGφ.preimage_coord σxr).inter hL4).exists_snoc.of_eq (Set.ext fun z ↦ ?_)
  set x : Fin n → ℝ := splitLeft z
  set v : Fin n → ℝ := splitRight z
  have hxr : ∀ r : ℝ, Fin.snoc z r ∘ σxr = Fin.snoc x r := fun r ↦ by
    ext k; refine Fin.lastCases (by simp [σxr]) (fun i ↦ by
      simp only [Function.comp_apply, σxr, Fin.lastCases_castSucc, Fin.snoc_castSucc]; rfl) k
  have hbody_iff : ∀ (r ε δ : ℝ) (ys : Fin (n + 1) → ℝ),
      Fin.append (Fin.snoc (Fin.snoc (Fin.snoc z r) ε) δ) ys ∈ (H₁ ∩ H₂)ᶜ ∪ Q ↔
      (dist (Fin.init ys) x < δ → φ (Fin.init ys) = (ys (Fin.last n) : EReal) →
        (r + (∑ i : Fin n, v i * (Fin.init ys i - x i)) - ys (Fin.last n) ≤ 0 ∨
          ∃ i : Fin n,
            r + (∑ j : Fin n, v j * (Fin.init ys j - x j)) - ys (Fin.last n) ≤
              ε * (Fin.init ys i - x i) ∨
            r + (∑ j : Fin n, v j * (Fin.init ys j - x j)) - ys (Fin.last n) ≤
              -(ε * (Fin.init ys i - x i)))) := fun r ε δ ys ↦ by
    set w := Fin.append (Fin.snoc (Fin.snoc (Fin.snoc z r) ε) δ) ys
    have hw_x (i : Fin n) : w (ix i) = x i := by
      simp only [w, ix, Fin.append_left, Fin.snoc_castSucc]; rfl
    have hw_v (i : Fin n) : w (iv i) = v i := by
      simp only [w, iv, Fin.append_left, Fin.snoc_castSucc]; rfl
    have hw_r : w ir = r := by simp [w, ir, Fin.append_left]
    have hw_ε : w iε = ε := by simp [w, iε, Fin.append_left]
    have hw_δ : w iδ = δ := by simp [w, iδ, Fin.append_left]
    have hw_y (i : Fin n) : w (iy i) = Fin.init ys i := Fin.append_right _ ys i.castSucc
    have hw_s : w is' = ys (Fin.last n) := Fin.append_right _ ys (Fin.last n)
    have hσd_L : splitLeft (Fin.init (w ∘ σd)) = Fin.init ys := funext fun i ↦ by
      change w (σd (Fin.castAdd n i).castSucc) = _
      dsimp only [σd]; rw [Fin.lastCases_castSucc, Fin.addCases_left, hw_y]
    have hσd_R : splitRight (Fin.init (w ∘ σd)) = x := funext fun i ↦ by
      change w (σd (Fin.natAdd n i).castSucc) = _
      dsimp only [σd]; rw [Fin.lastCases_castSucc, Fin.addCases_right, hw_x]
    have hσd_last : (w ∘ σd) (Fin.last (n + n)) = δ := by
      change w (σd (Fin.last (n + n))) = _; dsimp only [σd]; rw [Fin.lastCases_last, hw_δ]
    have hH₂_iff : w ∈ H₂ ↔ φ (Fin.init ys) = (ys (Fin.last n) : EReal) := by
      have : w ∘ Fin.natAdd N = ys := funext fun k ↦ Fin.append_right _ _ k
      change w ∘ Fin.natAdd N ∈ Gφ ↔ _; rw [this]; rfl
    have hPdiff : MvPolynomial.eval w Pdiff =
        r + (∑ i : Fin n, v i * (Fin.init ys i - x i)) - ys (Fin.last n) := by
      simp only [Pdiff, map_sub, map_add, map_sum, map_mul, eval_X, hw_r, hw_v, hw_y, hw_x, hw_s]
    have hH₁_iff : w ∈ H₁ ↔ dist (Fin.init ys) x < δ := by
      change dist (splitLeft (Fin.init (w ∘ σd))) (splitRight (Fin.init (w ∘ σd))) <
        (w ∘ σd) (Fin.last (n + n)) ↔ _
      rw [hσd_L, hσd_R, hσd_last]
    have hQ_iff : w ∈ Q ↔
        (r + (∑ i : Fin n, v i * (Fin.init ys i - x i)) - ys (Fin.last n) ≤ 0 ∨
          ∃ i : Fin n,
            r + (∑ j : Fin n, v j * (Fin.init ys j - x j)) - ys (Fin.last n) ≤
              ε * (Fin.init ys i - x i) ∨
            r + (∑ j : Fin n, v j * (Fin.init ys j - x j)) - ys (Fin.last n) ≤
              -(ε * (Fin.init ys i - x i))) := by
      simp only [Q, mem_union, mem_iUnion]
      change (MvPolynomial.eval w Pdiff ≤ 0 ∨
        ∃ i : Fin n,
          MvPolynomial.eval w Pdiff ≤ MvPolynomial.eval w (X iε * (X (iy i) - X (ix i))) ∨
          MvPolynomial.eval w Pdiff ≤ MvPolynomial.eval w (-(X iε * (X (iy i) - X (ix i))))) ↔ _
      simp only [hPdiff, map_neg, map_mul, map_sub, eval_X, hw_ε, hw_y, hw_x]
    rw [mem_union, mem_compl_iff, mem_inter_iff, hH₁_iff, hH₂_iff, hQ_iff]
    exact ⟨fun h ha hb ↦ h.elim (fun hab ↦ False.elim (hab ⟨ha, hb⟩)) id,
      fun h ↦ (em (dist (Fin.init ys) x < δ ∧
        φ (Fin.init ys) = (ys (Fin.last n) : EReal))).elim
        (fun hab ↦ Or.inr (h hab.1 hab.2)) Or.inl⟩
  change _ ↔ coordDual v ∈ frechetSubdiff φ x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, Fin.snoc_last,
    hxr, Gφ, Fin.init_snoc, not_lt]
  rw [mem_frechetSubdiff_iff_exists_pos]
  constructor
  · rintro ⟨r, hφx, hall⟩
    refine ⟨hφ.1 x, by rw [hφx]; exact EReal.coe_ne_top r, fun ε hε ↦ ?_⟩
    rcases hall ε with hle0 | ⟨δ, hδ, hys⟩
    · exact absurd hε hle0.not_gt
    · refine ⟨δ, hδ, fun y hy_norm ↦ ?_⟩
      generalize hφy : φ y = zy
      induction zy with
      | bot => exact False.elim (hφ.1 y hφy)
      | top => exact le_top
      | coe s =>
        have hstep := (hbody_iff r ε δ (Fin.snoc y s)).1 (hys (Fin.snoc y s))
        rw [Fin.init_snoc, Fin.snoc_last] at hstep
        have hle := (real_le_mul_pi_norm_iff hε (y - x)).2
          (hstep (by simpa [dist_eq_norm] using hy_norm) hφy)
        rw [hφx, EReal.toReal_coe, EReal.coe_le_coe_iff, coordDual_apply]
        change r + (∑ i : Fin n, v i * (y i - x i)) - ε * ‖y - x‖ ≤ s
        linarith
  · rintro ⟨hbot, htop, hall⟩
    refine ⟨(φ x).toReal, (EReal.coe_toReal htop hbot).symm, fun ε ↦ ?_⟩
    by_cases hε : 0 < ε
    · right
      obtain ⟨δ, hδ, hball⟩ := hall ε hε
      refine ⟨δ, hδ, fun ys ↦ (hbody_iff (φ x).toReal ε δ ys).2 fun hdist hφy ↦ ?_⟩
      have hineq := hball (Fin.init ys) (by simpa [dist_eq_norm] using hdist)
      rw [hφy, EReal.coe_le_coe_iff, coordDual_apply] at hineq
      have hineq' : (φ x).toReal + (∑ i : Fin n, v i * (Fin.init ys i - x i)) -
          ε * ‖Fin.init ys - x‖ ≤ ys (Fin.last n) := hineq
      exact (real_le_mul_pi_norm_iff hε (Fin.init ys - x)).1 (by linarith)
    · exact Or.inl (not_lt.1 hε)

private lemma isDefinableFun_fiber_sInf {D : Real.OMinimalStructure} {n : ℕ} {δ₀ : ℝ}
    {A : Set (Fin (1 + (n + n)) → ℝ)} (hA : D.IsDefinable A)
    (hsub : ∀ t ∈ Set.Ioo 0 δ₀, ∃ z : Fin (n + n) → ℝ, Fin.append ![t] z ∈ A) :
    D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀}
      (fun u ↦ sInf {r : ℝ | ∃ z : Fin (n + n) → ℝ,
        Fin.append ![u 0] z ∈ A ∧ r = ∑ i : Fin n, |splitRight z i|}) := by
  let l1 : (Fin n → ℝ) → ℝ := fun v ↦ ∑ i : Fin n, |v i|
  have hl1_def : D.IsDefinableFun Set.univ l1 := isDefinableFun_l1Norm n
  let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
  have hU₀ : D.IsDefinable U₀ :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
  let σA₁ : Fin (1 + (n + n)) → Fin (2 + (n + n)) :=
    Fin.addCases (fun _ ↦ Fin.castAdd (n + n) 0) (fun j ↦ Fin.natAdd 2 j)
  have hlb : D.IsDefinable {u : Fin 2 → ℝ | ∀ z : Fin (n + n) → ℝ,
      Fin.append ![u 0] z ∈ A → u 1 ≤ l1 (splitRight z)} := by
    have hcomp_l1 : D.IsDefinableFun Set.univ
        (fun w : Fin (2 + (n + n)) → ℝ ↦ l1 (splitRight (splitRight w))) :=
      hl1_def.comp_map ⟨IsDefinable.univ D _, fun i ↦
        IsDefinableFun.proj (IsDefinable.univ D _) (Fin.natAdd 2 (Fin.natAdd n i))⟩
        (fun _ _ ↦ trivial)
    have hle_set : D.IsDefinable {w : Fin (2 + (n + n)) → ℝ |
        w (Fin.castAdd (n + n) 1) ≤ l1 (splitRight (splitRight w))} :=
      (IsDefinable.le_fun (IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd (n + n) 1))
        hcomp_l1).of_eq (by ext w; simp)
    refine (((hA.preimage_coord σA₁).compl).union hle_set).forall_append.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Fin.append_left, splitRight_append]
    refine forall_congr' fun z ↦ ?_
    have hσeq : Fin.append u z ∘ σA₁ = Fin.append ![u 0] z := by
      ext k; refine Fin.addCases (fun i ↦ by fin_cases i; simp [σA₁, Fin.append_left])
        (fun j ↦ by simp [σA₁, Fin.append_right]) k
    rw [hσeq]; tauto
  let σA₂ : Fin (1 + (n + n)) → Fin (3 + (n + n)) :=
    Fin.addCases (fun _ ↦ Fin.castAdd (n + n) 0) (fun j ↦ Fin.natAdd 3 j)
  have hub : D.IsDefinable {u : Fin 2 → ℝ | ∀ ε > (0 : ℝ), ∃ z : Fin (n + n) → ℝ,
      Fin.append ![u 0] z ∈ A ∧ l1 (splitRight z) < u 1 + ε} := by
    have hcomp_l1 : D.IsDefinableFun Set.univ
        (fun w : Fin (3 + (n + n)) → ℝ ↦ l1 (splitRight (splitRight w))) :=
      hl1_def.comp_map ⟨IsDefinable.univ D _, fun i ↦
        IsDefinableFun.proj (IsDefinable.univ D _) (Fin.natAdd 3 (Fin.natAdd n i))⟩
        (fun _ _ ↦ trivial)
    have hsum_fun : D.IsDefinableFun Set.univ
        (fun w : Fin (3 + (n + n)) → ℝ ↦
          w (Fin.castAdd (n + n) 1) + w (Fin.castAdd (n + n) (Fin.last 2))) :=
      (IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd (n + n) 1)).add
        (IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd (n + n) (Fin.last 2)))
    have hlt_set : D.IsDefinable {w : Fin (3 + (n + n)) → ℝ |
        l1 (splitRight (splitRight w)) <
          w (Fin.castAdd (n + n) 1) + w (Fin.castAdd (n + n) (Fin.last 2))} :=
      (IsDefinable.lt_fun hcomp_l1 hsum_fun).of_eq (by ext w; simp)
    have hex_z := ((hA.preimage_coord σA₂).inter hlt_set).exists_append
    refine ((IsDefinable.const_lt_coord D 0 (Fin.last 2)).compl.union hex_z).forall_snoc.of_eq
      (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, Fin.snoc_last]
    refine forall_congr' fun ε ↦ ?_
    have hiff : (∃ z : Fin (n + n) → ℝ, Fin.append (Fin.snoc u ε) z ∘ σA₂ ∈ A ∧
        l1 (splitRight (splitRight (Fin.append (Fin.snoc u ε) z))) <
          Fin.append (Fin.snoc u ε) z (Fin.castAdd (n + n) 1) +
          Fin.append (Fin.snoc u ε) z (Fin.castAdd (n + n) (Fin.last 2))) ↔
      (∃ z : Fin (n + n) → ℝ, Fin.append ![u 0] z ∈ A ∧ l1 (splitRight z) < u 1 + ε) := by
      refine exists_congr fun z ↦ ?_
      have hσeq : Fin.append (Fin.snoc u ε) z ∘ σA₂ = Fin.append ![u 0] z := by
        ext k; refine Fin.addCases (fun i ↦ by
          fin_cases i; change Fin.append (Fin.snoc u ε) z (Fin.castAdd (n + n) 0) = u 0
          rw [Fin.append_left]; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) ε u 0)
          (fun j ↦ by simp [σA₂, Fin.append_right]) k
      have h1 : Fin.append (Fin.snoc u ε) z (Fin.castAdd (n + n) 1) = u 1 := by
        rw [Fin.append_left]; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) ε u 1
      have h2 : Fin.append (Fin.snoc u ε) z (Fin.castAdd (n + n) (Fin.last 2)) = ε := by
        rw [Fin.append_left]; exact Fin.snoc_last (α := fun _ ↦ ℝ) ε u
      rw [hσeq, h1, h2, splitRight_append]
    rw [hiff]; tauto
  refine ((hU₀.preimage_coord Fin.castSucc).inter (hlb.inter hub)).of_eq (Set.ext fun u ↦ ?_)
  change (Fin.init u ∈ U₀ ∧
      (∀ z : Fin (n + n) → ℝ, Fin.append ![u 0] z ∈ A → u 1 ≤ l1 (splitRight z)) ∧
      (∀ ε > (0 : ℝ), ∃ z : Fin (n + n) → ℝ,
        Fin.append ![u 0] z ∈ A ∧ l1 (splitRight z) < u 1 + ε)) ↔
    (Fin.init u ∈ U₀ ∧ u 1 = sInf {r : ℝ | ∃ z : Fin (n + n) → ℝ,
      Fin.append ![u 0] z ∈ A ∧ r = l1 (splitRight z)})
  refine and_congr_right fun hu0 ↦ ?_
  have hne : ({r : ℝ | ∃ z : Fin (n + n) → ℝ,
      Fin.append ![u 0] z ∈ A ∧ r = l1 (splitRight z)}).Nonempty := by
    obtain ⟨z, hz⟩ := hsub (u 0) hu0; exact ⟨l1 (splitRight z), z, hz, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ z : Fin (n + n) → ℝ,
      Fin.append ![u 0] z ∈ A ∧ r = l1 (splitRight z)} :=
    ⟨0, by rintro _ ⟨z, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm (le_csInf hne (by rintro _ ⟨z, hz, rfl⟩; exact h1 z hz))
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨z, hz, hlt⟩ := h2 ε hε
    exact (csInf_le hbdd ⟨z, hz, rfl⟩).trans hlt.le
  · intro heq; rw [heq]
    refine ⟨fun z hz ↦ csInf_le hbdd ⟨z, hz, rfl⟩, fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
    exact ⟨z, hz, hlt⟩

private lemma exists_skolem_curve_of_fiber_sInf {D : Real.OMinimalStructure} {n : ℕ} {δ₀ : ℝ}
    {A : Set (Fin (1 + (n + n)) → ℝ)} {g : ℝ → ℝ}
    (hA : D.IsDefinable A)
    (hg_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ g (u 0)))
    (hex : ∀ t ∈ Set.Ioo 0 δ₀, ∃ z : Fin (n + n) → ℝ,
      Fin.append ![t] z ∈ A ∧ ∑ i : Fin n, |splitRight z i| ≤ 2 * g t + t) :
    ∃ s : (Fin 1 → ℝ) → (Fin (n + n) → ℝ),
      D.IsDefinableMap Set.univ s ∧
      ∀ t ∈ Set.Ioo 0 δ₀,
        Fin.append ![t] (s ![t]) ∈ A ∧
        ∑ i : Fin n, |splitRight (s ![t]) i| ≤ 2 * g t + t := by
  let W : Set (Fin (1 + (n + n)) → ℝ) := {w | 0 < w 0 ∧ w 0 < δ₀}
  have hW : D.IsDefinable W :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
  have hl1_W : D.IsDefinableFun W (fun w ↦ ∑ i : Fin n, |splitRight (splitRight w) i|) :=
    (isDefinableFun_l1Norm (D := D) n).comp_map
      ⟨hW, fun i ↦ IsDefinableFun.proj hW (Fin.natAdd 1 (Fin.natAdd n i))⟩ (fun _ _ ↦ trivial)
  have hg_W : D.IsDefinableFun W (fun w ↦ g (w 0)) :=
    hg_def.comp_map (f := fun w : Fin (1 + (n + n)) → ℝ ↦ ![w 0])
      ⟨hW, fun i ↦ by fin_cases i; exact IsDefinableFun.proj hW 0⟩ (fun _ hw ↦ hw)
  have hrhs_W : D.IsDefinableFun W (fun w ↦ 2 * g (w 0) + w 0) :=
    ((IsDefinableFun.const hW 2).mul hg_W).add (IsDefinableFun.proj hW 0)
  have hB : D.IsDefinable {w : Fin (1 + (n + n)) → ℝ | w 0 ∈ Set.Ioo 0 δ₀ ∧ w ∈ A ∧
      ∑ i : Fin n, |splitRight (splitRight w) i| ≤ 2 * g (w 0) + w 0} :=
    (hA.inter (IsDefinable.le_fun hl1_W hrhs_W)).of_eq (by
      ext w; simp only [W, mem_inter_iff, mem_ofPred_eq, mem_Ioo]; tauto)
  obtain ⟨s, hs_map, hs_sel⟩ := exists_definableMap_skolem (p := 1) (m := n + n) hB
  refine ⟨s, hs_map, fun t ht ↦ ?_⟩
  have h0 (z : Fin (n + n) → ℝ) : Fin.append ![t] z 0 = t := rfl
  obtain ⟨z, hzA, hzle⟩ := hex t ht
  have hsel := hs_sel ![t] ⟨z, ht, hzA, by rw [h0 z, splitRight_append]; exact hzle⟩
  exact ⟨hsel.2.1, by have h2 := hsel.2.2; rw [h0, splitRight_append] at h2; exact h2⟩

private lemma isDefinable_subdiff_level_fiber {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (x₀ : Fin n → ℝ) :
    D.IsDefinable
      {w : Fin (1 + (n + n)) → ℝ | 0 < w 0 ∧ dist (splitLeft (splitRight w)) x₀ ≤ 1 ∧
        φ (splitLeft (splitRight w)) = (w 0 : EReal) ∧
        coordDual (splitRight (splitRight w)) ∈
          frechetSubdiff φ (splitLeft (splitRight w))} := by
  have hGφ : D.IsDefinable {z | φ (Fin.init z) = (z (Fin.last n) : EReal)} := hφ.2
  have h1 : D.IsDefinable {w : Fin (1 + (n + n)) → ℝ | 0 < w 0} :=
    IsDefinable.const_lt_coord D 0 0
  have h2 : D.IsDefinable
      {w : Fin (1 + (n + n)) → ℝ | dist (splitLeft (splitRight w)) x₀ ≤ 1} := by
    refine ((isDefinable_pi_Icc D (fun i ↦ x₀ i - 1) (fun i ↦ x₀ i + 1)).preimage_coord
      (fun i : Fin n ↦ Fin.natAdd 1 (Fin.castAdd n i))).of_eq (Set.ext fun w ↦ ?_)
    simp only [mem_ofPred_eq, mem_univ_pi, mem_Icc, Function.comp_apply,
      dist_pi_le_iff zero_le_one, Real.dist_eq, abs_le]
    refine forall_congr' fun i ↦ ?_
    change (x₀ i - 1 ≤ w _ ∧ w _ ≤ x₀ i + 1) ↔ (-1 ≤ w _ - x₀ i ∧ w _ - x₀ i ≤ 1)
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  let σφ : Fin (n + 1) → Fin (1 + (n + n)) :=
    Fin.lastCases 0 (fun i ↦ Fin.natAdd 1 (Fin.castAdd n i))
  have h3 : D.IsDefinable
      {w : Fin (1 + (n + n)) → ℝ | φ (splitLeft (splitRight w)) = (w 0 : EReal)} :=
    (hGφ.preimage_coord σφ).of_eq (Set.ext fun w ↦ by
      have hinit : Fin.init (w ∘ σφ) = splitLeft (splitRight w) := funext fun i ↦ by
        simp only [Fin.init, Function.comp_apply, σφ, Fin.lastCases_castSucc]; rfl
      change (φ (Fin.init (w ∘ σφ)) = ((w ∘ σφ) (Fin.last n) : EReal)) ↔ _
      rw [hinit]; simp [σφ])
  have h4 := (isDefinable_frechetSubdiff_graph hφ).preimage_splitRight (p := 1)
  exact ((h1.inter h2).inter (h3.inter h4)).of_eq (by
    ext w; simp only [coordDual, mem_inter_iff, mem_ofPred_eq]; tauto)

/-- **Subdifferential level-fiber Skolem dichotomy**: for any `IsDefinableEReal D` functional `φ`
and base point `x₀`, either `SatisfiesSubdiffKLOn φ (Metric.ball x₀ (1 / 2)) 0 η
(TauCeti.lojasiewiczProfile 1 0)` holds vacuously for some `η > 0`, or there exist `δ₀ > 0`, a
`D`-definable minimum-norm envelope `g : ℝ → ℝ`, a `D`-definable curve `γ : ℝ → Fin n → ℝ` in
`Metric.closedBall x₀ 1`, and Fréchet subgradients `v t ∈ frechetSubdiff φ (γ t)` with
`φ (γ t) = t`, `‖v t‖ ≤ 2 * g t + t`, and limiting subgradient lower-bound approximation for
points near `x₀` at levels in `(0, δ₀)`. -/
theorem exists_skolem_subdiff_curve_of_isDefinableEReal {D : Real.OMinimalStructure} {n : ℕ}
    {φ : (Fin n → ℝ) → EReal} (hφ : IsDefinableEReal D φ) (x₀ : Fin n → ℝ) :
    (∃ η > (0 : ℝ),
      SatisfiesSubdiffKLOn φ (Metric.ball x₀ (1 / 2)) 0 η (TauCeti.lojasiewiczProfile 1 0)) ∨
    ∃ (δ₀ : ℝ) (g : ℝ → ℝ) (γ : ℝ → Fin n → ℝ) (v : ℝ → (Fin n → ℝ) →L[ℝ] ℝ),
      0 < δ₀ ∧
      D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ g (u 0)) ∧
      (∀ i : Fin n, D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ γ (u 0) i)) ∧
      (∀ t ∈ Set.Ioo 0 δ₀, 0 ≤ g t ∧ dist (γ t) x₀ ≤ 1 ∧ φ (γ t) = (t : EReal) ∧
        v t ∈ frechetSubdiff φ (γ t) ∧ ‖v t‖ ≤ 2 * g t + t) ∧
      (∀ x ∈ Metric.ball x₀ (1 / 2), φ x ≠ ⊥ → φ x ≠ ⊤ → (φ x).toReal ∈ Set.Ioo 0 δ₀ →
        ∀ ξ ∈ limitingSubdiff φ x,
          ∃ (u : ℕ → Fin n → ℝ) (η : ℕ → (Fin n → ℝ) →L[ℝ] ℝ),
            Tendsto u atTop (𝓝 x) ∧
            Tendsto (fun k ↦ (φ (u k)).toReal) atTop (𝓝 (φ x).toReal) ∧
            Tendsto η atTop (𝓝 ξ) ∧
            ∀ᶠ k in atTop, (φ (u k)).toReal ∈ Set.Ioo 0 δ₀ ∧ g (φ (u k)).toReal ≤ ‖η k‖) := by
  let A : Set (Fin (1 + (n + n)) → ℝ) :=
    {w | 0 < w 0 ∧ dist (splitLeft (splitRight w)) x₀ ≤ 1 ∧
      φ (splitLeft (splitRight w)) = (w 0 : EReal) ∧
      coordDual (splitRight (splitRight w)) ∈ frechetSubdiff φ (splitLeft (splitRight w))}
  have hA_def : D.IsDefinable A := isDefinable_subdiff_level_fiber hφ x₀
  let Tset : Set (Fin 1 → ℝ) := {u | ∃ z : Fin (n + n) → ℝ, Fin.append u z ∈ A}
  obtain ⟨δ₀, hδ₀, hsub | hdisj⟩ :=
    hA_def.exists_append.isFiniteUnionOfPointsAndIntervals_fin_one.exists_Ioc_subset_or_disjoint_Ioo
      zero_lt_one
  · right
    have hδ₀_pos : 0 < δ₀ := hδ₀.1
    let g : ℝ → ℝ := fun t ↦ sInf {r : ℝ | ∃ z : Fin (n + n) → ℝ,
      Fin.append ![t] z ∈ A ∧ r = ∑ i : Fin n, |splitRight z i|}
    have hgt_ne : ∀ t ∈ Set.Ioo 0 δ₀, ({r : ℝ | ∃ z : Fin (n + n) → ℝ,
        Fin.append ![t] z ∈ A ∧ r = ∑ i : Fin n, |splitRight z i|}).Nonempty := fun t ht ↦ by
      obtain ⟨z, hz⟩ := hsub ht; exact ⟨_, z, hz, rfl⟩
    have hgt_bdd : ∀ t : ℝ, BddBelow {r : ℝ | ∃ z : Fin (n + n) → ℝ,
        Fin.append ![t] z ∈ A ∧ r = ∑ i : Fin n, |splitRight z i|} :=
      fun _ ↦ ⟨0, by rintro _ ⟨z, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _⟩
    have hg_nonneg : ∀ t ∈ Set.Ioo 0 δ₀, 0 ≤ g t := fun t ht ↦
      le_csInf (hgt_ne t ht) (by
        rintro _ ⟨z, _, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hg_le : ∀ (t : ℝ) (z : Fin (n + n) → ℝ),
        Fin.append ![t] z ∈ A → g t ≤ ∑ i : Fin n, |splitRight z i| :=
      fun t z hz ↦ csInf_le (hgt_bdd t) ⟨z, hz, rfl⟩
    have hg_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ g (u 0)) :=
      isDefinableFun_fiber_sInf hA_def fun t ht ↦ hsub ht
    obtain ⟨s, hs_map, hs_sel⟩ := exists_skolem_curve_of_fiber_sInf hA_def hg_def fun t ht ↦ by
      obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hgt_ne t ht)
        (lt_add_of_pos_right (g t) ht.1)
      exact ⟨z, hz, by linarith [hg_nonneg t ht]⟩
    let γ : ℝ → Fin n → ℝ := fun t ↦ splitLeft (s ![t])
    let v : ℝ → (Fin n → ℝ) →L[ℝ] ℝ := fun t ↦ coordDual (splitRight (s ![t]))
    let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
    have hU₀ : D.IsDefinable U₀ :=
      (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
    refine ⟨δ₀, g, γ, v, hδ₀_pos, hg_def, fun i ↦ ?_, fun t ht ↦ ?_, fun x hx _ _ hval ξ hξ ↦ ?_⟩
    · exact ((hs_map.2 (Fin.castAdd n i)).mono hU₀ (subset_univ _)).congr fun u _ ↦ by
        have hu : ![u 0] = u := by ext j; fin_cases j; rfl
        dsimp only [γ]; rw [hu]; rfl
    · refine ⟨hg_nonneg t ht,
        by simpa only [γ, splitRight_append] using (hs_sel t ht).1.2.1,
        by
          have h := (hs_sel t ht).1.2.2.1
          rw [show Fin.append ![t] (s ![t]) 0 = t from rfl, splitRight_append] at h; exact h,
        by simpa only [γ, v, splitRight_append] using (hs_sel t ht).1.2.2.2,
        by rw [show v t = coordDual (splitRight (s ![t])) from rfl, norm_coordDual]
           exact (hs_sel t ht).2⟩
    · rcases hξ with ⟨_, _, u, η, hmem, hu, hφu, hη_lim⟩
      refine ⟨u, η, hu, hφu, hη_lim, ?_⟩
      have hdist_ev : ∀ᶠ k in atTop, dist (u k) x₀ ≤ 1 :=
        (hu.eventually (Metric.isOpen_ball.mem_nhds hx)).mono fun k hk ↦
          (Metric.mem_ball.1 hk).le.trans (by norm_num)
      have hval_ev : ∀ᶠ k in atTop, (φ (u k)).toReal ∈ Set.Ioo 0 δ₀ :=
        hφu.eventually (isOpen_Ioo.mem_nhds hval)
      filter_upwards [hdist_ev, hval_ev] with k hk_dist hk_val
      refine ⟨hk_val, ?_⟩
      let vk : Fin n → ℝ := fun i ↦ η k (Pi.single i 1)
      have hvk : coordDual vk = η k := coordDual_of_clm (η k)
      have hmemA : Fin.append ![(φ (u k)).toReal] (Fin.append (u k) vk) ∈ A := by
        have h0 : Fin.append ![(φ (u k)).toReal] (Fin.append (u k) vk) 0 =
            (φ (u k)).toReal := rfl
        refine ⟨by rw [h0]; exact hk_val.1,
          by simpa only [splitRight_append, splitLeft_append] using hk_dist,
          by rw [h0]; simpa only [splitRight_append, splitLeft_append] using
            (EReal.coe_toReal (hmem k).2.1 (hmem k).1).symm,
          by simpa only [splitRight_append, splitLeft_append, hvk] using hmem k⟩
      have hnorm_eq : ∑ i : Fin n, |splitRight (Fin.append (u k) vk) i| = ‖η k‖ := by
        rw [splitRight_append, ← norm_coordDual, hvk]
      exact hnorm_eq ▸ hg_le _ (Fin.append (u k) vk) hmemA
  · left
    have hδ₀_pos : 0 < δ₀ := hδ₀.1
    refine ⟨δ₀ / 2, half_pos hδ₀_pos,
      TauCeti.isDesingularizingOn_lojasiewiczProfile (half_pos hδ₀_pos)
        one_pos ⟨le_rfl, zero_lt_one⟩,
      fun x hx _ _ hval ξ hξ ↦ ?_⟩
    rcases hξ with ⟨_, _, u, η, hmem, hu, hφu, _⟩
    have hball_ev : ∀ᶠ k in atTop, dist (u k) x₀ ≤ 1 :=
      (hu.eventually (Metric.isOpen_ball.mem_nhds hx)).mono fun k hk ↦
        (Metric.mem_ball.1 hk).le.trans (by norm_num)
    have hval_ev : ∀ᶠ k in atTop, (φ (u k)).toReal ∈ Set.Ioo 0 δ₀ :=
      hφu.eventually (isOpen_Ioo.mem_nhds ⟨hval.1, hval.2.trans (by linarith)⟩)
    obtain ⟨k, hk_dist, hk_val⟩ := (hball_ev.and hval_ev).exists
    let vk : Fin n → ℝ := fun i ↦ η k (Pi.single i 1)
    have hvk : coordDual vk = η k := coordDual_of_clm (η k)
    have hmemT : (φ (u k)).toReal ∈ {t : ℝ | ![t] ∈ Tset} := by
      refine ⟨Fin.append (u k) vk, ?_⟩
      have h0 : Fin.append ![(φ (u k)).toReal] (Fin.append (u k) vk) 0 = (φ (u k)).toReal := rfl
      refine ⟨by rw [h0]; exact hk_val.1,
        by simpa only [splitRight_append, splitLeft_append] using hk_dist,
        by rw [h0]; simpa only [splitRight_append, splitLeft_append] using
          (EReal.coe_toReal (hmem k).2.1 (hmem k).1).symm,
        by simpa only [splitRight_append, splitLeft_append, hvk] using hmem k⟩
    exact False.elim (Set.disjoint_left.1 hdisj hk_val hmemT)

end DefinableSubdiff

end VariationalAnalysis.OMinimalDefinable
