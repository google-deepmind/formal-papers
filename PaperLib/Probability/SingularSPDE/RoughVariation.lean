module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stein–Lyons Regularity, Truncated Tensors, and Geometric $p$-Rough Paths

Foundational (under standard Lean axioms) infrastructure for Lyons's rough-path theory: Stein–Lyons
$\mathrm{Lip}(\gamma)$ regularity, the truncated tensor algebra $T^{(N)}(\mathbb{R}^d)$ and Chen's
multiplicative identity, extended $p$-variation and the inhomogeneous $p$-variation metric on
$\Omega^p([a, b], \mathbb{R}^d)$, smooth signatures of $C^1$ paths, and the space
$\mathscr{C}^p_g([a, b], \mathbb{R}^d)$ of geometric $p$-rough paths.

## Main declarations

- `ProbabilityTheory.lipGammaOrder`, `ProbabilityTheory.IsLipGamma`,
  `ProbabilityTheory.isLipGamma_const`: Stein–Lyons $\mathrm{Lip}(\gamma)$ regularity.
- `ProbabilityTheory.TruncatedTensor`, `ProbabilityTheory.tensorOne`,
  `ProbabilityTheory.tensorMul`, `ProbabilityTheory.tensorMul_left_cancel`,
  `ProbabilityTheory.IsTensorChenMultiplicative`: $T^{(N)}(\mathbb{R}^d)$ and Chen's identity.
- `ProbabilityTheory.ePVar`, `ProbabilityTheory.ePVarDist`, `ProbabilityTheory.HasFinitePVar`,
  `ProbabilityTheory.PRoughPath`, `ProbabilityTheory.instMetricSpacePRoughPath`:
  extended $p$-variation and the $p$-variation metric space.
- `ProbabilityTheory.smoothSignatureLevel`, `ProbabilityTheory.smoothSignature`,
  `ProbabilityTheory.smoothPRoughPath`, `ProbabilityTheory.geometricPRoughPathSet`,
  `ProbabilityTheory.GeometricPRoughPath`, `ProbabilityTheory.smoothGeometricPRoughPath`,
  `ProbabilityTheory.trivialGeometricPRoughPath`: smooth signatures and geometric $p$-rough paths.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Stein–Lyons $\mathrm{Lip}(\gamma)$ vector fields -/

section LipGamma

/-- The integer derivative order $\lceil \gamma \rceil - 1$ for $\mathrm{Lip}(\gamma)$. -/
noncomputable def lipGammaOrder (γ : ℝ) : ℕ := ⌈γ⌉₊ - 1

/-- Definitional unfolding of `lipGammaOrder`. -/
lemma lipGammaOrder_def (γ : ℝ) : lipGammaOrder γ = ⌈γ⌉₊ - 1 := rfl

/-- The derivative order of $\mathrm{Lip}(k + 1)$ equals $k$. -/
@[simp, grind =]
theorem lipGammaOrder_natCast_succ (k : ℕ) : lipGammaOrder ((k : ℝ) + 1) = k := by
  rw [lipGammaOrder_def, ← Nat.cast_one, ← Nat.cast_add, Nat.ceil_natCast]; omega

/-- For $\gamma > 0$, `lipGammaOrder γ` is strictly less than $\gamma$. -/
theorem lipGammaOrder_lt {γ : ℝ} (hγ : 0 < γ) : (lipGammaOrder γ : ℝ) < γ := by
  have h1 : 1 ≤ ⌈γ⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hγ).ne'
  rw [lipGammaOrder_def, Nat.cast_sub h1, Nat.cast_one]; linarith [Nat.ceil_lt_add_one hγ.le]

/-- For $\gamma > 0$, $\gamma \le \mathrm{lipGammaOrder}(\gamma) + 1$. -/
theorem le_lipGammaOrder_add_one {γ : ℝ} (hγ : 0 < γ) : γ ≤ (lipGammaOrder γ : ℝ) + 1 := by
  have h1 : 1 ≤ ⌈γ⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hγ).ne'
  rw [lipGammaOrder_def, Nat.cast_sub h1, Nat.cast_one, sub_add_cancel]; exact Nat.le_ceil γ

/-- For $\gamma > 0$, the fractional Hölder exponent $\gamma - \mathrm{lipGammaOrder}(\gamma)$ is
positive. -/
theorem sub_lipGammaOrder_pos {γ : ℝ} (hγ : 0 < γ) : 0 < γ - (lipGammaOrder γ : ℝ) :=
  sub_pos.mpr (lipGammaOrder_lt hγ)

/-- For $\gamma > 0$, the fractional Hölder exponent $\gamma - \mathrm{lipGammaOrder}(\gamma)$ is
at most $1$. -/
theorem sub_lipGammaOrder_le_one {γ : ℝ} (hγ : 0 < γ) : γ - (lipGammaOrder γ : ℝ) ≤ 1 := by
  linarith [le_lipGammaOrder_add_one hγ]

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Stein–Lyons $\mathrm{Lip}(\gamma)$ regularity**: $f \in C^k(E, F)$ with
$k = \lceil \gamma \rceil - 1$, all $D^j f$ ($j \le k$) bounded by $M$, and $D^k f$
$(\gamma - k)$-Hölder with constant $M$. -/
def IsLipGamma (γ M : ℝ) (f : E → F) : Prop :=
  0 < γ ∧ 0 ≤ M ∧ ContDiff ℝ (lipGammaOrder γ) f ∧
    (∀ j ≤ lipGammaOrder γ, ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ M) ∧
    (∀ x y : E,
      ‖iteratedFDeriv ℝ (lipGammaOrder γ) f x - iteratedFDeriv ℝ (lipGammaOrder γ) f y‖ ≤
        M * ‖x - y‖ ^ (γ - (lipGammaOrder γ : ℝ)))

/-- Definitional unfolding of `IsLipGamma`. -/
lemma isLipGamma_def (γ M : ℝ) (f : E → F) :
    IsLipGamma γ M f =
      (0 < γ ∧ 0 ≤ M ∧ ContDiff ℝ (lipGammaOrder γ) f ∧
        (∀ j ≤ lipGammaOrder γ, ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ M) ∧
        (∀ x y : E,
          ‖iteratedFDeriv ℝ (lipGammaOrder γ) f x - iteratedFDeriv ℝ (lipGammaOrder γ) f y‖ ≤
            M * ‖x - y‖ ^ (γ - (lipGammaOrder γ : ℝ)))) := rfl

/-- Characterization of `IsLipGamma` by bounded derivatives up to `lipGammaOrder γ` and Hölder
continuity of the top derivative. -/
@[simp, grind =]
theorem isLipGamma_iff {γ M : ℝ} {f : E → F} :
    IsLipGamma γ M f ↔
      0 < γ ∧ 0 ≤ M ∧ ContDiff ℝ (lipGammaOrder γ) f ∧
        (∀ j ≤ lipGammaOrder γ, ∀ x : E, ‖iteratedFDeriv ℝ j f x‖ ≤ M) ∧
        (∀ x y : E,
          ‖iteratedFDeriv ℝ (lipGammaOrder γ) f x - iteratedFDeriv ℝ (lipGammaOrder γ) f y‖ ≤
            M * ‖x - y‖ ^ (γ - (lipGammaOrder γ : ℝ))) := Iff.rfl

/-- Every constant map $x \mapsto c$ satisfies `IsLipGamma γ M` when $\gamma > 0$ and
$\|c\| \le M$. -/
theorem isLipGamma_const {γ M : ℝ} (hγ : 0 < γ) (c : F) (hc : ‖c‖ ≤ M) :
    IsLipGamma γ M (fun _ : E ↦ c) := by
  have hM : 0 ≤ M := (norm_nonneg c).trans hc
  refine ⟨hγ, hM, contDiff_const, fun j _ x ↦ ?_, fun x y ↦ ?_⟩
  · cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hc
    | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), hM]
  · have hconst : iteratedFDeriv ℝ (lipGammaOrder γ) (fun _ : E ↦ c) x =
        iteratedFDeriv ℝ (lipGammaOrder γ) (fun _ : E ↦ c) y := by
      cases lipGammaOrder γ with
      | zero => ext m; simp
      | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
    rw [hconst, sub_self, norm_zero]; exact mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _)

/-- Positive nonconstant `[Nontrivial]` witness for `IsLipGamma` on $\mathbb{R} \to \mathbb{R}$. -/
theorem exists_isLipGamma_nontrivial : ∃ f : ℝ → ℝ, IsLipGamma 1 1 f ∧ f 0 ≠ f 1 := by
  have hord : lipGammaOrder 1 = 0 := by simpa using lipGammaOrder_natCast_succ 0
  refine ⟨Real.sin, ⟨zero_lt_one, zero_le_one, ?_, fun j hj x ↦ ?_, fun x y ↦ ?_⟩, ?_⟩
  · rw [hord]; exact contDiff_zero.mpr Real.continuous_sin
  · rw [hord, Nat.le_zero] at hj; subst hj
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using Real.abs_sin_le_one x
  · rw [hord, Nat.cast_zero, sub_zero, Real.rpow_one, one_mul, Real.norm_eq_abs]
    exact (ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun _ ↦ by
      simp [Real.norm_eq_abs]).trans (Real.abs_sin_sub_sin_le x y)
  · rw [Real.sin_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne

/-- Negative `[Nontrivial]` witness for `IsLipGamma` on $\mathbb{R} \to \mathbb{R}$. -/
theorem exists_not_isLipGamma_nontrivial : ∃ f : ℝ → ℝ, ∀ γ M : ℝ, ¬ IsLipGamma γ M f :=
  ⟨id, fun γ M h ↦ by
    have h0 := h.2.2.2.1 0 (Nat.zero_le _) (M + 1)
    rw [norm_iteratedFDeriv_zero, id_eq, Real.norm_eq_abs, abs_of_pos (by linarith [h.2.1])] at h0
    linarith⟩

end LipGamma

/-! ### Truncated tensor algebra $T^{(N)}(\mathbb{R}^d)$ and Chen multiplicativity -/

section TruncatedTensorAlgebra

/-- The truncated tensor algebra
$T^{(N)}(\mathbb{R}^d) = \bigoplus_{k=0}^N (\mathbb{R}^d)^{\otimes k}$. -/
abbrev TruncatedTensor (d N : ℕ) : Type := ∀ k : Fin (N + 1), (Fin k.val → Fin d) → ℝ

/-- The multiplicative unit $\mathbf{1} \in T^{(N)}(\mathbb{R}^d)$. -/
def tensorOne (d N : ℕ) : TruncatedTensor d N := fun k _ ↦ if k.val = 0 then 1 else 0

/-- Definitional unfolding of `tensorOne`. -/
lemma tensorOne_def (d N : ℕ) : tensorOne d N = fun k _ ↦ if k.val = 0 then 1 else 0 := rfl

/-- Coordinate evaluation of `tensorOne d N` at level $k$ and word $w$. -/
@[simp, grind =]
theorem tensorOne_apply (d N : ℕ) (k : Fin (N + 1)) (w : Fin k.val → Fin d) :
    tensorOne d N k w = if k.val = 0 then 1 else 0 := rfl

/-- Level-$0$ coordinate of `tensorOne d N` equals $1$. -/
theorem tensorOne_zero (d N : ℕ) (w : Fin 0 → Fin d) : tensorOne d N 0 w = 1 := rfl

/-- Higher-level coordinates ($k \ne 0$) of `tensorOne d N` vanish. -/
theorem tensorOne_of_ne_zero {d N : ℕ} {k : Fin (N + 1)} (hk : k.val ≠ 0) (w : Fin k.val → Fin d) :
    tensorOne d N k w = 0 := by simp [hk]

section TensorOps
variable {d N : ℕ}

/-- The truncated tensor product on $T^{(N)}(\mathbb{R}^d)$. -/
def tensorMul (u v : TruncatedTensor d N) : TruncatedTensor d N :=
  fun k w ↦ ∑ j : Fin (k.val + 1),
    u ⟨j.val, by omega⟩ (fun (i : Fin j.val) ↦ w ⟨i.val, by omega⟩) *
      v ⟨k.val - j.val, by omega⟩ (fun (i : Fin (k.val - j.val)) ↦ w ⟨j.val + i.val, by omega⟩)

/-- Definitional unfolding of `tensorMul`. -/
lemma tensorMul_def (u v : TruncatedTensor d N) :
    tensorMul u v = fun k w ↦ ∑ j : Fin (k.val + 1),
      u ⟨j.val, by omega⟩ (fun (i : Fin j.val) ↦ w ⟨i.val, by omega⟩) *
        v ⟨k.val - j.val, by omega⟩ (fun (i : Fin (k.val - j.val)) ↦ w ⟨j.val + i.val, by omega⟩) :=
          rfl

/-- Coordinate evaluation of `tensorMul u v` at level $k$ and word $w$. -/
@[simp, grind =]
theorem tensorMul_apply (u v : TruncatedTensor d N) (k : Fin (N + 1)) (w : Fin k.val → Fin d) :
    tensorMul u v k w = ∑ j : Fin (k.val + 1),
      u ⟨j.val, by omega⟩ (fun (i : Fin j.val) ↦ w ⟨i.val, by omega⟩) *
        v ⟨k.val - j.val, by omega⟩ (fun (i : Fin (k.val - j.val)) ↦ w ⟨j.val + i.val, by omega⟩) :=
          rfl

/-- Left unit law $\mathbf{1} \otimes v = v$ for `tensorMul`. -/
@[simp, grind =]
theorem tensorOne_mul (v : TruncatedTensor d N) : tensorMul (tensorOne d N) v = v := by
  funext k w; rw [tensorMul_apply, Finset.sum_eq_single (0 : Fin (k.val + 1))]
  · simp only [Fin.val_zero, tensorOne_apply, ↓reduceIte, one_mul, Nat.sub_zero, zero_add]
  · intro j _ hj; exact by simp [show j.val ≠ 0 from fun h ↦ hj (Fin.ext h)]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- Right unit law $u \otimes \mathbf{1} = u$ for `tensorMul`. -/
@[simp, grind =]
theorem mul_tensorOne (u : TruncatedTensor d N) : tensorMul u (tensorOne d N) = u := by
  funext k w; rw [tensorMul_apply, Finset.sum_eq_single (Fin.last k.val)]
  · simp only [Fin.val_last, Nat.sub_self, tensorOne_apply, ↓reduceIte, mul_one]
  · intro j _ hj
    exact by simp [show k.val - j.val ≠ 0 from fun h ↦ hj (Fin.ext (by simp; omega))]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- **Left cancellation for unital tensors**: $u^{(0)} \equiv 1$ and $u \otimes v = u \otimes w$
imply $v = w$. -/
theorem tensorMul_left_cancel {u v w : TruncatedTensor d N}
    (hu : ∀ ξ, u 0 ξ = 1) (h : tensorMul u v = tensorMul u w) : v = w := by
  have hlevel : ∀ n (hn : n < N + 1), v ⟨n, hn⟩ = w ⟨n, hn⟩ := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn; funext (ξ : Fin n → Fin d)
      have heq := congrFun (congrFun h ⟨n, hn⟩) ξ
      simp only [tensorMul_apply, Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero, zero_add,
        Fin.val_succ] at heq
      have hu0 : u ⟨0, by omega⟩ (fun (i : Fin 0) ↦ ξ ⟨i.val, by omega⟩) = 1 := hu _
      rw [hu0, one_mul, one_mul] at heq
      have htail :
          ∑ x : Fin n, u ⟨x.val + 1, by omega⟩ (fun (i : Fin (x.val + 1)) ↦ ξ ⟨i.val, by omega⟩) *
              v ⟨n - (x.val + 1), by omega⟩
                (fun (i : Fin (n - (x.val + 1))) ↦ ξ ⟨x.val + 1 + i.val, by omega⟩) =
          ∑ x : Fin n, u ⟨x.val + 1, by omega⟩ (fun (i : Fin (x.val + 1)) ↦ ξ ⟨i.val, by omega⟩) *
              w ⟨n - (x.val + 1), by omega⟩
                (fun (i : Fin (n - (x.val + 1))) ↦ ξ ⟨x.val + 1 + i.val, by omega⟩) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [ih (n - (x.val + 1)) (by omega) (by omega)]
      rw [htail] at heq; exact add_right_cancel heq
  funext k; exact hlevel k.val k.isLt

/-- Left-inverse uniqueness for unital tensors in $T^{(N)}(\mathbb{R}^d)$. -/
theorem tensorMul_left_cancel_of_eq_one {u v w : TruncatedTensor d N} (hu : ∀ ξ, u 0 ξ = 1)
    (hv : tensorMul u v = tensorOne d N) (hw : tensorMul u w = tensorOne d N) : v = w :=
  tensorMul_left_cancel hu (hv.trans hw.symm)

variable {a b : ℝ}

/-- **Chen's multiplicative identity** for $X : [a, b]^2 \to T^{(N)}(\mathbb{R}^d)$. -/
def IsTensorChenMultiplicative (X : Set.Icc a b → Set.Icc a b → TruncatedTensor d N) : Prop :=
  (∀ s t, X s t 0 = fun _ ↦ 1) ∧ ∀ s u t, tensorMul (X s u) (X u t) = X s t

/-- Definitional unfolding of `IsTensorChenMultiplicative`. -/
lemma isTensorChenMultiplicative_def (X : Set.Icc a b → Set.Icc a b → TruncatedTensor d N) :
    IsTensorChenMultiplicative X =
      ((∀ s t, X s t 0 = fun _ ↦ 1) ∧ ∀ s u t, tensorMul (X s u) (X u t) = X s t) := rfl

/-- Characterization of `IsTensorChenMultiplicative` by unit level $0$ and Chen's identity. -/
@[simp, grind =]
theorem isTensorChenMultiplicative_iff {X : Set.Icc a b → Set.Icc a b → TruncatedTensor d N} :
    IsTensorChenMultiplicative X ↔
      (∀ s t, X s t 0 = fun _ ↦ 1) ∧ ∀ s u t, tensorMul (X s u) (X u t) = X s t := Iff.rfl

/-- Every Chen-multiplicative map equals $\mathbf{1}$ along the diagonal. -/
theorem IsTensorChenMultiplicative.diag_eq_tensorOne
    {X : Set.Icc a b → Set.Icc a b → TruncatedTensor d N}
    (hX : IsTensorChenMultiplicative X) (s : Set.Icc a b) : X s s = tensorOne d N :=
  tensorMul_left_cancel (u := X s s) (fun _ ↦ by rw [hX.1 s s]) (by rw [hX.2 s s s, mul_tensorOne])

/-- Two Chen-multiplicative maps agreeing on all ordered pairs $s \le t$ are equal. -/
theorem IsTensorChenMultiplicative.eq_of_eq_of_le
    {X Y : Set.Icc a b → Set.Icc a b → TruncatedTensor d N}
    (hX : IsTensorChenMultiplicative X) (hY : IsTensorChenMultiplicative Y)
    (hle : ∀ s t, s ≤ t → X s t = Y s t) : X = Y := by
  funext s t
  rcases le_total s t with hst | hts
  · exact hle s t hst
  · refine tensorMul_left_cancel (u := X t s) (fun _ ↦ by rw [hX.1 t s]) ?_
    rw [hX.2 t s t, hX.diag_eq_tensorOne t, hle t s hts, hY.2 t s t, hY.diag_eq_tensorOne t]

end TensorOps
end TruncatedTensorAlgebra

/-! ### Extended $p$-variation, rough path metric, and geometric $p$-rough paths -/

section PVarAndRoughPaths

section EPVar
variable {E : Type*} [SeminormedAddCommGroup E] {a b : ℝ}

/-- Extended $q$-variation semi-norm of $X : [a, b]^2 \to E$ in $[0, \infty]$. -/
noncomputable def ePVar (q : ℝ) (X : Set.Icc a b → Set.Icc a b → E) : ℝ≥0∞ :=
  (⨆ (m : ℕ) (t : Fin (m + 1) → Set.Icc a b) (_ : Monotone t),
    ∑ i : Fin m, (‖X (t i.castSucc) (t i.succ)‖ₑ) ^ q) ^ q⁻¹

/-- Definitional unfolding of `ePVar`. -/
lemma ePVar_def (q : ℝ) (X : Set.Icc a b → Set.Icc a b → E) :
    ePVar q X = (⨆ (m : ℕ) (t : Fin (m + 1) → Set.Icc a b) (_ : Monotone t),
      ∑ i : Fin m, (‖X (t i.castSucc) (t i.succ)‖ₑ) ^ q) ^ q⁻¹ := rfl

/-- The extended $q$-variation of the zero map vanishes for $q > 0$. -/
@[simp, grind =]
theorem ePVar_zero {q : ℝ} (hq : 0 < q) : ePVar q (fun (_ _ : Set.Icc a b) ↦ (0 : E)) = 0 := by
  simp [ePVar_def, ENNReal.zero_rpow_of_pos hq, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq)]

/-- Negation invariance of `ePVar`. -/
theorem ePVar_neg (q : ℝ) (X : Set.Icc a b → Set.Icc a b → E) :
    ePVar q (fun s t ↦ -X s t) = ePVar q X := by simp [ePVar_def]

/-- Every ordered increment $\|X_{s, t}\|_E$ ($s \le t$) is bounded by `ePVar q X` when $q > 0$. -/
theorem enorm_le_ePVar_of_le {q : ℝ} (hq : 0 < q) (X : Set.Icc a b → Set.Icc a b → E)
    {s t : Set.Icc a b} (hst : s ≤ t) : ‖X s t‖ₑ ≤ ePVar q X := by
  let part : Fin 2 → Set.Icc a b := ![s, t]
  have hmono : Monotone part := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [part, hst] at hij ⊢
  have h1 : (‖X s t‖ₑ) ^ q ≤ ∑ i : Fin 1, (‖X (part i.castSucc) (part i.succ)‖ₑ) ^ q := by
    simp [part]
  calc ‖X s t‖ₑ = ((‖X s t‖ₑ) ^ q) ^ q⁻¹ := (ENNReal.rpow_rpow_inv hq.ne' _).symm
    _ ≤ ePVar q X := ENNReal.rpow_le_rpow
        (h1.trans (le_iSup_of_le 1 (le_iSup_of_le part (le_iSup_of_le hmono le_rfl))))
        (inv_nonneg.mpr hq.le)

/-- **Minkowski triangle inequality** for `ePVar` when $q \ge 1$. -/
theorem ePVar_add_le {q : ℝ} (hq : 1 ≤ q) (X Y : Set.Icc a b → Set.Icc a b → E) :
    ePVar q (fun s t ↦ X s t + Y s t) ≤ ePVar q X + ePVar q Y := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  rw [ePVar_def, ENNReal.rpow_inv_le_iff hq_pos]
  refine iSup_le fun m ↦ iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  rw [← ENNReal.rpow_inv_le_iff hq_pos]
  have h1 : (∑ i : Fin m, (‖X (t i.castSucc) (t i.succ) + Y (t i.castSucc) (t i.succ)‖ₑ) ^ q) ^
      q⁻¹ ≤ (∑ i : Fin m, (‖X (t i.castSucc) (t i.succ)‖ₑ + ‖Y (t i.castSucc) (t i.succ)‖ₑ) ^ q) ^
        q⁻¹ := ENNReal.rpow_le_rpow
    (Finset.sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow (eNorm_add_le _ _) hq_pos.le)
    (inv_nonneg.mpr hq_pos.le)
  have hmink := ENNReal.Lp_add_le Finset.univ (fun i : Fin m ↦ ‖X (t i.castSucc) (t i.succ)‖ₑ)
    (fun i : Fin m ↦ ‖Y (t i.castSucc) (t i.succ)‖ₑ) hq
  rw [one_div] at hmink
  refine (h1.trans hmink).trans (add_le_add ?_ ?_) <;> exact ENNReal.rpow_le_rpow
    (le_iSup_of_le m (le_iSup_of_le t (le_iSup_of_le ht le_rfl))) (inv_nonneg.mpr hq_pos.le)

/-- Comparison bound for `ePVar` under a uniform multiplicative bound on ordered pairs. -/
theorem ePVar_le_mul_ePVar {F : Type*} [SeminormedAddCommGroup F] {q : ℝ} (hq : 0 < q)
    (C : ℝ≥0∞) {X : Set.Icc a b → Set.Icc a b → E} {Y : Set.Icc a b → Set.Icc a b → F}
    (hXY : ∀ s t, s ≤ t → ‖Y s t‖ₑ ≤ C * ‖X s t‖ₑ) : ePVar q Y ≤ C * ePVar q X := by
  rw [ePVar_def, ENNReal.rpow_inv_le_iff hq]
  refine iSup_le fun m ↦ iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  calc ∑ i : Fin m, (‖Y (t i.castSucc) (t i.succ)‖ₑ) ^ q
      ≤ ∑ i : Fin m, (C * ‖X (t i.castSucc) (t i.succ)‖ₑ) ^ q := Finset.sum_le_sum fun i _ ↦
          ENNReal.rpow_le_rpow (hXY _ _ (ht (Fin.castSucc_le_succ i))) hq.le
    _ = C ^ q * ∑ i : Fin m, (‖X (t i.castSucc) (t i.succ)‖ₑ) ^ q := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← Finset.mul_sum]
    _ ≤ C ^ q * (ePVar q X) ^ q := by
        gcongr; rw [ePVar_def, ENNReal.rpow_inv_rpow hq.ne']
        exact le_iSup_of_le m (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
    _ = (C * ePVar q X) ^ q := (ENNReal.mul_rpow_of_nonneg _ _ hq.le).symm

end EPVar

/-- Extended inhomogeneous $p$-variation distance on $T^{(\lfloor p \rfloor)}(\mathbb{R}^d)$-valued
two-parameter maps. -/
noncomputable def ePVarDist {d : ℕ} {a b : ℝ} (p : ℝ)
    (X Y : Set.Icc a b → Set.Icc a b → TruncatedTensor d ⌊p⌋₊) : ℝ≥0∞ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.val),
    ePVar (p / (k.val : ℝ)) (fun s t ↦ X s t k - Y s t k)

/-- Definitional unfolding of `ePVarDist`. -/
lemma ePVarDist_def {d : ℕ} {a b : ℝ} (p : ℝ)
    (X Y : Set.Icc a b → Set.Icc a b → TruncatedTensor d ⌊p⌋₊) :
    ePVarDist p X Y = ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.val),
      ePVar (p / (k.val : ℝ)) (fun s t ↦ X s t k - Y s t k) := rfl

/-- For $p \ge 1$ and $1 \le k \le \lfloor p \rfloor$, we have $p / k \ge 1$. -/
theorem one_le_div_of_le_floor {p : ℝ} (hp : 1 ≤ p) {k : Fin (⌊p⌋₊ + 1)} (hk : 1 ≤ k.val) :
    1 ≤ p / (k.val : ℝ) := by
  rw [one_le_div (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega)))]
  exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)).trans (Nat.floor_le (zero_le_one.trans hp))

/-- Chen multiplicativity and finite $(p/k)$-variation for all $1 \le k \le \lfloor p \rfloor$. -/
def HasFinitePVar {d : ℕ} {a b : ℝ} (p : ℝ)
    (X : Set.Icc a b → Set.Icc a b → TruncatedTensor d ⌊p⌋₊) : Prop :=
  IsTensorChenMultiplicative X ∧
    ∀ k : Fin (⌊p⌋₊ + 1), 1 ≤ k.val → ePVar (p / (k.val : ℝ)) (fun s t ↦ X s t k) < ⊤

/-- Definitional unfolding of `HasFinitePVar`. -/
lemma hasFinitePVar_def {d : ℕ} {a b : ℝ} (p : ℝ)
    (X : Set.Icc a b → Set.Icc a b → TruncatedTensor d ⌊p⌋₊) :
    HasFinitePVar p X = (IsTensorChenMultiplicative X ∧
      ∀ k : Fin (⌊p⌋₊ + 1), 1 ≤ k.val → ePVar (p / (k.val : ℝ)) (fun s t ↦ X s t k) < ⊤) := rfl

/-- Characterization of `HasFinitePVar` by Chen multiplicativity and finite $(p/k)$-variation. -/
@[simp, grind =]
theorem hasFinitePVar_iff {d : ℕ} {a b : ℝ} {p : ℝ}
    {X : Set.Icc a b → Set.Icc a b → TruncatedTensor d ⌊p⌋₊} :
    HasFinitePVar p X ↔ IsTensorChenMultiplicative X ∧
      ∀ k : Fin (⌊p⌋₊ + 1), 1 ≤ k.val → ePVar (p / (k.val : ℝ)) (fun s t ↦ X s t k) < ⊤ := Iff.rfl

/-- Finiteness of `ePVarDist p X Y` whenever $p \ge 1$ and $X, Y$ have finite $p$-variation. -/
theorem ePVarDist_lt_top {d : ℕ} {a b p : ℝ} (hp : 1 ≤ p)
    {X Y : Set.Icc a b → Set.Icc a b → TruncatedTensor d ⌊p⌋₊}
    (hX : HasFinitePVar p X) (hY : HasFinitePVar p Y) : ePVarDist p X Y < ⊤ := by
  rw [ePVarDist_def, ENNReal.sum_lt_top]; intro k hk
  have hk1 : 1 ≤ k.val := (Finset.mem_filter.mp hk).2
  rw [show (fun s t ↦ X s t k - Y s t k) = fun s t ↦ X s t k + (-Y s t k) from
    funext fun _ ↦ funext fun _ ↦ sub_eq_add_neg _ _]
  exact lt_of_le_of_lt (ePVar_add_le (one_le_div_of_le_floor hp hk1) _ _)
    (by rw [ePVar_neg]; exact ENNReal.add_lt_top.mpr ⟨hX.2 k hk1, hY.2 k hk1⟩)

/-- The space $\Omega^p([a, b], \mathbb{R}^d)$ of $p$-rough paths ($p \ge 1$) on $[a, b]$. -/
@[ext]
structure PRoughPath (d : ℕ) {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) where
  /-- Underlying two-parameter truncated tensor map on $[a, b]^2$. -/
  toFun : Set.Icc a b → Set.Icc a b → TruncatedTensor d ⌊p⌋₊
  /-- Chen multiplicativity and finite $(p/k)$-variation at all levels $k \ge 1$. -/
  hasFinitePVar : HasFinitePVar p toFun

/-- The inhomogeneous $p$-variation metric on `PRoughPath d hp a b`. -/
noncomputable instance instMetricSpacePRoughPath (d : ℕ) {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    MetricSpace (PRoughPath d hp a b) where
  dist X Y := (ePVarDist p X.toFun Y.toFun).toReal
  dist_self X := by
    have h0 : ePVarDist p X.toFun X.toFun = 0 := Finset.sum_eq_zero fun k hk ↦ by
      simpa only [sub_self] using ePVar_zero (E := (Fin k.val → Fin d) → ℝ) (a := a) (b := b)
        (zero_lt_one.trans_le (one_le_div_of_le_floor hp (Finset.mem_filter.mp hk).2))
    simp [h0]
  dist_comm X Y := by
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show (fun s t ↦ X.toFun s t k - Y.toFun s t k) =
          fun s t ↦ -(Y.toFun s t k - X.toFun s t k) from funext fun _ ↦ funext fun _ ↦ by abel,
        ePVar_neg]
  dist_triangle X Y Z := by
    have htri : ePVarDist p X.toFun Z.toFun ≤
        ePVarDist p X.toFun Y.toFun + ePVarDist p Y.toFun Z.toFun := by
      rw [ePVarDist_def, ePVarDist_def, ePVarDist_def, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [show (fun s t ↦ X.toFun s t k - Z.toFun s t k) =
          fun s t ↦ (X.toFun s t k - Y.toFun s t k) + (Y.toFun s t k - Z.toFun s t k) from
        funext fun _ ↦ funext fun _ ↦ by abel]
      exact ePVar_add_le (one_le_div_of_le_floor hp (Finset.mem_filter.mp hk).2) _ _
    have hxy := (ePVarDist_lt_top hp X.hasFinitePVar Y.hasFinitePVar).ne
    have hyz := (ePVarDist_lt_top hp Y.hasFinitePVar Z.hasFinitePVar).ne
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩) htri).trans_eq
      (ENNReal.toReal_add hxy hyz)
  eq_of_dist_eq_zero {X Y} hdist := by
    have hzero : ePVarDist p X.toFun Y.toFun = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hdist |>.resolve_right
        (ePVarDist_lt_top hp X.hasFinitePVar Y.hasFinitePVar).ne
    rw [ePVarDist_def, Finset.sum_eq_zero_iff] at hzero
    refine PRoughPath.ext (X.hasFinitePVar.1.eq_of_eq_of_le Y.hasFinitePVar.1 fun s t hst ↦ ?_)
    funext k w
    by_cases hk : 1 ≤ k.val
    · have hterm := hzero k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      have hen : ‖X.toFun s t k - Y.toFun s t k‖ₑ = 0 := le_antisymm
        (hterm ▸ enorm_le_ePVar_of_le (zero_lt_one.trans_le (one_le_div_of_le_floor hp hk))
          (fun u v ↦ X.toFun u v k - Y.toFun u v k) hst) bot_le
      exact congrFun (sub_eq_zero.mp (eNorm_eq_zero.mp hen)) w
    · have hk0 : k = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst hk0; rw [X.hasFinitePVar.1.1 s t, Y.hasFinitePVar.1.1 s t]

/-- Explicit formula for `dist` on `PRoughPath d hp a b`. -/
theorem dist_pRoughPath_eq {d : ℕ} {p : ℝ} {hp : 1 ≤ p} {a b : ℝ} (X Y : PRoughPath d hp a b) :
    dist X Y = (ePVarDist p X.toFun Y.toFun).toReal := rfl

section SmoothSignatures
variable {d : ℕ}

/-- Level-$k$ iterated signature $S^{(k)}(x)_{s, t}$ of $x : \mathbb{R} \to \mathbb{R}^d$. -/
noncomputable def smoothSignatureLevel (x : ℝ → Fin d → ℝ) :
    (k : ℕ) → ℝ → ℝ → (Fin k → Fin d) → ℝ
  | 0, _, _, _ => 1
  | k + 1, s, t, w =>
    ∫ u in s..t, smoothSignatureLevel x k s u (fun i ↦ w i.castSucc) * deriv x u (w (Fin.last k))

/-- Level-$0$ smooth signature is identically $1$. -/
@[simp, grind =]
theorem smoothSignatureLevel_zero (x : ℝ → Fin d → ℝ) (s t : ℝ) (w : Fin 0 → Fin d) :
    smoothSignatureLevel x 0 s t w = 1 := rfl

/-- Inductive integral formula for level $k + 1$ of `smoothSignatureLevel`. -/
theorem smoothSignatureLevel_succ (x : ℝ → Fin d → ℝ) (k : ℕ) (s t : ℝ) (w : Fin (k + 1) → Fin d) :
    smoothSignatureLevel x (k + 1) s t w =
      ∫ u in s..t, smoothSignatureLevel x k s u (fun i ↦ w i.castSucc) *
        deriv x u (w (Fin.last k)) := rfl

/-- Positive levels of `smoothSignatureLevel` vanish on the diagonal $s = t$. -/
@[simp, grind =]
theorem smoothSignatureLevel_self_succ (x : ℝ → Fin d → ℝ) (k : ℕ) (s : ℝ)
    (w : Fin (k + 1) → Fin d) : smoothSignatureLevel x (k + 1) s s w = 0 := by
  simp [smoothSignatureLevel_succ]

/-- Truncated signature $S^{(N)}(x)_{s, t} \in T^{(N)}(\mathbb{R}^d)$ of $x$. -/
noncomputable def smoothSignature (N : ℕ) (x : ℝ → Fin d → ℝ) (s t : ℝ) : TruncatedTensor d N :=
  fun k w ↦ smoothSignatureLevel x k.val s t w

/-- Definitional unfolding of `smoothSignature`. -/
lemma smoothSignature_def (N : ℕ) (x : ℝ → Fin d → ℝ) (s t : ℝ) :
    smoothSignature N x s t = fun k w ↦ smoothSignatureLevel x k.val s t w := rfl

/-- Coordinate evaluation of `smoothSignature N x s t` at level $k$ and word $w$. -/
@[simp, grind =]
theorem smoothSignature_apply (N : ℕ) (x : ℝ → Fin d → ℝ) (s t : ℝ) (k : Fin (N + 1))
    (w : Fin k.val → Fin d) : smoothSignature N x s t k w = smoothSignatureLevel x k.val s t w :=
      rfl

/-- Coordinatewise derivative of a $C^1$ path $x : \mathbb{R} \to \mathbb{R}^d$. -/
theorem hasDerivAt_coord_of_contDiff {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x)
    (i : Fin d) (u : ℝ) : HasDerivAt (fun r ↦ x r i) (deriv x u i) u := by
  simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
    (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt u
      (hx.differentiable one_ne_zero u).hasDerivAt

/-- First level of the smooth signature equals the coordinate increment $x_t - x_s$. -/
theorem smoothSignatureLevel_one {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x)
    (s t : ℝ) (w : Fin 1 → Fin d) : smoothSignatureLevel x 1 s t w = x t (w 0) - x s (w 0) := by
  rw [smoothSignatureLevel_succ]; simp only [smoothSignatureLevel_zero, one_mul, Fin.last_zero]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_coord_of_contDiff hx (w 0) u)
    (((continuous_apply (w 0)).comp (hx.continuous_deriv le_rfl)).intervalIntegrable s t)

/-- Continuity of the level-$k$ smooth signature in its upper endpoint $t$. -/
theorem continuous_smoothSignatureLevel {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x)
    (k : ℕ) (s : ℝ) (w : Fin k → Fin d) : Continuous (fun t ↦ smoothSignatureLevel x k s t w) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    have hc := (ih (fun i ↦ w i.castSucc)).mul
      ((continuous_apply (w (Fin.last k))).comp (hx.continuous_deriv le_rfl))
    exact intervalIntegral.continuous_primitive (fun a b ↦ hc.intervalIntegrable a b) s

private lemma hasDerivAt_smoothSignatureLevel_succ {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x)
    (k : ℕ) (s t : ℝ) (w : Fin (k + 1) → Fin d) :
    HasDerivAt (fun r ↦ smoothSignatureLevel x (k + 1) s r w)
      (smoothSignatureLevel x k s t (fun i ↦ w i.castSucc) * deriv x t (w (Fin.last k))) t := by
  have hc := (continuous_smoothSignatureLevel hx k s (fun i ↦ w i.castSucc)).mul
    ((continuous_apply (w (Fin.last k))).comp (hx.continuous_deriv le_rfl))
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

private lemma smoothSignatureLevel_eq_one_of_zero (x : ℝ → Fin d → ℝ) :
    ∀ {m : ℕ}, m = 0 → ∀ s t w, smoothSignatureLevel x m s t w = 1 := by rintro _ rfl _ _ _; rfl

private lemma smoothSignatureLevel_chen {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x)
    (k : ℕ) (s u t : ℝ) (w : Fin k → Fin d) :
    (∑ j : Fin (k + 1), smoothSignatureLevel x j.val s u (fun i ↦ w ⟨i.val, by omega⟩) *
        smoothSignatureLevel x (k - j.val) u t (fun i ↦ w ⟨j.val + i.val, by omega⟩)) =
      smoothSignatureLevel x k s t w := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    let S := smoothSignatureLevel x
    let g : Fin (k + 2) → ℝ → ℝ := fun j r ↦
      S j.val s u (fun i ↦ w ⟨i.val, by omega⟩) * S (k + 1 - j.val) u r (fun i ↦ w ⟨j.val +
        i.val, by omega⟩)
    let F : ℝ → ℝ := fun r ↦ (∑ j : Fin (k + 2), g j r) - S (k + 1) s r w
    have hlast_g : ∀ r, g (Fin.last (k + 1)) r = S (k + 1) s u w := fun _ ↦ by
      simp only [g, S, Fin.val_last, smoothSignatureLevel_eq_one_of_zero x (Nat.sub_self (k + 1)),
        mul_one]
    have hFu : F u = 0 := by
      simp only [F]; rw [Finset.sum_eq_single (Fin.last (k + 1)), hlast_g, sub_self]
      · intro j _ hj
        have hlt : j.val < k + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
          (fun h ↦ hj (Fin.ext h))
        obtain ⟨m, hm⟩ : ∃ m, k + 1 - j.val = m + 1 := ⟨k - j.val, by omega⟩
        have hz : S (k + 1 - j.val) u u (fun i ↦ w ⟨j.val + i.val, by omega⟩) = 0 := by
          generalize_proofs hp; revert hp; rw [hm]; intro _; exact smoothSignatureLevel_self_succ ..
        simp [g, hz]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    have hderiv : ∀ r : ℝ, HasDerivAt F 0 r := fun r ↦ by
      have hterm : ∀ j : Fin (k + 1), HasDerivAt (g j.castSucc)
          (S j.val s u (fun i ↦ w ⟨i.val, by omega⟩) *
            (S (k - j.val) u r (fun i ↦ w ⟨j.val +
              i.val, by omega⟩) * deriv x r (w (Fin.last k)))) r :=
        fun j ↦ by
          have hm : k + 1 - j.val = (k - j.val) + 1 := by omega
          have hd0 := hasDerivAt_smoothSignatureLevel_succ hx (k - j.val) u r
            (fun (i : Fin ((k - j.val) + 1)) ↦ w ⟨j.val + i.val, by omega⟩)
          have hlast : (⟨j.val + (Fin.last (k - j.val)).val, by omega⟩ : Fin (k + 1)) =
            Fin.last k :=
            Fin.ext (by simp; omega)
          simp only [Fin.val_castSucc, hlast] at hd0
          rw [show g j.castSucc = fun z ↦ S j.val s u (fun i ↦ w ⟨i.val, by omega⟩) *
              S ((k - j.val) + 1) u z (fun (i : Fin ((k - j.val) + 1)) ↦ w ⟨j.val +
                i.val, by omega⟩) from
            funext fun z ↦ by
              simp only [g, S, Fin.val_castSucc]; congr 1
              generalize_proofs hp1 hp2; revert hp1; rw [hm]; intro _; rfl]
          exact hd0.const_mul _
      have hsum_hd : HasDerivAt (fun z ↦ ∑ j : Fin (k + 2), g j z)
          (S k s r (fun i ↦ w i.castSucc) * deriv x r (w (Fin.last k))) r := by
        rw [show (fun z ↦ ∑ j : Fin (k + 2), g j z) = fun z ↦ (∑ j : Fin (k + 1), g j.castSucc z) +
              S (k + 1) s u w from funext fun z ↦ by rw [Fin.sum_univ_castSucc, hlast_g],
          show S k s r (fun i ↦ w i.castSucc) * deriv x r (w (Fin.last k)) =
            ∑ j : Fin (k + 1), S j.val s u (fun i ↦ w ⟨i.val, by omega⟩) *
              (S (k - j.val) u r (fun i ↦ w ⟨j.val +
                i.val, by omega⟩) * deriv x r (w (Fin.last k))) from
            by simp_rw [← mul_assoc, ← Finset.sum_mul]
               exact (congrArg (· * _) (ih r (fun i ↦ w i.castSucc))).symm]
        exact (HasDerivAt.fun_sum fun j _ ↦ hterm j).add_const _
      simpa only [S, sub_self] using
        hsum_hd.fun_sub (hasDerivAt_smoothSignatureLevel_succ hx k s r w)
    exact sub_eq_zero.mp ((is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
      (fun r ↦ (hderiv r).deriv) t u).trans hFu)

/-- **Chen's identity for smooth signatures** of a $C^1$ path $x : \mathbb{R} \to \mathbb{R}^d$. -/
theorem isTensorChenMultiplicative_smoothSignature {N : ℕ} {a b : ℝ} {x : ℝ → Fin d → ℝ}
    (hx : ContDiff ℝ 1 x) :
    IsTensorChenMultiplicative (fun s t : Set.Icc a b ↦ smoothSignature N x s.val t.val) :=
  ⟨fun _ _ ↦ funext fun _ ↦ rfl, fun s u t ↦ funext fun k ↦ funext fun w ↦
    smoothSignatureLevel_chen hx k.val s.val u.val t.val w⟩

private lemma abs_smoothSignatureLevel_le {x : ℝ → Fin d → ℝ} (hx : ContDiff ℝ 1 x) {a b C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ r ∈ Set.Icc a b, ‖deriv x r‖ ≤ C) :
    ∀ (k : ℕ) {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b → ∀ w : Fin k → Fin d,
      |smoothSignatureLevel x k s t w| ≤ C ^ k * (t - s) ^ k
  | 0, _, _, _, _, _, _ => by simp
  | k + 1, s, t, hs, hst, ht, w => by
    rw [smoothSignatureLevel_succ, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C ^ (k + 1) * (t - s) ^ k)
      fun u hu ↦ ?_).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hst), pow_succ]; ring)
    rw [Set.uIoc_of_le hst] at hu
    have h1 := (abs_smoothSignatureLevel_le hx hC hbound k hs hu.1.le (hu.2.trans ht)
      (fun i ↦ w i.castSucc)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr hu.1.le) (show u - s ≤ t - s by linarith [hu.2]) k)
        (pow_nonneg hC k))
    have h2 := (norm_le_pi_norm (deriv x u) (w (Fin.last k))).trans
      (hbound u ⟨hs.trans hu.1.le, hu.2.trans ht⟩)
    rw [Real.norm_eq_abs, abs_mul, pow_succ]
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma sum_rpow_le_rpow_sum {m : ℕ} {f : Fin m → ℝ} (hf : ∀ i, 0 ≤ f i)
    {p : ℝ} (hp : 1 ≤ p) : ∑ i : Fin m, (f i) ^ p ≤ (∑ i : Fin m, f i) ^ p := by
  rcases (Finset.sum_nonneg fun i _ ↦ hf i).eq_or_lt with h0 | hpos
  · have hall : ∀ i, f i = 0 := fun i ↦
      le_antisymm (h0 ▸ Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_univ i)) (hf i)
    simp [hall, Real.zero_rpow (zero_lt_one.trans_le hp).ne']
  · calc ∑ i : Fin m, (f i) ^ p ≤ ∑ i : Fin m, f i * (∑ j : Fin m, f j) ^ (p - 1) :=
          Finset.sum_le_sum fun i _ ↦ by
            rcases (hf i).eq_or_lt with hfi | hfi
            · rw [← hfi, Real.zero_rpow (zero_lt_one.trans_le hp).ne', zero_mul]
            · calc (f i) ^ p = f i * (f i) ^ (p - 1) := by
                    rw [← Real.rpow_one_add' hfi.le (by linarith)]; congr 1; ring
                _ ≤ f i * (∑ j : Fin m, f j) ^ (p - 1) := mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow hfi.le
                      (Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_univ i)) (by linarith))
                    hfi.le
      _ = (∑ i : Fin m, f i) * (∑ j : Fin m, f j) ^ (p - 1) := (Finset.sum_mul _ _ _).symm
      _ = (∑ i : Fin m, f i) ^ p := by
          rw [← Real.rpow_one_add' hpos.le (by linarith)]; congr 1; ring

private lemma fin_sum_sub_telescope : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ),
    ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0
  | 0, _ => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.succ_castSucc]
    rw [fin_sum_sub_telescope (fun i : Fin (m + 1) ↦ f i.castSucc)]
    simp only [Fin.succ_last, Fin.castSucc_zero]; ring

/-- Every $C^1$ path $x : \mathbb{R} \to \mathbb{R}^d$ has finite $p$-variation signature for
every $p \ge 1$. -/
theorem hasFinitePVar_smoothSignature {a b p : ℝ} (hp : 1 ≤ p) {x : ℝ → Fin d → ℝ}
    (hx : ContDiff ℝ 1 x) :
    HasFinitePVar p (fun s t : Set.Icc a b ↦ smoothSignature ⌊p⌋₊ x s.val t.val) := by
  refine ⟨isTensorChenMultiplicative_smoothSignature hx, fun k hk ↦ ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hx.continuous_deriv le_rfl).continuousOn (s := Set.Icc a b)
  set C := max M 0; have hC : 0 ≤ C := le_max_right M 0
  have hbound : ∀ r ∈ Set.Icc a b, ‖deriv x r‖ ≤ C := fun r hr ↦ (hM r hr).trans (le_max_left M 0)
  have hq_pos : 0 < p / (k.val : ℝ) := zero_lt_one.trans_le (one_le_div_of_le_floor hp hk)
  have hk_pos : (0 : ℝ) < (k.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set B : ℝ := C ^ p * (max (b - a) 0) ^ p
  have hsup : (⨆ (m : ℕ) (t : Fin (m + 1) → Set.Icc a b) (_ : Monotone t),
      ∑ i : Fin m, (‖smoothSignature ⌊p⌋₊ x (t i.castSucc).val (t i.succ).val k‖ₑ) ^
        (p / (k.val : ℝ))) ≤ ENNReal.ofReal B :=
    iSup_le fun m ↦ iSup_le fun t ↦ iSup_le fun ht ↦ by
      have hsum_le : ∑ i : Fin m, (‖smoothSignature ⌊p⌋₊ x (t i.castSucc).val (t i.succ).val k‖ₑ) ^
          (p / (k.val : ℝ)) ≤ ∑ i : Fin m, ENNReal.ofReal (C ^ p *
            ((t i.succ).val - (t i.castSucc).val) ^ p) := Finset.sum_le_sum fun i _ ↦ by
        have hti := ht (Fin.castSucc_le_succ i)
        have hdt : 0 ≤ (t i.succ).val - (t i.castSucc).val := sub_nonneg.mpr hti
        have hnorm : ‖smoothSignature ⌊p⌋₊ x (t i.castSucc).val (t i.succ).val k‖ ≤
            C ^ k.val * ((t i.succ).val - (t i.castSucc).val) ^ k.val :=
          (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ by
            simpa [Real.norm_eq_abs] using abs_smoothSignatureLevel_le hx hC hbound k.val
              (t i.castSucc).property.1 hti (t i.succ).property.2 w
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
        exact ENNReal.ofReal_le_ofReal <|
          (Real.rpow_le_rpow (norm_nonneg _) hnorm hq_pos.le).trans_eq <| by
            rw [Real.mul_rpow (pow_nonneg hC _) (pow_nonneg hdt _), ← Real.rpow_natCast C k.val,
              ← Real.rpow_natCast _ k.val, ← Real.rpow_mul hC, ← Real.rpow_mul hdt,
              mul_div_cancel₀ p hk_pos.ne']
      refine hsum_le.trans <| (ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg (Real.rpow_nonneg hC _)
          (Real.rpow_nonneg (sub_nonneg.mpr (ht (Fin.castSucc_le_succ i))) _)).symm.trans_le <|
        ENNReal.ofReal_le_ofReal ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((sum_rpow_le_rpow_sum
        (fun i ↦ sub_nonneg.mpr (ht (Fin.castSucc_le_succ i))) hp).trans ?_) (Real.rpow_nonneg hC p)
      rw [fin_sum_sub_telescope (fun i ↦ (t i).val)]
      exact Real.rpow_le_rpow (sub_nonneg.mpr (ht (Fin.zero_le (Fin.last m))))
        (le_trans (by linarith [(t (Fin.last m)).property.2, (t 0).property.1]) (le_max_left _ _))
        (zero_le_one.trans hp)
  rw [ePVar_def]
  exact lt_of_le_of_lt (ENNReal.rpow_le_rpow hsup (inv_nonneg.mpr hq_pos.le))
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hq_pos.le) ENNReal.ofReal_ne_top)

/-- Canonical lift of a $C^1$ path $x : \mathbb{R} \to \mathbb{R}^d$ to `PRoughPath d hp a b`. -/
noncomputable def smoothPRoughPath {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) (x : ℝ → Fin d → ℝ)
    (hx : ContDiff ℝ 1 x) : PRoughPath d hp a b :=
  ⟨fun s t ↦ smoothSignature ⌊p⌋₊ x s.val t.val, hasFinitePVar_smoothSignature hp hx⟩

/-- Definitional unfolding of `smoothPRoughPath`. -/
lemma smoothPRoughPath_def {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) (x : ℝ → Fin d → ℝ)
    (hx : ContDiff ℝ 1 x) : smoothPRoughPath hp a b x hx =
      ⟨fun s t ↦ smoothSignature ⌊p⌋₊ x s.val t.val, hasFinitePVar_smoothSignature hp hx⟩ := rfl

/-- Underlying truncated tensor map of `smoothPRoughPath`. -/
@[simp, grind =]
theorem smoothPRoughPath_toFun {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) (x : ℝ → Fin d → ℝ)
    (hx : ContDiff ℝ 1 x) :
    (smoothPRoughPath hp a b x hx).toFun = fun s t ↦ smoothSignature ⌊p⌋₊ x s.val t.val := rfl

end SmoothSignatures

/-- Subset $\mathscr{C}^p_g([a, b], \mathbb{R}^d)$ of geometric $p$-rough paths (closure of
smooth signatures in $p$-variation). -/
noncomputable def geometricPRoughPathSet (d : ℕ) {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    Set (PRoughPath d hp a b) :=
  closure { X | ∃ (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x), X = smoothPRoughPath hp a b x hx }

/-- Definitional unfolding of `geometricPRoughPathSet`. -/
lemma geometricPRoughPathSet_def (d : ℕ) {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    geometricPRoughPathSet d hp a b = closure { X | ∃ (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x),
      X = smoothPRoughPath hp a b x hx } := rfl

/-- Metric space $\mathscr{C}^p_g([a, b], \mathbb{R}^d)$ of geometric $p$-rough paths. -/
abbrev GeometricPRoughPath (d : ℕ) {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) : Type :=
  geometricPRoughPathSet d hp a b

/-- Canonical lift of a $C^1$ path $x$ into `GeometricPRoughPath d hp a b`. -/
noncomputable def smoothGeometricPRoughPath {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (a b : ℝ)
    (x : ℝ → Fin d → ℝ) (hx : ContDiff ℝ 1 x) : GeometricPRoughPath d hp a b :=
  ⟨smoothPRoughPath hp a b x hx, subset_closure ⟨x, hx, rfl⟩⟩

/-- Definitional unfolding of `smoothGeometricPRoughPath`. -/
lemma smoothGeometricPRoughPath_def {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) (x : ℝ → Fin d → ℝ)
    (hx : ContDiff ℝ 1 x) : smoothGeometricPRoughPath hp a b x hx =
      ⟨smoothPRoughPath hp a b x hx, subset_closure ⟨x, hx, rfl⟩⟩ := rfl

/-- Underlying `PRoughPath` of `smoothGeometricPRoughPath`. -/
@[simp, grind =]
theorem smoothGeometricPRoughPath_coe {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) (x : ℝ → Fin d → ℝ)
    (hx : ContDiff ℝ 1 x) :
    (smoothGeometricPRoughPath hp a b x hx).val = smoothPRoughPath hp a b x hx := rfl

/-- Trivial geometric $p$-rough path (signature of the zero path). -/
noncomputable def trivialGeometricPRoughPath (d : ℕ) {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    GeometricPRoughPath d hp a b := smoothGeometricPRoughPath hp a b (fun _ _ ↦ 0) contDiff_const

/-- Definitional unfolding of `trivialGeometricPRoughPath`. -/
lemma trivialGeometricPRoughPath_def (d : ℕ) {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    trivialGeometricPRoughPath d hp a b =
      smoothGeometricPRoughPath hp a b (fun _ _ ↦ 0) contDiff_const := rfl

/-- Nontriviality of `GeometricPRoughPath d hp a b` for $d > 0$, $a < b$, and $p \ge 1$. -/
theorem exists_ne_trivialGeometricPRoughPath {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 1 ≤ p)
    {a b : ℝ} (hab : a < b) :
    ∃ X : GeometricPRoughPath d hp a b, X ≠ trivialGeometricPRoughPath d hp a b := by
  have hx : ContDiff ℝ 1 (fun t (_ : Fin d) ↦ t) :=
    contDiff_pi.mpr fun _ ↦ (contDiff_id : ContDiff ℝ 1 (fun t : ℝ ↦ t))
  refine ⟨smoothGeometricPRoughPath hp a b (fun t _ ↦ t) hx, fun h ↦ ?_⟩
  have hval := congrFun (congrFun (congrFun (congrFun
    (congrArg (fun Z : GeometricPRoughPath d hp a b ↦ Z.val.toFun) h) ⟨a, le_rfl, hab.le⟩)
    ⟨b, hab.le, le_rfl⟩) ⟨1, Nat.succ_lt_succ (Nat.floor_pos.mpr hp)⟩) (fun _ ↦ ⟨0, hd⟩)
  change smoothSignatureLevel (fun t _ ↦ t) 1 a b (fun _ ↦ ⟨0, hd⟩) =
    smoothSignatureLevel (fun _ _ ↦ 0) 1 a b (fun _ ↦ ⟨0, hd⟩) at hval
  rw [smoothSignatureLevel_one hx, smoothSignatureLevel_one contDiff_const] at hval; linarith

/-- Negative `[Nontrivial]` witness for `IsTensorChenMultiplicative` on $[0, 1]$. -/
theorem exists_not_isTensorChenMultiplicative_nontrivial :
    ∃ X : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → TruncatedTensor 1 1,
      ¬ IsTensorChenMultiplicative X :=
  ⟨fun _ _ _ _ ↦ 0, fun h ↦ by
    have h0 := congrFun (h.1 ⟨0, le_rfl, zero_le_one⟩ ⟨0, le_rfl, zero_le_one⟩) Fin.elim0
    norm_num at h0⟩

/-- Negative `[Nontrivial]` witness for `HasFinitePVar` on $[0, 1]$. -/
theorem exists_not_hasFinitePVar_nontrivial :
    ∃ X : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → TruncatedTensor 1 ⌊(1 : ℝ)⌋₊,
      ¬ HasFinitePVar (1 : ℝ) X :=
  ⟨fun _ _ _ _ ↦ 0, fun h ↦ by
    have h0 := congrFun (h.1.1 ⟨0, le_rfl, zero_le_one⟩ ⟨0, le_rfl, zero_le_one⟩) Fin.elim0
    norm_num at h0⟩

end PVarAndRoughPaths

end ProbabilityTheory
