module

public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Grading Functions and Chain Relative Divergence

Order-comonotonic grading functions on preordered sets, canonical indexing gradings on
$\mathbb{Z}$-indexed and finite chains, intrinsic covering-step relative divergence
$\mathcal{D}(F \Vert G)\vert_W$, explicit $\mathbb{Z}$- and finite-chain expansions, and
cumulative distribution functions on finite chains. All results use standard Lean axioms.

## Main declarations

- **Grading functions**: `InformationTheory.IsGradingFunction`,
  `InformationTheory.isGradingFunction_iff_strictMono`,
  `InformationTheory.isGradingFunction_iff_strictMono_comp`,
  `InformationTheory.intIndexingGrading`, `InformationTheory.finIndexingGrading`.
- **Covering-step and chain relative divergence**: `InformationTheory.covStepIncrement`,
  `InformationTheory.chainRelDiv`, `InformationTheory.SummableChainRelDiv`,
  `InformationTheory.intChainIncrement`, `InformationTheory.intChainRelDiv`,
  `InformationTheory.intCovStepEquiv`, `InformationTheory.chainRelDiv_eq_intChainRelDiv`,
  `InformationTheory.finCovStepEquiv`, `InformationTheory.chainRelDiv_eq_sum_fin`,
  `InformationTheory.chainRelDiv_eq_two_step`.
- **Finite-chain cumulative distribution functions**: `InformationTheory.finChainCDF`,
  `InformationTheory.monotone_finChainCDF`, `InformationTheory.isGradingFunction_finChainCDF_iff`.

## References

* Alexander Dukhovny, *Conditional Probability formula as a consequence of the Insufficient
  Reason Principle*, arXiv:2507.08040 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators
open Filter MeasureTheory Set

namespace InformationTheory

/-! ### Grading functions and indexing gradings -/

section GradingFunctions

/-- A real-valued function $F : W \to \mathbb{R}$ on a type $W$ equipped with `$<$` is a
**grading function** (order-comonotonic) if $w < v \iff F(w) < F(v)$ for all $w, v \in W$. -/
def IsGradingFunction {W : Type*} [LT W] (F : W → ℝ) : Prop :=
  ∀ w v : W, w < v ↔ F w < F v

/-- Definitional unfolding of `IsGradingFunction`. -/
theorem isGradingFunction_def {W : Type*} [LT W] (F : W → ℝ) :
    IsGradingFunction F ↔ ∀ w v : W, w < v ↔ F w < F v := Iff.rfl

/-- Every grading function on a preorder is strictly monotone. -/
theorem IsGradingFunction.strictMono {W : Type*} [Preorder W] {F : W → ℝ}
    (hF : IsGradingFunction F) : StrictMono F :=
  fun _ _ h ↦ (hF _ _).1 h

/-- On a linear order, `IsGradingFunction F` is equivalent to `StrictMono F`. -/
@[simp, grind =]
theorem isGradingFunction_iff_strictMono {W : Type*} [LinearOrder W] {F : W → ℝ} :
    IsGradingFunction F ↔ StrictMono F :=
  ⟨IsGradingFunction.strictMono, fun h _ _ ↦ h.lt_iff_lt.symm⟩

/-- Every grading function on a linear order is injective. -/
theorem IsGradingFunction.injective {W : Type*} [LinearOrder W] {F : W → ℝ}
    (hF : IsGradingFunction F) : Function.Injective F :=
  hF.strictMono.injective

/-- Precomposing a grading function on a preorder with an order isomorphism yields a grading
function. -/
theorem IsGradingFunction.comp_orderIso {W W' : Type*} [Preorder W] [Preorder W'] {F : W → ℝ}
    (hF : IsGradingFunction F) (e : W' ≃o W) : IsGradingFunction (F ∘ e) :=
  fun w v ↦ e.lt_iff_lt.symm.trans (hF (e w) (e v))

/-- On any preorder $W$ order-isomorphic to a linear order $\alpha$ via $w : \alpha \simeq_o W$,
$F : W \to \mathbb{R}$ is a grading function if and only if $F \circ w$ is strictly monotone. -/
theorem isGradingFunction_iff_strictMono_comp {α W : Type*} [LinearOrder α] [Preorder W]
    (w : α ≃o W) {F : W → ℝ} : IsGradingFunction F ↔ StrictMono (F ∘ w) := by
  refine ⟨fun hF ↦ (hF.comp_orderIso w).strictMono, fun hs x y ↦ ?_⟩
  rw [← w.symm.lt_iff_lt, ← hs.lt_iff_lt]
  simp [Function.comp_apply]

/-- Positive affine rescaling $x \mapsto c F(x) + d$ with $c > 0$ preserves `IsGradingFunction`. -/
theorem IsGradingFunction.const_mul_add {W : Type*} [LT W] {F : W → ℝ} (hF : IsGradingFunction F)
    {c : ℝ} (hc : 0 < c) (d : ℝ) : IsGradingFunction (fun x ↦ c * F x + d) :=
  fun w v ↦ (hF w v).trans
    ⟨fun h ↦ by linarith [mul_lt_mul_of_pos_left h hc],
      fun h ↦ lt_of_mul_lt_mul_left (by linarith : c * F w < c * F v) hc.le⟩

/-- The natural $\mathbb{Z}$-indexing grading function $I(w_k) = k$ associated with an order
isomorphism $w : \mathbb{Z} \simeq_o W$. -/
def intIndexingGrading {W : Type*} [LE W] (w : ℤ ≃o W) : W → ℝ :=
  fun x ↦ (w.symm x : ℝ)

/-- Definitional unfolding of `intIndexingGrading`. -/
theorem intIndexingGrading_def {W : Type*} [LE W] (w : ℤ ≃o W) :
    intIndexingGrading w = fun x ↦ (w.symm x : ℝ) := by rfl

@[simp, grind =]
theorem intIndexingGrading_apply {W : Type*} [LE W] (w : ℤ ≃o W) (x : W) :
    intIndexingGrading w x = (w.symm x : ℝ) := by rfl

/-- Evaluating `intIndexingGrading w` at `w k` recovers `(k : ℝ)`. -/
@[grind =]
theorem intIndexingGrading_orderIso_apply {W : Type*} [LE W] (w : ℤ ≃o W) (k : ℤ) :
    intIndexingGrading w (w k) = (k : ℝ) := by
  simp

/-- For any order isomorphism $w : \mathbb{Z} \simeq_o W$ on a preorder $W$,
`intIndexingGrading w` is a grading function. -/
theorem isGradingFunction_intIndexingGrading {W : Type*} [Preorder W] (w : ℤ ≃o W) :
    IsGradingFunction (intIndexingGrading w) := by
  rw [isGradingFunction_iff_strictMono_comp w]
  intro a b hab
  simp only [Function.comp_apply, intIndexingGrading_apply, OrderIso.symm_apply_apply]
  exact Int.cast_lt.2 hab

/-- The natural finite indexing grading function $I(w_k) = k$ associated with an order isomorphism
$w : \mathrm{Fin}\,n \simeq_o W$. -/
def finIndexingGrading {W : Type*} [LE W] {n : ℕ} (w : Fin n ≃o W) : W → ℝ :=
  fun x ↦ ((w.symm x : ℕ) : ℝ)

/-- Definitional unfolding of `finIndexingGrading`. -/
theorem finIndexingGrading_def {W : Type*} [LE W] {n : ℕ} (w : Fin n ≃o W) :
    finIndexingGrading w = fun x ↦ ((w.symm x : ℕ) : ℝ) := by rfl

@[simp, grind =]
theorem finIndexingGrading_apply {W : Type*} [LE W] {n : ℕ} (w : Fin n ≃o W) (x : W) :
    finIndexingGrading w x = ((w.symm x : ℕ) : ℝ) := by rfl

/-- Evaluating `finIndexingGrading w` at `w k` recovers `((k : ℕ) : ℝ)`. -/
@[grind =]
theorem finIndexingGrading_orderIso_apply {W : Type*} [LE W] {n : ℕ} (w : Fin n ≃o W) (k : Fin n) :
    finIndexingGrading w (w k) = ((k : ℕ) : ℝ) := by
  simp

/-- For any order isomorphism $w : \mathrm{Fin}\,n \simeq_o W$ on a preorder $W$,
`finIndexingGrading w` is a grading function. -/
theorem isGradingFunction_finIndexingGrading {W : Type*} [Preorder W] {n : ℕ} (w : Fin n ≃o W) :
    IsGradingFunction (finIndexingGrading w) := by
  rw [isGradingFunction_iff_strictMono_comp w]
  intro a b hab
  simp only [Function.comp_apply, finIndexingGrading_apply, OrderIso.symm_apply_apply]
  exact Nat.cast_lt.2 (Fin.lt_def.1 hab)

end GradingFunctions

/-! ### Covering-step increments, $\mathbb{Z}$-chain increments, and relative divergence -/

section ChainRelativeDivergence

/-- The increment $F(y) - F(x)$ of $F : W \to \mathbb{R}$ across a covering relation $x \lessdot y$
in a preorder $W$. -/
def covStepIncrement {W : Type*} [Preorder W] (F : W → ℝ) (e : {p : W × W // p.1 ⋖ p.2}) : ℝ :=
  F e.val.2 - F e.val.1

/-- Definitional unfolding of `covStepIncrement`. -/
theorem covStepIncrement_def {W : Type*} [Preorder W] (F : W → ℝ) :
    covStepIncrement F = fun e ↦ F e.val.2 - F e.val.1 := by rfl

@[simp, grind =]
theorem covStepIncrement_apply {W : Type*} [Preorder W] (F : W → ℝ)
    (e : {p : W × W // p.1 ⋖ p.2}) :
    covStepIncrement F e = F e.val.2 - F e.val.1 := by rfl

/-- Every covering-step increment of a grading function on a preorder is strictly positive. -/
theorem IsGradingFunction.covStepIncrement_pos {W : Type*} [Preorder W] {F : W → ℝ}
    (hF : IsGradingFunction F) (e : {p : W × W // p.1 ⋖ p.2}) : 0 < covStepIncrement F e :=
  sub_pos.2 ((hF e.val.1 e.val.2).1 e.property.lt)

/-- Intrinsic **relative divergence** $\mathcal{D}(F \Vert G)\vert_W = -\sum_{x \lessdot y}
\log\bigl(\frac{F(y) - F(x)}{G(y) - G(x)}\bigr) (F(y) - F(x))$ of $F$ from $G$ across all covering
steps of a preorder $W$. -/
noncomputable def chainRelDiv {W : Type*} [Preorder W] (F G : W → ℝ) : ℝ :=
  - ∑' e : {p : W × W // p.1 ⋖ p.2},
    Real.log (covStepIncrement F e / covStepIncrement G e) * covStepIncrement F e

/-- Definitional unfolding of `chainRelDiv`. -/
theorem chainRelDiv_def {W : Type*} [Preorder W] (F G : W → ℝ) :
    chainRelDiv F G =
      - ∑' e : {p : W × W // p.1 ⋖ p.2},
        Real.log (covStepIncrement F e / covStepIncrement G e) * covStepIncrement F e := by rfl

/-- Absolute summability guard for the covering-step series defining `chainRelDiv F G`. -/
def SummableChainRelDiv {W : Type*} [Preorder W] (F G : W → ℝ) : Prop :=
  Summable fun e : {p : W × W // p.1 ⋖ p.2} ↦
    Real.log (covStepIncrement F e / covStepIncrement G e) * covStepIncrement F e

/-- Definitional unfolding of `SummableChainRelDiv`. -/
theorem summableChainRelDiv_def {W : Type*} [Preorder W] (F G : W → ℝ) :
    SummableChainRelDiv F G ↔
      Summable fun e : {p : W × W // p.1 ⋖ p.2} ↦
        Real.log (covStepIncrement F e / covStepIncrement G e) * covStepIncrement F e := Iff.rfl

/-- On any finite preorder $W$, `SummableChainRelDiv F G` holds unconditionally. -/
theorem summableChainRelDiv_of_finite {W : Type*} [Preorder W] [Finite W] (F G : W → ℝ) :
    SummableChainRelDiv F G :=
  Summable.of_finite

/-- For any grading function $F$ on a preorder $W$, `SummableChainRelDiv F F` holds. -/
theorem summableChainRelDiv_self {W : Type*} [Preorder W] {F : W → ℝ}
    (hF : IsGradingFunction F) : SummableChainRelDiv F F := by
  rw [summableChainRelDiv_def]
  have hzero : (fun e : {p : W × W // p.1 ⋖ p.2} ↦
      Real.log (covStepIncrement F e / covStepIncrement F e) * covStepIncrement F e) = 0 := by
    ext e
    rw [div_self (hF.covStepIncrement_pos e).ne', Real.log_one, zero_mul, Pi.zero_apply]
  rw [hzero]
  exact summable_zero

/-- The relative divergence $\mathcal{D}(F \Vert F)\vert_W$ of any grading function from itself
vanishes. -/
@[simp]
theorem chainRelDiv_self {W : Type*} [Preorder W] {F : W → ℝ} (hF : IsGradingFunction F) :
    chainRelDiv F F = 0 := by
  rw [chainRelDiv_def]
  have hzero : ∀ e : {p : W × W // p.1 ⋖ p.2},
      Real.log (covStepIncrement F e / covStepIncrement F e) * covStepIncrement F e = 0 := fun e ↦
    by rw [div_self (hF.covStepIncrement_pos e).ne', Real.log_one, zero_mul]
  simp_rw [hzero]
  simp

/-- Explicit $\mathbb{Z}$-indexed step increment $\Delta_k F = F(w_k) - F(w_{k - 1})$ along a
$\mathbb{Z}$-indexed chain $w : \mathbb{Z} \to W$. -/
def intChainIncrement {W : Type*} (w : ℤ → W) (F : W → ℝ) (k : ℤ) : ℝ :=
  F (w k) - F (w (k - 1))

/-- Definitional unfolding of `intChainIncrement`. -/
theorem intChainIncrement_def {W : Type*} (w : ℤ → W) (F : W → ℝ) :
    intChainIncrement w F = fun k ↦ F (w k) - F (w (k - 1)) := by rfl

@[simp, grind =]
theorem intChainIncrement_apply {W : Type*} (w : ℤ → W) (F : W → ℝ) (k : ℤ) :
    intChainIncrement w F k = F (w k) - F (w (k - 1)) := by rfl

/-- Explicit $\mathbb{Z}$-indexed relative divergence $-\sum_{k \in \mathbb{Z}}
\log(\Delta_k F / \Delta_k G)\,\Delta_k F$ along $w : \mathbb{Z} \to W$. -/
noncomputable def intChainRelDiv {W : Type*} (w : ℤ → W) (F G : W → ℝ) : ℝ :=
  - ∑' k : ℤ, Real.log (intChainIncrement w F k / intChainIncrement w G k) *
    intChainIncrement w F k

/-- Definitional unfolding of `intChainRelDiv`. -/
theorem intChainRelDiv_def {W : Type*} (w : ℤ → W) (F G : W → ℝ) :
    intChainRelDiv w F G =
      - ∑' k : ℤ, Real.log (intChainIncrement w F k / intChainIncrement w G k) *
        intChainIncrement w F k := by rfl

/-- Along a strictly monotone $\mathbb{Z}$-chain $w : \mathbb{Z} \to W$, every step increment of a
grading function $F$ is strictly positive. -/
theorem IsGradingFunction.intChainIncrement_pos {W : Type*} [Preorder W] {F : W → ℝ}
    (hF : IsGradingFunction F) {w : ℤ → W} (hw : StrictMono w) (k : ℤ) :
    0 < intChainIncrement w F k :=
  sub_pos.2 ((hF _ _).1 (hw (sub_one_lt k)))

/-- Every $\mathbb{Z}$-chain increment of `intIndexingGrading w` equals $1$. -/
@[grind =]
theorem intChainIncrement_intIndexingGrading {W : Type*} [LE W] (w : ℤ ≃o W) (k : ℤ) :
    intChainIncrement w (intIndexingGrading w) k = 1 := by
  simp

private lemma covBy_orderIso_iff {α W : Type*} [Preorder α] [Preorder W] (w : α ≃o W)
    {a b : α} : w a ⋖ w b ↔ a ⋖ b := by
  refine ⟨fun h ↦ ⟨w.lt_iff_lt.1 h.lt, fun c hac hcb ↦ h.2 (w.lt_iff_lt.2 hac) (w.lt_iff_lt.2 hcb)⟩,
    fun h ↦ ⟨w.lt_iff_lt.2 h.lt, fun z hxz hzy ↦ ?_⟩⟩
  exact h.2 (by simpa using w.symm.lt_iff_lt.2 hxz) (by simpa using w.symm.lt_iff_lt.2 hzy)

private lemma int_covBy_sub_one (k : ℤ) : k - 1 ⋖ k :=
  ⟨sub_one_lt k, fun _ hc₁ hc₂ ↦ by omega⟩

private lemma int_eq_sub_one_of_covBy {a b : ℤ} (h : a ⋖ b) : a = b - 1 := by
  have hlt := h.lt
  by_contra hne
  exact h.2 (by omega : a < b - 1) (sub_one_lt b)

/-- Bijection between $\mathbb{Z}$ and the covering steps $\{p \in W \times W \mid p_1 \lessdot
p_2\}$ of a preorder $W$ induced by an order isomorphism $w : \mathbb{Z} \simeq_o W$, sending
$k \mapsto (w(k - 1), w(k))$. -/
def intCovStepEquiv {W : Type*} [Preorder W] (w : ℤ ≃o W) :
    ℤ ≃ {p : W × W // p.1 ⋖ p.2} where
  toFun k := ⟨(w (k - 1), w k), (covBy_orderIso_iff w).2 (int_covBy_sub_one k)⟩
  invFun e := w.symm e.val.2
  left_inv k := w.symm_apply_apply k
  right_inv := by
    rintro ⟨⟨x, y⟩, hxy⟩
    ext
    · dsimp only
      have hcov : w.symm x ⋖ w.symm y := by
        refine (covBy_orderIso_iff w).1 ?_
        simpa using hxy
      rw [← int_eq_sub_one_of_covBy hcov, w.apply_symm_apply]
    · exact w.apply_symm_apply y

@[simp, grind =]
theorem intCovStepEquiv_apply_coe {W : Type*} [Preorder W] (w : ℤ ≃o W) (k : ℤ) :
    (intCovStepEquiv w k).val = (w (k - 1), w k) := by rfl

@[simp, grind =]
theorem intCovStepEquiv_symm_apply {W : Type*} [Preorder W] (w : ℤ ≃o W)
    (e : {p : W × W // p.1 ⋖ p.2}) :
    (intCovStepEquiv w).symm e = w.symm e.val.2 := by rfl

/-- Evaluating `covStepIncrement F` at `intCovStepEquiv w k` gives `intChainIncrement w F k`. -/
theorem covStepIncrement_intCovStepEquiv {W : Type*} [Preorder W] (w : ℤ ≃o W) (F : W → ℝ)
    (k : ℤ) : covStepIncrement F (intCovStepEquiv w k) = intChainIncrement w F k := by rfl

/-- For any order isomorphism $w : \mathbb{Z} \simeq_o W$ on a preorder $W$, the intrinsic
covering-step relative divergence `chainRelDiv F G` coincides with `intChainRelDiv w F G`. -/
theorem chainRelDiv_eq_intChainRelDiv {W : Type*} [Preorder W] (w : ℤ ≃o W) (F G : W → ℝ) :
    chainRelDiv F G = intChainRelDiv w F G := by
  rw [chainRelDiv_def, intChainRelDiv_def, ← (intCovStepEquiv w).tsum_eq]
  rfl

/-- For $w : \mathbb{Z} \simeq_o W$, `SummableChainRelDiv F G` is equivalent to summability of the
$\mathbb{Z}$-indexed relative-divergence series. -/
theorem summableChainRelDiv_iff_int {W : Type*} [Preorder W] (w : ℤ ≃o W) (F G : W → ℝ) :
    SummableChainRelDiv F G ↔
      Summable fun k : ℤ ↦ Real.log (intChainIncrement w F k / intChainIncrement w G k) *
        intChainIncrement w F k :=
  (intCovStepEquiv w).summable_iff.symm

/-- For $w : \mathbb{Z} \simeq_o W$, `SummableChainRelDiv F G` is equivalent to absolute
convergence of the $\mathbb{Z}$-indexed relative-divergence series. -/
theorem summableChainRelDiv_iff_abs_int {W : Type*} [Preorder W] (w : ℤ ≃o W) (F G : W → ℝ) :
    SummableChainRelDiv F G ↔
      Summable fun k : ℤ ↦ |Real.log (intChainIncrement w F k / intChainIncrement w G k) *
        intChainIncrement w F k| :=
  (summableChainRelDiv_iff_int w F G).trans summable_abs_iff.symm

private lemma fin_covBy_castSucc_succ {n : ℕ} (i : Fin n) : i.castSucc ⋖ i.succ := by
  refine ⟨Fin.castSucc_lt_succ, fun c hac hcb ↦ ?_⟩
  rw [Fin.lt_def, Fin.val_castSucc] at hac
  rw [Fin.lt_def, Fin.val_succ] at hcb
  omega

private lemma fin_val_succ_eq_of_covBy {n : ℕ} {a b : Fin (n + 1)} (h : a ⋖ b) :
    b.val = a.val + 1 := by
  have hlt : a.val < b.val := Fin.lt_def.1 h.lt
  by_contra hne
  have hmid : a.val + 1 < n + 1 := by omega
  exact h.2 (c := ⟨a.val + 1, hmid⟩) (Fin.lt_def.2 (Nat.lt_succ_self a.val))
    (Fin.lt_def.2 (by dsimp only; omega))

/-- Bijection between $\mathrm{Fin}\,n$ and the covering steps
$\{p \in W \times W \mid p_1 \lessdot p_2\}$ of a preorder $W$ induced by an order isomorphism
$w : \mathrm{Fin}(n + 1) \simeq_o W$, sending $i \mapsto (w(i.\mathrm{castSucc}),
w(i.\mathrm{succ}))$. -/
def finCovStepEquiv {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W) :
    Fin n ≃ {p : W × W // p.1 ⋖ p.2} where
  toFun i := ⟨(w i.castSucc, w i.succ), (covBy_orderIso_iff w).2 (fin_covBy_castSucc_succ i)⟩
  invFun e :=
    ⟨(w.symm e.val.1).val, by
      have hlt : (w.symm e.val.1).val < (w.symm e.val.2).val :=
        Fin.lt_def.1 (w.symm.lt_iff_lt.2 e.property.lt)
      have hb := (w.symm e.val.2).isLt
      omega⟩
  left_inv i := by
    ext
    simp [Fin.val_castSucc]
  right_inv := by
    rintro ⟨⟨x, y⟩, hxy⟩
    have hcov : w.symm x ⋖ w.symm y := by
      refine (covBy_orderIso_iff w).1 ?_
      simpa using hxy
    have hval := fin_val_succ_eq_of_covBy hcov
    have hx_lt : (w.symm x).val < n := by
      have := (w.symm y).isLt
      omega
    ext
    · dsimp only
      have hcast : (⟨(w.symm x).val, hx_lt⟩ : Fin n).castSucc = w.symm x := by
        ext; rfl
      rw [hcast, w.apply_symm_apply]
    · dsimp only
      have hsucc : (⟨(w.symm x).val, hx_lt⟩ : Fin n).succ = w.symm y := by
        ext; exact hval.symm
      rw [hsucc, w.apply_symm_apply]

@[simp, grind =]
theorem finCovStepEquiv_apply_coe {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (i : Fin n) : (finCovStepEquiv w i).val = (w i.castSucc, w i.succ) := by rfl

@[simp, grind =]
theorem finCovStepEquiv_symm_apply_val {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (e : {p : W × W // p.1 ⋖ p.2}) : ((finCovStepEquiv w).symm e).val = (w.symm e.val.1).val :=
        by rfl

/-- Evaluating `covStepIncrement F` at `finCovStepEquiv w i` gives
`F (w i.succ) - F (w i.castSucc)`. -/
theorem covStepIncrement_finCovStepEquiv {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (F : W → ℝ) (i : Fin n) :
    covStepIncrement F (finCovStepEquiv w i) = F (w i.succ) - F (w i.castSucc) := by rfl

/-- On any preorder $W$ order-isomorphic to $\mathrm{Fin}(n + 1)$, `SummableChainRelDiv F G` holds
unconditionally. -/
theorem summableChainRelDiv_fin {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (F G : W → ℝ) : SummableChainRelDiv F G := by
  have : Finite W := Finite.of_equiv (Fin (n + 1)) w.toEquiv
  exact summableChainRelDiv_of_finite F G

/-- Explicit finite-sum representation of `chainRelDiv F G` along a finite chain
$w : \mathrm{Fin}(n + 1) \simeq_o W$. -/
theorem chainRelDiv_eq_sum_fin {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (F G : W → ℝ) :
    chainRelDiv F G =
      - ∑ i : Fin n,
        Real.log ((F (w i.succ) - F (w i.castSucc)) / (G (w i.succ) - G (w i.castSucc))) *
          (F (w i.succ) - F (w i.castSucc)) := by
  rw [chainRelDiv_def, ← (finCovStepEquiv w).tsum_eq, tsum_fintype]
  rfl

/-- Two-step expansion of `chainRelDiv F G` along a three-element chain
$w : \mathrm{Fin}\,3 \simeq_o W$. -/
theorem chainRelDiv_eq_two_step {W : Type*} [Preorder W] (w : Fin 3 ≃o W) (F G : W → ℝ) :
    chainRelDiv F G =
      - (F (w 1) - F (w 0)) * Real.log ((F (w 1) - F (w 0)) / (G (w 1) - G (w 0))) -
        (F (w 2) - F (w 1)) * Real.log ((F (w 2) - F (w 1)) / (G (w 2) - G (w 1))) := by
  rw [chainRelDiv_eq_sum_fin w, Fin.sum_univ_two]
  have h0c : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have h0s : (0 : Fin 2).succ = (1 : Fin 3) := rfl
  have h1c : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  have h1s : (1 : Fin 2).succ = (2 : Fin 3) := rfl
  rw [h0c, h0s, h1c, h1s]
  ring

end ChainRelativeDivergence

/-! ### Finite-chain cumulative distribution functions -/

section FiniteChainCDF

/-- Finite-chain cumulative distribution function $F_p(x) = \sum_{i.\mathrm{succ} \le w^{-1}(x)}
p(i)$ on $W$ associated with $w : \mathrm{Fin}(n + 1) \simeq_o W$ and
$p : \mathrm{PMF}(\mathrm{Fin}\,n)$. -/
noncomputable def finChainCDF {W : Type*} [LE W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (p : PMF (Fin n)) (x : W) : ℝ :=
  ∑ i : Fin n with i.succ ≤ w.symm x, (p i).toReal

/-- Definitional unfolding of `finChainCDF`. -/
theorem finChainCDF_def {W : Type*} [LE W] {n : ℕ} (w : Fin (n + 1) ≃o W) (p : PMF (Fin n)) :
    finChainCDF w p = fun x ↦ ∑ i : Fin n with i.succ ≤ w.symm x, (p i).toReal := by rfl

@[simp, grind =]
theorem finChainCDF_apply {W : Type*} [LE W] {n : ℕ} (w : Fin (n + 1) ≃o W) (p : PMF (Fin n))
    (x : W) : finChainCDF w p x = ∑ i : Fin n with i.succ ≤ w.symm x, (p i).toReal := by rfl

/-- At the bottom element `w 0`, `finChainCDF w p` evaluates to $0$. -/
@[grind =]
theorem finChainCDF_zero {W : Type*} [LE W] {n : ℕ} (w : Fin (n + 1) ≃o W) (p : PMF (Fin n)) :
    finChainCDF w p (w 0) = 0 := by
  rw [finChainCDF_apply, w.symm_apply_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi
  exact absurd hi.2 (Fin.succ_ne_zero i ∘ le_bot_iff.1)

/-- At the top element `w (Fin.last n)`, `finChainCDF w p` evaluates to $1$. -/
@[grind =]
theorem finChainCDF_last {W : Type*} [LE W] {n : ℕ} (w : Fin (n + 1) ≃o W) (p : PMF (Fin n)) :
    finChainCDF w p (w (Fin.last n)) = 1 := by
  rw [finChainCDF_apply, w.symm_apply_apply]
  have hfilter : ({i : Fin n | i.succ ≤ Fin.last n} : Finset (Fin n)) = Finset.univ := by
    ext i
    simp [Fin.le_last]
  have hsum : ∑ i : Fin n, p i = 1 := by simpa using p.tsum_coe
  rw [hfilter, ← ENNReal.toReal_sum fun i _ ↦ p.apply_ne_top i, hsum, ENNReal.toReal_one]

/-- Each covering-step increment of `finChainCDF w p` recovers `(p i).toReal`. -/
@[grind =]
theorem finChainCDF_succ_sub_castSucc {W : Type*} [LE W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (p : PMF (Fin n)) (i : Fin n) :
    finChainCDF w p (w i.succ) - finChainCDF w p (w i.castSucc) = (p i).toReal := by
  classical
  rw [finChainCDF_apply, finChainCDF_apply, w.symm_apply_apply, w.symm_apply_apply]
  have hset : ({j : Fin n | j.succ ≤ i.succ} : Finset (Fin n)) =
      insert i ({j : Fin n | j.succ ≤ i.castSucc} : Finset (Fin n)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnotMem : i ∉ ({j : Fin n | j.succ ≤ i.castSucc} : Finset (Fin n)) := by
    simp [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
  rw [hset, Finset.sum_insert hnotMem]
  ring

/-- `finChainCDF w p` is monotone on any preorder $W$ with $w : \mathrm{Fin}(n + 1) \simeq_o W$. -/
theorem monotone_finChainCDF {W : Type*} [Preorder W] {n : ℕ} (w : Fin (n + 1) ≃o W)
    (p : PMF (Fin n)) : Monotone (finChainCDF w p) := by
  intro x y hxy
  rw [finChainCDF_apply, finChainCDF_apply]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ ENNReal.toReal_nonneg
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans (w.symm.monotone hxy)⟩

/-- `finChainCDF w p` is a grading function if and only if every mass `p i` is nonzero. -/
theorem isGradingFunction_finChainCDF_iff {W : Type*} [Preorder W] {n : ℕ}
    (w : Fin (n + 1) ≃o W) (p : PMF (Fin n)) :
    IsGradingFunction (finChainCDF w p) ↔ ∀ i : Fin n, p i ≠ 0 := by
  rw [isGradingFunction_iff_strictMono_comp w, Fin.strictMono_iff_lt_succ]
  refine forall_congr' fun i ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, ← sub_pos, finChainCDF_succ_sub_castSucc]
  exact ⟨fun h hp0 ↦ by simp [hp0] at h, fun hp0 ↦ ENNReal.toReal_pos hp0 (p.apply_ne_top i)⟩

end FiniteChainCDF

end InformationTheory
