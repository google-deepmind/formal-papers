module

public import PaperLib.Analysis.AnalyticOMinimality.RealExpansion
public import PaperLib.ModelTheory.Algebra.IsRealClosed.Defs
public import PaperLib.ModelTheory.LinearOrder.QuantifierElimination
public import Mathlib.ModelTheory.Complexity

import PaperLib.ModelTheory.Algebra.IsRealClosed.QuantifierElimination
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# Denef–van den Dries Expanded Language, Universal Transfer, and RCF Elimination Bridge

Foundational first-order model-theoretic infrastructure for the Denef–van den Dries quantifier
elimination proof for $\mathbb{R}_{\mathrm{an}}$:

1. The canonical restricted-analytic operators—binary restricted division `Real.restrictedDivFun`
   ($D(x, y) = x / y$ for $|x| \le |y|$ with $y \ne 0$, else $0$), totalized unary reciprocal
   `Real.invUnaryFun` ($x \mapsto x^{-1}$), and totalized unary $k$-th roots `Real.nthRootUnaryFun`—
   together with the unified function families `Real.restrictedDivFamily`, `Real.invFunctionFamily`,
   `Real.rootFunctionFamily`, `Real.invRootFamily`, `Real.divInvFamily`, `Real.anDivFamily`,
   `Real.anInvFamily`, `Real.anDivInvFamily`, `Real.anStarFamily`, and `Real.anDivRootFamily`,
   and the language `FirstOrder.Language.anDivInvLang`.
2. Syntactic term and formula constructors in `anDivInvLang`, plus translation from
   `Language.ring.sum Language.order` to `anDivInvLang` and the canonical ordered-ring reduct
   `orderRingStructureOfAnDivInv`.
3. The universal-plus-RCF base theory `FirstOrder.Language.anDivInvTheory` and the
   **Universal Transfer Principle**: every quantifier-free sentence or formula valid on $\mathbb{R}$
   automatically holds in every model of `anDivInvTheory`.
4. Extraction of real-closed strictly ordered field structure (`anDivInvField`,
   `anDivInvLinearOrder`, `anDivInvIsStrictOrderedRing`, `anDivInvIsRealClosed`) and canonical
   order-preserving constant embedding `anConstHom : ℝ →+*o M` on every model of `anDivInvTheory`,
   together with universal algebraic identities for `invUnaryFun` and `restrictedDivFun`.
5. The RCF existential-elimination bridge `exists_mvPoly_dnf_of_orderRing_formula`: every
   `(Language.ring.sum Language.order)`-formula reduces uniformly across all models of
   `anDivInvTheory` to a finite DNF of multivariate $\mathbb{Z}$-polynomial equalities and strict
   positivity inequalities, realized both algebraically and via pure `anDivInvLang` syntax.
-/

public section

namespace Real

/-! ### 1. Restricted Division, Reciprocal, Roots, and Expanded Function Families -/

/-- Binary restricted division $D(x, y) = x / y$ when $|x| \le |y|$ and $y \ne 0$, and $0$
otherwise. -/
@[expose] noncomputable def restrictedDivFun (x : Fin 2 → ℝ) : ℝ :=
  if |x 0| ≤ |x 1| ∧ x 1 ≠ 0 then x 0 / x 1 else 0

lemma restrictedDivFun_def :
    restrictedDivFun = fun x : Fin 2 → ℝ ↦
      if |x 0| ≤ |x 1| ∧ x 1 ≠ 0 then x 0 / x 1 else 0 := rfl

@[simp, grind =]
lemma restrictedDivFun_apply (x : Fin 2 → ℝ) :
    restrictedDivFun x = if |x 0| ≤ |x 1| ∧ x 1 ≠ 0 then x 0 / x 1 else 0 := rfl

lemma restrictedDivFun_of_le_of_ne_zero {x y : ℝ} (hle : |x| ≤ |y|) (hy : y ≠ 0) :
    restrictedDivFun ![x, y] = x / y := by
  simp [restrictedDivFun, hle, hy]

lemma restrictedDivFun_of_not {x y : ℝ} (h : ¬ (|x| ≤ |y| ∧ y ≠ 0)) :
    restrictedDivFun ![x, y] = 0 := by
  simp [restrictedDivFun, h]

lemma abs_restrictedDivFun_le_one (x : Fin 2 → ℝ) : |restrictedDivFun x| ≤ 1 := by
  rw [restrictedDivFun_apply]
  split_ifs with h
  · rw [abs_div]
    exact (div_le_one (abs_pos.mpr h.2)).mpr h.1
  · simp

lemma restrictedDivFun_mul_eq {x y : ℝ} (hle : |x| ≤ |y|) (hy : y ≠ 0) :
    restrictedDivFun ![x, y] * y = x := by
  rw [restrictedDivFun_of_le_of_ne_zero hle hy, div_mul_cancel₀ x hy]

lemma restrictedDivFun_zero_right (x : ℝ) : restrictedDivFun ![x, 0] = 0 := by
  simp [restrictedDivFun]

/-- Totalized unary reciprocal $x \mapsto x^{-1}$ on `Fin 1 → ℝ` (with $0^{-1} = 0$). -/
@[expose] noncomputable def invUnaryFun (x : Fin 1 → ℝ) : ℝ := (x 0)⁻¹

lemma invUnaryFun_def : invUnaryFun = fun x : Fin 1 → ℝ ↦ (x 0)⁻¹ := rfl

@[simp, grind =]
lemma invUnaryFun_apply (x : Fin 1 → ℝ) : invUnaryFun x = (x 0)⁻¹ := rfl

/-- Totalized unary `k`-th root on `Fin 1 → ℝ`: `(x 0)^(1 / k)` for `x 0 > 0` and `0` else. -/
@[expose] noncomputable def nthRootUnaryFun (k : ℕ) (x : Fin 1 → ℝ) : ℝ :=
  if 0 < x 0 then (x 0) ^ ((k : ℝ)⁻¹) else 0

lemma nthRootUnaryFun_def (k : ℕ) :
    nthRootUnaryFun k =
      fun x : Fin 1 → ℝ ↦ if 0 < x 0 then (x 0) ^ ((k : ℝ)⁻¹) else 0 := rfl

@[simp, grind =] lemma nthRootUnaryFun_apply (k : ℕ) (x : Fin 1 → ℝ) :
    nthRootUnaryFun k x = if 0 < x 0 then (x 0) ^ ((k : ℝ)⁻¹) else 0 := rfl

lemma nthRootUnaryFun_of_pos (k : ℕ) {x : Fin 1 → ℝ} (hx : 0 < x 0) :
    nthRootUnaryFun k x = (x 0) ^ ((k : ℝ)⁻¹) := by simp [hx]

lemma nthRootUnaryFun_of_nonpos (k : ℕ) {x : Fin 1 → ℝ} (hx : x 0 ≤ 0) :
    nthRootUnaryFun k x = 0 := by simp [not_lt.mpr hx]

lemma nthRootUnaryFun_pos_of_pos (k : ℕ) {x : Fin 1 → ℝ} (hx : 0 < x 0) :
    0 < nthRootUnaryFun k x := by
  rw [nthRootUnaryFun_of_pos k hx]; exact Real.rpow_pos_of_pos hx _

lemma nthRootUnaryFun_pow_of_pos {k : ℕ} (hk : k ≠ 0) {x : Fin 1 → ℝ} (hx : 0 < x 0) :
    (nthRootUnaryFun k x) ^ k = x 0 := by
  rw [nthRootUnaryFun_of_pos k hx, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk), Real.rpow_one]

lemma nthRootUnaryFun_le_one_of_pos_le_one (k : ℕ) {x : Fin 1 → ℝ} (hx0 : 0 < x 0)
    (hx1 : x 0 ≤ 1) : nthRootUnaryFun k x ≤ 1 := by
  rw [nthRootUnaryFun_of_pos k hx0]; exact Real.rpow_le_one hx0.le hx1 (by positivity)

lemma eq_nthRootUnaryFun_of_pos_pow {k : ℕ} (hk : k ≠ 0) {x : Fin 1 → ℝ} {y : ℝ}
    (hy : 0 < y) (hpow : y ^ k = x 0) : y = nthRootUnaryFun k x := by
  have hx : 0 < x 0 := hpow ▸ pow_pos hy k
  have h1 : y ^ k = (nthRootUnaryFun k x) ^ k := by rw [hpow, nthRootUnaryFun_pow_of_pos hk hx]
  have h2 := congrArg (fun t : ℝ ↦ t ^ ((k : ℝ)⁻¹)) h1
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hy.le,
    ← Real.rpow_mul (nthRootUnaryFun_pos_of_pos k hx).le,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk), Real.rpow_one, Real.rpow_one] at h2
  exact h2

/-- The arity-graded family consisting solely of binary restricted division
`Real.restrictedDivFun`. -/
@[expose] noncomputable def restrictedDivFamily : Real.FunctionFamily
  | 2 => {restrictedDivFun} | _ => ∅

/-- The arity-graded function family generated by `Real.invUnaryFun`. -/
@[expose] noncomputable def invFunctionFamily : Real.FunctionFamily
  | 1 => {invUnaryFun} | _ => ∅

/-- The arity-graded family of totalized positive $n$-th root functions. -/
@[expose] noncomputable def rootFunctionFamily : Real.FunctionFamily
  | 1 => {f | ∃ d : ℕ, f = nthRootUnaryFun (d + 1)} | _ => ∅

/-- The arity-graded family containing `Real.invUnaryFun` and `Real.nthRootUnaryFun k` (`k ≥ 1`)
in arity `1`. -/
@[expose] noncomputable def invRootFamily : Real.FunctionFamily
  | 1 => {invUnaryFun} ∪ {f | ∃ k : ℕ, 1 ≤ k ∧ f = nthRootUnaryFun k} | _ => ∅

/-- The arity-graded family consisting of unary reciprocal and binary restricted division. -/
@[expose] noncomputable def divInvFamily : Real.FunctionFamily
  | 1 => {invUnaryFun} | 2 => {restrictedDivFun} | _ => ∅

lemma invUnaryFun_mem_divInvFamily : invUnaryFun ∈ divInvFamily 1 := rfl
lemma restrictedDivFun_mem_divInvFamily : restrictedDivFun ∈ divInvFamily 2 := rfl

/-- The Denef–van den Dries function family $\mathcal{F}_{\mathrm{an}, D}$: restricted
real-analytic functions together with restricted division. -/
@[expose] noncomputable def anDivFamily : Real.FunctionFamily :=
  restrictedAnalyticFamily.union restrictedDivFamily

/-- The restricted analytic inverse family $\mathcal{F}_{\mathrm{an}}(\cdot^{-1})$. -/
@[expose] noncomputable def anInvFamily : Real.FunctionFamily :=
  restrictedAnalyticFamily.union invFunctionFamily

/-- The Denef–van den Dries expanded function family
$\mathcal{F}_{\mathrm{an}, D, {}^{-1}} = \mathcal{F}_{\mathrm{an}} \cup \{D, {}^{-1}\}$. -/
@[expose] noncomputable def anDivInvFamily : Real.FunctionFamily :=
  restrictedAnalyticFamily.union divInvFamily

/-- The Denef–van den Dries–Macintyre–Marker family
$\mathcal{F}_{\mathrm{an}}^* = \mathcal{F}_{\mathrm{an}}(\cdot^{-1}, (\sqrt[n]{\cdot})_{n \ge 1})$.
-/
@[expose] noncomputable def anStarFamily : Real.FunctionFamily :=
  anInvFamily.union rootFunctionFamily

/-- The expanded analytic family $\mathcal{F}^* = \mathcal{F}_{\mathrm{an}, D, \mathrm{inv},
(\cdot)^{1/k}}$. -/
@[expose] noncomputable def anDivRootFamily : Real.FunctionFamily :=
  anDivFamily.union invRootFamily

lemma restrictedAnalyticFamily_subset_anDivInvFamily (n : ℕ) :
    restrictedAnalyticFamily n ⊆ anDivInvFamily n := Set.subset_union_left

lemma invUnaryFun_mem_anDivInvFamily : invUnaryFun ∈ anDivInvFamily 1 :=
  Or.inr invUnaryFun_mem_divInvFamily

lemma restrictedDivFun_mem_anDivInvFamily : restrictedDivFun ∈ anDivInvFamily 2 :=
  Or.inr restrictedDivFun_mem_divInvFamily

lemma indicator_unitCube_mem_anDivInvFamily {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : AnalyticOnNhd ℝ g (unitCube n)) : (unitCube n).indicator g ∈ anDivInvFamily n :=
  Or.inl (indicator_unitCube_mem_restrictedAnalyticFamily hg)

lemma divInvFamily_eq_union : divInvFamily = invFunctionFamily.union restrictedDivFamily := by
  ext n f
  rcases n with _ | _ | _ | n <;> simp [divInvFamily, invFunctionFamily, restrictedDivFamily,
    FunctionFamily.union]

lemma invRootFamily_eq_union : invRootFamily = invFunctionFamily.union rootFunctionFamily := by
  ext n f
  rcases n with _ | _ | n
  · simp [invRootFamily, invFunctionFamily, rootFunctionFamily, FunctionFamily.union]
  · simp only [invRootFamily, invFunctionFamily, rootFunctionFamily, FunctionFamily.union,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact or_congr_right ⟨fun ⟨k, hk, h⟩ ↦ ⟨k - 1, by rwa [Nat.sub_add_cancel hk]⟩,
      fun ⟨d, h⟩ ↦ ⟨d + 1, Nat.succ_pos d, h⟩⟩
  · simp [invRootFamily, invFunctionFamily, rootFunctionFamily, FunctionFamily.union]

lemma anDivInvFamily_subset_anDivRootFamily (n : ℕ) :
    anDivInvFamily n ⊆ anDivRootFamily n := by
  intro f hf
  rcases hf with hf | hf
  · exact Or.inl (Or.inl hf)
  · rcases n with _ | _ | _ | n
    · exact hf.elim
    · exact Or.inr (Or.inl hf)
    · exact Or.inl (Or.inr hf)
    · exact hf.elim

lemma anStarFamily_subset_anDivRootFamily (n : ℕ) :
    anStarFamily n ⊆ anDivRootFamily n := by
  intro f hf
  rcases hf with (hf | hf) | hf
  · exact Or.inl (Or.inl hf)
  · exact Or.inr (by simpa [invRootFamily_eq_union, FunctionFamily.union] using Or.inl hf)
  · exact Or.inr (by simpa [invRootFamily_eq_union, FunctionFamily.union] using Or.inr hf)

end Real

namespace FirstOrder.Language

open FirstOrder Structure BoundedFormula

/-! ### 2. Syntax Constructors and Quantifier-Free Closure for `anDivInvLang` -/

/-- The Denef–van den Dries language $\mathcal{L}_{\mathrm{an}, D, {}^{-1}}$. -/
noncomputable abbrev anDivInvLang : Language := realExpansion Real.anDivInvFamily

/-- Constant term for $r \in \mathbb{R}$ in `anDivInvLang`. -/
@[expose] noncomputable def anConst {γ : Type*} (r : ℝ) : anDivInvLang.Term γ :=
  Term.func (RealExpansionFunc.constSym r : anDivInvLang.Functions 0) Fin.elim0

/-- Addition term in `anDivInvLang`. -/
@[expose] noncomputable def anAdd {γ : Type*} (t₁ t₂ : anDivInvLang.Term γ) :
    anDivInvLang.Term γ :=
  Term.func (RealExpansionFunc.addSym : anDivInvLang.Functions 2) ![t₁, t₂]

/-- Multiplication term in `anDivInvLang`. -/
@[expose] noncomputable def anMul {γ : Type*} (t₁ t₂ : anDivInvLang.Term γ) :
    anDivInvLang.Term γ :=
  Term.func (RealExpansionFunc.mulSym : anDivInvLang.Functions 2) ![t₁, t₂]

/-- Negation term $(-1) \cdot t$ in `anDivInvLang`. -/
@[expose] noncomputable def anNeg {γ : Type*} (t : anDivInvLang.Term γ) : anDivInvLang.Term γ :=
  anMul (anConst (-1)) t

/-- Subtraction term $t_1 + (-1) \cdot t_2$ in `anDivInvLang`. -/
@[expose] noncomputable def anSub {γ : Type*} (t₁ t₂ : anDivInvLang.Term γ) :
    anDivInvLang.Term γ :=
  anAdd t₁ (anNeg t₂)

/-- Natural-number power term in `anDivInvLang`. -/
@[expose] noncomputable def anPow {γ : Type*} (t : anDivInvLang.Term γ) :
    ℕ → anDivInvLang.Term γ
  | 0 => anConst 1
  | n + 1 => anMul (anPow t n) t

/-- Reciprocal term $t^{-1}$ in `anDivInvLang`. -/
@[expose] noncomputable def anInv {γ : Type*} (t : anDivInvLang.Term γ) : anDivInvLang.Term γ :=
  Term.func (RealExpansionFunc.familySym Real.invUnaryFun
    Real.invUnaryFun_mem_anDivInvFamily : anDivInvLang.Functions 1) ![t]

/-- Restricted division term $D(t_1, t_2)$ in `anDivInvLang`. -/
@[expose] noncomputable def anDiv {γ : Type*} (t₁ t₂ : anDivInvLang.Term γ) :
    anDivInvLang.Term γ :=
  Term.func (RealExpansionFunc.familySym Real.restrictedDivFun
    Real.restrictedDivFun_mem_anDivInvFamily : anDivInvLang.Functions 2) ![t₁, t₂]

/-- Family function application term in `anDivInvLang`. -/
@[expose] noncomputable def anFun {γ : Type*} {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (hf : f ∈ Real.anDivInvFamily k) (ts : Fin k → anDivInvLang.Term γ) : anDivInvLang.Term γ :=
  Term.func (RealExpansionFunc.familySym f hf : anDivInvLang.Functions k) ts

/-- Restricted analytic function application term in `anDivInvLang`. -/
@[expose] noncomputable def anAnalyticFun {γ : Type*} {k : ℕ} (g : (Fin k → ℝ) → ℝ)
    (hg : AnalyticOnNhd ℝ g (Real.unitCube k))
    (ts : Fin k → anDivInvLang.Term γ) : anDivInvLang.Term γ :=
  anFun ((Real.unitCube k).indicator g) (Real.indicator_unitCube_mem_anDivInvFamily hg) ts

/-- Inequality formula $t_1 \le t_2$ in `anDivInvLang`. -/
@[expose] noncomputable def anLe {α : Type*} {n : ℕ} (t₁ t₂ : anDivInvLang.Term (α ⊕ Fin n)) :
    anDivInvLang.BoundedFormula α n :=
  Relations.boundedFormula₂ (leSymb : anDivInvLang.Relations 2) t₁ t₂

/-- Strict inequality formula $t_1 < t_2$ (encoded as $\neg (t_2 \le t_1)$) in `anDivInvLang`. -/
@[expose] noncomputable def anLt {α : Type*} {n : ℕ} (t₁ t₂ : anDivInvLang.Term (α ⊕ Fin n)) :
    anDivInvLang.BoundedFormula α n :=
  ∼(anLe t₂ t₁)

/-- Cube membership formula $\bigwedge_{i < k} (-1 \le t_i \land t_i \le 1)$ in `anDivInvLang`. -/
@[expose] noncomputable def anInCube {α : Type*} {n k : ℕ}
    (ts : Fin k → anDivInvLang.Term (α ⊕ Fin n)) :
    anDivInvLang.BoundedFormula α n :=
  BoundedFormula.listInf ((List.finRange k).map fun i ↦
    anLe (anConst (-1)) (ts i) ⊓ anLe (ts i) (anConst 1))

@[simp] lemma realize_anConst_real {γ : Type*} (r : ℝ) (v : γ → ℝ) :
    (anConst r).realize v = r := rfl

@[simp] lemma realize_anAdd_real {γ : Type*} (t₁ t₂ : anDivInvLang.Term γ) (v : γ → ℝ) :
    (anAdd t₁ t₂).realize v = t₁.realize v + t₂.realize v := rfl

@[simp] lemma realize_anMul_real {γ : Type*} (t₁ t₂ : anDivInvLang.Term γ) (v : γ → ℝ) :
    (anMul t₁ t₂).realize v = t₁.realize v * t₂.realize v := rfl

@[simp] lemma realize_anNeg_real {γ : Type*} (t : anDivInvLang.Term γ) (v : γ → ℝ) :
    (anNeg t).realize v = -(t.realize v) := by
  change (-1 : ℝ) * t.realize v = -(t.realize v); ring

@[simp] lemma realize_anSub_real {γ : Type*} (t₁ t₂ : anDivInvLang.Term γ) (v : γ → ℝ) :
    (anSub t₁ t₂).realize v = t₁.realize v - t₂.realize v := by
  change t₁.realize v + (-1 : ℝ) * t₂.realize v = t₁.realize v - t₂.realize v; ring

@[simp] lemma realize_anPow_real {γ : Type*} (t : anDivInvLang.Term γ) (m : ℕ) (v : γ → ℝ) :
    (anPow t m).realize v = (t.realize v) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (anPow t m).realize v * t.realize v = (t.realize v) ^ (m + 1)
    rw [ih, pow_succ]

@[simp] lemma realize_anInv_real {γ : Type*} (t : anDivInvLang.Term γ) (v : γ → ℝ) :
    (anInv t).realize v = (t.realize v)⁻¹ := rfl

@[simp] lemma realize_anDiv_real {γ : Type*} (t₁ t₂ : anDivInvLang.Term γ) (v : γ → ℝ) :
    (anDiv t₁ t₂).realize v = Real.restrictedDivFun ![t₁.realize v, t₂.realize v] := by
  change Real.restrictedDivFun (fun i ↦ (![t₁, t₂] i).realize v) = _
  congr 1; ext i; fin_cases i <;> rfl

@[simp]
lemma realize_anFun_real {γ : Type*} {k : ℕ} (f : (Fin k → ℝ) → ℝ)
    (hf : f ∈ Real.anDivInvFamily k) (ts : Fin k → anDivInvLang.Term γ) (v : γ → ℝ) :
    (anFun f hf ts).realize v = f (fun i ↦ (ts i).realize v) := rfl

@[simp]
lemma realize_anAnalyticFun_real {γ : Type*} {k : ℕ} (g : (Fin k → ℝ) → ℝ)
    (hg : AnalyticOnNhd ℝ g (Real.unitCube k)) (ts : Fin k → anDivInvLang.Term γ) (v : γ → ℝ) :
    (anAnalyticFun g hg ts).realize v =
      (Real.unitCube k).indicator g (fun i ↦ (ts i).realize v) := rfl

@[simp]
lemma realize_anLe_real {α : Type*} {n : ℕ} (t₁ t₂ : anDivInvLang.Term (α ⊕ Fin n))
    (v : α → ℝ) (xs : Fin n → ℝ) :
    (anLe t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) ≤ t₂.realize (Sum.elim v xs) := by
  rw [anLe, BoundedFormula.realize_rel₂, relMap_leSymb]
  rfl

@[simp]
lemma realize_anLt_real {α : Type*} {n : ℕ} (t₁ t₂ : anDivInvLang.Term (α ⊕ Fin n))
    (v : α → ℝ) (xs : Fin n → ℝ) :
    (anLt t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) < t₂.realize (Sum.elim v xs) := by
  simp [anLt, not_le]

@[simp]
lemma realize_anInCube_real {α : Type*} {n k : ℕ}
    (ts : Fin k → anDivInvLang.Term (α ⊕ Fin n)) (v : α → ℝ) (xs : Fin n → ℝ) :
    (anInCube ts).Realize v xs ↔
      (fun i ↦ (ts i).realize (Sum.elim v xs)) ∈ Real.unitCube k := by
  simp [anInCube, BoundedFormula.realize_listInf, Real.mem_unitCube_iff]

lemma isQF_anLe {α : Type*} {n : ℕ} (t₁ t₂ : anDivInvLang.Term (α ⊕ Fin n)) :
    (anLe t₁ t₂).IsQF :=
  (BoundedFormula.IsAtomic.rel (leSymb : anDivInvLang.Relations 2) ![t₁, t₂]).isQF

lemma isQF_anLt {α : Type*} {n : ℕ} (t₁ t₂ : anDivInvLang.Term (α ⊕ Fin n)) :
    (anLt t₁ t₂).IsQF :=
  (isQF_anLe t₂ t₁).not

lemma isQF_listInf {L : Language} {α : Type*} {n : ℕ}
    {l : List (L.BoundedFormula α n)} (hl : ∀ φ ∈ l, φ.IsQF) :
    (BoundedFormula.listInf l).IsQF := by
  induction l with
  | nil => exact BoundedFormula.isQF_bot.not
  | cons φ ls ih =>
    rw [BoundedFormula.listInf_cons]
    exact (hl φ List.mem_cons_self).inf (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ))

lemma isQF_listSup {L : Language} {α : Type*} {n : ℕ}
    {l : List (L.BoundedFormula α n)} (hl : ∀ φ ∈ l, φ.IsQF) :
    (BoundedFormula.listSup l).IsQF := by
  induction l with
  | nil => exact BoundedFormula.isQF_bot
  | cons φ ls ih =>
    rw [BoundedFormula.listSup_cons]
    exact (hl φ List.mem_cons_self).sup (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ))

lemma isQF_anInCube {α : Type*} {n k : ℕ} (ts : Fin k → anDivInvLang.Term (α ⊕ Fin n)) :
    (anInCube ts).IsQF := by
  refine isQF_listInf fun φ hφ ↦ ?_
  simp only [List.mem_map] at hφ
  rcases hφ with ⟨i, _, rfl⟩
  exact (isQF_anLe _ _).inf (isQF_anLe _ _)

lemma isQF_subst {L : Language} {α β : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsQF) (f : α → L.Term β) : (φ.subst f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts => exact (BoundedFormula.IsAtomic.rel R _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private lemma isUniversal_alls_of_isUniversal {L : Language} {α : Type*} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsUniversal → φ.alls.IsUniversal
  | 0, _, hφ => hφ
  | n + 1, _, hφ => isUniversal_alls_of_isUniversal (n := n) hφ.all

lemma isUniversal_alls {L : Language} {α : Type*} {n : ℕ} {φ : L.BoundedFormula α n}
    (hφ : φ.IsQF) : φ.alls.IsUniversal :=
  isUniversal_alls_of_isUniversal hφ.isUniversal

/-! ### 3. Translation from `Language.ring.sum Language.order` and Ordered-Ring Reduct -/

/-- Syntactic translation of `(Language.ring.sum Language.order)`-terms into `anDivInvLang`. -/
@[expose] noncomputable def translateOrderRingTerm {γ : Type*} :
    (Language.ring.sum Language.order).Term γ → anDivInvLang.Term γ
  | .var a => Term.var a
  | .func (Sum.inl f) ts =>
      match f with
      | .add => anAdd (translateOrderRingTerm (ts 0)) (translateOrderRingTerm (ts 1))
      | .mul => anMul (translateOrderRingTerm (ts 0)) (translateOrderRingTerm (ts 1))
      | .neg => anNeg (translateOrderRingTerm (ts 0))
      | .zero => anConst 0
      | .one => anConst 1
  | .func (Sum.inr f) _ => Empty.elim f

/-- Syntactic translation of `(Language.ring.sum Language.order)`-bounded formulas into
`anDivInvLang`. -/
@[expose] noncomputable def translateOrderRingFormula {α : Type*} :
    ∀ {n : ℕ}, (Language.ring.sum Language.order).BoundedFormula α n →
      anDivInvLang.BoundedFormula α n
  | _, .falsum => ⊥
  | _, .equal t₁ t₂ => (translateOrderRingTerm t₁) =' (translateOrderRingTerm t₂)
  | _, .rel (Sum.inl r) _ => Empty.elim r
  | _, .rel (Sum.inr r) ts =>
      match r with
      | .le => anLe (translateOrderRingTerm (ts 0)) (translateOrderRingTerm (ts 1))
  | _, .imp φ₁ φ₂ => (translateOrderRingFormula φ₁) ⟹ (translateOrderRingFormula φ₂)
  | _, .all φ => (translateOrderRingFormula φ).all

/-- Syntactic translation of `(Language.ring.sum Language.order)`-sentences into `anDivInvLang`. -/
noncomputable abbrev translateOrderRingSentence (σ : (Language.ring.sum Language.order).Sentence) :
    anDivInvLang.Sentence :=
  translateOrderRingFormula σ

lemma isQF_translateOrderRingFormula {α : Type*} {n : ℕ}
    {φ : (Language.ring.sum Language.order).BoundedFormula α n} (hφ : φ.IsQF) :
    (translateOrderRingFormula φ).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel R ts =>
      rcases R with r | r
      · exact Empty.elim r
      · cases r; exact isQF_anLe _ _
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

/-- Canonical `(Language.ring.sum Language.order)`-structure induced by an
`anDivInvLang`-structure, interpreting `-x` as `(-1) * x`. -/
@[expose, instance_reducible]
noncomputable def orderRingStructureOfAnDivInv (M : Type*) [anDivInvLang.Structure M] :
    (Language.ring.sum Language.order).Structure M where
  funMap := fun {n} f x ↦
    match n, f with
    | 2, Sum.inl .add =>
        funMap (L := anDivInvLang) (RealExpansionFunc.addSym : anDivInvLang.Functions 2) x
    | 2, Sum.inl .mul =>
        funMap (L := anDivInvLang) (RealExpansionFunc.mulSym : anDivInvLang.Functions 2) x
    | 1, Sum.inl .neg =>
        funMap (L := anDivInvLang) (RealExpansionFunc.mulSym : anDivInvLang.Functions 2)
          ![funMap (L := anDivInvLang) (RealExpansionFunc.constSym (-1) : anDivInvLang.Functions 0)
            Fin.elim0, x 0]
    | 0, Sum.inl .zero =>
        funMap (L := anDivInvLang) (RealExpansionFunc.constSym 0 : anDivInvLang.Functions 0)
          Fin.elim0
    | 0, Sum.inl .one =>
        funMap (L := anDivInvLang) (RealExpansionFunc.constSym 1 : anDivInvLang.Functions 0)
          Fin.elim0
    | _, Sum.inr f => Empty.elim f
  RelMap := fun {n} r x ↦
    match n, r with
    | _, Sum.inl r => Empty.elim r
    | 2, Sum.inr .le =>
        RelMap (L := anDivInvLang) (leSymb : anDivInvLang.Relations 2) x

lemma realize_translateOrderRingTerm {M : Type*} [anDivInvLang.Structure M] {γ : Type*}
    (t : (Language.ring.sum Language.order).Term γ) (v : γ → M) :
    (translateOrderRingTerm t).realize v =
      @Term.realize _ M (orderRingStructureOfAnDivInv M) _ v t := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    rcases f with f | f
    · cases f with
      | add =>
        change funMap (L := anDivInvLang) (RealExpansionFunc.addSym : anDivInvLang.Functions 2)
          (fun i ↦ (![translateOrderRingTerm (ts 0),
            translateOrderRingTerm (ts 1)] i).realize v) =
          funMap (L := anDivInvLang) (RealExpansionFunc.addSym : anDivInvLang.Functions 2)
            (fun i ↦ @Term.realize _ M (orderRingStructureOfAnDivInv M) _ v (ts i))
        congr 1; ext i; fin_cases i <;> simp [ih]
      | mul =>
        change funMap (L := anDivInvLang) (RealExpansionFunc.mulSym : anDivInvLang.Functions 2)
          (fun i ↦ (![translateOrderRingTerm (ts 0),
            translateOrderRingTerm (ts 1)] i).realize v) =
          funMap (L := anDivInvLang) (RealExpansionFunc.mulSym : anDivInvLang.Functions 2)
            (fun i ↦ @Term.realize _ M (orderRingStructureOfAnDivInv M) _ v (ts i))
        congr 1; ext i; fin_cases i <;> simp [ih]
      | neg =>
        change funMap (L := anDivInvLang) (RealExpansionFunc.mulSym : anDivInvLang.Functions 2)
          (fun i ↦ (![anConst (-1), translateOrderRingTerm (ts 0)] i).realize v) =
          funMap (L := anDivInvLang) (RealExpansionFunc.mulSym : anDivInvLang.Functions 2)
            ![funMap (L := anDivInvLang)
                (RealExpansionFunc.constSym (-1) : anDivInvLang.Functions 0) Fin.elim0,
              @Term.realize _ M (orderRingStructureOfAnDivInv M) _ v (ts 0)]
        congr 1; ext i; fin_cases i
        · change funMap (L := anDivInvLang)
            (RealExpansionFunc.constSym (-1) : anDivInvLang.Functions 0) _ =
            funMap (L := anDivInvLang)
              (RealExpansionFunc.constSym (-1) : anDivInvLang.Functions 0) Fin.elim0
          congr 1; exact Subsingleton.elim _ _
        · simp [ih]
      | zero =>
        change funMap (L := anDivInvLang)
          (RealExpansionFunc.constSym 0 : anDivInvLang.Functions 0) _ =
          funMap (L := anDivInvLang)
            (RealExpansionFunc.constSym 0 : anDivInvLang.Functions 0) Fin.elim0
        congr 1; exact Subsingleton.elim _ _
      | one =>
        change funMap (L := anDivInvLang)
          (RealExpansionFunc.constSym 1 : anDivInvLang.Functions 0) _ =
          funMap (L := anDivInvLang)
            (RealExpansionFunc.constSym 1 : anDivInvLang.Functions 0) Fin.elim0
        congr 1; exact Subsingleton.elim _ _
    · exact Empty.elim f

lemma realize_translateOrderRingFormula {M : Type*} [anDivInvLang.Structure M] {α : Type*}
    {n : ℕ} (φ : (Language.ring.sum Language.order).BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) :
    (translateOrderRingFormula φ).Realize v xs ↔
      @BoundedFormula.Realize _ M (orderRingStructureOfAnDivInv M) _ _ φ v xs := by
  let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change (translateOrderRingTerm t₁).realize (Sum.elim v xs) =
        (translateOrderRingTerm t₂).realize (Sum.elim v xs) ↔
      Term.realize (Sum.elim v xs) t₁ = Term.realize (Sum.elim v xs) t₂
    rw [realize_translateOrderRingTerm, realize_translateOrderRingTerm]
  | rel R ts =>
    rcases R with r | r
    · exact Empty.elim r
    · cases r
      rw [translateOrderRingFormula, anLe, BoundedFormula.realize_rel₂]
      change RelMap (L := anDivInvLang) (leSymb : anDivInvLang.Relations 2)
        ![(translateOrderRingTerm (ts 0)).realize (Sum.elim v xs),
          (translateOrderRingTerm (ts 1)).realize (Sum.elim v xs)] ↔
        RelMap (L := anDivInvLang) (leSymb : anDivInvLang.Relations 2)
          (fun i ↦ Term.realize (Sum.elim v xs) (ts i))
      refine iff_of_eq (congrArg _ ?_)
      ext i; fin_cases i <;> simp [realize_translateOrderRingTerm]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [translateOrderRingFormula, BoundedFormula.realize_imp, ih₁, ih₂]
  | all φ ih =>
    simp only [translateOrderRingFormula, BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ ih (Fin.snoc xs a)

lemma realize_translateOrderRingSentence {M : Type*} [anDivInvLang.Structure M]
    (σ : (Language.ring.sum Language.order).Sentence) :
    M ⊨ translateOrderRingSentence σ ↔
      @Sentence.Realize _ M (orderRingStructureOfAnDivInv M) σ := by
  let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
  have h := realize_translateOrderRingFormula (M := M) σ Empty.elim Fin.elim0
  have h1 : (Empty.elim : Empty → M) = default := Subsingleton.elim _ _
  have h2 : (Fin.elim0 : Fin 0 → M) = default := Subsingleton.elim _ _
  rw [h1, h2] at h
  exact h

private lemma models_RCF_real_orderRingStructureOfAnDivInv :
    @Theory.Model _ ℝ (orderRingStructureOfAnDivInv ℝ) Theory.RCF := by
  let stRing : Language.ring.Structure ℝ :=
    @OrderedRing.ringStructureOfOrderedRingStructure ℝ (orderRingStructureOfAnDivInv ℝ)
  let stOrd : Language.order.Structure ℝ :=
    @OrderedRing.orderStructureOfOrderedRingStructure ℝ (orderRingStructureOfAnDivInv ℝ)
  have hsum : orderRingStructureOfAnDivInv ℝ =
      @Language.sumStructure Language.ring Language.order ℝ stRing stOrd :=
    @OrderedRing.sum_eq_reduct_structures ℝ (orderRingStructureOfAnDivInv ℝ)
  let hcr : FirstOrder.Ring.CompatibleRing ℝ :=
    { toStructure := stRing
      funMap_add := fun _ ↦ rfl
      funMap_mul := fun _ ↦ rfl
      funMap_neg := fun x ↦ by
        change (-1 : ℝ) * x 0 = -(x 0)
        ring
      funMap_zero := fun _ ↦ rfl
      funMap_one := fun _ ↦ rfl }
  have hord : @Language.OrderedStructure (Language.ring.sum Language.order) ℝ _ _
      (@Language.sumStructure Language.ring Language.order ℝ hcr.toStructure stOrd) :=
    ⟨fun _ ↦ Iff.rfl⟩
  have hmod : @Theory.Model _ ℝ
      (@Language.sumStructure Language.ring Language.order ℝ hcr.toStructure stOrd) Theory.RCF :=
    (@OrderedRing.models_RCF_iff_isRealClosed ℝ _ _ _ hcr stOrd hord).mpr inferInstance
  change @Theory.Model _ ℝ (orderRingStructureOfAnDivInv ℝ) Theory.RCF
  rw [hsum]
  exact hmod

/-! ### 4. The Base Theory `anDivInvTheory` and Universal Transfer -/

/-- The Denef–van den Dries base theory in `anDivInvLang`: all universal sentences true in
$\mathbb{R}_{\mathrm{an}, D, {}^{-1}}$ together with the translated axioms of real closed fields
`Theory.RCF`. -/
@[expose] noncomputable def anDivInvTheory : anDivInvLang.Theory :=
  {σ : anDivInvLang.Sentence | σ.IsUniversal ∧ ℝ ⊨ σ} ∪
    translateOrderRingSentence '' Theory.RCF

/-- $\mathbb{R}$ is a model of `anDivInvTheory`. -/
instance instModelAnDivInvTheoryReal : ℝ ⊨ anDivInvTheory := by
  refine Theory.model_union_iff.mpr ⟨⟨fun _ hσ ↦ hσ.2⟩, ⟨?_⟩⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact (realize_translateOrderRingSentence τ).mpr
    (models_RCF_real_orderRingStructureOfAnDivInv.realize_of_mem τ hτ)

/-- `anDivInvTheory` is contained in the complete theory `realExpansionTheory Real.anDivInvFamily`.
-/
theorem anDivInvTheory_subset_realExpansionTheory :
    anDivInvTheory ⊆ realExpansionTheory Real.anDivInvFamily :=
  fun σ hσ ↦ instModelAnDivInvTheoryReal.realize_of_mem σ hσ

/-- **Universal Transfer (Bounded Formulas)**: any quantifier-free bounded formula over `Empty`
that holds for all tuples in $\mathbb{R}$ holds for all tuples in every model of
`anDivInvTheory`. -/
theorem realize_of_realize_real_of_isQF {n : ℕ} {φ : anDivInvLang.BoundedFormula Empty n}
    (hφ : φ.IsQF) (hReal : ∀ x : Fin n → ℝ, φ.Realize Empty.elim x)
    (M : Type*) [anDivInvLang.Structure M] [hM : M ⊨ anDivInvTheory] (x : Fin n → M) :
    φ.Realize Empty.elim x := by
  have hmem : φ.alls ∈ anDivInvTheory :=
    Or.inl ⟨isUniversal_alls hφ, by
      rw [Sentence.Realize, BoundedFormula.realize_alls]
      intro y
      convert hReal y⟩
  have hMalls := hM.realize_of_mem φ.alls hmem
  rw [Sentence.Realize, BoundedFormula.realize_alls] at hMalls
  convert hMalls x

/-- **Universal Transfer (Formulas over `Fin n`)**: any quantifier-free `Formula (Fin n)` that
holds for all tuples in $\mathbb{R}$ holds for all tuples in every model of `anDivInvTheory`. -/
theorem realize_formula_of_realize_real_of_isQF {n : ℕ} {φ : anDivInvLang.Formula (Fin n)}
    (hφ : φ.IsQF) (hReal : ∀ x : Fin n → ℝ, Formula.Realize φ x)
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (x : Fin n → M) :
    Formula.Realize φ x := by
  let ψ : anDivInvLang.BoundedFormula Empty n :=
    BoundedFormula.relabel (fun i : Fin n ↦ (Sum.inr i : Empty ⊕ Fin n)) φ
  have hψR : ∀ y : Fin n → ℝ, ψ.Realize Empty.elim y := fun y ↦ by
    simpa [ψ] using (Formula.realize_relabel_sumInr φ (v := Empty.elim) (x := y)).mpr (hReal y)
  have hψM : ψ.Realize Empty.elim x :=
    realize_of_realize_real_of_isQF (φ := ψ) (hφ.relabel _) hψR M x
  exact (Formula.realize_relabel_sumInr φ (v := Empty.elim) (x := x)).mp hψM

/-- **Universal Transfer for Semantic Equivalence**: two quantifier-free `Formula (Fin n)` that
agree on $\mathbb{R}$ are semantically equivalent over `anDivInvTheory`. -/
theorem formula_iff_of_realize_real_of_isQF {n : ℕ} {φ ψ : anDivInvLang.Formula (Fin n)}
    (hφ : φ.IsQF) (hψ : ψ.IsQF)
    (hReal : ∀ x : Fin n → ℝ, Formula.Realize φ x ↔ Formula.Realize ψ x) :
    φ ⇔[anDivInvTheory] ψ := fun M v xs ↦ by
  have hqf : (φ ⇔ ψ).IsQF := (hφ.imp hψ).inf (hψ.imp hφ)
  have hIff := realize_formula_of_realize_real_of_isQF (φ := φ ⇔ ψ) hqf
    (fun x ↦ BoundedFormula.realize_iff.mpr (hReal x)) M v
  simpa [Formula.Realize, Subsingleton.elim xs default] using hIff

/-! ### 5. Real Closed Ordered Field Extraction on Models of `anDivInvTheory` -/

/-- Every model of `anDivInvTheory` models `Theory.RCF` under its ordered-ring reduct
`orderRingStructureOfAnDivInv M`. -/
theorem models_RCF_of_model_anDivInvTheory (M : Type*) [anDivInvLang.Structure M]
    [hM : M ⊨ anDivInvTheory] :
    @Theory.Model _ M (orderRingStructureOfAnDivInv M) Theory.RCF :=
  let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
  ⟨fun σ hσ ↦ (realize_translateOrderRingSentence σ).mp
    (hM.realize_of_mem _ (Or.inr ⟨σ, hσ, rfl⟩))⟩

/-- Every model of `anDivInvTheory` is nonempty (witnessed by `constSym 0`). -/
theorem nonempty_of_model_anDivInvTheory (M : Type*) [anDivInvLang.Structure M] :
    Nonempty M :=
  ⟨funMap (L := anDivInvLang) (RealExpansionFunc.constSym 0 : anDivInvLang.Functions 0) Fin.elim0⟩

/-- Canonical `Field` structure extracted from a model of `anDivInvTheory`. -/
@[expose, instance_reducible]
noncomputable def anDivInvField (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] :
    Field M := by
  let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
  have _ : M ⊨ Theory.RCF := models_RCF_of_model_anDivInvTheory M
  exact OrderedRing.fieldOfModelOrderedField M

/-- Canonical `LinearOrder` structure extracted from a model of `anDivInvTheory`. -/
@[expose, instance_reducible]
noncomputable def anDivInvLinearOrder (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] :
    LinearOrder M := by
  let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
  have _ : M ⊨ Theory.RCF := models_RCF_of_model_anDivInvTheory M
  exact OrderedRing.linearOrderOfModelOrderedField M

/-- Every model of `anDivInvTheory` is a strictly ordered ring with respect to its extracted field
and linear order structures. -/
theorem anDivInvIsStrictOrderedRing (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] :
    @IsStrictOrderedRing M (anDivInvField M).toSemiring (anDivInvLinearOrder M).toPartialOrder := by
  let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
  have _ : M ⊨ Theory.RCF := models_RCF_of_model_anDivInvTheory M
  exact OrderedRing.isStrictOrderedRing_of_model_orderedField M

/-- Every model of `anDivInvTheory` is real closed with respect to its extracted field structure. -/
theorem anDivInvIsRealClosed (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] :
    @IsRealClosed M (anDivInvField M) := by
  let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
  have _ : M ⊨ Theory.RCF := models_RCF_of_model_anDivInvTheory M
  exact OrderedRing.isRealClosed_of_model_RCF M

section ModelAlgebra

variable (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]

attribute [local instance] anDivInvField anDivInvLinearOrder

@[instance_reducible]
private noncomputable def anDivInv_compatibleRing :
    let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
    let _ : Language.ring.Structure M := OrderedRing.ringStructureOfOrderedRingStructure M
    FirstOrder.Ring.CompatibleRing M := by
  let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
  have _ : M ⊨ Theory.RCF := models_RCF_of_model_anDivInvTheory M
  exact OrderedRing.compatibleRingOfModelOrderedField M

lemma anDivInv_funMap_add (x y : M) :
    funMap (L := anDivInvLang) (RealExpansionFunc.addSym : anDivInvLang.Functions 2) ![x, y] =
      x + y := by
  let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
  let _ : Language.ring.Structure M := OrderedRing.ringStructureOfOrderedRingStructure M
  exact (anDivInv_compatibleRing M).funMap_add ![x, y]

lemma anDivInv_funMap_mul (x y : M) :
    funMap (L := anDivInvLang) (RealExpansionFunc.mulSym : anDivInvLang.Functions 2) ![x, y] =
      x * y := by
  let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
  let _ : Language.ring.Structure M := OrderedRing.ringStructureOfOrderedRingStructure M
  exact (anDivInv_compatibleRing M).funMap_mul ![x, y]

lemma anDivInv_funMap_zero :
    funMap (L := anDivInvLang)
      (RealExpansionFunc.constSym 0 : anDivInvLang.Functions 0) Fin.elim0 = (0 : M) := by
  let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
  let _ : Language.ring.Structure M := OrderedRing.ringStructureOfOrderedRingStructure M
  exact (anDivInv_compatibleRing M).funMap_zero Fin.elim0

lemma anDivInv_funMap_one :
    funMap (L := anDivInvLang)
      (RealExpansionFunc.constSym 1 : anDivInvLang.Functions 0) Fin.elim0 = (1 : M) := by
  let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
  let _ : Language.ring.Structure M := OrderedRing.ringStructureOfOrderedRingStructure M
  exact (anDivInv_compatibleRing M).funMap_one Fin.elim0

lemma anDivInv_funMap_neg_one :
    funMap (L := anDivInvLang)
      (RealExpansionFunc.constSym (-1) : anDivInvLang.Functions 0) Fin.elim0 = (-1 : M) := by
  let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
  let _ : Language.ring.Structure M := OrderedRing.ringStructureOfOrderedRingStructure M
  have h1 : funMap (L := anDivInvLang) (RealExpansionFunc.mulSym : anDivInvLang.Functions 2)
      ![funMap (L := anDivInvLang)
          (RealExpansionFunc.constSym (-1) : anDivInvLang.Functions 0) Fin.elim0, (1 : M)] =
      -(1 : M) :=
    (anDivInv_compatibleRing M).funMap_neg ![(1 : M)]
  rw [anDivInv_funMap_mul, mul_one] at h1
  exact h1

lemma anDivInv_relMap_le (x y : M) :
    RelMap (L := anDivInvLang) (leSymb : anDivInvLang.Relations 2) ![x, y] ↔ x ≤ y := by
  let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
  have _ : M ⊨ Theory.RCF := models_RCF_of_model_anDivInvTheory M
  have hord := OrderedRing.orderedStructure_of_model_orderedField M
  exact hord.relMap_leSymb ![x, y]

lemma anDivInv_realize_anAdd {γ : Type*} (t₁ t₂ : anDivInvLang.Term γ) (v : γ → M) :
    (anAdd t₁ t₂).realize v = t₁.realize v + t₂.realize v := by
  rw [← anDivInv_funMap_add M]
  change funMap (L := anDivInvLang) (RealExpansionFunc.addSym : anDivInvLang.Functions 2)
    (fun i ↦ (![t₁, t₂] i).realize v) = _
  congr 1; ext i; fin_cases i <;> rfl

lemma anDivInv_realize_anMul {γ : Type*} (t₁ t₂ : anDivInvLang.Term γ) (v : γ → M) :
    (anMul t₁ t₂).realize v = t₁.realize v * t₂.realize v := by
  rw [← anDivInv_funMap_mul M]
  change funMap (L := anDivInvLang) (RealExpansionFunc.mulSym : anDivInvLang.Functions 2)
    (fun i ↦ (![t₁, t₂] i).realize v) = _
  congr 1; ext i; fin_cases i <;> rfl

lemma anDivInv_realize_anConst_zero {γ : Type*} (v : γ → M) :
    (anConst 0).realize v = (0 : M) := by
  rw [← anDivInv_funMap_zero M]
  change funMap (L := anDivInvLang)
    (RealExpansionFunc.constSym 0 : anDivInvLang.Functions 0) _ = _
  congr 1; exact Subsingleton.elim _ _

lemma anDivInv_realize_anConst_one {γ : Type*} (v : γ → M) :
    (anConst 1).realize v = (1 : M) := by
  rw [← anDivInv_funMap_one M]
  change funMap (L := anDivInvLang)
    (RealExpansionFunc.constSym 1 : anDivInvLang.Functions 0) _ = _
  congr 1; exact Subsingleton.elim _ _

lemma anDivInv_realize_anConst_neg_one {γ : Type*} (v : γ → M) :
    (anConst (-1)).realize v = (-1 : M) := by
  rw [← anDivInv_funMap_neg_one M]
  change funMap (L := anDivInvLang)
    (RealExpansionFunc.constSym (-1) : anDivInvLang.Functions 0) _ = _
  congr 1; exact Subsingleton.elim _ _

lemma anDivInv_realize_anNeg {γ : Type*} (t : anDivInvLang.Term γ) (v : γ → M) :
    (anNeg t).realize v = -(t.realize v) := by
  rw [anNeg, anDivInv_realize_anMul, anDivInv_realize_anConst_neg_one, neg_one_mul]

lemma anDivInv_realize_anSub {γ : Type*} (t₁ t₂ : anDivInvLang.Term γ) (v : γ → M) :
    (anSub t₁ t₂).realize v = t₁.realize v - t₂.realize v := by
  rw [anSub, anDivInv_realize_anAdd, anDivInv_realize_anNeg, sub_eq_add_neg]

lemma anDivInv_realize_anPow {γ : Type*} (t : anDivInvLang.Term γ) (m : ℕ) (v : γ → M) :
    (anPow t m).realize v = (t.realize v) ^ m := by
  induction m with
  | zero => exact anDivInv_realize_anConst_one M v
  | succ m ih =>
    rw [anPow, anDivInv_realize_anMul, ih, pow_succ]

lemma anDivInv_realize_anLe {α : Type*} {n : ℕ} (t₁ t₂ : anDivInvLang.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (anLe t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) ≤ t₂.realize (Sum.elim v xs) := by
  rw [anLe, BoundedFormula.realize_rel₂, anDivInv_relMap_le M]

lemma anDivInv_realize_anLt {α : Type*} {n : ℕ} (t₁ t₂ : anDivInvLang.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (anLt t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) < t₂.realize (Sum.elim v xs) := by
  rw [anLt, BoundedFormula.realize_not, anDivInv_realize_anLe, not_le]

lemma anDivInv_realize_anInCube {α : Type*} {n k : ℕ}
    (ts : Fin k → anDivInvLang.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (anInCube ts).Realize v xs ↔
      ∀ i : Fin k, -1 ≤ (ts i).realize (Sum.elim v xs) ∧
        (ts i).realize (Sum.elim v xs) ≤ 1 := by
  simp only [anInCube, BoundedFormula.realize_listInf, List.mem_map, List.mem_finRange,
    true_and, forall_exists_index, forall_apply_eq_imp_iff, BoundedFormula.realize_inf,
    anDivInv_realize_anLe, anDivInv_realize_anConst_neg_one, anDivInv_realize_anConst_one]

/-- Canonical order-preserving ring homomorphism $\mathbb{R} \hookrightarrow M$ given by
interpreting the constant symbols `RealExpansionFunc.constSym r`. -/
@[expose] noncomputable def anConstHom : ℝ →+*o M where
  toFun r :=
    funMap (L := anDivInvLang) (RealExpansionFunc.constSym r : anDivInvLang.Functions 0) Fin.elim0
  map_one' := anDivInv_funMap_one M
  map_zero' := anDivInv_funMap_zero M
  map_add' r s := by
    let φ : anDivInvLang.BoundedFormula Empty 0 :=
      (anConst (r + s)) =' (anAdd (anConst r) (anConst s))
    have hM := realize_of_realize_real_of_isQF (φ := φ)
      (BoundedFormula.IsAtomic.equal _ _).isQF
      (fun _ ↦ by
        simp only [φ, BoundedFormula.realize_bdEqual, realize_anConst_real, realize_anAdd_real])
      M Fin.elim0
    simp only [φ, BoundedFormula.realize_bdEqual, anDivInv_realize_anAdd] at hM
    convert hM using 1
    · congr 1; exact Subsingleton.elim _ _
    · congr 1 <;> (congr 1; exact Subsingleton.elim _ _)
  map_mul' r s := by
    let φ : anDivInvLang.BoundedFormula Empty 0 :=
      (anConst (r * s)) =' (anMul (anConst r) (anConst s))
    have hM := realize_of_realize_real_of_isQF (φ := φ)
      (BoundedFormula.IsAtomic.equal _ _).isQF
      (fun _ ↦ by
        simp only [φ, BoundedFormula.realize_bdEqual, realize_anConst_real, realize_anMul_real])
      M Fin.elim0
    simp only [φ, BoundedFormula.realize_bdEqual, anDivInv_realize_anMul] at hM
    convert hM using 1
    · congr 1; exact Subsingleton.elim _ _
    · congr 1 <;> (congr 1; exact Subsingleton.elim _ _)
  monotone' r s hrs := by
    let φ : anDivInvLang.BoundedFormula Empty 0 := anLe (anConst r) (anConst s)
    have hM := realize_of_realize_real_of_isQF (φ := φ) (isQF_anLe _ _)
      (fun _ ↦ by simpa only [φ, realize_anLe_real, realize_anConst_real] using hrs) M Fin.elim0
    simp only [φ, anDivInv_realize_anLe] at hM
    have h1 : (anConst r).realize (Sum.elim Empty.elim (Fin.elim0 : Fin 0 → M)) =
        funMap (L := anDivInvLang) (RealExpansionFunc.constSym r : anDivInvLang.Functions 0)
          Fin.elim0 := by
      change funMap (L := anDivInvLang) _ _ = _
      congr 1; exact Subsingleton.elim _ _
    have h2 : (anConst s).realize (Sum.elim Empty.elim (Fin.elim0 : Fin 0 → M)) =
        funMap (L := anDivInvLang) (RealExpansionFunc.constSym s : anDivInvLang.Functions 0)
          Fin.elim0 := by
      change funMap (L := anDivInvLang) _ _ = _
      congr 1; exact Subsingleton.elim _ _
    rw [h1, h2] at hM
    exact hM

lemma anDivInv_realize_anConst {γ : Type*} (r : ℝ) (v : γ → M) :
    (anConst r).realize v = anConstHom M r := by
  change funMap (L := anDivInvLang) (RealExpansionFunc.constSym r : anDivInvLang.Functions 0) _ =
    funMap (L := anDivInvLang) (RealExpansionFunc.constSym r : anDivInvLang.Functions 0) Fin.elim0
  congr 1; exact Subsingleton.elim _ _

lemma anDivInv_realize_anInv {γ : Type*} (t : anDivInvLang.Term γ) (v : γ → M) :
    (anInv t).realize v = (t.realize v)⁻¹ := by
  let x : M := t.realize v
  have hval : (anInv t).realize v = (anInv (Term.var (Sum.inr (0 : Fin 1)))).realize
      (Sum.elim Empty.elim ![x]) := by
    change funMap (L := anDivInvLang) _ (fun i ↦ (![t] i).realize v) =
      funMap (L := anDivInvLang) _ (fun i ↦ (![Term.var (Sum.inr 0)] i).realize _)
    congr 1; ext i; fin_cases i; rfl
  rw [hval]
  change (anInv (Term.var (Sum.inr (0 : Fin 1)))).realize (Sum.elim Empty.elim ![x]) = x⁻¹
  by_cases hx : x = 0
  · rw [hx, inv_zero]
    let φ : anDivInvLang.BoundedFormula Empty 1 :=
      (Term.var (Sum.inr 0) =' anConst 0) ⟹
        (anInv (Term.var (Sum.inr 0)) =' anConst 0)
    have hM := realize_of_realize_real_of_isQF (φ := φ)
      ((BoundedFormula.IsAtomic.equal _ _).isQF.imp (BoundedFormula.IsAtomic.equal _ _).isQF)
      (fun y ↦ by
        simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
          realize_anConst_real, realize_anInv_real, Term.realize_var, Sum.elim_inr]
        intro hy; rw [hy, inv_zero]) M ![0]
    simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
      anDivInv_realize_anConst_zero, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero] at hM
    exact hM trivial
  · let φ : anDivInvLang.BoundedFormula Empty 1 :=
      (∼(Term.var (Sum.inr 0) =' anConst 0)) ⟹
        (anMul (Term.var (Sum.inr 0)) (anInv (Term.var (Sum.inr 0))) =' anConst 1)
    have hM := realize_of_realize_real_of_isQF (φ := φ)
      ((BoundedFormula.IsAtomic.equal _ _).isQF.not.imp (BoundedFormula.IsAtomic.equal _ _).isQF)
      (fun y ↦ by
        simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_not,
          BoundedFormula.realize_bdEqual, realize_anConst_real, realize_anMul_real,
          realize_anInv_real, Term.realize_var, Sum.elim_inr]
        exact mul_inv_cancel₀) M ![x]
    simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, anDivInv_realize_anConst_zero, anDivInv_realize_anMul,
      anDivInv_realize_anConst_one, Term.realize_var, Sum.elim_inr, Matrix.cons_val_zero] at hM
    exact mul_left_cancel₀ hx ((hM hx).trans (mul_inv_cancel₀ hx).symm)

lemma anDivInv_realize_anDiv_of_le_of_ne_zero {γ : Type*} (t₁ t₂ : anDivInvLang.Term γ)
    (v : γ → M) (hsq : (t₁.realize v) ^ 2 ≤ (t₂.realize v) ^ 2) (h₂ : t₂.realize v ≠ 0) :
    (anDiv t₁ t₂).realize v = t₁.realize v / t₂.realize v := by
  let x : M := t₁.realize v
  let y : M := t₂.realize v
  have hval : (anDiv t₁ t₂).realize v =
      (anDiv (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).realize
        (Sum.elim Empty.elim ![x, y]) := by
    change funMap (L := anDivInvLang) _ (fun i ↦ (![t₁, t₂] i).realize v) =
      funMap (L := anDivInvLang) _
        (fun i ↦ (![Term.var (Sum.inr 0), Term.var (Sum.inr 1)] i).realize _)
    congr 1; ext i; fin_cases i <;> rfl
  rw [hval]
  let φ : anDivInvLang.BoundedFormula Empty 2 :=
    (anLe (anMul (Term.var (Sum.inr 0)) (Term.var (Sum.inr 0)))
          (anMul (Term.var (Sum.inr 1)) (Term.var (Sum.inr 1))) ⊓
      ∼(Term.var (Sum.inr 1) =' anConst 0)) ⟹
    (anMul (anDiv (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))) (Term.var (Sum.inr 1)) ='
      Term.var (Sum.inr 0))
  have hqf : φ.IsQF :=
    ((isQF_anLe _ _).inf (BoundedFormula.IsAtomic.equal _ _).isQF.not).imp
      (BoundedFormula.IsAtomic.equal _ _).isQF
  have hM := realize_of_realize_real_of_isQF (φ := φ) hqf (fun z ↦ by
    simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_anLe_real,
      realize_anMul_real, realize_anDiv_real, realize_anConst_real, Term.realize_var,
      Sum.elim_inr]
    rintro ⟨hzz, hz1⟩
    have habs : |z 0| ≤ |z 1| := by
      have hsq' : |z 0| ^ 2 ≤ |z 1| ^ 2 := by simpa [sq, sq_abs] using hzz
      nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]
    exact Real.restrictedDivFun_mul_eq habs hz1) M ![x, y]
  simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, anDivInv_realize_anLe,
    anDivInv_realize_anMul, anDivInv_realize_anConst_zero, Term.realize_var, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hM
  have hmul : (anDiv (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).realize
      (Sum.elim Empty.elim ![x, y]) * y = x := hM ⟨by simpa [sq] using hsq, h₂⟩
  exact eq_div_of_mul_eq h₂ hmul

lemma anDivInv_realize_anDiv_in_cube {γ : Type*} (t₁ t₂ : anDivInvLang.Term γ) (v : γ → M) :
    -1 ≤ (anDiv t₁ t₂).realize v ∧ (anDiv t₁ t₂).realize v ≤ 1 := by
  let x : M := t₁.realize v
  let y : M := t₂.realize v
  have hval : (anDiv t₁ t₂).realize v =
      (anDiv (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))).realize
        (Sum.elim Empty.elim ![x, y]) := by
    change funMap (L := anDivInvLang) _ (fun i ↦ (![t₁, t₂] i).realize v) =
      funMap (L := anDivInvLang) _
        (fun i ↦ (![Term.var (Sum.inr 0), Term.var (Sum.inr 1)] i).realize _)
    congr 1; ext i; fin_cases i <;> rfl
  rw [hval]
  let d : anDivInvLang.Term (Empty ⊕ Fin 2) :=
    anDiv (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))
  let φ : anDivInvLang.BoundedFormula Empty 2 :=
    anLe (anConst (-1)) d ⊓ anLe d (anConst 1)
  have hM := realize_of_realize_real_of_isQF (φ := φ) ((isQF_anLe _ _).inf (isQF_anLe _ _))
    (fun z ↦ by
      simp only [φ, d, BoundedFormula.realize_inf, realize_anLe_real, realize_anConst_real,
        realize_anDiv_real, Term.realize_var, Sum.elim_inr]
      exact abs_le.mp (Real.abs_restrictedDivFun_le_one ![z 0, z 1])) M ![x, y]
  simpa only [φ, d, BoundedFormula.realize_inf, anDivInv_realize_anLe,
    anDivInv_realize_anConst_neg_one, anDivInv_realize_anConst_one] using hM

end ModelAlgebra

/-! ### 6. Multivariate Integer-Polynomial Terms and RCF DNF Elimination Bridge -/

section MvPolyBridge

/-- Evaluate any `MvPolynomial (Fin k) ℤ` on a tuple of functions analytic on a set `s` to obtain
an analytic function on `s`. -/
lemma analyticOnNhd_aeval_mvPolynomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {s : Set E} {w : Fin k → E → ℝ}
    (hw : ∀ i, AnalyticOnNhd ℝ (w i) s) (p : MvPolynomial (Fin k) ℤ) :
    AnalyticOnNhd ℝ (fun x ↦ MvPolynomial.aeval (fun i ↦ w i x) p) s := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    intro x _
    exact (analyticAt_const (𝕜 := ℝ) (v := (z : ℝ))).congr
      (Filter.EventuallyEq.of_eq (funext fun _ ↦ by simp))
  | add p q ihp ihq =>
    intro x hx
    exact ((ihp x hx).add (ihq x hx)).congr
      (Filter.EventuallyEq.of_eq (funext fun _ ↦ (map_add _ p q).symm))
  | mul_X p i ihp =>
    intro x hx
    exact ((ihp x hx).mul (hw i x hx)).congr
      (Filter.EventuallyEq.of_eq (funext fun _ ↦ by simp))

/-- Convert a `(Language.ring.sum Language.order)`-term over `Fin k ⊕ Fin 0` into a multivariate
integer polynomial in `MvPolynomial (Fin k) ℤ`. -/
@[expose] noncomputable def orderRingTermToMvPoly {k : ℕ} :
    (Language.ring.sum Language.order).Term (Fin k ⊕ Fin 0) → MvPolynomial (Fin k) ℤ
  | .var (Sum.inl i) => MvPolynomial.X i
  | .var (Sum.inr j) => Fin.elim0 j
  | .func (Sum.inl f) ts =>
      match f with
      | .add => orderRingTermToMvPoly (ts 0) + orderRingTermToMvPoly (ts 1)
      | .mul => orderRingTermToMvPoly (ts 0) * orderRingTermToMvPoly (ts 1)
      | .neg => -(orderRingTermToMvPoly (ts 0))
      | .zero => 0
      | .one => 1
  | .func (Sum.inr f) _ => Empty.elim f

/-- Canonical `anDivInvLang`-term evaluating a multivariate integer polynomial on `ts`. -/
@[expose] noncomputable def mvPolyAnTerm {k : ℕ} {γ : Type*} (p : MvPolynomial (Fin k) ℤ)
    (ts : Fin k → anDivInvLang.Term γ) : anDivInvLang.Term γ :=
  p.support.toList.foldr (fun d acc ↦
    anAdd (anMul (anConst (p.coeff d : ℝ))
      ((List.finRange k).foldr (fun i a ↦ anMul (anPow (ts i) (d i)) a) (anConst 1))) acc)
    (anConst 0)

lemma realize_mvPolyAnTerm_real {k : ℕ} {γ : Type*} (p : MvPolynomial (Fin k) ℤ)
    (ts : Fin k → anDivInvLang.Term γ) (v : γ → ℝ) :
    (mvPolyAnTerm p ts).realize v =
      MvPolynomial.aeval (R := ℤ) (S₁ := ℝ) (fun i ↦ (ts i).realize v) p := by
  have hprod : ∀ (d : Fin k →₀ ℕ) (l : List (Fin k)),
      (l.foldr (fun i a ↦ anMul (anPow (ts i) (d i)) a) (anConst 1)).realize v =
        (l.map fun i ↦ ((ts i).realize v) ^ (d i)).prod := by
    intro d l
    induction l with
    | nil => simp
    | cons i ls ih => simp [ih]
  have hsum : ∀ (l : List (Fin k →₀ ℕ)),
      (l.foldr (fun d acc ↦
        anAdd (anMul (anConst (p.coeff d : ℝ))
          ((List.finRange k).foldr (fun i a ↦ anMul (anPow (ts i) (d i)) a) (anConst 1))) acc)
        (anConst 0)).realize v =
      (l.map fun d ↦ (p.coeff d : ℝ) * ∏ i : Fin k, ((ts i).realize v) ^ (d i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons d ls ih =>
      simp only [List.foldr_cons, realize_anAdd_real, realize_anMul_real, realize_anConst_real,
        hprod, ← Fin.prod_univ_def, ih, List.map_cons, List.sum_cons]
  rw [mvPolyAnTerm, hsum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [eq_intCast]

attribute [local instance] anDivInvField anDivInvLinearOrder

lemma realize_mvPolyAnTerm_model {k : ℕ} {γ : Type*} (p : MvPolynomial (Fin k) ℤ)
    (ts : Fin k → anDivInvLang.Term γ)
    (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (v : γ → M) :
    (mvPolyAnTerm p ts).realize v = MvPolynomial.aeval (fun i ↦ (ts i).realize v) p := by
  have hprod : ∀ (d : Fin k →₀ ℕ) (l : List (Fin k)),
      (l.foldr (fun i a ↦ anMul (anPow (ts i) (d i)) a) (anConst 1)).realize v =
        (l.map fun i ↦ ((ts i).realize v) ^ (d i)).prod := by
    intro d l
    induction l with
    | nil => exact anDivInv_realize_anConst_one M v
    | cons i ls ih =>
      simp only [List.foldr_cons, anDivInv_realize_anMul, anDivInv_realize_anPow, ih,
        List.map_cons, List.prod_cons]
  have hsum : ∀ (l : List (Fin k →₀ ℕ)),
      (l.foldr (fun d acc ↦
        anAdd (anMul (anConst (p.coeff d : ℝ))
          ((List.finRange k).foldr (fun i a ↦ anMul (anPow (ts i) (d i)) a) (anConst 1))) acc)
        (anConst 0)).realize v =
      (l.map fun d ↦ (p.coeff d : M) * ∏ i : Fin k, ((ts i).realize v) ^ (d i)).sum := by
    intro l
    induction l with
    | nil => exact anDivInv_realize_anConst_zero M v
    | cons d ls ih =>
      simp only [List.foldr_cons, anDivInv_realize_anAdd, anDivInv_realize_anMul,
        anDivInv_realize_anConst, map_intCast, hprod, ← Fin.prod_univ_def, ih,
        List.map_cons, List.sum_cons]
  rw [mvPolyAnTerm, hsum, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [eq_intCast]

private lemma eval_orderRingTermToMvPoly {k : ℕ} (M : Type*) [anDivInvLang.Structure M]
    [M ⊨ anDivInvTheory] (t : (Language.ring.sum Language.order).Term (Fin k ⊕ Fin 0))
    (w : Fin k → M) :
    @Term.realize _ M (orderRingStructureOfAnDivInv M) _ (Sum.elim w Fin.elim0) t =
      MvPolynomial.aeval w (orderRingTermToMvPoly t) := by
  induction t with
  | var a =>
    rcases a with i | j
    · simp [orderRingTermToMvPoly]
    · exact Fin.elim0 j
  | func f ts ih =>
    rcases f with f | f
    · cases f with
      | add =>
        change funMap (L := anDivInvLang) (RealExpansionFunc.addSym : anDivInvLang.Functions 2)
          (fun i ↦ @Term.realize _ M (orderRingStructureOfAnDivInv M) _
            (Sum.elim w Fin.elim0) (ts i)) =
          MvPolynomial.aeval w (orderRingTermToMvPoly (ts 0) + orderRingTermToMvPoly (ts 1))
        rw [map_add, ← ih 0, ← ih 1, ← anDivInv_funMap_add M]
        congr 1; ext i; fin_cases i <;> rfl
      | mul =>
        change funMap (L := anDivInvLang) (RealExpansionFunc.mulSym : anDivInvLang.Functions 2)
          (fun i ↦ @Term.realize _ M (orderRingStructureOfAnDivInv M) _
            (Sum.elim w Fin.elim0) (ts i)) =
          MvPolynomial.aeval w (orderRingTermToMvPoly (ts 0) * orderRingTermToMvPoly (ts 1))
        rw [map_mul, ← ih 0, ← ih 1, ← anDivInv_funMap_mul M]
        congr 1; ext i; fin_cases i <;> rfl
      | neg =>
        change funMap (L := anDivInvLang) (RealExpansionFunc.mulSym : anDivInvLang.Functions 2)
          ![funMap (L := anDivInvLang)
              (RealExpansionFunc.constSym (-1) : anDivInvLang.Functions 0) Fin.elim0,
            @Term.realize _ M (orderRingStructureOfAnDivInv M) _
              (Sum.elim w Fin.elim0) (ts 0)] =
          MvPolynomial.aeval w (-(orderRingTermToMvPoly (ts 0)))
        rw [anDivInv_funMap_mul, anDivInv_funMap_neg_one, neg_one_mul, map_neg, ← ih 0]
      | zero =>
        change funMap (L := anDivInvLang)
          (RealExpansionFunc.constSym 0 : anDivInvLang.Functions 0) Fin.elim0 =
          MvPolynomial.aeval w (0 : MvPolynomial (Fin k) ℤ)
        rw [map_zero]
        exact anDivInv_funMap_zero M
      | one =>
        change funMap (L := anDivInvLang)
          (RealExpansionFunc.constSym 1 : anDivInvLang.Functions 0) Fin.elim0 =
          MvPolynomial.aeval w (1 : MvPolynomial (Fin k) ℤ)
        rw [map_one]
        exact anDivInv_funMap_one M
    · exact Empty.elim f

private def mvPolyClauseProd {k : ℕ}
    (cs₁ cs₂ : List (List (MvPolynomial (Fin k) ℤ) × List (MvPolynomial (Fin k) ℤ))) :
    List (List (MvPolynomial (Fin k) ℤ) × List (MvPolynomial (Fin k) ℤ)) :=
  cs₁.flatMap fun c₁ ↦ cs₂.map fun c₂ ↦ (c₁.1 ++ c₂.1, c₁.2 ++ c₂.2)

private lemma exists_mvPoly_dnf_of_literal {k : ℕ}
    {δ : (Language.ring.sum Language.order).Formula (Fin k)} (hδ : δ.IsLiteral) :
    ∃ clauses : List (List (MvPolynomial (Fin k) ℤ) × List (MvPolynomial (Fin k) ℤ)),
      ∀ (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (w : Fin k → M),
        @Formula.Realize _ M (orderRingStructureOfAnDivInv M) _ δ w ↔
          ∃ c ∈ clauses,
            (∀ p ∈ c.1, MvPolynomial.aeval w p = 0) ∧
            (∀ q ∈ c.2, 0 < MvPolynomial.aeval w q) := by
  rcases hδ with hA | ⟨φ, hA, rfl⟩
  · cases hA with
    | equal t₁ t₂ =>
      refine ⟨[([orderRingTermToMvPoly t₁ - orderRingTermToMvPoly t₂], [])], fun M _ _ w ↦ ?_⟩
      have h1 := eval_orderRingTermToMvPoly M t₁ w
      have h2 := eval_orderRingTermToMvPoly M t₂ w
      change @Term.realize _ M (orderRingStructureOfAnDivInv M) _ (Sum.elim w default) t₁ =
          @Term.realize _ M (orderRingStructureOfAnDivInv M) _ (Sum.elim w default) t₂ ↔ _
      rw [Subsingleton.elim (default : Fin 0 → M) Fin.elim0, h1, h2]
      simp [sub_eq_zero]
    | rel R ts =>
      rcases R with r | r
      · exact Empty.elim r
      · cases r
        refine ⟨[([orderRingTermToMvPoly (ts 1) - orderRingTermToMvPoly (ts 0)], []),
            ([], [orderRingTermToMvPoly (ts 1) - orderRingTermToMvPoly (ts 0)])],
          fun M _ _ w ↦ ?_⟩
        have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
        have h0 := eval_orderRingTermToMvPoly M (ts 0) w
        have h1 := eval_orderRingTermToMvPoly M (ts 1) w
        have hrel : @Formula.Realize _ M (orderRingStructureOfAnDivInv M) _
            (Relations.boundedFormula (L := Language.ring.sum Language.order)
              (Sum.inr Language.orderRel.le) ts) w ↔
            MvPolynomial.aeval w (orderRingTermToMvPoly (ts 0)) ≤
              MvPolynomial.aeval w (orderRingTermToMvPoly (ts 1)) := by
          rw [← h0, ← h1, ← anDivInv_relMap_le M]
          change RelMap (L := anDivInvLang) (leSymb : anDivInvLang.Relations 2) _ ↔ _
          refine iff_of_eq (congrArg _ ?_)
          ext i; fin_cases i <;>
            simp [Subsingleton.elim (default : Fin 0 → M) Fin.elim0]
        rw [hrel]
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          forall_eq, IsEmpty.forall_iff, implies_true, and_true, true_and, map_sub, sub_eq_zero,
          sub_pos]
        exact ⟨fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id,
          fun h ↦ h.elim (fun heq ↦ le_of_eq heq.symm) le_of_lt⟩
  · cases hA with
    | equal t₁ t₂ =>
      refine ⟨[([], [orderRingTermToMvPoly t₁ - orderRingTermToMvPoly t₂]),
          ([], [orderRingTermToMvPoly t₂ - orderRingTermToMvPoly t₁])],
        fun M _ _ w ↦ ?_⟩
      have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
      have h1 := eval_orderRingTermToMvPoly M t₁ w
      have h2 := eval_orderRingTermToMvPoly M t₂ w
      change ¬ (@Term.realize _ M (orderRingStructureOfAnDivInv M) _ (Sum.elim w default) t₁ =
          @Term.realize _ M (orderRingStructureOfAnDivInv M) _ (Sum.elim w default) t₂) ↔ _
      rw [Subsingleton.elim (default : Fin 0 → M) Fin.elim0, h1, h2]
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        IsEmpty.forall_iff, implies_true, forall_eq, true_and, map_sub, sub_pos]
      exact ⟨fun hne ↦ (lt_or_gt_of_ne hne).symm,
        fun h ↦ h.elim ne_of_gt ne_of_lt⟩
    | rel R ts =>
      rcases R with r | r
      · exact Empty.elim r
      · cases r
        refine ⟨[([], [orderRingTermToMvPoly (ts 0) - orderRingTermToMvPoly (ts 1)])],
          fun M _ _ w ↦ ?_⟩
        have _ : IsStrictOrderedRing M := anDivInvIsStrictOrderedRing M
        have h0 := eval_orderRingTermToMvPoly M (ts 0) w
        have h1 := eval_orderRingTermToMvPoly M (ts 1) w
        let φ₀ : (Language.ring.sum Language.order).Formula (Fin k) :=
          Relations.boundedFormula (L := Language.ring.sum Language.order)
            (Sum.inr Language.orderRel.le) ts
        have hrel : @Formula.Realize _ M (orderRingStructureOfAnDivInv M) _ (∼φ₀) w ↔
            ¬ (MvPolynomial.aeval w (orderRingTermToMvPoly (ts 0)) ≤
                MvPolynomial.aeval w (orderRingTermToMvPoly (ts 1))) := by
          let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
          rw [Formula.Realize, BoundedFormula.realize_not, ← h0, ← h1, ← anDivInv_relMap_le M]
          refine not_congr ?_
          change RelMap (L := anDivInvLang) (leSymb : anDivInvLang.Relations 2) _ ↔ _
          refine iff_of_eq (congrArg _ ?_)
          ext i; fin_cases i <;>
            simp [Subsingleton.elim (default : Fin 0 → M) Fin.elim0]
        rw [hrel, not_le]
        simp [sub_pos]

private lemma exists_mvPoly_dnf_of_clause {k : ℕ}
    {c : List ((Language.ring.sum Language.order).Formula (Fin k))}
    (hc : ∀ δ ∈ c, δ.IsLiteral) :
    ∃ clauses : List (List (MvPolynomial (Fin k) ℤ) × List (MvPolynomial (Fin k) ℤ)),
      ∀ (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (w : Fin k → M),
        (∀ δ ∈ c, @Formula.Realize _ M (orderRingStructureOfAnDivInv M) _ δ w) ↔
          ∃ cl ∈ clauses,
            (∀ p ∈ cl.1, MvPolynomial.aeval w p = 0) ∧
            (∀ q ∈ cl.2, 0 < MvPolynomial.aeval w q) := by
  induction c with
  | nil =>
    exact ⟨[([], [])], fun M _ _ w ↦ by simp⟩
  | cons δ cs ih =>
    obtain ⟨cs₁, hcs₁⟩ := exists_mvPoly_dnf_of_literal (hc δ List.mem_cons_self)
    obtain ⟨cs₂, hcs₂⟩ := ih (fun θ hθ ↦ hc θ (List.mem_cons_of_mem δ hθ))
    refine ⟨mvPolyClauseProd cs₁ cs₂, fun M _ _ w ↦ ?_⟩
    rw [List.forall_mem_cons, hcs₁ M w, hcs₂ M w]
    simp only [mvPolyClauseProd, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨⟨c₁, hc₁, h1eq, h1pos⟩, ⟨c₂, hc₂, h2eq, h2pos⟩⟩
      refine ⟨(c₁.1 ++ c₂.1, c₁.2 ++ c₂.2), ⟨c₁, hc₁, c₂, hc₂, rfl⟩, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact h1eq p hp
        · exact h2eq p hp
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact h1pos q hq
        · exact h2pos q hq
    · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, heq, hpos⟩
      exact ⟨⟨c₁, hc₁, fun p hp ↦ heq p (List.mem_append_left _ hp),
          fun q hq ↦ hpos q (List.mem_append_left _ hq)⟩,
        ⟨c₂, hc₂, fun p hp ↦ heq p (List.mem_append_right _ hp),
          fun q hq ↦ hpos q (List.mem_append_right _ hq)⟩⟩

private lemma exists_mvPoly_dnf_of_clauses {k : ℕ}
    {lits : List (List ((Language.ring.sum Language.order).Formula (Fin k)))}
    (hlits : ∀ c ∈ lits, ∀ δ ∈ c, δ.IsLiteral) :
    ∃ clauses : List (List (MvPolynomial (Fin k) ℤ) × List (MvPolynomial (Fin k) ℤ)),
      ∀ (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (w : Fin k → M),
        (∃ c ∈ lits, ∀ δ ∈ c, @Formula.Realize _ M (orderRingStructureOfAnDivInv M) _ δ w) ↔
          ∃ cl ∈ clauses,
            (∀ p ∈ cl.1, MvPolynomial.aeval w p = 0) ∧
            (∀ q ∈ cl.2, 0 < MvPolynomial.aeval w q) := by
  induction lits with
  | nil => exact ⟨[], fun M _ _ w ↦ by simp⟩
  | cons c cs ih =>
    obtain ⟨cls₁, hcls₁⟩ := exists_mvPoly_dnf_of_clause (hlits c List.mem_cons_self)
    obtain ⟨cls₂, hcls₂⟩ := ih (fun c' hc' ↦ hlits c' (List.mem_cons_of_mem c hc'))
    refine ⟨cls₁ ++ cls₂, fun M _ _ w ↦ ?_⟩
    simp only [List.mem_cons, List.mem_append, or_and_right, exists_or, exists_eq_left]
    exact (hcls₁ M w).or (hcls₂ M w)

/-- **RCF Elimination Bridge**: every `(Language.ring.sum Language.order)`-formula `Φ` in `k` free
variables reduces uniformly across all models of `anDivInvTheory` to a finite disjunction of
conjunctions of multivariate $\mathbb{Z}$-polynomial equalities and strict positivity conditions.
-/
theorem exists_mvPoly_dnf_of_orderRing_formula {k : ℕ}
    (Φ : (Language.ring.sum Language.order).Formula (Fin k)) :
    ∃ clauses : List (List (MvPolynomial (Fin k) ℤ) × List (MvPolynomial (Fin k) ℤ)),
      ∀ (M : Type*) [anDivInvLang.Structure M] [M ⊨ anDivInvTheory] (w : Fin k → M),
        Formula.Realize (translateOrderRingFormula Φ) w ↔
          ∃ c ∈ clauses,
            (∀ p ∈ c.1, MvPolynomial.aeval w p = 0) ∧
            (∀ q ∈ c.2, 0 < MvPolynomial.aeval w q) := by
  obtain ⟨χ, hχ_qf, hχ_iff⟩ := Theory.hasQuantifierElimination_RCF (Fin k) 0 Φ
  obtain ⟨lits, hlits, hDNF⟩ := hχ_qf.exists_literal_dnf (T := Theory.RCF)
  obtain ⟨clauses, hclauses⟩ := exists_mvPoly_dnf_of_clauses hlits
  refine ⟨clauses, fun M _ _ w ↦ ?_⟩
  let _ : (Language.ring.sum Language.order).Structure M := orderRingStructureOfAnDivInv M
  have _ : M ⊨ Theory.RCF := models_RCF_of_model_anDivInvTheory M
  have _ : Nonempty M := nonempty_of_model_anDivInvTheory M
  have h1 : Formula.Realize (translateOrderRingFormula Φ) w ↔ Formula.Realize Φ w :=
    realize_translateOrderRingFormula Φ w default
  have h2 : Formula.Realize Φ w ↔ Formula.Realize χ w :=
    BoundedFormula.realize_iff.mp (hχ_iff.realize_formula M (v := w))
  have h3 : Formula.Realize χ w ↔
      Formula.Realize (BoundedFormula.listSup (lits.map BoundedFormula.listInf)) w :=
    BoundedFormula.realize_iff.mp (hDNF.realize_formula M (v := w))
  have h4 : Formula.Realize (BoundedFormula.listSup (lits.map BoundedFormula.listInf)) w ↔
      ∃ c ∈ lits, ∀ δ ∈ c, Formula.Realize δ w := by
    simp [Formula.Realize]
  exact h1.trans (h2.trans (h3.trans (h4.trans (hclauses M w))))

end MvPolyBridge

/-! ### 7. Helper Constructors for `(Language.ring.sum Language.order)` Terms & Formulas -/

/-- Zero term in `Language.ring.sum Language.order`. -/
@[expose] def orZero {γ : Type*} : (Language.ring.sum Language.order).Term γ :=
  Term.func (Sum.inl FirstOrder.Ring.zeroFunc) Fin.elim0

/-- One term in `Language.ring.sum Language.order`. -/
@[expose] def orOne {γ : Type*} : (Language.ring.sum Language.order).Term γ :=
  Term.func (Sum.inl FirstOrder.Ring.oneFunc) Fin.elim0

/-- Addition term in `Language.ring.sum Language.order`. -/
@[expose] def orAdd {γ : Type*} (t₁ t₂ : (Language.ring.sum Language.order).Term γ) :
    (Language.ring.sum Language.order).Term γ :=
  Term.func (Sum.inl FirstOrder.Ring.addFunc) ![t₁, t₂]

/-- Multiplication term in `Language.ring.sum Language.order`. -/
@[expose] def orMul {γ : Type*} (t₁ t₂ : (Language.ring.sum Language.order).Term γ) :
    (Language.ring.sum Language.order).Term γ :=
  Term.func (Sum.inl FirstOrder.Ring.mulFunc) ![t₁, t₂]

/-- Negation term in `Language.ring.sum Language.order`. -/
@[expose] def orNeg {γ : Type*} (t : (Language.ring.sum Language.order).Term γ) :
    (Language.ring.sum Language.order).Term γ :=
  Term.func (Sum.inl FirstOrder.Ring.negFunc) ![t]

/-- Natural-number power term in `Language.ring.sum Language.order`. -/
@[expose] def orPow {γ : Type*} (t : (Language.ring.sum Language.order).Term γ) :
    ℕ → (Language.ring.sum Language.order).Term γ
  | 0 => orOne
  | n + 1 => orMul (orPow t n) t

/-- Inequality formula $t_1 \le t_2$ in `Language.ring.sum Language.order`. -/
@[expose] def orLe {α : Type*} {n : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (α ⊕ Fin n)) :
    (Language.ring.sum Language.order).BoundedFormula α n :=
  Relations.boundedFormula₂ (L := Language.ring.sum Language.order)
    (Sum.inr Language.orderRel.le) t₁ t₂

/-- Strict inequality formula $t_1 < t_2$ in `Language.ring.sum Language.order`. -/
@[expose] def orLt {α : Type*} {n : ℕ}
    (t₁ t₂ : (Language.ring.sum Language.order).Term (α ⊕ Fin n)) :
    (Language.ring.sum Language.order).BoundedFormula α n :=
  ∼(orLe t₂ t₁)

/-- Monic polynomial term $t^d + \sum_{i < d} c_i t^i$ in `Language.ring.sum Language.order`. -/
@[expose] def orMonicPoly {γ : Type*} {d : ℕ}
    (cs : Fin d → (Language.ring.sum Language.order).Term γ)
    (t : (Language.ring.sum Language.order).Term γ) :
    (Language.ring.sum Language.order).Term γ :=
  (List.finRange d).foldr (fun i acc ↦ orAdd (orMul (cs i) (orPow t i)) acc) (orPow t d)

section OrderRingHelpers

attribute [local instance] anDivInvField anDivInvLinearOrder

lemma realize_translate_orZero {M : Type*} [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {γ : Type*} (v : γ → M) :
    (translateOrderRingTerm (orZero : (Language.ring.sum Language.order).Term γ)).realize v = 0 :=
  anDivInv_realize_anConst_zero M v

lemma realize_translate_orOne {M : Type*} [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {γ : Type*} (v : γ → M) :
    (translateOrderRingTerm (orOne : (Language.ring.sum Language.order).Term γ)).realize v = 1 :=
  anDivInv_realize_anConst_one M v

lemma realize_translate_orAdd {M : Type*} [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {γ : Type*} (t₁ t₂ : (Language.ring.sum Language.order).Term γ) (v : γ → M) :
    (translateOrderRingTerm (orAdd t₁ t₂)).realize v =
      (translateOrderRingTerm t₁).realize v + (translateOrderRingTerm t₂).realize v := by
  simpa [orAdd, translateOrderRingTerm] using
    anDivInv_realize_anAdd M (translateOrderRingTerm t₁) (translateOrderRingTerm t₂) v

lemma realize_translate_orMul {M : Type*} [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {γ : Type*} (t₁ t₂ : (Language.ring.sum Language.order).Term γ) (v : γ → M) :
    (translateOrderRingTerm (orMul t₁ t₂)).realize v =
      (translateOrderRingTerm t₁).realize v * (translateOrderRingTerm t₂).realize v := by
  simpa [orMul, translateOrderRingTerm] using
    anDivInv_realize_anMul M (translateOrderRingTerm t₁) (translateOrderRingTerm t₂) v

lemma realize_translate_orNeg {M : Type*} [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {γ : Type*} (t : (Language.ring.sum Language.order).Term γ) (v : γ → M) :
    (translateOrderRingTerm (orNeg t)).realize v = -((translateOrderRingTerm t).realize v) := by
  simpa [orNeg, translateOrderRingTerm] using
    anDivInv_realize_anNeg M (translateOrderRingTerm t) v

lemma realize_translate_orPow {M : Type*} [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {γ : Type*} (t : (Language.ring.sum Language.order).Term γ) (m : ℕ) (v : γ → M) :
    (translateOrderRingTerm (orPow t m)).realize v =
      ((translateOrderRingTerm t).realize v) ^ m := by
  induction m with
  | zero => exact realize_translate_orOne v
  | succ m ih =>
    rw [orPow, realize_translate_orMul, ih, pow_succ]

lemma realize_translate_orLe {M : Type*} [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {α : Type*} {n : ℕ} (t₁ t₂ : (Language.ring.sum Language.order).Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (translateOrderRingFormula (orLe t₁ t₂)).Realize v xs ↔
      (translateOrderRingTerm t₁).realize (Sum.elim v xs) ≤
        (translateOrderRingTerm t₂).realize (Sum.elim v xs) :=
  anDivInv_realize_anLe M (translateOrderRingTerm t₁) (translateOrderRingTerm t₂) v xs

lemma realize_translate_orLt {M : Type*} [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {α : Type*} {n : ℕ} (t₁ t₂ : (Language.ring.sum Language.order).Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (translateOrderRingFormula (orLt t₁ t₂)).Realize v xs ↔
      (translateOrderRingTerm t₁).realize (Sum.elim v xs) <
        (translateOrderRingTerm t₂).realize (Sum.elim v xs) :=
  anDivInv_realize_anLt M (translateOrderRingTerm t₁) (translateOrderRingTerm t₂) v xs

lemma realize_translate_orMonicPoly {M : Type*} [anDivInvLang.Structure M] [M ⊨ anDivInvTheory]
    {γ : Type*} {d : ℕ} (cs : Fin d → (Language.ring.sum Language.order).Term γ)
    (t : (Language.ring.sum Language.order).Term γ) (v : γ → M) :
    (translateOrderRingTerm (orMonicPoly cs t)).realize v =
      ((translateOrderRingTerm t).realize v) ^ d +
        ∑ i : Fin d, (translateOrderRingTerm (cs i)).realize v *
          ((translateOrderRingTerm t).realize v) ^ (i : ℕ) := by
  have hfold : ∀ (l : List (Fin d)) (acc : (Language.ring.sum Language.order).Term γ),
      (translateOrderRingTerm (l.foldr (fun i a ↦ orAdd (orMul (cs i) (orPow t i)) a) acc)).realize
        v =
      (l.map fun i ↦ (translateOrderRingTerm (cs i)).realize v *
          ((translateOrderRingTerm t).realize v) ^ (i : ℕ)).sum +
        (translateOrderRingTerm acc).realize v := by
    intro l acc
    induction l with
    | nil => simp
    | cons i ls ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, realize_translate_orAdd,
        realize_translate_orMul, realize_translate_orPow, ih, add_assoc]
  rw [orMonicPoly, hfold, realize_translate_orPow, add_comm]
  simp [Fin.sum_univ_def]

end OrderRingHelpers

end FirstOrder.Language
