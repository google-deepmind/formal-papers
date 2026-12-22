module

public import PaperLib.Analysis.AnalyticOMinimality.ExpansionBridge.Pfaffian
public import PaperLib.Analysis.AnalyticOMinimality.SpeisseggerProof

import PaperLib.Analysis.AnalyticOMinimality.CellDecomposition
import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Khovanskii Pfaffian Chains, Pfaffian Functions, and Rolle-Leaf Definability

This module develops Khovanskii's theory of triangular Pfaffian chains and Pfaffian functions of
bounded format `(q, D, d)` on open subsets `U ⊆ Fin n → ℝ`, and connects them to geometric
Pfaffian-closed o-minimal structures on `ℝ`:

1. **Khovanskii Pfaffian chains and functions of format `(q, D, d)`** (`Real.IsPfaffianChain`,
   `Real.IsPfaffianFunOfFormat`, `Real.IsPfaffianFun`, `Real.IsPfaffianMapOfFormat`): real-analytic
   regularity, arbitrary-order `C^m` smoothness, monotonicity under open restriction and degree
   increase, and format `(0, 0, deg P)` embedding of multivariate polynomials.
2. **Finite open connected partitioning and Rolle-leaf definability**
   (`Real.OMinimalStructure.exists_finite_open_connected_partition`,
   `Real.OMinimalStructure.IsPfaffianClosed.isDefinableFun_of_isPfaffianChain`,
   `Real.OMinimalStructure.IsPfaffianClosed.isDefinableFun_of_isPfaffianFunOfFormat`,
   `Real.OMinimalStructure.IsPfaffianClosed.isDefinableFun_of_isPfaffianFun`,
   `Real.isDefinableFun_pfaffianClosureMin_of_isPfaffianFun`): every open definable set partitions
   into finitely many pairwise disjoint open connected definable components, and on each connected
   component the graph of every stage of a Pfaffian chain is a Rolle leaf of a nonsingular
   definable `C¹` 1-form via an integrating-factor ODE identity, hence definable in every
   Pfaffian-closed o-minimal structure (and in particular in Speissegger's minimal Pfaffian closure
   `Real.pfaffianClosureMin D`).
3. **Elementary witnesses and global sine non-Pfaffianity**
   (`Real.isPfaffianFunOfFormat_exp_const_mul`, `Real.not_isPfaffianFun_univ_sin`,
   `Real.exists_nontrivial_pfaffianFun_separation`): `x ↦ exp(β x₀)` has format `(1, 1, 1)` on
   `ℝ`, `x ↦ sin(x₀)` is not globally Pfaffian on `ℝ`, and Pfaffian functions strictly separate
   semialgebraic functions from global real-analytic functions.

## Main declarations

* `Real.IsPfaffianChain`, `Real.IsPfaffianFunOfFormat`, `Real.IsPfaffianFun`,
  `Real.IsPfaffianMapOfFormat`: Khovanskii Pfaffian chains, functions, and maps of bounded format.
* `Real.OMinimalStructure.exists_finite_open_connected_partition`: finite open connected definable
  component decomposition of open definable sets in `Fin n → ℝ`.
* `Real.OMinimalStructure.IsPfaffianClosed.isDefinableFun_of_isPfaffianChain`,
  `Real.OMinimalStructure.IsPfaffianClosed.isDefinableFun_of_isPfaffianFunOfFormat`,
  `Real.OMinimalStructure.IsPfaffianClosed.isDefinableFun_of_isPfaffianFun`: definability of
  Pfaffian chains and functions in Pfaffian-closed o-minimal structures.
* `Real.isPfaffianClosureOf_pfaffianClosureMin`, `Real.le_pfaffianClosureMin`,
  `Real.isPfaffianClosed_pfaffianClosureMin`,
  `Real.isDefinableFun_pfaffianClosureMin_of_isPfaffianFun`: definability in Speissegger's minimal
  Pfaffian closure `Real.pfaffianClosureMin D`.
* `Real.isPfaffianFunOfFormat_exp_const_mul`, `Real.not_isPfaffianFun_univ_sin`,
  `Real.exists_nontrivial_pfaffianFun_separation`: exponential witness, global sine obstruction,
  and strict semialgebraic–Pfaffian–analytic hierarchy on `ℝ`.

## Formalization Notes

None.

## References

* Anastasis Kratsios, Gregory Cousins, Haitz Sáez de Ocáriz Borde, Bum Jun Kim, Simone
  Brugiapaglia, *Every Feedforward Neural Network Definable in an o-Minimal Structure Has Finite
  Sample Complexity*, arXiv:2605.07097 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Set Topology

namespace Real

/-! ### 1. Khovanskii Pfaffian Chains and Pfaffian Functions of Format `(q, D, d)` -/

/-- A tuple `f : Fin q → (Fin n → ℝ) → ℝ` is a *Pfaffian chain* of order `q` and chain degree `D`
on `U ⊆ Fin n → ℝ` (in the sense of Khovanskii) if `U` is open, each `f i` is real-analytic on a
neighborhood of every point of `U`, and every partial derivative `∂(f i)/∂x_j` on `U` is a
polynomial of total degree at most `D` in `x_0, …, x_{n-1}` and `f_0(x), …, f_i(x)`. -/
def IsPfaffianChain {n q : ℕ} (D : ℕ) (U : Set (Fin n → ℝ))
    (f : Fin q → (Fin n → ℝ) → ℝ) : Prop :=
  IsOpen U ∧ (∀ i : Fin q, AnalyticOnNhd ℝ (f i) U) ∧
    ∀ (i : Fin q) (j : Fin n), ∃ P : MvPolynomial (Fin n ⊕ Fin (i.val + 1)) ℝ,
      P.totalDegree ≤ D ∧ ∀ x ∈ U, HasDerivAt (fun t : ℝ ↦ f i (Function.update x j t))
        (MvPolynomial.eval (Sum.elim x (fun k : Fin (i.val + 1) ↦
          f ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt i.isLt)⟩ x)) P) (x j)

/-- Unfolding characterization of `Real.IsPfaffianChain`. -/
@[simp, grind =]
theorem isPfaffianChain_iff {n q D : ℕ} {U : Set (Fin n → ℝ)}
    {f : Fin q → (Fin n → ℝ) → ℝ} :
    IsPfaffianChain D U f ↔
      IsOpen U ∧ (∀ i : Fin q, AnalyticOnNhd ℝ (f i) U) ∧
        ∀ (i : Fin q) (j : Fin n), ∃ P : MvPolynomial (Fin n ⊕ Fin (i.val + 1)) ℝ,
          P.totalDegree ≤ D ∧ ∀ x ∈ U, HasDerivAt (fun t : ℝ ↦ f i (Function.update x j t))
            (MvPolynomial.eval (Sum.elim x (fun k : Fin (i.val + 1) ↦
              f ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt i.isLt)⟩ x)) P) (x j) :=
  Iff.rfl

/-- Defining formula of `Real.IsPfaffianChain`. -/
theorem isPfaffianChain_def {n q : ℕ} (D : ℕ) (U : Set (Fin n → ℝ))
    (f : Fin q → (Fin n → ℝ) → ℝ) :
    IsPfaffianChain D U f =
      (IsOpen U ∧ (∀ i : Fin q, AnalyticOnNhd ℝ (f i) U) ∧
        ∀ (i : Fin q) (j : Fin n), ∃ P : MvPolynomial (Fin n ⊕ Fin (i.val + 1)) ℝ,
          P.totalDegree ≤ D ∧ ∀ x ∈ U, HasDerivAt (fun t : ℝ ↦ f i (Function.update x j t))
            (MvPolynomial.eval (Sum.elim x (fun k : Fin (i.val + 1) ↦
              f ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt i.isLt)⟩ x)) P) (x j)) :=
  propext isPfaffianChain_iff

/-- The domain of a Pfaffian chain is open. -/
theorem IsPfaffianChain.isOpen {n q D : ℕ} {U : Set (Fin n → ℝ)}
    {f : Fin q → (Fin n → ℝ) → ℝ} (hf : IsPfaffianChain D U f) : IsOpen U :=
  hf.1

/-- Every stage `f i` of a Pfaffian chain on `U` is real-analytic on `U`. -/
theorem IsPfaffianChain.analyticOnNhd {n q D : ℕ} {U : Set (Fin n → ℝ)}
    {f : Fin q → (Fin n → ℝ) → ℝ} (hf : IsPfaffianChain D U f) (i : Fin q) :
    AnalyticOnNhd ℝ (f i) U :=
  hf.2.1 i

/-- Every stage `f i` of a Pfaffian chain on `U` is `C^m` on `U` for arbitrary `m`. -/
theorem IsPfaffianChain.contDiffOn {n q D : ℕ} {U : Set (Fin n → ℝ)}
    {f : Fin q → (Fin n → ℝ) → ℝ} {m : WithTop ℕ∞} (hf : IsPfaffianChain D U f) (i : Fin q) :
    ContDiffOn ℝ m (f i) U :=
  (hf.analyticOnNhd i).contDiffOn hf.isOpen.uniqueDiffOn

/-- Restriction of a Pfaffian chain to an open subset `V ⊆ U` preserves its order and degree. -/
theorem IsPfaffianChain.mono_open {n q D : ℕ} {U V : Set (Fin n → ℝ)}
    {f : Fin q → (Fin n → ℝ) → ℝ} (hVo : IsOpen V) (hVU : V ⊆ U)
    (hf : IsPfaffianChain D U f) : IsPfaffianChain D V f := by
  refine ⟨hVo, fun i ↦ (hf.analyticOnNhd i).mono hVU, fun i j ↦ ?_⟩
  obtain ⟨P, hdeg, hderiv⟩ := hf.2.2 i j
  exact ⟨P, hdeg, fun x hx ↦ hderiv x (hVU hx)⟩

/-- Monotonicity of `Real.IsPfaffianChain` in the chain degree bound `D`. -/
theorem IsPfaffianChain.mono_degree {n q D₁ D₂ : ℕ} {U : Set (Fin n → ℝ)}
    {f : Fin q → (Fin n → ℝ) → ℝ} (hD : D₁ ≤ D₂) (hf : IsPfaffianChain D₁ U f) :
    IsPfaffianChain D₂ U f := by
  refine ⟨hf.isOpen, hf.analyticOnNhd, fun i j ↦ ?_⟩
  obtain ⟨P, hdeg, hderiv⟩ := hf.2.2 i j
  exact ⟨P, hdeg.trans hD, hderiv⟩

/-- A function `g : (Fin n → ℝ) → ℝ` is *Pfaffian of format `(q, D, d)`* on `U` if `g` is given on
`U` as a polynomial of total degree at most `d` in the coordinates and a Pfaffian chain of length
`q` and degree `D` on `U`. -/
def IsPfaffianFunOfFormat {n : ℕ} (q D d : ℕ) (U : Set (Fin n → ℝ))
    (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ f : Fin q → (Fin n → ℝ) → ℝ, IsPfaffianChain D U f ∧
    ∃ Q : MvPolynomial (Fin n ⊕ Fin q) ℝ, Q.totalDegree ≤ d ∧
      ∀ x ∈ U, g x = MvPolynomial.eval (Sum.elim x (fun i : Fin q ↦ f i x)) Q

/-- Unfolding characterization of `Real.IsPfaffianFunOfFormat`. -/
@[simp, grind =]
theorem isPfaffianFunOfFormat_iff {n q D d : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} :
    IsPfaffianFunOfFormat q D d U g ↔
      ∃ f : Fin q → (Fin n → ℝ) → ℝ, IsPfaffianChain D U f ∧
        ∃ Q : MvPolynomial (Fin n ⊕ Fin q) ℝ, Q.totalDegree ≤ d ∧
          ∀ x ∈ U, g x = MvPolynomial.eval (Sum.elim x (fun i : Fin q ↦ f i x)) Q := Iff.rfl

/-- Defining formula of `Real.IsPfaffianFunOfFormat`. -/
theorem isPfaffianFunOfFormat_def {n : ℕ} (q D d : ℕ) (U : Set (Fin n → ℝ))
    (g : (Fin n → ℝ) → ℝ) :
    IsPfaffianFunOfFormat q D d U g =
      (∃ f : Fin q → (Fin n → ℝ) → ℝ, IsPfaffianChain D U f ∧
        ∃ Q : MvPolynomial (Fin n ⊕ Fin q) ℝ, Q.totalDegree ≤ d ∧
          ∀ x ∈ U, g x = MvPolynomial.eval (Sum.elim x (fun i : Fin q ↦ f i x)) Q) :=
  propext isPfaffianFunOfFormat_iff

/-- The domain of a Pfaffian function of format `(q, D, d)` is open. -/
theorem IsPfaffianFunOfFormat.isOpen {n q D d : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg : IsPfaffianFunOfFormat q D d U g) : IsOpen U := by
  obtain ⟨_, hf, _⟩ := hg
  exact hf.isOpen

private lemma analyticOnNhd_mvPolynomial_eval {σ E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} {v : E → σ → ℝ}
    (hv : ∀ s : σ, AnalyticOnNhd ℝ (fun x ↦ v x s) U) (P : MvPolynomial σ ℝ) :
    AnalyticOnNhd ℝ (fun x ↦ MvPolynomial.eval (v x) P) U := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro x _
    simpa only [MvPolynomial.eval_C] using (analyticAt_const (v := c) : AnalyticAt ℝ _ x)
  | add p₁ p₂ ih₁ ih₂ =>
    intro x hx
    exact ((ih₁ x hx).add (ih₂ x hx)).congr (Eventually.of_forall fun y ↦ by simp)
  | mul_X p s ih =>
    intro x hx
    exact ((ih x hx).mul (hv s x hx)).congr (Eventually.of_forall fun y ↦ by simp)

/-- Every Pfaffian function of format `(q, D, d)` on `U` is real-analytic on `U`. -/
theorem IsPfaffianFunOfFormat.analyticOnNhd {n q D d : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg : IsPfaffianFunOfFormat q D d U g) : AnalyticOnNhd ℝ g U := by
  obtain ⟨f, hf, Q, _, hQ⟩ := hg
  have hQ_an : AnalyticOnNhd ℝ
      (fun x : Fin n → ℝ ↦ MvPolynomial.eval (Sum.elim x (fun i : Fin q ↦ f i x)) Q) U := by
    refine analyticOnNhd_mvPolynomial_eval (fun s ↦ ?_) Q
    cases s with
    | inl j =>
      exact ContinuousLinearMap.analyticOnNhd
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) U
    | inr i => exact hf.analyticOnNhd i
  intro x₀ hx₀
  exact (hQ_an x₀ hx₀).congr
    (eventuallyEq_of_mem (hf.isOpen.mem_nhds hx₀) fun x hx ↦ (hQ x hx).symm)

/-- Every Pfaffian function of format `(q, D, d)` on `U` is `C^m` on `U` for arbitrary `m`. -/
theorem IsPfaffianFunOfFormat.contDiffOn {n q D d : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} {m : WithTop ℕ∞} (hg : IsPfaffianFunOfFormat q D d U g) :
    ContDiffOn ℝ m g U :=
  hg.analyticOnNhd.contDiffOn hg.isOpen.uniqueDiffOn

/-- Restriction of a Pfaffian function of format `(q, D, d)` to an open subset `V ⊆ U`. -/
theorem IsPfaffianFunOfFormat.mono_open {n q D d : ℕ} {U V : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hVo : IsOpen V) (hVU : V ⊆ U)
    (hg : IsPfaffianFunOfFormat q D d U g) : IsPfaffianFunOfFormat q D d V g := by
  obtain ⟨f, hf, Q, hQdeg, hQ⟩ := hg
  exact ⟨f, hf.mono_open hVo hVU, Q, hQdeg, fun x hx ↦ hQ x (hVU hx)⟩

/-- Monotonicity of `Real.IsPfaffianFunOfFormat` in the degree parameters `(D, d)`. -/
theorem IsPfaffianFunOfFormat.mono_format {n q D₁ D₂ d₁ d₂ : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hD : D₁ ≤ D₂) (hd : d₁ ≤ d₂)
    (hg : IsPfaffianFunOfFormat q D₁ d₁ U g) : IsPfaffianFunOfFormat q D₂ d₂ U g := by
  obtain ⟨f, hf, Q, hQdeg, hQ⟩ := hg
  exact ⟨f, hf.mono_degree hD, Q, hQdeg.trans hd, hQ⟩

/-- Every real multivariate polynomial `P` on an open set `U ⊆ Fin n → ℝ` is a Pfaffian function
of format `(0, 0, P.totalDegree)`. -/
theorem IsPfaffianFunOfFormat.of_mvPolynomial {n : ℕ} {U : Set (Fin n → ℝ)} (hUo : IsOpen U)
    (P : MvPolynomial (Fin n) ℝ) :
    IsPfaffianFunOfFormat 0 0 P.totalDegree U (fun x ↦ MvPolynomial.eval x P) := by
  refine ⟨Fin.elim0, ⟨hUo, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
    MvPolynomial.rename Sum.inl P, MvPolynomial.totalDegree_rename_le Sum.inl P, fun x _ ↦ ?_⟩
  rw [MvPolynomial.eval_rename]
  rfl

/-- A function `g : (Fin n → ℝ) → ℝ` is *Pfaffian* on `U` if it is Pfaffian of some finite format
`(q, D, d)` on `U`. -/
def IsPfaffianFun {n : ℕ} (U : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ q D d : ℕ, IsPfaffianFunOfFormat q D d U g

/-- Unfolding characterization of `Real.IsPfaffianFun`. -/
@[simp, grind =]
theorem isPfaffianFun_iff {n : ℕ} {U : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ} :
    IsPfaffianFun U g ↔ ∃ q D d : ℕ, IsPfaffianFunOfFormat q D d U g := Iff.rfl

/-- Defining formula of `Real.IsPfaffianFun`. -/
theorem isPfaffianFun_def {n : ℕ} (U : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ) :
    IsPfaffianFun U g = (∃ q D d : ℕ, IsPfaffianFunOfFormat q D d U g) :=
  propext isPfaffianFun_iff

/-- Every Pfaffian function on `U` is real-analytic on `U`. -/
theorem IsPfaffianFun.analyticOnNhd {n : ℕ} {U : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hg : IsPfaffianFun U g) : AnalyticOnNhd ℝ g U := by
  obtain ⟨_, _, _, hg'⟩ := hg
  exact hg'.analyticOnNhd

/-- A vector-valued map `F : (Fin n → ℝ) → (Fin m → ℝ)` is *Pfaffian of format `(q, D, d)`* on `U`
if `U` is open and each coordinate function `x ↦ F x k` is Pfaffian of format `(q, D, d)` on `U`. -/
def IsPfaffianMapOfFormat {n m : ℕ} (q D d : ℕ) (U : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  IsOpen U ∧ ∀ k : Fin m, IsPfaffianFunOfFormat q D d U (fun x ↦ F x k)

/-- Unfolding characterization of `Real.IsPfaffianMapOfFormat`. -/
@[simp, grind =]
theorem isPfaffianMapOfFormat_iff {n m q D d : ℕ} {U : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → (Fin m → ℝ)} :
    IsPfaffianMapOfFormat q D d U F ↔
      IsOpen U ∧ ∀ k : Fin m, IsPfaffianFunOfFormat q D d U (fun x ↦ F x k) := Iff.rfl

/-- Defining formula of `Real.IsPfaffianMapOfFormat`. -/
theorem isPfaffianMapOfFormat_def {n m : ℕ} (q D d : ℕ) (U : Set (Fin n → ℝ))
    (F : (Fin n → ℝ) → (Fin m → ℝ)) :
    IsPfaffianMapOfFormat q D d U F =
      (IsOpen U ∧ ∀ k : Fin m, IsPfaffianFunOfFormat q D d U (fun x ↦ F x k)) :=
  propext isPfaffianMapOfFormat_iff

/-! ### 2. Open Connected Decomposition and Definability in Pfaffian-Closed Structures -/

private lemma isDefinable_biUnion_finset {S : OMinimalStructure} {n : ℕ} {ι : Type*}
    (s : Finset ι) {A : ι → Set (Fin n → ℝ)} (hA : ∀ i ∈ s, S.IsDefinable (A i)) :
    S.IsDefinable (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (OMinimalStructure.IsDefinable.empty S n).of_eq (by simp)
  | @insert a s ha ih =>
    refine ((hA a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))).of_eq ?_
    ext x
    simp

private lemma isDefinableFun_iUnion_fin {S : OMinimalStructure} {n r : ℕ}
    {C : Fin r → Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hg : ∀ k : Fin r, S.IsDefinableFun (C k) g) :
    S.IsDefinableFun (⋃ k : Fin r, C k) g := by
  induction r with
  | zero =>
    rw [OMinimalStructure.isDefinableFun_iff]
    exact (OMinimalStructure.IsDefinable.empty S (n + 1)).of_eq (by ext z; simp)
  | succ r ih =>
    have hglue := OMinimalStructure.IsDefinableFun.glue (hg 0) (ih fun k ↦ hg k.succ)
      (h := g) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    refine OMinimalStructure.IsDefinable.of_eq hglue ?_
    ext z
    simp only [mem_ofPred_eq, mem_union, mem_iUnion]
    exact ⟨fun ⟨h, hz⟩ ↦ ⟨Fin.exists_fin_succ.mpr h, hz⟩,
      fun ⟨h, hz⟩ ↦ ⟨Fin.exists_fin_succ.mp h, hz⟩⟩

/-- **Finite Open Connected Partition of Open Definable Sets.** Every open subset `U ⊆ Fin n → ℝ`
definable in an o-minimal structure `S` decomposes into finitely many pairwise disjoint open
connected `S`-definable subsets `C 0, …, C (r - 1)`. -/
theorem OMinimalStructure.exists_finite_open_connected_partition {S : OMinimalStructure} {n : ℕ}
    {U : Set (Fin n → ℝ)} (hUo : IsOpen U) (hU : S.IsDefinable U) :
    ∃ (r : ℕ) (C : Fin r → Set (Fin n → ℝ)),
      (∀ k : Fin r, IsOpen (C k) ∧ IsConnected (C k) ∧ S.IsDefinable (C k)) ∧
      Pairwise (fun k₁ k₂ ↦ Disjoint (C k₁) (C k₂)) ∧
      U = ⋃ k : Fin r, C k := by
  classical
  obtain ⟨𝒟, h𝒟, hcompat⟩ := OMinimalStructure.exists_cellPartition_zero (D := S) {U}
    (fun A hA ↦ Finset.mem_singleton.mp hA ▸ hU)
  let 𝒟U : Finset (Set (Fin n → ℝ)) := 𝒟.filter (· ⊆ U)
  have hU_cov : U = ⋃ B ∈ 𝒟U, B := by
    ext x
    simp only [𝒟U, mem_iUnion, exists_prop, Finset.mem_filter]
    refine ⟨fun hxU ↦ ?_, fun ⟨B, ⟨_, hBU⟩, hxB⟩ ↦ hBU hxB⟩
    have hx_univ : x ∈ ⋃ B ∈ 𝒟, B := h𝒟.2.2 ▸ mem_univ x
    obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx_univ
    rcases hcompat B hB U (Finset.mem_singleton_self U) with hBU | hdisj
    · exact ⟨B, ⟨hB, hBU⟩, hxB⟩
    · exact False.elim (disjoint_left.mp hdisj hxB hxU)
  let compOf : Set (Fin n → ℝ) → Set (Fin n → ℝ) := fun B ↦
    if h : B.Nonempty then connectedComponentIn U h.choose else ∅
  let ℱ : Finset (Set (Fin n → ℝ)) := 𝒟U.image compOf
  have hℱ_props : ∀ K ∈ ℱ, IsOpen K ∧ IsConnected K ∧ S.IsDefinable K ∧ K ⊆ U ∧
      ∃ x ∈ U, K = connectedComponentIn U x := by
    intro K hK
    obtain ⟨B₀, hB₀, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨hB₀_mem, hB₀U⟩ := Finset.mem_filter.mp hB₀
    obtain ⟨_, hB₀_cell⟩ := h𝒟.1 B₀ hB₀_mem
    have hne : B₀.Nonempty := hB₀_cell.nonempty
    have hx₀U : hne.choose ∈ U := hB₀U hne.choose_spec
    have hcomp_eq : compOf B₀ = connectedComponentIn U hne.choose := by simp [compOf, hne]
    rw [hcomp_eq]
    refine ⟨hUo.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr hx₀U, ?_,
      connectedComponentIn_subset U hne.choose, hne.choose, hx₀U, rfl⟩
    let 𝒟K : Finset (Set (Fin n → ℝ)) :=
      𝒟U.filter (· ⊆ connectedComponentIn U hne.choose)
    have hK_union : connectedComponentIn U hne.choose = ⋃ B ∈ 𝒟K, B := by
      ext y
      simp only [𝒟K, mem_iUnion, exists_prop, Finset.mem_filter]
      refine ⟨fun hyK ↦ ?_, fun ⟨B, ⟨_, hBK⟩, hyB⟩ ↦ hBK hyB⟩
      have hyU : y ∈ U := connectedComponentIn_subset U hne.choose hyK
      rw [hU_cov] at hyU
      obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.mp hyU
      obtain ⟨hB_mem, hBU⟩ := Finset.mem_filter.mp hB
      obtain ⟨_, hB_cell⟩ := h𝒟.1 B hB_mem
      have hBy : B ⊆ connectedComponentIn U y :=
        hB_cell.isConnected.isPreconnected.subset_connectedComponentIn hyB hBU
      have hcy : connectedComponentIn U y = connectedComponentIn U hne.choose :=
        (connectedComponentIn_eq hyK).symm
      exact ⟨B, ⟨hB, hcy ▸ hBy⟩, hyB⟩
    rw [hK_union]
    exact isDefinable_biUnion_finset 𝒟K fun B hB ↦ by
      have hB_mem : B ∈ 𝒟 := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1
      obtain ⟨_, hB_cell⟩ := h𝒟.1 B hB_mem
      exact hB_cell.isDefinable
  let e : ℱ ≃ Fin ℱ.card := ℱ.equivFin
  refine ⟨ℱ.card, fun k ↦ (e.symm k).val, fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_, ?_⟩
  · obtain ⟨ho, hc, hd, _, _⟩ := hℱ_props (e.symm k).val (e.symm k).property
    exact ⟨ho, hc, hd⟩
  · obtain ⟨_, _, _, _, x₁, _, hx₁⟩ := hℱ_props (e.symm k₁).val (e.symm k₁).property
    obtain ⟨_, _, _, _, x₂, _, hx₂⟩ := hℱ_props (e.symm k₂).val (e.symm k₂).property
    rw [disjoint_left]
    intro z hz₁ hz₂
    dsimp only at hz₁ hz₂
    apply hne
    apply e.symm.injective
    apply Subtype.ext
    rw [hx₁] at hz₁ ⊢
    rw [hx₂] at hz₂ ⊢
    exact (connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm
  · ext x
    simp only [mem_iUnion]
    refine ⟨fun hxU ↦ ?_, fun ⟨k, hxk⟩ ↦ (hℱ_props (e.symm k).val (e.symm k).property).2.2.2.1 hxk⟩
    have hxU' := hxU
    rw [hU_cov] at hxU'
    obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hxU'
    obtain ⟨hB_mem, hBU⟩ := Finset.mem_filter.mp hB
    obtain ⟨_, hB_cell⟩ := h𝒟.1 B hB_mem
    have hne : B.Nonempty := hB_cell.nonempty
    have hcomp_mem : compOf B ∈ ℱ := Finset.mem_image_of_mem compOf hB
    refine ⟨e ⟨compOf B, hcomp_mem⟩, ?_⟩
    simp only [Equiv.symm_apply_apply, compOf, hne, ↓reduceDIte]
    exact hB_cell.isConnected.isPreconnected.subset_connectedComponentIn hne.choose_spec hBU hxB

private lemma contDiffOn_mvPolynomial_eval {σ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} {m : WithTop ℕ∞} {v : E → σ → ℝ}
    (hv : ∀ s : σ, ContDiffOn ℝ m (fun z ↦ v z s) W) (P : MvPolynomial σ ℝ) :
    ContDiffOn ℝ m (fun z ↦ MvPolynomial.eval (v z) P) W := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (contDiffOn_const (c := c))
  | add p₁ p₂ ih₁ ih₂ => simpa only [map_add] using ih₁.add ih₂
  | mul_X p s ih => simpa only [map_mul, MvPolynomial.eval_X] using ih.mul (hv s)

private lemma continuousOn_mvPolynomial_eval {σ α : Type*} [TopologicalSpace α]
    {W : Set α} {v : α → σ → ℝ}
    (hv : ∀ s : σ, ContinuousOn (fun z ↦ v z s) W) (P : MvPolynomial σ ℝ) :
    ContinuousOn (fun z ↦ MvPolynomial.eval (v z) P) W := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (continuousOn_const (c := c))
  | add p₁ p₂ ih₁ ih₂ =>
    exact (ih₁.add ih₂).congr fun _ _ ↦ by simp
  | mul_X p s ih =>
    exact (ih.mul (hv s)).congr fun _ _ ↦ by simp

private lemma isDefinableFun_mvPolynomial_eval {σ : Type*} {S : OMinimalStructure} {n : ℕ}
    {W : Set (Fin n → ℝ)} (hW : S.IsDefinable W) {v : (Fin n → ℝ) → σ → ℝ}
    (hv : ∀ s : σ, S.IsDefinableFun W (fun z ↦ v z s)) (P : MvPolynomial σ ℝ) :
    S.IsDefinableFun W (fun z ↦ MvPolynomial.eval (v z) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact (OMinimalStructure.IsDefinableFun.const hW c).congr fun _ _ ↦ by simp
  | add p₁ p₂ ih₁ ih₂ =>
    exact (ih₁.add ih₂).congr fun _ _ ↦ (map_add _ p₁ p₂).symm
  | mul_X p s ih =>
    exact (ih.mul (hv s)).congr fun _ _ ↦ by simp

private lemma mvPolynomial_eval_update_sub {σ : Type*} [DecidableEq σ] (σ₀ : σ)
    (P : MvPolynomial σ ℝ) :
    ∃ Q : MvPolynomial (σ ⊕ Fin 2) ℝ, ∀ (v : σ → ℝ) (u₁ u₂ : ℝ),
      MvPolynomial.eval (Function.update v σ₀ u₁) P -
        MvPolynomial.eval (Function.update v σ₀ u₂) P =
      (u₁ - u₂) * MvPolynomial.eval (Sum.elim v ![u₁, u₂]) Q := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, fun _ _ _ ↦ by simp⟩
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨Q₁, hQ₁⟩ := ih₁
    obtain ⟨Q₂, hQ₂⟩ := ih₂
    refine ⟨Q₁ + Q₂, fun v u₁ u₂ ↦ ?_⟩
    simp only [map_add]
    calc (MvPolynomial.eval (Function.update v σ₀ u₁) p₁ +
          MvPolynomial.eval (Function.update v σ₀ u₁) p₂) -
        (MvPolynomial.eval (Function.update v σ₀ u₂) p₁ +
          MvPolynomial.eval (Function.update v σ₀ u₂) p₂)
      _ = (MvPolynomial.eval (Function.update v σ₀ u₁) p₁ -
            MvPolynomial.eval (Function.update v σ₀ u₂) p₁) +
          (MvPolynomial.eval (Function.update v σ₀ u₁) p₂ -
            MvPolynomial.eval (Function.update v σ₀ u₂) p₂) := by ring
      _ = (u₁ - u₂) * (MvPolynomial.eval (Sum.elim v ![u₁, u₂]) Q₁ +
            MvPolynomial.eval (Sum.elim v ![u₁, u₂]) Q₂) := by rw [hQ₁, hQ₂]; ring
  | mul_X p s ih =>
    obtain ⟨Qp, hQp⟩ := ih
    by_cases hs : s = σ₀
    · subst hs
      let p' : MvPolynomial (σ ⊕ Fin 2) ℝ :=
        MvPolynomial.rename (fun r : σ ↦ if r = s then Sum.inr 1 else Sum.inl r) p
      refine ⟨Qp * MvPolynomial.X (Sum.inr 0) + p', fun v u₁ u₂ ↦ ?_⟩
      have hv_eq :
          (Sum.elim v ![u₁, u₂] ∘ fun r : σ ↦ if r = s then Sum.inr 1 else Sum.inl r) =
          Function.update v s u₂ := by
        ext r
        by_cases hr : r = s
        · subst hr; simp
        · simp [hr]
      have hp' : MvPolynomial.eval (Sum.elim v ![u₁, u₂]) p' =
          MvPolynomial.eval (Function.update v s u₂) p := by
        dsimp only [p']
        rw [MvPolynomial.eval_rename, hv_eq]
      simp only [map_mul, map_add, MvPolynomial.eval_X, Sum.elim_inr, Matrix.cons_val_zero,
        Function.update_self, hp']
      calc MvPolynomial.eval (Function.update v s u₁) p * u₁ -
            MvPolynomial.eval (Function.update v s u₂) p * u₂
        _ = (MvPolynomial.eval (Function.update v s u₁) p -
              MvPolynomial.eval (Function.update v s u₂) p) * u₁ +
            MvPolynomial.eval (Function.update v s u₂) p * (u₁ - u₂) := by ring
        _ = (u₁ - u₂) * (MvPolynomial.eval (Sum.elim v ![u₁, u₂]) Qp * u₁ +
              MvPolynomial.eval (Function.update v s u₂) p) := by rw [hQp]; ring
    · refine ⟨Qp * MvPolynomial.X (Sum.inl s), fun v u₁ u₂ ↦ ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, Sum.elim_inl, Function.update_of_ne hs]
      calc MvPolynomial.eval (Function.update v σ₀ u₁) p * v s -
            MvPolynomial.eval (Function.update v σ₀ u₂) p * v s
        _ = (MvPolynomial.eval (Function.update v σ₀ u₁) p -
              MvPolynomial.eval (Function.update v σ₀ u₂) p) * v s := by ring
        _ = (u₁ - u₂) * (MvPolynomial.eval (Sum.elim v ![u₁, u₂]) Qp * v s) := by
            rw [hQp]; ring

private def initCLM (n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun j : Fin n ↦ ContinuousLinearMap.proj j.castSucc

private lemma initCLM_apply {n : ℕ} (z : Fin (n + 1) → ℝ) : initCLM n z = Fin.init z := rfl

private lemma exists_interior_zero_of_ode {δ ψ : ℝ → ℝ}
    (hδ_cont : ContinuousOn δ (Icc (0 : ℝ) 1))
    (hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1))
    (hδ0 : δ 0 = 0) (hδ1 : δ 1 = 0)
    (dδ : ℝ → ℝ) (hdδ : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt δ (dδ t) t) :
    ∃ t ∈ Ioo (0 : ℝ) 1, dδ t - ψ t * δ t = 0 := by
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  have hclamp_eq : ∀ t ∈ Icc (0 : ℝ) 1, clamp t = t := fun t ht ↦ by
    dsimp only [clamp]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let ψExt : ℝ → ℝ := fun t ↦ ψ (clamp t)
  have hψExt_cont : Continuous ψExt := hψ_cont.comp_continuous hclamp_cont hclamp_mem
  let Ψ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ψExt s
  have hΨ_deriv : ∀ t : ℝ, HasDerivAt Ψ (ψExt t) t := fun t ↦
    (intervalIntegral.integral_hasStrictDerivAt_right (hψExt_cont.intervalIntegrable 0 t)
      (hψExt_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t))
      hψExt_cont.continuousAt).hasDerivAt
  let E : ℝ → ℝ := fun t ↦ Real.exp (-Ψ t)
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (-ψExt t * E t) t := fun t ↦
    ((hΨ_deriv t).fun_neg.exp).congr_deriv (mul_comm _ _)
  have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun t ↦ (hE_deriv t).continuousAt
  let Φ : ℝ → ℝ := fun t ↦ E t * δ t
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) := hE_cont.continuousOn.mul hδ_cont
  have hΦ01 : Φ 0 = Φ 1 := by simp [Φ, hδ0, hδ1]
  have hΦ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (E t * (dδ t - ψ t * δ t)) t := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hψ_eq : ψExt t = ψ t := congrArg ψ (hclamp_eq t ht_Icc)
    refine ((hE_deriv t).mul (hdδ t ht)).congr_deriv ?_
    rw [hψ_eq]
    ring
  obtain ⟨t, ht, hzero⟩ := exists_hasDerivAt_eq_zero (zero_lt_one : (0 : ℝ) < 1)
    hΦ_cont hΦ01 hΦ_deriv
  refine ⟨t, ht, ?_⟩
  rcases mul_eq_zero.mp hzero with hE0 | h_eq
  · exact False.elim (Real.exp_ne_zero _ hE0)
  · exact h_eq

private lemma pfaffianChain_stage_rolle_curve {n q D m : ℕ} (hm : m < q)
    {V : Set (Fin n → ℝ)} {f : Fin q → (Fin n → ℝ) → ℝ} (hf : IsPfaffianChain D V f)
    (P : Fin n → MvPolynomial (Fin n ⊕ Fin (m + 1)) ℝ)
    (hfi_fderiv : ∀ x ∈ V, HasFDerivAt (f ⟨m, hm⟩)
      (∑ j : Fin n,
        MvPolynomial.eval
          (Sum.elim x fun k : Fin (m + 1) ↦
            f ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt hm)⟩ x) (P j) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x)
    {γ : ℝ → Fin (n + 1) → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hγW : ∀ t ∈ Icc (0 : ℝ) 1, Fin.init (γ t) ∈ V)
    (hγ0 : γ 0 (Fin.last n) = f ⟨m, hm⟩ (Fin.init (γ 0)))
    (hγ1 : γ 1 (Fin.last n) = f ⟨m, hm⟩ (Fin.init (γ 1))) :
    let ν : (Fin (n + 1) → ℝ) → Fin n ⊕ Fin (m + 1) → ℝ := fun z ↦
      Sum.elim (Fin.init z) fun k : Fin (m + 1) ↦
        if hk : k.val < m then f ⟨k.val, hk.trans hm⟩ (Fin.init z) else z (Fin.last n)
    let a : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun z ↦
      Fin.snoc (fun j : Fin n ↦ MvPolynomial.eval (ν z) (P j)) (-1)
    ∃ t ∈ Ioo (0 : ℝ) 1, ∑ r : Fin (n + 1), a (γ t) r * deriv (fun s ↦ γ s r) t = 0 := by
  intro ν a
  let i : Fin q := ⟨m, hm⟩
  let μV : (Fin n → ℝ) → Fin n ⊕ Fin (m + 1) → ℝ := fun x ↦
    Sum.elim x fun k : Fin (m + 1) ↦
      f ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt hm)⟩ x
  let σ₀ : Fin n ⊕ Fin (m + 1) := Sum.inr (Fin.last m)
  choose Q hQ using fun j : Fin n ↦ mvPolynomial_eval_update_sub σ₀ (P j)
  have hγ_c1 : ∀ r : Fin (n + 1), ContDiff ℝ 1 (fun s ↦ γ s r) := fun r ↦
    contDiff_pi.mp hγ r
  have hγ_deriv : ∀ (r : Fin (n + 1)) (t : ℝ),
      HasDerivAt (fun s ↦ γ s r) (deriv (fun s ↦ γ s r) t) t :=
    fun r t ↦ ((hγ_c1 r).differentiable one_ne_zero t).hasDerivAt
  let δ : ℝ → ℝ := fun t ↦ f i (Fin.init (γ t)) - γ t (Fin.last n)
  let dδ : ℝ → ℝ := fun t ↦
    (∑ j : Fin n, MvPolynomial.eval (μV (Fin.init (γ t))) (P j) *
      deriv (fun s ↦ γ s j.castSucc) t) - deriv (fun s ↦ γ s (Fin.last n)) t
  have hdδ_all : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt δ (dδ t) t := by
    intro t ht
    have hinit_deriv : HasDerivAt (fun s ↦ Fin.init (γ s))
        (fun j : Fin n ↦ deriv (fun s ↦ γ s j.castSucc) t) t :=
      hasDerivAt_pi.mpr fun j ↦ hγ_deriv j.castSucc t
    have hcomp : HasDerivAt (fun s ↦ f i (Fin.init (γ s)))
        (∑ j : Fin n, MvPolynomial.eval (μV (Fin.init (γ t))) (P j) *
          deriv (fun s ↦ γ s j.castSucc) t) t :=
      (((hfi_fderiv (Fin.init (γ t)) (hγW t ht)).comp_hasDerivAt t hinit_deriv).congr_deriv
        (by simp [μV, smul_eq_mul])).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hcomp.sub (hγ_deriv (Fin.last n) t)
  have hδ_cont : ContinuousOn δ (Icc 0 1) :=
    fun t ht ↦ (hdδ_all t ht).continuousAt.continuousWithinAt
  let ψ : ℝ → ℝ := fun t ↦
    ∑ j : Fin n,
      MvPolynomial.eval
        (Sum.elim (ν (γ t)) ![f i (Fin.init (γ t)), γ t (Fin.last n)]) (Q j) *
        deriv (fun s ↦ γ s j.castSucc) t
  have hψ_cont : ContinuousOn ψ (Icc 0 1) := by
    refine continuousOn_finsetSum _ fun j _ ↦ ?_
    refine (continuousOn_mvPolynomial_eval (fun s ↦ ?_) (Q j)).mul ?_
    · cases s with
      | inl s' =>
        cases s' with
        | inl j' => exact (hγ_c1 j'.castSucc).continuous.continuousOn
        | inr k =>
          dsimp only [Sum.elim_inl, ν, Sum.elim_inr]
          split_ifs with hk
          · exact (hf.contDiffOn (m := 1) ⟨k.val, hk.trans hm⟩).continuousOn.comp
              ((initCLM n).continuous.comp hγ.continuous).continuousOn hγW
          · exact (hγ_c1 (Fin.last n)).continuous.continuousOn
      | inr b =>
        fin_cases b
        · exact (hf.contDiffOn (m := 1) i).continuousOn.comp
            ((initCLM n).continuous.comp hγ.continuous).continuousOn hγW
        · exact (hγ_c1 (Fin.last n)).continuous.continuousOn
    · exact ((contDiff_one_iff_deriv.mp (hγ_c1 j.castSucc)).2).continuousOn
  obtain ⟨t, ht, hzero⟩ := exists_interior_zero_of_ode hδ_cont hψ_cont
    (sub_eq_zero.mpr hγ0.symm) (sub_eq_zero.mpr hγ1.symm) dδ
    (fun s hs ↦ hdδ_all s (Ioo_subset_Icc_self hs))
  refine ⟨t, ht, ?_⟩
  have hμ_upd : μV (Fin.init (γ t)) =
      Function.update (ν (γ t)) σ₀ (f i (Fin.init (γ t))) := by
    ext s
    cases s with
    | inl j' => simp [μV, ν, σ₀]
    | inr k =>
      by_cases hk : k = Fin.last m
      · subst hk
        have hfin : (⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m)
            (Nat.succ_le_of_lt hm)⟩ : Fin q) = i := rfl
        simp [μV, σ₀, hfin]
      · have hk_lt : k.val < m := by
          have hne : k.val ≠ m := fun heq ↦ hk (Fin.ext heq)
          omega
        have hne_sum : (Sum.inr k : Fin n ⊕ Fin (m + 1)) ≠ σ₀ :=
          fun heq ↦ hk (Sum.inr.inj heq)
        simp [Function.update_of_ne hne_sum, μV, ν, hk_lt]
  have hν_upd : ν (γ t) = Function.update (ν (γ t)) σ₀ (γ t (Fin.last n)) := by
    have hval : ν (γ t) σ₀ = γ t (Fin.last n) := by simp [ν, σ₀]
    rw [← hval, Function.update_eq_self]
  have hsum_eq :
      ∑ j : Fin n,
        (MvPolynomial.eval (μV (Fin.init (γ t))) (P j) -
          MvPolynomial.eval
            (Sum.elim (ν (γ t)) ![f i (Fin.init (γ t)), γ t (Fin.last n)]) (Q j) * δ t) *
          deriv (fun s ↦ γ s j.castSucc) t =
      ∑ j : Fin n, MvPolynomial.eval (ν (γ t)) (P j) *
        deriv (fun s ↦ γ s j.castSucc) t := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hQj := hQ j (ν (γ t)) (f i (Fin.init (γ t))) (γ t (Fin.last n))
    rw [← hμ_upd, ← hν_upd] at hQj
    have hlin : MvPolynomial.eval (μV (Fin.init (γ t))) (P j) -
        MvPolynomial.eval
          (Sum.elim (ν (γ t)) ![f i (Fin.init (γ t)), γ t (Fin.last n)]) (Q j) * δ t =
        MvPolynomial.eval (ν (γ t)) (P j) := by
      dsimp only [δ]
      linarith
    rw [hlin]
  have hdiff : dδ t - ψ t * δ t =
      ∑ r : Fin (n + 1), a (γ t) r * deriv (fun s ↦ γ s r) t := by
    rw [Fin.sum_univ_castSucc]
    simp only [a, Fin.snoc_castSucc, Fin.snoc_last, dδ, ψ]
    calc (∑ j : Fin n, MvPolynomial.eval (μV (Fin.init (γ t))) (P j) *
          deriv (fun s ↦ γ s j.castSucc) t - deriv (fun s ↦ γ s (Fin.last n)) t) -
        (∑ j : Fin n,
          MvPolynomial.eval
            (Sum.elim (ν (γ t)) ![f i (Fin.init (γ t)), γ t (Fin.last n)]) (Q j) *
            deriv (fun s ↦ γ s j.castSucc) t) * δ t
      _ = (∑ j : Fin n,
            (MvPolynomial.eval (μV (Fin.init (γ t))) (P j) -
              MvPolynomial.eval
                (Sum.elim (ν (γ t)) ![f i (Fin.init (γ t)), γ t (Fin.last n)]) (Q j) * δ t) *
              deriv (fun s ↦ γ s j.castSucc) t) -
          deriv (fun s ↦ γ s (Fin.last n)) t := by
          rw [sub_right_comm, Finset.sum_mul, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin n, MvPolynomial.eval (ν (γ t)) (P j) *
            deriv (fun s ↦ γ s j.castSucc) t +
          -1 * deriv (fun s ↦ γ s (Fin.last n)) t := by
          rw [hsum_eq]; ring
  rw [← hdiff]
  exact hzero

private lemma isDefinableFun_of_isPfaffianChain_connected {S : OMinimalStructure} {n q D : ℕ}
    {V : Set (Fin n → ℝ)} {f : Fin q → (Fin n → ℝ) → ℝ}
    (hS : S.IsPfaffianClosed) (hVo : IsOpen V) (hV_conn : IsConnected V)
    (hV_def : S.IsDefinable V) (hf : IsPfaffianChain D V f) :
    ∀ i : Fin q, S.IsDefinableFun V (f i) := by
  suffices hmain : ∀ m : ℕ, ∀ hm : m < q, S.IsDefinableFun V (f ⟨m, hm⟩) from
    fun i ↦ hmain i.val i.isLt
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    let i : Fin q := ⟨m, hm⟩
    choose P _ hP_deriv using fun j : Fin n ↦ hf.2.2 i j
    let W : Set (Fin (n + 1) → ℝ) := {z | Fin.init z ∈ V}
    let L : Set (Fin (n + 1) → ℝ) :=
      {z | Fin.init z ∈ V ∧ z (Fin.last n) = f i (Fin.init z)}
    have hWo : IsOpen W := hVo.preimage (initCLM n).continuous
    have hW_def : S.IsDefinable W := hV_def.preimage_coord Fin.castSucc
    let ν : (Fin (n + 1) → ℝ) → Fin n ⊕ Fin (m + 1) → ℝ := fun z ↦
      Sum.elim (Fin.init z) fun k : Fin (m + 1) ↦
        if hk : k.val < m then f ⟨k.val, hk.trans hm⟩ (Fin.init z) else z (Fin.last n)
    let a : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun z ↦
      Fin.snoc (fun j : Fin n ↦ MvPolynomial.eval (ν z) (P j)) (-1)
    let μV : (Fin n → ℝ) → Fin n ⊕ Fin (m + 1) → ℝ := fun x ↦
      Sum.elim x fun k : Fin (m + 1) ↦
        f ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt hm)⟩ x
    have hν_on_L : ∀ z ∈ L, ν z = μV (Fin.init z) := by
      intro z hz
      ext s
      cases s with
      | inl _ => rfl
      | inr k =>
        dsimp only [ν, μV, Sum.elim_inr]
        split_ifs with hk
        · rfl
        · have hkm : k.val = m := by omega
          have hfin : (⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.succ_le_of_lt hm)⟩ : Fin q) = i :=
            Fin.ext hkm
          rw [hfin, hz.2]
    have ha_c1 : ContDiffOn ℝ 1 a W := by
      refine contDiffOn_pi.mpr fun r ↦ Fin.lastCases ?_ (fun j ↦ ?_) r
      · simpa only [a, Fin.snoc_last] using (contDiffOn_const (c := (-1 : ℝ)))
      · simp only [a, Fin.snoc_castSucc]
        refine contDiffOn_mvPolynomial_eval (fun s ↦ ?_) (P j)
        cases s with
        | inl j' =>
          exact (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin (n + 1) ↦ ℝ) j'.castSucc).contDiff.contDiffOn
        | inr k =>
          dsimp only [ν, Sum.elim_inr]
          split_ifs with hk
          · exact (hf.contDiffOn ⟨k.val, hk.trans hm⟩).comp
              (initCLM n).contDiff.contDiffOn (fun _ hz ↦ hz)
          · exact (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).contDiff.contDiffOn
    have ha_def : S.IsDefinableMap W a := by
      rw [OMinimalStructure.isDefinableMap_iff]
      refine ⟨hW_def, fun r ↦ Fin.lastCases ?_ (fun j ↦ ?_) r⟩
      · exact (OMinimalStructure.IsDefinableFun.const hW_def (-1)).congr fun _ _ ↦ by simp [a]
      · refine (isDefinableFun_mvPolynomial_eval hW_def (v := ν) (fun s ↦ ?_) (P j)).congr
          fun _ _ ↦ by simp [a]
        cases s with
        | inl j' => exact OMinimalStructure.IsDefinableFun.proj hW_def j'.castSucc
        | inr k =>
          dsimp only [ν, Sum.elim_inr]
          split_ifs with hk
          · have hinit_map : S.IsDefinableMap W Fin.init :=
              OMinimalStructure.isDefinableMap_iff.mpr
                ⟨hW_def, fun j' ↦ OMinimalStructure.IsDefinableFun.proj hW_def j'.castSucc⟩
            exact (ih k.val hk (hk.trans hm)).comp_map hinit_map (fun _ hz ↦ hz)
          · exact OMinimalStructure.IsDefinableFun.proj hW_def (Fin.last n)
    have ha_nz : ∀ z ∈ W, a z ≠ 0 := fun z _ hz ↦ by
      have hlast : a z (Fin.last n) = 0 := congrFun hz (Fin.last n)
      simp [a] at hlast
    have hfi_fderiv : ∀ x ∈ V, HasFDerivAt (f i)
        (∑ j : Fin n, MvPolynomial.eval (μV x) (P j) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x := by
      intro x hx
      refine OMinimalStructure.hasFDerivAt_of_continuousAt_partialDeriv hVo hx
        (fun y hy j ↦ hP_deriv j y hy) (fun j ↦ ?_)
      have hcont : ContinuousOn (fun y : Fin n → ℝ ↦ MvPolynomial.eval (μV y) (P j)) V := by
        refine continuousOn_mvPolynomial_eval (fun s ↦ ?_) (P j)
        cases s with
        | inl j' => exact (continuous_apply j').continuousOn
        | inr _ => exact (hf.contDiffOn (m := 1) _).continuousOn
      exact (hcont x hx).continuousAt (hVo.mem_nhds hx)
    have hL_rolle : IsRolleLeaf W a L := by
      refine ⟨fun _ hz ↦ hz.1, ?_, ?_, fun p hp ↦ ?_,
        fun γ hγ hγW hγ0 hγ1 ↦ pfaffianChain_stage_rolle_curve hm hf P hfi_fderiv
          hγ hγW hγ0.2 hγ1.2⟩
      · let gr : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun x ↦ Fin.snoc x (f i x)
        have hgr_cont : ContinuousOn gr V := by
          refine continuousOn_pi.mpr fun r ↦ Fin.lastCases ?_ (fun j ↦ ?_) r
          · simpa only [gr, Fin.snoc_last] using (hf.contDiffOn (m := 1) i).continuousOn
          · simpa only [gr, Fin.snoc_castSucc] using (continuous_apply j).continuousOn
        have hL_eq : L = gr '' V := by
          ext z
          simp only [L, gr, mem_ofPred_eq, mem_image]
          refine ⟨fun ⟨hzV, hzl⟩ ↦ ⟨Fin.init z, hzV, by rw [← hzl, Fin.snoc_init_self]⟩, ?_⟩
          rintro ⟨x, hxV, rfl⟩
          simp [hxV]
        rw [hL_eq]
        exact hV_conn.image gr hgr_cont
      · let gSub : W → ℝ := fun z ↦ f i (Fin.init z.val) - z.val (Fin.last n)
        have hgSub_cont : Continuous gSub :=
          ((hf.contDiffOn (m := 1) i).continuousOn.comp_continuous
            ((initCLM n).continuous.comp continuous_subtypeVal) (fun z ↦ z.property)).sub
            ((continuous_apply (Fin.last n)).comp continuous_subtypeVal)
        have hpre : (((↑) : W → Fin (n + 1) → ℝ) ⁻¹' L) = gSub ⁻¹' {0} := by
          ext ⟨z, hzW⟩
          exact ⟨fun h ↦ sub_eq_zero.mpr h.2.symm, fun h ↦ ⟨hzW, (sub_eq_zero.mp h).symm⟩⟩
        rw [hpre]
        exact isClosed_singleton.preimage hgSub_cont
      · let F : (Fin (n + 1) → ℝ) → ℝ := fun z ↦ f i (initCLM n z) - z (Fin.last n)
        refine ⟨W, hWo, Subset.rfl, hp.1, F, ?_, ?_, fun z hz ↦ ⟨1, one_ne_zero, ?_⟩⟩
        · exact ((hf.contDiffOn (m := 1) i).comp (initCLM n).contDiff.contDiffOn
            (fun _ hz ↦ hz)).sub
            (ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).contDiff.contDiffOn
        · ext z
          simp only [mem_inter_iff, L, W, mem_ofPred_eq, F, initCLM_apply, sub_eq_zero]
          exact ⟨fun ⟨⟨hzV, hzl⟩, _⟩ ↦ ⟨hzV, hzl.symm⟩, fun ⟨hzV, hzl⟩ ↦ ⟨⟨hzV, hzl.symm⟩, hzV⟩⟩
        · have hzL : z ∈ L := hz.1
          have h1 : HasFDerivAt (fun w ↦ f i (initCLM n w))
              ((∑ j : Fin n, MvPolynomial.eval (μV (Fin.init z)) (P j) •
                ContinuousLinearMap.proj (R := ℝ) j).comp (initCLM n)) z :=
            (hfi_fderiv (Fin.init z) hzL.1).comp z (initCLM n).hasFDerivAt
          have h2 : HasFDerivAt (fun w : Fin (n + 1) → ℝ ↦ w (Fin.last n))
              (ContinuousLinearMap.proj (R := ℝ) (Fin.last n)) z :=
            hasFDerivAt_apply (Fin.last n) z
          refine (h1.sub h2).congr_fderiv ?_
          ext v
          simp only [one_smul, sub_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
            ContinuousLinearMap.proj_apply, initCLM_apply, Fin.init, smul_eq_mul,
            Fin.sum_univ_castSucc, add_apply, a, Fin.snoc_castSucc, Fin.snoc_last, hν_on_L z hzL]
          ring
    exact (OMinimalStructure.isPfaffianClosed_iff.mp hS) (n + 1) W a L
      hWo hW_def ha_c1 ha_def ha_nz hL_rolle

/-- **Rolle-Leaf Definability of Pfaffian Chains.** In any Pfaffian-closed o-minimal structure `S`
on `ℝ`, every stage `f i` of a Pfaffian chain on an `S`-definable open set `U ⊆ Fin n → ℝ` is
`S`-definable on `U`. -/
theorem OMinimalStructure.IsPfaffianClosed.isDefinableFun_of_isPfaffianChain
    {S : OMinimalStructure} {n q D : ℕ} {U : Set (Fin n → ℝ)}
    {f : Fin q → (Fin n → ℝ) → ℝ} (hS : S.IsPfaffianClosed) (hU_def : S.IsDefinable U)
    (hf : IsPfaffianChain D U f) :
    ∀ i : Fin q, S.IsDefinableFun U (f i) := by
  intro i
  obtain ⟨r, C, hC_props, _, hU_eq⟩ :=
    OMinimalStructure.exists_finite_open_connected_partition hf.isOpen hU_def
  have hC_sub : ∀ k : Fin r, C k ⊆ U := fun k x hx ↦ hU_eq ▸ mem_iUnion.mpr ⟨k, hx⟩
  have hC_def : ∀ k : Fin r, S.IsDefinableFun (C k) (f i) := fun k ↦
    isDefinableFun_of_isPfaffianChain_connected hS (hC_props k).1 (hC_props k).2.1
      (hC_props k).2.2 (hf.mono_open (hC_props k).1 (hC_sub k)) i
  exact hU_eq.symm ▸ isDefinableFun_iUnion_fin hC_def

/-- In any Pfaffian-closed o-minimal structure `S` on `ℝ`, every Pfaffian function `g` of format
`(q, D, d)` on an `S`-definable open set `U ⊆ Fin n → ℝ` is `S`-definable on `U`. -/
theorem OMinimalStructure.IsPfaffianClosed.isDefinableFun_of_isPfaffianFunOfFormat
    {S : OMinimalStructure} {n q D d : ℕ} {U : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hS : S.IsPfaffianClosed) (hU_def : S.IsDefinable U)
    (hg : IsPfaffianFunOfFormat q D d U g) :
    S.IsDefinableFun U g := by
  obtain ⟨f, hf, Q, _, hQ⟩ := hg
  have hchain := hS.isDefinableFun_of_isPfaffianChain hU_def hf
  refine (isDefinableFun_mvPolynomial_eval hU_def (fun s ↦ ?_) Q).congr
    fun x hx ↦ (hQ x hx).symm
  cases s with
  | inl j => exact OMinimalStructure.IsDefinableFun.proj hU_def j
  | inr i => exact hchain i

/-- In any Pfaffian-closed o-minimal structure `S` on `ℝ`, every Pfaffian function `g` on an
`S`-definable open set `U ⊆ Fin n → ℝ` is `S`-definable on `U`. -/
theorem OMinimalStructure.IsPfaffianClosed.isDefinableFun_of_isPfaffianFun
    {S : OMinimalStructure} {n : ℕ} {U : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (hS : S.IsPfaffianClosed) (hU_def : S.IsDefinable U) (hg : IsPfaffianFun U g) :
    S.IsDefinableFun U g := by
  obtain ⟨_, _, _, hg'⟩ := hg
  exact hS.isDefinableFun_of_isPfaffianFunOfFormat hU_def hg'

/-- Speissegger's minimal Pfaffian-closed expansion `Real.pfaffianClosureMin D` is the Pfaffian
closure of `D`. -/
theorem isPfaffianClosureOf_pfaffianClosureMin (D : OMinimalStructure) :
    D.IsPfaffianClosureOf (pfaffianClosureMin D) := by
  obtain ⟨P, hP⟩ := speissegger_pfaffianClosure_proof D
  obtain ⟨hDP, hP_cl, hP_min⟩ := OMinimalStructure.isPfaffianClosureOf_iff_forall.mp hP
  have hEq : P = pfaffianClosureMin D :=
    OMinimalStructure.ext fun n A ↦
      ⟨fun hA ↦ mem_iInter₂.mpr fun Q hQ ↦
          (OMinimalStructure.le_iff.mp (hP_min Q hQ.1 hQ.2)) n A hA,
        fun hA ↦ mem_iInter₂.mp hA P ⟨hDP, hP_cl⟩⟩
  exact hEq ▸ hP

/-- Every o-minimal structure `D` on `ℝ` is contained in `Real.pfaffianClosureMin D`. -/
theorem le_pfaffianClosureMin (D : OMinimalStructure) : D ≤ pfaffianClosureMin D :=
  (OMinimalStructure.isPfaffianClosureOf_iff_forall.mp
    (isPfaffianClosureOf_pfaffianClosureMin D)).1

/-- Speissegger's minimal expansion `Real.pfaffianClosureMin D` is Pfaffian closed. -/
theorem isPfaffianClosed_pfaffianClosureMin (D : OMinimalStructure) :
    (pfaffianClosureMin D).IsPfaffianClosed :=
  (OMinimalStructure.isPfaffianClosureOf_iff_forall.mp
    (isPfaffianClosureOf_pfaffianClosureMin D)).2.1

/-- Every Pfaffian function `g` on a `D`-definable open set `U ⊆ Fin n → ℝ` is definable in
Speissegger's minimal Pfaffian-closed expansion `Real.pfaffianClosureMin D`. -/
theorem isDefinableFun_pfaffianClosureMin_of_isPfaffianFun {D : OMinimalStructure} {n : ℕ}
    {U : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ} (hU_def : D.IsDefinable U)
    (hg : IsPfaffianFun U g) :
    (pfaffianClosureMin D).IsDefinableFun U g :=
  (isPfaffianClosed_pfaffianClosureMin D).isDefinableFun_of_isPfaffianFun
    ((OMinimalStructure.le_iff.mp (le_pfaffianClosureMin D)) n U hU_def) hg

/-! ### 3. Elementary Witnesses and Global Sine Non-Pfaffianity -/

/-- For every real constant `β : ℝ`, the scaled exponential `x ↦ Real.exp (β * x 0)` on
`Set.univ : Set (Fin 1 → ℝ)` is a Pfaffian function of format `(1, 1, 1)`. -/
theorem isPfaffianFunOfFormat_exp_const_mul (β : ℝ) :
    IsPfaffianFunOfFormat 1 1 1 (Set.univ : Set (Fin 1 → ℝ))
      (fun x ↦ Real.exp (β * x 0)) := by
  let f : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ x ↦ Real.exp (β * x 0)
  let Lβ : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    β • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
  have hf_an : AnalyticOnNhd ℝ (f 0) Set.univ := fun x hx ↦
    (analyticAt_rexp.comp (ContinuousLinearMap.analyticOnNhd Lβ Set.univ x hx)).congr
      (Eventually.of_forall fun y ↦ by simp [f, Lβ, smul_eq_mul])
  refine ⟨f, ⟨isOpen_univ, fun i ↦ Subsingleton.elim i 0 ▸ hf_an, fun i j ↦ ?_⟩,
    MvPolynomial.X (Sum.inr 0), by simp [MvPolynomial.totalDegree_X], fun _ _ ↦ by simp [f]⟩
  rw [Subsingleton.elim i 0]
  refine ⟨MvPolynomial.C β * MvPolynomial.X (Sum.inr 0), ?_, fun x _ ↦ ?_⟩
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      (by simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])
  · rw [Subsingleton.elim j 0]
    have hupd : (fun t : ℝ ↦ f 0 (Function.update x 0 t)) = fun t : ℝ ↦ Real.exp (β * t) := by
      ext t
      simp [f]
    rw [hupd]
    exact (((hasDerivAt_id (x 0)).const_mul β).exp).congr_deriv (by simp [f]; ring)

/-- The global sine function `x ↦ Real.sin (x 0)` on `ℝ` is not Pfaffian of any finite format. -/
theorem not_isPfaffianFun_univ_sin :
    ¬ IsPfaffianFun (Set.univ : Set (Fin 1 → ℝ)) (fun x ↦ Real.sin (x 0)) := fun hsin ↦
  OMinimalStructure.not_isDefinableFun_sin (pfaffianClosureMin semialgebraicOMinimalStructure)
    (isDefinableFun_pfaffianClosureMin_of_isPfaffianFun
      (OMinimalStructure.IsDefinable.univ semialgebraicOMinimalStructure 1) hsin)

/-- **Strict Semialgebraic–Pfaffian–Analytic Separation on `ℝ`.** There exist a globally Pfaffian
function on `ℝ` that is not semialgebraic (`x ↦ exp(x₀)`) and a globally real-analytic function on
`ℝ` that is not Pfaffian (`x ↦ sin(x₀)`). -/
theorem exists_nontrivial_pfaffianFun_separation :
    (∃ g : (Fin 1 → ℝ) → ℝ, IsPfaffianFun Set.univ g ∧
      ¬ semialgebraicOMinimalStructure.IsDefinableFun Set.univ g) ∧
    (∃ h : (Fin 1 → ℝ) → ℝ, AnalyticOnNhd ℝ h Set.univ ∧ ¬ IsPfaffianFun Set.univ h) := by
  refine ⟨⟨fun x ↦ Real.exp (x 0), ?_, ?_⟩,
    ⟨fun x ↦ Real.sin (x 0), ?_, not_isPfaffianFun_univ_sin⟩⟩
  · refine ⟨1, 1, 1, ?_⟩
    simpa only [one_mul] using isPfaffianFunOfFormat_exp_const_mul 1
  · intro hexp_def
    exact OMinimalStructure.not_isPolynomiallyBounded_of_eventuallyDefinable_exp
      ⟨0, hexp_def.mono (OMinimalStructure.IsDefinable.const_lt_coord _ 0 0) (subset_univ _)⟩
      isPolynomiallyBounded_semialgebraicOMinimalStructure
  · let L0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
    exact fun x hx ↦
      (Real.analyticAt_sin.comp (ContinuousLinearMap.analyticOnNhd L0 Set.univ x hx)).congr
        (Eventually.of_forall fun _ ↦ rfl)

end Real
