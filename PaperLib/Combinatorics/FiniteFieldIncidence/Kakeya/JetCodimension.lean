module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Grid
import TauCeti.RingTheory.MvPolynomial.OrderAt
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Codimension of Bounded-Degree Hasse-Jet Vanishing Subspaces over Finite Fields

Given a finite field `F` of cardinality `q = Nat.card F`, a number of variables `n : ℕ`, a
degree bound `m : ℕ`, and a point-budget function `B : (Fin n → F) → ℕ`, this module studies the
`F`-linear subspace `FiniteFieldIncidence.boundedHasseJetSubmodule m B` of
`MvPolynomial.restrictTotalDegree (Fin n) F m` cut out by the vanishing of all Hasse derivatives
`(MvPolynomial.hasseDeriv γ Q)(y) = 0` of order `γ` satisfying `m + q * γ.degree < B y`.

By slicing along the hyperplanes `X₀ = a` (`a ∈ F`) via `MvPolynomial.finSuccEquiv` and peeling
factors `X₀ - C a`, we establish a one-step codimension recurrence (`hasseJetCodim_succ_ge`),
sum it across all degrees `m < N` and across all `q` parallel hyperplanes in `F`
(`sumHasseJetCodim_succ_ge_sum_univ`), and deduce by induction on `n` the quantitative lower bound
`sum_pow_sub_le_sumHasseJetCodim`:
`∑ y, (B y - n * q) ^ (n + 1) ≤ 2 ^ n * (n + 1)! * q ^ n * sumHasseJetCodim N B`.

## Main declarations

- `FiniteFieldIncidence.boundedHasseJetSubmodule`,
  `FiniteFieldIncidence.boundedHasseJetSubmodule_def`,
  `FiniteFieldIncidence.mem_boundedHasseJetSubmodule_iff`: bounded-degree Hasse-jet vanishing
  submodule.
- `FiniteFieldIncidence.hasseJetCodim`, `FiniteFieldIncidence.hasseJetCodim_def`,
  `FiniteFieldIncidence.hasseJetCodim_mono`, `FiniteFieldIncidence.hasseJetCodim_eq_zero_of_le`,
  `FiniteFieldIncidence.hasseJetCodim_zero_vars_eq_one`: codimension in
  `MvPolynomial.restrictTotalDegree (Fin n) F m` and basic properties.
- `FiniteFieldIncidence.peelJetBudget`, `FiniteFieldIncidence.peelJetBudget_def`,
  `FiniteFieldIncidence.hasseJetCodim_succ_zero_ge`,
  `FiniteFieldIncidence.hasseJetCodim_succ_ge`: hyperplane-slicing codimension recurrence.
- `FiniteFieldIncidence.sumHasseJetCodim`, `FiniteFieldIncidence.sumHasseJetCodim_def`,
  `FiniteFieldIncidence.sumHasseJetCodim_mono`,
  `FiniteFieldIncidence.sumHasseJetCodim_succ_ge_step`,
  `FiniteFieldIncidence.sumHasseJetCodim_succ_ge_sum_univ`: degree-summed codimension and
  full-field hyperplane cycle.
- `FiniteFieldIncidence.sum_pow_sub_le_sumHasseJetCodim`: inductive `(n + 1)`-st power lower bound
  for `sumHasseJetCodim`.

## References

* Thang Pham, Andrea Pinamonti, Dung The Tran, Boqing Xue, *Horizontal Kakeya maximal operators
  in finite Heisenberg groups: Exact exponents and applications*, arXiv:2603.02111 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FiniteFieldIncidence

/-! ### 1. Bounded-degree Hasse-jet vanishing submodules and codimension -/

private lemma moduleFinite_restrictTotalDegree {F : Type*} [Field F] (n m : ℕ) :
    Module.Finite F (MvPolynomial.restrictTotalDegree (Fin n) F m) := by
  classical
  let S : Finset (Fin n →₀ ℕ) :=
    (Finset.range (m + 1)).biUnion fun k ↦ (Finset.univ : Finset (Fin n)).finsuppAntidiag k
  have hmem : ∀ s : {s : Fin n →₀ ℕ // s.degree ≤ m}, s.val ∈ S := by
    intro ⟨s, hs⟩
    rw [Finset.mem_biUnion]
    refine ⟨s.degree, Finset.mem_range.2 (Nat.lt_succ_of_le hs), ?_⟩
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨by rw [Finsupp.degree_eq_sum], fun _ _ ↦ Finset.mem_univ _⟩
  let emb : {s : Fin n →₀ ℕ // s.degree ≤ m} → S := fun s ↦ ⟨s.val, hmem s⟩
  have hemb : Function.Injective emb := fun s₁ s₂ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hfin : Finite {s : Fin n →₀ ℕ // s.degree ≤ m} := Finite.of_injective emb hemb
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin n) F m)

private lemma finrank_map_eq_of_injective {F M₁ M₂ : Type*} [Field F]
    [AddCommGroup M₁] [Module F M₁] [AddCommGroup M₂] [Module F M₂]
    {f : M₁ →ₗ[F] M₂} (hf : Function.Injective f) (U : Submodule F M₁) :
    Module.finrank F (U.map f) = Module.finrank F U := by
  have hinj : Function.Injective (f.domRestrict U) := hf.comp Subtype.val_injective
  have hrng : LinearMap.range (f.domRestrict U) = U.map f := by
    ext x
    simp
  rw [← hrng]
  exact (LinearEquiv.ofInjective (f.domRestrict U) hinj).finrank_eq.symm

/-- The `F`-linear subspace of `MvPolynomial.restrictTotalDegree (Fin n) F m` consisting of
polynomials `Q` whose Hasse derivatives `∂^γ Q` vanish at `y` whenever
`m + Nat.card F * γ.degree < B y`. -/
noncomputable def boundedHasseJetSubmodule {F : Type*} [Field F] {n : ℕ}
    (m : ℕ) (B : (Fin n → F) → ℕ) :
    Submodule F (MvPolynomial.restrictTotalDegree (Fin n) F m) where
  carrier := {Q | ∀ (y : Fin n → F) (γ : Fin n →₀ ℕ),
    m + Nat.card F * γ.degree < B y →
      MvPolynomial.eval y (MvPolynomial.hasseDeriv γ Q.val) = 0}
  add_mem' {Q₁ Q₂} h₁ h₂ y γ hγ := by
    rw [Submodule.coe_add, map_add, map_add, h₁ y γ hγ, h₂ y γ hγ, add_zero]
  zero_mem' y γ _ := by
    rw [ZeroMemClass.coe_zero, map_zero, map_zero]
  smul_mem' c {Q} hQ y γ hγ := by
    rw [SetLike.val_smul, LinearMap.map_smul, MvPolynomial.smul_eq_C_mul, map_mul,
      hQ y γ hγ, mul_zero]

/-- Definitional characterization of the carrier of `boundedHasseJetSubmodule`. -/
theorem boundedHasseJetSubmodule_def {F : Type*} [Field F] {n : ℕ}
    (m : ℕ) (B : (Fin n → F) → ℕ) :
    (boundedHasseJetSubmodule m B : Set (MvPolynomial.restrictTotalDegree (Fin n) F m)) =
      {Q | ∀ (y : Fin n → F) (γ : Fin n →₀ ℕ),
        m + Nat.card F * γ.degree < B y →
          MvPolynomial.eval y (MvPolynomial.hasseDeriv γ Q.val) = 0} :=
  rfl

/-- Membership characterization for `boundedHasseJetSubmodule`. -/
@[simp]
theorem mem_boundedHasseJetSubmodule_iff {F : Type*} [Field F] {n m : ℕ}
    {B : (Fin n → F) → ℕ} {Q : MvPolynomial.restrictTotalDegree (Fin n) F m} :
    Q ∈ boundedHasseJetSubmodule m B ↔
      ∀ (y : Fin n → F) (γ : Fin n →₀ ℕ),
        m + Nat.card F * γ.degree < B y →
          MvPolynomial.eval y (MvPolynomial.hasseDeriv γ Q.val) = 0 :=
  Iff.rfl

/-- Codimension of `boundedHasseJetSubmodule m B` inside
`MvPolynomial.restrictTotalDegree (Fin n) F m`. -/
noncomputable def hasseJetCodim {F : Type*} [Field F] {n : ℕ}
    (m : ℕ) (B : (Fin n → F) → ℕ) : ℕ :=
  Module.finrank F (MvPolynomial.restrictTotalDegree (Fin n) F m) -
    Module.finrank F (boundedHasseJetSubmodule m B)

/-- Definitional characterization of `hasseJetCodim`. -/
theorem hasseJetCodim_def {F : Type*} [Field F] {n : ℕ}
    (m : ℕ) (B : (Fin n → F) → ℕ) :
    hasseJetCodim m B =
      Module.finrank F (MvPolynomial.restrictTotalDegree (Fin n) F m) -
        Module.finrank F (boundedHasseJetSubmodule m B) :=
  rfl

/-- Sum of `hasseJetCodim m B` over degrees `0 ≤ m < N`. -/
noncomputable def sumHasseJetCodim {F : Type*} [Field F] {n : ℕ}
    (N : ℕ) (B : (Fin n → F) → ℕ) : ℕ :=
  ∑ m ∈ Finset.range N, hasseJetCodim m B

/-- Definitional characterization of `sumHasseJetCodim`. -/
theorem sumHasseJetCodim_def {F : Type*} [Field F] {n : ℕ}
    (N : ℕ) (B : (Fin n → F) → ℕ) :
    sumHasseJetCodim N B = ∑ m ∈ Finset.range N, hasseJetCodim m B :=
  rfl

/-- Increasing the point-budget function `B` pointwise can only shrink `boundedHasseJetSubmodule`
and hence increases `hasseJetCodim`. -/
theorem hasseJetCodim_mono {F : Type*} [Field F] {n m : ℕ}
    {B₁ B₂ : (Fin n → F) → ℕ} (hB : ∀ y, B₁ y ≤ B₂ y) :
    hasseJetCodim m B₁ ≤ hasseJetCodim m B₂ := by
  have hfin : Module.Finite F (MvPolynomial.restrictTotalDegree (Fin n) F m) :=
    moduleFinite_restrictTotalDegree n m
  have hsub : boundedHasseJetSubmodule m B₂ ≤ boundedHasseJetSubmodule m B₁ :=
    fun Q hQ y γ hγ ↦ hQ y γ (lt_of_lt_of_le hγ (hB y))
  have hle :
      Module.finrank F (boundedHasseJetSubmodule m B₂) ≤
        Module.finrank F (boundedHasseJetSubmodule m B₁) :=
    Submodule.finrank_mono hsub
  rw [hasseJetCodim_def, hasseJetCodim_def]
  exact Nat.sub_le_sub_left hle _

/-- Pointwise monotonicity of `sumHasseJetCodim` in the budget `B`. -/
theorem sumHasseJetCodim_mono {F : Type*} [Field F] {n N : ℕ}
    {B₁ B₂ : (Fin n → F) → ℕ} (hB : ∀ y, B₁ y ≤ B₂ y) :
    sumHasseJetCodim N B₁ ≤ sumHasseJetCodim N B₂ :=
  Finset.sum_le_sum fun _ _ ↦ hasseJetCodim_mono hB

/-- When `B y ≤ m` everywhere, no Hasse-jet condition is active in degree `m`, so
`hasseJetCodim m B = 0`. -/
theorem hasseJetCodim_eq_zero_of_le {F : Type*} [Field F] {n m : ℕ}
    {B : (Fin n → F) → ℕ} (hm : ∀ y, B y ≤ m) :
    hasseJetCodim m B = 0 := by
  have htop : boundedHasseJetSubmodule m B = ⊤ := by
    rw [eq_top_iff]
    intro Q _ y γ hγ
    exact absurd (lt_of_lt_of_le hγ (hm y)) (by omega)
  rw [hasseJetCodim_def, htop, finrank_top, tsub_self]

/-- In zero variables (`Fin 0`), whenever `m < B Fin.elim0`, only the zero polynomial lies in
`boundedHasseJetSubmodule m B`, so `hasseJetCodim m B = 1`. -/
theorem hasseJetCodim_zero_vars_eq_one {F : Type*} [Field F] {m : ℕ}
    {B : (Fin 0 → F) → ℕ} (hm : m < B Fin.elim0) :
    hasseJetCodim m B = 1 := by
  have hbot : boundedHasseJetSubmodule m B = ⊥ := by
    rw [eq_bot_iff]
    intro Q hQ
    rw [Submodule.mem_bot]
    ext1
    have hev : MvPolynomial.eval Fin.elim0 (MvPolynomial.hasseDeriv 0 Q.val) = 0 :=
      hQ Fin.elim0 0 (by simpa using hm)
    simp only [MvPolynomial.hasseDeriv_zero, LinearMap.id_apply] at hev
    rw [MvPolynomial.eq_C_of_isEmpty Q.val] at hev ⊢
    simp only [MvPolynomial.eval_C] at hev
    simp [hev]
  have hdim : Module.finrank F (MvPolynomial.restrictTotalDegree (Fin 0) F m) = 1 := by
    rw [TauCeti.finrank_restrictTotalDegree]
    simp
  rw [hasseJetCodim_def, hbot, finrank_bot, hdim]

/-! ### 2. Hyperplane slicing in variable `X₀` and one-step codimension recurrence -/

/-- Budget function obtained after peeling one hyperplane `X₀ = a`: the budget drops by
`Nat.card F + 1` on the hyperplane `y 0 = a` and by `1` off the hyperplane. -/
noncomputable def peelJetBudget {F : Type*} {n : ℕ}
    (a : F) (B : (Fin (n + 1) → F) → ℕ) (y : Fin (n + 1) → F) : ℕ := by
  classical
  exact if y 0 = a then B y - (Nat.card F + 1) else B y - 1

/-- Definitional characterization of `peelJetBudget`. -/
theorem peelJetBudget_def {F : Type*} [DecidableEq F] {n : ℕ}
    (a : F) (B : (Fin (n + 1) → F) → ℕ) (y : Fin (n + 1) → F) :
    peelJetBudget a B y =
      if y 0 = a then B y - (Nat.card F + 1) else B y - 1 := by
  rw [peelJetBudget]
  congr

private lemma finSuccEquiv_eval_C_eq_aeval {F : Type*} [Field F] {n : ℕ} (a : F)
    (P : MvPolynomial (Fin (n + 1)) F) :
    (MvPolynomial.finSuccEquiv F n P).eval (MvPolynomial.C a) =
      MvPolynomial.aeval (Fin.cons (MvPolynomial.C a) MvPolynomial.X) P := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq =>
    simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

private noncomputable def restrictEvalZero {F : Type*} [Field F] {n : ℕ} (a : F) (m : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin (n + 1)) F m →ₗ[F]
      MvPolynomial.restrictTotalDegree (Fin n) F m where
  toFun Q :=
    ⟨(MvPolynomial.finSuccEquiv F n Q.val).eval (MvPolynomial.C a), by
      rw [finSuccEquiv_eval_C_eq_aeval]
      refine MvPolynomial.aeval_mem_restrictTotalDegree Q.val (fun i _ ↦ ?_) Q.property
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simp⟩
  map_add' Q₁ Q₂ := by
    ext1
    simp [Submodule.coe_add]
  map_smul' c Q := by
    ext1
    simp [SetLike.val_smul, MvPolynomial.smul_eq_C_mul, finSuccEquiv_eval_C_eq_aeval]

private lemma restrictEvalZero_surjective {F : Type*} [Field F] {n : ℕ} (a : F) (m : ℕ) :
    Function.Surjective (restrictEvalZero (n := n) a m) := by
  intro R
  have hmem :
      MvPolynomial.rename Fin.succ R.val ∈
        MvPolynomial.restrictTotalDegree (Fin (n + 1)) F m := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    exact (MvPolynomial.totalDegree_rename_le Fin.succ R.val).trans
      ((MvPolynomial.mem_restrictTotalDegree (Fin n) m R.val).1 R.property)
  refine ⟨⟨MvPolynomial.rename Fin.succ R.val, hmem⟩, ?_⟩
  ext1
  change (MvPolynomial.finSuccEquiv F n (MvPolynomial.rename Fin.succ R.val)).eval
      (MvPolynomial.C a) = R.val
  rw [finSuccEquiv_eval_C_eq_aeval, MvPolynomial.aeval_rename]
  have hcomp :
      Fin.cons (MvPolynomial.C a) (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F) ∘
        Fin.succ = MvPolynomial.X := by
    funext j
    simp
  rw [hcomp, MvPolynomial.aeval_X_left, AlgHom.id_apply]

private lemma restrictEvalZero_maps_jet {F : Type*} [Field F] {n : ℕ}
    (a : F) (m : ℕ) (B : (Fin (n + 1) → F) → ℕ)
    {Q : MvPolynomial.restrictTotalDegree (Fin (n + 1)) F m}
    (hQ : Q ∈ boundedHasseJetSubmodule m B) :
    restrictEvalZero a m Q ∈
      boundedHasseJetSubmodule m (fun y' ↦ B (Fin.cons a y')) := by
  intro y' γ' hγ'
  change MvPolynomial.eval y'
    (MvPolynomial.hasseDeriv γ'
      ((MvPolynomial.finSuccEquiv F n Q.val).eval (MvPolynomial.C a))) = 0
  have hcons := MvPolynomial.eval_cons_hasseDeriv_cons a y' 0 γ' Q.val
  simp only [Finsupp.single_zero, MvPolynomial.hasseDeriv_zero, LinearMap.id_apply] at hcons
  rw [← hcons]
  apply hQ (Fin.cons a y') (Finsupp.cons 0 γ')
  have hdeg : (Finsupp.cons 0 γ').degree = γ'.degree := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    simp
  rwa [hdeg]

/-- At degree `m = 0`, slicing along `X₀ = a` gives
`hasseJetCodim 0 (B ∘ Fin.cons a) ≤ hasseJetCodim 0 B`. -/
theorem hasseJetCodim_succ_zero_ge {F : Type*} [Field F] {n : ℕ}
    (a : F) (B : (Fin (n + 1) → F) → ℕ) :
    hasseJetCodim 0 (fun y' ↦ B (Fin.cons a y')) ≤ hasseJetCodim 0 B := by
  have hfin₁ : Module.Finite F (MvPolynomial.restrictTotalDegree (Fin (n + 1)) F 0) :=
    moduleFinite_restrictTotalDegree (n + 1) 0
  have hfin₂ : Module.Finite F (MvPolynomial.restrictTotalDegree (Fin n) F 0) :=
    moduleFinite_restrictTotalDegree n 0
  have hinj : Function.Injective (restrictEvalZero (n := n) a 0) := by
    intro Q₁ Q₂ h
    ext1
    have h₁ := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1
      (Nat.eq_zero_of_le_zero ((MvPolynomial.mem_restrictTotalDegree _ 0 Q₁.val).1 Q₁.property))
    have h₂ := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1
      (Nat.eq_zero_of_le_zero ((MvPolynomial.mem_restrictTotalDegree _ 0 Q₂.val).1 Q₂.property))
    have hval := congrArg Subtype.val h
    change (MvPolynomial.finSuccEquiv F n Q₁.val).eval (MvPolynomial.C a) =
      (MvPolynomial.finSuccEquiv F n Q₂.val).eval (MvPolynomial.C a) at hval
    rw [finSuccEquiv_eval_C_eq_aeval, finSuccEquiv_eval_C_eq_aeval,
      h₁, h₂, MvPolynomial.aeval_C, MvPolynomial.aeval_C] at hval
    have hc : Q₁.val.coeff 0 = Q₂.val.coeff 0 := MvPolynomial.C_injective _ _ hval
    rw [h₁, h₂, hc]
  let W := boundedHasseJetSubmodule 0 B
  let W' := boundedHasseJetSubmodule 0 (fun y' ↦ B (Fin.cons a y'))
  have hmap : W.map (restrictEvalZero a 0) ≤ W' := by
    rintro _ ⟨Q, hQ, rfl⟩
    exact restrictEvalZero_maps_jet a 0 B hQ
  have hdim_W : Module.finrank F W ≤ Module.finrank F W' := by
    calc Module.finrank F W
        = Module.finrank F (W.map (restrictEvalZero a 0)) :=
          (finrank_map_eq_of_injective hinj W).symm
      _ ≤ Module.finrank F W' := Submodule.finrank_mono hmap
  have hdim_P :
      Module.finrank F (MvPolynomial.restrictTotalDegree (Fin (n + 1)) F 0) =
        Module.finrank F (MvPolynomial.restrictTotalDegree (Fin n) F 0) := by
    rw [TauCeti.finrank_restrictTotalDegree, TauCeti.finrank_restrictTotalDegree]
    simp
  rw [hasseJetCodim_def, hasseJetCodim_def, hdim_P]
  exact Nat.sub_le_sub_left hdim_W _

private lemma totalDegree_X_zero_mul_ge {F : Type*} [Field F] {n : ℕ}
    {R : MvPolynomial (Fin (n + 1)) F} (hR : R ≠ 0) :
    R.totalDegree + 1 ≤ (MvPolynomial.X 0 * R).totalDegree := by
  classical
  have hne : R.support.Nonempty := MvPolynomial.support_nonempty.2 hR
  obtain ⟨μ, hμ, hsup⟩ := Finset.exists_mem_eq_sup' hne fun d ↦ d.sum fun _ e ↦ e
  have hdegR : R.totalDegree = ∑ i : Fin (n + 1), μ i := by
    rw [MvPolynomial.totalDegree, ← Finset.sup'_eq_sup hne, hsup, Finsupp.sum_fintype]
    intro _
    rfl
  have hcoeff :
      (MvPolynomial.X 0 * R).coeff (Finsupp.single 0 1 + μ) ≠ 0 := by
    rw [MvPolynomial.coeff_X_mul]
    exact MvPolynomial.mem_support_iff.1 hμ
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hcoeff)
  have hsum_add :
      ((Finsupp.single 0 1 + μ).sum fun _ e ↦ e) = (∑ i : Fin (n + 1), μ i) + 1 := by
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    simp only [add_apply, Finset.sum_add_distrib, Fin.sum_univ_succ,
      Finsupp.single_eq_same]
    have htail : (∑ j : Fin n, (Finsupp.single (0 : Fin (n + 1)) 1) j.succ) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)
    rw [htail]
    omega
  rw [hsum_add, ← hdegR] at hle
  exact hle

private lemma totalDegree_X_sub_C_mul_le_iff {F : Type*} [Field F] {n : ℕ} (a : F) (m : ℕ)
    {R : MvPolynomial (Fin (n + 1)) F}
    (h : ((MvPolynomial.X 0 - MvPolynomial.C a) * R).totalDegree ≤ m + 1) :
    R.totalDegree ≤ m := by
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  let b : Fin (n + 1) → F := Fin.cons a 0
  have htR : MvPolynomial.taylor b R ≠ 0 := (MvPolynomial.taylor_eq_zero).not.2 hR
  have htprod :
      MvPolynomial.taylor b ((MvPolynomial.X 0 - MvPolynomial.C a) * R) =
        MvPolynomial.X 0 * MvPolynomial.taylor b R := by
    rw [map_mul, map_sub, MvPolynomial.taylor_X, MvPolynomial.taylor_C]
    simp [b]
  have hdeg1 : (MvPolynomial.taylor b R).totalDegree + 1 ≤
      (MvPolynomial.X 0 * MvPolynomial.taylor b R).totalDegree :=
    totalDegree_X_zero_mul_ge htR
  rw [← htprod, MvPolynomial.totalDegree_taylor, MvPolynomial.totalDegree_taylor] at hdeg1
  omega

private noncomputable def mulSubZero {F : Type*} [Field F] {n : ℕ} (a : F) (m : ℕ) :
    MvPolynomial.restrictTotalDegree (Fin (n + 1)) F m →ₗ[F]
      MvPolynomial.restrictTotalDegree (Fin (n + 1)) F (m + 1) where
  toFun R :=
    ⟨(MvPolynomial.X 0 - MvPolynomial.C a) * R.val, by
      rw [MvPolynomial.mem_restrictTotalDegree]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hlin : (MvPolynomial.X 0 - MvPolynomial.C a :
          MvPolynomial (Fin (n + 1)) F).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · simp
        · simp
      have hR := (MvPolynomial.mem_restrictTotalDegree _ m R.val).1 R.property
      omega⟩
  map_add' R₁ R₂ := by
    ext1
    simp [Submodule.coe_add, mul_add]
  map_smul' c R := by
    ext1
    simp [SetLike.val_smul, MvPolynomial.smul_eq_C_mul]
    ring

private lemma mulSubZero_injective {F : Type*} [Field F] {n : ℕ} (a : F) (m : ℕ) :
    Function.Injective (mulSubZero (n := n) a m) := by
  have hne : (MvPolynomial.X 0 - MvPolynomial.C a : MvPolynomial (Fin (n + 1)) F) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin (n + 1)) F ↦
      p.coeff (Finsupp.single 0 1)) h0
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C] at hc
  intro R₁ R₂ h
  ext1
  exact mul_left_cancel₀ hne (congrArg Subtype.val h)

private lemma range_mulSubZero_eq_ker {F : Type*} [Field F] {n : ℕ} (a : F) (m : ℕ) :
    LinearMap.range (mulSubZero (n := n) a m) =
      LinearMap.ker (restrictEvalZero (n := n) a (m + 1)) := by
  ext Q
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨R, rfl⟩
    ext1
    change (MvPolynomial.finSuccEquiv F n
      ((MvPolynomial.X 0 - MvPolynomial.C a) * R.val)).eval (MvPolynomial.C a) = 0
    rw [finSuccEquiv_eval_C_eq_aeval, map_mul, map_sub]
    simp
  · intro hker
    have hev : (MvPolynomial.finSuccEquiv F n Q.val).eval (MvPolynomial.C a) = 0 :=
      congrArg Subtype.val hker
    have hdvd :
        Polynomial.X - Polynomial.C (MvPolynomial.C a) ∣
          MvPolynomial.finSuccEquiv F n Q.val :=
      Polynomial.dvd_iff_isRoot.2 hev
    obtain ⟨q, hq⟩ := hdvd
    let R₀ : MvPolynomial (Fin (n + 1)) F := (MvPolynomial.finSuccEquiv F n).symm q
    have hQ : Q.val = (MvPolynomial.X 0 - MvPolynomial.C a) * R₀ := by
      apply (MvPolynomial.finSuccEquiv F n).injective
      rw [hq, map_mul, map_sub, MvPolynomial.finSuccEquiv_X_zero,
        AlgEquiv.apply_symm_apply]
      have hC : MvPolynomial.finSuccEquiv F n (MvPolynomial.C a) =
          Polynomial.C (MvPolynomial.C a) := by
        simp [MvPolynomial.finSuccEquiv_apply]
      rw [hC]
    have hdegR : R₀.totalDegree ≤ m := by
      apply totalDegree_X_sub_C_mul_le_iff a m
      rw [← hQ]
      exact (MvPolynomial.mem_restrictTotalDegree _ (m + 1) Q.val).1 Q.property
    refine ⟨⟨R₀, (MvPolynomial.mem_restrictTotalDegree _ m R₀).2 hdegR⟩, ?_⟩
    ext1
    exact hQ.symm

private lemma hasseDeriv_X_sub_C_mul {F : Type*} [Field F] {n : ℕ}
    (a : F) (γ : Fin (n + 1) →₀ ℕ) (R : MvPolynomial (Fin (n + 1)) F) :
    MvPolynomial.hasseDeriv γ ((MvPolynomial.X 0 - MvPolynomial.C a) * R) =
      (if γ 0 = 0 then 0 else MvPolynomial.hasseDeriv (γ - Finsupp.single 0 1) R) +
        (MvPolynomial.X 0 - MvPolynomial.C a) * MvPolynomial.hasseDeriv γ R := by
  have hrw :
      (MvPolynomial.X 0 - MvPolynomial.C a) * R =
        R * MvPolynomial.X 0 - MvPolynomial.C a * R := by
    ring
  rw [hrw, map_sub, MvPolynomial.hasseDeriv_mul_X, ← MvPolynomial.smul_eq_C_mul,
    LinearMap.map_smul, MvPolynomial.smul_eq_C_mul]
  ring

private lemma comap_mulSubZero_le {F : Type*} [Field F] {n : ℕ}
    (a : F) (m : ℕ) (B : (Fin (n + 1) → F) → ℕ) :
    (boundedHasseJetSubmodule (m + 1) B).comap (mulSubZero a m) ≤
      boundedHasseJetSubmodule m (peelJetBudget a B) := by
  classical
  intro R hR y δ hδ
  rw [Submodule.mem_comap] at hR
  by_cases hy : y 0 = a
  · rw [peelJetBudget_def, ite_eq_left_iff.2 fun h ↦ absurd hy h] at hδ
    let γ : Fin (n + 1) →₀ ℕ := δ + Finsupp.single 0 1
    have hγ0 : γ 0 ≠ 0 := by
      simp [γ]
    have hγ_sub : γ - Finsupp.single 0 1 = δ := by
      simp [γ]
    have hγ_deg : (m + 1) + Nat.card F * γ.degree < B y := by
      have hd : γ.degree = δ.degree + 1 := by
        rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
        simp only [γ, add_apply, Finset.sum_add_distrib]
        have hs1 : (∑ i : Fin (n + 1), (Finsupp.single (0 : Fin (n + 1)) 1) i) = 1 := by
          rw [Fin.sum_univ_succ, Finsupp.single_eq_same]
          have htail : (∑ j : Fin n, (Finsupp.single (0 : Fin (n + 1)) 1) j.succ) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)
          rw [htail, add_zero]
        rw [hs1]
      rw [hd, mul_add, mul_one]
      omega
    have hvan := hR y γ hγ_deg
    change MvPolynomial.eval y
      (MvPolynomial.hasseDeriv γ ((MvPolynomial.X 0 - MvPolynomial.C a) * R.val)) = 0 at hvan
    rw [hasseDeriv_X_sub_C_mul, ite_eq_right_iff.2 fun h ↦ absurd h hγ0, hγ_sub,
      map_add, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, hy,
      sub_self, zero_mul, add_zero] at hvan
    exact hvan
  · rw [peelJetBudget_def, ite_eq_right_iff.2 fun h ↦ absurd h hy] at hδ
    have hstrong :
        ∀ (c : ℕ) (η : Fin (n + 1) →₀ ℕ),
          η 0 = c → m + Nat.card F * η.degree < B y - 1 →
            MvPolynomial.eval y (MvPolynomial.hasseDeriv η R.val) = 0 := by
      intro c
      induction c using Nat.strong_induction_on with
      | _ c ih =>
        intro η hηc hηdeg
        have hvan := hR y η (by omega)
        change MvPolynomial.eval y
          (MvPolynomial.hasseDeriv η ((MvPolynomial.X 0 - MvPolynomial.C a) * R.val)) = 0 at hvan
        rw [hasseDeriv_X_sub_C_mul, map_add, map_mul, map_sub,
          MvPolynomial.eval_X, MvPolynomial.eval_C] at hvan
        have hne : y 0 - a ≠ 0 := sub_ne_zero.2 hy
        rcases eq_or_ne (η 0) 0 with h0 | hpos
        · rw [ite_eq_left_iff.2 (fun h ↦ absurd h0 h), map_zero, zero_add] at hvan
          exact (mul_eq_zero.1 hvan).resolve_left hne
        · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hpos)] at hvan
          let η' := η - Finsupp.single 0 1
          have hη'0 : η' 0 < c := by
            simp only [η', Finsupp.tsub_apply, Finsupp.single_eq_same]
            omega
          have hη'deg : m + Nat.card F * η'.degree < B y - 1 := by
            have hle : η'.degree ≤ η.degree := by
              simp only [Finsupp.degree_eq_sum]
              exact Finset.sum_le_sum fun i _ ↦ Nat.sub_le _ _
            exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) m) hηdeg
          have hprev : MvPolynomial.eval y (MvPolynomial.hasseDeriv η' R.val) = 0 :=
            ih (η' 0) hη'0 η' rfl hη'deg
          rw [hprev, zero_add] at hvan
          exact (mul_eq_zero.1 hvan).resolve_left hne
    exact hstrong (δ 0) δ rfl hδ

/-- **One-step hyperplane-slicing codimension recurrence.** For any `a ∈ F`, `m : ℕ`, and
`B : (Fin (n + 1) → F) → ℕ`,
`hasseJetCodim (m + 1) (B ∘ Fin.cons a) + hasseJetCodim m (peelJetBudget a B) ≤
  hasseJetCodim (m + 1) B`. -/
theorem hasseJetCodim_succ_ge {F : Type*} [Field F] {n : ℕ}
    (a : F) (m : ℕ) (B : (Fin (n + 1) → F) → ℕ) :
    hasseJetCodim (m + 1) (fun y' ↦ B (Fin.cons a y')) +
        hasseJetCodim m (peelJetBudget a B) ≤
      hasseJetCodim (m + 1) B := by
  have hfin_top : Module.Finite F (MvPolynomial.restrictTotalDegree (Fin (n + 1)) F (m + 1)) :=
    moduleFinite_restrictTotalDegree (n + 1) (m + 1)
  have hfin_sub : Module.Finite F (MvPolynomial.restrictTotalDegree (Fin (n + 1)) F m) :=
    moduleFinite_restrictTotalDegree (n + 1) m
  have hfin_sl : Module.Finite F (MvPolynomial.restrictTotalDegree (Fin n) F (m + 1)) :=
    moduleFinite_restrictTotalDegree n (m + 1)
  let E := restrictEvalZero (n := n) a (m + 1)
  let M := mulSubZero (n := n) a m
  let W := boundedHasseJetSubmodule (m + 1) B
  let W_sl := boundedHasseJetSubmodule (m + 1) (fun y' ↦ B (Fin.cons a y'))
  let W_peel := boundedHasseJetSubmodule m (peelJetBudget a B)
  have hdim_amb :
      Module.finrank F (MvPolynomial.restrictTotalDegree (Fin (n + 1)) F (m + 1)) =
        Module.finrank F (MvPolynomial.restrictTotalDegree (Fin n) F (m + 1)) +
          Module.finrank F (MvPolynomial.restrictTotalDegree (Fin (n + 1)) F m) := by
    have hrn := E.finrank_range_add_finrank_ker
    have hrE : LinearMap.range E = ⊤ :=
      LinearMap.range_eq_top.2 (restrictEvalZero_surjective a (m + 1))
    have hM_inj :
        Module.finrank F (LinearMap.range M) =
          Module.finrank F (MvPolynomial.restrictTotalDegree (Fin (n + 1)) F m) :=
      (LinearEquiv.ofInjective M (mulSubZero_injective a m)).finrank_eq.symm
    rw [hrE, finrank_top, ← range_mulSubZero_eq_ker a m, hM_inj] at hrn
    exact hrn.symm
  let E_W := E.domRestrict W
  have hrn_W := E_W.finrank_range_add_finrank_ker
  have hrange_le : Module.finrank F (LinearMap.range E_W) ≤ Module.finrank F W_sl := by
    have hsub : LinearMap.range E_W ≤ W_sl := by
      rintro _ ⟨⟨Q, hQ⟩, rfl⟩
      exact restrictEvalZero_maps_jet a (m + 1) B hQ
    exact Submodule.finrank_mono hsub
  have hker_le : Module.finrank F (LinearMap.ker E_W) ≤ Module.finrank F W_peel := by
    have hker_map :
        (LinearMap.ker E_W).map W.subtype ≤ (W.comap M).map M := by
      rintro _ ⟨⟨Q, hQ⟩, hker, rfl⟩
      have hQE : Q ∈ LinearMap.ker E := hker
      rw [← range_mulSubZero_eq_ker a m] at hQE
      obtain ⟨R, rfl⟩ := hQE
      exact ⟨R, hQ, rfl⟩
    have h1 : Module.finrank F (LinearMap.ker E_W) =
        Module.finrank F ((LinearMap.ker E_W).map W.subtype) :=
      (finrank_map_eq_of_injective (Submodule.subtype_injective W) _).symm
    have h2 : Module.finrank F ((W.comap M).map M) = Module.finrank F (W.comap M) :=
      finrank_map_eq_of_injective (mulSubZero_injective a m) _
    calc Module.finrank F (LinearMap.ker E_W)
        = Module.finrank F ((LinearMap.ker E_W).map W.subtype) := h1
      _ ≤ Module.finrank F ((W.comap M).map M) := Submodule.finrank_mono hker_map
      _ = Module.finrank F (W.comap M) := h2
      _ ≤ Module.finrank F W_peel := Submodule.finrank_mono (comap_mulSubZero_le a m B)
  have hW_le : Module.finrank F W ≤ Module.finrank F W_sl + Module.finrank F W_peel := by
    omega
  have hbound_sl :
      Module.finrank F W_sl ≤
        Module.finrank F (MvPolynomial.restrictTotalDegree (Fin n) F (m + 1)) :=
    Submodule.finrank_le W_sl
  have hbound_peel :
      Module.finrank F W_peel ≤
        Module.finrank F (MvPolynomial.restrictTotalDegree (Fin (n + 1)) F m) :=
    Submodule.finrank_le W_peel
  dsimp only [W, W_sl, W_peel] at hW_le hbound_sl hbound_peel
  rw [hasseJetCodim_def, hasseJetCodim_def, hasseJetCodim_def, hdim_amb]
  omega

/-- Summing `hasseJetCodim_succ_ge` across `0 ≤ m < N` when `∀ y, B y ≤ N` preserves the common
upper limit `N`. -/
theorem sumHasseJetCodim_succ_ge_step {F : Type*} [Field F] {n : ℕ}
    (a : F) {N : ℕ} {B : (Fin (n + 1) → F) → ℕ} (hB : ∀ y, B y ≤ N) :
    sumHasseJetCodim N (fun y' ↦ B (Fin.cons a y')) +
        sumHasseJetCodim N (peelJetBudget a B) ≤
      sumHasseJetCodim N B := by
  rcases N with _ | N'
  · simp [sumHasseJetCodim]
  · have hsum_B :
        sumHasseJetCodim (N' + 1) B =
          hasseJetCodim 0 B + ∑ m ∈ Finset.range N', hasseJetCodim (m + 1) B := by
      rw [sumHasseJetCodim_def, Finset.sum_range_succ', add_comm]
    have hsum_sl :
        sumHasseJetCodim (N' + 1) (fun y' ↦ B (Fin.cons a y')) =
          hasseJetCodim 0 (fun y' ↦ B (Fin.cons a y')) +
            ∑ m ∈ Finset.range N',
              hasseJetCodim (m + 1) (fun y' ↦ B (Fin.cons a y')) := by
      rw [sumHasseJetCodim_def, Finset.sum_range_succ', add_comm]
    have htop_zero : hasseJetCodim N' (peelJetBudget a B) = 0 := by
      apply hasseJetCodim_eq_zero_of_le
      intro y
      classical
      rw [peelJetBudget_def]
      have hy := hB y
      split_ifs
      · omega
      · omega
    have hsum_peel :
        sumHasseJetCodim (N' + 1) (peelJetBudget a B) =
          ∑ m ∈ Finset.range N', hasseJetCodim m (peelJetBudget a B) := by
      rw [sumHasseJetCodim_def, Finset.sum_range_succ, htop_zero, add_zero]
    have h0 := hasseJetCodim_succ_zero_ge a B
    have hstep :
        (∑ m ∈ Finset.range N', hasseJetCodim (m + 1) (fun y' ↦ B (Fin.cons a y'))) +
            (∑ m ∈ Finset.range N', hasseJetCodim m (peelJetBudget a B)) ≤
          ∑ m ∈ Finset.range N', hasseJetCodim (m + 1) B := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun m _ ↦ hasseJetCodim_succ_ge a m B
    rw [hsum_B, hsum_sl, hsum_peel]
    omega

/-! ### 3. Full-field hyperplane cycle and inductive power lower bound -/

private noncomputable def peelListBudget {F : Type*} {n : ℕ} :
    List F → ((Fin (n + 1) → F) → ℕ) → ((Fin (n + 1) → F) → ℕ)
  | [], B => B
  | a :: L, B => peelListBudget L (peelJetBudget a B)

private lemma peelListBudget_eq {F : Type*} [DecidableEq F] {n : ℕ} (L : List F)
    (B : (Fin (n + 1) → F) → ℕ) (y : Fin (n + 1) → F) :
    peelListBudget L B y = B y - (L.length + Nat.card F * L.count (y 0)) := by
  induction L generalizing B with
  | nil =>
    simp [peelListBudget]
  | cons a L ih =>
    rw [peelListBudget, ih, peelJetBudget_def, List.length_cons]
    by_cases hya : y 0 = a
    · rw [hya, ite_eq_left_iff.2 (fun h ↦ absurd rfl h), List.count_cons_self,
        mul_add, mul_one]
      omega
    · have hcnt : (a :: L).count (y 0) = L.count (y 0) :=
        List.count_cons_of_ne (Ne.symm hya)
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hya), hcnt]
      omega

private lemma sumHasseJetCodim_peelList {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (L : List F) (hnd : L.Nodup) {N : ℕ} {B : (Fin (n + 1) → F) → ℕ}
    (hB : ∀ y, B y ≤ N) :
    (∑ a ∈ L.toFinset,
        sumHasseJetCodim N (fun y' ↦ B (Fin.cons a y') - L.length)) +
      sumHasseJetCodim N (peelListBudget L B) ≤
      sumHasseJetCodim N B := by
  induction L generalizing B with
  | nil =>
    simp [peelListBudget]
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨haL, hndL⟩
    have hB_peel : ∀ y, peelJetBudget a B y ≤ N := by
      intro y
      rw [peelJetBudget_def]
      have hy := hB y
      split_ifs
      · omega
      · omega
    have h1 := sumHasseJetCodim_succ_ge_step a hB
    have h2 := ih hndL hB_peel
    have ha_mono :
        sumHasseJetCodim N (fun y' ↦ B (Fin.cons a y') - (a :: L).length) ≤
          sumHasseJetCodim N (fun y' ↦ B (Fin.cons a y')) :=
      sumHasseJetCodim_mono fun _ ↦ Nat.sub_le _ _
    have hrest :
        ∑ b ∈ L.toFinset,
            sumHasseJetCodim N (fun y' ↦ B (Fin.cons b y') - (a :: L).length) ≤
          ∑ b ∈ L.toFinset,
            sumHasseJetCodim N (fun y' ↦ peelJetBudget a B (Fin.cons b y') - L.length) := by
      refine Finset.sum_le_sum fun b hb ↦ sumHasseJetCodim_mono fun y' ↦ ?_
      have hba : b ≠ a := by
        intro rfl
        exact haL (List.mem_toFinset.1 hb)
      rw [peelJetBudget_def]
      simp only [Fin.cons_zero, hba, ↓reduceIte, List.length_cons]
      omega
    have ha_notMem : a ∉ L.toFinset := by
      rwa [List.mem_toFinset]
    rw [List.toFinset_cons, Finset.sum_insert ha_notMem, peelListBudget]
    omega

/-- Cycling `sumHasseJetCodim_succ_ge_step` across all `q = Nat.card F` hyperplanes `X₀ = a`
(`a ∈ F`) yields
`(∑ a, sumHasseJetCodim N (fun y' ↦ B (Fin.cons a y') - q)) +
  sumHasseJetCodim N (fun y ↦ B y - 2 * q) ≤ sumHasseJetCodim N B`. -/
theorem sumHasseJetCodim_succ_ge_sum_univ {F : Type*} [Field F] [Fintype F]
    {n N : ℕ} {B : (Fin (n + 1) → F) → ℕ} (hB : ∀ y, B y ≤ N) :
    (∑ a : F, sumHasseJetCodim N (fun y' ↦ B (Fin.cons a y') - Nat.card F)) +
        sumHasseJetCodim N (fun y ↦ B y - 2 * Nat.card F) ≤
      sumHasseJetCodim N B := by
  classical
  let L : List F := (Finset.univ : Finset F).toList
  have hnd : L.Nodup := Finset.nodup_toList _
  have htf : L.toFinset = Finset.univ := by
    ext x
    simp [L]
  have hlen : L.length = Nat.card F := by
    rw [Finset.length_toList, Finset.card_univ, Nat.card_eq_fintype_card]
  have hpeel : peelListBudget L B = fun y ↦ B y - 2 * Nat.card F := by
    funext y
    rw [peelListBudget_eq, hlen]
    have hmem : y 0 ∈ L := Finset.mem_toList.2 (Finset.mem_univ _)
    have hcnt : L.count (y 0) = 1 := List.count_eq_one_of_mem hnd hmem
    rw [hcnt, mul_one, two_mul]
  have hmain := sumHasseJetCodim_peelList L hnd hB
  rwa [htf, hlen, hpeel] at hmain

private lemma add_pow_le_pow_add_mul (b h m : ℕ) :
    (b + h) ^ (m + 1) ≤ b ^ (m + 1) + h * (m + 1) * (b + h) ^ m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hstep1 :
        (b + h) ^ (m + 2) ≤ (b ^ (m + 1) + h * (m + 1) * (b + h) ^ m) * b +
          (b + h) ^ (m + 1) * h := by
      calc (b + h) ^ (m + 2)
          = (b + h) ^ (m + 1) * b + (b + h) ^ (m + 1) * h := by ring
        _ ≤ (b ^ (m + 1) + h * (m + 1) * (b + h) ^ m) * b + (b + h) ^ (m + 1) * h :=
          Nat.add_le_add_right (Nat.mul_le_mul_right b ih) _
    have hstep2 :
        (b + h) ^ m * b ≤ (b + h) ^ (m + 1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.le_add_right b h)
    calc (b + h) ^ (m + 2)
        ≤ (b ^ (m + 1) + h * (m + 1) * (b + h) ^ m) * b + (b + h) ^ (m + 1) * h := hstep1
      _ = b ^ (m + 2) + h * (m + 1) * ((b + h) ^ m * b) + h * (b + h) ^ (m + 1) := by ring
      _ ≤ b ^ (m + 2) + h * (m + 1) * (b + h) ^ (m + 1) + h * (b + h) ^ (m + 1) := by
          gcongr
      _ = b ^ (m + 2) + h * (m + 2) * (b + h) ^ (m + 1) := by ring

private lemma pow_le_sub_pow_add_mul (x h m : ℕ) :
    x ^ (m + 1) ≤ (x - h) ^ (m + 1) + h * (m + 1) * x ^ m := by
  by_cases hxh : h ≤ x
  · have heq : x - h + h = x := Nat.sub_add_cancel hxh
    have h1 := add_pow_le_pow_add_mul (x - h) h m
    rwa [heq] at h1
  · have hle : x ≤ h * (m + 1) := by
      calc x ≤ h := le_of_not_ge hxh
        _ = h * 1 := (mul_one h).symm
        _ ≤ h * (m + 1) := Nat.mul_le_mul_left h (Nat.succ_pos m)
    calc x ^ (m + 1)
        = x * x ^ m := by rw [pow_succ, mul_comm]
      _ ≤ (h * (m + 1)) * x ^ m := Nat.mul_le_mul_right _ hle
      _ ≤ (x - h) ^ (m + 1) + h * (m + 1) * x ^ m := Nat.le_add_left _ _

/-- **Quantitative Hasse-jet codimension lower bound.** For any finite field `F` of cardinality
`q = Nat.card F`, any dimension `n : ℕ`, any degree bound `N : ℕ`, and any point-budget
`B : (Fin n → F) → ℕ` with `∀ y, B y ≤ N`,
`∑ y, (B y - n * q) ^ (n + 1) ≤ 2 ^ n * (n + 1)! * q ^ n * sumHasseJetCodim N B`. -/
theorem sum_pow_sub_le_sumHasseJetCodim {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    ∀ {N : ℕ} {B : (Fin n → F) → ℕ}, (∀ y, B y ≤ N) →
      ∑ y : Fin n → F, (B y - n * Nat.card F) ^ (n + 1) ≤
        2 ^ n * (n + 1).factorial * Nat.card F ^ n * sumHasseJetCodim N B := by
  induction n with
  | zero =>
    intro N B hB
    simp only [zero_mul, Nat.sub_zero, zero_add, pow_one, pow_zero, Nat.factorial_one, one_mul]
    have huniq : (∑ y : Fin 0 → F, B y) = B Fin.elim0 := by
      rw [Fintype.sum_unique]
      congr
    rw [huniq, sumHasseJetCodim_def]
    have hsub : Finset.range (B Fin.elim0) ⊆ Finset.range N :=
      Finset.range_mono (hB Fin.elim0)
    calc B Fin.elim0
        = ∑ _m ∈ Finset.range (B Fin.elim0), 1 := by simp
      _ = ∑ m ∈ Finset.range (B Fin.elim0), hasseJetCodim m B :=
          Finset.sum_congr rfl fun m hm ↦
            (hasseJetCodim_zero_vars_eq_one (Finset.mem_range.1 hm)).symm
      _ ≤ ∑ m ∈ Finset.range N, hasseJetCodim m B :=
          Finset.sum_le_sum_of_subset hsub
  | succ n ih =>
    intro N B hB
    let q := Nat.card F
    have hq_pos : 0 < q := by
      dsimp [q]
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos
    suffices hstrong :
        ∀ (K : ℕ) (B' : (Fin (n + 1) → F) → ℕ),
          (∀ y, B' y ≤ K) → K ≤ N →
            ∑ y : Fin (n + 1) → F, (B' y - (n + 1) * q) ^ (n + 2) ≤
              2 ^ (n + 1) * (n + 2).factorial * q ^ (n + 1) * sumHasseJetCodim N B' from
      hstrong N B hB le_rfl
    intro K
    induction K using Nat.strong_induction_on with
    | _ K ihK =>
      intro B' hBK hKN
      rcases eq_or_ne K 0 with rfl | hKpos
      · have h0 : ∀ y, B' y = 0 := fun y ↦ Nat.eq_zero_of_le_zero (hBK y)
        simp [h0]
      · have hBN : ∀ y, B' y ≤ N := fun y ↦ (hBK y).trans hKN
        have hcycle := sumHasseJetCodim_succ_ge_sum_univ hBN
        have hK_lt : K - 2 * q < K := by omega
        have hpeel_K : ∀ y, B' y - 2 * q ≤ K - 2 * q := fun y ↦ Nat.sub_le_sub_right (hBK y) _
        have hrec := ihK (K - 2 * q) hK_lt (fun y ↦ B' y - 2 * q) hpeel_K
          ((Nat.sub_le _ _).trans hKN)
        have hsl :
            ∀ a : F,
              ∑ y' : Fin n → F, (B' (Fin.cons a y') - (n + 1) * q) ^ (n + 1) ≤
                2 ^ n * (n + 1).factorial * q ^ n *
                  sumHasseJetCodim N (fun y' ↦ B' (Fin.cons a y') - q) := by
          intro a
          have hcongr :
              (∑ y' : Fin n → F, (B' (Fin.cons a y') - (n + 1) * q) ^ (n + 1)) =
                ∑ y' : Fin n → F, ((B' (Fin.cons a y') - q) - n * q) ^ (n + 1) := by
            refine Finset.sum_congr rfl fun y' _ ↦ ?_
            congr 1
            rw [Nat.sub_sub]
            congr 1
            ring
          rw [hcongr]
          exact ih fun y' ↦ (Nat.sub_le _ _).trans (hBN _)
        have hsum_cons :
            (∑ y : Fin (n + 1) → F,
                2 * q * (n + 2) * (B' y - (n + 1) * q) ^ (n + 1)) =
              2 * q * (n + 2) *
                ∑ a : F, ∑ y' : Fin n → F,
                  (B' (Fin.cons a y') - (n + 1) * q) ^ (n + 1) := by
          rw [← Finset.mul_sum]
          congr 1
          let e : F × (Fin n → F) ≃ (Fin (n + 1) → F) :=
            { toFun := fun p ↦ Fin.cons p.1 p.2
              invFun := fun y ↦ (y 0, Fin.tail y)
              left_inv := fun ⟨a, y'⟩ ↦ by simp
              right_inv := fun y ↦ Fin.cons_self_tail y }
          rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
          rfl
        have hsum_sl :
            2 * q * (n + 2) *
                (∑ a : F, ∑ y' : Fin n → F,
                  (B' (Fin.cons a y') - (n + 1) * q) ^ (n + 1)) ≤
              2 ^ (n + 1) * (n + 2).factorial * q ^ (n + 1) *
                ∑ a : F, sumHasseJetCodim N (fun y' ↦ B' (Fin.cons a y') - q) := by
          have h1 :
              (∑ a : F, ∑ y' : Fin n → F,
                  (B' (Fin.cons a y') - (n + 1) * q) ^ (n + 1)) ≤
                (2 ^ n * (n + 1).factorial * q ^ n) *
                  ∑ a : F, sumHasseJetCodim N (fun y' ↦ B' (Fin.cons a y') - q) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun a _ ↦ hsl a
          have h2 := Nat.mul_le_mul_left (2 * q * (n + 2)) h1
          refine h2.trans_eq ?_
          rw [Nat.factorial_succ (n + 1)]
          ring
        have hpt :
            ∑ y : Fin (n + 1) → F, (B' y - (n + 1) * q) ^ (n + 2) ≤
              (∑ y : Fin (n + 1) → F, ((B' y - 2 * q) - (n + 1) * q) ^ (n + 2)) +
                ∑ y : Fin (n + 1) → F,
                  2 * q * (n + 2) * (B' y - (n + 1) * q) ^ (n + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun y _ ↦ ?_
          have hcomm : (B' y - 2 * q) - (n + 1) * q = (B' y - (n + 1) * q) - 2 * q := by
            omega
          rw [hcomm]
          exact pow_le_sub_pow_add_mul (B' y - (n + 1) * q) (2 * q) (n + 1)
        have hcomb :
            2 ^ (n + 1) * (n + 2).factorial * q ^ (n + 1) *
                (∑ a : F, sumHasseJetCodim N (fun y' ↦ B' (Fin.cons a y') - q)) +
              2 ^ (n + 1) * (n + 2).factorial * q ^ (n + 1) *
                sumHasseJetCodim N (fun y ↦ B' y - 2 * q) ≤
              2 ^ (n + 1) * (n + 2).factorial * q ^ (n + 1) * sumHasseJetCodim N B' := by
          rw [← mul_add]
          exact Nat.mul_le_mul_left _ hcycle
        calc ∑ y : Fin (n + 1) → F, (B' y - (n + 1) * q) ^ (n + 2)
            ≤ (∑ y : Fin (n + 1) → F, ((B' y - 2 * q) - (n + 1) * q) ^ (n + 2)) +
                ∑ y : Fin (n + 1) → F,
                  2 * q * (n + 2) * (B' y - (n + 1) * q) ^ (n + 1) := hpt
          _ ≤ 2 ^ (n + 1) * (n + 2).factorial * q ^ (n + 1) *
                sumHasseJetCodim N (fun y ↦ B' y - 2 * q) +
              2 ^ (n + 1) * (n + 2).factorial * q ^ (n + 1) *
                ∑ a : F, sumHasseJetCodim N (fun y' ↦ B' (Fin.cons a y') - q) := by
              rw [hsum_cons]
              exact Nat.add_le_add hrec hsum_sl
          _ = 2 ^ (n + 1) * (n + 2).factorial * q ^ (n + 1) *
                (∑ a : F, sumHasseJetCodim N (fun y' ↦ B' (Fin.cons a y') - q)) +
              2 ^ (n + 1) * (n + 2).factorial * q ^ (n + 1) *
                sumHasseJetCodim N (fun y ↦ B' y - 2 * q) := add_comm _ _
          _ ≤ 2 ^ (n + 1) * (n + 2).factorial * q ^ (n + 1) * sumHasseJetCodim N B' := hcomb

end FiniteFieldIncidence
