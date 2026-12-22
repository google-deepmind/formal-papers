/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.Bridge
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Rational Compactification and Bounded Basic Power-Ring Systems

Reduces existentially definable sets of `Real.finiteRestrictedPowerFamily S` on `ℝ^n` via
quantifier-free flattening, Tarski–Seidenberg projection, and the rational diffeomorphism
`t ↦ t / (1 - t^2)` from `(-1, 1)^n` onto `ℝ^n`, into finite unions of projections of bounded basic
power-ring sets inside `(-1, 1)^n × (1/2, 2)^m`, and lifts such finite unions back to existential
definability.

## Main declarations

* `Real.openUnitCube`, `Real.openHalfTwoCube`: the open cubes `(-1, 1)^n` and `(1/2, 2)^m`.
* `Real.compactifyCoord`, `Real.compactifyVec`: rational diffeomorphism `(-1, 1)^n ≃ ℝ^n`.
* `Real.PowerVar`, `Real.evalPowerPoly`, `Real.basicPowerSet`,
  `Real.IsFiniteUnionProjectedBasicPower`: bounded basic power-ring systems.
* `Real.exists_basicPowerSets_compactify_preimage`,
  `Real.isExistentialDefinableIn_of_isFiniteUnionProjectedBasicPower`: bidirectional reduction.
-/

@[expose] public section

open FirstOrder FirstOrder.Language Set MvPolynomial

namespace Real

/-! ### 1. Rational Compactification and Bounded Basic Power-Ring Systems -/

/-- The open unit cube `(-1, 1)^n`. -/
def openUnitCube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i : Fin n, -1 < x i ∧ x i < 1}

lemma openUnitCube_def (n : ℕ) :
    openUnitCube n = {x : Fin n → ℝ | ∀ i : Fin n, -1 < x i ∧ x i < 1} := rfl

@[simp, grind =] lemma mem_openUnitCube_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ openUnitCube n ↔ ∀ i : Fin n, -1 < x i ∧ x i < 1 := Iff.rfl

/-- The open cube `(1/2, 2)^m`. -/
def openHalfTwoCube (m : ℕ) : Set (Fin m → ℝ) :=
  {y | ∀ j : Fin m, (1 / 2 : ℝ) < y j ∧ y j < 2}

lemma openHalfTwoCube_def (m : ℕ) :
    openHalfTwoCube m = {y : Fin m → ℝ | ∀ j : Fin m, (1 / 2 : ℝ) < y j ∧ y j < 2} := rfl

@[simp, grind =] lemma mem_openHalfTwoCube_iff {m : ℕ} {y : Fin m → ℝ} :
    y ∈ openHalfTwoCube m ↔ ∀ j : Fin m, (1 / 2 : ℝ) < y j ∧ y j < 2 := Iff.rfl

/-- Rational diffeomorphism `t ↦ t / (1 - t^2)` from `(-1, 1)` onto `ℝ`. -/
noncomputable def compactifyCoord (t : ℝ) : ℝ := t / (1 - t ^ 2)

lemma compactifyCoord_def (t : ℝ) : compactifyCoord t = t / (1 - t ^ 2) := rfl

private lemma one_sub_sq_pos_of_mem_Ioo {t : ℝ} (ht : -1 < t ∧ t < 1) : 0 < 1 - t ^ 2 := by
  nlinarith

lemma compactifyCoord_bijective_Ioo :
    Set.BijOn compactifyCoord (Set.Ioo (-1 : ℝ) 1) Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun t₁ ht₁ t₂ ht₂ hEq ↦ ?_, fun x _ ↦ ?_⟩
  · have h1 : 0 < 1 - t₁ ^ 2 := one_sub_sq_pos_of_mem_Ioo ht₁
    have h2 : 0 < 1 - t₂ ^ 2 := one_sub_sq_pos_of_mem_Ioo ht₂
    have hcross : t₁ * (1 - t₂ ^ 2) = t₂ * (1 - t₁ ^ 2) := by
      have := (div_eq_div_iff h1.ne' h2.ne').mp hEq; linarith
    have hfac : (t₁ - t₂) * (1 + t₁ * t₂) = 0 := by linarith
    have hpos : 0 < 1 + t₁ * t₂ := by nlinarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos.ne')
  · by_cases hx : x = 0
    · exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp [compactifyCoord, hx]⟩
    · let d : ℝ := Real.sqrt (1 + 4 * x ^ 2)
      have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
      have hd_sq : d ^ 2 = 1 + 4 * x ^ 2 := Real.sq_sqrt (by positivity)
      have hd_gt : 1 < d := by nlinarith [sq_pos_of_ne_zero hx]
      let t : ℝ := 2 * x / (1 + d)
      have hdenom : 0 < 1 + d := by linarith
      have ht_abs : |t| < 1 := by
        rw [abs_div, abs_of_pos hdenom, div_lt_one hdenom, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlt : (2 * |x|) ^ 2 < (1 + d) ^ 2 := by
          have : 4 * x ^ 2 = (2 * |x|) ^ 2 := by rw [mul_pow, sq_abs]; ring
          nlinarith
        nlinarith [abs_nonneg x]
      have ht_mem : t ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp ht_abs
      refine ⟨t, ht_mem, ?_⟩
      have h1mt2 : 1 - t ^ 2 = 2 / (1 + d) := by
        dsimp only [t]
        field_simp [hdenom.ne']
        nlinarith
      rw [compactifyCoord, h1mt2]
      dsimp only [t]
      field_simp [hdenom.ne']

/-- Coordinate-wise rational diffeomorphism `(-1, 1)^n → ℝ^n`. -/
noncomputable def compactifyVec {n : ℕ} (t : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ compactifyCoord (t i)

lemma compactifyVec_def {n : ℕ} (t : Fin n → ℝ) :
    compactifyVec t = fun i ↦ compactifyCoord (t i) := rfl

lemma compactifyVec_bijective {n : ℕ} :
    Set.BijOn (compactifyVec (n := n)) (openUnitCube n) Set.univ := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun t₁ ht₁ t₂ ht₂ hEq ↦ ?_, fun x _ ↦ ?_⟩
  · ext i
    exact compactifyCoord_bijective_Ioo.injOn (ht₁ i) (ht₂ i) (congrFun hEq i)
  · choose t ht htx using fun i ↦ compactifyCoord_bijective_Ioo.surjOn (Set.mem_univ (x i))
    exact ⟨t, ht, funext htx⟩

/-- Variable index type for the power-ring polynomial algebra in `(x, y, y⁻¹, y^{exps})`. -/
abbrev PowerVar (n m s : ℕ) : Type := Fin n ⊕ Fin m ⊕ Fin m ⊕ (Fin m × Fin s)

/-- Evaluation of a polynomial in `PowerVar n m s` at `(x, y)` with `y_j > 0`. -/
noncomputable def evalPowerPoly {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  MvPolynomial.eval
    (Sum.elim x (Sum.elim y (Sum.elim (fun j ↦ (y j)⁻¹) (fun p ↦ (y p.1) ^ (exps p.2))))) P

lemma evalPowerPoly_def {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    evalPowerPoly exps P x y =
      MvPolynomial.eval
        (Sum.elim x (Sum.elim y (Sum.elim (fun j ↦ (y j)⁻¹) (fun p ↦ (y p.1) ^ (exps p.2))))) P :=
  rfl

/-- Evaluation map `P ↦ (x, y) ↦ evalPowerPoly exps P x y` as a ring homomorphism. -/
noncomputable def evalPowerPolyHom {n m s : ℕ} (exps : Fin s → ℝ) (x : Fin n → ℝ)
    (y : Fin m → ℝ) : MvPolynomial (PowerVar n m s) ℝ →+* ℝ :=
  MvPolynomial.eval
    (Sum.elim x (Sum.elim y (Sum.elim (fun j ↦ (y j)⁻¹) (fun p ↦ (y p.1) ^ (exps p.2)))))

@[simp, grind =] lemma evalPowerPolyHom_apply {n m s : ℕ} (exps : Fin s → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (P : MvPolynomial (PowerVar n m s) ℝ) :
    evalPowerPolyHom exps x y P = evalPowerPoly exps P x y := rfl

/-- Bounded basic power-ring set inside `(-1, 1)^n × (1/2, 2)^m`. -/
def basicPowerSet {n m s : ℕ} (exps : Fin s → ℝ)
    (eqs ineqs : Finset (MvPolynomial (PowerVar n m s) ℝ)) :
    Set ((Fin n → ℝ) × (Fin m → ℝ)) :=
  {p | p.1 ∈ openUnitCube n ∧ p.2 ∈ openHalfTwoCube m ∧
    (∀ f ∈ eqs, evalPowerPoly exps f p.1 p.2 = 0) ∧
    (∀ g ∈ ineqs, 0 < evalPowerPoly exps g p.1 p.2)}

lemma basicPowerSet_def {n m s : ℕ} (exps : Fin s → ℝ)
    (eqs ineqs : Finset (MvPolynomial (PowerVar n m s) ℝ)) :
    basicPowerSet exps eqs ineqs =
      {p | p.1 ∈ openUnitCube n ∧ p.2 ∈ openHalfTwoCube m ∧
        (∀ f ∈ eqs, evalPowerPoly exps f p.1 p.2 = 0) ∧
        (∀ g ∈ ineqs, 0 < evalPowerPoly exps g p.1 p.2)} := rfl

/-- A subset of `(-1, 1)^n` is a projected basic power set if it is a finite union of projections
of `basicPowerSet`s. -/
def IsFiniteUnionProjectedBasicPower {n s : ℕ} (exps : Fin s → ℝ) (E : Set (Fin n → ℝ)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℕ)
    (eqs ineqs : ∀ a : ι, Finset (MvPolynomial (PowerVar n (m a) s) ℝ)),
    E = ⋃ a : ι, Prod.fst '' basicPowerSet exps (eqs a) (ineqs a)

lemma isFiniteUnionProjectedBasicPower_def {n s : ℕ} (exps : Fin s → ℝ) (E : Set (Fin n → ℝ)) :
    IsFiniteUnionProjectedBasicPower exps E =
      (∃ (ι : Type) (_ : Fintype ι) (m : ι → ℕ)
        (eqs ineqs : ∀ a : ι, Finset (MvPolynomial (PowerVar n (m a) s) ℝ)),
        E = ⋃ a : ι, Prod.fst '' basicPowerSet exps (eqs a) (ineqs a)) := rfl

lemma isExistentialDefinableIn_of_basicPowerSet {n m s : ℕ} (exps : Fin s → ℝ)
    (eqs ineqs : Finset (MvPolynomial (PowerVar n m s) ℝ)) :
    IsExistentialDefinableIn (finiteRestrictedPowerFamily (Finset.univ.image exps))
      (compactifyVec '' (Prod.fst '' basicPowerSet exps eqs ineqs)) := by
  classical
  let S : Finset ℝ := Finset.univ.image exps
  let F : Real.FunctionFamily := finiteRestrictedPowerFamily S
  let M : ℕ := n + (m + m)
  let idxX (i : Fin n) : Fin (n + M) := Fin.castAdd M i
  let idxT (i : Fin n) : Fin (n + M) := Fin.natAdd n (Fin.castAdd (m + m) i)
  let idxY (j : Fin m) : Fin (n + M) := Fin.natAdd n (Fin.natAdd n (Fin.castAdd m j))
  let idxV (j : Fin m) : Fin (n + M) := Fin.natAdd n (Fin.natAdd n (Fin.natAdd m j))
  have hpow_term : ∀ (j : Fin m) (l : Fin s),
      IsTermFun F (fun z : Fin (n + M) → ℝ ↦ restrictedPowerUnaryFun (exps l) ![z (idxY j)]) := by
    intro j l
    exact IsTermFun.apply (restrictedPowerUnaryFun (exps l))
      (mem_unaryFunctionFamily_one_iff.mpr
        ⟨exps l, Finset.mem_coe.mpr (Finset.mem_image_of_mem exps (Finset.mem_univ l)), rfl⟩)
      ![fun z ↦ z (idxY j)] fun u ↦ by fin_cases u; exact IsTermFun.proj (idxY j)
  have heval_term : ∀ P : MvPolynomial (PowerVar n m s) ℝ,
      IsTermFun F (fun z : Fin (n + M) → ℝ ↦
        MvPolynomial.eval (Sum.elim (fun i ↦ z (idxT i))
          (Sum.elim (fun j ↦ z (idxY j))
            (Sum.elim (fun j ↦ z (idxV j))
              (fun p ↦ restrictedPowerUnaryFun (exps p.2) ![z (idxY p.1)])))) P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r => simpa only [eval_C] using IsTermFun.const r
    | add p q ihp ihq => simpa only [map_add] using ihp.add ihq
    | mul_X p v ihp =>
      simp only [map_mul, eval_X]
      refine ihp.mul ?_
      rcases v with i | j | j | ⟨j, l⟩
      · exact IsTermFun.proj (idxT i)
      · exact IsTermFun.proj (idxY j)
      · exact IsTermFun.proj (idxV j)
      · exact hpow_term j l
  let A_box : Set (Fin (n + M) → ℝ) :=
    (⋂ i : Fin n, {z | (-1 : ℝ) < z (idxT i)} ∩ {z | z (idxT i) < 1} ∩
      {z | z (idxX i) * (1 - z (idxT i) * z (idxT i)) = z (idxT i)}) ∩
    (⋂ j : Fin m, {z | (1 / 2 : ℝ) < z (idxY j)} ∩ {z | z (idxY j) < 2} ∩
      {z | z (idxY j) * z (idxV j) = 1})
  let evalZ (P : MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + M) → ℝ) : ℝ :=
    MvPolynomial.eval (Sum.elim (fun i ↦ z (idxT i))
      (Sum.elim (fun j ↦ z (idxY j))
        (Sum.elim (fun j ↦ z (idxV j))
          (fun p ↦ restrictedPowerUnaryFun (exps p.2) ![z (idxY p.1)])))) P
  let A_eq : Set (Fin (n + M) → ℝ) := ⋂ f ∈ eqs, {z | evalZ f z = 0}
  let A_ineq : Set (Fin (n + M) → ℝ) := ⋂ g ∈ ineqs, {z | 0 < evalZ g z}
  have hQF_finset : ∀ {ι : Type} (s₀ : Finset ι) (P : ι → Set (Fin (n + M) → ℝ)),
      (∀ i ∈ s₀, IsQFDefinableIn F (P i)) → IsQFDefinableIn F (⋂ i ∈ s₀, P i) := by
    intro ι s₀ P hP
    induction s₀ using Finset.induction_on with
    | empty => exact IsQFDefinableIn.univ.of_eq (by ext; simp)
    | @insert a s₁ _ ih =>
      have h1 : IsQFDefinableIn F (P a) := hP a (Finset.mem_insert_self a s₁)
      have h2 : IsQFDefinableIn F (⋂ i ∈ s₁, P i) :=
        ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
      exact (h1.inter h2).of_eq (by ext z; simp)
  have hQF_box : IsQFDefinableIn F A_box := by
    refine IsQFDefinableIn.inter ?_ ?_
    · convert hQF_finset (Finset.univ : Finset (Fin n)) (fun i : Fin n ↦
        {z | (-1 : ℝ) < z (idxT i)} ∩ {z | z (idxT i) < 1} ∩
        {z | z (idxX i) * (1 - z (idxT i) * z (idxT i)) = z (idxT i)}) (fun i _ ↦ ?_) using 1
      · ext z; simp
      · exact ((IsQFDefinableIn.ltLocus (IsTermFun.const (-1)) (IsTermFun.proj (idxT i))).inter
          (IsQFDefinableIn.ltLocus (IsTermFun.proj (idxT i)) (IsTermFun.const 1))).inter
          (IsQFDefinableIn.eqLocus ((IsTermFun.proj (idxX i)).mul
            ((IsTermFun.const 1).add ((IsTermFun.const (-1)).mul
              ((IsTermFun.proj (idxT i)).mul (IsTermFun.proj (idxT i))))))
            (IsTermFun.proj (idxT i)) |>.of_eq (by ext z; simp [sub_eq_add_neg]))
    · convert hQF_finset (Finset.univ : Finset (Fin m)) (fun j : Fin m ↦
        {z | (1 / 2 : ℝ) < z (idxY j)} ∩ {z | z (idxY j) < 2} ∩
        {z | z (idxY j) * z (idxV j) = 1}) (fun j _ ↦ ?_) using 1
      · ext z; simp
      · exact ((IsQFDefinableIn.ltLocus (IsTermFun.const (1 / 2)) (IsTermFun.proj (idxY j))).inter
          (IsQFDefinableIn.ltLocus (IsTermFun.proj (idxY j)) (IsTermFun.const 2))).inter
          (IsQFDefinableIn.eqLocus ((IsTermFun.proj (idxY j)).mul (IsTermFun.proj (idxV j)))
            (IsTermFun.const 1))
  have hQF_eq : IsQFDefinableIn F A_eq :=
    hQF_finset eqs (fun f ↦ {z | evalZ f z = 0}) fun f _ ↦
      IsQFDefinableIn.eqLocus (heval_term f) IsTermFun.zero
  have hQF_ineq : IsQFDefinableIn F A_ineq :=
    hQF_finset ineqs (fun g ↦ {z | 0 < evalZ g z}) fun g _ ↦
      IsQFDefinableIn.ltLocus IsTermFun.zero (heval_term g)
  refine ⟨M, A_box ∩ A_eq ∩ A_ineq, (hQF_box.inter hQF_eq).inter hQF_ineq, ?_⟩
  ext x
  simp only [Set.mem_image, Prod.exists, basicPowerSet, Set.mem_ofPred_eq, Set.mem_inter_iff,
    A_box, A_eq, A_ineq, Set.mem_iInter]
  constructor
  · rintro ⟨t, ⟨t', y, ⟨ht, hy, heqs, hineqs⟩, rfl⟩, rfl⟩
    let w : Fin M → ℝ := Fin.append t' (Fin.append y (fun j ↦ (y j)⁻¹))
    have hwT : ∀ i, Fin.append (compactifyVec t') w (idxT i) = t' i := fun i ↦ by
      simp only [idxT, Fin.append_right, w, Fin.append_left]
    have hwY : ∀ j, Fin.append (compactifyVec t') w (idxY j) = y j := fun j ↦ by
      simp only [idxY, Fin.append_right, w, Fin.append_left]
    have hwV : ∀ j, Fin.append (compactifyVec t') w (idxV j) = (y j)⁻¹ := fun j ↦ by
      simp only [idxV, Fin.append_right, w]
    have hwX : ∀ i, Fin.append (compactifyVec t') w (idxX i) = compactifyCoord (t' i) := fun i ↦ by
      simp only [idxX, Fin.append_left, compactifyVec]
    have hevalZ : ∀ P, evalZ P (Fin.append (compactifyVec t') w) = evalPowerPoly exps P t' y := by
      intro P
      refine congrArg (fun f ↦ MvPolynomial.eval f P) ?_
      ext (i | j | j | ⟨j, l⟩)
      · exact hwT i
      · exact hwY j
      · exact hwV j
      · have hmem : (1 / 2 : ℝ) ≤ y j ∧ y j ≤ 2 := ⟨(hy j).1.le, (hy j).2.le⟩
        simp only [Sum.elim_inr, restrictedPowerUnaryFun_apply, Matrix.cons_val_zero, hwY, hmem,
          and_self, ↓reduceIte]
    refine ⟨w, ⟨⟨fun i ↦ ⟨⟨?_, ?_⟩, ?_⟩, fun j ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩, fun f hf ↦ ?_⟩, fun g hg ↦ ?_⟩
    · rw [hwT]; exact (ht i).1
    · rw [hwT]; exact (ht i).2
    · rw [hwX, hwT, compactifyCoord]
      have hpos : 0 < 1 - t' i ^ 2 := one_sub_sq_pos_of_mem_Ioo (ht i)
      rw [← sq, div_mul_cancel₀ _ hpos.ne']
    · rw [hwY]; exact (hy j).1
    · rw [hwY]; exact (hy j).2
    · rw [hwY, hwV]; exact mul_inv_cancel₀ (by linarith [(hy j).1])
    · rw [hevalZ]; exact heqs f hf
    · rw [hevalZ]; exact hineqs g hg
  · rintro ⟨w, ⟨⟨hT, hY⟩, heqs⟩, hineqs⟩
    let t : Fin n → ℝ := fun i ↦ Fin.append x w (idxT i)
    let y : Fin m → ℝ := fun j ↦ Fin.append x w (idxY j)
    have ht : t ∈ openUnitCube n := fun i ↦ (hT i).1
    have hy : y ∈ openHalfTwoCube m := fun j ↦ (hY j).1
    have hV : ∀ j, Fin.append x w (idxV j) = (y j)⁻¹ := fun j ↦ by
      have hmul : y j * Fin.append x w (idxV j) = 1 := (hY j).2
      have hy0 : y j ≠ 0 := by linarith [(hy j).1]
      exact mul_left_cancel₀ hy0 (hmul.trans (mul_inv_cancel₀ hy0).symm)
    have hevalZ : ∀ P, evalZ P (Fin.append x w) = evalPowerPoly exps P t y := by
      intro P
      refine congrArg (fun f ↦ MvPolynomial.eval f P) ?_
      ext (i | j | j | ⟨j, l⟩)
      · rfl
      · rfl
      · exact hV j
      · have hmem : (1 / 2 : ℝ) ≤ y j ∧ y j ≤ 2 := ⟨(hy j).1.le, (hy j).2.le⟩
        simp only [Sum.elim_inr, restrictedPowerUnaryFun_apply, Matrix.cons_val_zero]
        change (if (1 / 2 : ℝ) ≤ y j ∧ y j ≤ 2 then (y j) ^ (exps l) else 0) = (y j) ^ (exps l)
        simp only [hmem, and_self, ↓reduceIte]
    refine ⟨t, ⟨t, y, ⟨ht, hy, fun f hf ↦ ?_, fun g hg ↦ ?_⟩, rfl⟩, ?_⟩
    · rw [← hevalZ]; exact heqs f hf
    · rw [← hevalZ]; exact hineqs g hg
    · ext i
      have hmul : x i * (1 - t i * t i) = t i := by
        simpa only [idxX, Fin.append_left] using (hT i).2
      have hpos : 0 < 1 - t i ^ 2 := one_sub_sq_pos_of_mem_Ioo (ht i)
      rw [compactifyVec, compactifyCoord, div_eq_iff hpos.ne']
      linarith [sq (t i)]

/-- Lifting `IsFiniteUnionProjectedBasicPower` back to existential definability in
`finiteRestrictedPowerFamily`. -/
theorem isExistentialDefinableIn_of_isFiniteUnionProjectedBasicPower {n s : ℕ} (exps : Fin s → ℝ)
    {E : Set (Fin n → ℝ)}
    (hE : IsFiniteUnionProjectedBasicPower exps (compactifyVec ⁻¹' E ∩ openUnitCube n)) :
    IsExistentialDefinableIn (finiteRestrictedPowerFamily (Finset.univ.image exps)) E := by
  classical
  rcases hE with ⟨ι, hFin, m, eqs, ineqs, hEq⟩
  have hE_eq :
      E = ⋃ a : ι, compactifyVec '' (Prod.fst '' basicPowerSet exps (eqs a) (ineqs a)) := by
    rw [← Set.image_iUnion, ← hEq]
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · intro hx
      obtain ⟨t, ht, htx⟩ := compactifyVec_bijective.surjOn (Set.mem_univ x)
      exact ⟨t, ⟨htx.symm ▸ hx, ht⟩, htx⟩
    · rintro ⟨t, ⟨hx, _⟩, rfl⟩
      exact hx
  rw [hE_eq]
  have hfin_union : ∀ (s₀ : Finset ι),
      IsExistentialDefinableIn (finiteRestrictedPowerFamily (Finset.univ.image exps))
        (⋃ a ∈ s₀, compactifyVec '' (Prod.fst '' basicPowerSet exps (eqs a) (ineqs a))) := by
    intro s₀
    induction s₀ using Finset.induction_on with
    | empty => exact IsExistentialDefinableIn.empty.of_eq (by ext; simp)
    | @insert a s₁ _ ih =>
      exact ((isExistentialDefinableIn_of_basicPowerSet exps (eqs a) (ineqs a)).union ih).of_eq
        (by ext; simp)
  simpa using hfin_union Finset.univ

/-! ### 2. Quantifier-Free Flattening and Tarski–Seidenberg Reduction -/

private lemma exists_semialgebraic_graph_of_isTermFun_restricted {s n : ℕ} (exps : Fin s → ℝ)
    {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun (finiteRestrictedPowerFamily (Finset.univ.image exps)) f) :
    ∃ (m k : ℕ) (S : Set ((Fin n ⊕ Fin m ⊕ (Fin m × Fin s) ⊕ Fin k ⊕ Unit) → ℝ)),
      TauCeti.IsSemialgebraic S ∧
      ∀ (x : Fin n → ℝ) (val : ℝ),
        val = f x ↔ ∃ (y : Fin m → ℝ) (u : Fin k → ℝ),
          y ∈ openHalfTwoCube m ∧
          Sum.elim x (Sum.elim y (Sum.elim (fun p : Fin m × Fin s ↦ (y p.1) ^ (exps p.2))
            (Sum.elim u (fun _ : Unit ↦ val)))) ∈ S := by
  classical
  induction hf with
  | proj i =>
    let σ := Fin n ⊕ Fin 0 ⊕ (Fin 0 × Fin s) ⊕ Fin 0 ⊕ Unit
    refine ⟨0, 0, {z : σ → ℝ | z (.inr (.inr (.inr (.inr ())))) = z (.inl i)}, ?_, ?_⟩
    · simpa only [eval_X] using
        TauCeti.isSemialgebraic_eval_eq (R := ℝ) (σ := σ)
          (X (.inr (.inr (.inr (.inr ()))))) (X (.inl i))
    · intro x val
      exact ⟨fun h ↦ ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩
  | const r =>
    let σ := Fin n ⊕ Fin 0 ⊕ (Fin 0 × Fin s) ⊕ Fin 0 ⊕ Unit
    refine ⟨0, 0, {z : σ → ℝ | z (.inr (.inr (.inr (.inr ())))) = r}, ?_, ?_⟩
    · simpa only [eval_X, eval_C] using
        TauCeti.isSemialgebraic_eval_eq (R := ℝ) (σ := σ)
          (X (.inr (.inr (.inr (.inr ()))))) (C r)
    · intro x val
      exact ⟨fun h ↦ ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩
  | @add f₁ f₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨m₁, k₁, S₁, hS₁, hiff₁⟩
    rcases ih₂ with ⟨m₂, k₂, S₂, hS₂, hiff₂⟩
    let σ := Fin n ⊕ Fin (m₁ + m₂) ⊕ (Fin (m₁ + m₂) × Fin s) ⊕ Fin (k₁ + k₂ + 2) ⊕ Unit
    let map₁ : (Fin n ⊕ Fin m₁ ⊕ (Fin m₁ × Fin s) ⊕ Fin k₁ ⊕ Unit) → σ
      | .inl i => .inl i
      | .inr (.inl j) => .inr (.inl (Fin.castAdd m₂ j))
      | .inr (.inr (.inl p)) => .inr (.inr (.inl (Fin.castAdd m₂ p.1, p.2)))
      | .inr (.inr (.inr (.inl u))) =>
          .inr (.inr (.inr (.inl (Fin.castAdd 2 (Fin.castAdd k₂ u)))))
      | .inr (.inr (.inr (.inr ()))) =>
          .inr (.inr (.inr (.inl (Fin.natAdd (k₁ + k₂) 0))))
    let map₂ : (Fin n ⊕ Fin m₂ ⊕ (Fin m₂ × Fin s) ⊕ Fin k₂ ⊕ Unit) → σ
      | .inl i => .inl i
      | .inr (.inl j) => .inr (.inl (Fin.natAdd m₁ j))
      | .inr (.inr (.inl p)) => .inr (.inr (.inl (Fin.natAdd m₁ p.1, p.2)))
      | .inr (.inr (.inr (.inl u))) =>
          .inr (.inr (.inr (.inl (Fin.castAdd 2 (Fin.natAdd k₁ u)))))
      | .inr (.inr (.inr (.inr ()))) =>
          .inr (.inr (.inr (.inl (Fin.natAdd (k₁ + k₂) 1))))
    let S : Set (σ → ℝ) := (fun z ↦ z ∘ map₁) ⁻¹' S₁ ∩ (fun z ↦ z ∘ map₂) ⁻¹' S₂ ∩
      {z | z (.inr (.inr (.inr (.inr ())))) =
        z (.inr (.inr (.inr (.inl (Fin.natAdd (k₁ + k₂) 0))))) +
        z (.inr (.inr (.inr (.inl (Fin.natAdd (k₁ + k₂) 1)))))}
    have hS_eq : TauCeti.IsSemialgebraic
        {z : σ → ℝ | z (.inr (.inr (.inr (.inr ())))) =
          z (.inr (.inr (.inr (.inl (Fin.natAdd (k₁ + k₂) 0))))) +
          z (.inr (.inr (.inr (.inl (Fin.natAdd (k₁ + k₂) 1)))))} := by
      convert TauCeti.isSemialgebraic_eval_eq (R := ℝ) (σ := σ)
        (X (.inr (.inr (.inr (.inr ())))))
        (X (.inr (.inr (.inr (.inl (Fin.natAdd (k₁ + k₂) 0))))) +
          X (.inr (.inr (.inr (.inl (Fin.natAdd (k₁ + k₂) 1)))))) using 1
      ext z; simp
    refine ⟨m₁ + m₂, k₁ + k₂ + 2, S,
      ((hS₁.preimage_comp map₁).inter (hS₂.preimage_comp map₂)).inter hS_eq, fun x val ↦ ?_⟩
    constructor
    · rintro rfl
      obtain ⟨y₁, u₁, hy₁, hz₁⟩ := (hiff₁ x (f₁ x)).mp rfl
      obtain ⟨y₂, u₂, hy₂, hz₂⟩ := (hiff₂ x (f₂ x)).mp rfl
      refine ⟨Fin.append y₁ y₂, Fin.append (Fin.append u₁ u₂) ![f₁ x, f₂ x], ?_, ?_⟩
      · intro j
        refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · rw [Fin.append_left]; exact hy₁ j₁
        · rw [Fin.append_right]; exact hy₂ j₂
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · have hc :
              Sum.elim x (Sum.elim (Fin.append y₁ y₂)
                (Sum.elim (fun p ↦ Fin.append y₁ y₂ p.1 ^ exps p.2)
                  (Sum.elim (Fin.append (Fin.append u₁ u₂) ![f₁ x, f₂ x])
                    fun _ : Unit ↦ f₁ x + f₂ x))) ∘ map₁ =
              Sum.elim x (Sum.elim y₁ (Sum.elim (fun p ↦ y₁ p.1 ^ exps p.2)
                (Sum.elim u₁ fun _ : Unit ↦ f₁ x))) := by
            ext (i | j | ⟨j, l⟩ | u | ⟨⟩) <;> simp [map₁]
          simpa only [Set.mem_preimage, hc] using hz₁
        · have hc :
              Sum.elim x (Sum.elim (Fin.append y₁ y₂)
                (Sum.elim (fun p ↦ Fin.append y₁ y₂ p.1 ^ exps p.2)
                  (Sum.elim (Fin.append (Fin.append u₁ u₂) ![f₁ x, f₂ x])
                    fun _ : Unit ↦ f₁ x + f₂ x))) ∘ map₂ =
              Sum.elim x (Sum.elim y₂ (Sum.elim (fun p ↦ y₂ p.1 ^ exps p.2)
                (Sum.elim u₂ fun _ : Unit ↦ f₂ x))) := by
            ext (i | j | ⟨j, l⟩ | u | ⟨⟩) <;> simp [map₂]
          simpa only [Set.mem_preimage, hc] using hz₂
        · simp
    · rintro ⟨y, u, hy, ⟨h1, h2⟩, hadd⟩
      have hv₁ : u (Fin.natAdd (k₁ + k₂) 0) = f₁ x := (hiff₁ x _).mpr
        ⟨y ∘ Fin.castAdd m₂, fun a ↦ u (Fin.castAdd 2 (Fin.castAdd k₂ a)),
          fun j ↦ hy _, by
            have hc :
                Sum.elim x (Sum.elim y (Sum.elim (fun p ↦ y p.1 ^ exps p.2)
                  (Sum.elim u fun _ : Unit ↦ val))) ∘ map₁ =
                Sum.elim x (Sum.elim (y ∘ Fin.castAdd m₂)
                  (Sum.elim (fun p ↦ (y ∘ Fin.castAdd m₂) p.1 ^ exps p.2)
                    (Sum.elim (fun a ↦ u (Fin.castAdd 2 (Fin.castAdd k₂ a)))
                      fun _ : Unit ↦ u (Fin.natAdd (k₁ + k₂) 0)))) := by
              ext (i | j | ⟨j, l⟩ | a | ⟨⟩) <;> simp [map₁]
            simpa only [Set.mem_preimage, hc] using h1⟩
      have hv₂ : u (Fin.natAdd (k₁ + k₂) 1) = f₂ x := (hiff₂ x _).mpr
        ⟨y ∘ Fin.natAdd m₁, fun a ↦ u (Fin.castAdd 2 (Fin.natAdd k₁ a)),
          fun j ↦ hy _, by
            have hc :
                Sum.elim x (Sum.elim y (Sum.elim (fun p ↦ y p.1 ^ exps p.2)
                  (Sum.elim u fun _ : Unit ↦ val))) ∘ map₂ =
                Sum.elim x (Sum.elim (y ∘ Fin.natAdd m₁)
                  (Sum.elim (fun p ↦ (y ∘ Fin.natAdd m₁) p.1 ^ exps p.2)
                    (Sum.elim (fun a ↦ u (Fin.castAdd 2 (Fin.natAdd k₁ a)))
                      fun _ : Unit ↦ u (Fin.natAdd (k₁ + k₂) 1)))) := by
              ext (i | j | ⟨j, l⟩ | a | ⟨⟩) <;> simp [map₂]
            simpa only [Set.mem_preimage, hc] using h2⟩
      simpa [hv₁, hv₂] using hadd
  | @mul f₁ f₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨m₁, k₁, S₁, hS₁, hiff₁⟩
    rcases ih₂ with ⟨m₂, k₂, S₂, hS₂, hiff₂⟩
    let σ := Fin n ⊕ Fin (m₁ + m₂) ⊕ (Fin (m₁ + m₂) × Fin s) ⊕ Fin (k₁ + k₂ + 2) ⊕ Unit
    let map₁ : (Fin n ⊕ Fin m₁ ⊕ (Fin m₁ × Fin s) ⊕ Fin k₁ ⊕ Unit) → σ
      | .inl i => .inl i
      | .inr (.inl j) => .inr (.inl (Fin.castAdd m₂ j))
      | .inr (.inr (.inl p)) => .inr (.inr (.inl (Fin.castAdd m₂ p.1, p.2)))
      | .inr (.inr (.inr (.inl u))) =>
          .inr (.inr (.inr (.inl (Fin.castAdd 2 (Fin.castAdd k₂ u)))))
      | .inr (.inr (.inr (.inr ()))) =>
          .inr (.inr (.inr (.inl (Fin.natAdd (k₁ + k₂) 0))))
    let map₂ : (Fin n ⊕ Fin m₂ ⊕ (Fin m₂ × Fin s) ⊕ Fin k₂ ⊕ Unit) → σ
      | .inl i => .inl i
      | .inr (.inl j) => .inr (.inl (Fin.natAdd m₁ j))
      | .inr (.inr (.inl p)) => .inr (.inr (.inl (Fin.natAdd m₁ p.1, p.2)))
      | .inr (.inr (.inr (.inl u))) =>
          .inr (.inr (.inr (.inl (Fin.castAdd 2 (Fin.natAdd k₁ u)))))
      | .inr (.inr (.inr (.inr ()))) =>
          .inr (.inr (.inr (.inl (Fin.natAdd (k₁ + k₂) 1))))
    let S : Set (σ → ℝ) := (fun z ↦ z ∘ map₁) ⁻¹' S₁ ∩ (fun z ↦ z ∘ map₂) ⁻¹' S₂ ∩
      {z | z (.inr (.inr (.inr (.inr ())))) =
        z (.inr (.inr (.inr (.inl (Fin.natAdd (k₁ + k₂) 0))))) *
        z (.inr (.inr (.inr (.inl (Fin.natAdd (k₁ + k₂) 1)))))}
    have hS_eq : TauCeti.IsSemialgebraic
        {z : σ → ℝ | z (.inr (.inr (.inr (.inr ())))) =
          z (.inr (.inr (.inr (.inl (Fin.natAdd (k₁ + k₂) 0))))) *
          z (.inr (.inr (.inr (.inl (Fin.natAdd (k₁ + k₂) 1)))))} := by
      convert TauCeti.isSemialgebraic_eval_eq (R := ℝ) (σ := σ)
        (X (.inr (.inr (.inr (.inr ())))))
        (X (.inr (.inr (.inr (.inl (Fin.natAdd (k₁ + k₂) 0))))) *
          X (.inr (.inr (.inr (.inl (Fin.natAdd (k₁ + k₂) 1)))))) using 1
      ext z; simp
    refine ⟨m₁ + m₂, k₁ + k₂ + 2, S,
      ((hS₁.preimage_comp map₁).inter (hS₂.preimage_comp map₂)).inter hS_eq, fun x val ↦ ?_⟩
    constructor
    · rintro rfl
      obtain ⟨y₁, u₁, hy₁, hz₁⟩ := (hiff₁ x (f₁ x)).mp rfl
      obtain ⟨y₂, u₂, hy₂, hz₂⟩ := (hiff₂ x (f₂ x)).mp rfl
      refine ⟨Fin.append y₁ y₂, Fin.append (Fin.append u₁ u₂) ![f₁ x, f₂ x], ?_, ?_⟩
      · intro j
        refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · rw [Fin.append_left]; exact hy₁ j₁
        · rw [Fin.append_right]; exact hy₂ j₂
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · have hc :
              Sum.elim x (Sum.elim (Fin.append y₁ y₂)
                (Sum.elim (fun p ↦ Fin.append y₁ y₂ p.1 ^ exps p.2)
                  (Sum.elim (Fin.append (Fin.append u₁ u₂) ![f₁ x, f₂ x])
                    fun _ : Unit ↦ f₁ x * f₂ x))) ∘ map₁ =
              Sum.elim x (Sum.elim y₁ (Sum.elim (fun p ↦ y₁ p.1 ^ exps p.2)
                (Sum.elim u₁ fun _ : Unit ↦ f₁ x))) := by
            ext (i | j | ⟨j, l⟩ | u | ⟨⟩) <;> simp [map₁]
          simpa only [Set.mem_preimage, hc] using hz₁
        · have hc :
              Sum.elim x (Sum.elim (Fin.append y₁ y₂)
                (Sum.elim (fun p ↦ Fin.append y₁ y₂ p.1 ^ exps p.2)
                  (Sum.elim (Fin.append (Fin.append u₁ u₂) ![f₁ x, f₂ x])
                    fun _ : Unit ↦ f₁ x * f₂ x))) ∘ map₂ =
              Sum.elim x (Sum.elim y₂ (Sum.elim (fun p ↦ y₂ p.1 ^ exps p.2)
                (Sum.elim u₂ fun _ : Unit ↦ f₂ x))) := by
            ext (i | j | ⟨j, l⟩ | u | ⟨⟩) <;> simp [map₂]
          simpa only [Set.mem_preimage, hc] using hz₂
        · simp
    · rintro ⟨y, u, hy, ⟨h1, h2⟩, hmul⟩
      have hv₁ : u (Fin.natAdd (k₁ + k₂) 0) = f₁ x := (hiff₁ x _).mpr
        ⟨y ∘ Fin.castAdd m₂, fun a ↦ u (Fin.castAdd 2 (Fin.castAdd k₂ a)),
          fun j ↦ hy _, by
            have hc :
                Sum.elim x (Sum.elim y (Sum.elim (fun p ↦ y p.1 ^ exps p.2)
                  (Sum.elim u fun _ : Unit ↦ val))) ∘ map₁ =
                Sum.elim x (Sum.elim (y ∘ Fin.castAdd m₂)
                  (Sum.elim (fun p ↦ (y ∘ Fin.castAdd m₂) p.1 ^ exps p.2)
                    (Sum.elim (fun a ↦ u (Fin.castAdd 2 (Fin.castAdd k₂ a)))
                      fun _ : Unit ↦ u (Fin.natAdd (k₁ + k₂) 0)))) := by
              ext (i | j | ⟨j, l⟩ | a | ⟨⟩) <;> simp [map₁]
            simpa only [Set.mem_preimage, hc] using h1⟩
      have hv₂ : u (Fin.natAdd (k₁ + k₂) 1) = f₂ x := (hiff₂ x _).mpr
        ⟨y ∘ Fin.natAdd m₁, fun a ↦ u (Fin.castAdd 2 (Fin.natAdd k₁ a)),
          fun j ↦ hy _, by
            have hc :
                Sum.elim x (Sum.elim y (Sum.elim (fun p ↦ y p.1 ^ exps p.2)
                  (Sum.elim u fun _ : Unit ↦ val))) ∘ map₂ =
                Sum.elim x (Sum.elim (y ∘ Fin.natAdd m₁)
                  (Sum.elim (fun p ↦ (y ∘ Fin.natAdd m₁) p.1 ^ exps p.2)
                    (Sum.elim (fun a ↦ u (Fin.castAdd 2 (Fin.natAdd k₁ a)))
                      fun _ : Unit ↦ u (Fin.natAdd (k₁ + k₂) 1)))) := by
              ext (i | j | ⟨j, l⟩ | a | ⟨⟩) <;> simp [map₂]
            simpa only [Set.mem_preimage, hc] using h2⟩
      simpa [hv₁, hv₂] using hmul
  | @apply k g hg args _ ih =>
    rcases k with _ | _ | k
    · exact hg.elim
    · rcases hg with ⟨r, hr, rfl⟩
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
      rcases ih 0 with ⟨m₁, k₁, S₁, hS₁, hiff₁⟩
      let σ := Fin n ⊕ Fin (m₁ + 1) ⊕ (Fin (m₁ + 1) × Fin s) ⊕ Fin (k₁ + 1) ⊕ Unit
      let map₁ : (Fin n ⊕ Fin m₁ ⊕ (Fin m₁ × Fin s) ⊕ Fin k₁ ⊕ Unit) → σ
        | .inl i => .inl i
        | .inr (.inl j) => .inr (.inl (Fin.castAdd 1 j))
        | .inr (.inr (.inl p)) => .inr (.inr (.inl (Fin.castAdd 1 p.1, p.2)))
        | .inr (.inr (.inr (.inl u))) => .inr (.inr (.inr (.inl (Fin.castAdd 1 u))))
        | .inr (.inr (.inr (.inr ()))) => .inr (.inr (.inr (.inl (Fin.natAdd k₁ 0))))
      let vArg : σ := .inr (.inr (.inr (.inl (Fin.natAdd k₁ 0))))
      let vYnew : σ := .inr (.inl (Fin.natAdd m₁ 0))
      let vPow : σ := .inr (.inr (.inl (Fin.natAdd m₁ 0, l)))
      let vVal : σ := .inr (.inr (.inr (.inr ())))
      let S_cases : Set (σ → ℝ) :=
        ({z | z vArg < 1 / 2} ∩ {z | z vVal = 0}) ∪
        ({z | (2 : ℝ) < z vArg} ∩ {z | z vVal = 0}) ∪
        ({z | z vArg = 1 / 2} ∩ {z | z vVal = (1 / 2 : ℝ) ^ (exps l)}) ∪
        ({z | z vArg = 2} ∩ {z | z vVal = (2 : ℝ) ^ (exps l)}) ∪
        ({z | (1 / 2 : ℝ) < z vArg} ∩ {z | z vArg < 2} ∩
          {z | z vYnew = z vArg} ∩ {z | z vVal = z vPow})
      have hS_cases : TauCeti.IsSemialgebraic S_cases := by
        have h1 : TauCeti.IsSemialgebraic {z : σ → ℝ | z vArg < 1 / 2} := by
          simpa only [eval_X, eval_C] using
            TauCeti.isSemialgebraic_eval_lt (R := ℝ) (σ := σ) (X vArg) (C (1 / 2))
        have h2 : TauCeti.IsSemialgebraic {z : σ → ℝ | z vVal = 0} := by
          simpa only [eval_X, eval_C] using
            TauCeti.isSemialgebraic_eval_eq (R := ℝ) (σ := σ) (X vVal) (C 0)
        have h3 : TauCeti.IsSemialgebraic {z : σ → ℝ | (2 : ℝ) < z vArg} := by
          simpa only [eval_X, eval_C] using
            TauCeti.isSemialgebraic_eval_lt (R := ℝ) (σ := σ) (C 2) (X vArg)
        have h4 : TauCeti.IsSemialgebraic {z : σ → ℝ | z vArg = 1 / 2} := by
          simpa only [eval_X, eval_C] using
            TauCeti.isSemialgebraic_eval_eq (R := ℝ) (σ := σ) (X vArg) (C (1 / 2))
        have h5 : TauCeti.IsSemialgebraic {z : σ → ℝ | z vVal = (1 / 2 : ℝ) ^ (exps l)} := by
          simpa only [eval_X, eval_C] using
            TauCeti.isSemialgebraic_eval_eq (R := ℝ) (σ := σ) (X vVal) (C ((1 / 2 : ℝ) ^ (exps l)))
        have h6 : TauCeti.IsSemialgebraic {z : σ → ℝ | z vArg = 2} := by
          simpa only [eval_X, eval_C] using
            TauCeti.isSemialgebraic_eval_eq (R := ℝ) (σ := σ) (X vArg) (C 2)
        have h7 : TauCeti.IsSemialgebraic {z : σ → ℝ | z vVal = (2 : ℝ) ^ (exps l)} := by
          simpa only [eval_X, eval_C] using
            TauCeti.isSemialgebraic_eval_eq (R := ℝ) (σ := σ) (X vVal) (C ((2 : ℝ) ^ (exps l)))
        have h8 : TauCeti.IsSemialgebraic {z : σ → ℝ | (1 / 2 : ℝ) < z vArg} := by
          simpa only [eval_X, eval_C] using
            TauCeti.isSemialgebraic_eval_lt (R := ℝ) (σ := σ) (C (1 / 2)) (X vArg)
        have h9 : TauCeti.IsSemialgebraic {z : σ → ℝ | z vArg < 2} := by
          simpa only [eval_X, eval_C] using
            TauCeti.isSemialgebraic_eval_lt (R := ℝ) (σ := σ) (X vArg) (C 2)
        have h10 : TauCeti.IsSemialgebraic {z : σ → ℝ | z vYnew = z vArg} := by
          simpa only [eval_X] using
            TauCeti.isSemialgebraic_eval_eq (R := ℝ) (σ := σ) (X vYnew) (X vArg)
        have h11 : TauCeti.IsSemialgebraic {z : σ → ℝ | z vVal = z vPow} := by
          simpa only [eval_X] using
            TauCeti.isSemialgebraic_eval_eq (R := ℝ) (σ := σ) (X vVal) (X vPow)
        exact ((((h1.inter h2).union (h3.inter h2)).union (h4.inter h5)).union (h6.inter h7)).union
          (((h8.inter h9).inter h10).inter h11)
      refine ⟨m₁ + 1, k₁ + 1, (fun z ↦ z ∘ map₁) ⁻¹' S₁ ∩ S_cases,
        (hS₁.preimage_comp map₁).inter hS_cases, fun x val ↦ ?_⟩
      constructor
      · rintro rfl
        obtain ⟨y₁, u₁, hy₁, hz₁⟩ := (hiff₁ x (args 0 x)).mp rfl
        let a : ℝ := args 0 x
        let y0 : ℝ := if (1 / 2 : ℝ) < a ∧ a < 2 then a else 1
        have hy0 : (1 / 2 : ℝ) < y0 ∧ y0 < 2 := by
          dsimp only [y0]; split_ifs with h
          · exact h
          · norm_num
        refine ⟨Fin.append y₁ ![y0], Fin.append u₁ ![a], ?_, ?_, ?_⟩
        · intro j
          refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
          · rw [Fin.append_left]; exact hy₁ j₁
          · fin_cases j₂; simpa using hy0
        · have hc :
              Sum.elim x (Sum.elim (Fin.append y₁ ![y0])
                (Sum.elim (fun p ↦ Fin.append y₁ ![y0] p.1 ^ exps p.2)
                  (Sum.elim (Fin.append u₁ ![a])
                    fun _ : Unit ↦ restrictedPowerUnaryFun (exps l) (fun j ↦ args j x)))) ∘ map₁ =
              Sum.elim x (Sum.elim y₁ (Sum.elim (fun p ↦ y₁ p.1 ^ exps p.2)
                (Sum.elim u₁ fun _ : Unit ↦ a))) := by
            ext (i | j | ⟨j, l'⟩ | u | ⟨⟩) <;> simp [map₁]
          simpa only [Set.mem_preimage, hc] using hz₁
        · simp only [S_cases, Set.mem_union, Set.mem_inter_iff]
          dsimp only [σ, Set.mem_ofPred_eq, vArg, vYnew, vPow, vVal]
          simp only [Sum.elim_inr, Sum.elim_inl, Fin.append_right, Matrix.cons_val_zero,
            restrictedPowerUnaryFun_apply]
          rcases lt_trichotomy a (1 / 2) with hlt | heq1 | hgt1
          · left; left; left; left
            refine ⟨hlt, ?_⟩
            split_ifs with h
            · linarith [h.1]
            · rfl
          · left; left; right
            refine ⟨heq1, ?_⟩
            rw [show args 0 x = 1 / 2 from heq1]
            split_ifs with h
            · rfl
            · exfalso; exact h ⟨le_rfl, by norm_num⟩
          · rcases lt_trichotomy a 2 with hlt2 | heq2 | hgt2
            · right
              have hy0_eq : y0 = a := by
                dsimp only [y0]
                split_ifs with h
                · rfl
                · exfalso; exact h ⟨hgt1, hlt2⟩
              refine ⟨⟨⟨hgt1, hlt2⟩, hy0_eq⟩, ?_⟩
              rw [hy0_eq]
              split_ifs with h
              · rfl
              · exfalso; exact h ⟨hgt1.le, hlt2.le⟩
            · left; right
              refine ⟨heq2, ?_⟩
              rw [show args 0 x = 2 from heq2]
              split_ifs with h
              · rfl
              · exfalso; exact h ⟨by norm_num, le_rfl⟩
            · left; left; left; right
              refine ⟨hgt2, ?_⟩
              split_ifs with h
              · linarith [h.2]
              · rfl
      · rintro ⟨y, u, hy, h1, hcases⟩
        have harg : u (Fin.natAdd k₁ 0) = args 0 x := (hiff₁ x _).mpr
          ⟨y ∘ Fin.castAdd 1, u ∘ Fin.castAdd 1, fun j ↦ hy _, by
            have hc :
                Sum.elim x (Sum.elim y (Sum.elim (fun p ↦ y p.1 ^ exps p.2)
                  (Sum.elim u fun _ : Unit ↦ val))) ∘ map₁ =
                Sum.elim x (Sum.elim (y ∘ Fin.castAdd 1)
                  (Sum.elim (fun p ↦ (y ∘ Fin.castAdd 1) p.1 ^ exps p.2)
                    (Sum.elim (u ∘ Fin.castAdd 1) fun _ : Unit ↦ u (Fin.natAdd k₁ 0)))) := by
              ext (i | j | ⟨j, l'⟩ | a | ⟨⟩) <;> simp [map₁]
            simpa only [Set.mem_preimage, hc] using h1⟩
        simp only [S_cases, Set.mem_union, Set.mem_inter_iff] at hcases
        dsimp only [σ, Set.mem_ofPred_eq, vArg, vYnew, vPow, vVal] at hcases
        simp only [Sum.elim_inr, Sum.elim_inl] at hcases
        simp only [restrictedPowerUnaryFun_apply, ← harg]
        rcases hcases with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩)
        · split_ifs with h
          · linarith [h.1]
          · exact h2
        · split_ifs with h
          · linarith [h.2]
          · exact h2
        · rw [h1]
          split_ifs with h
          · exact h2
          · exfalso; exact h ⟨le_rfl, by norm_num⟩
        · rw [h1]
          split_ifs with h
          · exact h2
          · exfalso; exact h ⟨by norm_num, le_rfl⟩
        · split_ifs with h
          · rw [h4, h3]
          · exfalso; exact h ⟨h1.le, h2.le⟩
    · exact hg.elim

private lemma exists_semialgebraic_of_isQFDefinableIn_restricted {s n : ℕ} (exps : Fin s → ℝ)
    {A : Set (Fin n → ℝ)}
    (hA : IsQFDefinableIn (finiteRestrictedPowerFamily (Finset.univ.image exps)) A) :
    ∃ (m k : ℕ) (S : Set ((Fin n ⊕ Fin m ⊕ (Fin m × Fin s) ⊕ Fin k) → ℝ)),
      TauCeti.IsSemialgebraic S ∧
      ∀ x : Fin n → ℝ, x ∈ A ↔ ∃ (y : Fin m → ℝ) (u : Fin k → ℝ),
        y ∈ openHalfTwoCube m ∧
        Sum.elim x
          (Sum.elim y (Sum.elim (fun p : Fin m × Fin s ↦ (y p.1) ^ (exps p.2)) u)) ∈ S := by
  classical
  suffices hTot : ∃ (m k : ℕ) (G P : Set ((Fin n ⊕ Fin m ⊕ (Fin m × Fin s) ⊕ Fin k) → ℝ)),
      TauCeti.IsSemialgebraic G ∧ TauCeti.IsSemialgebraic P ∧
      (∀ x : Fin n → ℝ, ∃ (y : Fin m → ℝ) (u : Fin k → ℝ), y ∈ openHalfTwoCube m ∧
        Sum.elim x (Sum.elim y (Sum.elim (fun p ↦ (y p.1) ^ (exps p.2)) u)) ∈ G) ∧
      (∀ (x : Fin n → ℝ) (y : Fin m → ℝ) (u : Fin k → ℝ), y ∈ openHalfTwoCube m →
        Sum.elim x (Sum.elim y (Sum.elim (fun p ↦ (y p.1) ^ (exps p.2)) u)) ∈ G →
        (x ∈ A ↔ Sum.elim x (Sum.elim y (Sum.elim (fun p ↦ (y p.1) ^ (exps p.2)) u)) ∈ P)) by
    rcases hTot with ⟨m, k, G, P, hG, hP, hex, hdet⟩
    refine ⟨m, k, G ∩ P, hG.inter hP, fun x ↦ ⟨fun hx ↦ ?_, fun ⟨y, u, hy, hGP⟩ ↦
      (hdet x y u hy hGP.1).mpr hGP.2⟩⟩
    obtain ⟨y, u, hy, hGy⟩ := hex x
    exact ⟨y, u, hy, hGy, (hdet x y u hy hGy).mp hx⟩
  induction hA with
  | @sublevel f₁ f₂ hf₁ hf₂ =>
    obtain ⟨m₁, k₁, S₁, hS₁, hiff₁⟩ := exists_semialgebraic_graph_of_isTermFun_restricted exps hf₁
    obtain ⟨m₂, k₂, S₂, hS₂, hiff₂⟩ := exists_semialgebraic_graph_of_isTermFun_restricted exps hf₂
    let σ := Fin n ⊕ Fin (m₁ + m₂) ⊕ (Fin (m₁ + m₂) × Fin s) ⊕ Fin (k₁ + k₂ + 2)
    let map₁ : (Fin n ⊕ Fin m₁ ⊕ (Fin m₁ × Fin s) ⊕ Fin k₁ ⊕ Unit) → σ
      | .inl i => .inl i
      | .inr (.inl j) => .inr (.inl (Fin.castAdd m₂ j))
      | .inr (.inr (.inl p)) => .inr (.inr (.inl (Fin.castAdd m₂ p.1, p.2)))
      | .inr (.inr (.inr (.inl u))) =>
          .inr (.inr (.inr (Fin.castAdd 2 (Fin.castAdd k₂ u))))
      | .inr (.inr (.inr (.inr ()))) => .inr (.inr (.inr (Fin.natAdd (k₁ + k₂) 0)))
    let map₂ : (Fin n ⊕ Fin m₂ ⊕ (Fin m₂ × Fin s) ⊕ Fin k₂ ⊕ Unit) → σ
      | .inl i => .inl i
      | .inr (.inl j) => .inr (.inl (Fin.natAdd m₁ j))
      | .inr (.inr (.inl p)) => .inr (.inr (.inl (Fin.natAdd m₁ p.1, p.2)))
      | .inr (.inr (.inr (.inl u))) =>
          .inr (.inr (.inr (Fin.castAdd 2 (Fin.natAdd k₁ u))))
      | .inr (.inr (.inr (.inr ()))) => .inr (.inr (.inr (Fin.natAdd (k₁ + k₂) 1)))
    have hP_le : TauCeti.IsSemialgebraic
        {z : σ → ℝ | z (.inr (.inr (.inr (Fin.natAdd (k₁ + k₂) 0)))) ≤
          z (.inr (.inr (.inr (Fin.natAdd (k₁ + k₂) 1))))} := by
      simpa only [eval_X] using TauCeti.isSemialgebraic_eval_le (R := ℝ) (σ := σ)
        (X (.inr (.inr (.inr (Fin.natAdd (k₁ + k₂) 0)))))
        (X (.inr (.inr (.inr (Fin.natAdd (k₁ + k₂) 1)))))
    refine ⟨m₁ + m₂, k₁ + k₂ + 2,
      (fun z ↦ z ∘ map₁) ⁻¹' S₁ ∩ (fun z ↦ z ∘ map₂) ⁻¹' S₂,
      {z : σ → ℝ | z (.inr (.inr (.inr (Fin.natAdd (k₁ + k₂) 0)))) ≤
        z (.inr (.inr (.inr (Fin.natAdd (k₁ + k₂) 1))))},
      (hS₁.preimage_comp map₁).inter (hS₂.preimage_comp map₂),
      hP_le, fun x ↦ ?_, fun x y u hy ⟨h1, h2⟩ ↦ ?_⟩
    · obtain ⟨y₁, u₁, hy₁, hz₁⟩ := (hiff₁ x (f₁ x)).mp rfl
      obtain ⟨y₂, u₂, hy₂, hz₂⟩ := (hiff₂ x (f₂ x)).mp rfl
      refine ⟨Fin.append y₁ y₂, Fin.append (Fin.append u₁ u₂) ![f₁ x, f₂ x], ?_, ?_, ?_⟩
      · intro j
        refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · rw [Fin.append_left]; exact hy₁ j₁
        · rw [Fin.append_right]; exact hy₂ j₂
      · have hc :
            Sum.elim x (Sum.elim (Fin.append y₁ y₂)
              (Sum.elim (fun p ↦ Fin.append y₁ y₂ p.1 ^ exps p.2)
                (Fin.append (Fin.append u₁ u₂) ![f₁ x, f₂ x]))) ∘ map₁ =
            Sum.elim x (Sum.elim y₁ (Sum.elim (fun p ↦ y₁ p.1 ^ exps p.2)
              (Sum.elim u₁ fun _ : Unit ↦ f₁ x))) := by
          ext (i | j | ⟨j, l⟩ | a | ⟨⟩) <;> simp [map₁]
        simpa only [Set.mem_preimage, hc] using hz₁
      · have hc :
            Sum.elim x (Sum.elim (Fin.append y₁ y₂)
              (Sum.elim (fun p ↦ Fin.append y₁ y₂ p.1 ^ exps p.2)
                (Fin.append (Fin.append u₁ u₂) ![f₁ x, f₂ x]))) ∘ map₂ =
            Sum.elim x (Sum.elim y₂ (Sum.elim (fun p ↦ y₂ p.1 ^ exps p.2)
              (Sum.elim u₂ fun _ : Unit ↦ f₂ x))) := by
          ext (i | j | ⟨j, l⟩ | a | ⟨⟩) <;> simp [map₂]
        simpa only [Set.mem_preimage, hc] using hz₂
    · have hv₁ : u (Fin.natAdd (k₁ + k₂) 0) = f₁ x := (hiff₁ x _).mpr
        ⟨y ∘ Fin.castAdd m₂, fun a ↦ u (Fin.castAdd 2 (Fin.castAdd k₂ a)), fun j ↦ hy _, by
          have hc :
              Sum.elim x (Sum.elim y (Sum.elim (fun p ↦ y p.1 ^ exps p.2) u)) ∘ map₁ =
              Sum.elim x (Sum.elim (y ∘ Fin.castAdd m₂)
                (Sum.elim (fun p ↦ (y ∘ Fin.castAdd m₂) p.1 ^ exps p.2)
                  (Sum.elim (fun a ↦ u (Fin.castAdd 2 (Fin.castAdd k₂ a)))
                    fun _ : Unit ↦ u (Fin.natAdd (k₁ + k₂) 0)))) := by
            ext (i | j | ⟨j, l⟩ | a | ⟨⟩) <;> simp [map₁]
          simpa only [Set.mem_preimage, hc] using h1⟩
      have hv₂ : u (Fin.natAdd (k₁ + k₂) 1) = f₂ x := (hiff₂ x _).mpr
        ⟨y ∘ Fin.natAdd m₁, fun a ↦ u (Fin.castAdd 2 (Fin.natAdd k₁ a)), fun j ↦ hy _, by
          have hc :
              Sum.elim x (Sum.elim y (Sum.elim (fun p ↦ y p.1 ^ exps p.2) u)) ∘ map₂ =
              Sum.elim x (Sum.elim (y ∘ Fin.natAdd m₁)
                (Sum.elim (fun p ↦ (y ∘ Fin.natAdd m₁) p.1 ^ exps p.2)
                  (Sum.elim (fun a ↦ u (Fin.castAdd 2 (Fin.natAdd k₁ a)))
                    fun _ : Unit ↦ u (Fin.natAdd (k₁ + k₂) 1)))) := by
            ext (i | j | ⟨j, l⟩ | a | ⟨⟩) <;> simp [map₂]
          simpa only [Set.mem_preimage, hc] using h2⟩
      dsimp only [σ, Set.mem_ofPred_eq]
      simp only [mem_basicSublevelSet_iff, Sum.elim_inr, hv₁, hv₂]
  | empty =>
    exact ⟨0, 0, Set.univ, ∅, TauCeti.isSemialgebraic_univ, TauCeti.isSemialgebraic_empty,
      fun _ ↦ ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, trivial⟩, fun _ _ _ _ _ ↦ Iff.rfl⟩
  | univ =>
    exact ⟨0, 0, Set.univ, Set.univ, TauCeti.isSemialgebraic_univ, TauCeti.isSemialgebraic_univ,
      fun _ ↦ ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0, trivial⟩, fun _ _ _ _ _ ↦ Iff.rfl⟩
  | compl _ ih =>
    rcases ih with ⟨m, k, G, P, hG, hP, hex, hdet⟩
    exact ⟨m, k, G, Pᶜ, hG, hP.compl, hex, fun x y u hy hGy ↦ (hdet x y u hy hGy).not⟩
  | union _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨m₁, k₁, G₁, P₁, hG₁, hP₁, hex₁, hdet₁⟩
    rcases ih₂ with ⟨m₂, k₂, G₂, P₂, hG₂, hP₂, hex₂, hdet₂⟩
    let σ := Fin n ⊕ Fin (m₁ + m₂) ⊕ (Fin (m₁ + m₂) × Fin s) ⊕ Fin (k₁ + k₂)
    let map₁ : (Fin n ⊕ Fin m₁ ⊕ (Fin m₁ × Fin s) ⊕ Fin k₁) → σ
      | .inl i => .inl i
      | .inr (.inl j) => .inr (.inl (Fin.castAdd m₂ j))
      | .inr (.inr (.inl p)) => .inr (.inr (.inl (Fin.castAdd m₂ p.1, p.2)))
      | .inr (.inr (.inr u)) => .inr (.inr (.inr (Fin.castAdd k₂ u)))
    let map₂ : (Fin n ⊕ Fin m₂ ⊕ (Fin m₂ × Fin s) ⊕ Fin k₂) → σ
      | .inl i => .inl i
      | .inr (.inl j) => .inr (.inl (Fin.natAdd m₁ j))
      | .inr (.inr (.inl p)) => .inr (.inr (.inl (Fin.natAdd m₁ p.1, p.2)))
      | .inr (.inr (.inr u)) => .inr (.inr (.inr (Fin.natAdd k₁ u)))
    refine ⟨m₁ + m₂, k₁ + k₂,
      (fun z ↦ z ∘ map₁) ⁻¹' G₁ ∩ (fun z ↦ z ∘ map₂) ⁻¹' G₂,
      (fun z ↦ z ∘ map₁) ⁻¹' P₁ ∪ (fun z ↦ z ∘ map₂) ⁻¹' P₂,
      (hG₁.preimage_comp map₁).inter (hG₂.preimage_comp map₂),
      (hP₁.preimage_comp map₁).union (hP₂.preimage_comp map₂), fun x ↦ ?_,
      fun x y u hy ⟨h1, h2⟩ ↦ ?_⟩
    · obtain ⟨y₁, u₁, hy₁, hg₁⟩ := hex₁ x
      obtain ⟨y₂, u₂, hy₂, hg₂⟩ := hex₂ x
      refine ⟨Fin.append y₁ y₂, Fin.append u₁ u₂, ?_, ?_, ?_⟩
      · intro j
        refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · rw [Fin.append_left]; exact hy₁ j₁
        · rw [Fin.append_right]; exact hy₂ j₂
      · have hc :
            Sum.elim x (Sum.elim (Fin.append y₁ y₂)
              (Sum.elim (fun p ↦ Fin.append y₁ y₂ p.1 ^ exps p.2) (Fin.append u₁ u₂))) ∘ map₁ =
            Sum.elim x (Sum.elim y₁ (Sum.elim (fun p ↦ y₁ p.1 ^ exps p.2) u₁)) := by
          ext (i | j | ⟨j, l⟩ | a) <;> simp [map₁]
        simpa only [Set.mem_preimage, hc] using hg₁
      · have hc :
            Sum.elim x (Sum.elim (Fin.append y₁ y₂)
              (Sum.elim (fun p ↦ Fin.append y₁ y₂ p.1 ^ exps p.2) (Fin.append u₁ u₂))) ∘ map₂ =
            Sum.elim x (Sum.elim y₂ (Sum.elim (fun p ↦ y₂ p.1 ^ exps p.2) u₂)) := by
          ext (i | j | ⟨j, l⟩ | a) <;> simp [map₂]
        simpa only [Set.mem_preimage, hc] using hg₂
    · have hc₁ : Sum.elim x (Sum.elim y (Sum.elim (fun p ↦ (y p.1) ^ (exps p.2)) u)) ∘ map₁ =
          Sum.elim x (Sum.elim (y ∘ Fin.castAdd m₂)
            (Sum.elim (fun p ↦ ((y ∘ Fin.castAdd m₂) p.1) ^ (exps p.2)) (u ∘ Fin.castAdd k₂))) := by
        ext (i | j | ⟨j, l⟩ | a) <;> simp [map₁]
      have hc₂ : Sum.elim x (Sum.elim y (Sum.elim (fun p ↦ (y p.1) ^ (exps p.2)) u)) ∘ map₂ =
          Sum.elim x (Sum.elim (y ∘ Fin.natAdd m₁)
            (Sum.elim (fun p ↦ ((y ∘ Fin.natAdd m₁) p.1) ^ (exps p.2)) (u ∘ Fin.natAdd k₁))) := by
        ext (i | j | ⟨j, l⟩ | a) <;> simp [map₂]
      simp only [Set.mem_union, Set.mem_preimage, hc₁, hc₂] at h1 h2 ⊢
      exact or_congr (hdet₁ x _ _ (fun j ↦ hy _) h1) (hdet₂ x _ _ (fun j ↦ hy _) h2)
  | inter _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨m₁, k₁, G₁, P₁, hG₁, hP₁, hex₁, hdet₁⟩
    rcases ih₂ with ⟨m₂, k₂, G₂, P₂, hG₂, hP₂, hex₂, hdet₂⟩
    let σ := Fin n ⊕ Fin (m₁ + m₂) ⊕ (Fin (m₁ + m₂) × Fin s) ⊕ Fin (k₁ + k₂)
    let map₁ : (Fin n ⊕ Fin m₁ ⊕ (Fin m₁ × Fin s) ⊕ Fin k₁) → σ
      | .inl i => .inl i
      | .inr (.inl j) => .inr (.inl (Fin.castAdd m₂ j))
      | .inr (.inr (.inl p)) => .inr (.inr (.inl (Fin.castAdd m₂ p.1, p.2)))
      | .inr (.inr (.inr u)) => .inr (.inr (.inr (Fin.castAdd k₂ u)))
    let map₂ : (Fin n ⊕ Fin m₂ ⊕ (Fin m₂ × Fin s) ⊕ Fin k₂) → σ
      | .inl i => .inl i
      | .inr (.inl j) => .inr (.inl (Fin.natAdd m₁ j))
      | .inr (.inr (.inl p)) => .inr (.inr (.inl (Fin.natAdd m₁ p.1, p.2)))
      | .inr (.inr (.inr u)) => .inr (.inr (.inr (Fin.natAdd k₁ u)))
    refine ⟨m₁ + m₂, k₁ + k₂,
      (fun z ↦ z ∘ map₁) ⁻¹' G₁ ∩ (fun z ↦ z ∘ map₂) ⁻¹' G₂,
      (fun z ↦ z ∘ map₁) ⁻¹' P₁ ∩ (fun z ↦ z ∘ map₂) ⁻¹' P₂,
      (hG₁.preimage_comp map₁).inter (hG₂.preimage_comp map₂),
      (hP₁.preimage_comp map₁).inter (hP₂.preimage_comp map₂), fun x ↦ ?_,
      fun x y u hy ⟨h1, h2⟩ ↦ ?_⟩
    · obtain ⟨y₁, u₁, hy₁, hg₁⟩ := hex₁ x
      obtain ⟨y₂, u₂, hy₂, hg₂⟩ := hex₂ x
      refine ⟨Fin.append y₁ y₂, Fin.append u₁ u₂, ?_, ?_, ?_⟩
      · intro j
        refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
        · rw [Fin.append_left]; exact hy₁ j₁
        · rw [Fin.append_right]; exact hy₂ j₂
      · have hc :
            Sum.elim x (Sum.elim (Fin.append y₁ y₂)
              (Sum.elim (fun p ↦ Fin.append y₁ y₂ p.1 ^ exps p.2) (Fin.append u₁ u₂))) ∘ map₁ =
            Sum.elim x (Sum.elim y₁ (Sum.elim (fun p ↦ y₁ p.1 ^ exps p.2) u₁)) := by
          ext (i | j | ⟨j, l⟩ | a) <;> simp [map₁]
        simpa only [Set.mem_preimage, hc] using hg₁
      · have hc :
            Sum.elim x (Sum.elim (Fin.append y₁ y₂)
              (Sum.elim (fun p ↦ Fin.append y₁ y₂ p.1 ^ exps p.2) (Fin.append u₁ u₂))) ∘ map₂ =
            Sum.elim x (Sum.elim y₂ (Sum.elim (fun p ↦ y₂ p.1 ^ exps p.2) u₂)) := by
          ext (i | j | ⟨j, l⟩ | a) <;> simp [map₂]
        simpa only [Set.mem_preimage, hc] using hg₂
    · have hc₁ : Sum.elim x (Sum.elim y (Sum.elim (fun p ↦ (y p.1) ^ (exps p.2)) u)) ∘ map₁ =
          Sum.elim x (Sum.elim (y ∘ Fin.castAdd m₂)
            (Sum.elim (fun p ↦ ((y ∘ Fin.castAdd m₂) p.1) ^ (exps p.2)) (u ∘ Fin.castAdd k₂))) := by
        ext (i | j | ⟨j, l⟩ | a) <;> simp [map₁]
      have hc₂ : Sum.elim x (Sum.elim y (Sum.elim (fun p ↦ (y p.1) ^ (exps p.2)) u)) ∘ map₂ =
          Sum.elim x (Sum.elim (y ∘ Fin.natAdd m₁)
            (Sum.elim (fun p ↦ ((y ∘ Fin.natAdd m₁) p.1) ^ (exps p.2)) (u ∘ Fin.natAdd k₁))) := by
        ext (i | j | ⟨j, l⟩ | a) <;> simp [map₂]
      simp only [Set.mem_inter_iff, Set.mem_preimage, hc₁, hc₂] at h1 h2 ⊢
      exact and_congr (hdet₁ x _ _ (fun j ↦ hy _) h1) (hdet₂ x _ _ (fun j ↦ hy _) h2)

/-- Clearing denominators of `P(t_i / (1 - t_i^2), y, y^r)` on `(-1, 1)^n` preserves the sign of
`P` everywhere on `(-1, 1)^n × (1/2, 2)^m`. -/
private lemma exists_clearDenom_sign_eq {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (Fin n ⊕ Fin m ⊕ (Fin m × Fin s)) ℝ) :
    ∃ Q : MvPolynomial (PowerVar n m s) ℝ,
      ∀ (t : Fin n → ℝ) (y : Fin m → ℝ), t ∈ openUnitCube n →
        SignType.sign (evalPowerPoly exps Q t y) =
        SignType.sign (MvPolynomial.eval
          (Sum.elim (compactifyVec t)
            (Sum.elim y (fun p : Fin m × Fin s ↦ (y p.1) ^ (exps p.2)))) P) := by
  classical
  let D : ℕ := P.totalDegree
  let denom (i : Fin n) : MvPolynomial (PowerVar n m s) ℝ := 1 - X (.inl i) ^ 2
  let Q : MvPolynomial (PowerVar n m s) ℝ :=
    ∑ d ∈ P.support, C (P.coeff d) *
      (∏ i : Fin n, X (.inl i) ^ (d (.inl i)) * denom i ^ (D - d (.inl i))) *
      (∏ j : Fin m, X (.inr (.inl j)) ^ (d (.inr (.inl j)))) *
      (∏ p : Fin m × Fin s, X (.inr (.inr (.inr p))) ^ (d (.inr (.inr p))))
  refine ⟨Q, fun t y ht ↦ ?_⟩
  have hprod_pos : 0 < ∏ i : Fin n, (1 - t i ^ 2) ^ D :=
    Finset.prod_pos fun i _ ↦ pow_pos (one_sub_sq_pos_of_mem_Ioo (ht i)) D
  have hQ_eq : evalPowerPoly exps Q t y =
      (∏ i : Fin n, (1 - t i ^ 2) ^ D) *
      MvPolynomial.eval
        (Sum.elim (compactifyVec t)
          (Sum.elim y (fun p : Fin m × Fin s ↦ (y p.1) ^ (exps p.2)))) P := by
    rw [MvPolynomial.eval_eq', Finset.mul_sum]
    dsimp only [Q, evalPowerPoly]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdeg_le : ∀ i : Fin n, d (.inl i) ≤ D := fun i ↦ by
      by_cases h0 : d (.inl i) = 0
      · rw [h0]; exact Nat.zero_le _
      · have h1 : d (.inl i) ≤ d.sum fun _ k ↦ k :=
          Finset.single_le_sum (f := fun v ↦ d v) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr h0)
        exact h1.trans (MvPolynomial.le_totalDegree hd)
    simp only [map_mul, map_prod, map_pow, eval_C, eval_X, denom, map_sub, map_one, Sum.elim_inl,
      Sum.elim_inr]
    have hProd : (∏ v : Fin n ⊕ Fin m ⊕ (Fin m × Fin s),
        (Sum.elim (compactifyVec t)
          (Sum.elim y (fun p : Fin m × Fin s ↦ (y p.1) ^ (exps p.2))) v) ^ (d v)) =
        (∏ i : Fin n, (compactifyCoord (t i)) ^ (d (.inl i))) *
        (∏ j : Fin m, (y j) ^ (d (.inr (.inl j)))) *
        (∏ p : Fin m × Fin s, ((y p.1) ^ (exps p.2)) ^ (d (.inr (.inr p)))) := by
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp [compactifyVec, mul_assoc]
    rw [hProd]
    have hX : (∏ i : Fin n, (1 - t i ^ 2) ^ D) *
        (∏ i : Fin n, (compactifyCoord (t i)) ^ (d (.inl i))) =
        ∏ i : Fin n, t i ^ (d (.inl i)) * (1 - t i ^ 2) ^ (D - d (.inl i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hpos : 0 < 1 - t i ^ 2 := one_sub_sq_pos_of_mem_Ioo (ht i)
      rw [compactifyCoord, div_pow, ← pow_sub_mul_pow (1 - t i ^ 2) (hdeg_le i)]
      field_simp [hpos.ne']
    calc
      P.coeff d * (∏ i : Fin n, t i ^ d (.inl i) * (1 - t i ^ 2) ^ (D - d (.inl i))) *
          (∏ j : Fin m, y j ^ d (.inr (.inl j))) *
          (∏ p : Fin m × Fin s, (y p.1 ^ exps p.2) ^ d (.inr (.inr p)))
        = P.coeff d * ((∏ i : Fin n, (1 - t i ^ 2) ^ D) *
            (∏ i : Fin n, (compactifyCoord (t i)) ^ d (.inl i))) *
          (∏ j : Fin m, y j ^ d (.inr (.inl j))) *
          (∏ p : Fin m × Fin s, (y p.1 ^ exps p.2) ^ d (.inr (.inr p))) := by rw [hX]
      _ = (∏ i : Fin n, (1 - t i ^ 2) ^ D) * (P.coeff d *
          ((∏ i : Fin n, (compactifyCoord (t i)) ^ d (.inl i)) *
            (∏ j : Fin m, y j ^ d (.inr (.inl j))) *
            (∏ p : Fin m × Fin s, (y p.1 ^ exps p.2) ^ d (.inr (.inr p))))) := by ring
  rw [hQ_eq, sign_mul, sign_pos hprod_pos, one_mul]

/-- **Flattening + Tarski–Seidenberg + Rational Compactification**: for every existentially
definable set `E ⊆ ℝ^n` in `finiteRestrictedPowerFamily (univ.image exps)`, its pullback under
`compactifyVec` inside `(-1, 1)^n` is a finite union of projections of bounded basic power sets. -/
theorem exists_basicPowerSets_compactify_preimage {n s : ℕ} (exps : Fin s → ℝ)
    {E : Set (Fin n → ℝ)}
    (hE : IsExistentialDefinableIn (finiteRestrictedPowerFamily (Finset.univ.image exps)) E) :
    IsFiniteUnionProjectedBasicPower exps (compactifyVec ⁻¹' E ∩ openUnitCube n) := by
  classical
  rcases hE with ⟨m₀, A, hA, rfl⟩
  obtain ⟨m, k, S, hS, hS_iff⟩ := exists_semialgebraic_of_isQFDefinableIn_restricted exps hA
  let σ₀ := Fin n ⊕ Fin m ⊕ (Fin m × Fin s)
  let σ₁ := Fin m₀ ⊕ Fin k
  let e : (Fin (n + m₀) ⊕ Fin m ⊕ (Fin m × Fin s) ⊕ Fin k) → σ₀ ⊕ σ₁
    | .inl i => Fin.addCases (fun a ↦ .inl (.inl a)) (fun b ↦ .inr (.inl b)) i
    | .inr (.inl j) => .inl (.inr (.inl j))
    | .inr (.inr (.inl p)) => .inl (.inr (.inr p))
    | .inr (.inr (.inr u)) => .inr (.inr u)
  let S' : Set (σ₀ → ℝ) := (fun z ↦ z ∘ Sum.inl) '' ((fun z ↦ z ∘ e) ⁻¹' S)
  have hS' : TauCeti.IsSemialgebraic S' := (hS.preimage_comp e).image_comp_inl
  have hE_iff : ∀ x : Fin n → ℝ,
      (∃ w : Fin m₀ → ℝ, Fin.append x w ∈ A) ↔
      ∃ y : Fin m → ℝ, y ∈ openHalfTwoCube m ∧
        Sum.elim x (Sum.elim y (fun p : Fin m × Fin s ↦ (y p.1) ^ (exps p.2))) ∈ S' := by
    intro x
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨y, u, hy, hzu⟩ := (hS_iff (Fin.append x w)).mp hw
      refine ⟨y, hy, Sum.elim (Sum.elim x (Sum.elim y (fun p ↦ (y p.1) ^ (exps p.2))))
        (Sum.elim w u), ?_, by ext (i | j | p) <;> rfl⟩
      have hc :
          Sum.elim (Sum.elim x (Sum.elim y (fun p ↦ (y p.1) ^ (exps p.2)))) (Sum.elim w u) ∘ e =
          Sum.elim (Fin.append x w) (Sum.elim y (Sum.elim (fun p ↦ (y p.1) ^ (exps p.2)) u)) := by
        ext (i | j | p | a)
        · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp [e]
        · rfl
        · rfl
        · rfl
      simpa only [Set.mem_preimage, hc] using hzu
    · rintro ⟨y, hy, z, hzS, hz_inl⟩
      refine ⟨fun b ↦ z (.inr (.inl b)), (hS_iff _).mpr ⟨y, fun a ↦ z (.inr (.inr a)), hy, ?_⟩⟩
      have hc :
          Sum.elim (Fin.append x fun b ↦ z (.inr (.inl b)))
            (Sum.elim y (Sum.elim (fun p ↦ (y p.1) ^ (exps p.2)) fun a ↦ z (.inr (.inr a)))) =
          z ∘ e := by
        ext (i | j | p | a)
        · refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
          · have := congrFun hz_inl (.inl i₁); simpa [e] using this.symm
          · simp [e]
        · have := congrFun hz_inl (.inr (.inl j)); simpa [e] using this.symm
        · have := congrFun hz_inl (.inr (.inr p)); simpa [e] using this.symm
        · rfl
      simpa only [Set.mem_preimage, ← hc] using hzS
  obtain ⟨r, P, Φ, hS'_eq⟩ := hS'.exists_eq_setOf_sign_eval
  choose Q hQ using fun a : Fin r ↦ exists_clearDenom_sign_eq exps (P a)
  let ι : Type := {ε : Fin r → SignType // Φ ε}
  let eqsOf (ε : ι) : Finset (MvPolynomial (PowerVar n m s) ℝ) :=
    (Finset.univ.filter fun a : Fin r ↦ ε.val a = 0).image Q
  let ineqsOf (ε : ι) : Finset (MvPolynomial (PowerVar n m s) ℝ) :=
    ((Finset.univ.filter fun a : Fin r ↦ ε.val a = 1).image Q) ∪
    ((Finset.univ.filter fun a : Fin r ↦ ε.val a = -1).image fun a ↦ -Q a)
  refine ⟨ι, inferInstance, fun _ ↦ m, eqsOf, ineqsOf, ?_⟩
  ext t
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion,
    Set.mem_image, Prod.exists, basicPowerSet]
  constructor
  · rintro ⟨htE, htCube⟩
    obtain ⟨y, hy, hyS'⟩ := (hE_iff (compactifyVec t)).mp htE
    rw [hS'_eq] at hyS'
    let ε₀ : Fin r → SignType := fun a ↦ SignType.sign (evalPowerPoly exps (Q a) t y)
    have hε₀ : ∀ a, ε₀ a = SignType.sign (MvPolynomial.eval
        (Sum.elim (compactifyVec t) (Sum.elim y (fun p ↦ (y p.1) ^ (exps p.2)))) (P a)) :=
      fun a ↦ hQ a t y htCube
    have hΦ : Φ ε₀ := by
      have hfn : (fun a ↦ SignType.sign (MvPolynomial.eval
          (Sum.elim (compactifyVec t) (Sum.elim y (fun p ↦ (y p.1) ^ (exps p.2)))) (P a))) = ε₀ :=
        funext fun a ↦ (hε₀ a).symm
      rw [← hfn]
      exact hyS'
    refine ⟨⟨ε₀, hΦ⟩, t, y, ⟨htCube, hy, fun f hf ↦ ?_, fun g hg ↦ ?_⟩, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hf
      exact sign_eq_zero_iff.mp (Finset.mem_filter.mp ha).2
    · rcases Finset.mem_union.mp hg with hg₁ | hg₂
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg₁
        exact sign_eq_one_iff.mp (Finset.mem_filter.mp ha).2
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg₂
        have hneg : evalPowerPoly exps (Q a) t y < 0 :=
          sign_eq_neg_one_iff.mp (Finset.mem_filter.mp ha).2
        have : evalPowerPoly exps (-Q a) t y = -evalPowerPoly exps (Q a) t y := by
          simp [evalPowerPoly]
        linarith
  · rintro ⟨⟨ε, hΦ⟩, t, y, ⟨htCube, hy, heqs, hineqs⟩, rfl⟩
    refine ⟨(hE_iff (compactifyVec t)).mpr ⟨y, hy, ?_⟩, htCube⟩
    rw [hS'_eq]
    have hsign_eq : ∀ a : Fin r,
        SignType.sign (MvPolynomial.eval
          (Sum.elim (compactifyVec t) (Sum.elim y (fun p ↦ (y p.1) ^ (exps p.2)))) (P a)) =
        ε a := by
      intro a
      rw [← hQ a t y htCube]
      cases hεa : ε a
      · have h0 : evalPowerPoly exps (Q a) t y = 0 :=
          heqs (Q a) (Finset.mem_image_of_mem Q (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hεa⟩))
        exact sign_eq_zero_iff.mpr h0
      · have hneg : 0 < evalPowerPoly exps (-Q a) t y :=
          hineqs (-Q a) (Finset.mem_union_right _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hεa⟩)))
        have : evalPowerPoly exps (-Q a) t y = -evalPowerPoly exps (Q a) t y := by
          simp [evalPowerPoly]
        exact sign_eq_neg_one_iff.mpr (by linarith)
      · have hpos : 0 < evalPowerPoly exps (Q a) t y :=
          hineqs (Q a) (Finset.mem_union_left _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hεa⟩)))
        exact sign_eq_one_iff.mpr hpos
    change Φ (fun a ↦ SignType.sign (MvPolynomial.eval _ (P a)))
    rw [funext hsign_eq]
    exact hΦ

end Real
