/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AlgebraicIntegers.RealSturm

/-!
# Computable Bounded-Interval Sturm Root Counting and Sign Certification

Computable `List ℚ` left-hand sign engine (`Polynomial.polyDerivSignLeft`,
`Polynomial.polySignVarLeft`) complementing `Polynomial.polyDerivSignRight` and
`Polynomial.polySignVarRight` from `PaperLib.NumberTheory.AlgebraicIntegers.RealSturm`, together
with exact Sturm distinct-real-root counters and kernel-decidable emptiness, uniqueness, and strict
sign certifiers over `ℝ` on `(a, b)`, `(a, b]`, `[a, b)`, and `[a, b]`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Polynomial.polyDerivSignLeft`, `Polynomial.polySignVarLeft`: computable left-hand derivative
  sign and sign-variation engine for rational coefficient lists.
* `Polynomial.polyDistinctRootCountIoo`, `Polynomial.polyDistinctRootCountIoc`,
  `Polynomial.polyDistinctRootCountIco`, `Polynomial.polyDistinctRootCountIcc`: computable
  bounded-interval distinct real root counters.
* `Polynomial.polyNoRootIooBool`, `Polynomial.polyNoRootIocBool`,
  `Polynomial.polyNoRootIcoBool`, `Polynomial.polyNoRootIccBool`: decidable interval non-vanishing
  certifiers over `ℝ`.
* `Polynomial.polyUniqueRootIooBool`, `Polynomial.polyUniqueRootIocBool`: decidable interval
  unique-root certifiers over `ℝ`.
* `Polynomial.polyPosOnIooBool`, `Polynomial.polyPosOnIocBool`,
  `Polynomial.polyPosOnIcoBool`, `Polynomial.polyPosOnIccBool`,
  `Polynomial.polyNegOnIooBool`, `Polynomial.polyNegOnIocBool`,
  `Polynomial.polyNegOnIcoBool`, `Polynomial.polyNegOnIccBool`: decidable strict sign certifiers
  over `ℝ`.

## Main results

* `Polynomial.polyDerivSignLeft_eq`, `Polynomial.polySignVarLeft_eq`: agreement of the computable
  left-hand sign engine with `Polynomial.derivSignLeft` and `TauCeti.Sturm.signVariationsLeft`.
* `Polynomial.ratListToPoly_map_ratOfInt_real`, `Polynomial.eval_ratListToPoly_map_real`:
  `ℚ`-to-`ℝ` and `ℤ`-to-`ℝ` polynomial and evaluation bridges.
* `Polynomial.polyDistinctRootCountIoo_eq`, `Polynomial.polyDistinctRootCountIoc_eq`,
  `Polynomial.polyDistinctRootCountIco_eq`, `Polynomial.polyDistinctRootCountIcc_eq`: exact
  bounded-interval Sturm root counts over `ℝ`.
* `Polynomial.polyNoRootIooBool_eq_true_iff`, `Polynomial.polyNoRootIocBool_eq_true_iff`,
  `Polynomial.polyNoRootIcoBool_eq_true_iff`, `Polynomial.polyNoRootIccBool_eq_true_iff`,
  `Polynomial.polyUniqueRootIooBool_eq_true_iff`, `Polynomial.polyUniqueRootIocBool_eq_true_iff`,
  `Polynomial.polyPosOnIooBool_eq_true_iff`, `Polynomial.polyPosOnIocBool_eq_true_iff`,
  `Polynomial.polyPosOnIcoBool_eq_true_iff`, `Polynomial.polyPosOnIccBool_eq_true_iff`,
  `Polynomial.polyNegOnIooBool_eq_true_iff`, `Polynomial.polyNegOnIocBool_eq_true_iff`,
  `Polynomial.polyNegOnIcoBool_eq_true_iff`, `Polynomial.polyNegOnIccBool_eq_true_iff`: exact
  soundness and completeness of the Boolean interval certifiers over `ℝ`.
* Concrete `decide` witnesses for `X ^ 2 - 2` and `X ^ 2 - 1`.

## References

* S. Basu, R. Pollack, and M.-F. Roy (2003), *Algorithms in Real Algebraic Geometry*, Springer,
  doi:10.1007/978-3-662-05355-3.
* J. Bochnak, M. Coste, and M.-F. Roy (1998), *Real Algebraic Geometry*, Springer,
  doi:10.1007/978-3-662-03718-8.
* J. von zur Gathen and J. Gerhard (2013), *Modern Computer Algebra*, Cambridge University Press,
  doi:10.1017/cbo9781139856065.
* M. Marden (1949), *Geometry of Polynomials*, American Mathematical Society,
  doi:10.1090/surv/003.
* Théophile Dolmaire, Eleni Hübner-Rosenau, *One-dimensional inelastic collapse of four
  particles: asymmetric collision sequences and spherical billiard reduction*, arXiv:2411.10324
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Polynomial

section LeftSignEngine

/-- Computable left-hand sign of a rational coefficient list immediately to the left of `a`. -/
@[expose] def polyDerivSignLeft (p : List ℚ) (a : ℚ) : SignType :=
  let p' := polyTrim p
  go p'.length p' a
where
  /-- Fuel-bounded derivative sign loop for `Polynomial.polyDerivSignLeft`. -/
  go : ℕ → List ℚ → ℚ → SignType
    | 0, _, _ => 0
    | fuel + 1, p, a =>
      let v := polyEval p a
      if v == 0 then -go fuel (polyDeriv p) a else SignType.sign v

/-- Computable sign variations immediately to the left of `a` for rational coefficient lists. -/
@[expose] def polySignVarLeft (cs : List (List ℚ)) (a : ℚ) : ℕ :=
  List.signVariations (cs.map (polyDerivSignLeft · a))

/-- Unfolding identity for `Polynomial.polySignVarLeft`. -/
theorem polySignVarLeft_def (cs : List (List ℚ)) (a : ℚ) :
    polySignVarLeft cs a = List.signVariations (cs.map (polyDerivSignLeft · a)) := rfl

private lemma natDegree_ratListToPoly_lt_length {p : List ℚ} (hp : ratListToPoly p ≠ 0) :
    (ratListToPoly p).natDegree < p.length := by
  by_contra hle
  push Not at hle
  have hc := coeff_ratListToPoly p (ratListToPoly p).natDegree
  rw [List.getElem?_eq_none hle, Option.getD_none] at hc
  exact leadingCoeff_ne_zero.mpr hp hc

private lemma polyDerivSignLeft_go_eq : ∀ (fuel : ℕ) (p : List ℚ) (a : ℚ),
    ratListToPoly p = 0 ∨ (ratListToPoly p).natDegree < fuel →
    polyDerivSignLeft.go fuel p a = (ratListToPoly p).derivSignLeft a
  | 0, _, _, h =>
    h.elim (fun h0 ↦ by rw [polyDerivSignLeft.go, h0, derivSignLeft_zero]) (by omega)
  | fuel + 1, p, a, h => by
    simp only [polyDerivSignLeft.go]
    split_ifs with hv
    · have hd : ratListToPoly (polyDeriv p) = 0 ∨
          (ratListToPoly (polyDeriv p)).natDegree < fuel := by
        rw [ratListToPoly_polyDeriv]
        rcases h with h0 | hlt
        · left
          simp [h0]
        · by_cases hdeg : (ratListToPoly p).natDegree = 0
          · left
            rw [eq_C_of_natDegree_eq_zero hdeg, derivative_C]
          · right
            have := natDegree_derivative_le (ratListToPoly p)
            omega
      rw [polyDerivSignLeft_go_eq fuel _ a hd, ratListToPoly_polyDeriv,
        derivSignLeft_derivative_of_isRoot (IsRoot.def.mpr (by
          rw [eval_ratListToPoly]
          exact beq_iff_eq.mp hv)), neg_neg]
    · rw [← eval_ratListToPoly,
        derivSignLeft_eq_sign_eval _ (by rw [eval_ratListToPoly]; exact mt beq_iff_eq.mpr hv)]

/-- Agreement of `Polynomial.polyDerivSignLeft` with `Polynomial.derivSignLeft` in `ℚ[X]`. -/
theorem polyDerivSignLeft_eq (p : List ℚ) (a : ℚ) :
    polyDerivSignLeft p a = (ratListToPoly p).derivSignLeft a := by
  rw [polyDerivSignLeft, polyDerivSignLeft_go_eq _ _ _ (if hp : ratListToPoly (polyTrim p) = 0
    then Or.inl hp else Or.inr (natDegree_ratListToPoly_lt_length hp)), ratListToPoly_polyTrim]

@[simp, grind =] theorem polyDerivSignLeft_nil (a : ℚ) : polyDerivSignLeft [] a = 0 := by
  rw [polyDerivSignLeft_eq, ratListToPoly_nil, derivSignLeft_zero]

/-- Agreement of `Polynomial.polySignVarLeft` with `TauCeti.Sturm.signVariationsLeft`. -/
theorem polySignVarLeft_eq (cs : List (List ℚ)) (a : ℚ) :
    polySignVarLeft cs a = TauCeti.Sturm.signVariationsLeft (cs.map ratListToPoly) a := by
  rw [polySignVarLeft_def, TauCeti.Sturm.signVariationsLeft_def, List.map_map]
  exact congrArg (List.signVariations (α := SignType))
    (List.map_congr_left fun p _ ↦ polyDerivSignLeft_eq p a)

@[simp, grind =] theorem polySignVarLeft_nil (a : ℚ) : polySignVarLeft [] a = 0 := by
  simp [polySignVarLeft_def]

@[simp, grind =] theorem polySignVarLeft_singleton (p : List ℚ) (a : ℚ) :
    polySignVarLeft [p] a = 0 := by
  simp [polySignVarLeft_def]

/-- Bridge between `ratListToPoly (h.map Rat.ofInt)` and `intListToPoly h` in `ℝ[X]`. -/
theorem ratListToPoly_map_ratOfInt_real (h : List ℤ) :
    (ratListToPoly (h.map Rat.ofInt)).map (Rat.castHom ℝ) =
      (intListToPoly h).map (algebraMap ℤ ℝ) := by
  rw [show h.map Rat.ofInt = h.map (Int.cast : ℤ → ℚ) from rfl, ← intListToPoly_map_rat,
    Polynomial.map_map, RingHom.ext_int ((Rat.castHom ℝ).comp (Int.castRingHom ℚ))
      (algebraMap ℤ ℝ)]

/-- Evaluation of `ratListToPoly p` mapped into `ℝ[X]` at a rational point equals `polyEval p q`. -/
theorem eval_ratListToPoly_map_real (p : List ℚ) (q : ℚ) :
    ((ratListToPoly p).map (Rat.castHom ℝ)).eval (q : ℝ) = ((polyEval p q : ℚ) : ℝ) := by
  rw [← Rat.coe_castHom, eval_map_apply, eval_ratListToPoly]

end LeftSignEngine

section BoundedIntervalRootCounts

private lemma ratListToPoly_eq_zero_iff (p : List ℚ) :
    ratListToPoly p = 0 ↔ p.all (· == 0) = true := by
  rw [List.all_eq_true]
  refine ⟨fun hp x hx ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hc := coeff_ratListToPoly p i
    rw [hp, coeff_zero, List.getElem?_eq_getElem hi, Option.getD_some] at hc
    exact beq_iff_eq.mpr hc.symm
  · ext n
    rw [coeff_ratListToPoly, coeff_zero]
    rcases lt_or_ge n p.length with hn | hn
    · rw [List.getElem?_eq_getElem hn, Option.getD_some]
      exact beq_iff_eq.mp (hp _ (List.getElem_mem hn))
    · rw [List.getElem?_eq_none hn, Option.getD_none]

private lemma ratListToPoly_map_real_eq_zero_iff (p : List ℚ) :
    (ratListToPoly p).map (Rat.castHom ℝ) = 0 ↔ p.all (· == 0) = true := by
  rw [Polynomial.map_eq_zero_iff (Rat.castHom ℝ).injective, ratListToPoly_eq_zero_iff]

private lemma polySturm_signVariationsRight_eq (p : List ℚ) (a : ℚ) :
    polySignVarRight (polySturmSeq p (polyDeriv p)) a =
      TauCeti.Sturm.signVariationsRight (sturmSeq ((ratListToPoly p).map (Rat.castHom ℝ))
        ((ratListToPoly p).map (Rat.castHom ℝ)).derivative) (a : ℝ) := by
  rw [polySignVarRight_eq, map_ratListToPoly_polySturmSeq, ratListToPoly_polyDeriv,
    ← TauCeti.Sturm.signVariationsRight_map _ (Rat.castHom ℝ) Rat.cast_strictMono,
    ← sturmSeq_map, derivative_map, Rat.coe_castHom]

private lemma polySturm_signVariationsLeft_eq (p : List ℚ) (b : ℚ) :
    polySignVarLeft (polySturmSeq p (polyDeriv p)) b =
      TauCeti.Sturm.signVariationsLeft (sturmSeq ((ratListToPoly p).map (Rat.castHom ℝ))
        ((ratListToPoly p).map (Rat.castHom ℝ)).derivative) (b : ℝ) := by
  rw [polySignVarLeft_eq, map_ratListToPoly_polySturmSeq, ratListToPoly_polyDeriv,
    ← TauCeti.Sturm.signVariationsLeft_map _ (Rat.castHom ℝ) Rat.cast_strictMono,
    ← sturmSeq_map, derivative_map, Rat.coe_castHom]

private lemma polySturm_left_le_right (p : List ℚ) {a b : ℚ} (hab : a < b) :
    polySignVarLeft (polySturmSeq p (polyDeriv p)) b ≤
      polySignVarRight (polySturmSeq p (polyDeriv p)) a := by
  have hcard := TauCeti.Sturm.card_roots_toFinset_Ioo
    ((ratListToPoly p).map (Rat.castHom ℝ)) (Rat.cast_lt.mpr hab)
  rw [← polySturm_signVariationsRight_eq, ← polySturm_signVariationsLeft_eq] at hcard
  omega

private lemma eval_map_real_eq_zero_iff (p : List ℚ) (q : ℚ) :
    ((ratListToPoly p).map (Rat.castHom ℝ)).eval (q : ℝ) = 0 ↔ (polyEval p q == 0) = true := by
  rw [eval_ratListToPoly_map_real, Rat.cast_eq_zero, beq_iff_eq]

private lemma ite_eval_map_real_eq_zero (p : List ℚ) (q : ℚ) :
    (if ((ratListToPoly p).map (Rat.castHom ℝ)).eval (q : ℝ) = 0 then (1 : ℤ) else 0) =
      ↑(if polyEval p q == 0 then (1 : ℕ) else 0) := by
  split_ifs <;> simp_all [eval_map_real_eq_zero_iff]

private lemma zero_eq_card_filter_of_empty {P : ℝ[X]} (Q : ℝ → Prop) [DecidablePred Q]
    (hQ : ∀ r : ℝ, ¬ Q r) : 0 = (P.roots.toFinset.filter Q).card := by
  rw [eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun r _ hr ↦ hQ r hr

private lemma polyDistinctRootCount_lt_aux (p : List ℚ) {a b : ℚ} (k : ℕ) (Q : ℝ → Prop)
    [DecidablePred Q] (hempty : ¬ a < b → ∀ r : ℝ, ¬ Q r)
    (hcard : p.all (· == 0) = false → a < b →
      ((polySignVarRight (polySturmSeq p (polyDeriv p)) a : ℤ) -
        polySignVarLeft (polySturmSeq p (polyDeriv p)) b + k) =
        (((ratListToPoly p).map (Rat.castHom ℝ)).roots.toFinset.filter Q).card) :
    (if p.all (· == 0) then 0 else if a < b then
      let seq := polySturmSeq p (polyDeriv p)
      polySignVarRight seq a - polySignVarLeft seq b + k else 0) =
      (((ratListToPoly p).map (Rat.castHom ℝ)).roots.toFinset.filter Q).card := by
  rcases Bool.dichotomy (p.all (· == 0)) with hp0 | hp0
  · by_cases hab : a < b
    · have hle := polySturm_left_le_right p hab
      have hc := hcard hp0 hab
      simp only [hp0, Bool.false_eq_true, eq_true hab, ite_false, ite_true]
      omega
    · simp only [hp0, Bool.false_eq_true, eq_false hab, ite_false]
      exact zero_eq_card_filter_of_empty _ (hempty hab)
  · simp [hp0, (ratListToPoly_map_real_eq_zero_iff p).mpr hp0]

/-- Computable number of distinct real roots of `ratListToPoly p` in `(a, b)`. -/
@[expose] def polyDistinctRootCountIoo (p : List ℚ) (a b : ℚ) : ℕ :=
  if p.all (· == 0) then 0 else if a < b then
    let seq := polySturmSeq p (polyDeriv p)
    polySignVarRight seq a - polySignVarLeft seq b
  else 0

/-- Computable number of distinct real roots of `ratListToPoly p` in `(a, b]`. -/
@[expose] def polyDistinctRootCountIoc (p : List ℚ) (a b : ℚ) : ℕ :=
  if p.all (· == 0) then 0 else if a < b then
    let seq := polySturmSeq p (polyDeriv p)
    polySignVarRight seq a - polySignVarLeft seq b + if polyEval p b == 0 then 1 else 0
  else 0

/-- Computable number of distinct real roots of `ratListToPoly p` in `[a, b)`. -/
@[expose] def polyDistinctRootCountIco (p : List ℚ) (a b : ℚ) : ℕ :=
  if p.all (· == 0) then 0 else if a < b then
    let seq := polySturmSeq p (polyDeriv p)
    polySignVarRight seq a - polySignVarLeft seq b + if polyEval p a == 0 then 1 else 0
  else 0

/-- Computable number of distinct real roots of `ratListToPoly p` in `[a, b]`. -/
@[expose] def polyDistinctRootCountIcc (p : List ℚ) (a b : ℚ) : ℕ :=
  if p.all (· == 0) then 0 else if a < b then
    let seq := polySturmSeq p (polyDeriv p)
    polySignVarRight seq a - polySignVarLeft seq b +
      (if polyEval p a == 0 then 1 else 0) + (if polyEval p b == 0 then 1 else 0)
  else if a == b then if polyEval p a == 0 then 1 else 0 else 0

/-- Soundness of `Polynomial.polyDistinctRootCountIoo` over `ℝ`. -/
theorem polyDistinctRootCountIoo_eq (p : List ℚ) (a b : ℚ) : polyDistinctRootCountIoo p a b =
    (((ratListToPoly p).map (Rat.castHom ℝ)).roots.toFinset.filter
      fun r ↦ (a : ℝ) < r ∧ r < b).card := by
  simpa only [polyDistinctRootCountIoo, add_zero] using
    polyDistinctRootCount_lt_aux p 0 (fun r ↦ (a : ℝ) < r ∧ r < b)
      (fun hab _ h ↦ mt Rat.cast_lt.mp hab (h.1.trans h.2)) fun _ hab ↦ by
        have hc := TauCeti.Sturm.card_roots_toFinset_Ioo
          ((ratListToPoly p).map (Rat.castHom ℝ)) (Rat.cast_lt.mpr hab)
        rw [← polySturm_signVariationsRight_eq, ← polySturm_signVariationsLeft_eq] at hc
        simpa only [Nat.cast_zero, add_zero] using hc

/-- Soundness of `Polynomial.polyDistinctRootCountIoc` over `ℝ`. -/
theorem polyDistinctRootCountIoc_eq (p : List ℚ) (a b : ℚ) : polyDistinctRootCountIoc p a b =
    (((ratListToPoly p).map (Rat.castHom ℝ)).roots.toFinset.filter
      fun r ↦ (a : ℝ) < r ∧ r ≤ b).card :=
  polyDistinctRootCount_lt_aux p _ (fun r ↦ (a : ℝ) < r ∧ r ≤ b)
    (fun hab _ h ↦ mt Rat.cast_lt.mp hab (lt_of_lt_of_le h.1 h.2)) fun hp0 hab ↦ by
      have hc := TauCeti.Sturm.card_roots_toFinset_Ioc
        (mt (ratListToPoly_map_real_eq_zero_iff p).mp (by simp [hp0])) (Rat.cast_le.mpr hab.le)
      rwa [← polySturm_signVariationsRight_eq, ← polySturm_signVariationsLeft_eq,
        ite_eval_map_real_eq_zero] at hc

/-- Soundness of `Polynomial.polyDistinctRootCountIco` over `ℝ`. -/
theorem polyDistinctRootCountIco_eq (p : List ℚ) (a b : ℚ) : polyDistinctRootCountIco p a b =
    (((ratListToPoly p).map (Rat.castHom ℝ)).roots.toFinset.filter
      fun r ↦ (a : ℝ) ≤ r ∧ r < b).card :=
  polyDistinctRootCount_lt_aux p _ (fun r ↦ (a : ℝ) ≤ r ∧ r < b)
    (fun hab _ h ↦ mt Rat.cast_lt.mp hab (lt_of_le_of_lt h.1 h.2)) fun hp0 hab ↦ by
      have hc := TauCeti.Sturm.card_roots_toFinset_Ico
        (mt (ratListToPoly_map_real_eq_zero_iff p).mp (by simp [hp0])) (Rat.cast_le.mpr hab.le)
      rwa [← polySturm_signVariationsRight_eq, ← polySturm_signVariationsLeft_eq,
        ite_eval_map_real_eq_zero] at hc

/-- Soundness of `Polynomial.polyDistinctRootCountIcc` over `ℝ`. -/
theorem polyDistinctRootCountIcc_eq (p : List ℚ) (a b : ℚ) :
    polyDistinctRootCountIcc p a b =
      (((ratListToPoly p).map (Rat.castHom ℝ)).roots.toFinset.filter
        fun r ↦ (a : ℝ) ≤ r ∧ r ≤ b).card := by
  -- Step 1: handle the zero polynomial.
  by_cases hp0 : p.all (· == 0) = true
  · simp [polyDistinctRootCountIcc, hp0, (ratListToPoly_map_real_eq_zero_iff p).mpr hp0]
  -- Step 2: handle a non-degenerate closed interval `a < b` via the closed Sturm formula.
  · by_cases hab : a < b
    · have hle := polySturm_left_le_right p hab
      have hcard := TauCeti.Sturm.card_roots_toFinset_Icc
        (mt (ratListToPoly_map_real_eq_zero_iff p).mp hp0) (Rat.cast_le.mpr hab.le)
      rw [← polySturm_signVariationsRight_eq, ← polySturm_signVariationsLeft_eq,
        ite_eval_map_real_eq_zero, ite_eval_map_real_eq_zero] at hcard
      simp only [polyDistinctRootCountIcc, eq_false hp0, eq_true hab, ite_false, ite_true]
      omega
    -- Step 3: handle the singleton (`a = b`) and empty (`b < a`) intervals.
    · by_cases heq : a = b
      · subst heq
        have hP := mt (ratListToPoly_map_real_eq_zero_iff p).mp hp0
        simp only [polyDistinctRootCountIcc, eq_false hp0, lt_self_iff_false, beq_self_eq_true,
          ite_false, ite_true]
        by_cases ha : (polyEval p a == 0) = true
        · have ha' := (eval_map_real_eq_zero_iff p a).mpr ha
          simp only [ha, ite_true]
          rw [eq_comm, Finset.card_eq_one]
          refine ⟨(a : ℝ), ?_⟩
          ext r
          simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP, IsRoot.def,
            Finset.mem_singleton]
          exact ⟨fun ⟨_, h1, h2⟩ ↦ le_antisymm h2 h1,
            fun h ↦ by subst h; exact ⟨ha', le_rfl, le_rfl⟩⟩
        · simp only [eq_false ha, ite_false]
          rw [eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r hr ⟨h1, h2⟩
          simp only [Multiset.mem_toFinset, mem_roots hP, IsRoot.def] at hr
          exact ha ((eval_map_real_eq_zero_iff p a).mp (le_antisymm h2 h1 ▸ hr))
      · simp only [polyDistinctRootCountIcc, eq_false hp0, eq_false hab,
          eq_false (mt beq_iff_eq.mp heq), ite_false]
        exact zero_eq_card_filter_of_empty _ fun _ h ↦
          (Rat.cast_le.mp (h.1.trans h.2)).lt_or_eq.elim hab heq

@[simp, grind =] theorem polyDistinctRootCountIoo_nil (a b : ℚ) :
    polyDistinctRootCountIoo [] a b = 0 := by
  rw [polyDistinctRootCountIoo_eq]
  simp

@[simp, grind =] theorem polyDistinctRootCountIoc_nil (a b : ℚ) :
    polyDistinctRootCountIoc [] a b = 0 := by
  rw [polyDistinctRootCountIoc_eq]
  simp

@[simp, grind =] theorem polyDistinctRootCountIco_nil (a b : ℚ) :
    polyDistinctRootCountIco [] a b = 0 := by
  rw [polyDistinctRootCountIco_eq]
  simp

@[simp, grind =] theorem polyDistinctRootCountIcc_nil (a b : ℚ) :
    polyDistinctRootCountIcc [] a b = 0 := by
  rw [polyDistinctRootCountIcc_eq]
  simp

@[simp, grind =] theorem polyDistinctRootCountIoo_self (p : List ℚ) (a : ℚ) :
    polyDistinctRootCountIoo p a a = 0 := by
  rw [polyDistinctRootCountIoo_eq, ← zero_eq_card_filter_of_empty _ fun _ h ↦ h.1.asymm h.2]

@[simp, grind =] theorem polyDistinctRootCountIoc_self (p : List ℚ) (a : ℚ) :
    polyDistinctRootCountIoc p a a = 0 := by
  rw [polyDistinctRootCountIoc_eq, ← zero_eq_card_filter_of_empty _ fun _ h ↦ h.1.not_ge h.2]

@[simp, grind =] theorem polyDistinctRootCountIco_self (p : List ℚ) (a : ℚ) :
    polyDistinctRootCountIco p a a = 0 := by
  rw [polyDistinctRootCountIco_eq, ← zero_eq_card_filter_of_empty _ fun _ h ↦ h.2.not_ge h.1]

end BoundedIntervalRootCounts

section IntervalCertifiers

private lemma polyNoRoot_cond_aux (p : List ℚ) (c : Bool) (Q : ℝ → Prop) [DecidablePred Q]
    (cnt : ℕ) (hcnt : cnt = (((ratListToPoly p).map (Rat.castHom ℝ)).roots.toFinset.filter Q).card)
    (hempty : c = false → ∀ x : ℝ, ¬ Q x) (hwit : c = true → ∃ x : ℝ, Q x) :
    (!c || (!(p.all (· == 0)) && (cnt == 0))) = true ↔
      ∀ x : ℝ, Q x → ((ratListToPoly p).map (Rat.castHom ℝ)).eval x ≠ 0 := by
  rcases Bool.dichotomy c with hc | hc
  · simp [hc, hempty hc]
  · simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
    rcases Bool.dichotomy (p.all (· == 0)) with hp0 | hp0
    · have hPR := mt (ratListToPoly_map_real_eq_zero_iff p).mp (by simp [hp0])
      simp only [hp0, true_and, hcnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
        Multiset.mem_toFinset, mem_roots hPR, IsRoot.def]
      exact ⟨fun h x hq hx ↦ h hx hq, fun h x hx hq ↦ h x hq hx⟩
    · simp only [hp0, Bool.true_eq_false, false_and, false_iff, not_forall, not_not]
      obtain ⟨x, hx⟩ := hwit hc
      exact ⟨x, hx, by simp [(ratListToPoly_map_real_eq_zero_iff p).mpr hp0]⟩

private lemma polyUniqueRoot_aux (p : List ℚ) (Q : ℝ → Prop) [DecidablePred Q] (cnt : ℕ)
    (hcnt : cnt = (((ratListToPoly p).map (Rat.castHom ℝ)).roots.toFinset.filter Q).card)
    (hnonuniq : ∀ x : ℝ, Q x → ∃ y : ℝ, Q y ∧ y ≠ x) :
    (!(p.all (· == 0)) && (cnt == 1)) = true ↔
      ∃! x : ℝ, Q x ∧ ((ratListToPoly p).map (Rat.castHom ℝ)).eval x = 0 := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  rcases Bool.dichotomy (p.all (· == 0)) with hp0 | hp0
  · have hPR := mt (ratListToPoly_map_real_eq_zero_iff p).mp (by simp [hp0])
    simp only [hp0, true_and, hcnt, Finset.card_eq_one, Finset.ext_iff, Finset.mem_filter,
      Multiset.mem_toFinset, mem_roots hPR, IsRoot.def, Finset.mem_singleton]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ((hx x).mpr rfl).symm, fun y hy ↦ (hx y).mp hy.symm⟩,
      fun ⟨x, hx, huniq⟩ ↦ ⟨x, fun y ↦ ⟨fun hy ↦ huniq y hy.symm, fun hy ↦ hy ▸ hx.symm⟩⟩⟩
  · simp only [hp0, Bool.true_eq_false, false_and, false_iff]
    rintro ⟨x, ⟨hx, _⟩, hu⟩
    obtain ⟨y, hy, hne⟩ := hnonuniq x hx
    exact hne (hu y ⟨hy, by simp [(ratListToPoly_map_real_eq_zero_iff p).mpr hp0]⟩)

/-- Computable test certifying no real root of `ratListToPoly p` in `(a, b)`. -/
@[expose] def polyNoRootIooBool (p : List ℚ) (a b : ℚ) : Bool :=
  !(a < b) || (!(p.all (· == 0)) && (polyDistinctRootCountIoo p a b == 0))

/-- Computable test certifying no real root of `ratListToPoly p` in `(a, b]`. -/
@[expose] def polyNoRootIocBool (p : List ℚ) (a b : ℚ) : Bool :=
  !(a < b) || (!(p.all (· == 0)) && (polyDistinctRootCountIoc p a b == 0))

/-- Computable test certifying no real root of `ratListToPoly p` in `[a, b)`. -/
@[expose] def polyNoRootIcoBool (p : List ℚ) (a b : ℚ) : Bool :=
  !(a < b) || (!(p.all (· == 0)) && (polyDistinctRootCountIco p a b == 0))

/-- Computable test certifying no real root of `ratListToPoly p` in `[a, b]`. -/
@[expose] def polyNoRootIccBool (p : List ℚ) (a b : ℚ) : Bool :=
  !(a ≤ b) || (!(p.all (· == 0)) && (polyDistinctRootCountIcc p a b == 0))

/-- Exact soundness and completeness of `Polynomial.polyNoRootIooBool` over `ℝ`. -/
theorem polyNoRootIooBool_eq_true_iff (p : List ℚ) (a b : ℚ) : polyNoRootIooBool p a b = true ↔
    ∀ x ∈ Set.Ioo (a : ℝ) b, ((ratListToPoly p).map (Rat.castHom ℝ)).eval x ≠ 0 :=
  polyNoRoot_cond_aux p (decide (a < b)) _ _ (polyDistinctRootCountIoo_eq p a b)
    (fun h _ hx ↦ mt Rat.cast_lt.mp (by simpa using h) (hx.1.trans hx.2))
    fun h ↦ have hlt : (a : ℝ) < b := Rat.cast_lt.mpr (by simpa using h)
      ⟨((a : ℝ) + b) / 2, by linarith, by linarith⟩

/-- Exact soundness and completeness of `Polynomial.polyNoRootIocBool` over `ℝ`. -/
theorem polyNoRootIocBool_eq_true_iff (p : List ℚ) (a b : ℚ) : polyNoRootIocBool p a b = true ↔
    ∀ x ∈ Set.Ioc (a : ℝ) b, ((ratListToPoly p).map (Rat.castHom ℝ)).eval x ≠ 0 :=
  polyNoRoot_cond_aux p (decide (a < b)) _ _ (polyDistinctRootCountIoc_eq p a b)
    (fun h _ hx ↦ mt Rat.cast_lt.mp (by simpa using h) (lt_of_lt_of_le hx.1 hx.2))
    fun h ↦ ⟨(b : ℝ), Rat.cast_lt.mpr (by simpa using h), le_rfl⟩

/-- Exact soundness and completeness of `Polynomial.polyNoRootIcoBool` over `ℝ`. -/
theorem polyNoRootIcoBool_eq_true_iff (p : List ℚ) (a b : ℚ) : polyNoRootIcoBool p a b = true ↔
    ∀ x ∈ Set.Ico (a : ℝ) b, ((ratListToPoly p).map (Rat.castHom ℝ)).eval x ≠ 0 :=
  polyNoRoot_cond_aux p (decide (a < b)) _ _ (polyDistinctRootCountIco_eq p a b)
    (fun h _ hx ↦ mt Rat.cast_lt.mp (by simpa using h) (lt_of_le_of_lt hx.1 hx.2))
    fun h ↦ ⟨(a : ℝ), le_rfl, Rat.cast_lt.mpr (by simpa using h)⟩

/-- Exact soundness and completeness of `Polynomial.polyNoRootIccBool` over `ℝ`. -/
theorem polyNoRootIccBool_eq_true_iff (p : List ℚ) (a b : ℚ) : polyNoRootIccBool p a b = true ↔
    ∀ x ∈ Set.Icc (a : ℝ) b, ((ratListToPoly p).map (Rat.castHom ℝ)).eval x ≠ 0 :=
  polyNoRoot_cond_aux p (decide (a ≤ b)) _ _ (polyDistinctRootCountIcc_eq p a b)
    (fun h _ hx ↦ mt Rat.cast_le.mp (by simpa using h) (hx.1.trans hx.2))
    fun h ↦ ⟨(a : ℝ), le_rfl, Rat.cast_le.mpr (by simpa using h)⟩

/-- Computable test certifying a unique real root of `ratListToPoly p` in `(a, b)`. -/
@[expose] def polyUniqueRootIooBool (p : List ℚ) (a b : ℚ) : Bool :=
  !(p.all (· == 0)) && (polyDistinctRootCountIoo p a b == 1)

/-- Computable test certifying a unique real root of `ratListToPoly p` in `(a, b]`. -/
@[expose] def polyUniqueRootIocBool (p : List ℚ) (a b : ℚ) : Bool :=
  !(p.all (· == 0)) && (polyDistinctRootCountIoc p a b == 1)

/-- Exact soundness and completeness of `Polynomial.polyUniqueRootIooBool` over `ℝ`. -/
theorem polyUniqueRootIooBool_eq_true_iff (p : List ℚ) (a b : ℚ) :
    polyUniqueRootIooBool p a b = true ↔ ∃! x : ℝ, x ∈ Set.Ioo (a : ℝ) b ∧
      ((ratListToPoly p).map (Rat.castHom ℝ)).eval x = 0 :=
  polyUniqueRoot_aux p _ _ (polyDistinctRootCountIoo_eq p a b)
    fun x hx ↦ ⟨(x + b) / 2, ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩, by linarith [hx.2]⟩

/-- Exact soundness and completeness of `Polynomial.polyUniqueRootIocBool` over `ℝ`. -/
theorem polyUniqueRootIocBool_eq_true_iff (p : List ℚ) (a b : ℚ) :
    polyUniqueRootIocBool p a b = true ↔ ∃! x : ℝ, x ∈ Set.Ioc (a : ℝ) b ∧
      ((ratListToPoly p).map (Rat.castHom ℝ)).eval x = 0 :=
  polyUniqueRoot_aux p _ _ (polyDistinctRootCountIoc_eq p a b)
    fun x hx ↦ ⟨((a : ℝ) + x) / 2, ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩,
      by linarith [hx.1]⟩

private lemma forall_sign_eq_of_const_iff {P : ℝ[X]} (S : Set ℝ) {c : ℝ} (hc : c ∈ S)
    {s : SignType} (hs : s ≠ 0) (hconst : ∀ x ∈ S, (∀ y ∈ S, P.eval y ≠ 0) →
      SignType.sign (P.eval x) = SignType.sign (P.eval c)) :
    (∀ x ∈ S, SignType.sign (P.eval x) = s) ↔
      (∀ x ∈ S, P.eval x ≠ 0) ∧ SignType.sign (P.eval c) = s :=
  ⟨fun h ↦ ⟨fun x hx h0 ↦ hs (by simpa [h0] using (h x hx).symm), h c hc⟩,
    fun ⟨h0, hc'⟩ x hx ↦ (hconst x hx h0).trans hc'⟩

private lemma polyDerivSignRight_eq_real (p : List ℚ) (a : ℚ) :
    polyDerivSignRight p a = ((ratListToPoly p).map (Rat.castHom ℝ)).derivSignRight (a : ℝ) := by
  rw [polyDerivSignRight_eq, ← Rat.coe_castHom, derivSignRight_map _ _ Rat.cast_strictMono]

private lemma sign_polyEval_eq_real (p : List ℚ) (q : ℚ) : SignType.sign (polyEval p q) =
    SignType.sign (((ratListToPoly p).map (Rat.castHom ℝ)).eval (q : ℝ)) := by
  rw [eval_ratListToPoly_map_real, ← Rat.coe_castHom]
  exact (StrictMono.sign_comp (f := Rat.castHom ℝ) Rat.cast_strictMono _).symm

private lemma polySignOn_lt_iff {a b : ℚ} {b0 : Bool} {s lhs : SignType} {P : ℝ[X]} {S : Set ℝ}
    (hempty : ¬ a < b → S = ∅) (hb0 : b0 = true ↔ ∀ x ∈ S, P.eval x ≠ 0)
    (hlhs : a < b → ((∀ x ∈ S, P.eval x ≠ 0) ∧ lhs = s ↔ ∀ x ∈ S, SignType.sign (P.eval x) = s)) :
    (!(a < b) || (b0 && (lhs == s))) = true ↔ ∀ x ∈ S, SignType.sign (P.eval x) = s := by
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_false_iff_not,
    beq_iff_eq]
  by_cases hab : a < b
  · simp only [hab, not_true_eq_false, false_or, hb0, hlhs hab]
  · simp [hab, hempty hab]

/-- Certify strict positivity of `ratListToPoly p` on `(a, b)` in `ℝ`. -/
@[expose] def polyPosOnIooBool (p : List ℚ) (a b : ℚ) : Bool :=
  !(a < b) || (polyNoRootIooBool p a b && (polyDerivSignRight p a == 1))

/-- Certify strict positivity of `ratListToPoly p` on `(a, b]` in `ℝ`. -/
@[expose] def polyPosOnIocBool (p : List ℚ) (a b : ℚ) : Bool :=
  !(a < b) || (polyNoRootIocBool p a b && (SignType.sign (polyEval p b) == 1))

/-- Certify strict positivity of `ratListToPoly p` on `[a, b)` in `ℝ`. -/
@[expose] def polyPosOnIcoBool (p : List ℚ) (a b : ℚ) : Bool :=
  !(a < b) || (polyNoRootIcoBool p a b && (SignType.sign (polyEval p a) == 1))

/-- Certify strict positivity of `ratListToPoly p` on `[a, b]` in `ℝ`. -/
@[expose] def polyPosOnIccBool (p : List ℚ) (a b : ℚ) : Bool :=
  !(a ≤ b) || ((SignType.sign (polyEval p a) == 1) && (a == b || polyNoRootIccBool p a b))

/-- Certify strict negativity of `ratListToPoly p` on `(a, b)` in `ℝ`. -/
@[expose] def polyNegOnIooBool (p : List ℚ) (a b : ℚ) : Bool :=
  !(a < b) || (polyNoRootIooBool p a b && (polyDerivSignRight p a == -1))

/-- Certify strict negativity of `ratListToPoly p` on `(a, b]` in `ℝ`. -/
@[expose] def polyNegOnIocBool (p : List ℚ) (a b : ℚ) : Bool :=
  !(a < b) || (polyNoRootIocBool p a b && (SignType.sign (polyEval p b) == -1))

/-- Certify strict negativity of `ratListToPoly p` on `[a, b)` in `ℝ`. -/
@[expose] def polyNegOnIcoBool (p : List ℚ) (a b : ℚ) : Bool :=
  !(a < b) || (polyNoRootIcoBool p a b && (SignType.sign (polyEval p a) == -1))

/-- Certify strict negativity of `ratListToPoly p` on `[a, b]` in `ℝ`. -/
@[expose] def polyNegOnIccBool (p : List ℚ) (a b : ℚ) : Bool :=
  !(a ≤ b) || ((SignType.sign (polyEval p a) == -1) && (a == b || polyNoRootIccBool p a b))

private lemma polySignOnIoo_iff (p : List ℚ) (a b : ℚ) (s : SignType) (hs : s ≠ 0) :
    (!(a < b) || (polyNoRootIooBool p a b && (polyDerivSignRight p a == s))) = true ↔
      ∀ x ∈ Set.Ioo (a : ℝ) b, SignType.sign (((ratListToPoly p).map (Rat.castHom ℝ)).eval x) = s :=
  polySignOn_lt_iff (fun h ↦ Set.Ioo_eq_empty (mt Rat.cast_lt.mp h))
    (polyNoRootIooBool_eq_true_iff p a b) fun h ↦ by
      set P := (ratListToPoly p).map (Rat.castHom ℝ)
      rw [polyDerivSignRight_eq_real]
      refine ⟨fun ⟨h0, hR⟩ x hx ↦ hR ▸ P.sign_eval_eq_derivSignRight hx.1 fun y hy ↦
          h0 y ⟨hy.1, hy.2.trans_lt hx.2⟩,
        fun h' ↦ ⟨fun x hx h0 ↦ hs (by simpa [h0] using (h' x hx).symm), ?_⟩⟩
      have hm : (a : ℝ) < ((a : ℝ) + b) / 2 ∧ ((a : ℝ) + b) / 2 < b := by
        constructor <;> linarith [Rat.cast_lt (K := ℝ).mpr h]
      rw [← P.sign_eval_eq_derivSignRight hm.1 fun y hy h0 ↦
        hs (by simpa [h0] using (h' y ⟨hy.1, hy.2.trans_lt hm.2⟩).symm)]
      exact h' _ hm

private lemma polySignOnIoc_iff (p : List ℚ) (a b : ℚ) (s : SignType) (hs : s ≠ 0) :
    (!(a < b) || (polyNoRootIocBool p a b && (SignType.sign (polyEval p b) == s))) = true ↔
      ∀ x ∈ Set.Ioc (a : ℝ) b, SignType.sign (((ratListToPoly p).map (Rat.castHom ℝ)).eval x) = s :=
  polySignOn_lt_iff (fun h ↦ Set.Ioc_eq_empty (mt Rat.cast_lt.mp h))
    (polyNoRootIocBool_eq_true_iff p a b) fun h ↦ by
      rw [sign_polyEval_eq_real]
      exact (forall_sign_eq_of_const_iff (Set.Ioc (a : ℝ) b) ⟨Rat.cast_lt.mpr h, le_rfl⟩ hs
        fun x hx h0 ↦ sign_eval_const _ hx.2 fun y hy ↦ h0 y ⟨hx.1.trans_le hy.1, hy.2⟩).symm

private lemma polySignOnIco_iff (p : List ℚ) (a b : ℚ) (s : SignType) (hs : s ≠ 0) :
    (!(a < b) || (polyNoRootIcoBool p a b && (SignType.sign (polyEval p a) == s))) = true ↔
      ∀ x ∈ Set.Ico (a : ℝ) b, SignType.sign (((ratListToPoly p).map (Rat.castHom ℝ)).eval x) = s :=
  polySignOn_lt_iff (fun h ↦ Set.Ico_eq_empty (mt Rat.cast_lt.mp h))
    (polyNoRootIcoBool_eq_true_iff p a b) fun h ↦ by
      rw [sign_polyEval_eq_real]
      exact (forall_sign_eq_of_const_iff (Set.Ico (a : ℝ) b) ⟨le_rfl, Rat.cast_lt.mpr h⟩ hs
        fun x hx h0 ↦ (sign_eval_const _ hx.1 fun y hy ↦ h0 y ⟨hy.1, hy.2.trans_lt hx.2⟩).symm).symm

private lemma polySignOnIcc_iff (p : List ℚ) (a b : ℚ) (s : SignType) (hs : s ≠ 0) :
    (!(a ≤ b) || ((SignType.sign (polyEval p a) == s) && (a == b || polyNoRootIccBool p a b))) =
      true ↔ ∀ x ∈ Set.Icc (a : ℝ) b,
        SignType.sign (((ratListToPoly p).map (Rat.castHom ℝ)).eval x) = s := by
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_false_iff_not,
    beq_iff_eq]
  by_cases hab : a ≤ b
  · rcases hab.lt_or_eq with hlt | rfl
    · simp only [hab, not_true_eq_false, hlt.ne, false_or, polyNoRootIccBool_eq_true_iff,
        sign_polyEval_eq_real]
      rw [and_comm]
      exact (forall_sign_eq_of_const_iff (Set.Icc (a : ℝ) b) ⟨le_rfl, Rat.cast_le.mpr hab⟩ hs
        fun x hx h0 ↦ (sign_eval_const _ hx.1 fun y hy ↦ h0 y ⟨hy.1, hy.2.trans hx.2⟩).symm).symm
    · simp [sign_polyEval_eq_real]
  · simp [hab, mt Rat.cast_le.mp hab]

/-- Exact soundness and completeness of `Polynomial.polyPosOnIooBool` over `ℝ`. -/
theorem polyPosOnIooBool_eq_true_iff (p : List ℚ) (a b : ℚ) : polyPosOnIooBool p a b = true ↔
    ∀ x ∈ Set.Ioo (a : ℝ) b, 0 < ((ratListToPoly p).map (Rat.castHom ℝ)).eval x := by
  simpa only [polyPosOnIooBool, ← sign_eq_one_iff] using polySignOnIoo_iff p a b 1 one_ne_zero

/-- Exact soundness and completeness of `Polynomial.polyPosOnIocBool` over `ℝ`. -/
theorem polyPosOnIocBool_eq_true_iff (p : List ℚ) (a b : ℚ) : polyPosOnIocBool p a b = true ↔
    ∀ x ∈ Set.Ioc (a : ℝ) b, 0 < ((ratListToPoly p).map (Rat.castHom ℝ)).eval x := by
  simpa only [polyPosOnIocBool, ← sign_eq_one_iff] using polySignOnIoc_iff p a b 1 one_ne_zero

/-- Exact soundness and completeness of `Polynomial.polyPosOnIcoBool` over `ℝ`. -/
theorem polyPosOnIcoBool_eq_true_iff (p : List ℚ) (a b : ℚ) : polyPosOnIcoBool p a b = true ↔
    ∀ x ∈ Set.Ico (a : ℝ) b, 0 < ((ratListToPoly p).map (Rat.castHom ℝ)).eval x := by
  simpa only [polyPosOnIcoBool, ← sign_eq_one_iff] using polySignOnIco_iff p a b 1 one_ne_zero

/-- Exact soundness and completeness of `Polynomial.polyPosOnIccBool` over `ℝ`. -/
theorem polyPosOnIccBool_eq_true_iff (p : List ℚ) (a b : ℚ) : polyPosOnIccBool p a b = true ↔
    ∀ x ∈ Set.Icc (a : ℝ) b, 0 < ((ratListToPoly p).map (Rat.castHom ℝ)).eval x := by
  simpa only [polyPosOnIccBool, ← sign_eq_one_iff] using polySignOnIcc_iff p a b 1 one_ne_zero

/-- Exact soundness and completeness of `Polynomial.polyNegOnIooBool` over `ℝ`. -/
theorem polyNegOnIooBool_eq_true_iff (p : List ℚ) (a b : ℚ) : polyNegOnIooBool p a b = true ↔
    ∀ x ∈ Set.Ioo (a : ℝ) b, ((ratListToPoly p).map (Rat.castHom ℝ)).eval x < 0 := by
  simpa [polyNegOnIooBool, ← sign_eq_neg_one_iff] using polySignOnIoo_iff p a b (-1) (by decide)

/-- Exact soundness and completeness of `Polynomial.polyNegOnIocBool` over `ℝ`. -/
theorem polyNegOnIocBool_eq_true_iff (p : List ℚ) (a b : ℚ) : polyNegOnIocBool p a b = true ↔
    ∀ x ∈ Set.Ioc (a : ℝ) b, ((ratListToPoly p).map (Rat.castHom ℝ)).eval x < 0 := by
  simpa [polyNegOnIocBool, ← sign_eq_neg_one_iff] using polySignOnIoc_iff p a b (-1) (by decide)

/-- Exact soundness and completeness of `Polynomial.polyNegOnIcoBool` over `ℝ`. -/
theorem polyNegOnIcoBool_eq_true_iff (p : List ℚ) (a b : ℚ) : polyNegOnIcoBool p a b = true ↔
    ∀ x ∈ Set.Ico (a : ℝ) b, ((ratListToPoly p).map (Rat.castHom ℝ)).eval x < 0 := by
  simpa [polyNegOnIcoBool, ← sign_eq_neg_one_iff] using polySignOnIco_iff p a b (-1) (by decide)

/-- Exact soundness and completeness of `Polynomial.polyNegOnIccBool` over `ℝ`. -/
theorem polyNegOnIccBool_eq_true_iff (p : List ℚ) (a b : ℚ) : polyNegOnIccBool p a b = true ↔
    ∀ x ∈ Set.Icc (a : ℝ) b, ((ratListToPoly p).map (Rat.castHom ℝ)).eval x < 0 := by
  simpa [polyNegOnIccBool, ← sign_eq_neg_one_iff] using polySignOnIcc_iff p a b (-1) (by decide)

end IntervalCertifiers

section ConcreteWitnesses

private lemma eval_quad_sub_list (c : ℚ) (x : ℝ) :
    ((ratListToPoly [-c, 0, 1]).map (Rat.castHom ℝ)).eval x = x ^ 2 - c := by
  simp [ratListToPoly_cons, ratListToPoly_nil]
  ring

/-- Concrete witness via `decide`: `X ^ 2 - 2` has a unique real root in `(1, 2)`. -/
theorem existsUnique_root_X_sq_sub_two_Ioo_one_two :
    ∃! x : ℝ, x ∈ Set.Ioo (1 : ℝ) 2 ∧ x ^ 2 - 2 = 0 := by
  simpa only [eval_quad_sub_list 2, Rat.cast_ofNat, Rat.cast_one] using
    (polyUniqueRootIooBool_eq_true_iff [-2, 0, 1] 1 2).mp (by decide)

/-- Concrete witness via `decide`: `X ^ 2 - 2 > 0` on `[2, 3]` (via `intListToPoly` bridge). -/
theorem pos_X_sq_sub_two_Icc_two_three :
    ∀ x ∈ Set.Icc (2 : ℝ) 3, 0 < ((intListToPoly [-2, 0, 1]).map (algebraMap ℤ ℝ)).eval x := by
  rw [← ratListToPoly_map_ratOfInt_real]
  simpa only [Rat.cast_ofNat] using
    (polyPosOnIccBool_eq_true_iff ([-2, 0, 1].map Rat.ofInt) 2 3).mp (by decide)

/-- Concrete witness via `decide`: `X ^ 2 - 2 > 0` on `(3/2, 2]`. -/
theorem pos_X_sq_sub_two_Ioc_three_halves_two : ∀ x ∈ Set.Ioc (3 / 2 : ℝ) 2, x ^ 2 - 2 > 0 := by
  simpa only [eval_quad_sub_list 2, Rat.cast_divInt, Int.cast_ofNat, Rat.cast_ofNat] using
    (polyPosOnIocBool_eq_true_iff [-2, 0, 1] (Rat.divInt 3 2) 2).mp (by decide)

/-- Concrete witness via `decide`: `X ^ 2 - 2 < 0` on `[0, 1]`. -/
theorem neg_X_sq_sub_two_Icc_zero_one : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ 2 - 2 < 0 := by
  simpa only [eval_quad_sub_list 2, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    (polyNegOnIccBool_eq_true_iff [-2, 0, 1] 0 1).mp (by decide)

/-- Concrete witness via `decide`: `X ^ 2 - 2 < 0` on `(0, 1)`. -/
theorem neg_X_sq_sub_two_Ioo_zero_one : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ^ 2 - 2 < 0 := by
  simpa only [eval_quad_sub_list 2, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    (polyNegOnIooBool_eq_true_iff [-2, 0, 1] 0 1).mp (by decide)

/-- Negative `decide` witness: `polyNoRootIooBool [-2, 0, 1] 1 2 = false`. -/
theorem polyNoRootIooBool_X_sq_sub_two_one_two_eq_false :
    polyNoRootIooBool [-2, 0, 1] 1 2 = false := by decide

/-- Negative `decide` witness: `polyUniqueRootIooBool [-2, 0, 1] (-2) 2 = false`. -/
theorem polyUniqueRootIooBool_X_sq_sub_two_neg_two_two_eq_false :
    polyUniqueRootIooBool [-2, 0, 1] (-2) 2 = false := by decide

/-- Negative `decide` witness: `polyPosOnIooBool [-2, 0, 1] 1 2 = false`. -/
theorem polyPosOnIooBool_X_sq_sub_two_one_two_eq_false :
    polyPosOnIooBool [-2, 0, 1] 1 2 = false := by decide

/-- Negative `decide` witness: `polyNegOnIooBool [-2, 0, 1] 1 2 = false`. -/
theorem polyNegOnIooBool_X_sq_sub_two_one_two_eq_false :
    polyNegOnIooBool [-2, 0, 1] 1 2 = false := by decide

/-- Endpoint-root sharpness witness: `X ^ 2 - 1 > 0` on `(1, 2]` despite vanishing at `1`. -/
theorem pos_X_sq_sub_one_Ioc_one_two : ∀ x ∈ Set.Ioc (1 : ℝ) 2, 0 < x ^ 2 - 1 := by
  simpa only [eval_quad_sub_list 1, Rat.cast_one, Rat.cast_ofNat] using
    (polyPosOnIocBool_eq_true_iff [-1, 0, 1] 1 2).mp (by decide)

/-- Negative endpoint witness: `polyPosOnIccBool [-1, 0, 1] 1 2 = false` (vanishes at `1`). -/
theorem polyPosOnIccBool_X_sq_sub_one_one_two_eq_false :
    polyPosOnIccBool [-1, 0, 1] 1 2 = false := by decide

/-- Endpoint-root sharpness witness: `X ^ 2 - 1 < 0` on `(0, 1)` despite vanishing at `1`. -/
theorem neg_X_sq_sub_one_Ioo_zero_one : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ^ 2 - 1 < 0 := by
  simpa only [eval_quad_sub_list 1, Rat.cast_one, Rat.cast_zero] using
    (polyNegOnIooBool_eq_true_iff [-1, 0, 1] 0 1).mp (by decide)

/-- Negative endpoint witness: `polyNegOnIocBool [-1, 0, 1] 0 1 = false` (vanishes at `1`). -/
theorem polyNegOnIocBool_X_sq_sub_one_zero_one_eq_false :
    polyNegOnIocBool [-1, 0, 1] 0 1 = false := by decide

end ConcreteWitnesses

end Polynomial
