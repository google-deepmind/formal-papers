module

public import PaperLib.ModelTheory.Arithmetic.GodelCoding
public import PaperLib.NumberTheory.Diophantine.AdditiveFlattening
public import PaperLib.NumberTheory.Diophantine.BoundedQuantifier
public import PaperLib.NumberTheory.Diophantine.ExistentialSet

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding

/-!
# The DPRM Theorem, Hilbert's Tenth Problem, and Undecidability of Quantifier-Free Arithmetic

This module proves the **Davis–Putnam–Robinson–Matiyasevič (DPRM) Theorem** and the **negative
solution to Hilbert's Tenth Problem** under standard Lean axioms, and deduces **undecidability of
quantifier-free
arithmetic satisfiability and unsatisfiability** (re-exporting `QFArith` and `AdditiveFlattening`):

1. **Ordered $\Delta_0 / \Sigma_1$ definability implies `Dioph`**: by mutual structural induction
   on `FirstOrder.Language.BoundedFormula.IsOrderDelta0` using Davis's bounded universal
   quantifier theorem (`Dioph.forall_le`), both the realization predicate and its negation are
   `Dioph` on `ℕ`; hence every `IsOrderSigma1` formula in `FirstOrder.Language.arithmetic` defines
   a `Dioph` predicate on `ℕ`.
2. **DPRM Theorem & Hilbert's Tenth Problem**: combining
   `FirstOrder.Arithmetic.exists_isOrderSigma1_of_rePred` with
   `MvPolynomial.IsNatDiophantine.rePred` and
   `MvPolynomial.isIntDiophantine_iff_preimage_natDiffTuple` yields the exact equivalences
   `REPred (· ∈ S) ↔ Dioph S ↔ MvPolynomial.IsNatDiophantine S` on `Fin n → ℕ` and
   `REPred (· ∈ T) ↔ MvPolynomial.IsIntDiophantine T` on `Fin n → ℤ`, together with undecidability
   of Diophantine solvability over `ℕ` and `ℤ`.
3. **Undecidability of quantifier-free arithmetic**: reduces Hilbert's Tenth Problem to single
   syntactic equations (`QFArithTerm.not_computablePred_exists_eval_eq`) and deduces
   `QFArithFormula.not_computablePred_isSatisfiable` and
   `QFArithFormula.not_computablePred_isUnsatisfiable`.

## Main declarations

- `FirstOrder.Arithmetic.dioph_realize_and_not_of_isOrderDelta0`,
  `FirstOrder.Arithmetic.dioph_realize_of_isOrderSigma1`: Diophantine definability of ordered
  $\Delta_0$ formulas (with negations) and ordered $\Sigma_1$ formulas on `ℕ`.
- `Dioph.of_rePred`, `Dioph.rePred`, `rePred_iff_dioph`,
  `MvPolynomial.isNatDiophantine_of_rePred`, `MvPolynomial.rePred_iff_isNatDiophantine`,
  `MvPolynomial.rePred_iff_isIntDiophantine`: the **DPRM Theorem** over `ℕ` and `ℤ`.
- `MvPolynomial.not_computablePred_exists_eval_nat_eq_zero`,
  `MvPolynomial.not_computablePred_exists_eval_int_eq_zero`,
  `Dioph.not_computablePred_solvable`: **Hilbert's Tenth Problem** over `ℕ` and `ℤ`.
- `QFArithTerm.not_computablePred_exists_eval_eq`,
  `QFArithFormula.not_computablePred_isSatisfiable`,
  `QFArithFormula.not_computablePred_isUnsatisfiable`: undecidability of quantifier-free
  arithmetic satisfiability and unsatisfiability.
-/

@[expose] public section

open scoped Dioph

/-! ### 1. Ordered $\Delta_0$ and $\Sigma_1$ Arithmetic Formulas are Diophantine -/

namespace FirstOrder.Arithmetic

open Language BoundedFormula

private lemma diophFn_term_realize {n : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin n)) :
    Dioph.DiophFn fun xs : Fin n → ℕ ↦ t.realize (Sum.elim Empty.elim xs) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · exact Dioph.proj_dioph i
  | func f ts ih =>
    rcases f with f | f
    · cases f with
      | zero =>
        exact Dioph.ext (Dioph.const_dioph 0) fun v ↦ by
          change 0 = v none ↔
            Term.realize (Sum.elim Empty.elim (v ∘ some))
              (0 : Language.arithmetic.Term (Empty ⊕ Fin n)) = v none
          simp
      | one =>
        exact Dioph.ext (Dioph.const_dioph 1) fun v ↦ by
          change 1 = v none ↔
            Term.realize (Sum.elim Empty.elim (v ∘ some))
              (1 : Language.arithmetic.Term (Empty ⊕ Fin n)) = v none
          simp
      | add =>
        exact Dioph.ext ((ih 0) D+ (ih 1)) fun v ↦ by
          change (ts 0).realize (Sum.elim Empty.elim (v ∘ some)) +
              (ts 1).realize (Sum.elim Empty.elim (v ∘ some)) = v none ↔
            Term.realize (Sum.elim Empty.elim (v ∘ some)) (ts 0 + ts 1) = v none
          simp
      | mul =>
        exact Dioph.ext ((ih 0) D* (ih 1)) fun v ↦ by
          change (ts 0).realize (Sum.elim Empty.elim (v ∘ some)) *
              (ts 1).realize (Sum.elim Empty.elim (v ∘ some)) = v none ↔
            Term.realize (Sum.elim Empty.elim (v ∘ some)) (ts 0 * ts 1) = v none
          simp
    · exact f.elim

private def snocIndex {n : ℕ} : Fin (n + 1) → Option (Fin n) :=
  Fin.lastCases none some

private lemma optionElim_comp_snocIndex {n : ℕ} (x : ℕ) (xs : Fin n → ℕ) :
    Option.elim' x xs ∘ snocIndex = Fin.snoc xs x := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [snocIndex]

private lemma dioph_bdAllLe_aux {n : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin n))
    {P : (Fin (n + 1) → ℕ) → Prop} (hP : Dioph {xs | P xs}) :
    Dioph {xs : Fin n → ℕ | ∀ x ≤ t.realize (Sum.elim Empty.elim xs), P (Fin.snoc xs x)} := by
  have hRe : Dioph {u : Option (Fin n) → ℕ | P (u ∘ snocIndex)} :=
    Dioph.reindex_dioph (Option (Fin n)) snocIndex hP
  refine Dioph.ext (Dioph.forall_le hRe (diophFn_term_realize t)) fun xs ↦ ?_
  simp only [Set.mem_ofPred_eq, optionElim_comp_snocIndex]

private lemma dioph_bdExLe_aux {n : ℕ} (t : Language.arithmetic.Term (Empty ⊕ Fin n))
    {P : (Fin (n + 1) → ℕ) → Prop} (hP : Dioph {xs | P xs}) :
    Dioph {xs : Fin n → ℕ | ∃ x ≤ t.realize (Sum.elim Empty.elim xs), P (Fin.snoc xs x)} := by
  have hRe : Dioph {u : Option (Fin n) → ℕ | P (u ∘ snocIndex)} :=
    Dioph.reindex_dioph (Option (Fin n)) snocIndex hP
  have hLe : Dioph {u : Option (Fin n) → ℕ | u none ≤ t.realize (Sum.elim Empty.elim (u ∘ some))} :=
    Dioph.proj_dioph none D≤ Dioph.reindex_diophFn some (diophFn_term_realize t)
  refine Dioph.ext (Dioph.ex1_dioph (hLe D∧ hRe)) fun xs ↦ ?_
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Option.elim'_none, optionElim_comp_snocIndex]
  refine exists_congr fun x ↦ ?_
  have hcomp : Option.elim' x xs ∘ some = xs := rfl
  rw [hcomp]

/-- For every ordered $\Delta_0$-formula `φ` in `FirstOrder.Language.arithmetic` with `n` bound
variables (and no free variables), both its realization set and the realization set of its
negation over `ℕ` are Diophantine (`Dioph`). -/
theorem dioph_realize_and_not_of_isOrderDelta0 {n : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty n} (hφ : φ.IsOrderDelta0) :
    Dioph {xs : Fin n → ℕ | φ.Realize Empty.elim xs} ∧
      Dioph {xs : Fin n → ℕ | ¬ φ.Realize Empty.elim xs} := by
  induction hφ with
  | falsum =>
    refine ⟨Dioph.of_no_dummies _ 1 fun _ ↦ by simp [BoundedFormula.Realize],
      Dioph.of_no_dummies _ 0 fun _ ↦ by simp [BoundedFormula.Realize]⟩
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      exact ⟨Dioph.ext (diophFn_term_realize t₁ D= diophFn_term_realize t₂) fun _ ↦ by simp,
        Dioph.ext (diophFn_term_realize t₁ D≠ diophFn_term_realize t₂) fun _ ↦ by simp⟩
    | rel R ts =>
      rcases R with r | r
      · exact r.elim
      · cases r
        have hts : ts = ![ts 0, ts 1] := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
        refine ⟨Dioph.ext (diophFn_term_realize (ts 0) D≤ diophFn_term_realize (ts 1)) fun xs ↦ ?_,
          Dioph.ext (diophFn_term_realize (ts 1) D< diophFn_term_realize (ts 0)) fun xs ↦ ?_⟩
        · simp only [Set.mem_ofPred_eq]
          rw [hts]
          change (ts 0).realize (Sum.elim Empty.elim xs) ≤
              (ts 1).realize (Sum.elim Empty.elim xs) ↔
            ((ts 0).le (ts 1)).Realize Empty.elim xs
          simp
        · simp only [Set.mem_ofPred_eq]
          rw [hts]
          change (ts 1).realize (Sum.elim Empty.elim xs) <
              (ts 0).realize (Sum.elim Empty.elim xs) ↔
            ¬ ((ts 0).le (ts 1)).Realize Empty.elim xs
          simp
  | imp _ _ ih₁ ih₂ =>
    refine ⟨Dioph.ext (ih₁.2 D∨ ih₂.1) fun _ ↦ by simp [imp_iff_not_or],
      Dioph.ext (ih₁.1 D∧ ih₂.2) fun _ ↦ by simp [not_imp]⟩
  | bdAllLe t _ ih =>
    refine ⟨Dioph.ext (dioph_bdAllLe_aux t ih.1) fun _ ↦ by simp,
      Dioph.ext (dioph_bdExLe_aux t ih.2) fun _ ↦ by simp⟩
  | bdExLe t _ ih =>
    refine ⟨Dioph.ext (dioph_bdExLe_aux t ih.1) fun _ ↦ by simp,
      Dioph.ext (dioph_bdAllLe_aux t ih.2) fun _ ↦ by simp⟩

/-- Every ordered $\Sigma_1$-formula `φ` in `FirstOrder.Language.arithmetic` with `n` bound
variables (and no free variables) defines a Diophantine subset of `Fin n → ℕ`. -/
theorem dioph_realize_of_isOrderSigma1 {n : ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty n} (hφ : φ.IsOrderSigma1) :
    Dioph {xs : Fin n → ℕ | φ.Realize Empty.elim xs} := by
  induction hφ with
  | of_isOrderDelta0 h => exact (dioph_realize_and_not_of_isOrderDelta0 h).1
  | inf _ _ ih₁ ih₂ => exact Dioph.ext (ih₁ D∧ ih₂) fun _ ↦ by simp
  | sup _ _ ih₁ ih₂ => exact Dioph.ext (ih₁ D∨ ih₂) fun _ ↦ by simp
  | bdAllLe t _ ih => exact Dioph.ext (dioph_bdAllLe_aux t ih) fun _ ↦ by simp
  | bdExLe t _ ih => exact Dioph.ext (dioph_bdExLe_aux t ih) fun _ ↦ by simp
  | @ex k ψ _ ih =>
    have hRe : Dioph {u : Option (Fin k) → ℕ | ψ.Realize Empty.elim (u ∘ snocIndex)} :=
      Dioph.reindex_dioph _ snocIndex ih
    refine Dioph.ext (Dioph.ex1_dioph hRe) fun xs ↦ ?_
    simp only [Set.mem_ofPred_eq, BoundedFormula.realize_ex, optionElim_comp_snocIndex]

end FirstOrder.Arithmetic

/-! ### 2. The DPRM Theorem and Hilbert's Tenth Problem -/

private lemma diophFn_natPair {α : Type} {f g : (α → ℕ) → ℕ}
    (df : Dioph.DiophFn f) (dg : Dioph.DiophFn g) :
    Dioph.DiophFn fun v ↦ Nat.pair (f v) (g v) := by
  have df' : Dioph.DiophFn fun v : Option α → ℕ ↦ f (v ∘ some) := Dioph.reindex_diophFn some df
  have dg' : Dioph.DiophFn fun v : Option α → ℕ ↦ g (v ∘ some) := Dioph.reindex_diophFn some dg
  have hS : Dioph {v : Option α → ℕ |
      (f (v ∘ some) < g (v ∘ some) ∧ g (v ∘ some) * g (v ∘ some) + f (v ∘ some) = v none) ∨
        (g (v ∘ some) ≤ f (v ∘ some) ∧
          f (v ∘ some) * f (v ∘ some) + f (v ∘ some) + g (v ∘ some) = v none)} :=
    ((df' D< dg') D∧ ((dg' D* dg' D+ df') D= Dioph.proj_dioph none)) D∨
      ((dg' D≤ df') D∧ (((df' D* df' D+ df') D+ dg') D= Dioph.proj_dioph none))
  refine Dioph.ext hS fun v ↦ ?_
  change ((f (v ∘ some) < g (v ∘ some) ∧ _) ∨ (g (v ∘ some) ≤ f (v ∘ some) ∧ _)) ↔
    Nat.pair (f (v ∘ some)) (g (v ∘ some)) = v none
  rw [Nat.pair]
  split_ifs with h
  · constructor
    · rintro (⟨_, heq⟩ | ⟨hle, _⟩)
      · exact heq
      · omega
    · exact fun heq ↦ Or.inl ⟨h, heq⟩
  · constructor
    · rintro (⟨hlt, _⟩ | ⟨_, heq⟩)
      · exact (h hlt).elim
      · exact heq
    · exact fun heq ↦ Or.inr ⟨Nat.le_of_not_lt h, heq⟩

private def natPairTuple : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, v => Nat.pair (v 0) (natPairTuple (v ∘ Fin.succ))

private def natUnpairTuple : (n : ℕ) → ℕ → Fin n → ℕ
  | 0, _ => Fin.elim0
  | n + 1, k => Fin.cons k.unpair.1 (natUnpairTuple n k.unpair.2)

private lemma natUnpairTuple_natPairTuple {n : ℕ} (v : Fin n → ℕ) :
    natUnpairTuple n (natPairTuple v) = v := by
  induction n with
  | zero => exact funext fun i ↦ i.elim0
  | succ n ih =>
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [natUnpairTuple, natPairTuple]
    · simp only [natUnpairTuple, natPairTuple, Nat.unpair_pair, Fin.cons_succ]
      exact congrFun (ih (v ∘ Fin.succ)) j

private lemma diophFn_natPairTuple {n : ℕ} : Dioph.DiophFn (natPairTuple (n := n)) := by
  induction n with
  | zero => exact Dioph.ext (Dioph.const_dioph 0) fun _ ↦ Iff.rfl
  | succ n ih => exact diophFn_natPair (Dioph.proj_dioph 0) (Dioph.reindex_diophFn Fin.succ ih)

private lemma primrec_fin_ofFn {α σ : Type*} [Primcodable α] [Primcodable σ] {n : ℕ}
    {f : Fin n → α → σ} (hf : ∀ i, Primrec (f i)) :
    Primrec fun a : α ↦ fun i : Fin n ↦ f i a :=
  Primrec.fin_curry.2 <| Primrec₂.swap <| Primrec.fin_curry₁.2 hf

private lemma primrec_natUnpairTuple (n : ℕ) : Primrec (natUnpairTuple n) := by
  induction n with
  | zero => exact primrec_fin_ofFn fun i ↦ i.elim0
  | succ n ih =>
    refine primrec_fin_ofFn fun i ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact (Primrec.fst.comp Primrec.unpair).of_eq fun k ↦ by simp [natUnpairTuple]
    · exact ((Primrec.fin_app.comp (ih.comp (Primrec.snd.comp Primrec.unpair))
        (Primrec.const j))).of_eq fun k ↦ by simp [natUnpairTuple]

/-- **DPRM Theorem (`REPred → Dioph`)**: every computably enumerable subset `S ⊆ (Fin n → ℕ)` is
Diophantine. -/
theorem Dioph.of_rePred {n : ℕ} {S : Set (Fin n → ℕ)} (hS : REPred (· ∈ S)) : Dioph S := by
  let P : ℕ → Prop := fun k ↦ natUnpairTuple n k ∈ S
  have hP : REPred P :=
    REPred.of_manyOneReducible ⟨natUnpairTuple n, (primrec_natUnpairTuple n).to_comp,
      fun _ ↦ Iff.rfl⟩ hS
  obtain ⟨φ, hφ_s1, hφ⟩ := FirstOrder.Arithmetic.exists_isOrderSigma1_of_rePred hP
  have hDioph1 : Dioph {u : Fin 1 → ℕ | φ.Realize Empty.elim u} :=
    FirstOrder.Arithmetic.dioph_realize_of_isOrderSigma1 hφ_s1
  have hRe : Dioph {u : Option (Fin n) → ℕ | φ.Realize Empty.elim ![u none]} :=
    Dioph.ext (Dioph.reindex_dioph (Option (Fin n)) (fun _ : Fin 1 ↦ (none : Option (Fin n)))
      hDioph1) fun u ↦ by
      simp only [Set.mem_ofPred_eq]
      exact iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl))
  refine Dioph.ext (Dioph.diophFn_comp1 hRe diophFn_natPairTuple) fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, Option.elim'_none, hφ, P, natUnpairTuple_natPairTuple]

/-- Every Diophantine subset `S ⊆ (Fin n → ℕ)` is computably enumerable (`REPred`). -/
theorem Dioph.rePred {n : ℕ} {S : Set (Fin n → ℕ)} (hS : Dioph S) : REPred (· ∈ S) :=
  (MvPolynomial.isNatDiophantine_iff_dioph.mpr hS).rePred

/-- **Davis–Putnam–Robinson–Matiyasevič (DPRM) Theorem** for `Dioph`: a subset `S ⊆ (Fin n → ℕ)`
is computably enumerable if and only if it is Diophantine. -/
theorem rePred_iff_dioph {n : ℕ} {S : Set (Fin n → ℕ)} : REPred (· ∈ S) ↔ Dioph S :=
  ⟨Dioph.of_rePred, Dioph.rePred⟩

private lemma rePred_diagonalHaltingFin1 :
    REPred (· ∈ ({v : Fin 1 → ℕ | v 0 ∈ Nat.Partrec.diagonalHaltingSet} : Set (Fin 1 → ℕ))) :=
  REPred.of_manyOneReducible
    ⟨fun v : Fin 1 → ℕ ↦ v 0, (Primrec.fin_app.comp Primrec.id (Primrec.const 0)).to_comp,
      fun _ ↦ Iff.rfl⟩ Nat.Partrec.isOneOneComplete_diagonalHaltingSet.rePred

namespace MvPolynomial

/-- **DPRM Theorem (`REPred → IsNatDiophantine`)**: every computably enumerable subset
`S ⊆ (Fin n → ℕ)` is existentially Diophantine over `ℕ`. -/
theorem isNatDiophantine_of_rePred {n : ℕ} {S : Set (Fin n → ℕ)} (hS : REPred (· ∈ S)) :
    IsNatDiophantine S :=
  isNatDiophantine_iff_dioph.mpr (Dioph.of_rePred hS)

/-- **DPRM Theorem over `ℕ`**: a subset `S ⊆ (Fin n → ℕ)` is computably enumerable if and only if
it is existentially Diophantine over `ℕ`. -/
theorem rePred_iff_isNatDiophantine {n : ℕ} {S : Set (Fin n → ℕ)} :
    REPred (· ∈ S) ↔ IsNatDiophantine S :=
  ⟨isNatDiophantine_of_rePred, IsNatDiophantine.rePred⟩

/-- **DPRM Theorem over `ℤ`**: a subset `T ⊆ (Fin n → ℤ)` is computably enumerable if and only if
it is existentially Diophantine over `ℤ`. -/
theorem rePred_iff_isIntDiophantine {n : ℕ} {T : Set (Fin n → ℤ)} :
    REPred (· ∈ T) ↔ IsIntDiophantine T := by
  refine ⟨fun hT ↦ ?_, IsIntDiophantine.rePred⟩
  have hDiff : Primrec (natDiffTuple (n := n)) :=
    primrec_fin_ofFn fun i ↦
      (Computability.primrec_int_sub.comp
        (Computability.primrec_int_ofNat.comp
          (Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.castAdd n i))))
        (Computability.primrec_int_ofNat.comp
          (Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.natAdd n i))))).of_eq fun _ ↦ by
        simp [natDiffTuple_apply]
  have hPre : REPred (· ∈ natDiffTuple ⁻¹' T) :=
    REPred.of_manyOneReducible ⟨natDiffTuple, hDiff.to_comp, fun _ ↦ Iff.rfl⟩ hT
  exact isIntDiophantine_iff_preimage_natDiffTuple.mpr (isNatDiophantine_of_rePred hPre)

/-- **Hilbert's Tenth Problem over `ℕ`**: there exist a witness arity `m` and a polynomial
`P ∈ MvPolynomial (Fin 1 ⊕ Fin m) ℤ` such that deciding whether `P(e, w) = 0` has a solution
`w : Fin m → ℕ` is undecidable (`¬ ComputablePred`). -/
theorem not_computablePred_exists_eval_nat_eq_zero :
    ∃ (m : ℕ) (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ),
      ¬ ComputablePred fun e : ℕ ↦ ∃ w : Fin m → ℕ,
        MvPolynomial.eval (Sum.elim ![(e : ℤ)] (fun j ↦ (w j : ℤ))) P = 0 := by
  obtain ⟨m, P, hP⟩ :=
    isNatDiophantine_iff.mp (isNatDiophantine_of_rePred rePred_diagonalHaltingFin1)
  refine ⟨m, P, fun hcomp ↦
    Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred ?_⟩
  refine hcomp.of_eq fun e ↦ ?_
  have heq : (fun i : Fin 1 ↦ ((![e] i : ℕ) : ℤ)) = ![(e : ℤ)] := by
    ext i; fin_cases i; rfl
  have h := (hP ![e]).symm
  rw [heq] at h
  exact h

/-- **Hilbert's Tenth Problem over `ℤ`**: there exist a witness arity `m` and a polynomial
`P ∈ MvPolynomial (Fin 1 ⊕ Fin m) ℤ` such that deciding whether `P(e, y) = 0` has an integer
solution `y : Fin m → ℤ` is undecidable (`¬ ComputablePred`). -/
theorem not_computablePred_exists_eval_int_eq_zero :
    ∃ (m : ℕ) (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ),
      ¬ ComputablePred fun e : ℕ ↦ ∃ y : Fin m → ℤ,
        MvPolynomial.eval (Sum.elim ![(e : ℤ)] y) P = 0 := by
  obtain ⟨m, P, hP⟩ := isIntDiophantine_iff.mp
    (isNatDiophantine_iff_image_natCast.mp (isNatDiophantine_of_rePred rePred_diagonalHaltingFin1))
  refine ⟨m, P, fun hcomp ↦
    Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred ?_⟩
  refine hcomp.of_eq fun e ↦ ?_
  have hmem : (![(e : ℤ)] : Fin 1 → ℤ) ∈
      (fun (v : Fin 1 → ℕ) i ↦ (v i : ℤ)) ''
        {v : Fin 1 → ℕ | v 0 ∈ Nat.Partrec.diagonalHaltingSet} ↔
      e ∈ Nat.Partrec.diagonalHaltingSet := by
    constructor
    · rintro ⟨v, hv, hve⟩
      have h0 : (v 0 : ℤ) = (e : ℤ) := congrFun hve 0
      exact (Int.ofNat.inj h0) ▸ hv
    · intro he
      exact ⟨![e], he, funext fun i ↦ by fin_cases i; rfl⟩
  exact (hP ![(e : ℤ)]).symm.trans hmem

end MvPolynomial

/-- **Hilbert's Tenth Problem** in `Poly` form: there exist a witness type `β` and polynomial
`p : Poly (Fin 1 ⊕ β)` such that deciding whether `∃ t : β → ℕ, p (Sum.elim ![e] t) = 0` is
undecidable. -/
theorem Dioph.not_computablePred_solvable :
    ∃ (β : Type) (p : Poly (Fin 1 ⊕ β)),
      ¬ ComputablePred fun e : ℕ ↦ ∃ t : β → ℕ, p (Sum.elim ![e] t) = 0 := by
  obtain ⟨β, p, hp⟩ := Dioph.of_rePred rePred_diagonalHaltingFin1
  refine ⟨β, p, fun hcomp ↦
    Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred ?_⟩
  refine hcomp.of_eq fun e ↦ ?_
  simpa using (hp ![e]).symm

/-! ### 3. Undecidability of Quantifier-Free Arithmetic -/

private def consNat (e : ℕ) (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => e
  | i + 1 => w i

private def numeralTerm : ℕ → QFArithTerm
  | 0 => .zero
  | n + 1 => .add (numeralTerm n) .one

private lemma eval_numeralTerm (x : ℕ → ℕ) (n : ℕ) : (numeralTerm n).eval x = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numeralTerm, ih]

private lemma primrec_numeralTerm : Primrec numeralTerm := by
  have hrec : Primrec (Nat.rec QFArithTerm.zero fun _ ih ↦ QFArithTerm.add ih QFArithTerm.one) :=
    Primrec.nat_rec₁ QFArithTerm.zero
      (QFArithTerm.primrec₂_add.comp Primrec.snd (Primrec.const QFArithTerm.one))
  refine hrec.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [numeralTerm, ih]

private def substVar0 (e : ℕ) : QFArithTerm → QFArithTerm
  | .var 0 => numeralTerm e
  | .var (i + 1) => .var i
  | .zero => .zero
  | .one => .one
  | .add t₁ t₂ => .add (substVar0 e t₁) (substVar0 e t₂)
  | .mul t₁ t₂ => .mul (substVar0 e t₁) (substVar0 e t₂)

private lemma eval_substVar0 (e : ℕ) (t : QFArithTerm) (w : ℕ → ℕ) :
    (substVar0 e t).eval w = t.eval (consNat e w) := by
  induction t with
  | var i => cases i <;> simp [substVar0, consNat, eval_numeralTerm]
  | zero | one => rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ => simp [substVar0, ih₁, ih₂]

private lemma primrec_substVar0 (t : QFArithTerm) : Primrec fun e ↦ substVar0 e t := by
  induction t with
  | var i =>
    cases i with
    | zero => exact primrec_numeralTerm
    | succ i => exact Primrec.const (QFArithTerm.var i)
  | zero => exact Primrec.const QFArithTerm.zero
  | one => exact Primrec.const QFArithTerm.one
  | add _ _ ih₁ ih₂ => exact QFArithTerm.primrec₂_add.comp ih₁ ih₂
  | mul _ _ ih₁ ih₂ => exact QFArithTerm.primrec₂_mul.comp ih₁ ih₂

private lemma exists_pos_neg_qfArithTerm {m : ℕ} (P : MvPolynomial (Fin 1 ⊕ Fin m) ℤ) :
    ∃ posT negT : QFArithTerm, ∀ u : ℕ → ℕ,
      MvPolynomial.eval (Sum.elim ![(u 0 : ℤ)] (fun j : Fin m ↦ (u (j.val + 1) : ℤ))) P =
        (posT.eval u : ℤ) - (negT.eval u : ℤ) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    cases c with
    | ofNat n =>
      refine ⟨numeralTerm n, .zero, fun u ↦ ?_⟩
      simp [eval_numeralTerm]
    | negSucc n =>
      refine ⟨.zero, numeralTerm (n + 1), fun u ↦ ?_⟩
      simp [eval_numeralTerm]
  | add p q ihp ihq =>
    obtain ⟨p₁, p₂, hp⟩ := ihp
    obtain ⟨q₁, q₂, hq⟩ := ihq
    refine ⟨p₁.add q₁, p₂.add q₂, fun u ↦ ?_⟩
    simp only [map_add, hp u, hq u, QFArithTerm.eval_add, Nat.cast_add]
    ring
  | mul_X p s ih =>
    obtain ⟨p₁, p₂, hp⟩ := ih
    let v : QFArithTerm := match s with
      | .inl _ => .var 0
      | .inr j => .var (j.val + 1)
    refine ⟨p₁.mul v, p₂.mul v, fun u ↦ ?_⟩
    simp only [map_mul, MvPolynomial.eval_X, hp u, QFArithTerm.eval_mul, Nat.cast_mul]
    have hv : (v.eval u : ℤ) = Sum.elim ![(u 0 : ℤ)] (fun j : Fin m ↦ (u (j.val + 1) : ℤ)) s := by
      rcases s with i | j
      · fin_cases i; rfl
      · rfl
    rw [hv]
    ring

/-- **Hilbert's Tenth Problem for syntactic equations**: deciding whether a pair of arithmetic
terms `(t₁, t₂)` admits a natural-number solution `t₁.eval x = t₂.eval x` is undecidable. -/
theorem QFArithTerm.not_computablePred_exists_eval_eq :
    ¬ ComputablePred fun p : QFArithTerm × QFArithTerm ↦
      ∃ x : ℕ → ℕ, p.1.eval x = p.2.eval x := by
  intro hcomp
  obtain ⟨m, P, hP_undec⟩ := MvPolynomial.not_computablePred_exists_eval_nat_eq_zero
  obtain ⟨posT, negT, hPN⟩ := exists_pos_neg_qfArithTerm P
  have hred : Primrec fun e : ℕ ↦ (substVar0 e posT, substVar0 e negT) :=
    Primrec.pair (primrec_substVar0 posT) (primrec_substVar0 negT)
  refine hP_undec (ComputablePred.computable_of_manyOneReducible
    ⟨fun e ↦ (substVar0 e posT, substVar0 e negT), hred.to_comp, fun e ↦ ?_⟩ hcomp)
  constructor
  · rintro ⟨w, hw⟩
    let u : ℕ → ℕ := fun i ↦ if hi : i < m then w ⟨i, hi⟩ else 0
    refine ⟨u, ?_⟩
    have hEq := hPN (consNat e u)
    have hCast :
        (Sum.elim ![((consNat e u 0 : ℕ) : ℤ)]
          (fun j : Fin m ↦ ((consNat e u (j.val + 1) : ℕ) : ℤ))) =
        Sum.elim ![(e : ℤ)] (fun j : Fin m ↦ (w j : ℤ)) := by
      ext s; rcases s with i | j
      · fin_cases i; rfl
      · simp [consNat, u]
    rw [hCast, hw] at hEq
    rw [eval_substVar0, eval_substVar0]
    exact Int.ofNat.inj (sub_eq_zero.mp hEq.symm)
  · rintro ⟨w, hw⟩
    refine ⟨fun j : Fin m ↦ w j.val, ?_⟩
    have hEq := hPN (consNat e w)
    have hCast :
        (Sum.elim ![((consNat e w 0 : ℕ) : ℤ)]
          (fun j : Fin m ↦ ((consNat e w (j.val + 1) : ℕ) : ℤ))) =
        Sum.elim ![(e : ℤ)] (fun j : Fin m ↦ (w j.val : ℤ)) := by
      ext s; rcases s with i | j
      · fin_cases i; rfl
      · rfl
    rw [hCast] at hEq
    rw [hEq, ← eval_substVar0 e posT w, ← eval_substVar0 e negT w, hw, sub_self]

namespace QFArithFormula

/-- **Undecidability of Quantifier-Free Arithmetic Satisfiability**: `QFArithFormula.IsSatisfiable`
is not a computable predicate. -/
theorem not_computablePred_isSatisfiable : ¬ ComputablePred IsSatisfiable := by
  intro hcomp
  refine QFArithTerm.not_computablePred_exists_eval_eq ?_
  exact ComputablePred.computable_of_manyOneReducible
    ⟨fun p : QFArithTerm × QFArithTerm ↦ QFArithFormula.eq p.1 p.2,
      primrec₂_eq.to_comp, fun _ ↦ Iff.rfl⟩ hcomp

/-- **Undecidability of Quantifier-Free Arithmetic Unsatisfiability**:
`QFArithFormula.IsUnsatisfiable` is not a computable predicate. -/
theorem not_computablePred_isUnsatisfiable : ¬ ComputablePred IsUnsatisfiable := by
  intro hcomp
  exact not_computablePred_isSatisfiable (hcomp.not.of_eq fun _ ↦ not_not)

end QFArithFormula

end
