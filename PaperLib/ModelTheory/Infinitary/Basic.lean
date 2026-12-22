module

public import TauCeti.ModelTheory.Infinitary.LanguageMap

/-!
# Connective, Language-Map, and Closure Lemmas for Infinitary Formulas

This module provides reusable syntactic helper lemmas for infinitary first-order formulas
(`FirstOrder.Language.BoundedFormulaInf`), complementing
`TauCeti.ModelTheory.Infinitary.Operations`, `TauCeti.ModelTheory.Infinitary.CodedConnectives`,
and `TauCeti.ModelTheory.Infinitary.LanguageMap`: commutation of bound-variable relabelling
(`mapBound`) with derived connectives and existential quantification, and generic closure
principles for iterated quantifier prefixes (`exs`, `exsLast`, `alls`) and coded infinitary
connectives (`iInfAlong`, `iSupAlong`).

## Main declarations

- `FirstOrder.Language.BoundedFormulaInf.mapBound_not`,
  `FirstOrder.Language.BoundedFormulaInf.mapBound_inf`,
  `FirstOrder.Language.BoundedFormulaInf.mapBound_sup`,
  `FirstOrder.Language.BoundedFormulaInf.mapBound_ex`: bound-variable relabelling commutes with
  negation, binary conjunction, binary disjunction, and existential quantification.
- `FirstOrder.Language.BoundedFormulaInf.close_exs`,
  `FirstOrder.Language.BoundedFormulaInf.close_exsLast`,
  `FirstOrder.Language.BoundedFormulaInf.close_alls`,
  `FirstOrder.Language.BoundedFormulaInf.close_iInfAlong`,
  `FirstOrder.Language.BoundedFormulaInf.close_iSupAlong`: predicate closure principles for
  iterated quantifier prefixes and coded infinitary conjunctions and disjunctions.

## References

* Matthew Harrison-Trainor, Miles Kretschmer, *Infinitary Logic Has No Expressive Efficiency
  Over Finitary Logic*, arXiv:2209.05615 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FirstOrder.Language

namespace BoundedFormulaInf

universe u v uα uι uκ

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα}

/-- Bound-variable relabelling commutes with negation of an infinitary bounded formula. -/
@[simp, grind =]
theorem mapBound_not {m n : ℕ} (f : Fin m → Fin n) (φ : L.BoundedFormulaInf ι α m) :
    φ.not.mapBound f = (φ.mapBound f).not := by
  change (φ.imp .falsum).mapBound f = (φ.mapBound f).imp .falsum
  rw [mapBound_imp, mapBound_falsum]

/-- Bound-variable relabelling commutes with binary conjunction of infinitary bounded formulas. -/
@[simp, grind =]
theorem mapBound_inf {m n : ℕ} (f : Fin m → Fin n) (φ ψ : L.BoundedFormulaInf ι α m) :
    (φ ⊓ ψ).mapBound f = φ.mapBound f ⊓ ψ.mapBound f := by
  rw [inf_def, inf_def, mapBound_not, mapBound_imp, mapBound_not]

/-- Bound-variable relabelling commutes with binary disjunction of infinitary bounded formulas. -/
@[simp, grind =]
theorem mapBound_sup {m n : ℕ} (f : Fin m → Fin n) (φ ψ : L.BoundedFormulaInf ι α m) :
    (φ ⊔ ψ).mapBound f = φ.mapBound f ⊔ ψ.mapBound f := by
  rw [sup_def, sup_def, mapBound_imp, mapBound_not]

/-- Past an existential quantifier, bound-variable relabelling extends the slot map by sending the
quantified slot to the new last slot. -/
@[simp, grind =]
theorem mapBound_ex {m n : ℕ} (f : Fin m → Fin n) (φ : L.BoundedFormulaInf ι α (m + 1)) :
    φ.ex.mapBound f = (φ.mapBound (Fin.snoc (fun i ↦ (f i).castSucc) (Fin.last n))).ex := by
  change φ.not.all.not.mapBound f =
    (φ.mapBound (Fin.snoc (fun i ↦ (f i).castSucc) (Fin.last n))).not.all.not
  rw [mapBound_not, mapBound_all, mapBound_not]

/-- Any arity-indexed predicate on infinitary bounded formulas closed under single existential
quantification `ex` is closed under full existential closure `exs`. -/
theorem close_exs {P : ∀ {m}, L.BoundedFormulaInf ι α m → Prop}
    (hex : ∀ {m} {ψ : L.BoundedFormulaInf ι α (m + 1)}, P ψ → P ψ.ex) {n : ℕ}
    {φ : L.BoundedFormulaInf ι α n} (h : P φ) : P φ.exs := by
  induction n with
  | zero => simpa only [exs_zero] using h
  | succ _ ih => simpa only [exs_succ] using ih (hex h)

/-- Any arity-indexed predicate on infinitary bounded formulas closed under single existential
quantification `ex` is closed under quantifying the last `k` bound variables via `exsLast`. -/
theorem close_exsLast {P : ∀ {m}, L.BoundedFormulaInf ι α m → Prop}
    (hex : ∀ {m} {ψ : L.BoundedFormulaInf ι α (m + 1)}, P ψ → P ψ.ex) {n k : ℕ}
    {φ : L.BoundedFormulaInf ι α (n + k)} (h : P φ) : P φ.exsLast := by
  induction k with
  | zero => simpa only [exsLast_zero] using h
  | succ _ ih => simpa only [exsLast_succ] using ih (hex h)

/-- Any arity-indexed predicate on infinitary bounded formulas closed under single universal
quantification `all` is closed under full universal closure `alls`. -/
theorem close_alls {P : ∀ {m}, L.BoundedFormulaInf ι α m → Prop}
    (hall : ∀ {m} {ψ : L.BoundedFormulaInf ι α (m + 1)}, P ψ → P ψ.all) {n : ℕ}
    {φ : L.BoundedFormulaInf ι α n} (h : P φ) : P φ.alls := by
  induction n with
  | zero => simpa only [alls_zero] using h
  | succ _ ih => simpa only [alls_succ] using ih (hall h)

/-- A predicate on infinitary bounded formulas containing `⊤` and closed under carrier-indexed
conjunctions `iInf` is closed under coded conjunctions `iInfAlong c` for any index coding `c`. -/
theorem close_iInfAlong {κ : Type uκ} (c : TauCeti.IndexCoding κ ι) {n : ℕ}
    {P : L.BoundedFormulaInf ι α n → Prop} (htop : P ⊤)
    (hiInf : ∀ {ψs : ι → L.BoundedFormulaInf ι α n}, (∀ i, P (ψs i)) → P (.iInf ψs))
    {φs : κ → L.BoundedFormulaInf ι α n} (h : ∀ k, P (φs k)) :
    P (BoundedFormulaInf.iInfAlong c φs) := by
  rw [iInfAlong_def]
  refine hiInf fun i ↦ ?_
  rcases hdec : c.decode i with _ | k
  · rwa [c.pad_of_decode_none hdec]
  · rw [c.pad_of_decode_some hdec]; exact h k

/-- A predicate on infinitary bounded formulas containing `⊥` and closed under carrier-indexed
disjunctions `iSup` is closed under coded disjunctions `iSupAlong c` for any index coding `c`. -/
theorem close_iSupAlong {κ : Type uκ} (c : TauCeti.IndexCoding κ ι) {n : ℕ}
    {P : L.BoundedFormulaInf ι α n → Prop} (hbot : P ⊥)
    (hiSup : ∀ {ψs : ι → L.BoundedFormulaInf ι α n}, (∀ i, P (ψs i)) → P (.iSup ψs))
    {φs : κ → L.BoundedFormulaInf ι α n} (h : ∀ k, P (φs k)) :
    P (BoundedFormulaInf.iSupAlong c φs) := by
  rw [iSupAlong_def]
  refine hiSup fun i ↦ ?_
  rcases hdec : c.decode i with _ | k
  · rwa [c.pad_of_decode_none hdec]
  · rw [c.pad_of_decode_some hdec]; exact h k

end BoundedFormulaInf

end FirstOrder.Language
