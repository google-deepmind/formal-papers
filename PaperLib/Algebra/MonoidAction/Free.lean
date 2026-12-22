module

public import PaperLib.Algebra.MonoidAction.Congruence
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Closure

import Mathlib.Data.Set.Finite.Lattice

/-!
# Free, Finitely Generated, Monogenic, and Finitely Presented Monoid Actions

This module develops the general theory of free monoid actions (`MulAction.FreeAct` and
`MulAction.FreeRightAct`), explicit finite-chain generation and finite generation of action
congruences (`SMulCon.smulConGen_rel_iff_exists_chain`, `SMulCon.FG`), closure and finite
generation APIs for `SubMulAction`, finitely generated, monogenic, and finitely presented monoid
acts (`MulAction.FG`, `MulAction.IsMonogenic`, `MulAction.FinitePresentation`), presentation
independence of finite presentation (`MulAction.FinitePresentation.ker_fg`), and domain-authentic
witnesses separating monogenic, free, finitely generated, and finitely presented acts.

## Main declarations

- **Opposite regular action equivalence**:
  `MulOpposite.opMulActionEquiv`, `MulOpposite.opMulActionEquiv_def`,
  `MulOpposite.opMulActionEquiv_apply`, `MulOpposite.opMulActionEquiv_symm_apply`.
- **Congruence generation chains, finite generation, and equivalence transport**:
  `SMulCon.smulConGen_rel_iff_exists_chain`, `SMulCon.FG`, `SMulCon.fg_def`,
  `SMulCon.fg_iff_finset`, `SMulCon.fg_bot`, `SMulCon.fg_smulConGen_of_finite`,
  `SMulCon.FG.sup`, `SMulCon.fg_of_finite`, `SMulCon.congr`, `SMulCon.congr_smulConGen`,
  `SMulCon.quotientCongr`, `SMulCon.fg_congr_iff`.
- **`SubMulAction.closure` and `SubMulAction.FG` APIs**:
  `SubMulAction.mem_closure_iff`, `SubMulAction.closure_empty`, `SubMulAction.closure_coe`,
  `SubMulAction.mem_closure_singleton_iff`, `SubMulAction.closure_union`,
  `SubMulAction.closure_iUnion`, `SubMulAction.map_closure`, `SubMulAction.closure_univ`,
  `SubMulAction.fg_def`, `SubMulAction.fg_bot`, `SubMulAction.fg_singleton`,
  `SubMulAction.FG.sup`, `SubMulAction.FG.iSup`, `SubMulAction.FG.map`,
  `SubMulAction.fg_of_finite`, `SubMulAction.fg_iff_mulAction_fg`.
- **Free left and right monoid acts**:
  `MulAction.FreeAct`, `MulAction.FreeRightAct`, `MulAction.FreeRightAct.mk'`,
  `MulAction.FreeAct.equivProd`, `MulAction.FreeAct.of`, `MulAction.FreeAct.lift`,
  `MulAction.FreeAct.liftEquiv`, `MulAction.FreeAct.hom_ext`, `MulAction.FreeAct.mapVar`,
  `MulAction.FreeAct.congrVar`, `MulAction.FreeAct.unitEquiv`,
  `MulAction.FreeRightAct.unitEquiv`, `MulAction.FreeAct.sumEquiv`,
  `MulAction.FreeAct.sigmaEquiv`, `MulAction.FreeAct.exists_lift_of_surjective`.
- **Finitely generated, monogenic, and finitely presented acts**:
  `MulAction.FG`, `MulAction.IsMonogenic`, `MulAction.FinitePresentation`,
  `MulAction.fg_iff_exists_finite_generating_set`, `MulAction.fg_iff_exists_finite_surjective`,
  `MulAction.fg_iff_exists_finite_quotient`, `MulAction.fg_tfae`, `MulAction.orbitHom`,
  `MulAction.rightOrbitHom`, `MulAction.isMonogenic_tfae`, `MulAction.isMonogenic_right_tfae`,
  `MulAction.finitePresentation_iff_exists_finite_quotient`,
  `MulAction.finitePresentation_iff_exists_finite_surjective`,
  `MulAction.FG.of_surjective`, `MulAction.FG.of_equiv`, `MulAction.IsMonogenic.of_surjective`,
  `MulAction.IsMonogenic.of_equiv`, `MulAction.FinitePresentation.of_equiv`,
  `MulAction.IsMonogenic.nonempty`, `MulAction.IsMonogenic.fg`,
  `MulAction.FinitePresentation.fg`, `MulAction.FG.of_isEmpty`,
  `MulAction.FinitePresentation.of_isEmpty`, `MulAction.FG.of_finite`,
  `MulAction.FinitePresentation.of_finite`, `MulAction.FreeAct.fg`,
  `MulAction.FreeAct.finitePresentation`, `MulAction.FreeAct.fg_iff_finite`,
  `MulAction.FreeAct.finitePresentation_iff_finite`, `MulAction.FG.sum`, `MulAction.FG.sigma`,
  `MulAction.FinitePresentation.sum`, `MulAction.FinitePresentation.sigma`.
- **Presentation independence**:
  `MulAction.FinitePresentation.ker_fg`, `MulAction.finitePresentation_quotient_freeAct_iff`,
  `MulAction.finitePresentation_quotient_self_iff`,
  `MulAction.finitePresentation_rightQuotient_self_iff`.
- **Separating witnesses**:
  `MulAction.FreeAct.finitePresentation_and_not_isMonogenic_bool`,
  `MulAction.FreeRightAct.finitePresentation_and_not_isMonogenic_bool`,
  `MulAction.FreeAct.not_fg_nat`, `MulAction.isMonogenic_and_not_free_punit`,
  `MulAction.isMonogenic_and_not_free_multiplicative_nat`,
  `MulAction.exists_isMonogenic_not_finitePresentation`.

## References

* Yang Dandan, Victoria Gould, *Coherency for monoids and purity for their acts*,
  arXiv:2209.01915 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib
open scoped PaperLib.MulActionEquiv

universe u v w

/-! ### 1. Opposite Regular Action Helper -/

namespace MulOpposite

/-- Equivariant bijection identifying the regular right `S`-act on `S`
(`Monoid.toOppositeMulAction`) with the regular left `Sᵐᵒᵖ`-act on `Sᵐᵒᵖ`
(`Monoid.toMulAction`). -/
def opMulActionEquiv (S : Type*) [Monoid S] : S ≃[Sᵐᵒᵖ] Sᵐᵒᵖ where
  __ := MulOpposite.opEquiv
  map_smul' t s := by
    induction t using MulOpposite.rec'
    exact MulOpposite.op_mul s _
/-- Definitional unfolding of `MulOpposite.opMulActionEquiv`. -/
theorem opMulActionEquiv_def (S : Type*) [Monoid S] :
    (opMulActionEquiv S : S → Sᵐᵒᵖ) = MulOpposite.op := rfl
/-- Applying `MulOpposite.opMulActionEquiv S` returns `MulOpposite.op`. -/
@[simp, grind =] theorem opMulActionEquiv_apply {S : Type*} [Monoid S] (s : S) :
    opMulActionEquiv S s = MulOpposite.op s := rfl
/-- Applying `(MulOpposite.opMulActionEquiv S).symm` returns `MulOpposite.unop`. -/
@[simp, grind =] theorem opMulActionEquiv_symm_apply {S : Type*} [Monoid S] (s : Sᵐᵒᵖ) :
    (opMulActionEquiv S).symm s = MulOpposite.unop s :=
  (opMulActionEquiv S).toEquiv.injective (by simp)

end MulOpposite

/-! ### 2. Explicit Congruence Chains, Finite Generation, and Equivalence Transport -/

namespace SMulCon

section ChainFormula

variable {S M : Type*} [Monoid S] [MulAction S M]

private def concatFin {α : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α)
    (i : Fin (m + n)) : α :=
  if h : (i : ℕ) < m then u ⟨i, h⟩ else v ⟨i - m, by omega⟩
private theorem concatFin_of_lt {α : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α)
    {i : Fin (m + n)} (hi : (i : ℕ) < m) : concatFin u v i = u ⟨i, hi⟩ := by
  simp only [concatFin]; split_ifs; rfl
private theorem concatFin_of_ge {α : Type*} {m n : ℕ} (u : Fin m → α) (v : Fin n → α)
    {i : Fin (m + n)} (hi : m ≤ (i : ℕ)) : concatFin u v i = v ⟨i - m, by omega⟩ := by
  simp only [concatFin]; split_ifs with h
  · omega
  · rfl
private theorem smulConGen_of_chain {r : M → M → Prop} :
    ∀ (n : ℕ) {a b : M} (c d : Fin (n + 1) → M) (t : Fin (n + 1) → S),
      (∀ i, r (c i) (d i) ∨ r (d i) (c i)) →
      a = t 0 • c 0 →
      (∀ i : Fin n, t i.castSucc • d i.castSucc = t i.succ • c i.succ) →
      t (.last n) • d (.last n) = b →
      (smulConGen r : SMulCon S M) a b
  | 0, _, _, c, d, t, hrel, ha, _, hb => by
    have hcd : (smulConGen r : SMulCon S M) (c 0) (d 0) :=
      (hrel 0).elim rel_smulConGen_of fun h ↦ (smulConGen r).symm (rel_smulConGen_of h)
    have hlast : (0 : Fin 1) = .last 0 := rfl
    rw [ha, ← hb, ← hlast]
    exact (smulConGen r).smul (t 0) hcd
  | n + 1, _, _, c, d, t, hrel, ha, hstep, hb => by
    have hpref := smulConGen_of_chain n (c ∘ Fin.castSucc) (d ∘ Fin.castSucc)
      (t ∘ Fin.castSucc) (fun i ↦ hrel i.castSucc) ha (fun i ↦ hstep i.castSucc) rfl
    dsimp only [Function.comp_apply] at hpref
    have hlast_rel : (smulConGen r : SMulCon S M)
        (t (.last (n + 1)) • c (.last (n + 1))) (t (.last (n + 1)) • d (.last (n + 1))) :=
      (smulConGen r).smul (t (.last (n + 1))) <|
        (hrel (.last (n + 1))).elim rel_smulConGen_of
          fun h ↦ (smulConGen r).symm (rel_smulConGen_of h)
    have hmid : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [hstep (Fin.last n), hmid] at hpref
    rw [← hb]
    exact (smulConGen r).trans hpref hlast_rel
/-- **Explicit `R`-Sequence Formula for Generated Congruences**: two elements `a, b : M` are
related by `(smulConGen r : SMulCon S M)` if and only if `a = b` or there exists a finite chain of
pairs `(c i, d i)` in the symmetrization of `r` and scalars `t i : S` linking `a = t 0 • c 0` to
`t (.last n) • d (.last n) = b`. -/
theorem smulConGen_rel_iff_exists_chain {r : M → M → Prop} {a b : M} :
    (smulConGen r : SMulCon S M) a b ↔
      a = b ∨ ∃ (n : ℕ) (c d : Fin (n + 1) → M) (t : Fin (n + 1) → S),
        (∀ i, r (c i) (d i) ∨ r (d i) (c i)) ∧
        a = t 0 • c 0 ∧
        (∀ i : Fin n, t i.castSucc • d i.castSucc = t i.succ • c i.succ) ∧
        t (.last n) • d (.last n) = b := by
  refine ⟨fun hab ↦ ?_, fun h ↦ ?_⟩
  · induction hab using smulConGen_induction with
    | of h =>
      exact Or.inr ⟨0, fun _ ↦ _, fun _ ↦ _, fun _ ↦ 1, fun _ ↦ Or.inl h,
        (one_smul S _).symm, fun i ↦ i.elim0, one_smul S _⟩
    | refl _ => exact Or.inl rfl
    | symm _ ih =>
      rcases ih with rfl | ⟨n, c, d, t, hrel, ha, hstep, hb⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨n, fun i ↦ d i.rev, fun i ↦ c i.rev, fun i ↦ t i.rev,
          fun i ↦ (hrel i.rev).symm, ?_, ?_, ?_⟩
        · simpa [Fin.rev_zero] using hb.symm
        · intro i; simpa [Fin.rev_castSucc, Fin.rev_succ] using (hstep i.rev).symm
        · simpa [Fin.rev_last] using ha.symm
    | smul s _ ih =>
      rcases ih with rfl | ⟨n, c, d, t, hrel, ha, hstep, hb⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨n, c, d, fun i ↦ s * t i, hrel, ?_, ?_, ?_⟩
        · rw [mul_smul, ← ha]
        · intro i; rw [mul_smul, mul_smul, hstep i]
        · rw [mul_smul, hb]
    | trans _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨n₁, c₁, d₁, t₁, hrel₁, hx, hstep₁, hy₁⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨n₂, c₂, d₂, t₂, hrel₂, hy₂, hstep₂, hz⟩
        · exact Or.inr ⟨n₁, c₁, d₁, t₁, hrel₁, hx, hstep₁, hy₁⟩
        · let eFin : Fin (n₁ + n₂ + 1 + 1) ≃ Fin ((n₁ + 1) + (n₂ + 1)) := finCongr (by omega)
          let c := fun i ↦ concatFin c₁ c₂ (eFin i)
          let d := fun i ↦ concatFin d₁ d₂ (eFin i)
          let t := fun i ↦ concatFin t₁ t₂ (eFin i)
          refine Or.inr ⟨n₁ + n₂ + 1, c, d, t, ?_, ?_, ?_, ?_⟩
          · intro i
            by_cases hi : (eFin i : ℕ) < n₁ + 1
            · simp only [c, d, concatFin_of_lt _ _ hi]; exact hrel₁ _
            · have hge : n₁ + 1 ≤ (eFin i : ℕ) := by omega
              simp only [c, d, concatFin_of_ge _ _ hge]; exact hrel₂ _
          · have h0 : (eFin 0 : ℕ) < n₁ + 1 := by simp [eFin]
            simp only [c, t, concatFin_of_lt _ _ h0]; exact hx
          · intro i
            by_cases hi : (i : ℕ) < n₁
            · have h₁ : (eFin i.castSucc : ℕ) < n₁ + 1 := by simp [eFin]; omega
              have h₂ : (eFin i.succ : ℕ) < n₁ + 1 := by simp [eFin]; omega
              simp only [c, d, t, concatFin_of_lt _ _ h₁, concatFin_of_lt _ _ h₂]
              exact hstep₁ ⟨i, hi⟩
            · by_cases heq : (i : ℕ) = n₁
              · have h₁ : (eFin i.castSucc : ℕ) < n₁ + 1 := by simp [eFin, heq]
                have h₂ : n₁ + 1 ≤ (eFin i.succ : ℕ) := by simp [eFin, heq]
                simp only [c, d, t, concatFin_of_lt _ _ h₁, concatFin_of_ge _ _ h₂]
                have hlast : (⟨(eFin i.castSucc : ℕ), h₁⟩ : Fin (n₁ + 1)) = .last n₁ := by
                  ext; simp [eFin, heq]
                have hzero : (⟨(eFin i.succ : ℕ) - (n₁ + 1), by omega⟩ : Fin (n₂ + 1)) = 0 := by
                  ext; simp [eFin, heq]
                rw [hlast, hzero, hy₁, hy₂]
              · have h₁ : n₁ + 1 ≤ (eFin i.castSucc : ℕ) := by simp [eFin]; omega
                have h₂ : n₁ + 1 ≤ (eFin i.succ : ℕ) := by simp [eFin]; omega
                simp only [c, d, t, concatFin_of_ge _ _ h₁, concatFin_of_ge _ _ h₂]
                let j : Fin n₂ := ⟨(i : ℕ) - (n₁ + 1), by omega⟩
                have hj₁ : (⟨(eFin i.castSucc : ℕ) - (n₁ + 1), by omega⟩ : Fin (n₂ + 1)) =
                    j.castSucc := by ext; simp [eFin, j]
                have hj₂ : (⟨(eFin i.succ : ℕ) - (n₁ + 1), by omega⟩ : Fin (n₂ + 1)) =
                    j.succ := by ext; simp [eFin, j]; omega
                rw [hj₁, hj₂]
                exact hstep₂ j
          · have hN : n₁ + 1 ≤ (eFin (.last (n₁ + n₂ + 1)) : ℕ) := by simp [eFin]
            simp only [d, t, concatFin_of_ge _ _ hN]
            have hlast : (⟨(eFin (.last (n₁ + n₂ + 1)) : ℕ) - (n₁ + 1), by omega⟩ :
                Fin (n₂ + 1)) = .last n₂ := by ext; simp [eFin]
            rw [hlast, hz]
  · rcases h with rfl | ⟨n, c, d, t, hrel, ha, hstep, hb⟩
    · exact (smulConGen r).refl a
    · exact smulConGen_of_chain n c d t hrel ha hstep hb

end ChainFormula

section FGAndCongr

variable {S M N : Type*} [SMul S M] [SMul S N]

/-- A scalar congruence `c : SMulCon S M` is **finitely generated** if it is generated by a finite
subset `H : Set (M × M)` of pairs. -/
def FG (c : SMulCon S M) : Prop :=
  ∃ H : Set (M × M), H.Finite ∧ c = smulConGen (fun x y ↦ (x, y) ∈ H)
/-- Definitional characterization of `SMulCon.FG`. -/
theorem fg_def {c : SMulCon S M} :
    c.FG ↔ ∃ H : Set (M × M), H.Finite ∧ c = smulConGen (fun x y ↦ (x, y) ∈ H) := Iff.rfl
/-- Characterization of `SMulCon.FG` via a `Finset (M × M)` of generating pairs. -/
theorem fg_iff_finset {c : SMulCon S M} :
    c.FG ↔ ∃ H : Finset (M × M), c = smulConGen (fun x y ↦ (x, y) ∈ H) := by
  simpa [fg_def] using Set.exists_finite_iff_finset (p := fun H ↦
    c = smulConGen (fun x y ↦ (x, y) ∈ H))
/-- The bottom congruence `⊥ : SMulCon S M` is finitely generated (by `∅`). -/
@[simp] theorem fg_bot : (⊥ : SMulCon S M).FG :=
  ⟨∅, Set.finite_empty, le_antisymm bot_le (smulConGen_le.mpr fun _ _ h ↦ h.elim)⟩
/-- Any congruence generated by a finite set of pairs is finitely generated. -/
theorem fg_smulConGen_of_finite {H : Set (M × M)} (hH : H.Finite) :
    (smulConGen (S := S) fun x y ↦ (x, y) ∈ H).FG := ⟨H, hH, rfl⟩
/-- The supremum of two finitely generated scalar congruences is finitely generated. -/
theorem FG.sup {c₁ c₂ : SMulCon S M} (h₁ : c₁.FG) (h₂ : c₂.FG) : (c₁ ⊔ c₂).FG := by
  rcases h₁ with ⟨H₁, hH₁, rfl⟩
  rcases h₂ with ⟨H₂, hH₂, rfl⟩
  refine ⟨H₁ ∪ H₂, hH₁.union hH₂, le_antisymm ?_ ?_⟩
  · exact sup_le (smulConGen_mono fun _ _ h ↦ Or.inl h) (smulConGen_mono fun _ _ h ↦ Or.inr h)
  · exact smulConGen_le.mpr fun _ _ h ↦ h.elim
      (fun h₁ ↦ (le_sup_left : smulConGen _ ≤ _) (rel_smulConGen_of h₁))
      (fun h₂ ↦ (le_sup_right : smulConGen _ ≤ _) (rel_smulConGen_of h₂))
/-- Every scalar congruence on a finite carrier `M` is finitely generated. -/
theorem fg_of_finite [Finite M] (c : SMulCon S M) : c.FG :=
  ⟨{p : M × M | c p.1 p.2}, Set.toFinite _, (smulConGen_of_smulCon c).symm⟩
/-- Order isomorphism `SMulCon S M ≃o SMulCon S N` induced by an equivariant bijection
`e : M ≃[S] N`. -/
def congr (e : M ≃[S] N) : SMulCon S M ≃o SMulCon S N where
  toFun c := SMulCon.comap e.symm.toMulActionHom c
  invFun d := SMulCon.comap e.toMulActionHom d
  left_inv c := ext fun x y ↦ by simp
  right_inv d := ext fun x y ↦ by simp
  map_rel_iff' {c₁ c₂} :=
    ⟨fun h x y hxy ↦ by simpa using h (x := e x) (y := e y) (by simpa using hxy),
     fun h _ _ hxy ↦ h hxy⟩
/-- Definitional unfolding of `SMulCon.congr`. -/
theorem congr_def (e : M ≃[S] N) :
    (congr e : SMulCon S M → SMulCon S N) = fun c ↦ SMulCon.comap e.symm.toMulActionHom c := rfl
/-- `congr e c` relates `x` and `y` iff `c (e.symm x) (e.symm y)`. -/
@[simp, grind =] theorem congr_rel (e : M ≃[S] N) (c : SMulCon S M) (x y : N) :
    congr e c x y ↔ c (e.symm x) (e.symm y) := Iff.rfl
/-- Inverting `SMulCon.congr e` agrees with `SMulCon.congr e.symm`. -/
@[simp, grind =] theorem congr_symm (e : M ≃[S] N) : (congr e).symm = congr e.symm := by
  ext c x y
  change c (e x) (e y) ↔ c (e.symm.symm x) (e.symm.symm y)
  rw [MulActionEquiv.symm_symm]
/-- `SMulCon.congr e` maps `⊥` to `⊥`. -/
theorem congr_bot (e : M ≃[S] N) : congr e ⊥ = ⊥ :=
  map_bot (congr e)
/-- Transporting `smulConGen r` along `e : M ≃[S] N` generates from the transported relation. -/
theorem congr_smulConGen (e : M ≃[S] N) (r : M → M → Prop) :
    congr e (smulConGen r) = smulConGen (fun x y ↦ r (e.symm x) (e.symm y)) := by
  refine le_antisymm ?_ (smulConGen_le.mpr fun _ _ h ↦ rel_smulConGen_of h)
  exact ((congr e).le_symm_apply).mp
    (smulConGen_le.mpr fun _ _ hab ↦ rel_smulConGen_of (by simpa using hab))
/-- Induced equivariant bijection `c.Quotient ≃[S] (congr e c).Quotient` along `e : M ≃[S] N`. -/
def quotientCongr (e : M ≃[S] N) (c : SMulCon S M) :
    c.Quotient ≃[S] (congr e c).Quotient where
  toFun := c.lift ((congr e c).mk'.comp e.toMulActionHom)
    fun _ _ hxy ↦ (congr e c).eq_iff.mpr (by simpa using hxy)
  invFun := (congr e c).lift (c.mk'.comp e.symm.toMulActionHom) fun _ _ hxy ↦ c.eq_iff.mpr hxy
  left_inv q := q.inductionOn fun x ↦ by
    change c.mk' (e.symm (e x)) = c.mk' x
    rw [MulActionEquiv.symm_apply_apply]
  right_inv q := q.inductionOn fun y ↦ by
    change (congr e c).mk' (e (e.symm y)) = (congr e c).mk' y
    rw [MulActionEquiv.apply_symm_apply]
  map_smul' s q := q.inductionOn fun x ↦ by
    change (congr e c).mk' (e (s • x)) = s • (congr e c).mk' (e x)
    rw [map_smul, map_smul]
/-- Definitional unfolding of `SMulCon.quotientCongr`. -/
theorem quotientCongr_def (e : M ≃[S] N) (c : SMulCon S M) :
    (quotientCongr e c).toMulActionHom = c.lift ((congr e c).mk'.comp e.toMulActionHom)
      (fun _ _ hxy ↦ (congr e c).eq_iff.mpr (by simpa using hxy)) := rfl
/-- Evaluating `quotientCongr e c` on `c.mk' x` gives `(congr e c).mk' (e x)`. -/
@[simp, grind =] theorem quotientCongr_mk' (e : M ≃[S] N) (c : SMulCon S M) (x : M) :
    quotientCongr e c (c.mk' x) = (congr e c).mk' (e x) := rfl
/-- Evaluating `(quotientCongr e c).symm` on `(congr e c).mk' y` gives `c.mk' (e.symm y)`. -/
@[simp, grind =] theorem quotientCongr_symm_mk' (e : M ≃[S] N) (c : SMulCon S M) (y : N) :
    (quotientCongr e c).symm ((congr e c).mk' y) = c.mk' (e.symm y) :=
  (quotientCongr e c).toEquiv.injective (by simp)
private theorem FG.congr_aux {e : M ≃[S] N} {c : SMulCon S M} (hc : c.FG) :
    (congr e c).FG := by
  rcases hc with ⟨H, hH, rfl⟩
  refine ⟨Prod.map e e '' H, hH.image _, ?_⟩
  rw [congr_smulConGen]
  congr with x y
  simp only [Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨e.symm x, e.symm y, h, e.apply_symm_apply x, e.apply_symm_apply y⟩,
    fun ⟨a, b, hab, ha, hb⟩ ↦ by subst ha hb; simpa using hab⟩
/-- Transport along an equivariant bijection preserves and reflects `SMulCon.FG`. -/
@[simp, grind =] theorem fg_congr_iff (e : M ≃[S] N) {c : SMulCon S M} :
    (congr e c).FG ↔ c.FG :=
  ⟨fun h ↦ by
    have h' := h.congr_aux (e := e.symm)
    rw [← congr_symm, OrderIso.symm_apply_apply] at h'
    exact h',
   fun h ↦ h.congr_aux⟩

end FGAndCongr

end SMulCon

/-! ### 3. `SubMulAction.closure` and `SubMulAction.FG` APIs -/

namespace SubMulAction

section ClosureSMul

variable {S M N : Type*} [SMul S M] [SMul S N]

private theorem gc_closure_coe :
    GaloisConnection (closure S : Set M → SubMulAction S M) SetLike.coe :=
  fun _ _ ↦ closure_le
/-- The closure of the empty set is `⊥`. -/
@[simp, grind =] theorem closure_empty : closure S (∅ : Set M) = ⊥ := gc_closure_coe.l_bot
/-- Closing the underlying set of an existing `SubMulAction` recovers it. -/
@[simp, grind =] theorem closure_coe (p : SubMulAction S M) : closure S (p : Set M) = p :=
  le_antisymm (closure_le.mpr subset_rfl) subset_closure
/-- Closure of a binary union of sets is the supremum of their closures. -/
@[simp, grind =] theorem closure_union (s t : Set M) :
    closure S (s ∪ t) = closure S s ⊔ closure S t := gc_closure_coe.l_sup
/-- Closure of an indexed union of sets is the indexed supremum of their closures. -/
@[simp, grind =] theorem closure_iUnion {ι : Sort*} (s : ι → Set M) :
    closure S (⋃ i, s i) = ⨆ i, closure S (s i) := gc_closure_coe.l_iSup
/-- Mapping `closure S s` along an equivariant map `f` equals `closure S (f '' s)`. -/
theorem map_closure (f : M →[S] N) (s : Set M) :
    (closure S s).map f = closure S (f '' s) :=
  le_antisymm
    ((gc_map_comap f).l_le (closure_le.mpr (Set.image_subset_iff.mp subset_closure)))
    (closure_le.mpr (Set.image_mono subset_closure))
/-- The closure of `Set.univ` is `⊤`. -/
@[simp, grind =] theorem closure_univ : closure S (Set.univ : Set M) = ⊤ :=
  top_unique subset_closure
/-- Definitional characterization of `SubMulAction.FG`. -/
theorem fg_def {p : SubMulAction S M} :
    p.FG ↔ ∃ s : Set M, s.Finite ∧ p = closure S s := Iff.rfl
/-- The bottom sub-act `⊥` is finitely generated. -/
@[simp] theorem fg_bot : (⊥ : SubMulAction S M).FG :=
  ⟨∅, Set.finite_empty, closure_empty.symm⟩
/-- The sub-act generated by a singleton `{a}` is finitely generated. -/
theorem fg_singleton (a : M) : (closure S ({a} : Set M)).FG :=
  ⟨{a}, Set.finite_singleton a, rfl⟩
/-- Binary supremum of finitely generated sub-acts is finitely generated. -/
theorem FG.sup {p q : SubMulAction S M} (hp : p.FG) (hq : q.FG) : (p ⊔ q).FG := by
  rcases hp with ⟨s, hs, rfl⟩
  rcases hq with ⟨t, ht, rfl⟩
  exact ⟨s ∪ t, hs.union ht, (closure_union s t).symm⟩
/-- Finite indexed supremum of finitely generated sub-acts is finitely generated. -/
theorem FG.iSup {ι : Sort*} [Finite ι] {p : ι → SubMulAction S M}
    (hp : ∀ i, (p i).FG) : (⨆ i, p i).FG := by
  choose s hs hps using hp
  refine ⟨⋃ i, s i, Set.finite_iUnion hs, ?_⟩
  rw [closure_iUnion]
  exact iSup_congr hps
/-- Equivariant image of a finitely generated sub-act is finitely generated. -/
theorem FG.map {p : SubMulAction S M} (f : M →[S] N) (hp : p.FG) : (p.map f).FG := by
  rcases hp with ⟨s, hs, rfl⟩
  exact ⟨f '' s, hs.image f, map_closure f s⟩
/-- Every sub-act with a finite underlying carrier is finitely generated. -/
theorem fg_of_finite {p : SubMulAction S M} [Finite p] : p.FG :=
  ⟨(p : Set M), Set.toFinite (p : Set M), (closure_coe p).symm⟩

end ClosureSMul

section ClosureMonoid

variable {S M : Type*} [Monoid S] [MulAction S M]

/-- Over a monoid `S`, `x ∈ closure S s` holds iff `x = r • a` for some `a ∈ s` and `r : S`. -/
theorem mem_closure_iff {s : Set M} {x : M} :
    x ∈ closure S s ↔ ∃ a ∈ s, ∃ r : S, r • a = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨a, ha, r, hr⟩ ↦ hr ▸ (closure S s).smul_mem r (mem_closure_of_mem ha)⟩
  let q : SubMulAction S M :=
    { carrier := {y : M | ∃ a ∈ s, ∃ r : S, r • a = y}
      smul_mem' := fun t _ ⟨a, ha, r, hy⟩ ↦ ⟨a, ha, t * r, by rw [mul_smul, hy]⟩ }
  have hle : closure S s ≤ q := closure_le.mpr fun a ha ↦ ⟨a, ha, 1, one_smul S a⟩
  exact hle hx
/-- Over a monoid `S`, `x ∈ closure S {a}` holds iff `x = r • a` for some `r : S`. -/
theorem mem_closure_singleton_iff {a x : M} :
    x ∈ closure S ({a} : Set M) ↔ ∃ r : S, r • a = x := by simp [mem_closure_iff]

end ClosureMonoid

end SubMulAction

/-! ### 4. Free Monoid Acts (`MulAction.FreeAct`, `MulAction.FreeRightAct`) -/

namespace MulAction

/-- The **free monoid act** `FreeAct S X` on a generator type `X` over scalars `S`, consisting of
formal pairs `⟨var, scalar⟩` (`var : X`, `scalar : S`) with scalar multiplication acting solely on
the `scalar` coordinate (`t • ⟨x, s⟩ = ⟨x, t * s⟩`). Using a dedicated structure avoids any
typeclass diamond with the diagonal product action `Prod.mulAction` on `X × S`. -/
@[ext]
structure FreeAct (S X : Type*) where
  /-- The generator coordinate in `X`. -/
  var : X
  /-- The scalar coordinate in `S`. -/
  scalar : S
/-- Pointwise characterization of equality in `MulAction.FreeAct`. -/
add_decl_doc FreeAct.ext_iff
/-- The **free right `S`-act** on `X`, defined as `MulAction.FreeAct Sᵐᵒᵖ X` so that all theorems
on `MulAction.FreeAct` specialize directly to right `S`-acts `[MulAction Sᵐᵒᵖ A]`. -/
abbrev FreeRightAct (S X : Type*) : Type _ := FreeAct Sᵐᵒᵖ X

namespace FreeAct

section Basic

variable {S X : Type*}

/-- Left scalar multiplication on `FreeAct S X` via `t • a = ⟨a.var, t * a.scalar⟩`. -/
instance instSMul [Mul S] : SMul S (FreeAct S X) where
  smul t a := ⟨a.var, t * a.scalar⟩
/-- Definitional unfolding of scalar multiplication on `FreeAct S X`. -/
theorem smul_def [Mul S] (t : S) (a : FreeAct S X) : t • a = ⟨a.var, t * a.scalar⟩ := rfl
/-- Scalar multiplication on `FreeAct S X` preserves `var`. -/
@[simp, grind =] theorem var_smul [Mul S] (t : S) (a : FreeAct S X) : (t • a).var = a.var := rfl
/-- Scalar multiplication on `FreeAct S X` multiplies `scalar` on the left. -/
@[simp, grind =] theorem scalar_smul [Mul S] (t : S) (a : FreeAct S X) :
    (t • a).scalar = t * a.scalar := rfl
/-- Scalar multiplication on an explicit pair `⟨x, s⟩ : FreeAct S X` yields `⟨x, t * s⟩`. -/
@[simp, grind =] theorem mk_smul [Mul S] (t : S) (x : X) (s : S) :
    t • (⟨x, s⟩ : FreeAct S X) = ⟨x, t * s⟩ := rfl
/-- Monoid action of `S` on `FreeAct S X`. -/
instance instMulAction [Monoid S] : MulAction S (FreeAct S X) where
  one_smul a := FreeAct.ext rfl (one_mul a.scalar)
  mul_smul s t a := FreeAct.ext rfl (mul_assoc s t a.scalar)
/-- Underlying bijection `FreeAct S X ≃ X × S` forgetting the action structure. -/
def equivProd : FreeAct S X ≃ X × S where
  toFun a := (a.var, a.scalar)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Definitional unfolding of `FreeAct.equivProd`. -/
theorem equivProd_def :
    (equivProd : FreeAct S X ≃ X × S) =
      ⟨fun a ↦ (a.var, a.scalar), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
/-- Evaluating `FreeAct.equivProd` extracts `(a.var, a.scalar)`. -/
@[simp, grind =] theorem equivProd_apply (a : FreeAct S X) : equivProd a = (a.var, a.scalar) := rfl
/-- Evaluating `FreeAct.equivProd.symm` constructs `⟨p.1, p.2⟩`. -/
@[simp, grind =] theorem equivProd_symm_apply (p : X × S) :
    (equivProd : FreeAct S X ≃ X × S).symm p = ⟨p.1, p.2⟩ := rfl
/-- Decidable equality on `FreeAct S X` from `[DecidableEq S]` and `[DecidableEq X]`. -/
instance instDecidableEq [DecidableEq S] [DecidableEq X] : DecidableEq (FreeAct S X) :=
  equivProd.decidableEq
/-- `FreeAct S X` is empty whenever `X` is empty. -/
instance instIsEmpty [IsEmpty X] : IsEmpty (FreeAct S X) := ⟨fun a ↦ isEmptyElim a.var⟩
/-- `FreeAct S X` is nonempty whenever both `S` and `X` are nonempty. -/
instance instNonempty [hS : Nonempty S] [hX : Nonempty X] : Nonempty (FreeAct S X) :=
  let ⟨s⟩ := hS; let ⟨x⟩ := hX; ⟨⟨x, s⟩⟩
/-- `FreeAct S X` is finite whenever both `S` and `X` are finite. -/
instance instFinite [Finite S] [Finite X] : Finite (FreeAct S X) :=
  Finite.of_equiv (X × S) equivProd.symm
/-- Canonical `Fintype` instance on `FreeAct S X` from `[Fintype S]` and `[Fintype X]`. -/
instance instFintype [Fintype S] [Fintype X] : Fintype (FreeAct S X) :=
  Fintype.ofEquiv (X × S) equivProd.symm

end Basic

section Universal

variable {S X Y Z A B : Type*} [Monoid S]

variable (S) in
/-- Canonical insertion `X → FreeAct S X` sending a generator `x` to `⟨x, 1⟩`. -/
def of (x : X) : FreeAct S X := ⟨x, 1⟩
variable (S) in
/-- Definitional unfolding of `FreeAct.of`. -/
theorem of_def (x : X) : of S x = (⟨x, 1⟩ : FreeAct S X) := rfl
/-- The generator coordinate of `FreeAct.of S x` is `x`. -/
@[simp, grind =] theorem var_of (x : X) : (of S x).var = x := rfl
/-- The scalar coordinate of `FreeAct.of S x` is `1`. -/
@[simp, grind =] theorem scalar_of (x : X) : (of S x).scalar = (1 : S) := rfl
/-- Acting by `s : S` on `FreeAct.of S x` yields `⟨x, s⟩`. -/
@[simp, grind =] theorem smul_of (s : S) (x : X) : s • of S x = ⟨x, s⟩ :=
  FreeAct.ext rfl (mul_one s)
/-- Every element `a : FreeAct S X` decomposes as `a.scalar • of S a.var`. -/
theorem smul_of_var (a : FreeAct S X) : a.scalar • of S a.var = a :=
  smul_of a.scalar a.var
variable (S) in
/-- The generator insertion `FreeAct.of S` is injective. -/
theorem of_injective : Function.Injective (of S (X := X)) := fun _ _ h ↦ congrArg var h
/-- `FreeAct.of S x = FreeAct.of S y` holds iff `x = y`. -/
@[simp, grind =] theorem of_inj {x y : X} : of S x = of S y ↔ x = y := (of_injective S).eq_iff
/-- **Universal lift out of `FreeAct S X`**: extends any function `f : X → A` to the unique
`S`-equivariant map `FreeAct S X →[S] A` sending `⟨x, s⟩ ↦ s • f x`. -/
def lift [MulAction S A] (f : X → A) : FreeAct S X →[S] A where
  toFun a := a.scalar • f a.var
  map_smul' t a := mul_smul t a.scalar (f a.var)
/-- Definitional unfolding of `FreeAct.lift`. -/
theorem lift_def [MulAction S A] (f : X → A) :
    lift f = ⟨fun a : FreeAct S X ↦ a.scalar • f a.var, fun t a ↦ mul_smul t a.scalar _⟩ := rfl
/-- Evaluating `FreeAct.lift f` on `⟨x, s⟩` yields `s • f x`. -/
@[simp, grind =] theorem lift_apply [MulAction S A] (f : X → A) (x : X) (s : S) :
    lift f (⟨x, s⟩ : FreeAct S X) = s • f x := rfl
/-- Coordinate formula for `FreeAct.lift` on an arbitrary `a : FreeAct S X`. -/
theorem lift_apply_var [MulAction S A] (f : X → A) (a : FreeAct S X) :
    lift f a = a.scalar • f a.var := rfl
/-- Evaluating `FreeAct.lift f` on `FreeAct.of S x` recovers `f x`. -/
@[simp, grind =] theorem lift_of [MulAction S A] (f : X → A) (x : X) :
    lift f (of S x) = f x := one_smul S (f x)
/-- Two `S`-equivariant maps out of `FreeAct S X` are equal iff they agree on all generators
`of S x`. -/
@[ext] theorem hom_ext [MulAction S A] {φ ψ : FreeAct S X →[S] A}
    (h : ∀ x : X, φ (of S x) = ψ (of S x)) : φ = ψ :=
  MulActionHom.ext fun ⟨x, s⟩ ↦ by rw [← smul_of, φ.map_smul, ψ.map_smul, h x]
variable (S X A) in
/-- **Universal Property of Free Monoid Acts**: restriction along `FreeAct.of S` gives a bijection
`(FreeAct S X →[S] A) ≃ (X → A)` with inverse `FreeAct.lift`. -/
def liftEquiv [MulAction S A] : (FreeAct S X →[S] A) ≃ (X → A) where
  toFun φ x := φ (of S x)
  invFun := lift
  left_inv φ := hom_ext fun x ↦ lift_of (fun y ↦ φ (of S y)) x
  right_inv f := funext fun x ↦ lift_of f x
variable (S X A) in
/-- Definitional unfolding of `FreeAct.liftEquiv`. -/
theorem liftEquiv_def [MulAction S A] :
    (liftEquiv S X A : (FreeAct S X →[S] A) → (X → A)) = fun φ x ↦ φ (of S x) := rfl
/-- Applying `FreeAct.liftEquiv S X A` restricts `φ` along `FreeAct.of S`. -/
@[simp, grind =] theorem liftEquiv_apply [MulAction S A] (φ : FreeAct S X →[S] A) (x : X) :
    liftEquiv S X A φ x = φ (of S x) := rfl
/-- Applying `(FreeAct.liftEquiv S X A).symm` computes `FreeAct.lift`. -/
@[simp, grind =] theorem liftEquiv_symm_apply [MulAction S A] (f : X → A) :
    (liftEquiv S X A).symm f = lift f := rfl
variable (S) in
/-- Covariant functoriality of `FreeAct S` in the generator type `X`. -/
def mapVar (f : X → Y) : FreeAct S X →[S] FreeAct S Y where
  toFun a := ⟨f a.var, a.scalar⟩
  map_smul' _ _ := rfl
variable (S) in
/-- Definitional unfolding of `FreeAct.mapVar`. -/
theorem mapVar_def (f : X → Y) :
    mapVar S f = ⟨fun a ↦ ⟨f a.var, a.scalar⟩, fun _ _ ↦ rfl⟩ := rfl
/-- Evaluating `FreeAct.mapVar S f` on `⟨x, s⟩` yields `⟨f x, s⟩`. -/
@[simp, grind =] theorem mapVar_mk (f : X → Y) (x : X) (s : S) :
    mapVar S f ⟨x, s⟩ = ⟨f x, s⟩ := rfl
/-- `FreeAct.mapVar S f` commutes with `FreeAct.of S`. -/
@[simp, grind =] theorem mapVar_of (f : X → Y) (x : X) : mapVar S f (of S x) = of S (f x) := rfl
/-- `FreeAct.mapVar S f` maps the generator coordinate by `f`. -/
@[simp, grind =] theorem var_mapVar (f : X → Y) (a : FreeAct S X) :
    (mapVar S f a).var = f a.var := rfl
/-- `FreeAct.mapVar S f` preserves the scalar coordinate. -/
@[simp, grind =] theorem scalar_mapVar (f : X → Y) (a : FreeAct S X) :
    (mapVar S f a).scalar = a.scalar := rfl
/-- `FreeAct.mapVar S` preserves the identity map. -/
@[simp, grind =] theorem mapVar_id : mapVar S (id : X → X) = MulActionHom.id S := rfl
/-- `FreeAct.mapVar S` preserves function composition. -/
@[simp, grind =] theorem mapVar_comp (g : Y → Z) (f : X → Y) :
    mapVar S (g ∘ f) = (mapVar S g).comp (mapVar S f) := rfl
variable (S) in
/-- Equivariant bijection `FreeAct S X ≃[S] FreeAct S Y` induced by a bijection `e : X ≃ Y`. -/
def congrVar (e : X ≃ Y) : FreeAct S X ≃[S] FreeAct S Y where
  toFun a := ⟨e a.var, a.scalar⟩
  invFun b := ⟨e.symm b.var, b.scalar⟩
  left_inv a := FreeAct.ext (e.symm_apply_apply a.var) rfl
  right_inv b := FreeAct.ext (e.apply_symm_apply b.var) rfl
  map_smul' _ _ := rfl
variable (S) in
/-- Definitional unfolding of `FreeAct.congrVar`. -/
theorem congrVar_def (e : X ≃ Y) :
    (congrVar S e : FreeAct S X → FreeAct S Y) = fun a ↦ ⟨e a.var, a.scalar⟩ := rfl
/-- Evaluating `FreeAct.congrVar S e` on `⟨x, s⟩` yields `⟨e x, s⟩`. -/
@[simp, grind =] theorem congrVar_mk (e : X ≃ Y) (x : X) (s : S) :
    congrVar S e ⟨x, s⟩ = ⟨e x, s⟩ := rfl
/-- `FreeAct.congrVar S e` maps `FreeAct.of S x` to `FreeAct.of S (e x)`. -/
@[simp, grind =] theorem congrVar_of (e : X ≃ Y) (x : X) :
    congrVar S e (of S x) = of S (e x) := rfl
/-- Inverting `FreeAct.congrVar S e` agrees with `FreeAct.congrVar S e.symm`. -/
@[simp, grind =] theorem congrVar_symm (e : X ≃ Y) :
    (congrVar S e).symm = congrVar S e.symm :=
  MulActionEquiv.ext fun b ↦ (congrVar S e).toEquiv.injective (by rcases b with ⟨y, s⟩; simp)
/-- `FreeAct.congrVar S (Equiv.refl X)` is `MulActionEquiv.refl S (FreeAct S X)`. -/
@[simp, grind =] theorem congrVar_refl :
    congrVar S (Equiv.refl X) = MulActionEquiv.refl S (FreeAct S X) :=
  MulActionEquiv.ext fun ⟨_, _⟩ ↦ by simp
/-- Composition of generator equivalences commutes with `FreeAct.congrVar`. -/
theorem congrVar_trans (e₁ : X ≃ Y) (e₂ : Y ≃ Z) :
    congrVar S (e₁.trans e₂) = (congrVar S e₁).trans (congrVar S e₂) :=
  MulActionEquiv.ext fun ⟨_, _⟩ ↦ by simp
variable (S) in
/-- The free left `S`-act on `Unit` is `S`-equivariantly isomorphic to the regular `S`-act `S`. -/
def unitEquiv : FreeAct S Unit ≃[S] S where
  toFun a := a.scalar
  invFun s := ⟨(), s⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv _ := rfl
  map_smul' _ _ := rfl
variable (S) in
/-- Definitional unfolding of `FreeAct.unitEquiv`. -/
theorem unitEquiv_def : (unitEquiv S : FreeAct S Unit → S) = FreeAct.scalar := rfl
/-- Evaluating `FreeAct.unitEquiv S` extracts `a.scalar`. -/
@[simp, grind =] theorem unitEquiv_apply (a : FreeAct S Unit) : unitEquiv S a = a.scalar := rfl
/-- Evaluating `(FreeAct.unitEquiv S).symm` sends `s : S` to `⟨(), s⟩`. -/
@[simp, grind =] theorem unitEquiv_symm_apply (s : S) : (unitEquiv S).symm s = ⟨(), s⟩ :=
  (unitEquiv S).toEquiv.injective (by simp)
/-- Binary coproduct decomposition `FreeAct S (X ⊕ Y) ≃[S] FreeAct S X ⊕ FreeAct S Y`. -/
def sumEquiv : FreeAct S (X ⊕ Y) ≃[S] FreeAct S X ⊕ FreeAct S Y where
  toFun a := match a.var with
    | .inl x => .inl ⟨x, a.scalar⟩
    | .inr y => .inr ⟨y, a.scalar⟩
  invFun := Sum.elim (fun a ↦ ⟨.inl a.var, a.scalar⟩) (fun b ↦ ⟨.inr b.var, b.scalar⟩)
  left_inv a := by rcases a with ⟨x | y, s⟩ <;> rfl
  right_inv z := by rcases z with ⟨x, s⟩ | ⟨y, s⟩ <;> rfl
  map_smul' _ a := by rcases a with ⟨x | y, s⟩ <;> rfl
/-- Definitional unfolding of `FreeAct.sumEquiv`. -/
theorem sumEquiv_def :
    (sumEquiv : FreeAct S (X ⊕ Y) → FreeAct S X ⊕ FreeAct S Y) =
      fun a ↦ match a.var with | .inl x => .inl ⟨x, a.scalar⟩ | .inr y => .inr ⟨y, a.scalar⟩ := rfl
/-- `FreeAct.sumEquiv` maps `⟨.inl x, s⟩` to `.inl ⟨x, s⟩`. -/
@[simp, grind =] theorem sumEquiv_mk_inl (x : X) (s : S) :
    sumEquiv (⟨.inl x, s⟩ : FreeAct S (X ⊕ Y)) = .inl ⟨x, s⟩ := rfl
/-- `FreeAct.sumEquiv` maps `⟨.inr y, s⟩` to `.inr ⟨y, s⟩`. -/
@[simp, grind =] theorem sumEquiv_mk_inr (y : Y) (s : S) :
    sumEquiv (⟨.inr y, s⟩ : FreeAct S (X ⊕ Y)) = .inr ⟨y, s⟩ := rfl
/-- `FreeAct.sumEquiv` maps `FreeAct.of S (.inl x)` to `.inl (FreeAct.of S x)`. -/
@[simp, grind =] theorem sumEquiv_of_inl (x : X) :
    sumEquiv (of S (.inl x : X ⊕ Y)) = .inl (of S x) := rfl
/-- `FreeAct.sumEquiv` maps `FreeAct.of S (.inr y)` to `.inr (FreeAct.of S y)`. -/
@[simp, grind =] theorem sumEquiv_of_inr (y : Y) :
    sumEquiv (of S (.inr y : X ⊕ Y)) = .inr (of S y) := rfl
/-- `FreeAct.sumEquiv.symm` on `.inl a` yields `⟨.inl a.var, a.scalar⟩`. -/
@[simp, grind =] theorem sumEquiv_symm_inl (a : FreeAct S X) :
    (sumEquiv : FreeAct S (X ⊕ Y) ≃[S] FreeAct S X ⊕ FreeAct S Y).symm (.inl a) =
      ⟨.inl a.var, a.scalar⟩ :=
  (sumEquiv : FreeAct S (X ⊕ Y) ≃[S] FreeAct S X ⊕ FreeAct S Y).toEquiv.injective
    (by rcases a with ⟨_, _⟩; simp)
/-- `FreeAct.sumEquiv.symm` on `.inr b` yields `⟨.inr b.var, b.scalar⟩`. -/
@[simp, grind =] theorem sumEquiv_symm_inr (b : FreeAct S Y) :
    (sumEquiv : FreeAct S (X ⊕ Y) ≃[S] FreeAct S X ⊕ FreeAct S Y).symm (.inr b) =
      ⟨.inr b.var, b.scalar⟩ :=
  (sumEquiv : FreeAct S (X ⊕ Y) ≃[S] FreeAct S X ⊕ FreeAct S Y).toEquiv.injective
    (by rcases b with ⟨_, _⟩; simp)
/-- Indexed coproduct decomposition `FreeAct S (Σ i, X i) ≃[S] Σ i, FreeAct S (X i)`. -/
def sigmaEquiv {ι : Type*} {X : ι → Type*} :
    FreeAct S (Σ i, X i) ≃[S] Σ i, FreeAct S (X i) where
  toFun a := ⟨a.var.1, ⟨a.var.2, a.scalar⟩⟩
  invFun z := ⟨⟨z.1, z.2.var⟩, z.2.scalar⟩
  left_inv a := by rcases a with ⟨⟨i, x⟩, s⟩; rfl
  right_inv z := by rcases z with ⟨i, ⟨x, s⟩⟩; rfl
  map_smul' _ _ := rfl
/-- Definitional unfolding of `FreeAct.sigmaEquiv`. -/
theorem sigmaEquiv_def {ι : Type*} {X : ι → Type*} :
    (sigmaEquiv : FreeAct S (Σ i, X i) → Σ i, FreeAct S (X i)) =
      fun a ↦ ⟨a.var.1, ⟨a.var.2, a.scalar⟩⟩ := rfl
/-- `FreeAct.sigmaEquiv` maps `⟨⟨i, x⟩, s⟩` to `⟨i, ⟨x, s⟩⟩`. -/
@[simp, grind =] theorem sigmaEquiv_mk {ι : Type*} {X : ι → Type*} (i : ι) (x : X i) (s : S) :
    sigmaEquiv (⟨⟨i, x⟩, s⟩ : FreeAct S (Σ j, X j)) = ⟨i, ⟨x, s⟩⟩ := rfl
/-- `FreeAct.sigmaEquiv` maps `FreeAct.of S ⟨i, x⟩` to `⟨i, FreeAct.of S x⟩`. -/
@[simp, grind =] theorem sigmaEquiv_of {ι : Type*} {X : ι → Type*} (i : ι) (x : X i) :
    sigmaEquiv (of S (⟨i, x⟩ : Σ j, X j)) = ⟨i, of S x⟩ := rfl
/-- `FreeAct.sigmaEquiv.symm` maps `⟨i, a⟩` to `⟨⟨i, a.var⟩, a.scalar⟩`. -/
@[simp, grind =] theorem sigmaEquiv_symm_mk {ι : Type*} {X : ι → Type*}
    (i : ι) (a : FreeAct S (X i)) :
    (sigmaEquiv : FreeAct S (Σ j, X j) ≃[S] Σ j, FreeAct S (X j)).symm ⟨i, a⟩ =
      ⟨⟨i, a.var⟩, a.scalar⟩ :=
  (sigmaEquiv : FreeAct S (Σ j, X j) ≃[S] Σ j, FreeAct S (X j)).toEquiv.injective
    (by rcases a with ⟨_, _⟩; simp)
/-- **Projectivity of Free Monoid Acts**: every `S`-morphism `π : FreeAct S X →[S] A` lifts across
any surjective `S`-morphism `ψ : B →[S] A`. -/
theorem exists_lift_of_surjective [MulAction S A] [MulAction S B] {ψ : B →[S] A}
    (hψ : Function.Surjective ψ) (π : FreeAct S X →[S] A) :
    ∃ α : FreeAct S X →[S] B, ψ.comp α = π := by
  choose g hg using fun x : X ↦ hψ (π (of S x))
  exact ⟨lift g, hom_ext fun x ↦ by simp [hg x]⟩

end Universal

end FreeAct

namespace FreeRightAct

/-- Formal right-act pair constructor `xs` (`⟨x, MulOpposite.op s⟩`) in `FreeRightAct S X`. -/
def mk' {S X : Type*} (x : X) (s : S) : FreeRightAct S X := ⟨x, MulOpposite.op s⟩
/-- Definitional unfolding of `FreeRightAct.mk'`. -/
theorem mk'_def {S X : Type*} (x : X) (s : S) :
    mk' x s = (⟨x, MulOpposite.op s⟩ : FreeRightAct S X) := rfl
/-- Generator coordinate of `FreeRightAct.mk' x s`. -/
@[simp, grind =] theorem var_mk' {S X : Type*} (x : X) (s : S) : (mk' x s).var = x := rfl
/-- Scalar coordinate of `FreeRightAct.mk' x s`. -/
@[simp, grind =] theorem scalar_mk' {S X : Type*} (x : X) (s : S) :
    (mk' x s).scalar = MulOpposite.op s := rfl
/-- Injectivity of `FreeRightAct.mk'` in both coordinates. -/
@[simp, grind =] theorem mk'_inj {S X : Type*} {x₁ x₂ : X} {s₁ s₂ : S} :
    mk' x₁ s₁ = mk' x₂ s₂ ↔ x₁ = x₂ ∧ s₁ = s₂ := by simp [mk'_def]
/-- Right scalar action of `t : S` (`MulOpposite.op t`) on `FreeRightAct.mk' x s` yields
`mk' x (s * t)`. -/
@[simp, grind =] theorem smul_mk' {S X : Type*} [Mul S] (t : S) (x : X) (s : S) :
    MulOpposite.op t • mk' x s = mk' x (s * t) :=
  FreeAct.ext rfl (MulOpposite.op_mul s t).symm
/-- The free right `S`-act on `Unit` is `Sᵐᵒᵖ`-equivariantly isomorphic to the regular right
`S`-act `S`. -/
def unitEquiv (S : Type*) [Monoid S] : FreeRightAct S Unit ≃[Sᵐᵒᵖ] S where
  toFun a := MulOpposite.unop a.scalar
  invFun s := mk' () s
  left_inv a := FreeAct.ext rfl (MulOpposite.op_unop a.scalar)
  right_inv s := MulOpposite.unop_op s
  map_smul' t _ := by induction t using MulOpposite.rec'; rfl
/-- Definitional unfolding of `FreeRightAct.unitEquiv`. -/
theorem unitEquiv_def (S : Type*) [Monoid S] :
    (unitEquiv S : FreeRightAct S Unit → S) = fun a ↦ MulOpposite.unop a.scalar := rfl
/-- Evaluating `FreeRightAct.unitEquiv S` unops the scalar coordinate. -/
@[simp, grind =] theorem unitEquiv_apply {S : Type*} [Monoid S] (a : FreeRightAct S Unit) :
    unitEquiv S a = MulOpposite.unop a.scalar := rfl
/-- Evaluating `(FreeRightAct.unitEquiv S).symm` sends `s : S` to `FreeRightAct.mk' () s`. -/
@[simp, grind =] theorem unitEquiv_symm_apply {S : Type*} [Monoid S] (s : S) :
    (unitEquiv S).symm s = mk' () s :=
  (unitEquiv S).toEquiv.injective (by simp)

end FreeRightAct

end MulAction

/-! ### 5. Finitely Generated, Monogenic, and Finitely Presented Acts -/

namespace MulAction

/-- An action of `S` on `A` is **finitely generated** if its top sub-act `(⊤ : SubMulAction S A)`
is finitely generated. -/
def FG (S A : Type*) [SMul S A] : Prop := (⊤ : SubMulAction S A).FG
/-- Definitional unfolding of `MulAction.FG`. -/
theorem fg_def {S A : Type*} [SMul S A] : FG S A ↔ (⊤ : SubMulAction S A).FG := Iff.rfl
/-- An action of `S` on `A` is **monogenic** (or cyclic) if some single element `a : A` generates
all of `A` under scalar multiplication by `S` (in particular, `A` is nonempty). -/
def IsMonogenic (S A : Type*) [SMul S A] : Prop := ∃ a : A, ∀ b : A, ∃ s : S, s • a = b
/-- Definitional unfolding of `MulAction.IsMonogenic`. -/
theorem isMonogenic_def {S A : Type*} [SMul S A] :
    IsMonogenic S A ↔ ∃ a : A, ∀ b : A, ∃ s : S, s • a = b := Iff.rfl
/-- A monoid act `A` over `S` is **finitely presented** if it is `S`-equivariantly isomorphic to
the quotient of a finitely generated free act `FreeAct S (Fin n)` by a finitely generated
congruence `ρ`. Using `Fin n` keeps `FinitePresentation` free of auxiliary universe parameters. -/
def FinitePresentation (S A : Type*) [Monoid S] [MulAction S A] : Prop :=
  ∃ (n : ℕ) (ρ : SMulCon S (FreeAct S (Fin n))), ρ.FG ∧ Nonempty (ρ.Quotient ≃[S] A)
/-- Definitional unfolding of `MulAction.FinitePresentation`. -/
theorem finitePresentation_def {S A : Type*} [Monoid S] [MulAction S A] :
    FinitePresentation S A ↔
      ∃ (n : ℕ) (ρ : SMulCon S (FreeAct S (Fin n))), ρ.FG ∧ Nonempty (ρ.Quotient ≃[S] A) :=
  Iff.rfl

end MulAction

namespace SubMulAction

/-- A sub-act `p : SubMulAction S A` is finitely generated iff the induced action on `p` satisfies
`MulAction.FG S p`. -/
theorem fg_iff_mulAction_fg {S A : Type*} [SMul S A] {p : SubMulAction S A} :
    p.FG ↔ MulAction.FG S p := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · rcases hp with ⟨s, hs, hp_eq⟩
    have hs_sub : s ⊆ (p : Set A) := hp_eq ▸ subset_closure
    refine ⟨Subtype.val ⁻¹' s, hs.preimage Subtype.coe_injective.injOn, (top_unique ?_).symm⟩
    intro y _
    refine mem_closure.mpr fun q hq ↦ ?_
    have hs_map : s ⊆ (q.map p.subtype : Set A) := fun x hx ↦ ⟨⟨x, hs_sub hx⟩, hq hx, rfl⟩
    have hy_mem : y.val ∈ q.map p.subtype :=
        (closure_le.mpr hs_map) (by rw [← hp_eq]; exact y.property)
    rcases hy_mem with ⟨z, hz, hzy⟩
    have hzy_eq : z = y := Subtype.ext hzy
    exact hzy_eq ▸ hz
  · have hmap : ((⊤ : SubMulAction S p).map p.subtype).FG := hp.map p.subtype
    have heq : (⊤ : SubMulAction S p).map p.subtype = p := by
      ext x
      exact ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩⟩
    rwa [heq] at hmap

end SubMulAction

namespace MulAction

section Characterizations

/-- Over a monoid `S`, `MulAction.FG S A` holds iff `A` admits a finite generating subset `G`. -/
theorem fg_iff_exists_finite_generating_set {S A : Type*} [Monoid S] [MulAction S A] :
    FG S A ↔ ∃ G : Set A, G.Finite ∧ ∀ a : A, ∃ g ∈ G, ∃ s : S, s • g = a := by
  rw [fg_def, SubMulAction.fg_def]
  exact exists_congr fun G ↦ and_congr_right fun _ ↦
    ⟨fun h a ↦ SubMulAction.mem_closure_iff.mp (h ▸ trivial),
     fun h ↦ (top_unique fun a _ ↦ SubMulAction.mem_closure_iff.mpr (h a)).symm⟩
/-- Universe-polymorphic characterization of `MulAction.FG S A` via a surjection from `FreeAct S X`
with `[Finite X]` in any universe `w`. -/
theorem fg_iff_exists_finite_surjective {S : Type u} {A : Type v} [Monoid S] [MulAction S A] :
    FG S A ↔ ∃ (X : Type w) (_ : Finite X) (f : FreeAct S X →[S] A), Function.Surjective f := by
  rw [fg_iff_exists_finite_generating_set]
  refine ⟨fun ⟨G, hG, hgen⟩ ↦ ?_, fun ⟨X, hX, f, hf⟩ ↦ ?_⟩
  · have _ : Finite G := hG.to_subtype
    obtain ⟨n, ⟨eG⟩⟩ := Finite.exists_equiv_fin G
    let X : Type w := ULift.{w} (Fin n)
    let g : X → A := fun u ↦ (eG.symm (Equiv.ulift u)).val
    refine ⟨X, inferInstance, FreeAct.lift g, fun a ↦ ?_⟩
    obtain ⟨x, hx, s, rfl⟩ := hgen a
    exact ⟨⟨Equiv.ulift.symm (eG ⟨x, hx⟩), s⟩, by simp [g]⟩
  · refine ⟨Set.range (fun x : X ↦ f (FreeAct.of S x)), Set.finite_range _, fun a ↦ ?_⟩
    obtain ⟨⟨x, s⟩, rfl⟩ := hf a
    exact ⟨f (FreeAct.of S x), ⟨x, rfl⟩, s, by rw [← f.map_smul, FreeAct.smul_of]⟩
/-- Universe-polymorphic characterization of `MulAction.FG S A` via a quotient of `FreeAct S X`
with `[Finite X]` in any universe `w`. -/
theorem fg_iff_exists_finite_quotient {S : Type u} {A : Type v} [Monoid S] [MulAction S A] :
    FG S A ↔
      ∃ (X : Type w) (_ : Finite X) (ρ : SMulCon S (FreeAct S X)),
        Nonempty (ρ.Quotient ≃[S] A) := by
  rw [fg_iff_exists_finite_surjective.{u, v, w}]
  exact ⟨fun ⟨X, hX, f, hf⟩ ↦
      ⟨X, hX, SMulCon.ker f, ⟨SMulCon.quotientKerEquivOfSurjective f hf⟩⟩,
    fun ⟨X, hX, ρ, ⟨e⟩⟩ ↦
      ⟨X, hX, e.toMulActionHom.comp ρ.mk', e.surjective.comp ρ.mk'_surjective⟩⟩
/-- **Equivalent Characterizations of Finitely Generated Monoid Acts**:
(1) existence of a finite generating subset `G ⊆ A`,
(2) `(⊤ : SubMulAction S A).FG`,
(3) existence of a surjection `FreeAct S (Fin n) →[S] A`,
(4) existence of an isomorphism `ρ.Quotient ≃[S] A` for some `ρ : SMulCon S (FreeAct S (Fin n))`. -/
theorem fg_tfae (S : Type u) (A : Type v) [Monoid S] [MulAction S A] :
    List.TFAE
      [∃ G : Set A, G.Finite ∧ ∀ a : A, ∃ g ∈ G, ∃ s : S, s • g = a,
       (⊤ : SubMulAction S A).FG,
       ∃ (n : ℕ) (f : FreeAct S (Fin n) →[S] A), Function.Surjective f,
       ∃ (n : ℕ) (ρ : SMulCon S (FreeAct S (Fin n))), Nonempty (ρ.Quotient ≃[S] A)] := by
  have h12 := fg_iff_exists_finite_generating_set (S := S) (A := A) |>.symm
  have h23 : (⊤ : SubMulAction S A).FG ↔
      ∃ (n : ℕ) (f : FreeAct S (Fin n) →[S] A), Function.Surjective f := by
    rw [← fg_def, fg_iff_exists_finite_surjective.{u, v, 0}]
    refine ⟨fun ⟨X, hX, f, hf⟩ ↦ ?_, fun ⟨n, f, hf⟩ ↦ ⟨Fin n, inferInstance, f, hf⟩⟩
    obtain ⟨n, ⟨eX⟩⟩ := Finite.exists_equiv_fin X
    exact ⟨n, f.comp (FreeAct.congrVar S eX.symm).toMulActionHom,
      hf.comp (FreeAct.congrVar S eX.symm).surjective⟩
  have h34 : (∃ (n : ℕ) (f : FreeAct S (Fin n) →[S] A), Function.Surjective f) ↔
      ∃ (n : ℕ) (ρ : SMulCon S (FreeAct S (Fin n))), Nonempty (ρ.Quotient ≃[S] A) :=
    ⟨fun ⟨n, f, hf⟩ ↦ ⟨n, SMulCon.ker f, ⟨SMulCon.quotientKerEquivOfSurjective f hf⟩⟩,
     fun ⟨n, ρ, ⟨e⟩⟩ ↦ ⟨n, e.toMulActionHom.comp ρ.mk', e.surjective.comp ρ.mk'_surjective⟩⟩
  refine List.tfae_of_forall (b := (⊤ : SubMulAction S A).FG) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact h12
  · exact Iff.rfl
  · exact h23.symm
  · exact (h23.trans h34).symm
/-- Canonical `S`-equivariant orbit map `S →[S] A` sending `s ↦ s • a`. -/
def orbitHom (S : Type*) [Monoid S] {A : Type*} [MulAction S A] (a : A) : S →[S] A where
  toFun s := s • a
  map_smul' t s := mul_smul t s a
/-- Definitional unfolding of `MulAction.orbitHom`. -/
theorem orbitHom_def (S : Type*) [Monoid S] {A : Type*} [MulAction S A] (a : A) :
    orbitHom S a = ⟨fun s ↦ s • a, fun t s ↦ mul_smul t s a⟩ := rfl
/-- Evaluating `MulAction.orbitHom S a` at `s` returns `s • a`. -/
@[simp, grind =] theorem orbitHom_apply (S : Type*) [Monoid S] {A : Type*} [MulAction S A]
    (a : A) (s : S) : orbitHom S a s = s • a := rfl
/-- Canonical right `S`-equivariant orbit map `S →[Sᵐᵒᵖ] A` sending `s ↦ MulOpposite.op s • a`
on the regular right `S`-act `S`. -/
def rightOrbitHom {S A : Type*} [Monoid S] [MulAction Sᵐᵒᵖ A] (a : A) : S →[Sᵐᵒᵖ] A where
  toFun s := MulOpposite.op s • a
  map_smul' t s := by
    induction t using MulOpposite.rec' with
    | h r =>
      change MulOpposite.op (s * r) • a = MulOpposite.op r • (MulOpposite.op s • a)
      rw [MulOpposite.op_mul, mul_smul]
/-- Definitional unfolding of `MulAction.rightOrbitHom`. -/
theorem rightOrbitHom_def {S A : Type*} [Monoid S] [MulAction Sᵐᵒᵖ A] (a : A) :
    (rightOrbitHom (S := S) a : S → A) = fun s ↦ MulOpposite.op s • a := rfl
/-- Evaluating `MulAction.rightOrbitHom a` at `s` returns `MulOpposite.op s • a`. -/
@[simp, grind =] theorem rightOrbitHom_apply {S A : Type*} [Monoid S] [MulAction Sᵐᵒᵖ A]
    (a : A) (s : S) : rightOrbitHom (S := S) a s = MulOpposite.op s • a := rfl
/-- **Equivalent Characterizations of Monogenic Monoid Acts**:
(1) `IsMonogenic S A`,
(2) existence of a surjective `S`-morphism `S →[S] A`,
(3) existence of a congruence `ρ : SMulCon S S` with `ρ.Quotient ≃[S] A`. -/
theorem isMonogenic_tfae (S A : Type*) [Monoid S] [MulAction S A] :
    List.TFAE
      [IsMonogenic S A,
       ∃ f : S →[S] A, Function.Surjective f,
       ∃ ρ : SMulCon S S, Nonempty (ρ.Quotient ≃[S] A)] := by
  have h12 : IsMonogenic S A ↔ ∃ f : S →[S] A, Function.Surjective f :=
    ⟨fun ⟨a, ha⟩ ↦ ⟨orbitHom S a, ha⟩,
     fun ⟨f, hf⟩ ↦ ⟨f 1, fun b ↦ let ⟨s, hs⟩ := hf b;
       ⟨s, by rw [← f.map_smul, smul_eq_mul, mul_one, hs]⟩⟩⟩
  have h23 : (∃ f : S →[S] A, Function.Surjective f) ↔
      ∃ ρ : SMulCon S S, Nonempty (ρ.Quotient ≃[S] A) :=
    ⟨fun ⟨f, hf⟩ ↦ ⟨SMulCon.ker f, ⟨SMulCon.quotientKerEquivOfSurjective f hf⟩⟩,
     fun ⟨ρ, ⟨e⟩⟩ ↦ ⟨e.toMulActionHom.comp ρ.mk', e.surjective.comp ρ.mk'_surjective⟩⟩
  refine List.tfae_of_forall (b := IsMonogenic S A) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12.symm
  · exact (h12.trans h23).symm
/-- **Equivalent Characterizations of Monogenic Right Monoid Acts**:
(1) `IsMonogenic Sᵐᵒᵖ A`,
(2) existence of a surjective right `S`-morphism `S →[Sᵐᵒᵖ] A`,
(3) existence of a right congruence `ρ : SMulCon Sᵐᵒᵖ S` with `ρ.Quotient ≃[Sᵐᵒᵖ] A`. -/
theorem isMonogenic_right_tfae (S A : Type*) [Monoid S] [MulAction Sᵐᵒᵖ A] :
    List.TFAE
      [IsMonogenic Sᵐᵒᵖ A,
       ∃ f : S →[Sᵐᵒᵖ] A, Function.Surjective f,
       ∃ ρ : SMulCon Sᵐᵒᵖ S, Nonempty (ρ.Quotient ≃[Sᵐᵒᵖ] A)] := by
  have h12 : IsMonogenic Sᵐᵒᵖ A ↔ ∃ f : S →[Sᵐᵒᵖ] A, Function.Surjective f :=
    ⟨fun ⟨a, ha⟩ ↦ ⟨rightOrbitHom a, fun b ↦ let ⟨t, ht⟩ := ha b; ⟨t.unop, by simpa using ht⟩⟩,
     fun ⟨f, hf⟩ ↦ ⟨f 1, fun b ↦ let ⟨s, hs⟩ := hf b;
       ⟨MulOpposite.op s, by rw [← f.map_smul]; change f (1 * s) = b; rw [one_mul, hs]⟩⟩⟩
  have h23 : (∃ f : S →[Sᵐᵒᵖ] A, Function.Surjective f) ↔
      ∃ ρ : SMulCon Sᵐᵒᵖ S, Nonempty (ρ.Quotient ≃[Sᵐᵒᵖ] A) :=
    ⟨fun ⟨f, hf⟩ ↦ ⟨SMulCon.ker f, ⟨SMulCon.quotientKerEquivOfSurjective f hf⟩⟩,
     fun ⟨ρ, ⟨e⟩⟩ ↦ ⟨e.toMulActionHom.comp ρ.mk', e.surjective.comp ρ.mk'_surjective⟩⟩
  refine List.tfae_of_forall (b := IsMonogenic Sᵐᵒᵖ A) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12.symm
  · exact (h12.trans h23).symm
/-- Universe-polymorphic characterization of `MulAction.FinitePresentation S A` via a quotient of
`FreeAct S X` (`[Finite X]` in any universe `w`) by a finitely generated congruence. -/
theorem finitePresentation_iff_exists_finite_quotient {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] :
    FinitePresentation S A ↔
      ∃ (X : Type w) (_ : Finite X) (ρ : SMulCon S (FreeAct S X)),
        ρ.FG ∧ Nonempty (ρ.Quotient ≃[S] A) := by
  refine ⟨fun ⟨n, ρ, hfg, ⟨e⟩⟩ ↦ ?_, fun ⟨X, hX, ρ, hfg, ⟨e⟩⟩ ↦ ?_⟩
  · let eVar := FreeAct.congrVar S (Equiv.ulift : ULift.{w} (Fin n) ≃ Fin n).symm
    exact ⟨ULift.{w} (Fin n), inferInstance, SMulCon.congr eVar ρ,
      (SMulCon.fg_congr_iff eVar).mpr hfg, ⟨(SMulCon.quotientCongr eVar ρ).symm.trans e⟩⟩
  · obtain ⟨n, ⟨eX⟩⟩ := Finite.exists_equiv_fin X
    let eVar := FreeAct.congrVar S eX
    exact ⟨n, SMulCon.congr eVar ρ, (SMulCon.fg_congr_iff eVar).mpr hfg,
      ⟨(SMulCon.quotientCongr eVar ρ).symm.trans e⟩⟩
/-- Universe-polymorphic characterization of `MulAction.FinitePresentation S A` via a surjective
`S`-morphism `π : FreeAct S X →[S] A` (`[Finite X]` in any universe `w`) with
`(SMulCon.ker π).FG`. -/
theorem finitePresentation_iff_exists_finite_surjective {S : Type u} {A : Type v}
    [Monoid S] [MulAction S A] :
    FinitePresentation S A ↔
      ∃ (X : Type w) (_ : Finite X) (π : FreeAct S X →[S] A),
        Function.Surjective π ∧ (SMulCon.ker π).FG := by
  rw [finitePresentation_iff_exists_finite_quotient.{u, v, w}]
  refine ⟨fun ⟨X, hX, ρ, hfg, ⟨e⟩⟩ ↦ ?_, fun ⟨X, hX, π, hπ, hfg⟩ ↦
    ⟨X, hX, SMulCon.ker π, hfg, ⟨SMulCon.quotientKerEquivOfSurjective π hπ⟩⟩⟩
  refine ⟨X, hX, e.toMulActionHom.comp ρ.mk', e.surjective.comp ρ.mk'_surjective, ?_⟩
  have hker : SMulCon.ker (e.toMulActionHom.comp ρ.mk') = ρ := by ext x y; simp
  rwa [hker]

end Characterizations

section ClosureAndInvariance

/-- Surjective equivariant images of finitely generated acts are finitely generated. -/
theorem FG.of_surjective {S A B : Type*} [SMul S A] [SMul S B] (h : FG S A) (f : A →[S] B)
    (hf : Function.Surjective f) : FG S B := by
  have hmap : ((⊤ : SubMulAction S A).map f).FG := h.map f
  have htop : (⊤ : SubMulAction S A).map f = ⊤ :=
    top_unique fun b _ ↦ let ⟨a, ha⟩ := hf b; ⟨a, trivial, ha⟩
  rwa [htop] at hmap
/-- Equivariant bijections preserve `MulAction.FG`. -/
theorem FG.of_equiv {S A B : Type*} [SMul S A] [SMul S B] (h : FG S A) (e : A ≃[S] B) : FG S B :=
  h.of_surjective e.toMulActionHom e.surjective
/-- Surjective equivariant images of monogenic acts are monogenic. -/
theorem IsMonogenic.of_surjective {S A B : Type*} [SMul S A] [SMul S B]
    (h : IsMonogenic S A) (f : A →[S] B) (hf : Function.Surjective f) : IsMonogenic S B := by
  rcases h with ⟨a, ha⟩
  refine ⟨f a, fun b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf b
  obtain ⟨s, rfl⟩ := ha x
  exact ⟨s, (f.map_smul s a).symm⟩
/-- Equivariant bijections preserve `MulAction.IsMonogenic`. -/
theorem IsMonogenic.of_equiv {S A B : Type*} [SMul S A] [SMul S B]
    (h : IsMonogenic S A) (e : A ≃[S] B) : IsMonogenic S B :=
  h.of_surjective e.toMulActionHom e.surjective
/-- Equivariant bijections preserve `MulAction.FinitePresentation`. -/
theorem FinitePresentation.of_equiv {S A B : Type*} [Monoid S] [MulAction S A] [MulAction S B]
    (h : FinitePresentation S A) (e : A ≃[S] B) : FinitePresentation S B := by
  rcases h with ⟨n, ρ, hfg, ⟨e₀⟩⟩
  exact ⟨n, ρ, hfg, ⟨e₀.trans e⟩⟩
/-- Every monogenic act is nonempty. -/
theorem IsMonogenic.nonempty {S A : Type*} [SMul S A] (h : IsMonogenic S A) : Nonempty A :=
  let ⟨a, _⟩ := h; ⟨a⟩
/-- Every monogenic act is finitely generated. -/
theorem IsMonogenic.fg {S A : Type*} [SMul S A] (h : IsMonogenic S A) : FG S A := by
  rcases h with ⟨a, ha⟩
  refine ⟨{a}, Set.finite_singleton a, (top_unique fun b _ ↦ ?_).symm⟩
  obtain ⟨s, rfl⟩ := ha b
  exact (SubMulAction.closure S {a}).smul_mem s (SubMulAction.mem_closure_of_mem rfl)
/-- Every finitely presented monoid act is finitely generated. -/
theorem FinitePresentation.fg {S A : Type*} [Monoid S] [MulAction S A]
    (h : FinitePresentation S A) : FG S A := by
  rcases h with ⟨n, ρ, _, he⟩
  have h42 : (∃ (m : ℕ) (σ : SMulCon S (FreeAct S (Fin m))), Nonempty (σ.Quotient ≃[S] A)) ↔
      (⊤ : SubMulAction S A).FG := (fg_tfae S A).out 4 2
  exact h42.mp ⟨n, ρ, he⟩
/-- Every empty act is finitely generated (by `∅`). -/
theorem FG.of_isEmpty {S A : Type*} [SMul S A] [IsEmpty A] : FG S A := by
  have hbot : (⊤ : SubMulAction S A) = ⊥ := by ext x; exact isEmptyElim x
  rw [fg_def, hbot]
  exact SubMulAction.fg_bot
/-- Every empty monoid act is finitely presented (over `Fin 0` with congruence `⊥`). -/
theorem FinitePresentation.of_isEmpty {S A : Type*} [Monoid S] [MulAction S A] [IsEmpty A] :
    FinitePresentation S A :=
  ⟨0, ⊥, SMulCon.fg_bot, ⟨SMulCon.quotientBotEquiv.trans
    { toFun := isEmptyElim, invFun := isEmptyElim, left_inv := isEmptyElim,
      right_inv := isEmptyElim, map_smul' := fun _ ↦ isEmptyElim }⟩⟩
/-- Every finite carrier `A` is finitely generated under any scalar action. -/
theorem FG.of_finite {S A : Type*} [SMul S A] [Finite A] : FG S A := SubMulAction.fg_of_finite
/-- Every finite act over a finite monoid `S` is finitely presented. -/
theorem FinitePresentation.of_finite {S A : Type*} [Monoid S] [MulAction S A]
    [Finite S] [Finite A] : FinitePresentation S A := by
  have h24 : (⊤ : SubMulAction S A).FG ↔
      ∃ (n : ℕ) (ρ : SMulCon S (FreeAct S (Fin n))), Nonempty (ρ.Quotient ≃[S] A) :=
    (fg_tfae S A).out 2 4
  obtain ⟨n, ρ, he⟩ := h24.mp FG.of_finite
  exact ⟨n, ρ, SMulCon.fg_of_finite ρ, he⟩
/-- A free act `FreeAct S X` on a finite generator type `X` is finitely generated. -/
theorem FreeAct.fg {S : Type u} {X : Type v} [Monoid S] [Finite X] : FG S (FreeAct S X) :=
  fg_iff_exists_finite_surjective.{u, max u v, v}.mpr
    ⟨X, inferInstance, MulActionHom.id S, Function.surjective_id⟩
/-- A free act `FreeAct S X` on a finite generator type `X` is finitely presented. -/
theorem FreeAct.finitePresentation {S : Type u} {X : Type v} [Monoid S] [Finite X] :
    FinitePresentation S (FreeAct S X) :=
  finitePresentation_iff_exists_finite_quotient.{u, max u v, v}.mpr
    ⟨X, inferInstance, ⊥, SMulCon.fg_bot, ⟨SMulCon.quotientBotEquiv⟩⟩
/-- `FreeAct S X` is finitely generated over `S` if and only if `X` is finite. -/
@[simp, grind =] theorem FreeAct.fg_iff_finite {S X : Type*} [Monoid S] :
    FG S (FreeAct S X) ↔ Finite X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ FreeAct.fg⟩
  obtain ⟨G, hG, hgen⟩ := fg_iff_exists_finite_generating_set.mp h
  refine Finite.of_finite_univ ((hG.image FreeAct.var).subset fun x _ ↦ ?_)
  obtain ⟨g, hg, s, hs⟩ := hgen (FreeAct.of S x)
  exact ⟨g, hg, by simpa using congrArg FreeAct.var hs⟩
/-- `FreeAct S X` is finitely presented over `S` if and only if `X` is finite. -/
@[simp, grind =] theorem FreeAct.finitePresentation_iff_finite {S X : Type*} [Monoid S] :
    FinitePresentation S (FreeAct S X) ↔ Finite X :=
  ⟨fun h ↦ FreeAct.fg_iff_finite.mp h.fg, fun _ ↦ FreeAct.finitePresentation⟩
/-- Binary disjoint union of finitely generated acts is finitely generated. -/
theorem FG.sum {S A B : Type*} [SMul S A] [SMul S B] (hA : FG S A) (hB : FG S B) :
    FG S (A ⊕ B) := by
  have hsup := (hA.map (MulActionHom.inl S A B)).sup (hB.map (MulActionHom.inr S A B))
  have htop : ((⊤ : SubMulAction S A).map (MulActionHom.inl S A B)) ⊔
      ((⊤ : SubMulAction S B).map (MulActionHom.inr S A B)) = ⊤ :=
    top_unique fun z _ ↦ match z with
      | .inl a => Set.mem_union_left _ ⟨a, trivial, rfl⟩
      | .inr b => Set.mem_union_right _ ⟨b, trivial, rfl⟩
  rwa [htop] at hsup
/-- Finite indexed disjoint union of finitely generated acts is finitely generated. -/
theorem FG.sigma {S ι : Type*} {A : ι → Type*} [Finite ι] [∀ i, SMul S (A i)]
    (hA : ∀ i, FG S (A i)) : FG S (Σ i, A i) := by
  have hiSup := SubMulAction.FG.iSup fun i ↦ (hA i).map (MulActionHom.sigmaMk S A i)
  have htop : (⨆ i, (⊤ : SubMulAction S (A i)).map (MulActionHom.sigmaMk S A i)) = ⊤ :=
    top_unique fun ⟨i, a⟩ _ ↦ SubMulAction.mem_iSup.mpr ⟨i, a, trivial, rfl⟩
  rwa [htop] at hiSup
private def sigmaCon {S ι : Type*} {M : ι → Type*} [∀ i, SMul S (M i)]
    (c : ∀ i, SMulCon S (M i)) : SMulCon S (Σ i, M i) where
  r x y := ∃ h : x.1 = y.1, c y.1 (h ▸ x.2) y.2
  iseqv :=
    ⟨fun x ↦ ⟨rfl, (c x.1).refl x.2⟩,
     fun {x y} ↦ match x, y with
       | ⟨i, _⟩, ⟨_, _⟩ => fun ⟨h, hxy⟩ ↦ by dsimp at h hxy; cases h; exact ⟨rfl, (c i).symm hxy⟩,
     fun {x y z} ↦ match x, y, z with
       | ⟨i, _⟩, ⟨_, _⟩, ⟨_, _⟩ => fun ⟨h₁, hxy⟩ ⟨h₂, hyz⟩ ↦ by
         dsimp at h₁ h₂ hxy hyz; cases h₁; cases h₂; exact ⟨rfl, (c i).trans hxy hyz⟩⟩
  smul s := fun {x y} ↦ match x, y with
    | ⟨i, _⟩, ⟨_, _⟩ => fun ⟨h, hxy⟩ ↦ by dsimp at h hxy; cases h; exact ⟨rfl, (c i).smul s hxy⟩
@[simp] private theorem sigmaCon_rel {S ι : Type*} {M : ι → Type*} [∀ i, SMul S (M i)]
    (c : ∀ i, SMulCon S (M i)) (x y : Σ i, M i) :
    sigmaCon c x y ↔ ∃ h : x.1 = y.1, c y.1 (h ▸ x.2) y.2 := Iff.rfl
private def sigmaConQuotientEquiv {S ι : Type*} {M : ι → Type*} [∀ i, SMul S (M i)]
    (c : ∀ i, SMulCon S (M i)) : (sigmaCon c).Quotient ≃[S] Σ i, (c i).Quotient where
  toFun := (sigmaCon c).lift
    (MulActionHom.sigmaDesc fun i ↦
      (MulActionHom.sigmaMk S (fun j ↦ (c j).Quotient) i).comp (c i).mk')
    fun ⟨i, x⟩ ⟨j, y⟩ hrel ↦ by
      rcases (sigmaCon_rel c ⟨i, x⟩ ⟨j, y⟩).mp hrel with ⟨h, hxy⟩
      dsimp at h hxy; cases h
      exact congrArg (Sigma.mk i) ((c i).eq_iff.mpr hxy)
  invFun := MulActionHom.sigmaDesc fun i ↦
    (c i).lift ((sigmaCon c).mk'.comp (MulActionHom.sigmaMk S M i))
      fun _ _ hxy ↦ (sigmaCon c).eq_iff.mpr ((sigmaCon_rel c _ _).mpr ⟨rfl, hxy⟩)
  left_inv q := q.inductionOn fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, q⟩ ↦ q.inductionOn fun _ ↦ rfl
  map_smul' _ q := q.inductionOn fun ⟨_, _⟩ ↦ rfl
private theorem sigmaCon_fg {S ι : Type*} {M : ι → Type*} [Finite ι] [∀ i, SMul S (M i)]
    {c : ∀ i, SMulCon S (M i)} (hc : ∀ i, (c i).FG) : (sigmaCon c).FG := by
  choose H hH hc_eq using hc
  let Htot : Set ((Σ i, M i) × (Σ i, M i)) :=
    ⋃ i : ι, (fun p : M i × M i ↦ (⟨i, p.1⟩, ⟨i, p.2⟩)) '' H i
  refine ⟨Htot, Set.finite_iUnion fun i ↦ (hH i).image _, le_antisymm ?_ ?_⟩
  · intro ⟨i, x⟩ ⟨j, y⟩ hrel
    rcases (sigmaCon_rel c ⟨i, x⟩ ⟨j, y⟩).mp hrel with ⟨hij, hxy⟩
    dsimp at hij hxy; cases hij
    rw [hc_eq i] at hxy
    have hle : SMulCon.smulConGen (S := S) (fun a b : M i ↦ (a, b) ∈ H i) ≤
        SMulCon.comap (MulActionHom.sigmaMk S M i)
          (SMulCon.smulConGen fun u v ↦ (u, v) ∈ Htot) :=
      SMulCon.smulConGen_le.mpr fun a b hab ↦
        SMulCon.rel_smulConGen_of (Set.mem_iUnion.mpr ⟨i, (a, b), hab, rfl⟩)
    exact hle hxy
  · refine SMulCon.smulConGen_le.mpr fun u v hmem ↦ ?_
    rcases Set.mem_iUnion.mp hmem with ⟨i, ⟨a, b⟩, hab, huv⟩
    injection huv with hu hv; subst hu hv
    exact ⟨rfl, hc_eq i ▸ SMulCon.rel_smulConGen_of hab⟩
private def sigmaCongrRight {S ι : Type*} {A B : ι → Type*}
    [∀ i, SMul S (A i)] [∀ i, SMul S (B i)] (e : ∀ i, A i ≃[S] B i) :
    (Σ i, A i) ≃[S] Σ i, B i where
  toFun x := ⟨x.1, e x.1 x.2⟩
  invFun y := ⟨y.1, (e y.1).symm y.2⟩
  left_inv := fun ⟨i, a⟩ ↦ congrArg (Sigma.mk i) ((e i).symm_apply_apply a)
  right_inv := fun ⟨i, b⟩ ↦ congrArg (Sigma.mk i) ((e i).apply_symm_apply b)
  map_smul' s := fun ⟨i, a⟩ ↦ congrArg (Sigma.mk i) (map_smul (e i) s a)
/-- Finite indexed disjoint union of finitely presented monoid acts is finitely presented. -/
theorem FinitePresentation.sigma {S : Type u} {ι : Type w} {A : ι → Type v}
    [Monoid S] [Finite ι] [∀ i, MulAction S (A i)]
    (hA : ∀ i, FinitePresentation S (A i)) : FinitePresentation S (Σ i, A i) := by
  choose n ρ hfg he using hA
  let e : ∀ i, (ρ i).Quotient ≃[S] A i := fun i ↦ Classical.choice (he i)
  let eFree : FreeAct S (Σ i, Fin (n i)) ≃[S] Σ i, FreeAct S (Fin (n i)) := FreeAct.sigmaEquiv
  let cTot := SMulCon.congr eFree.symm (sigmaCon ρ)
  exact finitePresentation_iff_exists_finite_quotient.{u, max w v, w}.mpr
    ⟨Σ i, Fin (n i), inferInstance, cTot, (SMulCon.fg_congr_iff eFree.symm).mpr (sigmaCon_fg hfg),
      ⟨((SMulCon.quotientCongr eFree.symm (sigmaCon ρ)).symm.trans
        (sigmaConQuotientEquiv ρ)).trans (sigmaCongrRight e)⟩⟩
/-- Binary disjoint union of finitely presented monoid acts is finitely presented. -/
theorem FinitePresentation.sum {S : Type u} {A B : Type*} [Monoid S] [MulAction S A]
    [MulAction S B] (hA : FinitePresentation S A) (hB : FinitePresentation S B) :
    FinitePresentation S (A ⊕ B) := by
  rcases hA with ⟨n₁, ρ₁, hfg₁, ⟨e₁⟩⟩
  rcases hB with ⟨n₂, ρ₂, hfg₂, ⟨e₂⟩⟩
  let Q : Bool → Type u
    | true => ρ₁.Quotient
    | false => ρ₂.Quotient
  let instQ : ∀ b : Bool, MulAction S (Q b)
    | true => inferInstanceAs (MulAction S ρ₁.Quotient)
    | false => inferInstanceAs (MulAction S ρ₂.Quotient)
  have hQ : ∀ b : Bool, FinitePresentation S (Q b)
    | true => ⟨n₁, ρ₁, hfg₁, ⟨MulActionEquiv.refl S _⟩⟩
    | false => ⟨n₂, ρ₂, hfg₂, ⟨MulActionEquiv.refl S _⟩⟩
  exact (FinitePresentation.sigma (A := Q) hQ).of_equiv
    { toFun := fun | ⟨true, q⟩ => .inl (e₁ q) | ⟨false, q⟩ => .inr (e₂ q)
      invFun := fun | .inl a => ⟨true, e₁.symm a⟩ | .inr b => ⟨false, e₂.symm b⟩
      left_inv := fun
        | ⟨true, q⟩ => congrArg (Sigma.mk true) (e₁.symm_apply_apply q)
        | ⟨false, q⟩ => congrArg (Sigma.mk false) (e₂.symm_apply_apply q)
      right_inv := fun
        | .inl a => congrArg Sum.inl (e₁.apply_symm_apply a)
        | .inr b => congrArg Sum.inr (e₂.apply_symm_apply b)
      map_smul' := fun s ↦ fun
        | ⟨true, q⟩ => congrArg Sum.inl (map_smul e₁ s q)
        | ⟨false, q⟩ => congrArg Sum.inr (map_smul e₂ s q) }

end ClosureAndInvariance

/-! ### 6. Presentation Independence -/

section PresentationIndependence

/-- **Presentation Independence for Monoid Acts**: if `A` is finitely presented over `S`, then for
every finite generator type `X` and every surjective `S`-morphism `π : FreeAct S X →[S] A`, the
kernel congruence `SMulCon.ker π` is finitely generated. -/
theorem FinitePresentation.ker_fg {S A X : Type*} [Monoid S] [MulAction S A] [Finite X]
    (hA : FinitePresentation S A) (π : FreeAct S X →[S] A) (hπ : Function.Surjective π) :
    (SMulCon.ker π).FG := by
  obtain ⟨Y, hY, ψ, hψ, hkerψ⟩ :=
    finitePresentation_iff_exists_finite_surjective.{_, _, 0}.mp hA
  rcases hkerψ with ⟨K, hK, hkerψ_eq⟩
  obtain ⟨α, hα⟩ := FreeAct.exists_lift_of_surjective hψ π
  obtain ⟨β, hβ⟩ := FreeAct.exists_lift_of_surjective hπ ψ
  let H₁ : Set (FreeAct S X × FreeAct S X) :=
    Set.range fun x : X ↦ (FreeAct.of S x, β (α (FreeAct.of S x)))
  let H : Set (FreeAct S X × FreeAct S X) := H₁ ∪ Prod.map β β '' K
  let c : SMulCon S (FreeAct S X) := SMulCon.smulConGen fun u v ↦ (u, v) ∈ H
  refine ⟨H, (Set.finite_range _).union (hK.image _), le_antisymm ?_ ?_⟩
  · have hc_self : ∀ z : FreeAct S X, c z (β (α z)) := by
      rintro ⟨x, s⟩
      have hx : c (FreeAct.of S x) (β (α (FreeAct.of S x))) :=
        SMulCon.rel_smulConGen_of (Or.inl ⟨x, rfl⟩)
      have hsmul : c (s • FreeAct.of S x) (s • β (α (FreeAct.of S x))) := c.smul s hx
      rwa [FreeAct.smul_of, ← β.map_smul, ← α.map_smul, FreeAct.smul_of] at hsmul
    have hK_le : SMulCon.ker ψ ≤ SMulCon.comap β c := by
      rw [hkerψ_eq]
      exact SMulCon.smulConGen_le.mpr fun p q hpq ↦
        SMulCon.rel_smulConGen_of (Or.inr ⟨(p, q), hpq, rfl⟩)
    intro w w' hww'
    have hψ_eq : (SMulCon.ker ψ) (α w) (α w') := by
      change ψ (α w) = ψ (α w')
      rw [show ψ (α w) = π w from MulActionHom.congr_fun hα w,
        show ψ (α w') = π w' from MulActionHom.congr_fun hα w']
      exact hww'
    exact c.trans (hc_self w) (c.trans (hK_le hψ_eq) (c.symm (hc_self w')))
  · refine SMulCon.smulConGen_le.mpr fun u v huv ↦ ?_
    rcases huv with ⟨x, hux⟩ | ⟨⟨p, q⟩, hpq, hpq_eq⟩
    · injection hux with hu hv; subst hu hv
      change π (FreeAct.of S x) = (π.comp β) (α (FreeAct.of S x))
      rw [hβ]; exact (MulActionHom.congr_fun hα (FreeAct.of S x)).symm
    · injection hpq_eq with hu hv; subst hu hv
      have hψ_pq : ψ p = ψ q := by
        change (SMulCon.ker ψ) p q; rw [hkerψ_eq]; exact SMulCon.rel_smulConGen_of hpq
      change (π.comp β) p = (π.comp β) q; rw [hβ, hψ_pq]
/-- For a finite generator type `X` and `ρ : SMulCon S (FreeAct S X)`, the quotient `ρ.Quotient` is
finitely presented over `S` if and only if `ρ` is finitely generated. -/
theorem finitePresentation_quotient_freeAct_iff {S X : Type*} [Monoid S] [Finite X]
    (ρ : SMulCon S (FreeAct S X)) :
    FinitePresentation S ρ.Quotient ↔ ρ.FG :=
  ⟨fun hfp ↦ by simpa [SMulCon.ker_mk'] using hfp.ker_fg ρ.mk' ρ.mk'_surjective,
   fun hfg ↦ finitePresentation_iff_exists_finite_quotient.mpr
     ⟨X, inferInstance, ρ, hfg, ⟨MulActionEquiv.refl S ρ.Quotient⟩⟩⟩
/-- A cyclic quotient `ρ.Quotient` of the regular left act `S` (`ρ : SMulCon S S`) is finitely
presented over `S` if and only if `ρ` is finitely generated. -/
theorem finitePresentation_quotient_self_iff {S : Type*} [Monoid S] (ρ : SMulCon S S) :
    FinitePresentation S ρ.Quotient ↔ ρ.FG := by
  let e := (FreeAct.unitEquiv S).symm
  refine ⟨fun h ↦ (SMulCon.fg_congr_iff e).mp
    ((finitePresentation_quotient_freeAct_iff (SMulCon.congr e ρ)).mp
      (h.of_equiv (SMulCon.quotientCongr e ρ))),
   fun h ↦ ((finitePresentation_quotient_freeAct_iff (SMulCon.congr e ρ)).mpr
     ((SMulCon.fg_congr_iff e).mpr h)).of_equiv (SMulCon.quotientCongr e ρ).symm⟩
/-- A cyclic right quotient `ρ.Quotient` of the regular right act `S` (`ρ : SMulCon Sᵐᵒᵖ S`) is
finitely presented as a right `S`-act if and only if `ρ` is finitely generated. -/
theorem finitePresentation_rightQuotient_self_iff {S : Type*} [Monoid S]
    (ρ : SMulCon Sᵐᵒᵖ S) :
    FinitePresentation Sᵐᵒᵖ ρ.Quotient ↔ ρ.FG := by
  let e := MulOpposite.opMulActionEquiv S
  refine ⟨fun h ↦ (SMulCon.fg_congr_iff e).mp
    ((finitePresentation_quotient_self_iff (SMulCon.congr e ρ)).mp
      (h.of_equiv (SMulCon.quotientCongr e ρ))),
   fun h ↦ ((finitePresentation_quotient_self_iff (SMulCon.congr e ρ)).mpr
     ((SMulCon.fg_congr_iff e).mpr h)).of_equiv (SMulCon.quotientCongr e ρ).symm⟩

end PresentationIndependence

/-! ### 7. Separating and Non-Vacuity Witnesses -/

section Witnesses

/-- Over any monoid `S`, `FreeAct S Bool` is finitely presented (hence finitely generated) and
nontrivial, yet not monogenic: scalar multiplication preserves the `Bool` generator coordinate. -/
theorem FreeAct.finitePresentation_and_not_isMonogenic_bool (S : Type*) [Monoid S] :
    FinitePresentation S (FreeAct S Bool) ∧ ¬ IsMonogenic S (FreeAct S Bool) := by
  refine ⟨FreeAct.finitePresentation, fun ⟨a, ha⟩ ↦ ?_⟩
  obtain ⟨s, hs⟩ := ha (FreeAct.of S (!a.var))
  have hvar := congrArg FreeAct.var hs
  simp only [FreeAct.var_smul, FreeAct.var_of] at hvar
  cases h : a.var <;> simp [h] at hvar
/-- Right-act specialization: `FreeRightAct S Bool` is finitely presented yet not monogenic as a
right `S`-act for every monoid `S`. -/
theorem FreeRightAct.finitePresentation_and_not_isMonogenic_bool (S : Type*) [Monoid S] :
    FinitePresentation Sᵐᵒᵖ (FreeRightAct S Bool) ∧ ¬ IsMonogenic Sᵐᵒᵖ (FreeRightAct S Bool) :=
  FreeAct.finitePresentation_and_not_isMonogenic_bool Sᵐᵒᵖ
/-- On the `[Nontrivial]` monoid `Multiplicative ℕ`, the countably generated free act
`FreeAct (Multiplicative ℕ) ℕ` is not finitely generated. -/
theorem FreeAct.not_fg_nat : ¬ FG (Multiplicative ℕ) (FreeAct (Multiplicative ℕ) ℕ) :=
  FreeAct.fg_iff_finite.not.mpr (not_finite_iff_infinite.mpr inferInstance)
/-- Over any `[Nontrivial]` monoid `S`, the one-element trivial act `PUnit` is monogenic yet not
`S`-equivariantly isomorphic to `FreeAct S X` for any generator type `X`. -/
theorem isMonogenic_and_not_free_punit (S : Type*) [Monoid S] [Nontrivial S] :
    IsMonogenic S PUnit ∧ ∀ X : Type*, IsEmpty (FreeAct S X ≃[S] PUnit) := by
  refine ⟨⟨PUnit.unit, fun _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩, fun X ↦ ⟨fun e ↦ ?_⟩⟩
  let x : X := (e.symm PUnit.unit).var
  obtain ⟨s₁, s₂, hs⟩ := exists_pair_ne S
  exact hs (congrArg FreeAct.scalar
    (e.injective (Subsingleton.elim (e ⟨x, s₁⟩) (e ⟨x, s₂⟩))))
/-- Concrete specialization of `isMonogenic_and_not_free_punit` over the `[Nontrivial]` monoid
`Multiplicative ℕ`. -/
theorem isMonogenic_and_not_free_multiplicative_nat :
    IsMonogenic (Multiplicative ℕ) PUnit ∧
      ∀ X : Type*, IsEmpty (FreeAct (Multiplicative ℕ) X ≃[Multiplicative ℕ] PUnit) :=
  isMonogenic_and_not_free_punit (Multiplicative ℕ)
private abbrev coeffAt (s : Multiplicative (ℕ →₀ ℕ)) (n : ℕ) : ℕ :=
  (Multiplicative.toAdd s : ℕ →₀ ℕ) n
private theorem coeffAt_mul (s t : Multiplicative (ℕ →₀ ℕ)) (n : ℕ) :
    coeffAt (s * t) n = coeffAt s n + coeffAt t n := rfl
private structure CoordZeroAct (N : ℕ) where
  isZero : Bool
private instance instSMulCoordZeroAct (N : ℕ) :
    SMul (Multiplicative (ℕ →₀ ℕ))ᵐᵒᵖ (CoordZeroAct N) where
  smul t b := ⟨b.isZero && (coeffAt t.unop N == 0)⟩
private def coordZeroHom (N : ℕ) :
    Multiplicative (ℕ →₀ ℕ) →[(Multiplicative (ℕ →₀ ℕ))ᵐᵒᵖ] CoordZeroAct N where
  toFun s := ⟨coeffAt s N == 0⟩
  map_smul' t s := by
    induction t using MulOpposite.rec' with
    | h r =>
      change CoordZeroAct.mk (coeffAt (s * r) N == 0) =
        CoordZeroAct.mk ((coeffAt s N == 0) && (coeffAt r N == 0))
      rw [coeffAt_mul]
      congr 1
      cases coeffAt s N <;> cases coeffAt r N <;> rfl
@[simp] private theorem coordZeroHom_apply (N : ℕ) (s : Multiplicative (ℕ →₀ ℕ)) :
    coordZeroHom N s = ⟨coeffAt s N == 0⟩ := rfl
/-- Over the free commutative monoid `S := Multiplicative (ℕ →₀ ℕ)`, the subact `I` of elements
supported on at least one index `i ≥ 1` yields a `[Nontrivial]` Rees quotient `I.reesCon.Quotient`
that is monogenic (hence finitely generated) yet **not finitely presented** as a right `S`-act. -/
theorem exists_isMonogenic_not_finitePresentation :
    ∃ I : SubMulAction (Multiplicative (ℕ →₀ ℕ))ᵐᵒᵖ (Multiplicative (ℕ →₀ ℕ)),
      Nontrivial I.reesCon.Quotient ∧
      IsMonogenic (Multiplicative (ℕ →₀ ℕ))ᵐᵒᵖ I.reesCon.Quotient ∧
      FG (Multiplicative (ℕ →₀ ℕ))ᵐᵒᵖ I.reesCon.Quotient ∧
      ¬ FinitePresentation (Multiplicative (ℕ →₀ ℕ))ᵐᵒᵖ I.reesCon.Quotient := by
  let S := Multiplicative (ℕ →₀ ℕ)
  let I : SubMulAction Sᵐᵒᵖ S :=
    { carrier := {s : S | ∃ i ≥ 1, 1 ≤ coeffAt s i}
      smul_mem' := fun t s ⟨i, hi, hsi⟩ ↦ by
        induction t using MulOpposite.rec' with
        | h r =>
          refine ⟨i, hi, ?_⟩
          change 1 ≤ coeffAt (s * r) i
          rw [coeffAt_mul]; omega }
  let gen (k : ℕ) : S := Multiplicative.ofAdd (Finsupp.single k 1)
  have h1_notMem : (1 : S) ∉ I := by
    rintro ⟨i, _, hi⟩
    change 1 ≤ (0 : ℕ →₀ ℕ) i at hi
    simp at hi
  have hgen_mem : ∀ {k : ℕ}, 1 ≤ k → gen k ∈ I := fun {k} hk ↦
    ⟨k, hk, by simp [coeffAt, gen]⟩
  have hmono : IsMonogenic Sᵐᵒᵖ I.reesCon.Quotient := by
    refine ⟨I.reesCon.mk' 1, fun q ↦ q.inductionOn fun s ↦ ⟨MulOpposite.op s, ?_⟩⟩
    rw [← map_smul]; change I.reesCon.mk' (1 * s) = I.reesCon.mk' s; rw [one_mul]
  refine ⟨I, ?_, hmono, hmono.fg, fun hfp ↦ ?_⟩
  · refine ⟨⟨I.reesCon.mk' 1, I.reesCon.mk' (gen 1), fun h ↦ ?_⟩⟩
    have heq : (1 : S) = gen 1 := (I.reesCon_mk'_eq_iff_of_notMem h1_notMem).mp h
    exact h1_notMem (heq ▸ hgen_mem (le_refl 1))
  · have hfg_rees : I.reesCon.FG :=
      (finitePresentation_rightQuotient_self_iff I.reesCon).mp hfp
    obtain ⟨H, hH_eq⟩ := SMulCon.fg_iff_finset.mp hfg_rees
    let maxIdx (s : S) : ℕ := (Multiplicative.toAdd s : ℕ →₀ ℕ).support.sup id
    have hzero_of_gt : ∀ (s : S) {m : ℕ}, maxIdx s < m → coeffAt s m = 0 := by
      intro s m hm
      refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
      have hle : m ≤ maxIdx s := Finset.le_sup (f := id) hmem
      omega
    let B : ℕ := H.sup fun p ↦ max (maxIdx p.1) (maxIdx p.2)
    let N : ℕ := B + 2
    have hle_ker : I.reesCon ≤ SMulCon.ker (coordZeroHom N) := by
      rw [hH_eq]
      refine SMulCon.smulConGen_le.mpr fun u v huv ↦ ?_
      have hB : max (maxIdx u) (maxIdx v) ≤ B :=
        Finset.le_sup (f := fun p : S × S ↦ max (maxIdx p.1) (maxIdx p.2)) huv
      have hu0 : coeffAt u N = 0 := hzero_of_gt u (by omega)
      have hv0 : coeffAt v N = 0 := hzero_of_gt v (by omega)
      change coordZeroHom N u = coordZeroHom N v
      simp [hu0, hv0]
    have hrel : I.reesCon (gen 1) (gen N) :=
      Or.inr ⟨hgen_mem (le_refl 1), hgen_mem (by omega)⟩
    have hker : coordZeroHom N (gen 1) = coordZeroHom N (gen N) := hle_ker hrel
    have h1N : (1 : ℕ) ≠ N := by omega
    have h1_val : coeffAt (gen 1) N = 0 := Finsupp.single_eq_of_ne h1N.symm
    have hN_val : coeffAt (gen N) N = 1 := Finsupp.single_eq_same
    simp [h1_val, hN_val] at hker

end Witnesses

end MulAction
