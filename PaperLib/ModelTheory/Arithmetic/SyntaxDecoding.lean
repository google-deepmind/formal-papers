module

public import PaperLib.ModelTheory.Arithmetic.AxiomCoding

/-!
# Total Structural Decoding of Arithmetized Syntax Codes

This module defines a total structural decoder `FirstOrder.Arithmetic.decodePseudo` mapping any
natural number `c` and bound-variable arity `k` to a bounded `Language.arithmetic` formula
`BoundedFormula Empty k`. Valid formula codes decode to their exact syntactic originals, while
`impCode`, `allCode`, `shiftFormulaCode` (weakening), and `substVarFormulaCode` with standard
numerals commute cleanly with `decodePseudo` on arbitrary codes.

## Main declarations

- `FirstOrder.Arithmetic.decodePseudo`: total structural decoding of `c : ℕ` into
  `Language.arithmetic.BoundedFormula Empty k`.
- `FirstOrder.Arithmetic.decodePseudo_encodeBoundedFormula`: `decodePseudo` is a left inverse to
  `encodeBoundedFormula`.
- `FirstOrder.Arithmetic.decodePseudo_impCode`, `FirstOrder.Arithmetic.decodePseudo_allCode`:
  homomorphism properties on implication and universal-quantifier codes.
- `FirstOrder.Arithmetic.decodePseudo_shiftFormulaCode_weakenLast`: commutation with
  `shiftFormulaCode` and `weakenLast`.
- `FirstOrder.Arithmetic.decodePseudo_substVarFormulaCode_numeral_substLast`: commutation with
  `substVarFormulaCode` at standard numerals and `substLast`.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula
open PaperLib.FirstOrder.Language.BoundedFormula
  (weakenLast weakenLast_def substLast substLast_def)

/-- Total structural decoding `decodePseudo c k` of any natural number `c` into a bounded formula
of arity `k`: agrees with `encodeBoundedFormula` on valid formula codes, preserves `impCode`,
`allCode`, and `shiftFormulaCode`, and maps malformed leaves to `⊤`. -/
noncomputable def decodePseudo (c : ℕ) (k : ℕ) :
    Language.arithmetic.BoundedFormula Empty k :=
  if h0 : c.unpair.1 = 0 then
    if c.unpair.2 = 0 then ⊥ else ⊤
  else if h12 : c.unpair.1 = 1 ∨ c.unpair.1 = 2 then
    @dite _ (IsFormulaCode k c) (Classical.propDecidable _) (fun hfc ↦ hfc.choose) (fun _ ↦ ⊤)
  else if h3 : c.unpair.1 = 3 then
    have hlt1 : c.unpair.2.unpair.1 < c :=
      lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
    have hlt2 : c.unpair.2.unpair.2 < c :=
      lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
    decodePseudo c.unpair.2.unpair.1 k ⟹ decodePseudo c.unpair.2.unpair.2 k
  else if h4 : c.unpair.1 = 4 then
    have hlt : c.unpair.2 < c := nat_unpair_right_lt_of_pos_left (by omega)
    ∀' decodePseudo c.unpair.2 (k + 1)
  else ⊤
termination_by c

/-- `decodePseudo` maps `impCode a b` to `decodePseudo a k ⟹ decodePseudo b k`. -/
theorem decodePseudo_impCode (k a b : ℕ) :
    decodePseudo (impCode a b) k = decodePseudo a k ⟹ decodePseudo b k := by
  rw [decodePseudo]
  simp only [impCode_def, Nat.unpair_pair, show (3 : ℕ) ≠ 0 by decide,
    show ¬ (3 = 1 ∨ 3 = 2) by decide, ↓reduceDIte]

/-- `decodePseudo` maps `allCode a` to `∀' decodePseudo a (k + 1)`. -/
theorem decodePseudo_allCode (k a : ℕ) :
    decodePseudo (allCode a) k = ∀' decodePseudo a (k + 1) := by
  rw [decodePseudo]
  simp only [allCode_def, Nat.unpair_pair, show (4 : ℕ) ≠ 0 by decide,
    show ¬ (4 = 1 ∨ 4 = 2) by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceDIte]

/-- `decodePseudo` is a left inverse of `encodeBoundedFormula` at every arity `k`. -/
theorem decodePseudo_encodeBoundedFormula {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty k) :
    decodePseudo (encodeBoundedFormula φ) k = φ := by
  induction φ with
  | falsum =>
    change decodePseudo (Nat.pair 0 0) _ = ⊥
    rw [decodePseudo]
    simp only [Nat.unpair_pair, ↓reduceDIte, ↓reduceIte]
  | equal t₁ t₂ =>
    change decodePseudo (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))) _ = t₁ =' t₂
    rw [decodePseudo]
    simp only [Nat.unpair_pair, show (1 : ℕ) ≠ 0 by decide, true_or, ↓reduceDIte]
    have hfc : IsFormulaCode _ (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))) :=
      ⟨t₁ =' t₂, rfl⟩
    simp only [hfc, ↓reduceDIte]
    exact encodeBoundedFormula_injective hfc.choose_spec
  | rel R ts =>
    rcases R with r | r; · exact r.elim
    cases r
    change decodePseudo (Nat.pair 2 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))) _ = _
    rw [decodePseudo]
    simp only [Nat.unpair_pair, show (2 : ℕ) ≠ 0 by decide, or_true, ↓reduceDIte]
    have hfc : IsFormulaCode _ (Nat.pair 2 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))) :=
      ⟨BoundedFormula.rel (Sum.inr Language.leSymb) ts, rfl⟩
    simp only [hfc, ↓reduceDIte]
    exact encodeBoundedFormula_injective hfc.choose_spec
  | imp α β ih₁ ih₂ =>
    rw [← impCode_encodeBoundedFormula, decodePseudo_impCode, ih₁, ih₂]
  | all α ih =>
    rw [← allCode_encodeBoundedFormula, decodePseudo_allCode, ih]

private lemma isTermCode_shiftTermCode_iff {d k u : ℕ} (hd : d ≤ k) :
    IsTermCode (k + 1) (shiftTermCode d u) ↔ IsTermCode k u := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    have hunfold : shiftTermCode d u =
        if u.unpair.1 = 0 then Nat.pair 0 (if d ≤ u.unpair.2 then u.unpair.2 + 1 else u.unpair.2)
        else if u.unpair.1 = 3 ∨ u.unpair.1 = 4 then
          Nat.pair u.unpair.1 (Nat.pair (shiftTermCode d u.unpair.2.unpair.1)
            (shiftTermCode d u.unpair.2.unpair.2))
        else u := mapTermCode_spec _ d u
    rw [hunfold]
    by_cases h0 : u.unpair.1 = 0
    · simp only [h0, ↓reduceIte]
      have hu : u = Nat.pair 0 u.unpair.2 := by rw [← h0, Nat.pair_unpair]
      constructor
      · rintro ⟨t, ht⟩
        cases t with
        | var x =>
          rcases x with e | i; · exact e.elim
          have hi : i.val = if d ≤ u.unpair.2 then u.unpair.2 + 1 else u.unpair.2 :=
            (Nat.pair_eq_pair.mp ht).2
          have hlt : u.unpair.2 < k := by split_ifs at hi <;> omega
          refine ⟨&(⟨u.unpair.2, hlt⟩ : Fin k), ?_⟩
          exact hu.symm
        | func f ts =>
          rcases f with f | f
          · cases f <;> exact absurd (Nat.pair_eq_pair.mp ht).1 (by decide)
          · exact f.elim
      · rintro ⟨t, ht⟩
        cases t with
        | var x =>
          rcases x with e | i; · exact e.elim
          have hi : i.val = u.unpair.2 := by
            have : Nat.pair 0 i.val = Nat.pair 0 u.unpair.2 := ht.trans hu
            exact (Nat.pair_eq_pair.mp this).2
          have hlt : (if d ≤ u.unpair.2 then u.unpair.2 + 1 else u.unpair.2) < k + 1 := by
            split_ifs <;> omega
          exact ⟨&(⟨_, hlt⟩ : Fin (k + 1)), rfl⟩
        | func f ts =>
          rcases f with f | f
          · cases f <;> exact absurd (Nat.pair_eq_pair.mp (ht.trans hu)).1 (by decide)
          · exact f.elim
    · by_cases h34 : u.unpair.1 = 3 ∨ u.unpair.1 = 4
      · simp only [h0, h34, ↓reduceIte]
        have h1 : u.unpair.2.unpair.1 < u :=
          lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
        have h2 : u.unpair.2.unpair.2 < u :=
          lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
        have hu : u = Nat.pair u.unpair.1 (Nat.pair u.unpair.2.unpair.1 u.unpair.2.unpair.2) := by
          rw [Nat.pair_unpair, Nat.pair_unpair]
        have hpair_iff : ∀ (m : ℕ) (a b : ℕ),
            IsTermCode m (Nat.pair u.unpair.1 (Nat.pair a b)) ↔
              IsTermCode m a ∧ IsTermCode m b := fun m a b ↦ by
          constructor
          · rintro ⟨t, ht⟩
            cases t with
            | var x =>
              rcases x with e | i; · exact e.elim
              exact absurd (Nat.pair_eq_pair.mp ht).1 (by omega)
            | func f ts =>
              rcases f with f | f
              · cases f with
                | zero | one => exact absurd (Nat.pair_eq_pair.mp ht).1 (by omega)
                | add | mul =>
                  obtain ⟨ha, hb⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp ht).2
                  exact ⟨⟨ts 0, ha⟩, ⟨ts 1, hb⟩⟩
              · exact f.elim
          · rintro ⟨⟨t₁, rfl⟩, ⟨t₂, rfl⟩⟩
            rcases h34 with h3 | h4
            · rw [h3]; exact ⟨t₁ + t₂, rfl⟩
            · rw [h4]; exact ⟨t₁ * t₂, rfl⟩
        rw [hpair_iff, ih _ h1, ih _ h2, ← hpair_iff, ← hu]
      · simp only [h0, h34, ↓reduceIte]
        have hconst : ∀ m : ℕ, IsTermCode m u ↔ u = Nat.pair 1 0 ∨ u = Nat.pair 2 0 := fun m ↦ by
          constructor
          · rintro ⟨t, rfl⟩
            cases t with
            | var x =>
              rcases x with e | i; · exact e.elim
              exact absurd (by change (Nat.pair 0 i.val).unpair.1 = 0; simp) h0
            | func f ts =>
              rcases f with f | f
              · cases f with
                | zero => exact Or.inl rfl
                | one => exact Or.inr rfl
                | add => exact absurd (Or.inl (by change (Nat.pair 3 _).unpair.1 = 3; simp)) h34
                | mul => exact absurd (Or.inr (by change (Nat.pair 4 _).unpair.1 = 4; simp)) h34
              · exact f.elim
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
        rw [hconst (k + 1), hconst k]

private lemma shiftTermCode_encodeTerm {d k : ℕ}
    (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    shiftTermCode d (encodeTerm t) =
      encodeTerm (t.subst (Sum.elim (Term.var ∘ Sum.inl) fun i : Fin k ↦
        if d ≤ i.val then Term.var (.inr ⟨i.val + 1, by omega⟩)
        else Term.var (.inr i.castSucc))) := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    change shiftTermCode d (Nat.pair 0 i.val) = _
    rw [shiftTermCode_unfold]
    simp only [Nat.unpair_pair, ↓reduceIte, Term.subst, Sum.elim_inr]
    split_ifs <;> rfl
  | func f ts ih =>
    rcases f with f | f
    · cases f with
      | zero =>
        change shiftTermCode d (Nat.pair 1 0) = Nat.pair 1 0
        rw [shiftTermCode_unfold]; simp
      | one =>
        change shiftTermCode d (Nat.pair 2 0) = Nat.pair 2 0
        rw [shiftTermCode_unfold]; simp
      | add =>
        change shiftTermCode d (Nat.pair 3 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))) =
          Nat.pair 3 (Nat.pair (encodeTerm ((ts 0).subst _)) (encodeTerm ((ts 1).subst _)))
        rw [shiftTermCode_unfold]
        simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte, true_or, ih 0, ih 1]
      | mul =>
        change shiftTermCode d (Nat.pair 4 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))) =
          Nat.pair 4 (Nat.pair (encodeTerm ((ts 0).subst _)) (encodeTerm ((ts 1).subst _)))
        rw [shiftTermCode_unfold]
        simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte, or_true, ih 0, ih 1]
    · exact f.elim

private lemma decodePseudo_shiftFormulaCode {d k : ℕ} (hd : d ≤ k) (c : ℕ) :
    decodePseudo (shiftFormulaCode d c) (k + 1) =
      (decodePseudo c k).substBound (fun i : Fin k ↦
        if d ≤ i.val then Term.var (.inr ⟨i.val + 1, by omega⟩)
        else Term.var (.inr i.castSucc)) := by
  induction c using Nat.strong_induction_on generalizing k with
  | ind c ih =>
    have hunfold : shiftFormulaCode d c =
        if c.unpair.1 = 1 ∨ c.unpair.1 = 2 then
          Nat.pair c.unpair.1 (Nat.pair (shiftTermCode d c.unpair.2.unpair.1)
            (shiftTermCode d c.unpair.2.unpair.2))
        else if c.unpair.1 = 3 then
          Nat.pair 3 (Nat.pair (shiftFormulaCode d c.unpair.2.unpair.1)
            (shiftFormulaCode d c.unpair.2.unpair.2))
        else if c.unpair.1 = 4 then Nat.pair 4 (shiftFormulaCode d c.unpair.2)
        else c := mapFormulaCode_spec _ d c
    by_cases h0 : c.unpair.1 = 0
    · rw [hunfold]; simp only [h0, show ¬ (0 = 1 ∨ 0 = 2) by decide, show (0 : ℕ) ≠ 3 by decide,
        show (0 : ℕ) ≠ 4 by decide, ↓reduceIte]
      conv_lhs => rw [decodePseudo]
      conv_rhs => rw [decodePseudo]
      simp only [h0, ↓reduceDIte]
      split_ifs <;> rfl
    · by_cases h12 : c.unpair.1 = 1 ∨ c.unpair.1 = 2
      · have hfc_iff : IsFormulaCode (k + 1) (shiftFormulaCode d c) ↔ IsFormulaCode k c := by
          have hatom : ∀ (m : ℕ) (tag a b : ℕ), (tag = 1 ∨ tag = 2) →
              (IsFormulaCode m (Nat.pair tag (Nat.pair a b)) ↔
                IsTermCode m a ∧ IsTermCode m b) := fun m tag a b htag ↦ by
            constructor
            · rintro ⟨φ, hφ⟩
              cases φ with
              | falsum => exact absurd (Nat.pair_eq_pair.mp hφ).1 (by omega)
              | equal t₁ t₂ =>
                obtain ⟨ha, hb⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp hφ).2
                exact ⟨⟨t₁, ha⟩, ⟨t₂, hb⟩⟩
              | rel R ts =>
                rcases R with r | r; · exact r.elim
                cases r
                obtain ⟨ha, hb⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp hφ).2
                exact ⟨⟨ts 0, ha⟩, ⟨ts 1, hb⟩⟩
              | imp _ _ | all _ => exact absurd (Nat.pair_eq_pair.mp hφ).1 (by omega)
            · rintro ⟨⟨t₁, rfl⟩, ⟨t₂, rfl⟩⟩
              rcases htag with rfl | rfl
              · exact ⟨t₁ =' t₂, rfl⟩
              · exact ⟨t₁.le t₂, rfl⟩
          have hc : c = Nat.pair c.unpair.1 (Nat.pair c.unpair.2.unpair.1 c.unpair.2.unpair.2) := by
            rw [Nat.pair_unpair, Nat.pair_unpair]
          rw [hunfold]; simp only [h12, ↓reduceIte]
          rw [hatom (k + 1) _ _ _ h12, isTermCode_shiftTermCode_iff hd,
            isTermCode_shiftTermCode_iff hd, ← hatom k _ _ _ h12, ← hc]
        by_cases hfc : IsFormulaCode k c
        · obtain ⟨φ, rfl⟩ := hfc
          cases φ with
          | falsum => exact absurd (by change (Nat.pair 0 0).unpair.1 = 0; simp) h0
          | equal t₁ t₂ =>
            have hsh : shiftFormulaCode d (encodeBoundedFormula (BoundedFormula.equal t₁ t₂)) =
                encodeBoundedFormula ((BoundedFormula.equal t₁ t₂).substBound (fun i : Fin k ↦
                  if d ≤ i.val then Term.var (.inr ⟨i.val + 1, by omega⟩)
                  else Term.var (.inr i.castSucc))) := by
              rw [hunfold]
              simp only [h12, ↓reduceIte]
              change Nat.pair (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))).unpair.1
                (Nat.pair
                  (shiftTermCode d
                    (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))).unpair.2.unpair.1)
                  (shiftTermCode d
                    (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))).unpair.2.unpair.2)) =
                Nat.pair 1 (Nat.pair (encodeTerm (t₁.subst _)) (encodeTerm (t₂.subst _)))
              simp only [Nat.unpair_pair, shiftTermCode_encodeTerm]
            rw [hsh, decodePseudo_encodeBoundedFormula, decodePseudo_encodeBoundedFormula]
          | rel R ts =>
            rcases R with r | r; · exact r.elim
            cases r
            have hsh : shiftFormulaCode d
                (encodeBoundedFormula (BoundedFormula.rel (Sum.inr orderRel.le) ts)) =
                encodeBoundedFormula ((BoundedFormula.rel (Sum.inr orderRel.le) ts).substBound
                  (fun i : Fin k ↦
                    if d ≤ i.val then Term.var (.inr ⟨i.val + 1, by omega⟩)
                    else Term.var (.inr i.castSucc))) := by
              rw [hunfold]
              simp only [h12, ↓reduceIte]
              change Nat.pair
                (Nat.pair 2 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))).unpair.1
                (Nat.pair
                  (shiftTermCode d (Nat.pair 2 (Nat.pair (encodeTerm (ts 0))
                    (encodeTerm (ts 1)))).unpair.2.unpair.1)
                  (shiftTermCode d (Nat.pair 2 (Nat.pair (encodeTerm (ts 0))
                    (encodeTerm (ts 1)))).unpair.2.unpair.2))
                = Nat.pair 2 (Nat.pair (encodeTerm ((ts 0).subst _)) (encodeTerm ((ts 1).subst _)))
              simp only [Nat.unpair_pair, shiftTermCode_encodeTerm]
            rw [hsh, decodePseudo_encodeBoundedFormula, decodePseudo_encodeBoundedFormula]
            rfl
          | imp f₁ f₂ =>
            have h3 : (encodeBoundedFormula (f₁ ⟹ f₂)).unpair.1 = 3 := by
              change (Nat.pair 3 _).unpair.1 = 3; simp
            omega
          | all f =>
            have h4 : (encodeBoundedFormula (∀' f)).unpair.1 = 4 := by
              change (Nat.pair 4 _).unpair.1 = 4; simp
            omega
        · have hfc' : ¬ IsFormulaCode (k + 1) (shiftFormulaCode d c) := mt hfc_iff.mp hfc
          conv_lhs => rw [decodePseudo]
          conv_rhs => rw [decodePseudo]
          have htag : (shiftFormulaCode d c).unpair.1 = c.unpair.1 := by
            rw [hunfold]; simp [h12]
          simp only [htag, h0, h12, hfc, hfc', ↓reduceDIte]
          rfl
      · by_cases h3 : c.unpair.1 = 3
        · have h1 : c.unpair.2.unpair.1 < c :=
            lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
          have h2 : c.unpair.2.unpair.2 < c :=
            lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
          have hc : c = impCode c.unpair.2.unpair.1 c.unpair.2.unpair.2 := by
            rw [impCode_def, Nat.pair_unpair, ← h3, Nat.pair_unpair]
          have hsh : shiftFormulaCode d c =
              impCode (shiftFormulaCode d c.unpair.2.unpair.1)
                (shiftFormulaCode d c.unpair.2.unpair.2) := by
            rw [hunfold]; simp [h3, impCode_def]
          conv_lhs => rw [hsh, decodePseudo_impCode]
          conv_rhs => rw [hc, decodePseudo_impCode]
          rw [ih _ h1 hd, ih _ h2 hd]; rfl
        · by_cases h4 : c.unpair.1 = 4
          · have hlt : c.unpair.2 < c := nat_unpair_right_lt_of_pos_left (by omega)
            have hc : c = allCode c.unpair.2 := by
              rw [allCode_def, ← h4, Nat.pair_unpair]
            have hsh : shiftFormulaCode d c = allCode (shiftFormulaCode d c.unpair.2) := by
              rw [hunfold]; simp [h4, allCode_def]
            conv_lhs => rw [hsh, decodePseudo_allCode]
            conv_rhs => rw [hc, decodePseudo_allCode]
            rw [ih _ hlt (by omega)]
            change ∀' _ = ∀' _
            congr 2; funext i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp only [Fin.snoc_last, Fin.val_last, hd, ↓reduceIte]; rfl
            · simp only [Fin.snoc_castSucc, Fin.val_castSucc]; split_ifs <;> simp [Term.relabel]
          · rw [hunfold]; simp only [h12, h3, h4, ↓reduceIte]
            conv_lhs => rw [decodePseudo]
            conv_rhs => rw [decodePseudo]
            simp only [h0, h12, h3, h4, ↓reduceDIte]; rfl

private lemma substBound_eq_paperLib :
    ∀ {m n : ℕ} (φ : Language.arithmetic.BoundedFormula Empty m)
      (σ : Fin m → Language.arithmetic.Term (Empty ⊕ Fin n)),
      PaperLib.FirstOrder.BoundedFormula.substBound φ σ = φ.substBound σ
  | _, _, .falsum, _ => rfl
  | _, _, .equal _ _, _ => rfl
  | _, _, .rel _ _, _ => rfl
  | _, _, .imp φ₁ φ₂, σ =>
      congrArg₂ BoundedFormula.imp (substBound_eq_paperLib φ₁ σ) (substBound_eq_paperLib φ₂ σ)
  | _, _, .all φ, _ => congrArg BoundedFormula.all (substBound_eq_paperLib φ _)

/-- `decodePseudo` maps `shiftFormulaCode k c` at arity `k + 1` to
`weakenLast (decodePseudo c k)`. -/
theorem decodePseudo_shiftFormulaCode_weakenLast (k c : ℕ) :
    decodePseudo (shiftFormulaCode k c) (k + 1) = weakenLast (decodePseudo c k) := by
  rw [decodePseudo_shiftFormulaCode le_rfl c, weakenLast_def, substBound_eq_paperLib]
  congr 2; funext i; simp only [Nat.not_le.mpr i.isLt, ↓reduceIte]; rfl


private lemma isTermCode_substVarTermCode_of_isTermCode_iff {k m s u : ℕ} (hk : k ≤ m)
    (hs : IsTermCode m s) :
    IsTermCode m (substVarTermCode k s u) ↔ IsTermCode (m + 1) u := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    rw [substVarTermCode_unfold]
    by_cases h0 : u.unpair.1 = 0
    · simp only [h0, ↓reduceIte]
      have hu : u = Nat.pair 0 u.unpair.2 := by rw [← h0, Nat.pair_unpair]
      by_cases heq : u.unpair.2 = k
      · simp only [heq, ↓reduceIte]
        constructor
        · intro _; refine ⟨&(⟨k, by omega⟩ : Fin (m + 1)), ?_⟩
          change encodeTerm (Term.var (Sum.inr ⟨k, _⟩)) = u
          rw [encodeTerm_var]; change Nat.pair 0 k = u; rw [← heq]; exact hu.symm
        · intro _; exact hs
      · simp only [heq, ↓reduceIte]
        by_cases hlt : k < u.unpair.2
        · simp only [hlt, ↓reduceIte]
          constructor
          · rintro ⟨t, ht⟩
            cases t with
            | var x =>
              rcases x with e | i; · exact e.elim
              have hi : i.val = u.unpair.2 - 1 := (Nat.pair_eq_pair.mp ht).2
              exact ⟨&(⟨u.unpair.2, by omega⟩ : Fin (m + 1)), hu.symm⟩
            | func f ts =>
              rcases f with f | f
              · cases f <;> exact absurd (Nat.pair_eq_pair.mp ht).1 (by decide)
              · exact f.elim
          · rintro ⟨t, ht⟩
            cases t with
            | var x =>
              rcases x with e | i; · exact e.elim
              have hi : i.val = u.unpair.2 := (Nat.pair_eq_pair.mp (ht.trans hu)).2
              exact ⟨&(⟨u.unpair.2 - 1, by omega⟩ : Fin m), rfl⟩
            | func f ts =>
              rcases f with f | f
              · cases f <;> exact absurd (Nat.pair_eq_pair.mp (ht.trans hu)).1 (by decide)
              · exact f.elim
        · simp only [hlt, ↓reduceIte]
          constructor
          · rintro ⟨t, ht⟩
            cases t with
            | var x =>
              rcases x with e | i; · exact e.elim
              have hi : i.val = u.unpair.2 := (Nat.pair_eq_pair.mp ht).2
              exact ⟨&(⟨u.unpair.2, by omega⟩ : Fin (m + 1)), hu.symm⟩
            | func f ts =>
              rcases f with f | f
              · cases f <;> exact absurd (Nat.pair_eq_pair.mp ht).1 (by decide)
              · exact f.elim
          · rintro ⟨t, ht⟩
            cases t with
            | var x =>
              rcases x with e | i; · exact e.elim
              have hi : i.val = u.unpair.2 := (Nat.pair_eq_pair.mp (ht.trans hu)).2
              exact ⟨&(⟨u.unpair.2, by omega⟩ : Fin m), rfl⟩
            | func f ts =>
              rcases f with f | f
              · cases f <;> exact absurd (Nat.pair_eq_pair.mp (ht.trans hu)).1 (by decide)
              · exact f.elim
    · by_cases h34 : u.unpair.1 = 3 ∨ u.unpair.1 = 4
      · simp only [h0, h34, ↓reduceIte]
        have h1 : u.unpair.2.unpair.1 < u :=
          lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
        have h2 : u.unpair.2.unpair.2 < u :=
          lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
        have hu : u = Nat.pair u.unpair.1 (Nat.pair u.unpair.2.unpair.1 u.unpair.2.unpair.2) := by
          rw [Nat.pair_unpair, Nat.pair_unpair]
        have hpair_iff : ∀ (r : ℕ) (a b : ℕ),
            IsTermCode r (Nat.pair u.unpair.1 (Nat.pair a b)) ↔
              IsTermCode r a ∧ IsTermCode r b := fun r a b ↦ by
          constructor
          · rintro ⟨t, ht⟩
            cases t with
            | var x =>
              rcases x with e | i; · exact e.elim
              exact absurd (Nat.pair_eq_pair.mp ht).1 (by omega)
            | func f ts =>
              rcases f with f | f
              · cases f with
                | zero | one => exact absurd (Nat.pair_eq_pair.mp ht).1 (by omega)
                | add | mul =>
                  obtain ⟨ha, hb⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp ht).2
                  exact ⟨⟨ts 0, ha⟩, ⟨ts 1, hb⟩⟩
              · exact f.elim
          · rintro ⟨⟨t₁, rfl⟩, ⟨t₂, rfl⟩⟩
            rcases h34 with h3 | h4
            · rw [h3]; exact ⟨t₁ + t₂, rfl⟩
            · rw [h4]; exact ⟨t₁ * t₂, rfl⟩
        rw [hpair_iff, ih _ h1, ih _ h2, ← hpair_iff, ← hu]
      · simp only [h0, h34, ↓reduceIte]
        have hconst : ∀ r : ℕ, IsTermCode r u ↔ u = Nat.pair 1 0 ∨ u = Nat.pair 2 0 := fun r ↦ by
          constructor
          · rintro ⟨t, rfl⟩
            cases t with
            | var x =>
              rcases x with e | i; · exact e.elim
              exact absurd (by change (Nat.pair 0 i.val).unpair.1 = 0; simp) h0
            | func f ts =>
              rcases f with f | f
              · cases f with
                | zero => exact Or.inl rfl
                | one => exact Or.inr rfl
                | add => exact absurd (Or.inl (by change (Nat.pair 3 _).unpair.1 = 3; simp)) h34
                | mul => exact absurd (Or.inr (by change (Nat.pair 4 _).unpair.1 = 4; simp)) h34
              · exact f.elim
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
        rw [hconst m, hconst (m + 1)]

private lemma substVarTermCode_encodeTerm_of_term {k m : ℕ} (hk : k ≤ m)
    (t₀ : Language.arithmetic.Term (Empty ⊕ Fin m))
    (t : Language.arithmetic.Term (Empty ⊕ Fin (m + 1))) :
    substVarTermCode k (encodeTerm t₀) (encodeTerm t) =
      encodeTerm (t.subst (Sum.elim (Term.var ∘ Sum.inl) fun i : Fin (m + 1) ↦
        if h1 : i.val = k then t₀
        else if h2 : k < i.val then Term.var (.inr ⟨i.val - 1, by omega⟩)
        else Term.var (.inr ⟨i.val, by omega⟩))) := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    change substVarTermCode k (encodeTerm t₀) (Nat.pair 0 i.val) = _
    rw [substVarTermCode_unfold]
    simp only [Nat.unpair_pair, ↓reduceIte, Term.subst, Sum.elim_inr]
    split_ifs <;> rfl
  | func f ts ih =>
    rcases f with f | f
    · cases f with
      | zero =>
        change substVarTermCode k (encodeTerm t₀) (Nat.pair 1 0) = Nat.pair 1 0
        rw [substVarTermCode_unfold]; simp
      | one =>
        change substVarTermCode k (encodeTerm t₀) (Nat.pair 2 0) = Nat.pair 2 0
        rw [substVarTermCode_unfold]; simp
      | add =>
        change substVarTermCode k (encodeTerm t₀)
            (Nat.pair 3 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))) =
          Nat.pair 3 (Nat.pair (encodeTerm ((ts 0).subst _)) (encodeTerm ((ts 1).subst _)))
        rw [substVarTermCode_unfold]
        simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte, true_or, ih 0, ih 1]
      | mul =>
        change substVarTermCode k (encodeTerm t₀)
            (Nat.pair 4 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))) =
          Nat.pair 4 (Nat.pair (encodeTerm ((ts 0).subst _)) (encodeTerm ((ts 1).subst _)))
        rw [substVarTermCode_unfold]
        simp only [Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceIte, or_true, ih 0, ih 1]
    · exact f.elim

private lemma encodeTerm_relabel_castLE {k m : ℕ} (hkm : k ≤ m)
    (t : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    encodeTerm (t.relabel (Sum.map id (Fin.castLE hkm))) = encodeTerm t := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    rfl
  | func f ts ih =>
    rcases f with f | f
    · cases f with
      | zero | one => rfl
      | add =>
        change Nat.pair 3 (Nat.pair (encodeTerm ((ts 0).relabel _))
          (encodeTerm ((ts 1).relabel _))) = _
        rw [ih 0, ih 1]; rfl
      | mul =>
        change Nat.pair 4 (Nat.pair (encodeTerm ((ts 0).relabel _))
          (encodeTerm ((ts 1).relabel _))) = _
        rw [ih 0, ih 1]; rfl
    · exact f.elim

private lemma relabel_castLE_castSucc {k m : ℕ} (hkm : k ≤ m)
    (t₀ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₀.relabel (Sum.map id (Fin.castLE hkm))).relabel (Sum.map id Fin.castSucc) =
      t₀.relabel (Sum.map id (Fin.castLE (Nat.le_succ_of_le hkm))) := by
  rw [Term.relabel_relabel]; congr 1; ext (_ | _) <;> rfl

private lemma decodePseudo_substVarFormulaCode_of_term {k m : ℕ} (hk : k ≤ m)
    (t₀ : Language.arithmetic.Term (Empty ⊕ Fin k)) (c : ℕ) :
    decodePseudo (substVarFormulaCode k (encodeTerm t₀) c) m =
      (decodePseudo c (m + 1)).substBound (fun i : Fin (m + 1) ↦
        if h1 : i.val = k then t₀.relabel (Sum.map id (Fin.castLE hk))
        else if h2 : k < i.val then Term.var (.inr ⟨i.val - 1, by omega⟩)
        else Term.var (.inr ⟨i.val, by omega⟩)) := by
  induction c using Nat.strong_induction_on generalizing m with
  | ind c ih =>
    have hunfold := substVarFormulaCode_unfold k (encodeTerm t₀) c
    let t₀m : Language.arithmetic.Term (Empty ⊕ Fin m) :=
      t₀.relabel (Sum.map id (Fin.castLE hk))
    have ht₀m_enc : encodeTerm t₀m = encodeTerm t₀ := encodeTerm_relabel_castLE hk t₀
    by_cases h0 : c.unpair.1 = 0
    · rw [hunfold]; simp only [h0, show ¬ (0 = 1 ∨ 0 = 2) by decide, show (0 : ℕ) ≠ 3 by decide,
        show (0 : ℕ) ≠ 4 by decide, ↓reduceIte]
      conv_lhs => rw [decodePseudo]
      conv_rhs => rw [decodePseudo]
      simp only [h0, ↓reduceDIte]
      split_ifs <;> rfl
    · by_cases h12 : c.unpair.1 = 1 ∨ c.unpair.1 = 2
      · have hfc_iff :
            IsFormulaCode m (substVarFormulaCode k (encodeTerm t₀) c) ↔
              IsFormulaCode (m + 1) c := by
          have hatom : ∀ (r : ℕ) (tag a b : ℕ), (tag = 1 ∨ tag = 2) →
              (IsFormulaCode r (Nat.pair tag (Nat.pair a b)) ↔
                IsTermCode r a ∧ IsTermCode r b) := fun r tag a b htag ↦ by
            constructor
            · rintro ⟨φ, hφ⟩
              cases φ with
              | falsum => exact absurd (Nat.pair_eq_pair.mp hφ).1 (by omega)
              | equal t₁ t₂ =>
                obtain ⟨ha, hb⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp hφ).2
                exact ⟨⟨t₁, ha⟩, ⟨t₂, hb⟩⟩
              | rel R ts =>
                rcases R with r' | r'; · exact r'.elim
                cases r'
                obtain ⟨ha, hb⟩ := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp hφ).2
                exact ⟨⟨ts 0, ha⟩, ⟨ts 1, hb⟩⟩
              | imp _ _ | all _ => exact absurd (Nat.pair_eq_pair.mp hφ).1 (by omega)
            · rintro ⟨⟨t₁, rfl⟩, ⟨t₂, rfl⟩⟩
              rcases htag with rfl | rfl
              · exact ⟨t₁ =' t₂, rfl⟩
              · exact ⟨t₁.le t₂, rfl⟩
          have hc : c = Nat.pair c.unpair.1 (Nat.pair c.unpair.2.unpair.1 c.unpair.2.unpair.2) := by
            rw [Nat.pair_unpair, Nat.pair_unpair]
          have hs_tc : IsTermCode m (encodeTerm t₀) := ⟨t₀m, ht₀m_enc⟩
          rw [hunfold]; simp only [h12, ↓reduceIte]
          rw [hatom m _ _ _ h12, isTermCode_substVarTermCode_of_isTermCode_iff hk hs_tc,
            isTermCode_substVarTermCode_of_isTermCode_iff hk hs_tc, ← hatom (m + 1) _ _ _ h12, ← hc]
        by_cases hfc : IsFormulaCode (m + 1) c
        · obtain ⟨φ, rfl⟩ := hfc
          cases φ with
          | falsum => exact absurd (by change (Nat.pair 0 0).unpair.1 = 0; simp) h0
          | equal t₁ t₂ =>
            have hsh : substVarFormulaCode k (encodeTerm t₀)
                (encodeBoundedFormula (BoundedFormula.equal t₁ t₂)) =
                encodeBoundedFormula ((BoundedFormula.equal t₁ t₂).substBound
                  (fun i : Fin (m + 1) ↦
                    if h1 : i.val = k then t₀m
                    else if h2 : k < i.val then Term.var (.inr ⟨i.val - 1, by omega⟩)
                    else Term.var (.inr ⟨i.val, by omega⟩))) := by
              rw [hunfold]; simp only [h12, ↓reduceIte]
              change Nat.pair (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))).unpair.1
                (Nat.pair
                  (substVarTermCode k (encodeTerm t₀)
                    (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))).unpair.2.unpair.1)
                  (substVarTermCode k (encodeTerm t₀)
                    (Nat.pair 1 (Nat.pair (encodeTerm t₁) (encodeTerm t₂))).unpair.2.unpair.2)) =
                Nat.pair 1 (Nat.pair (encodeTerm (t₁.subst _)) (encodeTerm (t₂.subst _)))
              simp only [Nat.unpair_pair, ← ht₀m_enc, substVarTermCode_encodeTerm_of_term hk]
            rw [hsh, decodePseudo_encodeBoundedFormula, decodePseudo_encodeBoundedFormula]
          | rel R ts =>
            rcases R with r | r; · exact r.elim
            cases r
            have hsh : substVarFormulaCode k (encodeTerm t₀)
                (encodeBoundedFormula (BoundedFormula.rel (Sum.inr orderRel.le) ts)) =
                encodeBoundedFormula ((BoundedFormula.rel (Sum.inr orderRel.le) ts).substBound
                  (fun i : Fin (m + 1) ↦
                    if h1 : i.val = k then t₀m
                    else if h2 : k < i.val then Term.var (.inr ⟨i.val - 1, by omega⟩)
                    else Term.var (.inr ⟨i.val, by omega⟩))) := by
              rw [hunfold]; simp only [h12, ↓reduceIte]
              change Nat.pair
                (Nat.pair 2 (Nat.pair (encodeTerm (ts 0)) (encodeTerm (ts 1)))).unpair.1
                (Nat.pair
                  (substVarTermCode k (encodeTerm t₀) (Nat.pair 2 (Nat.pair (encodeTerm (ts 0))
                    (encodeTerm (ts 1)))).unpair.2.unpair.1)
                  (substVarTermCode k (encodeTerm t₀) (Nat.pair 2 (Nat.pair (encodeTerm (ts 0))
                    (encodeTerm (ts 1)))).unpair.2.unpair.2))
                = Nat.pair 2 (Nat.pair (encodeTerm ((ts 0).subst _)) (encodeTerm ((ts 1).subst _)))
              simp only [Nat.unpair_pair, ← ht₀m_enc, substVarTermCode_encodeTerm_of_term hk]
            rw [hsh, decodePseudo_encodeBoundedFormula, decodePseudo_encodeBoundedFormula]
            rfl
          | imp f₁ f₂ =>
            have h3 : (encodeBoundedFormula (f₁ ⟹ f₂)).unpair.1 = 3 := by
              change (Nat.pair 3 _).unpair.1 = 3; simp
            omega
          | all f =>
            have h4 : (encodeBoundedFormula (∀' f)).unpair.1 = 4 := by
              change (Nat.pair 4 _).unpair.1 = 4; simp
            omega
        · have hfc' : ¬ IsFormulaCode m (substVarFormulaCode k (encodeTerm t₀) c) :=
            mt hfc_iff.mp hfc
          conv_lhs => rw [decodePseudo]
          conv_rhs => rw [decodePseudo]
          have htag : (substVarFormulaCode k (encodeTerm t₀) c).unpair.1 = c.unpair.1 := by
            rw [hunfold]; simp [h12]
          simp only [htag, h0, h12, hfc, hfc', ↓reduceDIte]
          rfl
      · by_cases h3 : c.unpair.1 = 3
        · have h1 : c.unpair.2.unpair.1 < c :=
            lt_of_le_of_lt (Nat.unpair_left_le _) (nat_unpair_right_lt_of_pos_left (by omega))
          have h2 : c.unpair.2.unpair.2 < c :=
            lt_of_le_of_lt (Nat.unpair_right_le _) (nat_unpair_right_lt_of_pos_left (by omega))
          have hc : c = impCode c.unpair.2.unpair.1 c.unpair.2.unpair.2 := by
            rw [impCode_def, Nat.pair_unpair, ← h3, Nat.pair_unpair]
          have hsh : substVarFormulaCode k (encodeTerm t₀) c =
              impCode (substVarFormulaCode k (encodeTerm t₀) c.unpair.2.unpair.1)
                (substVarFormulaCode k (encodeTerm t₀) c.unpair.2.unpair.2) := by
            rw [hunfold]; simp [h3, impCode_def]
          conv_lhs => rw [hsh, decodePseudo_impCode]
          conv_rhs => rw [hc, decodePseudo_impCode]
          rw [ih _ h1 hk, ih _ h2 hk]; rfl
        · by_cases h4 : c.unpair.1 = 4
          · have hlt : c.unpair.2 < c := nat_unpair_right_lt_of_pos_left (by omega)
            have hc : c = allCode c.unpair.2 := by
              rw [allCode_def, ← h4, Nat.pair_unpair]
            have hsh : substVarFormulaCode k (encodeTerm t₀) c =
                allCode (substVarFormulaCode k (encodeTerm t₀) c.unpair.2) := by
              rw [hunfold]; simp [h4, allCode_def]
            conv_lhs => rw [hsh, decodePseudo_allCode]
            conv_rhs => rw [hc, decodePseudo_allCode]
            rw [ih _ hlt (by omega)]
            change ∀' _ = ∀' _
            congr 2; funext i
            refine Fin.lastCases ?_ (fun j ↦ ?_) i
            · simp only [Fin.snoc_last, Fin.val_last]
              have hne : m + 1 ≠ k := by omega
              have hlt' : k < m + 1 := by omega
              simp only [hne, hlt', ↓reduceDIte]; rfl
            · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
              split_ifs with h1 h2
              · exact (relabel_castLE_castSucc hk t₀).symm
              · simp [Term.relabel]
              · simp [Term.relabel]
          · rw [hunfold]; simp only [h12, h3, h4, ↓reduceIte]
            conv_lhs => rw [decodePseudo]
            conv_rhs => rw [decodePseudo]
            simp only [h0, h12, h3, h4, ↓reduceDIte]; rfl

/-- `decodePseudo` maps `substVarFormulaCode k (encodeTerm t₀) c` to
`substLast (decodePseudo c (k + 1)) t₀`. -/
theorem decodePseudo_substVarFormulaCode_encodeTerm_substLast {k : ℕ}
    (t₀ : Language.arithmetic.Term (Empty ⊕ Fin k)) (c : ℕ) :
    decodePseudo (substVarFormulaCode k (encodeTerm t₀) c) k =
      PaperLib.FirstOrder.Language.BoundedFormula.substLast (decodePseudo c (k + 1)) t₀ := by
  rw [decodePseudo_substVarFormulaCode_of_term le_rfl t₀ c, substLast_def,
    substBound_eq_paperLib]
  congr 2; funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last, Fin.val_last, ↓reduceDIte]
    have hid : Sum.map (id : Empty → Empty) (Fin.castLE (le_rfl : k ≤ k)) = id := by
      ext (_ | _) <;> rfl
    rw [hid, Term.relabel_id]
  · simp only [Fin.snoc_castSucc, Fin.val_castSucc, Nat.ne_of_lt j.isLt,
      Nat.not_lt.mpr j.isLt.le, ↓reduceDIte]
    rfl

/-- `decodePseudo` maps `substVarFormulaCode k (encodeNumeral n) c` to
`substLast (decodePseudo c (k + 1)) n`. -/
theorem decodePseudo_substVarFormulaCode_numeral_substLast (k n c : ℕ) :
    decodePseudo (substVarFormulaCode k (encodeNumeral n) c) k =
      PaperLib.FirstOrder.Language.BoundedFormula.substLast (decodePseudo c (k + 1))
        (n : Language.arithmetic.Term (Empty ⊕ Fin k)) := by
  have henc : encodeNumeral n = encodeTerm (n : Language.arithmetic.Term (Empty ⊕ Fin k)) := by
    rw [encodeTerm_natCast]
  rw [henc, decodePseudo_substVarFormulaCode_encodeTerm_substLast]


/-- Definitional equation unfolding `decodePseudo` at tag `0`. -/
theorem decodePseudo_zero_tag {c k : ℕ} (h0 : c.unpair.1 = 0) :
    decodePseudo c k = if c.unpair.2 = 0 then ⊥ else ⊤ := by
  rw [decodePseudo]; simp only [h0, ↓reduceDIte]

end FirstOrder.Arithmetic
