module

public import PaperLib.ModelTheory.Algebra.ValuedField
public import Mathlib.RingTheory.Perfection

/-!
# Residue-Field Interpretation, Divisibility Transfer, and Definability of Valuation Subrings

This module interprets the residue field in the valued-field language $\mathcal{L}_{\mathrm{val}}$,
transfers value-group divisibility and field perfection across elementary equivalence, and develops
the definability hierarchy (`IsRingDefinable`, `IsZeroDefinable`, `IsExistentialZeroDefinable`,
`IsUniversalZeroDefinable`, `IsValDefinable`) for valuation subrings together with syntactic
elimination of $\emptyset$-definable valuation predicates.

All results are proved under standard Lean axioms.

## Main declarations

- `FirstOrder.ValuedField.residueField_ringElemEquiv_of_valElemEquiv`,
  `FirstOrder.ValuedField.n_divisible_valueGroup_of_valElemEquiv`,
  `FirstOrder.ValuedField.divisible_valueGroup_of_valElemEquiv`,
  `FirstOrder.ValuedField.RingElemEquiv.perfectField_iff`.
- `ValuationSubring.IsRingDefinable`, `ValuationSubring.IsZeroDefinable`,
  `ValuationSubring.IsExistentialZeroDefinable`, `ValuationSubring.IsUniversalZeroDefinable`,
  `ValuationSubring.IsValDefinable`, `ValuationSubring.exists_valElemEquiv_of_zeroDefined`,
  `ValuationSubring.IsZeroDefinable.exists_valElemEquiv_of_ringElemEquiv`,
  `ValuationSubring.IsExistentialZeroDefinable.exists_valElemEquiv_of_ringElemEquiv`,
  `ValuationSubring.IsUniversalZeroDefinable.exists_valElemEquiv_of_ringElemEquiv`.

## References

* Gessica Alecci, Ihsane Hadeg, Franziska Jahnke, Margarete Ketelsen, Isabella Negrini,
  *Definability via the tilting correspondence*, arXiv:2605.23466 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

universe u v w

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula Polynomial

namespace FirstOrder.ValuedField

/-- Translation of an $\mathcal{L}_{\mathrm{ring}}$-bounded formula over the residue field into an
$\mathcal{L}_{\mathrm{val}}$-bounded formula over the valued field. -/
private def translateResidueFormula :
    ∀ {n : ℕ}, Language.ring.BoundedFormula Empty n → Language.valuedRing.BoundedFormula Empty n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => isValMaximal (t₁ + -t₂)
  | _, .rel r _ => Empty.elim r
  | _, .imp φ₁ φ₂ => (translateResidueFormula φ₁) ⟹ (translateResidueFormula φ₂)
  | n, .all φ => ∀' (valPred (ringTerm (&(Fin.last n) : Language.ring.Term (Empty ⊕ Fin (n + 1)))) ⟹
      translateResidueFormula φ)

private lemma realize_term_ringHom {R S : Type*} [_root_.CommRing R] [_root_.CommRing S]
    (f : R →+* S) {α : Type*} (t : Language.ring.Term α) (v : α → R) :
    @Term.realize _ S (FirstOrder.Ring.compatibleRingOfRing S).toStructure _ (f ∘ v) t =
      f (@Term.realize _ R (FirstOrder.Ring.compatibleRingOfRing R).toStructure _ v t) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  let _ := FirstOrder.Ring.compatibleRingOfRing S
  induction t with
  | var a => rfl
  | func g ts ih =>
    rw [Term.realize_func, Term.realize_func]
    cases g with
    | add =>
      simpa [FirstOrder.Ring.CompatibleRing.funMap_add, map_add] using
        congrArg₂ (· + ·) (ih 0) (ih 1)
    | mul =>
      simpa [FirstOrder.Ring.CompatibleRing.funMap_mul, map_mul] using
        congrArg₂ (· * ·) (ih 0) (ih 1)
    | neg =>
      simpa [FirstOrder.Ring.CompatibleRing.funMap_neg, map_neg] using
        congrArg Neg.neg (ih 0)
    | zero =>
      simp [FirstOrder.Ring.CompatibleRing.funMap_zero]
    | one =>
      simp [FirstOrder.Ring.CompatibleRing.funMap_one]

private lemma realize_translateResidueFormula {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) :
    ∀ {n : ℕ} (φ : Language.ring.BoundedFormula Empty n) (xs : Fin n → A),
      @BoundedFormula.Realize _ K (valStructure A) _ _ (translateResidueFormula φ)
          Empty.elim (fun i ↦ (xs i : K)) ↔
        @BoundedFormula.Realize _ (IsLocalRing.ResidueField A)
          (FirstOrder.Ring.compatibleRingOfRing _).toStructure _ _ φ
          Empty.elim (fun i ↦ IsLocalRing.residue A (xs i))
  | _, .falsum, _ => Iff.rfl
  | n, .equal t₁ t₂, xs => by
    let _ := FirstOrder.Ring.compatibleRingOfRing K
    let _ := FirstOrder.Ring.compatibleRingOfRing A
    let _ := FirstOrder.Ring.compatibleRingOfRing (IsLocalRing.ResidueField A)
    let _ := valStructure A
    simp only [translateResidueFormula, realize_isValMaximal]
    have hsub1 : Sum.elim Empty.elim (fun i : Fin n ↦ (xs i : K)) =
        A.subtype ∘ Sum.elim Empty.elim xs := by
      ext z; cases z with | inl e => exact Empty.elim e | inr i => rfl
    have hres1 : Sum.elim Empty.elim (fun i : Fin n ↦ IsLocalRing.residue A (xs i)) =
        IsLocalRing.residue A ∘ Sum.elim Empty.elim xs := by
      ext z; cases z with | inl e => exact Empty.elim e | inr i => rfl
    set a₁ : A := @Term.realize _ A (FirstOrder.Ring.compatibleRingOfRing A).toStructure _
      (Sum.elim Empty.elim xs) t₁
    set a₂ : A := @Term.realize _ A (FirstOrder.Ring.compatibleRingOfRing A).toStructure _
      (Sum.elim Empty.elim xs) t₂
    have hK : @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
        (Sum.elim Empty.elim (fun i ↦ (xs i : K))) (t₁ + -t₂) = ((a₁ - a₂ : A) : K) := by
      rw [FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_neg, hsub1,
        realize_term_ringHom A.subtype t₁, realize_term_ringHom A.subtype t₂]
      exact (sub_eq_add_neg _ _).symm
    have hR1 : @Term.realize _ (IsLocalRing.ResidueField A)
        (FirstOrder.Ring.compatibleRingOfRing _).toStructure _
        (Sum.elim Empty.elim (fun i ↦ IsLocalRing.residue A (xs i))) t₁ =
        IsLocalRing.residue A a₁ := by
      rw [hres1, realize_term_ringHom (IsLocalRing.residue A) t₁]
    have hR2 : @Term.realize _ (IsLocalRing.ResidueField A)
        (FirstOrder.Ring.compatibleRingOfRing _).toStructure _
        (Sum.elim Empty.elim (fun i ↦ IsLocalRing.residue A (xs i))) t₂ =
        IsLocalRing.residue A a₂ := by
      rw [hres1, realize_term_ringHom (IsLocalRing.residue A) t₂]
    dsimp only [BoundedFormula.Realize]
    rw [hK, hR1, hR2, ← mem_maximalIdeal_iff_not_exists_inv A (a₁ - a₂),
      ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  | _, .rel r _, _ => Empty.elim r
  | _, .imp φ₁ φ₂, xs => by
    let _ := valStructure A
    let _ := FirstOrder.Ring.compatibleRingOfRing (IsLocalRing.ResidueField A)
    simp only [translateResidueFormula, BoundedFormula.realize_imp]
    exact imp_congr (realize_translateResidueFormula A φ₁ xs)
      (realize_translateResidueFormula A φ₂ xs)
  | n, .all φ, xs => by
    let _ := FirstOrder.Ring.compatibleRingOfRing K
    let _ := valStructure A
    let _ := FirstOrder.Ring.compatibleRingOfRing (IsLocalRing.ResidueField A)
    simp only [translateResidueFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_valPred]
    have hlast : ∀ b : K,
        @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
          (Sum.elim Empty.elim (Fin.snoc (fun i ↦ (xs i : K)) b)) (&(Fin.last n)) = b :=
      fun b ↦ by simp
    constructor
    · intro h r
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
      let xs' : Fin (n + 1) → A := Fin.snoc xs a
      have hsnoc : Fin.snoc (fun i ↦ IsLocalRing.residue A (xs i)) (IsLocalRing.residue A a) =
          fun i ↦ IsLocalRing.residue A (xs' i) := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [xs']
      have hsnocK : Fin.snoc (fun i ↦ (xs i : K)) (a : K) =
          fun i ↦ ((xs' i : A) : K) := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [xs']
      rw [hsnoc, ← realize_translateResidueFormula A φ xs', ← hsnocK]
      exact h a.val (by rw [hlast]; exact a.property)
    · intro h a haA
      rw [hlast] at haA
      let aA : A := ⟨a, haA⟩
      let xs' : Fin (n + 1) → A := Fin.snoc xs aA
      have hsnocK : Fin.snoc (fun i ↦ (xs i : K)) a =
          fun i ↦ ((xs' i : A) : K) := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [xs', aA]
      have hsnoc : Fin.snoc (fun i ↦ IsLocalRing.residue A (xs i))
          (IsLocalRing.residue A aA) =
          fun i ↦ IsLocalRing.residue A (xs' i) := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [xs', aA]
      rw [hsnocK, realize_translateResidueFormula A φ xs', ← hsnoc]
      exact h (IsLocalRing.residue A aA)

/-- $\mathcal{L}_{\mathrm{val}}$-elementary equivalence of valued fields implies
$\mathcal{L}_{\mathrm{ring}}$-elementary equivalence of their residue fields. -/
theorem residueField_ringElemEquiv_of_valElemEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    (h : ValElemEquiv A B) :
    RingElemEquiv (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) := by
  let _ := valStructure A
  let _ := valStructure B
  let _ := FirstOrder.Ring.compatibleRingOfRing (IsLocalRing.ResidueField A)
  let _ := FirstOrder.Ring.compatibleRingOfRing (IsLocalRing.ResidueField B)
  rw [ringElemEquiv_iff]
  intro σ
  have hA := realize_translateResidueFormula A σ Fin.elim0
  have hB := realize_translateResidueFormula B σ Fin.elim0
  have hfunA : (fun i : Fin 0 ↦ ((Fin.elim0 i : A) : K)) = Fin.elim0 := funext fun i ↦ i.elim0
  have hfunB : (fun i : Fin 0 ↦ ((Fin.elim0 i : B) : L)) = Fin.elim0 := funext fun i ↦ i.elim0
  have hresA : (fun i : Fin 0 ↦ IsLocalRing.residue A (Fin.elim0 i)) = Fin.elim0 :=
    funext fun i ↦ i.elim0
  have hresB : (fun i : Fin 0 ↦ IsLocalRing.residue B (Fin.elim0 i)) = Fin.elim0 :=
    funext fun i ↦ i.elim0
  rw [hfunA, hresA] at hA
  rw [hfunB, hresB] at hB
  have hA' : K ⊨ translateResidueFormula σ ↔ IsLocalRing.ResidueField A ⊨ σ := by
    refine (iff_of_eq ?_).trans (hA.trans (iff_of_eq ?_).symm)
    · dsimp only [Language.Sentence.Realize, Formula.Realize]
      congr
      exact Subsingleton.elim _ _
    · dsimp only [Language.Sentence.Realize, Formula.Realize]
      congr
      exact Subsingleton.elim _ _
  have hB' : L ⊨ translateResidueFormula σ ↔ IsLocalRing.ResidueField B ⊨ σ := by
    refine (iff_of_eq ?_).trans (hB.trans (iff_of_eq ?_).symm)
    · dsimp only [Language.Sentence.Realize, Formula.Realize]
      congr
      exact Subsingleton.elim _ _
    · dsimp only [Language.Sentence.Realize, Formula.Realize]
      congr
      exact Subsingleton.elim _ _
  exact hA'.symm.trans (((valElemEquiv_iff.mp h) (translateResidueFormula σ)).trans hB')

/-- Power of a ring term by a natural number. -/
private def ringTermPow {α : Type*} (t : Language.ring.Term α) : ℕ → Language.ring.Term α
  | 0 => 1
  | n + 1 => ringTermPow t n * t

private lemma realize_ringTermPow {R : Type*} [_root_.CommRing R] {α : Type*}
    (t : Language.ring.Term α) (n : ℕ) (v : α → R) :
    @Term.realize _ R (FirstOrder.Ring.compatibleRingOfRing R).toStructure _ v (ringTermPow t n) =
      (@Term.realize _ R (FirstOrder.Ring.compatibleRingOfRing R).toStructure _ v t) ^ n := by
  let _ := FirstOrder.Ring.compatibleRingOfRing R
  induction n with
  | zero => simp [ringTermPow]
  | succ n ih => simp [ringTermPow, ih, pow_succ]

/-- The $\mathcal{L}_{\mathrm{val}}$-sentence expressing that the value group is $n$-divisible. -/
private def valueGroupDivisibleSentence (n : ℕ) : Language.valuedRing.Sentence :=
  let x : Language.ring.Term (Empty ⊕ Fin 4) := &0
  let y : Language.ring.Term (Empty ⊕ Fin 4) := &1
  let u : Language.ring.Term (Empty ⊕ Fin 4) := &2
  let v : Language.ring.Term (Empty ⊕ Fin 4) := &3
  ∀' (∼(ringTerm (&0 : Language.ring.Term (Empty ⊕ Fin 1)) =' ringTerm 0) ⟹
    ∃' ∃' ∃' (valPred (ringTerm u) ⊓ valPred (ringTerm v) ⊓
      (ringTerm (u * v) =' ringTerm 1) ⊓
      (ringTerm (u * x) =' ringTerm (ringTermPow y n))))

private lemma realize_valueGroupDivisibleSentence_iff {K : Type u} [_root_.Field K]
    (A : ValuationSubring K) {n : ℕ} (hn : n ≠ 0) :
    @Language.Sentence.Realize _ K (valStructure A) (valueGroupDivisibleSentence n) ↔
      ∀ g : A.ValueGroupˣ, ∃ h : A.ValueGroupˣ, h ^ n = g := by
  let _ : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  let _ : Language.valuedRing.Structure K := valStructure A
  have _ : Language.valuedRing.ringLHom.IsExpansionOn K := valStructure_isExpansionOn A
  have hraw :
      K ⊨ valueGroupDivisibleSentence n ↔
        ∀ x : K, x ≠ 0 → ∃ y u v : K, u ∈ A ∧ v ∈ A ∧ u * v = 1 ∧ u * x = y ^ n := by
    simp only [valueGroupDivisibleSentence, Language.Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
      realize_valPred, LHom.realize_onTerm, FirstOrder.Ring.realize_mul,
      FirstOrder.Ring.realize_zero, FirstOrder.Ring.realize_one, realize_ringTermPow]
    constructor
    · intro h x hx
      obtain ⟨y, u, v, ⟨⟨⟨hu, hv⟩, huv⟩, hux⟩⟩ := h x (by simpa [Fin.snoc] using hx)
      exact ⟨y, u, v, by simpa [Fin.snoc] using hu, by simpa [Fin.snoc] using hv,
        by simpa [Fin.snoc] using huv, by simpa [Fin.snoc] using hux⟩
    · intro h x hx
      obtain ⟨y, u, v, hu, hv, huv, hux⟩ := h x (by simpa [Fin.snoc] using hx)
      exact ⟨y, u, v, ⟨⟨⟨by simpa [Fin.snoc] using hu, by simpa [Fin.snoc] using hv⟩,
        by simpa [Fin.snoc] using huv⟩, by simpa [Fin.snoc] using hux⟩⟩
  rw [hraw]
  constructor
  · intro h g
    obtain ⟨x, hx⟩ := A.valuation_surjective (g : A.ValueGroup)
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hx
      exact g.ne_zero hx.symm
    obtain ⟨y, u, v, hu, hv, huv, hux⟩ := h x hx0
    have hvu : v * u = 1 := by rw [mul_comm]; exact huv
    let uA : Aˣ := ⟨⟨u, hu⟩, ⟨v, hv⟩, Subtype.ext huv, Subtype.ext hvu⟩
    have hval : A.valuation (y ^ n) = (g : A.ValueGroup) := by
      rw [← hux, map_mul, show u = (uA : K) from rfl, A.valuation_unit uA, one_mul, hx]
    have hy0 : A.valuation y ≠ 0 := by
      intro hyz
      rw [map_pow, hyz, zero_pow hn] at hval
      exact g.ne_zero hval.symm
    refine ⟨Units.mk0 (A.valuation y) hy0, ?_⟩
    ext
    simp [Units.val_pow_eq_pow_val, ← map_pow, hval]
  · intro h x hx0
    have hvx : A.valuation x ≠ 0 := (Valuation.ne_zero_iff A.valuation).mpr hx0
    obtain ⟨g, hg⟩ := h (Units.mk0 (A.valuation x) hvx)
    obtain ⟨y, hy⟩ := A.valuation_surjective (g : A.ValueGroup)
    have hval : A.valuation (y ^ n) = A.valuation x := by
      rw [map_pow, hy]
      exact congrArg Units.val hg
    obtain ⟨u, hu⟩ := (A.valuation_eq_iff (y ^ n) x).mp hval
    refine ⟨y, (u : K), ((u⁻¹ : Aˣ) : K), u.val.property, u⁻¹.val.property, ?_, hu⟩
    exact_mod_cast Units.mul_inv u

/-- Divisibility of the value group is preserved under $\mathcal{L}_{\mathrm{val}}$-elementary
equivalence. -/
theorem divisible_valueGroup_of_valElemEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    (h : ValElemEquiv A B)
    (hA : ∀ n ≠ 0, ∀ g : A.ValueGroupˣ, ∃ y : A.ValueGroupˣ, y ^ n = g) :
    ∀ n ≠ 0, ∀ g : B.ValueGroupˣ, ∃ y : B.ValueGroupˣ, y ^ n = g := by
  intro n hn
  rw [← realize_valueGroupDivisibleSentence_iff B hn]
  exact ((valElemEquiv_iff.mp h) (valueGroupDivisibleSentence n)).mp
    ((realize_valueGroupDivisibleSentence_iff A hn).mpr (hA n hn))


/-- $n$-divisibility of the value group for a fixed $n \neq 0$ is preserved under
$\mathcal{L}_{\mathrm{val}}$-elementary equivalence. -/
theorem n_divisible_valueGroup_of_valElemEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K} {B : ValuationSubring L}
    (h : ValElemEquiv A B) {n : ℕ} (hn : n ≠ 0)
    (hA : ∀ g : A.ValueGroupˣ, ∃ y : A.ValueGroupˣ, y ^ n = g) :
    ∀ g : B.ValueGroupˣ, ∃ y : B.ValueGroupˣ, y ^ n = g := by
  rw [← realize_valueGroupDivisibleSentence_iff B hn]
  exact ((valElemEquiv_iff.mp h) (valueGroupDivisibleSentence n)).mp
    ((realize_valueGroupDivisibleSentence_iff A hn).mpr hA)

/-- The $\mathcal{L}_{\mathrm{ring}}$-sentence asserting surjectivity of the $p$-th power map. -/
private def frobeniusSurjSentence (p : ℕ) : Language.ring.Sentence :=
  ∀' ∃' (ringTermPow (&1 : Language.ring.Term (Empty ⊕ Fin 2)) p =' &0)

private lemma realize_frobeniusSurjSentence_iff {K : Type u} [_root_.Field K] (p : ℕ) :
    @Language.Sentence.Realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure
        (frobeniusSurjSentence p) ↔
      ∀ y : K, ∃ x : K, x ^ p = y := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  simp [frobeniusSurjSentence, Language.Sentence.Realize, Formula.Realize,
    realize_ringTermPow, Fin.snoc]

private lemma perfectField_iff_forall_pow_eq (F : Type*) [_root_.Field F] (p : ℕ)
    [Fact p.Prime] [CharP F p] :
    PerfectField F ↔ ∀ y : F, ∃ x : F, x ^ p = y := by
  have _ : ExpChar F p := ExpChar.prime (Fact.out : p.Prime)
  constructor
  · intro _ y
    have _ : PerfectRing F p := PerfectField.toPerfectRing (K := F) p
    obtain ⟨x, hx⟩ := surjective_frobenius F p y
    exact ⟨x, by simpa [frobenius_def] using hx⟩
  · intro hsurj
    have _ : PerfectRing F p := PerfectRing.ofSurjective F p fun y ↦ by
      obtain ⟨x, hx⟩ := hsurj y
      exact ⟨x, by simpa [frobenius_def] using hx⟩
    exact PerfectRing.toPerfectField F p

/-- Perfection of fields (`PerfectField`) is preserved under `RingElemEquiv`. -/
theorem RingElemEquiv.perfectField_iff {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] (h : RingElemEquiv K L) :
    PerfectField K ↔ PerfectField L := by
  let p := ringChar K
  have hcharK : CharP K p := ringChar.charP K
  have hcharL : CharP L p := (h.charP_iff p).mp hcharK
  rcases CharP.char_is_prime_or_zero K p with hp | hp0
  · have _ : Fact p.Prime := ⟨hp⟩
    rw [perfectField_iff_forall_pow_eq K p, perfectField_iff_forall_pow_eq L p,
      ← realize_frobeniusSurjSentence_iff p, ← realize_frobeniusSurjSentence_iff p]
    exact (ringElemEquiv_iff.mp h) (frobeniusSurjSentence p)
  · rw [hp0] at hcharK hcharL
    have _ : CharZero K := CharP.charP_to_charZero K
    have _ : CharZero L := CharP.charP_to_charZero L
    exact ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

end FirstOrder.ValuedField


/-! ### 3. Definability Notions for Valuation Subrings -/

namespace ValuationSubring

open FirstOrder.ValuedField

/-- A valuation subring $A \subseteq K$ is $\mathcal{L}_{\mathrm{ring}}$-definable with parameters
in $K$. -/
def IsRingDefinable {K : Type u} [_root_.Field K] (A : ValuationSubring K) : Prop :=
  ∃ (n : ℕ) (φ : Language.ring.Formula (Fin 1 ⊕ Fin n)) (c : Fin n → K),
    ∀ x : K, x ∈ A ↔
      @Language.Formula.Realize Language.ring K
        (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ (Sum.elim ![x] c)

/-- Definitional equality for `ValuationSubring.IsRingDefinable`. -/
theorem isRingDefinable_def {K : Type u} [_root_.Field K] (A : ValuationSubring K) :
    A.IsRingDefinable =
      ∃ (n : ℕ) (φ : Language.ring.Formula (Fin 1 ⊕ Fin n)) (c : Fin n → K),
        ∀ x : K, x ∈ A ↔
          @Language.Formula.Realize Language.ring K
            (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ (Sum.elim ![x] c) :=
  rfl

/-- A valuation subring $A \subseteq K$ is $\emptyset$-definable in
$\mathcal{L}_{\mathrm{ring}}$. -/
def IsZeroDefinable {K : Type u} [_root_.Field K] (A : ValuationSubring K) : Prop :=
  ∃ φ : Language.ring.Formula (Fin 1),
    ∀ x : K, x ∈ A ↔
      @Language.Formula.Realize Language.ring K
        (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ ![x]

/-- Definitional equality for `ValuationSubring.IsZeroDefinable`. -/
theorem isZeroDefinable_def {K : Type u} [_root_.Field K] (A : ValuationSubring K) :
    A.IsZeroDefinable =
      ∃ φ : Language.ring.Formula (Fin 1),
        ∀ x : K, x ∈ A ↔
          @Language.Formula.Realize Language.ring K
            (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ ![x] :=
  rfl

/-- A valuation subring $A \subseteq K$ is existentially $\emptyset$-definable in
$\mathcal{L}_{\mathrm{ring}}$. -/
def IsExistentialZeroDefinable {K : Type u} [_root_.Field K] (A : ValuationSubring K) : Prop :=
  ∃ φ : Language.ring.Formula (Fin 1), φ.IsExistential ∧
    ∀ x : K, x ∈ A ↔
      @Language.Formula.Realize Language.ring K
        (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ ![x]

/-- Definitional equality for `ValuationSubring.IsExistentialZeroDefinable`. -/
theorem isExistentialZeroDefinable_def {K : Type u} [_root_.Field K] (A : ValuationSubring K) :
    A.IsExistentialZeroDefinable =
      ∃ φ : Language.ring.Formula (Fin 1), φ.IsExistential ∧
        ∀ x : K, x ∈ A ↔
          @Language.Formula.Realize Language.ring K
            (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ ![x] :=
  rfl

/-- A valuation subring $A \subseteq K$ is universally $\emptyset$-definable in
$\mathcal{L}_{\mathrm{ring}}$. -/
def IsUniversalZeroDefinable {K : Type u} [_root_.Field K] (A : ValuationSubring K) : Prop :=
  ∃ φ : Language.ring.Formula (Fin 1), φ.IsUniversal ∧
    ∀ x : K, x ∈ A ↔
      @Language.Formula.Realize Language.ring K
        (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ ![x]

/-- Definitional equality for `ValuationSubring.IsUniversalZeroDefinable`. -/
theorem isUniversalZeroDefinable_def {K : Type u} [_root_.Field K] (A : ValuationSubring K) :
    A.IsUniversalZeroDefinable =
      ∃ φ : Language.ring.Formula (Fin 1), φ.IsUniversal ∧
        ∀ x : K, x ∈ A ↔
          @Language.Formula.Realize Language.ring K
            (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ ![x] :=
  rfl

/-- A valuation subring $W \subseteq K$ is definable with parameters in the valued field
$(K, A)$ over $\mathcal{L}_{\mathrm{val}}$. -/
def IsValDefinable {K : Type u} [_root_.Field K] (A W : ValuationSubring K) : Prop :=
  ∃ (n : ℕ) (φ : Language.valuedRing.Formula (Fin 1 ⊕ Fin n)) (c : Fin n → K),
    ∀ x : K, x ∈ W ↔
      @Language.Formula.Realize Language.valuedRing K (valStructure A) _ φ (Sum.elim ![x] c)

/-- Definitional equality for `ValuationSubring.IsValDefinable`. -/
theorem isValDefinable_def {K : Type u} [_root_.Field K] (A W : ValuationSubring K) :
    A.IsValDefinable W =
      ∃ (n : ℕ) (φ : Language.valuedRing.Formula (Fin 1 ⊕ Fin n)) (c : Fin n → K),
        ∀ x : K, x ∈ W ↔
          @Language.Formula.Realize Language.valuedRing K (valStructure A) _ φ
            (Sum.elim ![x] c) :=
  rfl

/-- Existential $\emptyset$-definability implies $\emptyset$-definability. -/
theorem IsExistentialZeroDefinable.isZeroDefinable {K : Type u} [_root_.Field K]
    {A : ValuationSubring K} (h : A.IsExistentialZeroDefinable) : A.IsZeroDefinable :=
  let ⟨φ, _, hφ⟩ := h
  ⟨φ, hφ⟩

/-- Universal $\emptyset$-definability implies $\emptyset$-definability. -/
theorem IsUniversalZeroDefinable.isZeroDefinable {K : Type u} [_root_.Field K]
    {A : ValuationSubring K} (h : A.IsUniversalZeroDefinable) : A.IsZeroDefinable :=
  let ⟨φ, _, hφ⟩ := h
  ⟨φ, hφ⟩

/-- $\emptyset$-definability implies parameter-definability in $\mathcal{L}_{\mathrm{ring}}$. -/
theorem IsZeroDefinable.isRingDefinable {K : Type u} [_root_.Field K]
    {A : ValuationSubring K} (h : A.IsZeroDefinable) : A.IsRingDefinable := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  obtain ⟨φ, hφ⟩ := h
  refine ⟨0, φ.relabel Sum.inl, Fin.elim0, fun x ↦ ?_⟩
  rw [hφ x, Formula.realize_relabel]
  have hcomp : Sum.elim ![x] Fin.elim0 ∘ Sum.inl = ![x] := rfl
  rw [hcomp]

/-- Definability in $\mathcal{L}_{\mathrm{ring}}$ implies definability in
$\mathcal{L}_{\mathrm{val}}$ over any valuation subring `A`. -/
theorem IsRingDefinable.isValDefinable {K : Type u} [_root_.Field K]
    {W : ValuationSubring K} (h : W.IsRingDefinable) (A : ValuationSubring K) :
    A.IsValDefinable W := by
  obtain ⟨n, φ, c, hφ⟩ := h
  refine ⟨n, Language.valuedRing.ringLHom.onFormula φ, c, fun x ↦ ?_⟩
  rw [hφ x, realize_ringLHom_onFormula]

/-- Ring definability is invariant under ring isomorphism. -/
theorem isRingDefinable_iff_of_ringEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] (B : ValuationSubring L) (e : K ≃+* L) :
    (B.comap e.toRingHom).IsRingDefinable ↔ B.IsRingDefinable := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ := FirstOrder.Ring.compatibleRingOfRing L
  let eL : K ≃[Language.ring] L := FirstOrder.Ring.languageEquivEquivRingEquiv.symm e
  have heL : ∀ x : K, eL x = e x := fun _ ↦ rfl
  constructor
  · rintro ⟨n, φ, c, hφ⟩
    refine ⟨n, φ, e ∘ c, fun y ↦ ?_⟩
    have h1 := hφ (e.symm y)
    have hmem : e.symm y ∈ B.comap e.toRingHom ↔ y ∈ B := by simp
    rw [hmem] at h1
    rw [h1]
    have hcomp : eL ∘ Sum.elim ![e.symm y] c = Sum.elim ![y] (e ∘ c) := by
      ext z
      cases z with
      | inl i => fin_cases i; simp [heL]
      | inr j => simp [heL]
    rw [← hcomp]
    exact (StrongHomClass.realize_formula (g := eL) φ).symm
  · rintro ⟨n, φ, c, hφ⟩
    refine ⟨n, φ, e.symm ∘ c, fun x ↦ ?_⟩
    have h1 := hφ (e x)
    have hmem : x ∈ B.comap e.toRingHom ↔ e x ∈ B := Iff.rfl
    rw [hmem, h1]
    have hcomp : eL ∘ Sum.elim ![x] (e.symm ∘ c) = Sum.elim ![e x] c := by
      ext z
      cases z with
      | inl i => fin_cases i; simp [heL]
      | inr j => simp [heL]
    rw [← hcomp]
    exact StrongHomClass.realize_formula (g := eL) φ

private lemma forall_mem_comap_iff_realize_of_ringEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] (B : ValuationSubring L) (e : K ≃+* L)
    (φ : Language.ring.Formula (Fin 1)) :
    (∀ x : K, x ∈ B.comap e.toRingHom ↔
        @Language.Formula.Realize Language.ring K
          (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ ![x]) ↔
      (∀ y : L, y ∈ B ↔
        @Language.Formula.Realize Language.ring L
          (FirstOrder.Ring.compatibleRingOfRing L).toStructure _ φ ![y]) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ := FirstOrder.Ring.compatibleRingOfRing L
  let eL : K ≃[Language.ring] L := FirstOrder.Ring.languageEquivEquivRingEquiv.symm e
  have heL : ∀ x : K, eL x = e x := fun _ ↦ rfl
  constructor
  · intro hφ y
    have h1 := hφ (e.symm y)
    have hmem : e.symm y ∈ B.comap e.toRingHom ↔ y ∈ B := by simp
    rw [hmem] at h1
    rw [h1]
    have hcomp : eL ∘ ![e.symm y] = ![y] := by ext i; fin_cases i; simp [heL]
    rw [← hcomp]
    exact (StrongHomClass.realize_formula (g := eL) φ).symm
  · intro hφ x
    have h1 := hφ (e x)
    have hcomp : eL ∘ ![x] = ![e x] := by ext i; fin_cases i; simp [heL]
    change e x ∈ B ↔ _
    rw [h1, ← hcomp]
    exact StrongHomClass.realize_formula (g := eL) φ

/-- The trivial valuation subring `⊤` is always $\emptyset$-definable in
$\mathcal{L}_{\mathrm{ring}}$. -/
@[simp]
theorem isZeroDefinable_top {K : Type u} [_root_.Field K] :
    (⊤ : ValuationSubring K).IsZeroDefinable :=
  ⟨BoundedFormula.equal (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inl (0 : Fin 1))),
    fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ ValuationSubring.mem_top _⟩⟩

/-- $\emptyset$-definability in $\mathcal{L}_{\mathrm{ring}}$ is invariant under ring
isomorphism. -/
theorem isZeroDefinable_iff_of_ringEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] (B : ValuationSubring L) (e : K ≃+* L) :
    (B.comap e.toRingHom).IsZeroDefinable ↔ B.IsZeroDefinable :=
  exists_congr fun φ ↦ forall_mem_comap_iff_realize_of_ringEquiv B e φ

/-- Existential $\emptyset$-definability is invariant under ring isomorphism. -/
theorem isExistentialZeroDefinable_iff_of_ringEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] (B : ValuationSubring L) (e : K ≃+* L) :
    (B.comap e.toRingHom).IsExistentialZeroDefinable ↔ B.IsExistentialZeroDefinable :=
  exists_congr fun φ ↦ and_congr_right fun _ ↦ forall_mem_comap_iff_realize_of_ringEquiv B e φ

/-- Universal $\emptyset$-definability is invariant under ring isomorphism. -/
theorem isUniversalZeroDefinable_iff_of_ringEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] (B : ValuationSubring L) (e : K ≃+* L) :
    (B.comap e.toRingHom).IsUniversalZeroDefinable ↔ B.IsUniversalZeroDefinable :=
  exists_congr fun φ ↦ and_congr_right fun _ ↦ forall_mem_comap_iff_realize_of_ringEquiv B e φ

/-- Definability in $\mathcal{L}_{\mathrm{val}}$ is invariant under ring isomorphism. -/
theorem isValDefinable_iff_of_ringEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] (A W : ValuationSubring L) (e : K ≃+* L) :
    (A.comap e.toRingHom).IsValDefinable (W.comap e.toRingHom) ↔ A.IsValDefinable W := by
  let _ := valStructure (A.comap e.toRingHom)
  let _ := valStructure A
  let eVal : Language.valuedRing.Equiv K L :=
    { toEquiv := e.toEquiv
      map_fun' := by
        intro n f x
        rcases f with f | f
        · cases f with
          | add => exact map_add e (x 0) (x 1)
          | mul => exact map_mul e (x 0) (x 1)
          | neg => exact map_neg e (x 0)
          | zero => exact map_zero e
          | one => exact map_one e
        · exact Empty.elim f
      map_rel' := by
        intro n r x
        rcases r with r | r
        · exact Empty.elim r
        · cases n with
          | zero => exact Empty.elim r
          | succ m =>
            cases m with
            | zero => exact Iff.rfl
            | succ k => exact Empty.elim r }
  have heVal : ∀ x : K, eVal x = e x := fun _ ↦ rfl
  constructor
  · rintro ⟨n, φ, c, hφ⟩
    refine ⟨n, φ, e ∘ c, fun y ↦ ?_⟩
    have h1 := hφ (e.symm y)
    have hmem : e.symm y ∈ W.comap e.toRingHom ↔ y ∈ W := by simp
    rw [hmem] at h1
    rw [h1]
    have hcomp : eVal ∘ Sum.elim ![e.symm y] c = Sum.elim ![y] (e ∘ c) := by
      ext z
      cases z with
      | inl i => fin_cases i; simp [heVal]
      | inr j => simp [heVal]
    rw [← hcomp]
    exact (StrongHomClass.realize_formula (g := eVal) φ).symm
  · rintro ⟨n, φ, c, hφ⟩
    refine ⟨n, φ, e.symm ∘ c, fun x ↦ ?_⟩
    have h1 := hφ (e x)
    have hcomp : eVal ∘ Sum.elim ![x] (e.symm ∘ c) = Sum.elim ![e x] c := by
      ext z
      cases z with
      | inl i => fin_cases i; simp [heVal]
      | inr j => simp [heVal]
    change e x ∈ W ↔ _
    rw [h1, ← hcomp]
    exact StrongHomClass.realize_formula (g := eVal) φ

/-- Pull back an $\mathcal{L}_{\mathrm{val}}$-term to an $\mathcal{L}_{\mathrm{ring}}$-term
(possible because `valRelLang` has no function symbols). -/
private def toRingTerm {α : Type*} : Language.valuedRing.Term α → Language.ring.Term α
  | .var a => .var a
  | .func (Sum.inl f) ts => .func f (fun i ↦ toRingTerm (ts i))
  | .func (Sum.inr f) _ => Empty.elim f

private lemma realize_toRingTerm {K : Type u} [_root_.Field K]
    (S : Language.valuedRing.Structure K)
    (hfun : ∀ {n : ℕ} (f : Language.ring.Functions n) (x : Fin n → K),
      S.funMap (Sum.inl f) x =
        (FirstOrder.Ring.compatibleRingOfRing K).funMap f x)
    {α : Type*} (t : Language.valuedRing.Term α) (v : α → K) :
    @Term.realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ v (toRingTerm t) =
      @Term.realize _ K S _ v t := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  let _ := S
  induction t with
  | var a => rfl
  | func f ts ih =>
    rcases f with f | f
    · dsimp only [toRingTerm, Term.realize]
      rw [hfun]
      congr 1
      funext i
      exact ih i
    · exact Empty.elim f

/-- Substitute a term `t` with `n` bound variables for the single free variable of a term with `m`
extra bound variables. -/
private def substTermBound {n m : ℕ} (t : Language.ring.Term (Empty ⊕ Fin n)) :
    Language.ring.Term (Fin 1 ⊕ Fin m) → Language.ring.Term (Empty ⊕ Fin (n + m))
  | .var (Sum.inl _) => t.relabel (Sum.map id (Fin.castAdd m))
  | .var (Sum.inr j) => .var (Sum.inr (Fin.natAdd n j))
  | .func f ts => .func f (fun i ↦ substTermBound t (ts i))

private lemma fin_snoc_append {α : Type*} {n m : ℕ} (xs : Fin n → α) (ys : Fin m → α) (a : α) :
    Fin.snoc (Fin.append xs ys) a = Fin.append xs (Fin.snoc ys a) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    have hlast : Fin.last (n.add m) = Fin.natAdd n (Fin.last m) := by ext; simp
    rw [hlast, Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · have hcast : (Fin.castAdd m j₁).castSucc = Fin.castAdd (m + 1) j₁ := by ext; simp
      rw [Fin.append_left, hcast, Fin.append_left]
    · have hnat : (Fin.natAdd n j₂).castSucc = Fin.natAdd n j₂.castSucc := by ext; simp
      rw [Fin.append_right, hnat, Fin.append_right, Fin.snoc_castSucc]

private lemma realize_substTermBound {K : Type u} [_root_.Field K] {n m : ℕ}
    (t : Language.ring.Term (Empty ⊕ Fin n)) (s : Language.ring.Term (Fin 1 ⊕ Fin m))
    (xs : Fin n → K) (ys : Fin m → K) :
    let _ := FirstOrder.Ring.compatibleRingOfRing K
    (substTermBound t s).realize (Sum.elim Empty.elim (Fin.append xs ys)) =
      s.realize (Sum.elim ![t.realize (Sum.elim Empty.elim xs)] ys) := by
  let _ := FirstOrder.Ring.compatibleRingOfRing K
  induction s with
  | var z =>
    cases z with
    | inl i =>
      fin_cases i
      simp only [substTermBound, Term.realize_relabel, Term.realize_var, Sum.elim_inl]
      congr 1
      ext w
      cases w with
      | inl e => exact Empty.elim e
      | inr j => simp [Fin.append_left]
    | inr j =>
      simp [substTermBound, Fin.append_right]
  | func f ts ih =>
    simp only [substTermBound, Term.realize_func]
    congr 1
    funext i
    exact ih i

/-- Substitute a term `t` with `n` bound variables into a bounded formula with 1 free variable. -/
private def substFormulaBound {n : ℕ} (t : Language.ring.Term (Empty ⊕ Fin n)) :
    ∀ {m : ℕ}, Language.ring.BoundedFormula (Fin 1) m → Language.ring.BoundedFormula Empty (n + m)
  | _, .falsum => .falsum
  | _, .equal s₁ s₂ => .equal (substTermBound t s₁) (substTermBound t s₂)
  | _, .rel r _ => Empty.elim r
  | _, .imp φ₁ φ₂ => .imp (substFormulaBound t φ₁) (substFormulaBound t φ₂)
  | _, .all φ => (substFormulaBound t φ).all

private lemma realize_substFormulaBound {K : Type u} [_root_.Field K] {n : ℕ}
    (t : Language.ring.Term (Empty ⊕ Fin n)) :
    ∀ {m : ℕ} (φ : Language.ring.BoundedFormula (Fin 1) m) (xs : Fin n → K) (ys : Fin m → K),
      @BoundedFormula.Realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ _
          (substFormulaBound t φ) Empty.elim (Fin.append xs ys) ↔
        @BoundedFormula.Realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ _
          φ ![@Term.realize Language.ring K
            (FirstOrder.Ring.compatibleRingOfRing K).toStructure _
            (Sum.elim Empty.elim xs) t] ys
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal s₁ s₂, xs, ys => by
    let _ := FirstOrder.Ring.compatibleRingOfRing K
    dsimp only [substFormulaBound, BoundedFormula.Realize]
    rw [realize_substTermBound, realize_substTermBound]
  | _, .rel r _, _, _ => Empty.elim r
  | _, .imp φ₁ φ₂, xs, ys => by
    let _ := FirstOrder.Ring.compatibleRingOfRing K
    simp only [substFormulaBound, BoundedFormula.realize_imp]
    exact imp_congr (realize_substFormulaBound t φ₁ xs ys)
      (realize_substFormulaBound t φ₂ xs ys)
  | _, .all φ, xs, ys => by
    let _ := FirstOrder.Ring.compatibleRingOfRing K
    simp only [substFormulaBound, BoundedFormula.realize_all]
    refine forall_congr' fun a ↦ ?_
    rw [fin_snoc_append]
    exact realize_substFormulaBound t φ xs (Fin.snoc ys a)

/-- Replace every occurrence of `valRel` in an $\mathcal{L}_{\mathrm{val}}$-bounded formula by a
fixed $\mathcal{L}_{\mathrm{ring}}$-formula `φ` with one free variable. -/
private def elimValRel (φ : Language.ring.Formula (Fin 1)) :
    ∀ {n : ℕ}, Language.valuedRing.BoundedFormula Empty n → Language.ring.BoundedFormula Empty n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (toRingTerm t₁) (toRingTerm t₂)
  | _, .rel (Sum.inl r) _ => Empty.elim r
  | _, .rel (l := 0) (Sum.inr r) _ => Empty.elim r
  | _, .rel (l := 1) (Sum.inr _) ts => substFormulaBound (toRingTerm (ts 0)) φ
  | _, .rel (l := _ + 2) (Sum.inr r) _ => Empty.elim r
  | _, .imp ψ₁ ψ₂ => .imp (elimValRel φ ψ₁) (elimValRel φ ψ₂)
  | _, .all ψ => (elimValRel φ ψ).all

private lemma realize_elimValRel {K : Type u} [_root_.Field K]
    (φ : Language.ring.Formula (Fin 1)) (S : Language.valuedRing.Structure K)
    (hfun : ∀ {n : ℕ} (f : Language.ring.Functions n) (x : Fin n → K),
      S.funMap (Sum.inl f) x = (FirstOrder.Ring.compatibleRingOfRing K).funMap f x)
    (hrel : ∀ x : K, S.RelMap Language.valuedRing.valRel ![x] ↔
      @Language.Formula.Realize Language.ring K
        (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ ![x]) :
    ∀ {n : ℕ} (ψ : Language.valuedRing.BoundedFormula Empty n) (xs : Fin n → K),
      @BoundedFormula.Realize _ K (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ _
          (elimValRel φ ψ) Empty.elim xs ↔
        @BoundedFormula.Realize _ K S _ _ ψ Empty.elim xs
  | _, .falsum, _ => by
    let _ := FirstOrder.Ring.compatibleRingOfRing K
    let _ := S
    rfl
  | _, .equal t₁ t₂, xs => by
    let _ := FirstOrder.Ring.compatibleRingOfRing K
    let _ := S
    dsimp only [elimValRel, BoundedFormula.Realize]
    rw [realize_toRingTerm S hfun t₁, realize_toRingTerm S hfun t₂]
  | _, .rel (Sum.inl r) _, _ => Empty.elim r
  | _, .rel (l := 0) (Sum.inr r) _, _ => Empty.elim r
  | _, .rel (l := 1) (Sum.inr r) ts, xs => by
    let _ := FirstOrder.Ring.compatibleRingOfRing K
    let _ := S
    cases r
    have happ : Fin.append xs Fin.elim0 = xs := by
      ext i; simp
    have hsub := realize_substFormulaBound (K := K) (toRingTerm (ts 0)) φ xs Fin.elim0
    rw [happ] at hsub
    change (substFormulaBound (toRingTerm (ts 0)) φ).Realize Empty.elim xs ↔
      S.RelMap Language.valuedRing.valRel (fun i ↦ Term.realize (Sum.elim Empty.elim xs) (ts i))
    rw [hsub]
    have hts : (fun i : Fin 1 ↦ Term.realize (Sum.elim Empty.elim xs) (ts i)) =
        ![Term.realize (Sum.elim Empty.elim xs) (ts 0)] := by
      ext i; fin_cases i; rfl
    rw [hts, hrel, realize_toRingTerm S hfun (ts 0)]
    rfl
  | _, .rel (l := _ + 2) (Sum.inr r) _, _ => Empty.elim r
  | _, .imp ψ₁ ψ₂, xs => by
    let _ := FirstOrder.Ring.compatibleRingOfRing K
    let _ := S
    simp only [elimValRel, BoundedFormula.realize_imp]
    exact imp_congr (realize_elimValRel φ S hfun hrel ψ₁ xs)
      (realize_elimValRel φ S hfun hrel ψ₂ xs)
  | _, .all ψ, xs => by
    let _ := FirstOrder.Ring.compatibleRingOfRing K
    let _ := S
    simp only [elimValRel, BoundedFormula.realize_all]
    exact forall_congr' fun a ↦ realize_elimValRel φ S hfun hrel ψ (Fin.snoc xs a)

/-- If a formula `φ` $\emptyset$-defines a valuation subring `A` of `K` and `RingElemEquiv K L`,
then `φ` $\emptyset$-defines a valuation subring `B` of `L` with `ValElemEquiv A B`. -/
theorem exists_valElemEquiv_of_zeroDefined {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K}
    (φ : Language.ring.Formula (Fin 1))
    (hφ : ∀ x : K, x ∈ A ↔
      @Language.Formula.Realize Language.ring K
        (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ ![x])
    (hKL : RingElemEquiv K L) :
    ∃ B : ValuationSubring L,
      (∀ y : L, y ∈ B ↔
        @Language.Formula.Realize Language.ring L
          (FirstOrder.Ring.compatibleRingOfRing L).toStructure _ φ ![y]) ∧
      ValElemEquiv A B := by
  let SL : Language.valuedRing.Structure L :=
    { funMap := fun {_} f ↦
        match f with
        | Sum.inl g => (FirstOrder.Ring.compatibleRingOfRing L).funMap g
        | Sum.inr g => Empty.elim g
      RelMap := fun {n} r ↦
        match n, r with
        | 0, Sum.inl r => Empty.elim r
        | 0, Sum.inr r => Empty.elim r
        | 1, Sum.inl r => Empty.elim r
        | 1, Sum.inr _ => fun x ↦
            @Language.Formula.Realize Language.ring L
              (FirstOrder.Ring.compatibleRingOfRing L).toStructure _ φ ![x 0]
        | _ + 2, Sum.inl r => Empty.elim r
        | _ + 2, Sum.inr r => Empty.elim r }
  have hfunK : ∀ {n : ℕ} (f : Language.ring.Functions n) (x : Fin n → K),
      (valStructure A).funMap (Sum.inl f) x =
        (FirstOrder.Ring.compatibleRingOfRing K).funMap f x :=
    fun f x ↦ valStructure_funMap_inl A f x
  have hfunL : ∀ {n : ℕ} (f : Language.ring.Functions n) (x : Fin n → L),
      SL.funMap (Sum.inl f) x =
        (FirstOrder.Ring.compatibleRingOfRing L).funMap f x := fun _ _ ↦ rfl
  have hrelK : ∀ x : K, (valStructure A).RelMap Language.valuedRing.valRel ![x] ↔
      @Language.Formula.Realize Language.ring K
        (FirstOrder.Ring.compatibleRingOfRing K).toStructure _ φ ![x] := fun x ↦ by
    rw [valStructure_relMap_valRel]
    exact hφ x
  have hrelL : ∀ y : L, SL.RelMap Language.valuedRing.valRel ![y] ↔
      @Language.Formula.Realize Language.ring L
        (FirstOrder.Ring.compatibleRingOfRing L).toStructure _ φ ![y] := fun _ ↦ Iff.rfl
  have hsent : ∀ σ : Language.valuedRing.Sentence,
      @Language.Sentence.Realize _ K (valStructure A) σ ↔
        @Language.Sentence.Realize _ L SL σ := by
    intro σ
    let _ := FirstOrder.Ring.compatibleRingOfRing K
    let _ := FirstOrder.Ring.compatibleRingOfRing L
    let _ := valStructure A
    have hK := realize_elimValRel φ (valStructure A) hfunK hrelK σ Fin.elim0
    have hL := realize_elimValRel φ SL hfunL hrelL σ Fin.elim0
    have hK' : K ⊨ elimValRel φ σ ↔ @Language.Sentence.Realize _ K (valStructure A) σ := by
      refine (iff_of_eq ?_).trans (hK.trans (iff_of_eq ?_).symm)
      · dsimp only [Language.Sentence.Realize, Formula.Realize]
        congr
        exact Subsingleton.elim _ _
      · dsimp only [Language.Sentence.Realize, Formula.Realize]
        congr
        exact Subsingleton.elim _ _
    have hL' : L ⊨ elimValRel φ σ ↔ @Language.Sentence.Realize _ L SL σ := by
      refine (iff_of_eq ?_).trans (hL.trans (iff_of_eq ?_).symm)
      · dsimp only [Language.Sentence.Realize, Formula.Realize]
        congr
        exact Subsingleton.elim _ _
      · dsimp only [Language.Sentence.Realize, Formula.Realize]
        congr
        exact Subsingleton.elim _ _
    exact hK'.symm.trans (((ringElemEquiv_iff.mp hKL) (elimValRel φ σ)).trans hL')
  have hmodL : @Theory.Model Language.valuedRing L SL Theory.valuedField :=
    ⟨fun σ hσ ↦ (hsent σ).mp ((model_valuedField A).realize_of_mem σ hσ)⟩
  obtain ⟨B, hBmem, hBsent⟩ := exists_valuationSubring_eq_valStructure SL hfunL hmodL
  refine ⟨B, fun y ↦ (hBmem y).trans (hrelL y), ?_⟩
  rw [valElemEquiv_iff]
  intro σ
  exact (hsent σ).trans (hBsent σ).symm

/-- Transfer of $\emptyset$-definability along `RingElemEquiv`: if `A` is $\emptyset$-definable in
`K` and `RingElemEquiv K L`, then there exists a $\emptyset$-definable valuation subring `B` of `L`
with `ValElemEquiv A B`. -/
theorem IsZeroDefinable.exists_valElemEquiv_of_ringElemEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K}
    (hA : A.IsZeroDefinable) (hKL : RingElemEquiv K L) :
    ∃ B : ValuationSubring L, B.IsZeroDefinable ∧ ValElemEquiv A B := by
  obtain ⟨φ, hφ⟩ := hA
  obtain ⟨B, hB, hAB⟩ := exists_valElemEquiv_of_zeroDefined φ hφ hKL
  exact ⟨B, ⟨φ, hB⟩, hAB⟩

/-- Transfer of existential $\emptyset$-definability along `RingElemEquiv`. -/
theorem IsExistentialZeroDefinable.exists_valElemEquiv_of_ringElemEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K}
    (hA : A.IsExistentialZeroDefinable) (hKL : RingElemEquiv K L) :
    ∃ B : ValuationSubring L, B.IsExistentialZeroDefinable ∧ ValElemEquiv A B := by
  obtain ⟨φ, hEx, hφ⟩ := hA
  obtain ⟨B, hB, hAB⟩ := exists_valElemEquiv_of_zeroDefined φ hφ hKL
  exact ⟨B, ⟨φ, hEx, hB⟩, hAB⟩

/-- Transfer of universal $\emptyset$-definability along `RingElemEquiv`. -/
theorem IsUniversalZeroDefinable.exists_valElemEquiv_of_ringElemEquiv {K : Type u} {L : Type v}
    [_root_.Field K] [_root_.Field L] {A : ValuationSubring K}
    (hA : A.IsUniversalZeroDefinable) (hKL : RingElemEquiv K L) :
    ∃ B : ValuationSubring L, B.IsUniversalZeroDefinable ∧ ValElemEquiv A B := by
  obtain ⟨φ, hUniv, hφ⟩ := hA
  obtain ⟨B, hB, hAB⟩ := exists_valElemEquiv_of_zeroDefined φ hφ hKL
  exact ⟨B, ⟨φ, hUniv, hB⟩, hAB⟩

end ValuationSubring
