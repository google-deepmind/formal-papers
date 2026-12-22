module

public import PaperLib.NumberTheory.ArithmeticInterpretability.FinitelyGenerated
public import PaperLib.NumberTheory.ArithmeticInterpretability.InjectiveInterpretation

/-!
# Finite-Rank Free ℤ-Algebras and Rings of Algebraic Integers Interpreted in ℤ

This module constructs an explicit $d$-dimensional injective parameter-free ($\emptyset$-)
interpretation in the ring of integers $\mathbb{Z}$ (`FirstOrder.Language.ring`) for any associative
unital ring $R$ whose underlying additive group admits a finite $\mathbb{Z}$-basis
`b : Module.Basis (Fin d) ℤ R`:
1. Closed integer numeral terms (`FirstOrder.Ring.intRingTerm`) and finite sums of ring terms
   (`FirstOrder.Ring.finSumRingTerm`) in `FirstOrder.Language.ring`, together with their semantic
   realization lemmas in arbitrary compatible rings.
2. Bilinear structure-constant expansion (`FirstOrder.Ring.sum_smul_mul_sum_smul_eq`) expressing
   multiplication of $\mathbb{Z}$-linear combinations along a finite $\mathbb{Z}$-basis via integer
   structure constants `b.equivFun (b i * b j) k`.
3. Coordinatewise equality (`FirstOrder.Ring.freeIntRingEquivFormula`), atomic ring-operation graph
   formulas (`FirstOrder.Ring.freeIntRingFunFormula`), and the $d$-dimensional parameter-free
   interpretation (`FirstOrder.Ring.freeIntRingEmptyInterpretation`) of `(R, +, *, -, 0, 1)` in
   $\mathbb{Z}$ with injective coordinate map `b.equivFun.symm`.
4. Unconditional injective $\emptyset$-interpretability in $\mathbb{Z}$ for finitely generated
   $\mathbb{Z}$-free rings (`FirstOrder.Ring.injectiveEmptyInterpretable_int_of_free_finite`),
   finitely generated torsion-free integral $\mathbb{Z}$-algebras
   (`FirstOrder.Ring.injectiveEmptyInterpretable_int_of_fg_isIntegral`), finitely generated
   characteristic-zero integral domains integral over $\mathbb{Z}$
   (`FirstOrder.Ring.injectiveEmptyInterpretable_int_of_fg_charZero_domain`), all rings of
   algebraic integers `NumberField.RingOfIntegers K`
   (`NumberField.RingOfIntegers.injectiveEmptyInterpretable_in_int`), and the $2$-dimensional
   product ring `ℤ × ℤ` (`FirstOrder.Ring.injectiveEmptyInterpretable_prod_int`).

## Main declarations

- `FirstOrder.Ring.intRingTerm`, `FirstOrder.Ring.finSumRingTerm`: closed integer numeral terms and
  finite sums of terms in `FirstOrder.Language.ring`.
- `FirstOrder.Ring.sum_smul_mul_sum_smul_eq`: bilinear structure-constant expansion of products
  with respect to a finite $\mathbb{Z}$-basis.
- `FirstOrder.Ring.freeIntRingEquivFormula`, `FirstOrder.Ring.freeIntRingFunFormula`,
  `FirstOrder.Ring.freeIntRingEmptyInterpretation`: explicit $d$-dimensional parameter-free
  interpretation of a finite-rank $\mathbb{Z}$-free ring in $\mathbb{Z}$.
- `FirstOrder.Ring.injectiveEmptyInterpretable_int_of_free_finite`,
  `FirstOrder.Ring.injectiveEmptyInterpretable_int_of_fg_isIntegral`,
  `FirstOrder.Ring.injectiveEmptyInterpretable_int_of_fg_charZero_domain`,
  `NumberField.RingOfIntegers.injectiveEmptyInterpretable_in_int`,
  `FirstOrder.Ring.injectiveEmptyInterpretable_prod_int`: unconditional injective
  $\emptyset$-interpretability theorems in $\mathbb{Z}$.
-/

@[expose] public section

section FiniteRankRingInIntInterpretation

open FirstOrder FirstOrder.Language
open scoped BigOperators

namespace FirstOrder.Ring

private lemma realize_natRecRingTerm {R α : Type*} [Ring R] [CompatibleRing R]
    (n : ℕ) (v : α → R) :
    (Nat.rec (motive := fun _ ↦ Language.ring.Term α) 0 (fun _ t ↦ t + 1) n).realize v =
      (n : R) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Closed numeral term in `Language.ring` representing an integer `z : ℤ`. -/
def intRingTerm {α : Type*} : ℤ → Language.ring.Term α
  | Int.ofNat n => Nat.rec 0 (fun _ t ↦ t + 1) n
  | Int.negSucc n => -(Nat.rec 0 (fun _ t ↦ t + 1) (n + 1))

/-- Definitional characterization of `FirstOrder.Ring.intRingTerm`. -/
lemma intRingTerm_def {α : Type*} (z : ℤ) :
    (intRingTerm z : Language.ring.Term α) =
      match z with
      | Int.ofNat n => Nat.rec 0 (fun _ t ↦ t + 1) n
      | Int.negSucc n => -(Nat.rec 0 (fun _ t ↦ t + 1) (n + 1)) := by
  cases z <;> rfl

/-- The integer numeral term for `0` is the zero ring term `0`. -/
@[simp, grind =]
lemma intRingTerm_zero {α : Type*} : (intRingTerm 0 : Language.ring.Term α) = 0 := rfl

/-- Realizing `intRingTerm z` in any compatible ring evaluates to the integer cast `(z : R)`. -/
@[simp, grind =]
theorem realize_intRingTerm {R α : Type*} [Ring R] [CompatibleRing R] (z : ℤ) (v : α → R) :
    (intRingTerm z).realize v = (z : R) := by
  cases z with
  | ofNat n =>
    simpa [intRingTerm] using realize_natRecRingTerm n v
  | negSucc n =>
    exact (realize_neg _ v).trans
      ((congrArg Neg.neg (realize_natRecRingTerm (n + 1) v)).trans (Int.cast_negSucc n).symm)

/-- Recursive sum of a finite family of `Language.ring` terms indexed by `Fin n`. -/
def finSumRingTerm {α : Type*} : {n : ℕ} → (Fin n → Language.ring.Term α) → Language.ring.Term α
  | 0, _ => 0
  | n + 1, f => finSumRingTerm (fun i ↦ f (Fin.castSucc i)) + f (Fin.last n)

/-- The empty term sum `finSumRingTerm` over `Fin 0` is `0`. -/
@[simp, grind =]
lemma finSumRingTerm_zero {α : Type*} (f : Fin 0 → Language.ring.Term α) :
    finSumRingTerm f = 0 := rfl

/-- Successor recurrence splitting off the last summand in `finSumRingTerm`. -/
@[simp, grind =]
lemma finSumRingTerm_succ {α : Type*} {n : ℕ} (f : Fin (n + 1) → Language.ring.Term α) :
    finSumRingTerm f = finSumRingTerm (fun i ↦ f (Fin.castSucc i)) + f (Fin.last n) := rfl

/-- Realizing `finSumRingTerm f` in any compatible ring evaluates to
$\sum_i (f_i).\mathrm{realize}\,v$. -/
@[simp, grind =]
theorem realize_finSumRingTerm {R α : Type*} [Ring R] [CompatibleRing R]
    {n : ℕ} (f : Fin n → Language.ring.Term α) (v : α → R) :
    (finSumRingTerm f).realize v = ∑ i : Fin n, (f i).realize v := by
  induction n with
  | zero => simp [finSumRingTerm_zero]
  | succ n ih => rw [finSumRingTerm_succ, realize_add, ih, Fin.sum_univ_castSucc]

/-- Bilinear expansion of a product of $\mathbb{Z}$-linear combinations along a finite
$\mathbb{Z}$-basis `b : Module.Basis (Fin d) ℤ R` in terms of the integer structure constants
`b.equivFun (b i * b j) k`. -/
theorem sum_smul_mul_sum_smul_eq {d : ℕ} {R : Type*} [Ring R]
    (b : Module.Basis (Fin d) ℤ R) (u w : Fin d → ℤ) :
    (∑ i : Fin d, u i • b i) * (∑ j : Fin d, w j • b j) =
      ∑ k : Fin d, (∑ i : Fin d, ∑ j : Fin d, u i * w j * b.equivFun (b i * b j) k) • b k := by
  have hterm : ∀ i j : Fin d, (u i • b i) * (w j • b j) =
      ∑ k : Fin d, (u i * w j * b.equivFun (b i * b j) k) • b k := fun i j ↦ by
    have hcomm : b i * (w j : R) = (w j : R) * b i := (Int.cast_commute (w j) (b i)).symm
    have hscalar : (u i • b i) * (w j • b j) = (u i * w j) • (b i * b j) := by
      rw [zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul]
      calc
        ((u i : R) * b i) * ((w j : R) * b j)
            = (u i : R) * ((b i * (w j : R)) * b j) := by simp only [mul_assoc]
        _ = (u i : R) * (((w j : R) * b i) * b j) := by rw [hcomm]
        _ = ((u i : R) * (w j : R)) * (b i * b j) := by simp only [mul_assoc]
    have hbij : b i * b j = ∑ k : Fin d, b.equivFun (b i * b j) k • b k :=
      (b.sum_equivFun (b i * b j)).symm
    calc
      (u i • b i) * (w j • b j)
          = (u i * w j) • (b i * b j) := hscalar
      _ = (u i * w j) • ∑ k : Fin d, b.equivFun (b i * b j) k • b k :=
        congrArg ((u i * w j) • ·) hbij
      _ = ∑ k : Fin d, (u i * w j) • (b.equivFun (b i * b j) k • b k) := Finset.smul_sum
      _ = ∑ k : Fin d, (u i * w j * b.equivFun (b i * b j) k) • b k :=
        Finset.sum_congr rfl fun k _ ↦ (mul_smul (u i * w j) _ (b k)).symm
  rw [Finset.sum_mul_sum]
  simp_rw [hterm]
  have hswap : ∀ i : Fin d,
      (∑ j : Fin d, ∑ k : Fin d, (u i * w j * b.equivFun (b i * b j) k) • b k) =
        ∑ k : Fin d, ∑ j : Fin d, (u i * w j * b.equivFun (b i * b j) k) • b k :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [Finset.sum_smul]

attribute [local instance] compatibleRingOfRing

/-- Coordinatewise equality formula in `Language.ring[[∅]]` for $d$-tuples in $\mathbb{Z}^d$. -/
noncomputable def freeIntRingEquivFormula (d : ℕ) :
    Language.ring[[(∅ : Set ℤ)]].Formula (Fin d ⊕ Fin d) :=
  (Language.ring.lhomWithConstants (∅ : Set ℤ)).onFormula
    (Formula.iInf fun k : Fin d ↦ Term.equal (Term.var (Sum.inl k)) (Term.var (Sum.inr k)))

/-- Definitional characterization of `FirstOrder.Ring.freeIntRingEquivFormula`. -/
lemma freeIntRingEquivFormula_def (d : ℕ) :
    freeIntRingEquivFormula d =
      (Language.ring.lhomWithConstants (∅ : Set ℤ)).onFormula
        (Formula.iInf fun k : Fin d ↦
          Term.equal (Term.var (Sum.inl k)) (Term.var (Sum.inr k))) := rfl

/-- `freeIntRingEquivFormula d` realizes coordinatewise equality on $d$-tuples in $\mathbb{Z}^d$. -/
@[simp, grind =]
lemma realize_freeIntRingEquivFormula (d : ℕ) (x y : Fin d → ℤ) :
    (freeIntRingEquivFormula d).Realize (Sum.elim x y) ↔ x = y := by
  rw [freeIntRingEquivFormula_def, LHom.realize_onFormula, Formula.realize_iInf, funext_iff]
  refine forall_congr' fun k ↦ ?_
  simp [Formula.realize_equal]

/-- Atomic function-graph formulas in `Language.ring[[∅]]` representing the ring operations of a
ring $R$ equipped with a $\mathbb{Z}$-basis $b : \mathrm{Fin}\,d \to R$ via integer structure
constants. -/
noncomputable def freeIntRingFunFormula {d : ℕ} {R : Type*} [Ring R]
    (b : Module.Basis (Fin d) ℤ R) :
    ∀ {l : ℕ}, Language.ring.Functions l →
      Language.ring[[(∅ : Set ℤ)]].Formula ((Fin l × Fin d) ⊕ Fin d)
  | _, .add =>
    (Language.ring.lhomWithConstants (∅ : Set ℤ)).onFormula
      (Formula.iInf fun k : Fin d ↦
        Term.equal (Term.var (Sum.inl (0, k)) + Term.var (Sum.inl (1, k)))
          (Term.var (Sum.inr k)))
  | _, .mul =>
    (Language.ring.lhomWithConstants (∅ : Set ℤ)).onFormula
      (Formula.iInf fun k : Fin d ↦
        Term.equal
          (finSumRingTerm fun i : Fin d ↦
            finSumRingTerm fun j : Fin d ↦
              Term.var (Sum.inl (0, i)) * Term.var (Sum.inl (1, j)) *
                intRingTerm (b.equivFun (b i * b j) k))
          (Term.var (Sum.inr k)))
  | _, .neg =>
    (Language.ring.lhomWithConstants (∅ : Set ℤ)).onFormula
      (Formula.iInf fun k : Fin d ↦
        Term.equal (-Term.var (Sum.inl (0, k))) (Term.var (Sum.inr k)))
  | _, .zero =>
    (Language.ring.lhomWithConstants (∅ : Set ℤ)).onFormula
      (Formula.iInf fun k : Fin d ↦ Term.equal 0 (Term.var (Sum.inr k)))
  | _, .one =>
    (Language.ring.lhomWithConstants (∅ : Set ℤ)).onFormula
      (Formula.iInf fun k : Fin d ↦
        Term.equal (intRingTerm (b.equivFun 1 k)) (Term.var (Sum.inr k)))

/-- Graph formula of `freeIntRingFunFormula b` for ring addition. -/
@[simp, grind =]
lemma freeIntRingFunFormula_add {d : ℕ} {R : Type*} [Ring R] (b : Module.Basis (Fin d) ℤ R) :
    freeIntRingFunFormula b ringFunc.add =
      (Language.ring.lhomWithConstants (∅ : Set ℤ)).onFormula
        (Formula.iInf fun k : Fin d ↦
          Term.equal (Term.var (Sum.inl (0, k)) + Term.var (Sum.inl (1, k)))
            (Term.var (Sum.inr k))) := rfl

/-- Graph formula of `freeIntRingFunFormula b` for ring multiplication via structure constants. -/
@[simp, grind =]
lemma freeIntRingFunFormula_mul {d : ℕ} {R : Type*} [Ring R] (b : Module.Basis (Fin d) ℤ R) :
    freeIntRingFunFormula b ringFunc.mul =
      (Language.ring.lhomWithConstants (∅ : Set ℤ)).onFormula
        (Formula.iInf fun k : Fin d ↦
          Term.equal
            (finSumRingTerm fun i : Fin d ↦
              finSumRingTerm fun j : Fin d ↦
                Term.var (Sum.inl (0, i)) * Term.var (Sum.inl (1, j)) *
                  intRingTerm (b.equivFun (b i * b j) k))
            (Term.var (Sum.inr k))) := rfl

/-- Graph formula of `freeIntRingFunFormula b` for additive negation. -/
@[simp, grind =]
lemma freeIntRingFunFormula_neg {d : ℕ} {R : Type*} [Ring R] (b : Module.Basis (Fin d) ℤ R) :
    freeIntRingFunFormula b ringFunc.neg =
      (Language.ring.lhomWithConstants (∅ : Set ℤ)).onFormula
        (Formula.iInf fun k : Fin d ↦
          Term.equal (-Term.var (Sum.inl (0, k))) (Term.var (Sum.inr k))) := rfl

/-- Graph formula of `freeIntRingFunFormula b` for the zero constant. -/
@[simp, grind =]
lemma freeIntRingFunFormula_zero {d : ℕ} {R : Type*} [Ring R] (b : Module.Basis (Fin d) ℤ R) :
    freeIntRingFunFormula b ringFunc.zero =
      (Language.ring.lhomWithConstants (∅ : Set ℤ)).onFormula
        (Formula.iInf fun k : Fin d ↦ Term.equal 0 (Term.var (Sum.inr k))) := rfl

/-- Graph formula of `freeIntRingFunFormula b` for the unit constant. -/
@[simp, grind =]
lemma freeIntRingFunFormula_one {d : ℕ} {R : Type*} [Ring R] (b : Module.Basis (Fin d) ℤ R) :
    freeIntRingFunFormula b ringFunc.one =
      (Language.ring.lhomWithConstants (∅ : Set ℤ)).onFormula
        (Formula.iInf fun k : Fin d ↦
          Term.equal (intRingTerm (b.equivFun 1 k)) (Term.var (Sum.inr k))) := rfl

/-- Realization of `freeIntRingFunFormula b f` agrees with the ring operation `f` along
`b.equivFun.symm`. -/
theorem realize_freeIntRingFunFormula_iff {d : ℕ} {R : Type*} [Ring R]
    (b : Module.Basis (Fin d) ℤ R) {l : ℕ} (f : Language.ring.Functions l)
    (x : Fin l → {v : Fin d → ℤ // (⊤ : Language.ring[[(∅ : Set ℤ)]].Formula (Fin d)).Realize v})
    (y : {v : Fin d → ℤ // (⊤ : Language.ring[[(∅ : Set ℤ)]].Formula (Fin d)).Realize v}) :
    (freeIntRingFunFormula b f).Realize
      (Sum.elim (fun p : Fin l × Fin d ↦ (x p.1).val p.2) y.val) ↔
      Structure.funMap f (fun i ↦ b.equivFun.symm (x i).val) = b.equivFun.symm y.val := by
  have heq_iff : ∀ r : R, r = b.equivFun.symm y.val ↔ ∀ k : Fin d, b.equivFun r k = y.val k :=
    fun r ↦ by
      rw [← b.equivFun.injective.eq_iff, b.equivFun.apply_symm_apply, funext_iff]
  cases f with
  | add =>
    rw [freeIntRingFunFormula_add, LHom.realize_onFormula, Formula.realize_iInf,
      CompatibleRing.funMap_add, heq_iff, map_add, b.equivFun.apply_symm_apply,
      b.equivFun.apply_symm_apply]
    exact forall_congr' fun k ↦ by simp [Formula.realize_equal]
  | mul =>
    rw [freeIntRingFunFormula_mul, LHom.realize_onFormula, Formula.realize_iInf,
      CompatibleRing.funMap_mul, heq_iff]
    have hprod : b.equivFun.symm (x 0).val * b.equivFun.symm (x 1).val =
        b.equivFun.symm (fun k ↦ ∑ i : Fin d, ∑ j : Fin d,
          (x 0).val i * (x 1).val j * b.equivFun (b i * b j) k) := by
      rw [b.equivFun_symm_apply, b.equivFun_symm_apply,
        sum_smul_mul_sum_smul_eq b (x 0).val (x 1).val, ← b.equivFun_symm_apply]
    rw [hprod, b.equivFun.apply_symm_apply]
    exact forall_congr' fun k ↦ by simp [Formula.realize_equal]
  | neg =>
    rw [freeIntRingFunFormula_neg, LHom.realize_onFormula, Formula.realize_iInf,
      CompatibleRing.funMap_neg, heq_iff, map_neg, b.equivFun.apply_symm_apply]
    exact forall_congr' fun k ↦ by simp [Formula.realize_equal]
  | zero =>
    rw [freeIntRingFunFormula_zero, LHom.realize_onFormula, Formula.realize_iInf,
      CompatibleRing.funMap_zero, heq_iff]
    exact forall_congr' fun k ↦ by simp [Formula.realize_equal]
  | one =>
    rw [freeIntRingFunFormula_one, LHom.realize_onFormula, Formula.realize_iInf,
      CompatibleRing.funMap_one, heq_iff]
    exact forall_congr' fun k ↦ by simp [Formula.realize_equal]

/-- Explicit $d$-dimensional injective parameter-free interpretation of a ring $R$ equipped with a
$\mathbb{Z}$-basis $b : \mathrm{Fin}\,d \to R$ inside the ring of integers $\mathbb{Z}$. -/
noncomputable def freeIntRingEmptyInterpretation {d : ℕ} {R : Type*} [Ring R]
    (b : Module.Basis (Fin d) ℤ R) :
    Interpretation Language.ring R Language.ring ℤ (∅ : Set ℤ) :=
  Interpretation.ofAtomic d
    (⊤ : Language.ring[[(∅ : Set ℤ)]].Formula (Fin d))
    (freeIntRingEquivFormula d)
    (fun x ↦ b.equivFun.symm x.val)
    (fun r ↦ ⟨⟨b.equivFun r, Formula.realize_top.mpr trivial⟩, b.equivFun.symm_apply_apply r⟩)
    (fun x y ↦
      (realize_freeIntRingEquivFormula d x.val y.val).trans b.equivFun.symm.injective.eq_iff.symm)
    (freeIntRingFunFormula b)
    (fun f x y ↦ realize_freeIntRingFunFormula_iff b f x y)
    (fun r ↦ Empty.elim r)
    (fun r ↦ Empty.elim r)

/-- Definitional characterization of `FirstOrder.Ring.freeIntRingEmptyInterpretation`. -/
lemma freeIntRingEmptyInterpretation_def {d : ℕ} {R : Type*} [Ring R]
    (b : Module.Basis (Fin d) ℤ R) :
    freeIntRingEmptyInterpretation b =
      Interpretation.ofAtomic d (⊤ : Language.ring[[(∅ : Set ℤ)]].Formula (Fin d))
        (freeIntRingEquivFormula d) (fun x ↦ b.equivFun.symm x.val)
        (fun r ↦ ⟨⟨b.equivFun r, Formula.realize_top.mpr trivial⟩, b.equivFun.symm_apply_apply r⟩)
        (fun x y ↦
          (realize_freeIntRingEquivFormula d x.val y.val).trans
              b.equivFun.symm.injective.eq_iff.symm)
        (freeIntRingFunFormula b) (fun f x y ↦ realize_freeIntRingFunFormula_iff b f x y)
        (fun r ↦ Empty.elim r) (fun r ↦ Empty.elim r) := rfl

/-- The interpretation `freeIntRingEmptyInterpretation b` has dimension `d`. -/
@[simp, grind =]
lemma freeIntRingEmptyInterpretation_dim {d : ℕ} {R : Type*} [Ring R]
    (b : Module.Basis (Fin d) ℤ R) :
    (freeIntRingEmptyInterpretation b).dim = d := rfl

/-- The domain formula of `freeIntRingEmptyInterpretation b` is `⊤`. -/
@[simp, grind =]
lemma freeIntRingEmptyInterpretation_domainFormula {d : ℕ} {R : Type*} [Ring R]
    (b : Module.Basis (Fin d) ℤ R) :
    (freeIntRingEmptyInterpretation b).domainFormula = ⊤ := rfl

/-- The equivalence formula of `freeIntRingEmptyInterpretation b` is `freeIntRingEquivFormula d`. -/
@[simp, grind =]
lemma freeIntRingEmptyInterpretation_equivFormula {d : ℕ} {R : Type*} [Ring R]
    (b : Module.Basis (Fin d) ℤ R) :
    (freeIntRingEmptyInterpretation b).equivFormula = freeIntRingEquivFormula d := rfl

/-- The coordinate map of `freeIntRingEmptyInterpretation b` reconstructs elements via
`b.equivFun.symm`. -/
@[simp, grind =]
lemma freeIntRingEmptyInterpretation_coord {d : ℕ} {R : Type*} [Ring R]
    (b : Module.Basis (Fin d) ℤ R)
    (x : {v : Fin d → ℤ // (freeIntRingEmptyInterpretation b).domainFormula.Realize v}) :
    (freeIntRingEmptyInterpretation b).coord x = b.equivFun.symm x.val := rfl

/-- The coordinate map of `freeIntRingEmptyInterpretation b` is injective. -/
theorem injective_freeIntRingEmptyInterpretation_coord {d : ℕ} {R : Type*} [Ring R]
    (b : Module.Basis (Fin d) ℤ R) :
    Function.Injective (freeIntRingEmptyInterpretation b).coord := fun _ _ h ↦
  Subtype.ext (b.equivFun.symm.injective h)

/-- Every ring $R$ whose underlying additive group is a finitely generated free $\mathbb{Z}$-module
is injectively $\emptyset$-interpretable in $\mathbb{Z}$ in `Language.ring`. -/
theorem injectiveEmptyInterpretable_int_of_free_finite (R : Type*) [Ring R]
    [Module.Free ℤ R] [Module.Finite ℤ R] :
    InjectiveEmptyInterpretable Language.ring R Language.ring ℤ :=
  ⟨freeIntRingEmptyInterpretation (Module.finBasis ℤ R),
    injective_freeIntRingEmptyInterpretation_coord (Module.finBasis ℤ R)⟩

/-- Every finitely generated commutative ring $A$ that is integral and torsion-free over
$\mathbb{Z}$ is injectively $\emptyset$-interpretable in $\mathbb{Z}$ in `Language.ring`. -/
theorem injectiveEmptyInterpretable_int_of_fg_isIntegral (A : Type*) [CommRing A]
    [Module.IsTorsionFree ℤ A] [Algebra.IsIntegral ℤ A] (hA : IsFinitelyGeneratedRing A) :
    InjectiveEmptyInterpretable Language.ring A Language.ring ℤ := by
  have : Algebra.FiniteType ℤ A := (isFinitelyGeneratedRing_iff_finiteType_int A).mp hA
  have : Module.Finite ℤ A := Algebra.IsIntegral.finite
  have : Module.Free ℤ A := Module.free_of_finite_type_torsion_free'
  exact injectiveEmptyInterpretable_int_of_free_finite A

/-- Every finitely generated commutative integral domain of characteristic zero that is integral
over $\mathbb{Z}$ (i.e., any finitely generated ring of algebraic integers) is injectively
$\emptyset$-interpretable in $\mathbb{Z}$ in `Language.ring`. -/
theorem injectiveEmptyInterpretable_int_of_fg_charZero_domain (A : Type*) [CommRing A]
    [IsDomain A] [CharZero A] [Algebra.IsIntegral ℤ A] (hA : IsFinitelyGeneratedRing A) :
    InjectiveEmptyInterpretable Language.ring A Language.ring ℤ :=
  injectiveEmptyInterpretable_int_of_fg_isIntegral A hA

end FirstOrder.Ring

end FiniteRankRingInIntInterpretation

section RingOfIntegersAndProductWitness

open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

/-- For every algebraic number field $K$, its ring of algebraic integers
`NumberField.RingOfIntegers K` is injectively $\emptyset$-interpretable in $\mathbb{Z}$ in
`Language.ring`. -/
theorem NumberField.RingOfIntegers.injectiveEmptyInterpretable_in_int
    (K : Type*) [Field K] [NumberField K] :
    InjectiveEmptyInterpretable Language.ring (NumberField.RingOfIntegers K) Language.ring ℤ :=
  FirstOrder.Ring.injectiveEmptyInterpretable_int_of_free_finite (NumberField.RingOfIntegers K)

/-- Non-vacuous $2$-dimensional witness: the product ring `ℤ × ℤ` is injectively
$\emptyset$-interpretable in $\mathbb{Z}$ in `Language.ring`. -/
theorem FirstOrder.Ring.injectiveEmptyInterpretable_prod_int :
    InjectiveEmptyInterpretable Language.ring (ℤ × ℤ) Language.ring ℤ :=
  FirstOrder.Ring.injectiveEmptyInterpretable_int_of_free_finite (ℤ × ℤ)

end RingOfIntegersAndProductWitness
