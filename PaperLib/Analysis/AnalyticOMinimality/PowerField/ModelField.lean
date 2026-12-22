module

public import PaperLib.Analysis.AnalyticOMinimality.PowerField.HilbertJump
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.UniformFinite
public import PaperLib.ModelTheory.Algebra.IsRealClosed.Defs
public import PaperLib.ModelTheory.OMinimality.Monotonicity.Defs
public import PaperLib.ModelTheory.OMinimality.Monotonicity.Global
public import PaperLib.ModelTheory.OMinimality.Monotonicity.Local
public import PaperLib.ModelTheory.OMinimality.Closure.CurveSelection
public import PaperLib.ModelTheory.OMinimality.Closure.Pregeometry
public import PaperLib.ModelTheory.OMinimality.Closure.Selector

/-!
# Ordered-Field, Valuation, and O-Minimal Infrastructure for Models of `realExpansionTheory`

Given any `F : Real.FunctionFamily` and any model `N ⊨ realExpansionTheory F`, this module
extracts the ordered field structure on `N`, the canonical ordered-field embedding
`realEmbed : ℝ →+* N`, the Archimedean valuation ring and standard-part map `stdPart`,
Tarski–Vaught elementarity of definable closure `dcl`, and zero-IVT cut/frontier lemmas for
o-minimal models.
-/

@[expose] public section

namespace Real

open FirstOrder FirstOrder.Language FirstOrder.Ring Set Filter

/-! ### 1. Compatible Real Expansion and Extracted Ordered Field Structure -/

/-- Typeclass witnessing compatibility between a `Field`/`LinearOrder`/`IsStrictOrderedRing`
structure on `N` and its `(realExpansion F).Structure N`. -/
class CompatibleRealExpansion (F : FunctionFamily) (N : Type*)
    [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    [(realExpansion F).Structure N] : Prop where
  /-- `constSym 0` is interpreted as `0`. -/
  funMap_const_zero :
    Structure.funMap (L := realExpansion F) (M := N)
      (RealExpansionFunc.constSym (F := F) 0) finZeroElim = 0
  /-- `constSym 1` is interpreted as `1`. -/
  funMap_const_one :
    Structure.funMap (L := realExpansion F) (M := N)
      (RealExpansionFunc.constSym (F := F) 1) finZeroElim = 1
  /-- `addSym` is interpreted as `+`. -/
  funMap_add : ∀ x : Fin 2 → N,
    Structure.funMap (L := realExpansion F) (M := N)
      (RealExpansionFunc.addSym (F := F)) x = x 0 + x 1
  /-- `mulSym` is interpreted as `*`. -/
  funMap_mul : ∀ x : Fin 2 → N,
    Structure.funMap (L := realExpansion F) (M := N)
      (RealExpansionFunc.mulSym (F := F)) x = x 0 * x 1
  /-- `leSym` is interpreted as `≤`. -/
  relMap_le : ∀ x : Fin 2 → N,
    Structure.RelMap (L := realExpansion F) (M := N)
      RealExpansionRel.leSym x ↔ x 0 ≤ x 1

/-- The standard real structure `ℝ` is a `CompatibleRealExpansion F ℝ`. -/
instance instCompatibleRealExpansionReal (F : FunctionFamily) :
    CompatibleRealExpansion F ℝ where
  funMap_const_zero := rfl
  funMap_const_one := rfl
  funMap_add _ := rfl
  funMap_mul _ := rfl
  relMap_le _ := Iff.rfl

/-- Every `CompatibleRealExpansion F N` is an `(realExpansion F).OrderedStructure N`. -/
theorem orderedStructure_of_compatibleRealExpansion {F : FunctionFamily} {N : Type*}
    [Field N] [LinearOrder N] [IsStrictOrderedRing N]
    [(realExpansion F).Structure N] [h : CompatibleRealExpansion F N] :
    (realExpansion F).OrderedStructure N :=
  ⟨h.relMap_le⟩

/-- Translate a `(Language.ring.sum Language.order)`-term to a `(realExpansion F)`-term,
interpreting `-t` as `(-1) * t`. -/
def ringOrderToRealExpTerm (F : FunctionFamily) {α : Type*} :
    (Language.ring.sum Language.order).Term α → (realExpansion F).Term α
  | .var a => .var a
  | .func (Sum.inl ringFunc.zero) _ =>
      .func (RealExpansionFunc.constSym (F := F) 0) finZeroElim
  | .func (Sum.inl ringFunc.one) _ =>
      .func (RealExpansionFunc.constSym (F := F) 1) finZeroElim
  | .func (Sum.inl ringFunc.add) ts =>
      .func (RealExpansionFunc.addSym (F := F))
        ![ringOrderToRealExpTerm F (ts 0), ringOrderToRealExpTerm F (ts 1)]
  | .func (Sum.inl ringFunc.mul) ts =>
      .func (RealExpansionFunc.mulSym (F := F))
        ![ringOrderToRealExpTerm F (ts 0), ringOrderToRealExpTerm F (ts 1)]
  | .func (Sum.inl ringFunc.neg) ts =>
      .func (RealExpansionFunc.mulSym (F := F))
        ![.func (RealExpansionFunc.constSym (F := F) (-1)) finZeroElim,
          ringOrderToRealExpTerm F (ts 0)]
  | .func (Sum.inr f) _ => Empty.elim f

/-- Translate a `(Language.ring.sum Language.order)` bounded formula to a `(realExpansion F)`
bounded formula. -/
def ringOrderToRealExpFormula (F : FunctionFamily) {α : Type*} :
    ∀ {n : ℕ}, (Language.ring.sum Language.order).BoundedFormula α n →
      (realExpansion F).BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (ringOrderToRealExpTerm F t₁) (ringOrderToRealExpTerm F t₂)
  | _, .rel (Sum.inl r) _ => Empty.elim r
  | _, .rel (Sum.inr Language.orderRel.le) ts =>
      .rel RealExpansionRel.leSym
        ![ringOrderToRealExpTerm F (ts 0), ringOrderToRealExpTerm F (ts 1)]
  | _, .imp φ₁ φ₂ =>
      .imp (ringOrderToRealExpFormula F φ₁) (ringOrderToRealExpFormula F φ₂)
  | _, .all φ => .all (ringOrderToRealExpFormula F φ)

/-- Induced `(Language.ring.sum Language.order).Structure N` from a
`(realExpansion F).Structure N`, interpreting negation as multiplication by `constSym (-1)`. -/
@[instance_reducible]
def ringOrderStructureOfRealExpansion (F : FunctionFamily) (N : Type*)
    [(realExpansion F).Structure N] : (Language.ring.sum Language.order).Structure N where
  funMap {n} f x := match n, f with
    | _, Sum.inl ringFunc.zero =>
        Structure.funMap (L := realExpansion F) (M := N)
          (RealExpansionFunc.constSym (F := F) 0) finZeroElim
    | _, Sum.inl ringFunc.one =>
        Structure.funMap (L := realExpansion F) (M := N)
          (RealExpansionFunc.constSym (F := F) 1) finZeroElim
    | _, Sum.inl ringFunc.add =>
        Structure.funMap (L := realExpansion F) (M := N)
          (RealExpansionFunc.addSym (F := F)) x
    | _, Sum.inl ringFunc.mul =>
        Structure.funMap (L := realExpansion F) (M := N)
          (RealExpansionFunc.mulSym (F := F)) x
    | _, Sum.inl ringFunc.neg =>
        Structure.funMap (L := realExpansion F) (M := N)
          (RealExpansionFunc.mulSym (F := F))
          ![Structure.funMap (L := realExpansion F) (M := N)
              (RealExpansionFunc.constSym (F := F) (-1)) finZeroElim, x 0]
    | _, Sum.inr f => Empty.elim f
  RelMap {n} r x := match n, r with
    | _, Sum.inl r => Empty.elim r
    | _, Sum.inr Language.orderRel.le =>
        Structure.RelMap (L := realExpansion F) (M := N) RealExpansionRel.leSym x

private lemma realize_ringOrderToRealExpTerm (F : FunctionFamily) (N : Type*)
    [(realExpansion F).Structure N] {α : Type*} (v : α → N)
    (t : (Language.ring.sum Language.order).Term α) :
    (ringOrderToRealExpTerm F t).realize v =
      @Term.realize (Language.ring.sum Language.order) N
        (ringOrderStructureOfRealExpansion F N) α v t := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    rcases f with f | f
    · cases f with
      | zero =>
        change Structure.funMap (L := realExpansion F) (M := N)
            (RealExpansionFunc.constSym (F := F) 0) _ =
          Structure.funMap (L := realExpansion F) (M := N)
            (RealExpansionFunc.constSym (F := F) 0) finZeroElim
        congr 1; exact Subsingleton.elim _ _
      | one =>
        change Structure.funMap (L := realExpansion F) (M := N)
            (RealExpansionFunc.constSym (F := F) 1) _ =
          Structure.funMap (L := realExpansion F) (M := N)
            (RealExpansionFunc.constSym (F := F) 1) finZeroElim
        congr 1; exact Subsingleton.elim _ _
      | add =>
        change Structure.funMap (L := realExpansion F) (M := N)
            (RealExpansionFunc.addSym (F := F)) _ =
          Structure.funMap (L := realExpansion F) (M := N)
            (RealExpansionFunc.addSym (F := F)) _
        congr 1; funext i; fin_cases i <;> exact ih _
      | mul =>
        change Structure.funMap (L := realExpansion F) (M := N)
            (RealExpansionFunc.mulSym (F := F)) _ =
          Structure.funMap (L := realExpansion F) (M := N)
            (RealExpansionFunc.mulSym (F := F)) _
        congr 1; funext i; fin_cases i <;> exact ih _
      | neg =>
        change Structure.funMap (L := realExpansion F) (M := N)
            (RealExpansionFunc.mulSym (F := F)) _ =
          Structure.funMap (L := realExpansion F) (M := N)
            (RealExpansionFunc.mulSym (F := F)) _
        congr 1; funext i; fin_cases i
        · change Structure.funMap (L := realExpansion F) (M := N)
              (RealExpansionFunc.constSym (F := F) (-1)) _ =
            Structure.funMap (L := realExpansion F) (M := N)
              (RealExpansionFunc.constSym (F := F) (-1)) finZeroElim
          congr 1; exact Subsingleton.elim _ _
        · exact ih 0
    · exact Empty.elim f

private lemma realize_ringOrderToRealExpFormula (F : FunctionFamily) (N : Type*)
    [(realExpansion F).Structure N] {α : Type*} {n : ℕ}
    (φ : (Language.ring.sum Language.order).BoundedFormula α n)
    (v : α → N) (xs : Fin n → N) :
    (ringOrderToRealExpFormula F φ).Realize v xs ↔
      @BoundedFormula.Realize (Language.ring.sum Language.order) N
        (ringOrderStructureOfRealExpansion F N) α n φ v xs := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    simp only [ringOrderToRealExpFormula, BoundedFormula.Realize,
      realize_ringOrderToRealExpTerm]
  | rel r ts =>
    rcases r with r | r
    · exact Empty.elim r
    · cases r with
      | le =>
        change Structure.RelMap (L := realExpansion F) (M := N) RealExpansionRel.leSym _ ↔
          Structure.RelMap (L := realExpansion F) (M := N) RealExpansionRel.leSym _
        refine Iff.of_eq (congrArg
          (Structure.RelMap (L := realExpansion F) (M := N) RealExpansionRel.leSym) ?_)
        funext i; fin_cases i <;> exact realize_ringOrderToRealExpTerm F N _ (ts _)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [ringOrderToRealExpFormula, BoundedFormula.Realize, ih₁, ih₂]
  | all φ ih =>
    simp only [ringOrderToRealExpFormula, BoundedFormula.Realize]
    exact forall_congr' fun a ↦ ih (Fin.snoc xs a)

/-- Every model `N ⊨ realExpansionTheory F` models `Theory.orderedField` in its induced
`(Language.ring.sum Language.order)`-structure. -/
theorem models_orderedField_of_models_realExpansionTheory (F : FunctionFamily) (N : Type*)
    [(realExpansion F).Structure N] [hN : N ⊨ realExpansionTheory F] :
    @Theory.Model (Language.ring.sum Language.order) N
      (ringOrderStructureOfRealExpansion F N) Theory.orderedField := by
  let _ : (Language.ring.sum Language.order).Structure N :=
    ringOrderStructureOfRealExpansion F N
  refine ⟨fun σ hσ ↦ ?_⟩
  let instRO : (Language.ring.sum Language.order).Structure ℝ :=
    ringOrderStructureOfRealExpansion F ℝ
  let instR : Language.ring.Structure ℝ :=
    @FirstOrder.OrderedRing.ringStructureOfOrderedRingStructure ℝ instRO
  let instO : Language.order.Structure ℝ :=
    @FirstOrder.OrderedRing.orderStructureOfOrderedRingStructure ℝ instRO
  let hCR : CompatibleRing ℝ :=
    { toStructure := instR
      funMap_add := fun _ ↦ rfl
      funMap_mul := fun _ ↦ rfl
      funMap_neg := fun x ↦ by change (-1 : ℝ) * x 0 = -(x 0); ring
      funMap_zero := fun _ ↦ rfl
      funMap_one := fun _ ↦ rfl }
  have hsum : instRO =
      @Language.sumStructure Language.ring Language.order ℝ hCR.toStructure instO :=
    FirstOrder.OrderedRing.sum_eq_reduct_structures ℝ (inst := instRO)
  have hordO : @Language.OrderedStructure Language.order ℝ inferInstance inferInstance instO :=
    @Language.OrderedStructure.mk Language.order ℝ inferInstance inferInstance instO
      fun _ ↦ Iff.rfl
  have hord : @Language.OrderedStructure (Language.ring.sum Language.order) ℝ
      inferInstance inferInstance
      (@Language.sumStructure Language.ring Language.order ℝ hCR.toStructure instO) :=
    @Language.orderedStructure_sum Language.ring ℝ hCR.toStructure inferInstance instO hordO
  have hR_sum : @Theory.Model (Language.ring.sum Language.order) ℝ
      (@Language.sumStructure Language.ring Language.order ℝ hCR.toStructure instO)
      Theory.orderedField :=
    @FirstOrder.OrderedRing.instModelOrderedField ℝ _ _ _ hCR instO hord
  have hR_ind :
      @Theory.Model (Language.ring.sum Language.order) ℝ instRO Theory.orderedField := by
    rw [hsum]; exact hR_sum
  have hR_real : @BoundedFormula.Realize (Language.ring.sum Language.order) ℝ
      instRO Empty 0 σ Empty.elim finZeroElim := by
    have h := hR_ind.realize_of_mem σ hσ
    rw [Sentence.Realize, Formula.Realize] at h
    convert h
  have hR_exp : ℝ ⊨ ringOrderToRealExpFormula F σ := by
    rw [Sentence.Realize, Formula.Realize]
    convert (realize_ringOrderToRealExpFormula F ℝ σ Empty.elim finZeroElim).mpr hR_real
  have hN_exp : N ⊨ ringOrderToRealExpFormula F σ :=
    hN.realize_of_mem (ringOrderToRealExpFormula F σ) (mem_realExpansionTheory_iff.mpr hR_exp)
  have hN_real :
      (ringOrderToRealExpFormula F σ).Realize (Empty.elim : Empty → N) finZeroElim := by
    rw [Sentence.Realize, Formula.Realize] at hN_exp
    convert hN_exp
  rw [Sentence.Realize, Formula.Realize]
  convert (realize_ringOrderToRealExpFormula F N σ Empty.elim finZeroElim).mp hN_real

/-- Extracted `Field` instance on any model `N ⊨ realExpansionTheory F`. -/
@[instance_reducible]
noncomputable def fieldOfRealExpansion (F : FunctionFamily) (N : Type*)
    [(realExpansion F).Structure N] [N ⊨ realExpansionTheory F] : Field N :=
  @FirstOrder.OrderedRing.fieldOfModelOrderedField N (ringOrderStructureOfRealExpansion F N)
    (models_orderedField_of_models_realExpansionTheory F N)

/-- Extracted `LinearOrder` instance on any model `N ⊨ realExpansionTheory F`. -/
@[instance_reducible]
noncomputable def linearOrderOfRealExpansion (F : FunctionFamily) (N : Type*)
    [(realExpansion F).Structure N] [N ⊨ realExpansionTheory F] : LinearOrder N :=
  @FirstOrder.OrderedRing.linearOrderOfModelOrderedField N (ringOrderStructureOfRealExpansion F N)
    (models_orderedField_of_models_realExpansionTheory F N)

/-- Extracted `IsStrictOrderedRing` instance on any model `N ⊨ realExpansionTheory F`. -/
theorem isStrictOrderedRing_of_realExpansion (F : FunctionFamily) (N : Type*)
    [(realExpansion F).Structure N] [N ⊨ realExpansionTheory F] :
    @IsStrictOrderedRing N (fieldOfRealExpansion F N).toSemiring
      (linearOrderOfRealExpansion F N).toPartialOrder :=
  @FirstOrder.OrderedRing.isStrictOrderedRing_of_model_orderedField N
    (ringOrderStructureOfRealExpansion F N) (models_orderedField_of_models_realExpansionTheory F N)

/-- Extracted `CompatibleRealExpansion` instance on any model `N ⊨ realExpansionTheory F`. -/
theorem compatibleRealExpansion_of_models (F : FunctionFamily) (N : Type*)
    [(realExpansion F).Structure N] [N ⊨ realExpansionTheory F] :
    @CompatibleRealExpansion F N (fieldOfRealExpansion F N)
      (linearOrderOfRealExpansion F N) (isStrictOrderedRing_of_realExpansion F N) _ := by
  let _ : Field N := fieldOfRealExpansion F N
  let _ : LinearOrder N := linearOrderOfRealExpansion F N
  have _ : IsStrictOrderedRing N := isStrictOrderedRing_of_realExpansion F N
  let instRO : (Language.ring.sum Language.order).Structure N :=
    ringOrderStructureOfRealExpansion F N
  have hmod : @Theory.Model _ N instRO Theory.orderedField :=
    models_orderedField_of_models_realExpansionTheory F N
  let hCR := @FirstOrder.OrderedRing.compatibleRingOfModelOrderedField N instRO hmod
  have hOrd := @FirstOrder.OrderedRing.orderedStructure_of_model_orderedField N instRO hmod
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hCR.funMap_zero finZeroElim
  · exact hCR.funMap_one finZeroElim
  · intro x; exact hCR.funMap_add x
  · intro x; exact hCR.funMap_mul x
  · intro x; exact hOrd.relMap_leSymb x

/-! ### 2. Transfer and Canonical Embedding `ℝ →+* N` -/

/-- Any `(realExpansion F)`-sentence holding in `ℝ` holds in `N`. -/
theorem realize_sentence_of_real {F : FunctionFamily} {N : Type*}
    [(realExpansion F).Structure N] [hN : N ⊨ realExpansionTheory F]
    (σ : (realExpansion F).Sentence) (hR : ℝ ⊨ σ) : N ⊨ σ :=
  hN.realize_of_mem σ (mem_realExpansionTheory_iff.mpr hR)

section RealExpansionModel

variable {F : FunctionFamily} {N : Type*}
  [Field N] [LinearOrder N] [IsStrictOrderedRing N]
  [(realExpansion F).Structure N] [CompatibleRealExpansion F N]
  [hN : N ⊨ realExpansionTheory F]

/-- Every ordered field is densely ordered (`(a + b) / 2` lies strictly between `a` and `b`). -/
theorem denselyOrdered_of_orderedField {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : DenselyOrdered K :=
  ⟨fun a b hab ↦ ⟨(a + b) / 2, by linarith, by linarith⟩⟩

/-- Canonical map `ℝ → N` sending `r : ℝ` to the interpretation of `constSym r`. -/
def realEmbedFun (F : FunctionFamily) (N : Type*) [(realExpansion F).Structure N] (r : ℝ) : N :=
  Structure.funMap (L := realExpansion F) (M := N)
    (RealExpansionFunc.constSym (F := F) r) finZeroElim

lemma realEmbedFun_def (F : FunctionFamily) (N : Type*) [(realExpansion F).Structure N] (r : ℝ) :
    realEmbedFun F N r =
      Structure.funMap (L := realExpansion F) (M := N)
        (RealExpansionFunc.constSym (F := F) r) finZeroElim := rfl

private lemma realize_constTerm {α : Type*} (M : Type*) [(realExpansion F).Structure M]
    (v : α → M) (c : ℝ) :
    (Term.func (L := realExpansion F)
      (RealExpansionFunc.constSym (F := F) c) finZeroElim).realize v =
      realEmbedFun F M c := by
  change Structure.funMap (L := realExpansion F) (M := M)
    (RealExpansionFunc.constSym (F := F) c) _ = _
  exact congrArg _ (Subsingleton.elim _ _)

lemma realEmbedFun_add (r s : ℝ) :
    realEmbedFun F N (r + s) = realEmbedFun F N r + realEmbedFun F N s := by
  let σ : (realExpansion F).Sentence :=
    Term.equal (Term.func (RealExpansionFunc.constSym (F := F) (r + s)) finZeroElim)
      (Term.func (RealExpansionFunc.addSym (F := F))
        ![Term.func (RealExpansionFunc.constSym (F := F) r) finZeroElim,
          Term.func (RealExpansionFunc.constSym (F := F) s) finZeroElim])
  have hR : ℝ ⊨ σ := by
    dsimp only [σ]
    rw [Sentence.Realize, Formula.realize_equal, realize_constTerm]
    rfl
  have hM : N ⊨ σ := realize_sentence_of_real σ hR
  dsimp only [σ] at hM
  rw [Sentence.Realize, Formula.realize_equal, realize_constTerm] at hM
  change realEmbedFun F N (r + s) =
    Structure.funMap (L := realExpansion F) (M := N) (RealExpansionFunc.addSym (F := F))
      (fun i : Fin 2 ↦
        (![Term.func (L := realExpansion F) (RealExpansionFunc.constSym (F := F) r) finZeroElim,
           Term.func (L := realExpansion F) (RealExpansionFunc.constSym (F := F) s) finZeroElim]
          i).realize (default : Empty → N)) at hM
  have harg : (fun i : Fin 2 ↦
      (![Term.func (L := realExpansion F) (RealExpansionFunc.constSym (F := F) r) finZeroElim,
         Term.func (L := realExpansion F) (RealExpansionFunc.constSym (F := F) s) finZeroElim]
        i).realize (default : Empty → N)) =
      ![realEmbedFun F N r, realEmbedFun F N s] := by
    funext i; fin_cases i <;> exact realize_constTerm N default _
  rw [harg, CompatibleRealExpansion.funMap_add] at hM
  exact hM

lemma realEmbedFun_mul (r s : ℝ) :
    realEmbedFun F N (r * s) = realEmbedFun F N r * realEmbedFun F N s := by
  let σ : (realExpansion F).Sentence :=
    Term.equal (Term.func (RealExpansionFunc.constSym (F := F) (r * s)) finZeroElim)
      (Term.func (RealExpansionFunc.mulSym (F := F))
        ![Term.func (RealExpansionFunc.constSym (F := F) r) finZeroElim,
          Term.func (RealExpansionFunc.constSym (F := F) s) finZeroElim])
  have hR : ℝ ⊨ σ := by
    dsimp only [σ]
    rw [Sentence.Realize, Formula.realize_equal, realize_constTerm]
    rfl
  have hM : N ⊨ σ := realize_sentence_of_real σ hR
  dsimp only [σ] at hM
  rw [Sentence.Realize, Formula.realize_equal, realize_constTerm] at hM
  change realEmbedFun F N (r * s) =
    Structure.funMap (L := realExpansion F) (M := N) (RealExpansionFunc.mulSym (F := F))
      (fun i : Fin 2 ↦
        (![Term.func (L := realExpansion F) (RealExpansionFunc.constSym (F := F) r) finZeroElim,
           Term.func (L := realExpansion F) (RealExpansionFunc.constSym (F := F) s) finZeroElim]
          i).realize (default : Empty → N)) at hM
  have harg : (fun i : Fin 2 ↦
      (![Term.func (L := realExpansion F) (RealExpansionFunc.constSym (F := F) r) finZeroElim,
         Term.func (L := realExpansion F) (RealExpansionFunc.constSym (F := F) s) finZeroElim]
        i).realize (default : Empty → N)) =
      ![realEmbedFun F N r, realEmbedFun F N s] := by
    funext i; fin_cases i <;> exact realize_constTerm N default _
  rw [harg, CompatibleRealExpansion.funMap_mul] at hM
  exact hM

/-- Canonical ring homomorphism `ℝ →+* M` given by the constant symbols `constSym r`. -/
def realEmbed (F : FunctionFamily) (M : Type*)
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [CompatibleRealExpansion F M]
    [M ⊨ realExpansionTheory F] : ℝ →+* M where
  toFun := realEmbedFun F M
  map_one' := CompatibleRealExpansion.funMap_const_one (F := F)
  map_mul' := realEmbedFun_mul
  map_zero' := CompatibleRealExpansion.funMap_const_zero (F := F)
  map_add' := realEmbedFun_add

@[simp] lemma realEmbed_apply (r : ℝ) :
    realEmbed F N r =
      Structure.funMap (L := realExpansion F) (M := N)
        (RealExpansionFunc.constSym (F := F) r) finZeroElim := rfl

lemma realEmbed_le_of_le {r s : ℝ} (hrs : r ≤ s) : realEmbed F N r ≤ realEmbed F N s := by
  let rTerm : (realExpansion F).Term (Empty ⊕ Fin 0) :=
    Term.func (RealExpansionFunc.constSym (F := F) r) finZeroElim
  let sTerm : (realExpansion F).Term (Empty ⊕ Fin 0) :=
    Term.func (RealExpansionFunc.constSym (F := F) s) finZeroElim
  let σ : (realExpansion F).Sentence :=
    BoundedFormula.rel (RealExpansionRel.leSym : (realExpansion F).Relations 2) ![rTerm, sTerm]
  have hR : ℝ ⊨ σ := hrs
  have hM : N ⊨ σ := realize_sentence_of_real σ hR
  change Structure.RelMap (L := realExpansion F) (M := N) RealExpansionRel.leSym
    (fun i : Fin 2 ↦ (![rTerm, sTerm] i).realize (Sum.elim default finZeroElim)) at hM
  have harg : (fun i : Fin 2 ↦
      (![rTerm, sTerm] i).realize (Sum.elim (default : Empty → N) finZeroElim)) =
      ![realEmbed F N r, realEmbed F N s] := by
    funext i; fin_cases i <;> exact realize_constTerm N _ _
  rw [harg] at hM
  exact (CompatibleRealExpansion.relMap_le (F := F) ![realEmbed F N r, realEmbed F N s]).mp hM

lemma realEmbed_le_iff {r s : ℝ} : realEmbed F N r ≤ realEmbed F N s ↔ r ≤ s := by
  refine ⟨fun h ↦ ?_, realEmbed_le_of_le⟩
  by_contra hnot
  have hlt : s < r := lt_of_not_ge hnot
  have hle : realEmbed F N s ≤ realEmbed F N r := realEmbed_le_of_le hlt.le
  have heq : realEmbed F N r = realEmbed F N s := le_antisymm h hle
  exact hlt.ne ((realEmbed F N).injective heq).symm

lemma realEmbed_lt_iff {r s : ℝ} : realEmbed F N r < realEmbed F N s ↔ r < s := by
  rw [lt_iff_not_ge, lt_iff_not_ge, realEmbed_le_iff]

lemma strictMono_realEmbed : StrictMono (realEmbed F N) := fun _ _ h ↦ realEmbed_lt_iff.mpr h

lemma realEmbed_pos_iff {r : ℝ} : 0 < realEmbed F N r ↔ 0 < r := by
  rw [← map_zero (realEmbed F N), realEmbed_lt_iff]

lemma realEmbed_mem_dcl (A : Set N) (r : ℝ) : realEmbed F N r ∈ (realExpansion F).dcl N A := by
  rw [mem_dcl_iff, Set.Definable₁]
  let t : (realExpansion F).Term (Fin 1) :=
    Term.func (RealExpansionFunc.constSym (F := F) r) finZeroElim
  have h0 : (∅ : Set N).Definable (realExpansion F) {v : Fin 1 → N | v 0 = realEmbed F N r} :=
    Set.empty_definable_iff.mpr ⟨Term.equal (Term.var 0) t, Set.ext fun v ↦ by
      simp only [Set.mem_ofPred_eq, Formula.realize_equal, Term.realize_var,
        t, realize_constTerm]
      rfl⟩
  exact h0.mono (empty_subset A)

/-! ### 3. Archimedean Valuation Ring and Standard Part -/

/-- An element `x : N` is finite (in the Archimedean valuation ring `V` of `N`) if `|x| ≤ n`
for some `n : ℕ`. -/
def isFiniteVal (x : N) : Prop := ∃ n : ℕ, |x| ≤ (n : N)

/-- An element `x : N` is a positive unit of the Archimedean valuation ring `V` if
`n⁻¹ ≤ x ≤ n` for some `0 < n : ℕ`. -/
def isPosUnitVal (x : N) : Prop := ∃ n : ℕ, 0 < n ∧ ((n : N)⁻¹ ≤ x ∧ x ≤ (n : N))

lemma isPosUnitVal.pos {x : N} (hx : isPosUnitVal x) : 0 < x := by
  rcases hx with ⟨n, hn, hlo, _⟩
  have hn' : (0 : N) < (n : N) := Nat.cast_pos.mpr hn
  exact lt_of_lt_of_le (inv_pos.mpr hn') hlo

lemma isPosUnitVal.isFiniteVal {x : N} (hx : isPosUnitVal x) : isFiniteVal x := by
  have hpos := hx.pos
  rcases hx with ⟨n, _, _, hhi⟩
  exact ⟨n, by rwa [abs_of_pos hpos]⟩

omit [IsStrictOrderedRing N] in
lemma isPosUnitVal_one : isPosUnitVal (1 : N) :=
  ⟨1, one_pos, by simp, by simp⟩

lemma isPosUnitVal_realEmbed {r : ℝ} (hr : 0 < r) : isPosUnitVal (realEmbed F N r) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max r r⁻¹)
  have hnpos : 0 < n := by
    have : (0 : ℝ) < n := lt_of_lt_of_le (lt_of_lt_of_le hr (le_max_left _ _)) hn.le
    exact_mod_cast this
  refine ⟨n, hnpos, ?_, ?_⟩
  · have h1 : (n : ℝ)⁻¹ ≤ r := by
      have : r⁻¹ < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
      exact (inv_le_comm₀ (Nat.cast_pos.mpr hnpos) hr).mpr this.le
    have h2 := realEmbed_le_of_le (F := F) (N := N) h1
    simpa only [map_inv₀, map_natCast] using h2
  · have h1 : r ≤ (n : ℝ) := le_trans (le_max_left _ _) hn.le
    have h2 := realEmbed_le_of_le (F := F) (N := N) h1
    simpa only [map_natCast] using h2

lemma isPosUnitVal.mul {x y : N} (hx : isPosUnitVal x) (hy : isPosUnitVal y) :
    isPosUnitVal (x * y) := by
  have hypos : 0 < y := hy.pos
  rcases hx with ⟨n, hn, hlo1, hhi1⟩
  rcases hy with ⟨m, hm, hlo2, hhi2⟩
  refine ⟨n * m, Nat.mul_pos hn hm, ?_, ?_⟩
  · push_cast
    rw [mul_inv_rev, mul_comm]
    exact mul_le_mul hlo1 hlo2 (inv_nonneg.mpr (Nat.cast_nonneg m))
      (le_trans (inv_nonneg.mpr (Nat.cast_nonneg n)) hlo1)
  · push_cast
    exact mul_le_mul hhi1 hhi2 hypos.le (Nat.cast_nonneg n)

lemma isPosUnitVal.inv {x : N} (hx : isPosUnitVal x) : isPosUnitVal x⁻¹ := by
  have hpos := hx.pos
  rcases hx with ⟨n, hn, hlo, hhi⟩
  have hn' : (0 : N) < (n : N) := Nat.cast_pos.mpr hn
  refine ⟨n, hn, ?_, ?_⟩
  · exact (inv_le_inv₀ hn' hpos).mpr hhi
  · exact (inv_le_comm₀ hpos hn').mpr hlo

lemma isPosUnitVal.div {x y : N} (hx : isPosUnitVal x) (hy : isPosUnitVal y) :
    isPosUnitVal (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

lemma isPosUnitVal.pow {x : N} (hx : isPosUnitVal x) (k : ℕ) : isPosUnitVal (x ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using isPosUnitVal_one
  | succ k ih => rw [pow_succ]; exact ih.mul hx

lemma isPosUnitVal.zpow {x : N} (hx : isPosUnitVal x) (m : ℤ) : isPosUnitVal (x ^ m) := by
  cases m with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hx.pow k
  | negSucc k => simpa only [zpow_negSucc] using (hx.pow (k + 1)).inv

lemma isPosUnitVal_of_le_of_le {u x v : N} (hu : isPosUnitVal u) (hv : isPosUnitVal v)
    (hux : u ≤ x) (hxv : x ≤ v) : isPosUnitVal x := by
  rcases hu with ⟨n, hn, hlo, _⟩
  rcases hv with ⟨m, hm, _, hhi⟩
  let k : ℕ := max n m
  have hk : 0 < k := lt_of_lt_of_le hn (le_max_left n m)
  refine ⟨k, hk, ?_, ?_⟩
  · have hkn : (k : N)⁻¹ ≤ (n : N)⁻¹ :=
      (inv_le_inv₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hn)).mpr
        (Nat.cast_le.mpr (le_max_left n m))
    exact hkn.trans (hlo.trans hux)
  · exact hxv.trans (hhi.trans (Nat.cast_le.mpr (le_max_right n m)))

lemma isFiniteVal_realEmbed (r : ℝ) : isFiniteVal (realEmbed F N r) := by
  obtain ⟨n, hn⟩ := exists_nat_ge |r|
  refine ⟨n, ?_⟩
  rw [abs_le] at hn ⊢
  constructor
  · have h := realEmbed_le_of_le (F := F) (N := N) hn.1
    simpa only [map_neg, map_natCast] using h
  · have h := realEmbed_le_of_le (F := F) (N := N) hn.2
    simpa only [map_natCast] using h

lemma isFiniteVal.add {x y : N} (hx : isFiniteVal x) (hy : isFiniteVal y) :
    isFiniteVal (x + y) := by
  rcases hx with ⟨n, hn⟩
  rcases hy with ⟨m, hm⟩
  refine ⟨n + m, ?_⟩
  push_cast
  exact (abs_add_le x y).trans (add_le_add hn hm)

omit [IsStrictOrderedRing N] in
lemma isFiniteVal.neg {x : N} (hx : isFiniteVal x) : isFiniteVal (-x) := by
  rcases hx with ⟨n, hn⟩
  exact ⟨n, by rwa [abs_neg]⟩

lemma isFiniteVal.sub {x y : N} (hx : isFiniteVal x) (hy : isFiniteVal y) :
    isFiniteVal (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma isFiniteVal.mul {x y : N} (hx : isFiniteVal x) (hy : isFiniteVal y) :
    isFiniteVal (x * y) := by
  rcases hx with ⟨n, hn⟩
  rcases hy with ⟨m, hm⟩
  refine ⟨n * m, ?_⟩
  push_cast
  rw [abs_mul]
  exact mul_le_mul hn hm (abs_nonneg y) (Nat.cast_nonneg n)

/-- The standard part of a finite element `x : M` as a real number. -/
noncomputable def stdPart (F : FunctionFamily) {M : Type*}
    [Field M] [LinearOrder M] [IsStrictOrderedRing M]
    [(realExpansion F).Structure M] [CompatibleRealExpansion F M]
    [M ⊨ realExpansionTheory F] (x : M) : ℝ :=
  sSup {r : ℝ | realEmbed F M r ≤ x}

lemma bddAbove_le_set_of_isFiniteVal {x : N} (hx : isFiniteVal x) :
    BddAbove {r : ℝ | realEmbed F N r ≤ x} := by
  rcases hx with ⟨n, hn⟩
  refine ⟨(n : ℝ), fun r hr ↦ ?_⟩
  have h1 : realEmbed F N r ≤ (n : N) := hr.trans (le_trans (le_abs_self x) hn)
  rw [← map_natCast (realEmbed F N) n] at h1
  exact realEmbed_le_iff.mp h1

lemma nonempty_le_set_of_isFiniteVal {x : N} (hx : isFiniteVal x) :
    {r : ℝ | realEmbed F N r ≤ x}.Nonempty := by
  rcases hx with ⟨n, hn⟩
  refine ⟨-(n : ℝ), ?_⟩
  have h1 : -(n : N) ≤ x := (abs_le.mp hn).1
  simpa only [mem_ofPred_eq, map_neg, map_natCast] using h1

lemma realEmbed_le_of_lt_stdPart {x : N} (hx : isFiniteVal x) {r : ℝ}
    (hr : r < stdPart F x) : realEmbed F N r ≤ x := by
  obtain ⟨s, hs, hrs⟩ := exists_lt_of_lt_csSup (nonempty_le_set_of_isFiniteVal hx) hr
  exact (realEmbed_le_of_le hrs.le).trans hs

lemma lt_realEmbed_of_stdPart_lt {x : N} (hx : isFiniteVal x) {r : ℝ}
    (hr : stdPart F x < r) : x < realEmbed F N r := by
  by_contra hnot
  have hle : realEmbed F N r ≤ x := le_of_not_gt hnot
  have hsup : r ≤ stdPart F x := le_csSup (bddAbove_le_set_of_isFiniteVal hx) hle
  linarith

lemma stdPart_realEmbed (r : ℝ) : stdPart F (realEmbed F N r) = r := by
  have hfin := isFiniteVal_realEmbed (F := F) (N := N) r
  apply le_antisymm
  · exact csSup_le (nonempty_le_set_of_isFiniteVal hfin) fun s hs ↦ realEmbed_le_iff.mp hs
  · exact le_csSup (bddAbove_le_set_of_isFiniteVal hfin) le_rfl

lemma stdPart_mono {x y : N} (hx : isFiniteVal x) (hy : isFiniteVal y) (hxy : x ≤ y) :
    stdPart F x ≤ stdPart F y :=
  csSup_le_csSup (bddAbove_le_set_of_isFiniteVal hy) (nonempty_le_set_of_isFiniteVal hx)
    fun _ hr ↦ hr.trans hxy

lemma stdPart_pos_of_isPosUnitVal {x : N} (hx : isPosUnitVal x) : 0 < stdPart F x := by
  have hfin := hx.isFiniteVal
  rcases hx with ⟨n, hn, hlo, _⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmem : (n : ℝ)⁻¹ ∈ {r : ℝ | realEmbed F N r ≤ x} := by
    simpa only [mem_ofPred_eq, map_inv₀, map_natCast] using hlo
  exact lt_of_lt_of_le (inv_pos.mpr hn_pos)
    (le_csSup (bddAbove_le_set_of_isFiniteVal hfin) hmem)

lemma isPosUnitVal_of_stdPart_pos {x : N} (hx : isFiniteVal x) (hpos : 0 < stdPart F x) :
    isPosUnitVal x := by
  have h1 := realEmbed_le_of_lt_stdPart (F := F) hx (half_lt_self hpos)
  have h2 := (lt_realEmbed_of_stdPart_lt (F := F) hx (lt_add_one (stdPart F x))).le
  exact isPosUnitVal_of_le_of_le (isPosUnitVal_realEmbed (F := F) (half_pos hpos))
    (isPosUnitVal_realEmbed (F := F) (by linarith)) h1 h2

lemma stdPart_mul {x y : N} (hx : isFiniteVal x) (hy : isFiniteVal y)
    (hxpos : 0 ≤ x) (hypos : 0 ≤ y) :
    stdPart F (x * y) = stdPart F x * stdPart F y := by
  have hxy : isFiniteVal (x * y) := hx.mul hy
  have hstx : 0 ≤ stdPart F x := by
    have h0 := stdPart_mono (F := F) (isFiniteVal_realEmbed (F := F) 0) hx
      (by simpa only [map_zero] using hxpos)
    simpa only [stdPart_realEmbed] using h0
  have hsty : 0 ≤ stdPart F y := by
    have h0 := stdPart_mono (F := F) (isFiniteVal_realEmbed (F := F) 0) hy
      (by simpa only [map_zero] using hypos)
    simpa only [stdPart_realEmbed] using h0
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ_bound⟩ : ∃ δ : ℝ, 0 < δ ∧
        (stdPart F x + δ) * (stdPart F y + δ) ≤ stdPart F x * stdPart F y + ε := by
      let M : ℝ := stdPart F x + stdPart F y + 1
      have hM : 0 < M := by positivity
      refine ⟨min 1 (ε / M), lt_min one_pos (div_pos hε hM), ?_⟩
      set δ := min 1 (ε / M)
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδ2 : δ ≤ ε / M := min_le_right _ _
      have hδpos : 0 < δ := lt_min one_pos (div_pos hε hM)
      nlinarith [mul_le_mul_of_nonneg_left hδ2 hM.le,
        mul_div_cancel₀ ε hM.ne']
    have hxb : x < realEmbed F N (stdPart F x + δ) :=
      lt_realEmbed_of_stdPart_lt hx (lt_add_of_pos_right _ hδ)
    have hyb : y < realEmbed F N (stdPart F y + δ) :=
      lt_realEmbed_of_stdPart_lt hy (lt_add_of_pos_right _ hδ)
    have hprod : x * y ≤ realEmbed F N ((stdPart F x + δ) * (stdPart F y + δ)) := by
      rw [map_mul]
      exact mul_le_mul hxb.le hyb.le hypos
        (le_trans hxpos hxb.le)
    have hst := stdPart_mono (F := F) hxy (isFiniteVal_realEmbed (F := F) _) hprod
    rw [stdPart_realEmbed] at hst
    exact hst.trans hδ_bound
  · by_cases hzero : stdPart F x = 0 ∨ stdPart F y = 0
    · rcases hzero with h0 | h0 <;> simp only [h0, zero_mul, mul_zero]
      · have h0' := stdPart_mono (F := F) (isFiniteVal_realEmbed (F := F) 0) hxy
          (by simpa only [map_zero] using mul_nonneg hxpos hypos)
        simpa only [stdPart_realEmbed] using h0'
      · have h0' := stdPart_mono (F := F) (isFiniteVal_realEmbed (F := F) 0) hxy
          (by simpa only [map_zero] using mul_nonneg hxpos hypos)
        simpa only [stdPart_realEmbed] using h0'
    · push Not at hzero
      have hx0 : 0 < stdPart F x := lt_of_le_of_ne hstx (Ne.symm hzero.1)
      have hy0 : 0 < stdPart F y := lt_of_le_of_ne hsty (Ne.symm hzero.2)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let M : ℝ := stdPart F x + stdPart F y
      have hM : 0 < M := by linarith
      let δ : ℝ := min (min (stdPart F x / 2) (stdPart F y / 2)) (ε / M)
      have hδ : 0 < δ := lt_min (lt_min (half_pos hx0) (half_pos hy0)) (div_pos hε hM)
      have hδx : δ < stdPart F x :=
        lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hx0)
      have hδy : δ < stdPart F y :=
        lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hy0)
      have hδM : δ * M ≤ ε := by
        have h : δ * M ≤ (ε / M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
        rwa [div_mul_cancel₀ ε hM.ne'] at h
      have hxl : realEmbed F N (stdPart F x - δ) ≤ x :=
        realEmbed_le_of_lt_stdPart hx (sub_lt_self _ hδ)
      have hyl : realEmbed F N (stdPart F y - δ) ≤ y :=
        realEmbed_le_of_lt_stdPart hy (sub_lt_self _ hδ)
      have hprod : realEmbed F N ((stdPart F x - δ) * (stdPart F y - δ)) ≤ x * y := by
        rw [map_mul]
        exact mul_le_mul hxl hyl
          (by rw [← map_zero (realEmbed F N), realEmbed_le_iff]; linarith) hxpos
      have hst := stdPart_mono (F := F) (isFiniteVal_realEmbed (F := F) _) hxy hprod
      rw [stdPart_realEmbed] at hst
      nlinarith

lemma stdPart_div {x y : N} (hx : isPosUnitVal x) (hy : isPosUnitVal y) :
    stdPart F (x / y) = stdPart F x / stdPart F y := by
  have hxy : isPosUnitVal (x / y) := hx.div hy
  have hprod := stdPart_mul (F := F) hxy.isFiniteVal hy.isFiniteVal hxy.pos.le hy.pos.le
  rw [div_mul_cancel₀ x hy.pos.ne'] at hprod
  have hsty : stdPart F y ≠ 0 := (stdPart_pos_of_isPosUnitVal hy).ne'
  exact eq_div_of_mul_eq hsty hprod.symm

/-! ### 4. O-Minimality, `dcl` Elementary Substructures, and Frontier Cut Lemmas -/

/-- If `S ⊆ M` is a finite union of points and open intervals/rays in a dense linear order with
`b ∈ S`, `c ∉ S`, and `b < c`, then `frontier S` meets `[b, c]`. -/
theorem exists_mem_frontier_Icc_of_isFiniteUnionOfPointsAndIntervals {M : Type*}
    [LinearOrder M] [DenselyOrdered M] [TopologicalSpace M] [OrderTopology M]
    {S : Set M} (hS : S.IsFiniteUnionOfPointsAndIntervals) {b c : M}
    (hb : b ∈ S) (hc : c ∉ S) (hbc : b < c) :
    ∃ x₀ ∈ frontier S, b ≤ x₀ ∧ x₀ ≤ c := by
  classical
  rcases isFiniteUnionOfPointsAndIntervals_iff.mp hS with ⟨P, ℐ, hP, hℐ, hI, rfl⟩
  have hEnd : ∀ I ∈ ℐ, ∃ F : Finset M, ∀ u v : M, u < v →
      (∀ e ∈ F, ¬ (u < e ∧ e < v)) →
      (Set.Ioo u v ⊆ I ∨ Disjoint (Set.Ioo u v) I) := fun I hImem ↦ by
    rcases isOpenIntervalOrRay_iff.mp (hI I hImem) with
      rfl | rfl | ⟨d, rfl⟩ | ⟨a, rfl⟩ | ⟨a, d, rfl⟩
    · exact ⟨∅, fun _ _ _ _ ↦ Or.inr (Set.disjoint_empty _)⟩
    · exact ⟨∅, fun _ _ _ _ ↦ Or.inl (subset_univ _)⟩
    · refine ⟨{d}, fun u v _ hno ↦ ?_⟩
      by_cases hvd : v ≤ d
      · exact Or.inl fun z hz ↦ lt_of_lt_of_le hz.2 hvd
      · push Not at hvd
        have hud : d ≤ u := by
          by_contra hlt
          exact hno d (Finset.mem_singleton_self d) ⟨lt_of_not_ge hlt, hvd⟩
        exact Or.inr (Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hud (hz1.1.trans hz2))
    · refine ⟨{a}, fun u v _ hno ↦ ?_⟩
      by_cases hau : a ≤ u
      · exact Or.inl fun z hz ↦ lt_of_le_of_lt hau hz.1
      · push Not at hau
        have hva : v ≤ a := by
          by_contra hlt
          exact hno a (Finset.mem_singleton_self a) ⟨hau, lt_of_not_ge hlt⟩
        exact Or.inr (Set.disjoint_left.mpr fun z hz1 hz2 ↦ not_lt_of_ge hva (hz2.trans hz1.2))
    · refine ⟨{a, d}, fun u v _ hno ↦ ?_⟩
      by_cases h1 : a ≤ u ∧ v ≤ d
      · exact Or.inl fun z hz ↦ ⟨lt_of_le_of_lt h1.1 hz.1, lt_of_lt_of_le hz.2 h1.2⟩
      · refine Or.inr (Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_)
        have hau : a ≤ u := by
          by_contra hlt
          exact hno a (by simp) ⟨lt_of_not_ge hlt, hz2.1.trans hz1.2⟩
        have hvd : v ≤ d := by
          by_contra hlt
          exact hno d (by simp) ⟨hz1.1.trans hz2.2, lt_of_not_ge hlt⟩
        exact h1 ⟨hau, hvd⟩
  choose endFin hend using hEnd
  let E_raw : Finset M :=
    {b, c} ∪ hP.toFinset ∪
      hℐ.toFinset.attach.biUnion fun I ↦ endFin I.val (hℐ.mem_toFinset.mp I.property)
  let E : Finset M := E_raw.filter fun x ↦ b ≤ x ∧ x ≤ c
  have hbE : b ∈ E := by simp [E, E_raw, hbc.le]
  have hcE : c ∈ E := by simp [E, E_raw, hbc.le]
  let E_out : Finset M := E.filter fun x ↦ x ∉ P ∪ ⋃₀ ℐ
  have hc_out : c ∈ E_out := Finset.mem_filter.mpr ⟨hcE, hc⟩
  let m : M := E_out.min' ⟨c, hc_out⟩
  have hm_out : m ∈ E_out := Finset.min'_mem E_out ⟨c, hc_out⟩
  have hmE : m ∈ E := (Finset.mem_filter.mp hm_out).1
  have hm_not : m ∉ P ∪ ⋃₀ ℐ := (Finset.mem_filter.mp hm_out).2
  have hbm : b < m := lt_of_le_of_ne (Finset.mem_filter.mp hmE).2.1
    fun heq ↦ hm_not (heq ▸ hb)
  have hmc : m ≤ c := (Finset.mem_filter.mp hmE).2.2
  let E_lt : Finset M := E.filter fun x ↦ x < m
  have hb_lt : b ∈ E_lt := Finset.mem_filter.mpr ⟨hbE, hbm⟩
  let l : M := E_lt.max' ⟨b, hb_lt⟩
  have hl_lt : l ∈ E_lt := Finset.max'_mem E_lt ⟨b, hb_lt⟩
  have hlE : l ∈ E := (Finset.mem_filter.mp hl_lt).1
  have hlm : l < m := (Finset.mem_filter.mp hl_lt).2
  have hbl : b ≤ l := (Finset.mem_filter.mp hlE).2.1
  have hl_in : l ∈ P ∪ ⋃₀ ℐ := by
    by_contra hnot
    have hle := Finset.min'_le E_out l (Finset.mem_filter.mpr ⟨hlE, hnot⟩)
    exact not_lt_of_ge hle hlm
  have hno_E : ∀ e ∈ E_raw, ¬ (l < e ∧ e < m) := fun e he ⟨hle, hem⟩ ↦ by
    have heE : e ∈ E := Finset.mem_filter.mpr ⟨he, hbl.trans hle.le, hem.le.trans hmc⟩
    have hle' := Finset.le_max' E_lt e (Finset.mem_filter.mpr ⟨heE, hem⟩)
    exact not_lt_of_ge hle' hle
  obtain ⟨p, hlp, hpm⟩ := exists_between hlm
  have hcl_Ioo : ∀ {T : Set M} {x : M},
      (Set.Ioo l m ⊆ T) → (x = l ∨ x = m) → x ∈ closure T := by
    intro T x hsub hx
    rw [_root_.mem_closure_iff]
    intro U hU hxU
    rcases hx with rfl | rfl
    · obtain ⟨u, hlu, hIco⟩ := exists_Ico_subset_of_mem_nhds (hU.mem_nhds hxU) ⟨m, hlm⟩
      obtain ⟨q, hlq, hqu⟩ := exists_between (lt_min hlu hlm)
      exact ⟨q, hIco ⟨hlq.le, lt_of_lt_of_le hqu (min_le_left _ _)⟩,
        hsub ⟨hlq, lt_of_lt_of_le hqu (min_le_right _ _)⟩⟩
    · obtain ⟨u, hum, hIoc⟩ := exists_Ioc_subset_of_mem_nhds (hU.mem_nhds hxU) ⟨l, hlm⟩
      obtain ⟨q, huq, hqm⟩ := exists_between (max_lt hum hlm)
      exact ⟨q, hIoc ⟨lt_of_le_of_lt (le_max_left _ _) huq, hqm.le⟩,
        hsub ⟨lt_of_le_of_lt (le_max_right _ _) huq, hqm⟩⟩
  by_cases hp : p ∈ P ∪ ⋃₀ ℐ
  · have hp_notP : p ∉ P := fun hpP ↦
      hno_E p (Finset.mem_union_left _ (Finset.mem_union_right _ (hP.mem_toFinset.mpr hpP)))
        ⟨hlp, hpm⟩
    obtain ⟨I, hImem, hpI⟩ := hp.resolve_left hp_notP
    have hIoo_sub : Set.Ioo l m ⊆ I := (hend I hImem l m hlm fun e he ↦
      hno_E e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨⟨I, hℐ.mem_toFinset.mpr hImem⟩, Finset.mem_attach _ _, he⟩))).resolve_right
      fun hdisj ↦ Set.disjoint_left.mp hdisj ⟨hlp, hpm⟩ hpI
    refine ⟨m, ⟨hcl_Ioo (hIoo_sub.trans ((subset_sUnion_of_mem hImem).trans subset_union_right))
      (Or.inr rfl), fun hmInt ↦ hm_not (interior_subset hmInt)⟩, hbm.le, hmc⟩
  · have hIoo_out : Set.Ioo l m ⊆ (P ∪ ⋃₀ ℐ)ᶜ := fun q hq hqS ↦ by
      have hq_notP : q ∉ P := fun hqP ↦
        hno_E q (Finset.mem_union_left _ (Finset.mem_union_right _ (hP.mem_toFinset.mpr hqP))) hq
      obtain ⟨I, hImem, hqI⟩ := hqS.resolve_left hq_notP
      have hIoo_sub : Set.Ioo l m ⊆ I := (hend I hImem l m hlm fun e he ↦
        hno_E e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨⟨I, hℐ.mem_toFinset.mpr hImem⟩, Finset.mem_attach _ _, he⟩))).resolve_right
        fun hdisj ↦ Set.disjoint_left.mp hdisj hq hqI
      exact hp (Or.inr ⟨I, hImem, hIoo_sub ⟨hlp, hpm⟩⟩)
    refine ⟨l, ⟨subset_closure hl_in, ?_⟩, hbl, hlm.le.trans hmc⟩
    intro hlInt
    have hcl_compl : l ∈ closure (P ∪ ⋃₀ ℐ)ᶜ := hcl_Ioo hIoo_out (Or.inl rfl)
    rw [closure_compl] at hcl_compl
    exact hcl_compl hlInt

/-- Every model `N ⊨ realExpansionTheory F` of a strongly o-minimal expansion is o-minimal. -/
theorem isOMinimal_of_models_realExpansionTheory
    (hStrong : (realExpansion F).IsStronglyOMinimal ℝ) :
    (realExpansion F).IsOMinimal N := by
  have _ : (realExpansion F).OrderedStructure N := orderedStructure_of_compatibleRealExpansion
  have _ : N ⊨ (realExpansion F).completeTheory ℝ := by
    rwa [← realExpansionTheory_def]
  have hEE : ℝ ≅[realExpansion F] N :=
    elementarilyEquivalent_iff.mpr fun σ ↦
      ((realExpansion F).realize_iff_of_model_completeTheory ℝ N σ).symm
  exact hStrong.isOMinimal_of_elementarilyEquivalent hEE

/-- In an o-minimal model `N ⊨ realExpansionTheory F`, `(realExpansion F).dcl N S` meets every
nonempty `dcl N S`-definable unary set. -/
theorem meetsDefinable_dcl_of_isOMinimal [(realExpansion F).IsOMinimal N] (S : Set N) :
    (realExpansion F).MeetsDefinable ((realExpansion F).dcl N S) := by
  have _ : DenselyOrdered N := denselyOrdered_of_orderedField
  have _ : (realExpansion F).OrderedStructure N := orderedStructure_of_compatibleRealExpansion
  intro D hD_ne hD_def
  have hadd : (∅ : Set N).DefinableFun (realExpansion F) (fun v : Fin 2 → N ↦ v 0 + v 1) := by
    have hsym := Set.DefinableFun.fun_symbol (L := realExpansion F) (M := N)
      (RealExpansionFunc.addSym (F := F))
    convert hsym using 1
    funext v
    exact (CompatibleRealExpansion.funMap_add v).symm
  have hdiv2 : ∀ z : N, ∃ w : N, w + w = z := fun z ↦ ⟨z / 2, add_halves z⟩
  have he_ex : ∃ e ∈ (realExpansion F).dcl N ((realExpansion F).dcl N S), (0 : N) < e :=
    ⟨1, by simpa only [map_one] using realEmbed_mem_dcl (F := F) (N := N) _ 1, one_pos⟩
  let R : Set (Empty ⊕ Fin 1 → N) := {v | v (Sum.inr 0) ∈ D}
  have hR_def : ((realExpansion F).dcl N S).Definable (realExpansion F) R := by
    have hmap : ((realExpansion F).dcl N S).DefinableMap (realExpansion F)
        (fun v : Empty ⊕ Fin 1 → N ↦ ![v (Sum.inr 0)]) := fun i ↦ by
      fin_cases i
      exact Set.DefinableFun.proj (realExpansion F)
    exact hD_def.preimage_map hmap
  obtain ⟨s, hs_def, hs_mem⟩ :=
    exists_definableFun_skolem hadd hdiv2 he_ex hR_def
  obtain ⟨y₀, hy₀⟩ := hD_ne
  let c : N := s Empty.elim
  have hcD : c ∈ D := hs_mem Empty.elim ⟨y₀, hy₀⟩
  have hc_dcl : c ∈ (realExpansion F).dcl N ((realExpansion F).dcl N S) := by
    rw [mem_dcl_iff, Set.Definable₁]
    have hconst : ((realExpansion F).dcl N S).DefinableFun (realExpansion F)
        (fun _ : Fin 1 → N ↦ c) := by
      have hmap0 : ((realExpansion F).dcl N S).DefinableMap (realExpansion F)
          (fun _ : Fin 1 → N ↦ (Empty.elim : Empty → N)) := fun p ↦ Empty.elim p
      exact hs_def.comp hmap0
    convert (Set.DefinableFun.proj (realExpansion F) (i := (0 : Fin 1))).ofPred_eq hconst using 1
    ext v; simp [c]
  rw [ClosureOperator.idempotent] at hc_dcl
  exact ⟨c, hcD, hc_dcl⟩

/-- In an o-minimal model `N ⊨ realExpansionTheory F`, `(realExpansion F).dcl N S` is the carrier
of an elementary substructure of `N`. -/
noncomputable def dclElementarySubstructure [(realExpansion F).IsOMinimal N]
    (S : Set N) : (realExpansion F).ElementarySubstructure N :=
  (meetsDefinable_dcl_of_isOMinimal (F := F) (N := N) S).toElementarySubstructure

@[simp] lemma coe_dclElementarySubstructure [(realExpansion F).IsOMinimal N] (S : Set N) :
    (dclElementarySubstructure (F := F) (N := N) S : Set N) = (realExpansion F).dcl N S := by
  change (Substructure.closure (realExpansion F) ((realExpansion F).dcl N S) : Set N) = _
  exact (meetsDefinable_dcl_of_isOMinimal (F := F) (N := N) S).closure_eq_self

lemma realEmbed_mem_elementarySubstructure (B : (realExpansion F).ElementarySubstructure N)
    (r : ℝ) : realEmbed F N r ∈ (B : Set N) := by
  rw [← B.dcl_eq]
  exact realEmbed_mem_dcl (B : Set N) r

end RealExpansionModel

end Real
