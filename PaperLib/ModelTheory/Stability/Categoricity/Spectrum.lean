module

public import PaperLib.ModelTheory.Stability.Categoricity.Defs

/-!
# Fixed-Carrier Model Classes and the Isomorphism Spectrum

This module formalizes fixed-carrier nonempty model classes and the cardinal isomorphism spectrum
$I(T, \kappa)$ (`PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum`) of a first-order
theory $T$ over an arbitrary language $\mathcal{L}$, together with invariance under carrier
bijections, cardinal universe lifts, and language equivalences, monotonicity under model-class
inclusion and theory extension, exact characterizations of $\kappa$-categoricity and total
categoricity via $I(T, \kappa) \le 1$ and $I(T, \kappa) = 1$, and exact spectral evaluations
over the empty language and the single-flag relational language.

## Main declarations

- `PaperLib.FirstOrder.Language.Theory.CarrierModel`,
  `PaperLib.FirstOrder.Language.Theory.carrierModelIsoSetoid`,
  `PaperLib.FirstOrder.Language.Theory.CarrierModelClasses`,
  `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum`: fixed-carrier nonempty models of $T$
  on a carrier $V$, their first-order isomorphism setoid and quotient, and the cardinal
  isomorphism spectrum $I(T, \kappa)$.
- `PaperLib.FirstOrder.Language.Theory.carrierModelEquivOfEquiv`,
  `PaperLib.FirstOrder.Language.Theory.carrierModelClassesEquivOfEquiv`,
  `PaperLib.FirstOrder.Language.Theory.card_carrierModelClasses_eq_isomorphismSpectrum`,
  `PaperLib.FirstOrder.Language.Theory.lift_card_carrierModelClasses_eq_lift_isomorphismSpectrum`,
  `PaperLib.FirstOrder.Language.Theory.lift_isomorphismSpectrum`: transport of fixed-carrier
  models and isomorphism classes along carrier bijections, evaluation on arbitrary carriers of
  cardinality $\kappa$, and invariance under cardinal universe lifts.
- `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_zero`,
  `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_eq_zero_iff`,
  `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_ne_zero_iff`,
  `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_pos_iff`: zero-cardinal boundary
  $I(T, 0) = 0$ and emptiness/positivity characterizations of $I(T, \kappa)$.
- `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_le_of_model_imp`,
  `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_congr`,
  `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_le_of_models_sentence`,
  `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_eq_of_models_sentence`,
  `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_anti`: monotonicity and invariance of
  $I(T, \kappa)$ under model inclusion, semantic entailment, and theory extension.
- `PaperLib.FirstOrder.Language.LEquiv.carrierModelEquiv`,
  `PaperLib.FirstOrder.Language.LEquiv.carrierModelClassesEquiv`,
  `PaperLib.FirstOrder.Language.LEquiv.lift_isomorphismSpectrum_onTheory`,
  `PaperLib.FirstOrder.Language.LEquiv.isomorphismSpectrum_onTheory`: reduct bijections on
  fixed-carrier models and isomorphism classes, and invariance of $I(T, \kappa)$ along language
  equivalences.
- `PaperLib.Cardinal.categorical_iff_subsingleton_carrierModelClasses`,
  `PaperLib.Cardinal.categorical_iff_isomorphismSpectrum_le_one`,
  `PaperLib.FirstOrder.Language.Theory.isTotallyCategorical_iff_isomorphismSpectrum_le_one`,
  `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_eq_one_iff`,
  `PaperLib.Cardinal.categorical_iff_isomorphismSpectrum_eq_one_of_infinite_model`: spectral
  characterizations of $\kappa$-categoricity ($I(T, \kappa) \le 1$, and $I(T, \kappa) = 1$ under
  Löwenheim–Skolem existence) and total categoricity.
- `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_empty_language_of_ne_zero`,
  `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_empty_infiniteTheory_of_aleph0_le`,
  `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_empty_infiniteTheory_of_lt_aleph0`,
  `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_singleton_propFlagSentence_of_ne_zero`,
  `PaperLib.FirstOrder.Language.Theory.propFlagEmptyCarrierModelClassesEquivBool`,
  `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_empty_propFlagLanguage_of_ne_zero`,
  `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_empty_propFlagLanguage_two`,
  `PaperLib.FirstOrder.Language.Theory.isomorphismSpectrum_empty_propFlagLanguage_aleph0`: exact
  spectral evaluations over `Language.empty` and `propFlagLanguage`.

## References

- M. Morley, *Categoricity in power*, Trans. Amer. Math. Soc. **114** (1965), 514–538,
  `doi:10.1090/s0002-9947-1965-0175782-0`.
- W. Hodges, *Model Theory*, Cambridge University Press, 1993, `doi:10.1017/cbo9780511551574`,
  ISBN `978-0-521-30442-9`.
- D. Marker, *Model Theory: An Introduction*, Graduate Texts in Mathematics, Springer-Verlag,
  New York, 2002, `doi:10.1007/b98860`.
-/

public section

open Cardinal FirstOrder FirstOrder.Language

namespace PaperLib

section CarrierModelAndSpectrum

universe u v w w' w₁ w₂

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}}

/-- Fixed-carrier nonempty model set $\mathrm{Mod}_T(V)$ of an $\mathcal{L}$-theory $T$ on a
carrier type $V$: the subtype of first-order $\mathcal{L}$-structures $\mathcal{S}$ on $V$ such
that $V$ is nonempty and $(V, \mathcal{S}) \models T$. -/
@[expose]
def CarrierModel (T : L.Theory) (V : Type w) : Type (max (max u v) w) :=
  { S : L.Structure V // Nonempty V ∧ @_root_.FirstOrder.Language.Theory.Model L V S T }

/-- Explicit subtype characterization of `CarrierModel`. -/
theorem carrierModel_def (T : L.Theory) (V : Type w) :
    CarrierModel T V =
      { S : L.Structure V // Nonempty V ∧ @_root_.FirstOrder.Language.Theory.Model L V S T } :=
  rfl

namespace CarrierModel

variable {T : L.Theory} {V : Type w}

/-- Underlying $\mathcal{L}$-structure on $V$ of a fixed-carrier model `S : CarrierModel T V`. -/
@[expose, instance_reducible]
def «structure» (S : CarrierModel T V) : L.Structure V := S.val

/-- Definitional equality between `S.structure` and the underlying subtype value `S.1`. -/
@[simp, grind =]
theorem structure_eq_val (S : CarrierModel T V) : S.«structure» = S.val := rfl

/-- Extensionality for `CarrierModel`: two fixed-carrier models on $V$ are equal if and only if
their underlying $\mathcal{L}$-structures on $V$ coincide. -/
@[ext]
theorem ext {S₁ S₂ : CarrierModel T V} (h : S₁.val = S₂.val) : S₁ = S₂ :=
  Subtype.ext h

/-- Nonemptiness of the carrier $V$ witnessed by a fixed-carrier model `S : CarrierModel T V`. -/
theorem nonempty (S : CarrierModel T V) : Nonempty V := S.property.1

/-- Satisfaction $(V, \mathcal{S}) \models T$ witnessed by `S : CarrierModel T V`. -/
theorem is_model (S : CarrierModel T V) :
    @_root_.FirstOrder.Language.Theory.Model L V S.val T :=
  S.property.2

/-- Bundled `Theory.ModelType` associated to a fixed-carrier model `S : CarrierModel T V`. -/
@[expose]
def toModelType (S : CarrierModel T V) :
    _root_.FirstOrder.Language.Theory.ModelType.{u, v, w} T where
  Carrier := V
  struc := S.val
  is_model := S.is_model
  nonempty' := S.nonempty

/-- The underlying carrier type of `S.toModelType` is `V`. -/
@[simp, grind =]
theorem coe_toModelType (S : CarrierModel T V) : (S.toModelType : Type w) = V := rfl

/-- The underlying structure of `S.toModelType` agrees with `S.1`. -/
@[simp, grind =]
theorem struc_toModelType (S : CarrierModel T V) : S.toModelType.struc = S.val := rfl

/-- The cardinality of `S.toModelType` equals `#V`. -/
@[simp]
theorem card_toModelType (S : CarrierModel T V) : #(S.toModelType) = #V := rfl

end CarrierModel

/-- Fixed-carrier isomorphism setoid $\sim_{T, V}$ on `CarrierModel T V`, relating two nonempty
models of $T$ on $V$ if and only if their underlying $\mathcal{L}$-structures are
$\mathcal{L}$-isomorphic. -/
@[expose]
def carrierModelIsoSetoid (T : L.Theory) (V : Type w) : Setoid (CarrierModel T V) where
  r S₁ S₂ := Nonempty (@Language.Equiv L V V S₁.val S₂.val)
  iseqv :=
    { refl := fun S ↦ ⟨@Language.Equiv.refl L V S.val⟩
      symm := fun {S₁ S₂} ⟨f⟩ ↦ ⟨@Language.Equiv.symm L V V S₁.val S₂.val f⟩
      trans := fun {S₁ S₂ S₃} ⟨f⟩ ⟨g⟩ ↦ ⟨@Language.Equiv.comp L V V S₁.val S₂.val V S₃.val g f⟩ }

/-- Explicit relation of `carrierModelIsoSetoid`. -/
@[simp, grind =]
theorem carrierModelIsoSetoid_rel_iff {T : L.Theory} {V : Type w}
    {S₁ S₂ : CarrierModel T V} :
    @HasEquiv.Equiv (CarrierModel T V)
        (@instHasEquivOfSetoid _ (carrierModelIsoSetoid T V)) S₁ S₂ ↔
      Nonempty (@Language.Equiv L V V S₁.val S₂.val) := Iff.rfl

/-- Pointwise characterization of `(carrierModelIsoSetoid T V).r`. -/
theorem carrierModelIsoSetoid_apply {T : L.Theory} {V : Type w}
    {S₁ S₂ : CarrierModel T V} :
    (carrierModelIsoSetoid T V).r S₁ S₂ ↔ Nonempty (@Language.Equiv L V V S₁.val S₂.val) := Iff.rfl

/-- Quotient $\mathrm{Mod}_T(V) / {\sim_{T, V}}$ of fixed-carrier nonempty models of $T$ on $V$
modulo first-order $\mathcal{L}$-isomorphism. -/
@[expose]
def CarrierModelClasses (T : L.Theory) (V : Type w) : Type (max (max u v) w) :=
  Quotient (carrierModelIsoSetoid T V)

/-- Explicit quotient characterization of `CarrierModelClasses`. -/
theorem carrierModelClasses_def (T : L.Theory) (V : Type w) :
    CarrierModelClasses T V = Quotient (carrierModelIsoSetoid T V) := rfl

/-- Construct the isomorphism class in `CarrierModelClasses T V` of `S : CarrierModel T V`. -/
@[expose]
def CarrierModelClasses.mk {T : L.Theory} {V : Type w} (S : CarrierModel T V) :
    CarrierModelClasses T V :=
  Quotient.mk (carrierModelIsoSetoid T V) S

/-- Equality of classes in `CarrierModelClasses T V` holds if and only if the underlying
$\mathcal{L}$-structures on $V$ are isomorphic. -/
@[simp, grind =]
theorem CarrierModelClasses.mk_eq_mk_iff {T : L.Theory} {V : Type w}
    {S₁ S₂ : CarrierModel T V} :
    CarrierModelClasses.mk S₁ = CarrierModelClasses.mk S₂ ↔
      Nonempty (@Language.Equiv L V V S₁.val S₂.val) :=
  Quotient.eq (r := carrierModelIsoSetoid T V)

/-- The cardinal isomorphism spectrum $I(T, \kappa)$ of a first-order $\mathcal{L}$-theory $T$ at
power $\kappa$, defined as the cardinality of the quotient of fixed-carrier nonempty models of $T$
on the canonical representative carrier `κ.out`. -/
@[expose]
noncomputable def isomorphismSpectrum (T : L.Theory) (κ : _root_.Cardinal.{w}) :
    _root_.Cardinal.{max (max u v) w} :=
  #(CarrierModelClasses T κ.out)

/-- Explicit definition of `isomorphismSpectrum` as `#(CarrierModelClasses T κ.out)`. -/
theorem isomorphismSpectrum_def (T : L.Theory) (κ : _root_.Cardinal.{w}) :
    isomorphismSpectrum T κ = #(CarrierModelClasses T κ.out) := rfl


private lemma inducedStructure_refl {V : Type w} (S : L.Structure V) :
    @_root_.Equiv.inducedStructure L V V S (_root_.Equiv.refl V) = S := by
  let _ : L.Structure V := S
  ext <;> rfl

private lemma inducedStructure_trans {V : Type w} {W : Type w₁} {U : Type w₂}
    (S : L.Structure V) (g₁ : V ≃ W) (g₂ : W ≃ U) :
    @_root_.Equiv.inducedStructure L W U
        (@_root_.Equiv.inducedStructure L V W S g₁) g₂ =
      @_root_.Equiv.inducedStructure L V U S (g₁.trans g₂) := by
  let _ : L.Structure V := S
  let _ : L.Structure W := @_root_.Equiv.inducedStructure L V W S g₁
  ext <;> rfl

/-- Bijection $\mathrm{Mod}_T(V) \xrightarrow{\sim} \mathrm{Mod}_T(W)$ transporting fixed-carrier
nonempty models of $T$ forward and backward along a carrier bijection $g : V \simeq W$. -/
@[expose]
def carrierModelEquivOfEquiv (T : L.Theory) {V : Type w} {W : Type w₁} (g : V ≃ W) :
    CarrierModel T V ≃ CarrierModel T W where
  toFun S :=
    let _ : L.Structure V := S.val
    let _ : Nonempty V := S.nonempty
    let _ : V ⊨ T := S.is_model
    let SW : L.Structure W := g.inducedStructure
    ⟨SW, g.symm.nonempty,
      @StrongHomClass.theory_model L V W S.val SW T _ _ _ g.inducedStructureEquiv S.is_model⟩
  invFun S :=
    let _ : L.Structure W := S.val
    let _ : Nonempty W := S.nonempty
    let _ : W ⊨ T := S.is_model
    let SV : L.Structure V := g.symm.inducedStructure
    ⟨SV, g.nonempty,
      @StrongHomClass.theory_model L W V S.val SV T _ _ _ g.symm.inducedStructureEquiv S.is_model⟩
  left_inv S := by
    apply CarrierModel.ext
    dsimp only
    rw [inducedStructure_trans, _root_.Equiv.self_trans_symm, inducedStructure_refl]
  right_inv S := by
    apply CarrierModel.ext
    dsimp only
    rw [inducedStructure_trans, _root_.Equiv.symm_trans_self, inducedStructure_refl]

/-- Evaluating `carrierModelEquivOfEquiv` at `S` transports the underlying structure along `g`. -/
@[simp, grind =]
theorem carrierModelEquivOfEquiv_apply_fst (T : L.Theory) {V : Type w} {W : Type w₁} (g : V ≃ W)
    (S : CarrierModel T V) :
    (carrierModelEquivOfEquiv T g S).val = @_root_.Equiv.inducedStructure L V W S.val g := rfl

/-- Inverting `carrierModelEquivOfEquiv g` agrees with `carrierModelEquivOfEquiv g.symm`. -/
@[simp]
theorem carrierModelEquivOfEquiv_symm (T : L.Theory) {V : Type w} {W : Type w₁} (g : V ≃ W) :
    (carrierModelEquivOfEquiv T g).symm = carrierModelEquivOfEquiv T g.symm := rfl

/-- Evaluating `(carrierModelEquivOfEquiv g).symm` at `S` transports the underlying structure along
`g.symm`. -/
theorem carrierModelEquivOfEquiv_symm_apply_fst (T : L.Theory) {V : Type w} {W : Type w₁}
    (g : V ≃ W) (S : CarrierModel T W) :
    ((carrierModelEquivOfEquiv T g).symm S).val =
      @_root_.Equiv.inducedStructure L W V S.val g.symm := rfl

/-- Transporting fixed-carrier models along `Equiv.refl` is the identity equivalence. -/
@[simp]
theorem carrierModelEquivOfEquiv_refl (T : L.Theory) (V : Type w) :
    carrierModelEquivOfEquiv T (_root_.Equiv.refl V) = _root_.Equiv.refl (CarrierModel T V) := by
  ext S : 1
  apply CarrierModel.ext
  exact inducedStructure_refl S.val

/-- Transporting fixed-carrier models is functorial under composition of carrier equivalences. -/
@[simp]
theorem carrierModelEquivOfEquiv_trans (T : L.Theory) {V : Type w} {W : Type w₁} {U : Type w₂}
    (g₁ : V ≃ W) (g₂ : W ≃ U) :
    carrierModelEquivOfEquiv T (g₁.trans g₂) =
      (carrierModelEquivOfEquiv T g₁).trans (carrierModelEquivOfEquiv T g₂) := by
  ext S : 1
  apply CarrierModel.ext
  exact (inducedStructure_trans S.val g₁ g₂).symm

/-- `carrierModelEquivOfEquiv` preserves and reflects first-order isomorphism of structures. -/
theorem carrierModelIsoSetoid_carrierModelEquivOfEquiv_iff (T : L.Theory)
    {V : Type w} {W : Type w₁} (g : V ≃ W) (S₁ S₂ : CarrierModel T V) :
    (carrierModelIsoSetoid T W).r (carrierModelEquivOfEquiv T g S₁)
        (carrierModelEquivOfEquiv T g S₂) ↔
      (carrierModelIsoSetoid T V).r S₁ S₂ := by
  let SW₁ : L.Structure W := @_root_.Equiv.inducedStructure L V W S₁.val g
  let SW₂ : L.Structure W := @_root_.Equiv.inducedStructure L V W S₂.val g
  let iso₁ : @Language.Equiv L V W S₁.val SW₁ :=
    @_root_.Equiv.inducedStructureEquiv L V W S₁.val g
  let iso₂ : @Language.Equiv L V W S₂.val SW₂ :=
    @_root_.Equiv.inducedStructureEquiv L V W S₂.val g
  refine ⟨fun ⟨f⟩ ↦ ⟨?_⟩, fun ⟨f⟩ ↦ ⟨?_⟩⟩
  · exact @Language.Equiv.comp L V W S₁.val SW₂ V S₂.val
      (@Language.Equiv.symm L V W S₂.val SW₂ iso₂)
      (@Language.Equiv.comp L V W S₁.val SW₁ W SW₂ f iso₁)
  · exact @Language.Equiv.comp L W V SW₁ S₁.val W SW₂
      (@Language.Equiv.comp L V V S₁.val S₂.val W SW₂ iso₂ f)
      (@Language.Equiv.symm L V W S₁.val SW₁ iso₁)

/-- Induced bijection $(\mathrm{Mod}_T(V) / {\sim_{T, V}}) \xrightarrow{\sim}
(\mathrm{Mod}_T(W) / {\sim_{T, W}})$ on isomorphism-class quotients along a carrier bijection
$g : V \simeq W$. -/
@[expose]
def carrierModelClassesEquivOfEquiv (T : L.Theory) {V : Type w} {W : Type w₁} (g : V ≃ W) :
    CarrierModelClasses T V ≃ CarrierModelClasses T W :=
  @Quotient.congr (CarrierModel T V) (CarrierModel T W)
    (carrierModelIsoSetoid T V) (carrierModelIsoSetoid T W)
    (carrierModelEquivOfEquiv T g)
    fun S₁ S₂ ↦ (carrierModelIsoSetoid_carrierModelEquivOfEquiv_iff T g S₁ S₂).symm

/-- Explicit definition of `carrierModelClassesEquivOfEquiv` via `Quotient.congr`. -/
theorem carrierModelClassesEquivOfEquiv_def (T : L.Theory) {V : Type w} {W : Type w₁}
    (g : V ≃ W) :
    carrierModelClassesEquivOfEquiv T g =
      @Quotient.congr (CarrierModel T V) (CarrierModel T W)
        (carrierModelIsoSetoid T V) (carrierModelIsoSetoid T W)
        (carrierModelEquivOfEquiv T g)
        (fun S₁ S₂ ↦ (carrierModelIsoSetoid_carrierModelEquivOfEquiv_iff T g S₁ S₂).symm) := rfl

/-- Evaluating `carrierModelClassesEquivOfEquiv g` on a quotient class applies
`carrierModelEquivOfEquiv g` to its representative. -/
@[simp, grind =]
theorem carrierModelClassesEquivOfEquiv_mk (T : L.Theory) {V : Type w} {W : Type w₁}
    (g : V ≃ W) (S : CarrierModel T V) :
    carrierModelClassesEquivOfEquiv T g (CarrierModelClasses.mk S) =
      CarrierModelClasses.mk (carrierModelEquivOfEquiv T g S) := rfl

/-- Inverting `carrierModelClassesEquivOfEquiv g` agrees with
`carrierModelClassesEquivOfEquiv g.symm`. -/
@[simp]
theorem carrierModelClassesEquivOfEquiv_symm (T : L.Theory) {V : Type w} {W : Type w₁}
    (g : V ≃ W) :
    (carrierModelClassesEquivOfEquiv T g).symm = carrierModelClassesEquivOfEquiv T g.symm := by
  ext q
  induction q using Quotient.inductionOn with
  | h S => rfl

/-- Transporting fixed-carrier isomorphism classes along `Equiv.refl` is the identity
equivalence. -/
@[simp]
theorem carrierModelClassesEquivOfEquiv_refl (T : L.Theory) (V : Type w) :
    carrierModelClassesEquivOfEquiv T (_root_.Equiv.refl V) =
      _root_.Equiv.refl (CarrierModelClasses T V) := by
  ext q
  induction q using Quotient.inductionOn with
  | h S =>
    change CarrierModelClasses.mk (carrierModelEquivOfEquiv T (_root_.Equiv.refl V) S) =
      CarrierModelClasses.mk S
    rw [carrierModelEquivOfEquiv_refl]
    rfl

/-- Transporting fixed-carrier isomorphism classes is functorial under composition of carrier
equivalences. -/
@[simp]
theorem carrierModelClassesEquivOfEquiv_trans (T : L.Theory)
    {V : Type w} {W : Type w₁} {U : Type w₂} (g₁ : V ≃ W) (g₂ : W ≃ U) :
    carrierModelClassesEquivOfEquiv T (g₁.trans g₂) =
      (carrierModelClassesEquivOfEquiv T g₁).trans
        (carrierModelClassesEquivOfEquiv T g₂) := by
  ext q
  induction q using Quotient.inductionOn with
  | h S =>
    change CarrierModelClasses.mk (carrierModelEquivOfEquiv T (g₁.trans g₂) S) =
      CarrierModelClasses.mk (carrierModelEquivOfEquiv T g₂ (carrierModelEquivOfEquiv T g₁ S))
    rw [carrierModelEquivOfEquiv_trans]
    rfl

/-- Cross-universe carrier invariance: for any carrier $V$ (in universe $w_1$) whose lifted
cardinality equals the lifted cardinality of $\kappa$ (in universe $w$), the cardinality of
`CarrierModelClasses T V` equals `isomorphismSpectrum T κ` after lifting to a common universe. -/
theorem lift_card_carrierModelClasses_eq_lift_isomorphismSpectrum (T : L.Theory)
    {V : Type w₁} {κ : _root_.Cardinal.{w}}
    (hV : _root_.Cardinal.lift.{w} #V = _root_.Cardinal.lift.{w₁} κ) :
    _root_.Cardinal.lift.{max (max u v) w} #(CarrierModelClasses T V) =
      _root_.Cardinal.lift.{max (max u v) w₁} (isomorphismSpectrum T κ) := by
  rw [← _root_.Cardinal.mk_out κ] at hV
  obtain ⟨g⟩ := _root_.Cardinal.lift_mk_eq'.mp hV
  rw [isomorphismSpectrum_def]
  exact _root_.Cardinal.lift_mk_eq'.mpr ⟨carrierModelClassesEquivOfEquiv T g⟩

/-- Carrier-independence of the isomorphism spectrum in the same universe: for any carrier $V$ of
cardinality $|V| = \kappa$, `#(CarrierModelClasses T V) = isomorphismSpectrum T κ`. -/
theorem card_carrierModelClasses_eq_isomorphismSpectrum (T : L.Theory)
    {V : Type w} {κ : _root_.Cardinal.{w}} (hV : #V = κ) :
    #(CarrierModelClasses T V) = isomorphismSpectrum T κ := by
  rw [← _root_.Cardinal.mk_out κ] at hV
  obtain ⟨g⟩ := _root_.Cardinal.eq.mp hV
  exact _root_.Cardinal.mk_congr (carrierModelClassesEquivOfEquiv T g)

/-- Universe-lift invariance of the isomorphism spectrum: evaluating $I(T, \cdot)$ at the lifted
cardinal `Cardinal.lift.{w'} κ` agrees with lifting `isomorphismSpectrum T κ` to the corresponding
universe. -/
@[simp, grind =]
theorem lift_isomorphismSpectrum (T : L.Theory) (κ : _root_.Cardinal.{w}) :
    isomorphismSpectrum T (_root_.Cardinal.lift.{w'} κ) =
      _root_.Cardinal.lift.{max (max u v) w'} (isomorphismSpectrum T κ) := by
  have hout : _root_.Cardinal.lift.{w} #((_root_.Cardinal.lift.{w'} κ).out) =
      _root_.Cardinal.lift.{max w w'} #(κ.out) := by
    rw [_root_.Cardinal.mk_out, _root_.Cardinal.mk_out, _root_.Cardinal.lift_id'.{w, w'},
      _root_.Cardinal.lift_umax.{w, w'}]
  obtain ⟨g⟩ := _root_.Cardinal.lift_mk_eq'.mp hout
  have heq := _root_.Cardinal.lift_mk_eq'.mpr ⟨carrierModelClassesEquivOfEquiv T g⟩
  have hid : _root_.Cardinal.lift.{max (max u v) w}
      #(CarrierModelClasses T (_root_.Cardinal.lift.{w'} κ).out) =
      #(CarrierModelClasses T (_root_.Cardinal.lift.{w'} κ).out) :=
    _root_.Cardinal.lift_id'.{max (max u v) w, max (max u v) w'} _
  have hrhs : _root_.Cardinal.lift.{max (max u v) (max w w')} #(CarrierModelClasses T κ.out) =
      _root_.Cardinal.lift.{max (max u v) w'} #(CarrierModelClasses T κ.out) :=
    congrFun (_root_.Cardinal.lift_umax.{max (max u v) w, max (max u v) w'}) _
  rw [isomorphismSpectrum_def, isomorphismSpectrum_def, ← hid, ← hrhs]
  exact heq


/-- An empty carrier admits no fixed-carrier nonempty models of $T$. -/
instance instIsEmptyCarrierModelOfIsEmpty (T : L.Theory) (V : Type w) [IsEmpty V] :
    IsEmpty (CarrierModel T V) :=
  ⟨fun S ↦ (not_nonempty_iff.mpr inferInstance) S.nonempty⟩

/-- An empty carrier admits no fixed-carrier isomorphism classes of nonempty models of $T$. -/
instance instIsEmptyCarrierModelClassesOfIsEmpty (T : L.Theory) (V : Type w) [IsEmpty V] :
    IsEmpty (CarrierModelClasses T V) :=
  ⟨fun q ↦ Quotient.inductionOn q fun S ↦ isEmptyElim S⟩

/-- Zero-cardinal boundary: at $\kappa = 0$, the isomorphism spectrum vanishes ($I(T, 0) = 0$)
because models of $T$ are required to have nonempty carriers. -/
@[simp, grind =]
theorem isomorphismSpectrum_zero (T : L.Theory) :
    isomorphismSpectrum T (0 : _root_.Cardinal.{w}) = 0 := by
  have hempty : IsEmpty (0 : _root_.Cardinal.{w}).out :=
    _root_.Cardinal.mk_eq_zero_iff.mp (_root_.Cardinal.mk_out (0 : _root_.Cardinal.{w}))
  rw [isomorphismSpectrum_def, _root_.Cardinal.mk_eq_zero_iff]
  infer_instance

/-- The isomorphism spectrum $I(T, \kappa)$ vanishes if and only if $T$ admits no bundled nonempty
model of cardinality $\kappa$. -/
theorem isomorphismSpectrum_eq_zero_iff {T : L.Theory} {κ : _root_.Cardinal.{w}} :
    isomorphismSpectrum T κ = 0 ↔
      ∀ M : _root_.FirstOrder.Language.Theory.ModelType.{u, v, w} T, #M ≠ κ := by
  rw [isomorphismSpectrum_def, _root_.Cardinal.mk_eq_zero_iff, carrierModelClasses_def]
  refine ⟨fun hempty M hM ↦ ?_, fun hno ↦ ⟨fun q ↦ Quotient.inductionOn q fun S ↦ ?_⟩⟩
  · rw [← _root_.Cardinal.mk_out κ] at hM
    obtain ⟨g⟩ := _root_.Cardinal.eq.mp hM
    let S₀ : CarrierModel T M := ⟨M.struc, M.nonempty', M.is_model⟩
    exact hempty.false (CarrierModelClasses.mk (carrierModelEquivOfEquiv T g S₀))
  · exact hno S.toModelType (_root_.Cardinal.mk_out κ)

/-- Unbundled emptiness characterization: $I(T, \kappa) = 0$ if and only if no nonempty
$\mathcal{L}$-structure on a type in universe $w$ modeling $T$ has cardinality $\kappa$. -/
theorem isomorphismSpectrum_eq_zero_iff_forall_structure {T : L.Theory} {κ : _root_.Cardinal.{w}} :
    isomorphismSpectrum T κ = 0 ↔
      ∀ (M : Type w) [L.Structure M] [M ⊨ T] [Nonempty M], #M ≠ κ := by
  rw [isomorphismSpectrum_eq_zero_iff]
  exact ⟨fun h M _ _ _ ↦ h (_root_.FirstOrder.Language.Theory.ModelType.of T M), fun h M ↦ h M⟩

/-- Nonvanishing characterization: $I(T, \kappa) \ne 0$ if and only if $T$ admits a nonempty model
of cardinality $\kappa$. -/
theorem isomorphismSpectrum_ne_zero_iff {T : L.Theory} {κ : _root_.Cardinal.{w}} :
    isomorphismSpectrum T κ ≠ 0 ↔
      ∃ M : _root_.FirstOrder.Language.Theory.ModelType.{u, v, w} T, #M = κ := by
  rw [Ne, isomorphismSpectrum_eq_zero_iff]
  push Not
  rfl

/-- Positivity characterization: $0 < I(T, \kappa)$ if and only if $T$ admits a bundled nonempty
model of cardinality $\kappa$. -/
theorem isomorphismSpectrum_pos_iff {T : L.Theory} {κ : _root_.Cardinal.{w}} :
    0 < isomorphismSpectrum T κ ↔
      ∃ M : _root_.FirstOrder.Language.Theory.ModelType.{u, v, w} T, #M = κ :=
  pos_iff_ne_zero.trans isomorphismSpectrum_ne_zero_iff

/-- Unbundled positivity characterization: $0 < I(T, \kappa)$ if and only if there exists a
nonempty $\mathcal{L}$-structure in universe $w$ modeling $T$ of cardinality $\kappa$. -/
theorem isomorphismSpectrum_pos_iff_exists_structure {T : L.Theory} {κ : _root_.Cardinal.{w}} :
    0 < isomorphismSpectrum T κ ↔
      ∃ (M : Type w) (_ : L.Structure M) (_ : M ⊨ T) (_ : Nonempty M), #M = κ := by
  rw [isomorphismSpectrum_pos_iff]
  exact ⟨fun ⟨M, hM⟩ ↦ ⟨M, M.struc, M.is_model, M.nonempty', hM⟩,
    fun ⟨M, _, _, _, hM⟩ ↦ ⟨_root_.FirstOrder.Language.Theory.ModelType.of T M, hM⟩⟩


/-- Carrier-specific monotonicity: if every nonempty model of $T_1$ on `κ.out` is also a model of
$T_2$, then $I(T_1, \kappa) \le I(T_2, \kappa)$. -/
theorem isomorphismSpectrum_le_of_carrier_model_imp {T₁ T₂ : L.Theory} {κ : _root_.Cardinal.{w}}
    (himp : ∀ [L.Structure κ.out] [Nonempty κ.out], κ.out ⊨ T₁ → κ.out ⊨ T₂) :
    isomorphismSpectrum T₁ κ ≤ isomorphismSpectrum T₂ κ := by
  let ι : CarrierModel T₁ κ.out → CarrierModel T₂ κ.out :=
    fun S ↦ ⟨S.val, S.nonempty, @himp S.val S.nonempty S.is_model⟩
  let ιQ : CarrierModelClasses T₁ κ.out → CarrierModelClasses T₂ κ.out :=
    Quotient.map (sa := carrierModelIsoSetoid T₁ κ.out) (sb := carrierModelIsoSetoid T₂ κ.out)
      ι fun _ _ h ↦ h
  refine _root_.Cardinal.mk_le_of_injective (f := ιQ) ?_
  intro p q hpq
  induction p, q using Quotient.inductionOn₂ with
  | h S₁ S₂ =>
    exact Quotient.sound (Quotient.exact (s := carrierModelIsoSetoid T₂ κ.out) hpq)

/-- Monotonicity under model-class inclusion at cardinality $\kappa$: if every nonempty model of
$T_1$ of cardinality $\kappa$ in universe $w$ is also a model of $T_2$, then
$I(T_1, \kappa) \le I(T_2, \kappa)$. -/
theorem isomorphismSpectrum_le_of_model_imp {T₁ T₂ : L.Theory} {κ : _root_.Cardinal.{w}}
    (himp : ∀ (M : Type w) [L.Structure M] [Nonempty M], #M = κ → M ⊨ T₁ → M ⊨ T₂) :
    isomorphismSpectrum T₁ κ ≤ isomorphismSpectrum T₂ κ :=
  isomorphismSpectrum_le_of_carrier_model_imp fun h₁ ↦ himp κ.out (_root_.Cardinal.mk_out κ) h₁

/-- Congruence of the isomorphism spectrum: if $T_1$ and $T_2$ have the same nonempty models of
cardinality $\kappa$ in universe $w$, then $I(T_1, \kappa) = I(T_2, \kappa)$. -/
theorem isomorphismSpectrum_congr {T₁ T₂ : L.Theory} {κ : _root_.Cardinal.{w}}
    (heq : ∀ (M : Type w) [L.Structure M] [Nonempty M], #M = κ → (M ⊨ T₁ ↔ M ⊨ T₂)) :
    isomorphismSpectrum T₁ κ = isomorphismSpectrum T₂ κ :=
  le_antisymm
    (isomorphismSpectrum_le_of_model_imp fun M _ _ hM h₁ ↦ (heq M hM).mp h₁)
    (isomorphismSpectrum_le_of_model_imp fun M _ _ hM h₂ ↦ (heq M hM).mpr h₂)

/-- Semantic-consequence monotonicity: if $T_1 \models \varphi$ for every sentence
$\varphi \in T_2$, then $I(T_1, \kappa) \le I(T_2, \kappa)$. -/
theorem isomorphismSpectrum_le_of_models_sentence {T₁ T₂ : L.Theory} {κ : _root_.Cardinal.{w}}
    (himp : ∀ φ ∈ T₂, T₁ ⊨ᵇ φ) :
    isomorphismSpectrum T₁ κ ≤ isomorphismSpectrum T₂ κ :=
  isomorphismSpectrum_le_of_model_imp fun M _ _ _ _ ↦
    ⟨fun φ hφ ↦ (himp φ hφ).realize_sentence M⟩

/-- Mutual semantic entailment preserves the isomorphism spectrum at every cardinal $\kappa$. -/
theorem isomorphismSpectrum_eq_of_models_sentence {T₁ T₂ : L.Theory} {κ : _root_.Cardinal.{w}}
    (h₁₂ : ∀ φ ∈ T₁, T₂ ⊨ᵇ φ) (h₂₁ : ∀ φ ∈ T₂, T₁ ⊨ᵇ φ) :
    isomorphismSpectrum T₁ κ = isomorphismSpectrum T₂ κ :=
  le_antisymm (isomorphismSpectrum_le_of_models_sentence h₂₁)
    (isomorphismSpectrum_le_of_models_sentence h₁₂)

/-- Antitonicity under theory extension: if $T_1 \subseteq T_2$, then
$I(T_2, \kappa) \le I(T_1, \kappa)$ at every cardinal $\kappa$. -/
theorem isomorphismSpectrum_anti {T₁ T₂ : L.Theory} (hsub : T₁ ⊆ T₂)
    (κ : _root_.Cardinal.{w}) :
    isomorphismSpectrum T₂ κ ≤ isomorphismSpectrum T₁ κ :=
  isomorphismSpectrum_le_of_model_imp fun _ _ _ _ h₂ ↦
    _root_.FirstOrder.Language.Theory.Model.mono h₂ hsub

end FirstOrder.Language.Theory

end CarrierModelAndSpectrum


section LanguageEquivSpectrum

universe u v u' v' w

namespace FirstOrder.Language.LEquiv

variable {L : Language.{u, v}} {L' : Language.{u', v'}}

private lemma reduct_id {V : Type w} (S : L.Structure V) :
    @LHom.reduct L L (LHom.id L) V S = S := by
  let _ : L.Structure V := S
  ext <;> rfl

private lemma reduct_comp {L'' : Language} (g : L' →ᴸ L'') (f : L →ᴸ L')
    {V : Type w} (S : L''.Structure V) :
    @LHom.reduct L L' f V (@LHom.reduct L' L'' g V S) =
      @LHom.reduct L L'' (g.comp f) V S := by
  let _ : L''.Structure V := S
  ext <;> rfl

/-- Bijection $\mathrm{Mod}_{e_*(T)}(V) \xrightarrow{\sim} \mathrm{Mod}_T(V)$ induced by taking
reducts along a first-order language equivalence $e : \mathcal{L} \simeq \mathcal{L}'$. -/
@[expose]
def carrierModelEquiv (e : L ≃ᴸ L') (T : L.Theory) (V : Type w) :
    Theory.CarrierModel (e.toLHom.onTheory T) V ≃ Theory.CarrierModel T V where
  toFun S :=
    ⟨@LHom.reduct L L' e.toLHom V S.val,
      S.nonempty,
      (@LHom.onTheory_model L L' V (@LHom.reduct L L' e.toLHom V S.val) S.val e.toLHom
        (@LHom.isExpansionOn_reduct L L' e.toLHom V S.val) T).mp S.is_model⟩
  invFun S :=
    ⟨@LHom.reduct L' L e.invLHom V S.val,
      S.nonempty,
      by
        let S' : L'.Structure V := @LHom.reduct L' L e.invLHom V S.val
        have hred : @LHom.reduct L L' e.toLHom V S' = S.val := by
          rw [reduct_comp, e.left_inv, reduct_id]
        have hmod : @_root_.FirstOrder.Language.Theory.Model L V
            (@LHom.reduct L L' e.toLHom V S') T :=
          hred.symm ▸ S.is_model
        exact (@LHom.onTheory_model L L' V (@LHom.reduct L L' e.toLHom V S') S' e.toLHom
          (@LHom.isExpansionOn_reduct L L' e.toLHom V S') T).mpr hmod⟩
  left_inv S := by
    apply Theory.CarrierModel.ext
    dsimp only
    rw [reduct_comp, e.right_inv, reduct_id]
  right_inv S := by
    apply Theory.CarrierModel.ext
    dsimp only
    rw [reduct_comp, e.left_inv, reduct_id]

/-- Evaluating `LEquiv.carrierModelEquiv` at `S` takes the reduct along `e.toLHom`. -/
@[simp, grind =]
theorem carrierModelEquiv_apply_fst (e : L ≃ᴸ L') (T : L.Theory) (V : Type w)
    (S : Theory.CarrierModel (e.toLHom.onTheory T) V) :
    (carrierModelEquiv e T V S).val = @LHom.reduct L L' e.toLHom V S.val := rfl

/-- Evaluating `(LEquiv.carrierModelEquiv e).symm` at `S` takes the reduct along `e.invLHom`. -/
@[simp]
theorem carrierModelEquiv_symm_apply_fst (e : L ≃ᴸ L') (T : L.Theory) (V : Type w)
    (S : Theory.CarrierModel T V) :
    ((carrierModelEquiv e T V).symm S).val = @LHom.reduct L' L e.invLHom V S.val := rfl

/-- Along the identity language equivalence, `carrierModelEquiv` preserves the underlying
structure. -/
theorem carrierModelEquiv_refl_apply_fst (T : L.Theory) (V : Type w)
    (S : Theory.CarrierModel ((_root_.FirstOrder.Language.LEquiv.refl L).toLHom.onTheory T) V) :
    (carrierModelEquiv (_root_.FirstOrder.Language.LEquiv.refl L) T V S).val = S.val :=
  reduct_id S.val

/-- Along a composite language equivalence, `carrierModelEquiv` composes the corresponding
reducts. -/
theorem carrierModelEquiv_trans_apply_fst {L'' : Language} (e₁ : L ≃ᴸ L') (e₂ : L' ≃ᴸ L'')
    (T : L.Theory) (V : Type w)
    (S : Theory.CarrierModel ((e₁.trans e₂).toLHom.onTheory T) V) :
    (carrierModelEquiv (e₁.trans e₂) T V S).val =
      @LHom.reduct L L' e₁.toLHom V (@LHom.reduct L' L'' e₂.toLHom V S.val) :=
  (reduct_comp e₂.toLHom e₁.toLHom S.val).symm

/-- `carrierModelEquiv` preserves and reflects first-order isomorphism on $V$. -/
theorem carrierModelIsoSetoid_carrierModelEquiv_iff (e : L ≃ᴸ L') (T : L.Theory) (V : Type w)
    (S₁ S₂ : Theory.CarrierModel (e.toLHom.onTheory T) V) :
    (Theory.carrierModelIsoSetoid T V).r
        (carrierModelEquiv e T V S₁) (carrierModelEquiv e T V S₂) ↔
      (Theory.carrierModelIsoSetoid (e.toLHom.onTheory T) V).r S₁ S₂ := by
  refine ⟨fun ⟨f⟩ ↦ ⟨@equivOfReduct L L' e V V S₁.val S₂.val f⟩, fun ⟨f⟩ ↦ ⟨?_⟩⟩
  let _ : L.Structure V := @LHom.reduct L L' e.toLHom V S₁.val
  let hS₂ : L.Structure V := @LHom.reduct L L' e.toLHom V S₂.val
  exact @Language.Equiv.mk L V V (@LHom.reduct L L' e.toLHom V S₁.val) hS₂
    (@Language.Equiv.toEquiv L' V V S₁.val S₂.val f)
    (fun fn x ↦ @Language.Equiv.map_fun' L' V V S₁.val S₂.val f _ (e.toLHom.onFunction fn) x)
    (fun r x ↦ @Language.Equiv.map_rel' L' V V S₁.val S₂.val f _ (e.toLHom.onRelation r) x)

/-- Bijection $(\mathrm{Mod}_{e_*(T)}(V) / {\sim_{e_*(T), V}}) \xrightarrow{\sim}
(\mathrm{Mod}_T(V) / {\sim_{T, V}})$ on fixed-carrier isomorphism classes induced by a language
equivalence $e : \mathcal{L} \simeq \mathcal{L}'$. -/
@[expose]
def carrierModelClassesEquiv (e : L ≃ᴸ L') (T : L.Theory) (V : Type w) :
    Theory.CarrierModelClasses (e.toLHom.onTheory T) V ≃ Theory.CarrierModelClasses T V :=
  @Quotient.congr (Theory.CarrierModel (e.toLHom.onTheory T) V) (Theory.CarrierModel T V)
    (Theory.carrierModelIsoSetoid (e.toLHom.onTheory T) V) (Theory.carrierModelIsoSetoid T V)
    (carrierModelEquiv e T V)
    fun S₁ S₂ ↦ (carrierModelIsoSetoid_carrierModelEquiv_iff e T V S₁ S₂).symm

/-- Explicit definition of `LEquiv.carrierModelClassesEquiv` via `Quotient.congr`. -/
theorem carrierModelClassesEquiv_def (e : L ≃ᴸ L') (T : L.Theory) (V : Type w) :
    carrierModelClassesEquiv e T V =
      @Quotient.congr (Theory.CarrierModel (e.toLHom.onTheory T) V) (Theory.CarrierModel T V)
        (Theory.carrierModelIsoSetoid (e.toLHom.onTheory T) V) (Theory.carrierModelIsoSetoid T V)
        (carrierModelEquiv e T V)
        (fun S₁ S₂ ↦ (carrierModelIsoSetoid_carrierModelEquiv_iff e T V S₁ S₂).symm) := rfl

/-- Evaluating `LEquiv.carrierModelClassesEquiv` on a quotient class applies
`LEquiv.carrierModelEquiv` to its representative. -/
@[simp, grind =]
theorem carrierModelClassesEquiv_mk (e : L ≃ᴸ L') (T : L.Theory) (V : Type w)
    (S : Theory.CarrierModel (e.toLHom.onTheory T) V) :
    carrierModelClassesEquiv e T V (Theory.CarrierModelClasses.mk S) =
      Theory.CarrierModelClasses.mk (carrierModelEquiv e T V S) := rfl

/-- Evaluating `(LEquiv.carrierModelClassesEquiv e).symm` on a quotient class applies
`(LEquiv.carrierModelEquiv e).symm` to its representative. -/
@[simp]
theorem carrierModelClassesEquiv_symm_mk (e : L ≃ᴸ L') (T : L.Theory) (V : Type w)
    (S : Theory.CarrierModel T V) :
    (carrierModelClassesEquiv e T V).symm (Theory.CarrierModelClasses.mk S) =
      Theory.CarrierModelClasses.mk ((carrierModelEquiv e T V).symm S) := rfl

/-- Cross-universe language-equivalence invariance of the isomorphism spectrum: pushing an
$\mathcal{L}$-theory $T$ along $e : \mathcal{L} \simeq \mathcal{L}'$ preserves $I(T, \kappa)$
after lifting to a common universe. -/
theorem lift_isomorphismSpectrum_onTheory (e : L ≃ᴸ L') (T : L.Theory)
    (κ : _root_.Cardinal.{w}) :
    _root_.Cardinal.lift.{max u v} (Theory.isomorphismSpectrum (e.toLHom.onTheory T) κ) =
      _root_.Cardinal.lift.{max u' v'} (Theory.isomorphismSpectrum T κ) := by
  rw [← _root_.Cardinal.lift_inj.{_, w}, _root_.Cardinal.lift_lift, _root_.Cardinal.lift_lift,
    Theory.isomorphismSpectrum_def, Theory.isomorphismSpectrum_def]
  exact _root_.Cardinal.lift_mk_eq'.mpr ⟨carrierModelClassesEquiv e T κ.out⟩

/-- Same-universe language-equivalence invariance of the isomorphism spectrum: for
$e : \mathcal{L} \simeq \mathcal{L}'$ with $\mathcal{L}, \mathcal{L}'$ in the same universes,
$\mathrm{isomorphismSpectrum}(e_*(T), \kappa) = \mathrm{isomorphismSpectrum}(T, \kappa)$. -/
@[simp, grind =]
theorem isomorphismSpectrum_onTheory {L₁ L₂ : Language.{u, v}} (e : L₁ ≃ᴸ L₂)
    (T : L₁.Theory) (κ : _root_.Cardinal.{w}) :
    Theory.isomorphismSpectrum (e.toLHom.onTheory T) κ = Theory.isomorphismSpectrum T κ :=
  _root_.Cardinal.mk_congr (carrierModelClassesEquiv e T κ.out)

end FirstOrder.Language.LEquiv

end LanguageEquivSpectrum


section CategoricityCharacterizations

universe u v w w₁

variable {L : Language.{u, v}}

/-- A first-order theory $T$ is $\kappa$-categorical if and only if its fixed-carrier
isomorphism-class quotient `CarrierModelClasses T κ.out` is a subsingleton. -/
theorem Cardinal.categorical_iff_subsingleton_carrierModelClasses {κ : _root_.Cardinal.{w}}
    {T : L.Theory} :
    κ.Categorical T ↔
      Subsingleton (FirstOrder.Language.Theory.CarrierModelClasses T κ.out) := by
  refine ⟨fun hcat ↦ ⟨fun p q ↦ ?_⟩, fun hsub ↦ ?_⟩
  · induction p, q using Quotient.inductionOn₂ with
    | h S₁ S₂ =>
      obtain ⟨f⟩ :=
        hcat S₁.toModelType S₂.toModelType (_root_.Cardinal.mk_out κ) (_root_.Cardinal.mk_out κ)
      exact Quotient.sound ⟨f⟩
  · intro M₁ M₂ h₁ h₂
    rw [← _root_.Cardinal.mk_out κ] at h₁ h₂
    obtain ⟨g₁⟩ := _root_.Cardinal.eq.mp h₁
    obtain ⟨g₂⟩ := _root_.Cardinal.eq.mp h₂
    let S₁ : FirstOrder.Language.Theory.CarrierModel T M₁ := ⟨M₁.struc, M₁.nonempty', M₁.is_model⟩
    let S₂ : FirstOrder.Language.Theory.CarrierModel T M₂ := ⟨M₂.struc, M₂.nonempty', M₂.is_model⟩
    let S₁' : FirstOrder.Language.Theory.CarrierModel T κ.out :=
      FirstOrder.Language.Theory.carrierModelEquivOfEquiv T g₁ S₁
    let S₂' : FirstOrder.Language.Theory.CarrierModel T κ.out :=
      FirstOrder.Language.Theory.carrierModelEquivOfEquiv T g₂ S₂
    have hq : FirstOrder.Language.Theory.CarrierModelClasses.mk S₁' =
        FirstOrder.Language.Theory.CarrierModelClasses.mk S₂' :=
      @Subsingleton.elim (FirstOrder.Language.Theory.CarrierModelClasses T κ.out) hsub _ _
    obtain ⟨f⟩ := (FirstOrder.Language.Theory.CarrierModelClasses.mk_eq_mk_iff).mp hq
    let iso₁ : @Language.Equiv L M₁ κ.out M₁.struc S₁'.val :=
      @_root_.Equiv.inducedStructureEquiv L M₁ κ.out M₁.struc g₁
    let iso₂ : @Language.Equiv L M₂ κ.out M₂.struc S₂'.val :=
      @_root_.Equiv.inducedStructureEquiv L M₂ κ.out M₂.struc g₂
    exact ⟨@Language.Equiv.comp L M₁ κ.out M₁.struc S₂'.val M₂ M₂.struc
      (@Language.Equiv.symm L M₂ κ.out M₂.struc S₂'.val iso₂)
      (@Language.Equiv.comp L M₁ κ.out M₁.struc S₁'.val κ.out S₂'.val f iso₁)⟩

/-- Spectral characterization of $\kappa$-categoricity: $T$ is $\kappa$-categorical if and only if
$I(T, \kappa) \le 1$. -/
theorem Cardinal.categorical_iff_isomorphismSpectrum_le_one {κ : _root_.Cardinal.{w}}
    {T : L.Theory} :
    κ.Categorical T ↔ FirstOrder.Language.Theory.isomorphismSpectrum T κ ≤ 1 := by
  rw [Cardinal.categorical_iff_subsingleton_carrierModelClasses,
    FirstOrder.Language.Theory.isomorphismSpectrum_def, _root_.Cardinal.le_one_iff_subsingleton]

/-- Spectral characterization of total categoricity: $T$ is totally categorical if and only if
$I(T, \kappa) \le 1$ for every infinite cardinal $\kappa \ge |\mathcal{L}|$ in the language
universe `max u v`. -/
theorem FirstOrder.Language.Theory.isTotallyCategorical_iff_isomorphismSpectrum_le_one
    {T : L.Theory} :
    IsTotallyCategorical T ↔
      ∀ (κ : _root_.Cardinal.{max u v}),
        ℵ₀ ≤ κ → L.card ≤ κ → isomorphismSpectrum T κ ≤ 1 := by
  rw [isTotallyCategorical_iff]
  refine forall_congr' fun κ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact Cardinal.categorical_iff_isomorphismSpectrum_le_one

/-- Exact unit-spectrum characterization: $I(T, \kappa) = 1$ if and only if $T$ is
$\kappa$-categorical and admits at least one nonempty model of cardinality $\kappa$. -/
theorem FirstOrder.Language.Theory.isomorphismSpectrum_eq_one_iff {T : L.Theory}
    {κ : _root_.Cardinal.{w}} :
    isomorphismSpectrum T κ = 1 ↔
      κ.Categorical T ∧
        ∃ M : _root_.FirstOrder.Language.Theory.ModelType.{u, v, w} T, #M = κ := by
  rw [isomorphismSpectrum_def, _root_.Cardinal.eq_one_iff_unique,
    ← Cardinal.categorical_iff_subsingleton_carrierModelClasses,
    ← _root_.Cardinal.mk_ne_zero_iff, ← isomorphismSpectrum_def, isomorphismSpectrum_ne_zero_iff]

/-- Under Löwenheim–Skolem existence (given any infinite model $M_0 \models T$ in an arbitrary
universe $w_1$, $\aleph_0 \le \kappa$, and $|\mathcal{L}| \le \kappa$ up to universe lift), $T$ is
$\kappa$-categorical if and only if $I(T, \kappa) = 1$. -/
theorem Cardinal.categorical_iff_isomorphismSpectrum_eq_one_of_infinite_model
    {T : L.Theory} {κ : _root_.Cardinal.{w}} (M₀ : Type w₁) [L.Structure M₀] [M₀ ⊨ T]
    [Infinite M₀]
    (hinf : ℵ₀ ≤ κ)
    (hcard : _root_.Cardinal.lift.{w} L.card ≤ _root_.Cardinal.lift.{max u v} κ) :
    κ.Categorical T ↔ FirstOrder.Language.Theory.isomorphismSpectrum T κ = 1 := by
  rw [FirstOrder.Language.Theory.isomorphismSpectrum_eq_one_iff]
  refine ⟨fun hcat ↦ ⟨hcat, ?_⟩, fun h ↦ h.1⟩
  obtain ⟨N, hMN, hNcard⟩ := exists_elementarilyEquivalent_card_eq L M₀ κ hinf hcard
  have hne : Nonempty N := hMN.nonempty
  have hmod : N ⊨ T := hMN.theory_model
  exact ⟨hmod.bundled, hNcard⟩

end CategoricityCharacterizations


section ExactSpectralEvaluations

universe w

namespace FirstOrder.Language.Theory

/-- Over the empty language, the empty theory has isomorphism spectrum $I(\emptyset, \kappa) = 1$
at every nonzero cardinal $\kappa \ne 0$. -/
@[simp]
theorem isomorphismSpectrum_empty_language_of_ne_zero {κ : _root_.Cardinal.{w}} (hκ : κ ≠ 0) :
    isomorphismSpectrum (∅ : Language.empty.Theory) κ = 1 := by
  rw [isomorphismSpectrum_eq_one_iff]
  refine ⟨_root_.Cardinal.empty_theory_categorical κ ∅, ?_⟩
  have hne : Nonempty κ.out := _root_.Cardinal.mk_ne_zero_iff.mp (by rwa [_root_.Cardinal.mk_out])
  let _ : Language.empty.Structure κ.out := Language.emptyStructure
  exact ⟨_root_.FirstOrder.Language.Theory.ModelType.of ∅ κ.out, _root_.Cardinal.mk_out κ⟩

/-- Over the empty language, the theory `Language.empty.infiniteTheory` of infinite sets has
isomorphism spectrum $1$ at every infinite cardinal $\kappa \ge \aleph_0$. -/
@[simp]
theorem isomorphismSpectrum_empty_infiniteTheory_of_aleph0_le {κ : _root_.Cardinal.{w}}
    (hκ : ℵ₀ ≤ κ) :
    isomorphismSpectrum Language.empty.infiniteTheory κ = 1 := by
  rw [isomorphismSpectrum_eq_one_iff]
  refine ⟨_root_.Cardinal.empty_theory_categorical κ Language.empty.infiniteTheory, ?_⟩
  have hinf : Infinite κ.out := _root_.Cardinal.infinite_iff.mpr (by rwa [_root_.Cardinal.mk_out])
  let _ : Language.empty.Structure κ.out := Language.emptyStructure
  exact ⟨_root_.FirstOrder.Language.Theory.ModelType.of Language.empty.infiniteTheory κ.out,
    _root_.Cardinal.mk_out κ⟩

/-- Over the empty language, the theory `Language.empty.infiniteTheory` of infinite sets has
isomorphism spectrum $0$ at every finite cardinal $\kappa < \aleph_0$. -/
@[simp]
theorem isomorphismSpectrum_empty_infiniteTheory_of_lt_aleph0 {κ : _root_.Cardinal.{w}}
    (hκ : κ < ℵ₀) :
    isomorphismSpectrum Language.empty.infiniteTheory κ = 0 := by
  rw [isomorphismSpectrum_eq_zero_iff]
  intro M hM
  have hinf : Infinite M := (Language.model_infiniteTheory_iff Language.empty).mp M.is_model
  exact (not_lt_of_ge (_root_.Cardinal.infinite_iff.mp hinf)) (hM.trans_lt hκ)

/-- Over `propFlagLanguage`, the single-sentence theory `{propFlagSentence}` has isomorphism
spectrum $I(\{P\}, \kappa) = 1$ at every nonzero cardinal $\kappa \ne 0$. -/
@[simp]
theorem isomorphismSpectrum_singleton_propFlagSentence_of_ne_zero {κ : _root_.Cardinal.{w}}
    (hκ : κ ≠ 0) :
    isomorphismSpectrum ({propFlagSentence} : propFlagLanguage.Theory) κ = 1 := by
  rw [isomorphismSpectrum_eq_one_iff]
  refine ⟨PaperLib.Cardinal.categorical_singleton_propFlagSentence κ, ?_⟩
  have hne : Nonempty κ.out := _root_.Cardinal.mk_ne_zero_iff.mp (by rwa [_root_.Cardinal.mk_out])
  let _ : propFlagLanguage.Structure κ.out := propFlagTrueStructure κ.out
  have hmod : κ.out ⊨ ({propFlagSentence} : propFlagLanguage.Theory) :=
    model_singleton_propFlagSentence_true κ.out
  exact ⟨hmod.bundled, _root_.Cardinal.mk_out κ⟩

private lemma eq_propFlagTrueStructure_of_relMap {V : Type w}
    (S : propFlagLanguage.Structure V)
    (h : @Structure.RelMap propFlagLanguage V S 0 () finZeroElim) :
    S = propFlagTrueStructure V := by
  refine Structure.ext (funext fun n ↦ funext fun f ↦ ?_) (funext fun n ↦ funext fun r ↦ ?_)
  · exact False.elim (propFlagLanguage_functions n ▸ f : Empty).elim
  · cases n with
    | zero =>
      have hr : r = (() : propFlagLanguage.Relations 0) :=
        @Subsingleton.elim (propFlagLanguage.Relations 0)
          (propFlagLanguage_relations_zero.symm ▸ inferInstance) r ()
      subst hr
      funext x
      have hx : x = finZeroElim := Subsingleton.elim x finZeroElim
      subst hx
      exact propext ⟨fun _ ↦ (propFlagTrueStructure_relMap_zero V finZeroElim).mpr trivial,
        fun _ ↦ h⟩
    | succ n =>
      exact False.elim (propFlagLanguage_relations_succ n ▸ r : Empty).elim

private lemma eq_propFlagFalseStructure_of_not_relMap {V : Type w}
    (S : propFlagLanguage.Structure V)
    (h : ¬ @Structure.RelMap propFlagLanguage V S 0 () finZeroElim) :
    S = propFlagFalseStructure V := by
  refine Structure.ext (funext fun n ↦ funext fun f ↦ ?_) (funext fun n ↦ funext fun r ↦ ?_)
  · exact False.elim (propFlagLanguage_functions n ▸ f : Empty).elim
  · cases n with
    | zero =>
      have hr : r = (() : propFlagLanguage.Relations 0) :=
        @Subsingleton.elim (propFlagLanguage.Relations 0)
          (propFlagLanguage_relations_zero.symm ▸ inferInstance) r ()
      subst hr
      funext x
      have hx : x = finZeroElim := Subsingleton.elim x finZeroElim
      subst hx
      exact propext ⟨fun hrel ↦ False.elim (h hrel),
        fun hrel ↦ False.elim ((propFlagFalseStructure_relMap_zero V finZeroElim).mp hrel)⟩
    | succ n =>
      exact False.elim (propFlagLanguage_relations_succ n ▸ r : Empty).elim

/-- Explicit bijection between fixed-carrier isomorphism classes of the empty theory over
`propFlagLanguage` on any nonempty carrier $V$ and `Bool`, sending a structure class to whether
the unique $0$-ary relation holds. -/
@[expose]
noncomputable def propFlagEmptyCarrierModelClassesEquivBool (V : Type w) [hV : Nonempty V] :
    CarrierModelClasses (∅ : propFlagLanguage.Theory) V ≃ Bool where
  toFun :=
    @Quotient.lift _ Bool (carrierModelIsoSetoid (∅ : propFlagLanguage.Theory) V)
      (fun S ↦ by
        classical
        exact decide (@Structure.RelMap propFlagLanguage V S.val 0 () finZeroElim))
      (fun S₁ S₂ ⟨f⟩ ↦ by
        classical
        simp only [decide_eq_decide]
        have hcomp : (f ∘ finZeroElim : Fin 0 → V) = finZeroElim := Subsingleton.elim _ _
        have hiff := @Language.Equiv.map_rel propFlagLanguage V V S₁.val S₂.val f 0 () finZeroElim
        rw [hcomp] at hiff
        exact hiff.symm)
  invFun b :=
    match b with
    | true =>
      CarrierModelClasses.mk ⟨propFlagTrueStructure V, hV,
        @Language.model_empty propFlagLanguage V (propFlagTrueStructure V)⟩
    | false =>
      CarrierModelClasses.mk ⟨propFlagFalseStructure V, hV,
        @Language.model_empty propFlagLanguage V (propFlagFalseStructure V)⟩
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h S =>
      classical
      by_cases hrel : @Structure.RelMap propFlagLanguage V S.val 0 () finZeroElim
      · have hd : decide (@Structure.RelMap propFlagLanguage V S.val 0 () finZeroElim) = true :=
          decide_eq_true hrel
        change (match decide (@Structure.RelMap propFlagLanguage V S.val 0 () finZeroElim) with
          | true => CarrierModelClasses.mk ⟨propFlagTrueStructure V, hV,
              @Language.model_empty propFlagLanguage V (propFlagTrueStructure V)⟩
          | false => CarrierModelClasses.mk ⟨propFlagFalseStructure V, hV,
              @Language.model_empty propFlagLanguage V (propFlagFalseStructure V)⟩) =
          CarrierModelClasses.mk S
        rw [hd]
        apply congrArg CarrierModelClasses.mk
        apply CarrierModel.ext
        exact (eq_propFlagTrueStructure_of_relMap S.val hrel).symm
      · have hd : decide (@Structure.RelMap propFlagLanguage V S.val 0 () finZeroElim) = false :=
          decide_eq_false hrel
        change (match decide (@Structure.RelMap propFlagLanguage V S.val 0 () finZeroElim) with
          | true => CarrierModelClasses.mk ⟨propFlagTrueStructure V, hV,
              @Language.model_empty propFlagLanguage V (propFlagTrueStructure V)⟩
          | false => CarrierModelClasses.mk ⟨propFlagFalseStructure V, hV,
              @Language.model_empty propFlagLanguage V (propFlagFalseStructure V)⟩) =
          CarrierModelClasses.mk S
        rw [hd]
        apply congrArg CarrierModelClasses.mk
        apply CarrierModel.ext
        exact (eq_propFlagFalseStructure_of_not_relMap S.val hrel).symm
  right_inv b := by
    classical
    cases b with
    | false =>
      change decide (@Structure.RelMap propFlagLanguage V (propFlagFalseStructure V) 0 ()
        finZeroElim) = false
      exact decide_eq_false fun h ↦ (propFlagFalseStructure_relMap_zero V finZeroElim).mp h
    | true =>
      change decide (@Structure.RelMap propFlagLanguage V (propFlagTrueStructure V) 0 ()
        finZeroElim) = true
      exact decide_eq_true ((propFlagTrueStructure_relMap_zero V finZeroElim).mpr trivial)

/-- The inverse of `propFlagEmptyCarrierModelClassesEquivBool` sends `true` to the isomorphism class
of `propFlagTrueStructure V`. -/
@[simp]
theorem propFlagEmptyCarrierModelClassesEquivBool_symm_true (V : Type w) [hV : Nonempty V] :
    (propFlagEmptyCarrierModelClassesEquivBool V).symm true =
      CarrierModelClasses.mk ⟨propFlagTrueStructure V, hV,
        @Language.model_empty propFlagLanguage V (propFlagTrueStructure V)⟩ := rfl

/-- The inverse of `propFlagEmptyCarrierModelClassesEquivBool` sends `false` to the isomorphism
class of `propFlagFalseStructure V`. -/
@[simp]
theorem propFlagEmptyCarrierModelClassesEquivBool_symm_false (V : Type w) [hV : Nonempty V] :
    (propFlagEmptyCarrierModelClassesEquivBool V).symm false =
      CarrierModelClasses.mk ⟨propFlagFalseStructure V, hV,
        @Language.model_empty propFlagLanguage V (propFlagFalseStructure V)⟩ := rfl

/-- `propFlagEmptyCarrierModelClassesEquivBool` sends the isomorphism class of
`propFlagTrueStructure V` to `true`. -/
@[simp]
theorem propFlagEmptyCarrierModelClassesEquivBool_true (V : Type w) [hV : Nonempty V] :
    propFlagEmptyCarrierModelClassesEquivBool V
      (CarrierModelClasses.mk ⟨propFlagTrueStructure V, hV,
        @Language.model_empty propFlagLanguage V (propFlagTrueStructure V)⟩) = true :=
  (propFlagEmptyCarrierModelClassesEquivBool V).apply_symm_apply true

/-- `propFlagEmptyCarrierModelClassesEquivBool` sends the isomorphism class of
`propFlagFalseStructure V` to `false`. -/
@[simp]
theorem propFlagEmptyCarrierModelClassesEquivBool_false (V : Type w) [hV : Nonempty V] :
    propFlagEmptyCarrierModelClassesEquivBool V
      (CarrierModelClasses.mk ⟨propFlagFalseStructure V, hV,
        @Language.model_empty propFlagLanguage V (propFlagFalseStructure V)⟩) = false :=
  (propFlagEmptyCarrierModelClassesEquivBool V).apply_symm_apply false

/-- Over `propFlagLanguage`, the empty theory has isomorphism spectrum $I(\emptyset, \kappa) = 2$
at every nonzero cardinal $\kappa \ne 0$. -/
@[simp]
theorem isomorphismSpectrum_empty_propFlagLanguage_of_ne_zero {κ : _root_.Cardinal.{w}}
    (hκ : κ ≠ 0) :
    isomorphismSpectrum (∅ : propFlagLanguage.Theory) κ = 2 := by
  have hne : Nonempty κ.out := _root_.Cardinal.mk_ne_zero_iff.mp (by rwa [_root_.Cardinal.mk_out])
  rw [isomorphismSpectrum_def]
  have hcard :=
    _root_.Cardinal.lift_mk_eq'.mpr ⟨propFlagEmptyCarrierModelClassesEquivBool κ.out⟩
  simp only [_root_.Cardinal.mk_bool, _root_.Cardinal.lift_ofNat] at hcard
  rwa [_root_.Cardinal.lift_id'.{0, w}] at hcard

/-- Exact finite-power evaluation on `[Nontrivial]` two-element carriers: over `propFlagLanguage`,
$I(\emptyset, 2) = 2$. -/
theorem isomorphismSpectrum_empty_propFlagLanguage_two :
    isomorphismSpectrum (∅ : propFlagLanguage.Theory) (2 : _root_.Cardinal.{w}) = 2 :=
  isomorphismSpectrum_empty_propFlagLanguage_of_ne_zero (OfNat.ofNat_ne_zero 2)

/-- Exact countably-infinite evaluation: over `propFlagLanguage`,
$I(\emptyset, \aleph_0) = 2$. -/
theorem isomorphismSpectrum_empty_propFlagLanguage_aleph0 :
    isomorphismSpectrum (∅ : propFlagLanguage.Theory) (ℵ₀ : _root_.Cardinal.{w}) = 2 :=
  isomorphismSpectrum_empty_propFlagLanguage_of_ne_zero _root_.Cardinal.aleph0_ne_zero

end FirstOrder.Language.Theory

end ExactSpectralEvaluations

end PaperLib
