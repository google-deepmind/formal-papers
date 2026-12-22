module

public import PaperLib.Logic.Intuitionistic.Predicate.Hilbert
public import PaperLib.Logic.Intuitionistic.Kripke
public import Mathlib.ModelTheory.Semantics

/-!
# Intuitionistic First-Order Kripke Semantics

Expanding-domain and constant-domain first-order intuitionistic Kripke models over a preorder
frame `(W, ≤)` and an arbitrary first-order language `L : Language.{u, v}`, term realization,
persistent Kripke forcing (`IntKripkeCarrier.Forces`), heredity (`Forces.mono`), substitution and
abstraction lemmas, global validity (`IntKripkeCarrier.ValidInKripke`), soundness of `∀INT`,
`∀INT + LIN`, `∀GD`, and `∀CL` (`Provable.validInKripke`, `IntFOProvable.validInKripke`,
`LinFOProvable.validInKripke_of_isUpwardLinear`,
`GdFOProvable.validInKripke_of_isUpwardLinear_of_isConstantDomain`,
`ClFOProvable.validInKripke_of_symm`), and non-vacuous countermodel separations for
`∀INT < ∀INT + LIN < ∀GD < ∀CL` and `∀INT + CD ⊉ ∀INT + LIN`.

## Main declarations

- `FirstOrder.Language.IntKripkeCarrier`, `FirstOrder.Language.IsIntKripke`,
  `FirstOrder.Language.IsConstantDomain`: first-order intuitionistic Kripke carriers with expanding
  and constant domains.
- `FirstOrder.Language.IntKripkeCarrier.realizeTerm`,
  `FirstOrder.Language.IntKripkeCarrier.trans_realizeTerm`,
  `FirstOrder.Language.IntKripkeCarrier.realizeTerm_relabel`,
  `FirstOrder.Language.IntKripkeCarrier.realizeTerm_liftAt`,
  `FirstOrder.Language.IntKripkeCarrier.realizeTerm_subst`,
  `FirstOrder.Language.IntKripkeCarrier.realizeTerm_substBound`,
  `FirstOrder.Language.IntKripkeCarrier.realizeTerm_substIdx`: world-indexed term realization and
  functorial substitution laws.
- `FirstOrder.Language.IntKripkeCarrier.Forces`,
  `FirstOrder.Language.IntKripkeCarrier.Forces.mono`,
  `FirstOrder.Language.IntKripkeCarrier.forces_castLE`,
  `FirstOrder.Language.IntKripkeCarrier.forces_liftAt`,
  `FirstOrder.Language.IntKripkeCarrier.forces_relabel`,
  `FirstOrder.Language.IntKripkeCarrier.forces_subst`,
  `FirstOrder.Language.IntKripkeCarrier.forces_substFree`,
  `FirstOrder.Language.IntKripkeCarrier.forces_substBound`,
  `FirstOrder.Language.IntKripkeCarrier.forces_substIdx`,
  `FirstOrder.Language.IntKripkeCarrier.forces_substLast`,
  `FirstOrder.Language.IntKripkeCarrier.forces_openVar`,
  `FirstOrder.Language.IntKripkeCarrier.forces_abstractVar`, `IntFormula.forces_toFirstOrder_ici`,
  `IntFormula.forces_toFirstOrder`: persistent Kripke forcing, heredity, de Bruijn / free-variable
  substitution, abstraction, and propositional embedding bridge.
- `FirstOrder.Language.IntKripkeCarrier.ValidInKripke`,
  `FirstOrder.Language.IntKripkeCarrier.ValidInKripke.alls`,
  `FirstOrder.Language.IntBoundedFormula.Provable.validInKripke`,
  `FirstOrder.Language.IntFOProvable.validInKripke`,
  `FirstOrder.Language.validInKripke_linSchemas_of_isUpwardLinear`,
  `FirstOrder.Language.LinFOProvable.validInKripke_of_isUpwardLinear`,
  `FirstOrder.Language.validInKripke_cdFormula_of_isConstantDomain`,
  `FirstOrder.Language.validInKripke_cdSchemas_of_isConstantDomain`,
  `FirstOrder.Language.GdFOProvable.validInKripke_of_isUpwardLinear_of_isConstantDomain`,
  `FirstOrder.Language.validInKripke_dneSchemas_of_symm`,
  `FirstOrder.Language.ClFOProvable.validInKripke_of_symm`: global Kripke validity and soundness
  for intuitionistic, prelinear, Gödel–Dummett, and classical predicate logics.
- `FirstOrder.Language.cdCounterLang`, `FirstOrder.Language.cdCounterCarrier`,
  `FirstOrder.Language.not_linFOProvable_cdFormula`,
  `FirstOrder.Language.not_intFOProvable_cdFormula`, `FirstOrder.Language.gdFOProvable_cdFormula`,
  `FirstOrder.Language.forkCounterCarrier`, `FirstOrder.Language.not_provable_cdSchemas_dummett`,
  `FirstOrder.Language.not_intFOProvable_dummett`,
  `FirstOrder.Language.linFOProvable_dummett`,
  `FirstOrder.Language.dneCounterCarrier`,
  `FirstOrder.Language.not_gdFOProvable_dne`,
  `FirstOrder.Language.clFOProvable_dne`: concrete countermodel separations.

## References

* A. Avron (1991), *Hypersequents, logical consequence and intermediate logics for
  concurrency*, Ann. Math. Artif. Intell. 4, 225–248.
* M. Dummett (1959), *A propositional calculus with denumerable matrix*, JSL 24(2), 97–106.
* Takuma Imamura, Shuya Matsumoto, Shin Quawai, *Hypersequent Calculi for Intermediate Predicate
  Logics*, arXiv:2109.09591 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u u' v v' w z

namespace FirstOrder.Language

open FirstOrder

/-! ### 1. Kripke Carriers, Typeclasses, and Term Realization -/

/-- Pure-data first-order intuitionistic Kripke carrier over a preorder frame `(W, ≤)` and
language `L : Language.{u, v}`, consisting of world domains `domain w`, first-order structures
`struct w`, and transition maps `trans hwu : domain w → domain u`. -/
structure IntKripkeCarrier (L : Language.{u, v}) (W : Type w) [Preorder W] where
  /-- Domain carrier `M_w` at world `w : W`. -/
  domain : W → Type z
  /-- First-order `L`-structure on `domain w` at each world `w : W`. -/
  struct : ∀ w : W, L.Structure (domain w)
  /-- Transition map `M_w → M_u` along accessibility `w ≤ u`. -/
  trans : ∀ {w u : W}, w ≤ u → domain w → domain u

/-- Validity conditions making `M : IntKripkeCarrier L W` an expanding-domain intuitionistic
first-order Kripke model: nonempty world domains, functoriality of transitions, and homomorphism
preservation of functions and relations. -/
class IsIntKripke {L : Language.{u, v}} {W : Type w} [Preorder W]
    (M : IntKripkeCarrier L W) : Prop where
  /-- Every world `w : W` has a nonempty domain. -/
  nonempty_domain (w : W) : Nonempty (M.domain w)
  /-- Transition along reflexivity `w ≤ w` is the identity. -/
  trans_refl {w : W} (a : M.domain w) : M.trans le_rfl a = a
  /-- Transitions compose functorially along `w ≤ u ≤ v`. -/
  trans_comp {w u v : W} (hwu : w ≤ u) (huv : u ≤ v) (a : M.domain w) :
    M.trans huv (M.trans hwu a) = M.trans (hwu.trans huv) a
  /-- Transition maps commute with function symbol interpretations. -/
  trans_funMap {w u : W} (hwu : w ≤ u) {l : ℕ} (f : L.Functions l)
    (xs : Fin l → M.domain w) :
    M.trans hwu (@Structure.funMap L (M.domain w) (M.struct w) l f xs) =
      @Structure.funMap L (M.domain u) (M.struct u) l f (M.trans hwu ∘ xs)
  /-- Transition maps preserve relation symbol interpretations. -/
  trans_relMap {w u : W} (hwu : w ≤ u) {l : ℕ} (R : L.Relations l)
    (xs : Fin l → M.domain w) :
    @Structure.RelMap L (M.domain w) (M.struct w) l R xs →
      @Structure.RelMap L (M.domain u) (M.struct u) l R (M.trans hwu ∘ xs)

/-- Constant-domain condition on `M : IntKripkeCarrier L W`: every transition map `M.trans hwu`
is surjective. -/
class IsConstantDomain {L : Language.{u, v}} {W : Type w} [Preorder W]
    (M : IntKripkeCarrier L W) : Prop where
  /-- Every transition `M.trans hwu` is surjective. -/
  trans_surjective ⦃w u : W⦄ (hwu : w ≤ u) : Function.Surjective (M.trans hwu)

namespace IntKripkeCarrier

section Transitions

variable {L : Language.{u, v}} {W : Type w} [Preorder W] {M : IntKripkeCarrier L W}

/-- Any reflexive transition `M.trans hww` acts as the identity when `[IsIntKripke M]`. -/
@[simp, grind =] theorem trans_self [IsIntKripke M] {w : W} (hww : w ≤ w) (a : M.domain w) :
    M.trans hww a = a :=
  IsIntKripke.trans_refl a

/-- Composition of transitions along arbitrary `hwu`, `huv`, and `hwv` when `[IsIntKripke M]`. -/
@[simp, grind =] theorem trans_trans [IsIntKripke M] {w u v : W} (hwu : w ≤ u) (huv : u ≤ v)
    (hwv : w ≤ v) (a : M.domain w) :
    M.trans huv (M.trans hwu a) = M.trans hwv a :=
  IsIntKripke.trans_comp hwu huv a

@[simp] private lemma trans_comp_id [IsIntKripke M] {γ : Type*} {w : W} (hww : w ≤ w)
    (f : γ → M.domain w) : M.trans hww ∘ f = f :=
  funext fun x ↦ trans_self hww (f x)

@[simp] private lemma trans_comp_trans [IsIntKripke M] {γ : Type*} {w u v : W}
    (hwu : w ≤ u) (huv : u ≤ v) (f : γ → M.domain w) :
    M.trans huv ∘ (M.trans hwu ∘ f) = M.trans (hwu.trans huv) ∘ f :=
  funext fun x ↦ trans_trans hwu huv (hwu.trans huv) (f x)

@[simp] private lemma trans_comp_snoc {w u : W} (hwu : w ≤ u) {n : ℕ}
    (σ : Fin n → M.domain w) (a : M.domain w) :
    M.trans hwu ∘ Fin.snoc σ a = Fin.snoc (M.trans hwu ∘ σ) (M.trans hwu a) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

end Transitions

section TermRealization

variable {L : Language.{u, v}} {W : Type w} [Preorder W]

/-- Evaluates a term `t : L.Term (α ⊕ Fin n)` in the world structure `M.struct w` under free
assignment `v : α → M.domain w` and bound assignment `σ : Fin n → M.domain w`. -/
def realizeTerm (M : IntKripkeCarrier L W) (w : W) {α : Type u'} {n : ℕ}
    (v : α → M.domain w) (σ : Fin n → M.domain w) (t : L.Term (α ⊕ Fin n)) : M.domain w :=
  @Term.realize L (M.domain w) (M.struct w) _ (Sum.elim v σ) t

/-- Definitional unfolding of `IntKripkeCarrier.realizeTerm`. -/
@[grind =] lemma realizeTerm_def (M : IntKripkeCarrier L W) (w : W) {α : Type u'} {n : ℕ}
    (v : α → M.domain w) (σ : Fin n → M.domain w) (t : L.Term (α ⊕ Fin n)) :
    M.realizeTerm w v σ t = @Term.realize L (M.domain w) (M.struct w) _ (Sum.elim v σ) t :=
  rfl

/-- Term realization of a free variable `.inl a`. -/
@[simp, grind =] theorem realizeTerm_var_inl (M : IntKripkeCarrier L W) (w : W) {α : Type u'}
    {n : ℕ} (v : α → M.domain w) (σ : Fin n → M.domain w) (a : α) :
    M.realizeTerm w v σ (Term.var (.inl a)) = v a := rfl

/-- Term realization of a bound variable `.inr i`. -/
@[simp, grind =] theorem realizeTerm_var_inr (M : IntKripkeCarrier L W) (w : W) {α : Type u'}
    {n : ℕ} (v : α → M.domain w) (σ : Fin n → M.domain w) (i : Fin n) :
    M.realizeTerm w v σ (Term.var (.inr i)) = σ i := rfl

/-- Term realization of a function application `Term.func f ts`. -/
@[simp, grind =] theorem realizeTerm_func (M : IntKripkeCarrier L W) (w : W) {α : Type u'}
    {n l : ℕ} (v : α → M.domain w) (σ : Fin n → M.domain w) (f : L.Functions l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    M.realizeTerm w v σ (Term.func f ts) =
      @Structure.funMap L (M.domain w) (M.struct w) l f fun i ↦ M.realizeTerm w v σ (ts i) :=
  rfl

/-- Transition maps commute with general term realization `@Term.realize`. -/
theorem trans_realize {M : IntKripkeCarrier L W} [IsIntKripke M] {w u : W} (hwu : w ≤ u)
    {γ : Type*} (η : γ → M.domain w) (t : L.Term γ) :
    M.trans hwu (@Term.realize L (M.domain w) (M.struct w) _ η t) =
      @Term.realize L (M.domain u) (M.struct u) _ (M.trans hwu ∘ η) t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [Term.realize_func, IsIntKripke.trans_funMap]
    congr 1
    funext i
    exact ih i

/-- Transition maps commute with `IntKripkeCarrier.realizeTerm`. -/
theorem trans_realizeTerm {M : IntKripkeCarrier L W} [IsIntKripke M] {w u : W} (hwu : w ≤ u)
    {α : Type u'} {n : ℕ} (v : α → M.domain w) (σ : Fin n → M.domain w)
    (t : L.Term (α ⊕ Fin n)) :
    M.trans hwu (M.realizeTerm w v σ t) =
      M.realizeTerm u (M.trans hwu ∘ v) (M.trans hwu ∘ σ) t := by
  rw [realizeTerm_def, realizeTerm_def, trans_realize]
  congr 1
  ext x
  cases x <;> rfl

/-- Term realization commutes with variable relabeling along `Sum.map g h`. -/
@[simp, grind =] theorem realizeTerm_relabel (M : IntKripkeCarrier L W) (w : W) {α : Type u'}
    {β : Type v'} {m n : ℕ} (v : β → M.domain w) (σ : Fin n → M.domain w)
    (g : α → β) (h : Fin m → Fin n) (t : L.Term (α ⊕ Fin m)) :
    M.realizeTerm w v σ (t.relabel (Sum.map g h)) = M.realizeTerm w (v ∘ g) (σ ∘ h) t := by
  rw [realizeTerm_def, @Term.realize_relabel _ _ (M.struct w), Sum.elim_comp_map, realizeTerm_def]

/-- Term realization commutes with `Term.relabel Sum.inl`. -/
@[simp, grind =] theorem realizeTerm_relabel_inl (M : IntKripkeCarrier L W) (w : W)
    {α : Type u'} {n : ℕ} (v : α → M.domain w) (σ : Fin n → M.domain w) (t : L.Term α) :
    M.realizeTerm w v σ (t.relabel Sum.inl) =
      @Term.realize L (M.domain w) (M.struct w) _ v t := by
  rw [realizeTerm_def, @Term.realize_relabel _ _ (M.struct w), Sum.elim_comp_inl]

/-- Term realization commutes with bound-level lifting `Term.liftAt`. -/
@[simp, grind =] theorem realizeTerm_liftAt (M : IntKripkeCarrier L W) (w : W) {α : Type u'}
    {n n' m : ℕ} (v : α → M.domain w) (σ : Fin (n + n') → M.domain w)
    (t : L.Term (α ⊕ Fin n)) :
    M.realizeTerm w v σ (t.liftAt n' m) =
      M.realizeTerm w v
        (σ ∘ fun i : Fin n ↦ if ↑i < m then Fin.castAdd n' i else Fin.addNat i n') t := by
  rw [realizeTerm_def, @Term.realize_liftAt _ _ (M.struct w), Sum.elim_comp_map,
    Function.comp_id, realizeTerm_def]

/-- Term realization commutes with general term substitution `Term.subst`. -/
@[simp, grind =] theorem realizeTerm_subst (M : IntKripkeCarrier L W) (w : W) {α : Type u'}
    {β : Type v'} {m n : ℕ} (v : α → M.domain w) (σ : Fin n → M.domain w)
    (t : L.Term (β ⊕ Fin m)) (tf : β ⊕ Fin m → L.Term (α ⊕ Fin n)) :
    M.realizeTerm w v σ (t.subst tf) =
      M.realizeTerm w (fun b ↦ M.realizeTerm w v σ (tf (.inl b)))
        (fun i ↦ M.realizeTerm w v σ (tf (.inr i))) t := by
  rw [realizeTerm_def, @Term.realize_subst _ _ (M.struct w), realizeTerm_def]
  congr 1
  ext x
  cases x <;> rfl

/-- Term realization commutes with simultaneous bound-variable substitution `Term.substBound`. -/
@[simp, grind =] theorem realizeTerm_substBound (M : IntKripkeCarrier L W) (w : W) {α : Type u'}
    {m n : ℕ} (v : α → M.domain w) (σ : Fin m → M.domain w)
    (ρ : Fin n → L.Term (α ⊕ Fin m)) (t : L.Term (α ⊕ Fin n)) :
    M.realizeTerm w v σ (t.substBound ρ) =
      M.realizeTerm w v (fun i ↦ M.realizeTerm w v σ (ρ i)) t := by
  induction t with
  | var x => cases x <;> simp
  | func f ts ih => simp [ih]

private lemma substIdxVar_inl {α : Type u'} {k n : ℕ} (hk : k ≤ n)
    (u : L.Term (α ⊕ Fin k)) (a : α) :
    IntBoundedFormula.substIdxVar hk u (.inl a) = Term.var (.inl a) := rfl

private lemma substIdxVar_inr {α : Type u'} {k n : ℕ} (hk : k ≤ n)
    (u : L.Term (α ⊕ Fin k)) (i : Fin (n + 1)) :
    IntBoundedFormula.substIdxVar hk u (.inr i) =
      if hlt : i.val < k then Term.var (.inr ⟨i.val, by omega⟩)
      else if _ : i.val = k then u.relabel (Sum.map id (Fin.castLE hk))
      else Term.var (.inr ⟨i.val - 1, by omega⟩) := rfl

private lemma realizeTerm_substIdxVar_inr (M : IntKripkeCarrier L W) (w : W) {α : Type u'}
    {k n : ℕ} (hk : k ≤ n) (v : α → M.domain w) (σ : Fin n → M.domain w)
    (u : L.Term (α ⊕ Fin k)) :
    (fun i : Fin (n + 1) ↦ M.realizeTerm w v σ (IntBoundedFormula.substIdxVar hk u (.inr i))) =
      Fin.insertNth ⟨k, Nat.lt_succ_of_le hk⟩
        (M.realizeTerm w v (σ ∘ Fin.castLE hk) u) σ := by
  funext i
  rw [substIdxVar_inr]
  let idx : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  split_ifs with hlt heq
  · have hlt' : i < idx := Fin.lt_def.mpr hlt
    rw [Fin.insertNth_apply_below hlt', realizeTerm_var_inr, eq_rec_constant]
    exact congrArg σ (Fin.ext rfl)
  · have heq' : i = idx := Fin.ext heq
    rw [heq', Fin.insertNth_apply_same, realizeTerm_relabel, Function.comp_id]
  · have hgt' : idx < i := Fin.lt_def.mpr (by dsimp [idx]; omega)
    rw [Fin.insertNth_apply_above hgt', realizeTerm_var_inr, eq_rec_constant]
    exact congrArg σ (Fin.ext rfl)

/-- Term realization commutes with single-index de Bruijn substitution `substIdxVar`. -/
theorem realizeTerm_substIdx (M : IntKripkeCarrier L W) (w : W) {α : Type u'} {k n : ℕ}
    (hk : k ≤ n) (v : α → M.domain w) (σ : Fin n → M.domain w) (u : L.Term (α ⊕ Fin k))
    (t : L.Term (α ⊕ Fin (n + 1))) :
    M.realizeTerm w v σ (t.subst (IntBoundedFormula.substIdxVar hk u)) =
      M.realizeTerm w v
        (Fin.insertNth ⟨k, Nat.lt_succ_of_le hk⟩
          (M.realizeTerm w v (σ ∘ Fin.castLE hk) u) σ) t := by
  rw [realizeTerm_subst, realizeTerm_substIdxVar_inr]
  rfl

end TermRealization

/-! ### 2. Persistent Kripke Forcing, Heredity, and Structural Laws -/

section Forcing

variable {L : Language.{u, v}} {W : Type w} [Preorder W]

/-- Persistent Kripke forcing `M.Forces w v σ φ` ($w \Vdash_M \varphi[v, \sigma]$) of an
intuitionistic bounded formula `φ : L.IntBoundedFormula α n` at world `w : W`. -/
def Forces (M : IntKripkeCarrier L W) {α : Type u'} :
    ∀ {n : ℕ} (w : W), (α → M.domain w) → (Fin n → M.domain w) →
      L.IntBoundedFormula α n → Prop
  | _, _, _, _, .falsum => False
  | _, w, v, σ, .rel R ts =>
      @Structure.RelMap L (M.domain w) (M.struct w) _ R fun i ↦ M.realizeTerm w v σ (ts i)
  | _, w, v, σ, .and φ₁ φ₂ => M.Forces w v σ φ₁ ∧ M.Forces w v σ φ₂
  | _, w, v, σ, .or φ₁ φ₂ => M.Forces w v σ φ₁ ∨ M.Forces w v σ φ₂
  | _, w, v, σ, .imp φ₁ φ₂ =>
      ∀ ⦃u : W⦄ (hwu : w ≤ u),
        M.Forces u (M.trans hwu ∘ v) (M.trans hwu ∘ σ) φ₁ →
          M.Forces u (M.trans hwu ∘ v) (M.trans hwu ∘ σ) φ₂
  | _, w, v, σ, .all φ =>
      ∀ ⦃u : W⦄ (hwu : w ≤ u) (a : M.domain u),
        M.Forces u (M.trans hwu ∘ v) (Fin.snoc (M.trans hwu ∘ σ) a) φ
  | _, w, v, σ, .ex φ =>
      ∃ a : M.domain w, M.Forces w v (Fin.snoc σ a) φ

section Clauses
variable (M : IntKripkeCarrier L W) {α : Type u'} {n : ℕ}
variable (w : W) (v : α → M.domain w) (σ : Fin n → M.domain w)
/-- `falsum` is never forced at any world. -/
@[simp, grind =] theorem forces_falsum :
    M.Forces w v σ (IntBoundedFormula.falsum : L.IntBoundedFormula α n) ↔ False := Iff.rfl

/-- `⊥` is never forced at any world. -/
@[simp, grind =] theorem forces_bot :
    M.Forces w v σ (⊥ : L.IntBoundedFormula α n) ↔ False := Iff.rfl

/-- Atomic forcing clause for `IntBoundedFormula.rel R ts`. -/
@[simp, grind =] theorem forces_rel {l : ℕ} (R : L.Relations l)
    (ts : Fin l → L.Term (α ⊕ Fin n)) :
    M.Forces w v σ (IntBoundedFormula.rel R ts) ↔
      @Structure.RelMap L (M.domain w) (M.struct w) l R fun i ↦ M.realizeTerm w v σ (ts i) :=
  Iff.rfl

/-- Conjunction forcing clause for `φ.and ψ`. -/
@[simp, grind =] theorem forces_and (φ ψ : L.IntBoundedFormula α n) :
    M.Forces w v σ (φ.and ψ) ↔ M.Forces w v σ φ ∧ M.Forces w v σ ψ := Iff.rfl

/-- Disjunction forcing clause for `φ.or ψ`. -/
@[simp, grind =] theorem forces_or (φ ψ : L.IntBoundedFormula α n) :
    M.Forces w v σ (φ.or ψ) ↔ M.Forces w v σ φ ∨ M.Forces w v σ ψ := Iff.rfl

/-- Implication forcing clause for `φ.imp ψ`. -/
@[simp, grind =] theorem forces_imp (φ ψ : L.IntBoundedFormula α n) :
    M.Forces w v σ (φ.imp ψ) ↔ ∀ ⦃u : W⦄ (hwu : w ≤ u),
      M.Forces u (M.trans hwu ∘ v) (M.trans hwu ∘ σ) φ →
        M.Forces u (M.trans hwu ∘ v) (M.trans hwu ∘ σ) ψ := Iff.rfl

/-- Universal quantifier forcing clause for `φ.all`. -/
@[simp, grind =] theorem forces_all (φ : L.IntBoundedFormula α (n + 1)) :
    M.Forces w v σ φ.all ↔ ∀ ⦃u : W⦄ (hwu : w ≤ u) (a : M.domain u),
      M.Forces u (M.trans hwu ∘ v) (Fin.snoc (M.trans hwu ∘ σ) a) φ := Iff.rfl

/-- Existential quantifier forcing clause for `φ.ex`. -/
@[simp, grind =] theorem forces_ex (φ : L.IntBoundedFormula α (n + 1)) :
    M.Forces w v σ φ.ex ↔ ∃ a : M.domain w, M.Forces w v (Fin.snoc σ a) φ := Iff.rfl

/-- Verum `IntBoundedFormula.top` is forced at every world. -/
@[simp, grind =] theorem forces_top :
    M.Forces w v σ (IntBoundedFormula.top : L.IntBoundedFormula α n) ↔ True := by
  rw [IntBoundedFormula.top_def, forces_imp]; exact iff_true_intro fun _ _ h ↦ h

/-- Negation forcing clause for `φ.neg`. -/
@[simp, grind =] theorem forces_neg (φ : L.IntBoundedFormula α n) :
    M.Forces w v σ φ.neg ↔ ∀ ⦃u : W⦄ (hwu : w ≤ u),
      ¬ M.Forces u (M.trans hwu ∘ v) (M.trans hwu ∘ σ) φ := by
  rw [IntBoundedFormula.neg_def, forces_imp]; rfl

/-- Bi-implication forcing clause for `φ.biimp ψ`. -/
@[simp, grind =] theorem forces_biimp (φ ψ : L.IntBoundedFormula α n) :
    M.Forces w v σ (φ.biimp ψ) ↔ ∀ ⦃u : W⦄ (hwu : w ≤ u),
      (M.Forces u (M.trans hwu ∘ v) (M.trans hwu ∘ σ) φ ↔
        M.Forces u (M.trans hwu ∘ v) (M.trans hwu ∘ σ) ψ) := by
  rw [IntBoundedFormula.biimp_def, forces_and, forces_imp, forces_imp]
  exact ⟨fun ⟨h₁, h₂⟩ _ hwu ↦ ⟨h₁ hwu, h₂ hwu⟩,
    fun h ↦ ⟨fun _ hwu ↦ (h hwu).mp, fun _ hwu ↦ (h hwu).mpr⟩⟩

/-- Dummett prelinearity forcing clause for `dummettFormula φ ψ`. -/
@[simp, grind =] theorem forces_dummettFormula (φ ψ : L.IntBoundedFormula α n) :
    M.Forces w v σ (IntBoundedFormula.dummettFormula φ ψ) ↔
      M.Forces w v σ (φ.imp ψ) ∨ M.Forces w v σ (ψ.imp φ) := by
  rw [IntBoundedFormula.dummettFormula_def, forces_or]
end Clauses

/-- Persistence (heredity) of first-order Kripke forcing along accessibility `w ≤ u`. -/
theorem Forces.mono {M : IntKripkeCarrier L W} [IsIntKripke M] {α : Type u'} {n : ℕ}
    {w u : W} (hwu : w ≤ u) {v : α → M.domain w} {σ : Fin n → M.domain w}
    {φ : L.IntBoundedFormula α n} (h : M.Forces w v σ φ) :
    M.Forces u (M.trans hwu ∘ v) (M.trans hwu ∘ σ) φ := by
  induction φ generalizing w u with
  | falsum => exact h.elim
  | rel R ts =>
    rw [forces_rel] at h ⊢
    have hrel := IsIntKripke.trans_relMap hwu R (fun i ↦ M.realizeTerm w v σ (ts i)) h
    simpa [Function.comp_def, trans_realizeTerm hwu] using hrel
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hwu h.1, ih₂ hwu h.2⟩
  | or _ _ ih₁ ih₂ => exact h.imp (ih₁ hwu) (ih₂ hwu)
  | imp _ _ _ _ =>
    intro z huz hz₁
    simp only [trans_comp_trans] at hz₁ ⊢
    exact h (hwu.trans huz) hz₁
  | all _ _ =>
    intro z huz a
    simp only [trans_comp_trans]
    exact h (hwu.trans huz) a
  | ex _ ih =>
    rcases h with ⟨a, ha⟩
    refine ⟨M.trans hwu a, ?_⟩
    simpa [trans_comp_snoc] using ih hwu ha

/-- Forcing commutes with `castLE` along equal arities `m = n`. -/
theorem forces_castLE {M : IntKripkeCarrier L W} {α : Type u'} {m n : ℕ} (h : m = n)
    {h' : m ≤ n} (w : W) (v : α → M.domain w) (σ : Fin n → M.domain w)
    (φ : L.IntBoundedFormula α m) :
    M.Forces w v σ (φ.castLE h') ↔ M.Forces w v (σ ∘ Fin.cast h) φ := by
  subst h
  simp

private lemma liftAt_snoc_fn {γ : Type*} {k n' m : ℕ} (hmk : m ≤ k)
    (hEq : k + 1 + n' = k + n' + 1) (σ : Fin (k + n') → γ) (a : γ) :
    ((Fin.snoc σ a ∘ Fin.cast hEq) ∘
        fun i : Fin (k + 1) ↦ if ↑i < m then Fin.castAdd n' i else Fin.addNat i n') =
      Fin.snoc (σ ∘ fun i : Fin k ↦ if ↑i < m then Fin.castAdd n' i else Fin.addNat i n') a := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Function.comp_apply, Fin.val_last, Fin.snoc_last]
    split_ifs with hlt
    · omega
    · exact (congrArg (Fin.snoc σ a) (Fin.ext (by dsimp))).trans (Fin.snoc_last _ _)
  · simp only [Function.comp_apply, Fin.val_castSucc, Fin.snoc_castSucc]
    split_ifs <;>
    · exact (congrArg (Fin.snoc σ a) (Fin.ext (by simp))).trans (Fin.snoc_castSucc _ _ _)

/-- Forcing commutes with bound-level lifting `IntBoundedFormula.liftAt` when `m ≤ n`. -/
theorem forces_liftAt (M : IntKripkeCarrier L W) {α : Type u'} {n n' m : ℕ} (hmn : m ≤ n)
    (w : W) (v : α → M.domain w) (σ : Fin (n + n') → M.domain w)
    (φ : L.IntBoundedFormula α n) :
    M.Forces w v σ (φ.liftAt n' m) ↔
      M.Forces w v
        (σ ∘ fun i : Fin n ↦ if ↑i < m then Fin.castAdd n' i else Fin.addNat i n') φ := by
  induction φ generalizing w m with
  | falsum => simp
  | rel => simp
  | and _ _ ih₁ ih₂ => simp [ih₁ hmn, ih₂ hmn]
  | or _ _ ih₁ ih₂ => simp [ih₁ hmn, ih₂ hmn]
  | imp _ _ ih₁ ih₂ =>
    simp only [IntBoundedFormula.liftAt_imp, forces_imp]
    refine forall_congr' fun u ↦ forall_congr' fun hwu ↦ ?_
    have h1 := ih₁ hmn u (M.trans hwu ∘ v) (M.trans hwu ∘ σ)
    have h2 := ih₂ hmn u (M.trans hwu ∘ v) (M.trans hwu ∘ σ)
    rw [Function.comp_assoc] at h1 h2
    exact imp_congr h1 h2
  | @all k ψ ih =>
    have hEq : k + 1 + n' = k + n' + 1 := by rw [add_assoc, add_comm 1 n', ← add_assoc]
    simp only [IntBoundedFormula.liftAt_all, forces_all, forces_castLE hEq]
    refine forall_congr' fun u ↦ forall_congr' fun hwu ↦ forall_congr' fun a ↦ ?_
    rw [ih (hmn.trans k.le_succ) u (M.trans hwu ∘ v) _, liftAt_snoc_fn hmn hEq]
    rfl
  | @ex k ψ ih =>
    have hEq : k + 1 + n' = k + n' + 1 := by rw [add_assoc, add_comm 1 n', ← add_assoc]
    simp only [IntBoundedFormula.liftAt_ex, forces_ex, forces_castLE hEq]
    refine exists_congr fun a ↦ ?_
    rw [ih (hmn.trans k.le_succ) w v _, liftAt_snoc_fn hmn hEq]

/-- Forcing commutes with lifting by `1` at the outermost bound index `n`. -/
@[simp, grind =] theorem forces_liftAt_one_self (M : IntKripkeCarrier L W) {α : Type u'}
    {n : ℕ} (w : W) (v : α → M.domain w) (σ : Fin (n + 1) → M.domain w)
    (φ : L.IntBoundedFormula α n) :
    M.Forces w v σ (φ.liftAt 1 n) ↔ M.Forces w v (σ ∘ Fin.castSucc) φ := by
  rw [forces_liftAt M le_rfl]
  have hfn : (fun i : Fin n ↦ if ↑i < n then Fin.castAdd 1 i else Fin.addNat i 1) =
      Fin.castSucc := by
    funext i
    rw [ite_eq_left i.isLt]
    rfl
  rw [hfn]

/-- Forcing commutes with free-variable relabeling `IntBoundedFormula.relabel`. -/
@[simp, grind =] theorem forces_relabel (M : IntKripkeCarrier L W) {α : Type u'} {β : Type v'}
    {n : ℕ} (w : W) (g : α → β) (v : β → M.domain w) (σ : Fin n → M.domain w)
    (φ : L.IntBoundedFormula α n) :
    M.Forces w v σ (φ.relabel g) ↔ M.Forces w (v ∘ g) σ φ := by
  induction φ generalizing w with
  | falsum => simp
  | rel => simp [Function.comp_id]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ =>
    simp only [IntBoundedFormula.relabel_imp, forces_imp]
    refine forall_congr' fun u ↦ forall_congr' fun hwu ↦ ?_
    exact imp_congr (ih₁ u _ _) (ih₂ u _ _)
  | all _ ih =>
    simp only [IntBoundedFormula.relabel_all, forces_all]
    exact forall_congr' fun u ↦ forall_congr' fun hwu ↦ forall_congr' fun a ↦ ih u _ _
  | ex _ ih =>
    simp only [IntBoundedFormula.relabel_ex, forces_ex]
    exact exists_congr fun a ↦ ih w _ _

/-- Forcing commutes with free-variable substitution `IntBoundedFormula.subst`. -/
@[simp, grind =] theorem forces_subst {M : IntKripkeCarrier L W} [IsIntKripke M] {α : Type u'}
    {β : Type v'} {n : ℕ} (w : W) (v : β → M.domain w) (σ : Fin n → M.domain w)
    (φ : L.IntBoundedFormula α n) (f : α → L.Term β) :
    M.Forces w v σ (φ.subst f) ↔
      M.Forces w (fun a ↦ @Term.realize L (M.domain w) (M.struct w) _ v (f a)) σ φ := by
  induction φ generalizing w with
  | falsum => simp
  | rel => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ =>
    simp only [IntBoundedFormula.subst_imp, forces_imp]
    refine forall_congr' fun u ↦ forall_congr' fun hwu ↦ ?_
    have hv : (fun a ↦ @Term.realize L (M.domain u) (M.struct u) _ (M.trans hwu ∘ v) (f a)) =
        M.trans hwu ∘ fun a ↦ @Term.realize L (M.domain w) (M.struct w) _ v (f a) :=
      funext fun a ↦ (trans_realize hwu v (f a)).symm
    rw [ih₁ u _ _, ih₂ u _ _, hv]
  | all _ ih =>
    simp only [IntBoundedFormula.subst_all, forces_all]
    refine forall_congr' fun u ↦ forall_congr' fun hwu ↦ forall_congr' fun a ↦ ?_
    have hv : (fun b ↦ @Term.realize L (M.domain u) (M.struct u) _ (M.trans hwu ∘ v) (f b)) =
        M.trans hwu ∘ fun b ↦ @Term.realize L (M.domain w) (M.struct w) _ v (f b) :=
      funext fun b ↦ (trans_realize hwu v (f b)).symm
    rw [ih u _ _, hv]
  | ex _ ih =>
    simp only [IntBoundedFormula.subst_ex, forces_ex]
    exact exists_congr fun a ↦ ih w _ _

/-- Forcing commutes with single free-variable substitution `IntBoundedFormula.substFree`. -/
theorem forces_substFree {M : IntKripkeCarrier L W} [IsIntKripke M] {α : Type u'}
    [DecidableEq α] {n : ℕ} (w : W) (v : α → M.domain w) (σ : Fin n → M.domain w)
    (x : α) (t : L.Term α) (φ : L.IntBoundedFormula α n) :
    M.Forces w v σ (φ.substFree x t) ↔
      M.Forces w (Function.update v x (@Term.realize L (M.domain w) (M.struct w) _ v t)) σ φ := by
  rw [IntBoundedFormula.substFree_def, forces_subst]
  have hf : (fun y ↦ @Term.realize L (M.domain w) (M.struct w) _ v
      (if y = x then t else Term.var y)) =
      Function.update v x (@Term.realize L (M.domain w) (M.struct w) _ v t) := by
    funext y
    by_cases hy : y = x <;> simp [hy]
  rw [hf]

/-- Forcing commutes with simultaneous de Bruijn substitution `IntBoundedFormula.substBound`. -/
theorem forces_substBound {M : IntKripkeCarrier L W} [IsIntKripke M] {α : Type u'} {m n : ℕ}
    (w : W) (v : α → M.domain w) (σ : Fin m → M.domain w)
    (ρ : Fin n → L.Term (α ⊕ Fin m)) (φ : L.IntBoundedFormula α n) :
    M.Forces w v σ (φ.substBound ρ) ↔
      M.Forces w v (fun i ↦ M.realizeTerm w v σ (ρ i)) φ := by
  induction φ generalizing w m with
  | falsum => simp
  | rel => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp _ _ ih₁ ih₂ =>
    simp only [IntBoundedFormula.substBound_imp, forces_imp]
    refine forall_congr' fun u ↦ forall_congr' fun hwu ↦ ?_
    have hσ : (fun i ↦ M.realizeTerm u (M.trans hwu ∘ v) (M.trans hwu ∘ σ) (ρ i)) =
        M.trans hwu ∘ fun i ↦ M.realizeTerm w v σ (ρ i) :=
      funext fun i ↦ (trans_realizeTerm hwu v σ (ρ i)).symm
    rw [ih₁ u _ _, ih₂ u _ _, hσ]
  | @all k ψ ih =>
    simp only [IntBoundedFormula.substBound_all, forces_all]
    refine forall_congr' fun u ↦ forall_congr' fun hwu ↦ forall_congr' fun a ↦ ?_
    rw [ih u (M.trans hwu ∘ v) (Fin.snoc (M.trans hwu ∘ σ) a) _]
    have hσ : (fun i : Fin (k + 1) ↦ M.realizeTerm u (M.trans hwu ∘ v)
        (Fin.snoc (M.trans hwu ∘ σ) a)
        ((Fin.snoc (fun j : Fin k ↦ (ρ j).relabel (Sum.map id Fin.castSucc))
          (Term.var (Sum.inr (Fin.last m))) : Fin (k + 1) → L.Term (α ⊕ Fin (m + 1))) i)) =
        Fin.snoc (M.trans hwu ∘ fun j ↦ M.realizeTerm w v σ (ρ j)) a := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp
      · simp [trans_realizeTerm hwu]
    rw [hσ]
  | @ex k ψ ih =>
    simp only [IntBoundedFormula.substBound_ex, forces_ex]
    refine exists_congr fun a ↦ ?_
    rw [ih w v (Fin.snoc σ a) _]
    have hσ : (fun i : Fin (k + 1) ↦ M.realizeTerm w v (Fin.snoc σ a)
        ((Fin.snoc (fun j : Fin k ↦ (ρ j).relabel (Sum.map id Fin.castSucc))
          (Term.var (Sum.inr (Fin.last m))) : Fin (k + 1) → L.Term (α ⊕ Fin (m + 1))) i)) =
        Fin.snoc (fun j ↦ M.realizeTerm w v σ (ρ j)) a := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    rw [hσ]

private lemma substIdxVar_succ_eq_snoc {α : Type u'} {k n : ℕ} (hk : k ≤ n)
    (u : L.Term (α ⊕ Fin k)) :
    (fun i : Fin (n + 2) ↦
        IntBoundedFormula.substIdxVar (hk.trans (Nat.le_succ n)) u (.inr i)) =
      Fin.snoc (fun i : Fin (n + 1) ↦
        (IntBoundedFormula.substIdxVar hk u (.inr i)).relabel (Sum.map id Fin.castSucc))
        (Term.var (Sum.inr (Fin.last n))) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last, substIdxVar_inr]
    have h1 : ¬ (Fin.last (n + 1)).val < k := by simp; omega
    have h2 : ¬ (Fin.last (n + 1)).val = k := by simp; omega
    simp only [h1, h2, ↓reduceDIte]
    rfl
  · simp only [Fin.snoc_castSucc, substIdxVar_inr, Fin.val_castSucc]
    split_ifs with hlt heq
    · rfl
    · rw [Term.relabel_relabel]
      congr 1
      ext x
      cases x <;> rfl
    · rfl

private lemma substIdx_eq_substBound {α : Type u'} {k : ℕ} :
    ∀ {n : ℕ} (hk : k ≤ n) (φ : L.IntBoundedFormula α (n + 1)) (u : L.Term (α ⊕ Fin k)),
      φ.substIdx hk u =
        φ.substBound (fun i : Fin (n + 1) ↦ IntBoundedFormula.substIdxVar hk u (.inr i))
  | _, _, .falsum, _ => by simp
  | _, hk, .rel R ts, u => by
    simp only [IntBoundedFormula.substIdx_rel, IntBoundedFormula.substBound_rel, Term.substBound]
    congr 1
    funext i
    congr 1
    ext x
    cases x <;> rfl
  | _, hk, .and φ₁ φ₂, u => by
    simp [substIdx_eq_substBound hk φ₁ u, substIdx_eq_substBound hk φ₂ u]
  | _, hk, .or φ₁ φ₂, u => by
    simp [substIdx_eq_substBound hk φ₁ u, substIdx_eq_substBound hk φ₂ u]
  | _, hk, .imp φ₁ φ₂, u => by
    simp [substIdx_eq_substBound hk φ₁ u, substIdx_eq_substBound hk φ₂ u]
  | _, hk, .all φ, u => by
    simp only [IntBoundedFormula.substIdx_all, IntBoundedFormula.substBound_all]
    rw [substIdx_eq_substBound (hk.trans (Nat.le_succ _)) φ u, substIdxVar_succ_eq_snoc]
  | _, hk, .ex φ, u => by
    simp only [IntBoundedFormula.substIdx_ex, IntBoundedFormula.substBound_ex]
    rw [substIdx_eq_substBound (hk.trans (Nat.le_succ _)) φ u, substIdxVar_succ_eq_snoc]

/-- Forcing commutes with single-index de Bruijn substitution `IntBoundedFormula.substIdx`. -/
theorem forces_substIdx {M : IntKripkeCarrier L W} [IsIntKripke M] {α : Type u'} {k n : ℕ}
    (hk : k ≤ n) (w : W) (v : α → M.domain w) (σ : Fin n → M.domain w)
    (u : L.Term (α ⊕ Fin k)) (φ : L.IntBoundedFormula α (n + 1)) :
    M.Forces w v σ (φ.substIdx hk u) ↔
      M.Forces w v
        (Fin.insertNth ⟨k, Nat.lt_succ_of_le hk⟩
          (M.realizeTerm w v (σ ∘ Fin.castLE hk) u) σ) φ := by
  rw [substIdx_eq_substBound hk φ u, forces_substBound, realizeTerm_substIdxVar_inr]

/-- Forcing commutes with outermost bound-variable substitution `IntBoundedFormula.substLast`. -/
theorem forces_substLast {M : IntKripkeCarrier L W} [IsIntKripke M] {α : Type u'} {k : ℕ}
    (w : W) (v : α → M.domain w) (σ : Fin k → M.domain w)
    (φ : L.IntBoundedFormula α (k + 1)) (u : L.Term (α ⊕ Fin k)) :
    M.Forces w v σ (φ.substLast u) ↔
      M.Forces w v (Fin.snoc σ (M.realizeTerm w v σ u)) φ := by
  rw [IntBoundedFormula.substLast_eq_substBound, forces_substBound]
  have hfn : (fun i : Fin (k + 1) ↦ M.realizeTerm w v σ
      ((Fin.snoc (fun j : Fin k ↦ (Term.var (Sum.inr j) : L.Term (α ⊕ Fin k))) u :
        Fin (k + 1) → L.Term (α ⊕ Fin k)) i)) =
      Fin.snoc σ (M.realizeTerm w v σ u) := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  rw [hfn]

/-- Forcing commutes with opening the outermost bound variable `IntBoundedFormula.openVar`. -/
theorem forces_openVar {M : IntKripkeCarrier L W} [IsIntKripke M] {α : Type u'} {n : ℕ}
    (w : W) (v : α → M.domain w) (σ : Fin n → M.domain w) (x : α)
    (φ : L.IntBoundedFormula α (n + 1)) :
    M.Forces w v σ (φ.openVar x) ↔ M.Forces w v (Fin.snoc σ (v x)) φ := by
  rw [IntBoundedFormula.openVar_def, forces_substLast, realizeTerm_var_inl]

private lemma abstractIdx_falsum {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α) :
    (IntBoundedFormula.falsum : L.IntBoundedFormula α n).abstractIdx hk x = .falsum := rfl

private lemma abstractIdx_rel {α : Type u'} [DecidableEq α] {k n l : ℕ} (hk : k ≤ n) (x : α)
    (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
    (IntBoundedFormula.rel R ts).abstractIdx hk x =
      .rel R fun i ↦ (ts i).relabel (IntBoundedFormula.abstractIdxVar hk x) := rfl

private lemma abstractIdx_and {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α)
    (φ₁ φ₂ : L.IntBoundedFormula α n) :
    (φ₁.and φ₂).abstractIdx hk x = (φ₁.abstractIdx hk x).and (φ₂.abstractIdx hk x) := rfl

private lemma abstractIdx_or {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α)
    (φ₁ φ₂ : L.IntBoundedFormula α n) :
    (φ₁.or φ₂).abstractIdx hk x = (φ₁.abstractIdx hk x).or (φ₂.abstractIdx hk x) := rfl

private lemma abstractIdx_imp {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α)
    (φ₁ φ₂ : L.IntBoundedFormula α n) :
    (φ₁.imp φ₂).abstractIdx hk x = (φ₁.abstractIdx hk x).imp (φ₂.abstractIdx hk x) := rfl

private lemma abstractIdx_all {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α)
    (φ : L.IntBoundedFormula α (n + 1)) :
    φ.all.abstractIdx hk x = (φ.abstractIdx (hk.trans (Nat.le_succ n)) x).all := rfl

private lemma abstractIdx_ex {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α)
    (φ : L.IntBoundedFormula α (n + 1)) :
    φ.ex.abstractIdx hk x = (φ.abstractIdx (hk.trans (Nat.le_succ n)) x).ex := rfl

private lemma abstractIdxVar_inl {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x a : α) :
    IntBoundedFormula.abstractIdxVar hk x (Sum.inl a) =
      if a = x then Sum.inr ⟨k, Nat.lt_succ_of_le hk⟩ else Sum.inl a := rfl

private lemma abstractIdxVar_inr {α : Type u'} [DecidableEq α] {k n : ℕ} (hk : k ≤ n) (x : α)
    (i : Fin n) :
    IntBoundedFormula.abstractIdxVar hk x (Sum.inr i) =
      Sum.inr (Fin.succAbove ⟨k, Nat.lt_succ_of_le hk⟩ i) := by
  change (if hlt : i.val < k then Sum.inr ⟨i.val, Nat.lt_succ_of_lt (lt_of_lt_of_le hlt hk)⟩
      else Sum.inr i.succ) = Sum.inr (Fin.succAbove ⟨k, Nat.lt_succ_of_le hk⟩ i)
  split_ifs with hlt
  · have hlt' : i.castSucc < (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) := Fin.lt_def.mpr hlt
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
    rfl
  · have hle' : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) ≤ i.castSucc :=
      Fin.le_def.mpr (Nat.le_of_not_lt hlt)
    rw [Fin.succAbove_of_le_castSucc _ _ hle']

private lemma snoc_comp_succAbove {γ : Type*} {k n : ℕ} (hk : k ≤ n)
    (σ : Fin (n + 1) → γ) (a : γ) :
    Fin.snoc σ a ∘ (⟨k, Nat.lt_succ_of_le (hk.trans (Nat.le_succ n))⟩ : Fin (n + 2)).succAbove =
      Fin.snoc (σ ∘ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)).succAbove) a := by
  let idx : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  let idx' : Fin (n + 2) := ⟨k, Nat.lt_succ_of_le (hk.trans (Nat.le_succ n))⟩
  have hidx' : idx' = idx.castSucc := Fin.ext rfl
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · have hle : (⟨k, Nat.lt_succ_of_le (hk.trans (Nat.le_succ n))⟩ : Fin (n + 2)) ≤
        (Fin.last n).castSucc := Fin.le_def.mpr hk
    rw [Function.comp_apply, Fin.succAbove_of_le_castSucc _ _ hle, Fin.succ_last,
      Fin.snoc_last, Fin.snoc_last]
  · simp only [Function.comp_apply]
    rw [Fin.snoc_castSucc]
    change (Fin.snoc σ a : Fin (n + 2) → γ) (idx.castSucc.succAbove j.castSucc) =
      σ (idx.succAbove j)
    by_cases hlt : j.val < k
    · have hlt₁ : j.castSucc < idx := Fin.lt_def.mpr hlt
      have hlt₂ : j.castSucc.castSucc < idx.castSucc := Fin.lt_def.mpr hlt
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt₁, Fin.succAbove_of_castSucc_lt _ _ hlt₂,
        Fin.snoc_castSucc]
    · have hle₁ : idx ≤ j.castSucc := Fin.le_def.mpr (Nat.le_of_not_lt hlt)
      have hle₂ : idx.castSucc ≤ j.castSucc.castSucc := Fin.le_def.mpr (Nat.le_of_not_lt hlt)
      rw [Fin.succAbove_of_le_castSucc _ _ hle₁, Fin.succAbove_of_le_castSucc _ _ hle₂,
        Fin.succ_castSucc, Fin.snoc_castSucc]

private lemma forces_abstractIdx (M : IntKripkeCarrier L W) {α : Type u'} [DecidableEq α]
    {k : ℕ} :
    ∀ {n : ℕ} (hk : k ≤ n) (x : α) (w : W) (v : α → M.domain w)
      (σ : Fin (n + 1) → M.domain w) (φ : L.IntBoundedFormula α n),
      M.Forces w v σ (φ.abstractIdx hk x) ↔
        M.Forces w (Function.update v x (σ ⟨k, Nat.lt_succ_of_le hk⟩))
          (σ ∘ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)).succAbove) φ
  | _, hk, x, w, v, σ, .falsum => by simp [abstractIdx_falsum]
  | _, hk, x, w, v, σ, .rel R ts => by
    simp only [abstractIdx_rel, forces_rel, realizeTerm_def, Term.realize_relabel]
    have hcomp : Sum.elim v σ ∘ IntBoundedFormula.abstractIdxVar hk x =
        Sum.elim (Function.update v x (σ ⟨k, Nat.lt_succ_of_le hk⟩))
          (σ ∘ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (_ + 1)).succAbove) := by
      ext z
      rcases z with a | i
      · rw [Function.comp_apply, abstractIdxVar_inl]
        by_cases hax : a = x <;> simp [hax]
      · rw [Function.comp_apply, abstractIdxVar_inr]
        rfl
    rw [hcomp]
  | _, hk, x, w, v, σ, .and φ₁ φ₂ => by
    simp only [abstractIdx_and, forces_and, forces_abstractIdx M hk x w v σ φ₁,
      forces_abstractIdx M hk x w v σ φ₂]
  | _, hk, x, w, v, σ, .or φ₁ φ₂ => by
    simp only [abstractIdx_or, forces_or, forces_abstractIdx M hk x w v σ φ₁,
      forces_abstractIdx M hk x w v σ φ₂]
  | _, hk, x, w, v, σ, .imp φ₁ φ₂ => by
    simp only [abstractIdx_imp, forces_imp]
    refine forall_congr' fun u ↦ forall_congr' fun hwu ↦ ?_
    have hupd : Function.update (M.trans hwu ∘ v) x ((M.trans hwu ∘ σ) ⟨k, Nat.lt_succ_of_le hk⟩) =
        M.trans hwu ∘ Function.update v x (σ ⟨k, Nat.lt_succ_of_le hk⟩) := by
      funext a
      by_cases hax : a = x <;> simp [hax]
    have ih₁ := forces_abstractIdx M hk x u (M.trans hwu ∘ v) (M.trans hwu ∘ σ) φ₁
    have ih₂ := forces_abstractIdx M hk x u (M.trans hwu ∘ v) (M.trans hwu ∘ σ) φ₂
    rw [ih₁, ih₂, hupd]
    rfl
  | n, hk, x, w, v, σ, .all φ => by
    simp only [abstractIdx_all, forces_all]
    refine forall_congr' fun u ↦ forall_congr' fun hwu ↦ forall_congr' fun a ↦ ?_
    rw [forces_abstractIdx M (hk.trans (Nat.le_succ n)) x u (M.trans hwu ∘ v)
      (Fin.snoc (M.trans hwu ∘ σ) a) φ]
    let idx : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hval : (Fin.snoc (M.trans hwu ∘ σ) a : Fin (n + 2) → M.domain u)
        ⟨k, Nat.lt_succ_of_le (hk.trans (Nat.le_succ n))⟩ =
        M.trans hwu (σ idx) := by
      change (Fin.snoc (M.trans hwu ∘ σ) a : Fin (n + 2) → M.domain u) idx.castSucc = _
      rw [Fin.snoc_castSucc, Function.comp_apply]
    have hupd : Function.update (M.trans hwu ∘ v) x (M.trans hwu (σ idx)) =
        M.trans hwu ∘ Function.update v x (σ idx) := by
      funext b
      by_cases hbx : b = x <;> simp [hbx]
    rw [hval, hupd, snoc_comp_succAbove hk]
    rfl
  | n, hk, x, w, v, σ, .ex φ => by
    simp only [abstractIdx_ex, forces_ex]
    refine exists_congr fun a ↦ ?_
    rw [forces_abstractIdx M (hk.trans (Nat.le_succ n)) x w v (Fin.snoc σ a) φ]
    have hval : (Fin.snoc σ a : Fin (n + 2) → M.domain w)
        ⟨k, Nat.lt_succ_of_le (hk.trans (Nat.le_succ n))⟩ =
        σ ⟨k, Nat.lt_succ_of_le hk⟩ := by
      change (Fin.snoc σ a : Fin (n + 2) → M.domain w)
        (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)).castSucc = _
      rw [Fin.snoc_castSucc]
    rw [hval, snoc_comp_succAbove hk]

/-- Forcing commutes with free-variable abstraction `IntBoundedFormula.abstractVar`. -/
theorem forces_abstractVar (M : IntKripkeCarrier L W) {α : Type u'} [DecidableEq α] {n : ℕ}
    (x : α) (w : W) (v : α → M.domain w) (σ : Fin (n + 1) → M.domain w)
    (φ : L.IntBoundedFormula α n) :
    M.Forces w v σ (φ.abstractVar x) ↔
      M.Forces w (Function.update v x (σ (Fin.last n))) (σ ∘ Fin.castSucc) φ := by
  rw [IntBoundedFormula.abstractVar_def]
  have h := forces_abstractIdx M (le_rfl : n ≤ n) x w v σ φ
  have hidx : (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
  rw [hidx, Fin.succAbove_last] at h
  exact h

/-- Truth upper set of `φ : L.IntBoundedFormula α n` on the principal upset `Set.Ici w` under
pushed-forward assignments `M.trans u.2 ∘ v` and `M.trans u.2 ∘ σ`. -/
def forcingUpperSetIci (M : IntKripkeCarrier L W) [IsIntKripke M] {α : Type u'} {n : ℕ}
    (w : W) (v : α → M.domain w) (σ : Fin n → M.domain w)
    (φ : L.IntBoundedFormula α n) : UpperSet (Set.Ici w) where
  carrier := {u : Set.Ici w | M.Forces u.val (M.trans (u.property : w ≤ u.val) ∘ v)
    (M.trans (u.property : w ≤ u.val) ∘ σ) φ}
  upper' u₁ u₂ hu h := by
    have hu' : u₁.val ≤ u₂.val := hu
    have h' : M.Forces u₁.val (M.trans (u₁.property : w ≤ u₁.val) ∘ v)
        (M.trans (u₁.property : w ≤ u₁.val) ∘ σ) φ := h
    have hm := Forces.mono (M := M) hu' h'
    rw [trans_comp_trans (u₁.property : w ≤ u₁.val) hu', trans_comp_trans (u₁.property : w ≤
        u₁.val) hu'] at hm
    exact hm

/-- Definitional unfolding of `IntKripkeCarrier.forcingUpperSetIci`. -/
lemma forcingUpperSetIci_def (M : IntKripkeCarrier L W) [IsIntKripke M] {α : Type u'} {n : ℕ}
    (w : W) (v : α → M.domain w) (σ : Fin n → M.domain w) (φ : L.IntBoundedFormula α n) :
    M.forcingUpperSetIci w v σ φ =
      ⟨{u : Set.Ici w | M.Forces u.val (M.trans (u.property : w ≤ u.val) ∘ v)
          (M.trans (u.property : w ≤ u.val) ∘ σ) φ},
        (M.forcingUpperSetIci w v σ φ).upper⟩ := rfl

/-- Membership in `M.forcingUpperSetIci w v σ φ` is forcing at `u.1` under `M.trans u.2`. -/
@[simp, grind =] lemma mem_forcingUpperSetIci_iff {M : IntKripkeCarrier L W} [IsIntKripke M]
    {α : Type u'} {n : ℕ} {w : W} {v : α → M.domain w} {σ : Fin n → M.domain w}
    {φ : L.IntBoundedFormula α n} {u : Set.Ici w} :
    u ∈ M.forcingUpperSetIci w v σ φ ↔
      M.Forces u.val (M.trans (u.property : w ≤ u.val) ∘ v) (M.trans (u.property : w ≤
          u.val) ∘ σ) φ := Iff.rfl

end Forcing

/-! ### 3. Global Validity and Bound Universal Closure -/

section Validity

variable {L : Language.{u, v}} {W : Type w} [Preorder W]

/-- Global validity of `φ : L.IntBoundedFormula α n` in a Kripke carrier `M`: `φ` is forced
at every world `w : W` under every free and bound variable assignment. -/
def ValidInKripke (M : IntKripkeCarrier L W) {α : Type u'} {n : ℕ}
    (φ : L.IntBoundedFormula α n) : Prop :=
  ∀ (w : W) (v : α → M.domain w) (σ : Fin n → M.domain w), M.Forces w v σ φ

/-- Definitional unfolding of `IntKripkeCarrier.ValidInKripke`. -/
lemma validInKripke_def (M : IntKripkeCarrier L W) {α : Type u'} {n : ℕ}
    (φ : L.IntBoundedFormula α n) :
    ValidInKripke M φ =
      ∀ (w : W) (v : α → M.domain w) (σ : Fin n → M.domain w), M.Forces w v σ φ := rfl

/-- Characterization of `IntKripkeCarrier.ValidInKripke M φ`. -/
@[simp, grind =] theorem validInKripke_iff {M : IntKripkeCarrier L W} {α : Type u'} {n : ℕ}
    {φ : L.IntBoundedFormula α n} :
    ValidInKripke M φ ↔
      ∀ (w : W) (v : α → M.domain w) (σ : Fin n → M.domain w), M.Forces w v σ φ := Iff.rfl

/-- Bound universal closure preserves global validity in any Kripke carrier `M`. -/
theorem ValidInKripke.alls {M : IntKripkeCarrier L W} {α : Type u'} :
    ∀ {n : ℕ} {φ : L.IntBoundedFormula α n}, M.ValidInKripke φ → M.ValidInKripke φ.alls
  | 0, _, h => h
  | _ + 1, φ, h =>
    ValidInKripke.alls (φ := φ.all) fun _ v σ u hwu a ↦
      h u (M.trans hwu ∘ v) (Fin.snoc (M.trans hwu ∘ σ) a)

end Validity

end IntKripkeCarrier

end FirstOrder.Language

/-! ### Propositional-Embedding Forcing Bridge -/

namespace IntFormula

open FirstOrder
open FirstOrder.Language (IntKripkeCarrier IsIntKripke)

variable {L : Language.{u, v}} {W : Type w} [Preorder W]

/-- Propositional-embedding bridge on `Set.Ici w`: first-order Kripke forcing of
`χ.toFirstOrder v₀` agrees with propositional Kripke forcing on `Set.Ici w`. -/
theorem forces_toFirstOrder_ici {M : IntKripkeCarrier L W} [IsIntKripke M] {α : Type u'}
    {P : Type*} {n : ℕ} (v₀ : P → L.IntBoundedFormula α n) (w : W) (v : α → M.domain w)
    (σ : Fin n → M.domain w) (u : Set.Ici w) (χ : IntFormula P) :
    M.Forces u.val (M.trans (u.property : w ≤ u.val) ∘ v) (M.trans (u.property : w ≤ u.val) ∘ σ)
        (χ.toFirstOrder v₀) ↔
      IntFormula.Forces (fun p ↦ M.forcingUpperSetIci w v σ (v₀ p)) u χ := by
  induction χ generalizing u with
  | var p => rfl
  | bot => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp χ₁ χ₂ ih₁ ih₂ =>
    simp only [toFirstOrder_imp, IntKripkeCarrier.forces_imp, IntFormula.forces_imp,
      FirstOrder.Language.IntKripkeCarrier.trans_comp_trans]
    refine ⟨fun h z huz hz₁ ↦ (ih₂ z).mp (h (huz : u.val ≤ z.val) ((ih₁ z).mpr hz₁)),
      fun h z hwz hz₁ ↦ ?_⟩
    exact (ih₂ ⟨z, (u.property : w ≤ u.val).trans hwz⟩).mpr
      (h (hwz : u ≤ ⟨z, (u.property : w ≤ u.val).trans hwz⟩)
        ((ih₁ ⟨z, (u.property : w ≤ u.val).trans hwz⟩).mp hz₁))

/-- Propositional-embedding bridge at `w`: `M.Forces w v σ (χ.toFirstOrder v₀)` holds iff
`⟨w, le_rfl⟩` forces `χ` in the induced propositional Kripke model on `Set.Ici w`. -/
theorem forces_toFirstOrder {M : IntKripkeCarrier L W} [IsIntKripke M] {α : Type u'} {P : Type*}
    {n : ℕ} (v₀ : P → L.IntBoundedFormula α n) (w : W) (v : α → M.domain w)
    (σ : Fin n → M.domain w) (χ : IntFormula P) :
    M.Forces w v σ (χ.toFirstOrder v₀) ↔
      IntFormula.Forces (fun p ↦ M.forcingUpperSetIci w v σ (v₀ p)) ⟨w, le_rfl⟩ χ := by
  have h := forces_toFirstOrder_ici v₀ w v σ ⟨w, le_rfl⟩ χ
  rwa [FirstOrder.Language.IntKripkeCarrier.trans_comp_id,
    FirstOrder.Language.IntKripkeCarrier.trans_comp_id] at h

end IntFormula

namespace FirstOrder.Language

open FirstOrder

/-! ### 4. Kripke Soundness (`∀INT`, `∀INT + LIN`, `∀GD`, `∀CL`) -/

section Soundness

variable {L : Language.{u, v}} {W : Type w} [Preorder W]

/-- Kripke soundness of `IntBoundedFormula.Provable`: any formula derivable from `Ax` is globally
valid in every `[IsIntKripke M]` model validating `Ax`. -/
theorem IntBoundedFormula.Provable.validInKripke {M : IntKripkeCarrier L W} [IsIntKripke M]
    {α : Type u'} {Ax : Set (L.IntFormula α)}
    (hAx : ∀ θ ∈ Ax, M.ValidInKripke θ)
    {n : ℕ} {φ : L.IntBoundedFormula α n} (h : IntBoundedFormula.Provable Ax φ) :
    M.ValidInKripke φ := by
  induction h with
  | hyp hmem => exact hAx _ hmem
  | mp _ _ ih₁ ih₂ =>
    intro w v σ
    exact by simpa using ih₁ w v σ le_rfl (by simpa using ih₂ w v σ)
  | gen _ ih =>
    intro w v σ u hwu a
    exact ih u (M.trans hwu ∘ v) (Fin.snoc (M.trans hwu ∘ σ) a)
  | genFree x _ ih =>
    intro w v σ u hwu a
    rw [IntKripkeCarrier.forces_abstractVar]
    exact ih u _ _
  | weaken _ ih =>
    intro w v σ
    rw [IntKripkeCarrier.forces_liftAt_one_self]
    exact ih w v (σ ∘ Fin.castSucc)
  | propI1 a b =>
    intro w v σ u hwu ha z huz _
    simpa using IntKripkeCarrier.Forces.mono huz ha
  | propI2 a b c =>
    intro w v σ u hwu h₁ z huz h₂ y hzy hy
    have h₁' := h₁ (huz.trans hzy) (by simpa using hy)
    have h₂' := h₂ hzy (by simpa using hy)
    simpa using h₁' le_rfl (by simpa using h₂')
  | propC1 a b => intro w v σ u _ h; exact h.1
  | propC2 a b => intro w v σ u _ h; exact h.2
  | propC3 a b =>
    intro w v σ u _ ha z huz hb
    exact ⟨by simpa using IntKripkeCarrier.Forces.mono huz ha, hb⟩
  | propD1 a b => intro w v σ u _ h; exact Or.inl h
  | propD2 a b => intro w v σ u _ h; exact Or.inr h
  | propD3 a b c =>
    intro w v σ u _ h₁ z huz h₂ y hzy hor
    exact hor.elim (fun ha ↦ by simpa using h₁ (huz.trans hzy) (by simpa using ha))
      (fun hb ↦ by simpa using h₂ hzy (by simpa using hb))
  | propEFQ a => intro w v σ u _ h; exact h.elim
  | allInst a t =>
    intro w v σ u _ ha
    rw [IntKripkeCarrier.forces_substLast]
    simpa using ha le_rfl (M.realizeTerm u _ _ t)
  | allDist a b =>
    intro w v σ u _ hab z huz ha y hzy d
    simpa using hab (huz.trans hzy) d le_rfl (by simpa using ha hzy d)
  | allVac a =>
    intro w v σ u _ ha z huz d
    rw [IntKripkeCarrier.forces_liftAt_one_self]
    simpa [Fin.snoc_comp_castSucc] using IntKripkeCarrier.Forces.mono huz ha
  | allNonempty a =>
    intro w v σ u _ ha
    obtain ⟨d⟩ := IsIntKripke.nonempty_domain (M := M) u
    have hinst := ha le_rfl d
    rw [IntKripkeCarrier.forces_liftAt_one_self] at hinst
    simpa [Fin.snoc_comp_castSucc] using hinst
  | exIntro a t =>
    intro w v σ u _ ha
    rw [IntKripkeCarrier.forces_substLast] at ha
    exact ⟨M.realizeTerm u _ _ t, ha⟩
  | exElim a b =>
    intro w v σ u _ hall z huz ⟨d, hd⟩
    have himp := hall huz d le_rfl (by simpa using hd)
    rw [IntKripkeCarrier.forces_liftAt_one_self] at himp
    simpa [Fin.snoc_comp_castSucc] using himp

/-- Every `IntFOProvable` formula holds globally in every `[IsIntKripke M]` Kripke model. -/
theorem IntFOProvable.validInKripke {M : IntKripkeCarrier L W} [IsIntKripke M] {α : Type u'}
    {φ : L.IntFormula α} (h : IntFOProvable L α φ) : M.ValidInKripke φ :=
  IntBoundedFormula.Provable.validInKripke
    (fun _ hmem ↦ False.elim ((Set.mem_empty_iff_false _).mp hmem)) h

/-- On an upward-linear preorder `W`, every Dummett prelinearity formula
`(φ → ψ) ∨ (ψ → φ)` at arbitrary bound depth `n` is globally valid in any `[IsIntKripke M]`
Kripke model. -/
theorem validInKripke_dummettFormula_of_isUpwardLinear {M : IntKripkeCarrier L W} [IsIntKripke M]
    (hlin : Order.IsUpwardLinear W) {α : Type u'} {n : ℕ}
    (φ ψ : L.IntBoundedFormula α n) :
    M.ValidInKripke (IntBoundedFormula.dummettFormula φ ψ) := by
  intro w v σ
  rw [IntKripkeCarrier.forces_dummettFormula, IntKripkeCarrier.forces_imp,
    IntKripkeCarrier.forces_imp]
  by_contra hnot
  rw [not_or] at hnot
  push Not at hnot
  rcases hnot with ⟨⟨u, hwu, huφ, huψ⟩, ⟨z, hwz, hzψ, hzφ⟩⟩
  rcases hlin hwu hwz with huz | hzu
  · have hmono := IntKripkeCarrier.Forces.mono huz huφ
    simp only [IntKripkeCarrier.trans_comp_trans] at hmono
    exact hzφ hmono
  · have hmono := IntKripkeCarrier.Forces.mono hzu hzψ
    simp only [IntKripkeCarrier.trans_comp_trans] at hmono
    exact huψ hmono

/-- On an upward-linear preorder `W`, every universally closed schema in `linSchemas L α` is
globally valid in any `[IsIntKripke M]` Kripke model. -/
theorem validInKripke_linSchemas_of_isUpwardLinear {M : IntKripkeCarrier L W} [IsIntKripke M]
    (hlin : Order.IsUpwardLinear W) {α : Type u'} :
    ∀ θ ∈ linSchemas L α, M.ValidInKripke θ := by
  rintro θ hmem
  rw [mem_linSchemas_iff] at hmem
  rcases hmem with ⟨_, φ, ψ, rfl⟩
  exact (validInKripke_dummettFormula_of_isUpwardLinear hlin φ ψ).alls

/-- Soundness of `LinFOProvable` (`∀INT + LIN`) over upward-linear Kripke models. -/
theorem LinFOProvable.validInKripke_of_isUpwardLinear {M : IntKripkeCarrier L W} [IsIntKripke M]
    (hlin : Order.IsUpwardLinear W) {α : Type u'} {φ : L.IntFormula α}
    (h : LinFOProvable L α φ) : M.ValidInKripke φ :=
  IntBoundedFormula.Provable.validInKripke
    (validInKripke_linSchemas_of_isUpwardLinear hlin) h

/-- In any constant-domain Kripke model (`[IsIntKripke M] [IsConstantDomain M]`), every
constant-domain axiom `cdFormula φ ψ` at arbitrary bound depth `n` is globally valid. -/
theorem validInKripke_cdFormula_of_isConstantDomain {M : IntKripkeCarrier L W}
    [IsIntKripke M] [IsConstantDomain M] {α : Type u'} {n : ℕ}
    (φ : L.IntBoundedFormula α n) (ψ : L.IntBoundedFormula α (n + 1)) :
    M.ValidInKripke (IntBoundedFormula.cdFormula φ ψ) := by
  classical
  intro w v σ
  rw [IntBoundedFormula.cdFormula_def, IntKripkeCarrier.forces_imp]
  intro u hwu hu
  rw [IntKripkeCarrier.forces_or]
  by_cases hφ : M.Forces u (M.trans hwu ∘ v) (M.trans hwu ∘ σ) φ
  · exact Or.inl hφ
  · right
    rw [IntKripkeCarrier.forces_all]
    intro z huz a
    obtain ⟨b, rfl⟩ := IsConstantDomain.trans_surjective huz a
    have hb := hu le_rfl b
    rw [IntKripkeCarrier.forces_or] at hb
    rcases hb with hbφ | hbψ
    · rw [IntKripkeCarrier.forces_liftAt_one_self] at hbφ
      simp only [Fin.snoc_comp_castSucc, IntKripkeCarrier.trans_comp_id] at hbφ
      exact False.elim (hφ hbφ)
    · simpa [IntKripkeCarrier.trans_comp_id, IntKripkeCarrier.trans_comp_snoc] using
        IntKripkeCarrier.Forces.mono huz hbψ

/-- In any constant-domain Kripke model (`[IsIntKripke M] [IsConstantDomain M]`), every
universally closed schema in `cdSchemas L α` is globally valid. -/
theorem validInKripke_cdSchemas_of_isConstantDomain {M : IntKripkeCarrier L W}
    [IsIntKripke M] [IsConstantDomain M] {α : Type u'} :
    ∀ θ ∈ cdSchemas L α, M.ValidInKripke θ := by
  rintro θ hmem
  rw [mem_cdSchemas_iff] at hmem
  rcases hmem with ⟨_, φ, ψ, rfl⟩
  exact (validInKripke_cdFormula_of_isConstantDomain φ ψ).alls

/-- Soundness of `GdFOProvable` (`∀GD = ∀INT + LIN + CD`) over upward-linear constant-domain Kripke
models. -/
theorem GdFOProvable.validInKripke_of_isUpwardLinear_of_isConstantDomain
    {M : IntKripkeCarrier L W} [IsIntKripke M] [IsConstantDomain M]
    (hlin : Order.IsUpwardLinear W) {α : Type u'} {φ : L.IntFormula α}
    (h : GdFOProvable L α φ) : M.ValidInKripke φ := by
  refine IntBoundedFormula.Provable.validInKripke (fun θ hθ ↦ ?_) h
  rcases hθ with hlinθ | hcdθ
  · exact validInKripke_linSchemas_of_isUpwardLinear hlin θ hlinθ
  · exact validInKripke_cdSchemas_of_isConstantDomain θ hcdθ

/-- On a symmetric preorder `W`, every double-negation elimination instance `¬¬φ → φ` at arbitrary
bound depth `n` is globally valid in any `[IsIntKripke M]` Kripke model. -/
theorem validInKripke_dne_of_symm {M : IntKripkeCarrier L W} [IsIntKripke M]
    (hsym : ∀ ⦃w u : W⦄, w ≤ u → u ≤ w) {α : Type u'} {n : ℕ}
    (φ : L.IntBoundedFormula α n) :
    M.ValidInKripke (φ.neg.neg.imp φ) := by
  intro w v σ u hwu hnn
  rw [IntKripkeCarrier.forces_neg] at hnn
  have hnot := hnn le_rfl
  rw [IntKripkeCarrier.forces_neg] at hnot
  push Not at hnot
  rcases hnot with ⟨z, huz, hz⟩
  have hzu : z ≤ u := hsym huz
  have hback := IntKripkeCarrier.Forces.mono hzu hz
  simpa [IntKripkeCarrier.trans_comp_trans, IntKripkeCarrier.trans_comp_id] using hback

/-- On a symmetric preorder `W`, every universally closed schema in `dneSchemas L α` is globally
valid in any `[IsIntKripke M]` Kripke model. -/
theorem validInKripke_dneSchemas_of_symm {M : IntKripkeCarrier L W} [IsIntKripke M]
    (hsym : ∀ ⦃w u : W⦄, w ≤ u → u ≤ w) {α : Type u'} :
    ∀ θ ∈ dneSchemas L α, M.ValidInKripke θ := by
  rintro θ hmem
  rw [mem_dneSchemas_iff] at hmem
  rcases hmem with ⟨_, φ, rfl⟩
  exact (validInKripke_dne_of_symm hsym φ).alls

/-- Soundness of `ClFOProvable` (`∀CL = ∀INT + DNE`) over symmetric Kripke frames. -/
theorem ClFOProvable.validInKripke_of_symm {M : IntKripkeCarrier L W} [IsIntKripke M]
    (hsym : ∀ ⦃w u : W⦄, w ≤ u → u ≤ w) {α : Type u'} {φ : L.IntFormula α}
    (h : ClFOProvable L α φ) : M.ValidInKripke φ :=
  IntBoundedFormula.Provable.validInKripke (validInKripke_dneSchemas_of_symm hsym) h

end Soundness

/-! ### 5. Non-Vacuous Separation Witnesses -/

section Countermodels

/-- Relation symbols for the minimal countermodel language: 0-ary `p` and 1-ary `q`. -/
inductive CdCounterRel : ℕ → Type
  | p : CdCounterRel 0
  | q : CdCounterRel 1

/-- Minimal relational language with a 0-ary predicate `p` and a 1-ary predicate `Q`. -/
def cdCounterLang : Language.{0, 0} := ⟨fun _ ↦ Empty, CdCounterRel⟩

namespace cdCounterLang

/-- The 0-ary relation symbol `p` of `cdCounterLang`. -/
def p : cdCounterLang.Relations 0 := CdCounterRel.p

/-- The 1-ary relation symbol `Q` of `cdCounterLang`. -/
def Q : cdCounterLang.Relations 1 := CdCounterRel.q

end cdCounterLang

/-- World-indexed domain of the 2-world expanding-domain linear countermodel over `Bool`:
singleton `Fin 1` at `false` and `Bool` at `true`. -/
def cdCounterDomain : Bool → Type
  | false => Fin 1
  | true => Bool

/-- Transition map on `cdCounterDomain` sending `0 : Fin 1` to `false : Bool`. -/
def cdCounterTrans : ∀ {w u : Bool}, w ≤ u → cdCounterDomain w → cdCounterDomain u
  | false, false, _, x => x
  | false, true, _, _ => false
  | true, false, h, _ => absurd h (by decide)
  | true, true, _, x => x

/-- Relational `cdCounterLang`-structure on `cdCounterDomain w`: `p` holds only at `true`, while
`Q(x)` holds at `false` for `x = 0` and at `true` only for `x = false`. -/
@[instance_reducible]
def cdCounterStruct : ∀ w : Bool, cdCounterLang.Structure (cdCounterDomain w)
  | false =>
    { funMap := fun {_} f ↦ Empty.elim f
      RelMap := fun {n} R _ ↦ match n, R with
        | 0, .p => False
        | 1, .q => True }
  | true =>
    { funMap := fun {_} f ↦ Empty.elim f
      RelMap := fun {n} R xs ↦ match n, R with
        | 0, .p => True
        | 1, .q => xs 0 = false }

/-- Two-world expanding-domain linear Kripke carrier over `Bool` refuting `cdFormula`. -/
def cdCounterCarrier : IntKripkeCarrier cdCounterLang Bool where
  domain := cdCounterDomain
  struct := cdCounterStruct
  trans := cdCounterTrans

/-- `cdCounterCarrier` satisfies `IsIntKripke`. -/
instance instIsIntKripkeCdCounterCarrier : IsIntKripke cdCounterCarrier where
  nonempty_domain w := by cases w <;> exact ⟨by first | exact (0 : Fin 1) | exact false⟩
  trans_refl {w} a := by cases w <;> rfl
  trans_comp {w u v} hwu huv a := by
    cases w <;> cases u <;> cases v <;>
      first | rfl | exact absurd hwu (by decide) | exact absurd huv (by decide)
  trans_funMap {w u} _ {_} f := Empty.elim f
  trans_relMap {w u} hwu {l} R xs hrel := by
    cases w <;> cases u
    · exact hrel
    · cases R with | p => exact hrel.elim | q => rfl
    · exact absurd hwu (by decide)
    · exact hrel

/-- `Order.IsUpwardLinear Bool` holds because `Bool` is linearly ordered. -/
theorem isUpwardLinear_bool : Order.IsUpwardLinear Bool :=
  Order.isUpwardLinear_of_linearOrder

private lemma not_forces_cdCounter_cdFormula (α : Type u') :
    ¬ cdCounterCarrier.ValidInKripke
      (IntBoundedFormula.cdFormula (IntBoundedFormula.rel cdCounterLang.p Fin.elim0)
        (IntBoundedFormula.rel cdCounterLang.Q ![Term.var (Sum.inr 0)]) :
          cdCounterLang.IntFormula α) := by
  intro hvalid
  let v₀ : α → cdCounterCarrier.domain false := fun _ ↦ (0 : Fin 1)
  let σ₀ : Fin 0 → cdCounterCarrier.domain false := Fin.elim0
  have hfalse := hvalid false v₀ σ₀
  rw [IntBoundedFormula.cdFormula_def, IntKripkeCarrier.forces_imp] at hfalse
  have hant : cdCounterCarrier.Forces false (cdCounterCarrier.trans le_rfl ∘ v₀)
      (cdCounterCarrier.trans le_rfl ∘ σ₀)
      (((IntBoundedFormula.rel cdCounterLang.p Fin.elim0).liftAt 1 0).or
        (IntBoundedFormula.rel cdCounterLang.Q ![Term.var (Sum.inr 0)])).all := by
    rw [IntKripkeCarrier.forces_all]
    intro u hwu a
    rw [IntKripkeCarrier.forces_or, IntKripkeCarrier.forces_liftAt_one_self]
    cases u
    · right; trivial
    · left; trivial
  have hconc := hfalse le_rfl hant
  rw [IntKripkeCarrier.forces_or] at hconc
  rcases hconc with hp | hq
  · exact hp
  · rw [IntKripkeCarrier.forces_all] at hq
    have htrue := hq (Bool.false_le true) true
    change (true : Bool) = false at htrue
    exact Bool.false_ne_true htrue.symm

/-- Non-provability of `cdFormula` in `∀INT + LIN` (`LinFOProvable`) for arbitrary `α`. -/
theorem not_linFOProvable_cdFormula (α : Type u') :
    ¬ LinFOProvable cdCounterLang α
      (IntBoundedFormula.cdFormula (IntBoundedFormula.rel cdCounterLang.p Fin.elim0)
        (IntBoundedFormula.rel cdCounterLang.Q ![Term.var (Sum.inr 0)])) :=
  fun h ↦ not_forces_cdCounter_cdFormula α
    (h.validInKripke_of_isUpwardLinear isUpwardLinear_bool)

/-- Non-provability of `cdFormula` in `∀INT` (`IntFOProvable`) for arbitrary `α`. -/
theorem not_intFOProvable_cdFormula (α : Type u') :
    ¬ IntFOProvable cdCounterLang α
      (IntBoundedFormula.cdFormula (IntBoundedFormula.rel cdCounterLang.p Fin.elim0)
        (IntBoundedFormula.rel cdCounterLang.Q ![Term.var (Sum.inr 0)])) :=
  fun h ↦ not_linFOProvable_cdFormula α h.linFOProvable

/-- Provability of the same `cdFormula` instance in `∀GD` (`GdFOProvable`). -/
theorem gdFOProvable_cdFormula (α : Type u') :
    GdFOProvable cdCounterLang α
      (IntBoundedFormula.cdFormula (IntBoundedFormula.rel cdCounterLang.p Fin.elim0)
        (IntBoundedFormula.rel cdCounterLang.Q ![Term.var (Sum.inr 0)])) :=
  .hyp (Or.inr (cdFormula_mem_cdSchemas _ _))

private lemma fork_left_le_iff {u : Order.ForkPoset} (h : Order.ForkPoset.left ≤ u) :
    u = Order.ForkPoset.left := by
  induction u using WithBot.recBotCoe with
  | bot => exact absurd (h.trans bot_le) Order.ForkPoset.not_left_le_right
  | coe a =>
    rcases a with ⟨b, ⟨⟩⟩
    cases b
    · rfl
    · exact absurd h Order.ForkPoset.not_left_le_right

private lemma fork_right_le_iff {u : Order.ForkPoset} (h : Order.ForkPoset.right ≤ u) :
    u = Order.ForkPoset.right := by
  induction u using WithBot.recBotCoe with
  | bot => exact absurd (h.trans bot_le) Order.ForkPoset.not_right_le_left
  | coe a =>
    rcases a with ⟨b, ⟨⟩⟩
    cases b
    · exact absurd h Order.ForkPoset.not_right_le_left
    · rfl

private lemma fork_left_ne_right : Order.ForkPoset.left ≠ Order.ForkPoset.right :=
  fun h ↦ Order.ForkPoset.not_left_le_right (le_of_eq h)

/-- Relational `cdCounterLang`-structure on the constant singleton domain `Unit` over
`Order.ForkPoset`: `p` holds at `left`, while `Q` holds at `right`. -/
@[instance_reducible]
def forkCounterStruct (w : Order.ForkPoset) : cdCounterLang.Structure Unit where
  funMap := fun {_} f ↦ Empty.elim f
  RelMap := fun {n} R _ ↦ match n, R with
    | 0, .p => w = Order.ForkPoset.left
    | 1, .q => w = Order.ForkPoset.right

/-- Constant-domain non-linear Kripke carrier over `Order.ForkPoset` refuting `dummettFormula`. -/
def forkCounterCarrier : IntKripkeCarrier cdCounterLang Order.ForkPoset where
  domain _ := Unit
  struct := forkCounterStruct
  trans _ := id

/-- `forkCounterCarrier` satisfies `IsIntKripke`. -/
instance instIsIntKripkeForkCounterCarrier : IsIntKripke forkCounterCarrier where
  nonempty_domain _ := ⟨()⟩
  trans_refl _ := rfl
  trans_comp _ _ _ := rfl
  trans_funMap _ _ f := Empty.elim f
  trans_relMap {w u} hwu {_} R _ hrel := by
    cases R with
    | p =>
      change w = Order.ForkPoset.left at hrel
      change u = Order.ForkPoset.left
      exact fork_left_le_iff (hrel ▸ hwu)
    | q =>
      change w = Order.ForkPoset.right at hrel
      change u = Order.ForkPoset.right
      exact fork_right_le_iff (hrel ▸ hwu)

/-- `forkCounterCarrier` satisfies `IsConstantDomain`. -/
instance instIsConstantDomainForkCounterCarrier : IsConstantDomain forkCounterCarrier where
  trans_surjective _ _ _ := Function.surjective_id

private lemma not_forces_forkCounter_dummett (α : Type u') :
    ¬ forkCounterCarrier.ValidInKripke
      (IntBoundedFormula.dummettFormula (IntBoundedFormula.rel cdCounterLang.p Fin.elim0)
        (IntBoundedFormula.rel cdCounterLang.Q ![Term.var (Sum.inr 0)]).ex :
          cdCounterLang.IntFormula α) := by
  intro hvalid
  let v₀ : α → forkCounterCarrier.domain Order.ForkPoset.root := fun _ ↦ ()
  let σ₀ : Fin 0 → forkCounterCarrier.domain Order.ForkPoset.root := Fin.elim0
  have hroot := hvalid Order.ForkPoset.root v₀ σ₀
  rw [IntKripkeCarrier.forces_dummettFormula, IntKripkeCarrier.forces_imp,
    IntKripkeCarrier.forces_imp] at hroot
  rcases hroot with hpq | hqp
  · have hq := hpq (Order.ForkPoset.root_le Order.ForkPoset.left) rfl
    rw [IntKripkeCarrier.forces_ex] at hq
    rcases hq with ⟨_, hright⟩
    exact fork_left_ne_right hright
  · have hq : forkCounterCarrier.Forces Order.ForkPoset.right
        (forkCounterCarrier.trans (Order.ForkPoset.root_le Order.ForkPoset.right) ∘ v₀)
        (forkCounterCarrier.trans (Order.ForkPoset.root_le Order.ForkPoset.right) ∘ σ₀)
        (IntBoundedFormula.rel cdCounterLang.Q ![Term.var (Sum.inr 0)]).ex := by
      rw [IntKripkeCarrier.forces_ex]
      exact ⟨(), rfl⟩
    have hp := hqp (Order.ForkPoset.root_le Order.ForkPoset.right) hq
    exact fork_left_ne_right hp.symm

/-- Non-provability of `dummettFormula` from `cdSchemas` (`∀INT + CD`) for arbitrary `α`. -/
theorem not_provable_cdSchemas_dummett (α : Type u') :
    ¬ IntBoundedFormula.Provable (cdSchemas cdCounterLang α)
      (IntBoundedFormula.dummettFormula (IntBoundedFormula.rel cdCounterLang.p Fin.elim0)
        (IntBoundedFormula.rel cdCounterLang.Q ![Term.var (Sum.inr 0)]).ex :
          cdCounterLang.IntFormula α) :=
  fun h ↦ not_forces_forkCounter_dummett α
    (IntBoundedFormula.Provable.validInKripke validInKripke_cdSchemas_of_isConstantDomain h)

/-- Non-provability of `dummettFormula` in `∀INT` (`IntFOProvable`) for arbitrary `α`. -/
theorem not_intFOProvable_dummett (α : Type u') :
    ¬ IntFOProvable cdCounterLang α
      (IntBoundedFormula.dummettFormula (IntBoundedFormula.rel cdCounterLang.p Fin.elim0)
        (IntBoundedFormula.rel cdCounterLang.Q ![Term.var (Sum.inr 0)]).ex :
          cdCounterLang.IntFormula α) :=
  fun h ↦ not_provable_cdSchemas_dummett α (h.mono (Set.empty_subset _))

/-- Provability of the same `dummettFormula` instance in `∀INT + LIN` (`LinFOProvable`). -/
theorem linFOProvable_dummett (α : Type u') :
    LinFOProvable cdCounterLang α
      (IntBoundedFormula.dummettFormula (IntBoundedFormula.rel cdCounterLang.p Fin.elim0)
        (IntBoundedFormula.rel cdCounterLang.Q ![Term.var (Sum.inr 0)]).ex :
          cdCounterLang.IntFormula α) :=
  .hyp (dummettFormula_mem_linSchemas _ _)

/-- Relational `cdCounterLang`-structure on the constant singleton domain `Unit` over the
two-world chain `Bool`: `p` holds only at `true`, while `Q` is everywhere false. -/
@[instance_reducible]
def dneCounterStruct (w : Bool) : cdCounterLang.Structure Unit where
  funMap := fun {_} f ↦ Empty.elim f
  RelMap := fun {n} R _ ↦ match n, R with
    | 0, .p => w = true
    | 1, .q => False

/-- Two-world constant-domain linear Kripke carrier over `Bool` refuting double-negation
elimination `¬¬p → p`. -/
def dneCounterCarrier : IntKripkeCarrier cdCounterLang Bool where
  domain _ := Unit
  struct := dneCounterStruct
  trans _ := id

/-- `dneCounterCarrier` satisfies `IsIntKripke`. -/
instance instIsIntKripkeDneCounterCarrier : IsIntKripke dneCounterCarrier where
  nonempty_domain _ := ⟨()⟩
  trans_refl _ := rfl
  trans_comp _ _ _ := rfl
  trans_funMap _ _ f := Empty.elim f
  trans_relMap {w u} hwu {_} R _ hrel := by
    cases R with
    | p =>
      change w = true at hrel
      change u = true
      subst hrel
      cases u
      · exact absurd hwu (by decide)
      · rfl
    | q => exact hrel.elim

/-- `dneCounterCarrier` satisfies `IsConstantDomain`. -/
instance instIsConstantDomainDneCounterCarrier : IsConstantDomain dneCounterCarrier where
  trans_surjective _ _ _ := Function.surjective_id

private lemma not_forces_dneCounter_dne (α : Type u') :
    ¬ dneCounterCarrier.ValidInKripke
      (((IntBoundedFormula.rel cdCounterLang.p Fin.elim0).neg.neg.imp
        (IntBoundedFormula.rel cdCounterLang.p Fin.elim0)) : cdCounterLang.IntFormula α) := by
  intro hvalid
  let v₀ : α → dneCounterCarrier.domain false := fun _ ↦ ()
  let σ₀ : Fin 0 → dneCounterCarrier.domain false := Fin.elim0
  have hfalse := hvalid false v₀ σ₀
  rw [IntKripkeCarrier.forces_imp] at hfalse
  have hnn : dneCounterCarrier.Forces false (dneCounterCarrier.trans le_rfl ∘ v₀)
      (dneCounterCarrier.trans le_rfl ∘ σ₀)
      (IntBoundedFormula.rel cdCounterLang.p Fin.elim0).neg.neg := by
    rw [IntKripkeCarrier.forces_neg]
    intro u _ hnu
    rw [IntKripkeCarrier.forces_neg] at hnu
    exact hnu (Bool.le_true u) rfl
  have hp := hfalse le_rfl hnn
  exact Bool.false_ne_true hp

/-- Non-provability of double-negation elimination `¬¬p → p` in `∀GD` (`GdFOProvable`) for
arbitrary `α`. -/
theorem not_gdFOProvable_dne (α : Type u') :
    ¬ GdFOProvable cdCounterLang α
      ((IntBoundedFormula.rel cdCounterLang.p Fin.elim0).neg.neg.imp
        (IntBoundedFormula.rel cdCounterLang.p Fin.elim0)) :=
  fun h ↦ not_forces_dneCounter_dne α
    (h.validInKripke_of_isUpwardLinear_of_isConstantDomain isUpwardLinear_bool)

/-- Provability of `¬¬p → p` in `∀CL` (`ClFOProvable`) for arbitrary `α`. -/
theorem clFOProvable_dne (α : Type u') :
    ClFOProvable cdCounterLang α
      ((IntBoundedFormula.rel cdCounterLang.p Fin.elim0).neg.neg.imp
        (IntBoundedFormula.rel cdCounterLang.p Fin.elim0)) :=
  .hyp (dne_mem_dneSchemas _)

end Countermodels

end FirstOrder.Language
