module

public import PaperLib.Logic.Modal.Correspondence

/-!
# Syntactic Substitutions and Scott–Montague Neighborhood Semantics

Simultaneous variable substitutions, propositional tautologies, Scott–Montague neighborhood
semantics over neighborhood functions `N : W → Set (Set W)`, the augmented relational Kripke
neighborhood bridge `SetRel.toNbhd`, and neighborhood bounded morphisms over an arbitrary
propositional variable type $K$.

## Main declarations

- `ModalFormula.biff`, `ModalFormula.varList`, `ModalFormula.mapVar`, `ModalFormula.bindVar`,
  `ModalFormula.evalProp`, `ModalFormula.IsPropTautology`.
- `ModalFormula.smTruthSet`, `ModalFormula.SmSatisfies`, `ModalFormula.SmValidInModel`,
  `ModalFormula.SmValidOnFrame`, `ModalFormula.SmValid`.
- `SetRel.toNbhd`, `ModalFormula.smTruthSet_toNbhd`, `ModalFormula.smValidOnFrame_toNbhd`.
- `ModalFormula.IsNbhdBoundedMorphism`, `ModalFormula.isNbhdBoundedMorphism_toNbhd`,
  `ModalFormula.IsNbhdBoundedMorphism.preimage_smTruthSet`,
  `ModalFormula.IsNbhdBoundedMorphism.smSatisfies_iff`.

## References

* Chellas, B. F. (1980), Modal Logic: An Introduction, Cambridge University Press — classical
  modal logic E, congruence rules, neighborhood semantics, and canonical completeness.
* Pacuit, E. (2017), Neighborhood Semantics for Modal Logic, Springer — Scott-Montague
  neighborhood semantics, bounded morphisms, and canonical neighborhood completeness.
* Scott, D. (1970), Advice on Modal Logic & Montague, R. (1970), Universal Grammar —
  foundational papers for Scott-Montague neighborhood semantics.
* Chagrov, A. & Zakharyaschev, M. (1997), Modal Logic, Oxford University Press — lattices of
  modal logic extensions and Lindenbaum/coatom properties.
* Adrian Soncodi, *Automorphisms of the Lattice of Classical Modal Logics*, arXiv:2103.12709
  (2021) (source licensed under CC BY 4.0).
-/

public section

section SyntacticOperations
universe u u₁ u₂ u₃ w
namespace ModalFormula
variable {K : Type u} {K₁ : Type u₁} {K₂ : Type u₂} {K₃ : Type u₃} {W : Type w}

/-- Material bi-implication $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land
(\psi \to \varphi)$. -/
@[expose] def biff (φ ψ : ModalFormula K) : ModalFormula K := (φ.imp ψ).and (ψ.imp φ)

lemma biff_def (φ ψ : ModalFormula K) : φ.biff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Relational Kripke satisfaction clause for material bi-implication `ModalFormula.biff`. -/
@[simp, grind =] theorem satisfies_biff {R : SetRel W W} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    (φ.biff ψ).Satisfies R V w ↔ (φ.Satisfies R V w ↔ ψ.Satisfies R V w) := by
  simp only [biff_def, satisfies_and, satisfies_imp]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun h ↦ ⟨h.mp, h.mpr⟩⟩

/-- Modal depth of $\varphi \leftrightarrow \psi$ equals
$\max(\mathrm{md}(\varphi), \mathrm{md}(\psi))$. -/
@[simp, grind =] theorem modalDepth_biff (φ ψ : ModalFormula K) :
    (φ.biff ψ).modalDepth = max φ.modalDepth ψ.modalDepth := by
  rw [biff_def]; simp [Nat.max_comm]

/-- Ordered list of propositional variable occurrences in a modal formula (without equality
assumptions on $K$). -/
@[expose] def varList : ModalFormula K → List K
  | .var k => [k] | .top => [] | .bot => []
  | .and φ ψ => φ.varList ++ ψ.varList | .or φ ψ => φ.varList ++ ψ.varList
  | .neg φ => φ.varList | .box φ => φ.varList | .dia φ => φ.varList

lemma varList_def (φ : ModalFormula K) :
    φ.varList = match φ with
      | .var k => [k] | .top => [] | .bot => []
      | .and ψ χ => ψ.varList ++ χ.varList | .or ψ χ => ψ.varList ++ χ.varList
      | .neg ψ => ψ.varList | .box ψ => ψ.varList | .dia ψ => ψ.varList := by cases φ <;> rfl

@[simp, grind =] theorem varList_var (k : K) : (var k).varList = [k] := rfl

@[simp, grind =] theorem varList_top : (top : ModalFormula K).varList = [] := rfl

@[simp, grind =] theorem varList_bot : (bot : ModalFormula K).varList = [] := rfl

@[simp, grind =] theorem varList_and (φ ψ : ModalFormula K) :
    (φ.and ψ).varList = φ.varList ++ ψ.varList := rfl

@[simp, grind =] theorem varList_or (φ ψ : ModalFormula K) :
    (φ.or ψ).varList = φ.varList ++ ψ.varList := rfl

@[simp, grind =] theorem varList_neg (φ : ModalFormula K) : φ.neg.varList = φ.varList := rfl

@[simp, grind =] theorem varList_box (φ : ModalFormula K) : φ.box.varList = φ.varList := rfl

@[simp, grind =] theorem varList_dia (φ : ModalFormula K) : φ.dia.varList = φ.varList := rfl

@[simp, grind =] theorem varList_imp (φ ψ : ModalFormula K) :
    (φ.imp ψ).varList = φ.varList ++ ψ.varList := rfl

@[simp, grind =] theorem varList_biff (φ ψ : ModalFormula K) :
    (φ.biff ψ).varList = (φ.varList ++ ψ.varList) ++ (ψ.varList ++ φ.varList) := rfl

/-- Membership in the variable list of `ModalFormula.conjList`. -/
@[simp, grind =] theorem mem_varList_conjList {k : K} {l : List (ModalFormula K)} :
    k ∈ (conjList l).varList ↔ ∃ φ ∈ l, k ∈ φ.varList := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Membership in the variable list of `ModalFormula.disjList`. -/
@[simp, grind =] theorem mem_varList_disjList {k : K} {l : List (ModalFormula K)} :
    k ∈ (disjList l).varList ↔ ∃ φ ∈ l, k ∈ φ.varList := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- Functorial renaming of propositional variables along $f : K_1 \to K_2$. -/
@[expose] def mapVar (f : K₁ → K₂) : ModalFormula K₁ → ModalFormula K₂
  | .var k => .var (f k) | .top => .top | .bot => .bot
  | .and φ ψ => .and (φ.mapVar f) (ψ.mapVar f) | .or φ ψ => .or (φ.mapVar f) (ψ.mapVar f)
  | .neg φ => .neg (φ.mapVar f) | .box φ => .box (φ.mapVar f) | .dia φ => .dia (φ.mapVar f)

lemma mapVar_def (f : K₁ → K₂) (φ : ModalFormula K₁) :
    φ.mapVar f = match φ with
      | .var k => .var (f k) | .top => .top | .bot => .bot
      | .and ψ χ => .and (ψ.mapVar f) (χ.mapVar f) | .or ψ χ => .or (ψ.mapVar f) (χ.mapVar f)
      | .neg ψ => .neg (ψ.mapVar f) | .box ψ => .box (ψ.mapVar f)
      | .dia ψ => .dia (ψ.mapVar f) := by cases φ <;> rfl

@[simp, grind =] theorem mapVar_var (f : K₁ → K₂) (k : K₁) :
    (var k).mapVar f = .var (f k) := rfl

@[simp, grind =] theorem mapVar_top (f : K₁ → K₂) : (top : ModalFormula K₁).mapVar f = .top := rfl

@[simp, grind =] theorem mapVar_bot (f : K₁ → K₂) : (bot : ModalFormula K₁).mapVar f = .bot := rfl

@[simp, grind =] theorem mapVar_and (f : K₁ → K₂) (φ ψ : ModalFormula K₁) :
    (φ.and ψ).mapVar f = (φ.mapVar f).and (ψ.mapVar f) := rfl

@[simp, grind =] theorem mapVar_or (f : K₁ → K₂) (φ ψ : ModalFormula K₁) :
    (φ.or ψ).mapVar f = (φ.mapVar f).or (ψ.mapVar f) := rfl

@[simp, grind =] theorem mapVar_neg (f : K₁ → K₂) (φ : ModalFormula K₁) :
    φ.neg.mapVar f = (φ.mapVar f).neg := rfl

@[simp, grind =] theorem mapVar_box (f : K₁ → K₂) (φ : ModalFormula K₁) :
    φ.box.mapVar f = (φ.mapVar f).box := rfl

@[simp, grind =] theorem mapVar_dia (f : K₁ → K₂) (φ : ModalFormula K₁) :
    φ.dia.mapVar f = (φ.mapVar f).dia := rfl

/-- Variable renaming along `id` fixes every modal formula. -/
@[simp, grind =] theorem mapVar_id (φ : ModalFormula K) : φ.mapVar id = φ := by
  induction φ <;> simp_all

/-- Variable renaming composes functorially. -/
@[simp, grind =] theorem mapVar_comp (f : K₁ → K₂) (g : K₂ → K₃) (φ : ModalFormula K₁) :
    (φ.mapVar f).mapVar g = φ.mapVar (g ∘ f) := by induction φ <;> simp_all

@[simp, grind =] theorem mapVar_imp (f : K₁ → K₂) (φ ψ : ModalFormula K₁) :
    (φ.imp ψ).mapVar f = (φ.mapVar f).imp (ψ.mapVar f) := rfl

@[simp, grind =] theorem mapVar_biff (f : K₁ → K₂) (φ ψ : ModalFormula K₁) :
    (φ.biff ψ).mapVar f = (φ.mapVar f).biff (ψ.mapVar f) := rfl

/-- Variable renaming preserves modal depth. -/
@[simp, grind =] theorem modalDepth_mapVar (f : K₁ → K₂) (φ : ModalFormula K₁) :
    (φ.mapVar f).modalDepth = φ.modalDepth := by induction φ <;> simp_all

/-- Variable list of a renamed modal formula equals the mapped variable list. -/
@[simp, grind =] theorem varList_mapVar (f : K₁ → K₂) (φ : ModalFormula K₁) :
    (φ.mapVar f).varList = φ.varList.map f := by induction φ <;> simp_all

/-- Simultaneous substitution $\varphi[p_k \mapsto \sigma(k)]$ of modal formulas for variables. -/
@[expose] def bindVar (σ : K₁ → ModalFormula K₂) : ModalFormula K₁ → ModalFormula K₂
  | .var k => σ k | .top => .top | .bot => .bot
  | .and φ ψ => .and (φ.bindVar σ) (ψ.bindVar σ) | .or φ ψ => .or (φ.bindVar σ) (ψ.bindVar σ)
  | .neg φ => .neg (φ.bindVar σ) | .box φ => .box (φ.bindVar σ) | .dia φ => .dia (φ.bindVar σ)

lemma bindVar_def (σ : K₁ → ModalFormula K₂) (φ : ModalFormula K₁) :
    φ.bindVar σ = match φ with
      | .var k => σ k | .top => .top | .bot => .bot
      | .and ψ χ => .and (ψ.bindVar σ) (χ.bindVar σ) | .or ψ χ => .or (ψ.bindVar σ) (χ.bindVar σ)
      | .neg ψ => .neg (ψ.bindVar σ) | .box ψ => .box (ψ.bindVar σ)
      | .dia ψ => .dia (ψ.bindVar σ) := by cases φ <;> rfl

@[simp, grind =] theorem bindVar_var (σ : K₁ → ModalFormula K₂) (k : K₁) :
    (var k).bindVar σ = σ k := rfl

@[simp, grind =] theorem bindVar_top (σ : K₁ → ModalFormula K₂) :
    (top : ModalFormula K₁).bindVar σ = .top := rfl

@[simp, grind =] theorem bindVar_bot (σ : K₁ → ModalFormula K₂) :
    (bot : ModalFormula K₁).bindVar σ = .bot := rfl

@[simp, grind =] theorem bindVar_and (σ : K₁ → ModalFormula K₂) (φ ψ : ModalFormula K₁) :
    (φ.and ψ).bindVar σ = (φ.bindVar σ).and (ψ.bindVar σ) := rfl

@[simp, grind =] theorem bindVar_or (σ : K₁ → ModalFormula K₂) (φ ψ : ModalFormula K₁) :
    (φ.or ψ).bindVar σ = (φ.bindVar σ).or (ψ.bindVar σ) := rfl

@[simp, grind =] theorem bindVar_neg (σ : K₁ → ModalFormula K₂) (φ : ModalFormula K₁) :
    φ.neg.bindVar σ = (φ.bindVar σ).neg := rfl

@[simp, grind =] theorem bindVar_box (σ : K₁ → ModalFormula K₂) (φ : ModalFormula K₁) :
    φ.box.bindVar σ = (φ.bindVar σ).box := rfl

@[simp, grind =] theorem bindVar_dia (σ : K₁ → ModalFormula K₂) (φ : ModalFormula K₁) :
    φ.dia.bindVar σ = (φ.bindVar σ).dia := rfl

/-- Substituting every variable by itself fixes any modal formula. -/
@[simp, grind =] theorem bindVar_var_left (φ : ModalFormula K) :
    φ.bindVar ModalFormula.var = φ := by induction φ <;> simp_all

/-- Kleisli associativity of simultaneous substitution `ModalFormula.bindVar`. -/
@[simp, grind =] theorem bindVar_comp (σ : K₁ → ModalFormula K₂) (τ : K₂ → ModalFormula K₃)
    (φ : ModalFormula K₁) :
    (φ.bindVar σ).bindVar τ = φ.bindVar (fun k ↦ (σ k).bindVar τ) := by induction φ <;> simp_all

/-- Substituting renamed variables coincides with `ModalFormula.mapVar`. -/
theorem bindVar_eq_mapVar (f : K₁ → K₂) (φ : ModalFormula K₁) :
    φ.bindVar (fun k ↦ .var (f k)) = φ.mapVar f := by induction φ <;> simp_all

@[simp, grind =] theorem bindVar_imp (σ : K₁ → ModalFormula K₂) (φ ψ : ModalFormula K₁) :
    (φ.imp ψ).bindVar σ = (φ.bindVar σ).imp (ψ.bindVar σ) := rfl

@[simp, grind =] theorem bindVar_biff (σ : K₁ → ModalFormula K₂) (φ ψ : ModalFormula K₁) :
    (φ.biff ψ).bindVar σ = (φ.bindVar σ).biff (ψ.bindVar σ) := rfl

/-- Simultaneous substitution commutes with `ModalFormula.conjList`. -/
@[simp, grind =] theorem bindVar_conjList (σ : K₁ → ModalFormula K₂)
    (l : List (ModalFormula K₁)) : (conjList l).bindVar σ = conjList (l.map (bindVar σ)) := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

/-- Simultaneous substitution commutes with `ModalFormula.disjList`. -/
@[simp, grind =] theorem bindVar_disjList (σ : K₁ → ModalFormula K₂)
    (l : List (ModalFormula K₁)) : (disjList l).bindVar σ = disjList (l.map (bindVar σ)) := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]

/-- Simultaneous substitution depends only on values of $\sigma$ at variables in `φ.varList`. -/
theorem bindVar_congr {σ₁ σ₂ : K₁ → ModalFormula K₂} {φ : ModalFormula K₁}
    (h : ∀ k ∈ φ.varList, σ₁ k = σ₂ k) : φ.bindVar σ₁ = φ.bindVar σ₂ := by
  induction φ with
  | var k => exact h k (List.mem_singleton.mpr rfl)
  | top | bot => rfl
  | and _ _ ih₁ ih₂ =>
    exact congrArg₂ ModalFormula.and (ih₁ fun k hk ↦ h k (List.mem_append_left _ hk))
      (ih₂ fun k hk ↦ h k (List.mem_append_right _ hk))
  | or _ _ ih₁ ih₂ =>
    exact congrArg₂ ModalFormula.or (ih₁ fun k hk ↦ h k (List.mem_append_left _ hk))
      (ih₂ fun k hk ↦ h k (List.mem_append_right _ hk))
  | neg _ ih | box _ ih | dia _ ih => exact congrArg _ (ih h)

/-- Modal depth bound under simultaneous substitution: if $\mathrm{md}(\sigma(k)) \le d$ for all
$k \in \mathrm{vars}(\varphi)$, then $\mathrm{md}(\varphi[\sigma]) \le \mathrm{md}(\varphi) + d$. -/
theorem modalDepth_bindVar_le {σ : K₁ → ModalFormula K₂} {φ : ModalFormula K₁} {d : ℕ}
    (hd : ∀ k ∈ φ.varList, (σ k).modalDepth ≤ d) :
    (φ.bindVar σ).modalDepth ≤ φ.modalDepth + d := by
  induction φ with
  | var k => simpa using hd k (List.mem_singleton.mpr rfl)
  | top | bot => exact Nat.zero_le _
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    have h₁ := ih₁ fun k hk ↦ hd k (List.mem_append_left _ hk)
    have h₂ := ih₂ fun k hk ↦ hd k (List.mem_append_right _ hk)
    dsimp; omega
  | neg _ ih => exact ih hd
  | box _ ih | dia _ ih => have hψ := ih hd; dsimp; omega

/-- Variable occurrence characterization for `ModalFormula.bindVar`. -/
@[simp, grind =] theorem mem_varList_bindVar {σ : K₁ → ModalFormula K₂} {φ : ModalFormula K₁}
    {k₂ : K₂} : k₂ ∈ (φ.bindVar σ).varList ↔ ∃ k₁ ∈ φ.varList, k₂ ∈ (σ k₁).varList := by
  induction φ with
  | var _ | top | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    simp only [bindVar_and, bindVar_or, varList_and, varList_or, List.mem_append, ih₁, ih₂]
    exact ⟨fun h ↦ h.elim (fun ⟨k, hk, hσ⟩ ↦ ⟨k, Or.inl hk, hσ⟩)
      (fun ⟨k, hk, hσ⟩ ↦ ⟨k, Or.inr hk, hσ⟩),
      fun ⟨k, hk, hσ⟩ ↦ hk.elim (fun h₁ ↦ Or.inl ⟨k, h₁, hσ⟩) (fun h₂ ↦ Or.inr ⟨k, h₂, hσ⟩)⟩
  | neg _ ih | box _ ih | dia _ ih => exact ih

/-- Truth-table propositional evaluation treating propositional variables $p_k$ and modalized
formulas $\Box\psi, \Diamond\psi$ as truth-functional Boolean atoms. -/
@[expose] def evalProp (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool) :
    ModalFormula K → Bool
  | .var k => vVar k | .top => true | .bot => false
  | .and φ ψ => φ.evalProp vVar vBox vDia && ψ.evalProp vVar vBox vDia
  | .or φ ψ => φ.evalProp vVar vBox vDia || ψ.evalProp vVar vBox vDia
  | .neg φ => !(φ.evalProp vVar vBox vDia) | .box φ => vBox φ | .dia φ => vDia φ

lemma evalProp_def (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool) (φ : ModalFormula K) :
    φ.evalProp vVar vBox vDia = match φ with
      | .var k => vVar k | .top => true | .bot => false
      | .and ψ χ => ψ.evalProp vVar vBox vDia && χ.evalProp vVar vBox vDia
      | .or ψ χ => ψ.evalProp vVar vBox vDia || χ.evalProp vVar vBox vDia
      | .neg ψ => !(ψ.evalProp vVar vBox vDia) | .box ψ => vBox ψ | .dia ψ => vDia ψ := by
  cases φ <;> rfl

@[simp, grind =] theorem evalProp_var (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool)
    (k : K) : (var k).evalProp vVar vBox vDia = vVar k := rfl

@[simp, grind =] theorem evalProp_top (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool) :
    (top : ModalFormula K).evalProp vVar vBox vDia = true := rfl

@[simp, grind =] theorem evalProp_bot (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool) :
    (bot : ModalFormula K).evalProp vVar vBox vDia = false := rfl

@[simp, grind =] theorem evalProp_and (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool)
    (φ ψ : ModalFormula K) :
    (φ.and ψ).evalProp vVar vBox vDia =
      (φ.evalProp vVar vBox vDia && ψ.evalProp vVar vBox vDia) := rfl

@[simp, grind =] theorem evalProp_or (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool)
    (φ ψ : ModalFormula K) :
    (φ.or ψ).evalProp vVar vBox vDia =
      (φ.evalProp vVar vBox vDia || ψ.evalProp vVar vBox vDia) := rfl

@[simp, grind =] theorem evalProp_neg (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool)
    (φ : ModalFormula K) :
    φ.neg.evalProp vVar vBox vDia = !(φ.evalProp vVar vBox vDia) := rfl

@[simp, grind =] theorem evalProp_box (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool)
    (φ : ModalFormula K) : φ.box.evalProp vVar vBox vDia = vBox φ := rfl

@[simp, grind =] theorem evalProp_dia (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool)
    (φ : ModalFormula K) : φ.dia.evalProp vVar vBox vDia = vDia φ := rfl

@[simp, grind =] theorem evalProp_imp (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool)
    (φ ψ : ModalFormula K) : (φ.imp ψ).evalProp vVar vBox vDia =
      (!(φ.evalProp vVar vBox vDia) || ψ.evalProp vVar vBox vDia) := rfl

@[simp, grind =] theorem evalProp_biff (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool)
    (φ ψ : ModalFormula K) : (φ.biff ψ).evalProp vVar vBox vDia =
      (φ.evalProp vVar vBox vDia == ψ.evalProp vVar vBox vDia) := by
  simp only [biff_def, evalProp_and, evalProp_imp]
  cases φ.evalProp vVar vBox vDia <;> cases ψ.evalProp vVar vBox vDia <;> rfl

/-- Propositional truth-table evaluation of a substituted formula `φ.bindVar σ`. -/
@[simp, grind =] theorem evalProp_bindVar (vVar : K₂ → Bool) (vBox vDia : ModalFormula K₂ → Bool)
    (σ : K₁ → ModalFormula K₂) (φ : ModalFormula K₁) :
    (φ.bindVar σ).evalProp vVar vBox vDia =
      φ.evalProp (fun k ↦ (σ k).evalProp vVar vBox vDia)
        (fun ψ ↦ vBox (ψ.bindVar σ)) (fun ψ ↦ vDia (ψ.bindVar σ)) := by induction φ <;> simp_all

/-- A modal formula $\varphi$ is a *propositional tautology* if it evaluates to `true` under every
Boolean assignment to propositional variables and modalized subformulas. -/
@[expose] def IsPropTautology (φ : ModalFormula K) : Prop :=
  ∀ (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool), φ.evalProp vVar vBox vDia = true

lemma isPropTautology_def (φ : ModalFormula K) :
    φ.IsPropTautology =
      ∀ (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool), φ.evalProp vVar vBox vDia = true :=
  rfl

@[simp, grind =] theorem isPropTautology_iff {φ : ModalFormula K} :
    φ.IsPropTautology ↔
      ∀ (vVar : K → Bool) (vBox vDia : ModalFormula K → Bool), φ.evalProp vVar vBox vDia = true :=
  Iff.rfl

/-- Propositional tautologies are closed under modus ponens. -/
theorem IsPropTautology.mp {φ ψ : ModalFormula K} (himp : (φ.imp ψ).IsPropTautology)
    (hφ : φ.IsPropTautology) : ψ.IsPropTautology := fun a b c ↦ by
  have h₁ := himp a b c; rw [evalProp_imp, hφ a b c] at h₁; exact h₁

/-- Propositional tautologies are closed under arbitrary simultaneous substitutions. -/
theorem IsPropTautology.bindVar {φ : ModalFormula K₁} (hφ : φ.IsPropTautology)
    (σ : K₁ → ModalFormula K₂) : (φ.bindVar σ).IsPropTautology :=
  fun a b c ↦ (evalProp_bindVar a b c σ φ).trans (hφ _ _ _)

end ModalFormula
end SyntacticOperations

section NeighborhoodSemantics
universe u u₁ u₂ w w₁ w₂ w₃
namespace ModalFormula
variable {K : Type u} {K₁ : Type u₁} {K₂ : Type u₂}
variable {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type w₃}

/-- Scott–Montague neighborhood truth set $\llbracket \varphi \rrbracket^{\mathrm{sm}}_{N, V}$ of a
modal formula $\varphi$ under neighborhood system `N : W → Set (Set W)` and valuation
`V : K → Set W`. -/
@[expose] def smTruthSet (N : W → Set (Set W)) (V : K → Set W) : ModalFormula K → Set W
  | .var k => V k | .top => Set.univ | .bot => ∅
  | .and φ ψ => smTruthSet N V φ ∩ smTruthSet N V ψ
  | .or φ ψ => smTruthSet N V φ ∪ smTruthSet N V ψ
  | .neg φ => (smTruthSet N V φ)ᶜ
  | .box φ => {w : W | smTruthSet N V φ ∈ N w}
  | .dia φ => {w : W | (smTruthSet N V φ)ᶜ ∉ N w}

lemma smTruthSet_def (N : W → Set (Set W)) (V : K → Set W) (φ : ModalFormula K) :
    φ.smTruthSet N V = match φ with
      | .var k => V k | .top => Set.univ | .bot => ∅
      | .and ψ χ => ψ.smTruthSet N V ∩ χ.smTruthSet N V
      | .or ψ χ => ψ.smTruthSet N V ∪ χ.smTruthSet N V
      | .neg ψ => (ψ.smTruthSet N V)ᶜ
      | .box ψ => {w : W | ψ.smTruthSet N V ∈ N w}
      | .dia ψ => {w : W | (ψ.smTruthSet N V)ᶜ ∉ N w} := by cases φ <;> rfl

@[simp, grind =] theorem smTruthSet_var (N : W → Set (Set W)) (V : K → Set W) (k : K) :
    (var k).smTruthSet N V = V k := rfl

@[simp, grind =] theorem smTruthSet_top (N : W → Set (Set W)) (V : K → Set W) :
    (top : ModalFormula K).smTruthSet N V = Set.univ := rfl

@[simp, grind =] theorem smTruthSet_bot (N : W → Set (Set W)) (V : K → Set W) :
    (bot : ModalFormula K).smTruthSet N V = ∅ := rfl

@[simp, grind =] theorem smTruthSet_and (N : W → Set (Set W)) (V : K → Set W)
    (φ ψ : ModalFormula K) :
    (φ.and ψ).smTruthSet N V = φ.smTruthSet N V ∩ ψ.smTruthSet N V := rfl

@[simp, grind =] theorem smTruthSet_or (N : W → Set (Set W)) (V : K → Set W)
    (φ ψ : ModalFormula K) :
    (φ.or ψ).smTruthSet N V = φ.smTruthSet N V ∪ ψ.smTruthSet N V := rfl

@[simp, grind =] theorem smTruthSet_neg (N : W → Set (Set W)) (V : K → Set W)
    (φ : ModalFormula K) : φ.neg.smTruthSet N V = (φ.smTruthSet N V)ᶜ := rfl

@[simp, grind =] theorem smTruthSet_box (N : W → Set (Set W)) (V : K → Set W)
    (φ : ModalFormula K) : φ.box.smTruthSet N V = {w : W | φ.smTruthSet N V ∈ N w} := rfl

@[simp, grind =] theorem smTruthSet_dia (N : W → Set (Set W)) (V : K → Set W)
    (φ : ModalFormula K) : φ.dia.smTruthSet N V = {w : W | (φ.smTruthSet N V)ᶜ ∉ N w} := rfl

@[simp, grind =] theorem smTruthSet_imp (N : W → Set (Set W)) (V : K → Set W)
    (φ ψ : ModalFormula K) :
    (φ.imp ψ).smTruthSet N V = (φ.smTruthSet N V)ᶜ ∪ ψ.smTruthSet N V := rfl

@[simp, grind =] theorem smTruthSet_biff (N : W → Set (Set W)) (V : K → Set W)
    (φ ψ : ModalFormula K) : (φ.biff ψ).smTruthSet N V =
      {w : W | w ∈ φ.smTruthSet N V ↔ w ∈ ψ.smTruthSet N V} := by
  classical
  ext w
  simp only [biff_def, imp_def, smTruthSet_and, smTruthSet_or, smTruthSet_neg, Set.mem_inter_iff,
    Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
  tauto

/-- Scott–Montague truth set of a variable-renamed modal formula. -/
@[simp, grind =] theorem smTruthSet_mapVar {N : W → Set (Set W)} {V : K₂ → Set W} (f : K₁ → K₂)
    (φ : ModalFormula K₁) : (φ.mapVar f).smTruthSet N V = φ.smTruthSet N (V ∘ f) := by
  induction φ <;> simp_all

/-- Substitution lemma for Scott–Montague truth sets under `ModalFormula.bindVar`. -/
@[simp, grind =] theorem smTruthSet_bindVar {N : W → Set (Set W)} {V : K₂ → Set W}
    (σ : K₁ → ModalFormula K₂) (φ : ModalFormula K₁) :
    (φ.bindVar σ).smTruthSet N V =
      φ.smTruthSet N (fun k ↦ (σ k).smTruthSet N V) := by induction φ <;> simp_all

/-- Scott–Montague neighborhood satisfaction $(N, V), w \models_{\mathrm{sm}} \varphi$. -/
@[expose] def SmSatisfies (N : W → Set (Set W)) (V : K → Set W) (w : W) (φ : ModalFormula K) :
    Prop :=
  w ∈ φ.smTruthSet N V

lemma smSatisfies_def (N : W → Set (Set W)) (V : K → Set W) (w : W) (φ : ModalFormula K) :
    φ.SmSatisfies N V w = (w ∈ φ.smTruthSet N V) := rfl

lemma smSatisfies_iff {N : W → Set (Set W)} {V : K → Set W} {w : W} {φ : ModalFormula K} :
    φ.SmSatisfies N V w ↔ w ∈ φ.smTruthSet N V := Iff.rfl

@[simp, grind =] theorem smSatisfies_var {N : W → Set (Set W)} {V : K → Set W} {w : W} {k : K} :
    (var k).SmSatisfies N V w ↔ w ∈ V k := Iff.rfl

@[simp] theorem smSatisfies_top (N : W → Set (Set W)) (V : K → Set W) (w : W) :
    (top : ModalFormula K).SmSatisfies N V w := trivial

@[simp] theorem smSatisfies_bot (N : W → Set (Set W)) (V : K → Set W) (w : W) :
    ¬ (bot : ModalFormula K).SmSatisfies N V w := id

@[simp, grind =] theorem smSatisfies_and {N : W → Set (Set W)} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    (φ.and ψ).SmSatisfies N V w ↔ φ.SmSatisfies N V w ∧ ψ.SmSatisfies N V w := Iff.rfl

@[simp, grind =] theorem smSatisfies_or {N : W → Set (Set W)} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    (φ.or ψ).SmSatisfies N V w ↔ φ.SmSatisfies N V w ∨ ψ.SmSatisfies N V w := Iff.rfl

@[simp, grind =] theorem smSatisfies_neg {N : W → Set (Set W)} {V : K → Set W} {w : W}
    {φ : ModalFormula K} : φ.neg.SmSatisfies N V w ↔ ¬ φ.SmSatisfies N V w := Iff.rfl

@[simp, grind =] theorem smSatisfies_box {N : W → Set (Set W)} {V : K → Set W} {w : W}
    {φ : ModalFormula K} : φ.box.SmSatisfies N V w ↔ φ.smTruthSet N V ∈ N w := Iff.rfl

@[simp, grind =] theorem smSatisfies_dia {N : W → Set (Set W)} {V : K → Set W} {w : W}
    {φ : ModalFormula K} : φ.dia.SmSatisfies N V w ↔ (φ.smTruthSet N V)ᶜ ∉ N w := Iff.rfl

@[simp, grind =] theorem smSatisfies_imp {N : W → Set (Set W)} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    (φ.imp ψ).SmSatisfies N V w ↔ (φ.SmSatisfies N V w → ψ.SmSatisfies N V w) := by
  classical simp [imp_def, imp_iff_not_or]

@[simp, grind =] theorem smSatisfies_biff {N : W → Set (Set W)} {V : K → Set W} {w : W}
    {φ ψ : ModalFormula K} :
    (φ.biff ψ).SmSatisfies N V w ↔ (φ.SmSatisfies N V w ↔ ψ.SmSatisfies N V w) := by
  simp only [biff_def, smSatisfies_and, smSatisfies_imp]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun h ↦ ⟨h.mp, h.mpr⟩⟩

@[simp, grind =] theorem smSatisfies_conjList {N : W → Set (Set W)} {V : K → Set W} {w : W}
    {l : List (ModalFormula K)} :
    (conjList l).SmSatisfies N V w ↔ ∀ φ ∈ l, φ.SmSatisfies N V w := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

@[simp, grind =] theorem smSatisfies_disjList {N : W → Set (Set W)} {V : K → Set W} {w : W}
    {l : List (ModalFormula K)} :
    (disjList l).SmSatisfies N V w ↔ ∃ φ ∈ l, φ.SmSatisfies N V w := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

@[simp, grind =] theorem smSatisfies_mapVar {N : W → Set (Set W)} {V : K₂ → Set W} {w : W}
    (f : K₁ → K₂) (φ : ModalFormula K₁) :
    (φ.mapVar f).SmSatisfies N V w ↔ φ.SmSatisfies N (V ∘ f) w := by
  simp only [smSatisfies_iff, smTruthSet_mapVar]

@[simp, grind =] theorem smSatisfies_bindVar {N : W → Set (Set W)} {V : K₂ → Set W} {w : W}
    (σ : K₁ → ModalFormula K₂) (φ : ModalFormula K₁) :
    (φ.bindVar σ).SmSatisfies N V w ↔
      φ.SmSatisfies N (fun k ↦ (σ k).smTruthSet N V) w := by
  simp only [smSatisfies_iff, smTruthSet_bindVar]

private lemma evalProp_sm_eq_decide (N : W → Set (Set W)) (V : K → Set W) (w : W)
    [DecidablePred (fun θ : ModalFormula K ↦ θ.SmSatisfies N V w)] (φ : ModalFormula K) :
    φ.evalProp (fun k ↦ decide ((var k).SmSatisfies N V w))
      (fun ψ ↦ decide (ψ.box.SmSatisfies N V w))
      (fun ψ ↦ decide (ψ.dia.SmSatisfies N V w)) = decide (φ.SmSatisfies N V w) := by
  induction φ with
  | var _ | box _ | dia _ => rfl
  | top | bot => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, Bool.decide_and]
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂, Bool.decide_or]
  | neg _ ih => simp [ih]

/-- Every propositional tautology is satisfied at every world of every Scott–Montague neighborhood
model. -/
theorem smSatisfies_of_isPropTautology {φ : ModalFormula K} (hφ : φ.IsPropTautology)
    (N : W → Set (Set W)) (V : K → Set W) (w : W) : φ.SmSatisfies N V w := by
  classical
  have h := hφ (fun k ↦ decide ((var k).SmSatisfies N V w))
    (fun ψ ↦ decide (ψ.box.SmSatisfies N V w)) (fun ψ ↦ decide (ψ.dia.SmSatisfies N V w))
  rw [evalProp_sm_eq_decide N V w φ] at h; exact of_decide_eq_true h

/-- Classical $\Box$–$\Diamond$ duality $(N, V), w \models_{\mathrm{sm}} \Box\varphi \iff
(N, V), w \models_{\mathrm{sm}} \neg\Diamond\neg\varphi$ in Scott–Montague semantics. -/
theorem smSatisfies_box_iff_neg_dia_neg {N : W → Set (Set W)} {V : K → Set W} {w : W}
    {φ : ModalFormula K} : φ.box.SmSatisfies N V w ↔ φ.neg.dia.neg.SmSatisfies N V w := by
  classical
  simp only [smSatisfies_neg, smSatisfies_dia, smSatisfies_box, smTruthSet_neg, compl_compl,
    not_not]

/-- Validity of $\varphi$ throughout a Scott–Montague neighborhood model $(N, V)$. -/
@[expose] def SmValidInModel (N : W → Set (Set W)) (V : K → Set W) (φ : ModalFormula K) : Prop :=
  ∀ w : W, φ.SmSatisfies N V w

lemma smValidInModel_def (N : W → Set (Set W)) (V : K → Set W) (φ : ModalFormula K) :
    φ.SmValidInModel N V = ∀ w : W, φ.SmSatisfies N V w := rfl

@[simp, grind =] theorem smValidInModel_iff {N : W → Set (Set W)} {V : K → Set W}
    {φ : ModalFormula K} : φ.SmValidInModel N V ↔ ∀ w : W, φ.SmSatisfies N V w := Iff.rfl

/-- Validity of $\varphi$ on a neighborhood frame $(W, N)$ across all valuations $V$. -/
@[expose] def SmValidOnFrame (N : W → Set (Set W)) (φ : ModalFormula K) : Prop :=
  ∀ V : K → Set W, φ.SmValidInModel N V

lemma smValidOnFrame_def (N : W → Set (Set W)) (φ : ModalFormula K) :
    φ.SmValidOnFrame N = ∀ V : K → Set W, φ.SmValidInModel N V := rfl

@[simp, grind =] theorem smValidOnFrame_iff {N : W → Set (Set W)} {φ : ModalFormula K} :
    φ.SmValidOnFrame N ↔ ∀ (V : K → Set W) (w : W), φ.SmSatisfies N V w := Iff.rfl

/-- Global Scott–Montague neighborhood validity $\models_{\mathrm{sm}} \varphi$ across all
neighborhood frames in the universe of $K$. -/
@[expose] def SmValid (φ : ModalFormula K) : Prop :=
  ∀ (W : Type u) (N : W → Set (Set W)), φ.SmValidOnFrame N

lemma smValid_def (φ : ModalFormula K) :
    φ.SmValid = ∀ (W : Type u) (N : W → Set (Set W)), φ.SmValidOnFrame N := rfl

@[simp, grind =] theorem smValid_iff {φ : ModalFormula K} :
    φ.SmValid ↔
      ∀ (W : Type u) (N : W → Set (Set W)) (V : K → Set W) (w : W), φ.SmSatisfies N V w :=
  Iff.rfl

end ModalFormula

namespace SetRel
variable {W : Type w}

/-- Augmented neighborhood system $N_R(w) = \{X \subseteq W \mid \mathrm{succ}_R(w) \subseteq X\}$
associated to an accessibility relation `R : SetRel W W`. -/
@[expose] def toNbhd (R : SetRel W W) (w : W) : Set (Set W) := {X : Set W | R.succ w ⊆ X}

lemma toNbhd_def (R : SetRel W W) (w : W) : R.toNbhd w = {X : Set W | R.succ w ⊆ X} := rfl

@[simp, grind =] theorem mem_toNbhd_iff {R : SetRel W W} {w : W} {X : Set W} :
    X ∈ R.toNbhd w ↔ R.succ w ⊆ X := Iff.rfl

end SetRel

namespace ModalFormula
variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂} {W₃ : Type w₃}

/-- Scott–Montague truth sets on `R.toNbhd` coincide with relational Kripke truth sets on `R`. -/
@[simp, grind =] theorem smTruthSet_toNbhd (R : SetRel W W) (V : K → Set W)
    (φ : ModalFormula K) : φ.smTruthSet R.toNbhd V = φ.truthSet R V := by
  induction φ with
  | var _ | top | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih => simp [ih]
  | box _ ih => ext w; simp [ih, Set.subset_def]
  | dia _ ih =>
    classical
    ext w
    rw [truthSet_def]
    simp only [smTruthSet_dia, ih, SetRel.mem_toNbhd_iff, Set.mem_ofPred_eq,
      Set.not_subset, Set.mem_compl_iff, not_not, SetRel.mem_succ_iff]

/-- Scott–Montague satisfaction on `R.toNbhd` coincides with relational Kripke satisfaction on
`R`. -/
@[simp, grind =] theorem smSatisfies_toNbhd {R : SetRel W W} {V : K → Set W} {w : W}
    {φ : ModalFormula K} : φ.SmSatisfies R.toNbhd V w ↔ φ.Satisfies R V w := by
  rw [smSatisfies_iff, satisfies_iff, smTruthSet_toNbhd]

/-- Scott–Montague model validity on `R.toNbhd` coincides with relational Kripke model validity. -/
@[grind =] theorem smValidInModel_toNbhd {R : SetRel W W} {V : K → Set W}
    {φ : ModalFormula K} : φ.SmValidInModel R.toNbhd V ↔ φ.ValidInModel R V := by
  simp only [smValidInModel_iff, validInModel_iff, smSatisfies_toNbhd]

/-- Scott–Montague frame validity on `R.toNbhd` coincides with relational Kripke frame validity. -/
@[grind =] theorem smValidOnFrame_toNbhd {R : SetRel W W} {φ : ModalFormula K} :
    φ.SmValidOnFrame R.toNbhd ↔ φ.ValidOnFrame R := by
  simp only [smValidOnFrame_iff, validOnFrame_iff, smSatisfies_toNbhd]

/-- A map $f : W_1 \to W_2$ is a *neighborhood bounded morphism* from $(W_1, N_1, V_1)$ to
$(W_2, N_2, V_2)$ if it preserves and reflects atomic valuations and satisfies
$X \in N_2(f(w)) \iff f^{-1}(X) \in N_1(w)$ for all $w \in W_1$ and $X \subseteq W_2$. -/
@[expose] def IsNbhdBoundedMorphism (N₁ : W₁ → Set (Set W₁)) (V₁ : K → Set W₁)
    (N₂ : W₂ → Set (Set W₂)) (V₂ : K → Set W₂) (f : W₁ → W₂) : Prop :=
  (∀ (k : K) (w : W₁), w ∈ V₁ k ↔ f w ∈ V₂ k) ∧
    (∀ (w : W₁) (X : Set W₂), X ∈ N₂ (f w) ↔ f ⁻¹' X ∈ N₁ w)

lemma isNbhdBoundedMorphism_def (N₁ : W₁ → Set (Set W₁)) (V₁ : K → Set W₁)
    (N₂ : W₂ → Set (Set W₂)) (V₂ : K → Set W₂) (f : W₁ → W₂) :
    IsNbhdBoundedMorphism N₁ V₁ N₂ V₂ f =
      ((∀ (k : K) (w : W₁), w ∈ V₁ k ↔ f w ∈ V₂ k) ∧
        (∀ (w : W₁) (X : Set W₂), X ∈ N₂ (f w) ↔ f ⁻¹' X ∈ N₁ w)) := rfl

@[simp, grind =] theorem isNbhdBoundedMorphism_iff {N₁ : W₁ → Set (Set W₁)} {V₁ : K → Set W₁}
    {N₂ : W₂ → Set (Set W₂)} {V₂ : K → Set W₂} {f : W₁ → W₂} :
    IsNbhdBoundedMorphism N₁ V₁ N₂ V₂ f ↔
      (∀ (k : K) (w : W₁), w ∈ V₁ k ↔ f w ∈ V₂ k) ∧
        (∀ (w : W₁) (X : Set W₂), X ∈ N₂ (f w) ↔ f ⁻¹' X ∈ N₁ w) := Iff.rfl

/-- The identity map on $W$ is a neighborhood bounded morphism. -/
theorem isNbhdBoundedMorphism_id (N : W → Set (Set W)) (V : K → Set W) :
    IsNbhdBoundedMorphism N V N V id := ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

/-- Neighborhood bounded morphisms are closed under function composition. -/
theorem IsNbhdBoundedMorphism.comp {N₁ : W₁ → Set (Set W₁)} {V₁ : K → Set W₁}
    {N₂ : W₂ → Set (Set W₂)} {V₂ : K → Set W₂} {N₃ : W₃ → Set (Set W₃)} {V₃ : K → Set W₃}
    {f : W₁ → W₂} {g : W₂ → W₃} (hg : IsNbhdBoundedMorphism N₂ V₂ N₃ V₃ g)
    (hf : IsNbhdBoundedMorphism N₁ V₁ N₂ V₂ f) :
    IsNbhdBoundedMorphism N₁ V₁ N₃ V₃ (g ∘ f) :=
  ⟨fun k w ↦ (hf.1 k w).trans (hg.1 k (f w)), fun w X ↦ (hg.2 (f w) X).trans (hf.2 w (g ⁻¹' X))⟩

/-- On augmented Kripke neighborhood frames, neighborhood bounded morphisms coincide with
relational bounded morphisms. -/
@[grind =] theorem isNbhdBoundedMorphism_toNbhd {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {f : W₁ → W₂} :
    IsNbhdBoundedMorphism R₁.toNbhd V₁ R₂.toNbhd V₂ f ↔ R₁.IsBoundedMorphism V₁ R₂ V₂ f := by
  refine ⟨fun ⟨hval, hnbhd⟩ ↦ ⟨hval, fun w v hwv ↦ ?_, fun w u hfwu ↦ ?_⟩,
    fun hf ↦ ⟨hf.val_iff, fun w X ↦ ⟨fun hX v hwv ↦ hX (hf.forth hwv), fun hX u hfwu ↦ ?_⟩⟩⟩
  · exact (hnbhd w (R₂.succ (f w))).mp (Set.Subset.refl _) hwv
  · obtain ⟨v, hv, hfv⟩ := (hnbhd w (f '' R₁.succ w)).mpr (fun v hv ↦ ⟨v, hv, rfl⟩) hfwu
    exact ⟨v, hv, hfv⟩
  · obtain ⟨v, hv, rfl⟩ := hf.back hfwu; exact hX hv

/-- Preimage of any Scott–Montague truth set along a neighborhood bounded morphism equals the
source Scott–Montague truth set. -/
theorem IsNbhdBoundedMorphism.preimage_smTruthSet {N₁ : W₁ → Set (Set W₁)} {V₁ : K → Set W₁}
    {N₂ : W₂ → Set (Set W₂)} {V₂ : K → Set W₂} {f : W₁ → W₂}
    (hf : IsNbhdBoundedMorphism N₁ V₁ N₂ V₂ f) (φ : ModalFormula K) :
    f ⁻¹' φ.smTruthSet N₂ V₂ = φ.smTruthSet N₁ V₁ := by
  induction φ with
  | var k => ext w; exact (hf.1 k w).symm
  | top | bot => rfl
  | and _ _ ih₁ ih₂ => simp only [smTruthSet_and, Set.preimage_inter, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp only [smTruthSet_or, Set.preimage_union, ih₁, ih₂]
  | neg _ ih => simp only [smTruthSet_neg, Set.preimage_compl, ih]
  | box ψ ih =>
    ext w
    simpa only [smTruthSet_box, Set.mem_preimage, Set.mem_ofPred_eq, ← ih] using
      hf.2 w (ψ.smTruthSet N₂ V₂)
  | dia ψ ih =>
    ext w
    simpa only [smTruthSet_dia, Set.mem_preimage, Set.mem_ofPred_eq, Set.preimage_compl, ih] using
      (hf.2 w (ψ.smTruthSet N₂ V₂)ᶜ).not

/-- Every neighborhood bounded morphism preserves and reflects Scott–Montague modal satisfaction. -/
theorem IsNbhdBoundedMorphism.smSatisfies_iff {N₁ : W₁ → Set (Set W₁)} {V₁ : K → Set W₁}
    {N₂ : W₂ → Set (Set W₂)} {V₂ : K → Set W₂} {f : W₁ → W₂}
    (hf : IsNbhdBoundedMorphism N₁ V₁ N₂ V₂ f) (w : W₁) (φ : ModalFormula K) :
    φ.SmSatisfies N₁ V₁ w ↔ φ.SmSatisfies N₂ V₂ (f w) := by
  change w ∈ φ.smTruthSet N₁ V₁ ↔ w ∈ f ⁻¹' φ.smTruthSet N₂ V₂
  rw [hf.preimage_smTruthSet φ]

end ModalFormula
end NeighborhoodSemantics
