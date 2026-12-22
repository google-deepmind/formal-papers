module

public import PaperLib.SetTheory.FineStructureDeterminacy.LargeCardinals
public import PaperLib.SetTheory.FineStructureDeterminacy.ProjectiveGames

/-!
# Premice and Fine-Structural Foundations

Foundations (under standard Lean axioms) for relativized rudimentary closure, coherent premouse
stages $J_\alpha^{\vec{E}}$, the Lévy hierarchy in the predicate-extended set-theoretic language
`FirstOrder.Language.setWithPred`, and canonical Jensen $\lambda$-indexed premice
$\mathcal{M} = (J_\alpha^{\vec{E}}, \in, \vec{E}, E_\alpha)$:
1. **Relativized rudimentary closure and premouse stages**: `ZFSet.RelRudCode`,
   `ZFSet.relRudClosure`, and `ZFSet.premouseStage` ($J_\alpha^{\vec{E}}$).
2. **Lévy hierarchy for `Language.setWithPred`**: `FirstOrder.Language.Term.relBdMem`,
   `FirstOrder.Language.Term.relBdPred`, `FirstOrder.Language.BoundedFormula.IsRelDelta0`,
   `IsRelLevySigma`, and `IsRelLevyPi`.
3. **Canonical Jensen $\lambda$-indexed premice**: `ZFSet.IsRelBoldfaceSigmaDef`,
   `ZFSet.relSigmaProjectum`, internal extender encodings, `ZFSet.Premouse`, amenable top-extender
   and largest-initial-segment predicates (`amenableTopPred`, `IsWholeProperSegIdx`, `modelPred`),
   cutbacks and initial segments, amenability, fine-structural embeddings, degree-$m$ internal
   extender ultrapowers with generalized Łoś's theorem, canonically $\lambda$-indexed potential
   premice (`β = (λ^+)^U` with `λ = i_{E_β}(μ)`), acceptability, projecta, $\Sigma_m$ hulls, good
   and solid cumulative standard parameter sequences, soundness, premice, Mitchell–Steel tameness
   (`ZFSet.Premouse.IsTame`), and `ZFSet.Premouse.HasNoWoodinInitialSegment`.

## Main declarations
* `ZFSet.RelRudCode`, `ZFSet.RelRudCode.eval`, `ZFSet.relRudClosure`, `ZFSet.mem_relRudClosure_iff`,
  `ZFSet.premouseStage`, `ZFSet.premouseStage_zero`, `ZFSet.premouseStage_add_one`,
  `ZFSet.premouseStage_of_isSuccLimit`, `ZFSet.premouseStage_congr_lt`.
* `FirstOrder.Language.Term.relBdMem`, `FirstOrder.Language.Term.relBdPred`,
  `FirstOrder.Language.BoundedFormula.relBdAll`, `FirstOrder.Language.BoundedFormula.relBdEx`,
  `FirstOrder.Language.BoundedFormula.IsRelDelta0`,
  `FirstOrder.Language.BoundedFormula.IsRelLevySigma`,
  `FirstOrder.Language.BoundedFormula.IsRelLevyPi`.
* `ZFSet.IsRelBoldfaceSigmaDef`, `ZFSet.relSigmaProjectum`, `ZFSet.encodeFinsetOrd`,
  `ZFSet.ordExtenderProj`, `ZFSet.encodeOrderTuple`, `ZFSet.encodeTupleSet`,
  `ZFSet.encodeIdOrderTuple`, `ZFSet.cutbackExtenderSet`.
* `ZFSet.Premouse`, `ZFSet.Premouse.universeSet`, `ZFSet.Premouse.setClass`, `ZFSet.Premouse.card`,
  `ZFSet.Premouse.amenableTopPred`, `ZFSet.Premouse.IsWholeProperSegIdx`,
  `ZFSet.Premouse.modelPred`, `ZFSet.Premouse.passive`, `ZFSet.Premouse.cutback`,
  `ZFSet.Premouse.initialSegment`, `ZFSet.Premouse.IsInitialSegment`, `ZFSet.Premouse.IsAmenable`,
  `ZFSet.Premouse.IsFineStructuralEmbedding`, `ZFSet.Premouse.IsExtenderUlt`,
  `ZFSet.Premouse.IsPotentialPremouse`, `ZFSet.Premouse.IsAcceptable`, `ZFSet.Premouse.projectum`,
  `ZFSet.Premouse.sigmaHull`, `ZFSet.Premouse.IsHullParam`, `ZFSet.Premouse.IsGoodParam`,
  `ZFSet.Premouse.IsSolidParamOver`, `ZFSet.Premouse.IsStandardParam`,
  `ZFSet.Premouse.IsStandardParamSeq`, `ZFSet.Premouse.IsLevelSound`,
  `ZFSet.Premouse.IsPremouse`, `ZFSet.Premouse.IsKSound`, `ZFSet.Premouse.IsTame`,
  `ZFSet.Premouse.HasNoWoodinInitialSegment`, `ZFSet.Premouse.HasNoWoodinInitialSegment.isTame`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

/-! ### 1. Relativized Rudimentary Closure and Premouse Stages -/

namespace ZFSet

/-- Syntactic codes for relativized rudimentary operations over a predicate class `A : ZFClass`,
extending Jensen's basis with the unary intersection primitive $x \mapsto x \cap A$. -/
inductive RelRudCode : ℕ → Type
  | empty (n : ℕ) : RelRudCode n
  | proj {n : ℕ} (i : Fin n) : RelRudCode n
  | diff {n : ℕ} (i j : Fin n) : RelRudCode n
  | pair {n : ℕ} (i j : Fin n) : RelRudCode n
  | interPred {n : ℕ} (i : Fin n) : RelRudCode n
  | comp {m n : ℕ} (g : RelRudCode m) (hs : Fin m → RelRudCode n) : RelRudCode n
  | bUnion {m : ℕ} (g : RelRudCode (m + 1)) : RelRudCode (m + 1)

/-- Semantic evaluation of a relativized rudimentary code over a predicate class `A`. -/
noncomputable def RelRudCode.eval (A : ZFClass.{u}) :
    ∀ {n : ℕ}, RelRudCode n → (Fin n → ZFSet.{u}) → ZFSet.{u}
  | _, .empty _, _ => ∅
  | _, .proj i, xs => xs i
  | _, .diff i j, xs => xs i \ xs j
  | _, .pair i j, xs => {xs i, xs j}
  | _, .interPred i, xs => (xs i).sep (· ∈ A)
  | _, .comp g hs, xs => g.eval A fun j ↦ (hs j).eval A xs
  | _, .bUnion g, xs => ⋃ z : xs 0, g.eval A (Fin.cons z.val (fun i ↦ xs i.succ))

/-- Relativized rudimentary closure $\mathrm{rud}_A(u)$ of a set `u` over predicate class `A`. -/
noncomputable def relRudClosure (A : ZFClass.{u}) (u : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.iUnion fun p : Σ n : ℕ, RelRudCode n × (Fin n → u) ↦
    {p.2.1.eval A (fun i ↦ (p.2.2 i).val)}

/-- Membership characterization for `ZFSet.relRudClosure`. -/
theorem mem_relRudClosure_iff {A : ZFClass.{u}} {u z : ZFSet.{u}} :
    z ∈ relRudClosure A u ↔
      ∃ (n : ℕ) (c : RelRudCode n) (xs : Fin n → ZFSet.{u}),
        (∀ i, xs i ∈ u) ∧ c.eval A xs = z := by
  simp only [relRudClosure, mem_iUnion, mem_singleton]
  exact ⟨fun ⟨⟨n, c, xs⟩, hEq⟩ ↦ ⟨n, c, fun i ↦ (xs i).val, fun i ↦ (xs i).property, hEq.symm⟩,
    fun ⟨n, c, xs, hxs, hEq⟩ ↦ ⟨⟨n, c, fun i ↦ ⟨xs i, hxs i⟩⟩, hEq.symm⟩⟩

/-- Every set is contained in its relativized rudimentary closure: `u ⊆ relRudClosure A u`. -/
theorem subset_relRudClosure (A : ZFClass.{u}) (u : ZFSet.{u}) : u ⊆ relRudClosure A u :=
  fun x hx ↦ mem_relRudClosure_iff.mpr ⟨1, .proj 0, ![x], Fin.forall_fin_one.mpr hx, rfl⟩

/-- The empty set belongs to every relativized rudimentary closure. -/
theorem empty_mem_relRudClosure (A : ZFClass.{u}) (u : ZFSet.{u}) :
    (∅ : ZFSet.{u}) ∈ relRudClosure A u :=
  mem_relRudClosure_iff.mpr ⟨0, .empty 0, finZeroElim, fun i ↦ i.elim0, rfl⟩

/-- The singleton `{∅}` belongs to every relativized rudimentary closure. -/
theorem singleton_empty_mem_relRudClosure (A : ZFClass.{u}) (u : ZFSet.{u}) :
    ({∅} : ZFSet.{u}) ∈ relRudClosure A u :=
  mem_relRudClosure_iff.mpr ⟨0, .comp (.pair (n := 1) 0 0) (fun _ ↦ .empty 0), finZeroElim,
    fun i ↦ i.elim0, by ext z; simp [RelRudCode.eval]⟩

/-- Coherent premouse stage $J_\alpha^{\vec{E}}$ built by transfinite recursion along `E`. -/
noncomputable def premouseStage (E : Ordinal.{u} → ZFSet.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn α (∅ : ZFSet.{u})
    (fun β ih ↦
      relRudClosure {z : ZFSet.{u} | ∃ γ ≤ β, ∃ x ∈ E γ, z = pair γ.toZFSet x} (insert ih ih))
    (fun o _ ih ↦ ZFSet.iUnion fun a : Set.Iio o ↦ ih a.val a.property)

/-- Base stage: $J_0^{\vec{E}} = \emptyset$. -/
@[simp] theorem premouseStage_zero (E : Ordinal.{u} → ZFSet.{u}) :
    premouseStage E 0 = ∅ := by
  simp [premouseStage]

/-- Successor stage: $J_{\beta + 1}^{\vec{E}} = \mathrm{rud}_{\vec{E}\upharpoonright(\beta+1)}
(J_\beta^{\vec{E}} \cup \{J_\beta^{\vec{E}}\})$. -/
theorem premouseStage_add_one (E : Ordinal.{u} → ZFSet.{u}) (β : Ordinal.{u}) :
    premouseStage E (β + 1) =
      relRudClosure {z : ZFSet.{u} | ∃ γ ≤ β, ∃ x ∈ E γ, z = pair γ.toZFSet x}
        (insert (premouseStage E β) (premouseStage E β)) := by
  simp only [premouseStage, Ordinal.limitRecOn_add_one]

/-- Limit stage: $J_o^{\vec{E}} = \bigcup_{\beta < o} J_\beta^{\vec{E}}$. -/
theorem premouseStage_of_isSuccLimit (E : Ordinal.{u} → ZFSet.{u}) {o : Ordinal.{u}}
    (ho : Order.IsSuccLimit o) :
    premouseStage E o = ZFSet.iUnion fun a : Set.Iio o ↦ premouseStage E a.val := by
  simp only [premouseStage, Ordinal.limitRecOn_limit _ _ _ _ ho]

/-- Every positive premouse stage contains `∅`. -/
theorem empty_mem_premouseStage_of_pos (E : Ordinal.{u} → ZFSet.{u}) {α : Ordinal.{u}}
    (hα : 0 < α) : (∅ : ZFSet.{u}) ∈ premouseStage E α := by
  induction α using Ordinal.limitRecOn with
  | zero => exact (lt_irrefl 0 hα).elim
  | add_one β _ =>
    rw [premouseStage_add_one]
    exact empty_mem_relRudClosure _ _
  | limit o ho ih =>
    have h1 : (1 : Ordinal.{u}) < o := by
      simpa [Order.succ_eq_add_one] using ho.succ_lt ho.pos
    rw [premouseStage_of_isSuccLimit E ho, mem_iUnion]
    exact ⟨⟨1, h1⟩, ih 1 h1 zero_lt_one⟩

/-- `premouseStage E α` depends only on `E γ` for `γ < α`. -/
theorem premouseStage_congr_lt {E₁ E₂ : Ordinal.{u} → ZFSet.{u}} {α : Ordinal.{u}}
    (h : ∀ γ < α, E₁ γ = E₂ γ) : premouseStage E₁ α = premouseStage E₂ α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one β ih =>
    rw [premouseStage_add_one, premouseStage_add_one, ih fun γ hγ ↦ h γ (hγ.trans (lt_add_one β))]
    congr 1; ext z; simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨γ, hγ, x, hx, rfl⟩
    · exact ⟨γ, hγ, x, h γ (Order.lt_add_one_iff.mpr hγ) ▸ hx, rfl⟩
    · exact ⟨γ, hγ, x, (h γ (Order.lt_add_one_iff.mpr hγ)).symm ▸ hx, rfl⟩
  | limit o ho ih =>
    rw [premouseStage_of_isSuccLimit E₁ ho, premouseStage_of_isSuccLimit E₂ ho]
    congr 1; funext a
    exact ih a.val a.property fun γ hγ ↦ h γ (hγ.trans a.property)

end ZFSet

/-! ### 2. Lévy Hierarchy for `Language.setWithPred` -/

namespace FirstOrder.Language

/-- Bounded atomic membership `t₁ ∈ t₂` in `Language.setWithPred`. -/
abbrev Term.relBdMem {α : Type*} {n : ℕ} (t₁ t₂ : Language.setWithPred.Term (α ⊕ Fin n)) :
    Language.setWithPred.BoundedFormula α n :=
  Relations.boundedFormula₂ setWithPredMemSymb t₁ t₂

/-- Bounded unary predicate atom `P(t)` in `Language.setWithPred`. -/
abbrev Term.relBdPred {α : Type*} {n : ℕ} (t : Language.setWithPred.Term (α ⊕ Fin n)) :
    Language.setWithPred.BoundedFormula α n :=
  Relations.boundedFormula₁ setWithPredPredSymb t

/-- Bounded universal quantifier `∀ x ∈ b, ψ` in `Language.setWithPred`. -/
abbrev BoundedFormula.relBdAll {α : Type*} {n : ℕ} (b : Language.setWithPred.Term (α ⊕ Fin n))
    (ψ : Language.setWithPred.BoundedFormula α (n + 1)) :
    Language.setWithPred.BoundedFormula α n :=
  BoundedFormula.all (((Term.var (Sum.inr (Fin.last n))).relBdMem (b.liftAt 1 n)).imp ψ)

/-- Bounded existential quantifier `∃ x ∈ b, ψ` in `Language.setWithPred`. -/
abbrev BoundedFormula.relBdEx {α : Type*} {n : ℕ} (b : Language.setWithPred.Term (α ⊕ Fin n))
    (ψ : Language.setWithPred.BoundedFormula α (n + 1)) :
    Language.setWithPred.BoundedFormula α n :=
  BoundedFormula.ex (((Term.var (Sum.inr (Fin.last n))).relBdMem (b.liftAt 1 n)) ⊓ ψ)

/-- Bounded ($\Delta_0$) formulas in `Language.setWithPred`. -/
inductive BoundedFormula.IsRelDelta0 {α : Type*} :
    ∀ {n : ℕ}, Language.setWithPred.BoundedFormula α n → Prop
  | falsum {n} : IsRelDelta0 (BoundedFormula.falsum : Language.setWithPred.BoundedFormula α n)
  | equal {n} (t₁ t₂ : Language.setWithPred.Term (α ⊕ Fin n)) : IsRelDelta0 (t₁.bdEqual t₂)
  | mem {n} (t₁ t₂ : Language.setWithPred.Term (α ⊕ Fin n)) : IsRelDelta0 (t₁.relBdMem t₂)
  | pred {n} (t : Language.setWithPred.Term (α ⊕ Fin n)) : IsRelDelta0 t.relBdPred
  | imp {n} {φ₁ φ₂ : Language.setWithPred.BoundedFormula α n} :
      IsRelDelta0 φ₁ → IsRelDelta0 φ₂ → IsRelDelta0 (φ₁.imp φ₂)
  | bdAll {n} (b : Language.setWithPred.Term (α ⊕ Fin n))
      {ψ : Language.setWithPred.BoundedFormula α (n + 1)} :
      IsRelDelta0 ψ → IsRelDelta0 (BoundedFormula.relBdAll b ψ)
  | bdEx {n} (b : Language.setWithPred.Term (α ⊕ Fin n))
      {ψ : Language.setWithPred.BoundedFormula α (n + 1)} :
      IsRelDelta0 ψ → IsRelDelta0 (BoundedFormula.relBdEx b ψ)

/-- One-step $\Sigma$-closure for `Language.setWithPred`. -/
inductive BoundedFormula.IsRelLevySigmaStep {α : Type*}
    (P : ∀ {n : ℕ}, Language.setWithPred.BoundedFormula α n → Prop) :
    ∀ {n : ℕ}, Language.setWithPred.BoundedFormula α n → Prop
  | base {n} {φ : Language.setWithPred.BoundedFormula α n} : P φ → IsRelLevySigmaStep P φ
  | inf {n} {φ₁ φ₂ : Language.setWithPred.BoundedFormula α n} :
      IsRelLevySigmaStep P φ₁ → IsRelLevySigmaStep P φ₂ → IsRelLevySigmaStep P (φ₁ ⊓ φ₂)
  | sup {n} {φ₁ φ₂ : Language.setWithPred.BoundedFormula α n} :
      IsRelLevySigmaStep P φ₁ → IsRelLevySigmaStep P φ₂ → IsRelLevySigmaStep P (φ₁ ⊔ φ₂)
  | bdAll {n} (b : Language.setWithPred.Term (α ⊕ Fin n))
      {ψ : Language.setWithPred.BoundedFormula α (n + 1)} :
      IsRelLevySigmaStep P ψ → IsRelLevySigmaStep P (BoundedFormula.relBdAll b ψ)
  | bdEx {n} (b : Language.setWithPred.Term (α ⊕ Fin n))
      {ψ : Language.setWithPred.BoundedFormula α (n + 1)} :
      IsRelLevySigmaStep P ψ → IsRelLevySigmaStep P (BoundedFormula.relBdEx b ψ)
  | ex {n} {ψ : Language.setWithPred.BoundedFormula α (n + 1)} :
      IsRelLevySigmaStep P ψ → IsRelLevySigmaStep P ψ.ex

/-- One-step $\Pi$-closure for `Language.setWithPred`. -/
inductive BoundedFormula.IsRelLevyPiStep {α : Type*}
    (P : ∀ {n : ℕ}, Language.setWithPred.BoundedFormula α n → Prop) :
    ∀ {n : ℕ}, Language.setWithPred.BoundedFormula α n → Prop
  | base {n} {φ : Language.setWithPred.BoundedFormula α n} : P φ → IsRelLevyPiStep P φ
  | inf {n} {φ₁ φ₂ : Language.setWithPred.BoundedFormula α n} :
      IsRelLevyPiStep P φ₁ → IsRelLevyPiStep P φ₂ → IsRelLevyPiStep P (φ₁ ⊓ φ₂)
  | sup {n} {φ₁ φ₂ : Language.setWithPred.BoundedFormula α n} :
      IsRelLevyPiStep P φ₁ → IsRelLevyPiStep P φ₂ → IsRelLevyPiStep P (φ₁ ⊔ φ₂)
  | bdAll {n} (b : Language.setWithPred.Term (α ⊕ Fin n))
      {ψ : Language.setWithPred.BoundedFormula α (n + 1)} :
      IsRelLevyPiStep P ψ → IsRelLevyPiStep P (BoundedFormula.relBdAll b ψ)
  | bdEx {n} (b : Language.setWithPred.Term (α ⊕ Fin n))
      {ψ : Language.setWithPred.BoundedFormula α (n + 1)} :
      IsRelLevyPiStep P ψ → IsRelLevyPiStep P (BoundedFormula.relBdEx b ψ)
  | all {n} {ψ : Language.setWithPred.BoundedFormula α (n + 1)} :
      IsRelLevyPiStep P ψ → IsRelLevyPiStep P ψ.all

/-- Mutual recursive pair `(Σ_k, Π_k)` for `Language.setWithPred`. -/
def BoundedFormula.relLevyPair {α : Type*} :
    ℕ → (∀ {n : ℕ}, Language.setWithPred.BoundedFormula α n → Prop) ×
        (∀ {n : ℕ}, Language.setWithPred.BoundedFormula α n → Prop)
  | 0 => (BoundedFormula.IsRelDelta0, BoundedFormula.IsRelDelta0)
  | k + 1 =>
    (BoundedFormula.IsRelLevySigmaStep (BoundedFormula.relLevyPair k).2,
     BoundedFormula.IsRelLevyPiStep (BoundedFormula.relLevyPair k).1)

/-- Recursive $\Sigma_k$ formula class in `Language.setWithPred`. -/
def BoundedFormula.IsRelLevySigma {α : Type*} (k : ℕ) {n : ℕ}
    (φ : Language.setWithPred.BoundedFormula α n) : Prop :=
  (BoundedFormula.relLevyPair k).1 φ

/-- Recursive $\Pi_k$ formula class in `Language.setWithPred`. -/
def BoundedFormula.IsRelLevyPi {α : Type*} (k : ℕ) {n : ℕ}
    (φ : Language.setWithPred.BoundedFormula α n) : Prop :=
  (BoundedFormula.relLevyPair k).2 φ

/-- Every $\Delta_0$ formula lies in both $\Sigma_k$ and $\Pi_k$ for all $k$. -/
theorem BoundedFormula.IsRelDelta0.isRelLevySigma_and_pi {α : Type*} :
    ∀ (k : ℕ) {n : ℕ} {φ : Language.setWithPred.BoundedFormula α n},
      φ.IsRelDelta0 → φ.IsRelLevySigma k ∧ φ.IsRelLevyPi k
  | 0, _, _, h => ⟨h, h⟩
  | k + 1, _, _, h =>
    let ih := h.isRelLevySigma_and_pi k
    ⟨IsRelLevySigmaStep.base ih.2, IsRelLevyPiStep.base ih.1⟩

end FirstOrder.Language

/-! ### 3. Canonical Mitchell–Steel Premice -/

namespace ZFSet

/-- Relativized boldface $\boldsymbol{\Sigma}_n(M, A)$-definability of a subset `X ⊆ M` over
`(M, ∈, A ∩ M)`. -/
def IsRelBoldfaceSigmaDef (A : ZFClass.{u}) (n : ℕ) (M X : ZFSet.{u}) : Prop :=
  X ⊆ M ∧
    let _ : Language.setWithPred.Structure (M : ZFClass.{u}) :=
      ZFClass.setWithPredStructure A (M : ZFClass.{u})
    ∃ (k : ℕ) (ps : Fin k → (M : ZFClass.{u}))
      (φ : Language.setWithPred.BoundedFormula Empty (k + 1)),
      φ.IsRelLevySigma n ∧
      ∀ x : (M : ZFClass.{u}), x.val ∈ X ↔ φ.Realize Empty.elim (Fin.cons x ps)

/-- Relativized $\Sigma_n$-projectum $\rho_n(M, A)$: least ordinal $\rho \le \omega \cdot \alpha$
carrying a new $\boldsymbol{\Sigma}_n(M, A)$-definable subset. -/
noncomputable def relSigmaProjectum (A : ZFClass.{u}) (α : Ordinal.{u}) (n : ℕ)
    (M : ZFSet.{u}) : Ordinal.{u} :=
  if n = 0 then Ordinal.omega0 * α
  else sInf ({Ordinal.omega0 * α} ∪ {ρ : Ordinal.{u} |
    ρ ≤ Ordinal.omega0 * α ∧
    ∃ X : ZFSet.{u}, X ⊆ ρ.toZFSet ∧ IsRelBoldfaceSigmaDef A n M X ∧ X ∉ M})

/-- Encoding of a finite set of ordinals `< ν` as a `ZFSet`. -/
noncomputable def encodeFinsetOrd {ν : Ordinal.{u}} (a : Finset ν.ToType) : ZFSet.{u} :=
  ZFSet.iUnion fun x : a ↦ {((Ordinal.ToType.mk (o := ν)).symm x.val).val.toZFSet}

/-- Projection of strictly increasing ordinal tuples along `a ⊆ b`. -/
def ordExtenderProj {μ ν : Ordinal.{u}} {a b : Finset ν.ToType} (hab : a ⊆ b)
    (u : {v : b → μ.ToType // StrictMono v}) : {v : a → μ.ToType // StrictMono v} :=
  ⟨fun x ↦ u.val ⟨x.val, hab x.property⟩, fun _ _ hxy ↦ u.property hxy⟩

/-- Encoding of a strictly increasing tuple `v : a → μ.ToType` as its finite ordinal range in
$[\mu]^{|a|}$. -/
noncomputable def encodeOrderTuple {μ ν : Ordinal.{u}} (a : Finset ν.ToType)
    (v : {u : a → μ.ToType // StrictMono u}) : ZFSet.{u} :=
  ZFSet.iUnion fun x : a ↦ {((Ordinal.ToType.mk (o := μ)).symm (v.val x)).val.toZFSet}

/-- Encoding of a set `X` of strictly increasing tuples on `a` as a `ZFSet`. -/
noncomputable def encodeTupleSet {μ ν : Ordinal.{u}} (a : Finset ν.ToType)
    (X : Set {u : a → μ.ToType // StrictMono u}) : ZFSet.{u} :=
  ZFSet.iUnion fun v : X ↦ {encodeOrderTuple a v.val}

/-- Identity order tuple on `a : Finset ν.ToType` encoded as the finite ordinal set `a`. -/
noncomputable def encodeIdOrderTuple {ν : Ordinal.{u}} (a : Finset ν.ToType) : ZFSet.{u} :=
  encodeFinsetOrd a

/-- Cutback of an encoded extender set `E` to support ordinals strictly below `η`. -/
noncomputable def cutbackExtenderSet (E : ZFSet.{u}) (η : Ordinal.{u}) : ZFSet.{u} :=
  E.sep fun z ↦ ∃ a : ZFSet.{u}, ∃ X : ZFSet.{u}, a ⊆ η.toZFSet ∧ z = pair a X

/-- **Mitchell–Steel Premouse** $\mathcal{M} = (J_\alpha^{\vec{E}}, \in, \vec{E}, E_\alpha)$
specified by its ordinal height `α` and partial extender sequence `E : Ordinal → ZFSet`. -/
@[ext]
structure Premouse : Type (u + 1) where
  /-- Ordinal height $\alpha$ of the premouse. -/
  height : Ordinal.{u}
  /-- Partial extender sequence $\beta \mapsto E_\beta$. -/
  extenderAt : Ordinal.{u} → ZFSet.{u}

namespace Premouse

/-- Underlying set universe $J_\alpha^{\vec{E}}$ of a premouse `M`. -/
noncomputable def universeSet (M : Premouse.{u}) : ZFSet.{u} :=
  premouseStage M.extenderAt M.height

/-- Ambient class carrier `{x | x ∈ M.universeSet}` of a premouse `M`. -/
noncomputable def setClass (M : Premouse.{u}) : ZFClass.{u} :=
  (M.universeSet : ZFClass.{u})

@[simp, grind =] theorem mem_setClass_iff {M : Premouse.{u}} {x : ZFSet.{u}} :
    x ∈ M.setClass ↔ x ∈ M.universeSet := Iff.rfl

/-- Cardinality $|\mathcal{M}|$ of the universe $J_\alpha^{\vec{E}}$. -/
noncomputable def card (M : Premouse.{u}) : Cardinal.{u} :=
  M.universeSet.card

/-- Amenable graph predicate $\dot{F}^{\mathcal{M}} = \{\langle X, i_E(X) \rangle \mid X \ne
\emptyset\}$ encoding the top active extender `M.extenderAt M.height` over `M.universeSet`
(Zeman 2002, Def. 2.1.1). -/
def amenableTopPred (M : Premouse.{u}) : ZFClass.{u} :=
  {z | ∃ X ∈ M.universeSet, ∃ Y ∈ M.universeSet, Y ≠ ∅ ∧
    (∀ a, a ∈ Y ↔ pair a X ∈ M.extenderAt M.height) ∧ z = pair X Y}

/-- Predicate selecting indices $\gamma < \mathrm{ht}(\mathcal{M})$ of whole proper initial segments
of the top active extender `M.extenderAt M.height`. -/
def IsWholeProperSegIdx (M : Premouse.{u}) (γ : Ordinal.{u}) : Prop :=
  γ < M.height ∧ M.extenderAt γ ≠ ∅ ∧
  ∃ η : Ordinal.{u}, cutbackExtenderSet (M.extenderAt M.height) η ≠ M.extenderAt M.height ∧
    M.extenderAt γ = cutbackExtenderSet (M.extenderAt M.height) η

/-- Combined premouse predicate class encoding $(\vec{E} \upharpoonright \alpha,
\dot{F}^{\mathcal{M}}, \dot{\gamma}^{\mathcal{M}})$ on $(J_\alpha^{\vec{E}}, \in)$, including the
amenable top extender graph $\dot{F}^{\mathcal{M}}$ and the index $\dot{\gamma}^{\mathcal{M}}$ of
the largest whole proper initial segment of $E_\alpha$ when one exists. -/
def modelPred (M : Premouse.{u}) : ZFClass.{u} :=
  {z | (∃ β < M.height, ∃ x ∈ M.extenderAt β, z = pair ∅ (pair β.toZFSet x)) ∨
    (∃ x ∈ M.amenableTopPred, z = pair {∅} x) ∨
    (∃ γ : Ordinal.{u}, M.IsWholeProperSegIdx γ ∧
      (∀ γ' : Ordinal.{u}, M.IsWholeProperSegIdx γ' → γ' ≤ γ) ∧
      z = pair {∅, {∅}} γ.toZFSet)}

/-- Passive premouse $(J_\alpha, \in, \emptyset, \emptyset)$ of height `α`. -/
def passive (α : Ordinal.{u}) : Premouse.{u} where
  height := α
  extenderAt := fun _ ↦ ∅

@[simp] theorem passive_height (α : Ordinal.{u}) : (passive α).height = α := rfl

@[simp] theorem passive_extenderAt (α β : Ordinal.{u}) : (passive α).extenderAt β = ∅ := rfl

@[simp] theorem universeSet_passive_zero : (passive.{u} 0).universeSet = ∅ :=
  premouseStage_zero _

/-- Non-vacuity: `Premouse` is nontrivial, witnessed by passive $J_0$ and passive $J_1$. -/
instance instNontrivial : Nontrivial Premouse.{u} :=
  ⟨⟨passive 0, passive 1, fun h ↦ zero_ne_one (congrArg Premouse.height h)⟩⟩

/-- Passive cutback $\mathcal{M} \mathbin{|} \beta :=
(J_\beta^{\vec{E}\upharpoonright\beta}, \in, \vec{E}\upharpoonright\beta, \emptyset)$. -/
noncomputable def cutback (M : Premouse.{u}) (β : Ordinal.{u}) : Premouse.{u} where
  height := β
  extenderAt := fun γ ↦ by classical exact if γ < β then M.extenderAt γ else ∅

@[simp] theorem cutback_height (M : Premouse.{u}) (β : Ordinal.{u}) :
    (M.cutback β).height = β := rfl

@[simp] theorem cutback_extenderAt (M : Premouse.{u}) (β γ : Ordinal.{u}) :
    (M.cutback β).extenderAt γ = by classical exact if γ < β then M.extenderAt γ else ∅ := rfl

/-- The top passive cutback `M.cutback M.height` has the same underlying universe as `M`. -/
@[simp] theorem universeSet_cutback_height (M : Premouse.{u}) :
    (M.cutback M.height).universeSet = M.universeSet :=
  premouseStage_congr_lt fun γ hγ ↦ by
    rw [cutback_extenderAt]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hγ h

/-- Indexed initial segment $\mathcal{M} \parallel \beta :=
(J_\beta^{\vec{E}\upharpoonright\beta}, \in, \vec{E}\upharpoonright\beta, E_\beta)$. -/
noncomputable def initialSegment (M : Premouse.{u}) (β : Ordinal.{u}) : Premouse.{u} where
  height := β
  extenderAt := fun γ ↦ by classical exact if γ ≤ β then M.extenderAt γ else ∅

@[simp] theorem initialSegment_height (M : Premouse.{u}) (β : Ordinal.{u}) :
    (M.initialSegment β).height = β := rfl

@[simp] theorem initialSegment_extenderAt (M : Premouse.{u}) (β γ : Ordinal.{u}) :
    (M.initialSegment β).extenderAt γ =
      by classical exact if γ ≤ β then M.extenderAt γ else ∅ := rfl

/-- Initial-segment relation $\mathcal{N} \trianglelefteq \mathcal{M}$ on premice. -/
def IsInitialSegment (N M : Premouse.{u}) : Prop :=
  (∃ β < M.height, N = M.cutback β ∨ N = M.initialSegment β) ∨ N = M.cutback M.height ∨ N = M

theorem isInitialSegment_def (N M : Premouse.{u}) :
    N.IsInitialSegment M =
      ((∃ β < M.height, N = M.cutback β ∨ N = M.initialSegment β) ∨
        N = M.cutback M.height ∨ N = M) := rfl

@[simp, grind =] theorem isInitialSegment_iff {N M : Premouse.{u}} :
    N.IsInitialSegment M ↔
      (∃ β < M.height, N = M.cutback β ∨ N = M.initialSegment β) ∨
        N = M.cutback M.height ∨ N = M := Iff.rfl

/-- Amenability of a premouse `M`: extenders vanish above `M.height`, lie inside their stages,
and intersections of both the amenable top extender graph $\dot{F}^{\mathcal{M}}$ and the lower
extender sequence with any element of `M.universeSet` belong to `M.universeSet` (while
$\mu$-amenability of each active extender is enforced in `IsPotentialPremouse`). -/
def IsAmenable (M : Premouse.{u}) : Prop :=
  (∀ γ > M.height, M.extenderAt γ = ∅) ∧
  M.extenderAt M.height ⊆ M.universeSet ∧
  (∀ β < M.height, M.extenderAt β ⊆ (M.cutback β).universeSet) ∧
  (∀ x ∈ M.universeSet, x.sep (· ∈ M.amenableTopPred) ∈ M.universeSet) ∧
  ∀ x ∈ M.universeSet,
    x.sep (fun z ↦ ∃ β < M.height, ∃ y ∈ M.extenderAt β, z = pair β.toZFSet y) ∈ M.universeSet

theorem isAmenable_def (M : Premouse.{u}) :
    M.IsAmenable =
      ((∀ γ > M.height, M.extenderAt γ = ∅) ∧
        M.extenderAt M.height ⊆ M.universeSet ∧
        (∀ β < M.height, M.extenderAt β ⊆ (M.cutback β).universeSet) ∧
        (∀ x ∈ M.universeSet, x.sep (· ∈ M.amenableTopPred) ∈ M.universeSet) ∧
        ∀ x ∈ M.universeSet,
          x.sep (fun z ↦ ∃ β < M.height, ∃ y ∈ M.extenderAt β, z = pair β.toZFSet y) ∈
            M.universeSet) := rfl

/-- Fine-structural degree-$k$ embedding `iMap : M → MInf` preserving $\Delta_0$ and $\Sigma_k$
formulas in `Language.setWithPred` as well as equality and membership. -/
def IsFineStructuralEmbedding (k : ℕ) (M MInf : Premouse.{u}) (iMap : ZFSet.{u} → ZFSet.{u}) :
    Prop :=
  ∃ hmap : ∀ x ∈ M.universeSet, iMap x ∈ MInf.universeSet,
    (let _ : Language.setWithPred.Structure M.setClass :=
        ZFClass.setWithPredStructure M.modelPred M.setClass
     let _ : Language.setWithPred.Structure MInf.setClass :=
        ZFClass.setWithPredStructure MInf.modelPred MInf.setClass
     ∀ ⦃r : ℕ⦄ (φ : Language.setWithPred.BoundedFormula Empty r) (xs : Fin r → M.setClass),
       (φ.IsRelDelta0 ∨ φ.IsRelLevySigma k) →
       (φ.Realize Empty.elim xs ↔
         φ.Realize Empty.elim (fun j ↦ (⟨iMap (xs j).val, hmap _
             (xs j).property⟩ : MInf.setClass)))) ∧
    ∀ x ∈ M.universeSet, ∀ y ∈ M.universeSet,
      (x = y ↔ iMap x = iMap y) ∧ (x ∈ y ↔ iMap x ∈ iMap y)

/-- Base case (under standard Lean axioms): the identity map is a degree-$k$ fine-structural
self-embedding. -/
@[simp] theorem isFineStructuralEmbedding_id (k : ℕ) (M : Premouse.{u}) :
    IsFineStructuralEmbedding k M M id :=
  ⟨fun _ hx ↦ hx, fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩⟩

/-- Predicate asserting that `E ≠ ∅` is a coherent internal $(\mu, \nu)$-extender over `N` with
ordinal critical point `μ` ($\omega < \mu < \mathrm{ht}(N)$) and support bound `ν` whose exact
degree-$m$ fine-structural ultrapower (satisfying generalized Łoś's theorem and generated by
functional $\Delta_0$/$\Sigma_m$ terms over `N`, and by set functions in `N` when $m = 0$) collapses
to the well-founded transitive premouse `(U, iMap)`. -/
def IsExtenderUlt (N : Premouse.{u}) (E : ZFSet.{u}) (m : ℕ)
    (μ ν : Ordinal.{u}) (U : Premouse.{u}) (iMap : ZFSet.{u} → ZFSet.{u}) :
    Prop :=
  E ≠ ∅ ∧ Ordinal.omega0 < μ ∧ μ < N.height ∧ μ < ν ∧
  (N.extenderAt N.height = ∅ ↔ U.extenderAt U.height = ∅) ∧
  (let _ : Language.setWithPred.Structure N.setClass :=
     ZFClass.setWithPredStructure N.modelPred N.setClass
   let _ : Language.setWithPred.Structure U.setClass :=
     ZFClass.setWithPredStructure U.modelPred U.setClass
   ∃ ext : (a : Finset ν.ToType) → Filter {v : a → μ.ToType // StrictMono v},
    (∀ z ∈ E, ∃ (a : Finset ν.ToType) (X : Set {v : a → μ.ToType // StrictMono v}),
      encodeTupleSet a X ∈ N.universeSet ∧ X ∈ ext a ∧
      z = pair (encodeFinsetOrd a) (encodeTupleSet a X)) ∧
    (∀ (a : Finset ν.ToType) (X : Set {v : a → μ.ToType // StrictMono v}),
      encodeTupleSet a X ∈ N.universeSet →
      (X ∈ ext a ↔ pair (encodeFinsetOrd a) (encodeTupleSet a X) ∈ E) ∧
      (X ∈ ext a ↔ encodeIdOrderTuple a ∈ iMap (encodeTupleSet a X)) ∧
      (X ∈ ext a ∨ Xᶜ ∈ ext a)) ∧
    (∀ ⦃a b : Finset ν.ToType⦄ (hab : a ⊆ b)
      (X : Set {v : a → μ.ToType // StrictMono v}),
      encodeTupleSet a X ∈ N.universeSet →
      (X ∈ ext a ↔ ordExtenderProj hab ⁻¹' X ∈ ext b)) ∧
    ∀ (k : ℕ) (θ : Language.setWithPred.BoundedFormula Empty (k + 1))
      (p : Fin k → N.setClass) (a : Finset ν.ToType)
      (haU : encodeFinsetOrd a ∈ U.universeSet)
      (hpU : ∀ j, iMap (p j).val ∈ U.universeSet),
      (θ.IsRelDelta0 ∨ θ.IsRelLevySigma m) →
      (θ.Realize Empty.elim
          (Fin.cons (⟨encodeFinsetOrd a, haU⟩ : U.setClass)
            (fun j ↦ (⟨iMap (p j).val, hpU j⟩ : U.setClass))) ↔
        {v : {w : a → μ.ToType // StrictMono w} |
          ∃ hv : encodeOrderTuple a v ∈ N.universeSet,
            θ.Realize Empty.elim (Fin.cons (⟨encodeOrderTuple a v, hv⟩ : N.setClass) p)} ∈ ext a)) ∧
  IsFineStructuralEmbedding m N U iMap ∧
  (∀ ξ < μ, iMap ξ.toZFSet = ξ.toZFSet) ∧
  μ.toZFSet ∈ iMap μ.toZFSet ∧
  ν.toZFSet ⊆ iMap μ.toZFSet ∧
  (m = 0 → ∀ y ∈ U.universeSet,
    ∃ (f dom cod : ZFSet.{u}) (a : Finset ν.ToType),
      f ∈ N.universeSet ∧ dom ∈ N.universeSet ∧ cod ∈ N.universeSet ∧
      IsFunc dom cod f ∧ pair (encodeFinsetOrd a) y ∈ iMap f) ∧
  let _ : Language.setWithPred.Structure N.setClass :=
    ZFClass.setWithPredStructure N.modelPred N.setClass
  let _ : Language.setWithPred.Structure U.setClass :=
    ZFClass.setWithPredStructure U.modelPred U.setClass
  ∀ y ∈ U.universeSet,
    ∃ (k : ℕ) (φ : Language.setWithPred.BoundedFormula Empty (k + 2))
      (p : Fin k → N.setClass) (a : Finset ν.ToType)
      (haU : encodeFinsetOrd a ∈ U.universeSet)
      (hpU : ∀ j, iMap (p j).val ∈ U.universeSet),
      (φ.IsRelDelta0 ∨ φ.IsRelLevySigma m) ∧
      (∀ z₁ z₂ u : N.setClass,
        φ.Realize Empty.elim (Fin.cons z₁ (Fin.cons u p)) →
        φ.Realize Empty.elim (Fin.cons z₂ (Fin.cons u p)) → z₁ = z₂) ∧
      ∀ z : U.setClass, z.val = y ↔
        φ.Realize Empty.elim
          (Fin.cons z (Fin.cons ⟨encodeFinsetOrd a, haU⟩
            (fun j ↦ ⟨iMap (p j).val, hpU j⟩)))

/-- Negative witness: `∅` never witnesses `IsExtenderUlt`. -/
@[simp] theorem not_isExtenderUlt_empty (N U : Premouse.{u}) (m : ℕ) (μ ν : Ordinal.{u})
    (iMap : ZFSet.{u} → ZFSet.{u}) :
    ¬ IsExtenderUlt N ∅ m μ ν U iMap := fun h ↦ h.1 rfl

/-- Canonical Jensen $\lambda$-indexed potential premouse (Zeman 2002, §§2.5, 4.1): amenable with
coherent, $\mu$-amenable active $(\mu, \nu)$-extenders whose critical point $\mu$ is an internal
cardinal of $\mathcal{M} \mathbin{|} \beta$, whose support bound equals $\nu = i_{E_\beta}(\mu)$,
whose index satisfies canonical Jensen indexing
$\beta = (\nu^+)^{\mathrm{Ult}_0(\mathcal{M} \mathbin{|} \beta, E_\beta)}$ (with
$\omega \cdot \beta = \beta < \mathrm{ht}(U)$), and which satisfy the Jensen initial segment
condition for all whole proper initial segments. -/
def IsPotentialPremouse (M : Premouse.{u}) : Prop :=
  M.IsAmenable ∧
  ∀ β ≤ M.height, M.extenderAt β ≠ ∅ →
    ∃ (μ ν : Ordinal.{u}) (U : Premouse.{u}) (iMap : ZFSet.{u} → ZFSet.{u}),
      (M.cutback β).setClass.IsInnerModelCardinal μ ∧ μ < ν ∧ ν < β ∧
      Ordinal.omega0 * β = β ∧ β < U.height ∧
      IsExtenderUlt (M.cutback β) (M.extenderAt β) 0 μ ν U iMap ∧
      iMap μ.toZFSet = ν.toZFSet ∧
      U.setClass.IsInnerModelCardinal β ∧ β = U.setClass.innerModelOrdSucc ν ∧
      (∀ x ∈ (M.cutback β).universeSet,
        (x = ∅ ∨ ∃ f ∈ (M.cutback β).universeSet,
          IsFunc μ.toZFSet x f ∧ ∀ z ∈ x, ∃ ξ ∈ μ.toZFSet, pair ξ z ∈ f) →
        x.sep (· ∈ M.extenderAt β) ∈ (M.cutback β).universeSet) ∧
      U.IsAmenable ∧ (∀ γ < β, U.extenderAt γ = M.extenderAt γ) ∧ U.extenderAt β = ∅ ∧
      ∀ (η : Ordinal.{u}) (W : Premouse.{u}) (jMap : ZFSet.{u} → ZFSet.{u}),
        μ < η → η < ν →
        IsExtenderUlt (M.cutback β) (cutbackExtenderSet (M.extenderAt β) η) 0 μ η W jMap →
        jMap μ.toZFSet = η.toZFSet →
        ∃ γ < β, M.extenderAt γ = cutbackExtenderSet (M.extenderAt β) η

/-- Every passive premouse is amenable. -/
@[simp] theorem isAmenable_passive (α : Ordinal.{u}) : (passive.{u} α).IsAmenable := by
  have hpos : ∀ x ∈ (passive.{u} α).universeSet, 0 < α := fun x hx ↦ by
    by_contra! hle; obtain rfl : α = 0 := nonpos_iff_eq_zero.mp hle
    simp [universeSet] at hx
  refine ⟨fun _ _ ↦ rfl, empty_subset _, fun _ _ ↦ empty_subset _, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have htop : x.sep (· ∈ (passive.{u} α).amenableTopPred) = ∅ := by
      ext z; simp only [mem_sep, notMem_empty, iff_false, not_and]
      rintro _ ⟨_, _, Y, _, hYne, hYiff, _⟩
      exact hYne (ZFSet.ext fun a ↦ by simp [hYiff a])
    exact htop ▸ empty_mem_premouseStage_of_pos _ (hpos x hx)
  · have hs : x.sep (fun z ↦ ∃ β < α, ∃ y ∈ (passive.{u} α).extenderAt β,
        z = pair β.toZFSet y) = ∅ := by ext z; simp
    exact hs ▸ empty_mem_premouseStage_of_pos _ (hpos x hx)

/-- Every passive premouse is a potential premouse. -/
@[simp] theorem isPotentialPremouse_passive (α : Ordinal.{u}) :
    (passive.{u} α).IsPotentialPremouse :=
  ⟨isAmenable_passive α, fun _ _ hne ↦ (hne rfl).elim⟩

/-- Sharpness witness: height $0$ with a nonempty top extender is not a potential premouse. -/
theorem not_isPotentialPremouse_nonempty_zero :
    ¬ (⟨(0 : Ordinal.{u}), fun _ ↦ {∅}⟩ : Premouse.{u}).IsPotentialPremouse := fun h ↦ by
  simpa [universeSet] using h.1.2.1 (mem_singleton.mpr rfl)

/-- Fine-structural acceptability of a premouse `M`: whenever stage $\beta + 1$ adds a new subset
of an ordinal $\tau < \omega \cdot \beta$, it contains a surjection $\tau \twoheadrightarrow
\omega \cdot \beta$. -/
def IsAcceptable (M : Premouse.{u}) : Prop :=
  ∀ β < M.height, ∀ τ < Ordinal.omega0 * β,
    (∃ X ∈ (M.cutback (β + 1)).universeSet, X ⊆ τ.toZFSet ∧ X ∉ (M.cutback β).universeSet) →
    ∃ f ∈ (M.cutback (β + 1)).universeSet,
      IsFunc τ.toZFSet (Ordinal.omega0 * β).toZFSet f ∧
      ∀ ξ < Ordinal.omega0 * β, ∃ ζ < τ, pair ζ.toZFSet ξ.toZFSet ∈ f

/-- Fine-structural $\Sigma_m$ projectum $\rho_m(\mathcal{M})$ of a premouse `M`. -/
noncomputable def projectum (M : Premouse.{u}) (m : ℕ) : Ordinal.{u} :=
  relSigmaProjectum M.modelPred M.height m M.universeSet

@[simp] theorem projectum_zero (M : Premouse.{u}) :
    M.projectum 0 = Ordinal.omega0 * M.height := by
  simp [projectum, relSigmaProjectum]

/-- Fine-structural $\Sigma_m$ Skolem hull of $\rho \cup p$ inside `M`. -/
def sigmaHull (M : Premouse.{u}) (m : ℕ) (ρ : Ordinal.{u}) (p : List Ordinal.{u}) :
    Set ZFSet.{u} :=
  {y : ZFSet.{u} | ∃ hy : y ∈ M.universeSet,
    let _ : Language.setWithPred.Structure M.setClass :=
      ZFClass.setWithPredStructure M.modelPred M.setClass
    ∃ (r : ℕ) (φ : Language.setWithPred.BoundedFormula Empty ((r + p.length) + 1))
      (ξ : Fin r → Ordinal.{u})
      (hξM : ∀ i, (ξ i).toZFSet ∈ M.universeSet)
      (hpM : ∀ j : Fin p.length, (p.get j).toZFSet ∈ M.universeSet),
      (∀ i, ξ i < ρ) ∧ φ.IsRelLevySigma m ∧
      ∀ z : M.setClass, z = ⟨y, hy⟩ ↔
        φ.Realize Empty.elim
          (Fin.cons z (@Fin.addCases r p.length (fun _ ↦ M.setClass)
            (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩) (fun j ↦ ⟨(p.get j).toZFSet, hpM j⟩)))}

/-- Predicate asserting that strictly decreasing `p` generates all of `M` over `M.projectum m`. -/
def IsHullParam (M : Premouse.{u}) (m : ℕ) (p : List Ordinal.{u}) : Prop :=
  p.Pairwise (· > ·) ∧ (∀ ξ ∈ p, ξ < Ordinal.omega0 * M.height) ∧
  ∀ y ∈ M.universeSet, y ∈ M.sigmaHull m (M.projectum m) p

/-- Fine-structural $m$-good parameter tuple `p` defining a new $\Sigma_m^{\mathcal{M}}$ subset of
`M.projectum m` from parameters in `M.projectum m ∪ p` (Zeman 2002, §1.11). -/
def IsGoodParam (M : Premouse.{u}) (m : ℕ) (p : List Ordinal.{u}) : Prop :=
  p.Pairwise (· > ·) ∧ (∀ ξ ∈ p, ξ < Ordinal.omega0 * M.height) ∧
  let _ : Language.setWithPred.Structure M.setClass :=
    ZFClass.setWithPredStructure M.modelPred M.setClass
  ∃ (X : Set Ordinal.{u}) (r : ℕ)
    (φ : Language.setWithPred.BoundedFormula Empty ((r + p.length) + 1))
    (ξ : Fin r → Ordinal.{u})
    (hξM : ∀ i, (ξ i).toZFSet ∈ M.universeSet)
    (hpM : ∀ j : Fin p.length, (p.get j).toZFSet ∈ M.universeSet),
    (∀ α ∈ X, α < M.projectum m) ∧
    (¬ ∃ s ∈ M.universeSet, ∀ z, z ∈ s ↔ ∃ α ∈ X, z = α.toZFSet) ∧
    (∀ i, ξ i < M.projectum m) ∧ φ.IsRelLevySigma m ∧
    ∀ (α : Ordinal.{u}) (hα : α.toZFSet ∈ M.universeSet), α < M.projectum m →
      (α ∈ X ↔ φ.Realize Empty.elim
        (Fin.cons ⟨α.toZFSet, hα⟩ (@Fin.addCases r p.length (fun _ ↦ M.setClass)
          (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩) (fun j ↦ ⟨(p.get j).toZFSet, hpM j⟩))))

/-- Generalized $m$-solidity of parameter slice `pCur` over cumulative prefix `pPrev` (Mitchell–
Steel 1994, Def. 2.8.1; Zeman 2002, §1.12): for each entry $\alpha = p_{\mathrm{cur}}[j]$, `M`
contains a transitive generalized witness structure `(wSet, wPred)` realizing the exact same
$\Sigma_m$ formulas on ordinals $< \alpha$ as `(M, pPrev ++ pCur.take j)`. -/
def IsSolidParamOver (M : Premouse.{u}) (m : ℕ) (pPrev pCur : List Ordinal.{u}) : Prop :=
  let _ : Language.setWithPred.Structure M.setClass :=
    ZFClass.setWithPredStructure M.modelPred M.setClass
  ∀ j : Fin pCur.length,
    let q := pPrev ++ pCur.take j.val
    ∃ (wSet wPred : ZFSet.{u}) (hsub : (pCur.get j).toZFSet ⊆ wSet),
      wSet ∈ M.universeSet ∧ wPred ∈ M.universeSet ∧ wSet.IsTransitive ∧
      let _ : Language.setWithPred.Structure (wSet : ZFClass.{u}) :=
        ZFClass.setWithPredStructure (wPred : ZFClass.{u}) (wSet : ZFClass.{u})
      ∃ (hqM : ∀ i : Fin q.length, (q.get i).toZFSet ∈ M.universeSet)
        (qBar : Fin q.length → (wSet : ZFClass.{u})),
        ∀ (r : ℕ) (φ : Language.setWithPred.BoundedFormula Empty (r + q.length))
          (ξ : Fin r → Ordinal.{u}) (hξ : ∀ i, ξ i < pCur.get j)
          (hξM : ∀ i, (ξ i).toZFSet ∈ M.universeSet),
          φ.IsRelLevySigma m →
          (φ.Realize Empty.elim (@Fin.addCases r q.length (fun _ ↦ M.setClass)
              (fun i ↦ ⟨(ξ i).toZFSet, hξM i⟩) (fun i ↦ ⟨(q.get i).toZFSet, hqM i⟩)) ↔
            φ.Realize Empty.elim (@Fin.addCases r q.length (fun _ ↦ (wSet : ZFClass.{u}))
              (fun i ↦ ⟨(ξ i).toZFSet, hsub (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hξ i))⟩) qBar))

/-- Standard parameter $p_m(\mathcal{M})$: lexicographically minimal $m$-good parameter. -/
def IsStandardParam (M : Premouse.{u}) (m : ℕ) (p : List Ordinal.{u}) : Prop :=
  M.IsGoodParam m p ∧ ∀ q : List Ordinal.{u}, M.IsGoodParam m q → ¬ List.Lex (· < ·) q p

/-- Cumulative standard parameter sequence $\vec{p}_n(\mathcal{M}) = p_1(\mathcal{M}) \mathbin{++}
\dots \mathbin{++} p_n(\mathcal{M})$ witnessing solidity, universality, and full $\Sigma_m$-hull
generation for all $1 \le m \le n$ (Zeman 2002, §§1.11–1.12). -/
def IsStandardParamSeq (M : Premouse.{u}) : ℕ → List Ordinal.{u} → Prop
  | 0, p => p = []
  | n + 1, p =>
    ∃ pPrev pCur : List Ordinal.{u},
      p = pPrev ++ pCur ∧
      M.IsStandardParamSeq n pPrev ∧
      pCur.Pairwise (· > ·) ∧
      (∀ ξ ∈ pCur, M.projectum (n + 1) ≤ ξ ∧ ξ < M.projectum n) ∧
      M.IsGoodParam (n + 1) (pPrev ++ pCur) ∧
      (∀ q : List Ordinal.{u}, q.Pairwise (· > ·) → (∀ ξ ∈ q, ξ < M.projectum n) →
        M.IsGoodParam (n + 1) (pPrev ++ q) → ¬ List.Lex (· < ·) q pCur) ∧
      M.IsSolidParamOver (n + 1) pPrev pCur ∧
      M.IsHullParam (n + 1) (pPrev ++ pCur)

/-- Fine-structural $(n + 1)$-soundness of a premouse `N`: existence of a solid, hull-generating
cumulative standard parameter sequence $\vec{p}_{n + 1}(\mathcal{N})$. -/
def IsLevelSound (N : Premouse.{u}) (n : ℕ) : Prop :=
  ∃ p : List Ordinal.{u}, N.IsStandardParamSeq (n + 1) p

/-- Canonical Jensen $\lambda$-indexed premouse: acceptable potential premouse whose every proper
initial segment (both passive $\mathcal{M} \mathbin{|} \beta$ and indexed
$\mathcal{M} \parallel \beta$) is fine-structurally sound at every level $n < \omega$. -/
def IsPremouse (M : Premouse.{u}) : Prop :=
  M.IsPotentialPremouse ∧ M.IsAcceptable ∧
    ∀ β < M.height, ∀ n : ℕ, (M.cutback β).IsLevelSound n ∧ (M.initialSegment β).IsLevelSound n

theorem isPremouse_def (M : Premouse.{u}) :
    M.IsPremouse = (M.IsPotentialPremouse ∧ M.IsAcceptable ∧
      ∀ β < M.height, ∀ n : ℕ,
        (M.cutback β).IsLevelSound n ∧ (M.initialSegment β).IsLevelSound n) := rfl

@[grind =] theorem isPremouse_iff {M : Premouse.{u}} :
    M.IsPremouse ↔ M.IsPotentialPremouse ∧ M.IsAcceptable ∧
      ∀ β < M.height, ∀ n : ℕ,
        (M.cutback β).IsLevelSound n ∧ (M.initialSegment β).IsLevelSound n := Iff.rfl

/-- $k$-sound premouse ($k < \omega$). -/
def IsKSound (M : Premouse.{u}) (k : ℕ) : Prop :=
  M.IsPremouse ∧ ∀ n < k, M.IsLevelSound n

theorem isKSound_def (M : Premouse.{u}) (k : ℕ) :
    M.IsKSound k = (M.IsPremouse ∧ ∀ n < k, M.IsLevelSound n) := rfl

@[grind =] theorem isKSound_iff {M : Premouse.{u}} {k : ℕ} :
    M.IsKSound k ↔ M.IsPremouse ∧ ∀ n < k, M.IsLevelSound n := Iff.rfl

/-- **Mitchell–Steel Tameness**: no active extender on the sequence of `M` overlaps a Woodin
cardinal of its own stage; that is, for every active stage $\nu \le \mathrm{ht}(\mathcal{M})$
with critical point $\mu$, no ordinal $\delta \in (\mu, \nu)$ is Woodin in
$\mathcal{M} \mathbin{|} \nu$. -/
def IsTame (M : Premouse.{u}) : Prop :=
  ∀ ν ≤ M.height, M.extenderAt ν ≠ ∅ →
    ∀ (μ η : Ordinal.{u}) (U : Premouse.{u}) (iMap : ZFSet.{u} → ZFSet.{u}),
      IsExtenderUlt (M.cutback ν) (M.extenderAt ν) 0 μ η U iMap →
        ∀ δ : Ordinal.{u}, μ < δ → δ < ν → ¬ (M.cutback ν).setClass.IsWoodinInModel δ

theorem isTame_def (M : Premouse.{u}) :
    M.IsTame =
      (∀ ν ≤ M.height, M.extenderAt ν ≠ ∅ →
        ∀ (μ η : Ordinal.{u}) (U : Premouse.{u}) (iMap : ZFSet.{u} → ZFSet.{u}),
          IsExtenderUlt (M.cutback ν) (M.extenderAt ν) 0 μ η U iMap →
            ∀ δ : Ordinal.{u}, μ < δ → δ < ν → ¬ (M.cutback ν).setClass.IsWoodinInModel δ) := rfl

/-- Base case (under standard Lean axioms): every passive premouse is tame. -/
@[simp] theorem isTame_passive (α : Ordinal.{u}) : (passive.{u} α).IsTame :=
  fun _ _ hne ↦ (hne rfl).elim

/-- Premouse below one Woodin cardinal: no initial segment of `M` has an internal Woodin
cardinal. -/
def HasNoWoodinInitialSegment (M : Premouse.{u}) : Prop :=
  ∀ N : Premouse.{u}, N.IsInitialSegment M → ∀ δ : Ordinal.{u}, ¬ N.setClass.IsWoodinInModel δ

theorem hasNoWoodinInitialSegment_def (M : Premouse.{u}) :
    M.HasNoWoodinInitialSegment =
      (∀ N : Premouse.{u}, N.IsInitialSegment M →
        ∀ δ : Ordinal.{u}, ¬ N.setClass.IsWoodinInModel δ) := rfl

/-- Under standard Lean axioms, every premouse with no Woodin initial segment is tame. -/
theorem HasNoWoodinInitialSegment.isTame {M : Premouse.{u}}
    (h : M.HasNoWoodinInitialSegment) : M.IsTame := by
  intro ν hν _ _ _ _ _ _ δ _ _
  rcases hν.lt_or_eq with hlt | rfl
  · exact h (M.cutback ν) (Or.inl ⟨ν, hlt, Or.inl rfl⟩) δ
  · exact h (M.cutback M.height) (Or.inr (Or.inl rfl)) δ

private lemma isStandardParamSeq_passive_zero :
    ∀ k : ℕ, (passive.{u} 0).IsStandardParamSeq k []
  | 0 => rfl
  | n + 1 => by
    refine ⟨[], [], rfl, isStandardParamSeq_passive_zero n, List.Pairwise.nil,
      fun _ h ↦ (List.not_mem_nil h).elim, ?_, fun _ _ _ _ hlex ↦ ?_, fun j ↦ j.elim0,
      ⟨List.Pairwise.nil, fun _ h ↦ (List.not_mem_nil h).elim,
        fun _ hy ↦ (notMem_empty _ (universeSet_passive_zero ▸ hy)).elim⟩⟩
    · refine ⟨List.Pairwise.nil, fun _ h ↦ (List.not_mem_nil h).elim, ∅, 0, BoundedFormula.falsum,
        finZeroElim, fun i ↦ i.elim0, fun j ↦ j.elim0, fun _ h ↦ h.elim,
        fun ⟨_, hs, _⟩ ↦ notMem_empty _ (universeSet_passive_zero ▸ hs), fun i ↦ i.elim0,
        (BoundedFormula.IsRelDelta0.falsum.isRelLevySigma_and_pi (n + 1)).1,
        fun _ hα _ ↦ (notMem_empty _ (universeSet_passive_zero ▸ hα)).elim⟩
    · cases hlex

/-- Base case (under standard Lean axioms): passive $J_0$ is sound at every level $n$. -/
@[simp] theorem isLevelSound_passive_zero (n : ℕ) : (passive.{u} 0).IsLevelSound n :=
  ⟨[], isStandardParamSeq_passive_zero (n + 1)⟩

/-- Base case (under standard Lean axioms): passive $J_1$ is a premouse. -/
@[simp] theorem isPremouse_passive_one : (passive.{u} 1).IsPremouse := by
  refine ⟨isPotentialPremouse_passive 1, fun β hβ τ hτ ↦ ?_, fun β hβ n ↦ ?_⟩
  · obtain rfl : β = 0 := Order.lt_one_iff.mp hβ
    simp at hτ
  · obtain rfl : β = 0 := Order.lt_one_iff.mp hβ
    have hcut : (passive.{u} 1).cutback 0 = passive.{u} 0 := by ext <;> simp
    have hinit : (passive.{u} 1).initialSegment 0 = passive.{u} 0 := by ext <;> simp
    exact ⟨hcut ▸ isLevelSound_passive_zero n, hinit ▸ isLevelSound_passive_zero n⟩

/-- Sharpness witness: height $0$ with a nonempty top extender is not a premouse. -/
theorem not_isPremouse_nonempty_zero :
    ¬ (⟨(0 : Ordinal.{u}), fun _ ↦ {∅}⟩ : Premouse.{u}).IsPremouse :=
  fun h ↦ not_isPotentialPremouse_nonempty_zero h.1

/-- Non-vacuity: passive $J_1$ has a nontrivial universe (containing `∅` and `{∅}`). -/
theorem nontrivial_universeSet_passive_one :
    Nontrivial (passive.{u} 1).setClass := by
  have huniv : (passive.{u} 1).universeSet =
      relRudClosure {z : ZFSet.{u} | ∃ γ ≤ (0 : Ordinal.{u}), ∃ x ∈ (∅ : ZFSet.{u}),
        z = pair γ.toZFSet x} (insert ∅ ∅) := by
    dsimp only [universeSet, passive]
    rw [← zero_add (1 : Ordinal.{u}), premouseStage_add_one, premouseStage_zero]
  refine ⟨⟨⟨∅, mem_setClass_iff.mpr (huniv ▸ empty_mem_relRudClosure _ _)⟩,
    ⟨{∅}, mem_setClass_iff.mpr (huniv ▸ singleton_empty_mem_relRudClosure _ _)⟩, fun h ↦ ?_⟩⟩
  have hEq : (∅ : ZFSet.{u}) = {∅} := congrArg Subtype.val h
  have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.mpr rfl
  rw [← hEq] at hm
  exact notMem_empty ∅ hm

/-- Sharpness witness: the constant empty map is not a fine-structural embedding on $J_1$. -/
theorem not_isFineStructuralEmbedding_const_empty_passive_one (k : ℕ) :
    ¬ IsFineStructuralEmbedding k (passive.{u} 1) (passive.{u} 1) (fun _ ↦ ∅) :=
  fun ⟨_, _, hinj⟩ ↦ by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hne⟩ := nontrivial_universeSet_passive_one.{u}
    exact hne (Subtype.ext ((hinj a ha b hb).1.mpr rfl))

end Premouse

end ZFSet

