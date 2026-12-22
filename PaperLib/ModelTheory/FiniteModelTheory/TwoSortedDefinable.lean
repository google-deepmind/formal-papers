/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.FiniteModelTheory.TwoSortedIFP

/-!
# Relation-Variable Substitution, Uniform Definability, Queries, and Canonization

This module builds on `PaperLib.ModelTheory.FiniteModelTheory.TwoSortedIFP` to provide:

* Capture-avoiding relation-variable substitution (`Formula.substRelAt`, `Formula.substRel`, and
  `Formula.realize_substRel`).
* The compositional uniform `Definable` combinator API for synthesizing `FPC`, `FP + rk`, and
  `FP + ord` formulas.
* Concrete finite structures (`FinStructure`), isomorphism-invariant Boolean queries (`Query`),
  logic expressive-power relations (`LogicExt.DefinableQuery`, `LogicExt.Le`, `LogicExt.Lt`), and
  definable canonization (`LogicExt.Canonizes`).

## Main definitions

* `PaperLib.FiniteModelTheory.Formula.substRel`: capture-avoiding substitution for the head
  relation variable in a two-sorted IFP formula.
* `PaperLib.FiniteModelTheory.Definable`: uniform definability predicate over structure families.
* `PaperLib.FiniteModelTheory.FinStructure`, `PaperLib.FiniteModelTheory.Query`: finite
  structures on `Fin n` and isomorphism-invariant Boolean queries.
* `PaperLib.FiniteModelTheory.LogicExt.DefinableQuery`, `LogicExt.Le`, `LogicExt.Lt`,
  `LogicExt.Canonizes`: query definability, expressive power comparison, and canonization.

## Main results

* `PaperLib.FiniteModelTheory.Formula.realize_substRel`: soundness of head relation-variable
  substitution.
* `PaperLib.FiniteModelTheory.LogicExt.fpc_le`: `FPC` embeds into every extension `ext`.

## References

* A. Dawar, M. Grohe, B. Holm, and B. Laubner, *Logics with rank operators*, Proc. 24th IEEE LICS,
  2009, pp. 113–122.
* M. Otto, *Bounded Variable Logics and Counting*, Lecture Notes in Logic **9**, Springer, 1997.
* Anatole Dahan, *Group Order Logic*, arXiv:2505.15359 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.FiniteModelTheory

universe u

variable {sig : TypedSignature} {ext : LogicExt}

namespace Formula

/-- Split a relation variable across a prefix context `Δ`. -/
@[expose] def RelVar.split {Γ : List (ℕ × ℕ)} {ar : ℕ × ℕ} (Δ : List (ℕ × ℕ)) :
    RelVar (Δ ++ Γ) ar → RelVar Δ ar ⊕ RelVar Γ ar :=
  match Δ with
  | [] => fun r => .inr r
  | _ :: Δ => fun r =>
    match r with
    | .here => .inl .here
    | .there r =>
      match RelVar.split Δ r with
      | .inl r => .inl (.there r)
      | .inr r => .inr r

/-- Lift an outer relation variable through a prefix context `Δ`. -/
@[expose] def RelVar.lift {Γ : List (ℕ × ℕ)} {ar : ℕ × ℕ} (Δ : List (ℕ × ℕ))
    (r : RelVar Γ ar) : RelVar (Δ ++ Γ) ar :=
  match Δ with
  | [] => r
  | _ :: Δ => .there (RelVar.lift Δ r)

/-- Embed a relation variable from `Δ` into `Δ ++ Γ`. -/
@[expose] def RelVar.embedLeft {Γ : List (ℕ × ℕ)} {ar : ℕ × ℕ} :
    (Δ : List (ℕ × ℕ)) → RelVar Δ ar → RelVar (Δ ++ Γ) ar
  | _ :: _, .here => .here
  | _ :: Δ, .there r => .there (RelVar.embedLeft Δ r)

/-- Extend a relation valuation by a local prefix `δ`. -/
@[expose] def RelEnv.append {Γ Δ : List (ℕ × ℕ)} {A : Type u} [Fintype A]
    (δ : RelEnv Δ A) (ρ : RelEnv Γ A) : RelEnv (Δ ++ Γ) A :=
  fun r => Sum.elim (fun r => δ r) (fun r => ρ r) (RelVar.split Δ r)

@[simp] theorem RelVar.split_lift {Γ : List (ℕ × ℕ)} {ar : ℕ × ℕ} (Δ : List (ℕ × ℕ))
    (r : RelVar Γ ar) : RelVar.split Δ (RelVar.lift Δ r) = .inr r := by
  induction Δ with
  | nil => rfl
  | cons _ _ ih => simp [RelVar.split, RelVar.lift, ih]

@[simp] theorem RelVar.split_embedLeft {Γ : List (ℕ × ℕ)} {ar : ℕ × ℕ} (Δ : List (ℕ × ℕ))
    (r : RelVar Δ ar) : RelVar.split (Γ := Γ) Δ (RelVar.embedLeft Δ r) = .inl r := by
  induction r with
  | here => rfl
  | there r ih => simp [RelVar.split, RelVar.embedLeft, ih]

/-- Lift a relation-variable map under one head binder. -/
@[expose] def RelVar.mapHead {Γ Γ' : List (ℕ × ℕ)} {ar₀ : ℕ × ℕ}
    (f : ∀ {ar}, RelVar Γ ar → RelVar Γ' ar) :
    ∀ {ar}, RelVar (ar₀ :: Γ) ar → RelVar (ar₀ :: Γ') ar
  | _, .here => .here
  | _, .there r => .there (f r)

/-- Map relation variables through a context-preserving function `f`. -/
@[expose] def mapRelVar {Γ Γ' : List (ℕ × ℕ)} (f : ∀ {ar}, RelVar Γ ar → RelVar Γ' ar) :
    {α β : Type} → Formula sig ext Γ α β → Formula sig ext Γ' α β
  | _, _, .eqE x y => .eqE x y
  | _, _, .eqN x y => .eqN x y
  | _, _, .leN x y => .leN x y
  | _, _, .rel r aE aN => .rel r aE aN
  | _, _, .relVar r aE aN => .relVar (f r) aE aN
  | _, _, .neg φ => .neg (mapRelVar f φ)
  | _, _, .conj φ ψ => .conj (mapRelVar f φ) (mapRelVar f ψ)
  | _, _, .exE φ => .exE (mapRelVar f φ)
  | _, _, .exN φ => .exN (mapRelVar f φ)
  | _, _, .count φ μ => .count (mapRelVar f φ) μ
  | _, _, .ifp e n body aE aN => .ifp e n (mapRelVar (RelVar.mapHead f) body) aE aN
  | _, _, .ord h pe pn se sn body aN => .ord h pe pn se sn (mapRelVar f body) aN
  | _, _, .rk h xe xn ye yn mn body piA outA =>
    .rk h xe xn ye yn mn (mapRelVar f body) piA outA

/-- Semantics of `mapRelVar`. -/
theorem realize_mapRelVar (S : TwoSortedStructure.{u} sig) {Γ Γ' α β}
    (f : ∀ {ar}, RelVar Γ ar → RelVar Γ' ar) (φ : Formula sig ext Γ α β)
    (ρ : RelEnv Γ' S.A) (vE : α → S.A) (vN : β → NumSort S.A) :
    (mapRelVar f φ).Realize S ρ vE vN ↔ φ.Realize S (fun r => ρ (f r)) vE vN := by
  induction φ generalizing Γ' with
  | eqE _ _ | eqN _ _ | leN _ _ | rel _ _ _ | relVar _ _ _ => rfl
  | neg _ ih => exact not_congr (ih f ρ vE vN)
  | conj _ _ ih1 ih2 => exact and_congr (ih1 f ρ vE vN) (ih2 f ρ vE vN)
  | exE _ ih => exact exists_congr fun a => ih f ρ _ vN
  | exN _ ih => exact exists_congr fun m => ih f ρ vE _
  | count φ μ ih =>
    simp only [mapRelVar, realize_count]
    have hsub : {a : S.A // (mapRelVar f φ).Realize S ρ (Option.elim · a vE) vN} =
        {a : S.A // φ.Realize S (fun r => ρ (f r)) (Option.elim · a vE) vN} := by
      congr 1; funext a; exact propext (ih f ρ _ vN)
    rw [hsub]
  | ifp e n body aE aN ih =>
    simp only [mapRelVar, realize_ifp]
    have hstep : (fun R : Set (Tuple S.A (e, n)) =>
        {t : Tuple S.A (e, n) |
          (mapRelVar (RelVar.mapHead f) body).Realize S (RelEnv.cons R ρ)
            (Sum.elim vE t.1) (Sum.elim vN t.2)}) =
        (fun R => {t : Tuple S.A (e, n) | body.Realize S (RelEnv.cons R (fun r => ρ (f r)))
          (Sum.elim vE t.1) (Sum.elim vN t.2)}) := by
      funext R; ext t
      simp only [Set.mem_ofPred_eq]
      rw [ih (RelVar.mapHead f) (RelEnv.cons R ρ)]
      refine iff_of_eq (congrArg (fun ρ' => body.Realize S ρ' _ _) ?_)
      funext ar' r; cases r <;> rfl
    rw [hstep]
  | ord _ pe pn se sn body aN ih =>
    simp only [mapRelVar, realize_ord]
    have hP : (fun p : Tuple S.A (pe, pn) =>
        {st : Tuple S.A (se, sn) × Tuple S.A (se, sn) |
          (mapRelVar f body).Realize S ρ
            (Sum.elim (Sum.elim vE p.1) (Sum.elim st.1.1 st.2.1))
            (Sum.elim (Sum.elim vN p.2) (Sum.elim st.1.2 st.2.2))}) =
        (fun p => {st | body.Realize S (fun r => ρ (f r))
          (Sum.elim (Sum.elim vE p.1) (Sum.elim st.1.1 st.2.1))
          (Sum.elim (Sum.elim vN p.2) (Sum.elim st.1.2 st.2.2))}) := by
      funext p; ext st; exact ih f ρ _ _
    rw [hP]
  | rk _ xe xn ye yn mn body piA outA ih =>
    simp only [mapRelVar, realize_rk]
    have hR : {q : Tuple S.A (xe, xn) × Tuple S.A (ye, yn) × ℕ |
        ∃ m : Fin mn → NumSort S.A, radixVal (Fintype.card S.A + 1) m = q.2.2 ∧
          (mapRelVar f body).Realize S ρ (Sum.elim (Sum.elim vE q.1.1) q.2.1.1)
            (Sum.elim (Sum.elim (Sum.elim vN q.1.2) q.2.1.2) m)} =
        {q | ∃ m : Fin mn → NumSort S.A, radixVal (Fintype.card S.A + 1) m = q.2.2 ∧
          body.Realize S (fun r => ρ (f r)) (Sum.elim (Sum.elim vE q.1.1) q.2.1.1)
            (Sum.elim (Sum.elim (Sum.elim vN q.1.2) q.2.1.2) m)} := by
      ext q; exact exists_congr fun m => and_congr_right fun _ => ih f ρ _ _
    rw [hR]

/-- Weaken a formula by adding a fresh unused relation variable at the head of the context. -/
@[expose] def weakenRel {Γ α β} (ar : ℕ × ℕ) (φ : Formula sig ext Γ α β) :
    Formula sig ext (ar :: Γ) α β :=
  mapRelVar RelVar.there φ

/-- Semantics of `weakenRel` under `RelEnv.cons`. -/
@[simp] theorem realize_weakenRel (S : TwoSortedStructure.{u} sig) {Γ α β} (ar : ℕ × ℕ)
    (φ : Formula sig ext Γ α β) (R : Set (Tuple S.A ar)) (ρ : RelEnv Γ S.A)
    (vE : α → S.A) (vN : β → NumSort S.A) :
    (weakenRel ar φ).Realize S (RelEnv.cons R ρ) vE vN ↔ φ.Realize S ρ vE vN := by
  rw [weakenRel, realize_mapRelVar]; rfl

/-- Capture-avoiding substitution of a relation variable at depth `Δ` by a formula `ψ`. -/
@[expose] def substRelAt {Γ : List (ℕ × ℕ)} {ar : ℕ × ℕ} :
    (Δ : List (ℕ × ℕ)) → {α β : Type} →
    Formula sig ext (Δ ++ ar :: Γ) α β →
    Formula sig ext (Δ ++ Γ) (α ⊕ Fin ar.1) (β ⊕ Fin ar.2) →
    Formula sig ext (Δ ++ Γ) α β
  | _, _, _, .eqE x y, _ => .eqE x y
  | _, _, _, .eqN x y, _ => .eqN x y
  | _, _, _, .leN x y, _ => .leN x y
  | _, _, _, .rel r aE aN, _ => .rel r aE aN
  | Δ, _, _, .relVar r aE aN, ψ =>
    match RelVar.split Δ r with
    | .inl r' => .relVar (RelVar.embedLeft Δ r') aE aN
    | .inr .here => ψ.relabel (Sum.elim id aE) (Sum.elim id aN)
    | .inr (.there r') => .relVar (RelVar.lift Δ r') aE aN
  | Δ, _, _, .neg φ, ψ => .neg (substRelAt Δ φ ψ)
  | Δ, _, _, .conj φ₁ φ₂, ψ => .conj (substRelAt Δ φ₁ ψ) (substRelAt Δ φ₂ ψ)
  | Δ, _, _, .exE φ, ψ => .exE (substRelAt Δ φ (ψ.relabel (Sum.map some id) id))
  | Δ, _, _, .exN φ, ψ => .exN (substRelAt Δ φ (ψ.relabel id (Sum.map some id)))
  | Δ, _, _, .count φ μ, ψ => .count (substRelAt Δ φ (ψ.relabel (Sum.map some id) id)) μ
  | Δ, _, _, .ifp e n body aE aN, ψ =>
    .ifp e n
      (substRelAt ((e, n) :: Δ) body
        (weakenRel (e, n) (ψ.relabel (Sum.map Sum.inl id) (Sum.map Sum.inl id))))
      aE aN
  | Δ, _, _, .ord h pe pn se sn body aN, ψ =>
    .ord h pe pn se sn
      (substRelAt Δ body
        (ψ.relabel (Sum.map (Sum.inl ∘ Sum.inl) id) (Sum.map (Sum.inl ∘ Sum.inl) id)))
      aN
  | Δ, _, _, .rk h xe xn ye yn mn body piA outA, ψ =>
    .rk h xe xn ye yn mn
      (substRelAt Δ body
        (ψ.relabel (Sum.map (Sum.inl ∘ Sum.inl) id)
          (Sum.map (Sum.inl ∘ Sum.inl ∘ Sum.inl) id)))
      piA outA

/-- Substitute the head relation variable `R` by a formula `ψ`. -/
@[expose] def substRel {Γ α β} {ar : ℕ × ℕ}
    (φ : Formula sig ext (ar :: Γ) α β)
    (ψ : Formula sig ext Γ (α ⊕ Fin ar.1) (β ⊕ Fin ar.2)) :
    Formula sig ext Γ α β :=
  substRelAt [] φ ψ

/-- Semantics of `substRelAt`. -/
theorem realize_substRelAt (S : TwoSortedStructure.{u} sig) {Γ : List (ℕ × ℕ)} {ar : ℕ × ℕ} :
    ∀ (Δ : List (ℕ × ℕ)) {α β : Type}
    (φ : Formula sig ext (Δ ++ ar :: Γ) α β)
    (ψ : Formula sig ext (Δ ++ Γ) (α ⊕ Fin ar.1) (β ⊕ Fin ar.2))
    (δ : RelEnv Δ S.A) (ρ : RelEnv Γ S.A) (vE : α → S.A) (vN : β → NumSort S.A),
    (substRelAt Δ φ ψ).Realize S (RelEnv.append δ ρ) vE vN ↔
      φ.Realize S
        (RelEnv.append δ
          (RelEnv.cons {t | ψ.Realize S (RelEnv.append δ ρ) (Sum.elim vE t.1) (Sum.elim vN t.2)}
            ρ))
        vE vN
  | _, _, _, .eqE _ _, _, _, _, _, _ => by simp only [substRelAt, Realize]
  | _, _, _, .eqN _ _, _, _, _, _, _ => by simp only [substRelAt, Realize]
  | _, _, _, .leN _ _, _, _, _, _, _ => by simp only [substRelAt, Realize]
  | _, _, _, .rel _ _ _, _, _, _, _, _ => by simp only [substRelAt, Realize]
  | Δ, _, _, .relVar r aE aN, ψ, δ, ρ, vE, vN => by
    unfold substRelAt
    cases hs : RelVar.split Δ r with
    | inl r' =>
      simp only [Realize, RelEnv.append, hs, RelVar.split_embedLeft, Sum.elim_inl]
    | inr r' =>
      cases r' with
      | here =>
        simp only [Realize, RelEnv.append, hs, Sum.elim_inr, RelEnv.cons,
          Set.mem_ofPred_eq, realize_relabel]
        refine iff_of_eq (congrArg₂ (Realize S ψ (RelEnv.append δ ρ)) ?_ ?_)
        · funext x; cases x <;> rfl
        · funext x; cases x <;> rfl
      | there r'' =>
        simp only [Realize, RelEnv.append, hs, RelVar.split_lift, Sum.elim_inr,
          RelEnv.cons]
  | Δ, _, _, .neg φ, ψ, δ, ρ, vE, vN => by
    simp only [substRelAt, Realize]
    exact not_congr (realize_substRelAt S Δ φ ψ δ ρ vE vN)
  | Δ, _, _, .conj φ₁ φ₂, ψ, δ, ρ, vE, vN => by
    simp only [substRelAt, Realize]
    exact and_congr (realize_substRelAt S Δ φ₁ ψ δ ρ vE vN)
      (realize_substRelAt S Δ φ₂ ψ δ ρ vE vN)
  | Δ, _, _, .exE φ, ψ, δ, ρ, vE, vN => by
    simp only [substRelAt, Realize]
    refine exists_congr fun a => ?_
    rw [realize_substRelAt S Δ φ _ δ ρ]
    refine iff_of_eq (congrArg (fun R => Realize S φ (RelEnv.append δ (RelEnv.cons R ρ)) _ _) ?_)
    ext t
    simp only [Set.mem_ofPred_eq, realize_relabel]
    refine iff_of_eq (congrArg₂ (Realize S ψ (RelEnv.append δ ρ)) ?_ rfl)
    funext x; cases x <;> rfl
  | Δ, _, _, .exN φ, ψ, δ, ρ, vE, vN => by
    simp only [substRelAt, Realize]
    refine exists_congr fun m => ?_
    rw [realize_substRelAt S Δ φ _ δ ρ]
    refine iff_of_eq (congrArg (fun R => Realize S φ (RelEnv.append δ (RelEnv.cons R ρ)) _ _) ?_)
    ext t
    simp only [Set.mem_ofPred_eq, realize_relabel]
    refine iff_of_eq (congrArg₂ (Realize S ψ (RelEnv.append δ ρ)) rfl ?_)
    funext x; cases x <;> rfl
  | Δ, _, _, .count φ μ, ψ, δ, ρ, vE, vN => by
    simp only [substRelAt, Realize]
    have hsub : {a : S.A // (substRelAt Δ φ (ψ.relabel (Sum.map some id) id)).Realize S
        (RelEnv.append δ ρ) (Option.elim · a vE) vN} =
        {a : S.A // φ.Realize S (RelEnv.append δ (RelEnv.cons
          {t | ψ.Realize S (RelEnv.append δ ρ) (Sum.elim vE t.1) (Sum.elim vN t.2)} ρ))
          (Option.elim · a vE) vN} := by
      congr 1; funext a
      rw [realize_substRelAt S Δ φ _ δ ρ]
      refine propext (iff_of_eq (congrArg (fun R =>
        Realize S φ (RelEnv.append δ (RelEnv.cons R ρ)) _ _) ?_))
      ext t
      simp only [Set.mem_ofPred_eq, realize_relabel]
      refine iff_of_eq (congrArg₂ (Realize S ψ (RelEnv.append δ ρ)) ?_ rfl)
      funext x; cases x <;> rfl
    rw [hsub]
  | Δ, _, _, .ifp e n body aE aN, ψ, δ, ρ, vE, vN => by
    simp only [substRelAt, realize_ifp]
    have hstep : (fun R : Set (Tuple S.A (e, n)) =>
        {t : Tuple S.A (e, n) | (substRelAt ((e, n) :: Δ) body
          (weakenRel (e, n) (ψ.relabel (Sum.map Sum.inl id) (Sum.map Sum.inl id)))).Realize S
            (RelEnv.cons R (RelEnv.append δ ρ)) (Sum.elim vE t.1) (Sum.elim vN t.2)}) =
        (fun R => {t : Tuple S.A (e, n) | body.Realize S
          (RelEnv.cons R (RelEnv.append δ
            (RelEnv.cons {t | ψ.Realize S (RelEnv.append δ ρ) (Sum.elim vE t.1) (Sum.elim vN t.2)}
              ρ)))
          (Sum.elim vE t.1) (Sum.elim vN t.2)}) := by
      funext R; ext t
      simp only [Set.mem_ofPred_eq]
      have hcons1 : (fun {ar'} (r : RelVar ((e, n) :: (Δ ++ Γ)) ar') =>
          RelEnv.cons R (RelEnv.append δ ρ) r) =
          (fun {ar'} (r : RelVar (((e, n) :: Δ) ++ Γ) ar') =>
            RelEnv.append (RelEnv.cons R δ) ρ r) := by
        funext ar' r; cases r with
        | here => rfl
        | there r' =>
          simp only [RelEnv.cons_there, RelEnv.append, RelVar.split]
          cases RelVar.split Δ r' <;> rfl
      have hcons2 : ∀ Q, (fun {ar'} (r : RelVar ((e, n) :: (Δ ++ ar :: Γ)) ar') =>
          RelEnv.cons R (RelEnv.append δ (RelEnv.cons Q ρ)) r) =
          (fun {ar'} (r : RelVar (((e, n) :: Δ) ++ ar :: Γ) ar') =>
            RelEnv.append (RelEnv.cons R δ) (RelEnv.cons Q ρ) r) := by
        intro Q; funext ar' r; cases r with
        | here => rfl
        | there r' =>
          simp only [RelEnv.cons_there, RelEnv.append, RelVar.split]
          cases RelVar.split Δ r' <;> rfl
      rw [hcons1, realize_substRelAt S ((e, n) :: Δ) body _ (RelEnv.cons R δ) ρ, ← hcons2]
      refine iff_of_eq (congrArg (fun Q => Realize S body (RelEnv.cons R (RelEnv.append δ
        (RelEnv.cons Q ρ))) _ _) ?_)
      ext u
      simp only [Set.mem_ofPred_eq]
      rw [weakenRel, realize_mapRelVar, realize_relabel]
      have hρ' : (fun {ar'} (r : RelVar (Δ ++ Γ) ar') =>
          (RelEnv.append (RelEnv.cons R δ) ρ) r.there) =
          (fun {ar'} (r : RelVar (Δ ++ Γ) ar') => RelEnv.append δ ρ r) := by
        funext ar' r
        simp only [RelEnv.append, RelVar.split]
        cases RelVar.split Δ r <;> rfl
      refine iff_of_eq (congrArg (fun E => Realize S ψ E _ _) hρ' |>.trans
        (congrArg₂ (Realize S ψ (RelEnv.append δ ρ)) ?_ ?_))
      · funext x; cases x <;> rfl
      · funext x; cases x <;> rfl
    rw [hstep]
  | Δ, _, _, .ord _ pe pn se sn body aN, ψ, δ, ρ, vE, vN => by
    simp only [substRelAt, realize_ord]
    have hP : (fun p : Tuple S.A (pe, pn) =>
        {st : Tuple S.A (se, sn) × Tuple S.A (se, sn) |
          (substRelAt Δ body (ψ.relabel (Sum.map (Sum.inl ∘ Sum.inl) id)
            (Sum.map (Sum.inl ∘ Sum.inl) id))).Realize S (RelEnv.append δ ρ)
            (Sum.elim (Sum.elim vE p.1) (Sum.elim st.1.1 st.2.1))
            (Sum.elim (Sum.elim vN p.2) (Sum.elim st.1.2 st.2.2))}) =
        (fun p => {st | body.Realize S
          (RelEnv.append δ
            (RelEnv.cons {t | ψ.Realize S (RelEnv.append δ ρ) (Sum.elim vE t.1) (Sum.elim vN t.2)}
              ρ))
          (Sum.elim (Sum.elim vE p.1) (Sum.elim st.1.1 st.2.1))
          (Sum.elim (Sum.elim vN p.2) (Sum.elim st.1.2 st.2.2))}) := by
      funext p; ext st
      simp only [Set.mem_ofPred_eq]
      rw [realize_substRelAt S Δ body _ δ ρ]
      refine iff_of_eq (congrArg (fun Q => Realize S body (RelEnv.append δ (RelEnv.cons Q ρ)) _ _)
        ?_)
      ext u
      simp only [Set.mem_ofPred_eq, realize_relabel]
      refine iff_of_eq (congrArg₂ (Realize S ψ (RelEnv.append δ ρ)) ?_ ?_)
      · funext x; cases x <;> rfl
      · funext x; cases x <;> rfl
    rw [hP]
  | Δ, _, _, .rk _ xe xn ye yn mn body piA outA, ψ, δ, ρ, vE, vN => by
    simp only [substRelAt, realize_rk]
    have hR : {q : Tuple S.A (xe, xn) × Tuple S.A (ye, yn) × ℕ |
        ∃ m : Fin mn → NumSort S.A, radixVal (Fintype.card S.A + 1) m = q.2.2 ∧
          (substRelAt Δ body (ψ.relabel (Sum.map (Sum.inl ∘ Sum.inl) id)
            (Sum.map (Sum.inl ∘ Sum.inl ∘ Sum.inl) id))).Realize S (RelEnv.append δ ρ)
            (Sum.elim (Sum.elim vE q.1.1) q.2.1.1)
            (Sum.elim (Sum.elim (Sum.elim vN q.1.2) q.2.1.2) m)} =
        {q | ∃ m : Fin mn → NumSort S.A, radixVal (Fintype.card S.A + 1) m = q.2.2 ∧
          body.Realize S
            (RelEnv.append δ
              (RelEnv.cons {t | ψ.Realize S (RelEnv.append δ ρ) (Sum.elim vE t.1) (Sum.elim vN t.2)}
                ρ))
            (Sum.elim (Sum.elim vE q.1.1) q.2.1.1)
            (Sum.elim (Sum.elim (Sum.elim vN q.1.2) q.2.1.2) m)} := by
      ext q
      simp only [Set.mem_ofPred_eq]
      refine exists_congr fun m => and_congr_right fun _ => ?_
      rw [realize_substRelAt S Δ body _ δ ρ]
      refine iff_of_eq (congrArg (fun Q => Realize S body (RelEnv.append δ (RelEnv.cons Q ρ)) _ _)
        ?_)
      ext u
      simp only [Set.mem_ofPred_eq, realize_relabel]
      refine iff_of_eq (congrArg₂ (Realize S ψ (RelEnv.append δ ρ)) ?_ ?_)
      · funext x; cases x <;> rfl
      · funext x; cases x <;> rfl
    rw [hR]

/-- Semantics of head relation-variable substitution `substRel`. -/
theorem realize_substRel (S : TwoSortedStructure.{u} sig) {Γ α β} {ar : ℕ × ℕ}
    (φ : Formula sig ext (ar :: Γ) α β)
    (ψ : Formula sig ext Γ (α ⊕ Fin ar.1) (β ⊕ Fin ar.2))
    (ρ : RelEnv Γ S.A) (vE : α → S.A) (vN : β → NumSort S.A) :
    (substRel φ ψ).Realize S ρ vE vN ↔
      φ.Realize S
        (RelEnv.cons {t | ψ.Realize S ρ (Sum.elim vE t.1) (Sum.elim vN t.2)} ρ) vE vN :=
  realize_substRelAt S [] φ ψ RelEnv.empty ρ vE vN

end Formula

/-! ### 6. Uniform Definability Combinators -/

/-- A predicate family `P` over structures `(S i)` and relation environments `(ρ i)` is uniformly
definable in `ext` if a single formula realizes `P` for every index `i` and assignment `(vE,
  vN)`. -/
@[expose] def Definable {sig : TypedSignature} (ext : LogicExt)
    {ι : Type*} (S : ι → TwoSortedStructure.{u} sig)
    {Γ : List (ℕ × ℕ)} (ρ : ∀ i, RelEnv Γ (S i).A)
    {α β : Type} (P : ∀ i, (α → (S i).A) → (β → NumSort (S i).A) → Prop) : Prop :=
  ∃ φ : Formula sig ext Γ α β, ∀ i vE vN, φ.Realize (S i) (ρ i) vE vN ↔ P i vE vN

namespace Definable

variable {sig : TypedSignature} {ext : LogicExt}
  {ι : Type*} {S : ι → TwoSortedStructure.{u} sig}
  {Γ : List (ℕ × ℕ)} {ρ : ∀ i, RelEnv Γ (S i).A}
  {α α' β β' : Type}
  {P Q : ∀ i, (α → (S i).A) → (β → NumSort (S i).A) → Prop}

theorem congr (hP : Definable ext S ρ P) (h : ∀ i vE vN, P i vE vN ↔ Q i vE vN) :
    Definable ext S ρ Q := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨φ, fun i vE vN => (hφ i vE vN).trans (h i vE vN)⟩

theorem ofFPC (hP : Definable .fpc S ρ P) : Definable ext S ρ P := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨Formula.ofFPC φ, fun i vE vN => (Formula.realize_ofFPC _ _ _ _ _).trans (hφ i vE vN)⟩

theorem relabel (hP : Definable ext S ρ P) (fE : α → α') (fN : β → β') :
    Definable ext S ρ (fun i vE vN => P i (vE ∘ fE) (vN ∘ fN)) := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨φ.relabel fE fN, fun i vE vN =>
    (Formula.realize_relabel _ _ _ _ _ _ _).trans (hφ i _ _)⟩

theorem truth : Definable ext S ρ (fun _ (_ : α → _) (_ : β → _) => True) :=
  ⟨.truth, fun _ _ _ => Formula.realize_truth _ _ _ _⟩

theorem falsity : Definable ext S ρ (fun _ (_ : α → _) (_ : β → _) => False) :=
  ⟨.falsity, fun _ _ _ => Formula.realize_falsity _ _ _ _⟩

theorem eqE (x y : α) : Definable ext S ρ (fun _ vE (_ : β → _) => vE x = vE y) :=
  ⟨.eqE x y, fun _ _ _ => Iff.rfl⟩

theorem eqN (x y : β) : Definable ext S ρ (fun _ (_ : α → _) vN => vN x = vN y) :=
  ⟨.eqN x y, fun _ _ _ => Iff.rfl⟩

theorem leN (x y : β) : Definable ext S ρ (fun _ (_ : α → _) vN => vN x ≤ vN y) :=
  ⟨.leN x y, fun _ _ _ => Iff.rfl⟩

theorem rel (r : sig.Rel) (aE : Fin (sig.arity r).1 → α) (aN : Fin (sig.arity r).2 → β) :
    Definable ext S ρ (fun i vE vN => (vE ∘ aE, vN ∘ aN) ∈ (S i).relMap r) :=
  ⟨.rel r aE aN, fun _ _ _ => Iff.rfl⟩

theorem relVar {ar : ℕ × ℕ} (r : RelVar Γ ar) (aE : Fin ar.1 → α) (aN : Fin ar.2 → β) :
    Definable ext S ρ (fun i vE vN => (vE ∘ aE, vN ∘ aN) ∈ ρ i r) :=
  ⟨.relVar r aE aN, fun _ _ _ => Iff.rfl⟩

theorem neg (hP : Definable ext S ρ P) :
    Definable ext S ρ (fun i vE vN => ¬ P i vE vN) := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨.neg φ, fun i vE vN => not_congr (hφ i vE vN)⟩

theorem conj (hP : Definable ext S ρ P) (hQ : Definable ext S ρ Q) :
    Definable ext S ρ (fun i vE vN => P i vE vN ∧ Q i vE vN) := by
  obtain ⟨φ, hφ⟩ := hP; obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨.conj φ ψ, fun i vE vN => and_congr (hφ i vE vN) (hψ i vE vN)⟩

theorem disj (hP : Definable ext S ρ P) (hQ : Definable ext S ρ Q) :
    Definable ext S ρ (fun i vE vN => P i vE vN ∨ Q i vE vN) := by
  obtain ⟨φ, hφ⟩ := hP; obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ.disj ψ, fun i vE vN => (Formula.realize_disj _ _ _ _ _ _).trans
    (or_congr (hφ i vE vN) (hψ i vE vN))⟩

theorem imp (hP : Definable ext S ρ P) (hQ : Definable ext S ρ Q) :
    Definable ext S ρ (fun i vE vN => P i vE vN → Q i vE vN) := by
  obtain ⟨φ, hφ⟩ := hP; obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ.imp ψ, fun i vE vN => (Formula.realize_imp _ _ _ _ _ _).trans
    (imp_congr (hφ i vE vN) (hψ i vE vN))⟩

theorem iff (hP : Definable ext S ρ P) (hQ : Definable ext S ρ Q) :
    Definable ext S ρ (fun i vE vN => P i vE vN ↔ Q i vE vN) := by
  obtain ⟨φ, hφ⟩ := hP; obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ.iff ψ, fun i vE vN => (Formula.realize_iff _ _ _ _ _ _).trans
    (iff_congr (hφ i vE vN) (hψ i vE vN))⟩

theorem exE {P : ∀ i, (S i).A → (α → (S i).A) → (β → NumSort (S i).A) → Prop}
    (hP : Definable ext S ρ (fun i vE vN => P i (vE none) (fun x => vE (some x)) vN)) :
    Definable ext S ρ (fun i vE vN => ∃ a, P i a vE vN) := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨.exE φ, fun i vE vN => exists_congr fun a => hφ i _ vN⟩

theorem allE {P : ∀ i, (S i).A → (α → (S i).A) → (β → NumSort (S i).A) → Prop}
    (hP : Definable ext S ρ (fun i vE vN => P i (vE none) (fun x => vE (some x)) vN)) :
    Definable ext S ρ (fun i vE vN => ∀ a, P i a vE vN) := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨.allE φ, fun i vE vN => (Formula.realize_allE _ _ _ _ _).trans
    (forall_congr' fun a => hφ i _ vN)⟩

theorem exN {P : ∀ i, NumSort (S i).A → (α → (S i).A) → (β → NumSort (S i).A) → Prop}
    (hP : Definable ext S ρ (fun i vE vN => P i (vN none) vE (fun x => vN (some x)))) :
    Definable ext S ρ (fun i vE vN => ∃ m, P i m vE vN) := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨.exN φ, fun i vE vN => exists_congr fun m => hφ i vE _⟩

theorem allN {P : ∀ i, NumSort (S i).A → (α → (S i).A) → (β → NumSort (S i).A) → Prop}
    (hP : Definable ext S ρ (fun i vE vN => P i (vN none) vE (fun x => vN (some x)))) :
    Definable ext S ρ (fun i vE vN => ∀ m, P i m vE vN) := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨.allN φ, fun i vE vN => (Formula.realize_allN _ _ _ _ _).trans
    (forall_congr' fun m => hφ i vE _)⟩

theorem count {P : ∀ i, (S i).A → (α → (S i).A) → (β → NumSort (S i).A) → Prop} (μ : β)
    (hP : Definable ext S ρ (fun i vE vN => P i (vE none) (fun x => vE (some x)) vN)) :
    Definable ext S ρ (fun i vE vN => Nat.card {a : (S i).A // P i a vE vN} = (vN μ).val) := by
  obtain ⟨φ, hφ⟩ := hP
  refine ⟨.count φ μ, fun i vE vN => ?_⟩
  simp only [Formula.realize_count]
  have hsub : {a : (S i).A // φ.Realize (S i) (ρ i) (Option.elim · a vE) vN} =
      {a : (S i).A // P i a vE vN} := by
    congr 1; funext a; exact propext (hφ i _ vN)
  rw [hsub]

theorem exsE {k : ℕ}
    {P : ∀ i, (Fin k → (S i).A) → (α → (S i).A) → (β → NumSort (S i).A) → Prop}
    (hP : Definable ext S ρ (fun i vE vN => P i (vE ∘ Sum.inr) (vE ∘ Sum.inl) vN)) :
    Definable ext S ρ (fun i vE vN => ∃ xs, P i xs vE vN) := by
  induction k generalizing α with
  | zero =>
    refine (hP.relabel (Sum.elim id Fin.elim0) id).congr fun i vE vN => ?_
    have h1 : (vE ∘ Sum.elim id Fin.elim0) ∘ Sum.inl = vE := rfl
    have h2 : (vE ∘ Sum.elim id Fin.elim0) ∘ Sum.inr = Fin.elim0 := funext fun x => x.elim0
    rw [h1, h2]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨xs, hxs⟩ => by
      have : xs = Fin.elim0 := funext fun x => x.elim0
      rwa [← this]⟩
  | succ k ih =>
    have hP' : Definable ext S ρ
        (fun i (vE : (Option α ⊕ Fin k) → (S i).A) vN =>
          P i (Fin.cons (vE (Sum.inl none)) (vE ∘ Sum.inr)) (fun a => vE (Sum.inl (some a))) vN)
            := by
      let f : α ⊕ Fin (k + 1) → Option α ⊕ Fin k :=
        Sum.elim (fun a => Sum.inl (some a)) (Fin.cases (Sum.inl none) Sum.inr)
      refine (hP.relabel f id).congr fun i vE vN => ?_
      have h1 : (vE ∘ f) ∘ Sum.inr = Fin.cons (vE (Sum.inl none)) (vE ∘ Sum.inr) := by
        funext j; refine Fin.cases rfl (fun _ => rfl) j
      have h2 : (vE ∘ f) ∘ Sum.inl = fun a => vE (Sum.inl (some a)) := rfl
      rw [h1, h2]; rfl
    have hIH := ih (P := fun i xs (vE' : Option α → (S i).A) vN =>
        P i (Fin.cons (vE' none) xs) (fun a => vE' (some a)) vN) hP'
    refine (exE (P := fun i a vE' vN => ∃ xs, P i (Fin.cons a xs) vE' vN) hIH).congr
      fun i vE vN => ?_
    constructor
    · rintro ⟨a, xs, h⟩; exact ⟨Fin.cons a xs, h⟩
    · rintro ⟨xs, h⟩
      refine ⟨xs 0, fun j => xs j.succ, ?_⟩
      have hcons : Fin.cons (xs 0) (fun j => xs j.succ) = xs := Fin.cons_self_tail xs
      rwa [hcons]

theorem allsE {k : ℕ}
    {P : ∀ i, (Fin k → (S i).A) → (α → (S i).A) → (β → NumSort (S i).A) → Prop}
    (hP : Definable ext S ρ (fun i vE vN => P i (vE ∘ Sum.inr) (vE ∘ Sum.inl) vN)) :
    Definable ext S ρ (fun i vE vN => ∀ xs, P i xs vE vN) :=
  ((exsE (P := fun i xs vE vN => ¬ P i xs vE vN) hP.neg).neg).congr fun _ _ _ => by simp

theorem exsN {k : ℕ}
    {P : ∀ i, (Fin k → NumSort (S i).A) → (α → (S i).A) → (β → NumSort (S i).A) → Prop}
    (hP : Definable ext S ρ (fun i vE vN => P i (vN ∘ Sum.inr) vE (vN ∘ Sum.inl))) :
    Definable ext S ρ (fun i vE vN => ∃ ms, P i ms vE vN) := by
  induction k generalizing β with
  | zero =>
    refine (hP.relabel id (Sum.elim id Fin.elim0)).congr fun i vE vN => ?_
    have h1 : (vN ∘ Sum.elim id Fin.elim0) ∘ Sum.inl = vN := rfl
    have h2 : (vN ∘ Sum.elim id Fin.elim0) ∘ Sum.inr = Fin.elim0 := funext fun x => x.elim0
    rw [h1, h2]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨ms, hms⟩ => by
      have : ms = Fin.elim0 := funext fun x => x.elim0
      rwa [← this]⟩
  | succ k ih =>
    have hP' : Definable ext S ρ
        (fun i vE (vN : (Option β ⊕ Fin k) → NumSort (S i).A) =>
          P i (Fin.cons (vN (Sum.inl none)) (vN ∘ Sum.inr)) vE (fun b => vN (Sum.inl (some b))))
            := by
      let f : β ⊕ Fin (k + 1) → Option β ⊕ Fin k :=
        Sum.elim (fun b => Sum.inl (some b)) (Fin.cases (Sum.inl none) Sum.inr)
      refine (hP.relabel id f).congr fun i vE vN => ?_
      have h1 : (vN ∘ f) ∘ Sum.inr = Fin.cons (vN (Sum.inl none)) (vN ∘ Sum.inr) := by
        funext j; refine Fin.cases rfl (fun _ => rfl) j
      have h2 : (vN ∘ f) ∘ Sum.inl = fun b => vN (Sum.inl (some b)) := rfl
      rw [h1, h2]; rfl
    have hIH := ih (P := fun i ms vE (vN' : Option β → NumSort (S i).A) =>
        P i (Fin.cons (vN' none) ms) vE (fun b => vN' (some b))) hP'
    refine (exN (P := fun i m vE vN' => ∃ ms, P i (Fin.cons m ms) vE vN') hIH).congr
      fun i vE vN => ?_
    constructor
    · rintro ⟨m, ms, h⟩; exact ⟨Fin.cons m ms, h⟩
    · rintro ⟨ms, h⟩
      refine ⟨ms 0, fun j => ms j.succ, ?_⟩
      have hcons : Fin.cons (ms 0) (fun j => ms j.succ) = ms := Fin.cons_self_tail ms
      rwa [hcons]

theorem allsN {k : ℕ}
    {P : ∀ i, (Fin k → NumSort (S i).A) → (α → (S i).A) → (β → NumSort (S i).A) → Prop}
    (hP : Definable ext S ρ (fun i vE vN => P i (vN ∘ Sum.inr) vE (vN ∘ Sum.inl))) :
    Definable ext S ρ (fun i vE vN => ∀ ms, P i ms vE vN) :=
  ((exsN (P := fun i ms vE vN => ¬ P i ms vE vN) hP.neg).neg).congr fun _ _ _ => by simp

theorem ifp {e n : ℕ}
    (F : ∀ i, (α → (S i).A) → (β → NumSort (S i).A) →
      Set (Tuple (S i).A (e, n)) → Set (Tuple (S i).A (e, n)))
    (aE : Fin e → α) (aN : Fin n → β)
    (hF : Definable ext (fun j : (i : ι) × Set (Tuple (S i).A (e, n)) => S j.1)
      (fun j => RelEnv.cons j.2 (ρ j.1))
      (fun j vE vN => (vE ∘ Sum.inr, vN ∘ Sum.inr) ∈ F j.1 (vE ∘ Sum.inl) (vN ∘ Sum.inl) j.2)) :
    Definable ext S ρ (fun i vE vN => (vE ∘ aE, vN ∘ aN) ∈ ifpOf (F i vE vN)) := by
  obtain ⟨body, hbody⟩ := hF
  refine ⟨.ifp e n body aE aN, fun i vE vN => ?_⟩
  simp only [Formula.realize_ifp]
  have hstep : (fun R : Set (Tuple (S i).A (e, n)) =>
      {t | body.Realize (S i) (RelEnv.cons R (ρ i)) (Sum.elim vE t.1) (Sum.elim vN t.2)}) =
      F i vE vN := by
    funext R; ext t
    exact hbody ⟨i, R⟩ (Sum.elim vE t.1) (Sum.elim vN t.2)
  rw [hstep]

theorem ord {pe pn se sn : ℕ}
    (P : ∀ i, (α → (S i).A) → (β → NumSort (S i).A) →
      Tuple (S i).A (pe, pn) → Set (Tuple (S i).A (se, sn) × Tuple (S i).A (se, sn)))
    (aN : Fin (2 * (se + sn)) → β)
    (hP : Definable .fpOrd S ρ
      (fun i (vE : ((α ⊕ Fin pe) ⊕ (Fin se ⊕ Fin se)) → (S i).A)
        (vN : ((β ⊕ Fin pn) ⊕ (Fin sn ⊕ Fin sn)) → NumSort (S i).A) =>
        ((vE ∘ Sum.inr ∘ Sum.inl, vN ∘ Sum.inr ∘ Sum.inl),
         (vE ∘ Sum.inr ∘ Sum.inr, vN ∘ Sum.inr ∘ Sum.inr)) ∈
          P i (vE ∘ Sum.inl ∘ Sum.inl) (vN ∘ Sum.inl ∘ Sum.inl)
            (vE ∘ Sum.inl ∘ Sum.inr, vN ∘ Sum.inl ∘ Sum.inr))) :
    Definable .fpOrd S ρ
      (fun i vE vN =>
        (Nat.card (definedGroup (P i vE vN))).testBit
          (radixVal (Fintype.card (S i).A + 1) (vN ∘ aN)) = true) := by
  obtain ⟨body, hbody⟩ := hP
  refine ⟨.ord rfl pe pn se sn body aN, fun i vE vN => ?_⟩
  simp only [Formula.realize_ord]
  have hPeq : (fun p : Tuple (S i).A (pe, pn) =>
      {st : Tuple (S i).A (se, sn) × Tuple (S i).A (se, sn) |
        body.Realize (S i) (ρ i)
          (Sum.elim (Sum.elim vE p.1) (Sum.elim st.1.1 st.2.1))
          (Sum.elim (Sum.elim vN p.2) (Sum.elim st.1.2 st.2.2))}) = P i vE vN := by
    funext p; ext st
    exact hbody i (Sum.elim (Sum.elim vE p.1) (Sum.elim st.1.1 st.2.1))
      (Sum.elim (Sum.elim vN p.2) (Sum.elim st.1.2 st.2.2))
  rw [hPeq]

end Definable

/-! ### 7. Queries, Expressive Power, and Canonization -/

/-- A concrete finite two-sorted structure on `Fin n`. -/
abbrev FinStructure (sig : TypedSignature) (n : ℕ) : Type :=
  ∀ r : sig.Rel, Set (Tuple (Fin n) (sig.arity r))

/-- Convert a `FinStructure sig n` into a `TwoSortedStructure sig`. -/
@[expose] def FinStructure.toTwoSorted {sig : TypedSignature} {n : ℕ}
    (M : FinStructure sig n) : TwoSortedStructure.{0} sig where
  A := Fin n
  relMap := M

/-- An isomorphism-invariant Boolean query on finite `sig`-structures (with domain `Fin n`). -/
structure Query (sig : TypedSignature) where
  /-- Predicate on concrete structures on `Fin n`. -/
  mem : ∀ (n : ℕ), Set (FinStructure sig n)
  /-- Closure under two-sorted isomorphism. -/
  iso_closed : ∀ {m n : ℕ} {M₁ : FinStructure sig m} {M₂ : FinStructure sig n},
    TwoSortedIso M₁.toTwoSorted M₂.toTwoSorted → (M₁ ∈ mem m ↔ M₂ ∈ mem n)

/-- A query `Q` is definable in `ext` if a single sentence realizes `Q` on all finite
`sig`-structures. -/
@[expose] def LogicExt.DefinableQuery {sig : TypedSignature} (ext : LogicExt)
    (Q : Query sig) : Prop :=
  ∃ φ : Formula sig ext [] Empty Empty,
    ∀ (n : ℕ) (M : FinStructure sig n),
      M ∈ Q.mem n ↔ φ.Realize M.toTwoSorted RelEnv.empty Empty.elim Empty.elim

/-- `ext₁ ≤ ext₂` if every query definable in `ext₁` is definable in `ext₂`. -/
@[expose] def LogicExt.Le (ext₁ ext₂ : LogicExt) : Prop :=
  ∀ (sig : TypedSignature) (Q : Query sig), ext₁.DefinableQuery Q → ext₂.DefinableQuery Q

/-- `ext₁ < ext₂` if `ext₁ ≤ ext₂` and `¬ (ext₂ ≤ ext₁)`. -/
@[expose] def LogicExt.Lt (ext₁ ext₂ : LogicExt) : Prop :=
  ext₁.Le ext₂ ∧ ¬ ext₂.Le ext₁

/-- `FPC ≤ ext` for every extension `ext`. -/
theorem LogicExt.fpc_le (ext : LogicExt) : LogicExt.fpc.Le ext := by
  intro sig Q ⟨φ, hφ⟩
  exact ⟨Formula.ofFPC φ, fun n M => (hφ n M).trans (Formula.realize_ofFPC _ _ _ _ _).symm⟩

/-- A logic `ext` canonizes a class `C` of `sig`-structures if there are numerical-variable formulas
`(φ_r)_{r ∈ sig}` defining a structure on `Fin |A|` isomorphic to `S` for every `S ∈ C`. -/
@[expose] def LogicExt.Canonizes {sig : TypedSignature} (ext : LogicExt)
    (C : ∀ (n : ℕ), Set (FinStructure sig n)) : Prop :=
  ∃ φ : ∀ r : sig.Rel, Formula sig ext [] Empty (Fin ((sig.arity r).1 + (sig.arity r).2)),
    ∀ (n : ℕ) (M : FinStructure sig n), M ∈ C n →
      let M' : FinStructure sig n := fun r =>
        {(xs, ns) | (φ r).Realize M.toTwoSorted RelEnv.empty Empty.elim
          (Fin.append (fun i => Fin.cast (congrArg (· + 1) (Fintype.card_fin n).symm)
            (xs i).castSucc) ns)}
      Nonempty (TwoSortedIso M'.toTwoSorted M.toTwoSorted)

end PaperLib.FiniteModelTheory
