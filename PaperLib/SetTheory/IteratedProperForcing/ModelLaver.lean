module

public import PaperLib.SetTheory.IteratedProperForcing.ModelRelativize

/-!
# Laver's Theorem inside Transitive ZFC Models

Formalization (under standard Lean axioms) of Laver's theorem (Laver 1978) inside any transitive
$\mathrm{ZFC}$ model `M` containing an $M$-supercompact cardinal `κ`:
there exists a Laver function `ℓ : κ → rankSlice M κ` in `M` such that for every $M$-cardinal
`lam ≥ κ` and every `x ∈ M` with `M.modelCard (ZFSet.trcl {x}) ≤ lam`, there is a supercompact
measure `(Psub, U)` on `P_κ(lam)^M` whose internal ultrapower embeddings `j : V → N` satisfy
`ZFSet.pair κ.toZFSet x ∈ j(ℓ)` for every transitive `V ∈ M` containing `ℓ, κ.toZFSet, x, ∅`.

## Proof architecture
1. First-order characterizations (`IsClassSupercompactMeasure`, `IsTrclFour`, `IsFuncSpaceOf`,
   `IsUltCollapseOf`, `IsLaverWitness`, `IsLaverCounterex`), all `UniformDef IsTransitiveClass`.
2. Relativization to a transitive set parameter `K` via `UniformDef.relativize`
   (`IsLaverCounterexIn`) and deterministic recursion step (`LaverStep`, `uDef_laverStep`).
3. Absoluteness between `setClass K` and `M` whenever `K ⊆ M` is transitive and closed under sets
   of `trcl`-cardinality `≤ μ₂ := M.modelCard (powersetM M (powersetM M lam₀.toZFSet))`.
4. Transfinite recursion via `exists_wfRec` constructing `ℓ ∈ M`, followed by transfer to
   `ucU.N` for a measure on `P_κ(M.innerModelOrdSucc μ₂)^M` and projection to the least
   counterexample cardinal `lam₁ ≤ lam₀` via `projectMeasure` and `factorMap`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language

namespace ZFClass

open PaperLib.SetTheory

/-! ### 1. First-Order Supercompact Measure, Ultrapower, and Laver Predicates -/

section LaverPredicates

/-- Filter-axioms half of a first-order supercompact measure inside a transitive class `C`. -/
private def IsClassMeasureFilter (C : ZFClass.{u}) (α lam Psub U : ZFSet.{u}) : Prop :=
  (∃ ω ∈ C, ω = Ordinal.omega0.toZFSet ∧ ω ∈ α) ∧
  (α = lam ∨ α ∈ lam) ∧
  C.IsModelCardinalSet α ∧
  C.IsModelCardinalSet lam ∧
  (∀ x ∈ C, x ∈ Psub ↔ x ⊆ lam ∧ ∃ β ∈ α, ∃ f ∈ C, ZFSet.IsZFInjection x β f) ∧
  (∀ A ∈ U, A ⊆ Psub) ∧
  Psub ∈ U ∧
  (∀ e ∈ C, e = ∅ → e ∉ U) ∧
  (∀ A ∈ C, A ⊆ Psub → A ∈ U ∨ ∃ B ∈ U, B = Psub \ A) ∧
  (∀ A ∈ U, ∀ B ∈ C, A ⊆ B → B ⊆ Psub → B ∈ U)

/-- Completeness, fineness, and normality half of a first-order supercompact measure in `C`. -/
private def IsClassMeasureComplete (C : ZFClass.{u}) (α lam Psub U : ZFSet.{u}) : Prop :=
  (∀ β ∈ α, ∀ F ∈ C, ZFSet.IsFunc β U F →
    ∃ D ∈ U, ∀ x ∈ C, x ∈ D ↔
      x ∈ Psub ∧ ∀ ξ ∈ β, ∀ A ∈ C, ZFSet.pair ξ A ∈ F → x ∈ A) ∧
  (∀ β ∈ lam, ∃ D ∈ U, ∀ x ∈ C, x ∈ D ↔ x ∈ Psub ∧ β ∈ x) ∧
  (∀ F ∈ C, ZFSet.IsFunc lam U F →
    ∃ D ∈ U, ∀ x ∈ C, x ∈ D ↔
      x ∈ Psub ∧ ∀ β ∈ lam, β ∈ x → ∀ A ∈ C, ZFSet.pair β A ∈ F → x ∈ A)

/-- First-order characterization of a supercompact measure `(Psub, U)` on `P_α(lam)` inside `C`. -/
private def IsClassSupercompactMeasure (C : ZFClass.{u}) (α lam Psub U : ZFSet.{u}) : Prop :=
  IsClassMeasureFilter C α lam Psub U ∧ IsClassMeasureComplete C α lam Psub U

/-- `V₀` is the smallest transitive set in `C` containing `a, b, c, d`. -/
private def IsTrclFour (C : ZFClass.{u}) (a b c d V₀ : ZFSet.{u}) : Prop :=
  V₀.IsTransitive ∧ a ∈ V₀ ∧ b ∈ V₀ ∧ c ∈ V₀ ∧ d ∈ V₀ ∧
    ∀ T ∈ C, T.IsTransitive → a ∈ T → b ∈ T → c ∈ T → d ∈ T → V₀ ⊆ T

/-- `F` is the function space `A → B` inside `C`. -/
private def IsFuncSpaceOf (C : ZFClass.{u}) (A B F : ZFSet.{u}) : Prop :=
  ∀ f ∈ C, f ∈ F ↔ ZFSet.IsFunc A B f

/-- First-order formulation of `ultEqSet Psub f g ∈ U` inside `C`. -/
private def UltEqMemU (C : ZFClass.{u}) (Psub U f g : ZFSet.{u}) : Prop :=
  ∃ A ∈ U, ∀ s ∈ C, s ∈ A ↔ s ∈ Psub ∧ ∃ y ∈ C, ZFSet.pair s y ∈ f ∧ ZFSet.pair s y ∈ g

/-- First-order formulation of `ultMemSet Psub f g ∈ U` inside `C`. -/
private def UltMemMemU (C : ZFClass.{u}) (Psub U f g : ZFSet.{u}) : Prop :=
  ∃ A ∈ U, ∀ s ∈ C, s ∈ A ↔
    s ∈ Psub ∧ ∃ y ∈ C, ∃ z ∈ C, ZFSet.pair s y ∈ f ∧ ZFSet.pair s z ∈ g ∧ y ∈ z

/-- First-order characterization of a Mostowski-collapsed ultrapower `(N₀, q, j₀)` of `F₀ / U`
with `q : F₀ ↠ N₀` and constant-function embedding `j₀ : V₀ → N₀`. -/
private def IsUltCollapseOf (C : ZFClass.{u}) (Psub U V₀ F₀ N₀ q j₀ : ZFSet.{u}) : Prop :=
  N₀.IsTransitive ∧
  ZFSet.IsFunc F₀ N₀ q ∧
  (∀ y ∈ N₀, ∃ f ∈ F₀, ZFSet.pair f y ∈ q) ∧
  (∀ f ∈ F₀, ∀ g ∈ F₀, ∀ yf ∈ N₀, ∀ yg ∈ N₀,
    ZFSet.pair f yf ∈ q → ZFSet.pair g yg ∈ q → (yf = yg ↔ UltEqMemU C Psub U f g)) ∧
  (∀ f ∈ F₀, ∀ g ∈ F₀, ∀ yf ∈ N₀, ∀ yg ∈ N₀,
    ZFSet.pair f yf ∈ q → ZFSet.pair g yg ∈ q → (yf ∈ yg ↔ UltMemMemU C Psub U f g)) ∧
  ZFSet.IsFunc V₀ N₀ j₀ ∧
  (∀ a ∈ V₀, ∀ ja ∈ N₀, ZFSet.pair a ja ∈ j₀ →
    ∃ c ∈ F₀, (∀ s ∈ Psub, ZFSet.pair s a ∈ c) ∧ ZFSet.pair c ja ∈ q)

/-- First-order Laver witness predicate inside `C`: there exists a supercompact measure on
`P_α(lam)` whose collapsed ultrapower of `trcl {g, α, x, ∅}` satisfies `(α, x) ∈ j(g)`. -/
private def IsLaverWitness (C : ZFClass.{u}) (α lam g x : ZFSet.{u}) : Prop :=
  ∃ e₀ ∈ C, e₀ = ∅ ∧
  ∃ Psub ∈ C, ∃ U ∈ C, IsClassSupercompactMeasure C α lam Psub U ∧
  ∃ V₀ ∈ C, IsTrclFour C g α x e₀ V₀ ∧
  ∃ F₀ ∈ C, IsFuncSpaceOf C Psub V₀ F₀ ∧
  ∃ N₀ ∈ C, ∃ q ∈ C, ∃ j₀ ∈ C, IsUltCollapseOf C Psub U V₀ F₀ N₀ q j₀ ∧
  ∃ jg ∈ N₀, ZFSet.pair g jg ∈ j₀ ∧ ZFSet.pair α x ∈ jg

/-- First-order Laver counterexample predicate inside `C`. -/
private def IsLaverCounterex (C : ZFClass.{u}) (α lam g x : ZFSet.{u}) : Prop :=
  α.IsOrdinal ∧ lam.IsOrdinal ∧ (α = lam ∨ α ∈ lam) ∧ C.IsModelCardinalSet lam ∧
  (∃ T ∈ C, T.IsTransitive ∧ x ∈ T ∧ ∃ f ∈ C, ZFSet.IsZFInjection T lam f) ∧
  ¬ IsLaverWitness C α lam g x

/-- Relativized Laver counterexample predicate inside a transitive set `K`. -/
private def IsLaverCounterexIn (K α lam g x : ZFSet.{u}) : Prop :=
  K.IsTransitive ∧ α ∈ K ∧ lam ∈ K ∧ g ∈ K ∧ x ∈ K ∧
  IsLaverCounterex (setClass K) α lam g x

/-- Deterministic Laver recursion step relative to `(K, κSet, e)` at stage `α` with history `g`. -/
private def LaverStep (K κSet e α g y : ZFSet.{u}) : Prop :=
  (∃ lam ∈ κSet, ∃ β ∈ κSet,
      ZFSet.pair β y ∈ e ∧ IsLaverCounterexIn K α lam g y ∧
      (∀ lam' ∈ lam, ∀ x' ∈ K, ¬ IsLaverCounterexIn K α lam' g x') ∧
      (∀ β' ∈ β, ∀ x' ∈ K, ZFSet.pair β' x' ∈ e → ¬ IsLaverCounterexIn K α lam g x')) ∨
  ((¬ ∃ lam ∈ κSet, ∃ x ∈ K, IsLaverCounterexIn K α lam g x) ∧ y = ∅)

private theorem uDef_isClassMeasureFilter :
    UniformDef IsTransitiveClass.{u} 4
      (fun C xs ↦ IsClassMeasureFilter C (xs 0).val (xs 1).val (xs 2).val (xs 3).val) := by
  have h1 : UniformDef IsTransitiveClass.{u} 4 (fun C xs ↦
      (∃ ω ∈ C, ω = Ordinal.omega0.toZFSet ∧ ω ∈ (xs 0).val) ∧
      ((xs 0).val = (xs 1).val ∨ (xs 0).val ∈ (xs 1).val) ∧
      C.IsModelCardinalSet (xs 0).val ∧ C.IsModelCardinalSet (xs 1).val) :=
    UniformDef.congr (fun C _ xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Subtype.ext_iff]
      exact and_congr
        ⟨fun ⟨ω, hω, h1, h2⟩ ↦ ⟨⟨ω, hω⟩, h1, h2⟩, fun ⟨ω, h1, h2⟩ ↦ ⟨ω.val, ω.property, h1, h2⟩⟩
        Iff.rfl) <|
      (UniformDef.ex ((uDef_isOmega.relabel ![0]).and (UniformDef.of_mem 0 1))).and <|
      ((UniformDef.of_eq 0 1).or (UniformDef.of_mem 0 1)).and <|
      (uDef_isModelCardinalSet.relabel ![0]).and (uDef_isModelCardinalSet.relabel ![1])
  have h2 : UniformDef IsTransitiveClass.{u} 4 (fun C xs ↦
      ∀ x ∈ C, x ∈ (xs 2).val ↔
        x ⊆ (xs 1).val ∧ ∃ β ∈ (xs 0).val, ∃ f ∈ C, ZFSet.IsZFInjection x β f) :=
    UniformDef.congr (fun C htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun h x ↦ (h x.val x.property).trans (and_congr_right fun _ ↦
          ⟨fun ⟨β, hβ, f, hf, hinj⟩ ↦ ⟨⟨β, htr.mem_of_mem (xs 0).property hβ⟩, hβ, ⟨f, hf⟩, hinj⟩,
           fun ⟨β, hβ, f, hinj⟩ ↦ ⟨β.val, hβ, f.val, f.property, hinj⟩⟩),
        fun h x hx ↦ (h ⟨x, hx⟩).trans (and_congr_right fun _ ↦
          ⟨fun ⟨β, hβ, f, hinj⟩ ↦ ⟨β.val, hβ, f.val, f.property, hinj⟩,
           fun ⟨β, hβ, f, hf, hinj⟩ ↦ ⟨⟨β, htr.mem_of_mem
               (xs 0).property hβ⟩, hβ, ⟨f, hf⟩, hinj⟩⟩)⟩) <|
      UniformDef.all <| (UniformDef.of_mem 0 3).iff <|
        (uDef_sub.relabel ![0, 2]).and <|
        UniformDef.ex <| (UniformDef.of_mem 0 2).and <|
        UniformDef.ex (uDef_isInj.relabel ![2, 1, 0])
  have h3 : UniformDef IsTransitiveClass.{u} 4 (fun C xs ↦
      (∀ A ∈ (xs 3).val, A ⊆ (xs 2).val) ∧ (xs 2).val ∈ (xs 3).val ∧
      (∀ e ∈ C, e = ∅ → e ∉ (xs 3).val) ∧
      (∀ A ∈ C, A ⊆ (xs 2).val → A ∈ (xs 3).val ∨ ∃ B ∈ (xs 3).val, B = (xs 2).val \ A) ∧
      (∀ A ∈ (xs 3).val, ∀ B ∈ C, A ⊆ B → B ⊆ (xs 2).val → B ∈ (xs 3).val)) :=
    UniformDef.congr (fun C htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine and_congr
        ⟨fun h A hA ↦ h A.val hA, fun h A hA ↦ h ⟨A, htr.mem_of_mem (xs 3).property hA⟩ hA⟩ <|
      and_congr Iff.rfl <|
      and_congr ⟨fun h e ↦ h e.val e.property, fun h e he ↦ h ⟨e, he⟩⟩ <|
      and_congr
        ⟨fun h A hsub ↦ (h A.val A.property hsub).imp id fun ⟨B, hBU, hB⟩ ↦
            ⟨⟨B, htr.mem_of_mem (xs 3).property hBU⟩, hBU, hB⟩,
         fun h A hAC hsub ↦ (h ⟨A, hAC⟩ hsub).imp id fun ⟨B, hBU, hB⟩ ↦ ⟨B.val, hBU, hB⟩⟩
        ⟨fun h A hAU B hAB hBP ↦ h A.val hAU B.val B.property hAB hBP,
         fun h A hAU B hBC hAB hBP ↦ h ⟨A, htr.mem_of_mem
             (xs 3).property hAU⟩ hAU ⟨B, hBC⟩ hAB hBP⟩) <|
      (UniformDef.all ((UniformDef.of_mem 0 4).imp (uDef_sub.relabel ![0, 3]))).and <|
      (UniformDef.of_mem 2 3).and <|
      (UniformDef.all ((uDef_isEmpty.relabel ![0]).imp (UniformDef.of_mem 0 4).not)).and <|
      (UniformDef.all ((uDef_sub.relabel ![0, 3]).imp
        ((UniformDef.of_mem 0 4).or
          (UniformDef.ex ((UniformDef.of_mem 0 5).and (uDef_isSdiff.relabel ![4, 1, 0])))))).and <|
      (UniformDef.all ((UniformDef.of_mem 0 4).imp (UniformDef.all
        ((uDef_sub.relabel ![1, 0]).imp
          ((uDef_sub.relabel ![0, 4]).imp (UniformDef.of_mem 0 5))))))
  exact UniformDef.congr (fun _ _ _ ↦ by
    simp only [IsClassMeasureFilter, and_assoc]) (h1.and (h2.and h3))

private theorem uDef_isClassMeasureComplete :
    UniformDef IsTransitiveClass.{u} 4
      (fun C xs ↦ IsClassMeasureComplete C (xs 0).val (xs 1).val (xs 2).val (xs 3).val) := by
  have hc : UniformDef IsTransitiveClass.{u} 4 (fun C xs ↦
      ∀ β ∈ (xs 0).val, ∀ F ∈ C, ZFSet.IsFunc β (xs 3).val F →
        ∃ D ∈ (xs 3).val, ∀ x ∈ C, x ∈ D ↔
          x ∈ (xs 2).val ∧ ∀ ξ ∈ β, ∀ A ∈ C, ZFSet.pair ξ A ∈ F → x ∈ A) :=
    UniformDef.congr (fun C htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro h β hβ F hF
        obtain ⟨D, hDU, hD⟩ := h β.val hβ F.val F.property hF
        refine ⟨⟨D, htr.mem_of_mem (xs 3).property hDU⟩, hDU, fun x ↦ (hD x.val x.property).trans
          (and_congr_right fun _ ↦
            ⟨fun h1 ξ hξ A hp ↦ h1 ξ.val hξ A.val A.property hp,
             fun h1 ξ hξ A hAC hp ↦ h1 ⟨ξ, htr.mem_of_mem β.property hξ⟩ hξ ⟨A, hAC⟩ hp⟩)⟩
      · intro h β hβ F hFC hF
        obtain ⟨D, hDU, hD⟩ := h ⟨β, htr.mem_of_mem (xs 0).property hβ⟩ hβ ⟨F, hFC⟩ hF
        refine ⟨D.val, hDU, fun x hx ↦ (hD ⟨x, hx⟩).trans (and_congr_right fun _ ↦
          ⟨fun h1 ξ hξ A hAC hp ↦ h1 ⟨ξ, htr.mem_of_mem (htr.mem_of_mem (xs 0).property hβ) hξ⟩ hξ
              ⟨A, hAC⟩ hp,
           fun h1 ξ hξ A hp ↦ h1 ξ.val hξ A.val A.property hp⟩)⟩) <|
      UniformDef.all <| (UniformDef.of_mem 0 1).imp <|
      UniformDef.all <| (uDef_isFunc.relabel ![1, 5, 0]).imp <|
      UniformDef.ex <| (UniformDef.of_mem 0 6).and <|
      UniformDef.all <| (UniformDef.of_mem 0 1).iff <|
        (UniformDef.of_mem 0 6).and <|
        UniformDef.all <| (UniformDef.of_mem 0 4).imp <|
        UniformDef.all <| (uDef_pairMem.relabel ![1, 0, 4]).imp (UniformDef.of_mem 2 0)
  have hf : UniformDef IsTransitiveClass.{u} 4 (fun C xs ↦
      ∀ β ∈ (xs 1).val, ∃ D ∈ (xs 3).val, ∀ x ∈ C, x ∈ D ↔ x ∈ (xs 2).val ∧ β ∈ x) :=
    UniformDef.congr (fun C htr xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro h β hβ
        obtain ⟨D, hDU, hD⟩ := h β.val hβ
        exact ⟨⟨D, htr.mem_of_mem (xs 3).property hDU⟩, hDU, fun x ↦ hD x.val x.property⟩
      · intro h β hβ
        obtain ⟨D, hDU, hD⟩ := h ⟨β, htr.mem_of_mem (xs 1).property hβ⟩ hβ
        exact ⟨D.val, hDU, fun x hx ↦ hD ⟨x, hx⟩⟩) <|
      UniformDef.all <| (UniformDef.of_mem 0 2).imp <|
      UniformDef.ex <| (UniformDef.of_mem 0 5).and <|
      UniformDef.all <| (UniformDef.of_mem 0 1).iff <|
        (UniformDef.of_mem 0 5).and (UniformDef.of_mem 2 0)
  have hn : UniformDef IsTransitiveClass.{u} 4 (fun C xs ↦
      ∀ F ∈ C, ZFSet.IsFunc (xs 1).val (xs 3).val F →
        ∃ D ∈ (xs 3).val, ∀ x ∈ C, x ∈ D ↔
          x ∈ (xs 2).val ∧ ∀ β ∈ (xs 1).val, β ∈ x → ∀ A ∈ C, ZFSet.pair β A ∈ F → x ∈ A) :=
    UniformDef.congr (fun C htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · intro h F hF
        obtain ⟨D, hDU, hD⟩ := h F.val F.property hF
        refine ⟨⟨D, htr.mem_of_mem (xs 3).property hDU⟩, hDU, fun x ↦ (hD x.val x.property).trans
          (and_congr_right fun _ ↦
            ⟨fun h1 β hβ hβx A hp ↦ h1 β.val hβ hβx A.val A.property hp,
             fun h1 β hβ hβx A hAC hp ↦ h1 ⟨β, htr.mem_of_mem
                 (xs 1).property hβ⟩ hβ hβx ⟨A, hAC⟩ hp⟩)⟩
      · intro h F hFC hF
        obtain ⟨D, hDU, hD⟩ := h ⟨F, hFC⟩ hF
        refine ⟨D.val, hDU, fun x hx ↦ (hD ⟨x, hx⟩).trans (and_congr_right fun _ ↦
          ⟨fun h1 β hβ hβx A hAC hp ↦ h1 ⟨β, htr.mem_of_mem (xs 1).property hβ⟩ hβ hβx ⟨A, hAC⟩ hp,
           fun h1 β hβ hβx A hp ↦ h1 β.val hβ hβx A.val A.property hp⟩)⟩) <|
      UniformDef.all <| (uDef_isFunc.relabel ![2, 4, 0]).imp <|
      UniformDef.ex <| (UniformDef.of_mem 0 5).and <|
      UniformDef.all <| (UniformDef.of_mem 0 1).iff <|
        (UniformDef.of_mem 0 5).and <|
        UniformDef.all <| (UniformDef.of_mem 0 5).imp <|
        (UniformDef.of_mem 0 1).imp <|
        UniformDef.all <| (uDef_pairMem.relabel ![1, 0, 4]).imp (UniformDef.of_mem 2 0)
  exact UniformDef.congr (fun _ _ _ ↦ by
    simp only [IsClassMeasureComplete]) (hc.and (hf.and hn))

private theorem uDef_isClassSupercompactMeasure :
    UniformDef IsTransitiveClass.{u} 4
      (fun C xs ↦ IsClassSupercompactMeasure C (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
  uDef_isClassMeasureFilter.and uDef_isClassMeasureComplete

private theorem uDef_isTrclFour :
    UniformDef IsTransitiveClass.{u} 5
      (fun C xs ↦ IsTrclFour C (xs 0).val (xs 1).val (xs 2).val (xs 3).val (xs 4).val) :=
  UniformDef.congr (fun _ _ xs ↦ by
    simp only [IsTrclFour, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h T hT ha hb hc hd ↦ h T.val T.property hT ha hb hc hd,
       fun h T hTC hT ha hb hc hd ↦ h ⟨T, hTC⟩ hT ha hb hc hd⟩) <|
    (uDef_isTransitive.relabel ![4]).and <| (UniformDef.of_mem 0 4).and <|
    (UniformDef.of_mem 1 4).and <| (UniformDef.of_mem 2 4).and <| (UniformDef.of_mem 3 4).and <|
    UniformDef.all <| (uDef_isTransitive.relabel ![0]).imp <|
      (UniformDef.of_mem 1 0).imp <| (UniformDef.of_mem 2 0).imp <|
      (UniformDef.of_mem 3 0).imp <| (UniformDef.of_mem 4 0).imp (uDef_sub.relabel ![5, 0])

private theorem uDef_isFuncSpaceOf :
    UniformDef IsTransitiveClass.{u} 3
      (fun C xs ↦ IsFuncSpaceOf C (xs 0).val (xs 1).val (xs 2).val) :=
  UniformDef.congr (fun _ _ xs ↦ by
    simp only [IsFuncSpaceOf, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact ⟨fun h f ↦ h f.val f.property, fun h f hf ↦ h ⟨f, hf⟩⟩) <|
    UniformDef.all ((UniformDef.of_mem 0 3).iff (uDef_isFunc.relabel ![1, 2, 0]))

private theorem uDef_ultEqMemU :
    UniformDef IsTransitiveClass.{u} 4
      (fun C xs ↦ UltEqMemU C (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
  UniformDef.congr (fun C htr xs ↦ by
    simp only [UltEqMemU, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · rintro ⟨A, hAU, hA⟩
      refine ⟨⟨A, htr.mem_of_mem (xs 1).property hAU⟩, hAU, fun s ↦ (hA s.val s.property).trans
        (and_congr_right fun _ ↦
          ⟨fun ⟨y, hy, h1, h2⟩ ↦ ⟨⟨y, hy⟩, h1, h2⟩, fun ⟨y, h1, h2⟩ ↦ ⟨y.val, y.property, h1, h2⟩⟩)⟩
    · rintro ⟨A, hAU, hA⟩
      refine ⟨A.val, hAU, fun s hs ↦ (hA ⟨s, hs⟩).trans (and_congr_right fun _ ↦
        ⟨fun ⟨y, h1, h2⟩ ↦ ⟨y.val, y.property, h1, h2⟩, fun ⟨y, hy, h1, h2⟩ ↦ ⟨⟨y, hy⟩, h1,
            h2⟩⟩)⟩) <|
    UniformDef.ex <| (UniformDef.of_mem 0 2).and <|
    UniformDef.all <| (UniformDef.of_mem 0 1).iff <|
      (UniformDef.of_mem 0 2).and <|
      UniformDef.ex ((uDef_pairMem.relabel ![1, 0, 5]).and (uDef_pairMem.relabel ![1, 0, 6]))

private theorem uDef_ultMemMemU :
    UniformDef IsTransitiveClass.{u} 4
      (fun C xs ↦ UltMemMemU C (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
  UniformDef.congr (fun C htr xs ↦ by
    simp only [UltMemMemU, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · rintro ⟨A, hAU, hA⟩
      refine ⟨⟨A, htr.mem_of_mem (xs 1).property hAU⟩, hAU, fun s ↦ (hA s.val s.property).trans
        (and_congr_right fun _ ↦
          ⟨fun ⟨y, hy, z, hz, h1, h2, h3⟩ ↦ ⟨⟨y, hy⟩, ⟨z, hz⟩, h1, h2, h3⟩,
           fun ⟨y, z, h1, h2, h3⟩ ↦ ⟨y.val, y.property, z.val, z.property, h1, h2, h3⟩⟩)⟩
    · rintro ⟨A, hAU, hA⟩
      refine ⟨A.val, hAU, fun s hs ↦ (hA ⟨s, hs⟩).trans (and_congr_right fun _ ↦
        ⟨fun ⟨y, z, h1, h2, h3⟩ ↦ ⟨y.val, y.property, z.val, z.property, h1, h2, h3⟩,
         fun ⟨y, hy, z, hz, h1, h2, h3⟩ ↦ ⟨⟨y, hy⟩, ⟨z, hz⟩, h1, h2, h3⟩⟩)⟩) <|
    UniformDef.ex <| (UniformDef.of_mem 0 2).and <|
    UniformDef.all <| (UniformDef.of_mem 0 1).iff <|
      (UniformDef.of_mem 0 2).and <|
      UniformDef.ex <| UniformDef.ex <|
        (uDef_pairMem.relabel ![2, 1, 6]).and <|
        (uDef_pairMem.relabel ![2, 0, 7]).and (UniformDef.of_mem 1 0)

private theorem uDef_isUltCollapseOf :
    UniformDef IsTransitiveClass.{u} 7
      (fun C xs ↦ IsUltCollapseOf C (xs 0).val (xs 1).val (xs 2).val (xs 3).val (xs 4).val
          (xs 5).val
        (xs 6).val) := by
  have h1 : UniformDef IsTransitiveClass.{u} 7 (fun _ xs ↦
      (xs 4).val.IsTransitive ∧ ZFSet.IsFunc (xs 3).val (xs 4).val (xs 5).val ∧
      (∀ y ∈ (xs 4).val, ∃ f ∈ (xs 3).val, ZFSet.pair f y ∈ (xs 5).val)) :=
    UniformDef.congr (fun _ htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
        ⟨fun h y hy ↦
          let ⟨f, hf, hp⟩ := h y.val hy
          ⟨⟨f, htr.mem_of_mem (xs 3).property hf⟩, hf, hp⟩,
         fun h y hy ↦
          let ⟨f, hf, hp⟩ := h ⟨y, htr.mem_of_mem (xs 4).property hy⟩ hy
          ⟨f.val, hf, hp⟩⟩) <|
      (uDef_isTransitive.relabel ![4]).and <| (uDef_isFunc.relabel ![3, 4, 5]).and <|
      UniformDef.all <| (UniformDef.of_mem 0 5).imp <|
      UniformDef.ex ((UniformDef.of_mem 0 5).and (uDef_pairMem.relabel ![0, 1, 7]))
  have h2 : UniformDef IsTransitiveClass.{u} 7 (fun C xs ↦
      (∀ f ∈ (xs 3).val, ∀ g ∈ (xs 3).val, ∀ yf ∈ (xs 4).val, ∀ yg ∈ (xs 4).val,
        ZFSet.pair f yf ∈ (xs 5).val → ZFSet.pair g yg ∈ (xs 5).val →
          (yf = yg ↔ UltEqMemU C (xs 0).val (xs 1).val f g)) ∧
      (∀ f ∈ (xs 3).val, ∀ g ∈ (xs 3).val, ∀ yf ∈ (xs 4).val, ∀ yg ∈ (xs 4).val,
        ZFSet.pair f yf ∈ (xs 5).val → ZFSet.pair g yg ∈ (xs 5).val →
          (yf ∈ yg ↔ UltMemMemU C (xs 0).val (xs 1).val f g))) :=
    UniformDef.congr (fun _ htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Subtype.ext_iff]
      refine and_congr
        ⟨fun h f hf g hg yf hyf yg hyg h1 h2 ↦ h f.val hf g.val hg yf.val hyf yg.val hyg h1 h2,
         fun h f hf g hg yf hyf yg hyg h1 h2 ↦
           h ⟨f, htr.mem_of_mem (xs 3).property hf⟩ hf ⟨g, htr.mem_of_mem (xs 3).property hg⟩ hg
             ⟨yf, htr.mem_of_mem (xs 4).property hyf⟩ hyf ⟨yg, htr.mem_of_mem
                 (xs 4).property hyg⟩ hyg h1 h2⟩
        ⟨fun h f hf g hg yf hyf yg hyg h1 h2 ↦ h f.val hf g.val hg yf.val hyf yg.val hyg h1 h2,
         fun h f hf g hg yf hyf yg hyg h1 h2 ↦
           h ⟨f, htr.mem_of_mem (xs 3).property hf⟩ hf ⟨g, htr.mem_of_mem (xs 3).property hg⟩ hg
             ⟨yf, htr.mem_of_mem (xs 4).property hyf⟩ hyf ⟨yg, htr.mem_of_mem
                 (xs 4).property hyg⟩ hyg h1 h2⟩) <|
      (UniformDef.all <| (UniformDef.of_mem 0 4).imp <|
       UniformDef.all <| (UniformDef.of_mem 0 5).imp <|
       UniformDef.all <| (UniformDef.of_mem 0 7).imp <|
       UniformDef.all <| (UniformDef.of_mem 0 8).imp <|
         (uDef_pairMem.relabel ![3, 1, 9]).imp <| (uDef_pairMem.relabel ![2, 0, 9]).imp <|
           (UniformDef.of_eq 1 0).iff (uDef_ultEqMemU.relabel ![4, 5, 3, 2])).and <|
      (UniformDef.all <| (UniformDef.of_mem 0 4).imp <|
       UniformDef.all <| (UniformDef.of_mem 0 5).imp <|
       UniformDef.all <| (UniformDef.of_mem 0 7).imp <|
       UniformDef.all <| (UniformDef.of_mem 0 8).imp <|
         (uDef_pairMem.relabel ![3, 1, 9]).imp <| (uDef_pairMem.relabel ![2, 0, 9]).imp <|
           (UniformDef.of_mem 1 0).iff (uDef_ultMemMemU.relabel ![4, 5, 3, 2]))
  have h3 : UniformDef IsTransitiveClass.{u} 7 (fun _ xs ↦
      ZFSet.IsFunc (xs 2).val (xs 4).val (xs 6).val ∧
      ∀ a ∈ (xs 2).val, ∀ ja ∈ (xs 4).val, ZFSet.pair a ja ∈ (xs 6).val →
        ∃ c ∈ (xs 3).val, (∀ s ∈ (xs 0).val, ZFSet.pair s a ∈ c) ∧ ZFSet.pair c ja ∈ (xs 5).val) :=
    UniformDef.congr (fun _ htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine and_congr_right fun _ ↦ ⟨fun h a ha ja hja hp ↦ ?_, fun h a ha ja hja hp ↦ ?_⟩
      · obtain ⟨c, hcF, hconst, hcq⟩ := h a.val ha ja.val hja hp
        exact ⟨⟨c, htr.mem_of_mem (xs 3).property hcF⟩, hcF, fun s hs ↦ hconst s.val hs, hcq⟩
      · obtain ⟨c, hcF, hconst, hcq⟩ := h ⟨a, htr.mem_of_mem (xs 2).property ha⟩ ha
          ⟨ja, htr.mem_of_mem (xs 4).property hja⟩ hja hp
        exact ⟨c.val, hcF, fun s hs ↦ hconst ⟨s, htr.mem_of_mem (xs 0).property hs⟩ hs, hcq⟩) <|
      (uDef_isFunc.relabel ![2, 4, 6]).and <|
      UniformDef.all <| (UniformDef.of_mem 0 3).imp <|
      UniformDef.all <| (UniformDef.of_mem 0 6).imp <|
      (uDef_pairMem.relabel ![1, 0, 8]).imp <|
      UniformDef.ex <| (UniformDef.of_mem 0 6).and <|
        (UniformDef.all ((UniformDef.of_mem 0 4).imp (uDef_pairMem.relabel ![0, 3, 1]))).and
        (uDef_pairMem.relabel ![0, 1, 8])
  exact UniformDef.congr (fun _ _ _ ↦ by
    simp only [IsUltCollapseOf, and_assoc]) (h1.and (h2.and h3))

private theorem uDef_isLaverWitness :
    UniformDef IsTransitiveClass.{u} 4
      (fun C xs ↦ IsLaverWitness C (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
  UniformDef.congr (fun _ htr xs ↦ by
    simp only [IsLaverWitness, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · rintro ⟨e₀, he₀C, he₀, Psub, hPC, U, hUC, hM, V₀, hVC, hV₀, F₀, hFC, hF₀, N₀, hNC, q, hqC,
        j₀, hjC, hUlt, jg, hjgN, hjg1, hjg2⟩
      exact ⟨⟨e₀, he₀C⟩, he₀, ⟨Psub, hPC⟩, ⟨U, hUC⟩, hM, ⟨V₀, hVC⟩, hV₀, ⟨F₀, hFC⟩, hF₀,
        ⟨N₀, hNC⟩, ⟨q, hqC⟩, ⟨j₀, hjC⟩, hUlt, ⟨jg, htr.mem_of_mem hNC hjgN⟩, hjgN, hjg1, hjg2⟩
    · rintro ⟨e₀, he₀, Psub, U, hM, V₀, hV₀, F₀, hF₀, N₀, q, j₀, hUlt, jg, hjgN, hjg1, hjg2⟩
      exact ⟨e₀.val, e₀.property, he₀, Psub.val, Psub.property, U.val, U.property, hM, V₀.val,
          V₀.property, hV₀, F₀.val, F₀.property, hF₀,
        N₀.val, N₀.property, q.val, q.property, j₀.val, j₀.property, hUlt, jg.val, hjgN, hjg1,
            hjg2⟩) <|
    UniformDef.ex <| (uDef_isEmpty.relabel ![0]).and <|
    UniformDef.ex <| UniformDef.ex <|
      (uDef_isClassSupercompactMeasure.relabel ![3, 4, 1, 0]).and <|
    UniformDef.ex <| (uDef_isTrclFour.relabel ![6, 4, 7, 3, 0]).and <|
    UniformDef.ex <| (uDef_isFuncSpaceOf.relabel ![3, 1, 0]).and <|
    UniformDef.ex <| UniformDef.ex <| UniformDef.ex <|
      (uDef_isUltCollapseOf.relabel ![6, 5, 4, 3, 2, 1, 0]).and <|
    UniformDef.ex <| (UniformDef.of_mem 0 3).and <|
      (uDef_pairMem.relabel ![11, 0, 1]).and (uDef_pairMem.relabel ![9, 12, 0])

private theorem uDef_isLaverCounterex :
    UniformDef IsTransitiveClass.{u} 4
      (fun C xs ↦ IsLaverCounterex C (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
  UniformDef.congr (fun _ _ xs ↦ by
    simp only [IsLaverCounterex, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Subtype.ext_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr
        ⟨fun ⟨T, hTC, hTtr, hxT, f, hfC, hf⟩ ↦ ⟨⟨T, hTC⟩, hTtr, hxT, ⟨f, hfC⟩, hf⟩,
         fun ⟨T, hTtr, hxT, f, hf⟩ ↦ ⟨T.val, T.property, hTtr, hxT, f.val, f.property, hf⟩⟩
             Iff.rfl) <|
    (uDef_isOrd.relabel ![0]).and <| (uDef_isOrd.relabel ![1]).and <|
    ((UniformDef.of_eq 0 1).or (UniformDef.of_mem 0 1)).and <|
    (uDef_isModelCardinalSet.relabel ![1]).and <|
    (UniformDef.ex <| (uDef_isTransitive.relabel ![0]).and <|
      (UniformDef.of_mem 4 0).and <|
      UniformDef.ex (uDef_isInj.relabel ![1, 3, 0])).and <|
    uDef_isLaverWitness.not

private theorem uDef_isLaverCounterexIn :
    UniformDef IsTransitiveClass.{u} 5
      (fun _ xs ↦ IsLaverCounterexIn (xs 0).val (xs 1).val (xs 2).val (xs 3).val (xs 4).val) :=
  UniformDef.congr (fun _ _ xs ↦ by
    simp only [IsLaverCounterexIn]
    refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2, h3, h4, hP⟩ ↦ ?_, fun ⟨hall, hP⟩ ↦ ?_⟩
    · refine ⟨fun i ↦ ?_, hP⟩
      fin_cases i
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    · exact ⟨hall 0, hall 1, hall 2, hall 3, hP⟩) uDef_isLaverCounterex.relativize

private theorem uDef_laverStep :
    UniformDef IsTransitiveClass.{u} 6
      (fun _ xs ↦ LaverStep (xs 0).val (xs 1).val (xs 2).val (xs 3).val (xs 4).val (xs 5).val) := by
  have hb1 : UniformDef IsTransitiveClass.{u} 6 (fun _ xs ↦
      ∃ lam ∈ (xs 1).val, ∃ β ∈ (xs 1).val,
        ZFSet.pair β (xs 5).val ∈ (xs 2).val ∧
        IsLaverCounterexIn (xs 0).val (xs 3).val lam (xs 4).val (xs 5).val ∧
        (∀ lam' ∈ lam, ∀ x' ∈ (xs 0).val, ¬ IsLaverCounterexIn (xs 0).val (xs 3).val lam'
            (xs 4).val x') ∧
        (∀ β' ∈ β, ∀ x' ∈ (xs 0).val, ZFSet.pair β' x' ∈ (xs 2).val →
          ¬ IsLaverCounterexIn (xs 0).val (xs 3).val lam (xs 4).val x')) :=
    UniformDef.congr (fun _ htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨lam, hlam, β, hβ, hp, hce, hmin1, hmin2⟩
        refine ⟨⟨lam, htr.mem_of_mem (xs 1).property hlam⟩, hlam, ⟨β, htr.mem_of_mem
            (xs 1).property hβ⟩, hβ,
          hp, hce, fun lam' h1 x' h2 ↦ hmin1 lam'.val h1 x'.val h2,
          fun β' h1 x' h2 hp' ↦ hmin2 β'.val h1 x'.val h2 hp'⟩
      · rintro ⟨lam, hlam, β, hβ, hp, hce, hmin1, hmin2⟩
        refine ⟨lam.val, hlam, β.val, hβ, hp, hce,
          fun lam' h1 x' h2 ↦ hmin1 ⟨lam', htr.mem_of_mem lam.property h1⟩ h1
            ⟨x', htr.mem_of_mem (xs 0).property h2⟩ h2,
          fun β' h1 x' h2 hp' ↦ hmin2 ⟨β', htr.mem_of_mem β.property h1⟩ h1
            ⟨x', htr.mem_of_mem (xs 0).property h2⟩ h2 hp'⟩) <|
      UniformDef.ex <| (UniformDef.of_mem 0 2).and <|
      UniformDef.ex <| (UniformDef.of_mem 0 3).and <|
        (uDef_pairMem.relabel ![0, 7, 4]).and <|
        (uDef_isLaverCounterexIn.relabel ![2, 5, 1, 6, 7]).and <|
        (UniformDef.all <| (UniformDef.of_mem 0 2).imp <|
          UniformDef.all <| (UniformDef.of_mem 0 4).imp <|
            (uDef_isLaverCounterexIn.relabel ![4, 7, 1, 8, 0]).not).and <|
        (UniformDef.all <| (UniformDef.of_mem 0 1).imp <|
          UniformDef.all <| (UniformDef.of_mem 0 4).imp <|
            (uDef_pairMem.relabel ![1, 0, 6]).imp
              (uDef_isLaverCounterexIn.relabel ![4, 7, 3, 8, 0]).not)
  have hb2 : UniformDef IsTransitiveClass.{u} 6 (fun _ xs ↦
      (¬ ∃ lam ∈ (xs 1).val, ∃ x ∈ (xs 0).val, IsLaverCounterexIn (xs 0).val (xs 3).val lam
          (xs 4).val x) ∧
      (xs 5).val = ∅) :=
    UniformDef.congr (fun _ htr xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine and_congr (not_congr ?_) Iff.rfl
      exact ⟨fun ⟨lam, hlam, x, hx, h⟩ ↦
          ⟨⟨lam, htr.mem_of_mem (xs 1).property hlam⟩, hlam, ⟨x, htr.mem_of_mem
              (xs 0).property hx⟩, hx, h⟩,
        fun ⟨lam, hlam, x, hx, h⟩ ↦ ⟨lam.val, hlam, x.val, hx, h⟩⟩) <|
      (UniformDef.ex <| (UniformDef.of_mem 0 2).and <|
        UniformDef.ex <| (UniformDef.of_mem 0 2).and <|
          uDef_isLaverCounterexIn.relabel ![2, 5, 1, 6, 0]).not.and
      (uDef_isEmpty.relabel ![5])
  exact hb1.or hb2

end LaverPredicates

/-! ### 2. Absoluteness of Laver Predicates inside Closed Transitive Sets `K` -/

section LaverAbsoluteness

private theorem isUltCollapseOf_unique_val {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ lam : Ordinal.{u}} {Psub U V₀ N₀ q j₀ : ZFSet.{u}} {C : ZFClass.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U) (hV₀M : V₀ ∈ M)
    (uc : UltCollapse M Psub U V₀)
    (hUlt : IsUltCollapseOf C Psub U V₀ (funcSpaceM M Psub V₀) N₀ q j₀)
    (hMemAbs : ∀ f ∈ funcSpaceM M Psub V₀, ∀ g ∈ funcSpaceM M Psub V₀,
      UltMemMemU C Psub U f g ↔ ultMemSet Psub f g ∈ U) :
    ∀ f ∈ funcSpaceM M Psub V₀, ZFSet.zfApp q f = uc.val f := by
  let F₀ := funcSpaceM M Psub V₀
  obtain ⟨hN₀tr, hqF, hqSurj, _, hqMem, _, _⟩ := hUlt
  have hAux : ∀ x : ZFSet.{u}, ∀ f ∈ F₀, uc.val f = x → ZFSet.zfApp q f = x := fun x ↦ by
    induction x using wellFounded_mem.induction with
    | h x ih =>
      intro f hfF hfx
      rw [← hfx]
      refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hqfN : ZFSet.zfApp q f ∈ N₀ := zfApp_mem_of_isFunc hqF hfF
        have hzN : z ∈ N₀ := hN₀tr _ hqfN hz
        obtain ⟨g, hgF, hgz⟩ := hqSurj z hzN
        have hzg : ZFSet.zfApp q g = z := ZFSet.zfApp_eq_of_pair_mem hqF.isZFPartialFunc hgz
        have hmemU : ultMemSet Psub g f ∈ U :=
          (hMemAbs g hgF f hfF).mp ((hqMem g hgF f hfF z hzN (ZFSet.zfApp q f) hqfN hgz
            (pair_zfApp_mem_of_isFunc hqF hfF)).mp hz)
        have hvgvf : uc.val g ∈ uc.val f :=
          (uc.val_mem_iff hM (isModelFilterOn_of_isSupercompactMeasure hM hU)
            hV₀M hgF hfF).mpr hmemU
        have hEq : ZFSet.zfApp q g = uc.val g := ih (uc.val g) (hfx ▸ hvgvf) g hgF rfl
        exact (hzg.symm.trans hEq) ▸ hvgvf
      · have hzN : z ∈ uc.N :=
          uc.hNtr _ (uc.val_mem_N hM hU.Psub_mem hU.U_mem hV₀M hfF) hz
        obtain ⟨g, hgF, hgv⟩ := uc.exists_rep hzN
        have hmemU : ultMemSet Psub g f ∈ U :=
          (uc.val_mem_iff hM (isModelFilterOn_of_isSupercompactMeasure hM hU)
            hV₀M hgF hfF).mp (hgv.symm ▸ hz)
        have hqgqf : ZFSet.zfApp q g ∈ ZFSet.zfApp q f :=
          (hqMem g hgF f hfF _ (zfApp_mem_of_isFunc hqF hgF) _ (zfApp_mem_of_isFunc hqF hfF)
            (pair_zfApp_mem_of_isFunc hqF hgF) (pair_zfApp_mem_of_isFunc hqF hfF)).mpr
            ((hMemAbs g hgF f hfF).mpr hmemU)
        have hEq : ZFSet.zfApp q g = z := ih z (hfx ▸ hz) g hgF hgv
        exact hEq ▸ hqgqf
  exact fun f hfF ↦ hAux (uc.val f) f hfF rfl

private theorem isUltCollapseOf_jApp_eq {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ lam : Ordinal.{u}} {Psub U V₀ N₀ q j₀ a ja : ZFSet.{u}} {C : ZFClass.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U) (hV₀M : V₀ ∈ M)
    (uc : UltCollapse M Psub U V₀)
    (hUlt : IsUltCollapseOf C Psub U V₀ (funcSpaceM M Psub V₀) N₀ q j₀)
    (hMemAbs : ∀ f ∈ funcSpaceM M Psub V₀, ∀ g ∈ funcSpaceM M Psub V₀,
      UltMemMemU C Psub U f g ↔ ultMemSet Psub f g ∈ U)
    (ha : a ∈ V₀) (hja : ZFSet.pair a ja ∈ j₀) : ja = uc.jApp a := by
  have hjaN : ja ∈ N₀ := (ZFSet.pair_mem_prod.mp (hUlt.2.2.2.2.2.1.1 hja)).2
  obtain ⟨c, hcF, hconst, hcq⟩ := hUlt.2.2.2.2.2.2 a ha ja hjaN hja
  have hcFunc : ZFSet.IsFunc Psub V₀ c := (mem_funcSpaceM_iff.mp hcF).1
  have hcEq : c = Psub.prod {a} := ZFSet.ext fun p ↦ by
    constructor
    · intro hp
      obtain ⟨s, hs, y, _, rfl⟩ := ZFSet.mem_prod.mp (hcFunc.1 hp)
      have hy : y = a := hcFunc.isZFPartialFunc.2 s y a hp (hconst s hs)
      exact hy ▸ ZFSet.pair_mem_prod.mpr ⟨hs, ZFSet.mem_singleton.mpr rfl⟩
    · intro hp
      obtain ⟨s, hs, y, hy, rfl⟩ := ZFSet.mem_prod.mp hp
      exact ZFSet.mem_singleton.mp hy ▸ hconst s hs
  have hqVal := isUltCollapseOf_unique_val hM hU hV₀M uc hUlt hMemAbs c hcF
  have hjaEq : ja = ZFSet.zfApp q c :=
    (ZFSet.zfApp_eq_of_pair_mem hUlt.2.1.isZFPartialFunc hcq).symm
  rw [hjaEq, hqVal, hcEq, ← uc.jApp_eq_val_const ha]

private theorem trcl_four_card_le {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {a b c d : ZFSet.{u}} (haM : a ∈ M) (hbM : b ∈ M) (hcM : c ∈ M) (hdM : d ∈ M)
    {μ : Ordinal.{u}} (hω : Ordinal.omega0 ≤ μ) (hμ : M.IsInnerModelCardinal μ)
    (ha : M.modelCard (ZFSet.trcl {a}) ≤ μ) (hb : M.modelCard (ZFSet.trcl {b}) ≤ μ)
    (hc : M.modelCard (ZFSet.trcl {c}) ≤ μ) (hd : M.modelCard (ZFSet.trcl {d}) ≤ μ) :
    M.modelCard (ZFSet.trcl {a, b, c, d}) ≤ μ := by
  let hrud := hM.isZFModel.isRudimentaryClosed
  have h1 := hM.modelCard_trcl_insert_le hcM (hrud.singleton_mem hdM) hω hμ hc hd
  have h2 := hM.modelCard_trcl_insert_le hbM
    (hrud.insert_mem hcM (hrud.singleton_mem hdM)) hω hμ hb h1
  exact hM.modelCard_trcl_insert_le haM
    (hrud.insert_mem hbM (hrud.insert_mem hcM (hrud.singleton_mem hdM))) hω hμ ha h2

private theorem isModelCardinalSet_setClass_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {K : ZFSet.{u}} (hKsub : ∀ z ∈ K, z ∈ M)
    {μ₂ : Ordinal.{u}} (hωμ₂ : Ordinal.omega0 ≤ μ₂) (hμ₂ : M.IsInnerModelCardinal μ₂)
    (hKclosed : ∀ y ∈ M, M.modelCard (ZFSet.trcl {y}) ≤ μ₂ → y ∈ K)
    {lam : Ordinal.{u}} (hlamM : lam.toZFSet ∈ M) (hlamμ₂ : lam ≤ μ₂) :
    (setClass K).IsModelCardinalSet lam.toZFSet ↔ M.IsInnerModelCardinal lam := by
  have hlamCard : M.modelCard (ZFSet.trcl {lam.toZFSet}) ≤ μ₂ :=
    hM.modelCard_trcl_singleton_of_isTransitive_le hlamM
      (ZFSet.isOrdinal_toZFSet lam).isTransitive hωμ₂ hμ₂
      ((hM.modelCard_toZFSet_le hlamM).trans hlamμ₂)
  have hlamK : lam.toZFSet ∈ setClass K := hKclosed lam.toZFSet hlamM hlamCard
  rw [isModelCardinalSet_toZFSet_iff hlamK, isInnerModelCardinal_iff, isInnerModelCardinal_iff]
  simp only [hlamK, hlamM, true_and, mem_setClass_iff]
  constructor
  · intro h α hα ⟨f, hfM, hfBij⟩
    have hαMem : α.toZFSet ∈ lam.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hα
    have hαM : α.toZFSet ∈ M := hM.isZFModel.isTransitiveClass.mem_of_mem hlamM hαMem
    have hαCard : M.modelCard (ZFSet.trcl {α.toZFSet}) ≤ μ₂ :=
      hM.modelCard_trcl_singleton_of_isTransitive_le hαM (ZFSet.isOrdinal_toZFSet α).isTransitive
        hωμ₂ hμ₂ ((hM.modelCard_toZFSet_le hαM).trans (hα.le.trans hlamμ₂))
    have hfK : f ∈ K := hKclosed f hfM
      (hM.modelCard_trcl_subset_prod_le hαM hlamM hfM hfBij.1.1 hωμ₂ hμ₂ hαCard hlamCard)
    exact h α hα ⟨f, hfK, hfBij⟩
  · intro h α hα ⟨f, hfK, hfBij⟩
    exact h α hα ⟨f, hKsub f hfK, hfBij⟩

private theorem powerset2_card_bounds {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam₀ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) (hκlam₀ : κ ≤ lam₀)
    (hlam₀Card : M.IsInnerModelCardinal lam₀) :
    let P₁ := powersetM M lam₀.toZFSet
    let P₂ := powersetM M P₁
    let μ₂ := M.modelCard P₂
    P₁ ∈ M ∧ P₂ ∈ M ∧ Ordinal.omega0 ≤ μ₂ ∧ M.IsInnerModelCardinal μ₂ ∧
      lam₀ ≤ M.modelCard P₁ ∧ M.modelCard P₁ ≤ μ₂ := by
  let hzf := hM.isZFModel
  let P₁ := powersetM M lam₀.toZFSet
  let P₂ := powersetM M P₁
  have hP₁M : P₁ ∈ M := hzf.powersetM_mem hlam₀Card.1
  have hP₂M : P₂ ∈ M := hzf.powersetM_mem hP₁M
  have h1 : lam₀ < M.modelCard P₁ := by
    rw [← hM.modelCard_toZFSet_of_isInnerModelCardinal hlam₀Card]
    exact hM.cantor_modelCard_lt_powersetM hlam₀Card.1
  have h2 : M.modelCard P₁ < M.modelCard P₂ := hM.cantor_modelCard_lt_powersetM hP₁M
  exact ⟨hP₁M, hP₂M, (hκ.1.le.trans hκlam₀).trans (h1.le.trans h2.le),
    hM.isInnerModelCardinal_modelCard hP₂M, h1.le, h2.le⟩

private theorem isClassSupercompactMeasure_setClass_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam₀ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) (hκlam₀ : κ ≤ lam₀)
    (hlam₀Card : M.IsInnerModelCardinal lam₀)
    {K : ZFSet.{u}} (hKtr : K.IsTransitive) (hKsub : ∀ z ∈ K, z ∈ M)
    (hKclosed : ∀ y ∈ M,
      M.modelCard (ZFSet.trcl {y}) ≤ M.modelCard (powersetM M (powersetM M lam₀.toZFSet)) →
        y ∈ K)
    {lam : Ordinal.{u}} (hκlam : κ ≤ lam) (hlam₀ : lam ≤ lam₀) (hlamM : lam.toZFSet ∈ M)
    {Psub U : ZFSet.{u}} (hPK : Psub ∈ K) (hUK : U ∈ K) :
    IsClassSupercompactMeasure (setClass K) κ.toZFSet lam.toZFSet Psub U ↔
      M.IsSupercompactMeasure κ lam Psub U := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  obtain ⟨hP₁M, hP₂M, hωμ₂, hμ₂, hlam₀P₁, hP₁μ₂⟩ := powerset2_card_bounds hM hκ hκlam₀ hlam₀Card
  let P₁ := powersetM M lam₀.toZFSet; let P₂ := powersetM M P₁; let μ₂ := M.modelCard P₂
  have hlamμ₂ : lam ≤ μ₂ := hlam₀.trans (hlam₀P₁.trans hP₁μ₂)
  have hκμ₂ : κ ≤ μ₂ := hκlam.trans hlamμ₂
  have hPM : Psub ∈ M := hKsub Psub hPK
  have hUM : U ∈ M := hKsub U hUK
  have hlamTrCard : M.modelCard (ZFSet.trcl {lam.toZFSet}) ≤ μ₂ :=
    hM.modelCard_trcl_singleton_of_isTransitive_le hlamM
      (ZFSet.isOrdinal_toZFSet lam).isTransitive hωμ₂ hμ₂
      ((hM.modelCard_toZFSet_le hlamM).trans hlamμ₂)
  have hmem_of_sub_lam : ∀ x ∈ M, x ⊆ lam.toZFSet →
      M.modelCard (ZFSet.trcl {x}) ≤ μ₂ := fun x hxM hxsub ↦ by
    have hsub : ZFSet.trcl {x} ⊆ {x} ∪ lam.toZFSet :=
      ZFSet.trcl_subset_of_isTransitive (fun y hy z hzy ↦ by
        rcases ZFSet.mem_union.mp hy with h1 | h2
        · exact ZFSet.mem_union.mpr (.inr (hxsub (ZFSet.mem_singleton.mp h1 ▸ hzy)))
        · exact ZFSet.mem_union.mpr (.inr ((ZFSet.isOrdinal_toZFSet lam).isTransitive y h2 hzy)))
        (fun w hw ↦ ZFSet.mem_union.mpr (.inl hw))
    exact (hM.modelCard_le_of_subset (hzf.trcl_mem (hrud.singleton_mem hxM))
      (hrud.union_mem (hrud.singleton_mem hxM) hlamM) hsub).trans
      (hM.modelCard_union_le (hrud.singleton_mem hxM) hlamM hωμ₂ hμ₂
        (hM.modelCard_singleton_le hxM hωμ₂ hμ₂) ((hM.modelCard_toZFSet_le hlamM).trans hlamμ₂))
  have hmem_of_Psub_U : (∀ x ∈ Psub, x ⊆ lam.toZFSet) → (∀ A ∈ U, A ⊆ Psub) →
      M.modelCard (ZFSet.trcl {Psub}) ≤ μ₂ ∧ M.modelCard (ZFSet.trcl {U}) ≤ μ₂ ∧
      M.modelCard Psub ≤ M.modelCard P₁ ∧ ∀ A ∈ M, A ⊆ Psub → A ∈ K := by
    intro hPsub hUsub
    have hPsubP₁ : Psub ⊆ P₁ := fun x hx ↦ mem_powersetM_iff.mpr
      ⟨fun z hz ↦ Ordinal.toZFSet_subset_toZFSet_iff.mpr hlam₀ (hPsub x hx hz),
        htr.mem_of_mem hPM hx⟩
    have hPcard : M.modelCard Psub ≤ M.modelCard P₁ := hM.modelCard_le_of_subset hPM hP₁M hPsubP₁
    have hPtr : M.modelCard (ZFSet.trcl {Psub}) ≤ μ₂ :=
      hM.modelCard_trcl_subset_powersetM_le hlamM hPM
        (fun x hx ↦ mem_powersetM_iff.mpr ⟨hPsub x hx, htr.mem_of_mem hPM hx⟩)
        hωμ₂ hμ₂ hlamTrCard (hPcard.trans hP₁μ₂)
    have hPowP : M.modelCard (powersetM M Psub) ≤ μ₂ :=
      hM.modelCard_powersetM_le_of_le hPM hP₁M hPcard
    have hUcard : M.modelCard U ≤ μ₂ :=
      (hM.modelCard_le_of_subset hUM (hzf.powersetM_mem hPM) fun A hAU ↦
        mem_powersetM_iff.mpr ⟨hUsub A hAU, htr.mem_of_mem hUM hAU⟩).trans hPowP
    have hUtr : M.modelCard (ZFSet.trcl {U}) ≤ μ₂ :=
      hM.modelCard_trcl_subset_powersetM_le hPM hUM
        (fun A hAU ↦ mem_powersetM_iff.mpr ⟨hUsub A hAU, htr.mem_of_mem hUM hAU⟩)
        hωμ₂ hμ₂ hPtr hUcard
    refine ⟨hPtr, hUtr, hPcard, fun A hAM hAP ↦ hKclosed A hAM ?_⟩
    have hAcard : M.modelCard A ≤ μ₂ :=
      (hM.modelCard_le_of_subset hAM hPM hAP).trans (hPcard.trans hP₁μ₂)
    let T := ({A} ∪ A) ∪ ZFSet.trcl {Psub}
    have hTM : T ∈ M :=
      hrud.union_mem (hrud.union_mem (hrud.singleton_mem hAM) hAM)
        (hzf.trcl_mem (hrud.singleton_mem hPM))
    have hTtr : T.IsTransitive := fun y hy z hzy ↦ by
      simp only [T, ZFSet.mem_union, ZFSet.mem_singleton] at hy ⊢
      rcases hy with ((rfl | hyA) | hyP)
      · exact .inl (.inr hzy)
      · exact .inr (ZFSet.isTransitive_trcl {Psub} y
          (ZFSet.isTransitive_trcl {Psub} Psub
            (ZFSet.subset_trcl {Psub} (ZFSet.mem_singleton.mpr rfl)) (hAP hyA)) hzy)
      · exact .inr (ZFSet.isTransitive_trcl {Psub} y hyP hzy)
    have hsubT : ZFSet.trcl {A} ⊆ T :=
      ZFSet.trcl_subset_of_isTransitive hTtr (fun w hw ↦ by
        rw [ZFSet.mem_singleton.mp hw]; simp [T, ZFSet.mem_union])
    exact (hM.modelCard_le_of_subset (hzf.trcl_mem (hrud.singleton_mem hAM)) hTM hsubT).trans
      (hM.modelCard_union_le (hrud.union_mem (hrud.singleton_mem hAM) hAM)
        (hzf.trcl_mem (hrud.singleton_mem hPM)) hωμ₂ hμ₂
        (hM.modelCard_union_le (hrud.singleton_mem hAM) hAM hωμ₂ hμ₂
          (hM.modelCard_singleton_le hAM hωμ₂ hμ₂) hAcard) hPtr)
  constructor
  · rintro ⟨⟨⟨ω, _, hωEq, hωκ⟩, _, hκC, hlamC, hPiff, hUsub, hPU, hempNot, hUltra, hUp⟩,
      ⟨hComp, hFine, hNorm⟩⟩
    have hlamCard : M.IsInnerModelCardinal lam :=
      (isModelCardinalSet_setClass_iff hM hKsub hωμ₂ hμ₂ hKclosed hlamM hlamμ₂).mp hlamC
    have hPsub_lam : ∀ x ∈ Psub, x ⊆ lam.toZFSet := fun x hx ↦
      ((hPiff x (hKtr Psub hPK hx)).mp hx).1
    obtain ⟨hPtr, hUtr, _, hsubP_K⟩ := hmem_of_Psub_U hPsub_lam hUsub
    have hF_in_K : ∀ {α : Ordinal.{u}}, α ≤ lam → α.toZFSet ∈ M →
        ∀ F ∈ M, ZFSet.IsFunc α.toZFSet U F → F ∈ K := fun {α} hαlam hαM F hFM hFF ↦ by
      have hαtr : M.modelCard (ZFSet.trcl {α.toZFSet}) ≤ μ₂ :=
        hM.modelCard_trcl_singleton_of_isTransitive_le hαM
          (ZFSet.isOrdinal_toZFSet α).isTransitive hωμ₂ hμ₂
          ((hM.modelCard_toZFSet_le hαM).trans (hαlam.trans hlamμ₂))
      exact hKclosed F hFM (hM.modelCard_trcl_subset_prod_le hαM hUM hFM hFF.1 hωμ₂ hμ₂ hαtr hUtr)
    refine ⟨hκ.1, hκlam, hκ.2.1, hlamCard, hPM, hUM, fun x ↦ ?_, hUsub, hPU, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro hxP
        have hxK : x ∈ K := hKtr Psub hPK hxP
        obtain ⟨hxsub, β, hβκ, f, hfK, hfinj⟩ := (hPiff x hxK).mp hxP
        obtain ⟨β₀, hβ₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβκ
        exact ⟨hKsub x hxK, hxsub, β₀, hβ₀, f, hKsub f hfK, hfinj⟩
      · rintro ⟨hxM, hxsub, β, hβκ, f, hfM, hfinj⟩
        have hxK : x ∈ K := hKclosed x hxM (hmem_of_sub_lam x hxM hxsub)
        have hβM : β.toZFSet ∈ M := hzf.ord_mem_of_lt hβκ hκ.2.1.1
        have hβtr : M.modelCard (ZFSet.trcl {β.toZFSet}) ≤ μ₂ :=
          hM.modelCard_trcl_singleton_of_isTransitive_le hβM
            (ZFSet.isOrdinal_toZFSet β).isTransitive hωμ₂ hμ₂
            ((hM.modelCard_toZFSet_le hβM).trans (hβκ.le.trans hκμ₂))
        have hfK : f ∈ K := hKclosed f hfM
          (hM.modelCard_trcl_subset_prod_le hxM hβM hfM hfinj.1.1 hωμ₂ hμ₂
            (hmem_of_sub_lam x hxM hxsub) hβtr)
        exact (hPiff x hxK).mpr ⟨hxsub, β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβκ, f, hfK,
          hfinj⟩
    · exact hempNot ∅ (hKclosed ∅ hrud.1
        ((modelCard_trcl_empty_lt hM hκ.1 hκ.2.1.1).le.trans (hκlam.trans hlamμ₂))) rfl
    · intro A hAM hAP
      rcases hUltra A (hsubP_K A hAM hAP) hAP with hAU | ⟨B, hBU, hBEq⟩
      · exact .inl hAU
      · exact .inr (hBEq ▸ hBU)
    · intro A hAU B hBM hAB hBP
      exact hUp A hAU B (hsubP_K B hBM hBP) hAB hBP
    · intro α hακ F hFM hFF
      have hαM : α.toZFSet ∈ M := hzf.ord_mem_of_lt hακ hκ.2.1.1
      have hFK : F ∈ K := hF_in_K (hακ.le.trans hκlam) hαM F hFM hFF
      obtain ⟨D, hDU, hDIff⟩ := hComp α.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hακ) F hFK hFF
      have hDEq : D = Psub.sep (fun x ↦ ∀ ξ < α, ∀ A, ZFSet.pair ξ.toZFSet A ∈ F → x ∈ A) := by
        refine ZFSet.ext fun x ↦ ?_
        rw [ZFSet.mem_sep]
        constructor
        · intro hxD
          obtain ⟨hxP, hall⟩ := (hDIff x (hKtr D (hKtr U hUK hDU) hxD)).mp hxD
          refine ⟨hxP, fun ξ hξ A hp ↦ hall ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ) A
            (pfa_pairR_mem (setClass_isTransitiveClass hKtr) (hKtr F hFK hp)) hp⟩
        · rintro ⟨hxP, hall⟩
          refine (hDIff x (hKtr Psub hPK hxP)).mpr ⟨hxP, fun ξ hξ A _ hp ↦ ?_⟩
          obtain ⟨ξ₀, hξ₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ
          exact hall ξ₀ hξ₀ A hp
      exact hDEq ▸ hDU
    · intro β hβlam
      obtain ⟨D, hDU, hDIff⟩ := hFine β.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβlam)
      have hDEq : D = Psub.sep (fun x ↦ β.toZFSet ∈ x) := ZFSet.ext fun x ↦ by
        rw [ZFSet.mem_sep]
        exact ⟨fun hxD ↦ (hDIff x (hKtr D (hKtr U hUK hDU) hxD)).mp hxD,
          fun ⟨hxP, hβx⟩ ↦ (hDIff x (hKtr Psub hPK hxP)).mpr ⟨hxP, hβx⟩⟩
      exact hDEq ▸ hDU
    · intro F hFM hFF
      have hFK : F ∈ K := hF_in_K le_rfl hlamM F hFM hFF
      obtain ⟨D, hDU, hDIff⟩ := hNorm F hFK hFF
      have hDEq : D = Psub.sep (fun x ↦ ∀ β < lam, β.toZFSet ∈ x →
          ∀ A, ZFSet.pair β.toZFSet A ∈ F → x ∈ A) := ZFSet.ext fun x ↦ by
        rw [ZFSet.mem_sep]
        constructor
        · intro hxD
          obtain ⟨hxP, hall⟩ := (hDIff x (hKtr D (hKtr U hUK hDU) hxD)).mp hxD
          refine ⟨hxP, fun β hβ hβx A hp ↦ hall β.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ)
            hβx A (pfa_pairR_mem (setClass_isTransitiveClass hKtr) (hKtr F hFK hp)) hp⟩
        · rintro ⟨hxP, hall⟩
          refine (hDIff x (hKtr Psub hPK hxP)).mpr ⟨hxP, fun β hβ hβx A _ hp ↦ ?_⟩
          obtain ⟨β₀, hβ₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
          exact hall β₀ hβ₀ hβx A hp
      exact hDEq ▸ hDU
  · intro hU
    have hωK : Ordinal.omega0.toZFSet ∈ K := hKclosed _ hzf.pfa_omega0_mem
      (hM.modelCard_trcl_singleton_of_isTransitive_le hzf.pfa_omega0_mem
        (ZFSet.isOrdinal_toZFSet Ordinal.omega0).isTransitive hωμ₂ hμ₂
        ((hM.modelCard_toZFSet_le hzf.pfa_omega0_mem).trans hωμ₂))
    have hκC : (setClass K).IsModelCardinalSet κ.toZFSet :=
      (isModelCardinalSet_setClass_iff hM hKsub hωμ₂ hμ₂ hKclosed hκ.2.1.1 hκμ₂).mpr hκ.2.1
    have hlamC : (setClass K).IsModelCardinalSet lam.toZFSet :=
      (isModelCardinalSet_setClass_iff hM hKsub hωμ₂ hμ₂ hKclosed hlamM hlamμ₂).mpr hU.lam_card
    refine ⟨⟨⟨Ordinal.omega0.toZFSet, hωK, rfl, Ordinal.toZFSet_mem_toZFSet_iff.mpr hU.omega0_lt⟩,
      ?_, hκC, hlamC, ?_, hU.subset_Psub, hU.Psub_mem_U,
      fun e _ he ↦ he ▸ hU.empty_notMem, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le hκlam with rfl | hlt
      · exact .inl rfl
      · exact .inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
    · intro x hxK
      rw [hU.mem_Psub_iff]
      constructor
      · rintro ⟨_, hxsub, β, hβκ, f, hfM, hfinj⟩
        have hβM : β.toZFSet ∈ M := hzf.ord_mem_of_lt hβκ hκ.2.1.1
        have hβtr : M.modelCard (ZFSet.trcl {β.toZFSet}) ≤ μ₂ :=
          hM.modelCard_trcl_singleton_of_isTransitive_le hβM
            (ZFSet.isOrdinal_toZFSet β).isTransitive hωμ₂ hμ₂
            ((hM.modelCard_toZFSet_le hβM).trans (hβκ.le.trans hκμ₂))
        have hfK : f ∈ K := hKclosed f hfM
          (hM.modelCard_trcl_subset_prod_le (hKsub x hxK) hβM hfM hfinj.1.1 hωμ₂ hμ₂
            (hmem_of_sub_lam x (hKsub x hxK) hxsub) hβtr)
        exact ⟨hxsub, β.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr hβκ, f, hfK, hfinj⟩
      · rintro ⟨hxsub, β, hβκ, f, hfK, hfinj⟩
        obtain ⟨β₀, hβ₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβκ
        exact ⟨hKsub x hxK, hxsub, β₀, hβ₀, f, hKsub f hfK, hfinj⟩
    · intro A hAK hAP
      rcases hU.ultra A (hKsub A hAK) hAP with hAU | hAcU
      · exact .inl hAU
      · exact .inr ⟨Psub \ A, hAcU, rfl⟩
    · intro A hAU B hBK hAB hBP
      exact hU.upward A hAU B (hKsub B hBK) hAB hBP
    · intro β hβκ F hFK hFF
      obtain ⟨β₀, hβ₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβκ
      refine ⟨_, hU.complete β₀ hβ₀ F (hKsub F hFK) hFF, fun x _ ↦ ?_⟩
      rw [ZFSet.mem_sep]
      refine and_congr_right fun _ ↦ ⟨fun h ξ hξ A _ hp ↦ ?_, fun h ξ hξ A hp ↦ ?_⟩
      · obtain ⟨ξ₀, hξ₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hξ
        exact h ξ₀ hξ₀ A hp
      · exact h ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ) A
          (pfa_pairR_mem (setClass_isTransitiveClass hKtr) (hKtr F hFK hp)) hp
    · intro β hβlam
      obtain ⟨β₀, hβ₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβlam
      exact ⟨_, hU.fine β₀ hβ₀, fun _ _ ↦ ZFSet.mem_sep⟩
    · intro F hFK hFF
      refine ⟨_, hU.normal F (hKsub F hFK) hFF, fun x _ ↦ ?_⟩
      rw [ZFSet.mem_sep]
      refine and_congr_right fun _ ↦ ⟨fun h β hβ hβx A _ hp ↦ ?_, fun h β hβ hβx A hp ↦ ?_⟩
      · obtain ⟨β₀, hβ₀, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
        exact h β₀ hβ₀ hβx A hp
      · exact h β.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ) hβx A
          (pfa_pairR_mem (setClass_isTransitiveClass hKtr) (hKtr F hFK hp)) hp

private theorem isLaverWitness_setClass_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam₀ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) (hκlam₀ : κ ≤ lam₀)
    (hlam₀Card : M.IsInnerModelCardinal lam₀)
    {K : ZFSet.{u}} (hKtr : K.IsTransitive) (hKsub : ∀ z ∈ K, z ∈ M)
    (hKclosed : ∀ y ∈ M,
      M.modelCard (ZFSet.trcl {y}) ≤ M.modelCard (powersetM M (powersetM M lam₀.toZFSet)) →
        y ∈ K)
    {ℓ x : ZFSet.{u}} (hℓM : ℓ ∈ M) (hℓCard : M.modelCard (ZFSet.trcl {ℓ}) ≤ κ)
    {lam : Ordinal.{u}} (hκlam : κ ≤ lam) (hlam₀ : lam ≤ lam₀)
    (hlamCard : M.IsInnerModelCardinal lam)
    (hxM : x ∈ M) (hxCard : M.modelCard (ZFSet.trcl {x}) ≤ lam) :
    IsLaverWitness (setClass K) κ.toZFSet lam.toZFSet ℓ x ↔
      ∃ Psub U : ZFSet.{u}, M.IsSupercompactMeasure κ lam Psub U ∧
        ∃ uc : UltCollapse M Psub U (ZFSet.trcl {ℓ, κ.toZFSet, x, ∅}),
          ZFSet.pair κ.toZFSet x ∈ uc.jApp ℓ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  obtain ⟨hP₁M, hP₂M, hωμ₂, hμ₂, hlam₀P₁, hP₁μ₂⟩ := powerset2_card_bounds hM hκ hκlam₀ hlam₀Card
  let P₁ := powersetM M lam₀.toZFSet; let P₂ := powersetM M P₁; let μ₂ := M.modelCard P₂
  have hωlam : Ordinal.omega0 ≤ lam := hκ.1.le.trans hκlam
  have hlamμ₂ : lam ≤ μ₂ := hlam₀.trans (hlam₀P₁.trans hP₁μ₂)
  let V₀ := ZFSet.trcl {ℓ, κ.toZFSet, x, ∅}
  have h4M : ({ℓ, κ.toZFSet, x, ∅} : ZFSet.{u}) ∈ M :=
    hrud.insert_mem hℓM (hrud.insert_mem hκ.2.1.1 (hrud.insert_mem hxM (hrud.singleton_mem hrud.1)))
  have hV₀M : V₀ ∈ M := hzf.trcl_mem h4M
  have hV₀tr : V₀.IsTransitive := ZFSet.isTransitive_trcl _
  have hℓV₀ : ℓ ∈ V₀ := ZFSet.subset_trcl _ (by simp)
  have hκV₀ : κ.toZFSet ∈ V₀ := ZFSet.subset_trcl _ (by simp)
  have hxV₀ : x ∈ V₀ := ZFSet.subset_trcl _ (by simp)
  have hempV₀ : (∅ : ZFSet.{u}) ∈ V₀ := ZFSet.subset_trcl _ (by simp)
  have hκTrCard : M.modelCard (ZFSet.trcl {κ.toZFSet}) ≤ lam :=
    hM.modelCard_trcl_singleton_of_isTransitive_le hκ.2.1.1
      (ZFSet.isOrdinal_toZFSet κ).isTransitive hωlam hlamCard
      ((hM.modelCard_toZFSet_le hκ.2.1.1).trans hκlam)
  have hempTrCard : M.modelCard (ZFSet.trcl {(∅ : ZFSet.{u})}) ≤ lam :=
    (modelCard_trcl_empty_lt hM hκ.1 hκ.2.1.1).le.trans hκlam
  have hV₀Card : M.modelCard V₀ ≤ lam :=
    trcl_four_card_le hM hℓM hκ.2.1.1 hxM hrud.1 hωlam hlamCard
      (hℓCard.trans hκlam) hκTrCard hxCard hempTrCard
  have hV₀TrCard : M.modelCard (ZFSet.trcl {V₀}) ≤ μ₂ :=
    hM.modelCard_trcl_singleton_of_isTransitive_le hV₀M hV₀tr hωμ₂ hμ₂ (hV₀Card.trans hlamμ₂)
  have hV₀K : V₀ ∈ K := hKclosed V₀ hV₀M hV₀TrCard
  have hmeasure_bounds : ∀ {Psub U : ZFSet.{u}}, M.IsSupercompactMeasure κ lam Psub U →
      Psub ∈ K ∧ U ∈ K ∧ funcSpaceM M Psub V₀ ∈ K ∧
      M.modelCard (ZFSet.trcl {Psub}) ≤ μ₂ ∧ M.modelCard (funcSpaceM M Psub V₀) ≤ μ₂ ∧
      M.modelCard (ZFSet.trcl {funcSpaceM M Psub V₀}) ≤ μ₂ ∧
      ∀ f ∈ funcSpaceM M Psub V₀, f ∈ K := fun {Psub U} hU ↦ by
    have hPsubP₁ : Psub ⊆ P₁ := fun s hs ↦ mem_powersetM_iff.mpr
      ⟨fun z hz ↦ Ordinal.toZFSet_subset_toZFSet_iff.mpr hlam₀
          (((hU.mem_Psub_iff s).mp hs).2.1 hz),
        htr.mem_of_mem hU.Psub_mem hs⟩
    have hPcardP₁ : M.modelCard Psub ≤ M.modelCard P₁ :=
      hM.modelCard_le_of_subset hU.Psub_mem hP₁M hPsubP₁
    have hlamTr : M.modelCard (ZFSet.trcl {lam.toZFSet}) ≤ μ₂ :=
      hM.modelCard_trcl_singleton_of_isTransitive_le hlamCard.1
        (ZFSet.isOrdinal_toZFSet lam).isTransitive hωμ₂ hμ₂
        ((hM.modelCard_toZFSet_le hlamCard.1).trans hlamμ₂)
    have hPtr : M.modelCard (ZFSet.trcl {Psub}) ≤ μ₂ :=
      hM.modelCard_trcl_subset_powersetM_le hlamCard.1 hU.Psub_mem
        (fun s hs ↦ mem_powersetM_iff.mpr
          ⟨((hU.mem_Psub_iff s).mp hs).2.1, htr.mem_of_mem hU.Psub_mem hs⟩)
        hωμ₂ hμ₂ hlamTr (hPcardP₁.trans hP₁μ₂)
    have hPowP : M.modelCard (powersetM M Psub) ≤ μ₂ :=
      hM.modelCard_powersetM_le_of_le hU.Psub_mem hP₁M hPcardP₁
    have hUcard : M.modelCard U ≤ μ₂ :=
      (hM.modelCard_le_of_subset hU.U_mem (hzf.powersetM_mem hU.Psub_mem) fun A hAU ↦
        mem_powersetM_iff.mpr ⟨hU.subset_Psub A hAU, htr.mem_of_mem hU.U_mem hAU⟩).trans hPowP
    have hUtr : M.modelCard (ZFSet.trcl {U}) ≤ μ₂ :=
      hM.modelCard_trcl_subset_powersetM_le hU.Psub_mem hU.U_mem
        (fun A hAU ↦ mem_powersetM_iff.mpr ⟨hU.subset_Psub A hAU, htr.mem_of_mem hU.U_mem hAU⟩)
        hωμ₂ hμ₂ hPtr hUcard
    have hPVM : Psub.prod V₀ ∈ M := hrud.prod_mem hU.Psub_mem hV₀M
    have hPVcardP₁ : M.modelCard (Psub.prod V₀) ≤ M.modelCard P₁ :=
      hM.modelCard_prod_le hU.Psub_mem hV₀M ((hκ.1.le.trans hκlam₀).trans hlam₀P₁)
        (hM.isInnerModelCardinal_modelCard hP₁M) hPcardP₁ (hV₀Card.trans (hlam₀.trans hlam₀P₁))
    have hPVtr : M.modelCard (ZFSet.trcl {Psub.prod V₀}) ≤ μ₂ :=
      hM.modelCard_trcl_subset_prod_le hU.Psub_mem hV₀M hPVM (fun _ h ↦ h) hωμ₂ hμ₂ hPtr hV₀TrCard
    let F₀ := funcSpaceM M Psub V₀
    have hF₀M : F₀ ∈ M := hzf.funcSpaceM_mem hU.Psub_mem hV₀M
    have hF₀sub : F₀ ⊆ powersetM M (Psub.prod V₀) := fun f hf ↦
      mem_powersetM_iff.mpr ⟨(mem_funcSpaceM_iff.mp hf).1.1, (mem_funcSpaceM_iff.mp hf).2⟩
    have hF₀card : M.modelCard F₀ ≤ μ₂ :=
      (hM.modelCard_le_of_subset hF₀M (hzf.powersetM_mem hPVM) hF₀sub).trans
        (hM.modelCard_powersetM_le_of_le hPVM hP₁M hPVcardP₁)
    have hF₀tr : M.modelCard (ZFSet.trcl {F₀}) ≤ μ₂ :=
      hM.modelCard_trcl_subset_powersetM_le hPVM hF₀M hF₀sub hωμ₂ hμ₂ hPVtr hF₀card
    exact ⟨hKclosed Psub hU.Psub_mem hPtr, hKclosed U hU.U_mem hUtr, hKclosed F₀ hF₀M hF₀tr,
      hPtr, hF₀card, hF₀tr, fun f hf ↦ hKtr F₀ (hKclosed F₀ hF₀M hF₀tr) hf⟩
  have hMemEqAbs : ∀ {Psub U : ZFSet.{u}}, M.IsSupercompactMeasure κ lam Psub U →
      Psub ∈ K → U ∈ K →
      (∀ f ∈ funcSpaceM M Psub V₀, ∀ g ∈ funcSpaceM M Psub V₀,
        UltEqMemU (setClass K) Psub U f g ↔ ultEqSet Psub f g ∈ U) ∧
      (∀ f ∈ funcSpaceM M Psub V₀, ∀ g ∈ funcSpaceM M Psub V₀,
        UltMemMemU (setClass K) Psub U f g ↔ ultMemSet Psub f g ∈ U) := fun {Psub U} hU hPK hUK ↦ by
    constructor
    · intro f hf g hg
      have hfK : f ∈ K := (hmeasure_bounds hU).2.2.2.2.2.2 f hf
      constructor
      · rintro ⟨A, hAU, hA⟩
        have hEq : A = ultEqSet Psub f g := ZFSet.ext fun s ↦ by
          rw [mem_ultEqSet_iff]
          constructor
          · intro hsA
            obtain ⟨hsP, y, _, h1, h2⟩ := (hA s (hKtr A (hKtr U hUK hAU) hsA)).mp hsA
            exact ⟨hsP, y, h1, h2⟩
          · rintro ⟨hsP, y, h1, h2⟩
            exact (hA s (hKtr Psub hPK hsP)).mpr
              ⟨hsP, y, pfa_pairR_mem (setClass_isTransitiveClass hKtr) (hKtr f hfK h1), h1, h2⟩
        exact hEq ▸ hAU
      · intro hAU
        refine ⟨ultEqSet Psub f g, hAU, fun s _ ↦ ?_⟩
        rw [mem_ultEqSet_iff]
        exact and_congr_right fun _ ↦
          ⟨fun ⟨y, h1, h2⟩ ↦ ⟨y, pfa_pairR_mem (setClass_isTransitiveClass hKtr) (hKtr f hfK h1),
              h1, h2⟩,
           fun ⟨y, _, h1, h2⟩ ↦ ⟨y, h1, h2⟩⟩
    · intro f hf g hg
      have hfK : f ∈ K := (hmeasure_bounds hU).2.2.2.2.2.2 f hf
      have hgK : g ∈ K := (hmeasure_bounds hU).2.2.2.2.2.2 g hg
      constructor
      · rintro ⟨A, hAU, hA⟩
        have hEq : A = ultMemSet Psub f g := ZFSet.ext fun s ↦ by
          rw [mem_ultMemSet_iff]
          constructor
          · intro hsA
            obtain ⟨hsP, y, _, z, _, h1, h2, h3⟩ := (hA s (hKtr A (hKtr U hUK hAU) hsA)).mp hsA
            exact ⟨hsP, y, z, h1, h2, h3⟩
          · rintro ⟨hsP, y, z, h1, h2, h3⟩
            exact (hA s (hKtr Psub hPK hsP)).mpr
              ⟨hsP, y, pfa_pairR_mem (setClass_isTransitiveClass hKtr) (hKtr f hfK h1),
                z, pfa_pairR_mem (setClass_isTransitiveClass hKtr) (hKtr g hgK h2), h1, h2, h3⟩
        exact hEq ▸ hAU
      · intro hAU
        refine ⟨ultMemSet Psub f g, hAU, fun s _ ↦ ?_⟩
        rw [mem_ultMemSet_iff]
        exact and_congr_right fun _ ↦
          ⟨fun ⟨y, z, h1, h2, h3⟩ ↦
            ⟨y, pfa_pairR_mem (setClass_isTransitiveClass hKtr) (hKtr f hfK h1),
             z, pfa_pairR_mem (setClass_isTransitiveClass hKtr) (hKtr g hgK h2), h1, h2, h3⟩,
           fun ⟨y, _, z, _, h1, h2, h3⟩ ↦ ⟨y, z, h1, h2, h3⟩⟩
  constructor
  · rintro ⟨e₀, _, rfl, Psub, hPK, U, hUK, hUcls, V₀', hV'K, hTr4, F₀', hF'K, hFS,
      N₀, _, q, _, j₀, _, hUlt, jg, _, hjg1, hjg2⟩
    have hU : M.IsSupercompactMeasure κ lam Psub U :=
      (isClassSupercompactMeasure_setClass_iff hM hκ hκlam₀ hlam₀Card hKtr hKsub hKclosed
        hκlam hlam₀ hlamCard.1 hPK hUK).mp hUcls
    have hV'Eq : V₀' = V₀ := ZFSet.ext fun z ↦
      ⟨fun hz ↦ hTr4.2.2.2.2.2 V₀ hV₀K hV₀tr hℓV₀ hκV₀ hxV₀ hempV₀ hz,
       fun hz ↦ ZFSet.trcl_subset_of_isTransitive hTr4.1 (fun w hw ↦ by
         simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hw
         rcases hw with rfl | rfl | rfl | rfl
         · exact hTr4.2.1
         · exact hTr4.2.2.1
         · exact hTr4.2.2.2.1
         · exact hTr4.2.2.2.2.1) hz⟩
    subst hV'Eq
    have hF'Eq : F₀' = funcSpaceM M Psub V₀ := ZFSet.ext fun f ↦ by
      rw [mem_funcSpaceM_iff]
      constructor
      · intro hf
        have hfK : f ∈ K := hKtr F₀' hF'K hf
        exact ⟨(hFS f hfK).mp hf, hKsub f hfK⟩
      · rintro ⟨hfF, hfM⟩
        have hfK : f ∈ K := (hmeasure_bounds hU).2.2.2.2.2.2 f (mem_funcSpaceM_iff.mpr ⟨hfF, hfM⟩)
        exact (hFS f hfK).mpr hfF
    subst hF'Eq
    obtain ⟨uc⟩ := exists_ultCollapse hM
      (isModelCountablyCompleteUltrafilterOn_of_isSupercompactMeasure hzf hU)
      hV₀M hV₀tr hempV₀
    have hjgEq : jg = uc.jApp ℓ :=
      isUltCollapseOf_jApp_eq hzf hU hV₀M uc hUlt (hMemEqAbs hU hPK hUK).2 hℓV₀ hjg1
    exact ⟨Psub, U, hU, uc, hjgEq ▸ hjg2⟩
  · rintro ⟨Psub, U, hU, uc, hjgMem⟩
    obtain ⟨hPK, hUK, hF₀K, _, hF₀card, hF₀tr, hF₀subK⟩ := hmeasure_bounds hU
    have hempK : (∅ : ZFSet.{u}) ∈ K := hKclosed ∅ hrud.1 (hempTrCard.trans hlamμ₂)
    let F₀ := funcSpaceM M Psub V₀
    have hF₀M : F₀ ∈ M := hzf.funcSpaceM_mem hU.Psub_mem hV₀M
    let q := (F₀.prod uc.N).sep fun p ↦
      ∃ f ∈ F₀, ∃ y ∈ uc.N, p = ZFSet.pair f y ∧ uc.val f = y
    have hqM : q ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        constructor
        · rintro ⟨f, hfF, y, hyN, hp, hval⟩
          exact ⟨⟨f, htr.mem_of_mem hF₀M hfF⟩, ⟨y, htr.mem_of_mem uc.hNM hyN⟩, hyN, hp, hfF, hval⟩
        · rintro ⟨f, y, hyN, hp, hfF, hval⟩
          exact ⟨f.val, hfF, y.val, hyN, hp, hval⟩) <|
        ModelDef.ex <| ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨uc.N, uc.hNM⟩).and <|
          ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
          (mDef_uc_val hzf hU.Psub_mem hU.U_mem hV₀M uc).relabel ![1, 0]).sep_mem
        htr hzf.satisfiesComprehension (hrud.prod_mem hF₀M uc.hNM)
    have hqPair : ∀ f y, ZFSet.pair f y ∈ q ↔ f ∈ F₀ ∧ uc.val f = y := fun f y ↦ by
      rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
      constructor
      · rintro ⟨⟨hfF, _⟩, f', _, y', _, hEq, hval⟩
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
        exact ⟨hfF, hval⟩
      · rintro ⟨hfF, rfl⟩
        have hyN : uc.val f ∈ uc.N :=
          uc.val_mem_N hzf hU.Psub_mem hU.U_mem hV₀M hfF
        exact ⟨⟨hfF, hyN⟩, f, hfF, uc.val f, hyN, rfl, rfl⟩
    have hqFunc : ZFSet.IsFunc F₀ uc.N q :=
      ⟨ZFSet.sep_subset, fun f hfF ↦ ⟨uc.val f, (hqPair f _).mpr ⟨hfF, rfl⟩,
        fun y hy ↦ ((hqPair f y).mp hy).2.symm⟩⟩
    have hqSurj : ∀ y ∈ uc.N, ∃ f ∈ F₀, ZFSet.pair f y ∈ q := fun y hyN ↦ by
      obtain ⟨f, hfF, hval⟩ := uc.exists_rep hyN
      exact ⟨f, hfF, (hqPair f y).mpr ⟨hfF, hval⟩⟩
    have hNcard : M.modelCard uc.N ≤ μ₂ :=
      (hM.modelCard_le_of_surjection hF₀M uc.hNM hqM hqFunc hqSurj).trans hF₀card
    have hNtr : M.modelCard (ZFSet.trcl {uc.N}) ≤ μ₂ :=
      hM.modelCard_trcl_singleton_of_isTransitive_le uc.hNM uc.hNtr hωμ₂ hμ₂ hNcard
    have hNK : uc.N ∈ K := hKclosed uc.N uc.hNM hNtr
    have hqK : q ∈ K := hKclosed q hqM
      (hM.modelCard_trcl_subset_prod_le hF₀M uc.hNM hqM hqFunc.1 hωμ₂ hμ₂ hF₀tr hNtr)
    have hjK : uc.j ∈ K := hKclosed uc.j uc.hjM
      (hM.modelCard_trcl_subset_prod_le hV₀M uc.hNM uc.hjM uc.hjFunc.1 hωμ₂ hμ₂ hV₀TrCard hNtr)
    obtain ⟨hEqAbs, hMemAbs⟩ := hMemEqAbs hU hPK hUK
    refine ⟨∅, hempK, rfl, Psub, hPK, U, hUK,
      (isClassSupercompactMeasure_setClass_iff hM hκ hκlam₀ hlam₀Card hKtr hKsub hKclosed
        hκlam hlam₀ hlamCard.1 hPK hUK).mpr hU,
      V₀, hV₀K, ⟨hV₀tr, hℓV₀, hκV₀, hxV₀, hempV₀, fun T _ hTtr h1 h2 h3 h4 ↦
        ZFSet.trcl_subset_of_isTransitive hTtr (fun w hw ↦ by
          simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> assumption)⟩,
      F₀, hF₀K, fun f hfK ↦ by
        rw [mem_funcSpaceM_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hKsub f hfK⟩⟩,
      uc.N, hNK, q, hqK, uc.j, hjK,
      ⟨uc.hNtr, hqFunc, hqSurj, ?_, ?_, uc.hjFunc, ?_⟩,
      uc.jApp ℓ, uc.jApp_mem_N hℓV₀, pair_zfApp_mem_of_isFunc uc.hjFunc hℓV₀, hjgMem⟩
    · intro f hf g hg yf _ yg _ h1 h2
      rw [← ((hqPair f yf).mp h1).2, ← ((hqPair g yg).mp h2).2,
        uc.val_eq_iff hzf (isModelFilterOn_of_isSupercompactMeasure hzf hU) hV₀M hf hg,
        hEqAbs f hf g hg]
    · intro f hf g hg yf _ yg _ h1 h2
      rw [← ((hqPair f yf).mp h1).2, ← ((hqPair g yg).mp h2).2,
        uc.val_mem_iff hzf (isModelFilterOn_of_isSupercompactMeasure hzf hU) hV₀M hf hg,
        hMemAbs f hf g hg]
    · intro a ha ja _ hja
      have hjaEq : ja = uc.jApp a :=
        (ZFSet.zfApp_eq_of_pair_mem uc.hjFunc.isZFPartialFunc hja).symm
      refine ⟨Psub.prod {a}, constFunc_mem_funcSpaceM hzf hU.Psub_mem hV₀M ha,
        fun s hs ↦ ZFSet.pair_mem_prod.mpr ⟨hs, ZFSet.mem_singleton.mpr rfl⟩,
        (hqPair _ _).mpr ⟨constFunc_mem_funcSpaceM hzf hU.Psub_mem hV₀M ha,
          (uc.jApp_eq_val_const ha).symm.trans hjaEq.symm⟩⟩

private theorem isLaverCounterex_setClass_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam₀ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) (hκlam₀ : κ ≤ lam₀)
    (hlam₀Card : M.IsInnerModelCardinal lam₀)
    {K : ZFSet.{u}} (hKtr : K.IsTransitive) (hKsub : ∀ z ∈ K, z ∈ M)
    (hKclosed : ∀ y ∈ M,
      M.modelCard (ZFSet.trcl {y}) ≤ M.modelCard (powersetM M (powersetM M lam₀.toZFSet)) →
        y ∈ K)
    {ℓ x : ZFSet.{u}} (hℓM : ℓ ∈ M) (hℓCard : M.modelCard (ZFSet.trcl {ℓ}) ≤ κ)
    {lam : Ordinal.{u}} (hκlam : κ ≤ lam) (hlam₀ : lam ≤ lam₀) (hlamM : lam.toZFSet ∈ M)
    (hxK : x ∈ K) :
    IsLaverCounterex (setClass K) κ.toZFSet lam.toZFSet ℓ x ↔
      M.IsInnerModelCardinal lam ∧ M.modelCard (ZFSet.trcl {x}) ≤ lam ∧
      ¬ (∃ Psub U : ZFSet.{u}, M.IsSupercompactMeasure κ lam Psub U ∧
          ∃ uc : UltCollapse M Psub U (ZFSet.trcl {ℓ, κ.toZFSet, x, ∅}),
            ZFSet.pair κ.toZFSet x ∈ uc.jApp ℓ) := by
  let hzf := hM.isZFModel; let hrud := hzf.isRudimentaryClosed
  obtain ⟨_, _, hωμ₂, hμ₂, hlam₀P₁, hP₁μ₂⟩ := powerset2_card_bounds hM hκ hκlam₀ hlam₀Card
  have hlamμ₂ : lam ≤ M.modelCard (powersetM M (powersetM M lam₀.toZFSet)) :=
    hlam₀.trans (hlam₀P₁.trans hP₁μ₂)
  have hxM : x ∈ M := hKsub x hxK
  have hκle : κ.toZFSet = lam.toZFSet ∨ κ.toZFSet ∈ lam.toZFSet := by
    rcases eq_or_lt_of_le hκlam with rfl | hlt
    · exact .inl rfl
    · exact .inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
  simp only [IsLaverCounterex, ZFSet.isOrdinal_toZFSet, hκle, true_and, mem_setClass_iff]
  rw [isModelCardinalSet_setClass_iff hM hKsub hωμ₂ hμ₂ hKclosed hlamM hlamμ₂]
  refine and_congr_right fun hlamCard ↦ ?_
  have htrclIff : (∃ T ∈ K, T.IsTransitive ∧ x ∈ T ∧
      ∃ f ∈ K, ZFSet.IsZFInjection T lam.toZFSet f) ↔ M.modelCard (ZFSet.trcl {x}) ≤ lam := by
    constructor
    · rintro ⟨T, hTK, hTtr, hxT, f, hfK, hfInj⟩
      have hsub : ZFSet.trcl {x} ⊆ T :=
        ZFSet.trcl_subset_of_isTransitive hTtr (fun w hw ↦ ZFSet.mem_singleton.mp hw ▸ hxT)
      have hTle : M.modelCard T ≤ M.modelCard lam.toZFSet :=
        (hM.modelCard_le_iff_exists_injection (hKsub T hTK) hlamM).mpr ⟨f, hKsub f hfK, hfInj⟩
      exact ((hM.modelCard_le_of_subset (hzf.trcl_mem (hrud.singleton_mem hxM)) (hKsub T hTK) hsub)
        |>.trans hTle).trans (hM.modelCard_toZFSet_le hlamM)
    · intro hxCard
      let T := ZFSet.trcl {x}
      have hTM : T ∈ M := hzf.trcl_mem (hrud.singleton_mem hxM)
      have hTtr : T.IsTransitive := ZFSet.isTransitive_trcl {x}
      have hTcard : M.modelCard (ZFSet.trcl {T}) ≤
          M.modelCard (powersetM M (powersetM M lam₀.toZFSet)) :=
        hM.modelCard_trcl_singleton_of_isTransitive_le hTM hTtr hωμ₂ hμ₂ (hxCard.trans hlamμ₂)
      have hTK : T ∈ K := hKclosed T hTM hTcard
      have hlamTr : M.modelCard (ZFSet.trcl {lam.toZFSet}) ≤
          M.modelCard (powersetM M (powersetM M lam₀.toZFSet)) :=
        hM.modelCard_trcl_singleton_of_isTransitive_le hlamM
          (ZFSet.isOrdinal_toZFSet lam).isTransitive hωμ₂ hμ₂
          ((hM.modelCard_toZFSet_le hlamM).trans hlamμ₂)
      have hle : M.modelCard T ≤ M.modelCard lam.toZFSet := by
        rw [hM.modelCard_toZFSet_of_isInnerModelCardinal hlamCard]; exact hxCard
      obtain ⟨f, hfM, hfInj⟩ := (hM.modelCard_le_iff_exists_injection hTM hlamM).mp hle
      have hfK : f ∈ K := hKclosed f hfM
        (hM.modelCard_trcl_subset_prod_le hTM hlamM hfM hfInj.1.1 hωμ₂ hμ₂ hTcard hlamTr)
      exact ⟨T, hTK, hTtr, ZFSet.subset_trcl {x} (ZFSet.mem_singleton.mpr rfl), f, hfK, hfInj⟩
  rw [htrclIff]
  refine and_congr_right fun hxCard ↦ not_congr ?_
  exact isLaverWitness_setClass_iff hM hκ hκlam₀ hlam₀Card hKtr hKsub hKclosed hℓM hℓCard
    hκlam hlam₀ hlamCard hxM hxCard

end LaverAbsoluteness

/-! ### 3. Construction of the Laver Function and Proof of Laver's Theorem -/

section LaverTheorem

private theorem laverStep_existsUnique {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ : Ordinal.{u}} {V e : ZFSet.{u}} (hVM : V ∈ M)
    (heBij : ZFSet.IsZFBijection κ.toZFSet V e)
    (a g : ZFSet.{u}) :
    ∃! y : M, LaverStep V κ.toZFSet e a g y.val := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hord_trich : ∀ {u v : ZFSet.{u}}, u ∈ κ.toZFSet → v ∈ κ.toZFSet →
      u ∈ v ∨ u = v ∨ v ∈ u := fun hu hv ↦ by
    obtain ⟨α, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
    obtain ⟨β, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hv
    rcases lt_trichotomy α β with h | rfl | h
    · exact .inl (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
    · exact .inr (.inl rfl)
    · exact .inr (.inr (Ordinal.toZFSet_mem_toZFSet_iff.mpr h))
  by_cases hex : ∃ lam ∈ κ.toZFSet, ∃ x ∈ V, IsLaverCounterexIn V a lam g x
  · let S₁ : Set ZFSet.{u} := {lam | lam ∈ κ.toZFSet ∧ ∃ x ∈ V, IsLaverCounterexIn V a lam g x}
    have hS₁ : S₁.Nonempty := by
      obtain ⟨lam, hlam, x, hx, h⟩ := hex; exact ⟨lam, hlam, x, hx, h⟩
    let lam₀ := wellFounded_mem.min S₁ hS₁
    have hlam₀Mem : lam₀ ∈ S₁ := wellFounded_mem.min_mem S₁ hS₁
    have hlam₀Min : ∀ lam' ∈ lam₀, ∀ x' ∈ V, ¬ IsLaverCounterexIn V a lam' g x' :=
      fun lam' hlt x' hx' hce ↦
        wellFounded_mem.not_lt_min S₁
          ⟨(ZFSet.isOrdinal_toZFSet κ).isTransitive lam₀ hlam₀Mem.1 hlt, x', hx', hce⟩ hlt
    let S₂ : Set ZFSet.{u} :=
      {β | β ∈ κ.toZFSet ∧ ∃ x ∈ V, ZFSet.pair β x ∈ e ∧ IsLaverCounterexIn V a lam₀ g x}
    have hS₂ : S₂.Nonempty := by
      obtain ⟨x, hxV, hce⟩ := hlam₀Mem.2
      obtain ⟨β, hβκ, hβx⟩ := heBij.2.2 x hxV
      exact ⟨β, hβκ, x, hxV, hβx, hce⟩
    let β₀ := wellFounded_mem.min S₂ hS₂
    have hβ₀Mem : β₀ ∈ S₂ := wellFounded_mem.min_mem S₂ hS₂
    obtain ⟨y₀, hy₀V, hβ₀y₀, hce₀⟩ := hβ₀Mem.2
    have hβ₀Min : ∀ β' ∈ β₀, ∀ x' ∈ V, ZFSet.pair β' x' ∈ e →
        ¬ IsLaverCounterexIn V a lam₀ g x' := fun β' hlt x' hx' hp hce ↦
      wellFounded_mem.not_lt_min S₂
        ⟨(ZFSet.isOrdinal_toZFSet κ).isTransitive β₀ hβ₀Mem.1 hlt, x', hx', hp, hce⟩ hlt
    refine ⟨⟨y₀, htr.mem_of_mem hVM hy₀V⟩,
      .inl ⟨lam₀, hlam₀Mem.1, β₀, hβ₀Mem.1, hβ₀y₀, hce₀, hlam₀Min, hβ₀Min⟩, fun y hy ↦ ?_⟩
    rcases hy with ⟨lam₁, hlam₁, β₁, hβ₁, hp₁, hce₁, hmin₁, hmin₂⟩ | ⟨hno, _⟩
    · have hyV : y.val ∈ V := (ZFSet.pair_mem_prod.mp (heBij.1.1 hp₁)).2
      have hlamEq : lam₁ = lam₀ := by
        rcases hord_trich hlam₁ hlam₀Mem.1 with hlt | hEq | hgt
        · exact (hlam₀Min lam₁ hlt y.val hyV hce₁).elim
        · exact hEq
        · exact (hmin₁ lam₀ hgt y₀ hy₀V hce₀).elim
      subst hlamEq
      have hβEq : β₁ = β₀ := by
        rcases hord_trich hβ₁ hβ₀Mem.1 with hlt | hEq | hgt
        · exact (hβ₀Min β₁ hlt y.val hyV hp₁ hce₁).elim
        · exact hEq
        · exact (hmin₂ β₀ hgt y₀ hy₀V hβ₀y₀ hce₀).elim
      subst hβEq
      exact Subtype.ext (heBij.1.isZFPartialFunc.2 β₀ y.val y₀ hp₁ hβ₀y₀)
    · exact (hno hex).elim
  · refine ⟨⟨∅, hrud.1⟩, .inr ⟨hex, rfl⟩, fun y hy ↦ ?_⟩
    rcases hy with ⟨lam₁, hlam₁, β₁, _, hp₁, hce₁, _, _⟩ | ⟨_, hy0⟩
    · exact (hex ⟨lam₁, hlam₁, y.val, (ZFSet.pair_mem_prod.mp (heBij.1.1 hp₁)).2, hce₁⟩).elim
    · exact Subtype.ext hy0

/-- **Laver's Theorem inside a transitive ZFC model `M`** (Laver 1978):
For any $M$-supercompact cardinal `κ`, there exists a Laver function
`ℓ : κ.toZFSet → rankSlice M κ` in `M` such that for every $M$-cardinal `lam ≥ κ` and every
`x ∈ M` with `M.modelCard (ZFSet.trcl {x}) ≤ lam`, there is a supercompact measure `(Psub, U)` on
`P_κ(lam)^M` whose internal ultrapower embeddings `j : V → N` satisfy
`ZFSet.pair κ.toZFSet x ∈ j(ℓ)` for every transitive `V ∈ M` containing `ℓ, κ.toZFSet, x, ∅`. -/
theorem IsZFCModel.exists_laver_function {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hκ : M.IsModelSupercompact κ) :
    ∃ ℓ ∈ M, ZFSet.IsFunc κ.toZFSet (rankSlice M κ) ℓ ∧
      ∀ lam : Ordinal.{u}, κ ≤ lam → M.IsInnerModelCardinal lam →
        ∀ x ∈ M, M.modelCard (ZFSet.trcl {x}) ≤ lam →
          ∃ Psub U : ZFSet.{u}, M.IsSupercompactMeasure κ lam Psub U ∧
            ∀ V ∈ M, V.IsTransitive → ℓ ∈ V → κ.toZFSet ∈ V → x ∈ V → (∅ : ZFSet.{u}) ∈ V →
              ∀ uc : UltCollapse M Psub U V, ZFSet.pair κ.toZFSet x ∈ uc.jApp ℓ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  let Vκ := rankSlice M κ
  have hVκM : Vκ ∈ M := hzf.pfa_rSlice_mem hκ.2.1.1
  have hVκtr : Vκ.IsTransitive := rankSlice_isTransitive htr κ
  have hempVκ : (∅ : ZFSet.{u}) ∈ Vκ := empty_mem_rankSlice hzf (Ordinal.omega0_pos.trans hκ.1)
  obtain ⟨_, e, heM, heBij'⟩ := hM.modelCard_spec hVκM
  have heBij : ZFSet.IsZFBijection κ.toZFSet Vκ e := by
    rw [hM.modelCard_rankSlice_kappa_eq hκ] at heBij'
    exact heBij'
  -- Construct `ℓ : κ.toZFSet → Vκ` by transfinite recursion on `(κ.toZFSet, ∈)`.
  let E := ZFSet.epsRel κ.toZFSet
  have hEM : E ∈ M := hzf.epsRel_mem hκ.2.1.1
  have hwf : WellFounded (fun u v : κ.toZFSet ↦ ZFSet.pair u.val v.val ∈ E) :=
    ZFSet.wellFounded_epsRel κ.toZFSet
  let G : M → M → M → Prop := fun a h y ↦ LaverStep Vκ κ.toZFSet e a.val h.val y.val
  have hdefG : ModelDef M 3 (fun xs ↦ G (xs 0) (xs 1) (xs 2)) :=
    (((uDef_laverStep.toModelDef htr).fix ⟨Vκ, hVκM⟩).fix ⟨κ.toZFSet, hκ.2.1.1⟩).fix ⟨e, heM⟩
  have htot : ∀ a : M, a.val ∈ κ.toZFSet → ∀ h : M, ZFSet.IsZFPartialFunc h.val →
      ZFSet.pfaDm h.val = ZFSet.predRel κ.toZFSet E a.val → ∃! y : M, G a h y := fun a _ h _ _ ↦
    laverStep_existsUnique hzf hVκM heBij a.val h.val
  obtain ⟨ℓ, hℓM, hℓpf, hℓdom, hℓG⟩ :=
    hzf.exists_wfRec hκ.2.1.1 hEM (isModelWellFounded_of_wellFounded M hwf) hdefG htot
  have hpredEq : ∀ a ∈ κ.toZFSet, ZFSet.predRel κ.toZFSet E a = a := fun a ha ↦
    ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_predRel_iff, ZFSet.pair_mem_epsRel_iff]
      exact ⟨fun ⟨_, _, _, hza⟩ ↦ hza, fun hza ↦
        ⟨(ZFSet.isOrdinal_toZFSet κ).isTransitive a ha hza,
          (ZFSet.isOrdinal_toZFSet κ).isTransitive a ha hza, ha, hza⟩⟩
  have hℓStep : ∀ a ∈ κ.toZFSet,
      LaverStep Vκ κ.toZFSet e a (ZFSet.zfRestrict ℓ a) (ZFSet.zfApp ℓ a) := fun a ha ↦ by
    have h1 := hℓG ⟨a, htr.mem_of_mem hκ.2.1.1 ha⟩ ha
    change LaverStep Vκ κ.toZFSet e a (ZFSet.zfRestrict ℓ (ZFSet.predRel κ.toZFSet E a))
      (ZFSet.zfApp ℓ a) at h1
    rw [hpredEq a ha] at h1
    exact h1
  have hℓFunc : ZFSet.IsFunc κ.toZFSet Vκ ℓ :=
    ZFSet.isFunc_iff_partialFunc.mpr ⟨hℓpf, hℓdom, fun y hy ↦ by
      obtain ⟨a, hay⟩ := ZFSet.pfa_mem_ran_i.mp hy
      have haκ : a ∈ κ.toZFSet := hℓdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨y, hay⟩
      have hyEq : y = ZFSet.zfApp ℓ a := (ZFSet.zfApp_eq_of_pair_mem hℓpf hay).symm
      rw [hyEq]
      rcases hℓStep a haκ with ⟨_, _, _, _, hp, _, _, _⟩ | ⟨_, hy0⟩
      · exact (ZFSet.pair_mem_prod.mp (heBij.1.1 hp)).2
      · exact hy0 ▸ hempVκ⟩
  obtain ⟨_, hℓRk, hℓCard⟩ := hM.modelCard_trcl_func_kappa_le hκ hℓM hℓFunc
  obtain ⟨_, heRk, _⟩ := hM.modelCard_trcl_func_kappa_le hκ heM heBij.1
  refine ⟨ℓ, hℓM, hℓFunc, fun lam₀ hκlam₀ hlam₀Card x₀ hx₀M hx₀Card ↦ ?_⟩
  -- It suffices to find `(Psub, U)` working on `V₀ = trcl {ℓ, κ.toZFSet, x₀, ∅}`.
  suffices hbase : ∃ Psub U : ZFSet.{u}, M.IsSupercompactMeasure κ lam₀ Psub U ∧
      ∃ uc₀ : UltCollapse M Psub U (ZFSet.trcl {ℓ, κ.toZFSet, x₀, ∅}),
        ZFSet.pair κ.toZFSet x₀ ∈ uc₀.jApp ℓ by
    obtain ⟨Psub, U, hU, uc₀, hjMem⟩ := hbase
    refine ⟨Psub, U, hU, fun V hVM hVtr hℓV hκV hxV hempV uc ↦ ?_⟩
    have hV₀M : ZFSet.trcl {ℓ, κ.toZFSet, x₀, ∅} ∈ M := hzf.trcl_mem (hrud.insert_mem hℓM
      (hrud.insert_mem hκ.2.1.1 (hrud.insert_mem hx₀M (hrud.singleton_mem hrud.1))))
    have hV₀sub : ZFSet.trcl {ℓ, κ.toZFSet, x₀, ∅} ⊆ V :=
      ZFSet.trcl_subset_of_isTransitive hVtr fun w hw ↦ by
        simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have hℓV₀ : ℓ ∈ ZFSet.trcl {ℓ, κ.toZFSet, x₀, ∅} := ZFSet.subset_trcl _ (by simp)
    rw [UltCollapse.jApp_eq_of_subset hzf hU hV₀M hVM (ZFSet.isTransitive_trcl _) hV₀sub
      (ZFSet.subset_trcl _ (by simp)) uc₀ uc hℓV₀] at hjMem
    exact hjMem
  -- Proof by contradiction using a supercompact measure on `P_κ(μ)^M` with `μ = (2^{2^{lam₀}})^+`.
  by_contra hno
  obtain ⟨_, hP₂M, hωμ₂, hμ₂, hlam₀P₁, hP₁μ₂⟩ := powerset2_card_bounds hM hκ hκlam₀ hlam₀Card
  let P₂ := powersetM M (powersetM M lam₀.toZFSet)
  let μ₂ := M.modelCard P₂
  have hlam₀μ₂ : lam₀ ≤ μ₂ := hlam₀P₁.trans hP₁μ₂
  have hκμ₂ : κ ≤ μ₂ := hκlam₀.trans hlam₀μ₂
  let μ := M.innerModelOrdSucc μ₂
  have hsp := hzf.pfa_ordSucc_spec hμ₂.1
  have hκμ : κ < μ := hκμ₂.trans_lt hsp.1
  have hlam₀μ : lam₀ < μ := hlam₀μ₂.trans_lt hsp.1
  let θ := μ + 4
  have hθM : θ.toZFSet ∈ M := by
    have h1 := hzf.succ_ord_mem hsp.2.1.1
    have h2 := hzf.succ_ord_mem h1
    have h3 := hzf.succ_ord_mem h2
    have h4 := hzf.succ_ord_mem h3
    have hEq : μ + 1 + 1 + 1 + 1 = θ := by
      change μ + 1 + 1 + 1 + 1 = μ + 4
      rw [add_assoc, add_assoc, add_assoc]
      congr 1; norm_num
    exact hEq ▸ h4
  have hμlt4 : μ < θ := by
    change μ < μ + 4
    conv_lhs => rw [← add_zero μ]
    exact (add_lt_add_iff_left μ).mpr (by norm_num)
  have hθpos : 0 < θ := ((Ordinal.omega0_pos.trans hκ.1).trans hκμ).trans hμlt4
  have hVθM : rankSlice M θ ∈ M := hzf.pfa_rSlice_mem hθM
  have hVθtr : (rankSlice M θ).IsTransitive := rankSlice_isTransitive htr θ
  have hempθ : (∅ : ZFSet.{u}) ∈ rankSlice M θ := empty_mem_rankSlice hzf hθpos
  have hκ1θ : κ + 1 ≤ θ := (Order.succ_le_of_lt hκμ).trans hμlt4.le
  have hκθ : κ.toZFSet ∈ rankSlice M θ := ord_mem_rankSlice hκ.2.1.1 (hκμ.trans hμlt4)
  have hVκθ : Vκ ∈ rankSlice M θ :=
    mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr
      ((Order.lt_succ_of_le (ZFSet.subset_vonNeumann.mp fun w hw ↦
        (mem_rankSlice_iff.mp hw).1)).trans_le hκ1θ), hVκM⟩
  have heθ : e ∈ rankSlice M θ := rankSlice_subset_of_le hκ1θ heRk
  have hℓθ : ℓ ∈ rankSlice M θ := rankSlice_subset_of_le hκ1θ hℓRk
  obtain ⟨Psub_μ, U, hU⟩ := hκ.exists_measure hκμ.le hsp.2.1
  obtain ⟨ucU⟩ := exists_ultCollapse hM
    (isModelCountablyCompleteUltrafilterOn_of_isSupercompactMeasure hzf hU)
    hVθM hVθtr hempθ
  let K := ucU.jApp Vκ
  have hKN : K ∈ ucU.N := ucU.jApp_mem_N hVκθ
  have hKM : K ∈ M := htr.mem_of_mem ucU.hNM hKN
  have hKsub : ∀ z ∈ K, z ∈ M := fun z hz ↦ htr.mem_of_mem hKM hz
  have hKtr : K.IsTransitive :=
    (ucU.elementary_uniformDef hM hU hVθM hVθtr hempθ uDef_isTransitive ![⟨Vκ, hVκθ⟩]).mp hVκtr
  have hKclosed : ∀ y ∈ M, M.modelCard (ZFSet.trcl {y}) ≤ μ₂ → y ∈ K := fun y hyM hyCard ↦
    ucU.mem_jApp_rankSlice_kappa_of_trcl_card_le hM hκ hκμ₂ hμ₂ hU hθM le_rfl hyM hyCard
  -- Transfer the Laver recursion property `∀ α ∈ κ, LaverStep Vκ κ e α (ℓ ↾ α) (ℓ α)` to `ucU.N`.
  have hRecDef : UniformDef IsTransitiveClass.{u} 4 fun C xs ↦
      ∀ α ∈ (xs 1).val, ∀ g ∈ C, ∀ y ∈ C,
        g = ZFSet.zfRestrict (xs 3).val α → ZFSet.pair α y ∈ (xs 3).val →
          LaverStep (xs 0).val (xs 1).val (xs 2).val α g y :=
    UniformDef.congr (fun _ htrC xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h α hα g y hg hp ↦ h α.val hα g.val g.property y.val y.property hg hp,
        fun h α hα g hgC y hyC hg hp ↦
          h ⟨α, htrC.mem_of_mem (xs 1).property hα⟩ hα ⟨g, hgC⟩ ⟨y, hyC⟩ hg hp⟩) <|
      UniformDef.all <| (UniformDef.of_mem 0 2).imp <|
      UniformDef.all <| UniformDef.all <|
        (uDef_isRestrict.relabel ![6, 2, 1]).imp <|
        (uDef_pairMem.relabel ![2, 0, 6]).imp
          (uDef_laverStep.relabel ![3, 4, 5, 2, 1, 0])
  have hRecV : ∀ α ∈ κ.toZFSet, ∀ g ∈ setClass (rankSlice M θ), ∀ y ∈ setClass (rankSlice M θ),
      g = ZFSet.zfRestrict ℓ α → ZFSet.pair α y ∈ ℓ → LaverStep Vκ κ.toZFSet e α g y :=
    fun α hα g _ y _ hg hp ↦ by
      have hyEq : y = ZFSet.zfApp ℓ α := (ZFSet.zfApp_eq_of_pair_mem hℓpf hp).symm
      rw [hg, hyEq]; exact hℓStep α hα
  have hRecN := (ucU.elementary_uniformDef hM hU hVθM hVθtr hempθ hRecDef
    ![⟨Vκ, hVκθ⟩, ⟨κ.toZFSet, hκθ⟩, ⟨e, heθ⟩, ⟨ℓ, hℓθ⟩]).mp hRecV
  -- Instantiate `hRecN` at `α = κ.toZFSet`, `g = ℓ`, `y = x₁ := zfApp (ucU.jApp ℓ) κ.toZFSet`.
  have hκMemU : κ.toZFSet ∈ ucU.jApp κ.toZFSet :=
    ucU.kappa_mem_jApp_kappa hM hU hVθM hVθtr hκθ
  have hjℓFuncU := ucU.jApp_isFunc hM hU hVθM hVθtr hempθ hκθ hVκθ hℓθ hℓFunc
  let x₁ := ZFSet.zfApp (ucU.jApp ℓ) κ.toZFSet
  have hx₁K : x₁ ∈ K := zfApp_mem_of_isFunc hjℓFuncU hκMemU
  have hx₁N : x₁ ∈ ucU.N := ucU.hNtr K hKN hx₁K
  have hℓN : ℓ ∈ ucU.N := ucU.mem_N_of_trcl_card_le hM hU hθM hθpos hℓθ (hℓCard.trans hκμ.le)
  have hrestEq : ℓ = ZFSet.zfRestrict (ucU.jApp ℓ) κ.toZFSet :=
    (ucU.jApp_restrict_kappa_eq hM hκ hU hVθM hVθtr hempθ hκθ hVκθ hℓθ hℓFunc).symm
  have hStepN : LaverStep K (ucU.jApp κ.toZFSet) (ucU.jApp e) κ.toZFSet ℓ x₁ :=
    hRecN κ.toZFSet hκMemU ℓ hℓN x₁ hx₁N hrestEq (pair_zfApp_mem_of_isFunc hjℓFuncU hκMemU)
  -- Show `(lam₀, x₀)` is an internal counterexample in `K`, forcing Branch 1 of `hStepN`.
  have hκK : κ.toZFSet ∈ K := hKclosed κ.toZFSet hκ.2.1.1
    (hM.modelCard_trcl_singleton_of_isTransitive_le hκ.2.1.1
      (ZFSet.isOrdinal_toZFSet κ).isTransitive hωμ₂ hμ₂
      ((hM.modelCard_toZFSet_le hκ.2.1.1).trans hκμ₂))
  have hlam₀K : lam₀.toZFSet ∈ K := hKclosed lam₀.toZFSet hlam₀Card.1
    (hM.modelCard_trcl_singleton_of_isTransitive_le hlam₀Card.1
      (ZFSet.isOrdinal_toZFSet lam₀).isTransitive hωμ₂ hμ₂
      ((hM.modelCard_toZFSet_le hlam₀Card.1).trans hlam₀μ₂))
  have hℓK : ℓ ∈ K := hKclosed ℓ hℓM (hℓCard.trans hκμ₂)
  have hx₀K : x₀ ∈ K := hKclosed x₀ hx₀M (hx₀Card.trans hlam₀μ₂)
  have hce₀In : IsLaverCounterexIn K κ.toZFSet lam₀.toZFSet ℓ x₀ :=
    ⟨hKtr, hκK, hlam₀K, hℓK, hx₀K,
      (isLaverCounterex_setClass_iff hM hκ hκlam₀ hlam₀Card hKtr hKsub hKclosed hℓM hℓCard
        hκlam₀ le_rfl hlam₀Card.1 hx₀K).mpr ⟨hlam₀Card, hx₀Card, hno⟩⟩
  have hμMemU : μ.toZFSet ∈ ucU.jApp κ.toZFSet := ucU.lam_mem_jApp_kappa hM hU hθM le_rfl
  have hjκOrdU : (ucU.jApp κ.toZFSet).IsOrdinal :=
    ucU.jApp_isOrdinal hM hU hVθM hVθtr hempθ hκθ (ZFSet.isOrdinal_toZFSet κ)
  have hlam₀MemU : lam₀.toZFSet ∈ ucU.jApp κ.toZFSet :=
    hjκOrdU.isTransitive _ hμMemU (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlam₀μ)
  rcases hStepN with ⟨lam₁Set, hlam₁U, _, _, _, hce₁In, hmin₁, _⟩ | ⟨hnone, _⟩
  · -- Extract minimal cardinal `lam₁ ≤ lam₀`; refute `hce₁In` via `projectMeasure` & `factorMap`.
    have hlam₁Ord : lam₁Set.IsOrdinal := hjκOrdU.mem hlam₁U
    let lam₁ := lam₁Set.rank
    have hlam₁Eq : lam₁.toZFSet = lam₁Set := hlam₁Ord.toZFSet_rank_eq
    rw [← hlam₁Eq] at hce₁In hmin₁
    have hlam₁_le_lam₀ : lam₁ ≤ lam₀ := by
      by_contra! hlt
      exact hmin₁ lam₀.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) x₀ hx₀K hce₀In
    have hκ_le_lam₁ : κ ≤ lam₁ := by
      rcases hce₁In.2.2.2.2.2.2.2.1 with hEq | hMem
      · exact (Ordinal.toZFSet_injective hEq).le
      · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp hMem).le
    have hlam₁M : lam₁.toZFSet ∈ M := hKsub lam₁.toZFSet hce₁In.2.2.1
    obtain ⟨hlam₁Card, hx₁Card, hno₁⟩ :=
      (isLaverCounterex_setClass_iff hM hκ hκlam₀ hlam₀Card hKtr hKsub hKclosed hℓM hℓCard
        hκ_le_lam₁ hlam₁_le_lam₀ hlam₁M hx₁K).mp hce₁In.2.2.2.2.2
    have hlam₁μ : lam₁ ≤ μ := (hlam₁_le_lam₀.trans hlam₀μ₂).trans hsp.1.le
    obtain ⟨Psub₁, _, hPsub₁Ex⟩ := hκ.exists_measure hκ_le_lam₁ hlam₁Card
    let W₁ := projectMeasure M lam₁ Psub_μ U Psub₁
    have hW₁ : M.IsSupercompactMeasure κ lam₁ Psub₁ W₁ :=
      hU.project hzf hκ_le_lam₁ hlam₁μ hlam₁Card hPsub₁Ex.Psub_mem hPsub₁Ex.mem_Psub_iff
    obtain ⟨ucW₁⟩ := exists_ultCollapse hM
      (isModelCountablyCompleteUltrafilterOn_of_isSupercompactMeasure hzf hW₁)
      hVθM hVθtr hempθ
    have hx₁M : x₁ ∈ M := hKsub x₁ hx₁K
    have hx₁rk : x₁.rank < μ :=
      hM.rank_lt_innerModelOrdSucc_of_modelCard_trcl_le hμ₂ hx₁M
        (hx₁Card.trans (hlam₁_le_lam₀.trans hlam₀μ₂))
    have hx₁θ : x₁ ∈ rankSlice M θ :=
      mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr (hx₁rk.trans hμlt4), hx₁M⟩
    have hx₁NW₁ : x₁ ∈ ucW₁.N := ucW₁.mem_N_of_trcl_card_le hM hW₁ hθM hθpos hx₁θ hx₁Card
    have hjℓFuncW₁ := ucW₁.jApp_isFunc hM hW₁ hVθM hVθtr hempθ hκθ hVκθ hℓθ hℓFunc
    have hκMemW₁ : κ.toZFSet ∈ ucW₁.jApp κ.toZFSet :=
      ucW₁.kappa_mem_jApp_kappa hM hW₁ hVθM hVθtr hκθ
    have hyW₁N : ZFSet.zfApp (ucW₁.jApp ℓ) κ.toZFSet ∈ ucW₁.N :=
      ucW₁.hNtr _ (ucW₁.jApp_mem_N hVκθ) (zfApp_mem_of_isFunc hjℓFuncW₁ hκMemW₁)
    have hfacEq : ucW₁.factorMap ucU (ZFSet.zfApp (ucW₁.jApp ℓ) κ.toZFSet) =
        ucW₁.factorMap ucU x₁ := by
      rw [ucW₁.factorMap_zfApp_jApp_kappa hM hU hW₁ hVθM hVθtr hempθ ucU hκθ hVκθ hℓθ hℓFunc,
        ucW₁.factorMap_eq_self_of_trcl_card_le hM hU hW₁ hθM hθpos ucU x₁ hx₁θ hx₁Card]
    have hvalW₁ : ZFSet.zfApp (ucW₁.jApp ℓ) κ.toZFSet = x₁ :=
      (ucW₁.factorMap_eq_iff hM hU hW₁ hVθM hempθ ucU hyW₁N hx₁NW₁).mp hfacEq
    have hpairW₁ : ZFSet.pair κ.toZFSet x₁ ∈ ucW₁.jApp ℓ :=
      hvalW₁ ▸ pair_zfApp_mem_of_isFunc hjℓFuncW₁ hκMemW₁
    let V₁ := ZFSet.trcl {ℓ, κ.toZFSet, x₁, ∅}
    have hV₁M : V₁ ∈ M := hzf.trcl_mem (hrud.insert_mem hℓM
      (hrud.insert_mem hκ.2.1.1 (hrud.insert_mem hx₁M (hrud.singleton_mem hrud.1))))
    have hV₁sub : V₁ ⊆ rankSlice M θ :=
      ZFSet.trcl_subset_of_isTransitive hVθtr fun w hw ↦ by
        simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact hℓθ
        · exact hκθ
        · exact hx₁θ
        · exact hempθ
    obtain ⟨uc₁⟩ := exists_ultCollapse hM
      (isModelCountablyCompleteUltrafilterOn_of_isSupercompactMeasure hzf hW₁)
      hV₁M (ZFSet.isTransitive_trcl _) (ZFSet.subset_trcl _ (by simp))
    have hℓV₁ : ℓ ∈ V₁ := ZFSet.subset_trcl _ (by simp)
    rw [← UltCollapse.jApp_eq_of_subset hzf hW₁ hV₁M hVθM (ZFSet.isTransitive_trcl _) hV₁sub
      (ZFSet.subset_trcl _ (by simp)) uc₁ ucW₁ hℓV₁] at hpairW₁
    exact hno₁ ⟨Psub₁, W₁, hW₁, uc₁, hpairW₁⟩
  · exact hnone ⟨lam₀.toZFSet, hlam₀MemU, x₀, hx₀K, hce₀In⟩

end LaverTheorem

end ZFClass
