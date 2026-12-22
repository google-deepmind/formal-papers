module

public import PaperLib.ModelTheory.MultiSorted.Closure
public import PaperLib.ModelTheory.MultiSorted.Diagram

import PaperLib.ModelTheory.MultiSorted.Compactness
import Mathlib.Logic.Small.List

/-!
# Multi-Sorted Downward Löwenheim-Skolem and Elementary Amalgamation

This module establishes partial elementary maps (`IsPartialElementary`), the multi-sorted Downward
Löwenheim-Skolem theorem (allowing empty sort carriers unconditionally), universe-polymorphic
semantic consequence for `ModelsBoundedFormula`, and the multi-sorted elementary amalgamation
theorem over sort-indexed subsets and substructures.

## Main declarations

- `FirstOrder.MSLanguage.IsPartialElementary`: partial elementary maps from a sort-indexed subset
  `A` of `M` into `N`, together with injectivity and nontrivial positive and negative witnesses.
- `FirstOrder.MSLanguage.exists_elementarySubstructure_le_small`,
  `FirstOrder.MSLanguage.exists_small_elementaryEmbedding`,
  `FirstOrder.MSLanguage.MSTheory.ModelsBoundedFormula.realize`,
  `FirstOrder.MSLanguage.MSTheory.isSatisfiable_of_models`: multi-sorted Downward
  Löwenheim-Skolem theorem and universe-polymorphic semantic consequence.
- `FirstOrder.MSLanguage.amalgBaseTheory`,
  `FirstOrder.MSLanguage.exists_amalg_step_formula`,
  `FirstOrder.MSLanguage.exists_elementary_amalgamation`,
  `FirstOrder.MSLanguage.Substructure.exists_elementary_amalgamation`: elementary amalgamation of
  multi-sorted structures over partial elementary maps and substructures.
-/

@[expose] public section

section ElementaryAmalgamation
/- Explicit universe variables parameterize symbol, sort, and structure carrier universes. -/
universe u v w w₁ w₂ w₃ z₁ z₃

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

/-- A family of maps `f : ∀ s, ↥(A s) → N s` defined on a sort-indexed subset `A : ∀ s, Set (M s)`
of an `L`-structure `M` into an `L`-structure `N` is *partial elementary* (`IsPartialElementary`)
when it preserves and reflects all `L`-formulas with parameters in `A`. -/
def IsPartialElementary (L : MSLanguage.{u, v, w} S) {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] {A : ∀ s, Set (M s)} (f : ∀ s, ↥(A s) → N s) : Prop :=
  ∀ {Δ : List S} (φ : L.MSFormula (BVar Δ)) (v : ∀ s, BVar Δ s → ↥(A s)),
    φ.Realize (M := M) (fun s u ↦ (v s u).val) ↔ φ.Realize (M := N) (fun s u ↦ f s (v s u))

/-- Definitional unfolding of `IsPartialElementary`. -/
lemma isPartialElementary_def {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] {A : ∀ s, Set (M s)} (f : ∀ s, ↥(A s) → N s) :
    IsPartialElementary L f ↔
      ∀ {Δ : List S} (φ : L.MSFormula (BVar Δ)) (v : ∀ s, BVar Δ s → ↥(A s)),
        φ.Realize (M := M) (fun s u ↦ (v s u).val) ↔ φ.Realize (M := N) (fun s u ↦ f s (v s u)) :=
  Iff.rfl

/-- Characterization of `IsPartialElementary` via preservation and reflection of formulas over
finite sort contexts. -/
@[grind =] lemma isPartialElementary_iff {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] {A : ∀ s, Set (M s)} {f : ∀ s, ↥(A s) → N s} :
    IsPartialElementary L f ↔
      ∀ {Δ : List S} (φ : L.MSFormula (BVar Δ)) (v : ∀ s, BVar Δ s → ↥(A s)),
        φ.Realize (M := M) (fun s u ↦ (v s u).val) ↔ φ.Realize (M := N) (fun s u ↦ f s (v s u)) :=
  Iff.rfl

/-- Every partial elementary map preserves and reflects all `L`-bounded formulas over arbitrary
parameter families in `A`. -/
theorem IsPartialElementary.map_boundedFormula {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] {A : ∀ s, Set (M s)} {f : ∀ s, ↥(A s) → N s}
    (hf : IsPartialElementary L f) {α : S → Type z₁} {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) (v : ∀ s, α s → ↥(A s)) (xs : ∀ ⦃r⦄, BVar Γ r → ↥(A r)) :
    φ.Realize (M := M) (fun s a ↦ (v s a).val) (fun ⦃_⦄ u ↦ (xs u).val) ↔
      φ.Realize (M := N) (fun s a ↦ f s (v s a)) (fun ⦃s⦄ u ↦ f s (xs u)) := by
  let ψ : L.MSFormula (fun s ↦ α s ⊕ BVar Γ s) := φ.mapVars (fun ⦃_⦄ x ↦ Sum.inl x)
  have h1 : ψ.Realize (M := M) (fun s ↦ Sum.elim (fun a ↦ (v s a).val) (fun u ↦ (xs u).val)) ↔
      φ.Realize (M := M) (fun s a ↦ (v s a).val) (fun ⦃s⦄ u ↦ (xs u).val) := by
    simp [ψ, MSFormula.realize_iff]
  have h2 : ψ.Realize (M := N) (fun s ↦ Sum.elim (fun a ↦ f s (v s a)) (fun u ↦ f s (xs u))) ↔
      φ.Realize (M := N) (fun s a ↦ f s (v s a)) (fun ⦃s⦄ u ↦ f s (xs u)) := by
    simp [ψ, MSFormula.realize_iff]
  rw [← h1, ← h2]
  obtain ⟨Δ, g, ψ₀, hψ₀⟩ := MSBoundedFormula.exists_bvar_relabelFree ψ
  rw [MSFormula.realize_iff, MSFormula.realize_iff, hψ₀,
    MSBoundedFormula.realize_relabelFree, MSBoundedFormula.realize_relabelFree]
  have hM : (fun s u ↦ Sum.elim (fun a ↦ (v s a).val) (fun w ↦ (xs w).val) (g u)) =
      fun s u ↦ (Sum.elim (v s) (@xs s) (g u)).val := by
    funext s u; cases g u <;> rfl
  have hN : (fun s u ↦ Sum.elim (fun a ↦ f s (v s a)) (fun w ↦ f s (xs w)) (g u)) =
      fun s u ↦ f s (Sum.elim (v s) (@xs s) (g u)) := by
    funext s u; cases g u <;> rfl
  rw [hM, hN]
  exact hf ψ₀ (fun s u ↦ Sum.elim (v s) (@xs s) (g u))

/-- Every partial elementary map is injective in every sort. -/
theorem IsPartialElementary.injective {M : S → Type w₁} {N : S → Type w₂}
    [L.MSStructure M] [L.MSStructure N] {A : ∀ s, Set (M s)} {f : ∀ s, ↥(A s) → N s}
    (hf : IsPartialElementary L f) (s : S) : Function.Injective (f s) := by
  intro x y hxy
  apply Subtype.ext
  let φ : L.MSFormula (BVar [s, s]) :=
    .equal (.var (Sum.inl .zero)) (.var (Sum.inl (.succ .zero)))
  let v : ∀ r, BVar [s, s] r → ↥(A r) := fun _ u ↦
    match u with
    | .zero => x
    | .succ .zero => y
  have h := (hf φ v).mpr
  simp only [φ, v, MSFormula.realize_iff, MSBoundedFormula.realize_equal, MSTerm.realize_var,
    Sum.elim_inl] at h
  exact h hxy

/-- Restricting an elementary embedding `f' : M ↪ₑ[L] N'` along an elementary extension
`j : N ↪ₑ[L] N'` gives a partial elementary map whenever `j ∘ f = f' ∘ subtype`. -/
theorem isPartialElementary_of_elementary_amalgamation
    {M : S → Type w₁} {N : S → Type w₂} {N' : S → Type w₃}
    [L.MSStructure M] [L.MSStructure N] [L.MSStructure N']
    {A : ∀ s, Set (M s)} {f : ∀ s, ↥(A s) → N s}
    (j : N ↪ₑ[L] N') (f' : M ↪ₑ[L] N')
    (hcomm : ∀ s (x : ↥(A s)), f' s x.val = j s (f s x)) :
    IsPartialElementary L f := by
  intro Δ φ v
  rw [← f'.map_formula φ (fun s u ↦ (v s u).val), ← j.map_formula φ (fun s u ↦ f s (v s u))]
  exact Eq.to_iff (congrArg φ.Realize (funext fun s ↦ funext fun u ↦ hcomm s (v s u)))

private def pairSwapNat (n : ℕ) : ℕ :=
  if n % 2 = 0 then n + 1 else n - 1

private lemma pairSwapNat_involutive (n : ℕ) : pairSwapNat (pairSwapNat n) = n := by
  dsimp only [pairSwapNat]
  split_ifs <;> omega

private lemma pairSwapNat_div_two (n : ℕ) : pairSwapNat n / 2 = n / 2 := by
  dsimp only [pairSwapNat]
  split_ifs <;> omega

@[instance_reducible] private def instBinRelPairBlock (S₀ : Type w) :
    (binaryRelLang.{u, v, w} S₀).MSStructure (fun _ ↦ ULift.{w₁} ℕ) where
  funMap f _ := f.elim
  relMap {m _} _ :=
    { xs | if hm : m = 2 then (xs (hm ▸ 0)).down / 2 = (xs (hm ▸ 1)).down / 2 else False }

attribute [local instance] instBinRelPairBlock in
/-- Positive witness for `IsPartialElementary` on nontrivial multi-sorted carriers: restricting the
non-identity pair-swapping automorphism of `(ULift ℕ, x / 2 = y / 2)` to `{x | x < 2}` yields a
genuine non-identity partial elementary map over a non-empty binary relation. -/
theorem exists_isPartialElementary :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (inst : L.MSStructure M)
      (A : ∀ s, Set (M s)) (f : ∀ s, ↥(A s) → M s)
      (_ : ∃ (s : S) (a : ↥(A s)), f s a ≠ a.val),
      @IsPartialElementary S L M M inst inst A f := by
  let S₀ := ULift.{w} ℕ
  let L₀ := binaryRelLang.{u, v, w} S₀
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  let swapEquiv : M₀ ≃[L₀] M₀ :=
    { toEquiv := fun _ ↦
        { toFun := fun x ↦ ULift.up (pairSwapNat x.down)
          invFun := fun x ↦ ULift.up (pairSwapNat x.down)
          left_inv := fun x ↦ ULift.ext (pairSwapNat_involutive x.down)
          right_inv := fun x ↦ ULift.ext (pairSwapNat_involutive x.down) }
      map_fun' := fun f _ ↦ f.elim
      map_rel' := fun {m _} _ xs ↦ by
        dsimp only [MSStructure.relMap, instBinRelPairBlock]
        split_ifs with hm
        · subst hm
          rw [Set.mem_ofPred, Set.mem_ofPred]
          dsimp only [_root_.Equiv.coe_fn_mk]
          rw [pairSwapNat_div_two, pairSwapNat_div_two]
        · rfl }
  let A₀ : ∀ s, Set (M₀ s) := fun _ ↦ { x | x.down < 2 }
  let f₀ : ∀ s, ↥(A₀ s) → M₀ s := fun s a ↦ swapEquiv s a.val
  have hne : ∃ (s : S₀) (a : ↥(A₀ s)), f₀ s a ≠ a.val :=
    ⟨ULift.up 0, ⟨ULift.up 0, by simp [A₀]⟩, fun h ↦ by cases ULift.up.inj h⟩
  exact ⟨S₀, nontrivial_ulift_nat, L₀, M₀, fun _ ↦ nontrivial_ulift_nat,
    instBinRelPairBlock S₀, A₀, f₀, hne,
    isPartialElementary_of_elementary_amalgamation (ElementaryEmbedding.refl L₀ M₀)
      swapEquiv.toElementaryEmbedding (fun _ _ ↦ rfl)⟩

attribute [local instance] instBinRelPairBlock in
/-- Negative witness for `IsPartialElementary` on nontrivial multi-sorted carriers: a non-injective
constant map on `{x | x < 2}` over `(ULift ℕ, x / 2 = y / 2)` fails partial elementarity. -/
theorem exists_not_isPartialElementary :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (inst : L.MSStructure M)
      (A : ∀ s, Set (M s)) (f : ∀ s, ↥(A s) → M s),
      ¬ @IsPartialElementary S L M M inst inst A f := by
  let S₀ := ULift.{w} ℕ
  let L₀ := binaryRelLang.{u, v, w} S₀
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  let A₀ : ∀ s, Set (M₀ s) := fun _ ↦ { x | x.down < 2 }
  refine ⟨S₀, nontrivial_ulift_nat, L₀, M₀, fun _ ↦ nontrivial_ulift_nat,
    instBinRelPairBlock S₀, A₀, fun _ _ ↦ ULift.up 0, fun hf ↦ ?_⟩
  have hinj := hf.injective (ULift.up 0)
  have heq : (⟨ULift.up 0, by simp [A₀]⟩ : ↥(A₀ (ULift.up 0))) = ⟨ULift.up 1, by simp [A₀]⟩ :=
    hinj rfl
  exact Nat.zero_ne_one (ULift.up.inj (Subtype.ext_iff.mp heq))

private lemma bvarPi_toFun_injective (Δ : List S) (Y : S → Type*) :
    Function.Injective (fun (v : ∀ s, BVar Δ s → Y s) (i : Fin Δ.length) ↦
      v (BVar.finToSigma Δ i).1 (BVar.finToSigma Δ i).2) := by
  intro v₁ v₂ h
  funext s u
  have heq := (BVar.sigmaEquivFin Δ).symm_apply_apply ⟨s, u⟩
  rw [BVar.sigmaEquivFin_apply, BVar.sigmaEquivFin_symm_apply] at heq
  have hi : (fun p : Σ r, BVar Δ r ↦ v₁ p.1 p.2)
      (BVar.finToSigma Δ (BVar.sigmaToFin ⟨s, u⟩)) =
      (fun p : Σ r, BVar Δ r ↦ v₂ p.1 p.2)
      (BVar.finToSigma Δ (BVar.sigmaToFin ⟨s, u⟩)) :=
    congrFun h (BVar.sigmaToFin ⟨s, u⟩)
  rwa [heq] at hi

private def encodeTerm {L' : MSLanguage.{u, v, w} S} {α : S → Type z₁} :
    ∀ {s : S}, L'.MSTerm α s →
      List ((Σ r, α r) ⊕ Σ (n : ℕ) (σ : Fin n → S) (r : S), L'.Functions n σ r)
  | s, .var a => [Sum.inl ⟨s, a⟩]
  | s, .func (n := n) (σ := σ) fn ts =>
    Sum.inr ⟨n, σ, s, fn⟩ :: (List.finRange n).flatMap fun i ↦ encodeTerm (ts i)

private lemma encodeTerm_append_inj {L' : MSLanguage.{u, v, w} S} {α : S → Type z₁} :
    ∀ {s : S} (t₁ t₂ : L'.MSTerm α s)
      (rest₁ rest₂ : List ((Σ r, α r) ⊕ Σ (n : ℕ) (σ : Fin n → S) (r : S), L'.Functions n σ r)),
      encodeTerm t₁ ++ rest₁ = encodeTerm t₂ ++ rest₂ → t₁ = t₂ ∧ rest₁ = rest₂
  | _, .var a₁, .var a₂, _, _, h => by
    simp only [encodeTerm, List.singleton_append, List.cons.injEq, Sum.inl.injEq] at h
    rcases Sigma.mk.inj_iff.mp h.1 with ⟨_, ha⟩
    exact ⟨congrArg MSTerm.var (eq_of_heq ha), h.2⟩
  | _, .var _, .func _ _, _, _, h => by
    simp only [encodeTerm, List.cons_append, List.cons.injEq] at h
    exact nomatch h.1
  | _, .func _ _, .var _, _, _, h => by
    simp only [encodeTerm, List.cons_append, List.cons.injEq] at h
    exact nomatch h.1
  | _, .func (n := n₁) (σ := σ₁) fn₁ ts₁, .func (n := n₂) (σ := σ₂) fn₂ ts₂, rest₁, rest₂, h => by
    simp only [encodeTerm, List.cons_append, List.cons.injEq, Sum.inr.injEq] at h
    rcases Sigma.mk.inj_iff.mp h.1 with ⟨rfl, hσ⟩
    rcases Sigma.mk.inj_iff.mp (eq_of_heq hσ) with ⟨rfl, hfn⟩
    rcases Sigma.mk.inj_iff.mp (eq_of_heq hfn) with ⟨_, hfn_eq⟩
    cases eq_of_heq hfn_eq
    have hlist : ∀ (l : List (Fin n₁)) (r₁ r₂ : List _),
        (l.flatMap fun i ↦ encodeTerm (ts₁ i)) ++ r₁ =
          (l.flatMap fun i ↦ encodeTerm (ts₂ i)) ++ r₂ →
        (∀ i ∈ l, ts₁ i = ts₂ i) ∧ r₁ = r₂ := by
      intro l; induction l with
      | nil => intro r₁ r₂ hr; exact And.intro (fun _ hi ↦ by cases hi) (by simpa using hr)
      | cons i tail ih =>
        intro r₁ r₂ hr
        simp only [List.flatMap_cons, List.append_assoc] at hr
        obtain ⟨hi_eq, htail_eq⟩ := encodeTerm_append_inj (ts₁ i) (ts₂ i) _ _ hr
        obtain ⟨htail_all, hr_eq⟩ := ih _ _ htail_eq
        exact ⟨fun j hj ↦ (List.mem_cons.mp hj).elim (· ▸ hi_eq) (htail_all j), hr_eq⟩
    obtain ⟨hts, hrest⟩ := hlist (List.finRange n₁) rest₁ rest₂ h.2
    exact ⟨congrArg (MSTerm.func fn₁) (funext fun i ↦ hts i (List.mem_finRange i)), hrest⟩

private lemma small_msTerm {L' : MSLanguage.{u, v, w} S} {α : S → Type z₁}
    [∀ s, Small.{max u v w z₃} (α s)] (s : S) :
    Small.{max u v w z₃} (L'.MSTerm α s) := by
  have : Small.{max u v w z₃} S := Small.mk' Equiv.ulift.{max u v z₃}.symm
  have : ∀ (n : ℕ) (σ : Fin n → S) (r : S), Small.{max u v w z₃} (L'.Functions n σ r) :=
    fun _ _ _ ↦ Small.mk' Equiv.ulift.{max v w z₃}.symm
  exact small_of_injective (f := encodeTerm (L' := L') (α := α) (s := s)) fun t₁ t₂ h ↦
    (encodeTerm_append_inj t₁ t₂ [] [] (by simpa using h)).1

private noncomputable def skolemWitnessSet {M : S → Type w₁} [L.MSStructure M]
    (X : ∀ s, Set (M s)) (s₀ : S) : Set (M s₀) :=
  Set.range fun p : { q : Σ (Δ : List S) (_ : L.MSBoundedFormula (BVar Δ) [s₀]),
        (∀ r, BVar Δ r → ↥(X r)) //
      ∃ b : M s₀, q.2.1.Realize (fun r u ↦ (q.2.2 r u).val) (BVar.cons b BVar.elimNil) } ↦
    Classical.choose p.property

private noncomputable def skolemNext {M : S → Type w₁} [L.MSStructure M]
    (X : ∀ s, Set (M s)) : L.Substructure M :=
  Substructure.closure L (fun s ↦ X s ∪ skolemWitnessSet (L := L) X s)

private lemma small_skolemNext {M : S → Type w₁} [L.MSStructure M]
    (X : ∀ s, Set (M s)) [hX : ∀ s, Small.{max u v w z₃} ↥(X s)] (s : S) :
    Small.{max u v w z₃} ↥((skolemNext (L := L) X).carrier s) := by
  have : Small.{max u v w z₃} S := Small.mk' Equiv.ulift.{max u v z₃}.symm
  have : Small.{max u v w z₃} (List S) := inferInstance
  have : ∀ Δ : List S, Small.{max u v w z₃} (∀ r, BVar Δ r → ↥(X r)) := fun Δ ↦
    small_of_injective (bvarPi_toFun_injective Δ (fun r ↦ ↥(X r)))
  have : ∀ (Δ : List S) (s₀ : S), Small.{max u v w z₃} (L.MSBoundedFormula (BVar Δ) [s₀]) :=
    fun _ _ ↦ Small.mk' Equiv.ulift.{z₃}.symm
  have : ∀ r, Small.{max u v w z₃} ↥(skolemWitnessSet (L := L) X r) := fun r ↦ by
    dsimp [skolemWitnessSet]; infer_instance
  have : ∀ r, Small.{max u v w z₃} ↥(X r ∪ skolemWitnessSet (L := L) X r) :=
    fun _ ↦ inferInstance
  have : Small.{max u v w z₃}
      (L.MSTerm (fun r ↦ ↥(X r ∪ skolemWitnessSet (L := L) X r)) s) := small_msTerm s
  rw [skolemNext, Substructure.carrier_closure_eq_range_term]
  infer_instance

/-- **Multi-Sorted Downward Löwenheim-Skolem Theorem**: for any `L`-structure `M : S → Type w₁`
and sort-indexed subset `X : ∀ s, Set (M s)` whose sort carriers are `(max u v w z₃)`-small, there
exists an elementary substructure `E : L.ElementarySubstructure M` with `X ≤ E.carrier` whose sort
carriers are `(max u v w z₃)`-small (allowing empty sort carriers unconditionally). -/
theorem exists_elementarySubstructure_le_small
    (M : S → Type w₁) [L.MSStructure M] (X : ∀ s, Set (M s))
    [hX : ∀ s, Small.{max u v w z₃} ↥(X s)] :
    ∃ E : L.ElementarySubstructure M, X ≤ E.carrier ∧
      ∀ s, Small.{max u v w z₃} (E.Carrier s) := by
  let seq : ℕ → ∀ s, Set (M s) := fun n ↦
    Nat.rec X (fun _ Y ↦ (skolemNext (L := L) Y).carrier) n
  have hmono_step : ∀ n, seq n ≤ seq (n + 1) := fun n s x hx ↦
    Substructure.le_closure (fun r ↦ seq n r ∪ skolemWitnessSet (L := L) (seq n) r) s (Or.inl hx)
  have hmono : Monotone seq := monotone_nat_of_le_succ hmono_step
  have hsmall_seq : ∀ n s, Small.{max u v w z₃} ↥(seq n s) := by
    intro n
    induction n with
    | zero => exact hX
    | succ k ih => exact fun s ↦ @small_skolemNext S L M _ (seq k) ih s
  let A_lim : L.Substructure M :=
    { carrier := fun s ↦ ⋃ n : ℕ, seq n s
      fun_mem := fun {k σ s} fn xs hxs ↦ by
        choose ns hns using fun i ↦ Set.mem_iUnion.mp (hxs i)
        let N := (Finset.univ : Finset (Fin k)).sup ns
        have hxsN : ∀ i, xs i ∈ (skolemNext (L := L) (seq N)).carrier (σ i) := fun i ↦
          hmono_step N (σ i) (hmono (Finset.le_sup (Finset.mem_univ i)) (σ i) (hns i))
        exact Set.mem_iUnion.mpr ⟨N + 1, (skolemNext (L := L) (seq N)).fun_mem fn xs hxsN⟩ }
  let E : L.ElementarySubstructure M := ElementarySubstructure.ofExists A_lim
    fun s₀ {Δ} φ v ⟨b, hb⟩ ↦ by
      have hv_mem : ∀ p : Σ r, BVar Δ r, ∃ n : ℕ, (v p.1 p.2).val ∈ seq n p.1 :=
        fun p ↦ Set.mem_iUnion.mp (v p.1 p.2).property
      choose ns hns using hv_mem
      let N := (Finset.univ : Finset (Fin Δ.length)).sup (fun i ↦ ns (BVar.finToSigma Δ i))
      have hvN : ∀ r (u : BVar Δ r), (v r u).val ∈ seq N r := fun r u ↦ by
        have heq := (BVar.sigmaEquivFin Δ).left_inv ⟨r, u⟩
        have hle : ns ⟨r, u⟩ ≤ N := by
          rw [← heq]
          exact Finset.le_sup (f := fun i ↦ ns (BVar.finToSigma Δ i))
            (Finset.mem_univ (BVar.sigmaToFin ⟨r, u⟩))
        exact hmono hle r (hns ⟨r, u⟩)
      let vN : ∀ r, BVar Δ r → ↥(seq N r) := fun r u ↦ ⟨(v r u).val, hvN r u⟩
      have hexN : ∃ b' : M s₀, φ.Realize (fun r u ↦ (vN r u).val) (BVar.cons b' BVar.elimNil) :=
        ⟨b, hb⟩
      let q_wit := (⟨⟨Δ, φ, vN⟩, hexN⟩ :
        { q : Σ (Δ' : List S) (_ : L.MSBoundedFormula (BVar Δ') [s₀]),
            (∀ r, BVar Δ' r → ↥(seq N r)) //
          ∃ b' : M s₀, q.2.1.Realize (fun r u ↦ (q.2.2 r u).val) (BVar.cons b' BVar.elimNil) })
      refine ⟨Classical.choose q_wit.property, Set.mem_iUnion.mpr ⟨N + 1,
        Substructure.le_closure _ s₀ (Or.inr ⟨q_wit, rfl⟩)⟩, Classical.choose_spec q_wit.property⟩
  refine ⟨E, fun s x hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩, fun s ↦ ?_⟩
  have : ∀ n : ℕ, Small.{max u v w z₃} ↥(seq n s) := fun n ↦ hsmall_seq n s
  exact @small_iUnion.{max u v w z₃} _ _ _ (fun n ↦ seq n s) this

/-- Every multi-sorted `L`-structure `M` in any universe admits a small model `M₀` in
`Type (max u v w)` together with an elementary embedding `M₀ ↪ₑ[L] M`. -/
theorem exists_small_elementaryEmbedding (M : S → Type w₁) [L.MSStructure M] :
    ∃ (M₀ : S → Type (max u v w)) (inst₀ : L.MSStructure M₀),
      Nonempty (@ElementaryEmbedding S L M₀ M inst₀ _) := by
  obtain ⟨E, _, hSmall⟩ :=
    exists_elementarySubstructure_le_small.{u, v, w, w₁, 0} (L := L) M (fun _ ↦ ∅)
  let e : ∀ s, E.Carrier s ≃ Shrink.{max u v w} (E.Carrier s) :=
    fun s ↦ @equivShrink.{max u v w} (E.Carrier s) (hSmall s)
  let inst₀ : L.MSStructure (fun s ↦ Shrink.{max u v w} (E.Carrier s)) :=
    Equiv.inducedStructure (L := L) e
  exact ⟨fun s ↦ Shrink.{max u v w} (E.Carrier s), inst₀,
    ⟨E.subtype.comp (@Equiv.toElementaryEmbedding S L _ _ inst₀ _ (Equiv.ofEquiv e).symm)⟩⟩

/-- **Universe-Polymorphic Semantic Consequence**: if `T ⊨ᵇ φ` holds (over models in
`Type (max u v w z₁)`), then `φ` holds under all valuations in every model `M : S → Type w₁` of `T`
across arbitrary carrier universes `w₁`. -/
theorem MSTheory.ModelsBoundedFormula.realize {T : L.MSTheory} {α : S → Type z₁} {Γ : List S}
    {φ : L.MSBoundedFormula α Γ} (hmod : T ⊨ᵇ φ)
    (M : S → Type w₁) [L.MSStructure M] (hM : M ⊨ T)
    (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    φ.Realize v xs := by
  let X : ∀ s, Set (M s) := fun s ↦ Set.range (v s) ∪ Set.range (@xs s)
  have : ∀ s, Small.{max u v w z₁} (α s) := fun _ ↦ Small.mk' Equiv.ulift.{max u v w}.symm
  have : ∀ s, Small.{max u v w z₁} (BVar Γ s) := fun s ↦
    small_of_injective (β := Fin Γ.length) (f := fun u ↦ BVar.sigmaToFin ⟨s, u⟩)
      fun u₁ u₂ h ↦ by
        have h' := (BVar.sigmaEquivFin Γ).injective h
        rcases Sigma.mk.inj_iff.mp h' with ⟨_, hu⟩
        exact eq_of_heq hu
  have : ∀ s, Small.{max u v w z₁} ↥(X s) := fun s ↦ by dsimp [X]; infer_instance
  obtain ⟨E, hXE, hSmall⟩ :=
    exists_elementarySubstructure_le_small.{u, v, w, w₁, z₁} (L := L) M X
  let e : ∀ s, E.Carrier s ≃ Shrink.{max u v w z₁} (E.Carrier s) :=
    fun s ↦ @equivShrink.{max u v w z₁} (E.Carrier s) (hSmall s)
  let M₀ : S → Type (max u v w z₁) := fun s ↦ Shrink.{max u v w z₁} (E.Carrier s)
  let inst₀ : L.MSStructure M₀ := Equiv.inducedStructure (L := L) e
  let g : @ElementaryEmbedding S L M₀ M inst₀ _ :=
    E.subtype.comp (@Equiv.toElementaryEmbedding S L _ _ inst₀ _ (Equiv.ofEquiv e).symm)
  have hM₀ : @MSTheory.Models S L M₀ inst₀ T :=
    fun ψ hψ ↦ (g.map_sentence ψ).mpr (hM ψ hψ)
  let v₀ : ∀ s, α s → M₀ s := fun s a ↦ e s ⟨v s a, hXE s (Or.inl ⟨a, rfl⟩)⟩
  let xs₀ : ∀ ⦃s⦄, BVar Γ s → M₀ s := fun s u ↦ e s ⟨xs u, hXE s (Or.inr ⟨u, rfl⟩)⟩
  have hr₀ := @hmod M₀ inst₀ hM₀ v₀ xs₀
  have hrM := (g.map_boundedFormula φ v₀ xs₀).mpr hr₀
  refine Eq.mp (congrArg₂ φ.Realize ?_ ?_) hrM
  · funext s a
    exact congrArg Subtype.val ((e s).symm_apply_apply ⟨v s a, hXE s (Or.inl ⟨a, rfl⟩)⟩)
  · funext s u
    exact congrArg Subtype.val ((e s).symm_apply_apply ⟨xs u, hXE s (Or.inr ⟨u, rfl⟩)⟩)

/-- Every satisfiable theory in any carrier universe `w₁` is satisfiable in `Type (max u v w)`. -/
theorem MSTheory.isSatisfiable_of_models {T : L.MSTheory}
    (M : S → Type w₁) [L.MSStructure M] (hM : M ⊨ T) : T.IsSatisfiable := by
  obtain ⟨M₀, inst₀, ⟨g⟩⟩ := exists_small_elementaryEmbedding (L := L) M
  exact ⟨M₀, inst₀, fun φ hφ ↦ (g.map_sentence φ).mpr (hM φ hφ)⟩

/-- Quantifier-free conjunction asserting that a `BVar Δ` tuple respects the equality kernel of a
map `k : ∀ r, BVar Δ r → β r`. -/
noncomputable def MSBoundedFormula.bvarEqKernel {β : S → Type*} {Δ : List S}
    (k : ∀ r, BVar Δ r → β r) : L.MSBoundedFormula (fun _ ↦ Empty) Δ := by
  classical
  exact MSBoundedFormula.listInf
    (((BVar.sigmaList Δ).product (BVar.sigmaList Δ)).filterMap fun pq ↦
      if h : pq.1.1 = pq.2.1 then
        if k pq.1.1 pq.1.2 = k pq.1.1 (h ▸ pq.2.2) then
          some (.equal (.var (Sum.inr pq.1.2)) (.var (Sum.inr (h ▸ pq.2.2))))
        else none
      else none)

/-- Definitional unfolding of `MSBoundedFormula.bvarEqKernel`. -/
lemma MSBoundedFormula.bvarEqKernel_def {β : S → Type*} {Δ : List S}
    (k : ∀ r, BVar Δ r → β r) :
    MSBoundedFormula.bvarEqKernel (L := L) k =
      MSBoundedFormula.listInf
        (((BVar.sigmaList Δ).product (BVar.sigmaList Δ)).filterMap fun pq ↦
          @dite _ (pq.1.1 = pq.2.1) (Classical.propDecidable _)
            (fun h ↦ @ite _ (k pq.1.1 pq.1.2 = k pq.1.1 (h ▸ pq.2.2)) (Classical.propDecidable _)
              (some (.equal (.var (Sum.inr pq.1.2)) (.var (Sum.inr (h ▸ pq.2.2)))))
              none)
            (fun _ ↦ none)) := rfl

/-- The equality-kernel conjunction `MSBoundedFormula.bvarEqKernel k` is quantifier-free. -/
lemma MSBoundedFormula.isQF_bvarEqKernel {β : S → Type*} {Δ : List S}
    (k : ∀ r, BVar Δ r → β r) : (MSBoundedFormula.bvarEqKernel (L := L) k).IsQF := by
  classical
  refine MSBoundedFormula.IsQF.listInf fun φ hφ ↦ ?_
  rw [List.mem_filterMap] at hφ
  rcases hφ with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _, hopt⟩
  dsimp only at hopt
  split_ifs at hopt with hr _
  cases hr
  cases Option.some.inj hopt
  rfl

/-- Realization of `MSBoundedFormula.bvarEqKernel k` characterizes tuples `xs` that respect the
equality kernel of `k`. -/
@[simp, grind =] lemma MSBoundedFormula.realize_bvarEqKernel {M₀ : S → Type*} [L.MSStructure M₀]
    {β : S → Type*} {Δ : List S} (k : ∀ r, BVar Δ r → β r)
    (v : ∀ s, Empty → M₀ s) (xs : ∀ ⦃r⦄, BVar Δ r → M₀ r) :
    (MSBoundedFormula.bvarEqKernel (L := L) k).Realize v xs ↔
      ∀ {r : S} (u w : BVar Δ r), k r u = k r w → xs u = xs w := by
  classical
  dsimp only [MSBoundedFormula.bvarEqKernel]
  rw [MSBoundedFormula.realize_listInf]
  refine ⟨fun h r u w huw ↦ ?_, fun h φ hφ ↦ ?_⟩
  · refine h (.equal (.var (Sum.inr u)) (.var (Sum.inr w))) ?_
    rw [List.mem_filterMap]
    refine ⟨(⟨r, u⟩, ⟨r, w⟩),
      List.mem_product.mpr ⟨BVar.mem_sigmaList _, BVar.mem_sigmaList _⟩, ?_⟩
    simp [huw]
  · rw [List.mem_filterMap] at hφ
    rcases hφ with ⟨⟨⟨r₁, u₁⟩, ⟨r₂, u₂⟩⟩, _, hopt⟩
    dsimp only at hopt
    split_ifs at hopt with hr hk
    cases hr
    cases Option.some.inj hopt
    exact h u₁ u₂ hk


private lemma realize_bvarEqKernel_splitAppend {M₀ : S → Type*} [L.MSStructure M₀]
    {Δ₁ Δ₂ : List S} (m₁ : ∀ r, BVar Δ₁ r → M₀ r) (v₂ : ∀ r, BVar Δ₂ r → M₀ r) :
    ((MSBoundedFormula.bvarEqKernel (L := L) (BVar.appendVals m₁ v₂)).mapVars fun ⦃_⦄ x ↦
      x.elim Empty.elim fun w ↦
        match BVar.splitAppend (Δ₁ := Δ₁) (Δ₂ := Δ₂) w with
        | Sum.inl u₁ => Sum.inr u₁
        | Sum.inr u₂ => Sum.inl u₂).Realize v₂ (fun ⦃r⦄ u₁ ↦ m₁ r u₁) := by
  rw [MSBoundedFormula.realize_mapVars, MSBoundedFormula.realize_bvarEqKernel]
  intro r w₁ w₂ hkw
  rcases BVar.splitAppend_cases (Δ₁ := Δ₁) (Δ₂ := Δ₂) w₁ with ⟨u₁, rfl, hw₁⟩ | ⟨u₂, rfl, hw₁⟩ <;>
    rcases BVar.splitAppend_cases w₂ with ⟨v₁, rfl, hw₂⟩ | ⟨v₂, rfl, hw₂⟩ <;>
    simpa [hw₁, hw₂] using hkw

private lemma eq_appendVals_of_realize_bvarEqKernel_splitAppend
    {M₀ N₀ : S → Type*} [L.MSStructure N₀] {Δ₁ Δ₂ : List S}
    (k_all : ∀ r, BVar (Δ₁ ++ Δ₂) r → M₀ r)
    (n₁ : ∀ r, BVar Δ₁ r → N₀ r) (v₂ : ∀ r, BVar Δ₂ r → N₀ r)
    (hker : ((MSBoundedFormula.bvarEqKernel (L := L) k_all).mapVars fun ⦃_⦄ x ↦
      x.elim Empty.elim fun w ↦
        match BVar.splitAppend (Δ₁ := Δ₁) (Δ₂ := Δ₂) w with
        | Sum.inl u₁ => Sum.inr u₁
        | Sum.inr u₂ => Sum.inl u₂).Realize v₂ (fun ⦃r⦄ u₁ ↦ n₁ r u₁))
    {r : S} (w₁ w₂ : BVar (Δ₁ ++ Δ₂) r) (hkw : k_all r w₁ = k_all r w₂) :
    BVar.appendVals n₁ v₂ r w₁ = BVar.appendVals n₁ v₂ r w₂ := by
  rw [MSBoundedFormula.realize_mapVars, MSBoundedFormula.realize_bvarEqKernel] at hker
  have h := hker w₁ w₂ hkw
  rcases BVar.splitAppend_cases (Δ₁ := Δ₁) (Δ₂ := Δ₂) w₁ with ⟨u₁, rfl, hw₁⟩ | ⟨u₂, rfl, hw₁⟩ <;>
    rcases BVar.splitAppend_cases w₂ with ⟨v₁, rfl, hw₂⟩ | ⟨v₂, rfl, hw₂⟩ <;>
    simpa [hw₁, hw₂] using h

/-- Base amalgamation theory in `L[[N ⊕ M]]` combining the elementary diagrams of `N` and `M` with
constant-equality axioms identifying each `a : A s` with `f s a`. -/
noncomputable def amalgBaseTheory
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    {A : ∀ s, Set (M s)} (f : ∀ s, ↥(A s) → N s) : L[[fun s ↦ N s ⊕ M s]].MSTheory :=
  let β : S → Type (max w₁ w₂) := fun s ↦ N s ⊕ M s
  (LHom.mapConstants L fun _ y ↦ (Sum.inl y : β _)).onTheory (elementaryDiagram L N) ∪
    (LHom.mapConstants L fun _ x ↦ (Sum.inr x : β _)).onTheory (elementaryDiagram L M) ∪
    { χ | ∃ (s : S) (a : ↥(A s)),
        χ = MSBoundedFormula.equal
          (conTerm (L := L) (α := β) (Sum.inr a.val))
          (conTerm (L := L) (α := β) (Sum.inl (f s a))) }

/-- Definitional unfolding of `amalgBaseTheory`. -/
lemma amalgBaseTheory_def
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    {A : ∀ s, Set (M s)} (f : ∀ s, ↥(A s) → N s) :
    amalgBaseTheory (L := L) f =
      ((LHom.mapConstants L fun _ y ↦ (Sum.inl y : N _ ⊕ M _)).onTheory (elementaryDiagram L N) ∪
        (LHom.mapConstants L fun _ x ↦ (Sum.inr x : N _ ⊕ M _)).onTheory (elementaryDiagram L M) ∪
        { χ | ∃ (s : S) (a : ↥(A s)),
            χ = MSBoundedFormula.equal
              (conTerm (L := L) (α := fun s ↦ N s ⊕ M s) (Sum.inr a.val))
              (conTerm (L := L) (α := fun s ↦ N s ⊕ M s) (Sum.inl (f s a))) }) := rfl

/-- Membership characterization for `amalgBaseTheory`. -/
@[simp, grind =] lemma mem_amalgBaseTheory_iff
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    {A : ∀ s, Set (M s)} {f : ∀ s, ↥(A s) → N s}
    {χ : L[[fun s ↦ N s ⊕ M s]].MSSentence} :
    χ ∈ amalgBaseTheory (L := L) f ↔
      (χ ∈ (LHom.mapConstants L fun _ y ↦ (Sum.inl y : N _ ⊕ M _)).onTheory
          (elementaryDiagram L N) ∨
        χ ∈ (LHom.mapConstants L fun _ x ↦ (Sum.inr x : N _ ⊕ M _)).onTheory
          (elementaryDiagram L M)) ∨
      ∃ (s : S) (a : ↥(A s)),
        χ = MSBoundedFormula.equal
          (conTerm (L := L) (α := fun s ↦ N s ⊕ M s) (Sum.inr a.val))
          (conTerm (L := L) (α := fun s ↦ N s ⊕ M s) (Sum.inl (f s a))) := Iff.rfl

/-- Any model `N'` of `amalgBaseTheory f` yields elementary embeddings `j : N ↪ₑ[L] N'` and
`f' : M ↪ₑ[L] N'` given by the constant interpretations of `Sum.inl` and `Sum.inr`, commuting with
`f` on `A`. -/
theorem extract_amalg_embeddings_of_models
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    {A : ∀ s, Set (M s)} (f : ∀ s, ↥(A s) → N s)
    {N' : S → Type (max u v w w₁ w₂)} (inst'β : L[[fun s ↦ N s ⊕ M s]].MSStructure N')
    (hbase : @MSTheory.Models S L[[fun s ↦ N s ⊕ M s]] N' inst'β (amalgBaseTheory (L := L) f)) :
    let inst' : L.MSStructure N' := (L.lhomWithConstants (fun s ↦ N s ⊕ M s)).reduct N'
    ∃ (j : @ElementaryEmbedding S L N N' _ inst')
      (f' : @ElementaryEmbedding S L M N' _ inst'),
      (∀ s y, j s y = @constantMap S L[[fun s ↦ N s ⊕ M s]] N' inst'β s (con (Sum.inl y))) ∧
      (∀ s x, f' s x = @constantMap S L[[fun s ↦ N s ⊕ M s]] N' inst'β s (con (Sum.inr x))) ∧
      (∀ s (a : ↥(A s)), f' s a.val = j s (f s a)) := by
  let β : S → Type (max w₁ w₂) := fun s ↦ N s ⊕ M s
  let inlMap : L[[N]] →ᴸ L[[β]] := LHom.mapConstants L fun _ y ↦ Sum.inl y
  let inrMap : L[[M]] →ᴸ L[[β]] := LHom.mapConstants L fun _ x ↦ Sum.inr x
  let inst' : L.MSStructure N' := (L.lhomWithConstants β).reduct N'
  let jFun : ∀ s, N s → N' s := fun s y ↦ @constantMap S L[[β]] N' inst'β s (con (Sum.inl y))
  let f'Fun : ∀ s, M s → N' s := fun s x ↦ @constantMap S L[[β]] N' inst'β s (con (Sum.inr x))
  have hexp_j :=
    LHom.isExpansionOn_mapConstants_reduct (L := L) inst'β (fun _ y ↦ (Sum.inl y : β _))
  have hexp_f' :=
    LHom.isExpansionOn_mapConstants_reduct (L := L) inst'β (fun _ x ↦ (Sum.inr x : β _))
  let j : @ElementaryEmbedding S L N N' _ inst' :=
    @elementaryEmbeddingOfModelsElementaryDiagram S L N N' _ inst' jFun fun ξ hξ ↦ by
      let _ := @MSStructure.withConstants S L N' inst' N jFun
      let _ := inst'β
      exact (inlMap.realize_onSentence ξ).mp (hbase _ (Or.inl (Or.inl ⟨ξ, hξ, rfl⟩)))
  let f' : @ElementaryEmbedding S L M N' _ inst' :=
    @elementaryEmbeddingOfModelsElementaryDiagram S L M N' _ inst' f'Fun fun ξ hξ ↦ by
      let _ := @MSStructure.withConstants S L N' inst' M f'Fun
      let _ := inst'β
      exact (inrMap.realize_onSentence ξ).mp (hbase _ (Or.inl (Or.inr ⟨ξ, hξ, rfl⟩)))
  refine ⟨j, f', fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun s a ↦ ?_⟩
  let _ := inst'β
  have heq' := hbase _ (Or.inr ⟨s, a, rfl⟩)
  rwa [MSSentence.realize_iff, MSBoundedFormula.realize_equal, realize_conTerm,
    realize_conTerm] at heq'

private lemma nonempty_cod_of_isPartialElementary
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    {A : ∀ s, Set (M s)} {f : ∀ s, ↥(A s) → N s} (hf : IsPartialElementary L f)
    (s : S) (m : M s) : Nonempty (N s) := by
  let θ : L.MSFormula (BVar []) :=
    MSBoundedFormula.ex s (.equal (.var (Sum.inr .zero)) (.var (Sum.inr .zero)))
  have hN := (hf θ (fun _ u ↦ nomatch u)).mp (MSBoundedFormula.realize_ex.mpr ⟨m, rfl⟩)
  obtain ⟨n, _⟩ := MSBoundedFormula.realize_ex.mp hN
  exact ⟨n⟩


private lemma exists_bvar_partition_lists
    {M : S → Type w₁} {A : ∀ s, Set (M s)} {Δ₀ : List S} (g₀ : ∀ ⦃r⦄, BVar Δ₀ r → M r)
    (extraOut : List (Σ r, { x : M r // x ∉ A r })) (extraIn : List (Σ r, ↥(A r))) :
    ∃ (Δ₁ Δ₂ : List S) (m₁_sub : ∀ r, BVar Δ₁ r → { x : M r // x ∉ A r })
      (a₂ : ∀ r, BVar Δ₂ r → ↥(A r))
      (idxMap : ∀ ⦃r⦄, BVar Δ₀ r → BVar Δ₂ r ⊕ BVar Δ₁ r),
      (∀ r (u : BVar Δ₀ r),
        Sum.elim (fun u₂ ↦ (a₂ r u₂).val) (fun u₁ ↦ (m₁_sub r u₁).val) (idxMap u) = @g₀ r u) ∧
      (∀ q ∈ extraOut, ∃ u₁ : BVar Δ₁ q.1, (m₁_sub q.1 u₁).val = q.2.val) ∧
      (∀ p ∈ extraIn, ∃ u₂ : BVar Δ₂ p.1, a₂ p.1 u₂ = p.2) := by
  classical
  let l₁_sub : List (Σ r, { x : M r // x ∉ A r }) :=
    ((BVar.sigmaList Δ₀).attach.filterMap fun ⟨p, _⟩ ↦
      if hp : @g₀ p.1 p.2 ∉ A p.1 then some ⟨p.1, ⟨@g₀ p.1 p.2, hp⟩⟩ else none) ++ extraOut
  let l₂_A : List (Σ r, ↥(A r)) :=
    ((BVar.sigmaList Δ₀).attach.filterMap fun ⟨p, _⟩ ↦
      if hp : @g₀ p.1 p.2 ∈ A p.1 then some ⟨p.1, ⟨@g₀ p.1 p.2, hp⟩⟩ else none) ++ extraIn
  let Δ₁ := l₁_sub.map Sigma.fst
  let Δ₂ := l₂_A.map Sigma.fst
  let m₁_sub : ∀ r, BVar Δ₁ r → { x : M r // x ∉ A r } := fun _ u ↦ BVar.listToVal l₁_sub u
  let a₂ : ∀ r, BVar Δ₂ r → ↥(A r) := fun _ u ↦ BVar.listToVal l₂_A u
  have hmap_u : ∀ r (u : BVar Δ₀ r),
      (∃ u₁ : BVar Δ₁ r, (m₁_sub r u₁).val = @g₀ r u) ∨
        (∃ u₂ : BVar Δ₂ r, (a₂ r u₂).val = @g₀ r u) := by
    intro r u
    by_cases hmem : @g₀ r u ∈ A r
    · obtain ⟨u₂, hu₂⟩ := BVar.mem_exists_listToVal l₂_A ⟨r, ⟨@g₀ r u, hmem⟩⟩
        (List.mem_append_left _ (List.mem_filterMap.mpr
          ⟨⟨⟨r, u⟩, BVar.mem_sigmaList _⟩, List.mem_attach _ _, by simp [hmem]⟩))
      exact Or.inr ⟨u₂, congrArg Subtype.val hu₂⟩
    · obtain ⟨u₁, hu₁⟩ := BVar.mem_exists_listToVal l₁_sub ⟨r, ⟨@g₀ r u, hmem⟩⟩
        (List.mem_append_left _ (List.mem_filterMap.mpr
          ⟨⟨⟨r, u⟩, BVar.mem_sigmaList _⟩, List.mem_attach _ _, by simp [hmem]⟩))
      exact Or.inl ⟨u₁, congrArg Subtype.val hu₁⟩
  let idxMap : ∀ ⦃r⦄, BVar Δ₀ r → BVar Δ₂ r ⊕ BVar Δ₁ r := fun {r} u ↦
    if h₂ : ∃ u₂ : BVar Δ₂ r, (a₂ r u₂).val = @g₀ r u then Sum.inl h₂.choose
    else Sum.inr ((hmap_u r u).resolve_right h₂).choose
  refine ⟨Δ₁, Δ₂, m₁_sub, a₂, idxMap, fun r u ↦ ?_, fun q hq ↦ ?_, fun p hp ↦ ?_⟩
  · dsimp [idxMap]; split_ifs with h₂
    · exact h₂.choose_spec
    · exact ((hmap_u r u).resolve_right h₂).choose_spec
  · obtain ⟨u₁, hu₁⟩ := BVar.mem_exists_listToVal l₁_sub q (List.mem_append_right _ hq)
    exact ⟨u₁, congrArg Subtype.val hu₁⟩
  · exact BVar.mem_exists_listToVal l₂_A p (List.mem_append_right _ hp)

private lemma exists_amalg_step_partition
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    {A : ∀ s, Set (M s)} (f : ∀ s, ↥(A s) → N s)
    (F : Finset L[[fun s ↦ N s ⊕ M s]].MSSentence)
    (extraOut : List (Σ r, { x : M r // x ∉ A r })) :
    ∃ (Δ₁ Δ₂ : List S) (m₁_sub : ∀ r, BVar Δ₁ r → { x : M r // x ∉ A r })
      (a₂ : ∀ r, BVar Δ₂ r → ↥(A r))
      (θ₀ : L.MSBoundedFormula (BVar Δ₂) Δ₁),
      θ₀.Realize (M := M) (fun r u₂ ↦ (a₂ r u₂).val) (fun ⦃r⦄ u₁ ↦ (m₁_sub r u₁).val) ∧
      (∀ q ∈ extraOut, ∃ u₁ : BVar Δ₁ q.1, (m₁_sub q.1 u₁).val = q.2.val) ∧
      (∀ (n₁ : ∀ r, BVar Δ₁ r → N r) (valM : ∀ r, M r → N r),
        θ₀.Realize (M := N) (fun r u₂ ↦ f r (a₂ r u₂)) (fun ⦃r⦄ u₁ ↦ n₁ r u₁) →
        (∀ r (w : BVar (Δ₁ ++ Δ₂) r),
          valM r (BVar.appendVals (fun r' u ↦ (m₁_sub r' u).val) (fun r' u ↦ (a₂ r' u).val) r w) =
            BVar.appendVals n₁ (fun r' u ↦ f r' (a₂ r' u)) r w) →
        ∀ χ ∈ F, χ ∈ amalgBaseTheory (L := L) f →
          @MSSentence.Realize S L[[fun s ↦ N s ⊕ M s]] N
            (MSStructure.withConstants (L := L) (fun r ↦ Sum.elim id (valM r))) χ) := by
  classical
  let β : S → Type (max w₁ w₂) := fun s ↦ N s ⊕ M s
  let inlMap : L[[N]] →ᴸ L[[β]] := LHom.mapConstants L fun _ y ↦ Sum.inl y
  let inrMap : L[[M]] →ᴸ L[[β]] := LHom.mapConstants L fun _ x ↦ Sum.inr x
  let eqLinks : Set L[[β]].MSSentence :=
    { χ | ∃ (s : S) (a : ↥(A s)),
        χ = MSBoundedFormula.equal
          (conTerm (L := L) (α := β) (Sum.inr a.val))
          (conTerm (L := L) (α := β) (Sum.inl (f s a))) }
  let F_M : Finset L[[β]].MSSentence := F.filter (· ∈ inrMap.onTheory (elementaryDiagram L M))
  let F_eq : Finset L[[β]].MSSentence := F.filter (· ∈ eqLinks)
  choose σf hσf_in hσf_eq using fun χ : ↥F_M ↦ (Finset.mem_filter.mp χ.property).2
  have hce : ∀ χ : ↥F_eq, ∃ p : Σ s : S, ↥(A s),
      χ.val = MSBoundedFormula.equal
        (conTerm (L := L) (α := β) (Sum.inr p.2.val))
        (conTerm (L := L) (α := β) (Sum.inl (f p.1 p.2))) :=
    fun χ ↦ let ⟨s, a, ha⟩ := (Finset.mem_filter.mp χ.property).2; ⟨⟨s, a⟩, ha⟩
  choose pf hpf_eq using hce
  let σ_conj : L[[M]].MSSentence := MSBoundedFormula.listInf (F_M.attach.toList.map σf)
  have hσ_M : @MSSentence.Realize S L[[M]] M (selfExpansion L M) σ_conj := by
    let _ := selfExpansion L M
    rw [MSSentence.realize_iff, MSBoundedFormula.realize_listInf]
    intro s hs; rcases List.mem_map.mp hs with ⟨χ, _, rfl⟩; exact hσf_in χ
  let φ_vars : L.MSFormula M := MSSentence.constantsVarsEquiv σ_conj
  have hφ_M : φ_vars.Realize (M := M) (fun _ x ↦ x) :=
    (MSSentence.realize_constantsVarsEquiv (L := L) (fun _ x ↦ x) σ_conj).mpr hσ_M
  obtain ⟨Δ₀, g₀, ψ₀, hψ₀_eq⟩ := MSBoundedFormula.exists_bvar_relabelFree φ_vars
  have hψ₀_M : MSFormula.Realize (M := M) ψ₀ (fun r u ↦ @g₀ r u) := by
    rwa [MSFormula.realize_iff, hψ₀_eq, MSBoundedFormula.realize_relabelFree] at hφ_M
  obtain ⟨Δ₁, Δ₂, m₁_sub, a₂, idxMap, hidx_eval, hextra, hin⟩ :=
    exists_bvar_partition_lists g₀ extraOut (F_eq.attach.toList.map pf)
  let m₁ : ∀ r, BVar Δ₁ r → M r := fun r u ↦ (m₁_sub r u).val
  let k_all : ∀ r, BVar (Δ₁ ++ Δ₂) r → M r := BVar.appendVals m₁ (fun r u₂ ↦ (a₂ r u₂).val)
  let ψ_bd : L.MSBoundedFormula (BVar Δ₂) Δ₁ :=
    ψ₀.mapVars fun ⦃_⦄ x ↦ x.elim (fun u ↦ idxMap u) fun u ↦ nomatch u
  let ker_bd : L.MSBoundedFormula (BVar Δ₂) Δ₁ :=
    (MSBoundedFormula.bvarEqKernel (L := L) k_all).mapVars fun ⦃_⦄ x ↦ x.elim Empty.elim fun w ↦
      match BVar.splitAppend (Δ₁ := Δ₁) (Δ₂ := Δ₂) w with
      | Sum.inl u₁ => Sum.inr u₁
      | Sum.inr u₂ => Sum.inl u₂
  let θ₀ : L.MSBoundedFormula (BVar Δ₂) Δ₁ := ψ_bd ⊓ ker_bd
  have hθ₀_M : θ₀.Realize (M := M) (fun r u₂ ↦ (a₂ r u₂).val) (fun ⦃r⦄ u₁ ↦ m₁ r u₁) := by
    refine MSBoundedFormula.realize_inf.mpr ⟨?_, realize_bvarEqKernel_splitAppend m₁ _⟩
    dsimp [ψ_bd]; rw [MSBoundedFormula.realize_mapVars]
    refine Eq.mp (congrArg₂ ψ₀.Realize ?_ (funext fun _ ↦ funext fun u ↦ nomatch u)) hψ₀_M
    funext r u; exact (hidx_eval r u).symm
  refine ⟨Δ₁, Δ₂, m₁_sub, a₂, θ₀, hθ₀_M, hextra, fun n₁ valM hn₁ hvalM_k χ hχF hχbase ↦ ?_⟩
  rw [MSBoundedFormula.realize_inf] at hn₁
  have hσ_N :
      @MSSentence.Realize S L[[M]] N (MSStructure.withConstants (L := L) valM) σ_conj := by
    rw [← MSSentence.realize_constantsVarsEquiv (L := L) valM σ_conj]
    have hφ_eq : MSSentence.constantsVarsEquiv σ_conj = ψ₀.relabelFree g₀ := hψ₀_eq
    rw [hφ_eq, MSFormula.realize_iff, MSBoundedFormula.realize_relabelFree]
    have hn₁_ψ := hn₁.1; dsimp [ψ_bd] at hn₁_ψ; rw [MSBoundedFormula.realize_mapVars] at hn₁_ψ
    refine Eq.mp (congrArg₂ ψ₀.Realize ?_ (funext fun _ ↦ funext fun u ↦ nomatch u)) hn₁_ψ
    funext r u
    cases hidx : idxMap u with
    | inl u₂ =>
      have heq_g : @g₀ r u = k_all r (BVar.inrAppend Δ₁ u₂) := by
        have h := hidx_eval r u; rw [hidx] at h; simpa [k_all] using h.symm
      dsimp only [Sum.elim_inl]; rw [hidx, heq_g, hvalM_k]; simp
    | inr u₁ =>
      have heq_g : @g₀ r u = k_all r (BVar.inlAppend u₁) := by
        have h := hidx_eval r u; rw [hidx] at h; simpa [k_all] using h.symm
      dsimp only [Sum.elim_inl]; rw [hidx, heq_g, hvalM_k]; simp
  let valβ : ∀ r, β r → N r := fun r ↦ Sum.elim id (valM r)
  let _ : L[[β]].MSStructure N := MSStructure.withConstants (L := L) valβ
  let _ : L[[N]].MSStructure N := selfExpansion L N
  let _ : L[[M]].MSStructure N := MSStructure.withConstants (L := L) valM
  have _ : inlMap.IsExpansionOn N :=
    LHom.isExpansionOn_mapConstants_withConstants (L := L) (fun _ y ↦ (Sum.inl y : β _)) valβ
  have _ : inrMap.IsExpansionOn N :=
    LHom.isExpansionOn_mapConstants_withConstants (L := L) (fun _ x ↦ (Sum.inr x : β _)) valβ
  rcases hχbase with (⟨ξ, hξ, rfl⟩ | hFM) | hFeq
  · exact (inlMap.realize_onSentence ξ).mpr hξ
  · have hχM : χ ∈ F_M := Finset.mem_filter.mpr ⟨hχF, hFM⟩
    have heq_χ : inrMap.onSentence (σf ⟨χ, hχM⟩) = χ := hσf_eq ⟨χ, hχM⟩
    rw [← heq_χ]
    refine (inrMap.realize_onSentence _).mpr ?_
    rw [MSSentence.realize_iff, MSBoundedFormula.realize_listInf] at hσ_N
    exact hσ_N _ (List.mem_map.mpr
      ⟨⟨χ, hχM⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
  · have hχeq : χ ∈ F_eq := Finset.mem_filter.mpr ⟨hχF, hFeq⟩
    let p := pf ⟨χ, hχeq⟩
    obtain ⟨u₂, hu₂⟩ := hin p (List.mem_map.mpr
      ⟨⟨χ, hχeq⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
    have heq_χ : χ = _ := hpf_eq ⟨χ, hχeq⟩
    rw [heq_χ, MSSentence.realize_iff, MSBoundedFormula.realize_equal,
      realize_conTerm, realize_conTerm]
    have hv := hvalM_k p.1 (BVar.inrAppend Δ₁ u₂)
    simpa [hu₂, valβ] using hv

/-- Finite-step amalgamation formula extraction: for any finite subset `F` of
`L[[N ⊕ M]]`-sentences and any finite list `extraOut` of elements outside `A`, there exist finite
tuples `m₁` outside `A` (covering `extraOut`), `a₂` in `A`, and an `L`-bounded formula `θ₀` over
`a₂` realized by `m₁` in `M` such that any realization `n₁` of `θ₀` over `f a₂` in `N` extends to a
constant interpretation `valM : ∀ r, M r → N r` satisfying `F ∩ amalgBaseTheory f`. -/
theorem exists_amalg_step_formula
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    {A : ∀ s, Set (M s)} (f : ∀ s, ↥(A s) → N s) (hf : IsPartialElementary L f)
    (F : Finset L[[fun s ↦ N s ⊕ M s]].MSSentence)
    (extraOut : List (Σ r, { x : M r // x ∉ A r })) :
    ∃ (Δ₁ Δ₂ : List S) (m₁ : ∀ r, BVar Δ₁ r → { x : M r // x ∉ A r })
      (a₂ : ∀ r, BVar Δ₂ r → ↥(A r))
      (θ₀ : L.MSBoundedFormula (BVar Δ₂) Δ₁),
      θ₀.Realize (M := M) (fun r u₂ ↦ (a₂ r u₂).val) (fun ⦃r⦄ u₁ ↦ (m₁ r u₁).val) ∧
      (∀ q ∈ extraOut, ∃ u₁ : BVar Δ₁ q.1, (m₁ q.1 u₁).val = q.2.val) ∧
      (∀ n₁ : (∀ r, BVar Δ₁ r → N r),
        θ₀.Realize (M := N) (fun r u₂ ↦ f r (a₂ r u₂)) (fun ⦃r⦄ u₁ ↦ n₁ r u₁) →
        ∃ valM : ∀ r, M r → N r,
          (∀ r (u₁ : BVar Δ₁ r), valM r (m₁ r u₁).val = n₁ r u₁) ∧
          (∀ χ ∈ F, χ ∈ amalgBaseTheory (L := L) f →
            @MSSentence.Realize S L[[fun s ↦ N s ⊕ M s]] N
              (MSStructure.withConstants (L := L) (fun r ↦ Sum.elim id (valM r))) χ)) := by
  classical
  obtain ⟨Δ₁, Δ₂, m₁_sub, a₂, θ₀, hθ₀_M, hextra, hsatF⟩ :=
    exists_amalg_step_partition f F extraOut
  let k_all : ∀ r, BVar (Δ₁ ++ Δ₂) r → M r :=
    BVar.appendVals (fun r u ↦ (m₁_sub r u).val) (fun r u ↦ (a₂ r u).val)
  let ker_bd : L.MSBoundedFormula (BVar Δ₂) Δ₁ :=
    (MSBoundedFormula.bvarEqKernel (L := L) k_all).mapVars fun ⦃_⦄ x ↦ x.elim Empty.elim fun w ↦
      match BVar.splitAppend (Δ₁ := Δ₁) (Δ₂ := Δ₂) w with
      | Sum.inl u₁ => Sum.inr u₁
      | Sum.inr u₂ => Sum.inl u₂
  have hker_M :
      ker_bd.Realize (M := M) (fun r u₂ ↦ (a₂ r u₂).val) (fun ⦃r⦄ u₁ ↦ (m₁_sub r u₁).val) :=
    realize_bvarEqKernel_splitAppend _ _
  refine ⟨Δ₁, Δ₂, m₁_sub, a₂, θ₀ ⊓ ker_bd, MSBoundedFormula.realize_inf.mpr ⟨hθ₀_M, hker_M⟩,
    hextra, fun n₁ hn₁ ↦ ?_⟩
  rcases MSBoundedFormula.realize_inf.mp hn₁ with ⟨hn₁_θ, hn₁_ker⟩
  let n_all : ∀ r, BVar (Δ₁ ++ Δ₂) r → N r := BVar.appendVals n₁ (fun r u ↦ f r (a₂ r u))
  have hker_N : ∀ {r : S} (w₁ w₂ : BVar (Δ₁ ++ Δ₂) r),
      k_all r w₁ = k_all r w₂ → n_all r w₁ = n_all r w₂ :=
    fun w₁ w₂ hkw ↦ eq_appendVals_of_realize_bvarEqKernel_splitAppend k_all n₁ _ hn₁_ker w₁ w₂ hkw
  let valM : ∀ r, M r → N r := fun r m ↦
    if hex : ∃ w : BVar (Δ₁ ++ Δ₂) r, k_all r w = m then n_all r hex.choose
    else Classical.choice (nonempty_cod_of_isPartialElementary hf r m)
  have hvalM_k : ∀ r (w : BVar (Δ₁ ++ Δ₂) r), valM r (k_all r w) = n_all r w := fun r w ↦ by
    have hex : ∃ w' : BVar (Δ₁ ++ Δ₂) r, k_all r w' = k_all r w := ⟨w, rfl⟩
    dsimp only [valM]; rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hker_N hex.choose w hex.choose_spec
  refine ⟨valM, fun r u₁ ↦ ?_, hsatF n₁ valM hn₁_θ hvalM_k⟩
  have hk_eq : k_all r (BVar.inlAppend u₁) = (m₁_sub r u₁).val := by simp [k_all]
  rw [← hk_eq, hvalM_k]; simp [n_all]

/-- **Elementary Amalgamation Theorem**: if `A : ∀ s, Set (M s)` is a
sort-indexed subset of an `L`-structure `M` and `f : ∀ s, ↥(A s) → N s` is partial elementary into
an `L`-structure `N`, then there exist an `L`-structure `N'` in `Type (max u v w w₁ w₂)`, an
elementary extension `j : N ↪ₑ[L] N'`, and an elementary embedding `f' : M ↪ₑ[L] N'` extending `f`
(`∀ s (a : ↥(A s)), f' s a.1 = j s (f s a)`). -/
theorem exists_elementary_amalgamation
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    {A : ∀ s, Set (M s)} {f : ∀ s, ↥(A s) → N s} (hf : IsPartialElementary L f) :
    ∃ (N' : S → Type (max u v w w₁ w₂)) (inst' : L.MSStructure N')
      (j : @ElementaryEmbedding S L N N' _ inst')
      (f' : @ElementaryEmbedding S L M N' _ inst'),
      ∀ s (a : ↥(A s)), f' s a.val = j s (f s a) := by
  classical
  let β : S → Type (max w₁ w₂) := fun s ↦ N s ⊕ M s
  have hsat : (amalgBaseTheory (L := L) f).IsSatisfiable := by
    rw [MSTheory.isSatisfiable_iff_isFinitelySatisfiable]
    intro F hF
    obtain ⟨Δ₁, Δ₂, m₁, a₂, θ₀, hθ₀_M, _, hbuild⟩ := exists_amalg_step_formula f hf F []
    let θ_s : L.MSBoundedFormula (BVar Δ₂) (Δ₁ ++ []) :=
      θ₀.mapVars fun ⦃_⦄ x ↦ x.elim Sum.inl (fun u ↦ Sum.inr (BVar.inlAppend u))
    have hθ_ex_M : (θ_s.exs Δ₁).Realize (M := M) (fun r u₂ ↦ (a₂ r u₂).val) BVar.elimNil := by
      rw [MSBoundedFormula.realize_exs]
      refine ⟨fun r u ↦ (m₁ r u).val, ?_⟩
      rw [MSBoundedFormula.realize_mapVars]
      refine Eq.mp (congrArg₂ θ₀.Realize (funext fun _ ↦ funext fun _ ↦ rfl) ?_) hθ₀_M
      funext r u; simp
    have hθ_ex_N : (θ_s.exs Δ₁).Realize (M := N) (fun r u₂ ↦ f r (a₂ r u₂)) BVar.elimNil :=
      (hf (θ_s.exs Δ₁) a₂).mp hθ_ex_M
    rw [MSBoundedFormula.realize_exs] at hθ_ex_N
    obtain ⟨n₁, hn₁⟩ := hθ_ex_N
    rw [MSBoundedFormula.realize_mapVars] at hn₁
    have hn₁' : θ₀.Realize (M := N) (fun r u₂ ↦ f r (a₂ r u₂)) (fun ⦃r⦄ u ↦ n₁ r u) := by
      refine Eq.mp (congrArg₂ θ₀.Realize (funext fun _ ↦ funext fun _ ↦ rfl) ?_) hn₁
      funext r u; simp
    obtain ⟨valM, _, hmodF⟩ := hbuild n₁ hn₁'
    let _ : L[[β]].MSStructure N :=
      MSStructure.withConstants (L := L) (fun r ↦ Sum.elim id (valM r))
    exact MSTheory.isSatisfiable_of_models (L := L[[β]]) N fun χ hχ ↦ hmodF χ hχ (hF hχ)
  obtain ⟨N', inst'β, hN'⟩ := hsat
  obtain ⟨j, f', _, _, hcomm⟩ := extract_amalg_embeddings_of_models f inst'β hN'
  exact ⟨N', (L.lhomWithConstants β).reduct N', j, f', hcomm⟩


/-- Substructure convenience form of `exists_elementary_amalgamation` over `A : L.Substructure M`
and `f : A.Carrier ↪[L] N` when `f` is partial elementary. -/
theorem Substructure.exists_elementary_amalgamation
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N]
    (A : L.Substructure M) {f : A.Carrier ↪[L] N} (hf : IsPartialElementary L f) :
    ∃ (N' : S → Type (max u v w w₁ w₂)) (inst' : L.MSStructure N')
      (j : @ElementaryEmbedding S L N N' _ inst')
      (f' : @ElementaryEmbedding S L M N' _ inst'),
      ∀ s (a : A.Carrier s), f' s a.val = j s (f s a) :=
  MSLanguage.exists_elementary_amalgamation hf


end FirstOrder.MSLanguage

end ElementaryAmalgamation
