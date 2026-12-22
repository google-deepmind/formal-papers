module

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Closure Properties of Context-Free and Co-Context-Free Languages

This module establishes the closure theory of context-free languages (`Language.IsContextFree`) and
co-context-free languages (`Language.IsCoContextFree`) over arbitrary and finite alphabets:
derivation splitting across concatenations, Kleene algebra and homomorphic-image closure, closure
under post-first-delimiter word maps (`List.mapAfterFirstNone`), right-linear context-free grammars
for regular languages over finite alphabets, the Bar-Hillel–Perles–Shamir intersection theorem over
arbitrary alphabets, inverse-homomorphism closure over finite domain alphabets, and balanced-word
non-vacuity witnesses.

## Main declarations

* `ContextFreeGrammar.derives_append_iff_map_terminal`,
  `ContextFreeGrammar.derives_cons_iff_map_terminal`: splitting of terminal derivations.
* `Language.IsContextFree.zero`, `Language.IsContextFree.bot`, `Language.IsContextFree.one`,
  `Language.isContextFree_singleton`, `Language.IsContextFree.add`, `Language.IsContextFree.sup`,
  `Language.IsContextFree.mul`, `Language.IsContextFree.kstar`: basic languages and Kleene closure.
* `Language.IsContextFree.image_flatMap`, `Language.IsContextFree.map`: free-monoid homomorphic and
  letterwise image closure.
* `List.mapAfterFirstNone`, `List.mapAfterFirstNone_involutive`,
  `Language.IsContextFree.image_mapAfterFirstNone`,
  `Language.isContextFree_image_mapAfterFirstNone_iff`: post-first-delimiter word map and closure.
* `Language.IsRegular.isContextFree`, `Language.IsContextFree.inf_isRegular`,
  `Language.IsRegular.inf_isContextFree`: regular inclusion and Bar-Hillel intersection.
* `Language.IsContextFree.preimage_flatMap`: inverse-homomorphism closure over finite alphabets.
* `Language.IsCoContextFree`, `Language.IsRegular.isCoContextFree`, `Language.IsCoContextFree.inf`,
  `Language.IsCoContextFree.add_isRegular`, `Language.IsCoContextFree.sup_isRegular`,
  `Language.isCoContextFree_image_mapAfterFirstNone_iff`,
  `Language.IsCoContextFree.preimage_flatMap`: co-context-free languages and closure API.

## References

* Tara Macalister Brough, Marianne Johnson, Mark Kambites, Carl-Fredrik Nyberg-Brodda, *Free
  inverse monoids are co-context-free*, arXiv:2511.00566 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped Computability

/-! ### Context-free derivation splitting and parse-tree induction -/

namespace ContextFreeGrammar

section Splitting

variable {T : Type*} {g : ContextFreeGrammar T}

private lemma f2_app {α β : Type*} {R : α → β → Prop} {xs₁ xs₂ : List α} {ys : List β} :
    List.Forall₂ R (xs₁ ++ xs₂) ys ↔
      ∃ ys₁ ys₂, ys = ys₁ ++ ys₂ ∧ List.Forall₂ R xs₁ ys₁ ∧ List.Forall₂ R xs₂ ys₂ := by
  induction xs₁ generalizing ys with
  | nil => simp
  | cons _ _ ih =>
    refine ⟨fun h ↦ ?_, fun ⟨_, _, heq, h₁, h₂⟩ ↦ ?_⟩
    · cases h with | @cons _ y _ _ hxy hr =>
        obtain ⟨ys₁, ys₂, rfl, h₁, h₂⟩ := ih.mp hr; exact ⟨y :: ys₁, ys₂, rfl, .cons hxy h₁, h₂⟩
    · subst heq; cases h₁ with
      | @cons _ _ _ _ hxy hr => exact .cons hxy (ih.mpr ⟨_, _, rfl, hr, h₂⟩)

private lemma f2_one {α β : Type*} {R : α → β → Prop} {x : α} {ys : List β}
    (h : List.Forall₂ R [x] ys) : ∃ y, ys = [y] ∧ R x y := by
  cases h with | @cons _ y _ _ h₁ h₀ => cases h₀; exact ⟨y, rfl, h₁⟩

private lemma f2_two {α β : Type*} {R : α → β → Prop} {x₁ x₂ : α} {ys : List β}
    (h : List.Forall₂ R [x₁, x₂] ys) : ∃ y₁ y₂, ys = [y₁, y₂] ∧ R x₁ y₁ ∧ R x₂ y₂ := by
  cases h with
  | @cons _ y₁ _ _ h₁ hr => obtain ⟨y₂, rfl, h₂⟩ := f2_one hr; exact ⟨y₁, y₂, rfl, h₁, h₂⟩

private noncomputable def ruleFinset {NT : Type} (rules : List (ContextFreeRule T NT)) :
    Finset (ContextFreeRule T NT) := @List.toFinset _ (Classical.typeDecidableEq _) rules

private lemma mem_ruleFinset {NT : Type} {rules : List (ContextFreeRule T NT)}
    {r : ContextFreeRule T NT} : r ∈ ruleFinset rules ↔ r ∈ rules :=
  @List.mem_toFinset _ (Classical.typeDecidableEq _) (a := r) (l := rules)

private lemma produces_rule (g : ContextFreeGrammar T) {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) : g.Produces [.nonterminal r.input] r.output :=
  ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩

@[reducible]
private def SymMatch {N : Type*} (P : N → List T → Prop) : Symbol T N → List T → Prop
  | .terminal a, part => part = [a]
  | .nonterminal B, part => P B part

private lemma f2_term {N : Type*} {P : N → List T → Prop} {w : List T} {ps : List (List T)}
    (h : List.Forall₂ (SymMatch P) (w.map Symbol.terminal) ps) : ps.flatten = w := by
  induction w generalizing ps with
  | nil => cases h; rfl
  | cons a _ ih =>
    cases h with | @cons _ _ _ _ hp hr => subst hp; simpa using congrArg (a :: ·) (ih hr)

private lemma derives_chain_ind {P : g.NT → List T → Prop}
    (hstep : ∀ r ∈ g.rules, ∀ ps : List (List T),
      List.Forall₂ (SymMatch P) r.output ps → P r.input ps.flatten)
    {u : List (Symbol T g.NT)} {w : List T} (h : g.Derives u (w.map Symbol.terminal)) :
    ∃ ps : List (List T), List.Forall₂ (SymMatch P) u ps ∧ ps.flatten = w := by
  refine Relation.ReflTransGen.head_induction_on h ?_ ?_
  · clear h; refine ⟨w.map (· :: []), ?_, by induction w <;> simp_all⟩
    induction w with | nil => exact .nil | cons _ _ ih => exact .cons rfl ih
  · rintro _ _ ⟨r, hr, hrew⟩ - ⟨ps, hps, rfl⟩
    obtain ⟨p, q, rfl, rfl⟩ := ContextFreeRule.rewrites_iff.mp hrew
    rw [List.append_assoc] at hps ⊢
    obtain ⟨ps₁, ps₂₃, rfl, h₁, h₂₃⟩ := f2_app.mp hps
    obtain ⟨ps₂, ps₃, rfl, h₂, h₃⟩ := f2_app.mp h₂₃
    refine ⟨ps₁ ++ [ps₂.flatten] ++ ps₃, ?_, by simp [List.flatten_append, List.append_assoc]⟩
    rw [List.append_assoc]
    exact f2_app.mpr ⟨ps₁, [ps₂.flatten] ++ ps₃, rfl, h₁, .cons (hstep r hr ps₂ h₂) h₃⟩

private lemma derives_nt_ind {P : g.NT → List T → Prop}
    (hstep : ∀ r ∈ g.rules, ∀ ps : List (List T),
      List.Forall₂ (SymMatch P) r.output ps → P r.input ps.flatten)
    {A : g.NT} {w : List T} (h : g.Derives [.nonterminal A] (w.map Symbol.terminal)) : P A w := by
  obtain ⟨ps, hps, rfl⟩ := derives_chain_ind hstep h
  obtain ⟨_, rfl, hp⟩ := f2_one hps; simpa using hp

private lemma derives_of_f2 {u : List (Symbol T g.NT)} {ps : List (List T)}
    (h : List.Forall₂ (SymMatch fun B p ↦
      g.Derives [.nonterminal B] (p.map Symbol.terminal)) u ps) :
    g.Derives u (ps.flatten.map Symbol.terminal) := by
  induction h with
  | nil => exact .refl []
  | @cons s p u _ hs _ ih =>
    rw [List.flatten_cons, List.map_append]
    have hh : g.Derives [s] (p.map Symbol.terminal) := by
      cases s with | terminal => subst hs; exact .refl _ | nonterminal => exact hs
    exact (hh.append_right u).trans (ih.append_left (p.map Symbol.terminal))

private lemma derives_nt_rule {A : g.NT} {out : List (Symbol T g.NT)} (hr : ⟨A, out⟩ ∈ g.rules)
    {ps : List (List T)} {w : List T} (hw : ps.flatten = w)
    (hps : List.Forall₂ (SymMatch fun B p ↦ g.Derives [.nonterminal B] (p.map Symbol.terminal))
      out ps) : g.Derives [.nonterminal A] (w.map Symbol.terminal) := by
  subst hw; exact (g.produces_rule hr).trans_derives (derives_of_f2 hps)

private lemma derives_iff_f2 {u : List (Symbol T g.NT)} {w : List T} :
    g.Derives u (w.map Symbol.terminal) ↔
      ∃ ps : List (List T),
        List.Forall₂ (SymMatch fun B p ↦ g.Derives [.nonterminal B] (p.map Symbol.terminal)) u ps ∧
          ps.flatten = w :=
  ⟨derives_chain_ind fun _ hr _ hps ↦ derives_nt_rule hr rfl hps,
    fun ⟨_, hp, hw⟩ ↦ hw ▸ derives_of_f2 hp⟩

/-- A context-free grammar `g` derives `w.map Symbol.terminal` from `u ++ v` if and only if `w`
splits as `w₁ ++ w₂` with `u` deriving `w₁.map Symbol.terminal` and `v` deriving
`w₂.map Symbol.terminal`. -/
theorem derives_append_iff_map_terminal {u v : List (Symbol T g.NT)} {w : List T} :
    g.Derives (u ++ v) (w.map Symbol.terminal) ↔
      ∃ w₁ w₂ : List T, w = w₁ ++ w₂ ∧
        g.Derives u (w₁.map Symbol.terminal) ∧ g.Derives v (w₂.map Symbol.terminal) := by
  rw [derives_iff_f2]
  refine ⟨fun ⟨_, hps, hw⟩ ↦ ?_, fun ⟨w₁, w₂, hw, h₁, h₂⟩ ↦ ?_⟩
  · subst hw; obtain ⟨p₁, p₂, rfl, h₁, h₂⟩ := f2_app.mp hps
    exact ⟨p₁.flatten, p₂.flatten, List.flatten_append, derives_of_f2 h₁, derives_of_f2 h₂⟩
  · subst hw; obtain ⟨p₁, hp₁, rfl⟩ := derives_iff_f2.mp h₁
    obtain ⟨p₂, hp₂, rfl⟩ := derives_iff_f2.mp h₂
    exact ⟨p₁ ++ p₂, f2_app.mpr ⟨p₁, p₂, rfl, hp₁, hp₂⟩, List.flatten_append⟩

/-- A context-free grammar `g` derives `w.map Symbol.terminal` from `s :: u` if and only if `w`
splits as `w₁ ++ w₂` with `[s]` deriving `w₁.map Symbol.terminal` and `u` deriving
`w₂.map Symbol.terminal`. -/
theorem derives_cons_iff_map_terminal {s : Symbol T g.NT} {u : List (Symbol T g.NT)} {w : List T} :
    g.Derives (s :: u) (w.map Symbol.terminal) ↔
      ∃ w₁ w₂ : List T, w = w₁ ++ w₂ ∧
        g.Derives [s] (w₁.map Symbol.terminal) ∧ g.Derives u (w₂.map Symbol.terminal) := by
  simpa using derives_append_iff_map_terminal (g := g) (u := [s]) (v := u) (w := w)

private def mapSymNT {N₁ N₂ : Type*} (ι : N₁ → N₂) : Symbol T N₁ → Symbol T N₂
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (ι A)

private def mapRuleNT {N₁ N₂ : Type*} (ι : N₁ → N₂) (r : ContextFreeRule T N₁) :
    ContextFreeRule T N₂ := ⟨ι r.input, r.output.map (mapSymNT ι)⟩

private lemma derives_mapRuleNT {g₁ g₂ : ContextFreeGrammar T} (ι : g₁.NT → g₂.NT)
    (hsub : ∀ r ∈ g₁.rules, mapRuleNT ι r ∈ g₂.rules) {A : g₁.NT} {w : List T}
    (h : g₁.Derives [.nonterminal A] (w.map Symbol.terminal)) :
    g₂.Derives [.nonterminal (ι A)] (w.map Symbol.terminal) := by
  refine derives_nt_ind (g := g₁)
    (P := fun B u ↦ g₂.Derives [.nonterminal (ι B)] (u.map Symbol.terminal))
    (fun r hr _ hps ↦ derives_nt_rule (hsub r hr) rfl ?_) h
  rw [List.forall₂_map_left_iff]; exact hps.imp fun s _ hs ↦ by cases s <;> exact hs

private lemma derives_f2_mapSymNT {g₁ : ContextFreeGrammar T} {N₂ : Type*} {P : N₂ → List T → Prop}
    (ι : g₁.NT → N₂) (hP : ∀ B u, P (ι B) u → g₁.Derives [.nonterminal B] (u.map Symbol.terminal))
    {r : ContextFreeRule T g₁.NT} (hr : r ∈ g₁.rules) {ps : List (List T)}
    (hps : List.Forall₂ (SymMatch P) (r.output.map (mapSymNT ι)) ps) :
    g₁.Derives [.nonterminal r.input] (ps.flatten.map Symbol.terminal) := by
  rw [List.forall₂_map_left_iff] at hps
  exact derives_nt_rule hr rfl (hps.imp fun s u hs ↦ by
    cases s with | terminal => exact hs | nonterminal B => exact hP B u hs)

end Splitting

end ContextFreeGrammar

/-! ### Basic context-free languages and Kleene algebra closure -/

namespace Language

section Kleene

variable {T : Type*}

/-- The empty language `0` over any alphabet `T` is context-free. -/
protected theorem IsContextFree.zero : (0 : Language T).IsContextFree :=
  ⟨{ NT := Unit, initial := (), rules := ∅ },
    ContextFreeGrammar.language_eq_zero_of_forall_input_ne_initial (by simp)⟩

/-- The bottom language `⊥` over any alphabet `T` is context-free. -/
protected theorem IsContextFree.bot : (⊥ : Language T).IsContextFree := IsContextFree.zero

/-- The empty-word unit language `1 = {[]}` over any alphabet `T` is context-free. -/
protected theorem IsContextFree.one : (1 : Language T).IsContextFree := by
  let g : ContextFreeGrammar T := { NT := Unit, initial := (), rules := {⟨(), []⟩} }
  refine ⟨g, ext fun w ↦ ?_⟩; rw [ContextFreeGrammar.mem_language_iff, mem_one]
  refine ⟨ContextFreeGrammar.derives_nt_ind (P := fun _ u ↦ u = []) fun r hr _ hp ↦ ?_,
    fun h ↦ h ▸ (g.produces_rule (Finset.mem_singleton_self _)).single⟩
  rw [Finset.mem_singleton] at hr; subst hr; cases hp; rfl

/-- Every singleton language `{w}` over any alphabet `T` is context-free. -/
theorem isContextFree_singleton (w : List T) : ({w} : Language T).IsContextFree := by
  let g : ContextFreeGrammar T :=
    { NT := Unit, initial := (), rules := {⟨(), w.map Symbol.terminal⟩} }
  refine ⟨g, ext fun u ↦ ?_⟩
  change u ∈ g.language ↔ u = w; rw [ContextFreeGrammar.mem_language_iff]
  refine ⟨ContextFreeGrammar.derives_nt_ind (P := fun _ v ↦ v = w) fun r hr _ hp ↦ ?_,
    fun h ↦ h ▸ (g.produces_rule (Finset.mem_singleton_self _)).single⟩
  rw [Finset.mem_singleton] at hr; subst hr; exact ContextFreeGrammar.f2_term hp

/-- Context-free languages over any alphabet `T` are closed under binary union `+`. -/
protected theorem IsContextFree.add {L₁ L₂ : Language T}
    (h₁ : L₁.IsContextFree) (h₂ : L₂.IsContextFree) : (L₁ + L₂).IsContextFree := by
  rcases h₁ with ⟨g₁, rfl⟩; rcases h₂ with ⟨g₂, rfl⟩
  let ι₁ : g₁.NT → Option (g₁.NT ⊕ g₂.NT) := fun A ↦ some (.inl A)
  let ι₂ : g₂.NT → Option (g₁.NT ⊕ g₂.NT) := fun B ↦ some (.inr B)
  let r₁ : ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT)) := ⟨none, [.nonterminal (ι₁ g₁.initial)]⟩
  let r₂ : ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT)) := ⟨none, [.nonterminal (ι₂ g₂.initial)]⟩
  let g : ContextFreeGrammar T :=
    { NT := Option (g₁.NT ⊕ g₂.NT), initial := none
      rules := ContextFreeGrammar.ruleFinset
        (r₁ :: r₂ :: (g₁.rules.toList.map (ContextFreeGrammar.mapRuleNT ι₁) ++
          g₂.rules.toList.map (ContextFreeGrammar.mapRuleNT ι₂))) }
  refine ⟨g, ext fun w ↦ ?_⟩; rw [ContextFreeGrammar.mem_language_iff, mem_add]
  refine ⟨ContextFreeGrammar.derives_nt_ind (g := g)
    (P := fun X u ↦ match X with
      | none => u ∈ g₁.language ∨ u ∈ g₂.language
      | some (.inl A) => g₁.Derives [.nonterminal A] (u.map Symbol.terminal)
      | some (.inr B) => g₂.Derives [.nonterminal B] (u.map Symbol.terminal))
    fun r' hr' _ hps ↦ ?_, ?_⟩
  · rw [ContextFreeGrammar.mem_ruleFinset] at hr'
    simp only [r₁, r₂, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList] at hr'
    rcases hr' with rfl | rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · obtain ⟨_, rfl, hu⟩ := ContextFreeGrammar.f2_one hps; simpa using Or.inl hu
    · obtain ⟨_, rfl, hu⟩ := ContextFreeGrammar.f2_one hps; simpa using Or.inr hu
    · exact ContextFreeGrammar.derives_f2_mapSymNT ι₁ (fun _ _ ↦ id) hr hps
    · exact ContextFreeGrammar.derives_f2_mapSymNT ι₂ (fun _ _ ↦ id) hr hps
  · rintro (hw₁ | hw₂)
    · exact (g.produces_rule (ContextFreeGrammar.mem_ruleFinset.mpr
        List.mem_cons_self)).trans_derives (ContextFreeGrammar.derives_mapRuleNT (g₂ := g) ι₁
          (fun _ hr ↦ ContextFreeGrammar.mem_ruleFinset.mpr (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_map_of_mem (Finset.mem_toList.mpr hr)))))) hw₁)
    · exact (g.produces_rule (ContextFreeGrammar.mem_ruleFinset.mpr
        (List.mem_cons_of_mem _ List.mem_cons_self))).trans_derives
        (ContextFreeGrammar.derives_mapRuleNT (g₂ := g) ι₂ (fun _ hr ↦
          ContextFreeGrammar.mem_ruleFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr hr)))))) hw₂)

/-- Context-free languages over any alphabet `T` are closed under binary supremum `⊔`. -/
protected theorem IsContextFree.sup {L₁ L₂ : Language T}
    (h₁ : L₁.IsContextFree) (h₂ : L₂.IsContextFree) : (L₁ ⊔ L₂).IsContextFree := h₁.add h₂

/-- Context-free languages over any alphabet `T` are closed under concatenation `*`. -/
protected theorem IsContextFree.mul {L₁ L₂ : Language T}
    (h₁ : L₁.IsContextFree) (h₂ : L₂.IsContextFree) : (L₁ * L₂).IsContextFree := by
  rcases h₁ with ⟨g₁, rfl⟩; rcases h₂ with ⟨g₂, rfl⟩
  let ι₁ : g₁.NT → Option (g₁.NT ⊕ g₂.NT) := fun A ↦ some (.inl A)
  let ι₂ : g₂.NT → Option (g₁.NT ⊕ g₂.NT) := fun B ↦ some (.inr B)
  let r₀ : ContextFreeRule T (Option (g₁.NT ⊕ g₂.NT)) :=
    ⟨none, [.nonterminal (ι₁ g₁.initial), .nonterminal (ι₂ g₂.initial)]⟩
  let g : ContextFreeGrammar T :=
    { NT := Option (g₁.NT ⊕ g₂.NT), initial := none
      rules := ContextFreeGrammar.ruleFinset
        (r₀ :: (g₁.rules.toList.map (ContextFreeGrammar.mapRuleNT ι₁) ++
          g₂.rules.toList.map (ContextFreeGrammar.mapRuleNT ι₂))) }
  refine ⟨g, ext fun w ↦ ?_⟩; rw [ContextFreeGrammar.mem_language_iff, mem_mul]
  refine ⟨ContextFreeGrammar.derives_nt_ind (g := g)
    (P := fun X u ↦ match X with
      | none => ∃ a ∈ g₁.language, ∃ b ∈ g₂.language, a ++ b = u
      | some (.inl A) => g₁.Derives [.nonterminal A] (u.map Symbol.terminal)
      | some (.inr B) => g₂.Derives [.nonterminal B] (u.map Symbol.terminal))
    fun r' hr' _ hps ↦ ?_, ?_⟩
  · rw [ContextFreeGrammar.mem_ruleFinset] at hr'
    simp only [r₀, List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList] at hr'
    rcases hr' with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := ContextFreeGrammar.f2_two hps
      exact ⟨w₁, hw₁, w₂, hw₂, by simp⟩
    · exact ContextFreeGrammar.derives_f2_mapSymNT ι₁ (fun _ _ ↦ id) hr hps
    · exact ContextFreeGrammar.derives_f2_mapSymNT ι₂ (fun _ _ ↦ id) hr hps
  · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    refine ContextFreeGrammar.derives_nt_rule (g := g)
      (ContextFreeGrammar.mem_ruleFinset.mpr List.mem_cons_self) (ps := [w₁, w₂]) (by simp)
      (.cons ?_ (.cons ?_ .nil))
    · exact ContextFreeGrammar.derives_mapRuleNT (g₂ := g) ι₁ (fun _ hr ↦
        ContextFreeGrammar.mem_ruleFinset.mpr (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hr))))) hw₁
    · exact ContextFreeGrammar.derives_mapRuleNT (g₂ := g) ι₂ (fun _ hr ↦
        ContextFreeGrammar.mem_ruleFinset.mpr (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr hr))))) hw₂

/-- Context-free languages over any alphabet `T` are closed under Kleene star `∗`. -/
protected theorem IsContextFree.kstar {L : Language T} (h : L.IsContextFree) :
    L∗.IsContextFree := by
  rcases h with ⟨g₀, rfl⟩
  let rNil : ContextFreeRule T (Option g₀.NT) := ⟨none, []⟩
  let rStep : ContextFreeRule T (Option g₀.NT) :=
    ⟨none, [.nonterminal (some g₀.initial), .nonterminal none]⟩
  let g : ContextFreeGrammar T :=
    { NT := Option g₀.NT, initial := none
      rules := ContextFreeGrammar.ruleFinset
        (rNil :: rStep :: g₀.rules.toList.map (ContextFreeGrammar.mapRuleNT some)) }
  have hsub : ∀ r ∈ g₀.rules, ContextFreeGrammar.mapRuleNT some r ∈ g.rules := fun _ hr ↦
    ContextFreeGrammar.mem_ruleFinset.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (Finset.mem_toList.mpr hr))))
  refine ⟨g, ext fun w ↦ ?_⟩; rw [ContextFreeGrammar.mem_language_iff]
  refine ⟨ContextFreeGrammar.derives_nt_ind (g := g)
    (P := fun X u ↦ match X with
      | none => u ∈ g₀.language∗
      | some A => g₀.Derives [.nonterminal A] (u.map Symbol.terminal))
    fun r' hr' _ hps ↦ ?_, ?_⟩
  · rw [ContextFreeGrammar.mem_ruleFinset] at hr'
    simp only [rNil, rStep, List.mem_cons, List.mem_map, Finset.mem_toList] at hr'
    rcases hr' with rfl | rfl | ⟨r, hr, rfl⟩
    · cases hps; exact nil_mem_kstar _
    · obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := ContextFreeGrammar.f2_two hps
      obtain ⟨S, rfl, hS⟩ := mem_kstar.mp hw₂
      simpa using ⟨w₁ :: S, rfl, List.forall_mem_cons.mpr ⟨hw₁, hS⟩⟩
    · exact ContextFreeGrammar.derives_f2_mapSymNT some (fun _ _ ↦ id) hr hps
  · rintro ⟨S, rfl, hS⟩; induction S with
    | nil =>
      exact (g.produces_rule (ContextFreeGrammar.mem_ruleFinset.mpr List.mem_cons_self)).single
    | cons u S ih =>
      obtain ⟨hu, hS'⟩ := List.forall_mem_cons.mp hS
      exact ContextFreeGrammar.derives_nt_rule (g := g)
        (ContextFreeGrammar.mem_ruleFinset.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
        (ps := [u, S.flatten]) (by simp)
        (.cons (ContextFreeGrammar.derives_mapRuleNT (g₂ := g) some hsub hu) (.cons (ih hS') .nil))

end Kleene

/-! ### Homomorphic and letterwise images -/

section Homomorphism

private def substSymFM {T₁ T₂ N : Type*} (f : T₁ → List T₂) : Symbol T₁ N → List (Symbol T₂ N)
  | .terminal a => (f a).map Symbol.terminal
  | .nonterminal A => [.nonterminal A]

private lemma image_flatMap_back {T₁ T₂ : Type*} (f : T₁ → List T₂) (g : ContextFreeGrammar T₁)
    (u : List (Symbol T₁ g.NT)) (ps : List (List T₂))
    (hps : List.Forall₂ (ContextFreeGrammar.SymMatch fun B p ↦
      ∃ w : List T₁, g.Derives [.nonterminal B] (w.map Symbol.terminal) ∧ w.flatMap f = p)
      (u.flatMap (substSymFM f)) ps) :
    ∃ w : List T₁, g.Derives u (w.map Symbol.terminal) ∧ w.flatMap f = ps.flatten := by
  induction u generalizing ps with
  | nil => cases hps; exact ⟨[], .refl [], rfl⟩
  | cons s _ ih =>
    rw [List.flatMap_cons] at hps
    obtain ⟨ps₁, ps₂, rfl, hps₁, hps₂⟩ := ContextFreeGrammar.f2_app.mp hps
    obtain ⟨w₂, hw₂, hfl₂⟩ := ih ps₂ hps₂
    cases s with
    | terminal a =>
      have hterm : ps₁.flatten = f a := ContextFreeGrammar.f2_term hps₁
      exact ⟨a :: w₂, ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
        ⟨[a], w₂, rfl, .refl _, hw₂⟩, by simp [List.flatten_append, hterm, hfl₂]⟩
    | nonterminal B =>
      obtain ⟨_, rfl, w₁, hw₁, rfl⟩ := ContextFreeGrammar.f2_one hps₁
      exact ⟨w₁ ++ w₂, ContextFreeGrammar.derives_append_iff_map_terminal.mpr
        ⟨w₁, w₂, rfl, hw₁, hw₂⟩, by simp [hfl₂]⟩

/-- Context-free languages are closed under free-monoid homomorphic images `List.flatMap f '' L`
between arbitrary alphabets `T₁` and `T₂`. -/
theorem IsContextFree.image_flatMap {T₁ T₂ : Type*} (f : T₁ → List T₂) {L : Language T₁}
    (h : L.IsContextFree) : IsContextFree (List.flatMap f '' L) := by
  rcases h with ⟨g, rfl⟩
  let g' : ContextFreeGrammar T₂ :=
    { NT := g.NT, initial := g.initial
      rules := ContextFreeGrammar.ruleFinset
        (g.rules.toList.map fun r ↦ ⟨r.input, r.output.flatMap (substSymFM f)⟩) }
  have hmem : ∀ r', r' ∈ g'.rules ↔
      ∃ r ∈ g.rules, ⟨r.input, r.output.flatMap (substSymFM f)⟩ = r' := by
    intro r'; rw [ContextFreeGrammar.mem_ruleFinset]; simp
  refine ⟨g', ext fun z ↦ ?_⟩
  change g'.Derives [.nonterminal g.initial] (z.map Symbol.terminal) ↔
    ∃ w ∈ g.language, w.flatMap f = z
  refine ⟨ContextFreeGrammar.derives_nt_ind (g := g')
    (P := fun A u ↦ ∃ w : List T₁,
      g.Derives [.nonterminal A] (w.map Symbol.terminal) ∧ w.flatMap f = u)
    fun r' hr' ps hps ↦ ?_, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := (hmem r').mp hr'
    obtain ⟨w, hw, hfl⟩ := image_flatMap_back f g r.output ps hps
    exact ⟨w, (g.produces_rule hr).trans_derives hw, hfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ContextFreeGrammar.derives_nt_ind (g := g)
      (P := fun A u ↦ g'.Derives [.nonterminal A] ((u.flatMap f).map Symbol.terminal))
      (fun r hr ps hps ↦ ?_) hw
    refine (g'.produces_rule ((hmem _).mpr ⟨r, hr, rfl⟩)).trans_derives ?_
    suffices hfwd : ∀ (out : List (Symbol T₁ g.NT)) (qs : List (List T₁)),
        List.Forall₂ (ContextFreeGrammar.SymMatch fun A u ↦
          g'.Derives [.nonterminal A] ((u.flatMap f).map Symbol.terminal)) out qs →
        g'.Derives (out.flatMap (substSymFM f)) ((qs.flatten.flatMap f).map Symbol.terminal) from
      hfwd r.output ps hps
    intro out qs hqs; induction hqs with
    | nil => exact .refl []
    | @cons s _ _ _ hs _ ih =>
      rw [List.flatMap_cons, List.flatten_cons, List.flatMap_append]
      refine ContextFreeGrammar.derives_append_iff_map_terminal.mpr ⟨_, _, rfl, ?_, ih⟩
      cases s with
      | terminal a => subst hs; simpa [substSymFM] using .refl _
      | nonterminal _ => exact hs

/-- Context-free languages are closed under letterwise maps `Language.map f`. -/
protected theorem IsContextFree.map {T₁ T₂ : Type*} (f : T₁ → T₂) {L : Language T₁}
    (h : L.IsContextFree) : (L.map f).IsContextFree := by
  have hfl : ∀ w : List T₁, w.flatMap (fun a ↦ [f a]) = w.map f := fun w ↦ by
    induction w <;> simp_all
  have heq : L.map f = (List.flatMap (fun a ↦ [f a]) '' L : Language T₂) := by
    ext z; change (∃ w : List T₁, w ∈ L ∧ w.map f = z) ↔
      ∃ w : List T₁, w ∈ L ∧ w.flatMap (fun a ↦ [f a]) = z; simp [hfl]
  exact heq ▸ h.image_flatMap (fun a ↦ [f a])

end Homomorphism

end Language

/-! ### Post-first-delimiter word transformation `List.mapAfterFirstNone` -/

namespace List

/-- Apply `f : T → T` to every `some` entry strictly after the first occurrence of `none`, leaving
all entries up to and including the first `none` (and any subsequent `none` delimiters)
unchanged. -/
def mapAfterFirstNone {T : Type*} (f : T → T) : List (Option T) → List (Option T)
  | [] => []
  | none :: w => none :: w.map (Option.map f)
  | some a :: w => some a :: mapAfterFirstNone f w

/-- Equation unfolding lemma for `List.mapAfterFirstNone`. -/
theorem mapAfterFirstNone_def {T : Type*} (f : T → T) (w : List (Option T)) :
    mapAfterFirstNone f w =
      match w with
      | [] => []
      | none :: w => none :: w.map (Option.map f)
      | some a :: w => some a :: mapAfterFirstNone f w := by
  cases w with | nil => rfl | cons o _ => cases o <;> rfl

@[simp, grind =]
theorem mapAfterFirstNone_nil {T : Type*} (f : T → T) :
    mapAfterFirstNone f ([] : List (Option T)) = [] := rfl

@[simp, grind =]
theorem mapAfterFirstNone_cons_none {T : Type*} (f : T → T) (w : List (Option T)) :
    mapAfterFirstNone f (none :: w) = none :: w.map (Option.map f) := rfl

@[simp, grind =]
theorem mapAfterFirstNone_cons_some {T : Type*} (f : T → T) (a : T) (w : List (Option T)) :
    mapAfterFirstNone f (some a :: w) = some a :: mapAfterFirstNone f w := rfl

/-- If `none ∉ w`, then `List.mapAfterFirstNone f w` leaves `w` unchanged. -/
theorem mapAfterFirstNone_eq_self_of_none_notMem {T : Type*} (f : T → T) {w : List (Option T)}
    (hw : none ∉ w) : mapAfterFirstNone f w = w := by
  induction w with
  | nil => rfl
  | cons o _ ih => cases o with
    | none => exact False.elim (hw mem_cons_self)
    | some _ => simp [ih fun h ↦ hw (mem_cons_of_mem _ h)]

@[simp, grind =]
theorem mapAfterFirstNone_map_some {T : Type*} (f : T → T) (u : List T) :
    mapAfterFirstNone f (u.map some) = u.map some :=
  mapAfterFirstNone_eq_self_of_none_notMem f (by simp)

/-- If `none ∉ u`, then `List.mapAfterFirstNone f` passes untouched across the prefix `u`. -/
theorem mapAfterFirstNone_append_of_none_notMem {T : Type*} (f : T → T) {u : List (Option T)}
    (hu : none ∉ u) (v : List (Option T)) :
    mapAfterFirstNone f (u ++ v) = u ++ mapAfterFirstNone f v := by
  induction u with
  | nil => rfl
  | cons o _ ih => cases o with
    | none => exact False.elim (hu mem_cons_self)
    | some _ => simp [ih fun h ↦ hu (mem_cons_of_mem _ h)]

/-- If `none ∈ u`, then `List.mapAfterFirstNone f (u ++ v)` transforms `u` via
`mapAfterFirstNone f` and maps the entire suffix `v` via `Option.map f`. -/
theorem mapAfterFirstNone_append_of_none_mem {T : Type*} (f : T → T) {u : List (Option T)}
    (hu : none ∈ u) (v : List (Option T)) :
    mapAfterFirstNone f (u ++ v) = mapAfterFirstNone f u ++ v.map (Option.map f) := by
  induction u with
  | nil => cases hu
  | cons o _ ih => cases o with
    | none => simp
    | some _ => simp [ih ((mem_cons.mp hu).resolve_left (by simp))]

/-- If `none ∉ u`, then `List.mapAfterFirstNone f (u ++ none :: v)` fixes `u ++ [none]` and applies
`Option.map f` across `v`. -/
theorem mapAfterFirstNone_append_none_append {T : Type*} (f : T → T) {u : List (Option T)}
    (hu : none ∉ u) (v : List (Option T)) :
    mapAfterFirstNone f (u ++ none :: v) = u ++ none :: v.map (Option.map f) := by
  rw [mapAfterFirstNone_append_of_none_notMem f hu, mapAfterFirstNone_cons_none]

@[simp, grind =]
theorem mapAfterFirstNone_map_some_append_none_append {T : Type*} (f : T → T) (u : List T)
    (v : List (Option T)) :
    mapAfterFirstNone f (u.map some ++ none :: v) = u.map some ++ none :: v.map (Option.map f) :=
  mapAfterFirstNone_append_none_append f (by simp) v

@[simp, grind =]
theorem none_mem_mapAfterFirstNone_iff {T : Type*} (f : T → T) (w : List (Option T)) :
    none ∈ mapAfterFirstNone f w ↔ none ∈ w := by
  induction w with | nil => simp | cons o _ ih => cases o <;> simp [ih]

/-- When `f : T → T` is an involution, `List.mapAfterFirstNone f` is an involution on
`List (Option T)`. -/
theorem mapAfterFirstNone_involutive {T : Type*} {f : T → T} (hf : Function.Involutive f) :
    Function.Involutive (mapAfterFirstNone f) := by
  have hopt : ∀ o : Option T, Option.map f (Option.map f o) = o := by rintro (_ | a) <;> simp [hf _]
  intro w; induction w with
  | nil => rfl
  | cons o _ ih => cases o with | none => simp [Function.comp_def, hopt] | some _ => simp [ih]

end List

/-! ### Three-mode context-free grammar for `List.mapAfterFirstNone` -/

namespace Language

section MapAfterFirstNone

private inductive DelimMode : Type | noHash | firstHash | postHash deriving DecidableEq

private def isTermNone {T N : Type*} : Symbol (Option T) N → Bool
  | .terminal none => true | _ => false

private def symNo {T N : Type*} :
    Symbol (Option T) N → Symbol (Option T) (Option (N × DelimMode))
  | .terminal o => .terminal o | .nonterminal B => .nonterminal (some (B, .noHash))

private def symPost {T N : Type*} (f : T → T) :
    Symbol (Option T) N → Symbol (Option T) (Option (N × DelimMode))
  | .terminal o => .terminal (o.map f) | .nonterminal B => .nonterminal (some (B, .postHash))

private def firstOuts {T N : Type*} (f : T → T) :
    List (Symbol (Option T) N) → List (List (Symbol (Option T) (Option (N × DelimMode))))
  | [] => []
  | .terminal none :: rest => [.terminal none :: rest.map (symPost f)]
  | .terminal (some a) :: rest => (firstOuts f rest).map (.terminal (some a) :: ·)
  | .nonterminal B :: rest =>
    (.nonterminal (some (B, .firstHash)) :: rest.map (symPost f)) ::
      (firstOuts f rest).map (.nonterminal (some (B, .noHash)) :: ·)

private def DelimInv {T : Type*} (f : T → T) (g : ContextFreeGrammar (Option T)) :
    Option (g.NT × DelimMode) → List (Option T) → Prop
  | none, u => ∃ w ∈ g.language, List.mapAfterFirstNone f w = u
  | some (A, .postHash), u =>
    ∃ w : List (Option T),
      g.Derives [.nonterminal A] (w.map Symbol.terminal) ∧ u = w.map (Option.map f)
  | some (A, .noHash), u => g.Derives [.nonterminal A] (u.map Symbol.terminal) ∧ none ∉ u
  | some (A, .firstHash), u =>
    ∃ w : List (Option T), g.Derives [.nonterminal A] (w.map Symbol.terminal) ∧
      none ∈ w ∧ List.mapAfterFirstNone f w = u

private lemma delim_post_back {T : Type*} (f : T → T) (g : ContextFreeGrammar (Option T))
    (u : List (Symbol (Option T) g.NT)) (ps : List (List (Option T)))
    (hps : List.Forall₂ (ContextFreeGrammar.SymMatch (DelimInv f g)) (u.map (symPost f)) ps) :
    ∃ w : List (Option T), g.Derives u (w.map Symbol.terminal) ∧
      ps.flatten = w.map (Option.map f) := by
  induction u generalizing ps with
  | nil => cases hps; exact ⟨[], .refl [], rfl⟩
  | cons s _ ih =>
    cases hps with | @cons _ _ _ ps' hp hrest =>
      obtain ⟨w₂, hw₂, hfl₂⟩ := ih ps' hrest
      cases s with
      | terminal o =>
        subst hp; exact ⟨o :: w₂, ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
          ⟨[o], w₂, rfl, .refl _, hw₂⟩, by simp [hfl₂]⟩
      | nonterminal _ =>
        obtain ⟨w₁, hw₁, rfl⟩ := hp
        exact ⟨w₁ ++ w₂, ContextFreeGrammar.derives_append_iff_map_terminal.mpr
          ⟨w₁, w₂, rfl, hw₁, hw₂⟩, by simp [hfl₂]⟩

private lemma delim_no_back {T : Type*} (f : T → T) (g : ContextFreeGrammar (Option T))
    (u : List (Symbol (Option T) g.NT)) (hno : ∀ x ∈ u, ¬isTermNone x = true)
    (ps : List (List (Option T)))
    (hps : List.Forall₂ (ContextFreeGrammar.SymMatch (DelimInv f g)) (u.map symNo) ps) :
    g.Derives u (ps.flatten.map Symbol.terminal) ∧ none ∉ ps.flatten := by
  induction u generalizing ps with
  | nil => cases hps; exact ⟨.refl [], by simp⟩
  | cons s _ ih =>
    cases hps with | @cons _ p _ ps' hp hrest =>
      obtain ⟨hw₂, hnot₂⟩ := ih (fun x hx ↦ hno x (List.mem_cons_of_mem _ hx)) ps' hrest
      cases s with
      | terminal o =>
        subst hp
        have ho : o ≠ none := fun h ↦ by
          subst h; exact hno (.terminal none) List.mem_cons_self rfl
        exact ⟨ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
          ⟨[o], ps'.flatten, rfl, .refl _, hw₂⟩, by simp [ho.symm, hnot₂]⟩
      | nonterminal _ =>
        exact ⟨ContextFreeGrammar.derives_append_iff_map_terminal.mpr
          ⟨p, ps'.flatten, rfl, hp.1, hw₂⟩, by simp [hp.2, hnot₂]⟩

private lemma delim_first_back {T : Type*} (f : T → T) (g : ContextFreeGrammar (Option T))
    (u : List (Symbol (Option T) g.NT)) (o : List (Symbol (Option T) (Option (g.NT × DelimMode))))
    (ho : o ∈ firstOuts f u) (ps : List (List (Option T)))
    (hps : List.Forall₂ (ContextFreeGrammar.SymMatch (DelimInv f g)) o ps) :
    ∃ w : List (Option T), g.Derives u (w.map Symbol.terminal) ∧
      none ∈ w ∧ List.mapAfterFirstNone f w = ps.flatten := by
  induction u generalizing o ps with
  | nil => simp [firstOuts] at ho
  | cons s rest ih =>
    cases s with
    | terminal opt =>
      cases opt with
      | none =>
        simp only [firstOuts, List.mem_singleton] at ho; subst ho
        cases hps with | @cons _ _ _ ps' hp hrest =>
          subst hp; obtain ⟨w₂, hw₂, hfl₂⟩ := delim_post_back f g rest ps' hrest
          exact ⟨none :: w₂, ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
            ⟨[none], w₂, rfl, .refl _, hw₂⟩, List.mem_cons_self, by simp [hfl₂]⟩
      | some a =>
        simp only [firstOuts, List.mem_map] at ho; obtain ⟨o', ho', rfl⟩ := ho
        cases hps with | @cons _ _ _ ps' hp hrest =>
          subst hp; obtain ⟨w₂, hw₂, hnone₂, hfl₂⟩ := ih o' ho' ps' hrest
          exact ⟨some a :: w₂, ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
            ⟨[some a], w₂, rfl, .refl _, hw₂⟩, List.mem_cons_of_mem _ hnone₂, by simp [hfl₂]⟩
    | nonterminal _ =>
      simp only [firstOuts, List.mem_cons, List.mem_map] at ho
      rcases ho with rfl | ⟨o', ho', rfl⟩
      · cases hps with | @cons _ _ _ ps' hp hrest =>
          obtain ⟨w₁, hw₁, hnone₁, hfl₁⟩ := hp
          obtain ⟨w₂, hw₂, hfl₂⟩ := delim_post_back f g rest ps' hrest
          exact ⟨w₁ ++ w₂, ContextFreeGrammar.derives_append_iff_map_terminal.mpr
            ⟨w₁, w₂, rfl, hw₁, hw₂⟩, List.mem_append_left _ hnone₁,
            by rw [List.flatten_cons, List.mapAfterFirstNone_append_of_none_mem f hnone₁,
              hfl₁, hfl₂]⟩
      · cases hps with | @cons _ p _ ps' hp hrest =>
          obtain ⟨w₂, hw₂, hnone₂, hfl₂⟩ := ih o' ho' ps' hrest
          exact ⟨p ++ w₂, ContextFreeGrammar.derives_append_iff_map_terminal.mpr
            ⟨p, w₂, rfl, hp.1, hw₂⟩, List.mem_append_right _ hnone₂,
            by rw [List.flatten_cons, List.mapAfterFirstNone_append_of_none_notMem f hp.2, hfl₂]⟩

/-- Context-free languages over `Option T` are closed under applying `List.mapAfterFirstNone f`
for any map `f : T → T`. -/
theorem IsContextFree.image_mapAfterFirstNone {T : Type*} (f : T → T) {L : Language (Option T)}
    (h : L.IsContextFree) : IsContextFree (List.mapAfterFirstNone f '' L) := by
  rcases h with ⟨g, rfl⟩
  let rStartNo : ContextFreeRule (Option T) (Option (g.NT × DelimMode)) :=
    ⟨none, [.nonterminal (some (g.initial, .noHash))]⟩
  let rStartFirst : ContextFreeRule (Option T) (Option (g.NT × DelimMode)) :=
    ⟨none, [.nonterminal (some (g.initial, .firstHash))]⟩
  let postRules := g.rules.toList.map fun r ↦
    (⟨some (r.input, .postHash), r.output.map (symPost f)⟩ :
      ContextFreeRule (Option T) (Option (g.NT × DelimMode)))
  let noRules := (g.rules.toList.filter fun r ↦ !(r.output.any isTermNone)).map fun r ↦
    (⟨some (r.input, .noHash), r.output.map symNo⟩ :
      ContextFreeRule (Option T) (Option (g.NT × DelimMode)))
  let firstRules := g.rules.toList.flatMap fun r ↦ (firstOuts f r.output).map fun out ↦
    (⟨some (r.input, .firstHash), out⟩ : ContextFreeRule (Option T) (Option (g.NT × DelimMode)))
  let g' : ContextFreeGrammar (Option T) :=
    { NT := Option (g.NT × DelimMode), initial := none
      rules := ContextFreeGrammar.ruleFinset
        (rStartNo :: rStartFirst :: (postRules ++ noRules ++ firstRules)) }
  refine ⟨g', ext fun z ↦ ?_⟩
  change g'.Derives [.nonterminal none] (z.map Symbol.terminal) ↔
    ∃ w ∈ g.language, List.mapAfterFirstNone f w = z
  refine ⟨ContextFreeGrammar.derives_nt_ind (g := g') (P := DelimInv f g)
    fun r' hr' ps hps ↦ ?_, ?_⟩
  · rw [ContextFreeGrammar.mem_ruleFinset] at hr'; simp only [List.mem_cons, List.mem_append] at hr'
    rcases hr' with rfl | rfl | ((hr' | hr') | hr')
    · obtain ⟨u, rfl, hu⟩ := ContextFreeGrammar.f2_one hps
      simpa using ⟨u, hu.1, List.mapAfterFirstNone_eq_self_of_none_notMem f hu.2⟩
    · obtain ⟨_, rfl, w, hw, -, hm⟩ := ContextFreeGrammar.f2_one hps; simpa using ⟨w, hw, hm⟩
    · simp only [postRules, List.mem_map, Finset.mem_toList] at hr'
      obtain ⟨r, hr, rfl⟩ := hr'; obtain ⟨w, hw, hfl⟩ := delim_post_back f g r.output ps hps
      exact ⟨w, (g.produces_rule hr).trans_derives hw, hfl⟩
    · simp only [noRules, List.mem_map, List.mem_filter, Finset.mem_toList,
        Bool.not_eq_true', List.any_eq_false] at hr'
      obtain ⟨r, ⟨hr, hno⟩, rfl⟩ := hr'
      obtain ⟨hw, hnot⟩ := delim_no_back f g r.output (by simpa using hno) ps hps
      exact ⟨(g.produces_rule hr).trans_derives hw, hnot⟩
    · simp only [firstRules, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hr'
      obtain ⟨r, hr, out, hout, rfl⟩ := hr'
      obtain ⟨w, hw, hnone, hfl⟩ := delim_first_back f g r.output out hout ps hps
      exact ⟨w, (g.produces_rule hr).trans_derives hw, hnone, hfl⟩
  · rintro ⟨w, hw, rfl⟩
    let Fwd (A : g.NT) (u : List (Option T)) : Prop :=
      g'.Derives [.nonterminal (some (A, .postHash))]
          ((u.map (Option.map f)).map Symbol.terminal) ∧
        (none ∉ u → g'.Derives [.nonterminal (some (A, .noHash))] (u.map Symbol.terminal)) ∧
        (none ∈ u → g'.Derives [.nonterminal (some (A, .firstHash))]
          ((List.mapAfterFirstNone f u).map Symbol.terminal))
    have hmodes := ContextFreeGrammar.derives_nt_ind (g := g) (P := Fwd)
      (fun r hr ps hps ↦ ?_) hw
    · by_cases hnone : none ∈ w
      · exact (g'.produces_rule (ContextFreeGrammar.mem_ruleFinset.mpr
          (List.mem_cons_of_mem _ List.mem_cons_self))).trans_derives (hmodes.2.2 hnone)
      · rw [List.mapAfterFirstNone_eq_self_of_none_notMem f hnone]
        exact (g'.produces_rule (ContextFreeGrammar.mem_ruleFinset.mpr
          List.mem_cons_self)).trans_derives (hmodes.2.1 hnone)
    · have hpost : ∀ (u : List (Symbol (Option T) g.NT)) (qs : List (List (Option T))),
          List.Forall₂ (ContextFreeGrammar.SymMatch Fwd) u qs →
          g'.Derives (u.map (symPost f)) ((qs.flatten.map (Option.map f)).map Symbol.terminal) := by
        intro u qs hqs; induction hqs with
        | nil => exact .refl []
        | @cons s _ _ _ hs _ ih =>
          rw [List.map_cons, List.flatten_cons, List.map_append]
          refine ContextFreeGrammar.derives_cons_iff_map_terminal.mpr ⟨_, _, rfl, ?_, ih⟩
          cases s with | terminal => subst hs; exact .refl _ | nonterminal => exact hs.1
      refine ⟨?_, fun hnot ↦ ?_, fun hmemNone ↦ ?_⟩
      · exact (g'.produces_rule (ContextFreeGrammar.mem_ruleFinset.mpr (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map_of_mem (Finset.mem_toList.mpr hr)))))))).trans_derives
          (hpost r.output ps hps)
      · suffices hno : ∀ (u : List (Symbol (Option T) g.NT)) (qs : List (List (Option T))),
            List.Forall₂ (ContextFreeGrammar.SymMatch Fwd) u qs → none ∉ qs.flatten →
            !(u.any isTermNone) = true ∧
              g'.Derives (u.map symNo) (qs.flatten.map Symbol.terminal) by
          obtain ⟨hnoT, hderN⟩ := hno r.output ps hps hnot
          exact (g'.produces_rule (ContextFreeGrammar.mem_ruleFinset.mpr (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨Finset.mem_toList.mpr hr, hnoT⟩,
                rfl⟩))))))).trans_derives hderN
        intro u qs hqs; induction hqs with
        | nil => intro _; exact ⟨rfl, .refl []⟩
        | @cons s p _ _ hs _ ih =>
          intro hnf; rw [List.flatten_cons] at hnf
          have hn₁ : none ∉ p := fun h ↦ hnf (List.mem_append_left _ h)
          obtain ⟨hno₂, hder₂⟩ := ih fun h ↦ hnf (List.mem_append_right _ h)
          cases s with
          | terminal opt =>
            subst hs
            have ho : isTermNone (N := g.NT) (.terminal opt) = false := by
              cases opt with | none => exact False.elim (hn₁ List.mem_cons_self) | some _ => rfl
            exact ⟨by simpa [List.any_cons, ho] using hno₂,
              ContextFreeGrammar.derives_cons_iff_map_terminal.mpr ⟨[opt], _, rfl, .refl _, hder₂⟩⟩
          | nonterminal _ =>
            exact ⟨by simpa [List.any_cons, isTermNone] using hno₂,
              ContextFreeGrammar.derives_cons_iff_map_terminal.mpr ⟨p, _, rfl, hs.2.1 hn₁, hder₂⟩⟩
      · suffices hfirst : ∀ (u : List (Symbol (Option T) g.NT)) (qs : List (List (Option T))),
            List.Forall₂ (ContextFreeGrammar.SymMatch Fwd) u qs → none ∈ qs.flatten →
            ∃ out ∈ firstOuts f u,
              g'.Derives out ((List.mapAfterFirstNone f qs.flatten).map Symbol.terminal) by
          obtain ⟨out, hout, hderO⟩ := hfirst r.output ps hps hmemNone
          exact (g'.produces_rule (ContextFreeGrammar.mem_ruleFinset.mpr (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨r, Finset.mem_toList.mpr hr,
                List.mem_map.mpr ⟨out, hout, rfl⟩⟩)))))).trans_derives hderO
        intro u qs hqs; induction hqs with
        | nil => intro h; cases h
        | @cons s p rest ps' hs hrest ih =>
          intro hmf; cases s with
          | terminal opt =>
            subst hs; cases opt with
            | none =>
              refine ⟨.terminal none :: rest.map (symPost f), by simp [firstOuts], ?_⟩
              rw [List.flatten_cons, List.singleton_append, List.mapAfterFirstNone_cons_none]
              exact ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
                ⟨[none], _, rfl, .refl _, hpost rest ps' hrest⟩
            | some a =>
              obtain ⟨out', hout', hder'⟩ := ih (by simpa using hmf)
              refine ⟨.terminal (some a) :: out', List.mem_map_of_mem hout', ?_⟩
              rw [List.flatten_cons, List.singleton_append, List.mapAfterFirstNone_cons_some]
              exact ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
                ⟨[some a], _, rfl, .refl _, hder'⟩
          | nonterminal B =>
            by_cases hn₁ : none ∈ p
            · refine ⟨.nonterminal (some (B, .firstHash)) :: rest.map (symPost f),
                List.mem_cons_self, ?_⟩
              rw [List.flatten_cons, List.mapAfterFirstNone_append_of_none_mem f hn₁]
              exact ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
                ⟨_, _, rfl, hs.2.2 hn₁, hpost rest ps' hrest⟩
            · obtain ⟨out', hout', hder'⟩ :=
                ih ((List.mem_append.mp (by simpa using hmf)).resolve_left hn₁)
              refine ⟨.nonterminal (some (B, .noHash)) :: out',
                List.mem_cons_of_mem _ (List.mem_map_of_mem hout'), ?_⟩
              rw [List.flatten_cons, List.mapAfterFirstNone_append_of_none_notMem f hn₁]
              exact ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
                ⟨_, _, rfl, hs.2.1 hn₁, hder'⟩

/-- When `f : T → T` is an involution, `List.mapAfterFirstNone f '' L` is context-free if and only
if `L` is context-free. -/
theorem isContextFree_image_mapAfterFirstNone_iff {T : Type*} {f : T → T}
    (hf : Function.Involutive f) (L : Language (Option T)) :
    IsContextFree (List.mapAfterFirstNone f '' L) ↔ L.IsContextFree := by
  refine ⟨fun h ↦ ?_, IsContextFree.image_mapAfterFirstNone f⟩
  have heq : (List.mapAfterFirstNone f '' (List.mapAfterFirstNone f '' L) :
      Language (Option T)) = L := by
    ext w; change (∃ u, (∃ v ∈ L, List.mapAfterFirstNone f v = u) ∧
      List.mapAfterFirstNone f u = w) ↔ w ∈ L
    refine ⟨?_, fun hw ↦ ⟨_, ⟨w, hw, rfl⟩, List.mapAfterFirstNone_involutive hf w⟩⟩
    rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; rwa [List.mapAfterFirstNone_involutive hf v]
  exact heq ▸ h.image_mapAfterFirstNone f

end MapAfterFirstNone

/-! ### Regular inclusion over finite alphabets and Bar-Hillel intersection -/

section BarHillel

/-- Every regular language over a finite alphabet `T` is context-free. -/
theorem IsRegular.isContextFree {T : Type*} [Finite T] {L : Language T} (h : L.IsRegular) :
    L.IsContextFree := by
  obtain ⟨σ, hfinσ, M, rfl⟩ := isRegular_iff.{_, 0}.mp h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  let states : List σ := hfinσ.elems.toList
  have hstate : ∀ q : σ, q ∈ states := fun q ↦ Finset.mem_toList.mpr (hfinσ.complete q)
  let stepRules : List (ContextFreeRule T σ) := states.flatMap fun q ↦
    (List.finRange n).map fun i ↦ ⟨q, [.terminal (e.symm i), .nonterminal (M.step q (e.symm i))]⟩
  let accRules : List (ContextFreeRule T σ) :=
    (states.filter fun q ↦ @decide (q ∈ M.accept) (Classical.propDecidable _)).map fun q ↦ ⟨q, []⟩
  let g : ContextFreeGrammar T :=
    { NT := σ, initial := M.start, rules := ContextFreeGrammar.ruleFinset (stepRules ++ accRules) }
  refine ⟨g, ext fun w ↦ ?_⟩; rw [ContextFreeGrammar.mem_language_iff, DFA.mem_accepts, DFA.eval]
  refine ⟨ContextFreeGrammar.derives_nt_ind (g := g) (P := fun q u ↦ M.evalFrom q u ∈ M.accept)
    fun r hr _ hps ↦ ?_, ?_⟩
  · rw [ContextFreeGrammar.mem_ruleFinset] at hr
    simp only [stepRules, accRules, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_filter] at hr
    rcases hr with ⟨q, -, i, -, rfl⟩ | ⟨q, ⟨-, hacc⟩, rfl⟩
    · obtain ⟨_, _, rfl, rfl, hp₂⟩ := ContextFreeGrammar.f2_two hps; simpa using hp₂
    · cases hps; exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hacc
  · suffices hfwd : ∀ (w : List T) (q : σ),
        M.evalFrom q w ∈ M.accept → g.Derives [.nonterminal q] (w.map Symbol.terminal) from
      hfwd w M.start
    intro w; induction w with
    | nil =>
      intro q hq
      have hr : ⟨q, []⟩ ∈ g.rules := ContextFreeGrammar.mem_ruleFinset.mpr
        (List.mem_append_right _ (List.mem_map.mpr ⟨q, List.mem_filter.mpr
          ⟨hstate q, (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hq⟩, rfl⟩))
      exact (g.produces_rule hr).single
    | cons a w ih =>
      intro q hq
      have hr : ⟨q, [.terminal a, .nonterminal (M.step q a)]⟩ ∈ g.rules :=
        ContextFreeGrammar.mem_ruleFinset.mpr (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨q, hstate q, List.mem_map.mpr ⟨e a, List.mem_finRange (e a), by simp⟩⟩))
      exact ContextFreeGrammar.derives_nt_rule hr (ps := [[a], w]) (by simp)
        (.cons rfl (.cons (ih (M.step q a) hq) .nil))

private def bhChains {T N σ : Type*} (step : σ → T → σ) (states : List σ) (q : σ) :
    List (Symbol T N) → List (List (Symbol T (Option (σ × N × σ))) × σ)
  | [] => [([], q)]
  | .terminal a :: rest =>
    (bhChains step states (step q a) rest).map fun p ↦ (.terminal a :: p.1, p.2)
  | .nonterminal B :: rest => states.flatMap fun qMid ↦
      (bhChains step states qMid rest).map fun p ↦ (.nonterminal (some (q, B, qMid)) :: p.1, p.2)

/-- **Bar-Hillel–Perles–Shamir Theorem**: over an arbitrary alphabet `T`, the intersection `L ⊓ R`
of a context-free language `L` with a regular language `R` is context-free. -/
theorem IsContextFree.inf_isRegular {T : Type*} {L R : Language T}
    (hL : L.IsContextFree) (hR : R.IsRegular) : (L ⊓ R).IsContextFree := by
  rcases hL with ⟨g, rfl⟩; obtain ⟨σ, hfinσ, M, rfl⟩ := isRegular_iff.{_, 0}.mp hR
  let states : List σ := hfinσ.elems.toList
  have hstate : ∀ q : σ, q ∈ states := fun q ↦ Finset.mem_toList.mpr (hfinσ.complete q)
  let startRules : List (ContextFreeRule T (Option (σ × g.NT × σ))) :=
    (states.filter fun qf ↦ @decide (qf ∈ M.accept) (Classical.propDecidable _)).map fun qf ↦
      ⟨none, [.nonterminal (some (M.start, g.initial, qf))]⟩
  let prodRules : List (ContextFreeRule T (Option (σ × g.NT × σ))) :=
    g.rules.toList.flatMap fun r ↦ states.flatMap fun q ↦
      (bhChains M.step states q r.output).map fun p ↦ ⟨some (q, r.input, p.2), p.1⟩
  let g' : ContextFreeGrammar T :=
    { NT := Option (σ × g.NT × σ), initial := none
      rules := ContextFreeGrammar.ruleFinset (startRules ++ prodRules) }
  let BHInv : Option (σ × g.NT × σ) → List T → Prop
    | none, u => g.Derives [.nonterminal g.initial] (u.map Symbol.terminal) ∧
        M.evalFrom M.start u ∈ M.accept
    | some (q, A, q'), u => g.Derives [.nonterminal A] (u.map Symbol.terminal) ∧ M.evalFrom q u = q'
  refine ⟨g', ext fun w ↦ ?_⟩
  rw [ContextFreeGrammar.mem_language_iff, mem_inf, ContextFreeGrammar.mem_language_iff,
    DFA.mem_accepts, DFA.eval]
  refine ⟨ContextFreeGrammar.derives_nt_ind (g := g') (P := BHInv) fun r' hr' ps hps ↦ ?_, ?_⟩
  · rw [ContextFreeGrammar.mem_ruleFinset, List.mem_append] at hr'
    rcases hr' with hr' | hr'
    · simp only [startRules, List.mem_map, List.mem_filter] at hr'
      obtain ⟨qf, ⟨-, hacc⟩, rfl⟩ := hr'; obtain ⟨_, rfl, hu⟩ := ContextFreeGrammar.f2_one hps
      simpa using ⟨hu.1, hu.2.symm ▸ (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hacc⟩
    · simp only [prodRules, List.mem_flatMap, List.mem_map, Finset.mem_toList] at hr'
      obtain ⟨r, hr, q, -, ⟨out, q'⟩, hchain, rfl⟩ := hr'
      suffices hback : ∀ (u : List (Symbol T g.NT)) (q₀ q₁ : σ)
          (o : List (Symbol T (Option (σ × g.NT × σ)))) (_ : (o, q₁) ∈ bhChains M.step states q₀ u)
          (qs : List (List T)), List.Forall₂ (ContextFreeGrammar.SymMatch BHInv) o qs →
          g.Derives u (qs.flatten.map Symbol.terminal) ∧ M.evalFrom q₀ qs.flatten = q₁ by
        obtain ⟨hder, hev⟩ := hback r.output q q' out hchain ps hps
        exact ⟨(g.produces_rule hr).trans_derives hder, hev⟩
      intro u; induction u with
      | nil =>
        intro q₀ q₁ o ho qs hqs; simp only [bhChains, List.mem_singleton, Prod.mk.injEq] at ho
        rcases ho with ⟨rfl, rfl⟩; cases hqs; exact ⟨.refl [], rfl⟩
      | cons s _ ih =>
        intro q₀ q₁ o ho qs hqs; cases s with
        | terminal a =>
          simp only [bhChains, List.mem_map, Prod.mk.injEq] at ho
          obtain ⟨⟨o', q₁'⟩, ho', rfl, rfl⟩ := ho
          cases hqs with | @cons _ _ _ ps' hp hrest =>
            subst hp; obtain ⟨hder₂, hev₂⟩ := ih (M.step q₀ a) q₁' o' ho' ps' hrest
            exact ⟨ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
              ⟨[a], ps'.flatten, rfl, .refl _, hder₂⟩, by simpa using hev₂⟩
        | nonterminal _ =>
          simp only [bhChains, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at ho
          obtain ⟨qMid, -, ⟨o', q₁'⟩, ho', rfl, rfl⟩ := ho
          cases hqs with | @cons _ p _ ps' hp hrest =>
            obtain ⟨hder₂, hev₂⟩ := ih qMid q₁' o' ho' ps' hrest
            exact ⟨ContextFreeGrammar.derives_append_iff_map_terminal.mpr
              ⟨p, ps'.flatten, rfl, hp.1, hder₂⟩,
              by rw [List.flatten_cons, DFA.evalFrom_of_append, hp.2, hev₂]⟩
  · rintro ⟨hw, hacc⟩
    have hfwd := ContextFreeGrammar.derives_nt_ind (g := g)
      (P := fun A u ↦ ∀ q : σ,
        g'.Derives [.nonterminal (some (q, A, M.evalFrom q u))] (u.map Symbol.terminal))
      (fun r hr ps hps q ↦ ?_) hw
    · have hst : ⟨none, [.nonterminal (some (M.start, g.initial, M.evalFrom M.start w))]⟩ ∈
          g'.rules := ContextFreeGrammar.mem_ruleFinset.mpr (List.mem_append_left _
            (List.mem_map.mpr ⟨_, List.mem_filter.mpr
              ⟨hstate _, (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hacc⟩, rfl⟩))
      exact (g'.produces_rule hst).trans_derives (hfwd M.start)
    · suffices hch : ∀ (u : List (Symbol T g.NT)) (qs : List (List T)),
          List.Forall₂ (ContextFreeGrammar.SymMatch fun B p ↦ ∀ q₀ : σ,
            g'.Derives [.nonterminal (some (q₀, B, M.evalFrom q₀ p))]
              (p.map Symbol.terminal)) u qs →
          ∀ q₀ : σ, ∃ out, (out, M.evalFrom q₀ qs.flatten) ∈ bhChains M.step states q₀ u ∧
            g'.Derives out (qs.flatten.map Symbol.terminal) by
        obtain ⟨out, hout, hderO⟩ := hch r.output ps hps q
        have hr' : ⟨some (q, r.input, M.evalFrom q ps.flatten), out⟩ ∈ g'.rules :=
          ContextFreeGrammar.mem_ruleFinset.mpr (List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨r, Finset.mem_toList.mpr hr, List.mem_flatMap.mpr
              ⟨q, hstate q, List.mem_map.mpr ⟨(out, _), hout, rfl⟩⟩⟩))
        exact (g'.produces_rule hr').trans_derives hderO
      intro u qs hqs; induction hqs with
      | nil => intro q₀; exact ⟨[], by simp [bhChains], .refl []⟩
      | @cons s p _ ps' hs _ ih =>
        intro q₀; cases s with
        | terminal a =>
          subst hs; obtain ⟨out', hout', hder'⟩ := ih (M.step q₀ a)
          refine ⟨.terminal a :: out', ?_, ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
            ⟨[a], _, rfl, .refl _, hder'⟩⟩
          simp only [bhChains, List.flatten_cons, List.singleton_append, DFA.evalFrom_cons,
            List.mem_map]
          exact ⟨(out', _), hout', rfl⟩
        | nonterminal B =>
          let qMid := M.evalFrom q₀ p; obtain ⟨out', hout', hder'⟩ := ih qMid
          refine ⟨.nonterminal (some (q₀, B, qMid)) :: out', ?_,
            ContextFreeGrammar.derives_cons_iff_map_terminal.mpr ⟨_, _, rfl, hs q₀, hder'⟩⟩
          rw [List.flatten_cons, DFA.evalFrom_of_append]
          simp only [bhChains, List.mem_flatMap, List.mem_map]
          exact ⟨qMid, hstate qMid, (out', _), hout', rfl⟩

/-- Symmetric form of Bar-Hillel intersection: `R ⊓ L` is context-free whenever `R` is regular and
`L` is context-free over an arbitrary alphabet `T`. -/
theorem IsRegular.inf_isContextFree {T : Type*} {R L : Language T}
    (hR : R.IsRegular) (hL : L.IsContextFree) : (R ⊓ L).IsContextFree :=
  inf_comm R L ▸ hL.inf_isRegular hR

end BarHillel

/-! ### Inverse-homomorphism closure over finite domain alphabets -/

section PreimageFlatMap

private def sumGetLeft? {α β : Type*} : α ⊕ β → Option α
  | .inl a => some a | .inr _ => none

private lemma fm_left_app {α β : Type*} {z : List (α ⊕ β)} {w₁ w₂ : List α}
    (h : z.filterMap sumGetLeft? = w₁ ++ w₂) :
    ∃ z₁ z₂, z = z₁ ++ z₂ ∧ z₁.filterMap sumGetLeft? = w₁ ∧ z₂.filterMap sumGetLeft? = w₂ := by
  induction z generalizing w₁ with
  | nil =>
    simp only [List.filterMap_nil, eq_comm, List.append_eq_nil_iff] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨[], [], rfl, rfl, rfl⟩
  | cons x z ih =>
    cases w₁ with
    | nil => exact ⟨[], x :: z, rfl, rfl, h⟩
    | cons _ _ =>
      cases x with
      | inl a' =>
        simp only [List.filterMap_cons, sumGetLeft?, List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, hr⟩ := h; obtain ⟨z₁, z₂, rfl, hz₁, hz₂⟩ := ih hr
        exact ⟨.inl a' :: z₁, z₂, rfl, congrArg (a' :: ·) hz₁, hz₂⟩
      | inr b =>
        simp only [List.filterMap_cons, sumGetLeft?] at h
        obtain ⟨z₁, z₂, rfl, hz₁, hz₂⟩ := ih h; exact ⟨.inr b :: z₁, z₂, rfl, hz₁, hz₂⟩

private lemma fm_left_cons {α β : Type*} {z : List (α ⊕ β)} {a : α} {w : List α}
    (h : z.filterMap sumGetLeft? = a :: w) :
    ∃ u z', z = u ++ .inl a :: z' ∧
      u.filterMap sumGetLeft? = [] ∧ z'.filterMap sumGetLeft? = w := by
  induction z with
  | nil => simp at h
  | cons x z ih =>
    cases x with
    | inl a' =>
      simp only [List.filterMap_cons, sumGetLeft?, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨[], z, rfl, rfl, rfl⟩
    | inr b =>
      simp only [List.filterMap_cons, sumGetLeft?] at h
      obtain ⟨u, z', rfl, hu, hz'⟩ := ih h; exact ⟨.inr b :: u, z', rfl, hu, hz'⟩

private def interOut {T₁ T₂ N : Type*} : List (Symbol T₂ N) → List (Symbol (T₂ ⊕ T₁) (Option N))
  | [] => [.nonterminal none]
  | .terminal a :: rest => .nonterminal none :: .terminal (.inl a) :: interOut rest
  | .nonterminal B :: rest => .nonterminal (some B) :: interOut rest

private lemma isCF_interleave {T₁ T₂ : Type*} [Finite T₁] {L : Language T₂} (hL : L.IsContextFree) :
    IsContextFree ({z : List (T₂ ⊕ T₁) | z.filterMap sumGetLeft? ∈ L}) := by
  rcases hL with ⟨g, rfl⟩; obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T₁
  let rNil : ContextFreeRule (T₂ ⊕ T₁) (Option g.NT) := ⟨none, []⟩
  let rStep : List (ContextFreeRule (T₂ ⊕ T₁) (Option g.NT)) :=
    (List.finRange n).map fun i ↦ ⟨none, [.terminal (.inr (e.symm i)), .nonterminal none]⟩
  let rOrig : List (ContextFreeRule (T₂ ⊕ T₁) (Option g.NT)) :=
    g.rules.toList.map fun r ↦ ⟨some r.input, interOut r.output⟩
  let g' : ContextFreeGrammar (T₂ ⊕ T₁) :=
    { NT := Option g.NT, initial := some g.initial
      rules := ContextFreeGrammar.ruleFinset (rNil :: (rStep ++ rOrig)) }
  have hIns : ∀ u : List (T₂ ⊕ T₁),
      u.filterMap sumGetLeft? = [] → g'.Derives [.nonterminal none] (u.map Symbol.terminal) := by
    intro u hu; induction u with
    | nil =>
      exact (g'.produces_rule (ContextFreeGrammar.mem_ruleFinset.mpr List.mem_cons_self)).single
    | cons x u ih =>
      cases x with
      | inl _ => simp [sumGetLeft?] at hu
      | inr b =>
        have hr : ⟨none, [.terminal (.inr b), .nonterminal none]⟩ ∈ g'.rules :=
          ContextFreeGrammar.mem_ruleFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_map.mpr ⟨e b, List.mem_finRange (e b),
              by simp only [Equiv.symm_apply_apply]⟩)))
        exact ContextFreeGrammar.derives_nt_rule hr (ps := [[.inr b], u]) (by simp)
          (.cons rfl (.cons (ih hu) .nil))
  let Inv : Option g.NT → List (T₂ ⊕ T₁) → Prop
    | none, u => u.filterMap sumGetLeft? = []
    | some A, u => g.Derives [.nonterminal A] ((u.filterMap sumGetLeft?).map Symbol.terminal)
  refine ⟨g', ext fun z ↦ ?_⟩
  change g'.Derives [.nonterminal (some g.initial)] (z.map Symbol.terminal) ↔
    g.Derives [.nonterminal g.initial] ((z.filterMap sumGetLeft?).map Symbol.terminal)
  refine ⟨ContextFreeGrammar.derives_nt_ind (g := g') (P := Inv) fun r' hr' ps hps ↦ ?_,
    fun hz ↦ ?_⟩
  · rw [ContextFreeGrammar.mem_ruleFinset] at hr'
    simp only [rNil, rStep, rOrig, List.mem_cons, List.mem_append, List.mem_map,
      Finset.mem_toList] at hr'
    rcases hr' with rfl | ⟨_, -, rfl⟩ | ⟨r, hr, rfl⟩
    · cases hps; rfl
    · obtain ⟨_, _, rfl, rfl, hp₂⟩ := ContextFreeGrammar.f2_two hps
      simpa [Inv, sumGetLeft?] using hp₂
    · suffices hback : ∀ (u : List (Symbol T₂ g.NT)) (qs : List (List (T₂ ⊕ T₁))),
          List.Forall₂ (ContextFreeGrammar.SymMatch Inv) (interOut u) qs →
          g.Derives u ((qs.flatten.filterMap sumGetLeft?).map Symbol.terminal) from
        (g.produces_rule hr).trans_derives (hback r.output ps hps)
      intro u; induction u with
      | nil =>
        intro qs hqs; obtain ⟨p, rfl, hp⟩ := ContextFreeGrammar.f2_one hqs
        have hp' : p.filterMap sumGetLeft? = [] := hp
        rw [List.flatten_cons, List.flatten_nil, List.append_nil, hp']; exact .refl []
      | cons s _ ih =>
        intro qs hqs; cases s with
        | terminal a =>
          cases hqs with | @cons _ p₀ _ _ hp₀ hr₁ => cases hr₁ with | @cons _ _ _ rest₂ hp₁ hr₂ =>
            subst hp₁; have hp₀' : p₀.filterMap sumGetLeft? = [] := hp₀
            simp only [List.flatten_cons, List.filterMap_append, hp₀', List.nil_append,
              List.singleton_append, List.filterMap_cons, sumGetLeft?]
            exact ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
              ⟨[a], _, rfl, .refl _, ih rest₂ hr₂⟩
        | nonterminal _ =>
          cases hqs with | @cons _ _ _ rest₁ hp₁ hr₁ =>
            rw [List.flatten_cons, List.filterMap_append]
            exact ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
              ⟨_, _, rfl, hp₁, ih rest₁ hr₁⟩
  · exact ContextFreeGrammar.derives_nt_ind (g := g)
      (P := fun A w ↦ ∀ u : List (T₂ ⊕ T₁),
        u.filterMap sumGetLeft? = w → g'.Derives [.nonterminal (some A)] (u.map Symbol.terminal))
      (fun r hr ps hps u hu ↦ by
        have hr' : ⟨some r.input, interOut r.output⟩ ∈ g'.rules :=
          ContextFreeGrammar.mem_ruleFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_map.mpr ⟨r, Finset.mem_toList.mpr hr, rfl⟩)))
        refine (g'.produces_rule hr').trans_derives ?_
        suffices hfwd : ∀ (out : List (Symbol T₂ g.NT)) (qs : List (List T₂)),
            List.Forall₂ (ContextFreeGrammar.SymMatch fun B w ↦ ∀ v : List (T₂ ⊕ T₁),
              v.filterMap sumGetLeft? = w →
                g'.Derives [.nonterminal (some B)] (v.map Symbol.terminal)) out qs →
            ∀ v : List (T₂ ⊕ T₁), v.filterMap sumGetLeft? = qs.flatten →
              g'.Derives (interOut out) (v.map Symbol.terminal) from
          hfwd r.output ps hps u hu
        intro out qs hqs; induction hqs with
        | nil => intro v hv; simpa [interOut] using hIns v hv
        | @cons s _ _ _ hs _ ih =>
          intro v hv; rw [List.flatten_cons] at hv; cases s with
          | terminal a =>
            subst hs; rw [List.singleton_append] at hv
            obtain ⟨u₀, z', rfl, hu₀, hz'⟩ := fm_left_cons hv
            exact ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
              ⟨u₀, .inl a :: z', rfl, hIns u₀ hu₀,
                ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
                  ⟨[.inl a], z', rfl, .refl _, ih z' hz'⟩⟩
          | nonterminal _ =>
            obtain ⟨z₁, z₂, rfl, hz₁, hz₂⟩ := fm_left_app hv
            exact ContextFreeGrammar.derives_cons_iff_map_terminal.mpr
              ⟨z₁, z₂, rfl, hs z₁ hz₁, ih z₂ hz₂⟩) hz z rfl

private def suffixesOf {α : Type*} : List α → List (List α)
  | [] => [[]] | a :: as => (a :: as) :: suffixesOf as

private lemma mem_suffixes_tail {α : Type*} {a : α} {as l : List α} (h : a :: as ∈ suffixesOf l) :
    as ∈ suffixesOf l := by
  induction l with
  | nil => simp [suffixesOf] at h
  | cons _ bs ih =>
    rcases List.mem_cons.mp h with h' | h'
    · cases h'; cases as <;> simp [suffixesOf]
    · exact List.mem_cons_of_mem _ (ih h')

private lemma isRegular_graphBlocks {T₁ T₂ : Type*} [Finite T₁] (f : T₁ → List T₂) :
    IsRegular ({z : List (T₂ ⊕ T₁) |
      ∃ w : List T₁, z = w.flatMap fun b ↦ Sum.inr b :: (f b).map Sum.inl}) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T₁
  let S : Finset (List T₂) :=
    ([] :: (List.finRange n).flatMap fun i ↦ suffixesOf (f (e.symm i))).toFinset
  have hnil : [] ∈ S := List.mem_toFinset.mpr List.mem_cons_self
  have hfb : ∀ b : T₁, f b ∈ S := fun b ↦ List.mem_toFinset.mpr (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨e b, List.mem_finRange _, by
      have : f (e.symm (e b)) = f b := by simp
      rw [this]; cases f b <;> simp [suffixesOf]⟩))
  have htail : ∀ {c : T₂} {cs : List T₂}, c :: cs ∈ S → cs ∈ S := by
    intro _ _ h; rw [List.mem_toFinset] at h ⊢
    rcases List.mem_cons.mp h with h | h
    · cases h
    · obtain ⟨i, hi, hcs⟩ := List.mem_flatMap.mp h
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, hi, mem_suffixes_tail hcs⟩)
  let Q := Option { s : List T₂ // s ∈ S }
  let ready : Q := some ⟨[], hnil⟩
  let M : DFA (T₂ ⊕ T₁) Q :=
    { start := ready, accept := {ready}
      step := fun q x ↦ match q, x with
        | some ⟨[], _⟩, .inr b => some ⟨f b, hfb b⟩
        | some ⟨c :: cs, hs⟩, .inl a => if a = c then some ⟨cs, htail hs⟩ else none
        | _, _ => none }
  have hsink : ∀ z : List (T₂ ⊕ T₁), M.evalFrom none z = none := by
    intro z; induction z with | nil => rfl | cons _ _ ih => exact ih
  have henter : ∀ (s : List T₂) (hs : s ∈ S) (z : List (T₂ ⊕ T₁)),
      M.evalFrom (some ⟨s, hs⟩) z = ready ↔
        ∃ z', z = s.map Sum.inl ++ z' ∧ M.evalFrom ready z' = ready := by
    intro s; induction s with
    | nil => intro hs z; simp [ready]
    | cons c cs ih =>
      intro hs z; cases z with
      | nil =>
        refine ⟨fun h ↦ ?_, fun ⟨_, h, _⟩ ↦ by cases h⟩
        rw [DFA.evalFrom_nil] at h
        have h' : c :: cs = [] := congrArg Subtype.val (Option.some.inj h)
        cases h'
      | cons x z₁ =>
        cases x with
        | inr _ => simp [M, hsink, ready]
        | inl a =>
          by_cases ha : a = c
          · subst ha
            have hst : M.step (some ⟨a :: cs, hs⟩) (.inl a) = some ⟨cs, htail hs⟩ := by simp [M]
            rw [DFA.evalFrom_cons, hst, ih (htail hs) z₁]; simp
          · have hst : M.step (some ⟨c :: cs, hs⟩) (.inl a) = none := by simp [M, ha]
            rw [DFA.evalFrom_cons, hst, hsink]; simp [ha, ready]
  refine isRegular_iff.mpr ⟨Q, inferInstance, M, ext fun z ↦ ?_⟩
  change M.evalFrom ready z = ready ↔ ∃ w, z = _
  refine ⟨?_, ?_⟩
  · suffices hlen : ∀ (m : ℕ) (u : List (T₂ ⊕ T₁)), u.length = m → M.evalFrom ready u = ready →
        ∃ w : List T₁, u = w.flatMap fun b ↦ Sum.inr b :: (f b).map Sum.inl from
      hlen z.length z rfl
    intro m; induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro u rfl hu; cases u with
      | nil => exact ⟨[], rfl⟩
      | cons x z₁ =>
        cases x with
        | inl _ => rw [DFA.evalFrom_cons, hsink] at hu; exact False.elim (by simp [ready] at hu)
        | inr b =>
          rw [DFA.evalFrom_cons] at hu
          obtain ⟨z', rfl, hz'⟩ := (henter (f b) (hfb b) z₁).mp hu
          obtain ⟨w', rfl⟩ := ihm z'.length (by simp) z' rfl hz'; exact ⟨b :: w', rfl⟩
  · rintro ⟨w, rfl⟩; induction w with
    | nil => rfl
    | cons b _ ihw =>
      rw [List.flatMap_cons, List.cons_append, DFA.evalFrom_cons]
      exact (henter (f b) (hfb b) _).mpr ⟨_, rfl, ihw⟩

/-- Context-free languages are closed under free-monoid homomorphism preimages
`{w : List T₁ | w.flatMap f ∈ L}` whenever the domain alphabet `T₁` is finite. -/
theorem IsContextFree.preimage_flatMap {T₁ T₂ : Type*} [Finite T₁] (f : T₁ → List T₂)
    {L : Language T₂} (hL : L.IsContextFree) :
    IsContextFree ({w : List T₁ | w.flatMap f ∈ L}) := by
  let projR : T₂ ⊕ T₁ → List T₁ := Sum.elim (fun _ ↦ []) (fun b ↦ [b])
  let blk : T₁ → List (T₂ ⊕ T₁) := fun b ↦ Sum.inr b :: (f b).map Sum.inl
  have himg := ((isCF_interleave hL).inf_isRegular (isRegular_graphBlocks f)).image_flatMap projR
  have hproj : ∀ w : List T₁, (w.flatMap blk).flatMap projR = w := by
    intro w; induction w with
    | nil => rfl
    | cons b _ ih =>
      have hm : ((f b).map (Sum.inl (β := T₁))).flatMap projR = [] := by
        induction f b with | nil => rfl | cons _ _ ihr => simp [projR, ihr]
      rw [List.flatMap_cons, List.flatMap_append]; simp [blk, projR, hm, ih]
  have hleft : ∀ w : List T₁, (w.flatMap blk).filterMap sumGetLeft? = w.flatMap f := by
    intro w; induction w with
    | nil => rfl
    | cons b w ih =>
      have hm : ((f b).map (Sum.inl (β := T₁))).filterMap sumGetLeft? = f b := by
        induction f b with | nil => rfl | cons _ _ ihr => simp [sumGetLeft?, ihr]
      rw [List.flatMap_cons, List.flatMap_cons]
      change (Sum.inr b :: ((f b).map Sum.inl ++ w.flatMap blk)).filterMap sumGetLeft? = _
      rw [List.filterMap_cons, List.filterMap_append, hm, ih]; rfl
  have heq : (List.flatMap projR ''
      (({z : List (T₂ ⊕ T₁) | z.filterMap sumGetLeft? ∈ L} : Language (T₂ ⊕ T₁)) ⊓
        {z : List (T₂ ⊕ T₁) | ∃ w : List T₁, z = w.flatMap blk}) : Language T₁) =
      {w : List T₁ | w.flatMap f ∈ L} := by
    ext w; change (∃ z : List (T₂ ⊕ T₁),
      (z.filterMap sumGetLeft? ∈ L ∧ ∃ u : List T₁, z = u.flatMap blk) ∧
        z.flatMap projR = w) ↔ w.flatMap f ∈ L
    refine ⟨?_, fun hw ↦ ⟨w.flatMap blk, ⟨by rwa [hleft], w, rfl⟩, hproj w⟩⟩
    rintro ⟨_, ⟨hzL, _, rfl⟩, rfl⟩; rw [hproj]; rwa [hleft] at hzL
  exact heq ▸ himg

end PreimageFlatMap

/-! ### Co-context-free languages and closure properties -/

/-- A language `L : Language T` is **co-context-free** if its complement `Lᶜ` is context-free. -/
def IsCoContextFree {T : Type*} (L : Language T) : Prop := Lᶜ.IsContextFree

/-- Equation unfolding lemma for `Language.IsCoContextFree`. -/
theorem isCoContextFree_def {T : Type*} (L : Language T) :
    L.IsCoContextFree = Lᶜ.IsContextFree := rfl

@[simp, grind =]
theorem isCoContextFree_iff {T : Type*} {L : Language T} :
    L.IsCoContextFree ↔ Lᶜ.IsContextFree := Iff.rfl

/-- `Lᶜ` is co-context-free if and only if `L` is context-free. -/
theorem isCoContextFree_compl_iff {T : Type*} {L : Language T} :
    Lᶜ.IsCoContextFree ↔ L.IsContextFree := by simp

/-- The complement `Lᶜ` of any context-free language `L` is co-context-free. -/
theorem IsContextFree.isCoContextFree_compl {T : Type*} {L : Language T} (h : L.IsContextFree) :
    Lᶜ.IsCoContextFree := by simpa using h

/-- Every regular language over a finite alphabet `T` is co-context-free. -/
theorem IsRegular.isCoContextFree {T : Type*} [Finite T] {L : Language T} (h : L.IsRegular) :
    L.IsCoContextFree := h.compl.isContextFree

/-- Co-context-free languages over any alphabet `T` are closed under binary intersection `⊓`. -/
protected theorem IsCoContextFree.inf {T : Type*} {L₁ L₂ : Language T}
    (h₁ : L₁.IsCoContextFree) (h₂ : L₂.IsCoContextFree) : (L₁ ⊓ L₂).IsCoContextFree := by
  rw [isCoContextFree_iff, compl_inf]; exact h₁.sup h₂

/-- Over an arbitrary alphabet `T`, the union `L + R` of a co-context-free language `L` with a
regular language `R` is co-context-free. -/
theorem IsCoContextFree.add_isRegular {T : Type*} {L R : Language T}
    (hL : L.IsCoContextFree) (hR : R.IsRegular) : (L + R).IsCoContextFree := by
  change (L ⊔ R)ᶜ.IsContextFree; rw [compl_sup]; exact hL.inf_isRegular hR.compl

/-- Over an arbitrary alphabet `T`, the supremum `L ⊔ R` of a co-context-free language `L` with a
regular language `R` is co-context-free. -/
theorem IsCoContextFree.sup_isRegular {T : Type*} {L R : Language T}
    (hL : L.IsCoContextFree) (hR : R.IsRegular) : (L ⊔ R).IsCoContextFree :=
  hL.add_isRegular hR

/-- When `f : T → T` is an involution, `List.mapAfterFirstNone f` preserves co-context-freeness. -/
theorem IsCoContextFree.image_mapAfterFirstNone {T : Type*} {f : T → T}
    (hf : Function.Involutive f) {L : Language (Option T)} (hL : L.IsCoContextFree) :
    IsCoContextFree (List.mapAfterFirstNone f '' L) := by
  refine isCoContextFree_iff.mpr ?_
  have hcompl : ((List.mapAfterFirstNone f '' L : Language (Option T))ᶜ : Language (Option T)) =
      (List.mapAfterFirstNone f '' (Lᶜ : Set (List (Option T))) : Language (Option T)) := by
    ext w; change (¬∃ v ∈ L, List.mapAfterFirstNone f v = w) ↔
      ∃ v, v ∉ L ∧ List.mapAfterFirstNone f v = w
    refine ⟨fun hw ↦ ⟨List.mapAfterFirstNone f w,
      fun hv ↦ hw ⟨_, hv, List.mapAfterFirstNone_involutive hf w⟩,
      List.mapAfterFirstNone_involutive hf w⟩, ?_⟩
    rintro ⟨v, hv, rfl⟩ ⟨u, hu, heq⟩
    have hvu := congrArg (List.mapAfterFirstNone f) heq
    rw [List.mapAfterFirstNone_involutive hf, List.mapAfterFirstNone_involutive hf] at hvu
    exact hv (hvu ▸ hu)
  exact hcompl ▸ IsContextFree.image_mapAfterFirstNone f hL

/-- When `f : T → T` is an involution, `List.mapAfterFirstNone f '' L` is co-context-free if and
only if `L` is co-context-free. -/
theorem isCoContextFree_image_mapAfterFirstNone_iff {T : Type*} {f : T → T}
    (hf : Function.Involutive f) (L : Language (Option T)) :
    IsCoContextFree (List.mapAfterFirstNone f '' L) ↔ L.IsCoContextFree := by
  refine ⟨fun h ↦ ?_, IsCoContextFree.image_mapAfterFirstNone hf⟩
  have heq : (List.mapAfterFirstNone f '' (List.mapAfterFirstNone f '' L) :
      Language (Option T)) = L := by
    ext w; change (∃ u, (∃ v ∈ L, List.mapAfterFirstNone f v = u) ∧
      List.mapAfterFirstNone f u = w) ↔ w ∈ L
    refine ⟨?_, fun hw ↦ ⟨_, ⟨w, hw, rfl⟩, List.mapAfterFirstNone_involutive hf w⟩⟩
    rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; rwa [List.mapAfterFirstNone_involutive hf v]
  exact heq ▸ h.image_mapAfterFirstNone hf

/-- Co-context-free languages are closed under free-monoid homomorphism preimages
`{w : List T₁ | w.flatMap f ∈ L}` whenever the domain alphabet `T₁` is finite. -/
theorem IsCoContextFree.preimage_flatMap {T₁ T₂ : Type*} [Finite T₁] (f : T₁ → List T₂)
    {L : Language T₂} (hL : L.IsCoContextFree) :
    IsCoContextFree ({w : List T₁ | w.flatMap f ∈ L}) :=
  isCoContextFree_iff.mpr (IsContextFree.preimage_flatMap f hL)

/-! ### Concrete non-vacuity witnesses -/

private lemma replicate_snoc {α : Type*} (n : ℕ) (a : α) :
    List.replicate n a ++ [a] = List.replicate (n + 1) a := by
  induction n <;> simp_all [List.replicate_succ]

/-- Over `Bool`, the balanced block language `{true^n ++ false^n | n : ℕ}` is context-free. -/
theorem isContextFree_replicate_true_append_replicate_false :
    IsContextFree
      ({w : List Bool | ∃ n : ℕ, w = List.replicate n true ++ List.replicate n false}) := by
  let rNil : ContextFreeRule Bool Unit := ⟨(), []⟩
  let rWrap : ContextFreeRule Bool Unit := ⟨(), [.terminal true, .nonterminal (), .terminal false]⟩
  let g : ContextFreeGrammar Bool := { NT := Unit, initial := (), rules := {rNil, rWrap} }
  refine ⟨g, ext fun w ↦ ?_⟩
  change g.Derives [.nonterminal ()] (w.map Symbol.terminal) ↔
    ∃ n : ℕ, w = List.replicate n true ++ List.replicate n false
  refine ⟨ContextFreeGrammar.derives_nt_ind (g := g)
    (P := fun _ u ↦ ∃ n : ℕ, u = List.replicate n true ++ List.replicate n false)
    fun r hr _ hps ↦ ?_, ?_⟩
  · simp only [g, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · cases hps; exact ⟨0, rfl⟩
    · cases hps with | @cons _ _ _ _ hp₁ hr₁ =>
        subst hp₁; obtain ⟨_, _, rfl, ⟨n, rfl⟩, rfl⟩ := ContextFreeGrammar.f2_two hr₁
        refine ⟨n + 1, ?_⟩; rw [← replicate_snoc n false]
        simp [List.replicate_succ, List.append_assoc]
  · rintro ⟨n, rfl⟩; induction n with
    | zero => exact (g.produces_rule (Finset.mem_insert_self _ _)).single
    | succ n ih =>
      have hr : rWrap ∈ g.rules := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      refine ContextFreeGrammar.derives_nt_rule hr
        (ps := [[true], List.replicate n true ++ List.replicate n false, [false]]) ?_
        (.cons rfl (.cons ih (.cons rfl .nil)))
      rw [← replicate_snoc n false]; simp [List.replicate_succ, List.append_assoc]

/-- Over `Bool`, the complement `{w | ∀ n, w ≠ true^n ++ false^n}` of the balanced block language
is co-context-free. -/
theorem isCoContextFree_forall_ne_replicate_true_append_replicate_false :
    IsCoContextFree
      ({w : List Bool | ∀ n : ℕ, w ≠ List.replicate n true ++ List.replicate n false}) := by
  refine isCoContextFree_iff.mpr ?_
  have heq : (({w : List Bool | ∀ n : ℕ, w ≠ List.replicate n true ++ List.replicate n false} :
        Language Bool)ᶜ : Language Bool) =
      {w : List Bool | ∃ n : ℕ, w = List.replicate n true ++ List.replicate n false} := by
    ext w; change ¬(∀ n : ℕ, w ≠ List.replicate n true ++ List.replicate n false) ↔ _
    push Not; rfl
  exact heq ▸ isContextFree_replicate_true_append_replicate_false

/-- Concrete non-degeneracy witness: `[false, true]` belongs to the co-context-free language
`{w | ∀ n, w ≠ true^n ++ false^n}` whereas `[]` does not. -/
theorem mem_and_notMem_ne_replicate_true_append_replicate_false :
    [false, true] ∈
      ({w : List Bool | ∀ n : ℕ, w ≠ List.replicate n true ++ List.replicate n false} :
        Language Bool) ∧
    [] ∉
      ({w : List Bool | ∀ n : ℕ, w ≠ List.replicate n true ++ List.replicate n false} :
        Language Bool) := by
  refine ⟨fun n hn ↦ ?_, fun h ↦ h 0 rfl⟩
  cases n with
  | zero => simp at hn
  | succ _ => simp [List.replicate_succ] at hn

end Language
