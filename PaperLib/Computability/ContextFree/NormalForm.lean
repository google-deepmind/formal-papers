module

public import PaperLib.Computability.ContextFree.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Weak Chomsky Normal Form, Nonterminal Shrinking, and Reduced Grammars

Constructive normal-form reductions and nonterminal-finiteness shrinking for context-free
grammars (`ContextFreeGrammar`) and context-free languages (`Language.IsContextFree`):

- Restriction of any context-free grammar to its finitely many used nonterminals
  (`ContextFreeGrammar.UsedNT`, `ContextFreeGrammar.shrinkNT`,
  `Language.IsContextFree.exists_weakCNF_fintype`).
- Weak Chomsky normal form reduction (`Language.IsContextFree.exists_weakCNF`) and reduced weak
  CNF existence for nonempty context-free languages
  (`Language.IsContextFree.exists_weakCNF_isReduced`).

## Main declarations

- `ContextFreeGrammar.UsedNT`, `ContextFreeGrammar.shrinkNT`,
  `ContextFreeGrammar.shrinkNT_language`, `ContextFreeGrammar.shrinkNT_isWeakCNF`,
  `ContextFreeGrammar.shrinkNT_isCNF`, `ContextFreeGrammar.shrinkNT_isReduced`.
- `Language.IsContextFree.exists_weakCNF`, `Language.IsContextFree.exists_weakCNF_fintype`,
  `Language.IsContextFree.exists_weakCNF_isReduced`.
-/

@[expose] public section

namespace ContextFreeGrammar

section PrivateForestHelpers

private lemma derives_of_rule {T : Type*} {g : ContextFreeGrammar T} {r : ContextFreeRule T g.NT}
    (hr : r ∈ g.rules) : g.Derives [.nonterminal r.input] r.output :=
  Produces.single ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩

private lemma derives_append {T : Type*} {g : ContextFreeGrammar T}
    {u₁ v₁ u₂ v₂ : List (Symbol T g.NT)}
    (h₁ : g.Derives u₁ v₁) (h₂ : g.Derives u₂ v₂) : g.Derives (u₁ ++ u₂) (v₁ ++ v₂) :=
  (h₁.append_right u₂).trans (h₂.append_left v₁)

private lemma forest_size_cast {T : Type*} {g : ContextFreeGrammar T}
    {s₁ s₂ : List (Symbol T g.NT)} {w₁ w₂ : List T}
    (hs : s₁ = s₂) (hw : w₁ = w₂) (f : g.Forest s₁ w₁) :
    (Forest.cast hs hw f).size = f.size := by
  subst hs; subst hw; rfl

private lemma forest_nil_eq {T : Type*} {g : ContextFreeGrammar T} :
    ∀ {w : List T}, g.Forest [] w → w = []
  | _, .nil => rfl

private lemma forest_singleton_size {T : Type*} {g : ContextFreeGrammar T} :
    ∀ {X : Symbol T g.NT} {w : List T} (f : g.Forest [X] w), ∃ t : g.ParseTree X w, t.size = f.size
  | X, _, .cons (w₁ := w₁) t .nil => by
    have haux : ∀ {u v : List T} (h : u = v) (t' : g.ParseTree X u),
        ∃ t'' : g.ParseTree X v, t''.size = t'.size := by rintro _ _ rfl t'; exact ⟨t', rfl⟩
    obtain ⟨t', ht'⟩ := haux (List.append_nil w₁).symm t
    exact ⟨t', by simpa [] using ht'⟩

private lemma forest_pair_size {T : Type*} {g : ContextFreeGrammar T} :
    ∀ {X Y : Symbol T g.NT} {w : List T} (f : g.Forest [X, Y] w),
      ∃ w₁ w₂, ∃ (t₁ : g.ParseTree X w₁) (t₂ : g.ParseTree Y w₂),
        w = w₁ ++ w₂ ∧ t₁.size + t₂.size = f.size
  | _, _, _, .cons t₁ (.cons t₂ .nil) => ⟨_, _, t₁, t₂, by simp, by simp⟩

private lemma forest_split_size {T : Type*} {g : ContextFreeGrammar T} :
    ∀ {s₁ s₂ : List (Symbol T g.NT)} {w : List T} (f : g.Forest (s₁ ++ s₂) w),
      ∃ w₁ w₂, ∃ (f₁ : g.Forest s₁ w₁) (f₂ : g.Forest s₂ w₂),
        w = w₁ ++ w₂ ∧ f.size = f₁.size + f₂.size
  | [], _, w, f => ⟨[], w, .nil, f, rfl, by simp⟩
  | _ :: _, _, _, .cons t f' => by
    obtain ⟨w₁', w₂, f₁', f₂, hw, hsz⟩ := forest_split_size f'
    exact ⟨_ ++ w₁', w₂, .cons t f₁', f₂, by simp [hw, List.append_assoc],
      by simp [hsz, Nat.add_assoc]⟩

private lemma forest_ofTerminals_yield {T : Type*} {g : ContextFreeGrammar T} :
    ∀ {u w : List T}, g.Forest (u.map .terminal) w → w = u
  | [], _, .nil => rfl
  | _ :: _, _, .cons t f' => by cases t; simpa using forest_ofTerminals_yield f'

private lemma derives_map_of_rule_sim {T₁ T₂ : Type*}
    {g₁ : ContextFreeGrammar T₁} {g₂ : ContextFreeGrammar T₂}
    (φ : Symbol T₁ g₁.NT → List (Symbol T₂ g₂.NT))
    (hstep : ∀ r ∈ g₁.rules,
      g₂.Derives (φ (.nonterminal r.input)) (r.output.flatMap φ))
    {u v : List (Symbol T₁ g₁.NT)} (h : g₁.Derives u v) :
    g₂.Derives (u.flatMap φ) (v.flatMap φ) := by
  induction h with
  | refl => rfl
  | @tail b c _ hbc ih =>
    obtain ⟨r, hr, hrew⟩ := hbc
    obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ih ⊢
    exact ih.trans (((hstep r hr).append_left (p.flatMap φ)).append_right (q.flatMap φ))

private lemma derives_map_sym_of_rule_sim {T₁ T₂ : Type*}
    {g₁ : ContextFreeGrammar T₁} {g₂ : ContextFreeGrammar T₂}
    (φ : Symbol T₁ g₁.NT → Symbol T₂ g₂.NT)
    (hstep : ∀ r ∈ g₁.rules,
      g₂.Derives [φ (.nonterminal r.input)] (r.output.map φ))
    {u v : List (Symbol T₁ g₁.NT)} (h : g₁.Derives u v) :
    g₂.Derives (u.map φ) (v.map φ) := by
  have hfm : ∀ s : List (Symbol T₁ g₁.NT), s.flatMap (fun x => [φ x]) = s.map φ := by
    intro s; induction s with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [← hfm u, ← hfm v]
  exact derives_map_of_rule_sim (fun s => [φ s]) (fun r hr => by rw [hfm]; exact hstep r hr) h

end PrivateForestHelpers

section WeakCNF

private def binarizeRHS {T A : Type*} : List A → List (Symbol T (A ⊕ List A))
  | [] => []
  | [x] => [.nonterminal (.inl x)]
  | [x, y] => [.nonterminal (.inl x), .nonterminal (.inl y)]
  | x :: y :: z :: rest => [.nonterminal (.inl x), .nonterminal (.inr (y :: z :: rest))]

private lemma binarizeRHS_flatMap {T A N : Type*} (ψ : A → Symbol T N) (l : List A) :
    (binarizeRHS (T := T) l).flatMap (fun s => match s with
      | .terminal a => [.terminal a]
      | .nonterminal (.inl x) => [ψ x]
      | .nonterminal (.inr xs) => xs.map ψ) = l.map ψ := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩ <;> simp [binarizeRHS]

private lemma binarizeRHS_shape {T A : Type*} (l : List A) :
    binarizeRHS (T := T) l = [] ∨
    (∃ B : A ⊕ List A, binarizeRHS (T := T) l = [.nonterminal B]) ∨
    (∃ B C : A ⊕ List A, binarizeRHS (T := T) l = [.nonterminal B, .nonterminal C]) := by
  rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨u, us⟩⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨.inl p, rfl⟩)
  · exact Or.inr (Or.inr ⟨.inl p, .inl q, rfl⟩)
  · exact Or.inr (Or.inr ⟨.inl p, .inr (q :: u :: us), rfl⟩)

private lemma exists_preWeakCNF_of_cfg {T : Type*} (g : ContextFreeGrammar T) :
    ∃ g₂ : ContextFreeGrammar T,
      (∀ r ∈ g₂.rules, r.output = [] ∨ (∃ a : T, r.output = [.terminal a]) ∨
        (∃ B : g₂.NT, r.output = [.nonterminal B]) ∨
        (∃ B C : g₂.NT, r.output = [.nonterminal B, .nonterminal C])) ∧
      g₂.language = g.language := by
  classical
  let termOf? : Symbol T g.NT → Option T | .terminal a => some a | .nonterminal _ => none
  let K : Finset T := g.rules.biUnion fun r => (r.output.filterMap termOf?).toFinset
  let e : ↥K ≃ Fin K.card := (Fintype.equivFin ↥K).trans (finCongr (Fintype.card_coe K))
  let Atom := g.NT ⊕ Fin K.card
  let symToAtom? : Symbol T g.NT → Option Atom
    | .nonterminal B => some (.inl B)
    | .terminal a => if ha : a ∈ K then some (.inr (e ⟨a, ha⟩)) else none
  let toAtoms : List (Symbol T g.NT) → List Atom := List.filterMap symToAtom?
  let atomToSym : Atom → Symbol T g.NT
    | .inl B => .nonterminal B | .inr k => .terminal (e.symm k).val
  let tails₂ : Finset (List Atom) :=
    (g.rules.biUnion fun r => (toAtoms r.output).tails.toFinset).filter (2 ≤ ·.length)
  let mkRHS : List (Symbol T g.NT) → List (Symbol T (Atom ⊕ List Atom))
    | [] => [] | [.terminal a] => [.terminal a] | out => binarizeRHS (toAtoms out)
  let ruleImg : Finset (ContextFreeRule T (Atom ⊕ List Atom)) :=
    g.rules.image fun r => ⟨.inl (.inl r.input), mkRHS r.output⟩
  let termImg : Finset (ContextFreeRule T (Atom ⊕ List Atom)) :=
    Finset.univ.image fun k : Fin K.card => ⟨.inl (.inr k), [.terminal (e.symm k).val]⟩
  let tailImg : Finset (ContextFreeRule T (Atom ⊕ List Atom)) :=
    tails₂.image fun l => ⟨.inr l, binarizeRHS l⟩
  let g₂ : ContextFreeGrammar T :=
    ⟨Atom ⊕ List Atom, .inl (.inl g.initial), ruleImg ∪ termImg ∪ tailImg⟩
  have htoAtoms_map :
      ∀ {r} (hr : r ∈ g.rules), (toAtoms r.output).map atomToSym = r.output := by
    intro r hr
    suffices h : ∀ s : List (Symbol T g.NT),
        (∀ a : T, .terminal a ∈ s → a ∈ K) → (toAtoms s).map atomToSym = s from
      h r.output (fun a ha => Finset.mem_biUnion.mpr ⟨r, hr, by
        simpa only [List.mem_toFinset, List.mem_filterMap] using ⟨.terminal a, ha, rfl⟩⟩)
    intro s hs; induction s with
    | nil => rfl
    | cons x xs ih =>
      have ih' := ih (fun a ha => hs a (List.mem_cons_of_mem x ha))
      cases x with
      | terminal a => simp [toAtoms, symToAtom?, hs a List.mem_cons_self, atomToSym, ih']
      | nonterminal B => simp [toAtoms, symToAtom?, atomToSym, ih']
  have hshape_bin : ∀ l : List Atom,
      binarizeRHS (T := T) l = [] ∨ (∃ a : T, binarizeRHS (T := T) l = [.terminal a]) ∨
      (∃ B : g₂.NT, binarizeRHS (T := T) l = [.nonterminal B]) ∨
      (∃ B C : g₂.NT, binarizeRHS (T := T) l = [.nonterminal B, .nonterminal C]) := by
    intro l
    rcases binarizeRHS_shape (T := T) l with h | ⟨B, h⟩ | ⟨B, C, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨B, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨B, C, h⟩))
  have hmk_bin : ∀ (x y : Symbol T g.NT) (ys : List (Symbol T g.NT)),
      mkRHS (x :: y :: ys) = binarizeRHS (toAtoms (x :: y :: ys)) := by
    intro x y ys; cases x <;> rfl
  have hshape : ∀ r₂ ∈ g₂.rules,
      r₂.output = [] ∨ (∃ a : T, r₂.output = [.terminal a]) ∨
      (∃ B : g₂.NT, r₂.output = [.nonterminal B]) ∨
      (∃ B C : g₂.NT, r₂.output = [.nonterminal B, .nonterminal C]) := by
    intro r₂ hr₂; simp only [g₂, Finset.mem_union] at hr₂
    rcases hr₂ with (hr₂ | hr₂) | hr₂
    · simp only [ruleImg, Finset.mem_image] at hr₂; obtain ⟨r, _, rfl⟩ := hr₂
      rcases h1 : r.output with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · exact Or.inl (by simp [mkRHS])
      · cases x with
        | terminal a => exact Or.inr (Or.inl ⟨a, by simp [mkRHS]⟩)
        | nonterminal B => exact hshape_bin (toAtoms [.nonterminal B])
      · rw [hmk_bin]; exact hshape_bin (toAtoms (x :: y :: ys))
    · simp only [termImg, Finset.mem_image] at hr₂; obtain ⟨k, _, rfl⟩ := hr₂
      exact Or.inr (Or.inl ⟨(e.symm k).val, rfl⟩)
    · simp only [tailImg, Finset.mem_image] at hr₂; obtain ⟨l, _, rfl⟩ := hr₂
      exact hshape_bin l
  refine ⟨g₂, hshape, ?_⟩
  let φ₂ : Symbol T g₂.NT → List (Symbol T g.NT)
    | .terminal a => [.terminal a] | .nonterminal (.inl (.inl A)) => [.nonterminal A]
    | .nonterminal (.inl (.inr k)) => [.terminal (e.symm k).val]
    | .nonterminal (.inr l) => l.map atomToSym
  have hbin_φ₂ : ∀ l : List Atom, (binarizeRHS (T := T) l).flatMap φ₂ = l.map atomToSym := by
    intro l
    have h := binarizeRHS_flatMap (T := T) atomToSym l
    have hfun : (fun s : Symbol T (Atom ⊕ List Atom) => match s with
        | .terminal a => [.terminal a]
        | .nonterminal (.inl x) => [atomToSym x]
        | .nonterminal (.inr xs) => xs.map atomToSym) = φ₂ := by
      funext s
      cases s with
      | terminal a => rfl
      | nonterminal x =>
        rcases x with x | xs
        · rcases x with B | k <;> rfl
        · rfl
    rwa [← hfun]
  have hfwd_step :
      ∀ r₂ ∈ g₂.rules, g.Derives (φ₂ (.nonterminal r₂.input)) (r₂.output.flatMap φ₂) := by
    intro r₂ hr₂; simp only [g₂, Finset.mem_union] at hr₂
    rcases hr₂ with (hr₂ | hr₂) | hr₂
    · simp only [ruleImg, Finset.mem_image] at hr₂; obtain ⟨r, hr, rfl⟩ := hr₂
      have hbin : (binarizeRHS (T := T) (toAtoms r.output)).flatMap φ₂ = r.output := by
        rw [hbin_φ₂, htoAtoms_map hr]
      dsimp only
      rcases h1 : r.output with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · simpa [φ₂, mkRHS, h1] using derives_of_rule hr
      · cases x with
        | terminal a => simpa [φ₂, mkRHS, h1] using derives_of_rule hr
        | nonterminal B =>
          rw [h1] at hbin
          simpa [φ₂, mkRHS, h1, hbin] using derives_of_rule hr
      · rw [h1] at hbin
        change g.Derives [.nonterminal r.input] ((mkRHS (x :: y :: ys)).flatMap φ₂)
        rw [hmk_bin, hbin, ← h1]
        exact derives_of_rule hr
    · simp only [termImg, Finset.mem_image] at hr₂; obtain ⟨k, _, rfl⟩ := hr₂
      simp [φ₂, derives_terminal_iff]
    · simp only [tailImg, Finset.mem_image] at hr₂; obtain ⟨l, _, rfl⟩ := hr₂
      simpa [φ₂, hbin_φ₂ l] using Derives.refl (g := g) (l.map atomToSym)
  have htail_derives : ∀ l : List Atom, l ∈ tails₂ → 2 ≤ l.length →
      g₂.Derives [.nonterminal (.inr l)] (l.map fun x => .nonterminal (.inl x)) := by
    intro l; induction l with
    | nil => intro _ h; simp at h
    | cons p ps ih =>
      intro hl hlen
      have hrule : ⟨.inr (p :: ps), binarizeRHS (p :: ps)⟩ ∈ g₂.rules := by
        simp only [g₂, Finset.mem_union, tailImg, Finset.mem_image]; right; exact ⟨p :: ps, hl, rfl⟩
      rcases ps with _ | ⟨q, _ | ⟨u, us⟩⟩
      · simp at hlen
      · simpa [binarizeRHS] using derives_of_rule hrule
      · have hsub : q :: u :: us ∈ tails₂ := by
          simp only [tails₂, Finset.mem_filter, Finset.mem_biUnion,
            List.mem_toFinset, List.mem_tails] at hl ⊢
          obtain ⟨⟨r, hr, hsuf⟩, _⟩ := hl
          exact ⟨⟨r, hr, (List.suffix_cons _ _).trans hsuf⟩, by simp⟩
        exact (derives_of_rule hrule).trans
          (by simpa [binarizeRHS] using (ih hsub (by simp)).append_left [.nonterminal (.inl p)])
  let injSym : Symbol T g.NT → Symbol T g₂.NT
    | .terminal a => .terminal a | .nonterminal A => .nonterminal (.inl (.inl A))
  have hatom_derives : ∀ x : Atom, g₂.Derives [.nonterminal (.inl x)] [injSym (atomToSym x)]
    | .inl _ => Derives.refl _
    | .inr k => by
      have hrule : ⟨.inl (.inr k), [.terminal (e.symm k).val]⟩ ∈ g₂.rules := by
        simp only [g₂, Finset.mem_union, termImg, Finset.mem_image]
        left; right; exact ⟨k, Finset.mem_univ _, rfl⟩
      simpa [atomToSym, injSym] using derives_of_rule hrule
  have hatoms_derives : ∀ l : List Atom,
      g₂.Derives (l.map fun x => .nonterminal (.inl x)) (l.map fun x => injSym (atomToSym x)) := by
    intro l
    induction l with
    | nil => exact Derives.refl []
    | cons x xs ih => simpa using derives_append (hatom_derives x) ih
  have hbwd_step :
      ∀ r ∈ g.rules, g₂.Derives [injSym (.nonterminal r.input)] (r.output.map injSym) := by
    intro r hr
    have hrule : ⟨.inl (.inl r.input), mkRHS r.output⟩ ∈ g₂.rules := by
      simp only [g₂, Finset.mem_union, ruleImg, Finset.mem_image]
      left; left; exact ⟨r, hr, rfl⟩
    have hbin_aux :
        g₂.Derives (binarizeRHS (toAtoms r.output)) (r.output.map injSym) := by
      have hbin : g₂.Derives (binarizeRHS (toAtoms r.output))
          ((toAtoms r.output).map fun z => .nonterminal (.inl z)) := by
        rcases h2 : toAtoms r.output with _ | ⟨p, _ | ⟨q, _ | ⟨u, us⟩⟩⟩
        · simp [binarizeRHS]; rfl
        · simp [binarizeRHS]; rfl
        · simp [binarizeRHS]; rfl
        · have hmem : q :: u :: us ∈ tails₂ := by
            simp only [tails₂, Finset.mem_filter, Finset.mem_biUnion,
              List.mem_toFinset, List.mem_tails]
            exact ⟨⟨r, hr, by rw [h2]; exact List.suffix_cons _ _⟩, by simp⟩
          simpa [binarizeRHS] using
            (htail_derives (q :: u :: us) hmem (by simp)).append_left [.nonterminal (.inl p)]
      exact hbin.trans (by
        have hend :
            (toAtoms r.output).map (fun z => injSym (atomToSym z)) = r.output.map injSym := by
          have := congrArg (List.map injSym) (htoAtoms_map hr)
          simpa [List.map_map, Function.comp_def] using this
        rw [← hend]; exact hatoms_derives _)
    rcases h1 : r.output with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · simpa [injSym, mkRHS, h1] using derives_of_rule hrule
    · cases x with
      | terminal a => simpa [injSym, mkRHS, h1] using derives_of_rule hrule
      | nonterminal B =>
        have hder := derives_of_rule hrule
        rw [h1] at hder hbin_aux
        exact hder.trans hbin_aux
    · have hder := derives_of_rule hrule
      rw [h1, hmk_bin] at hder
      rw [h1] at hbin_aux
      exact hder.trans hbin_aux
  ext w; simp only [mem_language_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hsim := derives_map_of_rule_sim φ₂ hfwd_step h
    have hmap : (w.map Symbol.terminal).flatMap φ₂ = w.map Symbol.terminal := by
      have : ∀ l : List T, (l.map Symbol.terminal).flatMap φ₂ = l.map Symbol.terminal := by
        intro l; induction l with
        | nil => rfl
        | cons _ _ ih => simp [φ₂, ih]
      exact this w
    simpa [g₂, φ₂, hmap] using hsim
  · have hsim := derives_map_sym_of_rule_sim injSym hbwd_step h
    have hmap : (w.map Symbol.terminal).map injSym = w.map Symbol.terminal := by
      simp [List.map_map, Function.comp_def, injSym]
    simpa [g₂, injSym, hmap] using hsim

private lemma elimUnits_of_preWeakCNF {T : Type*} (g₂ : ContextFreeGrammar T)
    (hshape : ∀ r ∈ g₂.rules, r.output = [] ∨ (∃ a : T, r.output = [.terminal a]) ∨
      (∃ B : g₂.NT, r.output = [.nonterminal B]) ∨
      (∃ B C : g₂.NT, r.output = [.nonterminal B, .nonterminal C])) :
    ∃ g₃ : ContextFreeGrammar T, g₃.IsWeakCNF ∧ g₃.language = g₂.language := by
  classical
  let UnitStep (A B : g₂.NT) : Prop := ⟨A, [.nonterminal B]⟩ ∈ g₂.rules
  let UnitReach := Relation.ReflTransGen UnitStep
  let rules₃ : Finset (ContextFreeRule T g₂.NT) :=
    (g₂.rules.image ContextFreeRule.input).biUnion fun A =>
      (g₂.rules.filter fun r =>
        UnitReach A r.input ∧ ¬ ∃ B : g₂.NT, r.output = [.nonterminal B]).image
          fun r => ⟨A, r.output⟩
  let g₃ : ContextFreeGrammar T := ⟨g₂.NT, g₂.initial, rules₃⟩
  have hweak : g₃.IsWeakCNF := by
    intro r₃ hr₃
    simp only [g₃, rules₃, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hr₃
    obtain ⟨A, _, r, ⟨hr, _, hnot⟩, rfl⟩ := hr₃
    rcases hshape r hr with h0 | ⟨a, ha⟩ | ⟨B, hB⟩ | ⟨B, C, hBC⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨a, ha⟩)
    · exact (hnot ⟨B, hB⟩).elim
    · exact Or.inr (Or.inr ⟨B, C, hBC⟩)
  have hunit_der : ∀ {A B}, UnitReach A B → g₂.Derives [.nonterminal A] [.nonterminal B] := by
    intro A B h
    induction h with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (derives_of_rule hs)
  have hbwd : ∀ (n : ℕ) {X : Symbol T g₂.NT} {w : List T} (t : g₂.ParseTree X w), t.size ≤ n →
      ∀ B A : g₂.NT, X = .nonterminal B → UnitReach A B → w ∈ g₃.languageAt A := by
    intro n; induction n with
    | zero => intro _ _ t hsz; have := t.size_pos; omega
    | succ n ih =>
      intro X w t hsz; cases t with
      | leaf => intro _ _ hX; cases hX
      | node r hr f =>
        intro B A hX hAB; cases hX
        have hfsz : f.size ≤ n := by simp only [ParseTree.size_node] at hsz; omega
        have hmk : ∀ hnot : ¬ ∃ Y : g₂.NT, r.output = [.nonterminal Y],
            ⟨A, r.output⟩ ∈ g₃.rules := fun hnot => by
          simp only [g₃, rules₃, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
          refine ⟨A, ?_, r, ⟨hr, hAB, hnot⟩, rfl⟩
          induction hAB using Relation.ReflTransGen.head_induction_on with
          | refl => exact ⟨r, hr, rfl⟩
          | head hs _ _ => exact ⟨_, hs, rfl⟩
        rcases hshape r hr with hout | ⟨a, hout⟩ | ⟨C, hout⟩ | ⟨C, D, hout⟩
        · obtain rfl := forest_nil_eq (Forest.cast hout rfl f)
          exact nil_mem_languageAt_of_rule (by rw [← hout]; exact hmk (by simp [hout]))
        · obtain ⟨t₁, _⟩ := forest_singleton_size (Forest.cast hout rfl f); cases t₁
          exact mem_languageAt_of_terminal_rule (by rw [← hout]; exact hmk (by simp [hout]))
        · obtain ⟨t₁, hsz₁⟩ := forest_singleton_size (Forest.cast hout rfl f)
          rw [forest_size_cast] at hsz₁
          have hstep : UnitStep r.input C := by
            have hr' : (⟨r.input, [.nonterminal C]⟩ : ContextFreeRule T g₂.NT) ∈ g₂.rules := by
              cases r; dsimp only at hout; subst hout; exact hr
            exact hr'
          exact ih t₁ (by omega) C A rfl (hAB.trans (Relation.ReflTransGen.single hstep))
        · obtain ⟨w₁, w₂, t₁, t₂, rfl, hsz₁₂⟩ := forest_pair_size (Forest.cast hout rfl f)
          rw [forest_size_cast] at hsz₁₂
          exact mem_languageAt_of_binary_rule (by rw [← hout]; exact hmk (by simp [hout]))
            (ih t₁ (by omega) C C rfl .refl) (ih t₂ (by omega) D D rfl .refl)
  refine ⟨g₃, hweak, ?_⟩
  ext w; simp only [mem_language_iff]
  constructor
  · intro h
    have hsim := derives_map_sym_of_rule_sim (g₁ := g₃) (g₂ := g₂) id (fun r₃ hr₃ => by
      simp only [g₃, rules₃, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hr₃
      obtain ⟨A, _, r, ⟨hr, hreach, _⟩, rfl⟩ := hr₃
      simpa using (hunit_der hreach).trans (derives_of_rule hr)) h
    simpa [g₃] using hsim
  · intro h; rw [derives_singleton_iff_nonempty_parseTree] at h; obtain ⟨t⟩ := h
    exact hbwd t.size t le_rfl g₂.initial g₂.initial rfl .refl

end WeakCNF

section ShrinkNT

/-- The subtype of nonterminals actually occurring in `g`: either `g.initial` or appearing as the
input or inside the output of some rule of `g`. -/
abbrev UsedNT {T : Type*} (g : ContextFreeGrammar T) : Type :=
  { A : g.NT // A = g.initial ∨ ∃ r ∈ g.rules, A = r.input ∨ .nonterminal A ∈ r.output }

/-- Definitional unfolding of `ContextFreeGrammar.UsedNT`. -/
theorem usedNT_def {T : Type*} (g : ContextFreeGrammar T) :
    UsedNT g = { A : g.NT //
      A = g.initial ∨ ∃ r ∈ g.rules, A = r.input ∨ .nonterminal A ∈ r.output } := rfl

noncomputable instance instFintypeUsedNT {T : Type*} (g : ContextFreeGrammar T) :
    Fintype (UsedNT g) := by
  classical
  let s : List (Symbol T g.NT) → List g.NT :=
    List.filterMap (fun x => match x with | .terminal _ => none | .nonterminal A => some A)
  have hs : ∀ A : g.NT, ∀ l : List (Symbol T g.NT), A ∈ s l ↔ .nonterminal A ∈ l := by
    intro A l
    simp only [s, List.mem_filterMap]
    constructor
    · rintro ⟨x, hx, hfx⟩
      cases x with
      | terminal a => simp at hfx
      | nonterminal B => simp only [Option.some.injEq] at hfx; subst hfx; exact hx
    · intro h; exact ⟨.nonterminal A, h, rfl⟩
  refine Fintype.subtype
    (insert g.initial (g.rules.biUnion fun r => insert r.input (s r.output).toFinset))
    (fun A => ?_)
  simp [Finset.mem_insert, Finset.mem_biUnion, hs]

private noncomputable def projUsedSym {T : Type*} (g : ContextFreeGrammar T) :
    Symbol T g.NT → Symbol T (UsedNT g)
  | .terminal a => .terminal a
  | .nonterminal B =>
    @dite _ (B = g.initial ∨ ∃ r ∈ g.rules, B = r.input ∨ .nonterminal B ∈ r.output)
      (Classical.propDecidable _)
      (fun hB => .nonterminal ⟨B, hB⟩)
      (fun _ => .nonterminal ⟨g.initial, Or.inl rfl⟩)

private lemma projUsedSym_nonterminal {T : Type*} {g : ContextFreeGrammar T} {B : g.NT}
    (hB : B = g.initial ∨ ∃ r ∈ g.rules, B = r.input ∨ .nonterminal B ∈ r.output) :
    projUsedSym g (.nonterminal B) = .nonterminal ⟨B, hB⟩ :=
  dite_eq_left hB

private def liftUsedSym {T : Type*} {g : ContextFreeGrammar T} :
    Symbol T (UsedNT g) → Symbol T g.NT
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal A.val

private lemma liftUsedSym_projUsedSym {T : Type*} {g : ContextFreeGrammar T}
    {x : Symbol T g.NT}
    (hx : ∀ B : g.NT, x = .nonterminal B →
      B = g.initial ∨ ∃ r ∈ g.rules, B = r.input ∨ .nonterminal B ∈ r.output) :
    liftUsedSym (projUsedSym g x) = x := by
  cases x with
  | terminal a => rfl
  | nonterminal B =>
    rw [projUsedSym_nonterminal (hx B rfl)]
    rfl

private lemma map_liftUsedSym_projUsedSym {T : Type*} {g : ContextFreeGrammar T}
    (s : List (Symbol T g.NT))
    (hs : ∀ B : g.NT, .nonterminal B ∈ s →
      B = g.initial ∨ ∃ r ∈ g.rules, B = r.input ∨ .nonterminal B ∈ r.output) :
    (s.map (projUsedSym g)).map liftUsedSym = s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons,
      liftUsedSym_projUsedSym (fun B hB => hs B (hB ▸ List.mem_cons_self)),
      ih (fun B hB => hs B (List.mem_cons_of_mem _ hB))]

/-- Shrink any context-free grammar `g` to its finite subtype `UsedNT g` of nonterminals that
actually occur as `g.initial` or in some rule of `g`. -/
noncomputable def shrinkNT {T : Type*} (g : ContextFreeGrammar T) : ContextFreeGrammar T where
  NT := UsedNT g
  initial := ⟨g.initial, Or.inl rfl⟩
  rules := by
    classical
    let p : Symbol T g.NT → Symbol T (UsedNT g)
      | .terminal a => .terminal a
      | .nonterminal B =>
        if hB : B = g.initial ∨ ∃ r ∈ g.rules, B = r.input ∨ .nonterminal B ∈ r.output then
          .nonterminal ⟨B, hB⟩
        else .nonterminal ⟨g.initial, Or.inl rfl⟩
    exact g.rules.attach.image fun ⟨r, hr⟩ =>
      ⟨⟨r.input, Or.inr ⟨r, hr, Or.inl rfl⟩⟩, r.output.map p⟩

@[simp] theorem shrinkNT_NT {T : Type*} (g : ContextFreeGrammar T) :
    g.shrinkNT.NT = UsedNT g := rfl

@[simp] theorem shrinkNT_initial {T : Type*} (g : ContextFreeGrammar T) :
    g.shrinkNT.initial = ⟨g.initial, Or.inl rfl⟩ := rfl

private lemma mem_shrinkNT_rules_iff {T : Type*} (g : ContextFreeGrammar T)
    (r' : ContextFreeRule T g.shrinkNT.NT) :
    r' ∈ g.shrinkNT.rules ↔
      ∃ (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules),
        (r' : ContextFreeRule T (UsedNT g)) =
          ⟨⟨r.input, Or.inr ⟨r, hr, Or.inl rfl⟩⟩, r.output.map (projUsedSym g)⟩ := by
  classical
  let f : { r : ContextFreeRule T g.NT // r ∈ g.rules } → ContextFreeRule T (UsedNT g) :=
    fun q => ⟨⟨q.val.input, Or.inr ⟨q.val, q.property, Or.inl rfl⟩⟩,
      q.val.output.map (projUsedSym g)⟩
  have hfun : (fun q : { r : ContextFreeRule T g.NT // r ∈ g.rules } =>
      (⟨⟨q.val.input, Or.inr ⟨q.val, q.property, Or.inl rfl⟩⟩,
        q.val.output.map (fun x => match x with
        | .terminal a => Symbol.terminal a
        | .nonterminal B =>
          if hB : B = g.initial ∨ ∃ r ∈ g.rules, B = r.input ∨ .nonterminal B ∈ r.output then
            Symbol.nonterminal ⟨B, hB⟩
          else Symbol.nonterminal ⟨g.initial, Or.inl rfl⟩)⟩ :
        ContextFreeRule T (UsedNT g))) = f := by
    funext ⟨r, hr⟩
    have hp : (fun x : Symbol T g.NT => match x with
        | .terminal a => (Symbol.terminal a : Symbol T (UsedNT g))
        | .nonterminal B =>
          if hB : B = g.initial ∨ ∃ r ∈ g.rules, B = r.input ∨ .nonterminal B ∈ r.output then
            .nonterminal ⟨B, hB⟩
          else .nonterminal ⟨g.initial, Or.inl rfl⟩) = projUsedSym g := by
      funext x
      cases x with
      | terminal a => rfl
      | nonterminal B =>
        dsimp [projUsedSym]
        split_ifs <;> rfl
    simp [f, hp]
  have hmem : ∀ (r₀ : ContextFreeRule T (UsedNT g)) (s : Finset (ContextFreeRule T (UsedNT g))),
      s = g.rules.attach.image f →
      (r₀ ∈ s ↔ ∃ (r : ContextFreeRule T g.NT) (hr : r ∈ g.rules), r₀ = f ⟨r, hr⟩) := by
    rintro r₀ s rfl
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨r, hr⟩, _, heq⟩; exact ⟨r, hr, heq.symm⟩
    · rintro ⟨r, hr, heq⟩; exact ⟨⟨r, hr⟩, Finset.mem_attach _ _, heq.symm⟩
  exact hmem r' g.shrinkNT.rules (by dsimp [shrinkNT]; rw [hfun])

/-- `shrinkNT` preserves weak Chomsky normal form. -/
theorem shrinkNT_isWeakCNF {T : Type*} {g : ContextFreeGrammar T} (hg : g.IsWeakCNF) :
    g.shrinkNT.IsWeakCNF := by
  intro r' hr'
  rw [mem_shrinkNT_rules_iff] at hr'
  obtain ⟨r, hr, heq⟩ := hr'
  have hr_out : (r' : ContextFreeRule T (UsedNT g)).output = r.output.map (projUsedSym g) :=
    congrArg ContextFreeRule.output heq
  change (r' : ContextFreeRule T (UsedNT g)).output = [] ∨
    (∃ a : T, (r' : ContextFreeRule T (UsedNT g)).output = [.terminal a]) ∨
    (∃ B C : UsedNT g,
      (r' : ContextFreeRule T (UsedNT g)).output = [.nonterminal B, .nonterminal C])
  rw [hr_out]
  rcases hg r hr with hout | ⟨a, hout⟩ | ⟨B, C, hout⟩
  · exact Or.inl (by simp [hout])
  · exact Or.inr (Or.inl ⟨a, by simp [hout, projUsedSym]⟩)
  · have hB : B = g.initial ∨ ∃ r₀ ∈ g.rules, B = r₀.input ∨ .nonterminal B ∈ r₀.output :=
      Or.inr ⟨r, hr, Or.inr (by simp [hout])⟩
    have hC : C = g.initial ∨ ∃ r₀ ∈ g.rules, C = r₀.input ∨ .nonterminal C ∈ r₀.output :=
      Or.inr ⟨r, hr, Or.inr (by simp [hout])⟩
    exact Or.inr (Or.inr ⟨⟨B, hB⟩, ⟨C, hC⟩, by
      simp [hout, projUsedSym_nonterminal hB, projUsedSym_nonterminal hC]⟩)

/-- `shrinkNT` preserves strict Chomsky normal form. -/
theorem shrinkNT_isCNF {T : Type*} {g : ContextFreeGrammar T} (hg : g.IsCNF) :
    g.shrinkNT.IsCNF := by
  intro r' hr'
  rw [mem_shrinkNT_rules_iff] at hr'
  obtain ⟨r, hr, heq⟩ := hr'
  have hr_out : (r' : ContextFreeRule T (UsedNT g)).output = r.output.map (projUsedSym g) :=
    congrArg ContextFreeRule.output heq
  change (∃ a : T, (r' : ContextFreeRule T (UsedNT g)).output = [.terminal a]) ∨
    (∃ B C : UsedNT g,
      (r' : ContextFreeRule T (UsedNT g)).output = [.nonterminal B, .nonterminal C])
  rw [hr_out]
  rcases hg r hr with ⟨a, hout⟩ | ⟨B, C, hout⟩
  · exact Or.inl ⟨a, by simp [hout, projUsedSym]⟩
  · have hB : B = g.initial ∨ ∃ r₀ ∈ g.rules, B = r₀.input ∨ .nonterminal B ∈ r₀.output :=
      Or.inr ⟨r, hr, Or.inr (by simp [hout])⟩
    have hC : C = g.initial ∨ ∃ r₀ ∈ g.rules, C = r₀.input ∨ .nonterminal C ∈ r₀.output :=
      Or.inr ⟨r, hr, Or.inr (by simp [hout])⟩
    exact Or.inr ⟨⟨B, hB⟩, ⟨C, hC⟩, by
      simp [hout, projUsedSym_nonterminal hB, projUsedSym_nonterminal hC]⟩

private lemma shrinkNT_derives_proj {T : Type*} (g : ContextFreeGrammar T)
    {u v : List (Symbol T g.NT)} (h : g.Derives u v) :
    g.shrinkNT.Derives (u.map (projUsedSym g)) (v.map (projUsedSym g)) := by
  refine derives_map_sym_of_rule_sim (g₁ := g) (g₂ := g.shrinkNT) (projUsedSym g) (fun r hr => ?_) h
  have hrin : r.input = g.initial ∨
      ∃ r₀ ∈ g.rules, r.input = r₀.input ∨ .nonterminal r.input ∈ r₀.output :=
    Or.inr ⟨r, hr, Or.inl rfl⟩
  have hmem : (⟨⟨r.input, hrin⟩, r.output.map (projUsedSym g)⟩ :
      ContextFreeRule T g.shrinkNT.NT) ∈ g.shrinkNT.rules :=
    (mem_shrinkNT_rules_iff g _).mpr ⟨r, hr, rfl⟩
  have hder := derives_of_rule (g := g.shrinkNT) hmem
  change g.shrinkNT.Derives [projUsedSym g (.nonterminal r.input)] (r.output.map (projUsedSym g))
  rw [projUsedSym_nonterminal hrin]
  exact hder

/-- `shrinkNT` preserves the language at every occurring nonterminal. -/
theorem shrinkNT_languageAt {T : Type*} (g : ContextFreeGrammar T) (A : g.shrinkNT.NT) :
    g.shrinkNT.languageAt A = g.languageAt A.val := by
  ext w
  simp only [mem_languageAt_iff]
  constructor
  · intro hw
    have hsim : g.Derives ([Symbol.nonterminal (A : UsedNT g)].map liftUsedSym)
        ((w.map Symbol.terminal).map liftUsedSym) := by
      refine derives_map_sym_of_rule_sim (g₁ := g.shrinkNT) (g₂ := g) liftUsedSym
        (fun r' hr' => ?_) hw
      rw [mem_shrinkNT_rules_iff] at hr'
      obtain ⟨r, hr, heq⟩ := hr'
      have heq_in :
          (r' : ContextFreeRule T (UsedNT g)).input = ⟨r.input, Or.inr ⟨r, hr, Or.inl rfl⟩⟩ :=
        congrArg ContextFreeRule.input heq
      have heq_out : (r' : ContextFreeRule T (UsedNT g)).output = r.output.map (projUsedSym g) :=
        congrArg ContextFreeRule.output heq
      change g.Derives [liftUsedSym (.nonterminal (r' : ContextFreeRule T (UsedNT g)).input)]
        ((r' : ContextFreeRule T (UsedNT g)).output.map liftUsedSym)
      rw [heq_in, heq_out, liftUsedSym,
        map_liftUsedSym_projUsedSym r.output (fun B hB => Or.inr ⟨r, hr, Or.inr hB⟩)]
      exact derives_of_rule hr
    have hmap : (w.map Symbol.terminal).map (liftUsedSym (g := g)) = w.map Symbol.terminal := by
      simp [List.map_map, Function.comp_def, liftUsedSym]
    simpa [liftUsedSym, hmap] using hsim
  · intro hw
    have hsim := shrinkNT_derives_proj g hw
    have hmap : (w.map Symbol.terminal).map (projUsedSym g) = w.map Symbol.terminal := by
      simp [List.map_map, Function.comp_def, projUsedSym]
    have hinit : projUsedSym g (.nonterminal A.val) = .nonterminal (A : UsedNT g) :=
      projUsedSym_nonterminal A.property
    change g.shrinkNT.Derives [Symbol.nonterminal (A : UsedNT g)] (w.map Symbol.terminal)
    simpa [hinit, hmap] using hsim

/-- Shrinking to `UsedNT g` preserves the generated language. -/
theorem shrinkNT_language {T : Type*} (g : ContextFreeGrammar T) :
    g.shrinkNT.language = g.language := by
  simpa [language_eq_languageAt_initial, shrinkNT_initial] using
    shrinkNT_languageAt g ⟨g.initial, Or.inl rfl⟩

/-- `shrinkNT` preserves reducedness. -/
theorem shrinkNT_isReduced_of_used {T : Type*} {g : ContextFreeGrammar T}
    (hess : ∀ A : g.NT,
      (A = g.initial ∨ ∃ r ∈ g.rules, A = r.input ∨ .nonterminal A ∈ r.output) →
      g.IsEssentialAt A)
    (hreach : ∀ A : g.NT,
      (A = g.initial ∨ ∃ r ∈ g.rules, A = r.input ∨ .nonterminal A ∈ r.output) →
      g.IsReachable A) :
    g.shrinkNT.IsReduced := by
  refine ⟨fun A => ?_, fun (A : UsedNT g) => ?_⟩
  · obtain ⟨w, hw⟩ := hess A.val A.property
    exact ⟨w, by rw [shrinkNT_languageAt]; exact hw⟩
  · obtain ⟨s, hgen, hAs⟩ := hreach A.val A.property
    have hsim := shrinkNT_derives_proj g hgen
    have hgen' : g.shrinkNT.Generates (s.map (projUsedSym g)) := by
      simpa [Generates, shrinkNT_initial, projUsedSym_nonterminal (g := g) (Or.inl rfl)] using hsim
    refine ⟨s.map (projUsedSym g), hgen', ?_⟩
    have hmem : projUsedSym g (.nonterminal A.val) ∈ s.map (projUsedSym g) :=
      List.mem_map_of_mem hAs
    change Symbol.nonterminal A ∈ s.map (projUsedSym g)
    rwa [projUsedSym_nonterminal A.property] at hmem

/-- `shrinkNT` preserves reducedness. -/
theorem shrinkNT_isReduced {T : Type*} {g : ContextFreeGrammar T} (hg : g.IsReduced) :
    g.shrinkNT.IsReduced :=
  shrinkNT_isReduced_of_used (fun A _ => hg.1 A) (fun A _ => hg.2 A)

end ShrinkNT

end ContextFreeGrammar

section NormalFormAndClosure

open ContextFreeGrammar

namespace Language

open ContextFreeGrammar

noncomputable section

section NormalFormTheorems

/-- Every context-free language is generated by a grammar in weak Chomsky normal form. -/
theorem IsContextFree.exists_weakCNF {T : Type*} {L : Language T} (hL : L.IsContextFree) :
    ∃ g : ContextFreeGrammar T, g.IsWeakCNF ∧ g.language = L := by
  obtain ⟨g, rfl⟩ := hL
  obtain ⟨g₂, hshape, hlang₂⟩ := ContextFreeGrammar.exists_preWeakCNF_of_cfg g
  obtain ⟨g₃, hweak, hlang₃⟩ := ContextFreeGrammar.elimUnits_of_preWeakCNF g₂ hshape
  exact ⟨g₃, hweak, hlang₃.trans hlang₂⟩

/-- Every context-free language is generated by a weak-CNF grammar with a `Fintype` of
nonterminals. -/
theorem IsContextFree.exists_weakCNF_fintype {T : Type*} {L : Language T}
    (hL : L.IsContextFree) :
    ∃ g : ContextFreeGrammar T, Nonempty (Fintype g.NT) ∧ g.IsWeakCNF ∧ g.language = L := by
  obtain ⟨g, hweak, hlang⟩ := hL.exists_weakCNF
  exact ⟨g.shrinkNT, ⟨inferInstanceAs (Fintype (UsedNT g))⟩,
    shrinkNT_isWeakCNF hweak, (shrinkNT_language g).trans hlang⟩

/-- Every nonempty context-free language is generated by a reduced grammar in weak Chomsky normal
form whose nonterminal type is finite. -/
theorem IsContextFree.exists_weakCNF_isReduced {T : Type*} {L : Language T}
    (hL : L.IsContextFree) (hne : ∃ w : List T, w ∈ L) :
    ∃ g : ContextFreeGrammar T,
      Nonempty (Fintype g.NT) ∧ g.IsWeakCNF ∧ g.IsReduced ∧ g.language = L := by
  obtain ⟨g₀, hweak₀, rfl⟩ := hL.exists_weakCNF
  classical
  let ProdSet : Finset g₀.NT :=
    (insert g₀.initial (g₀.rules.image ContextFreeRule.input)).filter
      fun A => ∃ w : List T, w ∈ g₀.languageAt A
  let g₁ : ContextFreeGrammar T :=
    { NT := g₀.NT
      initial := g₀.initial
      rules := g₀.rules.filter fun r =>
        r.input ∈ ProdSet ∧ ∀ B : g₀.NT, .nonterminal B ∈ r.output → B ∈ ProdSet }
  have hweak₁ : g₁.IsWeakCNF := fun r hr => hweak₀ r (Finset.mem_filter.mp hr).1
  have htree : ∀ (n : ℕ) {X : Symbol T g₀.NT} {u : List T} (t' : g₀.ParseTree X u),
      t'.size ≤ n → (∀ A : g₀.NT, X = .nonterminal A → A ∈ ProdSet) →
      g₁.Derives [X] (u.map .terminal) := by
    intro n; induction n with
    | zero => intro _ _ t' hsz; have := t'.size_pos; omega
    | succ n ih =>
      intro X u t' hsz hroot
      cases t' with
      | leaf => exact Derives.refl _
      | node r hr fs =>
        have hfsz : fs.size ≤ n := by simp only [ParseTree.size_node] at hsz; omega
        have hr_in : r.input ∈ ProdSet := hroot r.input rfl
        have hfor : ∀ {s : List (Symbol T g₀.NT)} {v : List T} (f' : g₀.Forest s v),
            f'.size ≤ n → (∀ B : g₀.NT, .nonterminal B ∈ s → B ∈ ProdSet) ∧
              g₁.Derives s (v.map .terminal) := by
          intro s; induction s with
          | nil =>
            intro v f' _
            cases f'
            exact ⟨fun _ h => by simp at h, Derives.refl _⟩
          | cons X₀ s₀ ihs =>
            intro v f' hf'sz
            cases f' with
            | cons t₀ f₀ =>
              have ht₀sz : t₀.size ≤ n := by simp only [Forest.size_cons] at hf'sz; omega
              have hf₀sz : f₀.size ≤ n := by simp only [Forest.size_cons] at hf'sz; omega
              have hX₀ : ∀ B : g₀.NT, X₀ = .nonterminal B → B ∈ ProdSet := by
                intro B hB
                subst hB
                cases t₀ with
                | node r' hr' f₀' =>
                  simp only [ProdSet, Finset.mem_filter, Finset.mem_insert]
                  exact ⟨Or.inr (Finset.mem_image.mpr ⟨r', hr', rfl⟩),
                    _, (mem_languageAt_iff _ _ _).mpr
                      ((derives_singleton_iff_nonempty_parseTree).mpr ⟨.node r' hr' f₀'⟩)⟩
              have ih₁ := ihs f₀ hf₀sz
              refine ⟨fun B hB => ?_, ?_⟩
              · rcases List.mem_cons.mp hB with rfl | hB'
                · exact hX₀ B rfl
                · exact ih₁.1 B hB'
              · simp only [List.map_append]
                exact derives_append (ih t₀ ht₀sz hX₀) ih₁.2
        have hfor_f := hfor fs hfsz
        have hr₁ : r ∈ g₁.rules := Finset.mem_filter.mpr ⟨hr, hr_in, hfor_f.1⟩
        exact (derives_of_rule (g := g₁) hr₁).trans hfor_f.2
  have hlang₁ : g₁.language = g₀.language := by
    ext w; simp only [mem_language_iff]
    constructor
    · intro h
      simpa using derives_map_sym_of_rule_sim (g₁ := g₁) (g₂ := g₀) id (fun r hr => by
        simpa using derives_of_rule (Finset.mem_filter.mp hr).1) h
    · intro h
      rw [derives_singleton_iff_nonempty_parseTree] at h
      obtain ⟨t⟩ := h
      refine htree t.size t le_rfl fun A hA => ?_
      cases hA
      simp only [ProdSet, Finset.mem_filter, Finset.mem_insert]
      exact ⟨Or.inl rfl, w, (mem_languageAt_iff _ _ _).mpr
        ((derives_singleton_iff_nonempty_parseTree).mpr ⟨t⟩)⟩
  have hprod_ne : ∀ A : g₁.NT, A ∈ ProdSet → ∃ w : List T, w ∈ g₁.languageAt A := by
    intro A hA
    have hA' := (Finset.mem_filter.mp hA).2
    obtain ⟨w₀, hw₀⟩ := hA'
    rw [mem_languageAt_iff, derives_singleton_iff_nonempty_parseTree] at hw₀
    obtain ⟨t⟩ := hw₀
    exact ⟨w₀, (mem_languageAt_iff _ _ _).mpr
      (htree t.size t le_rfl fun B hB => by
        have hBeq : B = A := by cases hB; rfl
        rw [hBeq]; exact hA)⟩
  let g₂ : ContextFreeGrammar T :=
    { NT := g₁.NT
      initial := g₁.initial
      rules := g₁.rules.filter fun r => g₁.IsReachable r.input }
  have hweak₂ : g₂.IsWeakCNF := fun r hr => hweak₁ r (Finset.mem_filter.mp hr).1
  have hder₁₂ : ∀ {s : List (Symbol T g₁.NT)}, g₁.Generates s →
      ∀ {v : List (Symbol T g₁.NT)}, g₁.Derives s v → g₂.Derives s v := by
    intro s hs v hv
    induction hv with
    | refl => exact Derives.refl _
    | @tail b c hsb hbc ih =>
      obtain ⟨r, hr, hrew⟩ := hbc
      have hreach : g₁.IsReachable r.input :=
        ⟨b, hs.trans hsb, hrew.nonterminal_input_mem⟩
      have hr₂ : r ∈ g₂.rules := Finset.mem_filter.mpr ⟨hr, hreach⟩
      exact ih.trans (Relation.ReflTransGen.single ⟨r, hr₂, hrew⟩)
  have hlang₂ : g₂.language = g₁.language := by
    ext w; simp only [mem_language_iff]
    constructor
    · intro h
      simpa using derives_map_sym_of_rule_sim (g₁ := g₂) (g₂ := g₁) id (fun r hr => by
        simpa using derives_of_rule (Finset.mem_filter.mp hr).1) h
    · intro h; exact hder₁₂ (Derives.refl _) h
  have hused_ess : ∀ A : g₂.NT,
      (A = g₂.initial ∨ ∃ r ∈ g₂.rules, A = r.input ∨ .nonterminal A ∈ r.output) →
      g₂.IsEssentialAt A := by
    intro A hA
    have hA_prod : A ∈ ProdSet := by
      rcases hA with rfl | ⟨r, hr, rfl | hmem⟩
      · obtain ⟨w, hw⟩ := hne
        have hw₀ : w ∈ g₀.language := hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, w, hw₀⟩
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.1
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2 A hmem
    obtain ⟨w, hw₁⟩ := hprod_ne A hA_prod
    have hA_reach : g₁.IsReachable A := by
      rcases hA with rfl | ⟨r, hr, rfl | hmem⟩
      · exact g₁.isReachable_initial
      · exact (Finset.mem_filter.mp hr).2
      · obtain ⟨s, hgen, hrin⟩ := (Finset.mem_filter.mp hr).2
        exact isReachable_of_derives ⟨s, hgen, hrin⟩
          (derives_of_rule (Finset.mem_filter.mp hr).1) hmem
    obtain ⟨s, hgen, hAs⟩ := hA_reach
    obtain ⟨p, q, rfl⟩ := List.append_of_mem hAs
    have hder_transfer : ∀ {s : List (Symbol T g₁.NT)},
        g₁.Derives [.nonterminal A] s → g₂.Derives [.nonterminal A] s := by
      intro s hder
      induction hder with
      | refl => exact Derives.refl _
      | @tail b c hAb hbc ih =>
        obtain ⟨r, hr, hrew⟩ := hbc
        have hreach_r : g₁.IsReachable r.input := by
          have hstep : g₁.Generates (p ++ b ++ q) :=
            hgen.trans (by
              simpa [List.append_assoc] using
                (ContextFreeGrammar.Derives.append_right
                  (ContextFreeGrammar.Derives.append_left hAb p) q))
          exact ⟨p ++ b ++ q, hstep, by simp [hrew.nonterminal_input_mem]⟩
        exact ih.trans
          (Relation.ReflTransGen.single ⟨r, Finset.mem_filter.mpr ⟨hr, hreach_r⟩, hrew⟩)
    exact ⟨w, (mem_languageAt_iff _ _ _).mpr (hder_transfer hw₁)⟩
  have hused_reach : ∀ A : g₂.NT,
      (A = g₂.initial ∨ ∃ r ∈ g₂.rules, A = r.input ∨ .nonterminal A ∈ r.output) →
      g₂.IsReachable A := by
    intro A hA
    rcases hA with rfl | ⟨r, hr, rfl | hmem⟩
    · exact g₂.isReachable_initial
    · obtain ⟨s, hgen, hrin⟩ := (Finset.mem_filter.mp hr).2
      exact ⟨s, hder₁₂ (Derives.refl _) hgen, hrin⟩
    · obtain ⟨s, hgen, hrin⟩ := (Finset.mem_filter.mp hr).2
      exact isReachable_of_derives ⟨s, hder₁₂ (Derives.refl _) hgen, hrin⟩ (derives_of_rule hr) hmem
  exact ⟨g₂.shrinkNT, ⟨inferInstanceAs (Fintype (UsedNT g₂))⟩, shrinkNT_isWeakCNF hweak₂,
    shrinkNT_isReduced_of_used hused_ess hused_reach,
    (shrinkNT_language g₂).trans (hlang₂.trans hlang₁)⟩

end NormalFormTheorems

end

end Language
