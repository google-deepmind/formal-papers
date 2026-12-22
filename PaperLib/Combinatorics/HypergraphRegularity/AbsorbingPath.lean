module
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Data.ZMod.Basic
import PaperLib.Combinatorics.HypergraphRegularity.RobustTupleSampler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public section
open Finset Fintype
namespace Digraph
theorem head?_ofFn_eq {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α) :
  (List.ofFn f).head? = some (f ⟨0, hn⟩) := by
 have h1 : List.ofFn f ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
 rw [List.head?_eq_some_head h1, List.head_eq_getElem_zero, List.getElem_ofFn]

theorem getLast?_ofFn_eq {α : Type*} {n : ℕ} (hn : 0 < n) (f : Fin n → α) :
  (List.ofFn f).getLast? = some (f ⟨n - 1, by omega⟩) := by
 have h1 : List.ofFn f ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
 rw [List.getLast?_eq_some_getLast h1, List.getLast_eq_getElem, List.getElem_ofFn]
 congr 2; exact Fin.ext (by dsimp; rw [List.length_ofFn])

theorem nodup_ofFn_of_inj {α : Type*} {n : ℕ} {f : Fin n → α} (hf : Function.Injective f) :
  (List.ofFn f).Nodup := by
 rw [List.Nodup, List.pairwise_iff_getElem]
 intro i j hi hj hij
 rw [List.getElem_ofFn, List.getElem_ofFn]
 intro heq
 have := Fin.mk.inj (hf heq)
 omega

theorem isChain_ofFn {α : Type*} {R : α → α → Prop} {n : ℕ} (f : Fin n → α)
  (h : ∀ (i : ℕ) (hi : i + 1 < n), R (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
  (List.ofFn f).IsChain R := by
 rw [List.isChain_iff_getElem]
 intro i hi
 rw [List.length_ofFn] at hi
 rw [List.getElem_ofFn, List.getElem_ofFn]
 exact h i hi

theorem pairwise_ofFn_of_ne {α : Type*} {R : α → α → Prop} {n : ℕ} (f : Fin n → α)
  (h : ∀ i j : Fin n, i ≠ j → R (f i) (f j)) :
  (List.ofFn f).Pairwise R := by
 rw [List.pairwise_iff_getElem]
 intro i j hi hj hij
 rw [List.length_ofFn] at hi hj
 rw [List.getElem_ofFn, List.getElem_ofFn]
 exact h ⟨i, hi⟩ ⟨j, hj⟩ (fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega)

private lemma l1 {α : Type*} {c : List α} (h2 : 2 ≤ c.length) {a b : α}
  (hh : c.head? = some a) (hl : c.getLast? = some b) :
  c = a :: (c.tail.dropLast ++ [b]) := by
 match c with
 | [] => simp at h2
 | [_] => simp at h2
 | x :: y :: rest =>
  simp only [List.head?_cons, Option.some.injEq] at hh
  subst hh
  have h3 : y :: rest ≠ [] := List.cons_ne_nil y rest
  have h4 : (y :: rest).getLast h3 = b := by
   have h1 : (y :: rest).getLast? = some b := by simpa using hl
   rw [List.getLast?_eq_some_getLast h3, Option.some.injEq] at h1
   exact h1
  simp only [List.tail_cons]
  rw [← h4, List.dropLast_append_getLast h3]

private lemma l2 {α : Type*} {c : List α} (h5 : c.Nodup)
  (h2 : 2 ≤ c.length) {a b : α} (hh : c.head? = some a) (hl : c.getLast? = some b) :
  c.tail.dropLast.Nodup ∧ c.tail.dropLast.length = c.length - 2 ∧
  (∀ w ∈ c.tail.dropLast, w ∈ c ∧ w ≠ a ∧ w ≠ b) := by
 have h3 := l1 h2 hh hl
 have h1 : (a :: (c.tail.dropLast ++ [b])).Nodup := h3 ▸ h5
 rw [List.nodup_cons, List.nodup_append] at h1
 refine ⟨h1.2.1, ?_, fun w hw ↦ ?_⟩
 ·have h4 := congrArg List.length h3
  simp only [List.length_cons, List.length_append, List.length_nil] at h4
  omega
 ·refine ⟨?_, ?_, ?_⟩
  ·rw [h3]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hw)
  ·intro hwa; exact h1.1 (hwa ▸ List.mem_append_left _ hw)
  ·intro hwb; exact h1.2.2.2 w hw b (List.mem_singleton_self b) hwb

private lemma l3 {V : Type*} (D : Digraph V) {p c q : List V}
  (hp : p ≠ []) (hq : q ≠ []) (h2 : 2 ≤ c.length)
  (ha : p.IsChain D.Adj) (hd : c.IsChain D.Adj) (hc : q.IsChain D.Adj)
  (hf : p.getLast? = c.head?) (he : c.getLast? = q.head?) :
  (p ++ c.tail.dropLast ++ q) ≠ [] ∧
  (p ++ c.tail.dropLast ++ q).IsChain D.Adj ∧
  (p ++ c.tail.dropLast ++ q).head? = p.head? ∧
  (p ++ c.tail.dropLast ++ q).getLast? = q.getLast? := by
 have h9 : p ++ c.tail.dropLast ++ q ≠ [] := by
  intro h; simp [hp] at h
 have h7 : (p ++ c.tail.dropLast ++ q).head? = p.head? := by
  rw [List.append_assoc, List.head?_append_of_ne_nil _ hp]
 have h8 : (p ++ c.tail.dropLast ++ q).getLast? = q.getLast? := by
  rw [List.getLast?_append_of_ne_nil _ hq]
 refine ⟨h9, ?_, h7, h8⟩
 set a := p.getLast hp
 set b := q.head hq
 have h4 : c.head? = some a := by rw [← hf, List.getLast?_eq_some_getLast hp]
 have h5 : c.getLast? = some b := by rw [he, List.head?_eq_some_head hq]
 have h6 := l1 h2 h4 h5
 have h1 : (a :: (c.tail.dropLast ++ [b])).IsChain D.Adj := h6 ▸ hd
 cases hm : c.tail.dropLast with
 | nil =>
  rw [hm] at h1
  simp only [List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true] at h1
  rw [List.append_nil, List.isChain_append]
  refine ⟨ha, hc, fun x hx y hy ↦ ?_⟩
  rw [List.getLast?_eq_some_getLast hp, Option.mem_def, Option.some.injEq] at hx
  rw [List.head?_eq_some_head hq, Option.mem_def, Option.some.injEq] at hy
  exact hx ▸ hy ▸ h1
 | cons m ms =>
  rw [hm] at h1
  simp only [List.cons_append, List.isChain_cons_cons] at h1
  have h3 : ((m :: ms) ++ [b]).IsChain D.Adj := h1.2
  rw [List.isChain_append] at h3
  have hb : (p ++ (m :: ms)).IsChain D.Adj := by
   rw [List.isChain_append]
   refine ⟨ha, h3.1, fun x hx y hy ↦ ?_⟩
   rw [List.getLast?_eq_some_getLast hp, Option.mem_def, Option.some.injEq] at hx
   simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
   exact hx ▸ hy ▸ h1.1
  rw [List.isChain_append]
  refine ⟨hb, hc, fun x hx y hy ↦ ?_⟩
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil m ms)] at hx
  rw [List.head?_eq_some_head hq, Option.mem_def, Option.some.injEq] at hy
  exact hy ▸ h3.2.2 x hx b (by simp)

theorem chain_flatten_of_links {V : Type*} (D : Digraph V) (L : List (List V))
  (hL_ne : L ≠ [])
  (hL_ok : ∀ p ∈ L, p ≠ [] ∧ p.Nodup ∧ p.IsChain D.Adj)
  (hL_pw : L.Pairwise fun p q ↦ ∀ v, v ∈ p → v ∉ q)
  (hL_link : L.IsChain fun p q ↦ ∀ a ∈ p.getLast?, ∀ b ∈ q.head?, D.Adj a b) :
  L.flatten ≠ [] ∧ L.flatten.Nodup ∧ L.flatten.IsChain D.Adj ∧
  L.flatten.head? = (L.head hL_ne).head? ∧
  L.flatten.getLast? = (L.getLast hL_ne).getLast? := by
 induction L with
 | nil => exact (hL_ne rfl).elim
 | cons p rest ih =>
  cases rest with
  | nil =>
   obtain ⟨hp_ne, hp_nod, hp_ch⟩ := hL_ok p (by simp)
   simp [hp_ne, hp_nod, hp_ch]
  | cons q rest' =>
   have h9 : q :: rest' ≠ [] := List.cons_ne_nil q rest'
   have h2 := List.pairwise_cons.mp hL_pw
   have h1 := List.isChain_cons_cons.mp hL_link
   obtain ⟨hp_ne, hp_nod, hp_ch⟩ := hL_ok p (by simp)
   obtain ⟨h7, h8, h4, h5, h6⟩ := ih h9 (fun r hr ↦ hL_ok r (List.mem_cons_of_mem _ hr)) h2.2 h1.2
   rw [List.flatten_cons]
   refine ⟨by intro h; simp [hp_ne] at h, ?_, ?_, ?_, ?_⟩
   ·rw [List.nodup_append]
    refine ⟨hp_nod, h8, fun a ha b hb hab ↦ ?_⟩
    obtain ⟨r, hr, h3⟩ := List.mem_flatten.mp hb
    exact h2.1 r hr a ha (hab ▸ h3)
   ·rw [List.isChain_append]
    refine ⟨hp_ch, h4, fun a ha b hb ↦ ?_⟩
    rw [h5] at hb
    exact h1.1 a ha b hb
   ·rw [List.head?_append_of_ne_nil _ hp_ne]; rfl
   ·rw [List.getLast?_append_of_ne_nil _ h7, h6]; simp

theorem exists_greedy_inj_assign {α β : Type*}
  (b₀ : β) (U : Finset α) (avail : α → Finset β) (hcard : ∀ x ∈ U, #U ≤ #(avail x)) :
  ∃ f : α → β, (∀ x ∈ U, f x ∈ avail x) ∧ Set.InjOn f U := by
 classical
 induction U using Finset.induction_on with
 | empty => exact ⟨fun _ ↦ b₀, by simp, by simp⟩
 | @insert x U' hxU' ih =>
  have h6 : ∀ y ∈ U', #U' ≤ #(avail y) := fun y hy ↦ by
   have h1 := hcard y (mem_insert_of_mem hy)
   rw [card_insert_of_notMem hxU'] at h1
   omega
  obtain ⟨f', h8, h7⟩ := ih h6
  have hc : 0 < #(avail x \ U'.image f') := by
   have h1 := hcard x (mem_insert_self x U')
   rw [card_insert_of_notMem hxU'] at h1
   have h2 := card_sdiff_add_card_inter (avail x) (U'.image f')
   have h3 : #(avail x ∩ U'.image f') ≤ #U' := (card_le_card inter_subset_right).trans card_image_le
   omega
  obtain ⟨b, hb⟩ := card_pos.mp hc
  obtain ⟨h5, h4⟩ := mem_sdiff.mp hb
  refine ⟨Function.update f' x b, fun y hy ↦ ?_, ?_⟩
  ·rcases mem_insert.mp hy with rfl | hy'
   ·simp [h5]
   ·have hne : y ≠ x := fun h ↦ hxU' (h ▸ hy')
    simp [Function.update_of_ne hne, h8 y hy']
  ·intro y₁ hy₁ y₂ hy₂ heq
   rcases mem_insert.mp hy₁ with h1 | hy₁' <;> rcases mem_insert.mp hy₂ with h2 | hy₂'
   ·exact h1.trans h2.symm
   ·have hne : y₂ ≠ x := fun h ↦ hxU' (h ▸ hy₂')
    rw [h1, Function.update_self, Function.update_of_ne hne] at heq
    exact (h4 (mem_image.mpr ⟨y₂, hy₂', heq.symm⟩)).elim
   ·have hne : y₁ ≠ x := fun h ↦ hxU' (h ▸ hy₁')
    rw [h2, Function.update_self, Function.update_of_ne hne] at heq
    exact (h4 (mem_image.mpr ⟨y₁, hy₁', heq⟩)).elim
   ·have h9 : y₁ ≠ x := fun h ↦ hxU' (h ▸ hy₁')
    have ha : y₂ ≠ x := fun h ↦ hxU' (h ▸ hy₂')
    rw [Function.update_of_ne h9, Function.update_of_ne ha] at heq
    exact h7 hy₁' hy₂' heq

theorem hamilton_equiv_of_cycle_list {V : Type*} [Fintype V] (D : Digraph V)
  (L : List V) (hpos : 0 < Fintype.card V) (hnod : L.Nodup) (hlen : L.length = Fintype.card V)
  (hch : L.IsChain D.Adj) (hclose : ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, D.Adj a b) :
  ∃ ψ : ZMod (Fintype.card V) ≃ V, ∀ t : ZMod (Fintype.card V), D.Adj (ψ t) (ψ (t + 1)) := by
 have : NeZero (Fintype.card V) := ⟨hpos.ne'⟩
 let f : ZMod (Fintype.card V) → V := fun t ↦ L[t.val]'(by rw [hlen]; exact ZMod.val_lt t)
 have h2 : Function.Injective f := by
  intro t₁ t₂ heq
  have h3 := (List.Nodup.getElem_inj_iff hnod).mp heq
  exact ZMod.val_injective _ h3
 let ψ : ZMod (Fintype.card V) ≃ V :=
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h2, ZMod.card _⟩)
 refine ⟨ψ, fun t ↦ ?_⟩
 change D.Adj (f t) (f (t + 1))
 dsimp only [f]
 have hb : t.val < Fintype.card V := ZMod.val_lt t
 by_cases ha : t.val + 1 < Fintype.card V
 ·have h8 : (t + 1).val = t.val + 1 := by
   have hcast : ((t.val + 1 : ℕ) : ZMod (Fintype.card V)) = t + 1 := by
    rw [Nat.cast_succ, ZMod.natCast_zmod_val]
   rw [← hcast, ZMod.val_natCast_of_lt ha]
  have hadj := List.isChain_iff_getElem.mp hch t.val (by omega)
  simp only [h8]
  exact hadj
 ·have h4 : t.val = L.length - 1 := by omega
  have h7 : t + 1 = 0 := by
   have hcast : ((t.val + 1 : ℕ) : ZMod (Fintype.card V)) = t + 1 := by
    rw [Nat.cast_succ, ZMod.natCast_zmod_val]
   rw [← hcast, show t.val + 1 = Fintype.card V by omega, CharP.cast_eq_zero]
  have h9 : (t + 1).val = 0 := by rw [h7, ZMod.val_zero]
  have h1 : L ≠ [] := by intro h; simp [h] at hlen; omega
  have h6 : L[t.val]'(by omega) ∈ L.getLast? := by
   rw [List.getLast?_eq_some_getLast h1, List.getLast_eq_getElem, Option.mem_def, Option.some.injEq]
   congr 1
   exact h4.symm
  have h5 : L[0]'(by omega) ∈ L.head? := by
   rw [List.head?_eq_some_head h1, List.head_eq_getElem_zero, Option.mem_def]
  have hadj := hclose _ h6 _ h5
  simp only [h9]
  exact hadj

private lemma l4 {V : Type*} (D : Digraph V) {m : ℕ} (hm : 1 ≤ m)
  (g : Fin (2 * (2 * m + 1)) → V) (hO : Function.Injective g)
  (hV : ∀ i : Fin (2 * m + 1), D.Adj (g ⟨2 * i.val, by omega⟩) (g ⟨2 * i.val + 1, by omega⟩))
  (Q : Fin (2 * m) → List V)
  (hK : ∀ j : Fin (2 * m), Q j ≠ [] ∧ (Q j).Nodup ∧ (Q j).IsChain D.Adj)
  (h5 : ∀ j : Fin (2 * m), (Q j).head? = some (g ⟨2 * j.val + 1, by omega⟩))
  (h6 : ∀ j : Fin (2 * m), (Q j).getLast? = some (g ⟨2 * j.val + 2, by omega⟩))
  (hM : ∀ j₁ j₂ : Fin (2 * m), j₁ ≠ j₂ → ∀ w, w ∈ Q j₁ → w ∉ Q j₂)
  (hc : ∀ j : Fin (2 * m), g ⟨0, by omega⟩ ∉ Q j)
  (hd : ∀ j : Fin (2 * m), g ⟨4 * m + 1, by omega⟩ ∉ Q j) :
  ∃ P_out : List V, P_out ≠ [] ∧ P_out.Nodup ∧ P_out.IsChain D.Adj ∧
   P_out.head? = some (g ⟨0, by omega⟩) ∧
   P_out.getLast? = some (g ⟨4 * m + 1, by omega⟩) ∧
   (∀ w, w ∈ P_out ↔
    w = g ⟨0, by omega⟩ ∨ w = g ⟨4 * m + 1, by omega⟩ ∨ ∃ j : Fin (2 * m), w ∈ Q j) ∧
   (∀ x : V, IsAbsGadget D (by omega : 1 ≤ 2 * m + 1) x g → x ∉ P_out → ∃ P_in : List V,
     P_in ≠ [] ∧ P_in.Nodup ∧ P_in.IsChain D.Adj ∧
     P_in.head? = some (g ⟨0, by omega⟩) ∧
     P_in.getLast? = some (g ⟨4 * m + 1, by omega⟩) ∧
     ∀ w, w ∈ P_in ↔ w = x ∨ w ∈ P_out) := by
 let v2 : Fin (2 * m + 2) → List V := fun i ↦
  if h0 : i.val = 0 then [g ⟨0, by omega⟩]
  else if hL : i.val = 2 * m + 1 then [g ⟨4 * m + 1, by omega⟩]
  else Q ⟨i.val - 1, by omega⟩
 let L_out : List (List V) := List.ofFn v2
 have h8 : L_out ≠ [] := by
  intro h; have := congrArg List.length h; simp [L_out] at this
 have ho : ∀ p ∈ L_out, p ≠ [] ∧ p.Nodup ∧ p.IsChain D.Adj := by
  intro p hp; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; dsimp only [v2]
  split_ifs <;> first
   | exact ⟨by simp, List.nodup_singleton _, List.isChain_singleton _⟩
   | exact hK _
 have hq : L_out.Pairwise fun p q ↦ ∀ w, w ∈ p → w ∉ q := by
  refine pairwise_ofFn_of_ne v2 fun i j hij w hwi hwj ↦ ?_
  dsimp only [v2] at hwi hwj
  split_ifs at hwi hwj <;> try simp only [List.mem_singleton] at hwi hwj
  all_goals first
   | exact hij (Fin.ext (by omega))
   | exact hc _ (hwi ▸ hwj) | exact hc _ (hwj ▸ hwi)
   | exact hd _ (hwi ▸ hwj) | exact hd _ (hwj ▸ hwi)
   | (have := Fin.mk.inj (hO (hwi.symm.trans hwj)); omega)
   | exact hM _ _
      (fun h ↦ hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) w hwi hwj
 have hn : L_out.IsChain fun p q ↦ ∀ a ∈ p.getLast?, ∀ b ∈ q.head?, D.Adj a b := by
  refine isChain_ofFn v2 fun i hi a ha b hb ↦ ?_
  have hstep_adj : ∀ {x y : Fin (2 * (2 * m + 1))},
    x.val = 2 * i → y.val = 2 * i + 1 → D.Adj (g x) (g y) := fun {x y} hx hy ↦ by
   have hT : x = ⟨2 * i, by omega⟩ := Fin.ext hx
   have hU : y = ⟨2 * i + 1, by omega⟩ := Fin.ext hy
   rw [hT, hU]; exact hV ⟨i, by omega⟩
  by_cases h0 : i = 0
  ·subst h0
   simp only [v2, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega,
    show (1 : ℕ) ≠ 2 * m + 1 by omega, List.getLast?_singleton, h5, Option.mem_def,
    Option.some.injEq] at ha hb
   subst ha; subst hb; exact hstep_adj rfl rfl
  ·by_cases hL : i = 2 * m
   ·subst hL
    simp only [v2, h0, ↓reduceDIte, show 2 * m ≠ 2 * m + 1 by omega, show 2 * m + 1 ≠ 0 by omega,
     List.head?_singleton, h6, Option.mem_def, Option.some.injEq] at ha hb
    subst ha; subst hb; exact hstep_adj (by dsimp only; omega) (by dsimp only; omega)
   ·simp only [v2, h0, ↓reduceDIte, show i ≠ 2 * m + 1 by omega,
     show i + 1 ≠ 0 by omega, show i + 1 ≠ 2 * m + 1 by omega,
     h6, h5, Option.mem_def, Option.some.injEq] at ha hb
    subst ha; subst hb; exact hstep_adj (by dsimp only; omega) (by dsimp only; omega)
 obtain ⟨hI, hJ, hD, hE, hG⟩ := chain_flatten_of_links D L_out h8 ho hq hn
 have hF : L_out.flatten.head? = some (g ⟨0, by omega⟩) := by
  rw [hE]
  have h2 := head?_ofFn_eq (by omega : 0 < 2 * m + 2) v2
  rw [List.head?_eq_some_head h8, Option.some.injEq] at h2; rw [h2]; simp [v2]
 have hH : L_out.flatten.getLast? = some (g ⟨4 * m + 1, by omega⟩) := by
  rw [hG]
  have h2 := getLast?_ofFn_eq (by omega : 0 < 2 * m + 2) v2
  rw [List.getLast?_eq_some_getLast h8, Option.some.injEq] at h2; rw [h2]; simp [v2]
 have h9 : ∀ w, w ∈ L_out.flatten ↔
   w = g ⟨0, by omega⟩ ∨ w = g ⟨4 * m + 1, by omega⟩ ∨ ∃ j : Fin (2 * m), w ∈ Q j := by
  intro w; simp only [List.mem_flatten, L_out, List.mem_ofFn]
  constructor
  ·rintro ⟨p, ⟨i, rfl⟩, hw⟩; dsimp only [v2] at hw
   split_ifs at hw
   ·exact Or.inl (List.mem_singleton.mp hw)
   ·exact Or.inr (Or.inl (List.mem_singleton.mp hw))
   ·exact Or.inr (Or.inr ⟨⟨i.val - 1, by omega⟩, hw⟩)
  ·rintro (rfl | rfl | ⟨j, hj⟩)
   ·exact ⟨v2 ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩, by simp [v2]⟩
   ·exact ⟨v2 ⟨2 * m + 1, by omega⟩, ⟨⟨2 * m + 1, by omega⟩, rfl⟩, by simp [v2]⟩
   ·refine ⟨v2 ⟨j.val + 1, by omega⟩, ⟨⟨j.val + 1, by omega⟩, rfl⟩, ?_⟩
    simp only [v2, show j.val + 1 ≠ 0 by omega, show j.val + 1 ≠ 2 * m + 1 by omega, ↓reduceDIte]
    exact (Fin.ext (by dsimp only; omega) : j = ⟨j.val + 1 - 1, by omega⟩) ▸ hj
 refine ⟨L_out.flatten, hI, hJ, hD, hF, hH, h9, ?_⟩
 intro x hgad hxnot
 obtain ⟨_, hf, _, hQ, hN, hP⟩ := (isAbsGadget_iff D _ x g).mp hgad
 have he : ∀ j : Fin (2 * m), x ∉ Q j := fun j hj ↦ hxnot ((h9 x).mpr (Or.inr (Or.inr ⟨j, hj⟩)))
 let v1 : Fin (2 * m + 3) → List V := fun i ↦
  if h0 : i.val = 0 then [g ⟨0, by omega⟩]
  else if h1 : i.val ≤ m then Q ⟨2 * (i.val - 1) + 1, by omega⟩
  else if h2 : i.val = m + 1 then [x]
  else if h3 : i.val ≤ 2 * m + 1 then Q ⟨2 * (i.val - m - 2), by omega⟩
  else [g ⟨4 * m + 1, by omega⟩]
 let L_in : List (List V) := List.ofFn v1
 have h7 : L_in ≠ [] := by
  intro h; have := congrArg List.length h; simp [L_in] at this
 have hh : ∀ p ∈ L_in, p ≠ [] ∧ p.Nodup ∧ p.IsChain D.Adj := by
  intro p hp; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; dsimp only [v1]
  split_ifs <;> first
   | exact ⟨by simp, List.nodup_singleton _, List.isChain_singleton _⟩
   | exact hK _
 have hl : L_in.Pairwise fun p q ↦ ∀ w, w ∈ p → w ∉ q := by
  refine pairwise_ofFn_of_ne v1 fun i j hij w hwi hwj ↦ ?_
  dsimp only [v1] at hwi hwj
  split_ifs at hwi hwj <;> try simp only [List.mem_singleton] at hwi hwj
  all_goals first
   | exact hij (Fin.ext (by omega))
   | exact hc _ (hwi ▸ hwj) | exact hc _ (hwj ▸ hwi)
   | exact hd _ (hwi ▸ hwj) | exact hd _ (hwj ▸ hwi)
   | exact he _ (hwi ▸ hwj) | exact he _ (hwj ▸ hwi)
   | exact hf _ (hwi.symm.trans hwj) | exact hf _ (hwj.symm.trans hwi)
   | (have := Fin.mk.inj (hO (hwi.symm.trans hwj)); omega)
   | exact hM _ _
      (fun h ↦ hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) w hwi hwj
 have hg : L_in.IsChain fun p q ↦ ∀ a ∈ p.getLast?, ∀ b ∈ q.head?, D.Adj a b := by
  refine isChain_ofFn v1 fun i hi a ha b hb ↦ ?_
  have hstep_adj : ∀ (k : ℕ) (hk : k < 2 * m) {u v : Fin (2 * (2 * m + 1))},
    u.val = 2 * k → v.val = 2 * (k + 1) + 1 → D.Adj (g u) (g v) := fun k hk {u v} hu hv ↦ by
   have hR : u = ⟨2 * k, by omega⟩ := Fin.ext hu
   have hS : v = ⟨2 * (k + 1) + 1, by omega⟩ := Fin.ext hv
   rw [hR, hS]; exact hQ ⟨k, by omega⟩
  by_cases h0 : i = 0
  ·subst h0
   simp only [v1, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega,
    show (1 : ℕ) ≤ m by omega, List.getLast?_singleton, h5, Option.mem_def,
    Option.some.injEq] at ha hb
   subst ha; subst hb; exact hstep_adj 0 (by omega) rfl rfl
  ·by_cases h1 : i < m
   ·simp only [v1, h0, ↓reduceDIte, show i ≤ m by omega, show i + 1 ≠ 0 by omega,
     show i + 1 ≤ m by omega, h6, h5, Option.mem_def, Option.some.injEq] at ha hb
    subst ha; subst hb
    exact hstep_adj (2 * i) (by omega) (by dsimp only; omega) (by dsimp only; omega)
   ·by_cases h2 : i = m
    ·subst i
     simp only [v1, h0, ↓reduceDIte, le_rfl, show m + 1 ≠ 0 by omega,
      show ¬ m + 1 ≤ m by omega, List.head?_singleton, h6, Option.mem_def,
      Option.some.injEq] at ha hb
     subst ha; subst hb
     exact (congrArg (D.Adj · x) (congrArg g (Fin.ext (by dsimp only; omega)))).mpr hN
    ·by_cases h3 : i = m + 1
     ·subst h3
      simp only [v1, show m + 1 ≠ 0 by omega, show ¬ m + 1 ≤ m by omega, ↓reduceDIte,
       show m + 1 + 1 ≠ 0 by omega, show ¬ m + 1 + 1 ≤ m by omega,
       show m + 1 + 1 ≠ m + 1 by omega, show m + 1 + 1 ≤ 2 * m + 1 by omega,
       List.getLast?_singleton, h5, Option.mem_def, Option.some.injEq] at ha hb
      subst ha; subst hb
      exact (congrArg (D.Adj x) (congrArg g (Fin.ext (by dsimp only; omega)))).mpr hP
     ·by_cases h4 : i ≤ 2 * m
      ·simp only [v1, h0, ↓reduceDIte, show ¬ i ≤ m by omega, show i ≠ m + 1 by omega,
        show i ≤ 2 * m + 1 by omega, show i + 1 ≠ 0 by omega, show ¬ i + 1 ≤ m by omega,
        show i + 1 ≠ m + 1 by omega, show i + 1 ≤ 2 * m + 1 by omega,
        h6, h5, Option.mem_def, Option.some.injEq] at ha hb
       subst ha; subst hb
       exact hstep_adj (2 * (i - m - 2) + 1) (by omega) (by dsimp only; omega)
        (by dsimp only; omega)
      ·simp only [v1, h0, ↓reduceDIte, show ¬ i ≤ m by omega, show i ≠ m + 1 by omega,
        show i ≤ 2 * m + 1 by omega, show i + 1 ≠ 0 by omega, show ¬ i + 1 ≤ m by omega,
        show i + 1 ≠ m + 1 by omega, show ¬ i + 1 ≤ 2 * m + 1 by omega,
        List.head?_singleton, h6, Option.mem_def, Option.some.injEq] at ha hb
       subst ha; subst hb
       exact hstep_adj (2 * m - 1) (by omega) (by dsimp only; omega) (by dsimp only; omega)
 obtain ⟨hB, hC, hr, hs, hz⟩ := chain_flatten_of_links D L_in h7 hh hl hg
 have ht : L_in.flatten.head? = some (g ⟨0, by omega⟩) := by
  rw [hs]
  have h2 := head?_ofFn_eq (by omega : 0 < 2 * m + 3) v1
  rw [List.head?_eq_some_head h7, Option.some.injEq] at h2; rw [h2]; simp [v1]
 have hA : L_in.flatten.getLast? = some (g ⟨4 * m + 1, by omega⟩) := by
  rw [hz]
  have h2 := getLast?_ofFn_eq (by omega : 0 < 2 * m + 3) v1
  rw [List.getLast?_eq_some_getLast h7, Option.some.injEq] at h2
  rw [h2]
  simp only [v1, show 2 * m + 3 - 1 ≠ 0 by omega, show ¬ 2 * m + 3 - 1 ≤ m by omega,
   show 2 * m + 3 - 1 ≠ m + 1 by omega, show ¬ 2 * m + 3 - 1 ≤ 2 * m + 1 by omega, ↓reduceDIte]
  rfl
 refine ⟨L_in.flatten, hB, hC, hr, ht, hA, fun w ↦ ?_⟩
 rw [h9, List.mem_flatten]; simp only [L_in, List.mem_ofFn]
 constructor
 ·rintro ⟨p, ⟨i, rfl⟩, hw⟩; dsimp only [v1] at hw
  split_ifs at hw
  ·exact Or.inr (Or.inl (List.mem_singleton.mp hw))
  ·exact Or.inr (Or.inr (Or.inr ⟨⟨2 * (i.val - 1) + 1, by omega⟩, hw⟩))
  ·exact Or.inl (List.mem_singleton.mp hw)
  ·exact Or.inr (Or.inr (Or.inr ⟨⟨2 * (i.val - m - 2), by omega⟩, hw⟩))
  ·exact Or.inr (Or.inr (Or.inl (List.mem_singleton.mp hw)))
 ·rintro (rfl | rfl | rfl | ⟨j, hj⟩)
  ·refine ⟨v1 ⟨m + 1, by omega⟩, ⟨⟨m + 1, by omega⟩, rfl⟩, ?_⟩
   simp only [v1, show m + 1 ≠ 0 by omega, show ¬ m + 1 ≤ m by omega, ↓reduceDIte,
    List.mem_singleton]
  ·exact ⟨v1 ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩, by simp [v1]⟩
  ·refine ⟨v1 ⟨2 * m + 2, by omega⟩, ⟨⟨2 * m + 2, by omega⟩, rfl⟩, ?_⟩
   simp only [v1, show 2 * m + 2 ≠ 0 by omega, show ¬ 2 * m + 2 ≤ m by omega,
    show 2 * m + 2 ≠ m + 1 by omega, show ¬ 2 * m + 2 ≤ 2 * m + 1 by omega, ↓reduceDIte,
    List.mem_singleton]
  ·by_cases hW : j.val % 2 = 1
   ·refine ⟨v1 ⟨j.val / 2 + 1, by omega⟩, ⟨⟨j.val / 2 + 1, by omega⟩, rfl⟩, ?_⟩
    simp only [v1, show j.val / 2 + 1 ≠ 0 by omega, show j.val / 2 + 1 ≤ m by omega, ↓reduceDIte]
    exact (Fin.ext (by dsimp only; omega) : j = ⟨2 * (j.val / 2 + 1 - 1) + 1, by omega⟩) ▸ hj
   ·refine ⟨v1 ⟨j.val / 2 + m + 2, by omega⟩, ⟨⟨j.val / 2 + m + 2, by omega⟩, rfl⟩, ?_⟩
    simp only [v1, show j.val / 2 + m + 2 ≠ 0 by omega, show ¬ j.val / 2 + m + 2 ≤ m by omega,
     show j.val / 2 + m + 2 ≠ m + 1 by omega, show j.val / 2 + m + 2 ≤ 2 * m + 1 by omega,
     ↓reduceDIte]
    exact (Fin.ext (by dsimp only; omega) :
     j = ⟨2 * (j.val / 2 + m + 2 - m - 2), by omega⟩) ▸ hj

private lemma l5 {V : Type*} [Fintype V]
  (D : Digraph V) [DecidableRel D.Adj] {η₀ τ ν : ℝ}
  (hA : 0 < ν) (hB : ν ≤ τ) (hC : 64 * τ ≤ η₀) (hz : η₀ ≤ 1 / 2)
  (hy : 8 / ν ≤ (Fintype.card V : ℝ))
  (hx : ∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
   (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
   (#S : ℝ) + ν * (Fintype.card V : ℝ) ≤
    (#(univ.filter fun v ↦ ν * (Fintype.card V : ℝ) ≤ #(S.filter fun u ↦ D.Adj u v)) : ℝ))
  (hv : ∀ v : V, η₀ * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) ∧
   η₀ * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ))
  (pairs : List (V × V)) (Base : Finset V)
  (hg : ∀ pr ∈ pairs, pr.1 ≠ pr.2)
  (hu : (#Base : ℝ) + (pairs.length : ℝ) * ((⌊4 / ν⌋₊ + 4 : ℕ) : ℝ) ≤
   (ν / 2) * (Fintype.card V : ℝ)) :
  ∃ (qs : List (List V)) (_hlen : qs.length = pairs.length), (∀ (i : ℕ) (hi : i < pairs.length),
    let q := qs[i]'(by omega)
    q.Nodup ∧ q.IsChain D.Adj ∧ 2 ≤ q.length ∧ q.length ≤ ⌊4 / ν⌋₊ + 4 ∧
    q.head? = some (pairs[i].1) ∧ q.getLast? = some (pairs[i].2) ∧
    ∀ w ∈ q.tail.dropLast, w ∉ Base) ∧
   (∀ (i j : ℕ) (hi : i < pairs.length) (hj : j < pairs.length), i ≠ j →
    ∀ w ∈ (qs[i]'(by omega)).tail.dropLast, w ∉ (qs[j]'(by omega)).tail.dropLast) := by
 classical
 induction pairs generalizing Base with
 | nil =>
  exact ⟨[], rfl, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
   fun _ _ hi _ _ ↦ (Nat.not_lt_zero _ hi).elim⟩
 | cons pr rest ih =>
  have ht : (0 : ℝ) ≤ ((⌊4 / ν⌋₊ + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have he : (#Base : ℝ) ≤ (ν / 2) * (Fintype.card V : ℝ) := by
   have h1 : (0 : ℝ) ≤ ((pr :: rest).length : ℝ) * ((⌊4 / ν⌋₊ + 4 : ℕ) : ℝ) := by positivity
   linarith
  obtain ⟨q, hd, hk, ha, hl, hb, hc, hh⟩ :=
   exists_short_dirPath_avoiding D hA hB hC hz hy hx hv Base he
    (hg pr (by simp))
  have h8 := l2 hd ha hb hc
  let v1 : Finset V := Base ∪ q.tail.dropLast.toFinset
  have hs : (#v1 : ℝ) ≤ (#Base : ℝ) + ((⌊4 / ν⌋₊ + 4 : ℕ) : ℝ) := by
   have h1 : #v1 ≤ #Base + #q.tail.dropLast.toFinset := card_union_le _ _
   have h2 : #q.tail.dropLast.toFinset ≤ ⌊4 / ν⌋₊ + 4 := by
    rw [List.toFinset_card_of_nodup h8.1, h8.2.1]; omega
   have h3 : #v1 ≤ #Base + (⌊4 / ν⌋₊ + 4) := by omega
   exact_mod_cast h3
  have hf : (#v1 : ℝ) + (rest.length : ℝ) * ((⌊4 / ν⌋₊ + 4 : ℕ) : ℝ) ≤
    (ν / 2) * (Fintype.card V : ℝ) := by
   rw [List.length_cons, Nat.cast_add, Nat.cast_one] at hu
   linarith [show ((rest.length : ℝ) + 1) * ((⌊4 / ν⌋₊ + 4 : ℕ) : ℝ) =
    (rest.length : ℝ) * ((⌊4 / ν⌋₊ + 4 : ℕ) : ℝ) + ((⌊4 / ν⌋₊ + 4 : ℕ) : ℝ) by ring]
  obtain ⟨v2, hm, h9, hn⟩ := ih v1 (fun p hp ↦ hg p (List.mem_cons_of_mem _ hp)) hf
  refine ⟨q :: v2, by simp [hm], ?_, ?_⟩
  ·intro i hi
   cases i with
   | zero =>
    refine ⟨hd, hk, ha, hl, hb, hc, fun w hw ↦ ?_⟩
    obtain ⟨hr, ho, hq⟩ := h8.2.2 w hw
    exact hh w hr ho hq
   | succ i' =>
    have hi' : i' < rest.length := by simpa using hi
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h9 i' hi'
    exact ⟨h1, h2, h3, h4, h5, h6, fun w hw hwB ↦ h7 w hw (mem_union_left _ hwB)⟩
  ·intro i j hi hj hij w hwi hwj
   cases i with
   | zero =>
    cases j with
    | zero => exact hij rfl
    | succ j' =>
     have hj' : j' < rest.length := by simpa using hj
     exact (h9 j' hj').2.2.2.2.2.2 w hwj (mem_union_right _ (List.mem_toFinset.mpr hwi))
   | succ i' =>
    cases j with
    | zero =>
     have hi' : i' < rest.length := by simpa using hi
     exact (h9 i' hi').2.2.2.2.2.2 w hwi (mem_union_right _ (List.mem_toFinset.mpr hwj))
    | succ j' =>
     have hi' : i' < rest.length := by simpa using hi
     have hj' : j' < rest.length := by simpa using hj
     exact hn i' j' hi' hj' (by omega) w hwi hwj

private lemma l6 {V : Type*} (D : Digraph V) {s : ℕ} (hs : 1 ≤ s)
  (blk : Fin s → List V) (C : Fin (s - 1) → List V)
  (he : ∀ i : Fin s, blk i ≠ [] ∧ (blk i).Nodup ∧ (blk i).IsChain D.Adj)
  (hH : ∀ i j : Fin s, i ≠ j → ∀ w, w ∈ blk i → w ∉ blk j)
  (hF : ∀ i : Fin (s - 1), 2 ≤ (C i).length ∧ (C i).Nodup ∧ (C i).IsChain D.Adj ∧
   (blk ⟨i.val, by omega⟩).getLast? = (C i).head? ∧
   (C i).getLast? = (blk ⟨i.val + 1, by omega⟩).head?)
  (hG : ∀ i j : Fin (s - 1), i ≠ j → ∀ w ∈ (C i).tail.dropLast, w ∉ (C j).tail.dropLast)
  (h9 : ∀ (i : Fin s) (j : Fin (s - 1)), ∀ w ∈ blk i, w ∉ (C j).tail.dropLast) :
  ∃ P : List V, P ≠ [] ∧ P.Nodup ∧ P.IsChain D.Adj ∧ P.head? = (blk ⟨0, by omega⟩).head? ∧
   P.getLast? = (blk ⟨s - 1, by omega⟩).getLast? ∧
   ∀ w, w ∈ P ↔ (∃ i : Fin s, w ∈ blk i) ∨ (∃ j : Fin (s - 1), w ∈ (C j).tail.dropLast) := by
 have hE : ∀ (t : ℕ) (ht : t < s), ∃ P : List V, P ≠ [] ∧ P.Nodup ∧ P.IsChain D.Adj ∧
    P.head? = (blk ⟨0, by omega⟩).head? ∧
    P.getLast? = (blk ⟨t, ht⟩).getLast? ∧
    ∀ w, w ∈ P ↔ (∃ i : Fin s, i.val ≤ t ∧ w ∈ blk i) ∨
     (∃ j : Fin (s - 1), j.val < t ∧ w ∈ (C j).tail.dropLast) := by
  intro t
  induction t with
  | zero =>
   intro ht
   obtain ⟨h1, h2, h3⟩ := he ⟨0, ht⟩
   refine ⟨blk ⟨0, ht⟩, h1, h2, h3, rfl, rfl, fun w ↦ ?_⟩
   constructor
   ·intro hw; exact Or.inl ⟨⟨0, ht⟩, le_rfl, hw⟩
   ·rintro (⟨i, hi, hw⟩ | ⟨j, hj, _⟩)
    ·have hq : i = ⟨0, ht⟩ := Fin.ext (by dsimp; omega)
     exact hq ▸ hw
    ·omega
  | succ t' ih =>
   intro ht
   obtain ⟨P', ho, hp, hl, hm, hn, h6⟩ := ih (by omega)
   let j₀ : Fin (s - 1) := ⟨t', by omega⟩
   let i₁ : Fin s := ⟨t' + 1, ht⟩
   obtain ⟨h8, hk, hh, hc, hd⟩ := hF j₀
   obtain ⟨h7, hg, hf⟩ := he i₁
   have hz : (C j₀).tail.dropLast.Nodup := by
    have h1 : (blk ⟨t', by omega⟩).getLast? = some ((blk ⟨t', by omega⟩).getLast (he _).1) :=
     List.getLast?_eq_some_getLast _
    have h2 : (blk i₁).head? = some ((blk i₁).head h7) := List.head?_eq_some_head _
    exact (l2 hk h8 (hc.symm.trans h1)
     (hd.trans h2)).1
   obtain ⟨hD, hA, hB, hC⟩ := l3 D ho h7 h8 hl hh hf (hn.trans hc) hd
   refine ⟨P' ++ (C j₀).tail.dropLast ++ blk i₁, hD, ?_, hA, hB.trans hm, hC, fun w ↦ ?_⟩
   ·rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hp, hz, fun a ha b hb hab ↦ ?_⟩, hg, fun a ha b hb hab ↦ ?_⟩
    ·subst hab
     rcases (h6 a).mp ha with ⟨i, hi, hwa⟩ | ⟨j, hj, hwa⟩
     ·exact h9 i j₀ a hwa hb
     ·exact hG j j₀ (fun h ↦ by have := congrArg Fin.val h; dsimp [j₀] at this; omega)
       a hwa hb
    ·subst hab
     rcases List.mem_append.mp ha with haP | haC
     ·rcases (h6 a).mp haP with ⟨i, hi, hwa⟩ | ⟨j, hj, hwa⟩
      ·exact hH i i₁
        (fun h ↦ by have := congrArg Fin.val h; dsimp [i₁] at this; omega) a hwa hb
      ·exact h9 i₁ j a hb hwa
     ·exact h9 i₁ j₀ a hb haC
   ·simp only [List.mem_append, h6]
    constructor
    ·rintro (((⟨i, hi, hw⟩ | ⟨j, hj, hw⟩) | hwC) | hwB)
     ·exact Or.inl ⟨i, by omega, hw⟩
     ·exact Or.inr ⟨j, by omega, hw⟩
     ·exact Or.inr ⟨j₀, by dsimp [j₀]; omega, hwC⟩
     ·exact Or.inl ⟨i₁, by dsimp [i₁]; omega, hwB⟩
    ·rintro (⟨i, hi, hw⟩ | ⟨j, hj, hw⟩)
     ·by_cases hu : i.val ≤ t'
      ·exact Or.inl (Or.inl (Or.inl ⟨i, hu, hw⟩))
      ·have hr : i = i₁ := Fin.ext (by dsimp [i₁]; omega)
       exact Or.inr (hr ▸ hw)
     ·by_cases hx : j.val < t'
      ·exact Or.inl (Or.inl (Or.inr ⟨j, hx, hw⟩))
      ·have hv : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
       exact Or.inl (Or.inr (hv ▸ hw))
 obtain ⟨P, h1, h2, h3, h4, h5, hy⟩ := hE (s - 1) (by omega)
 refine ⟨P, h1, h2, h3, h4, h5, fun w ↦ ?_⟩
 rw [hy]
 constructor
 ·rintro (⟨i, _, hw⟩ | ⟨j, _, hw⟩)
  ·exact Or.inl ⟨i, hw⟩
  ·exact Or.inr ⟨j, hw⟩
 ·rintro (⟨i, hw⟩ | ⟨j, hw⟩)
  ·exact Or.inl ⟨i, by omega, hw⟩
  ·exact Or.inr ⟨j, by omega, hw⟩

theorem exists_absorbing_path {η₀ τ ν : ℝ}
  (hν0 : 0 < ν) (hντ : ν ≤ τ) (hτη : 64 * τ ≤ η₀) (hη1 : η₀ ≤ 1 / 2) :
  ∃ (β : ℝ) (N_abs : ℕ), 0 < β ∧ β ≤ 1 ∧
   ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj],
    N_abs ≤ Fintype.card V →
    (∀ S : Finset V, τ * (Fintype.card V : ℝ) ≤ (#S : ℝ) →
     (#S : ℝ) ≤ (1 - τ) * (Fintype.card V : ℝ) →
     (#S : ℝ) + ν * (Fintype.card V : ℝ) ≤ (#(univ.filter fun v ↦ ν * (Fintype.card V : ℝ) ≤
       (#(S.filter fun u ↦ D.Adj u v) : ℝ)) : ℝ)) →
    (∀ v : V, η₀ * (Fintype.card V : ℝ) ≤ (D.outDegree v : ℝ) ∧
     η₀ * (Fintype.card V : ℝ) ≤ (D.inDegree v : ℝ)) →
    ∃ P_abs : List V, P_abs ≠ [] ∧ P_abs.Nodup ∧ P_abs.IsChain D.Adj ∧
     (#P_abs.toFinset : ℝ) ≤ (ν / 16) * (Fintype.card V : ℝ) ∧
     (∀ U : Finset V, Disjoint U P_abs.toFinset → (#U : ℝ) ≤ β * (Fintype.card V : ℝ) →
      ∃ P_star : List V, P_star ≠ [] ∧ P_star.Nodup ∧ P_star.IsChain D.Adj ∧
       P_star.head? = P_abs.head? ∧ P_star.getLast? = P_abs.getLast? ∧
       P_star.toFinset = P_abs.toFinset ∪ U) := by
 let ν' : ℝ := ν ^ 2 / 2
 have h32 : 0 < ν' := by positivity
 have hS : ν ≤ 1 / 2 := by linarith
 have h31 : ν' ≤ 1 / 2 := by
  have h30 : ν ^ 2 ≤ 1 := by
   rw [sq]; exact (mul_le_mul hS hS hν0.le (by norm_num)).trans (by norm_num)
  dsimp only [ν']; linarith
 let m_abs : ℕ := max 1 (Nat.ceil (1 / ν'))
 have h23 : 1 ≤ m_abs := le_max_left 1 _
 let k_abs : ℕ := 2 * m_abs + 1
 have h20 : Nat.ceil (1 / ν') + 1 ≤ k_abs := by
  have h1 : Nat.ceil (1 / ν') ≤ m_abs := le_max_right 1 _
  omega
 let r_abs : ℕ := 2 * k_abs
 have hK : 1 ≤ r_abs := by omega
 let v3 : ℕ := ⌊4 / ν⌋₊ + 4
 let v4 : ℕ := r_abs + (2 * m_abs + 1) * v3
 have h1g : (0 : ℝ) < (v4 : ℝ) := Nat.cast_pos.mpr (by omega)
 let v5 : ℝ := (ν' / 2) ^ r_abs
 have h1q : 0 < v5 := by positivity
 have hE : v5 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
 let α_abs : ℝ := min (v5 / (16 * (r_abs : ℝ) ^ 2)) (ν / (16 * (v4 : ℝ)))
 have hO : 0 < α_abs := lt_min (by positivity) (by positivity)
 have hP : α_abs ≤ v5 / (16 * (r_abs : ℝ) ^ 2) := min_le_left _ _
 have h2m : α_abs ≤ ν / (16 * (v4 : ℝ)) := min_le_right _ _
 let β : ℝ := v5 * α_abs / 8
 have hQ : 0 < β := by positivity
 have h2n : β ≤ 1 := by
  have h2z : (1 : ℝ) ≤ (r_abs : ℝ) := Nat.one_le_cast.mpr hK
  have h2k : α_abs ≤ 1 := hP.trans (by
   rw [div_le_one (by positivity)]; nlinarith)
  have h2x : v5 * α_abs ≤ 1 := (mul_le_mul hE h2k hO.le zero_le_one).trans_eq (mul_one 1)
  dsimp only [β]; linarith
 let T₁ : ℕ := max (Nat.ceil (8 / ν)) (Nat.ceil (4 * (2 * (k_abs : ℝ)) / ν'))
 let T₂ : ℕ := max (Nat.ceil (2 / α_abs)) (Nat.ceil (1000000 / (v5 ^ 6 * α_abs ^ 3)))
 let N_abs : ℕ := max (max T₁ T₂) (max 1 (Nat.ceil (1 / β)))
 refine ⟨β, N_abs, hQ, h2n, ?_⟩
 intro V _ _ D _ hN hexp hdeg
 classical
 set n : ℕ := Fintype.card V
 have hd : ∀ x : ℝ, Nat.ceil x ≤ N_abs → x ≤ (n : ℝ) := fun x hx ↦
  (Nat.le_ceil x).trans (Nat.cast_le.mpr (hx.trans hN))
 have hH : 0 < n := by simp only [N_abs] at hN; omega
 have h25 : 8 / ν ≤ (n : ℝ) := hd _ (by simp only [N_abs, T₁]; omega)
 have h26 : 4 * (2 * (k_abs : ℝ)) / ν' ≤ (n : ℝ) := hd _ (by simp only [N_abs, T₁]; omega)
 have h28 : 2 / α_abs ≤ (n : ℝ) := hd _ (by simp only [N_abs, T₂]; omega)
 have h27 : 1000000 / (v5 ^ 6 * α_abs ^ 3) ≤ (n : ℝ) := hd _ (by simp only [N_abs, T₂]; omega)
 have h29 : 1 / β ≤ (n : ℝ) := hd _ (by simp only [N_abs]; omega)
 have h2s : ∀ x : V, ∃ S : Finset (Fin r_abs → V),
   (∀ g ∈ S, IsAbsGadget D (by omega : 1 ≤ k_abs) x g) ∧
   v5 * (n : ℝ) ^ r_abs ≤ (#S : ℝ) := fun x ↦
  card_absGadgets_ge D hν0 hντ hτη hη1 hexp hdeg k_abs h20 h26 x
 choose 𝒢 h𝒢_ok h𝒢_card using h2s
 have h1f : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hH
  rw [sq]; exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans_eq' (mul_one _)
 obtain ⟨𝒜, h2o, h2r, h2p, h2q⟩ := exists_disjoint_tuple_family hK h1q hE hO hP 𝒢
   (fun x g hg ↦ ((isAbsGadget_iff D _ x g).mp (h𝒢_ok x g hg)).1) h𝒢_card h1f h28 h27
 let 𝒜' : Finset (Fin r_abs → V) := 𝒜.filter fun g ↦ ∃ x : V, g ∈ 𝒢 x
 have hr : 𝒜' ⊆ 𝒜 := filter_subset _ _
 have hT : ∀ x : V, β * (n : ℝ) ≤ (#(𝒜' ∩ 𝒢 x) : ℝ) := by
  intro x
  have hsub : 𝒜 ∩ 𝒢 x ⊆ 𝒜' ∩ 𝒢 x := fun g hg ↦ by
   rcases mem_inter.mp hg with ⟨h1, h2⟩
   exact mem_inter.mpr ⟨mem_filter.mpr ⟨h1, ⟨x, h2⟩⟩, h2⟩
  exact (h2q x).trans (Nat.cast_le.mpr (card_le_card hsub))
 have hq : 1 ≤ #𝒜' := by
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hH
  have h1 : (1 : ℝ) ≤ β * (n : ℝ) := (div_le_iff₀ hQ).mp h29 |>.trans_eq (mul_comm _ _)
  have h2 : (1 : ℝ) ≤ (#(𝒜' ∩ 𝒢 x₀) : ℝ) := h1.trans (hT x₀)
  have h3 : 1 ≤ #(𝒜' ∩ 𝒢 x₀) := by exact_mod_cast h2
  exact h3.trans (card_le_card inter_subset_left)
 set s : ℕ := #𝒜'
 let e : Fin s ≃ 𝒜' := 𝒜'.equivFin.symm
 let gs : Fin s → (Fin r_abs → V) := fun i ↦ (e i).val
 have hn : ∀ i : Fin s, gs i ∈ 𝒜' := fun i ↦ (e i).property
 have h1w : Function.Injective gs := fun i j h ↦ e.injective (Subtype.ext h)
 have he : ∀ i : Fin s, Function.Injective (gs i) := fun i ↦ h2r _ (hr (hn i))
 have hs : ∀ i j : Fin s, i ≠ j → ∀ a b : Fin r_abs, gs i a ≠ gs j b := fun i j hij ↦
  h2p _ (hr (hn i)) _ (hr (hn j)) (h1w.ne hij)
 have h1v : ∀ (i : Fin s) (t : Fin k_abs),
   D.Adj (gs i ⟨2 * t.val, by omega⟩) (gs i ⟨2 * t.val + 1, by omega⟩) := by
  intro i t
  obtain ⟨x, hx⟩ := (mem_filter.mp (hn i)).2
  exact ((isAbsGadget_iff D _ x (gs i)).mp (h𝒢_ok x _ hx)).2.2.1 t
 let v2 : Finset V := univ.biUnion fun i : Fin s ↦ univ.image (gs i)
 have hW : #v2 ≤ s * r_abs := by
  calc #v2 ≤ ∑ i : Fin s, #(univ.image (gs i)) := card_biUnion_le
   _ ≤ ∑ _i : Fin s, r_abs := sum_le_sum fun i _ ↦ card_image_le.trans_eq (by simp)
   _ = s * r_abs := by simp
 let v1 : ℕ := s * (2 * m_abs)
 let n_tot : ℕ := v1 + (s - 1)
 let v6 : Fin n_tot → V × V := fun idx ↦
  if h : idx.val < v1 then
   let i : Fin s := ⟨idx.val / (2 * m_abs), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)⟩
   let j : Fin (2 * m_abs) := ⟨idx.val % (2 * m_abs), Nat.mod_lt _ (by omega)⟩
   (gs i ⟨2 * j.val + 1, by omega⟩, gs i ⟨2 * j.val + 2, by omega⟩)
  else
   let i : ℕ := idx.val - v1
   (gs ⟨i, by have := idx.isLt; dsimp only [n_tot] at this; omega⟩ ⟨4 * m_abs + 1, by omega⟩,
    gs ⟨i + 1, by have := idx.isLt; dsimp only [n_tot] at this; omega⟩ ⟨0, by omega⟩)
 let pairs : List (V × V) := List.ofFn v6
 have hJ : pairs.length = n_tot := List.length_ofFn
 have h1s : ∀ pr ∈ pairs, pr.1 ≠ pr.2 := by
  intro pr hpr
  obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hpr
  dsimp only [v6]
  split_ifs with h
  ·intro heq
   have := Fin.mk.inj (he _ heq); omega
  ·exact hs _ _ (fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega) _ _
 have h2f : (s : ℝ) ≤ α_abs * (n : ℝ) := (Nat.cast_le.mpr (card_le_card hr)).trans h2o
 have hM : (#v2 : ℝ) + (pairs.length : ℝ) * (v3 : ℝ) ≤ (ν / 16) * (n : ℝ) := by
  have h2b : n_tot ≤ s * (2 * m_abs + 1) := by
   dsimp only [n_tot, v1]; rw [Nat.mul_add, Nat.mul_one]; omega
  have h2a : #v2 + pairs.length * v3 ≤ s * v4 := by
   rw [hJ]
   calc #v2 + n_tot * v3 ≤ s * r_abs + (s * (2 * m_abs + 1)) * v3 :=
      Nat.add_le_add hW (Nat.mul_le_mul_right v3 h2b)
    _ = s * v4 := by dsimp only [v4]; ring
  have hR : (#v2 : ℝ) + (pairs.length : ℝ) * (v3 : ℝ) ≤ (s : ℝ) * (v4 : ℝ) := by
   exact_mod_cast h2a
  have h2l : α_abs * (v4 : ℝ) ≤ ν / 16 := by
   have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (v4 : ℝ))).mp h2m
   linarith [show α_abs * (16 * (v4 : ℝ)) = 16 * (α_abs * (v4 : ℝ)) by ring]
  calc (#v2 : ℝ) + (pairs.length : ℝ) * (v3 : ℝ)
    ≤ (s : ℝ) * (v4 : ℝ) := hR
   _ ≤ (α_abs * (n : ℝ)) * (v4 : ℝ) := mul_le_mul_of_nonneg_right h2f h1g.le
   _ = (α_abs * (v4 : ℝ)) * (n : ℝ) := by ring
   _ ≤ (ν / 16) * (n : ℝ) := mul_le_mul_of_nonneg_right h2l (Nat.cast_nonneg _)
 have h1p : (#v2 : ℝ) + (pairs.length : ℝ) * ((⌊4 / ν⌋₊ + 4 : ℕ) : ℝ) ≤ (ν / 2) * (n : ℝ) := by
  have h1 : (ν / 16) * (n : ℝ) ≤ (ν / 2) * (n : ℝ) :=
   mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  exact hM.trans h1
 obtain ⟨qs, h2y, hf, ho⟩ :=
  l5 D hν0 hντ hτη hη1 h25 hexp hdeg pairs v2 h1s h1p
 have h2e : ∀ (idx : Fin n_tot),
   let q := qs[idx.val]'(by omega)
   ∀ w ∈ q, w = (v6 idx).1 ∨ w = (v6 idx).2 ∨ w ∈ q.tail.dropLast := by
  intro idx q w hw
  obtain ⟨hnod, _, hge2, _, hhead, hlast, _⟩ := hf idx.val (by omega)
  have h2c : pairs[idx.val]'(by omega) = v6 idx := List.getElem_ofFn _
  rw [h2c] at hhead hlast
  have h1r := l1 hge2 hhead hlast
  dsimp only [q] at hw ⊢
  rw [h1r] at hw
  rcases List.mem_cons.mp hw with rfl | h1
  ·exact Or.inl rfl
  ·rcases List.mem_append.mp h1 with h2 | h3
   ·exact Or.inr (Or.inr h2)
   ·exact Or.inr (Or.inl (List.mem_singleton.mp h3))
 have h9 : ∀ (i : Fin s) (j : Fin (2 * m_abs)), i.val * (2 * m_abs) + j.val < v1 := by
  intro i j
  have h1y : i.val + 1 ≤ s := i.isLt
  calc i.val * (2 * m_abs) + j.val < i.val * (2 * m_abs) + 2 * m_abs := by omega
   _ = (i.val + 1) * (2 * m_abs) := by ring
   _ ≤ s * (2 * m_abs) := Nat.mul_le_mul_right _ h1y
 let Q : Fin s → Fin (2 * m_abs) → List V := fun i j ↦
  qs[i.val * (2 * m_abs) + j.val]'(by have := h9 i j; omega)
 let C : Fin (s - 1) → List V := fun i ↦ qs[v1 + i.val]'(by omega)
 have hI : ∀ (i : Fin s) (j : Fin (2 * m_abs)),
   v6 ⟨i.val * (2 * m_abs) + j.val, by have := h9 i j; omega⟩ =
    (gs i ⟨2 * j.val + 1, by omega⟩, gs i ⟨2 * j.val + 2, by omega⟩) := by
  intro i j
  dsimp only [v6]
  simp only [h9 i j, ↓reduceDIte]
  have hdiv : (i.val * (2 * m_abs) + j.val) / (2 * m_abs) = i.val := by
   rw [mul_comm i.val _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (i.val * (2 * m_abs) + j.val) % (2 * m_abs) = j.val := by
   rw [mul_comm i.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp [hdiv, hmod]
 have h2d : ∀ (i : Fin (s - 1)), v6 ⟨v1 + i.val, by omega⟩ =
    (gs ⟨i.val, by omega⟩ ⟨4 * m_abs + 1, by omega⟩, gs ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩) := by
  intro i
  dsimp only [v6]
  simp only [show ¬ (v1 + i.val < v1) by omega, ↓reduceDIte]
  simp
 have h8 : ∀ (i : Fin s) (j : Fin (2 * m_abs)), Q i j ≠ [] ∧ (Q i j).Nodup ∧ (Q i j).IsChain D.Adj ∧
   (Q i j).head? = some (gs i ⟨2 * j.val + 1, by omega⟩) ∧
   (Q i j).getLast? = some (gs i ⟨2 * j.val + 2, by omega⟩) ∧
   (∀ w ∈ (Q i j).tail.dropLast, w ∉ v2) ∧
   (∀ w ∈ Q i j, w = gs i ⟨2 * j.val + 1, by omega⟩ ∨
    w = gs i ⟨2 * j.val + 2, by omega⟩ ∨ w ∈ (Q i j).tail.dropLast) := by
  intro i j
  have h2u := h9 i j
  obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ := hf (i.val * (2 * m_abs) + j.val) (by omega)
  have hpf : pairs[i.val * (2 * m_abs) + j.val]'(by omega) =
    (gs i ⟨2 * j.val + 1, by omega⟩, gs i ⟨2 * j.val + 2, by omega⟩) := by
   rw [List.getElem_ofFn]; exact hI i j
  rw [hpf] at h5 h6
  refine ⟨by intro h; dsimp only [Q] at h; simp [h] at h3, h1, h2, h5, h6, h7, fun w hw ↦ ?_⟩
  have hm := h2e ⟨i.val * (2 * m_abs) + j.val, by omega⟩ w hw
  rwa [hI i j] at hm
 have ha : ∀ (i : Fin s) (a : Fin r_abs), gs i a ∈ v2 := fun i a ↦
  mem_biUnion.mpr ⟨i, mem_univ _, mem_image.mpr ⟨a, mem_univ _, rfl⟩⟩
 have h1e : ∀ (i₁ i₂ : Fin s) (j₁ j₂ : Fin (2 * m_abs)),
   (i₁ ≠ i₂ ∨ j₁ ≠ j₂) → ∀ w ∈ Q i₁ j₁, w ∉ Q i₂ j₂ := by
  intro i₁ i₂ j₁ j₂ hne w hw1 hw2
  have h2v := h9 i₁ j₁; have h2w := h9 i₂ j₂
  have h1z : i₁.val * (2 * m_abs) + j₁.val ≠ i₂.val * (2 * m_abs) + j₂.val := by
   intro heq
   have hdiv : ∀ (i : Fin s) (j : Fin (2 * m_abs)),
     (i.val * (2 * m_abs) + j.val) / (2 * m_abs) = i.val := fun i j ↦ by
    rw [mul_comm i.val _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
   have hmod : ∀ (i : Fin s) (j : Fin (2 * m_abs)),
     (i.val * (2 * m_abs) + j.val) % (2 * m_abs) = j.val := fun i j ↦ by
    rw [mul_comm i.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
   rcases hne with hi | hj
   ·exact hi (Fin.ext (by rw [← hdiv i₁ j₁, heq, hdiv i₂ j₂]))
   ·exact hj (Fin.ext (by rw [← hmod i₁ j₁, heq, hmod i₂ j₂]))
  rcases (h8 i₁ j₁).2.2.2.2.2.2 w hw1 with hw1e | hw1e | hw1m <;>
   rcases (h8 i₂ j₂).2.2.2.2.2.2 w hw2 with hw2e | hw2e | hw2m
  all_goals first
   | exact (h8 i₂ j₂).2.2.2.2.2.1 _ hw2m (hw1e ▸ ha _ _)
   | exact (h8 i₁ j₁).2.2.2.2.2.1 _ hw1m (hw2e ▸ ha _ _)
   | exact ho _ _ (by omega) (by omega) h1z w hw1m hw2m
   | (have heq := hw1e.symm.trans hw2e
      by_cases hi : i₁ = i₂
      ·subst hi; have := Fin.mk.inj (he i₁ heq); omega
      ·exact hs i₁ i₂ hi _ _ heq)
 have h2g : ∀ i : Fin s, ∃ P_out : List V, P_out ≠ [] ∧ P_out.Nodup ∧ P_out.IsChain D.Adj ∧
    P_out.head? = some (gs i ⟨0, by omega⟩) ∧
    P_out.getLast? = some (gs i ⟨4 * m_abs + 1, by omega⟩) ∧
    (∀ w, w ∈ P_out ↔ w = gs i ⟨0, by omega⟩ ∨ w = gs i ⟨4 * m_abs + 1, by omega⟩ ∨
      ∃ j : Fin (2 * m_abs), w ∈ Q i j) ∧
    (∀ x : V, IsAbsGadget D (by omega : 1 ≤ 2 * m_abs + 1) x (gs i) → x ∉ P_out → ∃ P_in : List V,
      P_in ≠ [] ∧ P_in.Nodup ∧ P_in.IsChain D.Adj ∧
      P_in.head? = some (gs i ⟨0, by omega⟩) ∧
      P_in.getLast? = some (gs i ⟨4 * m_abs + 1, by omega⟩) ∧
      ∀ w, w ∈ P_in ↔ w = x ∨ w ∈ P_out) := by
  intro i
  refine l4 D h23 (gs i) (he i) (h1v i) (Q i)
   (fun j ↦ ⟨(h8 i j).1, (h8 i j).2.1, (h8 i j).2.2.1⟩)
   (fun j ↦ (h8 i j).2.2.2.1) (fun j ↦ (h8 i j).2.2.2.2.1)
   (fun j₁ j₂ hj ↦ h1e i i j₁ j₂ (Or.inr hj)) (fun j h0 ↦ ?_) (fun j hL ↦ ?_)
  all_goals
   rcases (h8 i j).2.2.2.2.2.2 _ ‹_› with heq | heq | hm
   ·have := Fin.mk.inj (he i heq); omega
   ·have := Fin.mk.inj (he i heq); omega
   ·exact (h8 i j).2.2.2.2.2.1 _ hm (ha i _)
 choose G_out hz hA hy hh hl hZ h10 using h2g
 have hk : ∀ (i : Fin s) (w : V), w ∈ G_out i →
   (∃ a : Fin r_abs, w = gs i a) ∨ ∃ j : Fin (2 * m_abs), w ∈ (Q i j).tail.dropLast := by
  intro i w hw
  rcases (hZ i w).mp hw with rfl | rfl | ⟨j, hj⟩
  ·exact Or.inl ⟨_, rfl⟩
  ·exact Or.inl ⟨_, rfl⟩
  ·rcases (h8 i j).2.2.2.2.2.2 w hj with rfl | rfl | hm
   ·exact Or.inl ⟨_, rfl⟩
   ·exact Or.inl ⟨_, rfl⟩
   ·exact Or.inr ⟨j, hm⟩
 have hB : ∀ i₁ i₂ : Fin s, i₁ ≠ i₂ → ∀ w ∈ G_out i₁, w ∉ G_out i₂ := by
  intro i₁ i₂ hi w hw1 hw2
  rcases hk i₁ w hw1 with ⟨a₁, rfl⟩ | ⟨j₁, hj₁⟩ <;>
   rcases hk i₂ _ hw2 with ⟨a₂, h2⟩ | ⟨j₂, hj₂⟩
  ·exact hs i₁ i₂ hi a₁ a₂ h2
  ·exact (h8 i₂ j₂).2.2.2.2.2.1 _ hj₂ (ha i₁ a₁)
  ·exact (h8 i₁ j₁).2.2.2.2.2.1 _ hj₁ (h2 ▸ ha i₂ a₂)
  ·have := h9 i₁ j₁; have := h9 i₂ j₂
   have hne : i₁.val * (2 * m_abs) + j₁.val ≠ i₂.val * (2 * m_abs) + j₂.val := fun heq ↦ by
    have hdiv : ∀ (i : Fin s) (j : Fin (2 * m_abs)),
      (i.val * (2 * m_abs) + j.val) / (2 * m_abs) = i.val := fun i j ↦ by
     rw [mul_comm i.val _, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]
    exact hi (Fin.ext (by rw [← hdiv i₁ j₁, heq, hdiv i₂ j₂]))
   exact ho _ _ (by omega) (by omega) hne w hj₁ hj₂
 have hu : ∀ i : Fin (s - 1), 2 ≤ (C i).length ∧ (C i).Nodup ∧ (C i).IsChain D.Adj ∧
   (G_out ⟨i.val, by omega⟩).getLast? = (C i).head? ∧
   (C i).getLast? = (G_out ⟨i.val + 1, by omega⟩).head? := by
  intro i
  obtain ⟨h1, h2, h3, _, h5, h6, _⟩ := hf (v1 + i.val) (by omega)
  have hpf : pairs[v1 + i.val]'(by omega) = (gs ⟨i.val, by omega⟩ ⟨4 * m_abs + 1, by omega⟩,
     gs ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩) := by
   rw [List.getElem_ofFn]; exact h2d i
  rw [hpf] at h5 h6
  exact ⟨h3, h1, h2, (hl _).trans h5.symm, h6.trans (hh _).symm⟩
 have hv : ∀ i j : Fin (s - 1), i ≠ j →
   ∀ w ∈ (C i).tail.dropLast, w ∉ (C j).tail.dropLast := fun i j hij ↦
  ho (v1 + i.val) (v1 + j.val) (by omega) (by omega)
   (fun h ↦ hij (Fin.ext (by omega)))
 have ht : ∀ (i : Fin s) (j : Fin (s - 1)), ∀ w ∈ G_out i, w ∉ (C j).tail.dropLast := by
  intro i j w hwG hwC
  rcases hk i w hwG with ⟨a, rfl⟩ | ⟨j', hm⟩
  ·exact (hf (v1 + j.val) (by omega)).2.2.2.2.2.2 _ hwC (ha i a)
  ·have := h9 i j'
   exact ho _ _ (by omega) (by omega) (by omega) w hm hwC
 obtain ⟨P_abs, h16, h17, h13, h14, h15, hb⟩ :=
  l6 D hq G_out C (fun i ↦ ⟨hz i, hA i, hy i⟩) hB
   hu hv ht
 have h12 : (#P_abs.toFinset : ℝ) ≤ (ν / 16) * (n : ℝ) := by
  let v9 : Finset V := (univ : Finset (Fin n_tot)).biUnion fun idx ↦
   (qs[idx.val]'(by omega)).tail.dropLast.toFinset
  have hsub : P_abs.toFinset ⊆ v2 ∪ v9 := by
   intro w hw
   rw [List.mem_toFinset, hb] at hw
   rcases hw with ⟨i, hwG⟩ | ⟨j, hwC⟩
   ·rcases hk i w hwG with ⟨a, rfl⟩ | ⟨j', hm⟩
    ·exact mem_union_left _ (ha i a)
    ·exact mem_union_right _ (mem_biUnion.mpr ⟨⟨i.val * (2 * m_abs) + j'.val,
      by have := h9 i j'; omega⟩, mem_univ _, List.mem_toFinset.mpr hm⟩)
   ·exact mem_union_right _ (mem_biUnion.mpr ⟨⟨v1 + j.val, by omega⟩, mem_univ _,
     List.mem_toFinset.mpr hwC⟩)
  have h11 : #v9 ≤ n_tot * v3 := by
   calc #v9 ≤ ∑ idx : Fin n_tot, #((qs[idx.val]'(by omega)).tail.dropLast.toFinset) :=
      card_biUnion_le
    _ ≤ ∑ _idx : Fin n_tot, v3 := sum_le_sum fun idx _ ↦ by
      obtain ⟨hnod, _, hge2, h2t, hhead, hlast, _⟩ := hf idx.val (by omega)
      have hp := l2 hnod hge2 hhead hlast
      rw [List.toFinset_card_of_nodup hp.1, hp.2.1]; dsimp only [v3]; omega
    _ = n_tot * v3 := by simp
  have h21 : #P_abs.toFinset ≤ #v2 + pairs.length * v3 := by
   rw [hJ]
   exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left h11 _))
  have h22 : (#P_abs.toFinset : ℝ) ≤ (#v2 : ℝ) + (pairs.length : ℝ) * (v3 : ℝ) := by
   exact_mod_cast h21
  exact h22.trans hM
 refine ⟨P_abs, h16, h17, h13, h12, ?_⟩
 intro U hU_disj hU_card
 let v7 : V → Finset (Fin s) := fun x ↦ univ.filter fun i : Fin s ↦ gs i ∈ 𝒢 x
 have h1j : ∀ x ∈ U, #U ≤ #(v7 x) := by
  intro x _
  have h1 : #(𝒜' ∩ 𝒢 x) ≤ #(v7 x) := by
   refine card_le_card_of_injOn
    (fun g ↦ if hg : g ∈ 𝒜' then e.symm ⟨g, hg⟩ else ⟨0, hq⟩) ?_ ?_
   ·intro g hg
    have h1t := (mem_inter.mp hg).1
    have h1u := (mem_inter.mp hg).2
    simp only [h1t, ↓reduceDIte, v7]
    exact mem_filter.mpr ⟨mem_univ _, by simpa [gs] using h1u⟩
   ·intro g₁ hg₁ g₂ hg₂ heq
    have hU := (mem_inter.mp hg₁).1
    have hV := (mem_inter.mp hg₂).1
    simp only [hU, hV, ↓reduceDIte] at heq
    exact congrArg Subtype.val (e.symm.injective heq)
  have h2 : (#U : ℝ) ≤ (#(𝒜' ∩ 𝒢 x) : ℝ) := hU_card.trans (hT x)
  have h3 : #U ≤ #(𝒜' ∩ 𝒢 x) := by exact_mod_cast h2
  exact h3.trans h1
 obtain ⟨v8, h1i, h1h⟩ := exists_greedy_inj_assign ⟨0, hq⟩ U v7 h1j
 have h1o : ∀ i : Fin s, ∃ blk : List V, blk ≠ [] ∧ blk.Nodup ∧ blk.IsChain D.Adj ∧
   blk.head? = some (gs i ⟨0, by omega⟩) ∧
   blk.getLast? = some (gs i ⟨4 * m_abs + 1, by omega⟩) ∧
   (∀ w, w ∈ blk ↔ w ∈ G_out i ∨ ∃ x ∈ U, v8 x = i ∧ w = x) := by
  intro i
  by_cases hF : ∃ x ∈ U, v8 x = i
  ·obtain ⟨x, hxU, hxi⟩ := hF
   have h1x : gs i ∈ 𝒢 x := by
    have h24 : i ∈ v7 x := hxi ▸ h1i x hxU
    exact (mem_filter.mp h24).2
   have h2i : x ∉ G_out i := fun h ↦
    disjoint_left.mp hU_disj hxU (List.mem_toFinset.mpr ((hb x).mpr (Or.inl ⟨i, h⟩)))
   obtain ⟨P_in, h1, h2, h3, h4, h5, h6⟩ := h10 i x (h𝒢_ok x _ h1x) h2i
   refine ⟨P_in, h1, h2, h3, h4, h5, fun w ↦ ?_⟩
   rw [h6]
   constructor
   ·rintro (hwx | hwG)
    ·exact Or.inr ⟨x, hxU, hxi, hwx⟩
    ·exact Or.inl hwG
   ·rintro (hwG | ⟨y, hyU, hyi, hwy⟩)
    ·exact Or.inr hwG
    ·have h2j : y = x := h1h hyU hxU (hyi.trans hxi.symm)
     exact Or.inl (hwy.trans h2j)
  ·refine ⟨G_out i, hz i, hA i, hy i, hh i, hl i, fun w ↦ ?_⟩
   constructor
   ·exact Or.inl
   ·rintro (hwG | ⟨x, hxU, hxi, _⟩)
    ·exact hwG
    ·exact (hF ⟨x, hxU, hxi⟩).elim
 choose blk_s h1l h1m h1k hC hD hc using h1o
 have h1n : ∀ i₁ i₂ : Fin s, i₁ ≠ i₂ → ∀ w ∈ blk_s i₁, w ∉ blk_s i₂ := by
  intro i₁ i₂ hi w hw1 hw2
  rcases (hc i₁ w).mp hw1 with hG1 | ⟨x₁, hx₁U, hx₁i, hx₁w⟩ <;>
   rcases (hc i₂ w).mp hw2 with hG2 | ⟨x₂, hx₂U, hx₂i, hx₂w⟩
  ·exact hB i₁ i₂ hi w hG1 hG2
  ·exact disjoint_left.mp hU_disj hx₂U
    (List.mem_toFinset.mpr ((hb x₂).mpr (Or.inl ⟨i₁, hx₂w ▸ hG1⟩)))
  ·exact disjoint_left.mp hU_disj hx₁U
    (List.mem_toFinset.mpr ((hb x₁).mpr (Or.inl ⟨i₂, hx₁w ▸ hG2⟩)))
  ·have h2h : x₁ = x₂ := hx₁w.symm.trans hx₂w
   subst h2h; exact hi (hx₁i.symm.trans hx₂i)
 have hY : ∀ i : Fin (s - 1), 2 ≤ (C i).length ∧ (C i).Nodup ∧ (C i).IsChain D.Adj ∧
   (blk_s ⟨i.val, by omega⟩).getLast? = (C i).head? ∧
   (C i).getLast? = (blk_s ⟨i.val + 1, by omega⟩).head? := by
  intro i
  obtain ⟨h1, h2, h3, h4, h5⟩ := hu i
  exact ⟨h1, h2, h3, (hD _).trans ((hl _).symm.trans h4), h5.trans ((hh _).trans (hC _).symm)⟩
 have hX : ∀ (i : Fin s) (j : Fin (s - 1)), ∀ w ∈ blk_s i, w ∉ (C j).tail.dropLast := by
  intro i j w hwB hwC
  rcases (hc i w).mp hwB with hG | ⟨x, hxU, _, hxw⟩
  ·exact ht i j w hG hwC
  ·exact disjoint_left.mp hU_disj hxU
    (List.mem_toFinset.mpr ((hb x).mpr (Or.inr ⟨j, hxw ▸ hwC⟩)))
 obtain ⟨P_star, h1c, h1d, h18, h19, h1a, h1b⟩ :=
  l6 D hq blk_s C (fun i ↦ ⟨h1l i, h1m i, h1k i⟩) h1n
   hY hv hX
 refine ⟨P_star, h1c, h1d, h18, h19.trans ((hC _).trans ((hh _).symm.trans h14.symm)),
  h1a.trans ((hD _).trans ((hl _).symm.trans h15.symm)), ?_⟩
 ext w
 simp only [List.mem_toFinset, mem_union, h1b, hb]
 constructor
 ·rintro (⟨i, hw⟩ | ⟨j, hwC⟩)
  ·rcases (hc i w).mp hw with hwG | ⟨x, hxU, _, rfl⟩
   ·exact Or.inl (Or.inl ⟨i, hwG⟩)
   ·exact Or.inr hxU
  ·exact Or.inl (Or.inr ⟨j, hwC⟩)
 ·rintro ((⟨i, hwG⟩ | ⟨j, hwC⟩) | hwU)
  ·exact Or.inl ⟨i, (hc i w).mpr (Or.inl hwG)⟩
  ·exact Or.inr ⟨j, hwC⟩
  ·exact Or.inl ⟨v8 w, (hc (v8 w) w).mpr (Or.inr ⟨w, hwU, rfl, rfl⟩)⟩
end Digraph
