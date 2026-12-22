module

public import PaperLib.Combinatorics.HypergraphRegularity.TightWalkConnect

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Reachability and Expansion Dichotomy for Tight Walks
Tuple-gluing helpers, `stepReach`, and the `(d + 1)`-step expansion dichotomy.
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

/-- Concatenation of `u : Fin a → V` and `v : Fin b → V` when `a + b = d`. -/
def joinTuple {V : Type*} {a b d : ℕ} (hab : a + b = d)
    (u : Fin a → V) (v : Fin b → V) : Fin d → V :=
  fun i ↦ if h : i.val < a then u ⟨i.val, h⟩ else v ⟨i.val - a, by omega⟩

/-- `joinTuple` defines a bijection between `(Fin a → V) × (Fin b → V)` and `Fin d → V`. -/
theorem joinTuple_equiv {V : Type*} {a b d : ℕ} (hab : a + b = d) :
    Function.Bijective (fun p : (Fin a → V) × (Fin b → V) ↦ joinTuple hab p.1 p.2) := by
  refine ⟨fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h ↦ Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_), fun ρ ↦ ?_⟩
  · simpa [joinTuple, i.isLt] using congrFun h ⟨i.val, by omega⟩
  · simpa [joinTuple, show ¬a + j.val < a by omega] using congrFun h ⟨a + j.val, by omega⟩
  · refine ⟨(fun i ↦ ρ ⟨i.val, by omega⟩, fun j ↦ ρ ⟨a + j.val, by omega⟩), funext fun i ↦ ?_⟩
    by_cases h : i.val < a
    · simp [joinTuple, h]
    · simp only [joinTuple, h, ↓reduceDIte]; congr 1; ext; dsimp; omega

/-- Reversing `List.ofFn f` corresponds to composing `f` with `Fin.rev`. -/
theorem ofFn_rev_eq_reverse {V : Type*} {n : ℕ} (f : Fin n → V) :
    List.ofFn (f ∘ Fin.rev) = (List.ofFn f).reverse := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_ofFn, List.getElem_reverse, Function.comp_apply, List.length_ofFn]
  congr 1; ext; simp only [Fin.val_rev]; omega

/-- `List.ofFn` of `Fin.snoc f a` equals `List.ofFn f ++ [a]`. -/
theorem ofFn_snoc_eq {V : Type*} {n : ℕ} (f : Fin n → V) (a : V) :
    List.ofFn (Fin.snoc (α := fun _ ↦ V) f a) = List.ofFn f ++ [a] := by
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  rw [List.getElem_ofFn]
  by_cases h : i < n
  · rw [List.getElem_append_left (by simp [h]), List.getElem_ofFn]
    exact Fin.snoc_castSucc (α := fun _ ↦ V) a f ⟨i, h⟩
  · obtain rfl : i = n := by simp at h1; omega
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton]
    exact Fin.snoc_last (α := fun _ ↦ V) a f

/-- `List.ofFn` of `Fin.cons a f` equals `a :: List.ofFn f`. -/
theorem ofFn_cons_eq {V : Type*} {n : ℕ} (a : V) (f : Fin n → V) :
    List.ofFn (Fin.cons (α := fun _ ↦ V) a f) = a :: List.ofFn f := by
  refine (List.ofFn_succ).trans ?_; simp

/-- `List.ofFn` of `joinTuple hab u v` equals `List.ofFn u ++ List.ofFn v`. -/
theorem ofFn_joinTuple_eq {V : Type*} {a b d : ℕ} (hab : a + b = d)
    (u : Fin a → V) (v : Fin b → V) :
    List.ofFn (joinTuple hab u v) = List.ofFn u ++ List.ofFn v := by
  refine List.ext_getElem (by simp [hab]) fun i h1 _ ↦ ?_
  by_cases h : i < a
  · simp [List.getElem_append_left, h, joinTuple]
  · simp [List.getElem_append_right, show a ≤ i by omega, joinTuple, h]

/-- If `insert x (univ.image τ)` is an edge of `H`, then `τ` is injective. -/
theorem injective_of_insert_mem_edges {d : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph (d + 2) V} {x : V} {τ : Fin (d + 1) → V}
    (hedge : insert x (univ.image τ) ∈ H.edges) :
    Function.Injective τ := by
  have h1 := H.edge_card _ hedge; have h2 := card_insert_le x (univ.image τ)
  have h3 := card_image_le (f := τ) (s := univ)
  exact fun i j h ↦ card_image_iff.mp (by simp at h3 ⊢; omega) (mem_univ i) (mem_univ j) h

/-- One-step robust reachability for `(d + 1)`-tuples. -/
noncomputable def stepReach {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph (d + 2) V) (η : ℝ) (F : Finset (Fin (d + 1) → V)) :
    Finset (Fin (d + 1) → V) :=
  univ.filter fun τ : Fin (d + 1) → V ↦
    η * (Fintype.card V : ℝ) ≤
      (#(univ.filter fun x : V ↦
        Fin.cons (α := fun _ ↦ V) x (Fin.init τ) ∈ F ∧ insert x (univ.image τ) ∈ H.edges) : ℝ)

/-- Membership characterization for `stepReach`. -/
@[simp] theorem mem_stepReach_iff {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph (d + 2) V} {η : ℝ} {F : Finset (Fin (d + 1) → V)}
    {τ : Fin (d + 1) → V} :
    τ ∈ stepReach H η F ↔
      η * (Fintype.card V : ℝ) ≤
        (#(univ.filter fun x : V ↦
          Fin.cons (α := fun _ ↦ V) x (Fin.init τ) ∈ F ∧
            insert x (univ.image τ) ∈ H.edges) : ℝ) := by
  simp [stepReach]

/-- Iterated `stepReach` starting from `F₀`. -/
noncomputable def stepReachIter {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph (d + 2) V) (η : ℝ) (F₀ : Finset (Fin (d + 1) → V)) :
    ℕ → Finset (Fin (d + 1) → V)
  | 0 => F₀
  | r + 1 => stepReach H η (stepReachIter H η F₀ r)

/-- Base case of `stepReachIter`. -/
@[simp] theorem stepReachIter_zero {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph (d + 2) V) (η : ℝ) (F₀ : Finset (Fin (d + 1) → V)) :
    stepReachIter H η F₀ 0 = F₀ :=
  rfl

/-- Successor step of `stepReachIter`. -/
@[simp] theorem stepReachIter_succ {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph (d + 2) V) (η : ℝ) (F₀ : Finset (Fin (d + 1) → V)) (r : ℕ) :
    stepReachIter H η F₀ (r + 1) = stepReach H η (stepReachIter H η F₀ r) :=
  rfl

/-- Tuples in `stepReachIter H η F₀ r` are injective when `F₀` consists of injective tuples. -/
theorem injective_of_mem_stepReachIter {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph (d + 2) V} {η : ℝ} (hη : 0 < η) (hV : 0 < Fintype.card V)
    {F₀ : Finset (Fin (d + 1) → V)} (hF₀_inj : ∀ τ ∈ F₀, Function.Injective τ) :
    ∀ r : ℕ, ∀ τ ∈ stepReachIter H η F₀ r, Function.Injective τ
  | 0, τ, h => hF₀_inj τ h
  | _ + 1, _, h => by
    obtain ⟨_, hx⟩ := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le
      (mul_pos hη (Nat.cast_pos.mpr hV)) (mem_filter.mp h).2))
    exact injective_of_insert_mem_edges (mem_filter.mp hx).2.2

private lemma ofFn_inj {d : ℕ} {V : Type*} {f g : Fin d → V} (h : List.ofFn f = List.ofFn g) :
    f = g := funext fun i ↦ by
  have h' : (List.ofFn f)[i.val]'(by simp) = (List.ofFn g)[i.val]'(by simp) := by simp only [h]
  simpa only [List.getElem_ofFn] using h'

private lemma image_eq_toFinset {n : ℕ} {V : Type*} [DecidableEq V] (f : Fin n → V) :
    univ.image f = (List.ofFn f).toFinset := by ext; simp [List.mem_ofFn]

private def consEquiv {d : ℕ} {V : Type*} : (Fin d → V) × V ≃ (Fin (d + 1) → V) :=
  ⟨fun p ↦ Fin.cons p.2 p.1, fun τ ↦ (Fin.tail τ, τ 0), fun _ ↦ by simp, Fin.cons_self_tail⟩

private def snocEquiv {d : ℕ} {V : Type*} : (Fin d → V) × V ≃ (Fin (d + 1) → V) :=
  ⟨fun p ↦ Fin.snoc p.1 p.2, fun τ ↦ (Fin.init τ, τ (Fin.last d)), fun _ ↦ by simp,
    Fin.snoc_init_self⟩

private lemma card_filter_equiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e : β × γ ≃ α) (Q : α → Prop) [DecidablePred Q] :
    #(univ.filter Q) = ∑ b, #(univ.filter fun c ↦ Q (e (b, c))) := by
  rw [card_filter, ← e.sum_comp, Fintype.sum_prod_type]; simp only [card_filter]

private lemma card_filter_add_not {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (#(univ.filter p) : ℝ) + #(univ.filter fun x ↦ ¬p x) = Fintype.card α := by
  exact_mod_cast (card_filter_add_card_filter_not p).trans card_univ

/-- The `(d + 1)`-step expansion dichotomy for `stepReachIter`. -/
theorem stepReachIter_dichotomy {d : ℕ} (hd : 1 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph (d + 2) V} {γ : ℝ} (hγ : 0 < γ) (hγ_le : γ ≤ 1 / 8)
    (hdeg : ∀ σ : Finset V, #σ = d + 1 →
      (1 / 2 + γ) * (Fintype.card V : ℝ) ≤ (H.codegree σ : ℝ))
    {F₀ : Finset (Fin (d + 1) → V)} (hF₀_inj : ∀ τ ∈ F₀, Function.Injective τ)
    (hF₀_card : (1 / 2 : ℝ) ^ (d + 1) * (Fintype.card V : ℝ) ^ (d + 1) ≤ (#F₀ : ℝ))
    {α αd δ θ c η : ℝ}
    (hα_def : α = (1 / 2 : ℝ) ^ (d + 1))
    (hαd_def : αd = (α / 2) / (4 : ℝ) ^ d)
    (hδ_def : δ = γ * αd / (80 * (2 : ℝ) ^ d))
    (hθ_def : θ = 2 * δ / γ)
    (hc_def : c = min (δ / (2 * ((d + 1 : ℕ) : ℝ))) (min (αd / 8) (α / 8)))
    (hη_def : η = min (γ / 2) (γ * c / 2))
    (hn1 : 8 / αd ≤ (Fintype.card V : ℝ))
    (hn2 : (d : ℝ) / (Fintype.card V : ℝ) ≤ θ / αd) :
    (3 / 4 : ℝ) * (Fintype.card V : ℝ) ^ (d + 1) ≤ (#(stepReachIter H η F₀ (d + 1)) : ℝ) ∨
      (#F₀ : ℝ) + (δ / 2) * (Fintype.card V : ℝ) ^ (d + 1) ≤
        (#(stepReachIter H η F₀ (d + 1)) : ℝ) := by
  let N : ℝ := Fintype.card V
  have hα : 0 < α := hα_def ▸ by positivity
  have hαd : 0 < αd := hαd_def ▸ by positivity
  have hδ : 0 < δ := hδ_def ▸ by positivity
  have hθ : 0 < θ := hθ_def ▸ by positivity
  have hc : 0 < c := hc_def ▸ by positivity
  have hη : 0 < η := hη_def ▸ by positivity
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hn1
  have hV : 0 < Fintype.card V := Nat.cast_pos.mp hN
  have ⟨hc1, hc2, hc3⟩ : c ≤ δ / (2 * ((d + 1 : ℕ) : ℝ)) ∧ c ≤ αd / 8 ∧ c ≤ α / 8 := by
    rw [hc_def]; simp
  have ⟨hη1, hη2⟩ : η ≤ γ / 2 ∧ η ≤ γ * c / 2 := by rw [hη_def]; simp
  have hcδ : c ≤ δ := hc1.trans (div_le_self hδ.le (by
    have : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
    linarith))
  have hθαd : θ / αd = 1 / (40 * (2 : ℝ) ^ d) := by
    rw [hθ_def, hδ_def]; field_simp [hγ.ne', hαd.ne']; ring
  have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hθle : θ / αd ≤ 1 / 40 := by
    rw [hθαd]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hθ4 : θ ≤ α / 4 := by
    have h1 : αd ≤ α / 2 := hαd_def ▸ div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    nlinarith only [h1, hθle, hαd, div_mul_cancel₀ θ hαd.ne']
  let fI {m : ℕ} (F : Finset (Fin (m + 1) → V)) (ρ : Fin m → V) :=
    univ.filter fun x ↦ Fin.cons x ρ ∈ F
  let fO (S : Finset (Fin (d + 1) → V)) (ρ : Fin d → V) :=
    univ.filter fun y ↦ Fin.snoc ρ y ∈ S
  let rB (F : Finset (Fin (d + 1) → V)) :=
    univ.filter fun ρ : Fin d → V ↦ (1 / 2 - γ / 2) * N ≤ #(fI F ρ)
  let rM (F : Finset (Fin (d + 1) → V)) := univ.filter fun ρ : Fin d → V ↦
    c * N ≤ #(fI F ρ) ∧ (#(fI F ρ) : ℝ) < (1 / 2 - γ / 2) * N
  have hcardI : ∀ {m : ℕ} (F : Finset (Fin (m + 1) → V)), #F = ∑ ρ, #(fI F ρ) := fun F ↦ by
    convert card_filter_equiv consEquiv (· ∈ F)
    · simp
    · rfl
  have hcardO : ∀ S : Finset (Fin (d + 1) → V), #S = ∑ ρ, #(fO S ρ) := fun S ↦ by
    convert card_filter_equiv snocEquiv (· ∈ S)
    · simp
    · rfl
  have hstep : ∀ {F} (_ : ∀ τ ∈ F, Function.Injective τ) {ρ} (_ : ρ ∈ rB F) {y},
      y ∉ univ.image ρ → Fin.snoc ρ y ∈ stepReach H η F := fun {F} hF {ρ} hρ {y} hy ↦ by
    have ha := (mem_filter.mp hρ).2
    obtain ⟨_, hx⟩ := card_pos.mp (Nat.cast_pos.mp (show (0 : ℝ) < #(fI F ρ) by
      nlinarith only [ha, hγ_le, hN]))
    have hρi : Function.Injective ρ := fun i j h ↦
      Fin.succ_injective _ (hF _ (mem_filter.mp hx).2 (by simpa using h))
    let τ := Fin.snoc (α := fun _ ↦ V) ρ y; let U := H.codegNeighbors (univ.image τ)
    have hc' : #(univ.image τ) = d + 1 := by
      rw [show univ.image τ = insert y (univ.image ρ) by
        rw [image_eq_toFinset, ofFn_snoc_eq]; simp [image_eq_toFinset],
        card_insert_of_notMem hy, card_image_of_injective _ hρi]; simp
    have hd' : (1 / 2 + γ) * N ≤ #U := by
      rw [H.card_codegNeighbors_eq_codegree (by omega) hc']; exact hdeg _ hc'
    have hi : (#U : ℝ) + #(fI F ρ) ≤ N + #(U ∩ fI F ρ) := by
      change (#U : ℝ) + #(fI F ρ) ≤ Fintype.card V + #(U ∩ fI F ρ)
      exact_mod_cast (card_union_add_card_inter U (fI F ρ)).symm.trans_le
        (Nat.add_le_add_right ((card_le_univ _).trans_eq card_univ) _)
    refine mem_filter.mpr ⟨mem_univ _, (show η * N ≤ #(U ∩ fI F ρ) by
      nlinarith only [ha, hd', hi, hη1, hN]).trans (Nat.cast_le.mpr (card_le_card fun x h ↦ ?_))⟩
    rcases mem_inter.mp h with ⟨h1, h2⟩
    exact mem_filter.mpr ⟨mem_univ _, by simpa [τ] using (mem_filter.mp h2).2,
      (mem_codegNeighbors_iff.mp h1).2⟩
  let Fs := stepReachIter H η F₀
  have hFi := injective_of_mem_stepReachIter (H := H) hη hV hF₀_inj
  have hexp : ∀ r, γ * N * #(rM (Fs r)) - c * N ^ (d + 1) ≤ (#(Fs (r + 1)) : ℝ) - #(Fs r) := by
    intro r; let F := Fs r; have hF := hFi r
    change _ ≤ (#(stepReach H η F) : ℝ) - #F
    rw [hcardO, hcardI, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    refine (sum_le_sum (f := fun ρ ↦ (if ρ ∈ rM F then γ * N else 0) - c * N)
      fun ρ _ ↦ ?_).trans_eq' (by simp [sum_sub_distrib, pow_succ, N]; ring)
    split_ifs with hm
    · rcases (mem_filter.mp hm).2 with ⟨ha1, ha2⟩
      let A := fI F ρ; let B := fO (stepReach H η F) ρ
      let P (x y : V) := insert x (univ.image (Fin.snoc ρ y)) ∈ H.edges
      classical
      have hcomb : (#A : ℝ) * ((1 / 2 + γ) * N) ≤ (#B : ℝ) * #A + N * (η * N) := by
        calc (#A : ℝ) * ((1 / 2 + γ) * N)
            ≤ ∑ x ∈ A, (#(univ.filter fun y ↦ P x y) : ℝ) := by
              rw [← nsmul_eq_mul, ← sum_const]
              refine sum_le_sum fun x hx ↦ ?_
              let σ := univ.image (Fin.cons x ρ)
              have hσ : #σ = d + 1 := by
                rw [card_image_of_injective _ (hF _ (mem_filter.mp hx).2)]; simp
              have hd' : (1 / 2 + γ) * N ≤ #(H.codegNeighbors σ) := by
                rw [H.card_codegNeighbors_eq_codegree (by omega) hσ]; exact hdeg σ hσ
              refine hd'.trans (Nat.cast_le.mpr (card_le_card fun y hy ↦
                mem_filter.mpr ⟨mem_univ _, ?_⟩))
              have e : insert x (univ.image (Fin.snoc ρ y)) = insert y σ := by
                dsimp only [σ]
                rw [image_eq_toFinset, image_eq_toFinset, ofFn_snoc_eq, ofFn_cons_eq]
                simp [insert_comm]
              dsimp only [P]; rw [e]; exact (mem_codegNeighbors_iff.mp hy).2
          _ = ∑ y : V, (#(A.filter fun x ↦ P x y) : ℝ) := by
              rw [← Nat.cast_sum, ← Nat.cast_sum]; congr 1; simp only [card_filter]; exact sum_comm
          _ ≤ ∑ y : V, ((if y ∈ B then (#A : ℝ) else 0) + η * N) := sum_le_sum fun y _ ↦ by
              split_ifs with hy
              · have : (#(A.filter fun x ↦ P x y) : ℝ) ≤ #A :=
                  Nat.cast_le.mpr (card_le_card (filter_subset _ _))
                nlinarith only [this, hη, hN]
              · have h3 := not_le.mp (mt mem_stepReach_iff.mpr fun h ↦
                  hy (mem_filter.mpr ⟨mem_univ _, h⟩))
                rw [show A.filter (fun x ↦ P x y) = univ.filter fun x ↦
                    Fin.cons (α := fun _ ↦ V) x (Fin.init (Fin.snoc (α := fun _ ↦ V) ρ y)) ∈ F ∧
                    P x y by ext; simp [A, fI]]
                linarith
          _ = (#B : ℝ) * #A + N * (η * N) := by simp [sum_add_distrib, N]
      have hA : 0 < (#A : ℝ) := lt_of_lt_of_le (mul_pos hc hN) ha1
      have h0 : η * N ≤ γ / 2 * (#A : ℝ) := by
        nlinarith only [hη2, hγ, hN, mul_le_mul_of_nonneg_left ha1 (show 0 ≤ γ / 2 by linarith)]
      have h1 : N * (η * N) ≤ γ / 2 * (#A : ℝ) * N := by nlinarith only [h0, hN]
      have h2 : (1 / 2 + γ / 2) * N ≤ (#B : ℝ) := by nlinarith only [hcomb, h1, hA]
      nlinarith only [h2, ha2, hc, hN]
    · by_cases hb : ρ ∈ rB F
      · have hsub : fI F ρ ⊆ fO (stepReach H η F) ρ := fun x hx ↦
          mem_filter.mpr ⟨mem_univ _, hstep hF hb fun hm' ↦ by
            rcases mem_image.mp hm' with ⟨i, _, hi⟩
            exact Fin.succ_ne_zero i (hF _ (mem_filter.mp hx).2
              (show Fin.cons (α := fun _ ↦ V) x ρ 0 =
                Fin.cons (α := fun _ ↦ V) x ρ i.succ by simpa using hi.symm)).symm⟩
        have : (#(fI F ρ) : ℝ) ≤ #(fO (stepReach H η F) ρ) := Nat.cast_le.mpr (card_le_card hsub)
        nlinarith only [this, hc, hN]
      · have : (#(fI F ρ) : ℝ) < c * N := by
          by_contra h; exact hm (mem_filter.mpr ⟨mem_univ _, not_lt.mp h,
            not_le.mp fun h' ↦ hb (mem_filter.mpr ⟨mem_univ _, h'⟩)⟩)
        linarith [show (0 : ℝ) ≤ #(fO (stepReach H η F) ρ) from Nat.cast_nonneg _]
  by_cases hj : ∃ r ≤ d, (#(Fs r) : ℝ) + δ * N ^ (d + 1) < #(Fs (r + 1))
  · right
    rcases hj with ⟨r₀, hr₀, hlt⟩
    have hm : r₀ ∈ range (d + 1) := mem_range.mpr (by omega)
    have htel := (sum_range_sub (fun r ↦ (#(Fs r) : ℝ)) (d + 1)).symm
    have hlb : -((d : ℝ) * (c * N ^ (d + 1))) ≤
        ∑ r ∈ (range (d + 1)).erase r₀, ((#(Fs (r + 1)) : ℝ) - #(Fs r)) :=
      (sum_le_sum (f := fun _ ↦ -(c * N ^ (d + 1))) fun r _ ↦ by
        have : 0 ≤ γ * N * #(rM (Fs r)) := by positivity
        linarith [hexp r]).trans_eq' (by
        rw [sum_const, card_erase_of_mem hm, card_range, nsmul_eq_mul]; simp)
    have hdc : (d : ℝ) * c ≤ δ / 2 := by
      have h1 := (le_div_iff₀ (show (0 : ℝ) < 2 * ((d + 1 : ℕ) : ℝ) by positivity)).mp hc1
      have h2 : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
      nlinarith only [h1, h2, hc]
    have hs := add_sum_erase (range (d + 1)) (fun r ↦ (#(Fs (r + 1)) : ℝ) - #(Fs r)) hm
    have hmul := mul_le_mul_of_nonneg_right hdc (pow_nonneg hN.le (d + 1))
    change (#(Fs 0) : ℝ) + δ / 2 * N ^ (d + 1) ≤ #(Fs (d + 1)); linarith
  · left
    push Not at hj
    have hrm : ∀ r ≤ d, (#(rM (Fs r)) : ℝ) ≤ θ * N ^ d := fun r hr ↦ by
      have h1 : γ * N * #(rM (Fs r)) ≤ (δ + c) * N ^ (d + 1) := by linarith [hexp r, hj r hr]
      have h2 := mul_le_mul_of_nonneg_right (show δ + c ≤ 2 * δ by linarith)
        (pow_nonneg hN.le (d + 1))
      have h3 : (γ * N) * (θ * N ^ d) = (2 * δ) * N ^ (d + 1) := by
        rw [hθ_def, pow_succ]; field_simp [hγ.ne']
      exact le_of_mul_le_mul_left (by linarith) (mul_pos hγ hN)
    have hind : ∀ (j : ℕ) (hj' : j ≤ d), ∃ B : Finset (Fin (d - j) → V),
        (α / 2) / (4 : ℝ) ^ j * N ^ (d - j) ≤ #B ∧
        ∀ τ ∈ B, (1 - ((2 : ℝ) ^ j - 1) * (5 * θ / αd)) * N ^ j ≤
          #(univ.filter fun y : Fin j → V ↦
            joinTuple (by omega : (d - j) + j = d) τ y ∈ rB (Fs j)) := by
      intro j hj'
      induction j with
      | zero =>
        refine ⟨rB (Fs 0), ?_, ?_⟩
        · have h0 : (#(Fs 0) : ℝ) ≤
              c * N ^ (d + 1) + N * #(rM (Fs 0)) + N * #(rB (Fs 0)) := by
            rw [hcardI, Nat.cast_sum]
            refine (sum_le_sum (g := fun ρ ↦ c * N + (if ρ ∈ rM (Fs 0) then N else 0) +
              (if ρ ∈ rB (Fs 0) then N else 0)) fun ρ _ ↦ ?_).trans_eq (by
              simp [sum_add_distrib, pow_succ, N]; ring)
            have hle : (#(fI (Fs 0) ρ) : ℝ) ≤ N :=
              Nat.cast_le.mpr ((card_le_univ _).trans_eq card_univ)
            split_ifs with hm hb hb <;> try nlinarith only [hle, hc, hN]
            by_contra h; exact hm (mem_filter.mpr ⟨mem_univ _, by linarith,
              not_le.mp fun h' ↦ hb (mem_filter.mpr ⟨mem_univ _, h'⟩)⟩)
          have h1 : α * N ^ (d + 1) ≤ #(Fs 0) := by simpa [Fs, hα_def, N] using hF₀_card
          have h2 : N * #(rM (Fs 0)) ≤ θ * N ^ (d + 1) := by
            rw [pow_succ]; nlinarith only [hrm 0 (Nat.zero_le d), hN]
          have h3 := mul_le_mul_of_nonneg_right (show c + θ ≤ α / 2 by linarith)
            (pow_nonneg hN.le (d + 1))
          have h4 : N * (α / 2 * N ^ d) = α / 2 * N ^ (d + 1) := by rw [pow_succ]; ring
          simp only [pow_zero, div_one, Nat.sub_zero]
          nlinarith only [h0, h1, h2, h3, h4, hN]
        · intro τ hτ
          have e : (univ.filter fun y : Fin 0 → V ↦
              joinTuple (by omega : (d - 0) + 0 = d) τ y ∈ rB (Fs 0)) = univ :=
            filter_true_of_mem fun y _ ↦ by convert hτ; funext i; simp [joinTuple]
          rw [e]; simp
      | succ j ih =>
        obtain ⟨B, hB, hBe⟩ := ih (by omega)
        let αj := (α / 2) / (4 : ℝ) ^ j
        let εj := ((2 : ℝ) ^ j - 1) * (5 * θ / αd)
        have hαj : 0 < αj := by positivity
        have hαd_le : αd ≤ αj := by
          rw [hαd_def]; exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by norm_num) (by omega))
        let s' := d - (j + 1)
        have hs'1 : s' + 1 = d - j := by omega
        have h1 : (s' + 1) + j = d := by omega
        have h2 : s' + (j + 1) = d := by omega
        let e : Fin (d - j) ≃ Fin (s' + 1) := finCongr hs'1.symm
        let B' := B.image (· ∘ e.symm)
        have hB' : #B' = #B :=
          card_image_of_injective B fun _ _ h ↦ funext fun i ↦ by simpa using congrFun h (e i)
        let X := fI B'
        let C := univ.filter fun σ : Fin s' → V ↦ αj / 2 * N ≤ #(X σ)
        have hC : αj / 2 * N ^ s' ≤ #C := by
          have hlb : αj * N ^ (s' + 1) ≤ ∑ σ : Fin s' → V, (#(X σ) : ℝ) := by
            rw [← Nat.cast_sum, ← hcardI, hB', hs'1]; exact hB
          have hub : (∑ σ : Fin s' → V, (#(X σ) : ℝ)) ≤ (#C : ℝ) * N + N ^ s' * (αj / 2 * N) :=
            (sum_le_sum (g := fun σ ↦ (if σ ∈ C then N else 0) + αj / 2 * N) fun σ _ ↦ by
              split_ifs with h
              · have : (#(X σ) : ℝ) ≤ N := Nat.cast_le.mpr ((card_le_univ _).trans_eq card_univ)
                nlinarith only [this, hαj, hN]
              · linarith [not_le.mp fun h' ↦ h (mem_filter.mpr ⟨mem_univ _, h'⟩)]).trans_eq (by
              simp [sum_add_distrib, N])
          rw [pow_succ] at hlb; nlinarith only [hlb, hub, hN]
        let Fnext := Fs (j + 1)
        let badMid (σ : Fin s' → V) := univ.filter fun y' : Fin (j + 1) → V ↦
          joinTuple h2 σ y' ∈ rM Fnext
        have hbm : (∑ σ : Fin s' → V, (#(badMid σ) : ℝ)) ≤ θ * N ^ d := by
          have hje := card_filter_equiv (Equiv.ofBijective _ (joinTuple_equiv (V := V) h2))
            (· ∈ rM Fnext)
          simp only [filter_mem_eq_inter, univ_inter, Equiv.ofBijective_apply] at hje
          rw [← Nat.cast_sum, ← hje]; exact hrm (j + 1) hj'
        let BadC := C.filter fun σ ↦ 4 * θ / αj * N ^ (j + 1) < #(badMid σ)
        have hBadC : (#BadC : ℝ) ≤ αj / 4 * N ^ s' := by
          have h3 : (#BadC : ℝ) * (4 * θ / αj * N ^ (j + 1)) ≤ θ * (N ^ s' * N ^ (j + 1)) := by
            rw [← pow_add, h2]
            exact (show (#BadC : ℝ) * (4 * θ / αj * N ^ (j + 1)) ≤
                ∑ σ ∈ BadC, (#(badMid σ) : ℝ) by
              rw [← nsmul_eq_mul, ← sum_const]
              exact sum_le_sum fun _ h ↦ (mem_filter.mp h).2.le).trans
              ((sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _).trans hbm)
          have h4 : αj / 4 * N ^ s' * (4 * θ / αj * N ^ (j + 1)) =
              θ * (N ^ s' * N ^ (j + 1)) := by field_simp [hαj.ne']
          nlinarith only [h3, h4, show (0 : ℝ) < 4 * θ / αj * N ^ (j + 1) by positivity]
        refine ⟨C \ BadC, ?_, ?_⟩
        · have hsd : (#(C \ BadC) : ℝ) + #BadC = #C := by
            exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ _)
          rw [show (α / 2) / (4 : ℝ) ^ (j + 1) = αj / 4 by dsimp [αj]; rw [pow_succ]; ring]
          linarith
        · intro σ hσ
          rcases mem_sdiff.mp hσ with ⟨hσC, hσNB⟩
          have hXσ : αj / 2 * N ≤ #(X σ) := (mem_filter.mp hσC).2
          have hbm_le : (#(badMid σ) : ℝ) ≤ 4 * θ / αj * N ^ (j + 1) :=
            not_lt.mp fun h ↦ hσNB (mem_filter.mpr ⟨hσC, h⟩)
          let goodY (x : V) := univ.filter fun y : Fin j → V ↦
            joinTuple h1 (Fin.cons x σ) y ∈ rB (Fs j)
          have hgoodY : ∀ x ∈ X σ, (#(univ.filter fun y ↦ y ∉ goodY x) : ℝ) ≤ εj * N ^ j := by
            intro x hx
            rcases mem_image.mp (mem_filter.mp hx).2 with ⟨τ, hτB, hτe⟩
            have hext := hBe τ hτB
            rw [show (univ.filter fun y : Fin j → V ↦
                joinTuple (by omega : (d - j) + j = d) τ y ∈ rB (Fs j)) = goodY x by
              ext y; simp only [goodY, mem_filter, mem_univ, true_and]
              rw [show joinTuple (by omega : (d - j) + j = d) τ y =
                  joinTuple h1 (Fin.cons x σ) y by
                funext i; simp only [joinTuple]
                split_ifs with a b <;> try omega
                · simpa [e] using congrFun hτe ⟨i.val, b⟩
                · congr 1; ext; dsimp; omega]] at hext
            have ht := card_filter_add_not (fun y : Fin j → V ↦ y ∈ goodY x)
            simp at ht; linarith
          let BadY := univ.filter fun y : Fin j → V ↦
            (#((X σ).filter fun x ↦ y ∈ goodY x) : ℝ) < #(X σ) / 2
          have hBadY : (#BadY : ℝ) ≤ 2 * εj * N ^ j := by
            have hcb : (#BadY : ℝ) * (#(X σ) / 2) ≤ #(X σ) * (εj * N ^ j) := by
              calc _ ≤ ∑ y ∈ BadY, (#((X σ).filter fun x ↦ y ∉ goodY x) : ℝ) := by
                    rw [← nsmul_eq_mul, ← sum_const]
                    refine sum_le_sum fun y hy ↦ ?_
                    have hp : (#((X σ).filter fun x ↦ y ∈ goodY x) : ℝ) +
                        #((X σ).filter fun x ↦ y ∉ goodY x) = #(X σ) := by
                      exact_mod_cast card_filter_add_card_filter_not (s := X σ) (y ∈ goodY ·)
                    linarith [(mem_filter.mp hy).2]
                _ ≤ ∑ y : Fin j → V, (#((X σ).filter fun x ↦ y ∉ goodY x) : ℝ) :=
                    sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
                _ = ∑ x ∈ X σ, (#(univ.filter fun y ↦ y ∉ goodY x) : ℝ) := by
                    rw [← Nat.cast_sum, ← Nat.cast_sum]; congr 1
                    simp only [card_filter]; exact sum_comm
                _ ≤ #(X σ) * (εj * N ^ j) := by
                    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hgoodY
            nlinarith only [hcb, show (0 : ℝ) < #(X σ) from lt_of_lt_of_le (by positivity) hXσ]
          let E₁ := univ.filter fun y' : Fin (j + 1) → V ↦ Fin.init y' ∈ BadY
          let E₂ := univ.filter fun y' : Fin (j + 1) → V ↦
            y' (Fin.last j) ∈ univ.image σ ∪ univ.image (Fin.init y')
          let BadAll := univ.filter fun y' : Fin (j + 1) → V ↦ joinTuple h2 σ y' ∉ rB Fnext
          have hsub : BadAll ⊆ E₁ ∪ E₂ ∪ badMid σ := fun y' hy' ↦ by
            by_cases hE1 : y' ∈ E₁; · exact mem_union_left _ (mem_union_left _ hE1)
            by_cases hE2 : y' ∈ E₂; · exact mem_union_left _ (mem_union_right _ hE2)
            refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
            have hz_img : y' (Fin.last j) ∉ univ.image σ ∪ univ.image (Fin.init y') :=
              fun h ↦ hE2 (mem_filter.mpr ⟨mem_univ _, h⟩)
            have hXg : (#(X σ) : ℝ) / 2 ≤ #((X σ).filter fun x ↦ Fin.init y' ∈ goodY x) :=
              not_lt.mp fun h ↦ hE1 (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
            let Xg := ((X σ).filter fun x ↦ Fin.init y' ∈ goodY x).erase (y' (Fin.last j))
            have hXg_sub : Xg ⊆ fI Fnext (joinTuple h2 σ y') := fun x hx ↦ by
              rcases mem_erase.mp hx with ⟨hne, hx1⟩
              have hρb := (mem_filter.mp (mem_filter.mp hx1).2).2
              have hzn : y' (Fin.last j) ∉
                  univ.image (joinTuple h1 (Fin.cons x σ) (Fin.init y')) := by
                simp only [image_eq_toFinset, ofFn_joinTuple_eq, ofFn_cons_eq, List.toFinset_append,
                  List.toFinset_cons, insert_union, mem_insert, not_or]
                exact ⟨hne.symm, by simpa [image_eq_toFinset] using hz_img⟩
              have hs := hstep (hFi j) hρb hzn
              have heq : Fin.snoc (α := fun _ ↦ V)
                  (joinTuple h1 (Fin.cons (α := fun _ ↦ V) x σ) (Fin.init y')) (y' (Fin.last j)) =
                  Fin.cons (α := fun _ ↦ V) x (joinTuple h2 σ (Fin.snoc (α := fun _ ↦ V)
                    (Fin.init y') (y' (Fin.last j)))) := ofFn_inj (by
                simp only [ofFn_snoc_eq, ofFn_joinTuple_eq, ofFn_cons_eq,
                  List.cons_append, List.append_assoc])
              rw [Fin.snoc_init_self] at heq; rw [heq] at hs; exact mem_filter.mpr ⟨mem_univ _, hs⟩
            have hXg_lb : c * N ≤ #Xg := by
              have h1' := pred_card_le_card_erase
                (s := (X σ).filter fun x ↦ Fin.init y' ∈ goodY x) (a := y' (Fin.last j))
              change _ ≤ #Xg at h1'
              have hr : (#((X σ).filter fun x ↦ Fin.init y' ∈ goodY x) : ℝ) ≤ (#Xg : ℝ) + 1 := by
                exact_mod_cast (by omega : _ ≤ #Xg + 1)
              have h1N : (1 : ℝ) ≤ αd / 8 * N := by linarith [(div_le_iff₀ hαd).mp hn1]
              nlinarith only [hXσ, hXg, hr, h1N, hαd_le, hc2, hN]
            exact mem_filter.mpr ⟨mem_univ _, hXg_lb.trans (Nat.cast_le.mpr (card_le_card hXg_sub)),
              not_le.mp fun h ↦ (mem_filter.mp hy').2 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
          have hE1 : (#E₁ : ℝ) ≤ 2 * εj * N ^ (j + 1) := by
            have hc' : #E₁ = #BadY * Fintype.card V := by
              rw [card_filter_equiv snocEquiv]; simp [snocEquiv, filter_const, apply_ite card]
            rw [hc', Nat.cast_mul, pow_succ, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hBadY hN.le
          have hE2 : (#E₂ : ℝ) ≤ (d : ℝ) * N ^ j := by
            have hc' : #E₂ = ∑ y : Fin j → V, #(univ.image σ ∪ univ.image y) := by
              rw [card_filter_equiv snocEquiv]
              simp only [snocEquiv, Equiv.coe_fn_mk, Fin.init_snoc, Fin.snoc_last,
                filter_mem_eq_inter, univ_inter]
            rw [hc', Nat.cast_sum]
            refine (sum_le_sum (g := fun _ ↦ (d : ℝ)) fun y _ ↦ ?_).trans_eq (by
              simp [N, mul_comm])
            have h1' : #(univ.image σ) ≤ s' := by simpa using card_image_le (f := σ) (s := univ)
            have h2' : #(univ.image y) ≤ j := by simpa using card_image_le (f := y) (s := univ)
            exact_mod_cast (card_union_le _ _).trans (by omega : _ ≤ d)
          have hba : (#BadAll : ℝ) ≤ #E₁ + #E₂ + #(badMid σ) := by
            exact_mod_cast (card_le_card hsub).trans
              ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
          have hdθ : (d : ℝ) * N ^ j ≤ θ / αd * N ^ (j + 1) := by
            rw [pow_succ]; nlinarith only [(div_le_iff₀ hN).mp hn2, pow_nonneg hN.le j]
          have h4m := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) hαd hαd_le : 4 * θ / αj ≤ 4 * θ / αd)
            (pow_nonneg hN.le (j + 1))
          have hp := card_filter_add_not
            (fun y' : Fin (j + 1) → V ↦ joinTuple h2 σ y' ∈ rB Fnext)
          simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hp
          have hlin : (1 - ((2 : ℝ) ^ (j + 1) - 1) * (5 * θ / αd)) * N ^ (j + 1) =
              N ^ (j + 1) - 2 * εj * N ^ (j + 1) - θ / αd * N ^ (j + 1) -
                4 * θ / αd * N ^ (j + 1) := by dsimp [εj]; rw [pow_succ]; ring
          change _ ≤ (#(univ.filter fun y' ↦ joinTuple h2 σ y' ∈ rB Fnext) : ℝ)
          linarith only [hE1, hE2, hbm_le, hba, hdθ, h4m, hp, hlin]
    obtain ⟨Bd, hBd, hBde⟩ := hind d le_rfl
    obtain ⟨τ₀, hτ₀⟩ := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by
      simp only [tsub_self, pow_zero, mul_one]; positivity) hBd))
    have hbig := hBde τ₀ hτ₀
    rw [show (univ.filter fun y : Fin d → V ↦
        joinTuple (by omega : (d - d) + d = d) τ₀ y ∈ rB (Fs d)) = rB (Fs d) by
      ext y; simp only [mem_filter, mem_univ, true_and]
      rw [show joinTuple (by omega : (d - d) + d = d) τ₀ y = y by
        funext i; simp [joinTuple]]] at hbig
    have hε : ((2 : ℝ) ^ d - 1) * (5 * θ / αd) ≤ 1 / 8 := by
      rw [mul_div_assoc, hθαd]
      have h2p : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      rw [show ((2 : ℝ) ^ d - 1) * (5 * (1 / (40 * (2 : ℝ) ^ d))) =
        1 / 8 - 1 / (8 * (2 : ℝ) ^ d) by field_simp [h2p.ne']; ring]
      linarith [show (0 : ℝ) < 1 / (8 * (2 : ℝ) ^ d) by positivity]
    have hrb : (7 / 8 : ℝ) * N ^ d ≤ #(rB (Fs d)) :=
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hN.le d)).trans hbig
    have hdN : (d : ℝ) ≤ N / 8 := by nlinarith only [(div_le_iff₀ hN).mp hn2, hθle, hN]
    have hFn : (7 / 8 : ℝ) * N ^ d * ((7 / 8 : ℝ) * N) ≤ #(Fs (d + 1)) := by
      change _ ≤ (#(stepReach H η (Fs d)) : ℝ)
      rw [hcardO, Nat.cast_sum]
      calc _ ≤ (#(rB (Fs d)) : ℝ) * ((7 / 8 : ℝ) * N) :=
            mul_le_mul_of_nonneg_right hrb (by positivity)
        _ ≤ ∑ ρ ∈ rB (Fs d), (#(fO (stepReach H η (Fs d)) ρ) : ℝ) := by
            rw [← nsmul_eq_mul, ← sum_const]
            refine sum_le_sum fun ρ hρ ↦ ?_
            have hsub : univ \ univ.image ρ ⊆ fO (stepReach H η (Fs d)) ρ := fun y hy ↦
              mem_filter.mpr ⟨mem_univ _, hstep (hFi d) hρ (mem_sdiff.mp hy).2⟩
            have hi : (#(univ.image ρ) : ℝ) ≤ d := by
              exact_mod_cast (by simpa using card_image_le (f := ρ) (s := univ) :
                #(univ.image ρ) ≤ d)
            have hs' : (#(univ \ univ.image ρ) : ℝ) + #(univ.image ρ) = N := by
              simpa only [N, Nat.cast_add] using congrArg (Nat.cast (R := ℝ))
                ((card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ)
            exact (by linarith : (7 / 8 : ℝ) * N ≤ #(univ \ univ.image ρ)).trans
              (Nat.cast_le.mpr (card_le_card hsub))
        _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    change (3 / 4 : ℝ) * N ^ (d + 1) ≤ #(Fs (d + 1))
    rw [pow_succ]; nlinarith only [hFn, pow_nonneg hN.le d, hN]

end TauCeti.UniformHypergraph
