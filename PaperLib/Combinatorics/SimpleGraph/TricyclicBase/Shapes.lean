module

public import PaperLib.Combinatorics.SimpleGraph.ChainDecomposition
public import PaperLib.Combinatorics.SimpleGraph.TricyclicBase.Defs

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma

/-!
# Pair-Multiplicity Transport and Canonical Tricyclic Multigraph Shapes

This module provides unordered endpoint-pair multiplicity (`SimpleGraph.pairCard`), fiberwise
reindexing transport (`SimpleGraph.transport_by_pairCard`), and reductions of all fifteen canonical
connected multigraph shapes on `r ∈ {1, 2, 3, 4}` branch vertices with `r + 2` chains and minimum
multigraph degree at least `3` (`SimpleGraph.shape_1a` through `SimpleGraph.shape_8`) to the eight
Geng–Li tricyclic base families `SimpleGraph.IsTricyclicBase1` through
`SimpleGraph.IsTricyclicBase8` via tadpole peeling and chain-length sorting.

## Main declarations

* `SimpleGraph.pairCard`, `SimpleGraph.pairCard_def`, `SimpleGraph.pairCard_symm`,
  `SimpleGraph.pairCard_perm`, `SimpleGraph.transport_by_pairCard`: unordered endpoint-pair
  multiplicity and fiberwise reindexing isomorphism for subdivided multigraphs.
* `SimpleGraph.shape_1a` .. `SimpleGraph.shape_8`: reduction of the fifteen canonical multigraph
  shapes to `SimpleGraph.IsTricyclicBase1` .. `SimpleGraph.IsTricyclicBase8`.

## References

* Xiaoxia Fan, Yanfeng Luo, *Tricyclic graphs with exactly two main eigenvalues*,
  arXiv:1012.0963 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace SimpleGraph

section TricyclicBaseShapes

/-! ### 1. Pair-Multiplicity Transport and Sorting Helpers -/

/-- Number of chain indices `e : Fin m` whose unordered endpoint pair `{src e, dst e}` equals
`{u, v}`. -/
def pairCard {r m : ℕ} (src dst : Fin m → Fin r) (u v : Fin r) : ℕ :=
  (Finset.univ.filter fun e : Fin m ↦ s(src e, dst e) = s(u, v)).card

theorem pairCard_def {r m : ℕ} (src dst : Fin m → Fin r) (u v : Fin r) :
    pairCard src dst u v =
      (Finset.univ.filter fun e : Fin m ↦ s(src e, dst e) = s(u, v)).card := rfl

theorem pairCard_symm {r m : ℕ} (src dst : Fin m → Fin r) (u v : Fin r) :
    pairCard src dst u v = pairCard src dst v u := by
  simp only [pairCard, Sym2.eq_swap]

theorem pairCard_perm {r m : ℕ} (src dst : Fin m → Fin r) (π : Equiv.Perm (Fin r))
    (u v : Fin r) :
    pairCard (fun e ↦ π (src e)) (fun e ↦ π (dst e)) u v =
      pairCard src dst (π.symm u) (π.symm v) := by
  simp only [pairCard]; congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by rw [← h1, π.symm_apply_apply], by rw [← h2, π.symm_apply_apply]⟩
    · exact Or.inr ⟨by rw [← h1, π.symm_apply_apply], by rw [← h2, π.symm_apply_apply]⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by rw [h1, π.apply_symm_apply], by rw [h2, π.apply_symm_apply]⟩
    · exact Or.inr ⟨by rw [h1, π.apply_symm_apply], by rw [h2, π.apply_symm_apply]⟩

/-- If permuting branch vertices by `π` matches unordered pair multiplicities `pairCard` against
target endpoint maps `(src₂, dst₂)`, then any simple subdivided multigraph on `(src₁, dst₁, len₁)`
is isomorphic via `chainGraphReindexIso` to one on `(src₂, dst₂, len₂)`. -/
theorem transport_by_pairCard {r m : ℕ}
    {src₁ dst₁ : Fin m → Fin r} {len₁ : Fin m → ℕ} (hValid : IsSimpleSubdivision src₁ dst₁ len₁)
    (src₂ dst₂ : Fin m → Fin r) (π : Equiv.Perm (Fin r))
    (hcard : ∀ u v : Fin r, u.val ≤ v.val →
      pairCard src₁ dst₁ (π.symm u) (π.symm v) = pairCard src₂ dst₂ u v) :
    ∃ len₂ : Fin m → ℕ, IsSimpleSubdivision src₂ dst₂ len₂ ∧
      Nonempty (chainGraph src₁ dst₁ len₁ ≃g chainGraph src₂ dst₂ len₂) := by
  classical
  let f₁ : Fin m → Sym2 (Fin r) := fun e ↦ s(π (src₁ e), π (dst₁ e))
  let f₂ : Fin m → Sym2 (Fin r) := fun e ↦ s(src₂ e, dst₂ e)
  have hfib : ∀ p : Sym2 (Fin r),
      Fintype.card {e : Fin m // f₁ e = p} = Fintype.card {e : Fin m // f₂ e = p} := by
    intro p; refine Sym2.inductionOn p fun u v ↦ ?_
    simp only [Fintype.card_subtype]
    change pairCard (fun e ↦ π (src₁ e)) (fun e ↦ π (dst₁ e)) u v = pairCard src₂ dst₂ u v
    rw [pairCard_perm]
    rcases le_total u.val v.val with h | h
    · exact hcard u v h
    · rw [pairCard_symm, pairCard_symm src₂ dst₂]; exact hcard v u h
  let eqvFib : ∀ p : Sym2 (Fin r), {e : Fin m // f₁ e = p} ≃ {e : Fin m // f₂ e = p} :=
    fun p ↦ Fintype.equivOfCardEq (hfib p)
  let eE : Fin m ≃ Fin m :=
    (Equiv.sigmaFiberEquiv f₁).symm.trans <|
      (Equiv.sigmaCongrRight eqvFib).trans (Equiv.sigmaFiberEquiv f₂)
  have hsym : ∀ e : Fin m, s(src₂ (eE e), dst₂ (eE e)) = s(π (src₁ e), π (dst₁ e)) := fun e ↦
    (eqvFib (f₁ e) ⟨e, rfl⟩).property
  let len₂ : Fin m → ℕ := fun e ↦ len₁ (eE.symm e)
  let flip : Fin m → Bool := fun e ↦ !(src₂ (eE e) == π (src₁ e) && dst₂ (eE e) == π (dst₁ e))
  have hflip : ∀ e : Fin m,
      (flip e = false ∧ src₂ (eE e) = π (src₁ e) ∧ dst₂ (eE e) = π (dst₁ e)) ∨
      (flip e = true ∧ src₂ (eE e) = π (dst₁ e) ∧ dst₂ (eE e) = π (src₁ e)) := by
    intro e; have hs := hsym e; rw [Sym2.eq_iff] at hs; dsimp only [flip]
    by_cases h : src₂ (eE e) = π (src₁ e) ∧ dst₂ (eE e) = π (dst₁ e)
    · exact Or.inl ⟨by simp [h.1, h.2], h.1, h.2⟩
    · have h' := hs.resolve_left h
      have hbf : (src₂ (eE e) == π (src₁ e) && dst₂ (eE e) == π (dst₁ e)) = false := by
        cases h1 : (src₂ (eE e) == π (src₁ e)) <;> cases h2 : (dst₂ (eE e) == π (dst₁ e))
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩ h
      exact Or.inr ⟨by rw [hbf]; rfl, h'.1, h'.2⟩
  have hsrc : ∀ e : Fin m, src₂ (eE e) = π (if flip e then dst₁ e else src₁ e) := fun e ↦ by
    rcases hflip e with ⟨hf, h1, _⟩ | ⟨hf, h1, _⟩ <;> simp [hf, h1]
  have hdst : ∀ e : Fin m, dst₂ (eE e) = π (if flip e then src₁ e else dst₁ e) := fun e ↦ by
    rcases hflip e with ⟨hf, _, h2⟩ | ⟨hf, _, h2⟩ <;> simp [hf, h2]
  have hValid₂ : IsSimpleSubdivision src₂ dst₂ len₂ := by
    refine ⟨fun e ↦ hValid.1 (eE.symm e), fun e heq ↦ ?_, fun e₁ e₂ hne hl1 hl2 hsym2 ↦ ?_⟩
    · have hs := hsym (eE.symm e); rw [eE.apply_symm_apply, heq, Sym2.eq_iff] at hs
      have hloop : src₁ (eE.symm e) = dst₁ (eE.symm e) := by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact π.injective (h1.symm.trans h2)
        · exact π.injective (h2.symm.trans h1)
      exact hValid.2.1 (eE.symm e) hloop
    · have hs1 := hsym (eE.symm e₁); rw [eE.apply_symm_apply] at hs1
      have hs2 := hsym (eE.symm e₂); rw [eE.apply_symm_apply] at hs2
      have heq' : s(π (src₁ (eE.symm e₁)), π (dst₁ (eE.symm e₁))) =
          s(π (src₁ (eE.symm e₂)), π (dst₁ (eE.symm e₂))) := hs1.symm.trans (hsym2.trans hs2)
      rw [Sym2.eq_iff] at heq'
      refine hValid.2.2 (eE.symm e₁) (eE.symm e₂) (fun h ↦ hne (eE.symm.injective h)) hl1 hl2 ?_
      rw [Sym2.eq_iff]
      rcases heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨π.injective h1, π.injective h2⟩
      · exact Or.inr ⟨π.injective h1, π.injective h2⟩
  refine ⟨len₂, hValid₂, ⟨chainGraphReindexIso π eE flip
    (fun e ↦ by simp [len₂]) hsrc hdst⟩⟩

private theorem sort2_pair (a b : ℕ) :
    ∃ x y : ℕ, y ≤ x ∧ ∃ e : Fin 2 ≃ Fin 2,
      ∀ i : Fin 2, (![x, y] : Fin 2 → ℕ) (e i) = ![a, b] i := by
  by_cases h : b ≤ a
  · exact ⟨a, b, h, Equiv.refl _, fun _ ↦ rfl⟩
  · exact ⟨b, a, by omega, Equiv.swap 0 1, fun i ↦ by fin_cases i <;> rfl⟩

private theorem sort3_triple (a b c : ℕ) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧
      ∃ e : Fin 3 ≃ Fin 3, ∀ i : Fin 3, (![x, y, z] : Fin 3 → ℕ) (e i) = ![a, b, c] i := by
  let f : Fin 3 → ℕ := ![a, b, c]
  let σ : Equiv.Perm (Fin 3) := Tuple.sortDesc f
  have hanti : Antitone (f ∘ σ) := Tuple.antitone_sortDesc f
  refine ⟨f (σ 0), f (σ 1), f (σ 2), hanti (by decide), hanti (by decide), σ.symm, fun i ↦ ?_⟩
  have h012 : ∀ j : Fin 3, (![f (σ 0), f (σ 1), f (σ 2)] : Fin 3 → ℕ) j = f (σ j) := fun j ↦ by
    fin_cases j <;> rfl
  rw [h012, σ.apply_symm_apply]

private theorem sort4_quad (a b c d : ℕ) :
    ∃ w x y z : ℕ, z ≤ y ∧ y ≤ x ∧ x ≤ w ∧
      ∃ e : Fin 4 ≃ Fin 4, ∀ i : Fin 4, (![w, x, y, z] : Fin 4 → ℕ) (e i) = ![a, b, c, d] i := by
  let f : Fin 4 → ℕ := ![a, b, c, d]
  let σ : Equiv.Perm (Fin 4) := Tuple.sortDesc f
  have hanti : Antitone (f ∘ σ) := Tuple.antitone_sortDesc f
  refine ⟨f (σ 0), f (σ 1), f (σ 2), f (σ 3), hanti (by decide), hanti (by decide),
    hanti (by decide), σ.symm, fun i ↦ ?_⟩
  have h0123 : ∀ j : Fin 4,
      (![f (σ 0), f (σ 1), f (σ 2), f (σ 3)] : Fin 4 → ℕ) j = f (σ j) := fun j ↦ by
    fin_cases j <;> rfl
  rw [h0123, σ.apply_symm_apply]

private theorem sort2_bounds {a b x y : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hpar : ¬(a = 1 ∧ b = 1))
    (hyx : y ≤ x) (e : Fin 2 ≃ Fin 2) (he : ∀ i : Fin 2, (![x, y] : Fin 2 → ℕ) (e i) = ![a, b] i) :
    1 ≤ y ∧ 2 ≤ x := by
  have hy1 : 1 ≤ y := by
    have h := he (e.symm 1); rw [e.apply_symm_apply] at h
    generalize hk : e.symm 1 = k at h; fin_cases k <;> simp at h <;> omega
  refine ⟨hy1, ?_⟩
  by_contra hlt
  have h0 := he 0; have h1 := he 1
  generalize hk0 : e 0 = k0 at h0; generalize hk1 : e 1 = k1 at h1
  fin_cases k0 <;> fin_cases k1 <;> simp at h0 h1 <;> exact hpar ⟨by omega, by omega⟩

/-! ### 2. Index-Peeling Helpers for `Fin` Chain Graphs -/

private def attachTadpoleCongrEq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {v₀ : V} {w₀ : W} (hv : e v₀ = w₀) {L₁ L₂ c₁ c₂ : ℕ}
    (hL : L₁ = L₂) (hc : c₁ = c₂) :
    G.attachTadpole v₀ L₁ c₁ ≃g H.attachTadpole w₀ L₂ c₂ := by
  subst hv; subst hL; subst hc; exact attachTadpoleCongr e v₀ L₁ c₁

private def finCastSuccEquiv (n : ℕ) : {x : Fin (n + 1) // x ≠ Fin.last n} ≃ Fin n where
  toFun x := x.val.castPred x.property
  invFun i := ⟨i.castSucc, Fin.castSucc_ne_last i⟩
  left_inv x := Subtype.ext (Fin.castSucc_castPred x.val x.property)
  right_inv _ := Fin.castPred_castSucc

private def finLastTwoEquiv (n : ℕ) :
    {x : Fin (n + 2) // x ≠ ⟨n, by omega⟩ ∧ x ≠ Fin.last (n + 1)} ≃ Fin n where
  toFun x := ⟨x.val.val, by
    have h1 := x.val.isLt
    have h2 : x.val.val ≠ n := fun h ↦ x.property.1 (Fin.ext h)
    have h3 : x.val.val ≠ n + 1 := fun h ↦ x.property.2 (Fin.ext h)
    omega⟩
  invFun i := ⟨⟨i.val, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl

/-- Peel the last self-loop `e = Fin.last m` at `b₀` from `chainGraph src dst len` into
`attachTadpole _ (Sum.inl b₀) 0 (len (Fin.last m))`. -/
private def peelLastLoop {r m : ℕ} {src dst : Fin (m + 1) → Fin r} {len : Fin (m + 1) → ℕ}
    (b₀ : Fin r) (hs : src (Fin.last m) = b₀) (hd : dst (Fin.last m) = b₀)
    (hc : 3 ≤ len (Fin.last m)) :
    chainGraph src dst len ≃g
      (chainGraph (fun e : Fin m ↦ src e.castSucc) (fun e : Fin m ↦ dst e.castSucc)
        (fun e : Fin m ↦ len e.castSucc)).attachTadpole (Sum.inl b₀) 0 (len (Fin.last m)) :=
  (chainGraphLoopIsoAttachTadpole (Fin.last m) b₀ hs hd hc).trans <|
    attachTadpoleCongrEq
      (chainGraphReindexIso
        (src₁ := fun e : {e : Fin (m + 1) // e ≠ Fin.last m} ↦ src e.val)
        (dst₁ := fun e : {e : Fin (m + 1) // e ≠ Fin.last m} ↦ dst e.val)
        (len₁ := fun e : {e : Fin (m + 1) // e ≠ Fin.last m} ↦ len e.val)
        (src₂ := fun e : Fin m ↦ src e.castSucc)
        (dst₂ := fun e : Fin m ↦ dst e.castSucc)
        (len₂ := fun e : Fin m ↦ len e.castSucc)
        (Equiv.refl (Fin r)) (finCastSuccEquiv m) (fun _ ↦ false)
        (fun e ↦ by simp [finCastSuccEquiv])
        (fun e ↦ by simp [finCastSuccEquiv])
        (fun e ↦ by simp [finCastSuccEquiv]))
      rfl rfl rfl

/-- Peel the last branch vertex `Fin.last r` carrying bridge `⟨m, _⟩` from `b₀.castSucc` to
`Fin.last r` and loop `Fin.last (m + 1)` at `Fin.last r`. -/
private def peelLastLeafLoop {r m : ℕ} {src dst : Fin (m + 2) → Fin (r + 1)}
    {len : Fin (m + 2) → ℕ}
    (b₀ : Fin r) (hsBr : src ⟨m, by omega⟩ = b₀.castSucc)
    (hdBr : dst ⟨m, by omega⟩ = Fin.last r) (hL : 1 ≤ len ⟨m, by omega⟩)
    (hsLoop : src (Fin.last (m + 1)) = Fin.last r)
    (hdLoop : dst (Fin.last (m + 1)) = Fin.last r) (hc : 3 ≤ len (Fin.last (m + 1)))
    (hother : ∀ e : Fin m, src ⟨e.val, by omega⟩ ≠ Fin.last r ∧
        dst ⟨e.val, by omega⟩ ≠ Fin.last r) :
    chainGraph src dst len ≃g
      (chainGraph (fun e : Fin m ↦ (src ⟨e.val, by omega⟩).castPred (hother e).1)
        (fun e : Fin m ↦ (dst ⟨e.val, by omega⟩).castPred (hother e).2)
        (fun e : Fin m ↦ len ⟨e.val, by omega⟩)).attachTadpole
        (Sum.inl b₀) (len ⟨m, by omega⟩) (len (Fin.last (m + 1))) := by
  have hother' : ∀ e : Fin (m + 2), e ≠ ⟨m, by omega⟩ → e ≠ Fin.last (m + 1) →
      src e ≠ Fin.last r ∧ dst e ≠ Fin.last r := fun e h1 h2 ↦ by
    have hlt : e.val < m := by
      have := e.isLt
      have hn1 : e.val ≠ m := fun h ↦ h1 (Fin.ext h)
      have hn2 : e.val ≠ m + 1 := fun h ↦ h2 (Fin.ext h)
      omega
    exact hother ⟨e.val, hlt⟩
  have hene : (⟨m, by omega⟩ : Fin (m + 2)) ≠ Fin.last (m + 1) := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  refine (chainGraphLeafLoopIsoAttachTadpole b₀.castSucc (Fin.last r) (Fin.castSucc_ne_last b₀)
    ⟨m, by omega⟩ (Fin.last (m + 1)) hene hsBr hdBr hL hsLoop hdLoop hc hother').trans ?_
  refine attachTadpoleCongrEq
    (chainGraphReindexIso
      (src₁ := fun e : {e : Fin (m + 2) // e ≠ ⟨m, by omega⟩ ∧ e ≠ Fin.last (m + 1)} ↦
        ⟨src e.val, (hother' e.val e.property.1 e.property.2).1⟩)
      (dst₁ := fun e : {e : Fin (m + 2) // e ≠ ⟨m, by omega⟩ ∧ e ≠ Fin.last (m + 1)} ↦
        ⟨dst e.val, (hother' e.val e.property.1 e.property.2).2⟩)
      (len₁ := fun e : {e : Fin (m + 2) // e ≠ ⟨m, by omega⟩ ∧ e ≠ Fin.last (m + 1)} ↦ len e.val)
      (src₂ := fun e : Fin m ↦ (src ⟨e.val, by omega⟩).castPred (hother e).1)
      (dst₂ := fun e : Fin m ↦ (dst ⟨e.val, by omega⟩).castPred (hother e).2)
      (len₂ := fun e : Fin m ↦ len ⟨e.val, by omega⟩)
      (finCastSuccEquiv r) (finLastTwoEquiv m) (fun _ ↦ false)
      (fun e ↦ by simp [finLastTwoEquiv])
      (fun e ↦ by simp [finCastSuccEquiv, finLastTwoEquiv])
      (fun e ↦ by simp [finCastSuccEquiv, finLastTwoEquiv]))
    (v₀ := Sum.inl ⟨b₀.castSucc, Fin.castSucc_ne_last b₀⟩) (w₀ := Sum.inl b₀)
    ((chainGraphReindexIso_inl ..).trans (congrArg Sum.inl Fin.castPred_castSucc)) rfl rfl

/-- An empty `chainGraph` on `B = Fin 1`, `E = Fin 0` is isomorphic to `⊥ : SimpleGraph Unit`. -/
private def emptyFin1IsoBot {src dst : Fin 0 → Fin 1} {len : Fin 0 → ℕ} :
    chainGraph src dst len ≃g (⊥ : SimpleGraph Unit) where
  toEquiv :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ Sum.inl 0
      left_inv := by
        rintro (u | ⟨e, _⟩)
        · exact congrArg Sum.inl (Subsingleton.elim _ _)
        · exact e.elim0
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro (u | ⟨e, _⟩) (v | ⟨e', _⟩)
    · simp [Subsingleton.elim u v]
    · exact e'.elim0
    · exact e.elim0
    · exact e.elim0

/-- Helper: reindex a `chainGraph` with equal endpoint and length functions on the same `Fin r` and
`Fin m`. -/
private def chainGraphCastIso {r m : ℕ} {src₁ dst₁ src₂ dst₂ : Fin m → Fin r}
    {len₁ len₂ : Fin m → ℕ}
    (hs : ∀ e, src₂ e = src₁ e) (hd : ∀ e, dst₂ e = dst₁ e) (hl : ∀ e, len₂ e = len₁ e) :
    chainGraph src₁ dst₁ len₁ ≃g chainGraph src₂ dst₂ len₂ :=
  chainGraphReindexIso (Equiv.refl _) (Equiv.refl _) (fun _ ↦ false) hl hs hd

/-- Helper: peeling a `chainGraph` on `Fin 1` with `0` remaining chains into `⊥ : SimpleGraph Unit`
attached with three tadpoles gives `IsTricyclicBase1`. -/
private theorem base1_of_peel3 {V : Type*} {G : SimpleGraph V}
    {c₁ c₂ c₃ L₁ L₂ L₃ : ℕ} (hc1 : 3 ≤ c₁) (hc2 : 3 ≤ c₂) (hc3 : 3 ≤ c₃)
    {src₀ dst₀ : Fin 0 → Fin 1} {len₀ : Fin 0 → ℕ}
    (φ : G ≃g (((chainGraph src₀ dst₀ len₀).attachTadpole (Sum.inl 0) L₁ c₁).attachTadpole
      (Sum.inl (Sum.inl 0)) L₂ c₂).attachTadpole (Sum.inl (Sum.inl (Sum.inl 0))) L₃ c₃) :
    G.IsTricyclicBase1 := by
  refine ⟨c₁, c₂, c₃, L₁ + 1, L₂ + 1, L₃ + 1, hc1, hc2, hc3, by omega, by omega, by omega, ⟨?_⟩⟩
  let e1 := attachTadpoleCongrEq (emptyFin1IsoBot (src := src₀) (dst := dst₀) (len := len₀))
    (v₀ := Sum.inl 0) (w₀ := ()) rfl (L₁ := L₁) (L₂ := L₁ + 1 - 1) (c₁ := c₁) (c₂ := c₁)
    (by omega) rfl
  let e2 := attachTadpoleCongrEq e1 (v₀ := Sum.inl (Sum.inl 0)) (w₀ := Sum.inl ()) rfl
    (L₁ := L₂) (L₂ := L₂ + 1 - 1) (c₁ := c₂) (c₂ := c₂) (by omega) rfl
  let e3 := attachTadpoleCongrEq e2
    (v₀ := Sum.inl (Sum.inl (Sum.inl 0))) (w₀ := Sum.inl (Sum.inl ())) rfl
    (L₁ := L₃) (L₂ := L₃ + 1 - 1) (c₁ := c₃) (c₂ := c₃) (by omega) rfl
  exact φ.trans e3

/-- Helper: peeling two tadpoles at `0` and `1` off a simple digon core `(0—1, 0—1)` gives
`IsTricyclicBase2`. -/
private theorem base2_of_digon_peel {V : Type*} {G : SimpleGraph V}
    {c₁ c₂ L₁ L₂ l0 l1 : ℕ} (hc1 : 3 ≤ c₁) (hc2 : 3 ≤ c₂)
    (hl0 : 1 ≤ l0) (hl1 : 1 ≤ l1) (hpar : ¬(l0 = 1 ∧ l1 = 1))
    {src₀ dst₀ : Fin 2 → Fin 2} {len₀ : Fin 2 → ℕ}
    (hs0 : ∀ e, src₀ e = 0) (hd0 : ∀ e, dst₀ e = 1)
    (hlen0 : len₀ 0 = l0) (hlen1 : len₀ 1 = l1)
    (φ : G ≃g ((chainGraph src₀ dst₀ len₀).attachTadpole (Sum.inl 0) L₁ c₁).attachTadpole
      (Sum.inl (Sum.inl 1)) L₂ c₂) :
    G.IsTricyclicBase2 := by
  obtain ⟨x, y, hyx, eS, heS⟩ := sort2_pair l0 l1
  obtain ⟨hy1, hx2⟩ := sort2_bounds hl0 hl1 hpar hyx eS heS
  refine ⟨c₁, c₂, L₁ + 1, L₂ + 1, x + 1, y + 1, hc1, hc2, by omega, by omega,
    by omega, by omega, by omega, ⟨?_⟩⟩
  let eCore : chainGraph src₀ dst₀ len₀ ≃g
      chainGraph (B := Fin 2) (E := Fin 2) (fun _ ↦ 0) (fun _ ↦ 1) ![x + 1 - 1, y + 1 - 1] :=
    chainGraphReindexIso (Equiv.refl _) eS (fun _ ↦ false)
      (fun e ↦ by
        have h := heS e
        have h' : (![x + 1 - 1, y + 1 - 1] : Fin 2 → ℕ) (eS e) =
            (![x, y] : Fin 2 → ℕ) (eS e) := by generalize hk : eS e = k; fin_cases k <;> simp
        rw [h', h]; fin_cases e <;> simp [hlen0, hlen1])
      (fun e ↦ (hs0 e).symm) (fun e ↦ (hd0 e).symm)
  let e1 := attachTadpoleCongrEq eCore (v₀ := Sum.inl 0) (w₀ := Sum.inl 0) rfl
    (L₁ := L₁) (L₂ := L₁ + 1 - 1) (c₁ := c₁) (c₂ := c₁) (by omega) rfl
  let e2 := attachTadpoleCongrEq e1 (v₀ := Sum.inl (Sum.inl 1)) (w₀ := Sum.inl (Sum.inl 1)) rfl
    (L₁ := L₂) (L₂ := L₂ + 1 - 1) (c₁ := c₂) (c₂ := c₂) (by omega) rfl
  exact φ.trans e2

/-- Helper: peeling one tadpole at `1` off a simple theta core `(0—1, 0—1, 0—1)` gives
`IsTricyclicBase3`. -/
private theorem base3_of_theta_peel {V : Type*} {G : SimpleGraph V}
    {c L l0 l1 l2 : ℕ} (hc : 3 ≤ c) (hl0 : 1 ≤ l0) (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2)
    (hp01 : ¬(l0 = 1 ∧ l1 = 1)) (hp02 : ¬(l0 = 1 ∧ l2 = 1)) (hp12 : ¬(l1 = 1 ∧ l2 = 1))
    {src₀ dst₀ : Fin 3 → Fin 2} {len₀ : Fin 3 → ℕ}
    (hs0 : ∀ e, src₀ e = 0) (hd0 : ∀ e, dst₀ e = 1)
    (hlen0 : len₀ 0 = l0) (hlen1 : len₀ 1 = l1) (hlen2 : len₀ 2 = l2)
    (φ : G ≃g (chainGraph src₀ dst₀ len₀).attachTadpole (Sum.inl 1) L c) :
    G.IsTricyclicBase3 := by
  obtain ⟨x, y, z, hzy, hyx, eS, heS⟩ := sort3_triple l0 l1 l2
  have hz1 : 1 ≤ z := by
    have h := heS (eS.symm 2); rw [eS.apply_symm_apply] at h
    generalize hk : eS.symm 2 = k at h; fin_cases k <;> simp at h <;> omega
  have hy2 : 2 ≤ y := by
    by_contra hlt
    have h1 := heS (eS.symm 1); rw [eS.apply_symm_apply] at h1
    have h2 := heS (eS.symm 2); rw [eS.apply_symm_apply] at h2
    have hne : eS.symm 1 ≠ eS.symm 2 := fun h ↦ by have := eS.symm.injective h; simp at this
    generalize ha : eS.symm 1 = a at h1 hne
    generalize hb : eS.symm 2 = b at h2 hne
    fin_cases a <;> fin_cases b <;> simp at h1 h2 hne
    · exact hp01 ⟨by omega, by omega⟩
    · exact hp02 ⟨by omega, by omega⟩
    · exact hp01 ⟨by omega, by omega⟩
    · exact hp12 ⟨by omega, by omega⟩
    · exact hp02 ⟨by omega, by omega⟩
    · exact hp12 ⟨by omega, by omega⟩
  refine ⟨c, L + 1, x + 1, y + 1, z + 1, hc, by omega, by omega, by omega, by omega, by omega,
    ⟨?_⟩⟩
  let eCore : chainGraph src₀ dst₀ len₀ ≃g
      chainGraph (B := Fin 2) (E := Fin 3) (fun _ ↦ 0) (fun _ ↦ 1)
        ![x + 1 - 1, y + 1 - 1, z + 1 - 1] :=
    chainGraphReindexIso (Equiv.refl _) eS (fun _ ↦ false)
      (fun e ↦ by
        have h := heS e
        have h' : (![x + 1 - 1, y + 1 - 1, z + 1 - 1] : Fin 3 → ℕ) (eS e) =
            (![x, y, z] : Fin 3 → ℕ) (eS e) := by generalize hk : eS e = k; fin_cases k <;> simp
        rw [h', h]; fin_cases e <;> simp [hlen0, hlen1, hlen2])
      (fun e ↦ (hs0 e).symm) (fun e ↦ (hd0 e).symm)
  exact φ.trans (attachTadpoleCongrEq eCore (v₀ := Sum.inl 1) (w₀ := Sum.inl 1) rfl
    (L₁ := L) (L₂ := L + 1 - 1) (c₁ := c) (c₂ := c) (by omega) rfl)

private theorem perm_fin2_cases {e : Fin 2 ≃ Fin 2} {x y a b : ℕ}
    (he : ∀ i : Fin 2, (![x, y] : Fin 2 → ℕ) (e i) = ![a, b] i) :
    (e 0 = 0 ∧ x = a ∧ y = b) ∨ (e 0 ≠ 0 ∧ y = a ∧ x = b) := by
  have h0 := he 0; have h1 := he 1
  by_cases h00 : e 0 = 0
  · have h11 : e 1 = 1 := by
      generalize hk : e 1 = k; fin_cases k
      · exact absurd (e.injective (hk.trans h00.symm)) (by decide)
      · rfl
    rw [h00] at h0; rw [h11] at h1
    exact Or.inl ⟨h00, by simpa using h0, by simpa using h1⟩
  · have h01 : e 0 = 1 := by
      generalize hk : e 0 = k; fin_cases k
      · exact absurd hk h00
      · rfl
    have h10 : e 1 = 0 := by
      generalize hk : e 1 = k; fin_cases k
      · rfl
      · exact absurd (e.injective (hk.trans h01.symm)) (by decide)
    rw [h01] at h0; rw [h10] at h1
    exact Or.inr ⟨h00, by simpa using h0, by simpa using h1⟩

/-- Helper: peeling one tadpole at `2` off the 3-vertex core `(0—1, 0—1, 0—2, 1—2)` gives
`IsTricyclicBase4`. -/
private theorem base4_of_core_peel {V : Type*} {G : SimpleGraph V}
    {c L l0 l1 l2 l3 : ℕ} (hc : 3 ≤ c)
    (hl0 : 1 ≤ l0) (hl1 : 1 ≤ l1) (hl2 : 1 ≤ l2) (hl3 : 1 ≤ l3)
    (hpar : ¬(l0 = 1 ∧ l1 = 1))
    {src₀ dst₀ : Fin 4 → Fin 3} {len₀ : Fin 4 → ℕ}
    (hs0 : ∀ e, src₀ e = ![0, 0, 0, 1] e) (hd0 : ∀ e, dst₀ e = ![1, 1, 2, 2] e)
    (hlen0 : len₀ 0 = l0) (hlen1 : len₀ 1 = l1) (hlen2 : len₀ 2 = l2) (hlen3 : len₀ 3 = l3)
    (φ : G ≃g (chainGraph src₀ dst₀ len₀).attachTadpole (Sum.inl 2) L c) :
    G.IsTricyclicBase4 := by
  obtain ⟨x, y, hyx, eS, heS⟩ := sort2_pair l0 l1
  obtain ⟨hy1, hx2⟩ := sort2_bounds hl0 hl1 hpar hyx eS heS
  let eE : Equiv.Perm (Fin 4) := if eS 0 = 0 then Equiv.refl _ else Equiv.swap 0 1
  have heE_len : ∀ e : Fin 4, (![x + 1 - 1, y + 1 - 1, l2 + 1 - 1, l3 + 1 - 1] : Fin 4 → ℕ)
      (eE e) = len₀ e := fun e ↦ by
    rcases perm_fin2_cases heS with ⟨h00, hx, hy⟩ | ⟨h00, hy, hx⟩ <;>
    · dsimp only [eE]; simp only [h00, ↓reduceIte]
      fin_cases e <;> simp [hlen0, hlen1, hlen2, hlen3, hx, hy, Equiv.swap_apply_of_ne_of_ne]
  refine ⟨c, L + 1, l2 + 1, l3 + 1, x + 1, y + 1, hc, by omega, by omega, by omega,
    by omega, by omega, by omega, ⟨?_⟩⟩
  let eCore : chainGraph src₀ dst₀ len₀ ≃g
      chainGraph (B := Fin 3) (E := Fin 4) ![0, 0, 0, 1] ![1, 1, 2, 2]
        ![x + 1 - 1, y + 1 - 1, l2 + 1 - 1, l3 + 1 - 1] :=
    chainGraphReindexIso (Equiv.refl _) eE (fun _ ↦ false) heE_len
      (fun e ↦ by
        simp only [Bool.false_eq_true, ↓reduceIte, hs0 e]
        dsimp only [eE]; by_cases h00 : eS 0 = 0 <;>
          simp only [h00, ↓reduceIte, Equiv.refl_apply]; fin_cases e <;> decide)
      (fun e ↦ by
        simp only [Bool.false_eq_true, ↓reduceIte, hd0 e]
        dsimp only [eE]; by_cases h00 : eS 0 = 0 <;>
          simp only [h00, ↓reduceIte, Equiv.refl_apply]; fin_cases e <;> decide)
  exact φ.trans (attachTadpoleCongrEq eCore (v₀ := Sum.inl 2) (w₀ := Sum.inl 2) rfl
    (L₁ := L) (L₂ := L + 1 - 1) (c₁ := c) (c₂ := c) (by omega) rfl)

/-! ### 3. The Fifteen Canonical Multigraph Shapes -/

/-- Shape 1a (`r = 1`, three loops at `0`) belongs to `IsTricyclicBase1`. -/
theorem shape_1a {len : Fin 3 → ℕ}
    (hV : IsSimpleSubdivision (fun _ : Fin 3 ↦ (0 : Fin 1)) (fun _ ↦ 0) len) :
    (chainGraph (fun _ : Fin 3 ↦ (0 : Fin 1)) (fun _ ↦ 0) len).IsTricyclicBase1 := by
  have hc0 : 3 ≤ len 0 := hV.2.1 0 rfl
  have hc1 : 3 ≤ len 1 := hV.2.1 1 rfl
  have hc2 : 3 ≤ len 2 := hV.2.1 2 rfl
  let p2 := peelLastLoop (m := 2) (src := fun _ : Fin 3 ↦ (0 : Fin 1)) (dst := fun _ ↦ 0)
    (len := len) 0 rfl rfl hc2
  let p1 := peelLastLoop (m := 1) (src := fun _ : Fin 2 ↦ (0 : Fin 1)) (dst := fun _ ↦ 0)
    (len := fun e : Fin 2 ↦ len e.castSucc) 0 rfl rfl hc1
  let p0 := peelLastLoop (m := 0) (src := fun _ : Fin 1 ↦ (0 : Fin 1)) (dst := fun _ ↦ 0)
    (len := fun e : Fin 1 ↦ len e.castSucc.castSucc) 0 rfl rfl hc0
  exact base1_of_peel3 hc0 hc1 hc2 <|
    p2.trans <| attachTadpoleCongrEq
      (p1.trans <| attachTadpoleCongrEq p0 (v₀ := Sum.inl 0) (w₀ := Sum.inl (Sum.inl 0))
        rfl rfl rfl)
      (v₀ := Sum.inl 0) (w₀ := Sum.inl (Sum.inl (Sum.inl 0))) rfl rfl rfl

/-- Shape 1b (`r = 2`, two loops at `0`, one bridge `0—1`, one loop at `1`) belongs to
`IsTricyclicBase1`. -/
theorem shape_1b {len : Fin 4 → ℕ}
    (hV : IsSimpleSubdivision (![0, 0, 0, 1] : Fin 4 → Fin 2) ![0, 0, 1, 1] len) :
    (chainGraph (![0, 0, 0, 1] : Fin 4 → Fin 2) ![0, 0, 1, 1] len).IsTricyclicBase1 := by
  have hc0 : 3 ≤ len 0 := hV.2.1 0 rfl
  have hc1 : 3 ≤ len 1 := hV.2.1 1 rfl
  have hL : 1 ≤ len 2 := hV.1 2
  have hc3 : 3 ≤ len 3 := hV.2.1 3 rfl
  have ho : ∀ e : Fin 2, (![0, 0, 0, 1] : Fin 4 → Fin 2) ⟨e.val, by omega⟩ ≠ Fin.last 1 ∧
      (![0, 0, 1, 1] : Fin 4 → Fin 2) ⟨e.val, by omega⟩ ≠ Fin.last 1 := fun e ↦ by
    fin_cases e <;> simp
  let p3 := peelLastLeafLoop (r := 1) (m := 2) (src := ![0, 0, 0, 1]) (dst := ![0, 0, 1, 1])
    (len := len) 0 rfl rfl hL rfl rfl hc3 ho
  let s1 : Fin 2 → Fin 1 := fun _ ↦ 0; let d1 : Fin 2 → Fin 1 := fun _ ↦ 0
  let l1 : Fin 2 → ℕ := fun e ↦ len ⟨e.val, by omega⟩
  let c1 := chainGraphCastIso
    (src₁ := fun e : Fin 2 ↦ ((![0, 0, 0, 1] : Fin 4 → Fin 2) ⟨e.val, by omega⟩).castPred (ho e).1)
    (dst₁ := fun e : Fin 2 ↦ ((![0, 0, 1, 1] : Fin 4 → Fin 2) ⟨e.val, by omega⟩).castPred (ho e).2)
    (len₁ := l1) (src₂ := s1) (dst₂ := d1) (len₂ := l1)
    (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> rfl) (fun _ ↦ rfl)
  let p1 := peelLastLoop (r := 1) (m := 1) (src := s1) (dst := d1) (len := l1) 0 rfl rfl hc1
  let p0 := peelLastLoop (r := 1) (m := 0) (src := fun _ : Fin 1 ↦ (0 : Fin 1)) (dst := fun _ ↦ 0)
    (len := fun e : Fin 1 ↦ l1 e.castSucc) 0 rfl rfl hc0
  exact base1_of_peel3 hc0 hc1 hc3 <|
    p3.trans <| attachTadpoleCongrEq
      ((c1.trans p1).trans <| attachTadpoleCongrEq p0 (v₀ := Sum.inl 0) (w₀ := Sum.inl (Sum.inl 0))
        rfl rfl rfl)
      (v₀ := Sum.inl 0) (w₀ := Sum.inl (Sum.inl (Sum.inl 0))) rfl rfl rfl

/-- Shape 1c (`r = 3`, one loop at `0`, leaf-loops at `1` and `2` attached to `0`) belongs to
`IsTricyclicBase1`. -/
theorem shape_1c {len : Fin 5 → ℕ}
    (hV : IsSimpleSubdivision (![0, 0, 1, 0, 2] : Fin 5 → Fin 3) ![0, 1, 1, 2, 2] len) :
    (chainGraph (![0, 0, 1, 0, 2] : Fin 5 → Fin 3) ![0, 1, 1, 2, 2] len).IsTricyclicBase1 := by
  have hc0 : 3 ≤ len 0 := hV.2.1 0 rfl
  have hL1 : 1 ≤ len 1 := hV.1 1
  have hc2 : 3 ≤ len 2 := hV.2.1 2 rfl
  have hL3 : 1 ≤ len 3 := hV.1 3
  have hc4 : 3 ≤ len 4 := hV.2.1 4 rfl
  have ho2 : ∀ e : Fin 3, (![0, 0, 1, 0, 2] : Fin 5 → Fin 3) ⟨e.val, by omega⟩ ≠ Fin.last 2 ∧
      (![0, 1, 1, 2, 2] : Fin 5 → Fin 3) ⟨e.val, by omega⟩ ≠ Fin.last 2 := fun e ↦ by
    fin_cases e <;> simp
  let p2 := peelLastLeafLoop (r := 2) (m := 3) (src := ![0, 0, 1, 0, 2]) (dst := ![0, 1, 1, 2, 2])
    (len := len) 0 rfl rfl hL3 rfl rfl hc4 ho2
  let s1 : Fin 3 → Fin 2 := ![0, 0, 1]; let d1 : Fin 3 → Fin 2 := ![0, 1, 1]
  let l1 : Fin 3 → ℕ := fun e ↦ len ⟨e.val, by omega⟩
  let c1 := chainGraphCastIso
    (src₁ := fun e : Fin 3 ↦ ((![0, 0, 1, 0, 2] : Fin 5 → Fin 3) ⟨e.val, by omega⟩).castPred
      (ho2 e).1)
    (dst₁ := fun e : Fin 3 ↦ ((![0, 1, 1, 2, 2] : Fin 5 → Fin 3) ⟨e.val, by omega⟩).castPred
      (ho2 e).2)
    (len₁ := l1) (src₂ := s1) (dst₂ := d1) (len₂ := l1)
    (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> rfl) (fun _ ↦ rfl)
  have ho1 : ∀ e : Fin 1, s1 ⟨e.val, by omega⟩ ≠ Fin.last 1 ∧ d1 ⟨e.val, by omega⟩ ≠ Fin.last 1 :=
    fun e ↦ by fin_cases e; simp [s1, d1]
  let p1 := peelLastLeafLoop (r := 1) (m := 1) (src := s1) (dst := d1) (len := l1)
    0 rfl rfl hL1 rfl rfl hc2 ho1
  let s0 : Fin 1 → Fin 1 := fun _ ↦ 0; let d0 : Fin 1 → Fin 1 := fun _ ↦ 0
  let l0 : Fin 1 → ℕ := fun e ↦ l1 ⟨e.val, by omega⟩
  let c0 := chainGraphCastIso
    (src₁ := fun e : Fin 1 ↦ (s1 ⟨e.val, by omega⟩).castPred (ho1 e).1)
    (dst₁ := fun e : Fin 1 ↦ (d1 ⟨e.val, by omega⟩).castPred (ho1 e).2)
    (len₁ := l0) (src₂ := s0) (dst₂ := d0) (len₂ := l0)
    (fun e ↦ by fin_cases e; rfl) (fun e ↦ by fin_cases e; rfl) (fun _ ↦ rfl)
  let p0 := peelLastLoop (r := 1) (m := 0) (src := s0) (dst := d0) (len := l0) 0 rfl rfl hc0
  exact base1_of_peel3 hc0 hc2 hc4 <|
    p2.trans <| attachTadpoleCongrEq
      ((c1.trans p1).trans <| attachTadpoleCongrEq (c0.trans p0) (v₀ := Sum.inl 0)
        (w₀ := Sum.inl (Sum.inl 0)) rfl rfl rfl)
      (v₀ := Sum.inl 0) (w₀ := Sum.inl (Sum.inl (Sum.inl 0))) rfl rfl rfl

/-- Shape 1d (`r = 4`, three leaf-loops at `1, 2, 3` attached to `0`) belongs to
`IsTricyclicBase1`. -/
theorem shape_1d {len : Fin 6 → ℕ}
    (hV : IsSimpleSubdivision (![0, 1, 0, 2, 0, 3] : Fin 6 → Fin 4) ![1, 1, 2, 2, 3, 3] len) :
    (chainGraph (![0, 1, 0, 2, 0, 3] : Fin 6 → Fin 4)
      ![1, 1, 2, 2, 3, 3] len).IsTricyclicBase1 := by
  have hL0 : 1 ≤ len 0 := hV.1 0
  have hc1 : 3 ≤ len 1 := hV.2.1 1 rfl
  have hL2 : 1 ≤ len 2 := hV.1 2
  have hc3 : 3 ≤ len 3 := hV.2.1 3 rfl
  have hL4 : 1 ≤ len 4 := hV.1 4
  have hc5 : 3 ≤ len 5 := hV.2.1 5 rfl
  have ho3 : ∀ e : Fin 4, (![0, 1, 0, 2, 0, 3] : Fin 6 → Fin 4) ⟨e.val, by omega⟩ ≠ Fin.last 3 ∧
      (![1, 1, 2, 2, 3, 3] : Fin 6 → Fin 4) ⟨e.val, by omega⟩ ≠ Fin.last 3 := fun e ↦ by
    fin_cases e <;> simp
  let p3 := peelLastLeafLoop (r := 3) (m := 4) (src := ![0, 1, 0, 2, 0, 3])
    (dst := ![1, 1, 2, 2, 3, 3]) (len := len) 0 rfl rfl hL4 rfl rfl hc5 ho3
  let s2 : Fin 4 → Fin 3 := ![0, 1, 0, 2]; let d2 : Fin 4 → Fin 3 := ![1, 1, 2, 2]
  let l2 : Fin 4 → ℕ := fun e ↦ len ⟨e.val, by omega⟩
  let c2 := chainGraphCastIso
    (src₁ := fun e : Fin 4 ↦ ((![0, 1, 0, 2, 0, 3] : Fin 6 → Fin 4) ⟨e.val, by omega⟩).castPred
      (ho3 e).1)
    (dst₁ := fun e : Fin 4 ↦ ((![1, 1, 2, 2, 3, 3] : Fin 6 → Fin 4) ⟨e.val, by omega⟩).castPred
      (ho3 e).2)
    (len₁ := l2) (src₂ := s2) (dst₂ := d2) (len₂ := l2)
    (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> rfl) (fun _ ↦ rfl)
  have ho2 : ∀ e : Fin 2, s2 ⟨e.val, by omega⟩ ≠ Fin.last 2 ∧ d2 ⟨e.val, by omega⟩ ≠ Fin.last 2 :=
    fun e ↦ by fin_cases e <;> simp [s2, d2]
  let p2 := peelLastLeafLoop (r := 2) (m := 2) (src := s2) (dst := d2) (len := l2)
    0 rfl rfl hL2 rfl rfl hc3 ho2
  let s1 : Fin 2 → Fin 2 := ![0, 1]; let d1 : Fin 2 → Fin 2 := ![1, 1]
  let l1 : Fin 2 → ℕ := fun e ↦ l2 ⟨e.val, by omega⟩
  let c1 := chainGraphCastIso
    (src₁ := fun e : Fin 2 ↦ (s2 ⟨e.val, by omega⟩).castPred (ho2 e).1)
    (dst₁ := fun e : Fin 2 ↦ (d2 ⟨e.val, by omega⟩).castPred (ho2 e).2)
    (len₁ := l1) (src₂ := s1) (dst₂ := d1) (len₂ := l1)
    (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> rfl) (fun _ ↦ rfl)
  let p1 := peelLastLeafLoop (r := 1) (m := 0) (src := s1) (dst := d1) (len := l1)
    0 rfl rfl hL0 rfl rfl hc1 (fun e ↦ e.elim0)
  exact base1_of_peel3 hc1 hc3 hc5 <|
    p3.trans <| attachTadpoleCongrEq
      ((c2.trans p2).trans <| attachTadpoleCongrEq (c1.trans p1) (v₀ := Sum.inl 0)
        (w₀ := Sum.inl (Sum.inl 0)) rfl rfl rfl)
      (v₀ := Sum.inl 0) (w₀ := Sum.inl (Sum.inl (Sum.inl 0))) rfl rfl rfl

/-- Shape 2a (`r = 2`, digon `0—1` with loops at `0` and `1`) belongs to `IsTricyclicBase2`. -/
theorem shape_2a {len : Fin 4 → ℕ}
    (hV : IsSimpleSubdivision (![0, 0, 0, 1] : Fin 4 → Fin 2) ![1, 1, 0, 1] len) :
    (chainGraph (![0, 0, 0, 1] : Fin 4 → Fin 2) ![1, 1, 0, 1] len).IsTricyclicBase2 := by
  have hc2 : 3 ≤ len 2 := hV.2.1 2 rfl
  have hc3 : 3 ≤ len 3 := hV.2.1 3 rfl
  have hpar : ¬(len 0 = 1 ∧ len 1 = 1) := fun ⟨h0, h1⟩ ↦ hV.2.2 0 1 (by decide) h0 h1 rfl
  let p3 := peelLastLoop (r := 2) (m := 3) (src := ![0, 0, 0, 1]) (dst := ![1, 1, 0, 1])
    (len := len) 1 rfl rfl hc3
  let p2 := peelLastLoop (r := 2) (m := 2)
    (src := fun e : Fin 3 ↦ (![0, 0, 0, 1] : Fin 4 → Fin 2) e.castSucc)
    (dst := fun e : Fin 3 ↦ (![1, 1, 0, 1] : Fin 4 → Fin 2) e.castSucc)
    (len := fun e : Fin 3 ↦ len e.castSucc) 0 rfl rfl hc2
  exact base2_of_digon_peel hc2 hc3 (hV.1 0) (hV.1 1) hpar
    (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> rfl) rfl rfl <|
    p3.trans (attachTadpoleCongrEq p2 (v₀ := Sum.inl 1) (w₀ := Sum.inl (Sum.inl 1)) rfl rfl rfl)

/-- Shape 2b (`r = 3`, digon `0—1` with loop at `0` and leaf-loop at `2` attached to `1`) belongs to
`IsTricyclicBase2`. -/
theorem shape_2b {len : Fin 5 → ℕ}
    (hV : IsSimpleSubdivision (![0, 0, 0, 1, 2] : Fin 5 → Fin 3) ![1, 1, 0, 2, 2] len) :
    (chainGraph (![0, 0, 0, 1, 2] : Fin 5 → Fin 3) ![1, 1, 0, 2, 2] len).IsTricyclicBase2 := by
  have hc2 : 3 ≤ len 2 := hV.2.1 2 rfl
  have hL3 : 1 ≤ len 3 := hV.1 3
  have hc4 : 3 ≤ len 4 := hV.2.1 4 rfl
  have hpar : ¬(len 0 = 1 ∧ len 1 = 1) := fun ⟨h0, h1⟩ ↦ hV.2.2 0 1 (by decide) h0 h1 rfl
  have ho2 : ∀ e : Fin 3, (![0, 0, 0, 1, 2] : Fin 5 → Fin 3) ⟨e.val, by omega⟩ ≠ Fin.last 2 ∧
      (![1, 1, 0, 2, 2] : Fin 5 → Fin 3) ⟨e.val, by omega⟩ ≠ Fin.last 2 := fun e ↦ by
    fin_cases e <;> simp
  let p2 := peelLastLeafLoop (r := 2) (m := 3) (src := ![0, 0, 0, 1, 2]) (dst := ![1, 1, 0, 2, 2])
    (len := len) 1 rfl rfl hL3 rfl rfl hc4 ho2
  let s1 : Fin 3 → Fin 2 := ![0, 0, 0]; let d1 : Fin 3 → Fin 2 := ![1, 1, 0]
  let l1 : Fin 3 → ℕ := fun e ↦ len ⟨e.val, by omega⟩
  let c1 := chainGraphCastIso
    (src₁ := fun e : Fin 3 ↦ ((![0, 0, 0, 1, 2] : Fin 5 → Fin 3) ⟨e.val, by omega⟩).castPred
      (ho2 e).1)
    (dst₁ := fun e : Fin 3 ↦ ((![1, 1, 0, 2, 2] : Fin 5 → Fin 3) ⟨e.val, by omega⟩).castPred
      (ho2 e).2)
    (len₁ := l1) (src₂ := s1) (dst₂ := d1) (len₂ := l1)
    (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> rfl) (fun _ ↦ rfl)
  let p1 := peelLastLoop (r := 2) (m := 2) (src := s1) (dst := d1) (len := l1) 0 rfl rfl hc2
  exact base2_of_digon_peel hc2 hc4 (hV.1 0) (hV.1 1) hpar
    (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> rfl) rfl rfl <|
    p2.trans (attachTadpoleCongrEq (c1.trans p1) (v₀ := Sum.inl 1) (w₀ := Sum.inl (Sum.inl 1))
      rfl rfl rfl)

/-- Shape 2c (`r = 4`, digon `0—1` with leaf-loop at `2` attached to `0` and leaf-loop at `3`
attached to `1`) belongs to `IsTricyclicBase2`. -/
theorem shape_2c {len : Fin 6 → ℕ}
    (hV : IsSimpleSubdivision (![0, 0, 0, 2, 1, 3] : Fin 6 → Fin 4) ![1, 1, 2, 2, 3, 3] len) :
    (chainGraph (![0, 0, 0, 2, 1, 3] : Fin 6 → Fin 4)
      ![1, 1, 2, 2, 3, 3] len).IsTricyclicBase2 := by
  have hL2 : 1 ≤ len 2 := hV.1 2
  have hc3 : 3 ≤ len 3 := hV.2.1 3 rfl
  have hL4 : 1 ≤ len 4 := hV.1 4
  have hc5 : 3 ≤ len 5 := hV.2.1 5 rfl
  have hpar : ¬(len 0 = 1 ∧ len 1 = 1) := fun ⟨h0, h1⟩ ↦ hV.2.2 0 1 (by decide) h0 h1 rfl
  have ho3 : ∀ e : Fin 4, (![0, 0, 0, 2, 1, 3] : Fin 6 → Fin 4) ⟨e.val, by omega⟩ ≠ Fin.last 3 ∧
      (![1, 1, 2, 2, 3, 3] : Fin 6 → Fin 4) ⟨e.val, by omega⟩ ≠ Fin.last 3 := fun e ↦ by
    fin_cases e <;> simp
  let p3 := peelLastLeafLoop (r := 3) (m := 4) (src := ![0, 0, 0, 2, 1, 3])
    (dst := ![1, 1, 2, 2, 3, 3]) (len := len) 1 rfl rfl hL4 rfl rfl hc5 ho3
  let s2 : Fin 4 → Fin 3 := ![0, 0, 0, 2]; let d2 : Fin 4 → Fin 3 := ![1, 1, 2, 2]
  let l2 : Fin 4 → ℕ := fun e ↦ len ⟨e.val, by omega⟩
  let c2 := chainGraphCastIso
    (src₁ := fun e : Fin 4 ↦ ((![0, 0, 0, 2, 1, 3] : Fin 6 → Fin 4) ⟨e.val, by omega⟩).castPred
      (ho3 e).1)
    (dst₁ := fun e : Fin 4 ↦ ((![1, 1, 2, 2, 3, 3] : Fin 6 → Fin 4) ⟨e.val, by omega⟩).castPred
      (ho3 e).2)
    (len₁ := l2) (src₂ := s2) (dst₂ := d2) (len₂ := l2)
    (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> rfl) (fun _ ↦ rfl)
  let p2 := peelLastLeafLoop (r := 2) (m := 2) (src := s2) (dst := d2) (len := l2)
    0 rfl rfl hL2 rfl rfl hc3 (fun e ↦ by fin_cases e <;> simp [s2, d2])
  exact base2_of_digon_peel hc3 hc5 (hV.1 0) (hV.1 1) hpar
    (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> rfl) rfl rfl <|
    p3.trans (attachTadpoleCongrEq (c2.trans p2) (v₀ := Sum.inl 1) (w₀ := Sum.inl (Sum.inl 1))
      rfl rfl rfl)

/-- Shape 3a (`r = 2`, theta `0—1` with loop at `1`) belongs to `IsTricyclicBase3`. -/
theorem shape_3a {len : Fin 4 → ℕ}
    (hV : IsSimpleSubdivision (![0, 0, 0, 1] : Fin 4 → Fin 2) ![1, 1, 1, 1] len) :
    (chainGraph (![0, 0, 0, 1] : Fin 4 → Fin 2) ![1, 1, 1, 1] len).IsTricyclicBase3 := by
  have hc3 : 3 ≤ len 3 := hV.2.1 3 rfl
  let p3 := peelLastLoop (r := 2) (m := 3) (src := ![0, 0, 0, 1]) (dst := ![1, 1, 1, 1])
    (len := len) 1 rfl rfl hc3
  exact base3_of_theta_peel hc3 (hV.1 0) (hV.1 1) (hV.1 2)
    (fun ⟨h0, h1⟩ ↦ hV.2.2 0 1 (by decide) h0 h1 rfl)
    (fun ⟨h0, h2⟩ ↦ hV.2.2 0 2 (by decide) h0 h2 rfl)
    (fun ⟨h1, h2⟩ ↦ hV.2.2 1 2 (by decide) h1 h2 rfl)
    (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> rfl) rfl rfl rfl p3

/-- Shape 3b (`r = 3`, theta `0—1` with leaf-loop at `2` attached to `1`) belongs to
`IsTricyclicBase3`. -/
theorem shape_3b {len : Fin 5 → ℕ}
    (hV : IsSimpleSubdivision (![0, 0, 0, 1, 2] : Fin 5 → Fin 3) ![1, 1, 1, 2, 2] len) :
    (chainGraph (![0, 0, 0, 1, 2] : Fin 5 → Fin 3) ![1, 1, 1, 2, 2] len).IsTricyclicBase3 := by
  have hL3 : 1 ≤ len 3 := hV.1 3
  have hc4 : 3 ≤ len 4 := hV.2.1 4 rfl
  let p2 := peelLastLeafLoop (r := 2) (m := 3) (src := ![0, 0, 0, 1, 2]) (dst := ![1, 1, 1, 2, 2])
    (len := len) 1 rfl rfl hL3 rfl rfl hc4 (fun e ↦ by fin_cases e <;> simp)
  exact base3_of_theta_peel hc4 (hV.1 0) (hV.1 1) (hV.1 2)
    (fun ⟨h0, h1⟩ ↦ hV.2.2 0 1 (by decide) h0 h1 rfl)
    (fun ⟨h0, h2⟩ ↦ hV.2.2 0 2 (by decide) h0 h2 rfl)
    (fun ⟨h1, h2⟩ ↦ hV.2.2 1 2 (by decide) h1 h2 rfl)
    (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> rfl) rfl rfl rfl p2

/-- Shape 4a (`r = 3`, core `(0—1, 0—1, 0—2, 1—2)` with loop at `2`) belongs to
`IsTricyclicBase4`. -/
theorem shape_4a {len : Fin 5 → ℕ}
    (hV : IsSimpleSubdivision (![0, 0, 0, 1, 2] : Fin 5 → Fin 3) ![1, 1, 2, 2, 2] len) :
    (chainGraph (![0, 0, 0, 1, 2] : Fin 5 → Fin 3) ![1, 1, 2, 2, 2] len).IsTricyclicBase4 := by
  have hc4 : 3 ≤ len 4 := hV.2.1 4 rfl
  let p4 := peelLastLoop (r := 3) (m := 4) (src := ![0, 0, 0, 1, 2]) (dst := ![1, 1, 2, 2, 2])
    (len := len) 2 rfl rfl hc4
  exact base4_of_core_peel hc4 (hV.1 0) (hV.1 1) (hV.1 2) (hV.1 3)
    (fun ⟨h0, h1⟩ ↦ hV.2.2 0 1 (by decide) h0 h1 rfl)
    (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> rfl) rfl rfl rfl rfl p4

/-- Shape 4b (`r = 4`, core `(0—1, 0—1, 0—2, 1—2)` with leaf-loop at `3` attached to `2`) belongs
to `IsTricyclicBase4`. -/
theorem shape_4b {len : Fin 6 → ℕ}
    (hV : IsSimpleSubdivision (![0, 0, 0, 1, 2, 3] : Fin 6 → Fin 4) ![1, 1, 2, 2, 3, 3] len) :
    (chainGraph (![0, 0, 0, 1, 2, 3] : Fin 6 → Fin 4)
      ![1, 1, 2, 2, 3, 3] len).IsTricyclicBase4 := by
  have hL4 : 1 ≤ len 4 := hV.1 4
  have hc5 : 3 ≤ len 5 := hV.2.1 5 rfl
  let p3 := peelLastLeafLoop (r := 3) (m := 4) (src := ![0, 0, 0, 1, 2, 3])
    (dst := ![1, 1, 2, 2, 3, 3]) (len := len) 2 rfl rfl hL4 rfl rfl hc5
    (fun e ↦ by fin_cases e <;> simp)
  exact base4_of_core_peel hc5 (hV.1 0) (hV.1 1) (hV.1 2) (hV.1 3)
    (fun ⟨h0, h1⟩ ↦ hV.2.2 0 1 (by decide) h0 h1 rfl)
    (fun e ↦ by fin_cases e <;> rfl) (fun e ↦ by fin_cases e <;> rfl) rfl rfl rfl rfl p3

/-- Shape 5 (`r = 3`, `0—1` and two pairs `0—2`, `1—2`) belongs to `IsTricyclicBase5`. -/
theorem shape_5 {len : Fin 5 → ℕ}
    (hV : IsSimpleSubdivision (![0, 0, 0, 1, 1] : Fin 5 → Fin 3) ![1, 2, 2, 2, 2] len) :
    (chainGraph (![0, 0, 0, 1, 1] : Fin 5 → Fin 3) ![1, 2, 2, 2, 2] len).IsTricyclicBase5 := by
  obtain ⟨m', p', hpm, eA, heA⟩ := sort2_pair (len 1) (len 2)
  obtain ⟨k', q', hqk, eB, heB⟩ := sort2_pair (len 3) (len 4)
  obtain ⟨hp1, hm2⟩ := sort2_bounds (hV.1 1) (hV.1 2)
    (fun ⟨h1, h2⟩ ↦ hV.2.2 1 2 (by decide) h1 h2 rfl) hpm eA heA
  obtain ⟨hq1, hk2⟩ := sort2_bounds (hV.1 3) (hV.1 4)
    (fun ⟨h3, h4⟩ ↦ hV.2.2 3 4 (by decide) h3 h4 rfl) hqk eB heB
  let pA : Equiv.Perm (Fin 5) := if eA 0 = 0 then Equiv.refl _ else Equiv.swap 1 2
  let pB : Equiv.Perm (Fin 5) := if eB 0 = 0 then Equiv.refl _ else Equiv.swap 3 4
  let eE : Equiv.Perm (Fin 5) := pA.trans pB
  have hlen : ∀ e : Fin 5,
      (![len 0 + 1 - 1, m' + 1 - 1, p' + 1 - 1, k' + 1 - 1, q' + 1 - 1] : Fin 5 → ℕ)
        (eE e) = len e := by
    intro e
    rcases perm_fin2_cases heA with ⟨hA, ha0, ha1⟩ | ⟨hA, ha0, ha1⟩ <;>
      rcases perm_fin2_cases heB with ⟨hB, hb0, hb1⟩ | ⟨hB, hb0, hb1⟩ <;>
      · dsimp only [eE, pA, pB]; simp only [hA, hB, ↓reduceIte]
        fin_cases e <;> simp [Equiv.swap_apply_def, ha0, ha1, hb0, hb1]
  refine ⟨len 0 + 1, m' + 1, p' + 1, k' + 1, q' + 1, by have := hV.1 0; omega, by omega,
    by omega, by omega, by omega, by omega, by omega, ⟨?_⟩⟩
  exact chainGraphReindexIso (Equiv.refl _) eE (fun _ ↦ false) hlen
    (fun e ↦ by
      dsimp only [eE, pA, pB]; by_cases hA : eA 0 = 0 <;> by_cases hB : eB 0 = 0 <;>
        simp only [hA, hB, ↓reduceIte, Bool.false_eq_true, Equiv.refl_apply] <;>
        fin_cases e <;> decide)
    (fun e ↦ by
      dsimp only [eE, pA, pB]; by_cases hA : eA 0 = 0 <;> by_cases hB : eB 0 = 0 <;>
        simp only [hA, hB, ↓reduceIte, Bool.false_eq_true, Equiv.refl_apply] <;>
        fin_cases e <;> decide)

/-- Shape 6 (`r = 2`, four parallel chains `0—1`) belongs to `IsTricyclicBase6`. -/
theorem shape_6 {len : Fin 4 → ℕ}
    (hV : IsSimpleSubdivision (fun _ : Fin 4 ↦ (0 : Fin 2)) (fun _ ↦ 1) len) :
    (chainGraph (fun _ : Fin 4 ↦ (0 : Fin 2)) (fun _ ↦ 1) len).IsTricyclicBase6 := by
  obtain ⟨w, x, y, z, hzy, hyx, hxw, eS, heS⟩ := sort4_quad (len 0) (len 1) (len 2) (len 3)
  have hz1 : 1 ≤ z := by
    have h := heS (eS.symm 3); rw [eS.apply_symm_apply] at h
    generalize hk : eS.symm 3 = k at h
    fin_cases k <;> simp at h <;>
      [have := hV.1 0; have := hV.1 1; have := hV.1 2; have := hV.1 3] <;> omega
  have hy2 : 2 ≤ y := by
    by_contra hlt
    have h2 := heS (eS.symm 2); rw [eS.apply_symm_apply] at h2
    have h3 := heS (eS.symm 3); rw [eS.apply_symm_apply] at h3
    have hne : eS.symm 2 ≠ eS.symm 3 := fun h ↦ by have := eS.symm.injective h; simp at this
    have hlen2 : len (eS.symm 2) = 1 := by
      generalize ha : eS.symm 2 = a at h2 ⊢; fin_cases a <;> simp at h2 ⊢ <;> omega
    have hlen3 : len (eS.symm 3) = 1 := by
      generalize hb : eS.symm 3 = b at h3 ⊢; fin_cases b <;> simp at h3 ⊢ <;> omega
    exact hV.2.2 (eS.symm 2) (eS.symm 3) hne hlen2 hlen3 rfl
  refine ⟨w + 1, x + 1, y + 1, z + 1, by omega, by omega, by omega, by omega, by omega, ⟨?_⟩⟩
  exact chainGraphReindexIso (Equiv.refl _) eS (fun _ ↦ false)
    (fun e ↦ by
      have h := heS e
      have h' : (![w + 1 - 1, x + 1 - 1, y + 1 - 1, z + 1 - 1] : Fin 4 → ℕ) (eS e) =
          (![w, x, y, z] : Fin 4 → ℕ) (eS e) := by generalize hk : eS e = k; fin_cases k <;> simp
      rw [h', h]; fin_cases e <;> rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Shape 7 (`r = 4`, two digons `0—1` and `2—3` joined by `0—2` and `1—3`) belongs to
`IsTricyclicBase7`. -/
theorem shape_7 {len : Fin 6 → ℕ}
    (hV : IsSimpleSubdivision (![0, 0, 2, 2, 0, 1] : Fin 6 → Fin 4) ![1, 1, 3, 3, 2, 3] len) :
    (chainGraph (![0, 0, 2, 2, 0, 1] : Fin 6 → Fin 4)
      ![1, 1, 3, 3, 2, 3] len).IsTricyclicBase7 := by
  obtain ⟨n', k', hkn, eA, heA⟩ := sort2_pair (len 0) (len 1)
  obtain ⟨m', l', hlm, eB, heB⟩ := sort2_pair (len 2) (len 3)
  obtain ⟨hk1, hn2⟩ := sort2_bounds (hV.1 0) (hV.1 1)
    (fun ⟨h0, h1⟩ ↦ hV.2.2 0 1 (by decide) h0 h1 rfl) hkn eA heA
  obtain ⟨hl1, hm2⟩ := sort2_bounds (hV.1 2) (hV.1 3)
    (fun ⟨h2, h3⟩ ↦ hV.2.2 2 3 (by decide) h2 h3 rfl) hlm eB heB
  let pA : Equiv.Perm (Fin 6) := if eA 0 = 0 then Equiv.refl _ else Equiv.swap 0 1
  let pB : Equiv.Perm (Fin 6) := if eB 0 = 0 then Equiv.refl _ else Equiv.swap 2 3
  let eE : Equiv.Perm (Fin 6) := pA.trans pB
  have hlen : ∀ e : Fin 6,
      (![n' + 1 - 1, k' + 1 - 1, m' + 1 - 1, l' + 1 - 1, len 4 + 1 - 1, len 5 + 1 - 1] :
        Fin 6 → ℕ) (eE e) = len e := by
    intro e
    rcases perm_fin2_cases heA with ⟨hA, ha0, ha1⟩ | ⟨hA, ha0, ha1⟩ <;>
      rcases perm_fin2_cases heB with ⟨hB, hb0, hb1⟩ | ⟨hB, hb0, hb1⟩ <;>
      · dsimp only [eE, pA, pB]; simp only [hA, hB, ↓reduceIte]
        fin_cases e <;> simp [Equiv.swap_apply_def, ha0, ha1, hb0, hb1]
  refine ⟨n' + 1, k' + 1, m' + 1, l' + 1, len 4 + 1, len 5 + 1, by omega, by omega, by omega,
    by omega, by omega, by omega, by have := hV.1 4; omega, by have := hV.1 5; omega, ⟨?_⟩⟩
  exact chainGraphReindexIso (Equiv.refl _) eE (fun _ ↦ false) hlen
    (fun e ↦ by
      dsimp only [eE, pA, pB]; by_cases hA : eA 0 = 0 <;> by_cases hB : eB 0 = 0 <;>
        simp only [hA, hB, ↓reduceIte, Bool.false_eq_true, Equiv.refl_apply] <;>
        fin_cases e <;> decide)
    (fun e ↦ by
      dsimp only [eE, pA, pB]; by_cases hA : eA 0 = 0 <;> by_cases hB : eB 0 = 0 <;>
        simp only [hA, hB, ↓reduceIte, Bool.false_eq_true, Equiv.refl_apply] <;>
        fin_cases e <;> decide)

/-- Shape 8 (`r = 4`, subdivided `K₄`) belongs to `IsTricyclicBase8`. -/
theorem shape_8 {len : Fin 6 → ℕ}
    (hV : IsSimpleSubdivision (![0, 0, 0, 3, 3, 1] : Fin 6 → Fin 4) ![1, 2, 3, 2, 1, 2] len) :
    (chainGraph (![0, 0, 0, 3, 3, 1] : Fin 6 → Fin 4)
      ![1, 2, 3, 2, 1, 2] len).IsTricyclicBase8 := by
  refine ⟨len 0 + 1, len 1 + 1, len 2 + 1, len 3 + 1, len 4 + 1, len 5 + 1,
    by have := hV.1 0; omega, by have := hV.1 1; omega, by have := hV.1 2; omega,
    by have := hV.1 3; omega, by have := hV.1 4; omega, by have := hV.1 5; omega, ⟨?_⟩⟩
  exact chainGraphCastIso (fun _ ↦ rfl) (fun _ ↦ rfl) (fun e ↦ by fin_cases e <;> simp)

end TricyclicBaseShapes

end SimpleGraph
