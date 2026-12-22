module

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import Mathlib.Algebra.FreeMonoid.Basic

import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import PaperLib.Combinatorics.Words.Morphic

/-!
# Word Substitutions, Uniform Morphisms, Fixed Points, and Preimage Decompositions

Domain-agnostic combinatorics of word substitutions `List α → List β`, `k`-uniform substitutions,
morphic fixed points of prefix-preserving `k`-uniform endomorphisms (`2 ≤ k`), factor preimage
decompositions, and equivariant morphisms over arbitrary alphabets `α β : Type*`:

1. Word substitutions `List.subst`, order preservation, endomorphism iteration laws,
   `List.substFreeMonoidHom : FreeMonoid α →* FreeMonoid β`, and letter counts `List.count_subst`.
2. `k`-uniform substitutions `List.IsUniformSubst`, length scaling, `List.isUniformSubst_iter`,
   block indexing `List.getElem_subst_of_isUniformSubst`, and block slices (`List.take_subst_mul`,
   `List.drop_subst_mul`, `List.infSlice_subst`, `List.substInf`).
3. Morphism fixed points `List.morphFixedPoint` (no `[Inhabited α]`), prefix monotonicity,
   self-similarity, factor closure, bridge to `TauCeti.UniformMorphism`
   (`List.morphFixedPoint_wordBlock`), general slice preimage
   (`List.infSlice_morphFixedPoint_infix_subst`), and boundary-block decomposition for length
   `≥ k - 1` (`List.exists_boundary_decomp_of_infix_subst`).
4. Equivariant morphisms (`List.IsEquivariantSubst`, `List.subst_map_of_isEquivariantSubst`,
   `List.morphFixedPoint_comp`) and concrete witnesses (`List.thueMorseSubst` bridged to
   `TauCeti.thueMorseMorphism` and `TauCeti.thueMorse`, `List.ternaryCyclicSubst` on `Fin 3`, and
   non-uniformity counterexamples).

## Main declarations

* `List.subst`, `List.substFreeMonoidHom`, `List.count_subst`.
* `List.IsUniformSubst`, `List.length_subst_of_isUniformSubst`,
  `List.length_subst_iter_of_isUniformSubst`, `List.isUniformSubst_iter`,
  `List.getElem_subst_of_isUniformSubst`, `List.take_subst_mul`, `List.drop_subst_mul`,
  `List.infSlice_subst`, `List.substInf`.
* `List.morphFixedPoint`, `List.subst_iter_prefix_succ`, `List.subst_iter_prefix_of_le`,
  `List.morphFixedPoint_eq_getElem`, `List.infPrefix_morphFixedPoint_pow`,
  `List.subst_infPrefix_morphFixedPoint`, `List.subst_infSlice_morphFixedPoint`,
  `List.isFactorOfInf_morphFixedPoint_iff`, `List.isFactorOfInf_subst_morphFixedPoint`.
* `List.isUniformSubst_wordBlock`, `List.subst_wordBlock`, `List.subst_wordBlock_eq_expandWord`,
  `List.subst_wordBlock_iter_singleton`, `List.exists_wordBlock_cons_of_isProlongable`,
  `List.morphFixedPoint_wordBlock`.
* `List.infSlice_morphFixedPoint_infix_subst`, `List.exists_boundary_decomp_of_infix_subst`,
  `List.exists_boundary_decomp_of_infSlice_morphFixedPoint`.
* `List.IsEquivariantSubst`, `List.subst_map_of_isEquivariantSubst`, `List.morphFixedPoint_comp`.
* `List.thueMorseSubst`, `List.thueMorseSubst_eq_wordBlock`, `List.morphFixedPoint_thueMorseSubst`,
  `List.ternaryCyclicSubst`.

## References

* James D. Currie, Narad Rampersad, *A small morphism giving Abelian repetition threshold less
  than 2*, arXiv:2312.16665 (2023) (source licensed under CC BY 4.0).
-/
public section
namespace List
section WordSubstitutions
variable {α β γ : Type*}

/-- Application of a letter substitution `f : α → List β` to `w : List α`, concatenating `f a`
along `w`. -/
@[expose] def subst (f : α → List β) (w : List α) : List β := w.flatMap f

lemma subst_def (f : α → List β) (w : List α) : subst f w = w.flatMap f := rfl

@[simp, grind =] lemma subst_nil (f : α → List β) : subst f [] = [] := rfl

@[grind =] lemma subst_singleton (f : α → List β) (a : α) : subst f [a] = f a :=
  List.flatMap_singleton f a

@[simp, grind =] lemma subst_cons (f : α → List β) (a : α) (w : List α) :
    subst f (a :: w) = f a ++ subst f w := rfl

@[simp, grind =] lemma subst_append (f : α → List β) (u v : List α) :
    subst f (u ++ v) = subst f u ++ subst f v := List.flatMap_append

/-- Substituting after a letterwise map composes the substitution with the map. -/
lemma subst_map (f : β → List γ) (g : α → β) (w : List α) :
    subst f (w.map g) = subst (f ∘ g) w := by simp only [subst_def, List.flatMap_map]; rfl

/-- Letterwise mapping after a substitution maps each image block. -/
lemma map_subst (g : β → γ) (f : α → List β) (w : List α) :
    (subst f w).map g = subst (fun a ↦ (f a).map g) w := List.map_flatMap

/-- Composition of two word substitutions. -/
lemma subst_subst (g : β → List γ) (f : α → List β) (w : List α) :
    subst g (subst f w) = subst (fun a ↦ subst g (f a)) w := List.flatMap_assoc

/-- Word substitutions preserve the prefix relation. -/
lemma subst_prefix_of_prefix {f : α → List β} {u v : List α} (h : u <+: v) :
    subst f u <+: subst f v := h.flatMap f

/-- Word substitutions preserve the suffix relation. -/
lemma subst_suffix_of_suffix {f : α → List β} {u v : List α} (h : u <:+ v) :
    subst f u <:+ subst f v := h.flatMap f

/-- Word substitutions preserve the infix relation. -/
lemma subst_infix_of_infix {f : α → List β} {u v : List α} (h : u <:+: v) :
    subst f u <:+: subst f v := h.flatMap f

/-- The length of `subst f w` equals the sum of block lengths `(f a).length` over `a` in `w`. -/
lemma length_subst (f : α → List β) (w : List α) :
    (subst f w).length = (w.map (fun a ↦ (f a).length)).sum := by
  induction w with | nil => simp | cons _ _ ih => simp [ih]

/-- Letter count formula under substitution: `(subst f w).count b` equals the sum of
`(f a).count b` over the letters `a` of `w`. -/
lemma count_subst [DecidableEq β] (f : α → List β) (w : List α) (b : β) :
    (subst f w).count b = (w.map (fun a ↦ (f a).count b)).sum := by
  induction w with | nil => simp | cons _ _ ih => simp [ih]

@[simp, grind =] lemma subst_iter_zero (f : α → List α) (w : List α) : (subst f)^[0] w = w := rfl

lemma subst_iter_succ (f : α → List α) (n : ℕ) (w : List α) :
    (subst f)^[n + 1] w = subst f ((subst f)^[n] w) := Function.iterate_succ_apply' (subst f) n w

lemma subst_iter_succ_left (f : α → List α) (n : ℕ) (w : List α) :
    (subst f)^[n + 1] w = (subst f)^[n] (subst f w) := Function.iterate_succ_apply (subst f) n w

/-- Additive composition law for iterated word substitutions. -/
lemma subst_iter_add (f : α → List α) (m n : ℕ) (w : List α) :
    (subst f)^[m + n] w = (subst f)^[m] ((subst f)^[n] w) :=
  Function.iterate_add_apply (subst f) m n w

@[simp, grind =] lemma subst_iter_nil (f : α → List α) (n : ℕ) : (subst f)^[n] [] = [] := by
  induction n with | zero => rfl | succ _ ih => rw [subst_iter_succ, ih, subst_nil]

@[simp, grind =] lemma subst_iter_append (f : α → List α) (n : ℕ) (u v : List α) :
    (subst f)^[n] (u ++ v) = (subst f)^[n] u ++ (subst f)^[n] v := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [subst_iter_succ, ih, subst_append, ← subst_iter_succ, ← subst_iter_succ]

lemma subst_iter_cons (f : α → List α) (n : ℕ) (a : α) (w : List α) :
    (subst f)^[n] (a :: w) = (subst f)^[n] [a] ++ (subst f)^[n] w := by
  rw [← singleton_append, subst_iter_append]

lemma subst_iter_eq_subst (f : α → List α) (n : ℕ) (w : List α) :
    (subst f)^[n] w = subst (fun a ↦ (subst f)^[n] [a]) w := by
  induction w with | nil => simp | cons _ _ ih => rw [subst_iter_cons, subst_cons, ih]

/-- Iterated word substitutions preserve the prefix relation. -/
lemma subst_iter_prefix_of_prefix (f : α → List α) (n : ℕ) {u v : List α} (h : u <+: v) :
    (subst f)^[n] u <+: (subst f)^[n] v := by
  rcases h with ⟨t, rfl⟩; rw [subst_iter_append]; exact prefix_append _ _

/-- Iterated word substitutions preserve the suffix relation. -/
lemma subst_iter_suffix_of_suffix (f : α → List α) (n : ℕ) {u v : List α} (h : u <:+ v) :
    (subst f)^[n] u <:+ (subst f)^[n] v := by
  rcases h with ⟨t, rfl⟩; rw [subst_iter_append]; exact suffix_append _ _

/-- Iterated word substitutions preserve the infix relation. -/
lemma subst_iter_infix_of_infix (f : α → List α) (n : ℕ) {u v : List α} (h : u <:+: v) :
    (subst f)^[n] u <:+: (subst f)^[n] v := by
  rcases h with ⟨s, t, rfl⟩; rw [subst_iter_append, subst_iter_append]; exact ⟨_, _, rfl⟩

/-- The monoid homomorphism `FreeMonoid α →* FreeMonoid β` induced by `f : α → List β`. -/
@[expose] def substFreeMonoidHom (f : α → List β) : FreeMonoid α →* FreeMonoid β :=
  FreeMonoid.lift (fun a ↦ FreeMonoid.ofList (f a))

lemma substFreeMonoidHom_def (f : α → List β) :
    substFreeMonoidHom f = FreeMonoid.lift (fun a ↦ FreeMonoid.ofList (f a)) := rfl

@[simp, grind =] lemma substFreeMonoidHom_of (f : α → List β) (a : α) :
    substFreeMonoidHom f (FreeMonoid.of a) = FreeMonoid.ofList (f a) :=
  FreeMonoid.lift_eval_of _ a

@[simp, grind =] lemma toList_substFreeMonoidHom (f : α → List β) (x : FreeMonoid α) :
    (substFreeMonoidHom f x).toList = subst f x.toList := by
  induction x using FreeMonoid.mulRecOn with
  | one => rfl
  | of_mul a xs ih =>
    rw [map_mul, FreeMonoid.toList_mul, substFreeMonoidHom_of, FreeMonoid.toList_ofList,
      FreeMonoid.toList_of_mul, subst_cons, ih]

@[simp, grind =] lemma substFreeMonoidHom_ofList (f : α → List β) (w : List α) :
    substFreeMonoidHom f (FreeMonoid.ofList w) = FreeMonoid.ofList (subst f w) := by ext1; simp

/-- Underlying list of `substFreeMonoidHom f (FreeMonoid.ofList w)` equals `subst f w`. -/
lemma toList_substFreeMonoidHom_ofList (f : α → List β) (w : List α) :
    (substFreeMonoidHom f (FreeMonoid.ofList w)).toList = subst f w := by simp

end WordSubstitutions

section UniformSubstitutions

variable {α β γ : Type*}

/-- A substitution `f : α → List β` is `k`-uniform if `(f a).length = k` for every `a : α`. -/
@[expose] def IsUniformSubst (k : ℕ) (f : α → List β) : Prop := ∀ a : α, (f a).length = k

lemma isUniformSubst_def (k : ℕ) (f : α → List β) :
    IsUniformSubst k f = ∀ a : α, (f a).length = k := rfl

@[grind =] lemma isUniformSubst_iff {k : ℕ} {f : α → List β} :
    IsUniformSubst k f ↔ ∀ a : α, (f a).length = k := Iff.rfl

lemma IsUniformSubst.length_eq {k : ℕ} {f : α → List β} (hf : IsUniformSubst k f) (a : α) :
    (f a).length = k := hf a

/-- A `k`-uniform substitution multiplies word length by `k`. -/
lemma length_subst_of_isUniformSubst {k : ℕ} {f : α → List β}
    (hf : IsUniformSubst k f) (w : List α) : (subst f w).length = k * w.length := by
  induction w with
  | nil => simp
  | cons a w ih => rw [subst_cons, length_append, hf a, ih, length_cons, Nat.mul_succ, Nat.add_comm]

/-- Composition of uniform substitutions is uniform with product block length. -/
lemma isUniformSubst_comp {k₁ k₂ : ℕ} {f : α → List β} {g : β → List γ}
    (hf : IsUniformSubst k₁ f) (hg : IsUniformSubst k₂ g) :
    IsUniformSubst (k₂ * k₁) (fun a ↦ subst g (f a)) := fun a ↦ by
  rw [length_subst_of_isUniformSubst hg, hf a]

/-- The `n`-th iterate of a `k`-uniform endomorphism is `k ^ n`-uniform. -/
lemma isUniformSubst_iter {k : ℕ} {f : α → List α} (hf : IsUniformSubst k f) (n : ℕ) :
    IsUniformSubst (k ^ n) (fun a ↦ (subst f)^[n] [a]) := by
  induction n with
  | zero => intro a; simp
  | succ _ ih =>
    intro a; dsimp only; rw [subst_iter_succ, length_subst_of_isUniformSubst hf, ih a, pow_succ']

/-- Iterating a `k`-uniform endomorphism `n` times scales word length by `k ^ n`. -/
lemma length_subst_iter_of_isUniformSubst {k : ℕ} {f : α → List α}
    (hf : IsUniformSubst k f) (n : ℕ) (w : List α) :
    ((subst f)^[n] w).length = k ^ n * w.length := by
  rw [subst_iter_eq_subst, length_subst_of_isUniformSubst (isUniformSubst_iter hf n)]

private lemma mul_add_lt_mul_of_lt {q r k n : ℕ} (hq : q < n) (hr : r < k) :
    q * k + r < k * n := by
  have h1 : q * k + r < q * k + k := Nat.add_lt_add_left hr (q * k)
  have h2 : (q + 1) * k ≤ n * k := Nat.mul_le_mul_right k hq
  rw [Nat.succ_mul] at h2; rw [Nat.mul_comm k n]; exact Nat.lt_of_lt_of_le h1 h2

/-- Exact block indexing into `subst f w`: at `q * k + r` (`q < w.length`, `r < k`),
`(subst f w)[q * k + r]` equals `(f w[q])[r]`. -/
lemma getElem_subst_of_isUniformSubst {k : ℕ} {f : α → List β}
    (hf : IsUniformSubst k f) (w : List α) {q r : ℕ} (hq : q < w.length) (hr : r < k) :
    (subst f w)[q * k + r]'(by
      rw [length_subst_of_isUniformSubst hf]; exact mul_add_lt_mul_of_lt hq hr) =
      (f (w[q]'hq))[r]'(by rw [hf]; exact hr) := by
  induction w generalizing q with
  | nil => simp at hq
  | cons a u ih =>
    cases q with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, subst_cons, getElem_cons_zero]
      exact getElem_append_left (by rw [hf]; exact hr)
    | succ q' =>
      have hq' : q' < u.length := by simpa [length_cons] using hq
      have hge : (f a).length ≤ (q' + 1) * k + r := by rw [hf, Nat.succ_mul]; omega
      have hsub : (q' + 1) * k + r - (f a).length = q' * k + r := by rw [hf, Nat.succ_mul]; omega
      simp only [subst_cons, getElem_cons_succ]
      rw [getElem_append_right hge]
      simpa [hsub] using ih hq'

/-- Quotient-remainder block indexing into `subst f w` for any valid index `i`. -/
lemma getElem_subst_div_mod_of_isUniformSubst {k : ℕ} {f : α → List β}
    (hf : IsUniformSubst k f) (w : List α) {i : ℕ} (hi : i < (subst f w).length) :
    (subst f w)[i] =
      (f (w[i / k]'(by
        rw [length_subst_of_isUniformSubst hf] at hi
        have hk : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi
        exact (Nat.div_lt_iff_lt_mul hk).2 (Nat.mul_comm k w.length ▸ hi))))[i % k]'(by
        rw [hf]; rw [length_subst_of_isUniformSubst hf] at hi
        exact Nat.mod_lt i (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi)) := by
  have hi' : i < k * w.length := by rwa [length_subst_of_isUniformSubst hf] at hi
  have hk : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi'
  have hq : i / k < w.length := (Nat.div_lt_iff_lt_mul hk).2 (Nat.mul_comm k w.length ▸ hi')
  simpa [Nat.div_add_mod' i k] using getElem_subst_of_isUniformSubst hf w hq (Nat.mod_lt i hk)

/-- Prefix truncation at multiples of `k` commutes with `k`-uniform substitutions. -/
lemma take_subst_mul {k : ℕ} {f : α → List β}
    (hf : IsUniformSubst k f) (w : List α) (m : ℕ) :
    (subst f w).take (k * m) = subst f (w.take m) := by
  by_cases hm : m ≤ w.length
  · have hlen : (subst f (w.take m)).length = k * m := by
      rw [length_subst_of_isUniformSubst hf, length_take_of_le hm]
    conv_lhs => rw [← take_append_drop m w, subst_append, ← hlen, take_left]
  · have hlen_w : w.length ≤ m := Nat.le_of_not_ge hm
    have hlen_sub : (subst f w).length ≤ k * m := by
      rw [length_subst_of_isUniformSubst hf]; exact Nat.mul_le_mul_left k hlen_w
    rw [take_of_length_le hlen_sub, take_of_length_le hlen_w]

/-- Suffix deletion at multiples of `k` commutes with `k`-uniform substitutions. -/
lemma drop_subst_mul {k : ℕ} {f : α → List β}
    (hf : IsUniformSubst k f) (w : List α) (m : ℕ) :
    (subst f w).drop (k * m) = subst f (w.drop m) := by
  by_cases hm : m ≤ w.length
  · have hlen : (subst f (w.take m)).length = k * m := by
      rw [length_subst_of_isUniformSubst hf, length_take_of_le hm]
    conv_lhs => rw [← take_append_drop m w, subst_append, ← hlen, drop_left]
  · have hlen_w : w.length ≤ m := Nat.le_of_not_ge hm
    have hlen_sub : (subst f w).length ≤ k * m := by
      rw [length_subst_of_isUniformSubst hf]; exact Nat.mul_le_mul_left k hlen_w
    rw [drop_eq_nil_of_le hlen_sub, drop_eq_nil_of_le hlen_w, subst_nil]

/-- Taking a length-`k * m` slice at `k * i` from `subst f w` yields
`subst f ((w.drop i).take m)`. -/
lemma take_drop_subst_mul {k : ℕ} {f : α → List β}
    (hf : IsUniformSubst k f) (w : List α) (i m : ℕ) :
    ((subst f w).drop (k * i)).take (k * m) = subst f ((w.drop i).take m) := by
  rw [drop_subst_mul hf, take_subst_mul hf]

/-- Block slice of `subst f (infPrefix w n)` equals `subst f (infSlice w i m)` for `i + m ≤ n`. -/
lemma take_drop_subst_infPrefix {k : ℕ} {f : α → List β}
    (hf : IsUniformSubst k f) (w : ℕ → α) {i m n : ℕ} (h : i + m ≤ n) :
    ((subst f (infPrefix w n)).drop (k * i)).take (k * m) = subst f (infSlice w i m) := by
  rw [take_drop_subst_mul hf, infPrefix_drop, infSlice_take, Nat.min_eq_left (by omega)]

/-- Block slice characterization: if `∀ q, infSlice u (k * q) k = f (w q)`, then
`infSlice u (k * i) (k * m) = subst f (infSlice w i m)`. -/
lemma infSlice_subst {u : ℕ → β} {w : ℕ → α} {f : α → List β} {k : ℕ}
    (hblock : ∀ q, infSlice u (k * q) k = f (w q)) (i m : ℕ) :
    infSlice u (k * i) (k * m) = subst f (infSlice w i m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, infSlice_add, ih, ← Nat.mul_add, hblock (i + m),
      infSlice_succ, subst_append, subst_singleton]

/-- Block prefix characterization: if `∀ q, infSlice u (k * q) k = f (w q)`, then
`infPrefix u (k * m) = subst f (infPrefix w m)`. -/
lemma infPrefix_subst {u : ℕ → β} {w : ℕ → α} {f : α → List β} {k : ℕ}
    (hblock : ∀ q, infSlice u (k * q) k = f (w q)) (m : ℕ) :
    infPrefix u (k * m) = subst f (infPrefix w m) := by
  simpa only [infSlice_zero_left, Nat.mul_zero] using infSlice_subst hblock 0 m

/-- Action of a positive-length `k`-uniform substitution `f : α → List β` on `w : ℕ → α`. -/
@[expose] def substInf {k : ℕ} (hk : 0 < k) (f : α → List β) (hf : IsUniformSubst k f)
    (w : ℕ → α) (n : ℕ) : β :=
  (f (w (n / k)))[n % k]'(by rw [hf]; exact Nat.mod_lt n hk)

lemma substInf_def {k : ℕ} (hk : 0 < k) (f : α → List β) (hf : IsUniformSubst k f)
    (w : ℕ → α) (n : ℕ) :
    substInf hk f hf w n = (f (w (n / k)))[n % k]'(by rw [hf]; exact Nat.mod_lt n hk) := rfl

lemma substInf_mul_add {k : ℕ} (hk : 0 < k) {f : α → List β} (hf : IsUniformSubst k f)
    (w : ℕ → α) (q : ℕ) {r : ℕ} (hr : r < k) :
    substInf hk f hf w (k * q + r) = (f (w q))[r]'(by rw [hf]; exact hr) := by
  simp only [substInf_def, Nat.mul_add_div hk, Nat.div_eq_of_lt hr, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Contiguous slice of `substInf` on multiples of `k` equals `subst f` of the slice of `w`. -/
lemma infSlice_substInf {k : ℕ} (hk : 0 < k) {f : α → List β} (hf : IsUniformSubst k f)
    (w : ℕ → α) (i m : ℕ) :
    infSlice (substInf hk f hf w) (k * i) (k * m) = subst f (infSlice w i m) := by
  refine infSlice_subst (fun q ↦ ?_) i m
  refine ext_getElem (by rw [length_infSlice, hf]) fun r hr _ ↦ ?_
  rw [length_infSlice] at hr; rw [getElem_infSlice]; exact substInf_mul_add hk hf w q hr

/-- Prefix of `substInf` of length `k * m` equals `subst f` of `infPrefix w m`. -/
lemma infPrefix_substInf {k : ℕ} (hk : 0 < k) {f : α → List β} (hf : IsUniformSubst k f)
    (w : ℕ → α) (m : ℕ) :
    infPrefix (substInf hk f hf w) (k * m) = subst f (infPrefix w m) := by
  simpa only [infSlice_zero_left, Nat.mul_zero] using infSlice_substInf hk hf w 0 m
end UniformSubstitutions

section MorphismFixedPoint

variable {α : Type*}

private lemma subst_iter_eq_iterWord (f : α → List α) (a : α) (n : ℕ) :
    (subst f)^[n] [a] = (⟨f⟩ : WordMorphism α).iterWord a n := by
  rw [WordMorphism.iterWord_def, WordMorphism.expand_pow]; rfl

private lemma isProlongable_mk {k : ℕ} {f : α → List α} {a : α}
    (hf : IsUniformSubst k f) (hk : 2 ≤ k) (ha : ∃ t, f a = a :: t) :
    (⟨f⟩ : WordMorphism α).IsProlongable a := by
  rcases ha with ⟨t, ht⟩
  refine ⟨⟨t, by simpa using ht.symm⟩, fun n ↦ ⟨n + 1, ?_⟩⟩
  rw [← subst_iter_eq_iterWord, length_subst_iter_of_isUniformSubst hf, length_singleton,
    Nat.mul_one]
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    ((Nat.pow_le_pow_right (by omega) (Nat.le_succ n)).trans (Nat.pow_le_pow_left hk (n + 1)))

/-- The right-infinite fixed-point word generated by iterating `f : α → List α` starting from `a`,
defined without `[Inhabited α]` by `((subst f)^[n + 1] [a]).getD n a`. -/
@[expose] def morphFixedPoint (f : α → List α) (a : α) (n : ℕ) : α :=
  ((subst f)^[n + 1] [a]).getD n a

lemma morphFixedPoint_def (f : α → List α) (a : α) (n : ℕ) :
    morphFixedPoint f a n = ((subst f)^[n + 1] [a]).getD n a := rfl

@[simp, grind =] lemma morphFixedPoint_zero {f : α → List α} {a : α} (ha : ∃ t, f a = a :: t) :
    morphFixedPoint f a 0 = a := by rcases ha with ⟨t, ht⟩; simp [morphFixedPoint_def, ht]

/-- If `f a` starts with `a`, each iterate `(subst f)^[n] [a]` is a prefix of the next. -/
lemma subst_iter_prefix_succ {f : α → List α} {a : α} (ha : ∃ t, f a = a :: t) (n : ℕ) :
    (subst f)^[n] [a] <+: (subst f)^[n + 1] [a] := by
  induction n with
  | zero => rcases ha with ⟨t, ht⟩; exact ⟨t, by simpa using ht.symm⟩
  | succ _ ih => rw [subst_iter_succ, subst_iter_succ]; exact subst_prefix_of_prefix ih

/-- If `f a` starts with `a`, the iterates `(subst f)^[m] [a]` are monotone under prefix order. -/
lemma subst_iter_prefix_of_le {f : α → List α} {a : α} (ha : ∃ t, f a = a :: t)
    {m n : ℕ} (hmn : m ≤ n) : (subst f)^[m] [a] <+: (subst f)^[n] [a] := by
  induction hmn with
  | refl => exact prefix_rfl
  | step _ ih => exact ih.trans (subst_iter_prefix_succ ha _)

private lemma morphFixedPoint_eq_fixedPoint {k : ℕ} {f : α → List α} {a : α}
    (hf : IsUniformSubst k f) (hk : 2 ≤ k) (ha : ∃ t, f a = a :: t) :
    morphFixedPoint f a = (⟨f⟩ : WordMorphism α).fixedPoint (isProlongable_mk hf hk ha) := by
  funext n
  have hlen : n < ((subst f)^[n + 1] [a]).length := by
    rw [length_subst_iter_of_isUniformSubst hf, length_singleton, Nat.mul_one]
    exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      ((Nat.pow_le_pow_right (by omega) (Nat.le_succ n)).trans (Nat.pow_le_pow_left hk (n + 1)))
  rw [morphFixedPoint_def, getD_eq_getElem _ _ hlen]
  simpa only [subst_iter_eq_iterWord] using
    WordMorphism.getElem_iterWord_eq_fixedPoint (isProlongable_mk hf hk ha) (n + 1)
      (by rwa [← subst_iter_eq_iterWord])

/-- Every iterate `(subst f)^[m] [a]` agrees entrywise with `morphFixedPoint f a`. -/
theorem morphFixedPoint_eq_getElem {k : ℕ} {f : α → List α} {a : α}
    (hf : IsUniformSubst k f) (hk : 2 ≤ k) (ha : ∃ t, f a = a :: t)
    {m n : ℕ} (hn : n < ((subst f)^[m] [a]).length) :
    morphFixedPoint f a n = ((subst f)^[m] [a])[n] := by
  rw [morphFixedPoint_eq_fixedPoint hf hk ha]
  simpa only [subst_iter_eq_iterWord] using
    (WordMorphism.getElem_iterWord_eq_fixedPoint (isProlongable_mk hf hk ha) m
      (by rwa [← subst_iter_eq_iterWord])).symm

/-- The prefix of length `k ^ n` of `morphFixedPoint f a` equals `(subst f)^[n] [a]`. -/
theorem infPrefix_morphFixedPoint_pow {k : ℕ} {f : α → List α} {a : α}
    (hf : IsUniformSubst k f) (hk : 2 ≤ k) (ha : ∃ t, f a = a :: t) (n : ℕ) :
    infPrefix (morphFixedPoint f a) (k ^ n) = (subst f)^[n] [a] := by
  rw [morphFixedPoint_eq_fixedPoint hf hk ha, subst_iter_eq_iterWord,
    ← (WordMorphism.infPrefix_fixedPoint_iterWord (isProlongable_mk hf hk ha) n),
    ← subst_iter_eq_iterWord, length_subst_iter_of_isUniformSubst hf, length_singleton, Nat.mul_one]

/-- Self-similarity on prefixes: `subst f (infPrefix (morphFixedPoint f a) m)` equals
`infPrefix (morphFixedPoint f a) (k * m)`. -/
theorem subst_infPrefix_morphFixedPoint {k : ℕ} {f : α → List α} {a : α}
    (hf : IsUniformSubst k f) (hk : 2 ≤ k) (ha : ∃ t, f a = a :: t) (m : ℕ) :
    subst f (infPrefix (morphFixedPoint f a) m) = infPrefix (morphFixedPoint f a) (k * m) := by
  have hm : m ≤ k ^ m := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hk m)
  have hkm : k * m ≤ k ^ (m + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_left k hm
  calc
    subst f (infPrefix (morphFixedPoint f a) m)
        = subst f ((infPrefix (morphFixedPoint f a) (k ^ m)).take m) := by
          rw [infPrefix_take, Nat.min_eq_left hm]
    _ = subst f (((subst f)^[m] [a]).take m) := by rw [infPrefix_morphFixedPoint_pow hf hk ha m]
    _ = (subst f ((subst f)^[m] [a])).take (k * m) := (take_subst_mul hf _ m).symm
    _ = ((subst f)^[m + 1] [a]).take (k * m) := by rw [← subst_iter_succ]
    _ = (infPrefix (morphFixedPoint f a) (k ^ (m + 1))).take (k * m) := by
          rw [infPrefix_morphFixedPoint_pow hf hk ha (m + 1)]
    _ = infPrefix (morphFixedPoint f a) (k * m) := by rw [infPrefix_take, Nat.min_eq_left hkm]

/-- Self-similarity on contiguous slices: `subst f (infSlice (morphFixedPoint f a) i m)` equals
`infSlice (morphFixedPoint f a) (k * i) (k * m)`. -/
theorem subst_infSlice_morphFixedPoint {k : ℕ} {f : α → List α} {a : α}
    (hf : IsUniformSubst k f) (hk : 2 ≤ k) (ha : ∃ t, f a = a :: t) (i m : ℕ) :
    subst f (infSlice (morphFixedPoint f a) i m) =
      infSlice (morphFixedPoint f a) (k * i) (k * m) := by
  have heq : infPrefix (morphFixedPoint f a) (k * i) ++
      subst f (infSlice (morphFixedPoint f a) i m) =
      infPrefix (morphFixedPoint f a) (k * i) ++
        infSlice (morphFixedPoint f a) (k * i) (k * m) := by
    rw [← subst_infPrefix_morphFixedPoint hf hk ha i, ← subst_append, ← infPrefix_add,
      subst_infPrefix_morphFixedPoint hf hk ha (i + m), Nat.mul_add, infPrefix_add,
      subst_infPrefix_morphFixedPoint hf hk ha i]
  exact append_cancel_left heq

/-- Each aligned block `infSlice (morphFixedPoint f a) (k * i) k` equals
`f (morphFixedPoint f a i)`. -/
lemma infSlice_morphFixedPoint_mul {k : ℕ} {f : α → List α} {a : α}
    (hf : IsUniformSubst k f) (hk : 2 ≤ k) (ha : ∃ t, f a = a :: t) (i : ℕ) :
    infSlice (morphFixedPoint f a) (k * i) k = f (morphFixedPoint f a i) := by
  simpa only [Nat.mul_one, infSlice_one, subst_singleton] using
    (subst_infSlice_morphFixedPoint hf hk ha i 1).symm

/-- Block-coordinate fixed-point equation at `k * q + r` (`r < k`). -/
lemma morphFixedPoint_mul_add {k : ℕ} {f : α → List α} {a : α}
    (hf : IsUniformSubst k f) (hk : 2 ≤ k) (ha : ∃ t, f a = a :: t)
    (q : ℕ) {r : ℕ} (hr : r < k) :
    morphFixedPoint f a (k * q + r) = (f (morphFixedPoint f a q))[r]'(by rw [hf]; exact hr) := by
  have hget := congrArg (fun l ↦ l[r]?) (infSlice_morphFixedPoint_mul hf hk ha q)
  rw [getElem?_eq_getElem (by rw [length_infSlice]; exact hr),
    getElem?_eq_getElem (by rw [hf]; exact hr), getElem_infSlice, Option.some.injEq] at hget
  exact hget

/-- Division-remainder fixed-point equation for `morphFixedPoint f a`. -/
lemma morphFixedPoint_div_mod {k : ℕ} {f : α → List α} {a : α}
    (hf : IsUniformSubst k f) (hk : 2 ≤ k) (ha : ∃ t, f a = a :: t) (n : ℕ) :
    morphFixedPoint f a n =
      (f (morphFixedPoint f a (n / k)))[n % k]'(by rw [hf]; exact Nat.mod_lt n (by omega)) := by
  simpa only [Nat.div_add_mod] using
    morphFixedPoint_mul_add hf hk ha (n / k) (Nat.mod_lt n (by omega))

/-- A finite word `u` is a factor of `morphFixedPoint f a` iff `u` is an infix of some iterate
`(subst f)^[n] [a]`. -/
theorem isFactorOfInf_morphFixedPoint_iff {k : ℕ} {f : α → List α} {a : α}
    (hf : IsUniformSubst k f) (hk : 2 ≤ k) (ha : ∃ t, f a = a :: t) {u : List α} :
    IsFactorOfInf u (morphFixedPoint f a) ↔ ∃ n, u <:+: (subst f)^[n] [a] := by
  have hmem : IsFactorOfInf u (morphFixedPoint f a) ↔
      u ∈ InfiniteWord.oneSidedWordFactors (morphFixedPoint f a) := by
    rw [isFactorOfInf_iff, InfiniteWord.mem_oneSidedWordFactors_iff]
    exact exists_congr fun _ ↦ by rw [InfiniteWord.infSlice_def, infSlice_eq_ofFn]
  rw [hmem, morphFixedPoint_eq_fixedPoint hf hk ha,
    WordMorphism.mem_oneSidedWordFactors_fixedPoint_iff (isProlongable_mk hf hk ha)]
  exact exists_congr fun n ↦ by rw [subst_iter_eq_iterWord]

/-- Factors of `morphFixedPoint f a` are closed under `subst f`. -/
theorem isFactorOfInf_subst_morphFixedPoint {k : ℕ} {f : α → List α} {a : α}
    (hf : IsUniformSubst k f) (hk : 2 ≤ k) (ha : ∃ t, f a = a :: t)
    {u : List α} (hu : IsFactorOfInf u (morphFixedPoint f a)) :
    IsFactorOfInf (subst f u) (morphFixedPoint f a) := by
  rw [isFactorOfInf_morphFixedPoint_iff hf hk ha] at hu ⊢
  rcases hu with ⟨n, hn⟩
  exact ⟨n + 1, by rw [subst_iter_succ]; exact subst_infix_of_infix hn⟩
end MorphismFixedPoint

section UniformMorphismBridge

variable {k : ℕ} {α : Type*}

/-- Every `TauCeti.UniformMorphism k α` induces a `k`-uniform word substitution `φ.wordBlock`. -/
theorem isUniformSubst_wordBlock (φ : TauCeti.UniformMorphism k α) :
    IsUniformSubst k φ.wordBlock :=
  φ.length_wordBlock

/-- `List.subst φ.wordBlock` agrees pointwise with `φ.expandWord`. -/
theorem subst_wordBlock (φ : TauCeti.UniformMorphism k α) (w : List α) :
    subst φ.wordBlock w = φ.expandWord w := by
  rw [subst_def, φ.expandWord_def]

/-- `List.subst φ.wordBlock` equals `φ.expandWord` as an endomorphism of `List α`. -/
theorem subst_wordBlock_eq_expandWord (φ : TauCeti.UniformMorphism k α) :
    subst φ.wordBlock = φ.expandWord :=
  funext (subst_wordBlock φ)

/-- Iterating `List.subst φ.wordBlock` from `[a₀]` yields `φ.iterWord a₀ m`. -/
theorem subst_wordBlock_iter_singleton (φ : TauCeti.UniformMorphism k α) (a₀ : α) (m : ℕ) :
    (subst φ.wordBlock)^[m] [a₀] = φ.iterWord a₀ m := by
  rw [subst_wordBlock_eq_expandWord, φ.iterWord_def]

/-- If `φ : TauCeti.UniformMorphism k α` (`[NeZero k]`) is prolongable at `a₀`, then
`φ.wordBlock a₀` starts with `a₀`. -/
theorem exists_wordBlock_cons_of_isProlongable [NeZero k] {φ : TauCeti.UniformMorphism k α}
    {a₀ : α} (hφ : φ.IsProlongable a₀) :
    ∃ t : List α, φ.wordBlock a₀ = a₀ :: t := by
  have hpos : 0 < (φ.wordBlock a₀).length := by
    rw [φ.length_wordBlock]; exact NeZero.pos k
  cases hwb : φ.wordBlock a₀ with
  | nil => simp [hwb] at hpos
  | cons hd tl =>
    have h0 : (φ.wordBlock a₀)[0]'hpos = a₀ := by
      rw [φ.getElem_wordBlock]; exact hφ.block_zero
    simp only [hwb, getElem_cons_zero] at h0
    exact ⟨tl, congrArg (· :: tl) h0⟩

/-- For `2 ≤ k` and `φ` prolongable at `a₀`, `List.morphFixedPoint φ.wordBlock a₀` coincides with
the base-`k` automatic fixed point `φ.fixedPoint a₀`. -/
theorem morphFixedPoint_wordBlock [NeZero k] (φ : TauCeti.UniformMorphism k α) {a₀ : α}
    (hk : 2 ≤ k) (hφ : φ.IsProlongable a₀) :
    morphFixedPoint φ.wordBlock a₀ = φ.fixedPoint a₀ := by
  rw [morphFixedPoint_eq_fixedPoint (isUniformSubst_wordBlock φ) hk
    (exists_wordBlock_cons_of_isProlongable hφ)]
  exact WordMorphism.fixedPoint_ofUniformMorphism hk hφ

end UniformMorphismBridge

section FactorPreimageDecompositions
variable {α β : Type*}
private lemma mul_div_le (n k : ℕ) : k * (n / k) ≤ n := by
  rw [Nat.mul_comm]; exact Nat.div_mul_le_self n k

private lemma lt_mul_div_add_k {n k : ℕ} (hk : 0 < k) : n < k * (n / k) + k := by
  have hlt := Nat.lt_mul_div_succ n hk; rwa [Nat.mul_add, Nat.mul_one] at hlt

private lemma le_mul_ceilDiv {n k : ℕ} (hk : 1 ≤ k) : n ≤ k * ((n + k - 1) / k) := by
  have hlt := lt_mul_div_add_k (n := n + k - 1) hk; omega

private lemma mul_ceilDiv_le (n k : ℕ) : k * ((n + k - 1) / k) ≤ n + k - 1 :=
  mul_div_le (n + k - 1) k

private lemma infSlice_infix_infSlice_of_le {M : ℕ → α} {A B C D : ℕ}
    (hCA : C ≤ A) (hAB : A ≤ B) (hBD : B ≤ D) :
    infSlice M A (B - A) <:+: infSlice M C (D - C) := by
  refine ⟨infSlice M C (A - C), infSlice M B (D - B), ?_⟩
  rw [show D - C = (A - C) + (B - A) + (D - B) by omega, infSlice_add, infSlice_add,
    ← Nat.add_assoc C (A - C) (B - A), show C + (A - C) = A by omega,
    show A + (B - A) = B by omega]

/-- General slice preimage decomposition for `morphFixedPoint f a`:
for any `S L : ℕ`, letting `q₀ := S / k` and `q₁ := (S + L + k - 1) / k`,
`infSlice (morphFixedPoint f a) S L` is an infix of
`subst f (infSlice (morphFixedPoint f a) q₀ (q₁ - q₀))` with `k * (q₁ - q₀) ≤ L + 2 * (k - 1)`. -/
theorem infSlice_morphFixedPoint_infix_subst {k : ℕ} {f : α → List α} {a : α}
    (hf : IsUniformSubst k f) (hk : 2 ≤ k) (ha : ∃ t, f a = a :: t) (S L : ℕ) :
    let q₀ := S / k
    let q₁ := (S + L + k - 1) / k
    infSlice (morphFixedPoint f a) S L <:+:
        subst f (infSlice (morphFixedPoint f a) q₀ (q₁ - q₀)) ∧
      k * (q₁ - q₀) ≤ L + 2 * (k - 1) := by
  intro q₀ q₁
  have hk1 : 1 ≤ k := by omega
  have hq₀ : k * q₀ ≤ S := mul_div_le S k
  have hSq₀ : S < k * q₀ + k := lt_mul_div_add_k hk1
  have hq₁ : S + L ≤ k * q₁ := le_mul_ceilDiv (n := S + L) hk1
  have hq₁_ub : k * q₁ ≤ S + L + k - 1 := mul_ceilDiv_le (S + L) k
  constructor
  · rw [subst_infSlice_morphFixedPoint hf hk ha, Nat.mul_sub]
    simpa only [Nat.add_sub_cancel_left] using
      infSlice_infix_infSlice_of_le hq₀ (Nat.le_add_right S L) hq₁
  · rw [Nat.mul_sub]; omega

private lemma take_drop_of_infix {l X pref suff : List β} (h : pref ++ X ++ suff = l) :
    X = (l.drop pref.length).take X.length := by
  have h1 := congrArg (drop pref.length) h.symm
  rw [append_assoc, drop_left] at h1
  exact (congrArg (take X.length) h1).trans take_left |>.symm

private lemma boundary_option_infix_aux {w : List α} {q₀ q₁ : ℕ}
    (r₀ r₁ : ℕ) (hr₀ : r₀ = 0 ∨ q₀ < q₁)
    (hq₁_le : if r₁ = 0 then q₁ ≤ w.length else q₁ < w.length) (hq₀₁ : q₀ ≤ q₁) :
    Option.toList (if r₀ = 0 then none else w[q₀]?) ++
      (w.drop (if r₀ = 0 then q₀ else q₀ + 1)).take (q₁ - (if r₀ = 0 then q₀ else q₀ + 1)) ++
      Option.toList (if r₁ = 0 then none else w[q₁]?) <:+: w := by
  have hdt : ∀ m, (w.drop q₀).take m <:+: w := fun m ↦
    ((take_prefix m (w.drop q₀)).isInfix).trans (drop_suffix q₀ w).isInfix
  have hc : ∀ (h0 : r₀ ≠ 0) (hq₀ : q₀ < w.length),
      w[q₀] :: (w.drop (q₀ + 1)).take (q₁ - (q₀ + 1)) = (w.drop q₀).take (q₁ - q₀) := by
    intro h0 hq₀; have hlt := hr₀.resolve_left h0
    rw [show q₁ - q₀ = (q₁ - (q₀ + 1)) + 1 by omega, drop_eq_getElem_cons hq₀, take_succ_cons]
  have ha : ∀ (hq₁ : q₁ < w.length),
      (w.drop q₀).take (q₁ - q₀) ++ [w[q₁]] = (w.drop q₀).take (q₁ - q₀ + 1) := fun hq₁ ↦ by
    rw [take_add_one, getElem?_eq_getElem (by rw [length_drop]; omega), Option.toList_some,
      getElem_drop]; simp only [show q₀ + (q₁ - q₀) = q₁ by omega]
  by_cases h0 : r₀ = 0 <;> by_cases h1 : r₁ = 0
  · simp only [h0, h1, ↓reduceIte, Option.toList_none, nil_append, append_nil]; exact hdt _
  · have hq₁ : q₁ < w.length := by simpa [h1] using hq₁_le
    simp only [h0, h1, ↓reduceIte, Option.toList_none, nil_append, getElem?_eq_getElem hq₁,
      Option.toList_some]; rw [ha hq₁]; exact hdt _
  · have hq₀ : q₀ < w.length :=
      lt_of_lt_of_le (hr₀.resolve_left h0) (by simpa [h1] using hq₁_le)
    simp only [h0, h1, ↓reduceIte, Option.toList_none, append_nil, getElem?_eq_getElem hq₀,
      Option.toList_some, singleton_append]; rw [hc h0 hq₀]; exact hdt _
  · have hq₁ : q₁ < w.length := by simpa [h1] using hq₁_le
    have hq₀ : q₀ < w.length := lt_trans (hr₀.resolve_left h0) hq₁
    simp only [h0, h1, ↓reduceIte, getElem?_eq_getElem hq₀, getElem?_eq_getElem hq₁,
      Option.toList_some, singleton_append]; rw [hc h0 hq₀, ha hq₁]; exact hdt _

/-- Boundary-block decomposition for a factor `X` of `subst f w` under a `k`-uniform
substitution (`1 ≤ k`) whenever `k - 1 ≤ X.length`: `X = s ++ subst f x ++ p` with `s.length < k`
a suffix of `f b₀` (or `[]` when `b = none`), `p.length < k` a prefix of `f a'` (or `[]` when
`a₀ = none`), and `Option.toList b ++ x ++ Option.toList a₀ <:+: w`. -/
theorem exists_boundary_decomp_of_infix_subst {k : ℕ} {f : α → List β}
    (hf : IsUniformSubst k f) (hk : 1 ≤ k) {w : List α} {X : List β}
    (hX : X <:+: subst f w) (hlen : k - 1 ≤ X.length) :
    ∃ (b a₀ : Option α) (s p : List β) (x : List α),
      X = s ++ subst f x ++ p ∧
      s <:+ (match b with | none => [] | some b₀ => f b₀) ∧ s.length < k ∧
      p <+: (match a₀ with | none => [] | some a' => f a') ∧ p.length < k ∧
      Option.toList b ++ x ++ Option.toList a₀ <:+: w := by
  by_cases hXnil : X.length = 0
  · obtain rfl : X = [] := length_eq_zero_iff.mp hXnil
    exact ⟨none, none, [], [], [], rfl, suffix_rfl, hk, prefix_rfl, hk, nil_infix⟩
  · have hXpos : 0 < X.length := Nat.pos_of_ne_zero hXnil
    rcases hX with ⟨pref, suff, hfull⟩
    set i := pref.length; set L := X.length; set j := i + L
    have hj_le : j ≤ k * w.length := by
      have h := congrArg length hfull
      simp only [length_append, length_subst_of_isUniformSubst hf] at h; omega
    set q₀ := i / k; set r₀ := i % k; set q₁ := j / k; set r₁ := j % k
    have hi_eq : k * q₀ + r₀ = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod' i k
    have hj_eq : k * q₁ + r₁ = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod' j k
    have hr₀_lt : r₀ < k := Nat.mod_lt i hk; have hr₁_lt : r₁ < k := Nat.mod_lt j hk
    have hq₀₁ : q₀ ≤ q₁ := Nat.div_le_div_right (Nat.le_add_right i L)
    have hq₀_lt : q₀ < w.length := (Nat.mul_lt_mul_left hk).mp (by omega)
    have hr₀_or : r₀ = 0 ∨ q₀ < q₁ := by
      by_cases h0 : r₀ = 0
      · exact Or.inl h0
      · right; by_contra hnot; have hqeq : q₀ = q₁ := by omega
        rw [hqeq] at hi_eq; omega
    have hq₁_le : if r₁ = 0 then q₁ ≤ w.length else q₁ < w.length := by
      by_cases h1 : r₁ = 0
      · simp only [h1, ↓reduceIte]; exact Nat.le_of_mul_le_mul_left (by omega) hk
      · simp only [h1, ↓reduceIte]; exact (Nat.mul_lt_mul_left hk).mp (by omega)
    let q₀' := if r₀ = 0 then q₀ else q₀ + 1
    let b : Option α := if r₀ = 0 then none else w[q₀]?
    let a₀ : Option α := if r₁ = 0 then none else w[q₁]?
    let s : List β := if r₀ = 0 then [] else (f (w[q₀]'hq₀_lt)).drop r₀
    let x : List α := (w.drop q₀').take (q₁ - q₀')
    let p : List β := if h1 : r₁ = 0 then [] else
      (f (w[q₁]'(by simpa [h1] using hq₁_le))).take r₁
    have hq₀'_le : q₀' ≤ q₁ := by
      by_cases h0 : r₀ = 0 <;> simp only [q₀', h0, ↓reduceIte]
      · exact hq₀₁
      · exact hr₀_or.resolve_left h0
    have hq₁_le_w : q₁ ≤ w.length := by
      by_cases h1 : r₁ = 0
      · simpa only [h1, ↓reduceIte] using hq₁_le
      · exact Nat.le_of_lt (by simpa only [h1, ↓reduceIte] using hq₁_le)
    refine ⟨b, a₀, s, p, x, ?_, ?_, ?_, ?_, ?_, boundary_option_infix_aux r₀ r₁ hr₀_or hq₁_le hq₀₁⟩
    · have hX_td : X = ((subst f w).drop i).take L := take_drop_of_infix hfull
      have hdrop_i : (subst f w).drop i = s ++ subst f (w.drop q₀') := by
        rw [← hi_eq, ← drop_drop, drop_subst_mul hf]
        by_cases h0 : r₀ = 0
        · simp [s, q₀', h0]
        · simp only [s, q₀', h0, ↓reduceIte]; rw [drop_eq_getElem_cons hq₀_lt, subst_cons]
          exact drop_append_of_le_length (by rw [hf]; exact hr₀_lt.le)
      have hL_eq : L = s.length + k * (q₁ - q₀') + r₁ := by
        by_cases h0 : r₀ = 0
        · simp only [s, q₀', h0, ↓reduceIte, length_nil, Nat.zero_add]
          have hmul : k * q₀ ≤ k * q₁ := Nat.mul_le_mul_left k hq₀₁; rw [Nat.mul_sub]; omega
        · have hmul : k * q₀ + k ≤ k * q₁ := by
            have h := Nat.mul_le_mul_left k (hr₀_or.resolve_left h0); rwa [Nat.mul_succ] at h
          simp only [s, q₀', h0, ↓reduceIte, length_drop]
          rw [hf, Nat.mul_sub, Nat.mul_add, Nat.mul_one]; omega
      have hx_len : (subst f x).length = k * (q₁ - q₀') := by
        rw [length_subst_of_isUniformSubst hf,
          show x.length = q₁ - q₀' by simp only [x, length_take, length_drop]; omega]
      have hsplit_drop : w.drop q₀' = x ++ w.drop q₁ := by
        simp only [x]
        have hdd : (w.drop q₀').drop (q₁ - q₀') = w.drop q₁ := by rw [drop_drop]; congr 1; omega
        conv_rhs => rw [← hdd, take_append_drop]
      have htake_rem : (subst f (w.drop q₀')).take (k * (q₁ - q₀') + r₁) = subst f x ++ p := by
        rw [hsplit_drop, subst_append, ← hx_len, take_append,
          take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        by_cases h1 : r₁ = 0
        · simp [p, h1]
        · have hq₁_lt : q₁ < w.length := by simpa [h1] using hq₁_le
          simp only [p, h1, ↓reduceDIte]
          rw [drop_eq_getElem_cons hq₁_lt, subst_cons, take_append,
            show r₁ - (f (w[q₁]'hq₁_lt)).length = 0 by rw [hf]; omega, take_zero, append_nil]
      rw [hX_td, hdrop_i, hL_eq, Nat.add_assoc, take_append,
        take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left, htake_rem, append_assoc]
    · by_cases h0 : r₀ = 0
      · simp [s, b, h0]
      · simp only [s, b, h0, ↓reduceIte, getElem?_eq_getElem hq₀_lt]; exact drop_suffix _ _
    · by_cases h0 : r₀ = 0 <;> simp only [s, h0, ↓reduceIte]
      · exact hk
      · rw [length_drop, hf]; omega
    · by_cases h1 : r₁ = 0
      · simp [p, a₀, h1]
      · have hq₁_lt : q₁ < w.length := by simpa [h1] using hq₁_le
        simp only [p, a₀, h1, ↓reduceDIte, ↓reduceIte, getElem?_eq_getElem hq₁_lt]
        exact take_prefix _ _
    · by_cases h1 : r₁ = 0 <;> simp only [p, h1, ↓reduceDIte]
      · exact hk
      · rw [length_take, hf]; omega

/-- Boundary-block decomposition for any slice `infSlice (morphFixedPoint f a) S L` with
`k - 1 ≤ L`. -/
theorem exists_boundary_decomp_of_infSlice_morphFixedPoint {k : ℕ} {f : α → List α} {a : α}
    (hf : IsUniformSubst k f) (hk : 2 ≤ k) (ha : ∃ t, f a = a :: t)
    {S L : ℕ} (hlen : k - 1 ≤ L) :
    ∃ (b a₀ : Option α) (s p x : List α),
      infSlice (morphFixedPoint f a) S L = s ++ subst f x ++ p ∧
      s <:+ (match b with | none => [] | some b₀ => f b₀) ∧ s.length < k ∧
      p <+: (match a₀ with | none => [] | some a' => f a') ∧ p.length < k ∧
      Option.toList b ++ x ++ Option.toList a₀ <:+:
        infSlice (morphFixedPoint f a) (S / k) ((S + L + k - 1) / k - S / k) ∧
      IsFactorOfInf (Option.toList b ++ x ++ Option.toList a₀) (morphFixedPoint f a) := by
  have hpre := infSlice_morphFixedPoint_infix_subst hf hk ha S L
  obtain ⟨b, a₀, s, p, x, heq, hs, hslen, hp, hplen, hinf⟩ :=
    exists_boundary_decomp_of_infix_subst hf (by omega) hpre.1 (by rwa [length_infSlice])
  exact ⟨b, a₀, s, p, x, heq, hs, hslen, hp, hplen, hinf, isFactorOfInf_of_infix_infSlice hinf⟩

end FactorPreimageDecompositions

section EquivariantSubstitutions

variable {α β γ : Type*}

/-- A map `σ : α → β` is equivariant from `f : α → List α` to `g : β → List β` if
`g (σ a) = (f a).map σ` for every `a : α`. -/
@[expose] def IsEquivariantSubst (σ : α → β) (f : α → List α) (g : β → List β) : Prop :=
  ∀ a : α, g (σ a) = (f a).map σ

lemma isEquivariantSubst_def (σ : α → β) (f : α → List α) (g : β → List β) :
    IsEquivariantSubst σ f g = ∀ a : α, g (σ a) = (f a).map σ := rfl

@[grind =] lemma isEquivariantSubst_iff {σ : α → β} {f : α → List α} {g : β → List β} :
    IsEquivariantSubst σ f g ↔ ∀ a : α, g (σ a) = (f a).map σ := Iff.rfl

lemma isEquivariantSubst_id (f : α → List α) : IsEquivariantSubst id f f := fun a ↦ by simp

lemma isEquivariantSubst_comp {σ : α → β} {τ : β → γ}
    {f : α → List α} {g : β → List β} {h : γ → List γ}
    (h₁ : IsEquivariantSubst σ f g) (h₂ : IsEquivariantSubst τ g h) :
    IsEquivariantSubst (τ ∘ σ) f h := fun a ↦ by simp [h₂ (σ a), h₁ a, map_map]

/-- An equivariant map intertwines `subst f` and `subst g` on mapped words. -/
lemma subst_map_of_isEquivariantSubst {σ : α → β} {f : α → List α} {g : β → List β}
    (h : IsEquivariantSubst σ f g) (w : List α) :
    subst g (w.map σ) = (subst f w).map σ := by
  rw [subst_map, map_subst]; exact flatMap_congr fun a _ ↦ h a

/-- An equivariant map intertwines iterated substitutions `(subst f)^[n]` and `(subst g)^[n]`. -/
lemma subst_iter_map_of_isEquivariantSubst {σ : α → β} {f : α → List α} {g : β → List β}
    (h : IsEquivariantSubst σ f g) (n : ℕ) (w : List α) :
    (subst g)^[n] (w.map σ) = ((subst f)^[n] w).map σ := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [subst_iter_succ, ih, subst_map_of_isEquivariantSubst h, subst_iter_succ]

lemma morphFixedPoint_comp_apply {σ : α → β} {f : α → List α} {g : β → List β}
    (h : IsEquivariantSubst σ f g) (a : α) (n : ℕ) :
    morphFixedPoint g (σ a) n = σ (morphFixedPoint f a n) := by
  rw [morphFixedPoint_def, morphFixedPoint_def, show [σ a] = [a].map σ from rfl,
    subst_iter_map_of_isEquivariantSubst h]
  exact getD_map _ _ σ

/-- Equivariant substitutions intertwine morphic fixed points:
`morphFixedPoint g (σ a) = σ ∘ morphFixedPoint f a`. -/
theorem morphFixedPoint_comp {σ : α → β} {f : α → List α} {g : β → List β}
    (h : IsEquivariantSubst σ f g) (a : α) :
    morphFixedPoint g (σ a) = σ ∘ morphFixedPoint f a :=
  funext (morphFixedPoint_comp_apply h a)

lemma isUniformSubst_of_isEquivariantSubst {σ : α → β} {f : α → List α} {g : β → List β}
    {k : ℕ} (h : IsEquivariantSubst σ f g) (hsurj : Function.Surjective σ)
    (hf : IsUniformSubst k f) : IsUniformSubst k g := by
  intro b; obtain ⟨a, rfl⟩ := hsurj b; rw [h a, length_map, hf a]
end EquivariantSubstitutions
section UniformMorphismWitnesses
/-- The `2`-uniform Thue–Morse substitution on `Bool`: `false ↦ [false, true]`,
`true ↦ [true, false]`. -/
@[expose] def thueMorseSubst (b : Bool) : List Bool := if b then [true, false] else [false, true]

lemma thueMorseSubst_def (b : Bool) :
    thueMorseSubst b = if b then [true, false] else [false, true] := rfl

@[simp, grind =] lemma thueMorseSubst_false : thueMorseSubst false = [false, true] := rfl

@[simp, grind =] lemma thueMorseSubst_true : thueMorseSubst true = [true, false] := rfl

/-- `thueMorseSubst` is `2`-uniform. -/
theorem isUniformSubst_thueMorseSubst : IsUniformSubst 2 thueMorseSubst := by
  intro b; cases b <;> rfl

/-- `thueMorseSubst` equals the word-block map of `TauCeti.thueMorseMorphism`. -/
theorem thueMorseSubst_eq_wordBlock :
    thueMorseSubst = TauCeti.thueMorseMorphism.wordBlock := by
  funext b
  cases b <;> simp [thueMorseSubst_def, TauCeti.UniformMorphism.wordBlock_def, List.finRange_succ]

/-- `morphFixedPoint thueMorseSubst false` coincides with `TauCeti.thueMorse`. -/
theorem morphFixedPoint_thueMorseSubst :
    morphFixedPoint thueMorseSubst false = TauCeti.thueMorse := by
  rw [thueMorseSubst_eq_wordBlock,
    morphFixedPoint_wordBlock TauCeti.thueMorseMorphism (by decide : 2 ≤ 2)
      TauCeti.isProlongable_thueMorseMorphism,
    TauCeti.fixedPoint_thueMorseMorphism]

/-- Boolean negation is equivariant for `thueMorseSubst`. -/
theorem isEquivariantSubst_not_thueMorseSubst :
    IsEquivariantSubst (! ·) thueMorseSubst thueMorseSubst := by intro b; cases b <;> rfl

/-- The length-`8` prefix of `morphFixedPoint thueMorseSubst false`. -/
theorem infPrefix_morphFixedPoint_thueMorseSubst_three :
    infPrefix (morphFixedPoint thueMorseSubst false) 8 =
      [false, true, true, false, true, false, false, true] := by
  have hpow := infPrefix_morphFixedPoint_pow (f := thueMorseSubst) (a := false)
    isUniformSubst_thueMorseSubst (by decide : 2 ≤ 2) ⟨[true], rfl⟩ 3
  rw [show (2 : ℕ) ^ 3 = 8 from rfl] at hpow; rw [hpow]; decide

/-- Starting `thueMorseSubst` at `true` yields `(! ·) ∘ morphFixedPoint thueMorseSubst false`. -/
theorem morphFixedPoint_thueMorseSubst_true :
    morphFixedPoint thueMorseSubst true = (! ·) ∘ morphFixedPoint thueMorseSubst false := by
  simpa using morphFixedPoint_comp isEquivariantSubst_not_thueMorseSubst false

/-- Each letter occurs `w.length` times in `subst thueMorseSubst w`. -/
theorem count_thueMorseSubst (w : List Bool) (b : Bool) :
    (subst thueMorseSubst w).count b = w.length := by
  rw [count_subst]; induction w with
  | nil => simp | cons x _ ih => cases x <;> cases b <;> simp [ih, Nat.add_comm]

/-- `[false, true, true, false]` is a factor of `morphFixedPoint thueMorseSubst false`. -/
example : IsFactorOfInf [false, true, true, false] (morphFixedPoint thueMorseSubst false) := by
  rw [isFactorOfInf_morphFixedPoint_iff isUniformSubst_thueMorseSubst (by decide : 2 ≤ 2)
    (ha := ⟨[true], rfl⟩)]; exact ⟨2, infix_rfl⟩

/-- Concrete slice preimage witness for `thueMorseSubst`. -/
example : infSlice (morphFixedPoint thueMorseSubst false) 1 4 <:+:
    subst thueMorseSubst (infSlice (morphFixedPoint thueMorseSubst false) 0 3) := by
  simpa only [show (1 : ℕ) / 2 = 0 from rfl, show (1 + 4 + 2 - 1) / 2 - 0 = 3 from rfl] using
    (infSlice_morphFixedPoint_infix_subst isUniformSubst_thueMorseSubst (by decide : 2 ≤ 2)
      ⟨[true], rfl⟩ 1 4).1

/-- A `3`-uniform cyclic substitution on `Fin 3`:
`0 ↦ [0, 1, 2]`, `1 ↦ [1, 2, 0]`, `2 ↦ [2, 0, 1]`. -/
@[expose] def ternaryCyclicSubst (x : Fin 3) : List (Fin 3) := [x, x + 1, x + 2]

lemma ternaryCyclicSubst_def (x : Fin 3) : ternaryCyclicSubst x = [x, x + 1, x + 2] := rfl

@[simp, grind =] lemma ternaryCyclicSubst_zero : ternaryCyclicSubst 0 = [0, 1, 2] := rfl

@[simp, grind =] lemma ternaryCyclicSubst_one : ternaryCyclicSubst 1 = [1, 2, 0] := rfl

@[simp, grind =] lemma ternaryCyclicSubst_two : ternaryCyclicSubst 2 = [2, 0, 1] := rfl

/-- `ternaryCyclicSubst` is `3`-uniform. -/
theorem isUniformSubst_ternaryCyclicSubst : IsUniformSubst 3 ternaryCyclicSubst := fun _ ↦ rfl

/-- Cyclic shift `(· + 1)` on `Fin 3` is equivariant for `ternaryCyclicSubst`. -/
theorem isEquivariantSubst_succ_ternaryCyclicSubst :
    IsEquivariantSubst (· + 1) ternaryCyclicSubst ternaryCyclicSubst := by
  intro x; fin_cases x <;> decide

/-- The length-`9` prefix of `morphFixedPoint ternaryCyclicSubst 0`. -/
theorem infPrefix_morphFixedPoint_ternaryCyclicSubst_two :
    infPrefix (morphFixedPoint ternaryCyclicSubst 0) 9 = [0, 1, 2, 1, 2, 0, 2, 0, 1] := by
  have hpow := infPrefix_morphFixedPoint_pow (f := ternaryCyclicSubst) (a := 0)
    isUniformSubst_ternaryCyclicSubst (by decide : 2 ≤ 3) ⟨[1, 2], rfl⟩ 2
  rw [show (3 : ℕ) ^ 2 = 9 from rfl] at hpow; rw [hpow]; decide

/-- Starting `ternaryCyclicSubst` at `1` shifts the fixed point starting at `0` by `+ 1`. -/
theorem morphFixedPoint_ternaryCyclicSubst_one :
    morphFixedPoint ternaryCyclicSubst 1 = (· + 1) ∘ morphFixedPoint ternaryCyclicSubst 0 := by
  simpa using morphFixedPoint_comp isEquivariantSubst_succ_ternaryCyclicSubst 0

/-- Every letter `c : Fin 3` occurs `w.length` times in `subst ternaryCyclicSubst w`. -/
theorem count_ternaryCyclicSubst (w : List (Fin 3)) (c : Fin 3) :
    (subst ternaryCyclicSubst w).count c = w.length := by
  rw [count_subst]; induction w with
  | nil => simp
  | cons x _ ih => rw [map_cons, sum_cons, ih]; fin_cases x <;> fin_cases c <;> simp [Nat.add_comm]

/-- `[1, 2, 0, 2]` is a factor of `morphFixedPoint ternaryCyclicSubst 0`. -/
example : IsFactorOfInf ([1, 2, 0, 2] : List (Fin 3)) (morphFixedPoint ternaryCyclicSubst 0) := by
  rw [isFactorOfInf_morphFixedPoint_iff isUniformSubst_ternaryCyclicSubst (by decide : 2 ≤ 3)
    (ha := ⟨[1, 2], rfl⟩)]; exact ⟨2, [0, 1, 2], [0, 1], rfl⟩

/-- Non-uniformity benchmark witness: the Fibonacci substitution is not `2`-uniform. -/
theorem not_isUniformSubst_fibonacci :
    ¬ IsUniformSubst 2 (fun b : Bool ↦ if b then [false] else [false, true]) := by
  intro h; have h1 := h true; simp at h1

/-- Non-uniformity sharpness witness: `thueMorseSubst` is not `3`-uniform. -/
theorem not_isUniformSubst_three_thueMorse : ¬ IsUniformSubst 3 thueMorseSubst := by
  intro h; have h0 := h false; simp at h0
end UniformMorphismWitnesses
end List
