module

public import PaperLib.LinearAlgebra.TensorAlgebra.Shuffle
public import PaperLib.RingTheory.WordSeries.Calculus

/-!
# Shuffle Algebra on Noncommutative Word Series

Shuffle product `f ⧢ g` on `TauCeti.WordSeries ι R`, commutative algebra wrapper
`ShuffleWordSeries ι R`, shuffle powers, geometric shuffle inversion, `Pi`-valued product
isomorphism, and concrete witnesses on `Fin 2` over `ℤ`.

## Main declarations

- `List.unshuffleSplits`, `List.unshuffleSplits_nil`, `List.unshuffleSplits_cons`,
  `List.length_add_length_of_mem_unshuffleSplits`, `List.unshuffleSplits_perm_swap`,
  `List.count_unshuffleSplits_eq_count_shuffleWords`.
- `TauCeti.WordSeries.shuffleMul`, `TauCeti.WordSeries.coeff_shuffleMul`,
  `TauCeti.WordSeries.shuffleMul_comm`, `TauCeti.WordSeries.shuffleMul_assoc`,
  `TauCeti.WordSeries.constantCoeff_shuffleMul`, `TauCeti.WordSeries.shuffleMul_mem_filtration`,
  `TauCeti.WordSeries.coeff_monomial_shuffleMul_monomial`,
  `TauCeti.WordSeries.coeff_of_mul_shuffleMul`, `TauCeti.WordSeries.X_mul_shuffleMul_X_mul`,
  `TauCeti.WordSeries.X_mul_shuffleMul_C`, `TauCeti.WordSeries.C_shuffleMul_X_mul`.
- `TauCeti.WordSeries.ShuffleWordSeries`, `TauCeti.WordSeries.toShuffle`,
  `TauCeti.WordSeries.shuffleConstantCoeff`, `TauCeti.WordSeries.shuffleFiltration`,
  `TauCeti.WordSeries.shufflePow`.
- `TauCeti.WordSeries.shInvOneSub`, `TauCeti.WordSeries.shInvUnit`, `TauCeti.WordSeries.shInv`,
  `TauCeti.WordSeries.shuffleMul_shInv_self`, `TauCeti.WordSeries.shInv_shuffleMul_self`,
  `TauCeti.WordSeries.constantCoeff_shInv`, `TauCeti.WordSeries.shInv_shInv`,
  `TauCeti.WordSeries.shInv_shuffleMul`, `TauCeti.WordSeries.isUnit_toShuffle_iff`.
- `TauCeti.WordSeries.piShuffleEquiv`, `TauCeti.WordSeries.coeff_shuffleMul_pi`,
  `TauCeti.WordSeries.isUnit_toShuffle_pi_iff`, `TauCeti.WordSeries.mk_coeff_shInv_pi`,
  `TauCeti.WordSeries.coeff_shInv_pi`.
- `TauCeti.WordSeries.X_zero_shuffleMul_X_one`, `TauCeti.WordSeries.X_zero_shuffleMul_X_one_ne_mul`,
  `TauCeti.WordSeries.shInvOneSub_X_zero_coeff_zero_zero`.

## References

* G. S. Venkatesh, *A Formal Power Series Approach to Multiplicative Dynamic and Static Output
  Feedback*, arXiv:2207.08300 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

/-! ### Unshuffle Splittings on Words -/

section UnshuffleSplits

variable {α : Type*}

/-- All ordered complementary subsequence splittings `(u, v)` of a word `w : List α`,
counting multiplicity. -/
def unshuffleSplits : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: w => (unshuffleSplits w).map (fun p ↦ (a :: p.1, p.2)) ++
      (unshuffleSplits w).map (fun p ↦ (p.1, a :: p.2))

/-- Unshuffle splittings of the empty word. -/
@[simp, grind =] lemma unshuffleSplits_nil : unshuffleSplits ([] : List α) = [([], [])] := rfl

/-- Recursive step for `unshuffleSplits` on a non-empty word `a :: w`. -/
@[simp, grind =] lemma unshuffleSplits_cons (a : α) (w : List α) :
    unshuffleSplits (a :: w) = (unshuffleSplits w).map (fun p ↦ (a :: p.1, p.2)) ++
      (unshuffleSplits w).map (fun p ↦ (p.1, a :: p.2)) := rfl

/-- Every unshuffle splitting `(u, v)` of `w` satisfies `u.length + v.length = w.length`. -/
theorem length_add_length_of_mem_unshuffleSplits {w u v : List α}
    (h : (u, v) ∈ unshuffleSplits w) : u.length + v.length = w.length := by
  induction w generalizing u v with
  | nil => simp only [unshuffleSplits_nil, mem_singleton, Prod.mk.injEq] at h; simp [h]
  | cons a w ih =>
    simp only [unshuffleSplits_cons, mem_append, mem_map] at h
    rcases h with ⟨⟨u', v'⟩, hmem, hp⟩ | ⟨⟨u', v'⟩, hmem, hp⟩ <;>
      · injection hp with hu hv; subst hu hv; have hlen := ih hmem; simp only [length_cons]; omega

/-- Swapping the two components of `unshuffleSplits w` yields a permutation of
`unshuffleSplits w`. -/
theorem unshuffleSplits_perm_swap (w : List α) :
    ((unshuffleSplits w).map Prod.swap).Perm (unshuffleSplits w) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [unshuffleSplits_cons, map_append, map_map, Function.comp_def, Prod.swap]
    have h1 : (unshuffleSplits w).map (fun p ↦ (p.2, a :: p.1)) =
        ((unshuffleSplits w).map Prod.swap).map (fun p ↦ (p.1, a :: p.2)) := by
      simp [map_map, Function.comp_def]
    have h2 : (unshuffleSplits w).map (fun p ↦ (a :: p.2, p.1)) =
        ((unshuffleSplits w).map Prod.swap).map (fun p ↦ (a :: p.1, p.2)) := by
      simp [map_map, Function.comp_def]
    rw [h1, h2]; exact ((ih.map _).append (ih.map _)).trans perm_append_comm

private lemma count_map_cons_fst [DecidableEq α] (L : List (List α × List α)) (a : α)
    (u v : List α) :
    (L.map (fun p ↦ (a :: p.1, p.2))).count (u, v) =
      match u with | [] => 0 | x :: u' => if x = a then L.count (u', v) else 0 := by
  induction L with
  | nil => cases u <;> simp
  | cons p L ih =>
    rw [map_cons, count_cons, ih]; cases u with
    | nil => simp
    | cons x u' =>
      dsimp only; rw [count_cons]; by_cases hx : x = a
      · subst hx; simp only [↓reduceIte, beq_iff_eq, Prod.mk.injEq, cons.injEq, true_and]
        by_cases hp1 : p.1 = u' <;> by_cases hp2 : p.2 = v <;> simp [Prod.ext_iff, hp1, hp2]
      · simp [hx, Ne.symm hx]

private lemma count_map_cons_snd [DecidableEq α] (L : List (List α × List α)) (a : α)
    (u v : List α) :
    (L.map (fun p ↦ (p.1, a :: p.2))).count (u, v) =
      match v with | [] => 0 | y :: v' => if y = a then L.count (u, v') else 0 := by
  induction L with
  | nil => cases v <;> simp
  | cons p L ih =>
    rw [map_cons, count_cons, ih]; cases v with
    | nil => simp
    | cons y v' =>
      dsimp only; rw [count_cons]; by_cases hy : y = a
      · subst hy; simp only [↓reduceIte, beq_iff_eq, Prod.mk.injEq, cons.injEq, true_and]
        by_cases hp1 : p.1 = u <;> by_cases hp2 : p.2 = v' <;> simp [Prod.ext_iff, hp1, hp2]
      · simp [hy, Ne.symm hy]

private lemma count_map_cons_word [DecidableEq α] (L : List (List α)) (x a : α) (w : List α) :
    (L.map (x :: ·)).count (a :: w) = if x = a then L.count w else 0 := by
  induction L with
  | nil => simp
  | cons z L ih =>
    rw [map_cons, count_cons, ih, count_cons]
    by_cases hx : x = a
    · subst hx; simp only [↓reduceIte, beq_iff_eq, cons.injEq, true_and]
    · simp [hx]

/-- Multiplicity equivalence between unshuffle splittings and word shuffles: the count of `(u, v)`
in `unshuffleSplits w` equals the count of `w` in `shuffleWords u v`. -/
theorem count_unshuffleSplits_eq_count_shuffleWords [DecidableEq α] (w u v : List α) :
    (unshuffleSplits w).count (u, v) = (shuffleWords u v).count w := by
  induction w generalizing u v with
  | nil =>
    cases u with
    | nil => cases v with | nil => simp | cons y v' => simp [shuffleWords_nil_left]
    | cons x u' =>
      have hnot : ([] : List α) ∉ shuffleWords (x :: u') v := fun hmem ↦ by
        have hlen := length_mem_shuffleWords hmem
        simp only [length_nil, length_cons] at hlen; omega
      rw [count_eq_zero.mpr hnot]; simp
  | cons a w ih =>
    rw [unshuffleSplits_cons, count_append, count_map_cons_fst, count_map_cons_snd]
    cases u with
    | nil =>
      cases v with
      | nil => simp
      | cons y v' =>
        rw [shuffleWords_nil_left, count_singleton]
        simp only [Nat.zero_add, beq_iff_eq, cons.injEq]
        by_cases hy : y = a
        · subst hy; rw [ite_eq_left rfl, ih [] v', shuffleWords_nil_left, count_singleton]
          simp [beq_iff_eq]
        · simp [hy]
    | cons x u' =>
      cases v with
      | nil =>
        rw [shuffleWords_nil_right, count_singleton]
        simp only [Nat.add_zero, beq_iff_eq, cons.injEq]
        by_cases hx : x = a
        · subst hx; rw [ite_eq_left rfl, ih u' [], shuffleWords_nil_right, count_singleton]
          simp [beq_iff_eq]
        · simp [hx]
      | cons y v' =>
        dsimp only; rw [shuffleWords_cons_cons, count_append, count_map_cons_word,
          count_map_cons_word, ih u' (y :: v'), ih (x :: u') v']

private def unshuffleSplits3 : List α → List (List α × List α × List α)
  | [] => [([], [], [])]
  | a :: w => (unshuffleSplits3 w).map (fun t ↦ (a :: t.1, t.2.1, t.2.2)) ++
      (unshuffleSplits3 w).map (fun t ↦ (t.1, a :: t.2.1, t.2.2)) ++
        (unshuffleSplits3 w).map (fun t ↦ (t.1, t.2.1, a :: t.2.2))

private lemma sum_map_unshuffleSplits_left {M : Type*} [AddCommMonoid M]
    (w : List α) (φ : List α → List α → List α → M) :
    ((unshuffleSplits w).map fun p ↦ ((unshuffleSplits p.1).map fun q ↦ φ q.1 q.2 p.2).sum).sum =
      ((unshuffleSplits3 w).map fun t ↦ φ t.1 t.2.1 t.2.2).sum := by
  induction w generalizing φ with
  | nil => simp [unshuffleSplits3]
  | cons a w ih =>
    simp only [unshuffleSplits_cons, unshuffleSplits3, map_append, sum_append, map_map,
      Function.comp_def, sum_map_add, add_assoc]
    rw [ih (fun u v z ↦ φ (a :: u) v z), ih (fun u v z ↦ φ u (a :: v) z),
      ih (fun u v z ↦ φ u v (a :: z)), ← add_assoc]

private lemma sum_map_unshuffleSplits_right {M : Type*} [AddCommMonoid M]
    (w : List α) (φ : List α → List α → List α → M) :
    ((unshuffleSplits w).map fun p ↦ ((unshuffleSplits p.2).map fun q ↦ φ p.1 q.1 q.2).sum).sum =
      ((unshuffleSplits3 w).map fun t ↦ φ t.1 t.2.1 t.2.2).sum := by
  induction w generalizing φ with
  | nil => simp [unshuffleSplits3]
  | cons a w ih =>
    simp only [unshuffleSplits_cons, unshuffleSplits3, map_append, sum_append, map_map,
      Function.comp_def, sum_map_add, add_assoc]
    rw [ih (fun u v z ↦ φ (a :: u) v z), ih (fun u v z ↦ φ u (a :: v) z),
      ih (fun u v z ↦ φ u v (a :: z)), ← add_assoc]

private lemma sum_map_unshuffleSplits_ite_nil_left {M : Type*} [AddCommMonoid M]
    (w : List α) (φ : List α → M) :
    ((unshuffleSplits w).map fun p ↦ if p.1 = [] then φ p.2 else 0).sum = φ w := by
  induction w generalizing φ with
  | nil => simp
  | cons a w ih =>
    simp only [unshuffleSplits_cons, map_append, sum_append, map_map, Function.comp_def]
    have h0 : ((unshuffleSplits w).map fun x ↦
        if a :: x.1 = [] then φ x.2 else (0 : M)).sum = 0 :=
      sum_eq_zero fun y hy ↦ by obtain ⟨x, _, rfl⟩ := mem_map.mp hy; simp
    rw [h0, zero_add, ih (fun v ↦ φ (a :: v))]

private lemma sum_map_ite_eq_mul {β M : Type*} [DecidableEq β] [BEq β] [LawfulBEq β]
    [Semiring M] (L : List β) (x : β) (c : M) :
    (L.map fun y ↦ if y = x then c else 0).sum = (L.count x : M) * c := by
  induction L with
  | nil => simp
  | cons y L ih =>
    rw [map_cons, sum_cons, count_cons, ih]
    by_cases hy : y = x
    · subst hy; simp [add_mul, add_comm]
    · simp [hy]

private lemma sum_map_finset_sum {β γ M : Type*} [AddCommMonoid M]
    (L : List β) (s : Finset γ) (φ : β → γ → M) :
    (L.map fun p ↦ ∑ k ∈ s, φ p k).sum = ∑ k ∈ s, (L.map fun p ↦ φ p k).sum := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, sum_map_add, ih]

private lemma sum_map_neg_aux {β M : Type*} [AddCommGroup M] (L : List β) (φ : β → M) :
    (L.map fun x ↦ -φ x).sum = -(L.map φ).sum := by
  induction L with | nil => simp | cons x L ih => simp [ih, add_comm]

private lemma sum_apply_aux {β κ M : Type*} [AddCommMonoid M]
    (L : List β) (φ : β → κ → M) (k : κ) :
    (L.map φ).sum k = (L.map fun x ↦ φ x k).sum := by
  induction L with | nil => simp | cons x L ih => simp [ih]

end UnshuffleSplits
end List

noncomputable section

namespace TauCeti.WordSeries

/-! ### Shuffle Product and Algebraic Laws -/

section ShuffleMul
variable {ι R : Type*}

private lemma coeff_of_mul_X_mul [Semiring R] [DecidableEq ι] (a i : ι) (v : FreeMonoid ι)
    (h : WordSeries ι R) :
    coeff (FreeMonoid.of a * v) (X i * h) = if a = i then coeff v h else 0 := by
  have hX : (X i : WordSeries ι R) = monomial (FreeMonoid.of i) 1 := by ext w; simp
  by_cases ha : a = i
  · subst ha; rw [ite_eq_left rfl, hX, coeff_monomial_mul, one_mul]
  · rw [ite_eq_right ha, coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    by_cases hp1 : p.1 = FreeMonoid.of i
    · exfalso; have hlist := congrArg FreeMonoid.toList (Finset.mem_mulAntidiagonal.mp hp)
      simp only [hp1, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
        List.nil_append, List.cons.injEq] at hlist; exact ha hlist.1.symm
    · simp [coeff_X, hp1]

section CommSemiring
variable [CommSemiring R]

/-- The shuffle product `f ⧢ g` on noncommutative word series `WordSeries ι R`. -/
def shuffleMul (f g : WordSeries ι R) : WordSeries ι R :=
  mk fun w ↦ ((List.unshuffleSplits w.toList).map
    (fun p ↦ coeff (FreeMonoid.ofList p.1) f * coeff (FreeMonoid.ofList p.2) g)).sum
/-- Scoped infix notation `⧢` for `TauCeti.WordSeries.shuffleMul`. -/
scoped infixl:70 " ⧢ " => shuffleMul
/-- Definitional formula for the shuffle product `f ⧢ g`. -/
theorem shuffleMul_def (f g : WordSeries ι R) :
    f ⧢ g = mk fun w ↦ ((List.unshuffleSplits w.toList).map
      (fun p ↦ coeff (FreeMonoid.ofList p.1) f * coeff (FreeMonoid.ofList p.2) g)).sum := rfl

/-- Coefficient extraction formula for the shuffle product `f ⧢ g`. -/
@[simp, grind =] theorem coeff_shuffleMul (f g : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (f ⧢ g) = ((List.unshuffleSplits w.toList).map
      (fun p ↦ coeff (FreeMonoid.ofList p.1) f * coeff (FreeMonoid.ofList p.2) g)).sum := by
  rw [shuffleMul_def, coeff_mk]

/-- Commutativity of the shuffle product over a commutative semiring `R`. -/
theorem shuffleMul_comm (f g : WordSeries ι R) : f ⧢ g = g ⧢ f := by
  ext w; rw [coeff_shuffleMul, coeff_shuffleMul,
    ← ((List.unshuffleSplits_perm_swap w.toList).map _).sum_eq, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun p _ ↦ mul_comm _ _)

/-- Associativity of the shuffle product. -/
theorem shuffleMul_assoc (f g h : WordSeries ι R) : (f ⧢ g) ⧢ h = f ⧢ (g ⧢ h) := by
  ext w; rw [coeff_shuffleMul, coeff_shuffleMul]
  have hl : (List.unshuffleSplits w.toList).map (fun p ↦
      coeff (FreeMonoid.ofList p.1) (f ⧢ g) * coeff (FreeMonoid.ofList p.2) h) =
      (List.unshuffleSplits w.toList).map (fun p ↦ ((List.unshuffleSplits p.1).map (fun q ↦
        coeff (FreeMonoid.ofList q.1) f * coeff (FreeMonoid.ofList q.2) g *
          coeff (FreeMonoid.ofList p.2) h)).sum) :=
    List.map_congr_left fun p _ ↦ by
      rw [coeff_shuffleMul, FreeMonoid.toList_ofList, ← List.sum_map_mul_right]
  have hr : (List.unshuffleSplits w.toList).map (fun p ↦
      coeff (FreeMonoid.ofList p.1) f * coeff (FreeMonoid.ofList p.2) (g ⧢ h)) =
      (List.unshuffleSplits w.toList).map (fun p ↦ ((List.unshuffleSplits p.2).map (fun q ↦
        coeff (FreeMonoid.ofList p.1) f *
          (coeff (FreeMonoid.ofList q.1) g * coeff (FreeMonoid.ofList q.2) h))).sum) :=
    List.map_congr_left fun p _ ↦ by
      rw [coeff_shuffleMul, FreeMonoid.toList_ofList, ← List.sum_map_mul_left]
  rw [hl, hr, List.sum_map_unshuffleSplits_left w.toList (fun u v z ↦
    coeff (FreeMonoid.ofList u) f * coeff (FreeMonoid.ofList v) g * coeff (FreeMonoid.ofList z) h),
    List.sum_map_unshuffleSplits_right w.toList (fun u v z ↦ coeff (FreeMonoid.ofList u) f *
      (coeff (FreeMonoid.ofList v) g * coeff (FreeMonoid.ofList z) h))]
  exact congrArg List.sum (List.map_congr_left fun t _ ↦ mul_assoc _ _ _)

/-- Left multiplicative identity for the shuffle product: `1 ⧢ f = f`. -/
theorem one_shuffleMul (f : WordSeries ι R) : 1 ⧢ f = f := by
  classical
  ext w; rw [coeff_shuffleMul]
  have hmap : (List.unshuffleSplits w.toList).map (fun p ↦
      coeff (FreeMonoid.ofList p.1) (1 : WordSeries ι R) * coeff (FreeMonoid.ofList p.2) f) =
      (List.unshuffleSplits w.toList).map (fun p ↦
        if p.1 = [] then coeff (FreeMonoid.ofList p.2) f else 0) :=
    List.map_congr_left fun p _ ↦ by
      have h1 : FreeMonoid.ofList p.1 = (1 : FreeMonoid ι) ↔ p.1 = [] :=
        ⟨fun h ↦ by simpa using congrArg FreeMonoid.toList h, fun h ↦ by rw [h]; rfl⟩
      rw [coeff_one, h1]; split_ifs <;> simp
  rw [hmap]; simpa using List.sum_map_unshuffleSplits_ite_nil_left w.toList
    (fun v ↦ coeff (FreeMonoid.ofList v) f)

/-- Right multiplicative identity for the shuffle product: `f ⧢ 1 = f`. -/
theorem shuffleMul_one (f : WordSeries ι R) : f ⧢ 1 = f := by rw [shuffleMul_comm, one_shuffleMul]

/-- Left absorption by zero: `0 ⧢ f = 0`. -/
theorem zero_shuffleMul (f : WordSeries ι R) : 0 ⧢ f = 0 := by ext w; simp

/-- Right absorption by zero: `f ⧢ 0 = 0`. -/
theorem shuffleMul_zero (f : WordSeries ι R) : f ⧢ 0 = 0 := by ext w; simp

/-- Left distributivity of the shuffle product over addition. -/
theorem add_shuffleMul (f g h : WordSeries ι R) : (f + g) ⧢ h = f ⧢ h + g ⧢ h := by
  ext w; simp only [coeff_shuffleMul, coeff_add, add_mul, List.sum_map_add]

/-- Right distributivity of the shuffle product over addition. -/
theorem shuffleMul_add (f g h : WordSeries ι R) : f ⧢ (g + h) = f ⧢ g + f ⧢ h := by
  ext w; simp only [coeff_shuffleMul, coeff_add, mul_add, List.sum_map_add]

/-- Left compatibility of the shuffle product with scalar multiplication. -/
theorem smul_shuffleMul (r : R) (f g : WordSeries ι R) : (r • f) ⧢ g = r • (f ⧢ g) := by
  ext w; simp only [coeff_shuffleMul, coeff_smul, smul_eq_mul, mul_assoc, List.sum_map_mul_left]

/-- Right compatibility of the shuffle product with scalar multiplication. -/
theorem shuffleMul_smul (r : R) (f g : WordSeries ι R) : f ⧢ (r • g) = r • (f ⧢ g) := by
  rw [shuffleMul_comm, smul_shuffleMul, shuffleMul_comm]

/-- Left shuffle multiplication by `C r` equals scalar multiplication `r • f`. -/
theorem C_shuffleMul (r : R) (f : WordSeries ι R) : C r ⧢ f = r • f := by
  have hC : (C r : WordSeries ι R) = r • 1 := by
    rw [← algebraMap_eq_C, Algebra.algebraMap_eq_smul_one]
  rw [hC, smul_shuffleMul, one_shuffleMul]

/-- Right shuffle multiplication by `C r` equals scalar multiplication `r • f`. -/
theorem shuffleMul_C (r : R) (f : WordSeries ι R) : f ⧢ C r = r • f := by
  rw [shuffleMul_comm, C_shuffleMul]

/-- The constant coefficient homomorphism is multiplicative for the shuffle product. -/
@[simp, grind =] theorem constantCoeff_shuffleMul (f g : WordSeries ι R) :
    constantCoeff (f ⧢ g) = constantCoeff f * constantCoeff g := by simp [constantCoeff_apply]

/-- The shuffle product adds degree filtration levels. -/
theorem shuffleMul_mem_filtration {f g : WordSeries ι R} {m n : ℕ}
    (hf : f ∈ filtration m) (hg : g ∈ filtration n) : f ⧢ g ∈ filtration (m + n) := by
  rw [mem_filtration] at hf hg ⊢; intro w hw; rw [coeff_shuffleMul]
  refine List.sum_eq_zero fun x hx ↦ ?_; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  have hlen := List.length_add_length_of_mem_unshuffleSplits hp
  by_cases h1 : p.1.length < m
  · simp [hf (FreeMonoid.ofList p.1) (by simpa using h1)]
  · simp [hg (FreeMonoid.ofList p.2) (by simpa using (by omega : p.2.length < n))]

/-- Coefficient of a word `w` in the shuffle product of two monomials equals the shuffle-word
multiplicity of `w` in `u ⧢ v` times `a * b`. -/
theorem coeff_monomial_shuffleMul_monomial [DecidableEq ι] (u v w : FreeMonoid ι) (a b : R) :
    coeff w (monomial u a ⧢ monomial v b) =
      ((List.shuffleWords u.toList v.toList).count w.toList : R) * (a * b) := by
  rw [coeff_shuffleMul]
  have hmap : (List.unshuffleSplits w.toList).map (fun p ↦
      coeff (FreeMonoid.ofList p.1) (monomial u a) *
        coeff (FreeMonoid.ofList p.2) (monomial v b)) =
      (List.unshuffleSplits w.toList).map (fun p ↦
        if p = (u.toList, v.toList) then a * b else 0) :=
    List.map_congr_left fun p _ ↦ by
      have h1 : FreeMonoid.ofList p.1 = u ↔ p.1 = u.toList :=
        ⟨fun h ↦ by simpa using congrArg FreeMonoid.toList h, fun h ↦ FreeMonoid.ext (by simp [h])⟩
      have h2 : FreeMonoid.ofList p.2 = v ↔ p.2 = v.toList :=
        ⟨fun h ↦ by simpa using congrArg FreeMonoid.toList h, fun h ↦ FreeMonoid.ext (by simp [h])⟩
      rw [coeff_monomial, coeff_monomial, h1, h2]
      by_cases hp1 : p.1 = u.toList <;> by_cases hp2 : p.2 = v.toList <;>
        simp [Prod.ext_iff, hp1, hp2]
  rw [hmap, List.sum_map_ite_eq_mul, List.count_unshuffleSplits_eq_count_shuffleWords]

/-- Left-cons expansion of `coeff (FreeMonoid.of a * w) (f ⧢ g)` into two unshuffle sums. -/
theorem coeff_of_mul_shuffleMul (a : ι) (w : FreeMonoid ι) (f g : WordSeries ι R) :
    coeff (FreeMonoid.of a * w) (f ⧢ g) =
      ((List.unshuffleSplits w.toList).map (fun p ↦
        coeff (FreeMonoid.of a * FreeMonoid.ofList p.1) f * coeff (FreeMonoid.ofList p.2) g)).sum +
      ((List.unshuffleSplits w.toList).map (fun p ↦
        coeff (FreeMonoid.ofList p.1) f *
          coeff (FreeMonoid.of a * FreeMonoid.ofList p.2) g)).sum := by
  rw [coeff_shuffleMul, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.unshuffleSplits_cons, List.map_append, List.sum_append, List.map_map, List.map_map]
  simp only [Function.comp_def, FreeMonoid.ofList_cons]

/-- Recursive left-letter shuffle identity:
`(X i * f) ⧢ (X j * g) = X i * (f ⧢ (X j * g)) + X j * ((X i * f) ⧢ g)`. -/
theorem X_mul_shuffleMul_X_mul (i j : ι) (f g : WordSeries ι R) :
    (X i * f) ⧢ (X j * g) = X i * (f ⧢ (X j * g)) + X j * ((X i * f) ⧢ g) := by
  classical
  ext w; cases hl : w.toList with
  | nil => have hw : w = 1 := FreeMonoid.ext hl; subst hw; simp [← constantCoeff_apply]
  | cons a l =>
    have hw : w = FreeMonoid.of a * FreeMonoid.ofList l := FreeMonoid.ext (by simp [hl])
    subst hw; rw [coeff_of_mul_shuffleMul, coeff_add, coeff_of_mul_X_mul, coeff_of_mul_X_mul]
    have h1 : ((List.unshuffleSplits (FreeMonoid.ofList l).toList).map (fun p ↦
        coeff (FreeMonoid.of a * FreeMonoid.ofList p.1) (X i * f) *
          coeff (FreeMonoid.ofList p.2) (X j * g))).sum =
        if a = i then coeff (FreeMonoid.ofList l) (f ⧢ (X j * g)) else 0 := by
      simp_rw [coeff_of_mul_X_mul]; by_cases hai : a = i <;> simp [hai, coeff_shuffleMul]
    have h2 : ((List.unshuffleSplits (FreeMonoid.ofList l).toList).map (fun p ↦
        coeff (FreeMonoid.ofList p.1) (X i * f) *
          coeff (FreeMonoid.of a * FreeMonoid.ofList p.2) (X j * g))).sum =
        if a = j then coeff (FreeMonoid.ofList l) ((X i * f) ⧢ g) else 0 := by
      simp_rw [coeff_of_mul_X_mul]; by_cases haj : a = j <;> simp [haj, coeff_shuffleMul]
    rw [h1, h2]

/-- Right-constant recursive step for left-letter products under shuffle multiplication. -/
theorem X_mul_shuffleMul_C (i : ι) (f : WordSeries ι R) (r : R) :
    (X i * f) ⧢ C r = X i * (f ⧢ C r) := by rw [shuffleMul_C, shuffleMul_C, mul_smul_comm]

/-- Left-constant recursive step for left-letter products under shuffle multiplication. -/
theorem C_shuffleMul_X_mul (r : R) (j : ι) (g : WordSeries ι R) :
    C r ⧢ (X j * g) = X j * (C r ⧢ g) := by rw [C_shuffleMul, C_shuffleMul, mul_smul_comm]

end CommSemiring

section CommRing
variable [CommRing R]

/-- Left negation law for the shuffle product. -/
theorem neg_shuffleMul (f g : WordSeries ι R) : (-f) ⧢ g = -(f ⧢ g) := by
  ext w; simp only [coeff_shuffleMul, coeff_neg, neg_mul, List.sum_map_neg_aux]

/-- Right negation law for the shuffle product. -/
theorem shuffleMul_neg (f g : WordSeries ι R) : f ⧢ (-g) = -(f ⧢ g) := by
  ext w; simp only [coeff_shuffleMul, coeff_neg, mul_neg, List.sum_map_neg_aux]

/-- Left subtraction distributivity for the shuffle product. -/
theorem sub_shuffleMul (f g h : WordSeries ι R) : (f - g) ⧢ h = f ⧢ h - g ⧢ h := by
  rw [sub_eq_add_neg, add_shuffleMul, neg_shuffleMul, ← sub_eq_add_neg]

/-- Right subtraction distributivity for the shuffle product. -/
theorem shuffleMul_sub (f g h : WordSeries ι R) : f ⧢ (g - h) = f ⧢ g - f ⧢ h := by
  rw [sub_eq_add_neg, shuffleMul_add, shuffleMul_neg, ← sub_eq_add_neg]

end CommRing
end ShuffleMul

/-! ### Bundled Shuffle Algebra, Filtration, and Shuffle Powers -/

/-- Wrapper type equipping `TauCeti.WordSeries ι R` with the commutative shuffle product `⧢` as
its ring multiplication. -/
@[ext] structure ShuffleWordSeries (ι R : Type*) where mk ::
  /-- Unwrap an element of `ShuffleWordSeries ι R` back to `WordSeries ι R`. -/
  ofShuffle : WordSeries ι R

section ShuffleWordSeriesAlgebra
variable {ι R : Type*}

/-- Pointwise zero on `ShuffleWordSeries ι R`. -/
instance [Zero R] : Zero (ShuffleWordSeries ι R) := ⟨⟨0⟩⟩

/-- Pointwise addition on `ShuffleWordSeries ι R`. -/
instance [AddCommMonoid R] : Add (ShuffleWordSeries ι R) :=
  ⟨fun x y ↦ ⟨x.ofShuffle + y.ofShuffle⟩⟩

/-- Pointwise negation on `ShuffleWordSeries ι R`. -/
instance [AddCommGroup R] : Neg (ShuffleWordSeries ι R) := ⟨fun x ↦ ⟨-x.ofShuffle⟩⟩

/-- Pointwise subtraction on `ShuffleWordSeries ι R`. -/
instance [AddCommGroup R] : Sub (ShuffleWordSeries ι R) :=
  ⟨fun x y ↦ ⟨x.ofShuffle - y.ofShuffle⟩⟩

/-- Coefficientwise scalar action on `ShuffleWordSeries ι R`. -/
instance {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    SMul S (ShuffleWordSeries ι R) := ⟨fun s x ↦ ⟨s • x.ofShuffle⟩⟩

/-- Nontriviality inherited from `R`. -/
instance [Nontrivial R] : Nontrivial (ShuffleWordSeries ι R) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne R
  refine ⟨⟨mk fun _ ↦ a⟩, ⟨mk fun _ ↦ b⟩, fun h ↦ hab ?_⟩
  simpa using congrArg (fun x : ShuffleWordSeries ι R ↦ coeff (1 : FreeMonoid ι) x.ofShuffle) h

/-- Additive commutative monoid structure on `ShuffleWordSeries ι R`. -/
instance [AddCommMonoid R] : AddCommMonoid (ShuffleWordSeries ι R) where
  add_assoc _ _ _ := ShuffleWordSeries.ext (add_assoc _ _ _)
  zero_add _ := ShuffleWordSeries.ext (zero_add _)
  add_zero _ := ShuffleWordSeries.ext (add_zero _)
  nsmul n x := ⟨n • x.ofShuffle⟩
  nsmul_zero _ := ShuffleWordSeries.ext (zero_nsmul _)
  nsmul_succ _ x := ShuffleWordSeries.ext (succ_nsmul x.ofShuffle _)
  add_comm _ _ := ShuffleWordSeries.ext (add_comm _ _)

/-- Additive commutative group structure on `ShuffleWordSeries ι R`. -/
instance [AddCommGroup R] : AddCommGroup (ShuffleWordSeries ι R) where
  neg_add_cancel _ := ShuffleWordSeries.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ShuffleWordSeries.ext (sub_eq_add_neg _ _)
  zsmul z x := ⟨z • x.ofShuffle⟩
  zsmul_zero' _ := ShuffleWordSeries.ext (zero_zsmul _)
  zsmul_succ' n x := ShuffleWordSeries.ext <| by
    change ((n + 1 : ℕ) : ℤ) • x.ofShuffle = (n : ℤ) • x.ofShuffle + x.ofShuffle
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul]
  zsmul_neg' n x := ShuffleWordSeries.ext <| by
    change (Int.negSucc n) • x.ofShuffle = -(((n + 1 : ℕ) : ℤ) • x.ofShuffle)
    rw [negSucc_zsmul, natCast_zsmul]

/-- Left `S`-module structure on `ShuffleWordSeries ι R`. -/
instance {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (ShuffleWordSeries ι R) where
  one_smul _ := ShuffleWordSeries.ext (one_smul _ _)
  mul_smul _ _ _ := ShuffleWordSeries.ext (mul_smul _ _ _)
  smul_zero _ := ShuffleWordSeries.ext (smul_zero _)
  smul_add _ _ _ := ShuffleWordSeries.ext (smul_add _ _ _)
  add_smul _ _ _ := ShuffleWordSeries.ext (add_smul _ _ _)
  zero_smul _ := ShuffleWordSeries.ext (zero_smul _ _)

@[simp] theorem ofShuffle_zero [Zero R] : (0 : ShuffleWordSeries ι R).ofShuffle = 0 := rfl

@[simp] theorem ofShuffle_add [AddCommMonoid R] (x y : ShuffleWordSeries ι R) :
    (x + y).ofShuffle = x.ofShuffle + y.ofShuffle := rfl

@[simp] theorem ofShuffle_neg [AddCommGroup R] (x : ShuffleWordSeries ι R) :
    (-x).ofShuffle = -x.ofShuffle := rfl

@[simp] theorem ofShuffle_sub [AddCommGroup R] (x y : ShuffleWordSeries ι R) :
    (x - y).ofShuffle = x.ofShuffle - y.ofShuffle := rfl

@[simp] theorem ofShuffle_smul {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R]
    (s : S) (x : ShuffleWordSeries ι R) : (s • x).ofShuffle = s • x.ofShuffle := rfl

/-- `R`-linear equivalence wrapping `WordSeries ι R` into `ShuffleWordSeries ι R`. -/
def toShuffle [Semiring R] : WordSeries ι R ≃ₗ[R] ShuffleWordSeries ι R where
  toFun := ShuffleWordSeries.mk
  invFun := ShuffleWordSeries.ofShuffle
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional characterization of `toShuffle`. -/
theorem toShuffle_def [Semiring R] :
    (toShuffle : WordSeries ι R ≃ₗ[R] ShuffleWordSeries ι R) =
      { toFun := ShuffleWordSeries.mk, invFun := ShuffleWordSeries.ofShuffle,
        left_inv := (toShuffle : WordSeries ι R ≃ₗ[R] ShuffleWordSeries ι R).left_inv,
        right_inv := (toShuffle : WordSeries ι R ≃ₗ[R] ShuffleWordSeries ι R).right_inv,
        map_add' := (toShuffle : WordSeries ι R ≃ₗ[R] ShuffleWordSeries ι R).map_add',
        map_smul' := (toShuffle : WordSeries ι R ≃ₗ[R] ShuffleWordSeries ι R).map_smul' } := rfl

/-- Applying `toShuffle` wraps a word series into `ShuffleWordSeries`. -/
theorem toShuffle_apply [Semiring R] (f : WordSeries ι R) :
    toShuffle f = ShuffleWordSeries.mk f := rfl

@[simp] theorem toShuffle_symm_apply [Semiring R] (x : ShuffleWordSeries ι R) :
    (toShuffle (ι := ι) (R := R)).symm x = x.ofShuffle := rfl

@[simp] theorem ofShuffle_toShuffle [Semiring R] (f : WordSeries ι R) :
    (toShuffle f).ofShuffle = f := rfl

@[simp] theorem toShuffle_ofShuffle [Semiring R] (x : ShuffleWordSeries ι R) :
    toShuffle x.ofShuffle = x := rfl

section CommSemiringInst
variable [CommSemiring R]

/-- Multiplicative identity `1` in `ShuffleWordSeries ι R`. -/
instance : One (ShuffleWordSeries ι R) := ⟨⟨1⟩⟩

/-- Shuffle multiplication on `ShuffleWordSeries ι R`. -/
instance : Mul (ShuffleWordSeries ι R) := ⟨fun x y ↦ ⟨x.ofShuffle ⧢ y.ofShuffle⟩⟩

/-- `AddMonoidWithOne` instance on `ShuffleWordSeries ι R`. -/
instance : AddMonoidWithOne (ShuffleWordSeries ι R) where
  natCast n := ⟨(n : WordSeries ι R)⟩
  natCast_zero := ShuffleWordSeries.ext Nat.cast_zero
  natCast_succ n := ShuffleWordSeries.ext (Nat.cast_succ n)

/-- Commutative semiring structure on `ShuffleWordSeries ι R` under shuffle multiplication. -/
instance : CommSemiring (ShuffleWordSeries ι R) where
  mul_assoc _ _ _ := ShuffleWordSeries.ext (shuffleMul_assoc _ _ _)
  one_mul _ := ShuffleWordSeries.ext (one_shuffleMul _)
  mul_one _ := ShuffleWordSeries.ext (shuffleMul_one _)
  zero_mul _ := ShuffleWordSeries.ext (zero_shuffleMul _)
  mul_zero _ := ShuffleWordSeries.ext (shuffleMul_zero _)
  left_distrib _ _ _ := ShuffleWordSeries.ext (shuffleMul_add _ _ _)
  right_distrib _ _ _ := ShuffleWordSeries.ext (add_shuffleMul _ _ _)
  mul_comm x y := ShuffleWordSeries.ext (shuffleMul_comm x.ofShuffle y.ofShuffle)

/-- `S`-algebra structure on `ShuffleWordSeries ι R` induced by any `[Algebra S R]`. -/
instance {S : Type*} [CommSemiring S] [Algebra S R] : Algebra S (ShuffleWordSeries ι R) where
  algebraMap :=
    { toFun := fun s ↦ ⟨C (algebraMap S R s)⟩
      map_one' := by apply ShuffleWordSeries.ext; simp; rfl
      map_mul' := fun s t ↦ ShuffleWordSeries.ext <| by
        change C (algebraMap S R (s * t)) = C (algebraMap S R s) ⧢ C (algebraMap S R t)
        rw [map_mul, map_mul, C_shuffleMul, Algebra.smul_def, algebraMap_eq_C]
      map_zero' := by apply ShuffleWordSeries.ext; simp
      map_add' := fun s t ↦ by apply ShuffleWordSeries.ext; simp }
  commutes' _ _ := mul_comm _ _
  smul_def' s x := ShuffleWordSeries.ext <| by
    change s • x.ofShuffle = C (algebraMap S R s) ⧢ x.ofShuffle
    rw [C_shuffleMul]; ext w; simp [Algebra.smul_def, algebraMap_eq_C]

@[simp] theorem ofShuffle_one : (1 : ShuffleWordSeries ι R).ofShuffle = 1 := rfl

@[simp] theorem ofShuffle_mul (x y : ShuffleWordSeries ι R) :
    (x * y).ofShuffle = x.ofShuffle ⧢ y.ofShuffle := rfl

@[simp] theorem ofShuffle_algebraMap {S : Type*} [CommSemiring S] [Algebra S R] (s : S) :
    (algebraMap S (ShuffleWordSeries ι R) s).ofShuffle = C (algebraMap S R s) := rfl

@[simp] theorem ofShuffle_natCast (n : ℕ) :
    ((n : ShuffleWordSeries ι R)).ofShuffle = (n : WordSeries ι R) := rfl

@[simp] theorem toShuffle_one : toShuffle (1 : WordSeries ι R) = 1 := rfl

@[simp] theorem toShuffle_shuffleMul (f g : WordSeries ι R) :
    toShuffle (f ⧢ g) = toShuffle f * toShuffle g := rfl

@[simp] theorem toShuffle_C (r : R) :
    toShuffle (C r : WordSeries ι R) = algebraMap R (ShuffleWordSeries ι R) r := rfl

/-- The constant coefficient as a ring homomorphism on `ShuffleWordSeries ι R`. -/
def shuffleConstantCoeff : ShuffleWordSeries ι R →+* R where
  toFun x := constantCoeff x.ofShuffle
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp

/-- Definitional formula for `shuffleConstantCoeff`. -/
theorem shuffleConstantCoeff_def (x : ShuffleWordSeries ι R) :
    shuffleConstantCoeff x = constantCoeff x.ofShuffle := rfl

@[simp, grind =] theorem shuffleConstantCoeff_apply (x : ShuffleWordSeries ι R) :
    shuffleConstantCoeff x = constantCoeff x.ofShuffle := rfl

@[simp] theorem shuffleConstantCoeff_toShuffle (f : WordSeries ι R) :
    shuffleConstantCoeff (toShuffle f) = constantCoeff f := rfl

/-- The `n`-th degree filtration ideal inside `ShuffleWordSeries ι R`. -/
def shuffleFiltration (n : ℕ) : Ideal (ShuffleWordSeries ι R) where
  carrier := {x | x.ofShuffle ∈ filtration n}
  zero_mem' := by change (0 : WordSeries ι R) ∈ filtration n; simp
  add_mem' ha hb := (filtration n).add_mem ha hb
  smul_mem' a x hx := by
    change (a * x).ofShuffle ∈ filtration n; rw [ofShuffle_mul]
    simpa only [zero_add] using
      shuffleMul_mem_filtration (show a.ofShuffle ∈ filtration 0 by simp) hx

@[simp] theorem mem_shuffleFiltration (x : ShuffleWordSeries ι R) (n : ℕ) :
    x ∈ shuffleFiltration n ↔ x.ofShuffle ∈ filtration n := Iff.rfl

/-- The shuffle filtration is antitone in the degree index. -/
theorem shuffleFiltration_antitone :
    Antitone (shuffleFiltration (ι := ι) (R := R)) := fun _ _ h _ hx ↦ filtration_antitone h hx

@[simp] theorem shuffleFiltration_zero :
    shuffleFiltration (ι := ι) (R := R) 0 = ⊤ := by ext x; simp

/-- The first shuffle filtration ideal is the kernel of `shuffleConstantCoeff`. -/
theorem shuffleFiltration_one :
    shuffleFiltration (ι := ι) (R := R) 1 = RingHom.ker shuffleConstantCoeff := by
  ext x; simp only [mem_shuffleFiltration, RingHom.mem_ker, shuffleConstantCoeff_apply,
    filtration_one]

/-- The `n`-th shuffle power of `f : WordSeries ι R`, defined as `(toShuffle f ^ n).ofShuffle`. -/
def shufflePow (f : WordSeries ι R) (n : ℕ) : WordSeries ι R := (toShuffle f ^ n).ofShuffle

/-- Definitional formula for `shufflePow`. -/
theorem shufflePow_def (f : WordSeries ι R) (n : ℕ) :
    shufflePow f n = (toShuffle f ^ n).ofShuffle := rfl

@[simp] theorem shufflePow_zero (f : WordSeries ι R) :
    shufflePow f 0 = 1 := by simp [shufflePow_def]

/-- Successor recurrence for `shufflePow`: `shufflePow f (n + 1) = shufflePow f n ⧢ f`. -/
theorem shufflePow_succ (f : WordSeries ι R) (n : ℕ) :
    shufflePow f (n + 1) = shufflePow f n ⧢ f := by simp [shufflePow_def, pow_succ]

@[simp] theorem shufflePow_one (f : WordSeries ι R) : shufflePow f 1 = f := by simp [shufflePow_def]

/-- Multiplicative law for shuffle powers: `shufflePow f (m + n) = shufflePow f m ⧢ shufflePow f n`.
-/
theorem shufflePow_add (f : WordSeries ι R) (m n : ℕ) :
    shufflePow f (m + n) = shufflePow f m ⧢ shufflePow f n := by simp [shufflePow_def, pow_add]

/-- Shuffle powers multiply degree filtration levels. -/
theorem shufflePow_mem_filtration {f : WordSeries ι R} {m : ℕ}
    (hf : f ∈ filtration m) (n : ℕ) : shufflePow f n ∈ filtration (n * m) := by
  induction n with
  | zero => simp
  | succ n ih => rw [shufflePow_succ, Nat.succ_mul]; exact shuffleMul_mem_filtration ih hf

@[simp] theorem constantCoeff_shufflePow (f : WordSeries ι R) (n : ℕ) :
    constantCoeff (shufflePow f n) = constantCoeff f ^ n := by
  rw [shufflePow_def, ← shuffleConstantCoeff_apply, map_pow, shuffleConstantCoeff_toShuffle]

@[simp] theorem shufflePow_C (r : R) (n : ℕ) :
    shufflePow (C r : WordSeries ι R) n = C (r ^ n) := by
  rw [shufflePow_def, toShuffle_C, ← map_pow, ofShuffle_algebraMap]; simp

end CommSemiringInst

section CommRingInst
variable [CommRing R]

/-- Commutative ring structure on `ShuffleWordSeries ι R` under shuffle multiplication. -/
instance : CommRing (ShuffleWordSeries ι R) :=
  { (inferInstance : AddCommGroup (ShuffleWordSeries ι R)),
    (inferInstance : CommSemiring (ShuffleWordSeries ι R)) with
    intCast := fun z ↦ ⟨(z : WordSeries ι R)⟩
    intCast_ofNat := fun n ↦ ShuffleWordSeries.ext (Int.cast_natCast n)
    intCast_negSucc := fun n ↦ ShuffleWordSeries.ext <| by
      change (Int.negSucc n : WordSeries ι R) = -((n + 1 : ℕ) : WordSeries ι R)
      exact Int.cast_negSucc n }

@[simp] theorem ofShuffle_intCast (z : ℤ) :
    ((z : ShuffleWordSeries ι R)).ofShuffle = (z : WordSeries ι R) := rfl

end CommRingInst
end ShuffleWordSeriesAlgebra

/-! ### Shuffle Geometric Inversion and Unit Characterization -/

section ShuffleInversion
variable {ι R : Type*}

section CommSemiringInv
variable [CommSemiring R]

/-- The formal shuffle geometric series `∑_{k ≥ 0} f^{\shuffle k}` truncated at word length
`|w|`. -/
def shInvOneSub (f : WordSeries ι R) : WordSeries ι R :=
  mk fun w ↦ ∑ k ∈ Finset.range (w.toList.length + 1), coeff w (shufflePow f k)

/-- Definitional formula for `shInvOneSub`. -/
theorem shInvOneSub_def (f : WordSeries ι R) :
    shInvOneSub f =
      mk fun w ↦ ∑ k ∈ Finset.range (w.toList.length + 1), coeff w (shufflePow f k) := rfl

@[simp] theorem coeff_shInvOneSub (f : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (shInvOneSub f) =
      ∑ k ∈ Finset.range (w.toList.length + 1), coeff w (shufflePow f k) := by
  rw [shInvOneSub_def, coeff_mk]

@[simp] theorem constantCoeff_shInvOneSub (f : WordSeries ι R) :
    constantCoeff (shInvOneSub f) = 1 := by simp [constantCoeff_apply]

/-- When `constantCoeff f = 0`, the truncation bound in `coeff_shInvOneSub` may be raised to any
`N ≥ w.toList.length`. -/
theorem coeff_shInvOneSub_eq_sum_of_le {f : WordSeries ι R} (hf : constantCoeff f = 0)
    {w : FreeMonoid ι} {N : ℕ} (hN : w.toList.length ≤ N) :
    coeff w (shInvOneSub f) = ∑ k ∈ Finset.range (N + 1), coeff w (shufflePow f k) := by
  rw [coeff_shInvOneSub]; refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
  have hf1 : f ∈ filtration 1 := by rwa [filtration_one, RingHom.mem_ker]
  have hfk := shufflePow_mem_filtration hf1 k; rw [mul_one] at hfk
  exact (mem_filtration _ _).mp hfk w (by rw [Finset.mem_range] at hk; omega)

/-- Left geometric shuffle identity `1 + f ⧢ shInvOneSub f = shInvOneSub f` when
`constantCoeff f = 0`. -/
theorem one_add_shuffleMul_shInvOneSub {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    1 + f ⧢ shInvOneSub f = shInvOneSub f := by
  ext w; rw [coeff_add, coeff_shuffleMul, coeff_shInvOneSub]
  have hmap : ((List.unshuffleSplits w.toList).map (fun p ↦
      coeff (FreeMonoid.ofList p.1) f * coeff (FreeMonoid.ofList p.2) (shInvOneSub f))).sum =
      ∑ k ∈ Finset.range (w.toList.length + 1), coeff w (shufflePow f (k + 1)) := by
    have hcongr : (List.unshuffleSplits w.toList).map (fun p ↦
        coeff (FreeMonoid.ofList p.1) f * coeff (FreeMonoid.ofList p.2) (shInvOneSub f)) =
        (List.unshuffleSplits w.toList).map (fun p ↦ ∑ k ∈ Finset.range (w.toList.length + 1),
          coeff (FreeMonoid.ofList p.1) f * coeff (FreeMonoid.ofList p.2) (shufflePow f k)) :=
      List.map_congr_left fun p hp ↦ by
        have hlen := List.length_add_length_of_mem_unshuffleSplits hp
        rw [coeff_shInvOneSub_eq_sum_of_le hf (N := w.toList.length)
          (by simpa using Nat.le_of_add_left_le hlen.le), Finset.mul_sum]
    rw [hcongr, List.sum_map_finset_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [shufflePow_succ, shuffleMul_comm, coeff_shuffleMul]
  have hvanish : coeff w (shufflePow f (w.toList.length + 1)) = 0 := by
    have hf1 : f ∈ filtration 1 := by rwa [filtration_one, RingHom.mem_ker]
    have hfk := shufflePow_mem_filtration hf1 (w.toList.length + 1); rw [mul_one] at hfk
    exact (mem_filtration _ _).mp hfk w (Nat.lt_succ_self _)
  rw [hmap, Finset.sum_range_succ, hvanish, add_zero, Finset.sum_range_succ',
    shufflePow_zero, add_comm]

/-- Right geometric shuffle identity `1 + shInvOneSub f ⧢ f = shInvOneSub f` when
`constantCoeff f = 0`. -/
theorem one_add_shInvOneSub_shuffleMul {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    1 + shInvOneSub f ⧢ f = shInvOneSub f := by
  rw [shuffleMul_comm, one_add_shuffleMul_shInvOneSub hf]

end CommSemiringInv

section CommRingInv
variable [CommRing R]

/-- Left inverse identity `(1 - f) ⧢ shInvOneSub f = 1` when `constantCoeff f = 0`. -/
theorem one_sub_shuffleMul_shInvOneSub {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    (1 - f) ⧢ shInvOneSub f = 1 := by
  rw [sub_shuffleMul, one_shuffleMul, sub_eq_iff_eq_add]
  exact (one_add_shuffleMul_shInvOneSub hf).symm

/-- Right inverse identity `shInvOneSub f ⧢ (1 - f) = 1` when `constantCoeff f = 0`. -/
theorem shInvOneSub_shuffleMul_one_sub {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    shInvOneSub f ⧢ (1 - f) = 1 := by rw [shuffleMul_comm, one_sub_shuffleMul_shInvOneSub hf]

/-- The shuffle inverse of a word series with constant coefficient `1`. -/
def shInvUnit (f : WordSeries ι R) : WordSeries ι R := shInvOneSub (1 - f)

/-- Definitional formula for `shInvUnit`. -/
theorem shInvUnit_def (f : WordSeries ι R) : shInvUnit f = shInvOneSub (1 - f) := rfl

@[simp] theorem constantCoeff_shInvUnit (f : WordSeries ι R) :
    constantCoeff (shInvUnit f) = 1 := constantCoeff_shInvOneSub (1 - f)

/-- Right shuffle inverse identity for unipotent series: `f ⧢ shInvUnit f = 1` when
`constantCoeff f = 1`. -/
theorem shuffleMul_shInvUnit {f : WordSeries ι R} (hf : constantCoeff f = 1) :
    f ⧢ shInvUnit f = 1 := by
  have h := one_sub_shuffleMul_shInvOneSub (f := 1 - f) (by simp [hf])
  rwa [sub_sub_cancel, ← shInvUnit_def] at h

/-- Left shuffle inverse identity for unipotent series: `shInvUnit f ⧢ f = 1` when
`constantCoeff f = 1`. -/
theorem shInvUnit_shuffleMul {f : WordSeries ι R} (hf : constantCoeff f = 1) :
    shInvUnit f ⧢ f = 1 := by rw [shuffleMul_comm, shuffleMul_shInvUnit hf]

/-- The shuffle inverse of a word series `f : WordSeries ι R`, using `Ring.inverse` on the
constant coefficient. -/
def shInv (f : WordSeries ι R) : WordSeries ι R :=
  Ring.inverse (constantCoeff f) • shInvUnit (Ring.inverse (constantCoeff f) • f)

/-- Definitional formula for `shInv`. -/
theorem shInv_def (f : WordSeries ι R) :
    shInv f = Ring.inverse (constantCoeff f) • shInvUnit (Ring.inverse (constantCoeff f) • f) :=
  rfl

/-- Right shuffle inverse identity `f ⧢ shInv f = 1` when `IsUnit (constantCoeff f)`. -/
theorem shuffleMul_shInv_self {f : WordSeries ι R} (hf : IsUnit (constantCoeff f)) :
    f ⧢ shInv f = 1 := by
  rw [shInv_def, shuffleMul_smul, ← smul_shuffleMul]; apply shuffleMul_shInvUnit
  rw [constantCoeff_apply, coeff_smul, smul_eq_mul, ← constantCoeff_apply]
  exact Ring.inverse_mul_cancel _ hf

/-- Left shuffle inverse identity `shInv f ⧢ f = 1` when `IsUnit (constantCoeff f)`. -/
theorem shInv_shuffleMul_self {f : WordSeries ι R} (hf : IsUnit (constantCoeff f)) :
    shInv f ⧢ f = 1 := by rw [shuffleMul_comm, shuffleMul_shInv_self hf]

/-- The constant coefficient of `shInv f` is `Ring.inverse (constantCoeff f)`. -/
@[simp] theorem constantCoeff_shInv (f : WordSeries ι R) :
    constantCoeff (shInv f) = Ring.inverse (constantCoeff f) := by
  rw [shInv_def, constantCoeff_apply, coeff_smul, smul_eq_mul, ← constantCoeff_apply,
    constantCoeff_shInvUnit, mul_one]

/-- Shuffle inversion is an involution on series with unit constant coefficient. -/
theorem shInv_shInv {f : WordSeries ι R} (hf : IsUnit (constantCoeff f)) :
    shInv (shInv f) = f := by
  have hinv : IsUnit (constantCoeff (shInv f)) := by
    rw [constantCoeff_shInv]
    exact ⟨⟨Ring.inverse (constantCoeff f), constantCoeff f,
      Ring.inverse_mul_cancel _ hf, Ring.mul_inverse_cancel _ hf⟩, rfl⟩
  calc shInv (shInv f) = (f ⧢ shInv f) ⧢ shInv (shInv f) := by
        rw [shuffleMul_shInv_self hf, one_shuffleMul]
    _ = f ⧢ (shInv f ⧢ shInv (shInv f)) := shuffleMul_assoc _ _ _
    _ = f := by rw [shuffleMul_shInv_self hinv, shuffleMul_one]

/-- Shuffle inversion distributes over shuffle products of shuffle-invertible series. -/
theorem shInv_shuffleMul {f g : WordSeries ι R}
    (hf : IsUnit (constantCoeff f)) (hg : IsUnit (constantCoeff g)) :
    shInv (f ⧢ g) = shInv f ⧢ shInv g := by
  have hfg : IsUnit (constantCoeff (f ⧢ g)) := by rw [constantCoeff_shuffleMul]; exact hf.mul hg
  have h1 : (f ⧢ g) ⧢ (shInv f ⧢ shInv g) = 1 := by
    calc (f ⧢ g) ⧢ (shInv f ⧢ shInv g) = (f ⧢ shInv f) ⧢ (g ⧢ shInv g) := by
          simp only [shuffleMul_assoc]; congr 1
          rw [← shuffleMul_assoc g, shuffleMul_comm g, shuffleMul_assoc]
      _ = 1 := by rw [shuffleMul_shInv_self hf, shuffleMul_shInv_self hg, one_shuffleMul]
  calc shInv (f ⧢ g) = shInv (f ⧢ g) ⧢ ((f ⧢ g) ⧢ (shInv f ⧢ shInv g)) := by
        rw [h1, shuffleMul_one]
    _ = shInv f ⧢ shInv g := by rw [← shuffleMul_assoc, shInv_shuffleMul_self hfg, one_shuffleMul]

/-- A bundled shuffle word series `toShuffle f` is a unit in `ShuffleWordSeries ι R` if and only
if its constant coefficient is a unit in `R`. -/
theorem isUnit_toShuffle_iff (f : WordSeries ι R) :
    IsUnit (toShuffle f) ↔ IsUnit (constantCoeff f) := by
  refine ⟨fun h ↦ by simpa only [shuffleConstantCoeff_toShuffle] using h.map shuffleConstantCoeff,
    fun hf ↦ ⟨⟨toShuffle f, toShuffle (shInv f), ?_, ?_⟩, rfl⟩⟩
  · rw [← toShuffle_shuffleMul, shuffleMul_shInv_self hf, toShuffle_one]
  · rw [← toShuffle_shuffleMul, shInv_shuffleMul_self hf, toShuffle_one]

end CommRingInv
end ShuffleInversion

/-! ### Componentwise Shuffle Algebra for Pi-Valued Series -/

section PiShuffle
variable {ι κ : Type*}

section PiCommSemiring
variable {S : Type*} [CommSemiring S]

/-- Coefficient extraction for the shuffle product of `Pi`-valued word series evaluates
componentwise. -/
theorem coeff_shuffleMul_pi (f g : WordSeries ι (κ → S)) (w : FreeMonoid ι) (k : κ) :
    coeff w (f ⧢ g) k =
      ((List.unshuffleSplits w.toList).map (fun p ↦
        coeff (FreeMonoid.ofList p.1) f k * coeff (FreeMonoid.ofList p.2) g k)).sum := by
  rw [coeff_shuffleMul, List.sum_apply_aux]; simp only [Pi.mul_apply]

/-- Canonical `S`-algebra equivalence identifying `ShuffleWordSeries ι (κ → S)` with
`κ → ShuffleWordSeries ι S`. -/
def piShuffleEquiv : ShuffleWordSeries ι (κ → S) ≃ₐ[S] (κ → ShuffleWordSeries ι S) where
  toFun x k := toShuffle (mk fun w ↦ coeff w x.ofShuffle k)
  invFun g := toShuffle (mk fun w k ↦ coeff w (g k).ofShuffle)
  left_inv _ := by apply ShuffleWordSeries.ext; ext w k; simp
  right_inv _ := by funext k; apply ShuffleWordSeries.ext; ext w; simp
  map_mul' _ _ := by
    funext k; apply ShuffleWordSeries.ext; ext w; simp [coeff_shuffleMul_pi, coeff_shuffleMul]
  map_add' _ _ := by funext k; apply ShuffleWordSeries.ext; ext w; simp
  map_smul' _ _ := by funext k; apply ShuffleWordSeries.ext; ext w; simp

/-- Definitional characterization of `piShuffleEquiv`. -/
theorem piShuffleEquiv_def :
    (piShuffleEquiv : ShuffleWordSeries ι (κ → S) ≃ₐ[S] (κ → ShuffleWordSeries ι S)) =
      { toFun := fun x k ↦ toShuffle (mk fun w ↦ coeff w x.ofShuffle k)
        invFun := fun g ↦ toShuffle (mk fun w k ↦ coeff w (g k).ofShuffle)
        left_inv := (piShuffleEquiv :
          ShuffleWordSeries ι (κ → S) ≃ₐ[S] (κ → ShuffleWordSeries ι S)).left_inv
        right_inv := (piShuffleEquiv :
          ShuffleWordSeries ι (κ → S) ≃ₐ[S] (κ → ShuffleWordSeries ι S)).right_inv
        map_mul' := (piShuffleEquiv :
          ShuffleWordSeries ι (κ → S) ≃ₐ[S] (κ → ShuffleWordSeries ι S)).map_mul'
        map_add' := (piShuffleEquiv :
          ShuffleWordSeries ι (κ → S) ≃ₐ[S] (κ → ShuffleWordSeries ι S)).map_add'
        map_smul' := (piShuffleEquiv :
          ShuffleWordSeries ι (κ → S) ≃ₐ[S] (κ → ShuffleWordSeries ι S)).map_smul' } := rfl

@[simp] theorem piShuffleEquiv_apply (x : ShuffleWordSeries ι (κ → S)) (k : κ) :
    piShuffleEquiv x k = toShuffle (mk fun w ↦ coeff w x.ofShuffle k) := rfl

@[simp] theorem piShuffleEquiv_symm_apply (g : κ → ShuffleWordSeries ι S) :
    (piShuffleEquiv (ι := ι) (κ := κ) (S := S)).symm g =
      toShuffle (mk fun w k ↦ coeff w (g k).ofShuffle) := rfl

private lemma coeff_shufflePow_pi (f : WordSeries ι (κ → S)) (n : ℕ) (w : FreeMonoid ι)
    (k : κ) :
    coeff w (shufflePow f n) k = coeff w (shufflePow (mk fun u ↦ coeff u f k) n) := by
  have h := congrArg (fun g : κ → ShuffleWordSeries ι S ↦ coeff w (g k).ofShuffle)
    (map_pow (piShuffleEquiv (ι := ι) (κ := κ) (S := S)) (toShuffle f) n)
  simpa [shufflePow_def] using h

private lemma mk_coeff_shInvOneSub_pi (f : WordSeries ι (κ → S)) (k : κ) :
    mk (fun w ↦ coeff w (shInvOneSub f) k) = shInvOneSub (mk fun w ↦ coeff w f k) := by
  ext w; rw [coeff_mk, coeff_shInvOneSub, coeff_shInvOneSub, Finset.sum_apply]
  exact Finset.sum_congr rfl fun n _ ↦ coeff_shufflePow_pi f n w k

end PiCommSemiring

section PiCommRing
variable {S : Type*} [CommRing S]

private lemma pi_isUnit_iff_aux (a : κ → S) : IsUnit a ↔ ∀ k, IsUnit (a k) := by
  refine ⟨fun ⟨u, hu⟩ k ↦ ⟨⟨u.val k, u.inv k, congrFun u.mul_inv k, congrFun u.inv_mul k⟩,
    congrFun hu k⟩, fun h ↦ ?_⟩
  exact ⟨⟨fun k ↦ (h k).unit, fun k ↦ ((h k).unit⁻¹ : Sˣ),
    funext fun k ↦ (h k).unit.mul_inv, funext fun k ↦ (h k).unit.inv_mul⟩,
    funext fun k ↦ (h k).unit_spec⟩

/-- A `Pi`-valued shuffle word series is a unit in `ShuffleWordSeries ι (κ → S)` if and only if
every component of its constant coefficient is a unit in `S`. -/
theorem isUnit_toShuffle_pi_iff (f : WordSeries ι (κ → S)) :
    IsUnit (toShuffle f) ↔ ∀ k, IsUnit (constantCoeff f k) := by
  rw [isUnit_toShuffle_iff, pi_isUnit_iff_aux]

end PiCommRing

section PiField
variable {K : Type*} [Field K]

/-- Over a field `K`, if every component of `constantCoeff f` is nonzero, the `k`-th component of
`shInv f` equals `(constantCoeff f k)⁻¹ • shInvOneSub (1 - (constantCoeff f k)⁻¹ • f_k)`. -/
theorem mk_coeff_shInv_pi (f : WordSeries ι (κ → K)) (hf : ∀ k, constantCoeff f k ≠ 0)
    (k : κ) :
    mk (fun w ↦ coeff w (shInv f) k) =
      (constantCoeff f k)⁻¹ •
        shInvOneSub (1 - (constantCoeff f k)⁻¹ • mk fun w ↦ coeff w f k) := by
  have hunit : IsUnit (constantCoeff f) := (pi_isUnit_iff_aux _).mpr fun j ↦ (hf j).isUnit
  have hinv : Ring.inverse (constantCoeff f) = fun j ↦ (constantCoeff f j)⁻¹ := by
    funext j; have hmul := congrFun (Ring.mul_inverse_cancel _ hunit) j
    rw [Pi.mul_apply, Pi.one_apply] at hmul; exact eq_inv_of_mul_eq_one_right hmul
  rw [shInv_def, shInvUnit_def, hinv]
  have hsmul : ∀ (a : κ → K) (g : WordSeries ι (κ → K)),
      mk (fun w ↦ coeff w (a • g) k) = a k • mk (fun w ↦ coeff w g k) := fun a g ↦ by ext w; simp
  have hsub : mk (fun w ↦
      coeff w ((1 : WordSeries ι (κ → K)) - (fun j ↦ (constantCoeff f j)⁻¹) • f) k) =
      1 - (constantCoeff f k)⁻¹ • mk (fun w ↦ coeff w f k) := by
    ext w
    classical
    by_cases hw : w = 1 <;> simp [hw, sub_eq_add_neg]
  rw [hsmul, mk_coeff_shInvOneSub_pi, hsub]

/-- Coefficientwise version of `mk_coeff_shInv_pi` over a field `K`. -/
theorem coeff_shInv_pi (f : WordSeries ι (κ → K)) (hf : ∀ k, constantCoeff f k ≠ 0)
    (w : FreeMonoid ι) (k : κ) :
    coeff w (shInv f) k =
      coeff w ((constantCoeff f k)⁻¹ •
        shInvOneSub (1 - (constantCoeff f k)⁻¹ • mk fun u ↦ coeff u f k)) := by
  simpa only [coeff_mk] using congrArg (coeff w) (mk_coeff_shInv_pi f hf k)

end PiField
end PiShuffle

/-! ### Concrete Non-Vacuity and Separation Witnesses on `Fin 2` over `ℤ` -/

section Witnesses

/-- Concrete shuffle evaluation on `Fin 2` over `ℤ`: `X 0 ⧢ X 1 = X 0 * X 1 + X 1 * X 0`. -/
theorem X_zero_shuffleMul_X_one :
    (X (0 : Fin 2) : WordSeries (Fin 2) ℤ) ⧢ X 1 = X 0 * X 1 + X 1 * X 0 := by
  simpa only [mul_one, one_shuffleMul, shuffleMul_one] using
    X_mul_shuffleMul_X_mul (0 : Fin 2) 1 (1 : WordSeries (Fin 2) ℤ) 1

/-- Concrete separation between shuffle and concatenation products on `Fin 2` over `ℤ`:
`X 0 ⧢ X 1 ≠ X 0 * X 1`. -/
theorem X_zero_shuffleMul_X_one_ne_mul :
    (X (0 : Fin 2) : WordSeries (Fin 2) ℤ) ⧢ X 1 ≠ X 0 * X 1 := by
  rw [X_zero_shuffleMul_X_one]; intro heq
  have hc := congrArg (coeff (FreeMonoid.of (1 : Fin 2) * FreeMonoid.of 0)) heq
  have h01 : coeff (FreeMonoid.of (1 : Fin 2) * FreeMonoid.of 0)
      ((X (0 : Fin 2) : WordSeries (Fin 2) ℤ) * X 1) = 0 := by rw [coeff_of_mul_X_mul]; simp
  have h10 : coeff (FreeMonoid.of (1 : Fin 2) * FreeMonoid.of 0)
      ((X (1 : Fin 2) : WordSeries (Fin 2) ℤ) * X 0) = 1 := by rw [coeff_of_mul_X_mul]; simp
  rw [coeff_add, h01, h10, zero_add] at hc; exact one_ne_zero hc

/-- Concrete shuffle geometric inverse witness on `Fin 2` over `ℤ`: the coefficient of `[0, 0]` in
`shInvOneSub (X 0)` equals `2`, contrasting with `1` for the Cauchy geometric inverse. -/
theorem shInvOneSub_X_zero_coeff_zero_zero :
    coeff (FreeMonoid.ofList [(0 : Fin 2), 0])
      (shInvOneSub (X (0 : Fin 2) : WordSeries (Fin 2) ℤ)) = 2 := by
  have hsq : shufflePow (X (0 : Fin 2) : WordSeries (Fin 2) ℤ) 2 = X 0 * X 0 + X 0 * X 0 := by
    rw [shufflePow_succ, shufflePow_one]
    simpa only [mul_one, one_shuffleMul, shuffleMul_one] using
      X_mul_shuffleMul_X_mul (0 : Fin 2) 0 (1 : WordSeries (Fin 2) ℤ) 1
  rw [coeff_shInvOneSub]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, shufflePow_zero, shufflePow_one, hsq]
  have hne1 : FreeMonoid.ofList [(0 : Fin 2), 0] ≠ 1 := fun h ↦ by
    have hl := congrArg FreeMonoid.toList h; simp at hl
  have hneX : FreeMonoid.ofList [(0 : Fin 2), 0] ≠ FreeMonoid.of 0 := fun h ↦ by
    have hl := congrArg FreeMonoid.toList h; simp at hl
  have hXX : coeff (FreeMonoid.ofList [(0 : Fin 2), 0])
      ((X (0 : Fin 2) : WordSeries (Fin 2) ℤ) * X 0) = 1 := by
    have heq : FreeMonoid.ofList [(0 : Fin 2), 0] = FreeMonoid.of 0 * FreeMonoid.of 0 := by
      rw [FreeMonoid.ofList_cons, FreeMonoid.ofList_cons, FreeMonoid.ofList_nil, mul_one]
    rw [heq, coeff_of_mul_X_mul]; simp
  classical
  rw [coeff_one, ite_eq_right hne1, coeff_X, ite_eq_right hneX, coeff_add, hXX]; norm_num

end Witnesses

end TauCeti.WordSeries
