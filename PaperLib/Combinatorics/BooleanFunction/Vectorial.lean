module

public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm

/-!
# Vectorial Boolean Functions: Algebraic Degree and Differential Uniformity

Develops multivariate algebraic degree for scalar and vectorial Boolean functions over `ZMod 2` via
Zhegalkin / Algebraic Normal Form polynomials (`BooleanFunction.anfPoly`), together with
differential counts, differential uniformity, and the characteristic-2 parity theorem for
differential tables.

## Main declarations

- `BooleanFunction.algebraicDegree`: multivariate algebraic degree `(anfPoly g).totalDegree` of a
  scalar Boolean function `g : (σ → ZMod 2) → ZMod 2`.
- `BooleanFunction.algebraicDegree_eq_totalDegree_of_isMultilinearPoly`: identification of
  `algebraicDegree g` with `p.totalDegree` for any multilinear polynomial `p` evaluating to `g`.
- `BooleanFunction.algebraicDegree_add_le`, `BooleanFunction.algebraicDegree_add_eq_right_of_lt`,
  `BooleanFunction.algebraicDegree_add_eq_left_of_lt`, `BooleanFunction.algebraicDegree_sum_le`:
  ultrametric degree bounds and strict-dominance equalities over `ZMod 2`.
- `BooleanFunction.vecAlgebraicDegree`: algebraic degree of a vectorial Boolean function
  `f : (σ → ZMod 2) → (τ → ZMod 2)`, defined as the supremum of component algebraic degrees.
- `BooleanFunction.differentialCount`, `BooleanFunction.differentialUniformity`: differential
  transition counts and differential uniformity of `f : (σ → ZMod 2) → (τ → ZMod 2)`.
- `BooleanFunction.even_differentialCount`, `BooleanFunction.even_differentialUniformity`: every
  nonzero-input differential count and the differential uniformity of any vectorial Boolean
  function over `ZMod 2` are even.

## References

* Björn Kriepke, Gohar Kyureghyan, *There are siblings of $χ$ which are permutations for $n$
  even*, arXiv:2509.24839 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanFunction

/-! ### Algebraic Degree of Scalar and Vectorial Boolean Functions -/

private lemma totalDegree_neg_eq {σ : Type*} (p : MvPolynomial σ (ZMod 2)) :
    (-p).totalDegree = p.totalDegree := by
  simp [MvPolynomial.totalDegree]

section AlgebraicDegree

variable {σ τ : Type*} [Fintype σ] [DecidableEq σ]

/-- Multivariate algebraic degree of a Boolean function `g : (σ → ZMod 2) → ZMod 2`, defined as
the total degree of its unique multilinear Zhegalkin / ANF polynomial `anfPoly g`. -/
noncomputable def algebraicDegree (g : (σ → ZMod 2) → ZMod 2) : ℕ :=
  (anfPoly g).totalDegree

/-- Definitional unfolding of `BooleanFunction.algebraicDegree`. -/
lemma algebraicDegree_def (g : (σ → ZMod 2) → ZMod 2) :
    algebraicDegree g = (anfPoly g).totalDegree := rfl

private lemma anfPoly_zero : anfPoly (0 : (σ → ZMod 2) → ZMod 2) = 0 :=
  eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_anfPoly _)
    (fun _ hm _ ↦ absurd hm (by simp))
    (fun x ↦ by rw [eval_anfPoly]; simp)

private lemma anfPoly_one : anfPoly (1 : (σ → ZMod 2) → ZMod 2) = 1 :=
  eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_anfPoly _)
    (fun m hm i ↦ by
      have hm0 : m = 0 := by
        rw [MvPolynomial.support_one] at hm
        exact Finset.mem_singleton.mp hm
      subst hm0; simp)
    (fun x ↦ by rw [eval_anfPoly]; simp)

private lemma anfPoly_add (g h : (σ → ZMod 2) → ZMod 2) :
    anfPoly (g + h) = anfPoly g + anfPoly h := by
  refine eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_anfPoly _) ?_ fun x ↦ ?_
  · intro m hm i
    exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
      (fun hmg ↦ isMultilinearPoly_anfPoly g m hmg i)
      (fun hmh ↦ isMultilinearPoly_anfPoly h m hmh i)
  · simp [eval_anfPoly]

/-- The zero Boolean function has algebraic degree `0`. -/
@[simp, grind =] lemma algebraicDegree_zero :
    algebraicDegree (0 : (σ → ZMod 2) → ZMod 2) = 0 := by
  rw [algebraicDegree_def, anfPoly_zero, MvPolynomial.totalDegree_zero]

/-- The constant-one Boolean function has algebraic degree `0`. -/
@[simp, grind =] lemma algebraicDegree_one :
    algebraicDegree (1 : (σ → ZMod 2) → ZMod 2) = 0 := by
  rw [algebraicDegree_def, anfPoly_one, MvPolynomial.totalDegree_one]

/-- If `p : MvPolynomial σ (ZMod 2)` is multilinear and evaluates to `g` everywhere on
`σ → ZMod 2`, then `algebraicDegree g = p.totalDegree`. -/
theorem algebraicDegree_eq_totalDegree_of_isMultilinearPoly {g : (σ → ZMod 2) → ZMod 2}
    {p : MvPolynomial σ (ZMod 2)} (hp : IsMultilinearPoly p)
    (heval : ∀ x : σ → ZMod 2, MvPolynomial.eval x p = g x) :
    algebraicDegree g = p.totalDegree := by
  rw [algebraicDegree_def]
  congr 1
  exact eq_of_isMultilinearPoly_of_eval_eq (isMultilinearPoly_anfPoly g) hp
    fun x ↦ (eval_anfPoly g x).trans (heval x).symm

/-- Ultrametric inequality for algebraic degree under pointwise addition over `ZMod 2`. -/
theorem algebraicDegree_add_le (g h : (σ → ZMod 2) → ZMod 2) :
    algebraicDegree (g + h) ≤ max (algebraicDegree g) (algebraicDegree h) := by
  rw [algebraicDegree_def, algebraicDegree_def, algebraicDegree_def, anfPoly_add]
  exact MvPolynomial.totalDegree_add (anfPoly g) (anfPoly h)

/-- Strict degree dominance on the right: if `algebraicDegree g < algebraicDegree h`, then
`algebraicDegree (g + h) = algebraicDegree h`. -/
theorem algebraicDegree_add_eq_right_of_lt {g h : (σ → ZMod 2) → ZMod 2}
    (hlt : algebraicDegree g < algebraicDegree h) :
    algebraicDegree (g + h) = algebraicDegree h := by
  refine le_antisymm ?_ ?_
  · exact (algebraicDegree_add_le g h).trans (max_le hlt.le le_rfl)
  · have hsub : anfPoly h = anfPoly (g + h) + (-anfPoly g) := by
      rw [anfPoly_add]; ring
    have hle : (anfPoly h).totalDegree ≤
        max (anfPoly (g + h)).totalDegree (-anfPoly g).totalDegree := by
      rw [hsub]
      exact MvPolynomial.totalDegree_add _ _
    rw [totalDegree_neg_eq] at hle
    rcases le_max_iff.mp hle with h1 | h2
    · exact h1
    · exact absurd h2 (not_le_of_gt hlt)

/-- Strict degree dominance on the left: if `algebraicDegree h < algebraicDegree g`, then
`algebraicDegree (g + h) = algebraicDegree g`. -/
theorem algebraicDegree_add_eq_left_of_lt {g h : (σ → ZMod 2) → ZMod 2}
    (hlt : algebraicDegree h < algebraicDegree g) :
    algebraicDegree (g + h) = algebraicDegree g := by
  rw [add_comm]
  exact algebraicDegree_add_eq_right_of_lt hlt

/-- Finite-sum ultrametric bound for `BooleanFunction.algebraicDegree`. -/
theorem algebraicDegree_sum_le {ι : Type*} (s : Finset ι)
    (f : ι → (σ → ZMod 2) → ZMod 2) :
    algebraicDegree (∑ i ∈ s, f i) ≤ s.sup fun i ↦ algebraicDegree (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (algebraicDegree_add_le _ _).trans (max_le_max_left _ ih)

/-- Algebraic degree of a vectorial Boolean function `f : (σ → ZMod 2) → (τ → ZMod 2)`, defined
as the maximum of the multivariate algebraic degrees of its coordinate functions. -/
noncomputable def vecAlgebraicDegree [Fintype τ] (f : (σ → ZMod 2) → (τ → ZMod 2)) : ℕ :=
  Finset.univ.sup fun i : τ ↦ algebraicDegree (fun x ↦ f x i)

/-- Definitional unfolding of `BooleanFunction.vecAlgebraicDegree`. -/
lemma vecAlgebraicDegree_def [Fintype τ] (f : (σ → ZMod 2) → (τ → ZMod 2)) :
    vecAlgebraicDegree f = Finset.univ.sup fun i : τ ↦ algebraicDegree (fun x ↦ f x i) := rfl

/-- The zero vectorial Boolean function has algebraic degree `0`. -/
@[simp, grind =] lemma vecAlgebraicDegree_zero [Fintype τ] :
    vecAlgebraicDegree (0 : (σ → ZMod 2) → (τ → ZMod 2)) = 0 := by
  rw [vecAlgebraicDegree_def]
  have h : (fun i : τ ↦ algebraicDegree fun x : σ → ZMod 2 ↦
      (0 : (σ → ZMod 2) → (τ → ZMod 2)) x i) = fun _ ↦ 0 := by
    ext i
    exact algebraicDegree_zero
  rw [h]
  simp

/-- Characterization of `vecAlgebraicDegree f ≤ d` via coordinate algebraic degrees. -/
theorem vecAlgebraicDegree_le_iff [Fintype τ] {f : (σ → ZMod 2) → (τ → ZMod 2)} {d : ℕ} :
    vecAlgebraicDegree f ≤ d ↔ ∀ i : τ, algebraicDegree (fun x ↦ f x i) ≤ d := by
  rw [vecAlgebraicDegree_def, Finset.sup_le_iff]
  exact ⟨fun h i ↦ h i (Finset.mem_univ i), fun h i _ ↦ h i⟩

/-- If every coordinate function of `f : (σ → ZMod 2) → (τ → ZMod 2)` has algebraic degree `d`
and `τ` is nonempty, then `vecAlgebraicDegree f = d`. -/
theorem vecAlgebraicDegree_eq_of_forall_eq [Fintype τ] [Nonempty τ]
    {f : (σ → ZMod 2) → (τ → ZMod 2)} {d : ℕ}
    (h : ∀ i : τ, algebraicDegree (fun x ↦ f x i) = d) :
    vecAlgebraicDegree f = d := by
  obtain ⟨i₀⟩ := ‹Nonempty τ›
  refine le_antisymm (vecAlgebraicDegree_le_iff.mpr fun i ↦ (h i).le) ?_
  rw [vecAlgebraicDegree_def, ← h i₀]
  exact Finset.le_sup (f := fun i : τ ↦ algebraicDegree (fun x ↦ f x i)) (Finset.mem_univ i₀)

/-- Ultrametric inequality for `BooleanFunction.vecAlgebraicDegree` under pointwise addition. -/
theorem vecAlgebraicDegree_add_le [Fintype τ] (f g : (σ → ZMod 2) → (τ → ZMod 2)) :
    vecAlgebraicDegree (f + g) ≤ max (vecAlgebraicDegree f) (vecAlgebraicDegree g) := by
  refine vecAlgebraicDegree_le_iff.mpr fun i ↦ ?_
  refine (algebraicDegree_add_le (fun x ↦ f x i) (fun x ↦ g x i)).trans ?_
  exact max_le_max
    ((vecAlgebraicDegree_le_iff.mp le_rfl) i)
    ((vecAlgebraicDegree_le_iff.mp le_rfl) i)

end AlgebraicDegree

/-! ### Differential Counts and Differential Uniformity -/

private lemma zmod2_fun_add_self {σ : Type*} (x : σ → ZMod 2) : x + x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

private lemma even_card_of_involutive {α : Type*} (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x) (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hempty : s = ∅
    · subst hempty; simp
    · obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hempty
      set t := (s.erase x).erase (f x)
      have ht_ssub : t ⊂ s := by
        rw [Finset.ssubset_iff_of_subset
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))]
        exact ⟨x, hx, fun h ↦ Finset.notMem_erase x _ (Finset.erase_subset _ _ h)⟩
      have hcard : s.card = t.card + 2 := by
        have hfx : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne x hx, hmem x hx⟩
        rw [Finset.card_erase_of_mem hfx, Finset.card_erase_of_mem hx]
        have hpos : 2 ≤ s.card := by
          rw [← Finset.card_erase_add_one hx]
          exact Nat.succ_le_succ (Finset.card_pos.mpr ⟨f x, hfx⟩)
        omega
      have ht_even : Even t.card := by
        refine ih t ht_ssub (fun y hy ↦ ?_) (fun y hy ↦ hinv y ?_) (fun y hy ↦ hne y ?_)
        · have hy_s : y ∈ s := Finset.erase_subset _ _ (Finset.erase_subset _ _ hy)
          refine Finset.mem_erase.mpr ⟨fun hfy ↦ ?_, Finset.mem_erase.mpr ⟨fun hfy2 ↦ ?_,
            hmem y hy_s⟩⟩
          · have hy_eq_x : y = x := by
              have := congrArg f hfy
              rwa [hinv y hy_s, hinv x hx] at this
            exact (Finset.mem_erase.mp (Finset.erase_subset _ _ hy)).1 hy_eq_x
          · have hy_eq_fx : y = f x := by
              have := congrArg f hfy2
              rwa [hinv y hy_s] at this
            exact (Finset.mem_erase.mp hy).1 hy_eq_fx
        · exact Finset.erase_subset _ _ (Finset.erase_subset _ _ hy)
        · exact Finset.erase_subset _ _ (Finset.erase_subset _ _ hy)
      rw [hcard]
      exact ht_even.add (by decide)

section DifferentialUniformity

variable {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ]

/-- Differential transition count $\delta_f(a, b) := |\{x \in \mathbb{F}_2^\sigma \mid f(x + a) +
f(x) = b\}|$ of a vectorial Boolean function `f : (σ → ZMod 2) → (τ → ZMod 2)`. -/
def differentialCount (f : (σ → ZMod 2) → (τ → ZMod 2))
    (a : σ → ZMod 2) (b : τ → ZMod 2) : ℕ :=
  (Finset.univ.filter fun x : σ → ZMod 2 ↦ f (x + a) + f x = b).card

/-- Definitional unfolding of `BooleanFunction.differentialCount`. -/
lemma differentialCount_def (f : (σ → ZMod 2) → (τ → ZMod 2))
    (a : σ → ZMod 2) (b : τ → ZMod 2) :
    differentialCount f a b =
      (Finset.univ.filter fun x : σ → ZMod 2 ↦ f (x + a) + f x = b).card := rfl

/-- Differential uniformity of `f : (σ → ZMod 2) → (τ → ZMod 2)`, defined as the maximum of
`differentialCount f a b` over all nonzero input differences `a ≠ 0` and all output differences
`b`. -/
def differentialUniformity [DecidableEq τ] (f : (σ → ZMod 2) → (τ → ZMod 2)) : ℕ :=
  (Finset.univ.filter fun a : σ → ZMod 2 ↦ a ≠ 0).sup fun a ↦
    Finset.univ.sup fun b : τ → ZMod 2 ↦ differentialCount f a b

/-- Definitional unfolding of `BooleanFunction.differentialUniformity`. -/
lemma differentialUniformity_def [DecidableEq τ] (f : (σ → ZMod 2) → (τ → ZMod 2)) :
    differentialUniformity f =
      (Finset.univ.filter fun a : σ → ZMod 2 ↦ a ≠ 0).sup fun a ↦
        Finset.univ.sup fun b : τ → ZMod 2 ↦ differentialCount f a b := rfl

/-- Every nonzero-input differential count `differentialCount f a b` (`a ≠ 0`) is even because
the fixed-point-free involution `x ↦ x + a` preserves the solution set of
`f (x + a) + f x = b`. -/
theorem even_differentialCount (f : (σ → ZMod 2) → (τ → ZMod 2))
    {a : σ → ZMod 2} (ha : a ≠ 0) (b : τ → ZMod 2) :
    Even (differentialCount f a b) := by
  rw [differentialCount_def]
  exact even_card_of_involutive
    (Finset.univ.filter fun x : σ → ZMod 2 ↦ f (x + a) + f x = b)
    (fun x ↦ x + a)
    (fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [add_assoc, zmod2_fun_add_self, add_zero, add_comm (f x) (f (x + a)), hx])
    (fun x _ ↦ by rw [add_assoc, zmod2_fun_add_self, add_zero])
    (fun x _ hxa ↦ ha (add_left_cancel (hxa.trans (add_zero x).symm)))

/-- The differential uniformity of any vectorial Boolean function over `ZMod 2` is even. -/
theorem even_differentialUniformity [DecidableEq τ] (f : (σ → ZMod 2) → (τ → ZMod 2)) :
    Even (differentialUniformity f) := by
  rw [differentialUniformity_def]
  refine Finset.sup_induction (p := Even) (by decide : Even 0)
    (fun a ha b hb ↦ by rcases max_cases a b with h | h <;> simp [h, ha, hb]) ?_
  intro a ha
  have ha0 : a ≠ 0 := (Finset.mem_filter.mp ha).2
  refine Finset.sup_induction (p := Even) (by decide : Even 0)
    (fun c hc d hd ↦ by rcases max_cases c d with h | h <;> simp [h, hc, hd]) ?_
  intro b _
  exact even_differentialCount f ha0 b

end DifferentialUniformity

end BooleanFunction
