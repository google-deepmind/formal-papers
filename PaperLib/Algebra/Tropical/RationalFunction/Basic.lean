module

public import PaperLib.Algebra.Tropical.Semiring
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.RingTheory.Congruence.Defs
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.Lattice

/-!
# Tropical Polynomial Functions and Tropical Rational Functions

Evaluation congruence on multivariate tropical polynomials over `MaxTropical (WithBot ℝ)`, the
cancellative tropical polynomial function semiring `Tropical.PolyFunc σ`, and its semifield of
fractions `Tropical.RatFunc σ`, with real evaluation, real-point extensionality, continuity on
`σ → ℝ`, universal properties, and a univariate non-cancellativity witness.

## Main declarations

* `Tropical.polyEvalCon`, `Tropical.PolyFunc`, `Tropical.polyFuncMk`, `Tropical.PolyFunc.eval`,
  `Tropical.PolyFunc.evalReal`, `Tropical.PolyFunc.liftAlgHom`,
  `Tropical.PolyFunc.evalReal_ne_zero_of_ne_zero`, `Tropical.PolyFunc.eval_eq_of_evalReal_eq`,
  `Tropical.PolyFunc.ext_real`, `Tropical.PolyFunc.instIsCancelMulZero`
* `Tropical.RatFunc`, `Tropical.RatFunc.instSemifield`, `Tropical.RatFunc.ofPolyFunc`,
  `Tropical.RatFunc.X`, `Tropical.RatFunc.C`, `Tropical.RatFunc.evalReal`,
  `Tropical.RatFunc.ext_real`, `Tropical.RatFunc.evalToReal`,
  `Tropical.RatFunc.continuous_evalToReal`, `Tropical.RatFunc.liftAlgHomOfPolyFunc`,
  `Tropical.RatFunc.liftFromEval`, `Tropical.RatFunc.algHom_ext`
* `Tropical.exists_noncancel_mvPolynomial_fin_one`,
  `Tropical.not_isCancelMulZero_mvPolynomial_fin_one`

## References

* JuAe Song, *Congruences on tropical rational function semifields and tropical curves*,
  arXiv:2305.04204 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Tropical

private abbrev TropReal : Type := MaxTropical (WithBot ℝ)

/-! ### Private tropical arithmetic helpers -/

private lemma maxTropical_add_eq_zero_iff {a b : TropReal} : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← MaxTropical.untrop_inj_iff]
  change max (MaxTropical.untrop a) (MaxTropical.untrop b) = ⊥ ↔ _
  simp only [max_eq_bot, ← MaxTropical.untrop_inj_iff, MaxTropical.untrop_zero]

private lemma maxTropical_finset_sum_eq_zero_iff {ι : Type*} (s : Finset ι) (g : ι → TropReal) :
    ∑ i ∈ s, g i = 0 ↔ ∀ i ∈ s, g i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, maxTropical_add_eq_zero_iff, ih, Finset.forall_mem_insert]

private lemma maxTropical_finset_sum_le_iff {ι : Type*} (s : Finset ι) (g : ι → TropReal)
    (c : TropReal) : ∑ i ∈ s, g i ≤ c ↔ ∀ i ∈ s, g i ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, false_implies, implies_true, iff_true]
    exact MaxTropical.untrop_le_iff.mp (by simp)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.forall_mem_insert, ← ih,
      ← MaxTropical.untrop_le_iff, ← MaxTropical.untrop_le_iff, ← MaxTropical.untrop_le_iff]
    exact max_le_iff

private lemma maxTropical_le_finset_sum_of_mem {ι : Type*} {s : Finset ι} (g : ι → TropReal)
    {i : ι} (hi : i ∈ s) : g i ≤ ∑ j ∈ s, g j :=
  (maxTropical_finset_sum_le_iff s g _).mp le_rfl i hi

private lemma maxTropical_trop_coe_pow (r : ℝ) (k : ℕ) :
    (MaxTropical.trop (r : WithBot ℝ)) ^ k = MaxTropical.trop (((k : ℝ) * r : ℝ) : WithBot ℝ) := by
  induction k with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; rfl
  | succ k ih =>
    rw [pow_succ, ih]; refine MaxTropical.untrop_injective ?_
    simp only [MaxTropical.untrop_mul, MaxTropical.untrop_trop, ← WithBot.coe_add, Nat.cast_succ]
    congr 1; ring

private lemma maxTropical_monomial_trop_coe {σ : Type*} (x : σ → ℝ) (m : σ →₀ ℕ) :
    ∏ i ∈ m.support, (MaxTropical.trop (x i : WithBot ℝ)) ^ (m i) =
      MaxTropical.trop ((∑ i ∈ m.support, (m i : ℝ) * x i : ℝ) : WithBot ℝ) := by
  classical
  suffices ∀ s : Finset σ, ∏ i ∈ s, (MaxTropical.trop (x i : WithBot ℝ)) ^ (m i) =
      MaxTropical.trop ((∑ i ∈ s, (m i : ℝ) * x i : ℝ) : WithBot ℝ) from this m.support
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, maxTropical_trop_coe_pow, ih]
    exact MaxTropical.untrop_injective
      (by simp only [MaxTropical.untrop_mul, MaxTropical.untrop_trop, ← WithBot.coe_add])

private lemma maxTropical_finset_sum_trop_coe {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) : ∑ i ∈ s, MaxTropical.trop (f i : WithBot ℝ) =
      MaxTropical.trop ((s.sup' hs f : ℝ) : WithBot ℝ) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [Finset.sum_cons, ih, Finset.sup'_cons (H := hs)]
    exact MaxTropical.untrop_injective
      (by simp only [MaxTropical.untrop_add, MaxTropical.untrop_trop, ← WithBot.coe_max])

private lemma exists_uniform_real_bound {ι : Type*} (s : Finset ι) (P : ι → ℝ → Prop)
    (h : ∀ i ∈ s, ∃ R₀ : ℝ, ∀ R ≥ R₀, P i R) : ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ i ∈ s, P i R := by
  classical
  choose Rfun hRfun using h
  by_cases hs : s.Nonempty
  · refine ⟨s.sup' hs (fun i ↦ if hi : i ∈ s then Rfun i hi else 0), fun R hR i hi ↦ ?_⟩
    exact hRfun i hi R (by
      simpa [hi] using (Finset.le_sup' (fun j ↦ if hj : j ∈ s then Rfun j hj else 0) hi).trans hR)
  · exact ⟨0, fun _ _ i hi ↦
      absurd (Finset.not_nonempty_iff_eq_empty.mp hs ▸ hi) (Finset.notMem_empty i)⟩

/-! ### Evaluation congruence on tropical polynomials -/

/-- The evaluation ring congruence on `MvPolynomial σ (MaxTropical (WithBot ℝ))` associated to
`S ⊆ (σ → MaxTropical (WithBot ℝ))`. -/
def polyEvalCon (σ : Type*) (S : Set (σ → MaxTropical (WithBot ℝ))) :
    RingCon (MvPolynomial σ (MaxTropical (WithBot ℝ))) where
  r p q := ∀ x ∈ S, MvPolynomial.eval x p = MvPolynomial.eval x q
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h x hx ↦ (h x hx).symm,
    fun h₁ h₂ x hx ↦ (h₁ x hx).trans (h₂ x hx)⟩
  add' h₁ h₂ x hx := by simp [h₁ x hx, h₂ x hx]
  mul' h₁ h₂ x hx := by simp [h₁ x hx, h₂ x hx]

@[simp, grind =]
theorem polyEvalCon_apply (σ : Type*) (S : Set (σ → MaxTropical (WithBot ℝ)))
    (p q : MvPolynomial σ (MaxTropical (WithBot ℝ))) :
    polyEvalCon σ S p q ↔ ∀ x ∈ S, MvPolynomial.eval x p = MvPolynomial.eval x q := by rfl

/-- Characterization of the universal evaluation congruence `polyEvalCon σ Set.univ`. -/
theorem polyEvalCon_univ (σ : Type*) (p q : MvPolynomial σ (MaxTropical (WithBot ℝ))) :
    polyEvalCon σ Set.univ p q ↔ ∀ x, MvPolynomial.eval x p = MvPolynomial.eval x q := by simp

/-- Enlarging the evaluation set refines (decreases) the evaluation congruence. -/
theorem polyEvalCon_anti {σ : Type*} {S T : Set (σ → MaxTropical (WithBot ℝ))} (h : S ⊆ T) :
    polyEvalCon σ T ≤ polyEvalCon σ S := fun _ _ hpq x hx ↦ hpq x (h hx)

/-! ### Tropical polynomial function semiring -/

/-- The commutative semiring of tropical polynomial functions in variables indexed by `σ`,
quotienting `MvPolynomial σ (MaxTropical (WithBot ℝ))` by `polyEvalCon σ Set.univ`. -/
@[expose] def PolyFunc (σ : Type*) : Type _ := (polyEvalCon σ Set.univ).Quotient

namespace PolyFunc

/-- Commutative semiring structure on `Tropical.PolyFunc σ`. -/
noncomputable instance instCommSemiring (σ : Type*) : CommSemiring (PolyFunc σ) :=
  inferInstanceAs (CommSemiring (polyEvalCon σ Set.univ).Quotient)

/-- `MaxTropical (WithBot ℝ)`-algebra structure on `Tropical.PolyFunc σ`. -/
noncomputable instance instAlgebra (σ : Type*) : Algebra (MaxTropical (WithBot ℝ)) (PolyFunc σ) :=
  inferInstanceAs (Algebra (MaxTropical (WithBot ℝ)) (polyEvalCon σ Set.univ).Quotient)

end PolyFunc

/-- Canonical quotient algebra homomorphism from tropical polynomials to `Tropical.PolyFunc σ`. -/
noncomputable def polyFuncMk (σ : Type*) :
    MvPolynomial σ (MaxTropical (WithBot ℝ)) →ₐ[MaxTropical (WithBot ℝ)] PolyFunc σ :=
  (polyEvalCon σ Set.univ).mkₐ (MaxTropical (WithBot ℝ))

/-- `Tropical.polyFuncMk σ` is surjective. -/
theorem polyFuncMk_surjective (σ : Type*) : Function.Surjective (polyFuncMk σ) :=
  (polyEvalCon σ Set.univ).mkₐ_surjective

/-- Two tropical polynomials define the same element of `Tropical.PolyFunc σ` iff they agree at
every point of `σ → MaxTropical (WithBot ℝ)`. -/
theorem polyFuncMk_eq_iff {σ : Type*} {p q : MvPolynomial σ (MaxTropical (WithBot ℝ))} :
    polyFuncMk σ p = polyFuncMk σ q ↔ ∀ x, MvPolynomial.eval x p = MvPolynomial.eval x q := by
  change ((p : (polyEvalCon σ Set.univ).Quotient) = q) ↔ _
  rw [RingCon.eq, polyEvalCon_univ]

namespace PolyFunc

section Basic

variable {σ : Type*}

/-- Evaluation of a tropical polynomial function at `x : σ → MaxTropical (WithBot ℝ)`. -/
noncomputable def eval (x : σ → MaxTropical (WithBot ℝ)) :
    PolyFunc σ →ₐ[MaxTropical (WithBot ℝ)] MaxTropical (WithBot ℝ) :=
  (polyEvalCon σ Set.univ).liftₐ (MvPolynomial.aeval x) fun p q hpq ↦ by
    change MvPolynomial.aeval x p = MvPolynomial.aeval x q
    simpa [MvPolynomial.coe_aeval_eq_eval] using hpq x (Set.mem_univ x)

@[simp, grind =]
theorem eval_mk (x : σ → MaxTropical (WithBot ℝ)) (p : MvPolynomial σ (MaxTropical (WithBot ℝ))) :
    eval x (polyFuncMk σ p) = MvPolynomial.eval x p := by
  change (polyEvalCon σ Set.univ).liftₐ (MvPolynomial.aeval x) _ p = _
  rw [RingCon.liftₐ_mk]; exact MvPolynomial.coe_aeval_eq_eval x ▸ rfl

/-- Two tropical polynomial functions are equal if they agree at every tropical point. -/
@[ext]
theorem ext {f g : PolyFunc σ} (h : ∀ x, eval x f = eval x g) : f = g := by
  obtain ⟨p, rfl⟩ := polyFuncMk_surjective σ f
  obtain ⟨q, rfl⟩ := polyFuncMk_surjective σ g
  exact polyFuncMk_eq_iff.mpr fun x ↦ by simpa using h x

/-- A tropical polynomial function vanishes iff all of its tropical evaluations vanish. -/
theorem eval_eq_zero_iff {f : PolyFunc σ} : f = 0 ↔ ∀ x, eval x f = 0 :=
  ⟨fun hf x ↦ by simp [hf], fun h ↦ by ext x; simpa using h x⟩

/-- `Tropical.PolyFunc σ` is nontrivial since `0` and `1` have distinct evaluations. -/
instance instNontrivial (σ : Type*) : Nontrivial (PolyFunc σ) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (α := TropReal) (by
    simpa using congrArg (eval (fun _ : σ ↦ (1 : TropReal))) h)⟩⟩

/-- Evaluation of a tropical polynomial function at a finite real point `x : σ → ℝ`. -/
noncomputable def evalReal (x : σ → ℝ) :
    PolyFunc σ →ₐ[MaxTropical (WithBot ℝ)] MaxTropical (WithBot ℝ) :=
  eval (fun i ↦ MaxTropical.trop (x i : WithBot ℝ))

theorem evalReal_def (x : σ → ℝ) :
    evalReal x = eval (fun i ↦ MaxTropical.trop (x i : WithBot ℝ)) := by rfl

@[simp, grind =]
theorem evalReal_apply (x : σ → ℝ) (f : PolyFunc σ) :
    evalReal x f = eval (fun i ↦ MaxTropical.trop (x i : WithBot ℝ)) f := by rfl

theorem evalReal_mk (x : σ → ℝ) (p : MvPolynomial σ (MaxTropical (WithBot ℝ))) :
    evalReal x (polyFuncMk σ p) =
      MvPolynomial.eval (fun i ↦ MaxTropical.trop (x i : WithBot ℝ)) p := by simp

/-- Every nonzero tropical polynomial function takes a nonzero value at every real point. -/
theorem evalReal_ne_zero_of_ne_zero {f : PolyFunc σ} (hf : f ≠ 0) (x : σ → ℝ) :
    evalReal x f ≠ 0 := by
  obtain ⟨p, rfl⟩ := polyFuncMk_surjective σ f
  have hp : p ≠ 0 := fun hp0 ↦ hf (by rw [hp0, map_zero])
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp
  rw [evalReal_mk, MvPolynomial.eval_eq]
  intro hzero
  have hprod : ∏ i ∈ m.support, (MaxTropical.trop (x i : WithBot ℝ)) ^ (m i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (m i) fun h0 ↦ by
      simpa using congrArg MaxTropical.untrop h0
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hprod
    ((maxTropical_finset_sum_eq_zero_iff p.support _).mp hzero m hm)

private noncomputable def approxReal (y : σ → TropReal) (R : ℝ) (i : σ) : ℝ :=
  (MaxTropical.untrop (y i)).unbotD (-R)

private lemma trop_approxReal_of_ne_zero {y : σ → TropReal} {i : σ} (hi : y i ≠ 0) (R : ℝ) :
    MaxTropical.trop (approxReal y R i : WithBot ℝ) = y i := by
  unfold approxReal
  cases hy : MaxTropical.untrop (y i) with
  | bot => exact absurd (MaxTropical.untrop_injective hy) hi
  | coe r => exact MaxTropical.untrop_injective (by simp [hy])

private lemma approxReal_le_unbotD {y : σ → TropReal} {R : ℝ} (hR : 0 ≤ R) (i : σ) :
    approxReal y R i ≤ (MaxTropical.untrop (y i)).unbotD 0 := by
  unfold approxReal; cases MaxTropical.untrop (y i) with | bot => simp; linarith | coe _ => simp

private lemma term_approxReal_le_of_vanish (y : σ → TropReal) (p : MvPolynomial σ TropReal)
    {m : σ →₀ ℕ} (hm : m ∈ p.support) (hvan : ∃ i ∈ m.support, y i = 0) (B : ℝ) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀,
      p.coeff m * ∏ i ∈ m.support, (MaxTropical.trop (approxReal y R i : WithBot ℝ)) ^ (m i) ≤
        MaxTropical.trop (B : WithBot ℝ) := by
  classical
  cases hc : MaxTropical.untrop (p.coeff m) with
  | bot => exact absurd (MaxTropical.untrop_injective hc) (MvPolynomial.mem_support_iff.mp hm)
  | coe c =>
    obtain ⟨i₀, hi₀m, hi₀y⟩ := hvan
    let S := ∑ i ∈ m.support.erase i₀, (m i : ℝ) * (MaxTropical.untrop (y i)).unbotD 0
    refine ⟨max 0 (c + S - B), fun R hR ↦ ?_⟩
    have hR0 : 0 ≤ R := le_trans (le_max_left _ _) hR
    have hAB : c + S - B ≤ R := le_trans (le_max_right _ _) hR
    rw [show p.coeff m = MaxTropical.trop (c : WithBot ℝ) from
      MaxTropical.untrop_injective (by simp [hc]),
      maxTropical_monomial_trop_coe, ← MaxTropical.untrop_le_iff]
    simp only [MaxTropical.untrop_mul, MaxTropical.untrop_trop, ← WithBot.coe_add,
      WithBot.coe_le_coe]
    rw [← Finset.add_sum_erase m.support (fun i ↦ (m i : ℝ) * approxReal y R i) hi₀m]
    have hrest : ∑ i ∈ m.support.erase i₀, (m i : ℝ) * approxReal y R i ≤ S :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (approxReal_le_unbotD hR0 i) (Nat.cast_nonneg _)
    have hmi0 : (1 : ℝ) ≤ (m i₀ : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi₀m)
    have h0 : approxReal y R i₀ = -R := by
      simp [approxReal, show MaxTropical.untrop (y i₀) = ⊥ by simp [hi₀y]]
    have hlead : (m i₀ : ℝ) * approxReal y R i₀ ≤ -R := by rw [h0]; nlinarith
    linarith

private lemma eval_le_eval_approxReal (y : σ → TropReal) (p : MvPolynomial σ TropReal) (R : ℝ) :
    MvPolynomial.eval y p ≤
      MvPolynomial.eval (fun i ↦ MaxTropical.trop (approxReal y R i : WithBot ℝ)) p := by
  classical
  rw [MvPolynomial.eval_eq y p, maxTropical_finset_sum_le_iff]
  intro m hm
  by_cases hvan : ∃ i ∈ m.support, y i = 0
  · obtain ⟨i, him, hiy⟩ := hvan
    rw [Finset.prod_eq_zero him (by rw [hiy, zero_pow (Finsupp.mem_support_iff.mp him)]), mul_zero]
    exact MaxTropical.untrop_le_iff.mp bot_le
  · push Not at hvan
    have heq : ∏ i ∈ m.support, (MaxTropical.trop (approxReal y R i : WithBot ℝ)) ^ (m i) =
        ∏ i ∈ m.support, (y i) ^ (m i) :=
      Finset.prod_congr rfl fun i hi ↦ by rw [trop_approxReal_of_ne_zero (hvan i hi) R]
    rw [← heq, MvPolynomial.eval_eq]
    exact maxTropical_le_finset_sum_of_mem
      (fun m ↦ p.coeff m *
        ∏ i ∈ m.support, (MaxTropical.trop (approxReal y R i : WithBot ℝ)) ^ (m i)) hm

private lemma eval_approxReal_le_eventually (y : σ → TropReal) (p : MvPolynomial σ TropReal)
    (B : ℝ) (hB : MvPolynomial.eval y p ≤ MaxTropical.trop (B : WithBot ℝ)) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀,
      MvPolynomial.eval (fun i ↦ MaxTropical.trop (approxReal y R i : WithBot ℝ)) p ≤
        MaxTropical.trop (B : WithBot ℝ) := by
  classical
  obtain ⟨R₀, hR₀⟩ := exists_uniform_real_bound p.support
    (fun m R ↦ p.coeff m * ∏ i ∈ m.support,
      (MaxTropical.trop (approxReal y R i : WithBot ℝ)) ^ (m i) ≤ MaxTropical.trop (B : WithBot ℝ))
    fun m hm ↦ by
      by_cases hvan : ∃ i ∈ m.support, y i = 0
      · exact term_approxReal_le_of_vanish y p hm hvan B
      · push Not at hvan
        refine ⟨0, fun R _ ↦ ?_⟩
        rw [Finset.prod_congr rfl fun i hi ↦ by rw [trop_approxReal_of_ne_zero (hvan i hi) R]]
        refine le_trans ?_ hB
        rw [MvPolynomial.eval_eq]
        exact maxTropical_le_finset_sum_of_mem
          (fun m ↦ p.coeff m * ∏ i ∈ m.support, (y i) ^ (m i)) hm
  exact ⟨R₀, fun R hR ↦ by rw [MvPolynomial.eval_eq, maxTropical_finset_sum_le_iff]; exact hR₀ R hR⟩

private lemma eval_le_of_approx_eq {y : σ → TropReal} {p q : MvPolynomial σ TropReal}
    (hR : ∀ R : ℝ,
      MvPolynomial.eval (fun i ↦ MaxTropical.trop (approxReal y R i : WithBot ℝ)) p =
        MvPolynomial.eval (fun i ↦ MaxTropical.trop (approxReal y R i : WithBot ℝ)) q) :
    MvPolynomial.eval y p ≤ MvPolynomial.eval y q := by
  cases hq : MaxTropical.untrop (MvPolynomial.eval y q) with
  | coe v =>
    have hqv : MvPolynomial.eval y q = MaxTropical.trop (v : WithBot ℝ) :=
      MaxTropical.untrop_injective (by simp [hq])
    obtain ⟨R₀, hR₀⟩ := eval_approxReal_le_eventually y q v (hqv ▸ le_rfl)
    exact (eval_le_eval_approxReal y p R₀).trans
      ((hR R₀).trans_le ((hR₀ R₀ le_rfl).trans_eq hqv.symm))
  | bot =>
    cases hp : MaxTropical.untrop (MvPolynomial.eval y p) with
    | bot => exact MaxTropical.untrop_le_iff.mp (by simp [hp, hq])
    | coe u =>
      have hq0 : MvPolynomial.eval y q = 0 := MaxTropical.untrop_injective hq
      obtain ⟨R₀, hR₀⟩ := eval_approxReal_le_eventually y q (u - 1)
        (hq0 ▸ MaxTropical.untrop_le_iff.mp bot_le)
      have hle : MvPolynomial.eval y p ≤ MaxTropical.trop ((u - 1 : ℝ) : WithBot ℝ) :=
        (eval_le_eval_approxReal y p R₀).trans ((hR R₀).trans_le (hR₀ R₀ le_rfl))
      rw [← MaxTropical.untrop_le_iff, hp, MaxTropical.untrop_trop, WithBot.coe_le_coe] at hle
      linarith

/-- Two tropical polynomial functions that agree at every finite real point are equal. -/
theorem eval_eq_of_evalReal_eq {f g : PolyFunc σ}
    (h : ∀ x : σ → ℝ, evalReal x f = evalReal x g) : f = g := by
  obtain ⟨p, rfl⟩ := polyFuncMk_surjective σ f
  obtain ⟨q, rfl⟩ := polyFuncMk_surjective σ g
  refine polyFuncMk_eq_iff.mpr fun y ↦ ?_
  have hR : ∀ R : ℝ,
      MvPolynomial.eval (fun i ↦ MaxTropical.trop (approxReal y R i : WithBot ℝ)) p =
        MvPolynomial.eval (fun i ↦ MaxTropical.trop (approxReal y R i : WithBot ℝ)) q :=
    fun R ↦ by simpa [evalReal_mk] using h (approxReal y R)
  exact le_antisymm (eval_le_of_approx_eq hR) (eval_le_of_approx_eq fun R ↦ (hR R).symm)

/-- Real-point extensionality for `Tropical.PolyFunc σ`. -/
theorem ext_real {f g : PolyFunc σ} (h : ∀ x : σ → ℝ, evalReal x f = evalReal x g) : f = g :=
  eval_eq_of_evalReal_eq h

/-- `Tropical.PolyFunc σ` is multiplicatively cancellative for nonzero factors. -/
instance instIsCancelMulZero (σ : Type*) : IsCancelMulZero (PolyFunc σ) where
  mul_left_cancel_of_ne_zero {a} ha {b c} h := ext_real fun x ↦
    mul_left_cancel₀ (evalReal_ne_zero_of_ne_zero ha x)
      (by simpa [map_mul] using congrArg (evalReal x) h)
  mul_right_cancel_of_ne_zero {a} ha {b c} h := ext_real fun x ↦
    mul_right_cancel₀ (evalReal_ne_zero_of_ne_zero ha x)
      (by simpa [map_mul] using congrArg (evalReal x) h)

/-- `Tropical.PolyFunc σ` has no zero divisors. -/
instance instNoZeroDivisors (σ : Type*) : NoZeroDivisors (PolyFunc σ) := inferInstance

end Basic

section Universal

variable {σ S : Type*} [CommSemiring S] [Algebra (MaxTropical (WithBot ℝ)) S]
variable (φ : MvPolynomial σ (MaxTropical (WithBot ℝ)) →ₐ[MaxTropical (WithBot ℝ)] S)
variable (hker : polyEvalCon σ Set.univ ≤ RingCon.ker φ.toRingHom)

/-- Universal property of `Tropical.PolyFunc σ`: any `MaxTropical (WithBot ℝ)`-algebra
homomorphism out of `MvPolynomial σ (MaxTropical (WithBot ℝ))` whose kernel contains
`polyEvalCon σ Set.univ` factors uniquely through `polyFuncMk σ`. -/
noncomputable def liftAlgHom : PolyFunc σ →ₐ[MaxTropical (WithBot ℝ)] S :=
  (polyEvalCon σ Set.univ).liftₐ φ hker

@[simp, grind =]
theorem liftAlgHom_mk (p : MvPolynomial σ (MaxTropical (WithBot ℝ))) :
    liftAlgHom φ hker (polyFuncMk σ p) = φ p := (polyEvalCon σ Set.univ).liftₐ_mk φ hker p

/-- Two `MaxTropical (WithBot ℝ)`-algebra homomorphisms out of `Tropical.PolyFunc σ` agree if
their compositions with `polyFuncMk σ` agree. -/
theorem algHom_ext {T : Type*} [Semiring T] [Algebra (MaxTropical (WithBot ℝ)) T]
    {ψ₁ ψ₂ : PolyFunc σ →ₐ[MaxTropical (WithBot ℝ)] T}
    (h : ψ₁.comp (polyFuncMk σ) = ψ₂.comp (polyFuncMk σ)) : ψ₁ = ψ₂ :=
  RingCon.Quotient.hom_extₐ h

end Universal

end PolyFunc

/-! ### Tropical rational function semifield -/

/-- The commutative semifield of tropical rational functions in variables indexed by `σ`,
constructed as the localization of `Tropical.PolyFunc σ` at `nonZeroDivisors (PolyFunc σ)`. -/
@[expose] def RatFunc (σ : Type*) : Type _ := Localization (nonZeroDivisors (PolyFunc σ))

namespace RatFunc

private lemma mem_nonZeroDivisors_iff_ne_zero {σ : Type*} {f : PolyFunc σ} :
    f ∈ nonZeroDivisors (PolyFunc σ) ↔ f ≠ 0 := by
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun hf hf0 ↦ one_ne_zero (hf.1 1 (by simp [hf0])),
    fun hf ↦ ⟨fun _ hx ↦ (mul_eq_zero.mp hx).resolve_left hf,
      fun _ hx ↦ (mul_eq_zero.mp hx).resolve_right hf⟩⟩

private lemma loc_r_iff_mul_eq {σ : Type*} {a c : PolyFunc σ}
    {b d : nonZeroDivisors (PolyFunc σ)} :
    Localization.r (nonZeroDivisors (PolyFunc σ)) (a, b) (c, d) ↔ a * d.val = c * b.val := by
  rw [Localization.r_iff_exists]
  exact ⟨fun ⟨t, ht⟩ ↦ mul_left_cancel₀ (mem_nonZeroDivisors_iff_ne_zero.mp t.property)
    (by simpa [mul_assoc, mul_left_comm, mul_comm] using ht),
    fun h ↦ ⟨1, by simpa [mul_comm] using h⟩⟩

/-- Commutative semiring structure on `Tropical.RatFunc σ`. -/
noncomputable instance instCommSemiring (σ : Type*) : CommSemiring (RatFunc σ) :=
  (inferInstance : CommSemiring (Localization (nonZeroDivisors (PolyFunc σ))))

/-- Commutative semifield structure on `Tropical.RatFunc σ`. -/
noncomputable instance instSemifield (σ : Type*) : Semifield (RatFunc σ) := by
  classical
  exact
    { inv := fun z ↦ Localization.liftOn z
        (fun a b ↦ if h : a = 0 then (0 : Localization (nonZeroDivisors (PolyFunc σ)))
          else Localization.mk b.val ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr h⟩)
        (fun {a c b d} hr ↦ by
          rw [loc_r_iff_mul_eq] at hr
          have hb : (b : PolyFunc σ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.property
          have hd : (d : PolyFunc σ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.property
          by_cases ha : a = 0
          · have hc : c = 0 := (mul_eq_zero.mp (by simpa [ha] using hr.symm)).resolve_right hb
            simp only [ha, hc, ↓reduceDIte]; rfl
          · have hc : c ≠ 0 := fun hc0 ↦ mul_ne_zero ha hd (by simpa [hc0] using hr)
            simp only [ha, hc, ↓reduceDIte]
            change (Localization.mk b.val ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩ :
              Localization (nonZeroDivisors (PolyFunc σ))) =
              Localization.mk d.val ⟨c, mem_nonZeroDivisors_iff_ne_zero.mpr hc⟩
            rw [Localization.mk_eq_mk_iff, loc_r_iff_mul_eq]; simpa [mul_comm] using hr.symm)
      exists_pair_ne := ⟨0, 1, fun h ↦ by
        have h' : (Localization.mk (0 : PolyFunc σ) 1 :
            Localization (nonZeroDivisors (PolyFunc σ))) = Localization.mk 1 1 :=
          (Localization.mk_zero 1).trans (h.trans (Localization.mk_one).symm)
        rw [Localization.mk_eq_mk_iff, loc_r_iff_mul_eq] at h'; simp at h'⟩
      inv_zero := by
        have hmk : (0 : Localization (nonZeroDivisors (PolyFunc σ))) = Localization.mk 0 1 :=
          (Localization.mk_zero 1).symm
        change Localization.liftOn (0 : Localization (nonZeroDivisors (PolyFunc σ))) _ _ = 0
        refine (congrArg (fun t ↦ Localization.liftOn t _ _) hmk).trans ?_
        rw [Localization.liftOn_mk]; simp only [↓reduceDIte]; rfl
      mul_inv_cancel := fun z hz ↦ by
        induction z using Localization.induction_on with
        | H x =>
          rcases x with ⟨a, b⟩
          have ha : a ≠ 0 := fun ha0 ↦ hz (ha0 ▸ Localization.mk_zero b)
          change Localization.mk a b *
            (if h : a = 0 then (0 : Localization (nonZeroDivisors (PolyFunc σ)))
             else Localization.mk b.val ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr h⟩) =
            (1 : Localization (nonZeroDivisors (PolyFunc σ)))
          split_ifs with h0
          · exact absurd h0 ha
          · rw [Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
              loc_r_iff_mul_eq]; simp [mul_comm]
      nnqsmul := _ }

/-- `Tropical.PolyFunc σ`-algebra structure on `Tropical.RatFunc σ`. -/
noncomputable instance instAlgebraPolyFunc (σ : Type*) : Algebra (PolyFunc σ) (RatFunc σ) :=
  (inferInstance : Algebra (PolyFunc σ) (Localization (nonZeroDivisors (PolyFunc σ))))

/-- `MaxTropical (WithBot ℝ)`-algebra structure on `Tropical.RatFunc σ`. -/
noncomputable instance instAlgebraTropReal (σ : Type*) :
    Algebra (MaxTropical (WithBot ℝ)) (RatFunc σ) :=
  (inferInstance : Algebra (MaxTropical (WithBot ℝ)) (Localization (nonZeroDivisors (PolyFunc σ))))

/-- Scalar tower `MaxTropical (WithBot ℝ) → PolyFunc σ → RatFunc σ`. -/
instance instIsScalarTower (σ : Type*) :
    IsScalarTower (MaxTropical (WithBot ℝ)) (PolyFunc σ) (RatFunc σ) :=
  (inferInstance : IsScalarTower (MaxTropical (WithBot ℝ)) (PolyFunc σ)
    (Localization (nonZeroDivisors (PolyFunc σ))))

/-- `Tropical.RatFunc σ` is the localization of `Tropical.PolyFunc σ` at nonzero elements. -/
instance instIsLocalization (σ : Type*) :
    IsLocalization (nonZeroDivisors (PolyFunc σ)) (RatFunc σ) :=
  (inferInstance :
    IsLocalization (nonZeroDivisors (PolyFunc σ)) (Localization (nonZeroDivisors (PolyFunc σ))))

section Eval
variable {σ : Type*}

/-- Canonical `MaxTropical (WithBot ℝ)`-algebra embedding `PolyFunc σ →ₐ RatFunc σ`. -/
noncomputable def ofPolyFunc (σ : Type*) : PolyFunc σ →ₐ[MaxTropical (WithBot ℝ)] RatFunc σ :=
  IsScalarTower.toAlgHom (MaxTropical (WithBot ℝ)) (PolyFunc σ) (RatFunc σ)

theorem ofPolyFunc_def (σ : Type*) :
    (ofPolyFunc σ : PolyFunc σ → RatFunc σ) = algebraMap (PolyFunc σ) (RatFunc σ) := by rfl

/-- `Tropical.RatFunc.ofPolyFunc σ` is injective. -/
theorem ofPolyFunc_injective (σ : Type*) : Function.Injective (ofPolyFunc σ) := fun _ _ hfg ↦ by
  rw [ofPolyFunc_def] at hfg
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (nonZeroDivisors (PolyFunc σ)) (RatFunc σ)).mp hfg
  exact mul_left_cancel₀ (mem_nonZeroDivisors_iff_ne_zero.mp c.property) hc

@[simp]
theorem ofPolyFunc_eq_zero_iff {f : PolyFunc σ} : ofPolyFunc σ f = 0 ↔ f = 0 :=
  ⟨fun h ↦ ofPolyFunc_injective σ (by simpa using h), fun h ↦ by simp [h]⟩

/-- The `i`-th coordinate tropical rational function. -/
noncomputable def X (i : σ) : RatFunc σ := ofPolyFunc σ (polyFuncMk σ (MvPolynomial.X i))

theorem X_def (i : σ) : X i = ofPolyFunc σ (polyFuncMk σ (MvPolynomial.X i)) := by rfl

/-- Constant tropical rational functions. -/
noncomputable def C (σ : Type*) :
    MaxTropical (WithBot ℝ) →ₐ[MaxTropical (WithBot ℝ)] RatFunc σ :=
  Algebra.ofId (MaxTropical (WithBot ℝ)) (RatFunc σ)

/-- Every tropical rational function is a quotient `ofPolyFunc σ a / ofPolyFunc σ b`, `b ≠ 0`. -/
theorem exists_eq_div (f : RatFunc σ) :
    ∃ (a b : PolyFunc σ), b ≠ 0 ∧ f = ofPolyFunc σ a / ofPolyFunc σ b := by
  obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (PolyFunc σ)) f
  have hb : (b : PolyFunc σ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.property
  exact ⟨a, b, hb, (eq_div_iff (mt ofPolyFunc_eq_zero_iff.mp hb)).mpr h⟩

/-- Every nonzero tropical rational function is a quotient of two nonzero polynomial functions. -/
theorem exists_eq_div_ne_zero {f : RatFunc σ} (hf : f ≠ 0) :
    ∃ (a b : PolyFunc σ), a ≠ 0 ∧ b ≠ 0 ∧ f = ofPolyFunc σ a / ofPolyFunc σ b := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_div f
  exact ⟨a, b, fun ha0 ↦ hf (by simp [ha0]), hb, rfl⟩

/-- Evaluation of a tropical rational function at a finite real point `x : σ → ℝ`. -/
noncomputable def evalReal (x : σ → ℝ) :
    RatFunc σ →ₐ[MaxTropical (WithBot ℝ)] MaxTropical (WithBot ℝ) :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors (PolyFunc σ)) (f := PolyFunc.evalReal x) fun b ↦
    IsUnit.mk0 _ (PolyFunc.evalReal_ne_zero_of_ne_zero
      (mem_nonZeroDivisors_iff_ne_zero.mp b.property) x)

@[simp, grind =]
theorem evalReal_ofPolyFunc (x : σ → ℝ) (f : PolyFunc σ) :
    evalReal x (ofPolyFunc σ f) = PolyFunc.evalReal x f := by
  change IsLocalization.liftAlgHom (M := nonZeroDivisors (PolyFunc σ))
    (f := PolyFunc.evalReal x) _ (algebraMap (PolyFunc σ) (RatFunc σ) f) = _
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]; rfl

@[simp, grind =]
theorem evalReal_X (x : σ → ℝ) (i : σ) :
    evalReal x (X i) = MaxTropical.trop (x i : WithBot ℝ) := by simp [X]

@[simp, grind =]
theorem evalReal_C (x : σ → ℝ) (c : MaxTropical (WithBot ℝ)) : evalReal x (C σ c) = c :=
  AlgHom.commutes (evalReal x) c

theorem evalReal_inv (x : σ → ℝ) (f : RatFunc σ) : evalReal x f⁻¹ = (evalReal x f)⁻¹ :=
  map_inv₀ (evalReal x) f

theorem evalReal_div (x : σ → ℝ) (f g : RatFunc σ) :
    evalReal x (f / g) = evalReal x f / evalReal x g := map_div₀ (evalReal x) f g

/-- Every nonzero tropical rational function takes a nonzero value at every real point. -/
theorem evalReal_ne_zero_of_ne_zero {f : RatFunc σ} (hf : f ≠ 0) (x : σ → ℝ) :
    evalReal x f ≠ 0 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_eq_div_ne_zero hf
  rw [evalReal_div, evalReal_ofPolyFunc, evalReal_ofPolyFunc]
  exact div_ne_zero (PolyFunc.evalReal_ne_zero_of_ne_zero ha x)
    (PolyFunc.evalReal_ne_zero_of_ne_zero hb x)

/-- Two tropical rational functions that agree at every real point `x : σ → ℝ` are equal. -/
@[ext]
theorem ext_real {f g : RatFunc σ} (h : ∀ x : σ → ℝ, evalReal x f = evalReal x g) : f = g := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_div f
  obtain ⟨c, d, hd, rfl⟩ := exists_eq_div g
  rw [div_eq_div_iff (mt ofPolyFunc_eq_zero_iff.mp hb) (mt ofPolyFunc_eq_zero_iff.mp hd),
    ← map_mul, ← map_mul]
  refine congrArg (ofPolyFunc σ) (PolyFunc.ext_real fun x ↦ ?_)
  have hx := h x
  simp only [evalReal_div, evalReal_ofPolyFunc] at hx
  rw [div_eq_div_iff (PolyFunc.evalReal_ne_zero_of_ne_zero hb x)
    (PolyFunc.evalReal_ne_zero_of_ne_zero hd x)] at hx
  simpa only [map_mul] using hx

/-- Real-valued evaluation of a tropical rational function at `x : σ → ℝ` (defaulting to `0` at
the zero rational function). -/
noncomputable def evalToReal (f : RatFunc σ) (x : σ → ℝ) : ℝ :=
  (MaxTropical.untrop (evalReal x f)).unbotD 0

theorem evalToReal_def (f : RatFunc σ) (x : σ → ℝ) :
    evalToReal f x = (MaxTropical.untrop (evalReal x f)).unbotD 0 := by rfl

/-- For a nonzero tropical rational function `f`, `evalToReal f x` lifts back to `evalReal x f`. -/
theorem trop_evalToReal_of_ne_zero {f : RatFunc σ} (hf : f ≠ 0) (x : σ → ℝ) :
    MaxTropical.trop (evalToReal f x : WithBot ℝ) = evalReal x f := by
  rw [evalToReal_def]
  cases h : MaxTropical.untrop (evalReal x f) with
  | bot => exact absurd (MaxTropical.untrop_injective h) (evalReal_ne_zero_of_ne_zero hf x)
  | coe r => exact MaxTropical.untrop_injective (by simp [h])

@[simp]
theorem evalToReal_X (i : σ) (x : σ → ℝ) : evalToReal (X i) x = x i := by simp [evalToReal_def]

@[simp]
theorem evalToReal_C_trop (c : ℝ) (x : σ → ℝ) :
    evalToReal (C σ (MaxTropical.trop (c : WithBot ℝ))) x = c := by simp [evalToReal_def]

private lemma evalToReal_eq_of_trop {f : RatFunc σ} (hf : f ≠ 0) {x : σ → ℝ} {r : ℝ}
    (h : evalReal x f = MaxTropical.trop (r : WithBot ℝ)) : evalToReal f x = r :=
  WithBot.coe_injective (MaxTropical.trop_injective ((trop_evalToReal_of_ne_zero hf x).trans h))

/-- For nonzero tropical rational functions, `evalToReal` sends division to subtraction. -/
theorem evalToReal_div_of_ne_zero {f g : RatFunc σ} (hf : f ≠ 0) (hg : g ≠ 0) (x : σ → ℝ) :
    evalToReal (f / g) x = evalToReal f x - evalToReal g x :=
  evalToReal_eq_of_trop (div_ne_zero hf hg) (by
    rw [evalReal_div, ← trop_evalToReal_of_ne_zero hf x, ← trop_evalToReal_of_ne_zero hg x,
      MaxTropical.div_trop_coe])

/-- For nonzero tropical rational functions, `evalToReal` sends multiplication to addition. -/
theorem evalToReal_mul_of_ne_zero {f g : RatFunc σ} (hf : f ≠ 0) (hg : g ≠ 0) (x : σ → ℝ) :
    evalToReal (f * g) x = evalToReal f x + evalToReal g x :=
  evalToReal_eq_of_trop (mul_ne_zero hf hg) (by
    rw [map_mul, ← trop_evalToReal_of_ne_zero hf x, ← trop_evalToReal_of_ne_zero hg x]
    exact MaxTropical.untrop_injective (by simp [← WithBot.coe_add]))

/-- For a nonzero tropical rational function, `evalToReal` sends inversion to negation. -/
theorem evalToReal_inv_of_ne_zero {f : RatFunc σ} (hf : f ≠ 0) (x : σ → ℝ) :
    evalToReal f⁻¹ x = -evalToReal f x :=
  evalToReal_eq_of_trop (inv_ne_zero hf) (by
    rw [evalReal_inv, ← trop_evalToReal_of_ne_zero hf x, MaxTropical.inv_trop_coe])

/-- For nonzero tropical rational functions, `evalToReal` sends tropical addition to `max`. -/
theorem evalToReal_add_of_ne_zero {f g : RatFunc σ} (hf : f ≠ 0) (hg : g ≠ 0) (x : σ → ℝ) :
    evalToReal (f + g) x = max (evalToReal f x) (evalToReal g x) := by
  have hfg : f + g ≠ 0 := fun h0 ↦ by
    have hx := congrArg (evalReal (fun _ ↦ 0)) h0
    rw [map_add, map_zero, maxTropical_add_eq_zero_iff] at hx
    exact evalReal_ne_zero_of_ne_zero hf (fun _ ↦ 0) hx.1
  exact evalToReal_eq_of_trop hfg (by
    rw [map_add, ← trop_evalToReal_of_ne_zero hf x, ← trop_evalToReal_of_ne_zero hg x]
    exact MaxTropical.untrop_injective
      (by simp only [MaxTropical.untrop_add, MaxTropical.untrop_trop, ← WithBot.coe_max]))

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sup'_real {ι X : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    simpa only [Finset.sup'_cons (H := hs)] using
      (hf a (Finset.mem_cons_self a s)).max (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuous_evalToReal_ofPolyFunc {a : PolyFunc σ} (ha : a ≠ 0) :
    Continuous (fun x : σ → ℝ ↦ evalToReal (ofPolyFunc σ a) x) := by
  obtain ⟨p, rfl⟩ := polyFuncMk_surjective σ a
  have hp : p ≠ 0 := fun hp0 ↦ ha (by rw [hp0, map_zero])
  have hsup : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  rw [show (fun x : σ → ℝ ↦ evalToReal (ofPolyFunc σ (polyFuncMk σ p)) x) =
      fun x : σ → ℝ ↦ p.support.sup' hsup fun m ↦
        (MaxTropical.untrop (p.coeff m)).unbotD 0 + ∑ i ∈ m.support, (m i : ℝ) * x i from by
    funext x
    have hterm : ∀ m ∈ p.support,
        p.coeff m * ∏ i ∈ m.support, (MaxTropical.trop (x i : WithBot ℝ)) ^ (m i) =
          MaxTropical.trop ((((MaxTropical.untrop (p.coeff m)).unbotD 0 +
            ∑ i ∈ m.support, (m i : ℝ) * x i : ℝ)) : WithBot ℝ) := fun m hm ↦ by
      rw [maxTropical_monomial_trop_coe]
      cases hc : MaxTropical.untrop (p.coeff m) with
      | bot => exact absurd (MaxTropical.untrop_injective hc) (MvPolynomial.mem_support_iff.mp hm)
      | coe c => exact MaxTropical.untrop_injective (by simp [hc, ← WithBot.coe_add])
    rw [evalToReal_def, evalReal_ofPolyFunc, PolyFunc.evalReal_mk, MvPolynomial.eval_eq,
      Finset.sum_congr rfl hterm, maxTropical_finset_sum_trop_coe hsup, MaxTropical.untrop_trop,
      WithBot.unbotD_coe]]
  refine continuous_finset_sup'_real hsup _ fun m _ ↦ continuous_const.add ?_
  exact continuous_finset_sum_real m.support _ fun i _ ↦ continuous_const.mul (continuous_apply i)

/-- Every nonzero tropical rational function induces a continuous real-valued function on
`σ → ℝ`. -/
theorem continuous_evalToReal {f : RatFunc σ} (hf : f ≠ 0) :
    Continuous (fun x : σ → ℝ ↦ evalToReal f x) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_eq_div_ne_zero hf
  rw [show (fun x : σ → ℝ ↦ evalToReal (ofPolyFunc σ a / ofPolyFunc σ b) x) =
      fun x : σ → ℝ ↦ evalToReal (ofPolyFunc σ a) x - evalToReal (ofPolyFunc σ b) x from
    funext fun x ↦ evalToReal_div_of_ne_zero (mt ofPolyFunc_eq_zero_iff.mp ha)
      (mt ofPolyFunc_eq_zero_iff.mp hb) x]
  exact (continuous_evalToReal_ofPolyFunc ha).sub (continuous_evalToReal_ofPolyFunc hb)

end Eval

section Universal
variable {σ K : Type*} [Semifield K] [Algebra (MaxTropical (WithBot ℝ)) K]

/-- Universal property of `Tropical.RatFunc σ` for homomorphisms out of `Tropical.PolyFunc σ`. -/
noncomputable def liftAlgHomOfPolyFunc (φ : PolyFunc σ →ₐ[MaxTropical (WithBot ℝ)] K)
    (hφ : ∀ p : PolyFunc σ, p ≠ 0 → φ p ≠ 0) : RatFunc σ →ₐ[MaxTropical (WithBot ℝ)] K :=
  IsLocalization.liftAlgHom (M := nonZeroDivisors (PolyFunc σ)) (f := φ) fun b ↦
    IsUnit.mk0 _ (hφ b.val (mem_nonZeroDivisors_iff_ne_zero.mp b.property))

@[simp, grind =]
theorem liftAlgHomOfPolyFunc_ofPolyFunc (φ : PolyFunc σ →ₐ[MaxTropical (WithBot ℝ)] K)
    (hφ : ∀ p : PolyFunc σ, p ≠ 0 → φ p ≠ 0) (p : PolyFunc σ) :
    liftAlgHomOfPolyFunc φ hφ (ofPolyFunc σ p) = φ p := by
  change IsLocalization.liftAlgHom (M := nonZeroDivisors (PolyFunc σ))
    (f := φ) _ (algebraMap (PolyFunc σ) (RatFunc σ) p) = _
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]; rfl

section FromEval
variable (φ : MvPolynomial σ (MaxTropical (WithBot ℝ)) →ₐ[MaxTropical (WithBot ℝ)] K)
variable (hker : polyEvalCon σ Set.univ ≤ RingCon.ker φ.toRingHom)
variable (hnz : ∀ p, ¬ polyEvalCon σ Set.univ p 0 → φ p ≠ 0)

/-- Universal property of `Tropical.RatFunc σ` from `MvPolynomial σ (MaxTropical (WithBot ℝ))`. -/
noncomputable def liftFromEval : RatFunc σ →ₐ[MaxTropical (WithBot ℝ)] K :=
  liftAlgHomOfPolyFunc (PolyFunc.liftAlgHom φ hker) fun f hf ↦ by
    obtain ⟨p, rfl⟩ := polyFuncMk_surjective σ f
    rw [PolyFunc.liftAlgHom_mk]
    exact hnz p fun hcon ↦ hf (by
      rw [← map_zero (polyFuncMk σ), polyFuncMk_eq_iff]; exact (polyEvalCon_univ σ p 0).mp hcon)

@[simp, grind =]
theorem liftFromEval_ofPolyFunc_mk (p : MvPolynomial σ (MaxTropical (WithBot ℝ))) :
    liftFromEval φ hker hnz (ofPolyFunc σ (polyFuncMk σ p)) = φ p := by simp [liftFromEval]

@[simp]
theorem liftFromEval_X (i : σ) : liftFromEval φ hker hnz (X i) = φ (MvPolynomial.X i) :=
  liftFromEval_ofPolyFunc_mk φ hker hnz (MvPolynomial.X i)
end FromEval

/-- Uniqueness of `MaxTropical (WithBot ℝ)`-algebra homomorphisms out of `Tropical.RatFunc σ`:
two homomorphisms agreeing on all coordinate functions `X i` are equal. -/
theorem algHom_ext {S : Type*} [CommSemiring S] [Algebra (MaxTropical (WithBot ℝ)) S]
    {ψ₁ ψ₂ : RatFunc σ →ₐ[MaxTropical (WithBot ℝ)] S}
    (h : ∀ i : σ, ψ₁ (X i) = ψ₂ (X i)) : ψ₁ = ψ₂ :=
  IsLocalization.algHom_ext (nonZeroDivisors (PolyFunc σ))
    (PolyFunc.algHom_ext (MvPolynomial.algHom_ext h))
end Universal
end RatFunc

/-! ### Non-cancellativity witness for formal tropical polynomials -/

/-- Explicit witness that `MvPolynomial (Fin 1) (MaxTropical (WithBot ℝ))` is not multiplicatively
cancellative: `(X + 1) * (X^2 + trop(-2) * X + 1) = (X + 1) * (X^2 + trop(-1) * X + 1)` while the
second factors are distinct. -/
theorem exists_noncancel_mvPolynomial_fin_one :
    ∃ p q₁ q₂ : MvPolynomial (Fin 1) (MaxTropical (WithBot ℝ)),
      p ≠ 0 ∧ p * q₁ = p * q₂ ∧ q₁ ≠ q₂ := by
  let x : MvPolynomial (Fin 1) TropReal := MvPolynomial.X 0
  let c₂ : TropReal := MaxTropical.trop ((-2 : ℝ) : WithBot ℝ)
  let c₁ : TropReal := MaxTropical.trop ((-1 : ℝ) : WithBot ℝ)
  let p := x + 1
  let q₁ := x ^ 2 + MvPolynomial.C c₂ * x + 1; let q₂ := x ^ 2 + MvPolynomial.C c₁ * x + 1
  have h1c : ∀ r : ℝ, r ≤ 0 → (1 : TropReal) + MaxTropical.trop (r : WithBot ℝ) = 1 :=
    fun r hr ↦ MaxTropical.untrop_injective <| by
      change max ((0 : ℝ) : WithBot ℝ) (r : WithBot ℝ) = ((0 : ℝ) : WithBot ℝ)
      rw [← WithBot.coe_max]; exact congrArg WithBot.some (max_eq_left hr)
  have hp : p ≠ 0 := fun h0 ↦ by
    simpa [p, x] using congrArg (fun f : MvPolynomial (Fin 1) TropReal ↦ f.coeff 0) h0
  have hmul : ∀ c : TropReal, (1 : TropReal) + c = 1 →
      p * (x ^ 2 + MvPolynomial.C c * x + 1) = x ^ 3 + x ^ 2 + x + 1 := fun c hc ↦ by
    rw [show p * (x ^ 2 + MvPolynomial.C c * x + 1) =
        x ^ 3 + MvPolynomial.C (1 + c) * x ^ 2 + MvPolynomial.C (1 + c) * x + 1 by
      rw [map_add, map_one]; ring, hc, map_one, one_mul, one_mul]
  have hneq : q₁ ≠ q₂ := fun heq ↦ by
    have hcoeff := congrArg (fun f : MvPolynomial (Fin 1) TropReal ↦
      f.coeff (Finsupp.single (0 : Fin 1) 1)) heq
    have hx2 : (x ^ 2).coeff (Finsupp.single (0 : Fin 1) 1) = 0 := by
      rw [show x ^ 2 = MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 2) (1 : TropReal) from
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right_iff.mpr fun h ↦ by simpa using congrArg (fun m : Fin 1 →₀ ℕ ↦ m 0) h]
    have h1 : (1 : MvPolynomial (Fin 1) TropReal).coeff (Finsupp.single (0 : Fin 1) 1) = 0 := by
      rw [MvPolynomial.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ by simpa using congrArg (fun m : Fin 1 →₀ ℕ ↦ m 0) h]
    have hq : ∀ c : TropReal,
        (x ^ 2 + MvPolynomial.C c * x + 1).coeff (Finsupp.single (0 : Fin 1) 1) = c := fun c ↦ by
      simp [x, hx2, h1, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    rw [hq c₂, hq c₁] at hcoeff
    have hreal := WithBot.coe_injective (MaxTropical.trop_injective hcoeff); norm_num at hreal
  exact ⟨p, q₁, q₂, hp, (hmul c₂ (h1c (-2) (by norm_num))).trans
    (hmul c₁ (h1c (-1) (by norm_num))).symm, hneq⟩

/-- The formal univariate tropical polynomial semiring
`MvPolynomial (Fin 1) (MaxTropical (WithBot ℝ))` does not satisfy `IsCancelMulZero`. -/
theorem not_isCancelMulZero_mvPolynomial_fin_one :
    ¬ IsCancelMulZero (MvPolynomial (Fin 1) (MaxTropical (WithBot ℝ))) := fun _ ↦ by
  obtain ⟨p, q₁, q₂, hp, hmul, hneq⟩ := exists_noncancel_mvPolynomial_fin_one
  exact hneq (mul_left_cancel₀ hp hmul)

end Tropical

end
