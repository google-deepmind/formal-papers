module

public import Mathlib.SetTheory.Cardinal.ToNat
public import Mathlib.SetTheory.Ordinal.CantorNormalForm

/-!
# Base-$\omega$ Cantor Normal Forms as Finitely Supported Coefficient Functions

This module formalizes the base-$\omega$ Cantor normal form representation of ordinals as finitely
supported natural-valued coefficient functions `Ordinal →₀ ℕ` (`Ordinal.cnfCoeff`,
`Ordinal.cnfEval`, `Ordinal.cnfEquiv`), together with monomial and separated-support evaluation
identities, principal $\omega$-power support bounds, and the reverse lexicographic order
characterization of the ordinal well-ordering (`Ordinal.cnfEval_lt_cnfEval_iff`,
`Ordinal.lt_iff_exists_cnfCoeff_lt`).

## Main declarations

- `Ordinal.cnfCoeff`: base-$\omega$ Cantor normal form coefficient function `Ordinal →₀ ℕ`.
- `Ordinal.cnfEval`: evaluation of a finitely supported function `Ordinal →₀ ℕ` as a base-$\omega$
  ordinal expansion.
- `Ordinal.cnfEquiv`: canonical bijection `Ordinal ≃ (Ordinal →₀ ℕ)` via base-$\omega$ Cantor
  normal form.
- `Ordinal.cnfEval_lt_cnfEval_iff`, `Ordinal.lt_iff_exists_cnfCoeff_lt`: reverse lexicographic
  characterization of `<` on ordinals via the highest differing base-$\omega$ exponent.

## References

* Joanna Boyland, William Gasarch, Nathan Hurtig, Robert Rust, *Big Ramsey Degrees of Countable
  Ordinals*, arXiv:2305.07192 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section CantorNormalFormFinsupp

/- Explicit universe `u` fixes a single ordinal universe `Ordinal.{u} : Type (u + 1)`. -/
universe u

namespace Ordinal

/-- Every coefficient in the base-$\omega$ Cantor normal form of an ordinal $\alpha$ is strictly
less than $\omega$. -/
lemma coeff_omega0_lt (α e : Ordinal.{u}) : CNF.coeff ω α e < ω := by
  by_cases h : e ∈ (CNF.coeff ω α).support
  · rw [CNF.support_coeff, List.mem_toFinset, List.mem_map] at h
    rcases h with ⟨⟨e', c⟩, hec, rfl⟩
    rw [CNF.coeff_of_mem_CNF hec]
    exact CNF.snd_lt one_lt_omega0 hec
  · rw [Finsupp.notMem_support_iff.mp h]
    exact omega0_pos

/-- The base-$\omega$ Cantor normal form coefficient function `Ordinal →₀ ℕ` of an ordinal $\alpha$,
mapping each exponent $e$ to the natural number coefficient of $\omega^e$ in the Cantor normal form
of $\alpha$. -/
noncomputable def cnfCoeff (α : Ordinal.{u}) : Ordinal.{u} →₀ ℕ :=
  (CNF.coeff ω α).mapRange (fun c ↦ c.card.toNat) (by simp)

/-- Unfolding identity for `Ordinal.cnfCoeff`. -/
lemma cnfCoeff_def (α : Ordinal.{u}) :
    cnfCoeff α = (CNF.coeff ω α).mapRange (fun c ↦ c.card.toNat) (by simp) := rfl

/-- Pointwise evaluation of `Ordinal.cnfCoeff` at an exponent $e$. -/
lemma cnfCoeff_apply (α e : Ordinal.{u}) :
    cnfCoeff α e = (CNF.coeff ω α e).card.toNat := rfl

/-- Evaluation of a finitely supported coefficient function `f : Ordinal →₀ ℕ` as a base-$\omega$
Cantor normal form expansion $\sum_e \omega^e \cdot f(e)$. -/
noncomputable def cnfEval (f : Ordinal.{u} →₀ ℕ) : Ordinal.{u} :=
  CNF.eval ω (f.mapRange (Nat.cast : ℕ → Ordinal.{u}) Nat.cast_zero)

/-- Unfolding identity for `Ordinal.cnfEval`. -/
lemma cnfEval_def (f : Ordinal.{u} →₀ ℕ) :
    cnfEval f = CNF.eval ω (f.mapRange (Nat.cast : ℕ → Ordinal.{u}) Nat.cast_zero) := rfl

/-- Mapping natural number coefficients into ordinals via `Nat.cast` preserves pointwise addition
of finitely supported functions `Ordinal →₀ ℕ`. -/
lemma mapRange_natCast_add (f₁ f₂ : Ordinal.{u} →₀ ℕ) :
    (f₁ + f₂).mapRange (Nat.cast : ℕ → Ordinal.{u}) Nat.cast_zero =
      f₁.mapRange (Nat.cast : ℕ → Ordinal.{u}) Nat.cast_zero +
        f₂.mapRange (Nat.cast : ℕ → Ordinal.{u}) Nat.cast_zero := by
  ext e
  simp

/-- Mapping natural number coefficients into ordinals via `Nat.cast` commutes with
`Finsupp.single`. -/
lemma mapRange_natCast_single (a : Ordinal.{u}) (b : ℕ) :
    (Finsupp.single a b).mapRange (Nat.cast : ℕ → Ordinal.{u}) Nat.cast_zero =
      Finsupp.single a (Nat.cast b : Ordinal.{u}) :=
  Finsupp.mapRange_single

/-- Casting the natural-valued base-$\omega$ Cantor normal form coefficients `cnfCoeff α` back to
ordinals recovers `CNF.coeff ω α`. -/
lemma mapRange_natCast_cnfCoeff (α : Ordinal.{u}) :
    (cnfCoeff α).mapRange (Nat.cast : ℕ → Ordinal.{u}) Nat.cast_zero = CNF.coeff ω α := by
  ext e
  simp only [cnfCoeff, Finsupp.mapRange_apply]
  obtain ⟨n, hn⟩ := lt_omega0.mp (coeff_omega0_lt α e)
  rw [hn, card_nat, Cardinal.toNat_natCast]

/-- Extracting the base-$\omega$ Cantor normal form coefficients of `cnfEval f` recovers `f`. -/
@[simp, grind =]
lemma cnfCoeff_cnfEval (f : Ordinal.{u} →₀ ℕ) : cnfCoeff (cnfEval f) = f := by
  ext e
  simp only [cnfCoeff, cnfEval, Finsupp.mapRange_apply]
  rw [CNF.coeff_eval one_lt_omega0 (fun e' ↦ by simp [natCast_lt_omega0])]
  simp

/-- Evaluating the base-$\omega$ Cantor normal form coefficient function `cnfCoeff α` recovers the
ordinal $\alpha$. -/
@[simp, grind =]
lemma cnfEval_cnfCoeff (α : Ordinal.{u}) : cnfEval (cnfCoeff α) = α := by
  rw [cnfEval, mapRange_natCast_cnfCoeff, CNF.eval_coeff]

/-- The canonical bijection between ordinals and finitely supported base-$\omega$ coefficient
functions `Ordinal →₀ ℕ`. -/
noncomputable def cnfEquiv : Ordinal.{u} ≃ (Ordinal.{u} →₀ ℕ) where
  toFun := cnfCoeff
  invFun := cnfEval
  left_inv := cnfEval_cnfCoeff
  right_inv := cnfCoeff_cnfEval

/-- Forward evaluation of `Ordinal.cnfEquiv` is `Ordinal.cnfCoeff`. -/
@[simp, grind =]
lemma cnfEquiv_apply (α : Ordinal.{u}) : cnfEquiv α = cnfCoeff α := rfl

/-- Inverse evaluation of `Ordinal.cnfEquiv` is `Ordinal.cnfEval`. -/
@[simp, grind =]
lemma cnfEquiv_symm_apply (f : Ordinal.{u} →₀ ℕ) : cnfEquiv.symm f = cnfEval f := rfl

/-- The base-$\omega$ Cantor normal form coefficient map `cnfCoeff` is injective. -/
lemma cnfCoeff_injective : Function.Injective cnfCoeff.{u} :=
  cnfEquiv.injective

/-- The base-$\omega$ Cantor normal form evaluation map `cnfEval` is injective. -/
lemma cnfEval_injective : Function.Injective cnfEval.{u} :=
  cnfEquiv.symm.injective

/-- Two ordinals have the same base-$\omega$ Cantor normal form coefficients if and only if they
are equal. -/
@[simp, grind =]
lemma cnfCoeff_inj {α β : Ordinal.{u}} : cnfCoeff α = cnfCoeff β ↔ α = β :=
  cnfCoeff_injective.eq_iff

/-- Two coefficient functions `Ordinal →₀ ℕ` evaluate to the same ordinal if and only if they are
equal. -/
@[simp, grind =]
lemma cnfEval_inj {f₁ f₂ : Ordinal.{u} →₀ ℕ} : cnfEval f₁ = cnfEval f₂ ↔ f₁ = f₂ :=
  cnfEval_injective.eq_iff

/-- Evaluating the zero coefficient function yields the ordinal $0$. -/
@[simp, grind =]
lemma cnfEval_zero : cnfEval (0 : Ordinal.{u} →₀ ℕ) = 0 := by
  simp [cnfEval]

/-- The base-$\omega$ Cantor normal form coefficient function of the ordinal $0$ is $0$. -/
@[simp, grind =]
lemma cnfCoeff_zero : cnfCoeff (0 : Ordinal.{u}) = 0 := by
  rw [← cnfEval_inj, cnfEval_cnfCoeff, cnfEval_zero]

/-- A coefficient function `f : Ordinal →₀ ℕ` evaluates to $0$ if and only if $f = 0$. -/
@[simp, grind =]
lemma cnfEval_eq_zero_iff {f : Ordinal.{u} →₀ ℕ} : cnfEval f = 0 ↔ f = 0 := by
  rw [← cnfEval_zero, cnfEval_inj]

/-- An ordinal $\alpha$ has zero Cantor normal form coefficient function if and only if
$\alpha = 0$. -/
@[simp, grind =]
lemma cnfCoeff_eq_zero_iff {α : Ordinal.{u}} : cnfCoeff α = 0 ↔ α = 0 := by
  rw [← cnfCoeff_zero, cnfCoeff_inj]

/-- Evaluating a single monomial `Finsupp.single e c` yields $\omega^e \cdot c$. -/
@[simp, grind =]
lemma cnfEval_single (e : Ordinal.{u}) (c : ℕ) :
    cnfEval (Finsupp.single e c) = ω ^ e * (Nat.cast c : Ordinal.{u}) := by
  rw [cnfEval, mapRange_natCast_single, CNF.eval_single]

/-- The base-$\omega$ Cantor normal form coefficient function of a single monomial
$\omega^e \cdot c$ with $c \in \mathbb{N}$ is `Finsupp.single e c`. -/
@[simp, grind =]
lemma cnfCoeff_omega0_opow_mul_natCast (e : Ordinal.{u}) (c : ℕ) :
    cnfCoeff (ω ^ e * (Nat.cast c : Ordinal.{u})) = Finsupp.single e c := by
  rw [← cnfEval_single, cnfCoeff_cnfEval]

/-- The base-$\omega$ Cantor normal form coefficient function of a natural number $n$ is
`Finsupp.single 0 n`. -/
@[simp, grind =]
lemma cnfCoeff_natCast (n : ℕ) : cnfCoeff (Nat.cast n : Ordinal.{u}) = Finsupp.single 0 n := by
  simpa using cnfCoeff_omega0_opow_mul_natCast (0 : Ordinal.{u}) n

/-- The base-$\omega$ Cantor normal form coefficient function of $1$ is `Finsupp.single 0 1`. -/
@[simp, grind =]
lemma cnfCoeff_one : cnfCoeff (1 : Ordinal.{u}) = Finsupp.single 0 1 := by
  simpa using cnfCoeff_natCast 1

/-- If every exponent in the support of $f$ is strictly less than $a$, then evaluating
`Finsupp.single a b + f` splits as $\omega^a \cdot b + \mathrm{cnfEval}(f)$. -/
lemma cnfEval_single_add' {a : Ordinal.{u}} {b : ℕ} {f : Ordinal.{u} →₀ ℕ}
    (hf : ∀ c ∈ f.support, c < a) :
    cnfEval (Finsupp.single a b + f) = ω ^ a * (Nat.cast b : Ordinal.{u}) + cnfEval f := by
  rw [cnfEval, mapRange_natCast_add, mapRange_natCast_single]
  exact CNF.eval_single_add' ω fun c hc ↦ hf c (Finsupp.support_mapRange hc)

/-- If every exponent in the support of $f_2$ is less than or equal to every exponent in the
support of $f_1$, then `cnfEval (f₁ + f₂)` equals standard ordinal addition
`cnfEval f₁ + cnfEval f₂`. -/
lemma cnfEval_add {f₁ f₂ : Ordinal.{u} →₀ ℕ}
    (h : ∀ e₁ ∈ f₁.support, ∀ e₂ ∈ f₂.support, e₂ ≤ e₁) :
    cnfEval (f₁ + f₂) = cnfEval f₁ + cnfEval f₂ := by
  rw [cnfEval, mapRange_natCast_add]
  exact CNF.eval_add ω fun e₁ he₁ e₂ he₂ ↦
    h e₁ (Finsupp.support_mapRange he₁) e₂ (Finsupp.support_mapRange he₂)

/-- If every exponent in the support of $f$ is strictly less than $a$, then
$\mathrm{cnfEval}(f) < \omega^a$. -/
lemma cnfEval_lt_opow {a : Ordinal.{u}} {f : Ordinal.{u} →₀ ℕ}
    (hf : ∀ c ∈ f.support, c < a) : cnfEval f < ω ^ a :=
  CNF.eval_lt (fun e' ↦ by simp [natCast_lt_omega0])
    (fun e' he' ↦ hf e' (Finsupp.support_mapRange he'))

/-- If $\alpha < \omega^a$, then every exponent $e$ in the support of `cnfCoeff α` satisfies
$e < a$. -/
lemma mem_support_cnfCoeff_lt_of_lt_opow {α a e : Ordinal.{u}}
    (hα : α < ω ^ a) (he : e ∈ (cnfCoeff α).support) : e < a := by
  by_contra! hae
  have hlt : α < ω ^ e := hα.trans_le (opow_le_opow_right omega0_pos hae)
  have hzero : CNF.coeff ω α e = 0 := CNF.coeff_eq_zero_of_lt hlt
  exact Finsupp.mem_support_iff.mp he (by simp [cnfCoeff, hzero])

/-- An ordinal $\alpha$ satisfies $\alpha < \omega^a$ if and only if every exponent $e$ in the
support of `cnfCoeff α` is strictly less than $a$. -/
lemma lt_omega0_opow_iff_forall_mem_support_cnfCoeff_lt {α a : Ordinal.{u}} :
    α < ω ^ a ↔ ∀ e ∈ (cnfCoeff α).support, e < a :=
  ⟨fun h _ he ↦ mem_support_cnfCoeff_lt_of_lt_opow h he,
   fun h ↦ cnfEval_cnfCoeff α ▸ cnfEval_lt_opow h⟩

end Ordinal

end CantorNormalFormFinsupp

section CantorNormalFormOrder

/- Explicit universe `u` fixes a single ordinal universe `Ordinal.{u} : Type (u + 1)`. -/
universe u

namespace Ordinal

/-- If $f_1(e_0) < f_2(e_0)$ at some exponent $e_0$ and $f_1(e) = f_2(e)$ for all $e > e_0$, then
$\mathrm{cnfEval}(f_1) < \mathrm{cnfEval}(f_2)$. -/
lemma cnfEval_lt_of_coeff_lt {f₁ f₂ : Ordinal.{u} →₀ ℕ} {e₀ : Ordinal.{u}}
    (hlt : f₁ e₀ < f₂ e₀) (heq : ∀ e > e₀, f₁ e = f₂ e) :
    cnfEval f₁ < cnfEval f₂ := by
  induction f₂ using Finsupp.induction_on_max generalizing f₁ with
  | zero => simp at hlt
  | single_add a b f₂ hf₂ hb ih =>
    have hea : e₀ ≤ a := by
      by_contra! hgt
      have h1 : Finsupp.single a b e₀ = 0 := Finsupp.single_eq_of_ne hgt.ne'
      have h2 : f₂ e₀ = 0 := Finsupp.notMem_support_iff.mp fun h ↦ (hf₂ e₀ h).not_gt hgt
      simp [h1, h2] at hlt
    have hf₁_erase : ∀ c ∈ (f₁.erase a).support, c < a := by
      intro c hc
      have hne : c ≠ a := fun h ↦ by subst h; simp at hc
      have hfc_ne : f₁ c ≠ 0 := by
        rw [Finsupp.mem_support_iff, Finsupp.erase_ne hne] at hc
        exact hc
      rcases lt_trichotomy c a with hca | rfl | hac
      · exact hca
      · exact (hne rfl).elim
      · exfalso
        apply hfc_ne
        rw [heq c (hea.trans_lt hac), add_apply,
          Finsupp.single_eq_of_ne hac.ne', zero_add]
        exact Finsupp.notMem_support_iff.mp fun h ↦ (hf₂ c h).not_gt hac
    have hf₁_decomp : f₁ = Finsupp.single a (f₁ a) + f₁.erase a :=
      (Finsupp.single_add_erase a f₁).symm
    rcases hea.eq_or_lt with rfl | hea'
    · have hf₂_a : f₂ e₀ = 0 := Finsupp.notMem_support_iff.mp fun h ↦ (hf₂ e₀ h).false
      have hlt' : f₁ e₀ < b := by simpa [hf₂_a] using hlt
      rw [hf₁_decomp, cnfEval_single_add' hf₁_erase, cnfEval_single_add' hf₂]
      calc ω ^ e₀ * (f₁ e₀ : Ordinal.{u}) + cnfEval (f₁.erase e₀)
        _ < ω ^ e₀ * (f₁ e₀ : Ordinal.{u}) + ω ^ e₀ :=
            (isNormal_add_right _).strictMono (cnfEval_lt_opow hf₁_erase)
        _ = ω ^ e₀ * (Nat.cast (f₁ e₀ + 1) : Ordinal.{u}) := by
            rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
        _ ≤ ω ^ e₀ * (Nat.cast b : Ordinal.{u}) := by
            gcongr
            exact Nat.cast_le.mpr hlt'
        _ ≤ ω ^ e₀ * (Nat.cast b : Ordinal.{u}) + cnfEval f₂ := le_self_add
    · have hf₁_a : f₁ a = b := by
        have := heq a hea'
        have hf₂_a : f₂ a = 0 := Finsupp.notMem_support_iff.mp fun h ↦ (hf₂ a h).false
        simpa [hf₂_a] using this
      rw [hf₁_decomp, hf₁_a, cnfEval_single_add' hf₁_erase, cnfEval_single_add' hf₂]
      refine (isNormal_add_right _).strictMono (ih (f₁ := f₁.erase a) ?_ ?_)
      · simpa [hea'.ne, Finsupp.single_eq_of_ne hea'.ne'] using hlt
      · intro e he
        rcases eq_or_ne e a with rfl | hea''
        · rw [Finsupp.erase_same]
          symm
          exact Finsupp.notMem_support_iff.mp fun h ↦ (hf₂ e h).false
        · have := heq e he
          simpa [hea'', Finsupp.single_eq_of_ne (Ne.symm hea'')] using this

/-- Any two distinct finitely supported coefficient functions $f_1 \ne f_2$ possess a maximum
exponent $e_0$ where $f_1(e_0) \ne f_2(e_0)$, so that $f_1(e) = f_2(e)$ for all $e > e_0$. -/
lemma exists_coeff_ne_of_ne {f₁ f₂ : Ordinal.{u} →₀ ℕ} (hne : f₁ ≠ f₂) :
    ∃ e₀, f₁ e₀ ≠ f₂ e₀ ∧ ∀ e > e₀, f₁ e = f₂ e := by
  classical
  let s := (f₁.support ∪ f₂.support).filter fun e ↦ f₁ e ≠ f₂ e
  have hs : s.Nonempty := by
    obtain ⟨e, he⟩ := DFunLike.ne_iff.mp hne
    refine ⟨e, Finset.mem_filter.mpr ⟨?_, he⟩⟩
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    omega
  refine ⟨s.max' hs, (Finset.mem_filter.mp (Finset.max'_mem s hs)).2, fun e he ↦ ?_⟩
  by_contra hne'
  have he_mem : e ∈ s := by
    refine Finset.mem_filter.mpr ⟨?_, hne'⟩
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    omega
  exact (Finset.le_max' s e he_mem).not_gt he

/-- If $\mathrm{cnfEval}(f_1) < \mathrm{cnfEval}(f_2)$, then there exists a maximum differing
exponent $e_0$ with $f_1(e_0) < f_2(e_0)$ and $f_1(e) = f_2(e)$ for all $e > e_0$. -/
lemma exists_coeff_lt_of_cnfEval_lt {f₁ f₂ : Ordinal.{u} →₀ ℕ}
    (hlt : cnfEval f₁ < cnfEval f₂) :
    ∃ e₀, f₁ e₀ < f₂ e₀ ∧ ∀ e > e₀, f₁ e = f₂ e := by
  obtain ⟨e₀, hne, heq⟩ := exists_coeff_ne_of_ne (fun h ↦ hlt.ne (congrArg cnfEval h))
  rcases lt_or_gt_of_ne hne with hlt' | hgt'
  · exact ⟨e₀, hlt', heq⟩
  · exact (hlt.asymm (cnfEval_lt_of_coeff_lt hgt' fun e he ↦ (heq e he).symm)).elim

/-- Reverse lexicographic order characterization of `cnfEval`:
$\mathrm{cnfEval}(f_1) < \mathrm{cnfEval}(f_2)$ if and only if there exists an exponent $e_0$ such
that $f_1(e_0) < f_2(e_0)$ and $f_1(e) = f_2(e)$ for all $e > e_0$. -/
lemma cnfEval_lt_cnfEval_iff {f₁ f₂ : Ordinal.{u} →₀ ℕ} :
    cnfEval f₁ < cnfEval f₂ ↔ ∃ e₀, f₁ e₀ < f₂ e₀ ∧ ∀ e > e₀, f₁ e = f₂ e :=
  ⟨exists_coeff_lt_of_cnfEval_lt, fun ⟨_, hlt, heq⟩ ↦ cnfEval_lt_of_coeff_lt hlt heq⟩

/-- Reverse lexicographic order characterization of the ordinal order via base-$\omega$ Cantor
normal form coefficients: $\alpha < \beta$ if and only if there exists an exponent $e_0$ such that
$\mathrm{cnfCoeff}(\alpha)(e_0) < \mathrm{cnfCoeff}(\beta)(e_0)$ and
$\mathrm{cnfCoeff}(\alpha)(e) = \mathrm{cnfCoeff}(\beta)(e)$ for all $e > e_0$. -/
lemma lt_iff_exists_cnfCoeff_lt {α β : Ordinal.{u}} :
    α < β ↔ ∃ e₀, cnfCoeff α e₀ < cnfCoeff β e₀ ∧ ∀ e > e₀, cnfCoeff α e = cnfCoeff β e := by
  conv_lhs => rw [← cnfEval_cnfCoeff α, ← cnfEval_cnfCoeff β, cnfEval_lt_cnfEval_iff]

end Ordinal

end CantorNormalFormOrder
