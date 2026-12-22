module

public import PaperLib.Combinatorics.BooleanFunction.EssentialVariables

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

/-!
# Canalizing Boolean Functions, $k$-Canalization, and Canalizing Depth

This module develops the foundational theory of canalizing and $k$-canalizing Boolean functions
and their canalizing depth on finite Boolean hypercubes:

1. **Canalizing variables and canalizing Boolean functions**: `BooleanFunction.IsCanalizingVar`
   and `BooleanFunction.IsCanalizing`, together with equivalence to the residual subfunction
   formulation (`BooleanFunction.isCanalizing_iff_exists_subfun`), necessity of canalizing
   variables (`BooleanFunction.IsCanalizingVar.isEssential`), uniqueness of canalizing inputs,
   and invariance of the canalized output across distinct first-layer canalizing variables.
2. **Single-variable restriction and $k$-canalization**: `BooleanFunction.extendVar`,
   `BooleanFunction.restrictVar`, and `BooleanFunction.IsKCanalizing`, proving downward
   monotonicity, dimension upper bounds, commutation of first-layer canalizing variables
   (`BooleanFunction.isKCanalizing_restrictVar_of_canalizing`), and equivalence with ordered
   variable-sequence representations (`BooleanFunction.isKCanalizing_iff_exists_seq`).
3. **Canalizing depth, essential-variable bounds, and non-degenerate gap**:
   `BooleanFunction.canalizingDepth`, proving `canalizingDepth f ≤ numEssentialVars f`,
   invariance under subcube lifting (`BooleanFunction.canalizingDepth_embedSubcube`) and
   coordinate relabeling, and the structural non-degeneracy gap
   `BooleanFunction.canalizingDepth_ne_card_sub_one_of_isNonDegenerate` showing that no
   non-degenerate Boolean function on $n \ge 1$ variables has canalizing depth $n - 1$.

## Main declarations

- `BooleanFunction.IsCanalizingVar`, `BooleanFunction.IsCanalizing`,
  `BooleanFunction.isCanalizing_iff_exists_subfun`, `BooleanFunction.IsCanalizingVar.isEssential`:
  canalizing variable and function predicates, subfunction equivalence, and essentiality.
- `BooleanFunction.extendVar`, `BooleanFunction.restrictVar`, `BooleanFunction.IsKCanalizing`,
  `BooleanFunction.isKCanalizing_restrictVar_of_canalizing`,
  `BooleanFunction.isKCanalizing_iff_exists_seq`: variable restriction, recursive
  $k$-canalization, commutation across first-layer variables, and sequence characterization.
- `BooleanFunction.canalizingDepth`, `BooleanFunction.isKCanalizing_iff_le_canalizingDepth`,
  `BooleanFunction.canalizingDepth_le_numEssentialVars`,
  `BooleanFunction.canalizingDepth_embedSubcube`,
  `BooleanFunction.canalizingDepth_ne_card_sub_one_of_isNonDegenerate`: canalizing depth,
  essential-variable bound, subcube invariance, and absence of depth $n - 1$ among
  non-degenerate functions.

## References

* Claus Kadelka, *On the number of non-degenerate canalizing Boolean functions*,
  arXiv:2510.26556 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanFunction

/-! ### Canalizing Variables and Canalizing Boolean Functions -/

section CanalizingBasic

variable {ι : Type*}

/-- Variable $i \in \iota$ is a *canalizing variable* of $f : (\iota \to \mathrm{Bool}) \to
\mathrm{Bool}$ with *canalizing input* $a \in \mathrm{Bool}$ and *canalized output*
$b \in \mathrm{Bool}$ if setting $x_i = a$ forces $f(x) = b$, while $f$ is not identically $b$
when $x_i \ne a$. -/
def IsCanalizingVar (f : (ι → Bool) → Bool) (i : ι) (a b : Bool) : Prop :=
  (∀ x : ι → Bool, x i = a → f x = b) ∧ (∃ x : ι → Bool, x i ≠ a ∧ f x ≠ b)

/-- Definitional unfolding of `BooleanFunction.IsCanalizingVar`. -/
lemma isCanalizingVar_def (f : (ι → Bool) → Bool) (i : ι) (a b : Bool) :
    IsCanalizingVar f i a b =
      ((∀ x : ι → Bool, x i = a → f x = b) ∧ (∃ x : ι → Bool, x i ≠ a ∧ f x ≠ b)) :=
  rfl

/-- A Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ is *canalizing* if it
admits a canalizing variable $i \in \iota$ with some canalizing input $a$ and canalized output
$b$. -/
def IsCanalizing (f : (ι → Bool) → Bool) : Prop :=
  ∃ (i : ι) (a b : Bool), IsCanalizingVar f i a b

/-- Definitional unfolding of `BooleanFunction.IsCanalizing`. -/
lemma isCanalizing_def (f : (ι → Bool) → Bool) :
    IsCanalizing f = ∃ (i : ι) (a b : Bool), IsCanalizingVar f i a b :=
  rfl

/-- Equivalence between `BooleanFunction.IsCanalizing` and the piecewise subfunction
representation $f(x) = b$ if $x_i = a$ and $f(x) = g(x_{-i})$ with $g \not\equiv b$ if
$x_i \ne a$. -/
theorem isCanalizing_iff_exists_subfun (f : (ι → Bool) → Bool) :
    IsCanalizing f ↔
      ∃ (i : ι) (g : ({j : ι // j ≠ i} → Bool) → Bool) (a b : Bool),
        g ≠ (fun _ ↦ b) ∧ ∀ x : ι → Bool, f x = if x i = a then b else g (fun j ↦ x j.val) := by
  classical
  constructor
  · rintro ⟨i, a, b, hfix, x₀, hx₀i, hx₀f⟩
    refine ⟨i, fun y ↦ f (fun j ↦ if h : j = i then !a else y ⟨j, h⟩), a, b, ?_, ?_⟩
    · intro hg
      have heval := congrFun hg (fun j : {j : ι // j ≠ i} ↦ x₀ j.val)
      have hx₀eq : (fun j : ι ↦ if h : j = i then !a else x₀ j) = x₀ := by
        ext j
        by_cases h : j = i
        · subst h
          cases ha : a <;> cases hxi : x₀ j <;> simp_all
        · simp [h]
      rw [hx₀eq] at heval
      exact hx₀f heval
    · intro x
      by_cases h : x i = a
      · simp [h, hfix x h]
      · simp only [h, ↓reduceIte]
        congr 1
        ext j
        by_cases hji : j = i
        · subst hji
          cases ha : a <;> cases hxj : x j <;> simp_all
        · simp [hji]
  · rintro ⟨i, g, a, b, hg, hf⟩
    refine ⟨i, a, b, fun x hx ↦ by simp [hf x, hx], ?_⟩
    have hy : ∃ y : {j : ι // j ≠ i} → Bool, g y ≠ b := by
      by_contra hall
      push Not at hall
      exact hg (funext hall)
    obtain ⟨y, hyb⟩ := hy
    refine ⟨fun j ↦ if h : j = i then !a else y ⟨j, h⟩, ?_, ?_⟩
    · simp
    · rw [hf]
      have hne : (if h : i = i then !a else y ⟨i, h⟩) ≠ a := by simp
      rw [ite_eq_right (fun h ↦ False.elim (hne h))]
      convert hyb using 2
      ext ⟨j, hji⟩
      simp [hji]

/-- Every canalizing variable of a Boolean function is essential. -/
theorem IsCanalizingVar.isEssential [DecidableEq ι] {f : (ι → Bool) → Bool} {i : ι} {a b : Bool}
    (h : IsCanalizingVar f i a b) :
    IsEssential f i := by
  obtain ⟨hfix, x, hxi, hxf⟩ := h
  refine ⟨x, ?_⟩
  have hflip : flipCoord i x i = a := by
    rw [flipCoord_same]
    cases ha : a <;> cases hxi' : x i <;> simp_all
  rw [hfix (flipCoord i x) hflip]
  exact hxf

/-- Any canalizing Boolean function on a finite variable set has at least one essential
variable. -/
lemma one_le_numEssentialVars_of_isCanalizing [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Bool}
    (h : IsCanalizing f) :
    1 ≤ numEssentialVars f := by
  obtain ⟨i, a, b, hiab⟩ := h
  exact Finset.one_le_card.mpr ⟨i, mem_essentialVars_iff.mpr hiab.isEssential⟩

/-- Any two distinct canalizing variables of a Boolean function share the same canalized
output. -/
theorem IsCanalizingVar.output_eq_of_ne {f : (ι → Bool) → Bool} {i₁ i₂ : ι} {a₁ b₁ a₂ b₂ : Bool}
    (hne : i₁ ≠ i₂) (h₁ : IsCanalizingVar f i₁ a₁ b₁) (h₂ : IsCanalizingVar f i₂ a₂ b₂) :
    b₁ = b₂ := by
  classical
  let x : ι → Bool := fun j ↦ if j = i₁ then a₁ else a₂
  have hx₁ : x i₁ = a₁ := by simp [x]
  have hx₂ : x i₂ = a₂ := by simp [x, Ne.symm hne]
  exact (h₁.1 x hx₁).symm.trans (h₂.1 x hx₂)

/-- A canalizing variable with a given canalized output has a unique canalizing input. -/
theorem IsCanalizingVar.input_eq_of_output_eq {f : (ι → Bool) → Bool} {i : ι}
    {a₁ b₁ a₂ b₂ : Bool} (hb : b₁ = b₂) (h₁ : IsCanalizingVar f i a₁ b₁)
    (h₂ : IsCanalizingVar f i a₂ b₂) :
    a₁ = a₂ := by
  obtain ⟨_, x, hxi, hxf⟩ := h₁
  by_contra hne
  have hxa : x i = a₂ := by
    cases ha₁ : a₁ <;> cases ha₂ : a₂ <;> cases hxi' : x i <;> simp_all
  exact hxf ((h₂.1 x hxa).trans hb.symm)

/-- No constant Boolean function is canalizing. -/
lemma not_isCanalizing_const (c : Bool) :
    ¬ IsCanalizing (fun _ : ι → Bool ↦ c) := by
  rintro ⟨i, a, b, hfix, x, _, hxf⟩
  have hcb : c = b := hfix (fun _ ↦ a) rfl
  exact hxf hcb

/-- On an empty variable set, no Boolean function is canalizing. -/
lemma not_isCanalizing_of_isEmpty [IsEmpty ι] (f : (ι → Bool) → Bool) :
    ¬ IsCanalizing f := by
  rintro ⟨i, _⟩
  exact IsEmpty.elim ‹IsEmpty ι› i

/-- The global parity function on at least two variables is not canalizing. -/
theorem not_isCanalizing_parity [Fintype ι] (hcard : 2 ≤ Fintype.card ι) :
    ¬ IsCanalizing (parity (ι := ι)) := by
  classical
  rintro ⟨i, a, b, hfix, _⟩
  have hex : ∃ j : ι, j ≠ i := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card ι ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro x y
      rw [hall x, hall y]
    omega
  obtain ⟨j, hji⟩ := hex
  let x : ι → Bool := fun _ ↦ a
  have h1 : parity x = b := hfix x rfl
  have h2 : parity (flipCoord j x) = b := by
    refine hfix (flipCoord j x) ?_
    rw [flipCoord_of_ne _ (Ne.symm hji)]
  rw [parity_flipCoord, h1] at h2
  cases b <;> cases h2

/-- The finite disjunction `BooleanFunction.orBool` on any nonempty finite variable set is
canalizing. -/
theorem isCanalizing_orBool [Fintype ι] [Nonempty ι] :
    IsCanalizing (orBool (ι := ι)) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨i, true, true, fun x hx ↦ orBool_eq_true_of_eq_true hx, ?_⟩
  refine ⟨fun _ ↦ false, by simp, ?_⟩
  rw [orBool_false]
  decide

end CanalizingBasic

/-! ### Variable Restriction and $k$-Canalizing Boolean Functions -/

section KCanalizing

variable {ι : Type*} [DecidableEq ι]

/-- Extend an assignment $y : \{j \in \iota \mid j \ne i\} \to \mathrm{Bool}$ to $\iota \to
\mathrm{Bool}$ by setting coordinate $i$ to $c \in \mathrm{Bool}$. -/
def extendVar (i : ι) (c : Bool) (y : {j : ι // j ≠ i} → Bool) (j : ι) : Bool :=
  if h : j = i then c else y ⟨j, h⟩

/-- Definitional unfolding of `BooleanFunction.extendVar`. -/
lemma extendVar_def (i : ι) (c : Bool) (y : {j : ι // j ≠ i} → Bool) :
    extendVar i c y = fun j ↦ if h : j = i then c else y ⟨j, h⟩ :=
  rfl

/-- `extendVar i c y` evaluates to `c` at `i`. -/
@[simp, grind =]
lemma extendVar_apply_self (i : ι) (c : Bool) (y : {j : ι // j ≠ i} → Bool) :
    extendVar i c y i = c := by
  simp [extendVar]

/-- `extendVar i c y` agrees with `y` off `i`. -/
@[simp, grind =]
lemma extendVar_apply_ne (i : ι) (c : Bool) (y : {j : ι // j ≠ i} → Bool) (j : {j : ι // j ≠ i}) :
    extendVar i c y j.val = y j := by
  simp [extendVar, j.property]

/-- Extending the restriction of $x$ off $i$ with $c = x_i$ recovers $x$. -/
@[simp]
lemma extendVar_restrict (i : ι) (x : ι → Bool) :
    extendVar i (x i) (fun j : {j : ι // j ≠ i} ↦ x j.val) = x := by
  ext j
  by_cases h : j = i
  · subst h
    simp
  · simp [extendVar, h]

/-- Flipping coordinate `u` in `y` commutes with `extendVar i c`. -/
lemma extendVar_flipCoord {i : ι} (c : Bool) (u : {j : ι // j ≠ i})
    (y : {j : ι // j ≠ i} → Bool) :
    extendVar i c (flipCoord u y) = flipCoord u.val (extendVar i c y) := by
  ext v
  by_cases hvi : v = i
  · subst hvi
    simp [extendVar, flipCoord_of_ne _ (Ne.symm u.property)]
  · by_cases hvu : v = u.val
    · subst hvu
      simp [flipCoord_same]
    · have hne : (⟨v, hvi⟩ : {j : ι // j ≠ i}) ≠ u := fun h ↦ hvu (congrArg Subtype.val h)
      simp [extendVar, hvi, hvu, hne, flipCoord_of_ne]

/-- Restrict a Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ to the
remaining coordinates $\{j \in \iota \mid j \ne i\}$ by fixing coordinate $i$ to $c$. -/
def restrictVar (i : ι) (c : Bool) (f : (ι → Bool) → Bool) (y : {j : ι // j ≠ i} → Bool) : Bool :=
  f (extendVar i c y)

/-- Definitional unfolding of `BooleanFunction.restrictVar`. -/
lemma restrictVar_def (i : ι) (c : Bool) (f : (ι → Bool) → Bool) :
    restrictVar i c f = fun y ↦ f (extendVar i c y) :=
  rfl

/-- Evaluation of `BooleanFunction.restrictVar`. -/
@[simp, grind =]
lemma restrictVar_apply (i : ι) (c : Bool) (f : (ι → Bool) → Bool) (y : {j : ι // j ≠ i} → Bool) :
    restrictVar i c f y = f (extendVar i c y) :=
  rfl

end KCanalizing

/-- A Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ is *$k$-canalizing* if
$k = 0$ (all Boolean functions are $0$-canalizing) or $k = k' + 1$ and $f$ admits a canalizing
variable $i \in \iota$ with canalizing input $a$ whose non-canalized restriction
`restrictVar i (!a) f` is $k'$-canalizing. -/
def IsKCanalizing : ℕ → ∀ {ι : Type*} [Fintype ι] [DecidableEq ι],
    ((ι → Bool) → Bool) → Prop
  | 0, _, _, _, _ => True
  | k + 1, _, _, _, f =>
      ∃ (i : _) (a b : Bool), IsCanalizingVar f i a b ∧ IsKCanalizing k (restrictVar i (!a) f)

section RelabelCanalizing

variable {κ ι : Type*}

/-- Variable relabeling preserves `BooleanFunction.IsCanalizingVar`. -/
lemma isCanalizingVar_relabelVars_iff (e : κ ≃ ι) (f : (ι → Bool) → Bool)
    (j : κ) (a b : Bool) :
    IsCanalizingVar (relabelVars e f) j a b ↔ IsCanalizingVar f (e j) a b := by
  constructor
  · rintro ⟨hfix, y, hyj, hyf⟩
    refine ⟨fun x hx ↦ ?_, fun i ↦ y (e.symm i), by simpa using hyj, hyf⟩
    have h1 := hfix (fun k ↦ x (e k)) (by simpa using hx)
    rw [relabelVars_def] at h1
    simpa using h1
  · rintro ⟨hfix, x, hxi, hxf⟩
    refine ⟨fun y hy ↦ by rw [relabelVars_def]; exact hfix _ (by simpa using hy),
      fun k ↦ x (e k), by simpa using hxi, ?_⟩
    rw [relabelVars_def]
    simpa using hxf

/-- Variable relabeling preserves `BooleanFunction.IsCanalizing`. -/
lemma isCanalizing_relabelVars_iff (e : κ ≃ ι) (f : (ι → Bool) → Bool) :
    IsCanalizing (relabelVars e f) ↔ IsCanalizing f := by
  constructor
  · rintro ⟨j, a, b, h⟩
    exact ⟨e j, a, b, (isCanalizingVar_relabelVars_iff e f j a b).mp h⟩
  · rintro ⟨i, a, b, h⟩
    exact ⟨e.symm i, a, b,
      (isCanalizingVar_relabelVars_iff e f (e.symm i) a b).mpr (by simpa using h)⟩

end RelabelCanalizing

section KCanalizingProps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every Boolean function is $0$-canalizing. -/
@[simp]
lemma isKCanalizing_zero (f : (ι → Bool) → Bool) :
    IsKCanalizing 0 f ↔ True :=
  Iff.rfl

/-- A Boolean function is $1$-canalizing if and only if it is canalizing. -/
@[simp]
lemma isKCanalizing_one (f : (ι → Bool) → Bool) :
    IsKCanalizing 1 f ↔ IsCanalizing f := by
  simp [IsKCanalizing, IsCanalizing]

/-- Unfolding of `BooleanFunction.IsKCanalizing` at $k + 1$. -/
lemma isKCanalizing_succ (k : ℕ) (f : (ι → Bool) → Bool) :
    IsKCanalizing (k + 1) f ↔
      ∃ (i : ι) (a b : Bool), IsCanalizingVar f i a b ∧ IsKCanalizing k (restrictVar i (!a) f) :=
  Iff.rfl

/-- If $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ is $k$-canalizing, then
$k \le |\iota|$. -/
theorem IsKCanalizing.le_card {k : ℕ} :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Bool},
      IsKCanalizing k f → k ≤ Fintype.card ι := by
  induction k with
  | zero =>
    intro _ _ _ _ _
    exact Nat.zero_le _
  | succ k ih =>
    intro ι _ _ f ⟨i, a, _, _, hrest⟩
    have hlt : Fintype.card {j : ι // j ≠ i} < Fintype.card ι :=
      Fintype.card_subtype_lt (p := fun j : ι ↦ j ≠ i) (x := i) (by simp)
    have hk := ih hrest
    omega

/-- Every $(k + 1)$-canalizing Boolean function is $k$-canalizing. -/
theorem IsKCanalizing.of_succ {k : ℕ} :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Bool},
      IsKCanalizing (k + 1) f → IsKCanalizing k f := by
  induction k with
  | zero =>
    intro _ _ _ _ _
    trivial
  | succ k ih =>
    intro ι _ _ f ⟨i, a, b, hiab, hrest⟩
    exact ⟨i, a, b, hiab, ih hrest⟩

/-- Downward monotonicity of $k$-canalization: if $j \le k$ and $f$ is $k$-canalizing, then $f$
is $j$-canalizing. -/
theorem IsKCanalizing.mono {j k : ℕ} {f : (ι → Bool) → Bool}
    (hjk : j ≤ k) (hk : IsKCanalizing k f) :
    IsKCanalizing j f := by
  induction hjk with
  | refl => exact hk
  | step _ ih => exact ih hk.of_succ

/-- Variable relabeling preserves `BooleanFunction.IsKCanalizing`. -/
theorem isKCanalizing_relabelVars_iff {k : ℕ} :
    ∀ {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
      (e : κ ≃ ι) (f : (ι → Bool) → Bool),
      IsKCanalizing k (relabelVars e f) ↔ IsKCanalizing k f := by
  induction k with
  | zero =>
    intro _ _ _ _ _ _ _ _
    simp
  | succ k ih =>
    intro κ ι _ _ _ _ e f
    constructor
    · rintro ⟨j, a, b, hjab, hrest⟩
      have hiab : IsCanalizingVar f (e j) a b :=
        (isCanalizingVar_relabelVars_iff e f j a b).mp hjab
      let eSub : {u : κ // u ≠ j} ≃ {v : ι // v ≠ e j} :=
        e.subtypeEquiv (fun u ↦ e.injective.ne_iff.symm)
      have hcomm : restrictVar j (!a) (relabelVars e f) =
          relabelVars eSub (restrictVar (e j) (!a) f) := by
        ext y
        rw [relabelVars_def, relabelVars_def]
        simp only [restrictVar_apply]
        congr 1
        ext v
        by_cases hv : v = e j
        · subst hv
          simp
        · have hv' : e.symm v ≠ j := fun h ↦ hv (by rw [← h, e.apply_symm_apply])
          simp [extendVar, hv, hv', eSub]
      rw [hcomm, ih] at hrest
      exact ⟨e j, a, b, hiab, hrest⟩
    · rintro ⟨i, a, b, hiab, hrest⟩
      have hjab : IsCanalizingVar (relabelVars e f) (e.symm i) a b :=
        (isCanalizingVar_relabelVars_iff e f (e.symm i) a b).mpr (by simpa using hiab)
      let eSub : {u : κ // u ≠ e.symm i} ≃ {v : ι // v ≠ i} :=
        e.subtypeEquiv (fun u ↦ by
          constructor
          · intro h1 h2
            exact h1 (e.injective (h2.trans (e.apply_symm_apply i).symm))
          · intro h1 h2
            apply h1
            rw [h2, e.apply_symm_apply])
      have hcomm : restrictVar (e.symm i) (!a) (relabelVars e f) =
          relabelVars eSub (restrictVar i (!a) f) := by
        ext y
        rw [relabelVars_def, relabelVars_def]
        simp only [restrictVar_apply]
        congr 1
        ext v
        by_cases hv : v = i
        · subst hv
          simp
        · have hv' : e.symm v ≠ e.symm i := e.symm.injective.ne hv
          simp [extendVar, hv, hv', eSub]
      refine ⟨e.symm i, a, b, hjab, ?_⟩
      rw [hcomm, ih]
      exact hrest

/-- **First-layer commutation**: If $f$ is $(k + 1)$-canalizing and $i$ is *any* canalizing
variable of $f$ with canalizing input $a$, then restricting $x_i = \bar{a}$ leaves a
$k$-canalizing function. -/
theorem isKCanalizing_restrictVar_of_canalizing {k : ℕ} :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Bool} {i : ι} {a b : Bool},
      IsCanalizingVar f i a b → IsKCanalizing (k + 1) f →
        IsKCanalizing k (restrictVar i (!a) f) := by
  induction k with
  | zero =>
    intro _ _ _ _ _ _ _ _ _
    trivial
  | succ k ih =>
    intro ι _ _ f i a b hiab ⟨j, c, d, hjcd, hrest_j⟩
    by_cases hij : i = j
    · subst hij
      have hg₂_can : IsCanalizing (restrictVar i (!c) f) :=
        (isKCanalizing_one _).mp (hrest_j.mono (Nat.succ_le_succ (Nat.zero_le k)))
      have hac : a = c := by
        by_contra hne
        have hca : (!c) = a := by
          cases a <;> cases c <;> first | exact absurd rfl hne | rfl
        have hconst : restrictVar i (!c) f = fun _ ↦ b := by
          ext y
          exact hiab.1 _ (by simp only [extendVar_apply_self]; exact hca)
        rw [hconst] at hg₂_can
        exact not_isCanalizing_const b hg₂_can
      subst hac
      exact hrest_j
    · have hbd : b = d := hiab.output_eq_of_ne hij hjcd
      subst hbd
      have hji : j ≠ i := Ne.symm hij
      let g₁ := restrictVar i (!a) f
      let g₂ := restrictVar j (!c) f
      have hg₂_can : IsCanalizing g₂ :=
        (isKCanalizing_one g₂).mp (hrest_j.mono (Nat.succ_le_succ (Nat.zero_le k)))
      have hg₂_ne : ∃ z, g₂ z ≠ b := by
        by_contra hall
        push Not at hall
        have hconst : g₂ = fun _ ↦ b := funext hall
        rw [hconst] at hg₂_can
        exact not_isCanalizing_const b hg₂_can
      have hg₁_can : IsCanalizingVar g₁ ⟨j, hji⟩ c b := by
        refine ⟨fun y hy ↦ hjcd.1 _ ?_, ?_⟩
        · change extendVar i (!a) y (⟨j, hji⟩ : {u : ι // u ≠ i}).val = c
          rw [extendVar_apply_ne]
          exact hy
        · obtain ⟨z, hz⟩ := hg₂_ne
          let x : ι → Bool := extendVar j (!c) z
          have hfx : f x ≠ b := hz
          have hxj : x j ≠ c := by simp [x]
          have hxi : x i ≠ a := fun hxa ↦ hfx (hiab.1 x hxa)
          refine ⟨fun u : {u : ι // u ≠ i} ↦ x u.val, ?_, ?_⟩
          · exact hxj
          · have hx_eq : extendVar i (!a) (fun u : {u : ι // u ≠ i} ↦ x u.val) = x := by
              have hxia : x i = !a := by
                cases ha : a <;> cases hxi' : x i <;> simp_all
              rw [← hxia, extendVar_restrict]
            simpa [g₁, hx_eq] using hfx
      have hg₂_can_var : IsCanalizingVar g₂ ⟨i, hij⟩ a b := by
        refine ⟨fun z hz ↦ hiab.1 _ ?_, ?_⟩
        · change extendVar j (!c) z (⟨i, hij⟩ : {u : ι // u ≠ j}).val = a
          rw [extendVar_apply_ne]
          exact hz
        · obtain ⟨_, y, _, hy⟩ := hg₁_can
          let x : ι → Bool := extendVar i (!a) y
          have hfx : f x ≠ b := hy
          have hxi : x i ≠ a := by simp [x]
          have hxj : x j ≠ c := fun hxc ↦ hfx (hjcd.1 x hxc)
          refine ⟨fun u : {u : ι // u ≠ j} ↦ x u.val, ?_, ?_⟩
          · exact hxi
          · have hx_eq : extendVar j (!c) (fun u : {u : ι // u ≠ j} ↦ x u.val) = x := by
              have hxjc : x j = !c := by
                cases hc : c <;> cases hxj' : x j <;> simp_all
              rw [← hxjc, extendVar_restrict]
            simpa [g₂, hx_eq] using hfx
      have hsub_j : IsKCanalizing k (restrictVar ⟨i, hij⟩ (!a) g₂) :=
        ih hg₂_can_var hrest_j
      let e : {u : {v : ι // v ≠ i} // u ≠ ⟨j, hji⟩} ≃
          {u : {v : ι // v ≠ j} // u ≠ ⟨i, hij⟩} :=
        { toFun := fun u ↦
            ⟨⟨u.val.val, fun h ↦ u.property (Subtype.ext h)⟩, fun h ↦ u.val.property
                (congrArg Subtype.val h)⟩
          invFun := fun u ↦
            ⟨⟨u.val.val, fun h ↦ u.property (Subtype.ext h)⟩, fun h ↦ u.val.property
                (congrArg Subtype.val h)⟩
          left_inv := fun u ↦ by ext; rfl
          right_inv := fun u ↦ by ext; rfl }
      have hcomm : restrictVar ⟨j, hji⟩ (!c) g₁ =
          relabelVars e (restrictVar ⟨i, hij⟩ (!a) g₂) := by
        ext w
        rw [relabelVars_def]
        simp only [restrictVar_apply, g₁, g₂]
        congr 1
        ext v
        by_cases hvi : v = i
        · subst hvi
          simp [extendVar, hij]
        · by_cases hvj : v = j
          · subst hvj
            simp [extendVar, hji]
          · simp [extendVar, hvi, hvj, e]
      refine ⟨⟨j, hji⟩, c, b, hg₁_can, ?_⟩
      rw [hcomm, isKCanalizing_relabelVars_iff]
      exact hsub_j

/-- Characterization of `BooleanFunction.IsKCanalizing` for $1 \le k \le n$ in terms of an
injective ordered sequence of $k$ conditionally canalizing variables $\sigma : \mathrm{Fin}\,k
\hookrightarrow \iota$, inputs $a_0, \dots, a_{k-1}$, and outputs $b_0, \dots, b_{k-1}$
whose terminal non-canalized branch is not identically $b_{k-1}$. -/
theorem isKCanalizing_iff_exists_seq {k : ℕ} (hk1 : 1 ≤ k) (f : (ι → Bool) → Bool) :
    IsKCanalizing k f ↔
      ∃ (σ : Fin k ↪ ι) (a b : Fin k → Bool),
        (∀ (j : Fin k) (x : ι → Bool),
          (∀ l : Fin k, l < j → x (σ l) ≠ a l) → x (σ j) = a j → f x = b j) ∧
        (∃ x : ι → Bool,
          (∀ l : Fin k, x (σ l) ≠ a l) ∧ f x ≠ b ⟨k - 1, Nat.sub_lt hk1 Nat.zero_lt_one⟩) := by
  induction k generalizing ι with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      constructor
      · rintro ⟨i, a₀, b₀, ⟨hfix, x₀, hx₀i, hx₀f⟩, _⟩
        refine ⟨⟨fun _ ↦ i, fun u v _ ↦ by fin_cases u; fin_cases v; rfl⟩,
          fun _ ↦ a₀, fun _ ↦ b₀, ?_, ?_⟩
        · intro j x _ hxj
          fin_cases j
          exact hfix x hxj
        · refine ⟨x₀, fun l ↦ by fin_cases l; exact hx₀i, hx₀f⟩
      · rintro ⟨σ, a, b, hbranch, x₀, hx₀l, hx₀f⟩
        refine ⟨σ 0, a 0, b 0,
          ⟨fun x hx ↦ hbranch 0 x (fun l hl ↦ (Nat.not_lt_zero _ hl).elim) hx,
            x₀, hx₀l 0, hx₀f⟩,
          trivial⟩
    | succ k =>
      have hk1' : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le _)
      constructor
      · rintro ⟨i, a₀, b₀, hiab, hrest⟩
        obtain ⟨σ', a', b', hbranch', y₀, hy₀l, hy₀f⟩ := (ih hk1' (restrictVar i (!a₀) f)).mp hrest
        let σ : Fin (k + 2) ↪ ι :=
          ⟨Fin.cases i (fun l ↦ (σ' l).val), by
            intro u v huv
            cases u using Fin.cases with
            | zero =>
              cases v using Fin.cases with
              | zero => rfl
              | succ m =>
                simp only [Fin.cases_zero, Fin.cases_succ] at huv
                exact False.elim ((σ' m).property huv.symm)
            | succ l =>
              cases v using Fin.cases with
              | zero =>
                simp only [Fin.cases_zero, Fin.cases_succ] at huv
                exact False.elim ((σ' l).property huv)
              | succ m =>
                simp only [Fin.cases_succ] at huv
                exact congrArg Fin.succ (σ'.injective (Subtype.ext huv))⟩
        have hσ0 : σ 0 = i := rfl
        have hσs : ∀ m : Fin (k + 1), σ m.succ = (σ' m).val := fun _ ↦ rfl
        refine ⟨σ, Fin.cases a₀ a', Fin.cases b₀ b', ?_, ?_⟩
        · intro j x hprev hxj
          cases j using Fin.cases with
          | zero =>
            rw [hσ0] at hxj
            simp only [Fin.cases_zero] at hxj ⊢
            exact hiab.1 x hxj
          | succ l =>
            rw [hσs] at hxj
            simp only [Fin.cases_succ] at hxj ⊢
            have hne_i : x i ≠ a₀ := by
              have h0 := hprev 0 (Fin.succ_pos l)
              rw [hσ0] at h0
              simp only [Fin.cases_zero] at h0
              exact h0
            have hxi : x i = !a₀ := by
              cases ha : a₀ <;> cases hxi' : x i <;> simp_all
            have hx_eq : extendVar i (!a₀) (fun u : {u : ι // u ≠ i} ↦ x u.val) = x := by
              rw [← hxi, extendVar_restrict]
            have hres := hbranch' l (fun u ↦ x u.val)
              (fun m hm ↦ by
                have hm' := hprev m.succ (Fin.succ_lt_succ_iff.mpr hm)
                rw [hσs] at hm'
                simp only [Fin.cases_succ] at hm'
                exact hm')
              hxj
            simpa [restrictVar_apply, hx_eq] using hres
        · refine ⟨extendVar i (!a₀) y₀, ?_, hy₀f⟩
          intro l
          cases l using Fin.cases with
          | zero =>
            rw [hσ0, extendVar_apply_self]
            simp
          | succ m =>
            rw [hσs, extendVar_apply_ne]
            simp only [Fin.cases_succ]
            exact hy₀l m
      · rintro ⟨σ, a, b, hbranch, x₀, hx₀l, hx₀f⟩
        have hiab : IsCanalizingVar f (σ 0) (a 0) (b 0) := by
          refine ⟨fun x hx ↦ hbranch 0 x (fun l hl ↦ (Nat.not_lt_zero _ hl).elim) hx, ?_⟩
          by_cases hbeq : b 0 = b ⟨k + 1, Nat.lt_succ_self _⟩
          · refine ⟨x₀, hx₀l 0, ?_⟩
            rw [hbeq]
            exact hx₀f
          · let x₁ : ι → Bool := fun v ↦
              if hv : ∃ l : Fin (k + 2), σ l = v then
                if hv.choose = ⟨k + 1, Nat.lt_succ_self _⟩ then a hv.choose else !a hv.choose
              else false
            have hx₁_val : ∀ l : Fin (k + 2),
                x₁ (σ l) = if l = ⟨k + 1, Nat.lt_succ_self _⟩ then a l else !a l := by
              intro l
              have hex : ∃ m : Fin (k + 2), σ m = σ l := ⟨l, rfl⟩
              have hch : hex.choose = l := σ.injective hex.choose_spec
              simp only [x₁, hex, ↓reduceDIte, hch]
            refine ⟨x₁, ?_, ?_⟩
            · rw [hx₁_val 0]
              simp
            · have hfx₁ : f x₁ = b ⟨k + 1, Nat.lt_succ_self _⟩ := by
                refine hbranch ⟨k + 1, Nat.lt_succ_self _⟩ x₁ ?_ ?_
                · intro l hl
                  rw [hx₁_val l]
                  have hne : l ≠ ⟨k + 1, Nat.lt_succ_self _⟩ := Fin.ne_of_lt hl
                  simp [hne]
                · rw [hx₁_val ⟨k + 1, Nat.lt_succ_self _⟩]
                  simp
              rw [hfx₁]
              exact Ne.symm hbeq
        let σ' : Fin (k + 1) ↪ {u : ι // u ≠ σ 0} :=
          ⟨fun l ↦ ⟨σ l.succ, fun h ↦ Fin.succ_ne_zero l (σ.injective h)⟩,
            fun l₁ l₂ h ↦ Fin.succ_injective _ (σ.injective (congrArg Subtype.val h))⟩
        refine ⟨σ 0, a 0, b 0, hiab, (ih hk1' (restrictVar (σ 0) (!a 0) f)).mpr ?_⟩
        refine ⟨σ', fun l ↦ a l.succ, fun l ↦ b l.succ, ?_, ?_⟩
        · intro j y hprev hxj
          simp only [restrictVar_apply]
          refine hbranch j.succ (extendVar (σ 0) (!a 0) y) ?_ ?_
          · intro l hl
            cases l using Fin.cases with
            | zero => simp
            | succ m =>
              have hm : m < j := Fin.succ_lt_succ_iff.mp hl
              have hm' := hprev m hm
              change extendVar (σ 0) (!a 0) y (σ' m).val ≠ a m.succ
              rw [extendVar_apply_ne]
              exact hm'
          · change extendVar (σ 0) (!a 0) y (σ' j).val = a j.succ
            rw [extendVar_apply_ne]
            exact hxj
        · refine ⟨fun u : {u : ι // u ≠ σ 0} ↦ x₀ u.val, ?_, ?_⟩
          · intro l
            exact hx₀l l.succ
          · have hx₀_eq : extendVar (σ 0) (!a 0) (fun u : {u : ι // u ≠ σ 0} ↦ x₀ u.val) = x₀ := by
              have h0 : x₀ (σ 0) = !a 0 := by
                have hne0 := hx₀l 0
                cases ha : a 0 <;> cases hx : x₀ (σ 0) <;> simp_all
              rw [← h0, extendVar_restrict]
            simpa [restrictVar_apply, hx₀_eq] using hx₀f

end KCanalizingProps

/-! ### Canalizing Depth, Essential-Variable Bounds, and Subcube Invariance -/

section CanalizingDepth

/-- The *canalizing depth* of a Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$
is the largest integer $k \in \{0, \dots, |\iota|\}$ such that $f$ is $k$-canalizing. -/
noncomputable def canalizingDepth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) : ℕ := by
  classical
  exact ((Finset.range (Fintype.card ι + 1)).filter (fun k ↦ IsKCanalizing k f)).sup id

/-- Definitional unfolding of `BooleanFunction.canalizingDepth`. -/
lemma canalizingDepth_def {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    canalizingDepth f = by
      classical
      exact ((Finset.range (Fintype.card ι + 1)).filter (fun k ↦ IsKCanalizing k f)).sup id :=
  rfl

/-- The canalizing depth of $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ is at most
$|\iota|$. -/
lemma canalizingDepth_le_card {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    canalizingDepth f ≤ Fintype.card ι := by
  classical
  rw [canalizingDepth_def]
  refine Finset.sup_le (fun k hk ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  exact Nat.lt_succ_iff.mp hk.1

/-- A Boolean function $f$ is $k$-canalizing if and only if $k \le \mathrm{canalizingDepth}(f)$. -/
theorem isKCanalizing_iff_le_canalizingDepth {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (f : (ι → Bool) → Bool) :
    IsKCanalizing k f ↔ k ≤ canalizingDepth f := by
  classical
  rw [canalizingDepth_def]
  constructor
  · intro hk
    have hk_le : k ≤ Fintype.card ι := hk.le_card
    have hmem : k ∈ (Finset.range (Fintype.card ι + 1)).filter (fun m ↦ IsKCanalizing m f) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), hk⟩
    exact Finset.le_sup (f := id) hmem
  · intro hle
    have hne : ((Finset.range (Fintype.card ι + 1)).filter (fun m ↦ IsKCanalizing m f)).Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), trivial⟩⟩
    obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _ hne id
    rw [id_eq] at hsup
    exact (Finset.mem_filter.mp hm).2.mono (hsup ▸ hle)

/-- A Boolean function has canalizing depth $0$ if and only if it is not canalizing. -/
lemma canalizingDepth_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    canalizingDepth f = 0 ↔ ¬ IsCanalizing f := by
  rw [← isKCanalizing_one, isKCanalizing_iff_le_canalizingDepth]
  omega

/-- A Boolean function has positive canalizing depth if and only if it is canalizing. -/
lemma one_le_canalizingDepth_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    1 ≤ canalizingDepth f ↔ IsCanalizing f := by
  rw [← isKCanalizing_one, isKCanalizing_iff_le_canalizingDepth]

/-- For every canalizing variable $i$ of $f$ with canalizing input $a$, restricting $x_i =
\bar{a}$ lowers the canalizing depth by exactly $1$. -/
theorem canalizingDepth_eq_succ_of_isCanalizingVar {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {i : ι} {a b : Bool} (hiab : IsCanalizingVar f i a b) :
    canalizingDepth f = canalizingDepth (restrictVar i (!a) f) + 1 := by
  apply le_antisymm
  · have hd : IsKCanalizing (canalizingDepth f) f :=
      (isKCanalizing_iff_le_canalizingDepth _ f).mpr le_rfl
    cases hd_eq : canalizingDepth f with
    | zero => exact Nat.zero_le _
    | succ k =>
      rw [hd_eq] at hd
      have hrest : IsKCanalizing k (restrictVar i (!a) f) :=
        isKCanalizing_restrictVar_of_canalizing hiab hd
      exact Nat.succ_le_succ ((isKCanalizing_iff_le_canalizingDepth k _).mp hrest)
  · have hd : IsKCanalizing (canalizingDepth (restrictVar i (!a) f)) (restrictVar i (!a) f) :=
      (isKCanalizing_iff_le_canalizingDepth _ _).mpr le_rfl
    have hsucc : IsKCanalizing (canalizingDepth (restrictVar i (!a) f) + 1) f :=
      ⟨i, a, b, hiab, hd⟩
    exact (isKCanalizing_iff_le_canalizingDepth _ f).mp hsucc

private lemma card_subtype_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Fintype.card {j : ι // j ≠ i} = Fintype.card ι - 1 := by
  rw [Fintype.card_subtype]
  have hfilt : Finset.univ.filter (fun j : ι ↦ j ≠ i) = Finset.univ.erase i := by
    ext j
    simp [Finset.mem_erase]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- The canalizing depth of any Boolean function is bounded above by its number of essential
variables. -/
theorem canalizingDepth_le_numEssentialVars :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool),
      canalizingDepth f ≤ numEssentialVars f := by
  intro ι _ _ f
  generalize hn : Fintype.card ι = n
  induction n generalizing ι with
  | zero =>
    have hle := canalizingDepth_le_card f
    omega
  | succ n ih =>
    by_cases hcan : IsCanalizing f
    · obtain ⟨i, a, b, hiab⟩ := hcan
      rw [canalizingDepth_eq_succ_of_isCanalizingVar hiab]
      have hcard_sub : Fintype.card {j : ι // j ≠ i} = n := by
        rw [card_subtype_ne i, hn]
        simp
      have hih := ih (restrictVar i (!a) f) hcard_sub
      have hess_sub : numEssentialVars (restrictVar i (!a) f) + 1 ≤ numEssentialVars f := by
        have hmap : (essentialVars (restrictVar i (!a) f)).map
            ⟨Subtype.val, Subtype.val_injective⟩ ⊆ (essentialVars f).erase i := by
          intro v hv
          simp only [Finset.mem_map, mem_essentialVars_iff, Function.Embedding.coeFn_mk] at hv
          obtain ⟨u, ⟨y, hy⟩, rfl⟩ := hv
          simp only [Finset.mem_erase, mem_essentialVars_iff]
          refine ⟨u.property, extendVar i (!a) y, ?_⟩
          simpa [restrictVar_apply, extendVar_flipCoord] using hy
        have hcard_le := Finset.card_le_card hmap
        rw [Finset.card_map, Finset.card_erase_of_mem
          (mem_essentialVars_iff.mpr hiab.isEssential)] at hcard_le
        have hpos : 1 ≤ numEssentialVars f :=
          one_le_numEssentialVars_of_isCanalizing ⟨i, a, b, hiab⟩
        change (essentialVars (restrictVar i (!a) f)).card + 1 ≤ (essentialVars f).card
        change 1 ≤ (essentialVars f).card at hpos
        omega
      omega
    · rw [(canalizingDepth_eq_zero_iff f).mpr hcan]
      exact Nat.zero_le _

/-- Variable relabeling preserves `BooleanFunction.canalizingDepth`. -/
@[simp]
theorem canalizingDepth_relabelVars {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (e : κ ≃ ι) (f : (ι → Bool) → Bool) :
    canalizingDepth (relabelVars e f) = canalizingDepth f := by
  apply le_antisymm
  · rw [← isKCanalizing_iff_le_canalizingDepth]
    have hd : IsKCanalizing (canalizingDepth (relabelVars e f)) (relabelVars e f) :=
      (isKCanalizing_iff_le_canalizingDepth _ _).mpr le_rfl
    exact (isKCanalizing_relabelVars_iff (k := canalizingDepth (relabelVars e f)) e f).mp hd
  · rw [← isKCanalizing_iff_le_canalizingDepth]
    have hd : IsKCanalizing (canalizingDepth f) f :=
      (isKCanalizing_iff_le_canalizingDepth _ _).mpr le_rfl
    exact (isKCanalizing_relabelVars_iff (k := canalizingDepth f) e f).mpr hd

/-- Lifting a Boolean function from a subset $s \subseteq \iota$ via `embedSubcube s` preserves
its canalizing depth. -/
@[simp]
theorem canalizingDepth_embedSubcube {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι)
    (g : (s → Bool) → Bool) :
    canalizingDepth (embedSubcube s g) = canalizingDepth g := by
  generalize hm : s.card = m
  induction m generalizing ι s with
  | zero =>
    have hs : s = ∅ := Finset.card_eq_zero.mp hm
    subst hs
    have hnot : ¬ IsCanalizing (embedSubcube (∅ : Finset ι) g) := by
      rintro ⟨i, a, b, hiab⟩
      have hess := hiab.isEssential
      rw [isEssential_embedSubcube_iff] at hess
      obtain ⟨hi, _⟩ := hess
      exact Finset.notMem_empty i hi
    have hnotg : ¬ IsCanalizing g := not_isCanalizing_of_isEmpty g
    rw [(canalizingDepth_eq_zero_iff _).mpr hnot, (canalizingDepth_eq_zero_iff _).mpr hnotg]
  | succ m ih =>
    by_cases hcan : IsCanalizing g
    · obtain ⟨⟨i, hi⟩, a, b, hiab⟩ := hcan
      have hlift_can : IsCanalizingVar (embedSubcube s g) i a b := by
        refine ⟨fun x hx ↦ hiab.1 _ (by simpa using hx), ?_⟩
        obtain ⟨y, hyi, hyg⟩ := hiab.2
        refine ⟨fun k ↦ if hk : k ∈ s then y ⟨k, hk⟩ else false, ?_, ?_⟩
        · simpa [hi] using hyi
        · simp only [embedSubcube_apply]
          convert hyg using 2
          ext ⟨k, hk⟩
          simp [hk]
      rw [canalizingDepth_eq_succ_of_isCanalizingVar hlift_can,
        canalizingDepth_eq_succ_of_isCanalizingVar hiab]
      congr 1
      let s' : Finset {j : ι // j ≠ i} := Finset.univ.filter (fun u : {j : ι // j ≠ i} ↦ u.val ∈ s)
      let e : {x : {j : ι // j ≠ i} // x ∈ s'} ≃ {u : s // u ≠ ⟨i, hi⟩} :=
        { toFun := fun u ↦
            ⟨⟨u.val.val, (Finset.mem_filter.mp u.property).2⟩,
              fun h ↦ u.val.property (congrArg Subtype.val h)⟩
          invFun := fun u ↦
            ⟨⟨u.val.val, fun h ↦ u.property (Subtype.ext h)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.val.property⟩⟩
          left_inv := fun u ↦ by ext; rfl
          right_inv := fun u ↦ by ext; rfl }
      have hres_eq : restrictVar i (!a) (embedSubcube s g) =
          embedSubcube s' (relabelVars e (restrictVar ⟨i, hi⟩ (!a) g)) := by
        ext y
        simp only [restrictVar_apply, embedSubcube_apply, relabelVars_def]
        congr 1
        ext ⟨k, hk⟩
        by_cases hki : k = i
        · subst hki
          simp [extendVar]
        · have hkmem : (⟨k, hk⟩ : s) ≠ ⟨i, hi⟩ := fun h ↦ hki (congrArg Subtype.val h)
          simp [extendVar, hki, hkmem, e]
      have hcard_s' : s'.card = m := by
        have hbij : s'.card = (s.erase i).card := by
          refine Finset.card_bij (fun u _ ↦ u.val) ?_ ?_ ?_
          · intro u hu
            exact Finset.mem_erase.mpr ⟨u.property, (Finset.mem_filter.mp hu).2⟩
          · intro u₁ _ u₂ _ h
            exact Subtype.ext h
          · intro k hk
            obtain ⟨hki, hks⟩ := Finset.mem_erase.mp hk
            exact ⟨⟨k, hki⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hks⟩, rfl⟩
        rw [hbij, Finset.card_erase_of_mem hi, hm]
        simp
      rw [hres_eq, ih s' _ hcard_s', canalizingDepth_relabelVars]
    · have hnot : ¬ IsCanalizing (embedSubcube s g) := by
        rintro ⟨i, a, b, hiab⟩
        obtain ⟨hi, _⟩ := (isEssential_embedSubcube_iff s g i).mp hiab.isEssential
        refine hcan ⟨⟨i, hi⟩, a, b, fun y hy ↦ ?_, ?_⟩
        · have h1 := hiab.1 (fun k ↦ if hk : k ∈ s then y ⟨k, hk⟩ else false) (by simp [hi, hy])
          simp only [embedSubcube_apply] at h1
          convert h1 using 2
          ext ⟨k, hk⟩
          simp [hk]
        · obtain ⟨x, hxi, hxf⟩ := hiab.2
          exact ⟨fun u ↦ x u.val, hxi, hxf⟩
      rw [(canalizingDepth_eq_zero_iff _).mpr hnot, (canalizingDepth_eq_zero_iff _).mpr hcan]

/-- **Non-degenerate canalizing depth gap**: A non-degenerate Boolean function on $n \ge 1$
variables cannot have canalizing depth $n - 1$. -/
theorem canalizingDepth_ne_card_sub_one_of_isNonDegenerate :
    ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Bool},
      1 ≤ Fintype.card ι → IsNonDegenerate f → canalizingDepth f ≠ Fintype.card ι - 1 := by
  intro ι _ _ f hcard hnd hd
  generalize hm : Fintype.card ι - 1 = m at hd
  induction m generalizing ι with
  | zero =>
    have hcard1 : Fintype.card ι = 1 := by omega
    rw [Fintype.card_eq_one_iff] at hcard1
    obtain ⟨u, hu⟩ := hcard1
    have hnotcan : ¬ IsCanalizing f := (canalizingDepth_eq_zero_iff f).mp hd
    obtain ⟨x, hx⟩ := hnd u
    have hxi : x u ≠ flipCoord u x u := by
      rw [flipCoord_same]
      cases x u <;> decide
    refine hnotcan ⟨u, x u, f x, ?_, flipCoord u x, hxi.symm, hx.symm⟩
    intro y hy
    have hyx : y = x := by
      ext v
      have hvu : v = u := hu v
      subst hvu
      exact hy
    rw [hyx]
  | succ m ih =>
    have hpos : 1 ≤ canalizingDepth f := by omega
    obtain ⟨i, a, b, hiab⟩ := (one_le_canalizingDepth_iff f).mp hpos
    have hcard_sub : Fintype.card {j : ι // j ≠ i} = m + 1 := by
      rw [card_subtype_ne i]
      omega
    have hd_sub : canalizingDepth (restrictVar i (!a) f) = m := by
      have hd1 := canalizingDepth_eq_succ_of_isCanalizingVar hiab
      omega
    have hnd_sub : IsNonDegenerate (restrictVar i (!a) f) := by
      intro u
      obtain ⟨x, hx⟩ := hnd u.val
      have hxi : x i ≠ a := by
        intro hxa
        have hfl : flipCoord u.val x i = a := by rwa [flipCoord_of_ne _ (Ne.symm u.property)]
        exact hx ((hiab.1 x hxa).trans (hiab.1 _ hfl).symm)
      have hxia : x i = !a := by
        cases ha : a <;> cases hxi' : x i <;> simp_all
      refine ⟨fun w : {w : ι // w ≠ i} ↦ x w.val, ?_⟩
      have hx1 : extendVar i (!a) (fun w : {w : ι // w ≠ i} ↦ x w.val) = x := by
        rw [← hxia, extendVar_restrict]
      simp only [restrictVar_apply, extendVar_flipCoord, hx1]
      exact hx
    exact ih (by omega) hnd_sub (by omega) hd_sub

end CanalizingDepth

end BooleanFunction
