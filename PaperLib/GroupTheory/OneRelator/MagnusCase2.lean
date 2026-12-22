module

public import PaperLib.GroupTheory.OneRelator.MagnusCase1
public import PaperLib.GroupTheory.Pushout.Amalgamated

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
import TauCeti.GroupTheory.PresentedGroup

/-!
# Case 2 (Nonzero Exponent Sums) for Magnus's Induction

This module under standard Lean axioms proves Case 2 of Magnus's joint induction for one-relator
groups
$G = \langle \mathrm{Fin}\,k \mid w^m \rangle$ ($m \ge 1$) when $|w| \ge 2$ and every generator
$t \in \mathrm{Fin}\,k$ occurring in $w$ has nonzero exponent sum $\varepsilon_t(w) \ne 0$:

1. **Injectivity of Magnus's substitutions on free groups**: `FreeGroup.powerSubst_injective` and
   `FreeGroup.magnusSubst'_injective`, together with sign-inversion automorphisms
   `FreeGroup.flipGenEquiv` normalizing $\varepsilon_x(w) > 0$.
2. **Amalgamated free product embedding**: when $x \ne y$ and $m' = \varepsilon_x(w) \ge 1$,
   $\beta = \varepsilon_y(w)$, the cyclic quotient $\theta : G \to^* \mathbb{Z}$ sending
   $x \mapsto -\beta$, $y \mapsto m'$ certifies that $y$ has infinite order in $G$. Forming the
   amalgamated free product $G *_{y = z^{m'}} \langle z \rangle$ and rewriting in generators
   $u = x z^\beta$ and $z$ identifies the pushout with
   $\langle \mathrm{Fin}\,k \mid (\Phi(w))^m \rangle$
   where $\Phi = \mathrm{magnusSubst}'\,x\,y\,m'\,\beta$,
   so Schreier's theorem (`Group.IsPushoutSquare.injective_left`) implies that the induced map
   `PresentedGroup {w ^ m} →* PresentedGroup {(magnusSubst' x y m' β w) ^ m}` is **injective**.
3. **Reduction to Case 1 or strong IH**: the cyclically reduced word $w'$ of $\Phi(w)$ has
   $\varepsilon_y(w') = 0$, is not a proper power, and has strictly fewer than $|w|$ non-$y$
   letters, so `MagnusIndProp k w' m` holds by `magnusIndProp_zero_expSum` (if $y$ occurs in $w'$)
   or directly by the strong induction hypothesis (if $y$ cancels out of $w'$). Injectivity of the
   amalgamated embedding then yields `(T)`, `(C)`, and `(F)` for all $a \ne y$; swapping the
   symmetric roles of $x$ and $y$ yields `(F)` for $a = y$.

## Main declarations

* `FreeGroup.powerSubst_injective`, `FreeGroup.magnusSubst'_injective`
* `FreeGroup.flipGenEquiv`, `FreeGroup.isCyclicallyReduced_flipGenEquiv`,
  `FreeGroup.length_toWord_flipGenEquiv`, `FreeGroup.mem_map_fst_toWord_flipGenEquiv_iff`
* `PresentedGroup.magnusSubst'_presentedGroup_injective`
* `PresentedGroup.magnusIndProp_nonzero_expSum`

## References

* Robert D. Gray, Nik Ruškuc, *On groups of units of special and one-relator inverse monoids*,
  arXiv:2103.02995 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Monoid.Coprod

namespace FreeGroup

section SubstHelpers

variable {α : Type*} [DecidableEq α]

/-- If `a : α` has nonzero exponent sum in `w`, then `a` occurs in `w.toWord`. -/
theorem mem_map_fst_toWord_of_expSum_ne_zero {a : α} {w : FreeGroup α}
    (h : Multiplicative.toAdd (expSum w) a ≠ 0) :
    a ∈ w.toWord.map Prod.fst := by
  by_contra hnot
  apply h
  rw [expSum_eq_listExpSum_toWord]
  have haux : ∀ L : List (α × Bool), a ∉ L.map Prod.fst → listExpSum a L = 0 := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons p L ih =>
      rcases p with ⟨b, s⟩
      intro hmem
      have hba : b ≠ a := fun h0 ↦ hmem (by simp [h0])
      have htail : a ∉ L.map Prod.fst := fun h0 ↦ hmem (List.mem_cons_of_mem _ h0)
      simp [hba, ih htail]
  exact haux w.toWord hnot

/-- For any generator `a ≠ y`, `magnusSubst' x y m β` preserves `expSum a`. -/
theorem expSum_magnusSubst'_of_ne {x y a : α} (hay : a ≠ y) (m : ℕ) (β : ℤ) (w : FreeGroup α) :
    Multiplicative.toAdd (expSum (magnusSubst' x y m β w)) a =
      Multiplicative.toAdd (expSum w) a := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of c =>
    by_cases hcx : c = x
    · subst hcx
      simp [magnusSubst'_of_x, expSum_of, hay.symm]
    · by_cases hcy : c = y
      · subst hcy
        have hxy : x ≠ c := fun h ↦ hcx h.symm
        simp [magnusSubst'_of_y hxy, expSum_of, hay.symm]
      · rw [magnusSubst'_of_other hcx hcy]
  | inv_of c ih =>
    rw [_root_.map_inv, expSum.map_inv, expSum.map_inv, toAdd_inv, toAdd_inv, Pi.neg_apply,
      Pi.neg_apply, ih]
  | mul u v ihu ihv =>
    rw [_root_.map_mul, expSum.map_mul, expSum.map_mul, toAdd_mul, toAdd_mul, Pi.add_apply,
      Pi.add_apply, ihu, ihv]

/-- For `m ≥ 1`, the power-substitution endomorphism `powerSubst y m` (`y ↦ y^m`) is injective on
`FreeGroup α`. -/
theorem powerSubst_injective (y : α) {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (powerSubst y m) := by
  intro u v huv
  have htw : ∀ w : FreeGroup α, (powerSubst y m w).toWord = expandY y m w.toWord := by
    intro w
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    rw [← mk_expandY, FreeGroup.toWord_mk]
    exact (isReduced_expandY y hm FreeGroup.isReduced_toWord).reduce_eq
  have hexp : expandY y m u.toWord = expandY y m v.toWord := by
    rw [← htw u, ← htw v, huv]
  exact FreeGroup.toWord_injective (expandY_injective y hm hexp)

/-- For `x ≠ y` and `m ≥ 1`, Magnus's substitution `magnusSubst' x y m β` is injective on
`FreeGroup α`. -/
theorem magnusSubst'_injective {x y : α} (hxy : x ≠ y) {m : ℕ} (hm : 1 ≤ m) (β : ℤ) :
    Function.Injective (magnusSubst' x y m β) := by
  rw [magnusSubst'_eq_comp hxy]
  exact (magnusShear hxy β).injective.comp (powerSubst_injective y hm)

/-- Word-level sign flip on a single generator `x : α` (`(x, b) ↦ (x, !b)`). -/
def flipGenLetter (x : α) (p : α × Bool) : α × Bool :=
  if p.1 = x then (p.1, !p.2) else p

@[simp]
theorem flipGenLetter_fst (x : α) (p : α × Bool) : (flipGenLetter x p).1 = p.1 := by
  dsimp [flipGenLetter]; split_ifs <;> rfl

@[simp]
theorem flipGenLetter_involutive (x : α) (p : α × Bool) :
    flipGenLetter x (flipGenLetter x p) = p := by
  rcases p with ⟨a, b⟩
  by_cases h : a = x <;> simp [flipGenLetter, h]

/-- Automorphism of `FreeGroup α` inverting a single generator `x ↦ x⁻¹` and fixing all `a ≠ x`. -/
def flipGenEquiv (x : α) : FreeGroup α ≃* FreeGroup α :=
  MonoidHom.toMulEquiv
    (FreeGroup.lift fun a ↦ if a = x then (FreeGroup.of x)⁻¹ else FreeGroup.of a)
    (FreeGroup.lift fun a ↦ if a = x then (FreeGroup.of x)⁻¹ else FreeGroup.of a)
    (by
      apply FreeGroup.ext_hom; intro a
      by_cases h : a = x <;> simp [h])
    (by
      apply FreeGroup.ext_hom; intro a
      by_cases h : a = x <;> simp [h])

@[simp]
theorem flipGenEquiv_symm (x : α) : (flipGenEquiv x).symm = flipGenEquiv x := rfl

@[simp]
theorem flipGenEquiv_apply_of_eq (x : α) :
    flipGenEquiv x (FreeGroup.of x) = (FreeGroup.of x)⁻¹ := by
  simp [flipGenEquiv]

@[simp]
theorem flipGenEquiv_apply_of_ne {x a : α} (h : a ≠ x) :
    flipGenEquiv x (FreeGroup.of a) = FreeGroup.of a := by
  simp [flipGenEquiv, h]

@[simp]
theorem flipGenEquiv_involutive (x : α) (w : FreeGroup α) :
    flipGenEquiv x (flipGenEquiv x w) = w :=
  (flipGenEquiv x).symm_apply_apply w

@[simp]
theorem expSum_flipGenEquiv_eq (x : α) (w : FreeGroup α) :
    Multiplicative.toAdd (expSum (flipGenEquiv x w)) x = -Multiplicative.toAdd (expSum w) x := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of a =>
    by_cases h : a = x
    · subst h; simp [expSum_of]
    · simp [h, expSum_of]
  | inv_of a ih => simp [ih]
  | mul u v ihu ihv =>
    rw [_root_.map_mul, expSum.map_mul, expSum.map_mul, toAdd_mul, toAdd_mul, Pi.add_apply,
      Pi.add_apply, ihu, ihv]
    ring

@[simp]
theorem expSum_flipGenEquiv_ne {x a : α} (h : a ≠ x) (w : FreeGroup α) :
    Multiplicative.toAdd (expSum (flipGenEquiv x w)) a = Multiplicative.toAdd (expSum w) a := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of c =>
    by_cases hcx : c = x
    · subst hcx; simp [h.symm, expSum_of]
    · simp [hcx]
  | inv_of c ih => simp [ih]
  | mul u v ihu ihv =>
    rw [_root_.map_mul, expSum.map_mul, expSum.map_mul, toAdd_mul, toAdd_mul, Pi.add_apply,
      Pi.add_apply, ihu, ihv]

theorem isReduced_map_flipGenLetter (x : α) {L : List (α × Bool)} (hred : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (L.map (flipGenLetter x)) := by
  induction L with
  | nil => simp [FreeGroup.IsReduced]
  | cons p L ih =>
    cases L with
    | nil => simp [FreeGroup.IsReduced]
    | cons q L' =>
      rw [List.map_cons, List.map_cons, FreeGroup.IsReduced, List.isChain_cons_cons]
      rw [FreeGroup.IsReduced, List.isChain_cons_cons] at hred
      refine ⟨fun hfst ↦ ?_, ?_⟩
      · simp only [flipGenLetter_fst] at hfst
        have h2 := hred.1 hfst
        rcases p with ⟨pa, pb⟩
        rcases q with ⟨qa, qb⟩
        dsimp at hfst h2
        subst hfst; subst h2
        by_cases hpx : pa = x <;> simp [flipGenLetter, hpx]
      · simpa [FreeGroup.IsReduced] using ih hred.2

theorem toWord_flipGenEquiv (x : α) (w : FreeGroup α) :
    (flipGenEquiv x w).toWord = w.toWord.map (flipGenLetter x) := by
  have hmk : ∀ L : List (α × Bool),
      flipGenEquiv x (FreeGroup.mk L) = FreeGroup.mk (L.map (flipGenLetter x)) := by
    intro L
    induction L with
    | nil =>
      change flipGenEquiv x 1 = 1
      exact _root_.map_one _
    | cons p L ih =>
      rcases p with ⟨a, b⟩
      have hc₁ : FreeGroup.mk ((a, b) :: L) =
          (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * FreeGroup.mk L := by
        cases b <;> rfl
      rw [List.map_cons, hc₁, _root_.map_mul, ih]
      by_cases h : a = x
      · subst h
        cases b <;>
        · simp only [flipGenLetter, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true,
            flipGenEquiv_apply_of_eq, _root_.map_inv, inv_inv]
          rfl
      · cases b <;>
        · simp only [flipGenLetter, h, ↓reduceIte, Bool.false_eq_true,
            flipGenEquiv_apply_of_ne h, _root_.map_inv]
          rfl
  conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
  rw [hmk, FreeGroup.toWord_mk]
  exact (isReduced_map_flipGenLetter x FreeGroup.isReduced_toWord).reduce_eq

theorem isCyclicallyReduced_flipGenEquiv (x : α) {w : FreeGroup α}
    (hcr : FreeGroup.IsCyclicallyReduced w.toWord) :
    FreeGroup.IsCyclicallyReduced (flipGenEquiv x w).toWord := by
  rw [toWord_flipGenEquiv]
  refine ⟨isReduced_map_flipGenLetter x hcr.1, ?_⟩
  cases hL : w.toWord with
  | nil => simp
  | cons p L' =>
    rw [hL] at hcr
    intro u hu v hv hfst
    rw [List.map_cons, List.head?_cons, Option.mem_some_iff] at hv
    have hne : (p :: L').map (flipGenLetter x) ≠ [] := by simp
    rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff, List.getLast_map hne] at hu
    rw [← hu, ← hv] at hfst ⊢
    simp only [flipGenLetter_fst] at hfst
    have h2 := hcr.2 _ (List.getLast?_eq_some_getLast (List.cons_ne_nil p L') ▸ rfl) _ rfl hfst
    have hlp : (p :: L').getLast (List.cons_ne_nil p L') = p := Prod.ext hfst h2
    rw [hlp]

@[simp]
theorem length_toWord_flipGenEquiv (x : α) (w : FreeGroup α) :
    (flipGenEquiv x w).toWord.length = w.toWord.length := by
  rw [toWord_flipGenEquiv, List.length_map]

@[simp]
theorem map_fst_toWord_flipGenEquiv (x : α) (w : FreeGroup α) :
    (flipGenEquiv x w).toWord.map Prod.fst = w.toWord.map Prod.fst := by
  rw [toWord_flipGenEquiv, List.map_map]
  congr 1
  ext p
  exact flipGenLetter_fst x p

theorem mem_map_fst_toWord_flipGenEquiv_iff (x a : α) (w : FreeGroup α) :
    a ∈ (flipGenEquiv x w).toWord.map Prod.fst ↔ a ∈ w.toWord.map Prod.fst := by
  rw [map_fst_toWord_flipGenEquiv]

end SubstHelpers

end FreeGroup

namespace PresentedGroup

section Case2Amalgamated

/-- Induced homomorphism on presented groups from `FreeGroup.flipGenEquiv x`, yielding a
multiplicative equivalence `PresentedGroup {w ^ m} ≃* PresentedGroup {(flipGenEquiv x w) ^ m}`. -/
def equivOfFlipGen {α : Type*} [DecidableEq α] (x : α) (w : FreeGroup α) (m : ℕ) :
    PresentedGroup ({w ^ m} : Set (FreeGroup α)) ≃*
      PresentedGroup ({(FreeGroup.flipGenEquiv x w) ^ m} : Set (FreeGroup α)) :=
  MonoidHom.toMulEquiv
    (PresentedGroup.map (FreeGroup.flipGenEquiv x).toMonoidHom
      (by rintro _ rfl; simp [map_pow]))
    (PresentedGroup.map (FreeGroup.flipGenEquiv x).toMonoidHom
      (by rintro _ rfl; simp [map_pow]))
    (by
      apply PresentedGroup.ext; intro a
      change PresentedGroup.mk _ (FreeGroup.flipGenEquiv x (FreeGroup.flipGenEquiv x
        (FreeGroup.of a))) = PresentedGroup.of a
      rw [FreeGroup.flipGenEquiv_involutive]; rfl)
    (by
      apply PresentedGroup.ext; intro a
      change PresentedGroup.mk _ (FreeGroup.flipGenEquiv x (FreeGroup.flipGenEquiv x
        (FreeGroup.of a))) = PresentedGroup.of a
      rw [FreeGroup.flipGenEquiv_involutive]; rfl)

@[simp]
theorem equivOfFlipGen_of_eq {α : Type*} [DecidableEq α] (x : α) (w : FreeGroup α) (m : ℕ) :
    equivOfFlipGen x w m (PresentedGroup.of x) = (PresentedGroup.of x)⁻¹ := by
  change PresentedGroup.mk _ (FreeGroup.flipGenEquiv x (FreeGroup.of x)) = _
  rw [FreeGroup.flipGenEquiv_apply_of_eq, map_inv]
  rfl

@[simp]
theorem equivOfFlipGen_of_ne {α : Type*} [DecidableEq α] {x a : α} (h : a ≠ x)
    (w : FreeGroup α) (m : ℕ) :
    equivOfFlipGen x w m (PresentedGroup.of a) = PresentedGroup.of a := by
  change PresentedGroup.mk _ (FreeGroup.flipGenEquiv x (FreeGroup.of a)) = _
  rw [FreeGroup.flipGenEquiv_apply_of_ne h]
  rfl

/-- **Amalgamated Free Product Embedding for Magnus's Case 2**:
When `x ≠ y`, `1 ≤ m'`, `(m' : ℤ) = expSum x w`, and `β = expSum y w`, adjoining an `m'`-th root
`z` of `of y` to `G = PresentedGroup {w ^ m}` embeds `G` injectively into
`PresentedGroup {(magnusSubst' x y m' β w) ^ m}`. -/
theorem magnusSubst'_presentedGroup_injective {k : ℕ} {x y : Fin k} (hxy : x ≠ y)
    {w : FreeGroup (Fin k)} (m : ℕ) {m' : ℕ} (hm' : 1 ≤ m')
    (hx_sum : (m' : ℤ) = Multiplicative.toAdd (FreeGroup.expSum w) x) :
    let β := Multiplicative.toAdd (FreeGroup.expSum w) y
    let w_sub := FreeGroup.magnusSubst' x y m' β w
    Function.Injective
      (PresentedGroup.map (FreeGroup.magnusSubst' x y m' β)
        (show ({w ^ m} : Set (FreeGroup (Fin k))).MapsTo (FreeGroup.magnusSubst' x y m' β)
            ({w_sub ^ m} : Set (FreeGroup (Fin k))) by
          rintro _ rfl; exact map_pow _ _ _)) := by
  intro β w_sub
  let G := PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k)))
  let G_sub := PresentedGroup ({w_sub ^ m} : Set (FreeGroup (Fin k)))
  have hmaps : ({w ^ m} : Set (FreeGroup (Fin k))).MapsTo (FreeGroup.magnusSubst' x y m' β)
      ({w_sub ^ m} : Set (FreeGroup (Fin k))) := by
    rintro _ rfl; exact map_pow _ _ _
  let j₁ : G →* G_sub := PresentedGroup.map (FreeGroup.magnusSubst' x y m' β) hmaps
  -- Step 1: `of y : G` has infinite order via the homomorphism `θ : G →* Multiplicative ℤ`
  -- sending `x ↦ -β`, `y ↦ m'`, others `↦ 0`.
  let fθ : Fin k → Multiplicative ℤ := fun a ↦
    if a = x then Multiplicative.ofAdd (-β)
    else if a = y then Multiplicative.ofAdd (m' : ℤ)
    else 1
  have hfθ_eval : ∀ u : FreeGroup (Fin k),
      FreeGroup.lift fθ u =
        Multiplicative.ofAdd
          (-β * Multiplicative.toAdd (FreeGroup.expSum u) x +
            (m' : ℤ) * Multiplicative.toAdd (FreeGroup.expSum u) y) := by
    intro u
    induction u using FreeGroup.induction_on with
    | one => simp
    | of a =>
      by_cases hax : a = x
      · subst hax
        simp [fθ, hxy, FreeGroup.expSum_of]
      · by_cases hay : a = y
        · subst hay
          simp [fθ, hax, FreeGroup.expSum_of]
        · simp [fθ, hax, hay, FreeGroup.expSum_of]
    | inv_of a ih =>
      rw [map_inv, ih, FreeGroup.expSum.map_inv, toAdd_inv, Pi.neg_apply, Pi.neg_apply,
        ← ofAdd_neg]
      congr 1; ring
    | mul u₁ u₂ ih₁ ih₂ =>
      rw [map_mul, ih₁, ih₂, ← ofAdd_add, FreeGroup.expSum.map_mul, toAdd_mul, Pi.add_apply,
        Pi.add_apply]
      congr 1; ring
  have hfθ_rel : ∀ r ∈ ({w ^ m} : Set (FreeGroup (Fin k))), FreeGroup.lift fθ r = 1 := by
    rintro _ rfl
    rw [map_pow, hfθ_eval w, ← hx_sum]
    have h0 : -β * (m' : ℤ) + (m' : ℤ) * β = 0 := by ring
    rw [h0, ofAdd_zero, one_pow]
  let θ : G →* Multiplicative ℤ := PresentedGroup.toGroup hfθ_rel
  let i₁ : Multiplicative ℤ →* G :=
    { toFun := fun n ↦ (PresentedGroup.of y : G) ^ Multiplicative.toAdd n
      map_one' := by simp
      map_mul' := fun n₁ n₂ ↦ by simp [toAdd_mul, zpow_add] }
  have hi₁_inj : Function.Injective i₁ := by
    rw [injective_iff_map_eq_one]
    intro n hn
    have hθn : θ (i₁ n) = 1 := by rw [hn, map_one]
    have hθy : θ (PresentedGroup.of y) = Multiplicative.ofAdd (m' : ℤ) := by
      change PresentedGroup.toGroup hfθ_rel (PresentedGroup.of y) = _
      rw [PresentedGroup.toGroup.of]
      simp [fθ, Ne.symm hxy]
    have hval : Multiplicative.toAdd (θ (i₁ n)) = 0 := by rw [hθn]; rfl
    change Multiplicative.toAdd (θ ((PresentedGroup.of y : G) ^ Multiplicative.toAdd n)) = 0 at hval
    rw [map_zpow, hθy] at hval
    have hmul : Multiplicative.toAdd n * (m' : ℤ) = 0 := by
      simpa using hval
    have hm'_ne : (m' : ℤ) ≠ 0 := by omega
    have hn0 : Multiplicative.toAdd n = 0 := (mul_eq_zero.mp hmul).resolve_right hm'_ne
    exact Multiplicative.toAdd.injective hn0
  -- Step 2: Right span map `i₂ : Multiplicative ℤ →* Multiplicative ℤ` (`n ↦ m' * n`) is injective.
  let i₂ : Multiplicative ℤ →* Multiplicative ℤ :=
    { toFun := fun n ↦ Multiplicative.ofAdd ((m' : ℤ) * Multiplicative.toAdd n)
      map_one' := by simp
      map_mul' := fun n₁ n₂ ↦ by simp [toAdd_mul, mul_add, ofAdd_add] }
  have hi₂_inj : Function.Injective i₂ := by
    rw [injective_iff_map_eq_one]
    intro n hn
    have h0 : (m' : ℤ) * Multiplicative.toAdd n = 0 := by
      simpa [i₂] using congrArg Multiplicative.toAdd hn
    have hm'_ne : (m' : ℤ) ≠ 0 := by omega
    exact Multiplicative.toAdd.injective ((mul_eq_zero.mp h0).resolve_left hm'_ne)
  -- Step 3: Show `(i₁, i₂, j₁, j₂)` into `G_sub` is isomorphic to the quotient pushout square!
  let j₂ : Multiplicative ℤ →* G_sub :=
    { toFun := fun n ↦ (PresentedGroup.of y : G_sub) ^ Multiplicative.toAdd n
      map_one' := by simp
      map_mul' := fun n₁ n₂ ↦ by simp [toAdd_mul, zpow_add] }
  have hj₁_mk : ∀ u : FreeGroup (Fin k),
      j₁ (PresentedGroup.mk ({w ^ m} : Set _) u) =
        PresentedGroup.mk ({w_sub ^ m} : Set _) (FreeGroup.magnusSubst' x y m' β u) := fun _ ↦ rfl
  have hcomm_sub : i₁.IsCommutingSquare i₂ j₁ j₂ := by
    rw [MonoidHom.isCommutingSquare_iff_forall]
    intro n
    change j₁ ((PresentedGroup.of y : G) ^ Multiplicative.toAdd n) =
      (PresentedGroup.of y : G_sub) ^
        Multiplicative.toAdd (Multiplicative.ofAdd ((m' : ℤ) * Multiplicative.toAdd n))
    rw [map_zpow]
    have hj₁y : j₁ (PresentedGroup.of y) = (PresentedGroup.of y : G_sub) ^ (m' : ℤ) := by
      rw [zpow_natCast]
      change j₁ (PresentedGroup.mk _ (FreeGroup.of y)) = _
      rw [hj₁_mk, FreeGroup.magnusSubst'_of_y hxy, map_pow]
      rfl
    rw [hj₁y, ← zpow_mul, toAdd_ofAdd]
  let R := Group.amalgamationRel i₁ i₂
  let P := (G ∗ Multiplicative ℤ) ⧸ R
  let q : G ∗ Multiplicative ℤ →* P := QuotientGroup.mk' R
  let p₁ : G →* P := q.comp Monoid.Coprod.inl
  let p₂ : Multiplicative ℤ →* P := q.comp Monoid.Coprod.inr
  have hpush_P : Group.IsPushoutSquare.{0} i₁ i₂ p₁ p₂ :=
    Group.isPushoutSquare_quotient_amalgamationRel.{0} i₁ i₂
  let toSub : P →* G_sub := hpush_P.desc j₁ j₂ hcomm_sub
  -- Construct inverse `fromSub : G_sub →* P`:
  let fP : Fin k → P := fun a ↦
    if a = x then p₁ (PresentedGroup.of x) * p₂ (Multiplicative.ofAdd β)
    else if a = y then p₂ (Multiplicative.ofAdd 1)
    else p₁ (PresentedGroup.of a)
  have hfP_comp : (FreeGroup.lift fP).comp (FreeGroup.magnusSubst' x y m' β) =
      p₁.comp (PresentedGroup.mk ({w ^ m} : Set (FreeGroup (Fin k)))) := by
    apply FreeGroup.ext_hom
    intro a
    simp only [MonoidHom.comp_apply]
    by_cases hax : a = x
    · subst hax
      rw [FreeGroup.magnusSubst'_of_x, map_mul, map_zpow, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of]
      simp only [fP, ↓reduceIte, Ne.symm hxy]
      have hzpow : p₂ (Multiplicative.ofAdd 1) ^ (-β) = p₂ (Multiplicative.ofAdd (-β)) := by
        rw [← map_zpow]
        congr 1
        apply Multiplicative.toAdd.injective
        simp
      rw [hzpow, mul_assoc, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one, mul_one]
      rfl
    · by_cases hay : a = y
      · subst hay
        have hxy' : x ≠ a := fun h ↦ hax h.symm
        rw [FreeGroup.magnusSubst'_of_y hxy', map_pow, FreeGroup.lift_apply_of]
        simp only [fP, hax, ↓reduceIte]
        rw [← map_pow]
        have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ m' = i₂ (Multiplicative.ofAdd 1) := by
          apply Multiplicative.toAdd.injective
          simp [i₂]
        have hsq := DFunLike.congr_fun hpush_P.w (Multiplicative.ofAdd 1)
        simp only [MonoidHom.comp_apply] at hsq
        rw [hpow, ← hsq]
        simp [i₁, PresentedGroup.of]
      · rw [FreeGroup.magnusSubst'_of_other hax hay, FreeGroup.lift_apply_of]
        simp [fP, hax, hay, PresentedGroup.of]
  have hfP_rel : ∀ r ∈ ({w_sub ^ m} : Set (FreeGroup (Fin k))), FreeGroup.lift fP r = 1 := by
    rintro _ rfl
    rw [map_pow]
    have hw_eval := DFunLike.congr_fun hfP_comp w
    simp only [MonoidHom.comp_apply] at hw_eval
    change (FreeGroup.lift fP w_sub) ^ m = 1
    rw [hw_eval, ← map_pow, ← map_pow, PresentedGroup.one_of_mem rfl, map_one]
  let fromSub : G_sub →* P := PresentedGroup.toGroup hfP_rel
  have h_left_inv : fromSub.comp toSub = MonoidHom.id P := by
    apply MonoidHom.ext_of_sup_range_eq_top hpush_P.sup_range_eq_top
    · rw [MonoidHom.comp_assoc, hpush_P.desc_comp_left, MonoidHom.id_comp]
      apply PresentedGroup.ext
      intro a
      simp only [MonoidHom.comp_apply]
      change fromSub (j₁ (PresentedGroup.mk _ (FreeGroup.of a))) = p₁ (PresentedGroup.of a)
      rw [hj₁_mk]
      change PresentedGroup.toGroup hfP_rel
          (PresentedGroup.mk _ (FreeGroup.magnusSubst' x y m' β (FreeGroup.of a))) =
        p₁ (PresentedGroup.of a)
      rw [PresentedGroup.toGroup_mk]
      have ha := DFunLike.congr_fun hfP_comp (FreeGroup.of a)
      simpa [PresentedGroup.of] using ha
    · rw [MonoidHom.comp_assoc, hpush_P.desc_comp_right, MonoidHom.id_comp]
      apply MonoidHom.ext
      intro n
      change fromSub ((PresentedGroup.of y : G_sub) ^ Multiplicative.toAdd n) = p₂ n
      rw [map_zpow]
      have hy : fromSub (PresentedGroup.of y) = p₂ (Multiplicative.ofAdd 1) := by
        change PresentedGroup.toGroup hfP_rel (PresentedGroup.of y) = _
        rw [PresentedGroup.toGroup.of]
        simp [fP, Ne.symm hxy]
      rw [hy, ← map_zpow]
      congr 1
      apply Multiplicative.toAdd.injective
      simp
  have htoSub_inj : Function.Injective toSub :=
    Function.LeftInverse.injective (DFunLike.congr_fun h_left_inv)
  have hp₁_inj : Function.Injective p₁ := hpush_P.injective_left hi₁_inj hi₂_inj
  have hj₁_eq : toSub.comp p₁ = j₁ := hpush_P.desc_comp_left j₁ j₂ hcomm_sub
  have hj₁_inj : Function.Injective j₁ := by
    rw [← hj₁_eq, MonoidHom.coe_comp]
    exact htoSub_inj.comp hp₁_inj
  exact hj₁_inj

/-- Helper step for Case 2 with a fixed ordered pair `(x, y)` of distinct generators having
nonzero exponent sums in `w`: establishes `(T)`, `(C)`, and `(F)` for every `a ≠ y` with
`expSum a w ≠ 0`. -/
private theorem magnusCase2_ordered {L : ℕ}
    (ih : ∀ L' < L, ∀ (k : ℕ) (w : FreeGroup (Fin k)) (m : ℕ),
      FreeGroup.IsCyclicallyReduced w.toWord → w.toWord.length = L' →
      w ≠ 1 → ¬ TauCeti.IsProperPower w → 1 ≤ m → MagnusIndProp k w m)
    {k : ℕ} {w : FreeGroup (Fin k)} {m : ℕ}
    (hcr : FreeGroup.IsCyclicallyReduced w.toWord) (hlen : w.toWord.length = L)
    (hnp : ¬ TauCeti.IsProperPower w) (hm : 1 ≤ m)
    {x y : Fin k} (hxy : x ≠ y)
    (hx_mem : x ∈ w.toWord.map Prod.fst) (hy_mem : y ∈ w.toWord.map Prod.fst)
    (hx_sum0 : Multiplicative.toAdd (FreeGroup.expSum w) x ≠ 0) :
    (∀ a : Fin k, a ≠ y → Multiplicative.toAdd (FreeGroup.expSum w) a ≠ 0 →
      Function.Injective (FreeGroup.lift fun i : {i : Fin k // i ≠ a} ↦
        (PresentedGroup.of i.val : PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k)))))) ∧
    (m = 1 → ∀ g : PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k))),
      IsOfFinOrder g → g = 1) ∧
    (∀ g : PresentedGroup ({w ^ m} : Set (FreeGroup (Fin k))),
      g ≠ 1 → IsOfFinOrder g → IsCyclic (Subgroup.centralizer ({g} : Set _))) := by
  -- First prove the positive-exponent-sum subcase `0 < expSum x w`:
  have hpos_case : ∀ (w₀ : FreeGroup (Fin k)),
      FreeGroup.IsCyclicallyReduced w₀.toWord → w₀.toWord.length = L →
      ¬ TauCeti.IsProperPower w₀ →
      x ∈ w₀.toWord.map Prod.fst → y ∈ w₀.toWord.map Prod.fst →
      0 < Multiplicative.toAdd (FreeGroup.expSum w₀) x →
      (∀ a : Fin k, a ≠ y → Multiplicative.toAdd (FreeGroup.expSum w₀) a ≠ 0 →
        Function.Injective (FreeGroup.lift fun i : {i : Fin k // i ≠ a} ↦
          (PresentedGroup.of i.val : PresentedGroup ({w₀ ^ m} : Set (FreeGroup (Fin k)))))) ∧
      (m = 1 → ∀ g : PresentedGroup ({w₀ ^ m} : Set (FreeGroup (Fin k))),
        IsOfFinOrder g → g = 1) ∧
      (∀ g : PresentedGroup ({w₀ ^ m} : Set (FreeGroup (Fin k))),
        g ≠ 1 → IsOfFinOrder g → IsCyclic (Subgroup.centralizer ({g} : Set _))) := by
    intro w₀ hcr₀ hlen₀ hnp₀ hx₀ hy₀ hpos
    let m' : ℕ := (Multiplicative.toAdd (FreeGroup.expSum w₀) x).natAbs
    have hm' : 1 ≤ m' := by omega
    have hm'_cast : (m' : ℤ) = Multiplicative.toAdd (FreeGroup.expSum w₀) x :=
      Int.natAbs_of_nonneg (le_of_lt hpos)
    let β : ℤ := Multiplicative.toAdd (FreeGroup.expSum w₀) y
    let w_sub : FreeGroup (Fin k) := FreeGroup.magnusSubst' x y m' β w₀
    let w' : FreeGroup (Fin k) := FreeGroup.mk (FreeGroup.reduceCyclically w_sub.toWord)
    have hcr' : FreeGroup.IsCyclicallyReduced w'.toWord := by
      have hrc_cr : FreeGroup.IsCyclicallyReduced (FreeGroup.reduceCyclically w_sub.toWord) :=
        FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
      rw [FreeGroup.toWord_mk, hrc_cr.1.reduce_eq]
      exact hrc_cr
    have htw' : w'.toWord = FreeGroup.reduceCyclically w_sub.toWord := by
      have hrc_cr : FreeGroup.IsCyclicallyReduced (FreeGroup.reduceCyclically w_sub.toWord) :=
        FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
      rw [FreeGroup.toWord_mk, hrc_cr.1.reduce_eq]
    have hconj_sub : IsConj w_sub w' := by
      conv_lhs => rw [← FreeGroup.mk_toWord (x := w_sub)]
      exact FreeGroup.isConj_mk_reduceCyclically w_sub.toWord
    have hnp_sub : ¬ TauCeti.IsProperPower w_sub := by
      refine FreeGroup.not_isProperPower_magnusSubst' hxy hm' β hnp₀ ?_
      rw [FreeGroup.reduceCyclically_eq_self hcr₀]
      exact ⟨x, hx₀, hxy⟩
    have hnp' : ¬ TauCeti.IsProperPower w' := by
      intro hpp
      obtain ⟨c, hc⟩ := isConj_iff.mp hconj_sub.symm
      apply hnp_sub
      rw [← hc]
      exact (TauCeti.isProperPower_conj_iff c w').mpr hpp
    have hne' : w' ≠ 1 := TauCeti.ne_one_of_not_isProperPower hnp'
    have hnonY_lt : FreeGroup.nonYCount y w'.toWord < L := by
      rw [htw', ← hlen₀]
      exact FreeGroup.nonYCount_reduceCyclically_magnusSubst'_lt hxy m' β hy₀
    have hexp_y' : Multiplicative.toAdd (FreeGroup.expSum w') y = 0 := by
      rw [← FreeGroup.expSum_eq_of_isConj y hconj_sub]
      exact FreeGroup.expSum_magnusSubst'_eq_zero hxy hm'_cast
    have hexp_ne_y : ∀ a : Fin k, a ≠ y →
        Multiplicative.toAdd (FreeGroup.expSum w') a =
          Multiplicative.toAdd (FreeGroup.expSum w₀) a := by
      intro a hay
      rw [← FreeGroup.expSum_eq_of_isConj a hconj_sub]
      exact FreeGroup.expSum_magnusSubst'_of_ne hay m' β w₀
    -- Obtain `MagnusIndProp k w' m` either by `ih` (if `y ∉ w'`) or `magnusIndProp_zero_expSum`:
    have hind' : MagnusIndProp k w' m := by
      by_cases hy' : y ∈ w'.toWord.map Prod.fst
      · have hx'_mem : x ∈ w'.toWord.map Prod.fst := by
          apply FreeGroup.mem_map_fst_toWord_of_expSum_ne_zero
          rw [hexp_ne_y x hxy]
          omega
        have hshort : (FreeGroup.rsRewrite y w').toWord.length < L := by
          rw [FreeGroup.toWord_rsRewrite_of_isCyclicallyReduced y hcr' hexp_y',
            FreeGroup.length_rsRewriteList, ← FreeGroup.nonYCount_def]
          exact hnonY_lt
        exact magnusIndProp_zero_expSum ih hcr' hy' ⟨x, hx'_mem, hxy⟩ hexp_y' hnp' hm hshort
      · have hlen_eq : w'.toWord.length = FreeGroup.nonYCount y w'.toWord :=
          (FreeGroup.nonYCount_eq_length_of_not_mem hy').symm
        have hlt_L : w'.toWord.length < L := by omega
        exact ih w'.toWord.length hlt_L k w' m hcr' rfl hne' hnp' hm
    rcases hind' with ⟨hF', hT', hC'⟩
    -- Build the injective homomorphism `ιG : PresentedGroup {w₀ ^ m} →* PresentedGroup {w' ^ m}`:
    have hmaps : ({w₀ ^ m} : Set (FreeGroup (Fin k))).MapsTo (FreeGroup.magnusSubst' x y m' β)
        ({w_sub ^ m} : Set (FreeGroup (Fin k))) := by
      rintro _ rfl; exact map_pow _ _ _
    let j₁ := PresentedGroup.map (FreeGroup.magnusSubst' x y m' β) hmaps
    have hj₁_inj : Function.Injective j₁ :=
      magnusSubst'_presentedGroup_injective hxy m hm' hm'_cast
    let ψconj : PresentedGroup ({w_sub ^ m} : Set (FreeGroup (Fin k))) ≃*
        PresentedGroup ({w' ^ m} : Set (FreeGroup (Fin k))) :=
      equivOfIsConjSingleton (hconj_sub.pow m)
    let ιG : PresentedGroup ({w₀ ^ m} : Set (FreeGroup (Fin k))) →*
        PresentedGroup ({w' ^ m} : Set (FreeGroup (Fin k))) :=
      ψconj.toMonoidHom.comp j₁
    have hιG_inj : Function.Injective ιG := ψconj.injective.comp hj₁_inj
    have hψconj_mk : ∀ u : FreeGroup (Fin k),
        ψconj (PresentedGroup.mk ({w_sub ^ m} : Set _) u) =
          PresentedGroup.mk ({w' ^ m} : Set _) u := by
      intro u
      induction u using FreeGroup.induction_on with
      | one => simp
      | of a => exact equivOfIsConjSingleton_of _ a
      | inv_of a ih => rw [map_inv, map_inv, ih, map_inv]
      | mul u₁ u₂ ih₁ ih₂ => rw [map_mul, map_mul, ih₁, ih₂, map_mul]
    have hιG_mk : ∀ u : FreeGroup (Fin k),
        ιG (PresentedGroup.mk ({w₀ ^ m} : Set _) u) =
          PresentedGroup.mk ({w' ^ m} : Set _) (FreeGroup.magnusSubst' x y m' β u) := by
      intro u
      change ψconj (PresentedGroup.mk _ (FreeGroup.magnusSubst' x y m' β u)) = _
      exact hψconj_mk _
    refine ⟨?_, ?_, ?_⟩
    · intro a hay ha_sum
      have ha'_mem : a ∈ w'.toWord.map Prod.fst :=
        FreeGroup.mem_map_fst_toWord_of_expSum_ne_zero (by rwa [hexp_ne_y a hay])
      have hF'_a := hF' a ha'_mem
      by_cases hax : a = x
      · subst hax
        -- On `{i // i ≠ a}`, `magnusSubst' a y m' β` restricts to `powerSubst ⟨y, hay.symm⟩ m'`!
        let ySub : {i : Fin k // i ≠ a} := ⟨y, hay.symm⟩
        let φSub := FreeGroup.powerSubst ySub m'
        have hφSub_inj : Function.Injective φSub := FreeGroup.powerSubst_injective ySub hm'
        have hcomp : ιG.comp (FreeGroup.lift fun i : {i : Fin k // i ≠ a} ↦
            (PresentedGroup.of i.val : PresentedGroup ({w₀ ^ m} : Set _))) =
            (FreeGroup.lift fun i : {i : Fin k // i ≠ a} ↦
              (PresentedGroup.of i.val : PresentedGroup ({w' ^ m} : Set _))).comp φSub := by
          apply FreeGroup.ext_hom
          intro i
          simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
          change ιG (PresentedGroup.mk _ (FreeGroup.of i.val)) = _
          rw [hιG_mk]
          by_cases hiy : i = ySub
          · subst hiy
            rw [show φSub (FreeGroup.of ySub) = FreeGroup.of ySub ^ m' from
              FreeGroup.powerSubst_of_eq ySub m', map_pow, FreeGroup.lift_apply_of,
              FreeGroup.magnusSubst'_of_y hxy, map_pow]
            rfl
          · have hiy_val : i.val ≠ y := fun h ↦ hiy (Subtype.ext h)
            rw [show φSub (FreeGroup.of i) = FreeGroup.of i from
              FreeGroup.powerSubst_of_ne hiy m', FreeGroup.lift_apply_of,
              FreeGroup.magnusSubst'_of_other i.property hiy_val]
            rfl
        have hinj_comp : Function.Injective
            (ιG ∘ FreeGroup.lift fun i : {i : Fin k // i ≠ a} ↦
              (PresentedGroup.of i.val : PresentedGroup ({w₀ ^ m} : Set _))) := by
          change Function.Injective (ιG.comp _)
          rw [hcomp]
          exact hF'_a.comp hφSub_inj
        exact Function.Injective.of_comp hinj_comp
      · -- `a ≠ x` and `a ≠ y`: both `x` and `y` lie in `{i // i ≠ a}`!
        let xSub : {i : Fin k // i ≠ a} := ⟨x, Ne.symm hax⟩
        let ySub : {i : Fin k // i ≠ a} := ⟨y, hay.symm⟩
        have hxySub : xSub ≠ ySub := fun h ↦ hxy (congrArg Subtype.val h)
        let φSub := FreeGroup.magnusSubst' xSub ySub m' β
        have hφSub_inj : Function.Injective φSub :=
          FreeGroup.magnusSubst'_injective hxySub hm' β
        have hcomp : ιG.comp (FreeGroup.lift fun i : {i : Fin k // i ≠ a} ↦
            (PresentedGroup.of i.val : PresentedGroup ({w₀ ^ m} : Set _))) =
            (FreeGroup.lift fun i : {i : Fin k // i ≠ a} ↦
              (PresentedGroup.of i.val : PresentedGroup ({w' ^ m} : Set _))).comp φSub := by
          apply FreeGroup.ext_hom
          intro i
          simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
          change ιG (PresentedGroup.mk _ (FreeGroup.of i.val)) = _
          rw [hιG_mk]
          by_cases hix : i = xSub
          · subst hix
            change PresentedGroup.mk _ (FreeGroup.magnusSubst' x y m' β (FreeGroup.of x)) =
              FreeGroup.lift (fun i : {i : Fin k // i ≠ a} ↦ PresentedGroup.of i.val)
                (FreeGroup.magnusSubst' xSub ySub m' β (FreeGroup.of xSub))
            rw [FreeGroup.magnusSubst'_of_x, FreeGroup.magnusSubst'_of_x, map_mul, map_mul,
              map_zpow, map_zpow, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
            rfl
          · by_cases hiy : i = ySub
            · subst hiy
              change PresentedGroup.mk _ (FreeGroup.magnusSubst' x y m' β (FreeGroup.of y)) =
                FreeGroup.lift (fun i : {i : Fin k // i ≠ a} ↦ PresentedGroup.of i.val)
                  (FreeGroup.magnusSubst' xSub ySub m' β (FreeGroup.of ySub))
              rw [FreeGroup.magnusSubst'_of_y hxySub, FreeGroup.magnusSubst'_of_y hxy,
                map_pow, map_pow, FreeGroup.lift_apply_of]
              rfl
            · have hix_val : i.val ≠ x := fun h ↦ hix (Subtype.ext h)
              have hiy_val : i.val ≠ y := fun h ↦ hiy (Subtype.ext h)
              change PresentedGroup.mk _ (FreeGroup.magnusSubst' x y m' β (FreeGroup.of i.val)) =
                FreeGroup.lift (fun i : {i : Fin k // i ≠ a} ↦ PresentedGroup.of i.val)
                  (FreeGroup.magnusSubst' xSub ySub m' β (FreeGroup.of i))
              rw [FreeGroup.magnusSubst'_of_other hix hiy, FreeGroup.lift_apply_of,
                FreeGroup.magnusSubst'_of_other hix_val hiy_val]
              rfl
        have hinj_comp : Function.Injective
            (ιG ∘ FreeGroup.lift fun i : {i : Fin k // i ≠ a} ↦
              (PresentedGroup.of i.val : PresentedGroup ({w₀ ^ m} : Set _))) := by
          change Function.Injective (ιG.comp _)
          rw [hcomp]
          exact hF'_a.comp hφSub_inj
        exact Function.Injective.of_comp hinj_comp
    · intro hm1 g hg
      have hg' : ιG g = 1 := hT' hm1 (ιG g) (ιG.isOfFinOrder hg)
      exact (injective_iff_map_eq_one ιG).mp hιG_inj g hg'
    · intro g hg htors
      have hιg_ne : ιG g ≠ 1 := fun h0 ↦ hg ((injective_iff_map_eq_one ιG).mp hιG_inj g h0)
      have hιg_tors : IsOfFinOrder (ιG g) := ιG.isOfFinOrder htors
      have hcyc' := hC' (ιG g) hιg_ne hιg_tors
      let resC : Subgroup.centralizer ({g} : Set _) →* Subgroup.centralizer ({ιG g} : Set _) :=
        { toFun := fun ⟨z, hz⟩ ↦ ⟨ιG z,
            Subgroup.mem_centralizer_singleton_iff.mpr
              ((Subgroup.mem_centralizer_singleton_iff.mp hz).map ιG)⟩
          map_one' := Subtype.ext (map_one ιG)
          map_mul' := fun _ _ ↦ Subtype.ext (map_mul ιG _ _) }
      have hresC_inj : Function.Injective resC := fun ⟨z₁, _⟩ ⟨z₂, _⟩ h ↦
        Subtype.ext (hιG_inj (congrArg Subtype.val h))
      exact isCyclic_of_injective resC hresC_inj
  -- Now handle arbitrary `expSum x w ≠ 0` by flipping `x ↦ x⁻¹` if `expSum x w < 0`:
  rcases lt_trichotomy 0 (Multiplicative.toAdd (FreeGroup.expSum w) x) with hpos | hzero | hneg
  · exact hpos_case w hcr hlen hnp hx_mem hy_mem hpos
  · exact (hx_sum0 hzero.symm).elim
  · let w₁ := FreeGroup.flipGenEquiv x w
    have hcr₁ : FreeGroup.IsCyclicallyReduced w₁.toWord :=
      FreeGroup.isCyclicallyReduced_flipGenEquiv x hcr
    have hlen₁ : w₁.toWord.length = L := by
      rw [FreeGroup.length_toWord_flipGenEquiv, hlen]
    have hnp₁ : ¬ TauCeti.IsProperPower w₁ := fun hpp ↦ hnp <| by
      rw [← FreeGroup.flipGenEquiv_involutive x w]
      exact hpp.map (FreeGroup.flipGenEquiv x).toMonoidHom
    have hx₁ : x ∈ w₁.toWord.map Prod.fst :=
      (FreeGroup.mem_map_fst_toWord_flipGenEquiv_iff x x w).mpr hx_mem
    have hy₁ : y ∈ w₁.toWord.map Prod.fst :=
      (FreeGroup.mem_map_fst_toWord_flipGenEquiv_iff x y w).mpr hy_mem
    have hpos₁ : 0 < Multiplicative.toAdd (FreeGroup.expSum w₁) x := by
      rw [FreeGroup.expSum_flipGenEquiv_eq]; omega
    obtain ⟨hF₁, hT₁, hC₁⟩ := hpos_case w₁ hcr₁ hlen₁ hnp₁ hx₁ hy₁ hpos₁
    let ψ := equivOfFlipGen x w m
    refine ⟨?_, ?_, ?_⟩
    · intro a hay ha_sum
      have ha_sum₁ : Multiplicative.toAdd (FreeGroup.expSum w₁) a ≠ 0 := by
        by_cases hax : a = x
        · subst hax; rw [FreeGroup.expSum_flipGenEquiv_eq]; omega
        · rw [FreeGroup.expSum_flipGenEquiv_ne hax]; exact ha_sum
      have hF₁_a := hF₁ a hay ha_sum₁
      by_cases hax : a = x
      · subst hax
        have hcomp : ψ.toMonoidHom.comp (FreeGroup.lift fun i : {i : Fin k // i ≠ a} ↦
            (PresentedGroup.of i.val : PresentedGroup ({w ^ m} : Set _))) =
            FreeGroup.lift fun i : {i : Fin k // i ≠ a} ↦
              (PresentedGroup.of i.val : PresentedGroup ({w₁ ^ m} : Set _)) := by
          apply FreeGroup.ext_hom
          intro i
          simp [ψ, equivOfFlipGen_of_ne i.property]
        have hinj : Function.Injective
            (ψ ∘ FreeGroup.lift fun i : {i : Fin k // i ≠ a} ↦
              (PresentedGroup.of i.val : PresentedGroup ({w ^ m} : Set _))) := by
          change Function.Injective (ψ.toMonoidHom.comp _)
          rw [hcomp]; exact hF₁_a
        exact Function.Injective.of_comp hinj
      · let xSub : {i : Fin k // i ≠ a} := ⟨x, Ne.symm hax⟩
        let flipSub := FreeGroup.flipGenEquiv xSub
        have hcomp : ψ.toMonoidHom.comp (FreeGroup.lift fun i : {i : Fin k // i ≠ a} ↦
            (PresentedGroup.of i.val : PresentedGroup ({w ^ m} : Set _))) =
            (FreeGroup.lift fun i : {i : Fin k // i ≠ a} ↦
              (PresentedGroup.of i.val : PresentedGroup ({w₁ ^ m} : Set _))).comp
              flipSub.toMonoidHom := by
          apply FreeGroup.ext_hom
          intro i
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.lift_apply_of]
          by_cases hix : i = xSub
          · subst hix
            simp only [flipSub, FreeGroup.flipGenEquiv_apply_of_eq, map_inv,
              FreeGroup.lift_apply_of]
            exact equivOfFlipGen_of_eq x w m
          · have hix_val : i.val ≠ x := fun h ↦ hix (Subtype.ext h)
            simp [ψ, flipSub, hix, equivOfFlipGen_of_ne hix_val]
        have hinj : Function.Injective
            (ψ ∘ FreeGroup.lift fun i : {i : Fin k // i ≠ a} ↦
              (PresentedGroup.of i.val : PresentedGroup ({w ^ m} : Set _))) := by
          change Function.Injective (ψ.toMonoidHom.comp _)
          rw [hcomp]
          exact hF₁_a.comp flipSub.injective
        exact Function.Injective.of_comp hinj
    · intro hm1 g hg
      exact eq_one_of_isOfFinOrder_of_mulEquiv ψ.symm (hT₁ hm1) hg
    · intro g hg htors
      exact isCyclic_centralizer_of_isOfFinOrder_of_mulEquiv ψ.symm hC₁ hg htors

/-- **Case 2 (All Exponent Sums Nonzero)**: Given the strong induction hypothesis for all words of
length `< L`, if `w : FreeGroup (Fin k)` is cyclically reduced of length `L ≥ 2`, not a proper
power, every generator of `Fin k` occurs in `w`, and every generator has nonzero exponent sum in
`w`, then `MagnusIndProp k w m` holds. -/
theorem magnusIndProp_nonzero_expSum {L : ℕ}
    (ih : ∀ L' < L, ∀ (k : ℕ) (w : FreeGroup (Fin k)) (m : ℕ),
      FreeGroup.IsCyclicallyReduced w.toWord → w.toWord.length = L' →
      w ≠ 1 → ¬ TauCeti.IsProperPower w → 1 ≤ m → MagnusIndProp k w m)
    {k : ℕ} {w : FreeGroup (Fin k)} {m : ℕ}
    (hall : ∀ i : Fin k, i ∈ w.toWord.map Prod.fst)
    (hcr : FreeGroup.IsCyclicallyReduced w.toWord) (hlen : w.toWord.length = L)
    (hL2 : 2 ≤ L) (hnp : ¬ TauCeti.IsProperPower w) (hm : 1 ≤ m)
    (hnz : ∀ t : Fin k, Multiplicative.toAdd (FreeGroup.expSum w) t ≠ 0) :
    MagnusIndProp k w m := by
  have hk_pos : 0 < k := by
    cases htw : w.toWord with
    | nil => rw [htw, List.length_nil] at hlen; omega
    | cons p _ => exact p.1.pos
  let y : Fin k := ⟨0, hk_pos⟩
  obtain ⟨x, hxy⟩ := exists_ne_of_two_le_length hcr (hlen ▸ hL2) hnp y
  obtain ⟨hF_xy, hT_xy, hC_xy⟩ :=
    magnusCase2_ordered ih hcr hlen hnp hm hxy (hall x) (hall y) (hnz x)
  obtain ⟨hF_yx, _, _⟩ :=
    magnusCase2_ordered ih hcr hlen hnp hm hxy.symm (hall y) (hall x) (hnz y)
  refine ⟨?_, hT_xy, hC_xy⟩
  intro a _
  by_cases hay : a = y
  · rw [hay]
    exact hF_yx y hxy.symm (hnz y)
  · exact hF_xy a hay (hnz a)

end Case2Amalgamated

end PresentedGroup

end
