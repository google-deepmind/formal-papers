module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.Prod
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Order.Lattice.Nat
public import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic
public import TauCeti.GroupTheory.FreeGroup.Nielsen.Basic
public import TauCeti.GroupTheory.FreeGroup.Nielsen.Generators
public import TauCeti.GroupTheory.FreeGroup.Nielsen.RankOne
public import TauCeti.GroupTheory.FreeGroup.Nielsen.Reduction
public import TauCeti.GroupTheory.FreeGroup.Nielsen.Theorem
public import TauCeti.GroupTheory.FreeGroup.Nielsen.Tuple
public import TauCeti.GroupTheory.FreeGroup.Nielsen.Tuple.Examples

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Cyclically Reduced Word Norms, Whitehead Cuts, and the Weighted Rose Norm on $\mathrm{Aut}(F_g)$

This module develops the conjugacy-invariant cyclically reduced word length `FreeGroup.cyclicNorm`
and endomorphism/conjugacy lemmas for the upstream generator exponent-sum homomorphism
`FreeGroup.expSum` (`TauCeti.GroupTheory.FreeGroup.Abelianization.Basic`) on arbitrary free groups
`FreeGroup α` (bridging `FreeGroup.IsCyclicallyReduced`, `FreeGroup.reduceCyclically`, and
`TauCeti`'s conjugacy and power-length theorems), constructs signed-permutation automorphisms
`FreeGroup.signedPermAut` and Whitehead cut automorphisms `FreeGroup.whiteheadAut` on
`FreeGroup (Fin g)` (bridging `TauCeti.FreeGroup.generatorInversion` and
`TauCeti.FreeGroup.nielsenMul`), and defines the weighted test-word norm `FreeGroup.roseNorm` on
`MulAut (FreeGroup (Fin g))`, proving that for every $g \ge 2$ its global minimum uniquely
characterizes signed-permutation automorphisms up to inner conjugation.

## Main declarations

- `FreeGroup.SignedGen.bar`, `FreeGroup.mk_singleton_eq`, `FreeGroup.mk_singleton_bar`,
  `FreeGroup.isReduced_cons_cons_iff`, `FreeGroup.isReduced_append_of_boundary`,
  `FreeGroup.isCyclicallyReduced_iff_head_getLast`: formal bar involution on signed generators and
  boundary criteria for reduced and cyclically reduced words.
- `FreeGroup.cyclicNorm`, `FreeGroup.cyclicNorm_conj`, `FreeGroup.exists_isCyclicallyReduced_conj`,
  `FreeGroup.cyclicNorm_mk_of_isCyclicallyReduced`,
  `FreeGroup.cyclicNorm_eq_length_reduceCyclically`, `FreeGroup.cyclicNorm_pow`,
  `FreeGroup.expSum_conj`, `FreeGroup.expSum_map_end`: cyclically reduced word length and
  conjugacy/endomorphism lemmas for `FreeGroup.expSum` on `FreeGroup α`.
- `FreeGroup.mulAut_ext_of`, `FreeGroup.signedPermAut`,
  `FreeGroup.signedPermAut_refl_false_eq_generatorInversion`, `FreeGroup.IsWhiteheadCut`,
  `FreeGroup.IsGeometricWhiteheadCut`, `FreeGroup.whiteheadGenImg`, `FreeGroup.whiteheadAut`,
  `FreeGroup.whiteheadAut_mk_singleton`, `FreeGroup.whiteheadAut_pair_false_eq_nielsenMul`:
  extensionality on generators, signed-permutation automorphisms, and Whitehead cut automorphisms
  of $F_g$, with bridges to `TauCeti`.
- `FreeGroup.rosePairs`, `FreeGroup.roseWeight`, `FreeGroup.roseNorm`,
  `FreeGroup.roseNorm_le_refl_iff`: weighted rose norm on $\mathrm{Aut}(F_g)$ and characterization
  of its minimal locus for $g \ge 2$, with nontrivial positive and negative witnesses on $F_2$.
-/

@[expose] public section

namespace FreeGroup

/-! ### Signed Generator Involution and Reduced Word Boundary Criteria -/

namespace SignedGen

section BarInvolution

variable {α : Type*}

/-- Formal bar involution $(i, b) \mapsto (i, \neg b)$ on signed free-group generators
$\alpha \times \mathrm{Bool}$. -/
def bar (s : α × Bool) : α × Bool := (s.1, !s.2)

/-- Definitional formula for `FreeGroup.SignedGen.bar`. -/
lemma bar_def (s : α × Bool) : bar s = (s.1, !s.2) := rfl

/-- Applying `FreeGroup.SignedGen.bar` preserves the underlying generator index. -/
@[simp, grind =] lemma bar_fst (s : α × Bool) : (bar s).1 = s.1 := rfl

/-- Applying `FreeGroup.SignedGen.bar` negates the Boolean sign. -/
@[simp, grind =] lemma bar_snd (s : α × Bool) : (bar s).2 = !s.2 := rfl

/-- Pairwise evaluation of `FreeGroup.SignedGen.bar` on `(a, b)`. -/
@[simp, grind =] lemma bar_mk (a : α) (b : Bool) : bar (a, b) = (a, !b) := rfl

/-- `FreeGroup.SignedGen.bar` is an involution on `α × Bool`. -/
@[simp, grind =] lemma bar_bar (s : α × Bool) : bar (bar s) = s := by
  rcases s with ⟨a, b⟩; simp [bar]

/-- No signed generator equals its own formal bar under `FreeGroup.SignedGen.bar`. -/
@[simp] lemma bar_ne_self (s : α × Bool) : bar s ≠ s := by
  intro h
  have hb := congrArg Prod.snd h
  rcases s with ⟨_, _ | _⟩ <;> simp at hb

/-- Two signed generators share the same underlying generator index if and only if they are equal
or formal bars of one another. -/
lemma fst_eq_iff_eq_or_eq_bar (u v : α × Bool) :
    u.1 = v.1 ↔ u = v ∨ u = bar v := by
  rcases u with ⟨ui, ub⟩; rcases v with ⟨vi, vb⟩
  rw [bar_mk]
  refine ⟨fun h ↦ ?_, ?_⟩
  · dsimp only at h; subst h; cases ub <;> cases vb <;> simp
  · rintro (h | h)
    · exact congrArg Prod.fst h
    · exact (congrArg Prod.fst h : ui = vi)

end BarInvolution

end SignedGen

section ReducedWordHelpers

variable {α : Type*}

/-- Evaluation of a single signed generator `s : α × Bool` inside `FreeGroup α`. -/
lemma mk_singleton_eq (s : α × Bool) :
    mk [s] = if s.2 then of s.1 else (of s.1)⁻¹ := by
  rcases s with ⟨a, _ | _⟩ <;> rfl

/-- The free-group generator of `SignedGen.bar s` is the inverse of `mk [s]`. -/
lemma mk_singleton_bar (s : α × Bool) :
    mk [SignedGen.bar s] = (mk [s])⁻¹ := by
  rcases s with ⟨_, _ | _⟩ <;> simp [mk_singleton_eq]

/-- Two-head characterization of `FreeGroup.IsReduced` via `SignedGen.bar`. -/
lemma isReduced_cons_cons_iff (a b : α × Bool) (l : List (α × Bool)) :
    IsReduced (a :: b :: l) ↔ a ≠ SignedGen.bar b ∧ IsReduced (b :: l) := by
  rw [isReduced_cons_cons]
  refine and_congr_left' ?_
  rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
  cases a₂ <;> cases b₂ <;> simp [SignedGen.bar]

/-- Concatenating two reduced words yields a reduced word whenever the last letter of the first
word is not `SignedGen.bar` of the first letter of the second word. -/
lemma isReduced_append_of_boundary {w₁ w₂ : List (α × Bool)}
    (h₁ : IsReduced w₁) (h₂ : IsReduced w₂)
    (hb : ∀ a b, w₁.getLast? = some a → w₂.head? = some b → a ≠ SignedGen.bar b) :
    IsReduced (w₁ ++ w₂) := by
  refine List.isChain_append.mpr ⟨h₁, h₂, fun a ha b hb' hab ↦ ?_⟩
  have hne := hb a b (Option.mem_def.mp ha) (Option.mem_def.mp hb')
  rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
  dsimp only at hab; subst hab
  cases a₂ <;> cases b₂ <;> simp [SignedGen.bar] at hne ⊢

/-- Characterization of `FreeGroup.IsCyclicallyReduced` via `FreeGroup.IsReduced` and non-bar
endpoints `w.head?` and `w.getLast?`. -/
lemma isCyclicallyReduced_iff_head_getLast (w : List (α × Bool)) :
    IsCyclicallyReduced w ↔
      IsReduced w ∧
        ∀ a b : α × Bool, w.head? = some a → w.getLast? = some b → a ≠ SignedGen.bar b := by
  rw [isCyclicallyReduced_iff]
  refine and_congr_right' ⟨fun h a b ha hb heq ↦ ?_, fun h b hb a ha hfst ↦ ?_⟩
  · subst heq
    have h2 := h b (Option.mem_def.mpr hb) (SignedGen.bar b) (Option.mem_def.mpr ha) rfl
    rcases b with ⟨_, _ | _⟩ <;> simp [SignedGen.bar] at h2
  · have hne := h a b (Option.mem_def.mp ha) (Option.mem_def.mp hb)
    rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
    dsimp only at hfst; subst hfst
    cases a₂ <;> cases b₂ <;> simp [SignedGen.bar] at hne ⊢

end ReducedWordHelpers

/-! ### Cyclically Reduced Word Norm and Generator Exponent Sums -/

section CyclicWordNorm

variable {α : Type*}

/-- **Cyclically reduced word length** $\|x\|_{\mathrm{cyc}}$ of $x \in \mathrm{FreeGroup}(\alpha)$,
defined as the minimum reduced word length `FreeGroup.norm` over all conjugates $g x g^{-1}$. -/
noncomputable def cyclicNorm (x : FreeGroup α) : ℕ :=
  sInf (Set.range fun g : FreeGroup α ↦ by classical exact (g * x * g⁻¹).norm)

section DecidableNormAPI

variable [DecidableEq α]

/-- Definitional formula for `FreeGroup.cyclicNorm` using an ambient `[DecidableEq α]` instance. -/
lemma cyclicNorm_def (x : FreeGroup α) :
    x.cyclicNorm = sInf (Set.range fun g : FreeGroup α ↦ (g * x * g⁻¹).norm) := by
  dsimp only [cyclicNorm]
  congr 1; ext n; simp only [Set.mem_range]
  refine exists_congr fun g ↦ ?_
  have hdec : Classical.decEq α = ‹DecidableEq α› := Subsingleton.elim _ _
  exact iff_of_eq (congrArg (fun inst ↦ @norm α inst (g * x * g⁻¹) = n) hdec)

/-- Every element of `FreeGroup α` admits a conjugate whose reduced word norm equals
`FreeGroup.cyclicNorm`. -/
lemma exists_conj_norm_eq_cyclicNorm (x : FreeGroup α) :
    ∃ g : FreeGroup α, (g * x * g⁻¹).norm = x.cyclicNorm := by
  rw [cyclicNorm_def]; exact csInf_mem (Set.range_nonempty _)

/-- The cyclically reduced word norm is bounded above by the reduced word norm of any conjugate. -/
lemma cyclicNorm_le_norm_conj (x g : FreeGroup α) :
    x.cyclicNorm ≤ (g * x * g⁻¹).norm := by
  rw [cyclicNorm_def]; exact csInf_le (OrderBot.bddBelow _) (Set.mem_range_self g)

/-- The cyclically reduced word norm of `x` is at most its reduced word norm `x.norm`. -/
lemma cyclicNorm_le_norm (x : FreeGroup α) : x.cyclicNorm ≤ x.norm := by
  simpa using cyclicNorm_le_norm_conj x 1

private lemma reduceCyclically_eq_self_of_isCyclicallyReduced {w : List (α × Bool)}
    (hw : IsCyclicallyReduced w) : reduceCyclically w = w := by
  have h := reduceCyclically.conj_conjugator_reduceCyclically w
  rcases eq_or_ne (reduceCyclically.conjugator w) [] with hc | hc
  · simpa [hc] using h
  · exact (not_isCyclicallyReduced_append_append_invRev hc (reduceCyclically w) (h.symm ▸ hw)).elim

/-- Bridge to `FreeGroup.reduceCyclically`: the cyclically reduced norm of `x` equals the length of
the cyclic reduction of its reduced word `x.toWord`. -/
theorem cyclicNorm_eq_length_reduceCyclically (x : FreeGroup α) :
    x.cyclicNorm = (reduceCyclically x.toWord).length := by
  apply le_antisymm
  · let c := mk (reduceCyclically.conjugator x.toWord)
    have hconj : c⁻¹ * x * (c⁻¹)⁻¹ = mk (reduceCyclically x.toWord) := by
      have hm := mk_conjugator_mul_mk_reduceCyclically x.toWord
      rw [mk_toWord] at hm
      conv_lhs => rw [← hm]
      dsimp only [c]; group
    have hred : IsReduced (reduceCyclically x.toWord) :=
      (reduceCyclically.isCyclicallyReduced isReduced_toWord).isReduced
    have hle := cyclicNorm_le_norm_conj x c⁻¹
    rwa [hconj, norm, toWord_mk, hred.reduce_eq] at hle
  · obtain ⟨g, hg⟩ := exists_conj_norm_eq_cyclicNorm x
    set y := g * x * g⁻¹
    have hlen_eq : (reduceCyclically x.toWord).length = (reduceCyclically y.toWord).length :=
      (isConj_iff_isRotated_reduceCyclically.mp (isConj_iff.mpr ⟨g, rfl⟩)).perm.length_eq
    have hdec := congrArg List.length (reduceCyclically.conj_conjugator_reduceCyclically y.toWord)
    simp only [List.length_append] at hdec
    have hy : y.toWord.length = x.cyclicNorm := hg
    omega

end DecidableNormAPI

/-- Conjugacy invariance of `FreeGroup.cyclicNorm`. -/
@[simp, grind =] theorem cyclicNorm_conj (u x : FreeGroup α) :
    (u * x * u⁻¹).cyclicNorm = x.cyclicNorm := by
  classical
  rw [cyclicNorm_eq_length_reduceCyclically, cyclicNorm_eq_length_reduceCyclically]
  exact ((isConj_iff_isRotated_reduceCyclically.mp (isConj_iff.mpr ⟨u, rfl⟩)).perm.length_eq).symm

/-- Conjugacy invariance of `FreeGroup.cyclicNorm` under `MulAut.conj`. -/
@[grind =] lemma cyclicNorm_conj_apply (u x : FreeGroup α) :
    (MulAut.conj u x).cyclicNorm = x.cyclicNorm := by rw [MulAut.conj_apply, cyclicNorm_conj]

/-- The identity element of `FreeGroup α` has `FreeGroup.cyclicNorm` equal to `0`. -/
@[simp, grind =] lemma cyclicNorm_one : (1 : FreeGroup α).cyclicNorm = 0 := by
  classical exact Nat.eq_zero_of_le_zero (by simpa using cyclicNorm_le_norm (1 : FreeGroup α))

/-- An element of `FreeGroup α` has `FreeGroup.cyclicNorm` zero if and only if it is `1`. -/
@[simp, grind =] lemma cyclicNorm_eq_zero_iff {x : FreeGroup α} :
    x.cyclicNorm = 0 ↔ x = 1 := by
  classical
  rw [cyclicNorm_eq_length_reduceCyclically, List.length_eq_zero_iff,
    reduceCyclically_toWord_eq_nil_iff]

/-- Every non-identity element of `FreeGroup α` has positive `FreeGroup.cyclicNorm`. -/
lemma cyclicNorm_pos_of_ne_one {x : FreeGroup α} (hx : x ≠ 1) : 1 ≤ x.cyclicNorm := by
  have h0 : x.cyclicNorm ≠ 0 := mt cyclicNorm_eq_zero_iff.mp hx; omega

/-- Every element $x \in \mathrm{FreeGroup}(\alpha)$ is conjugate to `FreeGroup.mk w` for a
cyclically reduced word $w$ of length `x.cyclicNorm`. -/
theorem exists_isCyclicallyReduced_conj (x : FreeGroup α) :
    ∃ (w : List (α × Bool)) (g : FreeGroup α),
      IsCyclicallyReduced w ∧ w.length = x.cyclicNorm ∧ g * x * g⁻¹ = mk w := by
  classical
  refine ⟨reduceCyclically x.toWord, (mk (reduceCyclically.conjugator x.toWord))⁻¹,
    reduceCyclically.isCyclicallyReduced isReduced_toWord,
    (cyclicNorm_eq_length_reduceCyclically x).symm, ?_⟩
  let c := mk (reduceCyclically.conjugator x.toWord)
  have hm : c * mk (reduceCyclically x.toWord) * c⁻¹ = x := by
    dsimp only [c]; rw [mk_conjugator_mul_mk_reduceCyclically, mk_toWord]
  change c⁻¹ * x * (c⁻¹)⁻¹ = mk (reduceCyclically x.toWord)
  conv_lhs => rw [← hm]
  group

/-- If $w$ is cyclically reduced, then `FreeGroup.cyclicNorm (FreeGroup.mk w)` equals `w.length`. -/
theorem cyclicNorm_mk_of_isCyclicallyReduced {w : List (α × Bool)} (hw : IsCyclicallyReduced w) :
    (mk w).cyclicNorm = w.length := by
  classical
  rw [cyclicNorm_eq_length_reduceCyclically, toWord_mk, hw.isReduced.reduce_eq,
    reduceCyclically_eq_self_of_isCyclicallyReduced hw]

/-- Every single signed generator word `mk [s]` has `FreeGroup.cyclicNorm` equal to `1`. -/
@[simp, grind =] lemma cyclicNorm_mk_singleton (s : α × Bool) : (mk [s]).cyclicNorm = 1 :=
  cyclicNorm_mk_of_isCyclicallyReduced IsCyclicallyReduced.singleton

/-- Every free generator `of i` has `FreeGroup.cyclicNorm` equal to `1`. -/
@[simp, grind =] lemma cyclicNorm_of (i : α) : (of i).cyclicNorm = 1 :=
  cyclicNorm_mk_singleton (i, true)

/-- Inversion invariance of `FreeGroup.cyclicNorm`. -/
@[simp, grind =] lemma cyclicNorm_inv (x : FreeGroup α) : x⁻¹.cyclicNorm = x.cyclicNorm := by
  classical
  rw [cyclicNorm_def, cyclicNorm_def]
  congr 1; ext n; simp only [Set.mem_range]
  refine exists_congr fun g ↦ ?_
  rw [show g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ by group, norm_inv_eq]

/-- Homogeneous scaling of `FreeGroup.cyclicNorm` under natural-number powers. -/
theorem cyclicNorm_pow (x : FreeGroup α) (n : ℕ) :
    (x ^ n).cyclicNorm = n * x.cyclicNorm := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have h1 := norm_pow_eq (x ^ n) (by decide : 0 < 1)
    have h2 := norm_pow_eq (x ^ n) (by decide : 0 < 2)
    rw [pow_one, norm_pow_eq x hn_pos] at h1
    rw [← pow_mul, norm_pow_eq x (Nat.mul_pos hn_pos (by decide : 0 < 2)),
      Nat.mul_right_comm n 2] at h2
    rw [cyclicNorm_eq_length_reduceCyclically, cyclicNorm_eq_length_reduceCyclically]; omega

/-- A two-letter word on distinct generator indices has `FreeGroup.cyclicNorm` equal to `2`. -/
lemma cyclicNorm_mul_of_ne {i j : α} (hne : i ≠ j) (b₁ b₂ : Bool) :
    (mk [(i, b₁), (j, b₂)]).cyclicNorm = 2 := by
  refine cyclicNorm_mk_of_isCyclicallyReduced (isCyclicallyReduced_iff_head_getLast _ |>.mpr ?_)
  refine ⟨(isReduced_cons_cons_iff _ _ _).mpr ⟨fun h ↦ hne (congrArg Prod.fst h),
    IsReduced.singleton⟩, fun a b ha hb hab ↦ ?_⟩
  simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
    Option.some.injEq] at ha hb
  subst ha hb; exact hne (congrArg Prod.fst hab)

end CyclicWordNorm

section ExponentSum

variable {α : Type*} [DecidableEq α]

/-- Conjugacy invariance of `FreeGroup.expSum`. -/
@[grind =] lemma expSum_conj (u x : FreeGroup α) :
    expSum (u * x * u⁻¹) = expSum x := by
  simp

/-- Matrix-coefficient expansion of `FreeGroup.expSum` along an endomorphism of a finitely
generated free group `FreeGroup α`. -/
theorem expSum_map_end [Fintype α] (f : FreeGroup α →* FreeGroup α) (a : α) (x : FreeGroup α) :
    (expSum (f x)).toAdd a =
      ∑ b : α, (expSum (f (of b))).toAdd a * (expSum x).toAdd b := by
  induction x using FreeGroup.induction_on with
  | one => simp
  | of c =>
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hbc; simp [Pi.single_eq_of_ne hbc]
    · intro hc; exact (hc (Finset.mem_univ c)).elim
  | inv_of c ih =>
    simp only [_root_.map_inv, toAdd_inv, Pi.neg_apply, ih, ← Finset.sum_neg_distrib, mul_neg]
  | mul x y ihx ihy =>
    simp only [_root_.map_mul, toAdd_mul, Pi.add_apply, ihx, ihy, ← Finset.sum_add_distrib,
      mul_add]

end ExponentSum

/-! ### Signed-Permutation Automorphisms and Whitehead Cut Automorphisms -/

section SignedPermAndWhiteheadAut

/-- Two automorphisms of a free group `FreeGroup α` coincide if they agree on all generators. -/
lemma mulAut_ext_of {α : Type*} {Φ Ψ : MulAut (FreeGroup α)}
    (h : ∀ a : α, Φ (of a) = Ψ (of a)) : Φ = Ψ :=
  MulEquiv.toMonoidHom_injective (ext_hom _ _ h)

/-- Signed-permutation automorphism of $\mathrm{FreeGroup}(\mathrm{Fin}\,g)$ sending generator $i$
to $x_{\sigma(i)}^{\pm 1}$ according to `ε i`. -/
def signedPermAut {g : ℕ} (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool) :
    MulAut (FreeGroup (Fin g)) :=
  MonoidHom.toMulEquiv
    (lift fun i ↦ mk [(σ i, ε i)])
    (lift fun j ↦ mk [(σ.symm j, ε (σ.symm j))])
    (by apply ext_hom; intro i; cases hε : ε i <;> simp [mk_singleton_eq, hε])
    (by apply ext_hom; intro j; cases hε : ε (σ.symm j) <;> simp [mk_singleton_eq, hε])

/-- Definitional formula for `FreeGroup.signedPermAut` via `FreeGroup.lift`. -/
lemma signedPermAut_def {g : ℕ} (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool)
    (w : FreeGroup (Fin g)) : signedPermAut σ ε w = (lift fun i ↦ mk [(σ i, ε i)]) w := rfl

/-- Evaluation of `FreeGroup.signedPermAut σ ε` on a free generator `of i`. -/
@[simp, grind =] lemma signedPermAut_of {g : ℕ} (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool)
    (i : Fin g) : signedPermAut σ ε (of i) = mk [(σ i, ε i)] := by simp [signedPermAut]

/-- The identity permutation with all-`true` signs induces the identity automorphism. -/
@[simp, grind =] lemma signedPermAut_refl (g : ℕ) :
    signedPermAut (Equiv.refl (Fin g)) (fun _ ↦ true) = MulEquiv.refl (FreeGroup (Fin g)) :=
  mulAut_ext_of fun i ↦ by rw [signedPermAut_of]; rfl

/-- Composition law for signed-permutation automorphisms under left-to-right `MulEquiv.trans`. -/
lemma signedPermAut_trans_signedPermAut {g : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin g)) (ε₁ ε₂ : Fin g → Bool) :
    (signedPermAut σ₁ ε₁).trans (signedPermAut σ₂ ε₂) =
      signedPermAut (σ₁.trans σ₂) (fun i ↦ ε₁ i == ε₂ (σ₁ i)) :=
  mulAut_ext_of fun i ↦ by
    simp only [MulEquiv.trans_apply, signedPermAut_of]
    cases h1 : ε₁ i <;> cases h2 : ε₂ (σ₁ i) <;> simp [mk_singleton_eq, signedPermAut_of, h2]

/-- Inverse of a signed-permutation automorphism as a signed-permutation automorphism. -/
lemma signedPermAut_symm_eq {g : ℕ} (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool) :
    (signedPermAut σ ε).symm = signedPermAut σ.symm (fun j ↦ ε (σ.symm j)) :=
  mulAut_ext_of fun j ↦ by simp [signedPermAut]

/-- Bridge to `TauCeti.FreeGroup.generatorInversion`: the all-`false` identity-permutation
`signedPermAut` inverts every free generator. -/
theorem signedPermAut_refl_false_eq_generatorInversion (g : ℕ) :
    signedPermAut (Equiv.refl (Fin g)) (fun _ ↦ false) = TauCeti.FreeGroup.generatorInversion :=
  mulAut_ext_of fun i ↦ by
    rw [signedPermAut_of, TauCeti.FreeGroup.generatorInversion_of, mk_singleton_eq]; rfl

/-- A subset $A \subseteq \mathrm{Fin}\,g \times \mathrm{Bool}$ is a **Whitehead cut** with
distinguished cut letter $a$ if $a \in A$ and $\bar{a} \notin A$. -/
def IsWhiteheadCut {g : ℕ} (A : Finset (Fin g × Bool)) (a : Fin g × Bool) : Prop :=
  a ∈ A ∧ SignedGen.bar a ∉ A

/-- Equivalence characterization of `FreeGroup.IsWhiteheadCut A a`. -/
@[simp, grind =] lemma isWhiteheadCut_iff {g : ℕ} (A : Finset (Fin g × Bool)) (a : Fin g × Bool) :
    IsWhiteheadCut A a ↔ a ∈ A ∧ SignedGen.bar a ∉ A := Iff.rfl

/-- Decidability of `FreeGroup.IsWhiteheadCut`. -/
instance instDecidableIsWhiteheadCut {g : ℕ} (A : Finset (Fin g × Bool)) (a : Fin g × Bool) :
    Decidable (IsWhiteheadCut A a) :=
  inferInstanceAs (Decidable (a ∈ A ∧ SignedGen.bar a ∉ A))

/-- A Whitehead cut $(A, a)$ on $\mathrm{Fin}\,g \times \mathrm{Bool}$ is **geometric** if both
$A$ and its complement have cardinality at least $2$ ($2 \le |A| \le 2g - 2$), corresponding to a
valence-$\ge 3$ two-vertex blow-up of the $g$-petal rose. -/
def IsGeometricWhiteheadCut {g : ℕ} (A : Finset (Fin g × Bool)) (a : Fin g × Bool) : Prop :=
  IsWhiteheadCut A a ∧ 2 ≤ A.card ∧ A.card + 2 ≤ 2 * g

/-- Equivalence characterization of `FreeGroup.IsGeometricWhiteheadCut A a`. -/
@[simp, grind =] lemma isGeometricWhiteheadCut_iff {g : ℕ} (A : Finset (Fin g × Bool))
    (a : Fin g × Bool) :
    IsGeometricWhiteheadCut A a ↔ IsWhiteheadCut A a ∧ 2 ≤ A.card ∧ A.card + 2 ≤ 2 * g := Iff.rfl

/-- Decidability of `FreeGroup.IsGeometricWhiteheadCut`. -/
instance instDecidableIsGeometricWhiteheadCut {g : ℕ} (A : Finset (Fin g × Bool))
    (a : Fin g × Bool) : Decidable (IsGeometricWhiteheadCut A a) :=
  inferInstanceAs (Decidable (IsWhiteheadCut A a ∧ 2 ≤ A.card ∧ A.card + 2 ≤ 2 * g))

/-- Generator image of $i \in \mathrm{Fin}\,g$ under a Whitehead cut $(A, a)$ (`pos = true` for
the forward automorphism, `pos = false` for its inverse): fixes $x_{a.1}$, and for $i \ne a.1$
multiplies $x_i$ on the left by $a^{\pm 1}$ when $(i, \mathrm{true}) \in A$ and on the right by
$a^{\mp 1}$ when $(i, \mathrm{false}) \in A$. -/
def whiteheadGenImg {g : ℕ} (A : Finset (Fin g × Bool)) (a : Fin g × Bool) (pos : Bool)
    (i : Fin g) : FreeGroup (Fin g) :=
  if i = a.1 then of i
  else
    (if (i, true) ∈ A then mk [(a.1, a.2 == pos)] else 1) *
      of i *
      (if (i, false) ∈ A then (mk [(a.1, a.2 == pos)])⁻¹ else 1)

/-- Definitional formula for `FreeGroup.whiteheadGenImg`. -/
lemma whiteheadGenImg_def {g : ℕ} (A : Finset (Fin g × Bool)) (a : Fin g × Bool) (pos : Bool)
    (i : Fin g) :
    whiteheadGenImg A a pos i =
      if i = a.1 then of i
      else
        (if (i, true) ∈ A then mk [(a.1, a.2 == pos)] else 1) *
          of i *
          (if (i, false) ∈ A then (mk [(a.1, a.2 == pos)])⁻¹ else 1) := rfl

/-- `FreeGroup.whiteheadGenImg A a pos` fixes the distinguished generator index `a.1`. -/
@[simp, grind =] lemma whiteheadGenImg_self {g : ℕ} (A : Finset (Fin g × Bool)) (a : Fin g × Bool)
    (pos : Bool) : whiteheadGenImg A a pos a.1 = of a.1 := by simp [whiteheadGenImg]

private lemma lift_whiteheadGenImg_comp {g : ℕ} (A : Finset (Fin g × Bool))
    (a : Fin g × Bool) (b₁ b₂ : Bool) (hb : b₂ = !b₁) (i : Fin g) :
    (lift (whiteheadGenImg A a b₁)) (whiteheadGenImg A a b₂ i) = of i := by
  subst hb
  by_cases hi : i = a.1
  · subst hi; simp [whiteheadGenImg]
  · have hof : (lift (whiteheadGenImg A a b₁)) (of i) = whiteheadGenImg A a b₁ i := by simp
    simp only [whiteheadGenImg_def, hi, ↓reduceIte] at hof ⊢
    have ha_lift : ∀ c : Bool,
        (lift (whiteheadGenImg A a b₁)) (mk [(a.1, c)]) = mk [(a.1, c)] := fun c ↦ by
      cases c <;> simp [mk_singleton_eq]
    have hinv_a : mk [(a.1, a.2 == !b₁)] = (mk [(a.1, a.2 == b₁)])⁻¹ := by
      rcases a with ⟨_, _ | _⟩ <;> cases b₁ <;> simp [mk_singleton_eq]
    by_cases ht : (i, true) ∈ A <;> by_cases hf : (i, false) ∈ A <;>
      (simp only [ht, hf, ↓reduceIte, _root_.map_mul, _root_.map_one, _root_.map_inv, hof,
        ha_lift, hinv_a]; group)

/-- **Whitehead cut automorphism** $(A, a) \in \mathrm{Aut}(F_g)$, fixing $x_{a.1}$ and
multiplying each generator $x_i$ ($i \ne a.1$) on the left by $a$ when $(i, \mathrm{true}) \in A$
and on the right by $a^{-1}$ when $(i, \mathrm{false}) \in A$. -/
def whiteheadAut {g : ℕ} (A : Finset (Fin g × Bool)) (a : Fin g × Bool) :
    MulAut (FreeGroup (Fin g)) :=
  MonoidHom.toMulEquiv
    (lift (whiteheadGenImg A a true))
    (lift (whiteheadGenImg A a false))
    (by apply ext_hom; intro i; simpa using lift_whiteheadGenImg_comp A a false true rfl i)
    (by apply ext_hom; intro i; simpa using lift_whiteheadGenImg_comp A a true false rfl i)

/-- Definitional formula for `FreeGroup.whiteheadAut` via `FreeGroup.lift`. -/
lemma whiteheadAut_def {g : ℕ} (A : Finset (Fin g × Bool)) (a : Fin g × Bool)
    (w : FreeGroup (Fin g)) : whiteheadAut A a w = (lift (whiteheadGenImg A a true)) w := rfl

/-- Evaluation of `FreeGroup.whiteheadAut A a` on a free generator `of i`. -/
@[simp, grind =] lemma whiteheadAut_of {g : ℕ} (A : Finset (Fin g × Bool)) (a : Fin g × Bool)
    (i : Fin g) : whiteheadAut A a (of i) = whiteheadGenImg A a true i := by simp [whiteheadAut]

/-- Evaluation of `(FreeGroup.whiteheadAut A a).symm` on a free generator `of i`. -/
@[simp, grind =] lemma whiteheadAut_symm_of {g : ℕ} (A : Finset (Fin g × Bool)) (a : Fin g × Bool)
    (i : Fin g) : (whiteheadAut A a).symm (of i) = whiteheadGenImg A a false i := by
  simp [whiteheadAut]

/-- Evaluation of `FreeGroup.whiteheadAut` on a signed generator `s : Fin g × Bool` when
`FreeGroup.IsWhiteheadCut A a` holds. -/
theorem whiteheadAut_mk_singleton {g : ℕ} {A : Finset (Fin g × Bool)} {a : Fin g × Bool}
    (hcut : IsWhiteheadCut A a) (s : Fin g × Bool) :
    whiteheadAut A a (mk [s]) =
      (if s ∈ A.erase a then mk [a] else 1) *
        mk [s] *
        (if SignedGen.bar s ∈ A.erase a then (mk [a])⁻¹ else 1) := by
  rcases s with ⟨i, b⟩
  by_cases hi : i = a.1
  · subst hi
    have hnot : ∀ c : Bool, (a.1, c) ∉ A.erase a := fun c hm ↦ by
      rcases (SignedGen.fst_eq_iff_eq_or_eq_bar (a.1, c) a).mp rfl with heq | hbar
      · exact Finset.notMem_erase a A (heq ▸ hm)
      · exact hcut.2 (hbar ▸ Finset.mem_of_mem_erase hm)
    simp only [SignedGen.bar_mk, hnot, ↓reduceIte, one_mul, mul_one]
    cases b <;> simp [mk_singleton_eq]
  · have hne1 : (i, b) ≠ a := fun h ↦ hi (congrArg Prod.fst h)
    have hne2 : SignedGen.bar (i, b) ≠ a := fun h ↦ hi (congrArg Prod.fst h)
    simp only [Finset.mem_erase, hne1, hne2, ne_eq, not_false_eq_true, true_and]
    have ha_eq : (a.1, a.2 == true) = a := by rcases a with ⟨_, _ | _⟩ <;> rfl
    cases b
    · rw [mk_singleton_eq]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [_root_.map_inv, whiteheadAut_of, whiteheadGenImg_def]
      simp only [hi, ↓reduceIte, ha_eq, SignedGen.bar_mk, Bool.not_false]
      by_cases ht : (i, true) ∈ A <;> by_cases hf : (i, false) ∈ A <;>
        (simp only [ht, hf, ↓reduceIte]; group)
    · rw [mk_singleton_eq]; simp only [↓reduceIte, whiteheadAut_of, whiteheadGenImg_def,
        hi, ha_eq, SignedGen.bar_mk, Bool.not_true]

/-- Bridge to `TauCeti.FreeGroup.nielsenMul`: the two-letter Whitehead cut
`({(j, false), (i, false)}, (j, false))` ($i \ne j$) equals the elementary right Nielsen
multiplication sending $x_i \mapsto x_i x_j$ and fixing every other generator. -/
theorem whiteheadAut_pair_false_eq_nielsenMul {g : ℕ} {i j : Fin g} (hne : i ≠ j) :
    whiteheadAut {(j, false), (i, false)} (j, false) =
      TauCeti.FreeGroup.nielsenMul i j hne 1 :=
  mulAut_ext_of fun k ↦ by
    rw [whiteheadAut_of, whiteheadGenImg_def]
    by_cases hki : k = i
    · subst hki; simp [hne, mk_singleton_eq]
    · rw [TauCeti.FreeGroup.nielsenMul_of_ne i j k hne 1 hki]
      by_cases hkj : k = j <;> simp [hkj, hki]

/-- Positive and negative witnesses for `FreeGroup.IsWhiteheadCut` on `Fin 2 × Bool`. -/
theorem exists_isWhiteheadCut_and_not_fin_two :
    (∃ (A : Finset (Fin 2 × Bool)) (a : Fin 2 × Bool), IsWhiteheadCut A a) ∧
      ∃ (A : Finset (Fin 2 × Bool)) (a : Fin 2 × Bool), ¬ IsWhiteheadCut A a :=
  ⟨⟨{(0, true)}, (0, true), by decide⟩, ⟨{(0, true), (0, false)}, (0, true), by decide⟩⟩

/-- Positive and negative witnesses for `FreeGroup.IsGeometricWhiteheadCut` on `Fin 2 × Bool`,
including a genuine `FreeGroup.IsWhiteheadCut` that is non-geometric. -/
theorem exists_isGeometricWhiteheadCut_and_not_fin_two :
    (∃ (A : Finset (Fin 2 × Bool)) (a : Fin 2 × Bool), IsGeometricWhiteheadCut A a) ∧
      ∃ (A : Finset (Fin 2 × Bool)) (a : Fin 2 × Bool),
        IsWhiteheadCut A a ∧ ¬ IsGeometricWhiteheadCut A a :=
  ⟨⟨{(1, false), (0, false)}, (1, false), by decide⟩, ⟨{(0, true)}, (0, true), by decide⟩⟩

end SignedPermAndWhiteheadAut

/-! ### Weighted Rose Norm and Characterization of Its Minimal Locus -/

section WeightedRoseNorm

/-- Strict-upper-triangular index pairs $\{(i, j) \in \mathrm{Fin}\,g \times \mathrm{Fin}\,g \mid
i < j\}$. -/
def rosePairs (g : ℕ) : Finset (Fin g × Fin g) := Finset.univ.filter fun p ↦ p.1 < p.2

/-- Definitional formula for `FreeGroup.rosePairs`. -/
lemma rosePairs_def (g : ℕ) : rosePairs g = Finset.univ.filter fun p ↦ p.1 < p.2 := rfl

/-- Membership characterization for `FreeGroup.rosePairs g`. -/
@[simp, grind =] lemma mem_rosePairs {g : ℕ} {p : Fin g × Fin g} :
    p ∈ rosePairs g ↔ p.1 < p.2 := Finset.mem_filter_univ p

/-- Twice the number of strict-upper-triangular pairs in `Fin g × Fin g` is at most $g^2$. -/
lemma two_mul_card_rosePairs_le (g : ℕ) : 2 * (rosePairs g).card ≤ g * g := by
  let swap : Fin g × Fin g ↪ Fin g × Fin g := (Equiv.prodComm (Fin g) (Fin g)).toEmbedding
  have hdisj : Disjoint (rosePairs g) ((rosePairs g).map swap) :=
    Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp₂
      exact lt_asymm (mem_rosePairs.mp hp₁) (mem_rosePairs.mp hq)
  have hle := Finset.card_le_univ (rosePairs g ∪ (rosePairs g).map swap)
  rwa [Finset.card_union_of_disjoint hdisj, Finset.card_map, ← two_mul, Fintype.card_prod,
    Fintype.card_fin] at hle

/-- Weight $g^2 + 1$ assigned to single-generator cyclic lengths in `FreeGroup.roseNorm`. -/
def roseWeight (g : ℕ) : ℕ := g * g + 1

/-- Definitional formula for `FreeGroup.roseWeight`. -/
lemma roseWeight_def (g : ℕ) : roseWeight g = g * g + 1 := rfl

/-- **Weighted rose norm** on $\mathrm{Aut}(F_g)$ measuring the cyclically reduced lengths of
$\Phi(x_i)$ (with weight $g^2 + 1$) and $\Phi(x_i x_j)$ ($i < j$, with weight $1$). -/
noncomputable def roseNorm {g : ℕ} (Φ : MulAut (FreeGroup (Fin g))) : ℕ :=
  roseWeight g * (∑ i : Fin g, (Φ (of i)).cyclicNorm) +
    ∑ p ∈ rosePairs g, (Φ (of p.1 * of p.2)).cyclicNorm

/-- Definitional formula for `FreeGroup.roseNorm`. -/
lemma roseNorm_def {g : ℕ} (Φ : MulAut (FreeGroup (Fin g))) :
    roseNorm Φ =
      roseWeight g * (∑ i : Fin g, (Φ (of i)).cyclicNorm) +
        ∑ p ∈ rosePairs g, (Φ (of p.1 * of p.2)).cyclicNorm := rfl

/-- `FreeGroup.roseNorm` is invariant under post-composition with inner automorphisms of $F_g$. -/
@[simp, grind =] lemma roseNorm_trans_conj {g : ℕ} (Φ : MulAut (FreeGroup (Fin g)))
    (u : FreeGroup (Fin g)) : roseNorm (Φ.trans (MulAut.conj u)) = roseNorm Φ := by
  simp [roseNorm]

/-- `FreeGroup.roseNorm` at any signed-permutation automorphism equals
$(g^2 + 1) g + 2 \binom{g}{2}$. -/
@[simp, grind =] lemma roseNorm_signedPermAut {g : ℕ} (σ : Equiv.Perm (Fin g))
    (ε : Fin g → Bool) :
    roseNorm (signedPermAut σ ε) = roseWeight g * g + 2 * (rosePairs g).card := by
  dsimp only [roseNorm]
  have h1 : ∑ i : Fin g, (signedPermAut σ ε (of i)).cyclicNorm = g := by simp
  have hterm : ∀ p ∈ rosePairs g, (signedPermAut σ ε (of p.1 * of p.2)).cyclicNorm = 2 := by
    intro p hp
    have hne : σ p.1 ≠ σ p.2 := fun h ↦
      Nat.ne_of_lt (mem_rosePairs.mp hp) (congrArg Fin.val (σ.injective h))
    rw [_root_.map_mul, signedPermAut_of, signedPermAut_of, mul_mk]
    exact cyclicNorm_mul_of_ne hne (ε p.1) (ε p.2)
  rw [h1, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]; omega

/-- Value of `FreeGroup.roseNorm` at the identity automorphism of `FreeGroup (Fin g)`. -/
@[simp, grind =] lemma roseNorm_refl (g : ℕ) :
    roseNorm (MulEquiv.refl (FreeGroup (Fin g))) = roseWeight g * g + 2 * (rosePairs g).card := by
  rw [← signedPermAut_refl, roseNorm_signedPermAut]

private lemma mk_singleton_eq_zpow {α : Type*} (k : α) (b : Bool) :
    mk [(k, b)] = of k ^ (if b then (1 : ℤ) else -1) := by
  cases b <;> simp [mk_singleton_eq]

private lemma conj_mul_zpow_mk {α : Type*} (v : FreeGroup α) (k : α) (b : Bool) (r : ℤ) :
    (v * of k ^ r) * mk [(k, b)] * (v * of k ^ r)⁻¹ = v * mk [(k, b)] * v⁻¹ := by
  have hc : of k ^ r * mk [(k, b)] = mk [(k, b)] * of k ^ r := by
    rw [mk_singleton_eq_zpow]; exact (Commute.zpow_zpow_self (of k) r _).eq
  calc (v * of k ^ r) * mk [(k, b)] * (v * of k ^ r)⁻¹
      = v * (of k ^ r * mk [(k, b)] * (of k ^ r)⁻¹) * v⁻¹ := by group
    _ = v * mk [(k, b)] * v⁻¹ := by rw [hc]; group

private lemma cyclicNorm_ge_two_of_expSum_ne_zero {g : ℕ} {x : FreeGroup (Fin g)}
    {k₁ k₂ : Fin g} (hne : k₁ ≠ k₂)
    (h1 : (expSum x).toAdd k₁ ≠ 0) (h2 : (expSum x).toAdd k₂ ≠ 0) :
    2 ≤ x.cyclicNorm := by
  obtain ⟨w, u, _, hlen, hux⟩ := exists_isCyclicallyReduced_conj x
  have hexp : ∀ k : Fin g, (expSum (mk w)).toAdd k = (expSum x).toAdd k := fun k ↦ by
    rw [← hux, expSum_conj]
  have hmem : ∀ (L : List (Fin g × Bool)) (k : Fin g),
      (expSum (mk L)).toAdd k ≠ 0 → ∃ b, (k, b) ∈ L := by
    intro L k hk
    induction L with
    | nil => simp [← one_eq_mk] at hk
    | cons s rest ih =>
      rw [show mk (s :: rest) = mk [s] * mk rest by rw [mul_mk, List.singleton_append],
        _root_.map_mul, toAdd_mul, Pi.add_apply] at hk
      by_cases hs : s.1 = k
      · exact ⟨s.2, hs ▸ List.mem_cons_self⟩
      · have hs0 : (expSum (mk [s])).toAdd k = 0 := by
          rw [mk_singleton_eq]; cases s.2 <;> simp [Pi.single_eq_of_ne (Ne.symm hs)]
        obtain ⟨b, hb⟩ := ih (by rwa [hs0, zero_add] at hk)
        exact ⟨b, List.mem_cons_of_mem s hb⟩
  obtain ⟨b₁, hb₁⟩ := hmem w k₁ ((hexp k₁).symm ▸ h1)
  obtain ⟨b₂, hb₂⟩ := hmem w k₂ ((hexp k₂).symm ▸ h2)
  rw [← hlen]
  rcases w with _ | ⟨s, _ | ⟨t, tl⟩⟩
  · simp at hb₁
  · simp only [List.mem_singleton] at hb₁ hb₂
    exact (hne (congrArg Prod.fst (hb₁.trans hb₂.symm))).elim
  · simp

private lemma head_toWord_ne_of_min_left {g : ℕ} {k : Fin g} (v : FreeGroup (Fin g))
    (hmin : ∀ r : ℤ, v.norm ≤ (of k ^ r * v).norm)
    {s : Fin g × Bool} (hs : v.toWord.head? = some s) : s.1 ≠ k := by
  rcases s with ⟨si, sb⟩
  intro hsk; cases hsk
  cases hw : v.toWord with
  | nil => simp [hw] at hs
  | cons t rest =>
    rw [hw, List.head?_cons, Option.some.injEq] at hs; subst t
    let r : ℤ := if sb then -1 else 1
    have hmul : of si ^ r * v = mk rest := by
      have hv : v = mk [(si, sb)] * mk rest := by
        conv_lhs => rw [← mk_toWord (x := v), hw, ← List.singleton_append, ← mul_mk]
      have hr : of si ^ r = (mk [(si, sb)])⁻¹ := by cases sb <;> simp [r, mk_singleton_eq]
      rw [hv, hr]; group
    have hle := hmin r; rw [hmul] at hle
    have hrest : (mk rest).norm ≤ rest.length := norm_mk_le
    have hlen : v.norm = rest.length + 1 := by simp [norm, hw]
    omega

private lemma isCyclicallyReduced_bridge_word {g : ℕ} {k₁ k₂ : Fin g} {b₁ b₂ : Bool}
    {m : FreeGroup (Fin g)} (hm_ne_nil : m.toWord ≠ [])
    (hhead : ∀ s : Fin g × Bool, m.toWord.head? = some s → s.1 ≠ k₁)
    (hinv_head : ∀ s : Fin g × Bool, (invRev m.toWord).head? = some s → s.1 ≠ k₂) :
    IsCyclicallyReduced (invRev m.toWord ++ [(k₁, b₁)] ++ m.toWord ++ [(k₂, b₂)]) := by
  have hinv_ne : invRev m.toWord ≠ [] := fun hnil ↦
    hm_ne_nil (by simpa using congrArg invRev hnil)
  have hinv_last : ∀ a ∈ (invRev m.toWord).getLast?, a.1 ≠ k₁ := by
    intro a ha
    cases hw : m.toWord with
    | nil => exact (hm_ne_nil hw).elim
    | cons s rest =>
      simp only [hw, invRev, List.map_cons, List.reverse_cons,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ []), List.getLast?_singleton,
        Option.mem_def, Option.some.injEq] at ha
      exact ha ▸ hhead s (by simp [hw])
  have hlast : ∀ a, m.toWord.getLast? = some a → a.1 ≠ k₂ := fun a ha ↦
    hinv_head (SignedGen.bar a) (by simp [invRev, List.head?_reverse, ha, SignedGen.bar])
  have hred2 : IsReduced (invRev m.toWord ++ [(k₁, b₁)] ++ m.toWord) := by
    suffices IsReduced (invRev m.toWord ++ [(k₁, b₁)] ++ invRev (invRev m.toWord)) by
      simpa [invRev_invRev] using this
    refine isReduced_toWord.invRev.append_append_invRev
      IsReduced.singleton (List.cons_ne_nil _ []) (fun a ha h ↦ ?_) (fun a ha h ↦ ?_)
    · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h
      exact hinv_last a ha (congrArg Prod.fst h).symm
    · simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at h
      exact hinv_last a ha (congrArg Prod.fst h).symm
  have hred3 : IsReduced (invRev m.toWord ++ [(k₁, b₁)] ++ m.toWord ++ [(k₂, b₂)]) :=
    isReduced_append_of_boundary hred2 IsReduced.singleton fun a b ha hb heq ↦ by
      rw [List.getLast?_append_of_ne_nil _ hm_ne_nil] at ha
      simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
      exact hlast a ha (congrArg Prod.fst heq)
  refine (isCyclicallyReduced_iff_head_getLast _).mpr ⟨hred3, fun a b ha hb heq ↦ ?_⟩
  rw [List.append_assoc, List.append_assoc, List.head?_append_of_ne_nil _ hinv_ne] at ha
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ []), List.getLast?_singleton,
    Option.some.injEq] at hb; subst hb
  exact hinv_head a ha (congrArg Prod.fst heq)

private lemma double_coset_zpowers_of_cyclicNorm_two {g : ℕ} {k₁ k₂ : Fin g}
    {b₁ b₂ : Bool} (u : FreeGroup (Fin g))
    (hcyc : (mk [(k₁, b₁)] * u * mk [(k₂, b₂)] * u⁻¹).cyclicNorm = 2) :
    ∃ p q : ℤ, u = of k₁ ^ p * of k₂ ^ q := by
  let S : Set ℕ := {n | ∃ p q : ℤ, ((of k₁) ^ (-p) * u * (of k₂) ^ (-q)).norm = n}
  obtain ⟨p, q, hpq⟩ := csInf_mem (⟨u.norm, 0, 0, by simp⟩ : S.Nonempty)
  set m := (of k₁) ^ (-p) * u * (of k₂) ^ (-q)
  have hu : u = of k₁ ^ p * m * of k₂ ^ q := by dsimp only [m]; group
  by_cases hm1 : m = 1
  · exact ⟨p, q, by rw [hu, hm1, mul_one]⟩
  · exfalso
    have hhead : ∀ s, m.toWord.head? = some s → s.1 ≠ k₁ := fun s hs ↦
      head_toWord_ne_of_min_left m (fun r ↦ by
        have h : of k₁ ^ r * m = of k₁ ^ (-(p - r)) * u * of k₂ ^ (-q) := by
          dsimp only [m]; rw [show -(p - r) = r + (-p) by omega, zpow_add]; group
        rw [h, hpq]; exact csInf_le (OrderBot.bddBelow S) ⟨p - r, q, rfl⟩) hs
    have hinv_head : ∀ s, (invRev m.toWord).head? = some s → s.1 ≠ k₂ := fun s hs ↦
      head_toWord_ne_of_min_left m⁻¹ (fun r ↦ by
        have h : (of k₂ ^ r * m⁻¹).norm = (of k₁ ^ (-p) * u * of k₂ ^ (-(q + r))).norm := by
          rw [← norm_inv_eq]; congr 1; dsimp only [m]
          rw [show -(q + r) = (-q) + (-r) by omega, zpow_add, zpow_neg]; group
        rw [norm_inv_eq, h, hpq]
        exact csInf_le (OrderBot.bddBelow S) ⟨p, q + r, rfl⟩) (by rwa [toWord_inv])
    have hm_ne_nil : m.toWord ≠ [] := toWord_eq_nil_iff.not.mpr hm1
    let W := invRev m.toWord ++ [(k₁, b₁)] ++ m.toWord ++ [(k₂, b₂)]
    have hW_cyc : IsCyclicallyReduced W := isCyclicallyReduced_bridge_word hm_ne_nil hhead hinv_head
    have hconj_W : (of k₁ ^ p * m)⁻¹ * (mk [(k₁, b₁)] * u * mk [(k₂, b₂)] * u⁻¹) *
        (of k₁ ^ p * m) = mk W := by
      have h1' := conj_mul_zpow_mk 1 k₁ b₁ (-p)
      have h2' := conj_mul_zpow_mk 1 k₂ b₂ q
      simp only [one_mul, inv_one, mul_one, zpow_neg] at h1' h2'
      have hmkW : mk W = m⁻¹ * mk [(k₁, b₁)] * m * mk [(k₂, b₂)] := by
        dsimp only [W]; rw [← mul_mk, ← mul_mk, ← mul_mk, ← inv_mk, mk_toWord]
      rw [hmkW, hu]; conv_rhs => rw [← h1', ← h2']
      group
    have hconj_eq := cyclicNorm_conj (of k₁ ^ p * m)⁻¹ (mk [(k₁, b₁)] * u * mk [(k₂, b₂)] * u⁻¹)
    rw [inv_inv, hconj_W, cyclicNorm_mk_of_isCyclicallyReduced hW_cyc, hcyc] at hconj_eq
    have hlenW : W.length = 2 * m.toWord.length + 2 := by
      dsimp only [W]; simp only [List.length_append, List.length_singleton, invRev_length]; omega
    have hm_pos : 1 ≤ m.toWord.length := List.length_pos_iff.mpr hm_ne_nil
    omega

private lemma exists_common_conjugator_of_double_cosets {g : ℕ} (hg : 2 ≤ g)
    (Φ : MulAut (FreeGroup (Fin g))) (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool)
    (h : Fin g → FreeGroup (Fin g))
    (hh_eq : ∀ i : Fin g, Φ (of i) = h i * mk [(σ i, ε i)] * (h i)⁻¹)
    (hpair_dc : ∀ i j : Fin g, i < j →
      ∃ p q : ℤ, (h i)⁻¹ * h j = of (σ i) ^ p * of (σ j) ^ q) :
    ∃ u : FreeGroup (Fin g), Φ = (signedPermAut σ ε).trans (MulAut.conj u) := by
  let i₀ : Fin g := ⟨0, by omega⟩
  let i₁ : Fin g := ⟨1, by omega⟩
  obtain ⟨p₀₁, q₀₁, hpq₀₁⟩ := hpair_dc i₀ i₁ (by simp [i₀, i₁])
  let u := h i₀ * of (σ i₀) ^ p₀₁
  have hu_i₁ : u = h i₁ * of (σ i₁) ^ (-q₀₁) := by
    dsimp only [u]; rw [← show h i₀ * ((h i₀)⁻¹ * h i₁) = h i₁ by group, hpq₀₁]; group
  refine ⟨u, mulAut_ext_of fun k ↦ ?_⟩
  change Φ (of k) = u * mk [(σ k, ε k)] * u⁻¹
  by_cases hk0 : k = i₀
  · subst hk0; rw [hh_eq i₀]; exact (conj_mul_zpow_mk (h i₀) (σ i₀) (ε i₀) p₀₁).symm
  · by_cases hk1 : k = i₁
    · subst hk1; rw [hh_eq i₁, hu_i₁]; exact (conj_mul_zpow_mk (h i₁) (σ i₁) (ε i₁) (-q₀₁)).symm
    · have hk_gt1 : 1 < k.val := by
        have h0 : k.val ≠ 0 := fun h0 ↦ hk0 (Fin.ext h0)
        have h1 : k.val ≠ 1 := fun h1 ↦ hk1 (Fin.ext h1)
        omega
      obtain ⟨p₀k, q₀k, hpq₀k⟩ := hpair_dc i₀ k (by change 0 < k.val; omega)
      obtain ⟨p₁k, q₁k, hpq₁k⟩ := hpair_dc i₁ k hk_gt1
      have hhk_0 : h k = u * of (σ i₀) ^ (p₀k - p₀₁) * of (σ k) ^ q₀k := by
        dsimp only [u]
        rw [← show h i₀ * ((h i₀)⁻¹ * h k) = h k by group, hpq₀k, zpow_sub]; group
      have hhk_1 : h k = u * of (σ i₁) ^ (p₁k + q₀₁) * of (σ k) ^ q₁k := by
        rw [hu_i₁, ← show h i₁ * ((h i₁)⁻¹ * h k) = h k by group, hpq₁k, zpow_add]; group
      have heq01 : of (σ i₀) ^ (p₀k - p₀₁) * of (σ k) ^ q₀k =
          of (σ i₁) ^ (p₁k + q₀₁) * of (σ k) ^ q₁k :=
        (show of (σ i₀) ^ (p₀k - p₀₁) * of (σ k) ^ q₀k = u⁻¹ * h k by rw [hhk_0]; group).trans
          (by rw [hhk_1]; group)
      have hne01 : σ i₀ ≠ σ i₁ := fun heq ↦
        absurd (congrArg Fin.val (σ.injective heq)) (by simp [i₀, i₁])
      have hne0k : σ i₀ ≠ σ k := fun heq ↦ hk0 (σ.injective heq).symm
      have hexp0 := congrArg (fun y ↦ (expSum y).toAdd (σ i₀)) heq01
      simp only [_root_.map_mul, _root_.map_zpow, toAdd_mul, toAdd_zpow, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, expSum_of, toAdd_ofAdd, Pi.single_eq_same,
        Pi.single_eq_of_ne hne0k, Pi.single_eq_of_ne hne01, mul_one, mul_zero, add_zero] at hexp0
      rw [hh_eq k, show h k = u * of (σ k) ^ q₀k by rw [hhk_0, hexp0, zpow_zero, mul_one]]
      exact conj_mul_zpow_mk u (σ k) (ε k) q₀k

/-- **Uniqueness of the minimal locus of `FreeGroup.roseNorm`**: for $g \ge 2$ and
$\Phi \in \mathrm{Aut}(F_g)$, `roseNorm Φ ≤ roseNorm 1` holds if and only if $\Phi$ is obtained by
post-composing a signed-permutation automorphism `signedPermAut σ ε` with an inner automorphism
`MulAut.conj u` of $F_g$. -/
theorem roseNorm_le_refl_iff {g : ℕ} (hg : 2 ≤ g) (Φ : MulAut (FreeGroup (Fin g))) :
    roseNorm Φ ≤ roseNorm (MulEquiv.refl (FreeGroup (Fin g))) ↔
      ∃ (σ : Equiv.Perm (Fin g)) (ε : Fin g → Bool) (u : FreeGroup (Fin g)),
        Φ = (signedPermAut σ ε).trans (MulAut.conj u) := by
  refine ⟨fun hle ↦ ?_, ?_⟩
  · rw [roseNorm_refl] at hle
    have hge1 : ∀ i : Fin g, 1 ≤ (Φ (of i)).cyclicNorm := fun i ↦
      cyclicNorm_pos_of_ne_one fun h1 ↦
        one_ne_of i (Φ.injective ((_root_.map_one Φ).trans h1.symm))
    have hsum1_ge : g ≤ ∑ i : Fin g, (Φ (of i)).cyclicNorm := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hge1 i
    have hsum1_eq : ∑ i : Fin g, (Φ (of i)).cyclicNorm = g := by
      by_contra hne
      have hmul : roseWeight g * (g + 1) ≤ roseWeight g * ∑ i : Fin g, (Φ (of i)).cyclicNorm :=
        Nat.mul_le_mul_left _ (by omega)
      have hpairs_le := two_mul_card_rosePairs_le g
      dsimp only [roseNorm, roseWeight] at hle hmul
      have h1 : (g * g + 1) * (g + 1) = (g * g + 1) * g + g * g + 1 := by ring
      omega
    have hall1 : ∀ i : Fin g, (Φ (of i)).cyclicNorm = 1 := fun i ↦
      ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ hge1 j).mp (by simpa using hsum1_eq.symm) i
        (Finset.mem_univ i)).symm
    have hex_single : ∀ i : Fin g, ∃ (k : Fin g) (b : Bool) (h : FreeGroup (Fin g)),
        Φ (of i) = h * mk [(k, b)] * h⁻¹ := fun i ↦ by
      obtain ⟨w, g₀, _, hlen, hg₀⟩ := exists_isCyclicallyReduced_conj (Φ (of i))
      obtain ⟨⟨k, b⟩, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans (hall1 i))
      exact ⟨k, b, g₀⁻¹, by rw [← hg₀]; group⟩
    choose σf ε h hh_eq using hex_single
    have hσ_surj : Function.Surjective σf := by
      intro k; by_contra hnot
      have hexp0 : ∀ i : Fin g, (expSum (Φ (of i))).toAdd k = 0 := fun i ↦ by
        have hne_k : σf i ≠ k := fun heq ↦ hnot ⟨i, heq⟩
        rw [hh_eq i, expSum_conj, mk_singleton_eq]
        cases ε i <;> simp [Pi.single_eq_of_ne hne_k.symm]
      have hall0 := expSum_map_end Φ.toMonoidHom k (Φ.symm (of k))
      have hLHS : (expSum (Φ.toMonoidHom (Φ.symm (of k)))).toAdd k = 1 := by
        change (expSum (Φ (Φ.symm (of k)))).toAdd k = 1
        rw [MulEquiv.apply_symm_apply]; simp
      have hRHS : (∑ j : Fin g, (expSum (Φ.toMonoidHom (of j))).toAdd k *
          (expSum (Φ.symm (of k))).toAdd j) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          change (expSum (Φ (of j))).toAdd k * _ = 0; rw [hexp0 j, zero_mul]
      omega
    let σ : Equiv.Perm (Fin g) :=
      Equiv.ofBijective σf ⟨Finite.injective_iff_surjective.mpr hσ_surj, hσ_surj⟩
    have hσ_apply : ∀ i : Fin g, σ i = σf i := fun _ ↦ rfl
    have hpairs_ge2 : ∀ p ∈ rosePairs g, 2 ≤ (Φ (of p.1 * of p.2)).cyclicNorm := by
      intro p hp
      have hne : σ p.1 ≠ σ p.2 := fun heq ↦
        Nat.ne_of_lt (mem_rosePairs.mp hp) (congrArg Fin.val (σ.injective heq))
      refine cyclicNorm_ge_two_of_expSum_ne_zero hne ?_ ?_ <;>
        (rw [_root_.map_mul, _root_.map_mul, toAdd_mul, Pi.add_apply, hh_eq p.1, hh_eq p.2,
           expSum_conj, expSum_conj, ← hσ_apply, ← hσ_apply, mk_singleton_eq, mk_singleton_eq]
         cases ε p.1 <;> cases ε p.2 <;>
           simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm])
    have hpairs_eq2 : ∀ p ∈ rosePairs g, (Φ (of p.1 * of p.2)).cyclicNorm = 2 := by
      have hsum_le : ∑ p ∈ rosePairs g, (Φ (of p.1 * of p.2)).cyclicNorm ≤
          2 * (rosePairs g).card := by dsimp only [roseNorm] at hle; rw [hsum1_eq] at hle; omega
      have hsum_ge := Finset.sum_le_sum hpairs_ge2
      rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum_ge
      have hsum_eq : ∑ _p ∈ rosePairs g, 2 =
          ∑ p ∈ rosePairs g, (Φ (of p.1 * of p.2)).cyclicNorm := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]; omega
      exact fun p hp ↦ ((Finset.sum_eq_sum_iff_of_le hpairs_ge2).mp hsum_eq p hp).symm
    have hpair_dc : ∀ (i j : Fin g), i < j →
        ∃ p q : ℤ, (h i)⁻¹ * h j = of (σ i) ^ p * of (σ j) ^ q := by
      intro i j hij
      have hcyc2 := hpairs_eq2 (i, j) (mem_rosePairs.mpr hij)
      have hconj_ij : (h i)⁻¹ * Φ (of i * of j) * h i =
          mk [(σ i, ε i)] * ((h i)⁻¹ * h j) * mk [(σ j, ε j)] * ((h i)⁻¹ * h j)⁻¹ := by
        rw [_root_.map_mul, hh_eq i, hh_eq j, ← hσ_apply, ← hσ_apply]; group
      have hc := cyclicNorm_conj (h i)⁻¹ (Φ (of i * of j))
      rw [inv_inv, hconj_ij] at hc
      exact double_coset_zpowers_of_cyclicNorm_two ((h i)⁻¹ * h j) (hc.trans hcyc2)
    obtain ⟨u, hu⟩ := exists_common_conjugator_of_double_cosets hg Φ σ ε h
      (fun i ↦ by rw [hσ_apply i]; exact hh_eq i) hpair_dc
    exact ⟨σ, ε, u, hu⟩
  · rintro ⟨σ, ε, u, rfl⟩
    rw [roseNorm_trans_conj, roseNorm_signedPermAut, roseNorm_refl]

/-- Positive nontrivial witness on `FreeGroup (Fin 2)`: `TauCeti.FreeGroup.generatorInversion` is
distinct from the identity automorphism yet achieves the minimal `FreeGroup.roseNorm`. -/
theorem roseNorm_generatorInversion_fin_two_eq_refl :
    (TauCeti.FreeGroup.generatorInversion : MulAut (FreeGroup (Fin 2))) ≠
        MulEquiv.refl (FreeGroup (Fin 2)) ∧
      roseNorm (TauCeti.FreeGroup.generatorInversion : MulAut (FreeGroup (Fin 2))) =
        roseNorm (MulEquiv.refl (FreeGroup (Fin 2))) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := DFunLike.congr_fun h (of (0 : Fin 2))
    rw [TauCeti.FreeGroup.generatorInversion_of] at h0
    have hexp := congrArg (fun y ↦ (expSum y).toAdd (0 : Fin 2)) h0
    simp at hexp
  · rw [← signedPermAut_refl_false_eq_generatorInversion 2, roseNorm_signedPermAut, roseNorm_refl]

/-- Negative nontrivial witness on `FreeGroup (Fin 2)`: the elementary Nielsen transvection
`TauCeti.FreeGroup.nielsenMul (0 : Fin 2) 1 (by decide) 1` strictly exceeds the minimal
`FreeGroup.roseNorm`. -/
theorem roseNorm_refl_lt_nielsenMul_fin_two :
    roseNorm (MulEquiv.refl (FreeGroup (Fin 2))) <
      roseNorm (TauCeti.FreeGroup.nielsenMul (0 : Fin 2) 1 (by decide) 1) := by
  have hcard : (rosePairs 2).card = 1 := by decide
  let Φ : MulAut (FreeGroup (Fin 2)) := TauCeti.FreeGroup.nielsenMul (0 : Fin 2) 1 (by decide) 1
  have h0 : (Φ (of 0)).cyclicNorm = 2 := by
    have hΦ0 : Φ (of 0) = mk [(0, true), (1, true)] := by
      dsimp only [Φ]; rw [TauCeti.FreeGroup.nielsenMul_of_left, zpow_one]; exact mul_mk.symm
    rw [hΦ0]; exact cyclicNorm_mul_of_ne (by decide) true true
  have h1 : (Φ (of 1)).cyclicNorm = 1 := by
    dsimp only [Φ]
    rw [TauCeti.FreeGroup.nielsenMul_of_ne 0 1 1 (by decide) 1 (by decide), cyclicNorm_of]
  rw [roseNorm_refl, hcard, roseNorm_def, Fin.sum_univ_two, h0, h1, roseWeight_def]
  omega

end WeightedRoseNorm

end FreeGroup
