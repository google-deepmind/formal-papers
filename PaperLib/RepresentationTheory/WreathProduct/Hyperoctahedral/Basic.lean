module

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import PaperLib.RepresentationTheory.Symmetric.OuterInduction
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Hyperoctahedral Groups, Parabolic Block Subgroups, and Sign Characters

Group-theoretic and one-dimensional representation-theoretic foundations of the hyperoctahedral
group $\mathcal{B}_n = \mathfrak{S}_2 \wr \mathfrak{S}_n$, modeled on its canonical permutation
wreath-product carrier
`PaperLib.Hyperoctahedral n := TauCeti.WreathProduct (Equiv.Perm Bool) (Fin n)`.

## Main declarations

- `PaperLib.Hyperoctahedral`, `PaperLib.Hyperoctahedral.natCard_eq`,
  `PaperLib.Hyperoctahedral.card_eq`, `PaperLib.Hyperoctahedral.equivSignedPerm`,
  `PaperLib.Hyperoctahedral.castEquiv`: hyperoctahedral group $\mathcal{B}_n$ of order $2^n n!$,
  isomorphism with `SignedPerm n`, and relabeling along `m = n`.
- `PaperLib.Hyperoctahedral.projPerm`, `PaperLib.Hyperoctahedral.inclPerm`,
  `PaperLib.Hyperoctahedral.permSubgroup`, `PaperLib.Hyperoctahedral.inclBase`,
  `PaperLib.Hyperoctahedral.baseSubgroup`, `PaperLib.Hyperoctahedral.signFlip`: projections,
  inclusions, normal base subgroup, symmetric subgroup, and coordinate sign flips.
- `PaperLib.Hyperoctahedral.imprimitiveHom`, `PaperLib.Hyperoctahedral.imprimitiveHom_injective`,
  `PaperLib.Hyperoctahedral.mem_range_imprimitiveHom_iff`: faithful imprimitive action on
  `Fin n × Bool` and fiber-preserving image characterization.
- `PaperLib.Hyperoctahedral.blockHom`, `PaperLib.Hyperoctahedral.blockSubgroup`,
  `PaperLib.Hyperoctahedral.index_blockSubgroup`,
  `PaperLib.Hyperoctahedral.blockSubgroup_mul_permSubgroup`,
  `PaperLib.Hyperoctahedral.blockSubgroup_inf_permSubgroup`,
  `PaperLib.Hyperoctahedral.symBlockHom`, `PaperLib.Hyperoctahedral.symBlockSubgroup`: parabolic
  subgroups $\mathcal{B}_a \times \mathcal{B}_b \le \mathcal{B}_{a+b}$ of index
  $\binom{a+b}{a}$, mixed subgroups $\mathfrak{S}_a \times \mathcal{B}_b$, and single double-coset
  factorization.
- `PaperLib.Hyperoctahedral.signChar`, `PaperLib.Hyperoctahedral.signRep`,
  `PaperLib.Hyperoctahedral.baseSplitCharOn`, `PaperLib.Hyperoctahedral.baseSplitChar`,
  `PaperLib.Hyperoctahedral.sum_baseSplitCharOn_mul_star`: sign-flip character $\varepsilon_n$,
  its 1-dimensional complex representation, and split-character orthogonality.

## References

- Ladnor Geissinger and D. Kinch, *Representations of the hyperoctahedral groups*,
  Journal of Algebra **53** (1978), 1--20, DOI `10.1016/0021-8693(78)90200-4`.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, DOI `10.1093/oso/9780198534891.001.0001`, ISBN `9780198534891`.
- Victor Reiner, *Descents and one-dimensional characters for classical Weyl groups*,
  Discrete Mathematics **140** (1995), 129--140, DOI `10.1016/0012-365x(93)e0179-8`.
* Evgeny Kozik, *Combinatorial summation of Feynman diagrams: Equation of state of the 2D SU(N)
  Hubbard model*, arXiv:2309.13774 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory
open scoped Pointwise

namespace PaperLib

/-- The **hyperoctahedral group** $\mathcal{B}_n = \mathfrak{S}_2 \wr \mathfrak{S}_n$ of signed
permutations of `Fin n`, realized as `TauCeti.WreathProduct (Equiv.Perm Bool) (Fin n)`. -/
abbrev Hyperoctahedral (n : ℕ) : Type := TauCeti.WreathProduct (Equiv.Perm Bool) (Fin n)

namespace Hyperoctahedral

/-! ### Carrier, cardinality, signed-permutation bridge, and index relabeling -/

/-- Computable finite-type structure on `Hyperoctahedral n` via `SemidirectProduct.equivProd`. -/
instance instFintype (n : ℕ) : Fintype (Hyperoctahedral n) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

private lemma perm_bool_eq_one_or_swap (e : Equiv.Perm Bool) :
    e = 1 ∨ e = Equiv.swap false true := by revert e; decide

private lemma perm_bool_apply_apply_false (e₁ e₂ : Equiv.Perm Bool) :
    e₁ (e₂ false) = xor (e₁ false) (e₂ false) := by revert e₁ e₂; decide

private lemma perm_bool_ite_apply_false (e : Equiv.Perm Bool) :
    (if e false then Equiv.swap false true else (1 : Equiv.Perm Bool)) = e := by revert e; decide

private lemma natCard_perm_bool : Nat.card (Equiv.Perm Bool) = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- The natural cardinality of `Hyperoctahedral n` is $2^n n!$. -/
theorem natCard_eq (n : ℕ) : Nat.card (Hyperoctahedral n) = 2 ^ n * n.factorial := by
  rw [TauCeti.WreathProduct.card, natCard_perm_bool, Nat.card_fin]

/-- The `Fintype` cardinality of `Hyperoctahedral n` is $2^n n!$. -/
theorem card_eq (n : ℕ) : Fintype.card (Hyperoctahedral n) = 2 ^ n * n.factorial := by
  rw [← Nat.card_eq_fintype_card, natCard_eq]

/-- Explicit multiplicative isomorphism `Hyperoctahedral n ≃* SignedPerm n` sending `(f, q)` to
`⟨q, fun k ↦ f (q k) false⟩`. -/
def equivSignedPerm (n : ℕ) : Hyperoctahedral n ≃* SignedPerm n where
  toFun g := ⟨g.right, fun k ↦ g.left (g.right k) false⟩
  invFun a := ⟨fun i ↦ if a.sign (a.perm⁻¹ i) then Equiv.swap false true else 1, a.perm⟩
  left_inv g := SemidirectProduct.ext (funext fun i ↦ by
    have hi : g.right (g.right⁻¹ i) = i := g.right.apply_symm_apply i
    simpa only [hi] using perm_bool_ite_apply_false (g.left i)) rfl
  right_inv a := SignedPerm.ext rfl (funext fun k ↦ by
    have hk : a.perm⁻¹ (a.perm k) = k := a.perm.symm_apply_apply k
    simp only [hk]; cases a.sign k <;> rfl)
  map_mul' g h := SignedPerm.ext rfl (funext fun k ↦ by
    simp only [SemidirectProduct.mul_right, Equiv.Perm.mul_apply,
      TauCeti.PermutationWreathProduct.mul_left, SignedPerm.mul_sign]
    have hk : g.right⁻¹ • g.right (h.right k) = h.right k := g.right.symm_apply_apply (h.right k)
    rw [hk, perm_bool_apply_apply_false])

theorem equivSignedPerm_def (n : ℕ) (g : Hyperoctahedral n) :
    equivSignedPerm n g = ⟨g.right, fun k ↦ g.left (g.right k) false⟩ := (rfl)

@[simp, grind =] theorem equivSignedPerm_perm {n : ℕ} (g : Hyperoctahedral n) :
    (equivSignedPerm n g).perm = g.right := (rfl)

@[simp, grind =] theorem equivSignedPerm_sign {n : ℕ} (g : Hyperoctahedral n) (k : Fin n) :
    (equivSignedPerm n g).sign k = g.left (g.right k) false := (rfl)

@[simp, grind =] theorem equivSignedPerm_symm_right {n : ℕ} (a : SignedPerm n) :
    ((equivSignedPerm n).symm a).right = a.perm := (rfl)

@[simp, grind =] theorem equivSignedPerm_symm_left {n : ℕ} (a : SignedPerm n) (i : Fin n) :
    ((equivSignedPerm n).symm a).left i =
      if a.sign (a.perm⁻¹ i) then Equiv.swap false true else 1 := (rfl)

/-- Canonical multiplicative isomorphism `Hyperoctahedral m ≃* Hyperoctahedral n` along `h : m = n`,
induced by `TauCeti.WreathProduct.congr (finCongr h)`. -/
def castEquiv {m n : ℕ} (h : m = n) : Hyperoctahedral m ≃* Hyperoctahedral n :=
  TauCeti.WreathProduct.congr (finCongr h)

theorem castEquiv_def {m n : ℕ} (h : m = n) :
    castEquiv h = TauCeti.WreathProduct.congr (finCongr h) := (rfl)

@[simp, grind =] theorem castEquiv_left {m n : ℕ} (h : m = n) (g : Hyperoctahedral m) (i : Fin n) :
    (castEquiv h g).left i = g.left (Fin.cast h.symm i) := by simp [castEquiv_def]

@[simp, grind =] theorem castEquiv_right {m n : ℕ} (h : m = n) (g : Hyperoctahedral m) :
    (castEquiv h g).right = (finCongr h).permCongr g.right := by simp [castEquiv_def]

@[simp, grind =] theorem castEquiv_rfl {n : ℕ} :
    castEquiv (rfl : n = n) = MulEquiv.refl (Hyperoctahedral n) := by simp [castEquiv_def]

@[simp, grind =] theorem castEquiv_trans {k m n : ℕ} (h₁ : k = m) (h₂ : m = n) :
    (castEquiv h₁).trans (castEquiv h₂) = castEquiv (h₁.trans h₂) := by
  ext g : 1; refine SemidirectProduct.ext (funext fun i ↦ by simp) (by ext i; simp)

@[simp, grind =] theorem castEquiv_symm {m n : ℕ} (h : m = n) :
    (castEquiv h).symm = castEquiv h.symm := by subst h; ext g : 1; simp

/-! ### Canonical projections, inclusions, base and permutation subgroups, and sign flips -/

/-- Canonical surjective projection `Hyperoctahedral n →* Equiv.Perm (Fin n)` forgetting signs. -/
def projPerm (n : ℕ) : Hyperoctahedral n →* Equiv.Perm (Fin n) := SemidirectProduct.rightHom

theorem projPerm_def (n : ℕ) :
    projPerm n = (SemidirectProduct.rightHom : Hyperoctahedral n →* Equiv.Perm (Fin n)) := (rfl)

@[simp, grind =] theorem projPerm_apply {n : ℕ} (g : Hyperoctahedral n) :
    projPerm n g = g.right := (rfl)

/-- `Hyperoctahedral.projPerm n` is surjective. -/
theorem projPerm_surjective (n : ℕ) : Function.Surjective (projPerm n) :=
  SemidirectProduct.rightHom_surjective

/-- Canonical section embedding `Equiv.Perm (Fin n) →* Hyperoctahedral n` as unsigned
permutations. -/
def inclPerm (n : ℕ) : Equiv.Perm (Fin n) →* Hyperoctahedral n := SemidirectProduct.inr

theorem inclPerm_def (n : ℕ) :
    inclPerm n = (SemidirectProduct.inr : Equiv.Perm (Fin n) →* Hyperoctahedral n) := (rfl)

@[simp, grind =] theorem left_inclPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (inclPerm n σ).left = 1 := (rfl)

@[simp, grind =] theorem right_inclPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (inclPerm n σ).right = σ := (rfl)

/-- `Hyperoctahedral.inclPerm n` is injective. -/
theorem inclPerm_injective (n : ℕ) : Function.Injective (inclPerm n) :=
  SemidirectProduct.inr_injective

@[simp] theorem inclPerm_inj {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    inclPerm n σ = inclPerm n τ ↔ σ = τ := (inclPerm_injective n).eq_iff

/-- `projPerm n` composed with `inclPerm n` is the identity on `Equiv.Perm (Fin n)`. -/
@[simp, grind =] theorem projPerm_comp_inclPerm (n : ℕ) :
    (projPerm n).comp (inclPerm n) = MonoidHom.id (Equiv.Perm (Fin n)) :=
  SemidirectProduct.rightHom_comp_inr

/-- The top symmetric subgroup $\mathfrak{S}_n \le \mathcal{B}_n$ of unsigned permutations. -/
def permSubgroup (n : ℕ) : Subgroup (Hyperoctahedral n) := (inclPerm n).range

theorem permSubgroup_def (n : ℕ) : permSubgroup n = (inclPerm n).range := (rfl)

@[simp, grind =] theorem mem_permSubgroup_iff {n : ℕ} {g : Hyperoctahedral n} :
    g ∈ permSubgroup n ↔ g.left = 1 :=
  ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun h ↦ ⟨g.right, SemidirectProduct.ext h.symm rfl⟩⟩

theorem inclPerm_mem_permSubgroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    inclPerm n σ ∈ permSubgroup n := ⟨σ, rfl⟩

/-- Explicit multiplicative isomorphism `Equiv.Perm (Fin n) ≃* permSubgroup n`. -/
def permSubgroupEquiv (n : ℕ) : Equiv.Perm (Fin n) ≃* permSubgroup n where
  toFun σ := ⟨inclPerm n σ, inclPerm_mem_permSubgroup σ⟩
  invFun x := x.val.right
  left_inv _ := rfl
  right_inv x := Subtype.ext (SemidirectProduct.ext (mem_permSubgroup_iff.mp x.property).symm rfl)
  map_mul' _ _ := rfl

theorem permSubgroupEquiv_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permSubgroupEquiv n σ = ⟨inclPerm n σ, inclPerm_mem_permSubgroup σ⟩ := (rfl)

@[simp, grind =] theorem coe_permSubgroupEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permSubgroupEquiv n σ : Hyperoctahedral n) = inclPerm n σ := (rfl)

@[simp, grind =] theorem permSubgroupEquiv_symm_apply {n : ℕ} (x : permSubgroup n) :
    (permSubgroupEquiv n).symm x = x.val.right := (rfl)

/-- The cardinality of `permSubgroup n` is $n!$. -/
theorem natCard_permSubgroup (n : ℕ) : Nat.card (permSubgroup n) = n.factorial := by
  rw [← Nat.card_congr (permSubgroupEquiv n).toEquiv, Nat.card_perm, Nat.card_fin]

/-- The index of `permSubgroup n` in `Hyperoctahedral n` is $2^n$. -/
theorem index_permSubgroup (n : ℕ) : (permSubgroup n).index = 2 ^ n := by
  have hcard := Subgroup.index_mul_card (permSubgroup n)
  rw [natCard_permSubgroup, natCard_eq] at hcard
  exact Nat.mul_right_cancel n.factorial_pos hcard

/-- Canonical base-group inclusion `(Fin n → Equiv.Perm Bool) →* Hyperoctahedral n`. -/
def inclBase (n : ℕ) : (Fin n → Equiv.Perm Bool) →* Hyperoctahedral n := SemidirectProduct.inl

theorem inclBase_def (n : ℕ) :
    inclBase n = (SemidirectProduct.inl : (Fin n → Equiv.Perm Bool) →* Hyperoctahedral n) := (rfl)

@[simp, grind =] theorem left_inclBase {n : ℕ} (f : Fin n → Equiv.Perm Bool) :
    (inclBase n f).left = f := (rfl)

@[simp, grind =] theorem right_inclBase {n : ℕ} (f : Fin n → Equiv.Perm Bool) :
    (inclBase n f).right = 1 := (rfl)

/-- `Hyperoctahedral.inclBase n` is injective. -/
theorem inclBase_injective (n : ℕ) : Function.Injective (inclBase n) :=
  SemidirectProduct.inl_injective

@[simp] theorem inclBase_inj {n : ℕ} {f g : Fin n → Equiv.Perm Bool} :
    inclBase n f = inclBase n g ↔ f = g := (inclBase_injective n).eq_iff

@[simp, grind =] theorem projPerm_comp_inclBase (n : ℕ) :
    (projPerm n).comp (inclBase n) = 1 := SemidirectProduct.rightHom_comp_inl

/-- The normal base subgroup $(\mathbb{Z}/2\mathbb{Z})^n \le \mathcal{B}_n$ of pure sign flips. -/
def baseSubgroup (n : ℕ) : Subgroup (Hyperoctahedral n) := (inclBase n).range

theorem baseSubgroup_def (n : ℕ) : baseSubgroup n = (inclBase n).range := (rfl)

@[simp, grind =] theorem mem_baseSubgroup_iff {n : ℕ} {g : Hyperoctahedral n} :
    g ∈ baseSubgroup n ↔ g.right = 1 :=
  ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun h ↦ ⟨g.left, SemidirectProduct.ext rfl h.symm⟩⟩

theorem inclBase_mem_baseSubgroup {n : ℕ} (f : Fin n → Equiv.Perm Bool) :
    inclBase n f ∈ baseSubgroup n := ⟨f, rfl⟩

/-- The kernel of `projPerm n` equals `baseSubgroup n`. -/
@[simp, grind =] theorem ker_projPerm (n : ℕ) : (projPerm n).ker = baseSubgroup n :=
  SemidirectProduct.range_inl_eq_ker_rightHom.symm

/-- `baseSubgroup n` is a normal subgroup of `Hyperoctahedral n`. -/
instance baseSubgroup_normal (n : ℕ) : (baseSubgroup n).Normal :=
  ker_projPerm n ▸ (projPerm n).normal_ker

/-- Explicit multiplicative isomorphism `(Fin n → Equiv.Perm Bool) ≃* baseSubgroup n`. -/
def baseSubgroupEquiv (n : ℕ) : (Fin n → Equiv.Perm Bool) ≃* baseSubgroup n where
  toFun f := ⟨inclBase n f, inclBase_mem_baseSubgroup f⟩
  invFun x := x.val.left
  left_inv _ := rfl
  right_inv x := Subtype.ext (SemidirectProduct.ext rfl (mem_baseSubgroup_iff.mp x.property).symm)
  map_mul' _ _ := rfl

theorem baseSubgroupEquiv_def (n : ℕ) (f : Fin n → Equiv.Perm Bool) :
    baseSubgroupEquiv n f = ⟨inclBase n f, inclBase_mem_baseSubgroup f⟩ := (rfl)

@[simp, grind =] theorem coe_baseSubgroupEquiv_apply {n : ℕ} (f : Fin n → Equiv.Perm Bool) :
    (baseSubgroupEquiv n f : Hyperoctahedral n) = inclBase n f := (rfl)

@[simp, grind =] theorem baseSubgroupEquiv_symm_apply {n : ℕ} (x : baseSubgroup n) :
    (baseSubgroupEquiv n).symm x = x.val.left := (rfl)

/-- The cardinality of `baseSubgroup n` is $2^n$. -/
theorem natCard_baseSubgroup (n : ℕ) : Nat.card (baseSubgroup n) = 2 ^ n := by
  rw [← Nat.card_congr (baseSubgroupEquiv n).toEquiv, Nat.card_fun, natCard_perm_bool,
    Nat.card_fin]

/-- Canonical semidirect factorization `g = inclBase n g.left * inclPerm n g.right`. -/
theorem inclBase_left_mul_inclPerm_right {n : ℕ} (g : Hyperoctahedral n) :
    inclBase n g.left * inclPerm n g.right = g := SemidirectProduct.inl_left_mul_inr_right g

/-- The single-coordinate sign flip at `i : Fin n` in `Hyperoctahedral n`. -/
def signFlip {n : ℕ} (i : Fin n) : Hyperoctahedral n :=
  inclBase n (Pi.mulSingle i (Equiv.swap false true))

theorem signFlip_def {n : ℕ} (i : Fin n) :
    signFlip i = inclBase n (Pi.mulSingle i (Equiv.swap false true)) := (rfl)

theorem signFlip_mem_baseSubgroup {n : ℕ} (i : Fin n) : signFlip i ∈ baseSubgroup n :=
  inclBase_mem_baseSubgroup _

@[simp, grind =] theorem right_signFlip {n : ℕ} (i : Fin n) : (signFlip i).right = 1 := (rfl)

theorem left_signFlip {n : ℕ} (i : Fin n) :
    (signFlip i).left = Pi.mulSingle i (Equiv.swap false true) := (rfl)

@[simp, grind =] theorem left_signFlip_self {n : ℕ} (i : Fin n) :
    (signFlip i).left i = Equiv.swap false true := by simp [left_signFlip]

theorem left_signFlip_of_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    (signFlip i).left j = 1 := by simp [left_signFlip, h]

/-- Each single-coordinate sign flip `signFlip i` squares to `1`. -/
@[simp, grind =] theorem signFlip_mul_self {n : ℕ} (i : Fin n) : signFlip i * signFlip i = 1 := by
  rw [signFlip_def, ← map_mul, ← Pi.mulSingle_mul, Equiv.swap_mul_self, Pi.mulSingle_one, map_one]

@[simp, grind =] theorem signFlip_inv {n : ℕ} (i : Fin n) : (signFlip i)⁻¹ = signFlip i :=
  inv_eq_iff_mul_eq_one.mpr (signFlip_mul_self i)

/-- Moving `inclPerm n σ` past `signFlip i` permutes the flipped coordinate to `σ i`. -/
theorem inclPerm_mul_signFlip {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    inclPerm n σ * signFlip i = signFlip (σ i) * inclPerm n σ := by
  refine SemidirectProduct.ext (funext fun j ↦ ?_) (by simp [inclPerm_def, signFlip_def])
  simp only [TauCeti.PermutationWreathProduct.mul_left, left_inclPerm, right_inclPerm,
    right_signFlip, inv_one, one_smul, Pi.one_apply, one_mul, mul_one, left_signFlip,
    Equiv.Perm.smul_def, Equiv.Perm.coe_inv]
  by_cases hj : j = σ i
  · subst hj; simp
  · rw [Pi.mulSingle_eq_of_ne (fun h ↦ hj (by simpa using congrArg σ h)), Pi.mulSingle_eq_of_ne hj]

/-- Conjugating `signFlip i` by `inclPerm n σ` yields `signFlip (σ i)`. -/
@[simp, grind =] theorem inclPerm_conj_signFlip {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    inclPerm n σ * signFlip i * (inclPerm n σ)⁻¹ = signFlip (σ i) := by
  rw [inclPerm_mul_signFlip, mul_inv_cancel_right]

/-! ### Imprimitive permutation action on `Fin n × Bool` -/

/-- Faithful imprimitive permutation representation
`Hyperoctahedral n →* Equiv.Perm (Fin n × Bool)`. -/
def imprimitiveHom (n : ℕ) : Hyperoctahedral n →* Equiv.Perm (Fin n × Bool) :=
  TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin n) Bool

theorem imprimitiveHom_def (n : ℕ) :
    imprimitiveHom n =
      TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm Bool) (Fin n) Bool := (rfl)

/-- Pointwise evaluation of `imprimitiveHom n g` on `(i, b) : Fin n × Bool`. -/
@[simp, grind =] theorem imprimitiveHom_apply {n : ℕ} (g : Hyperoctahedral n)
    (i : Fin n) (b : Bool) :
    imprimitiveHom n g (i, b) = (g.right i, g.left (g.right i) b) :=
  TauCeti.WreathProduct.imprimitiveToPerm_apply (Equiv.Perm Bool) (Fin n) Bool g (i, b)

/-- `Hyperoctahedral.imprimitiveHom n` is injective. -/
theorem imprimitiveHom_injective (n : ℕ) : Function.Injective (imprimitiveHom n) :=
  TauCeti.WreathProduct.imprimitiveToPerm_injective (Equiv.Perm Bool) (Fin n) Bool

/-- A permutation `σ : Equiv.Perm (Fin n × Bool)` lies in the range of `imprimitiveHom n` iff it
preserves the two-element fibers `{i} × Bool` (`∀ i b, (σ (i, b)).1 = (σ (i, !b)).1`). -/
theorem mem_range_imprimitiveHom_iff {n : ℕ} {σ : Equiv.Perm (Fin n × Bool)} :
    σ ∈ (imprimitiveHom n).range ↔ ∀ (i : Fin n) (b : Bool), (σ (i, b)).1 = (σ (i, !b)).1 := by
  rw [imprimitiveHom_def, TauCeti.WreathProduct.mem_range_imprimitiveToPerm_bool_iff]
  refine ⟨fun h i b ↦ (congrArg Prod.fst (h (i, b))).symm, fun h ⟨i, b⟩ ↦ ?_⟩
  have h1 : (σ (i, !b)).1 = (σ (i, b)).1 := (h i b).symm
  have hne : σ (i, !b) ≠ σ (i, b) :=
    σ.injective.ne (fun heq ↦ Bool.not_ne_self b (congrArg Prod.snd heq))
  have h2ne : (σ (i, !b)).2 ≠ (σ (i, b)).2 := fun h2 ↦ hne (Prod.ext h1 h2)
  have h2 : (σ (i, !b)).2 = !(σ (i, b)).2 := by
    revert h2ne; cases (σ (i, !b)).2 <;> cases (σ (i, b)).2 <;> decide
  exact Prod.ext h1 h2

/-! ### Parabolic block subgroups $\mathcal{B}_a \times \mathcal{B}_b$ and
$\mathfrak{S}_a \times \mathcal{B}_b$ -/

/-- Parabolic block embedding `Hyperoctahedral a × Hyperoctahedral b →* Hyperoctahedral (a + b)`
acting on `Fin a` via `Fin.castAdd b` and on `Fin b` via `Fin.natAdd a`. -/
def blockHom (a b : ℕ) : Hyperoctahedral a × Hyperoctahedral b →* Hyperoctahedral (a + b) where
  toFun p := ⟨Fin.addCases p.1.left p.2.left, Equiv.Perm.finSumPerm p.1.right p.2.right⟩
  map_one' := SemidirectProduct.ext (funext fun x ↦ by induction x using Fin.addCases <;> simp)
    Equiv.Perm.finSumPerm_one
  map_mul' p q := SemidirectProduct.ext (funext fun x ↦ by
    simp only [TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.finSumPerm_inv,
      Prod.fst_mul, Prod.snd_mul, Equiv.Perm.smul_def]
    induction x using Fin.addCases <;> simp [Equiv.Perm.smul_def]) (by simp)

theorem blockHom_def (a b : ℕ) (p : Hyperoctahedral a × Hyperoctahedral b) :
    blockHom a b p =
      ⟨Fin.addCases p.1.left p.2.left, Equiv.Perm.finSumPerm p.1.right p.2.right⟩ := (rfl)

@[simp, grind =] theorem right_blockHom {a b : ℕ} (p : Hyperoctahedral a × Hyperoctahedral b) :
    (blockHom a b p).right = Equiv.Perm.finSumPerm p.1.right p.2.right := (rfl)

theorem left_blockHom {a b : ℕ} (p : Hyperoctahedral a × Hyperoctahedral b) :
    (blockHom a b p).left = Fin.addCases p.1.left p.2.left := (rfl)

@[simp, grind =] theorem left_blockHom_castAdd {a b : ℕ}
    (p : Hyperoctahedral a × Hyperoctahedral b) (i : Fin a) :
    (blockHom a b p).left (Fin.castAdd b i) = p.1.left i := by simp [left_blockHom]

@[simp, grind =] theorem left_blockHom_natAdd {a b : ℕ}
    (p : Hyperoctahedral a × Hyperoctahedral b) (j : Fin b) :
    (blockHom a b p).left (Fin.natAdd a j) = p.2.left j := by simp [left_blockHom]

@[simp, grind =] theorem blockHom_inclBase {a b : ℕ}
    (u : Fin a → Equiv.Perm Bool) (v : Fin b → Equiv.Perm Bool) :
    blockHom a b (inclBase a u, inclBase b v) = inclBase (a + b) (Fin.addCases u v) :=
  SemidirectProduct.ext rfl Equiv.Perm.finSumPerm_one

@[simp, grind =] theorem blockHom_inclPerm {a b : ℕ}
    (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    blockHom a b (inclPerm a σ, inclPerm b τ) = inclPerm (a + b) (Equiv.Perm.finSumPerm σ τ) :=
  SemidirectProduct.ext (funext fun x ↦ by induction x using Fin.addCases <;> simp) rfl

/-- `Hyperoctahedral.blockHom a b` is injective. -/
theorem blockHom_injective (a b : ℕ) : Function.Injective (blockHom a b) := by
  rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ heq
  have hsum : Equiv.Perm.finSumPermHom a b (g₁.right, h₁.right) =
      Equiv.Perm.finSumPermHom a b (g₂.right, h₂.right) := by
    simpa only [Equiv.Perm.finSumPermHom_apply, right_blockHom] using
      congrArg SemidirectProduct.right heq
  have hright := Equiv.Perm.finSumPermHom_injective_outer_induction a b hsum
  exact Prod.ext
    (SemidirectProduct.ext
      (funext fun i ↦ by simpa using congrArg (fun w ↦ w.left (Fin.castAdd b i)) heq)
      (congrArg Prod.fst hright))
    (SemidirectProduct.ext
      (funext fun j ↦ by simpa using congrArg (fun w ↦ w.left (Fin.natAdd a j)) heq)
      (congrArg Prod.snd hright))

/-- The parabolic block subgroup $\mathcal{B}_a \times \mathcal{B}_b \le \mathcal{B}_{a+b}$. -/
def blockSubgroup (a b : ℕ) : Subgroup (Hyperoctahedral (a + b)) := (blockHom a b).range

theorem blockSubgroup_def (a b : ℕ) : blockSubgroup a b = (blockHom a b).range := (rfl)

theorem blockHom_mem_blockSubgroup {a b : ℕ} (p : Hyperoctahedral a × Hyperoctahedral b) :
    blockHom a b p ∈ blockSubgroup a b := ⟨p, rfl⟩

/-- `g ∈ blockSubgroup a b` iff `g.right` preserves the block decomposition `Fin a ⊕ Fin b`. -/
@[simp, grind =] theorem mem_blockSubgroup_iff_right {a b : ℕ} {g : Hyperoctahedral (a + b)} :
    g ∈ blockSubgroup a b ↔ g.right ∈ Equiv.Perm.finBlockSubgroup a b := by
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ Equiv.Perm.finSumPerm_mem_finBlockSubgroup p.1.right p.2.right, ?_⟩
  intro h; obtain ⟨⟨σ, τ⟩, hστ⟩ := Equiv.Perm.mem_finBlockSubgroup_iff.mp h
  refine ⟨(⟨fun i ↦ g.left (Fin.castAdd b i), σ⟩, ⟨fun j ↦ g.left (Fin.natAdd a j), τ⟩), ?_⟩
  exact SemidirectProduct.ext (funext fun x ↦ by induction x using Fin.addCases <;> simp) hστ

/-- Canonical multiplicative isomorphism
`Hyperoctahedral a × Hyperoctahedral b ≃* blockSubgroup a b`. -/
noncomputable def blockRangeEquiv (a b : ℕ) :
    Hyperoctahedral a × Hyperoctahedral b ≃* blockSubgroup a b :=
  (MonoidHom.ofInjective (blockHom_injective a b)).trans
    (MulEquiv.subgroupCongr (blockSubgroup_def a b).symm)

theorem blockRangeEquiv_def (a b : ℕ) :
    blockRangeEquiv a b = (MonoidHom.ofInjective (blockHom_injective a b)).trans
      (MulEquiv.subgroupCongr (blockSubgroup_def a b).symm) := (rfl)

@[simp, grind =] theorem coe_blockRangeEquiv_apply {a b : ℕ}
    (p : Hyperoctahedral a × Hyperoctahedral b) :
    (blockRangeEquiv a b p : Hyperoctahedral (a + b)) = blockHom a b p :=
  MonoidHom.ofInjective_apply (blockHom_injective a b)

@[simp, grind =] theorem blockRangeEquiv_symm_apply_blockHom {a b : ℕ}
    (p : Hyperoctahedral a × Hyperoctahedral b) (h : blockHom a b p ∈ blockSubgroup a b) :
    (blockRangeEquiv a b).symm ⟨blockHom a b p, h⟩ = p := by
  rw [MulEquiv.symm_apply_eq]; exact Subtype.ext (coe_blockRangeEquiv_apply p).symm

@[simp, grind =] theorem coe_blockRangeEquiv_symm_apply {a b : ℕ} (h : blockSubgroup a b) :
    blockHom a b ((blockRangeEquiv a b).symm h) = (h : Hyperoctahedral (a + b)) := by
  rw [← coe_blockRangeEquiv_apply, MulEquiv.apply_symm_apply]

/-- The cardinality of `blockSubgroup a b` is $(2^a a!)(2^b b!)$. -/
theorem natCard_blockSubgroup (a b : ℕ) :
    Nat.card (blockSubgroup a b) = (2 ^ a * a.factorial) * (2 ^ b * b.factorial) := by
  rw [← Nat.card_congr (blockRangeEquiv a b).toEquiv, Nat.card_prod, natCard_eq, natCard_eq]

/-- The index of `blockSubgroup a b` in `Hyperoctahedral (a + b)` equals $\binom{a + b}{a}$. -/
theorem index_blockSubgroup (a b : ℕ) : (blockSubgroup a b).index = (a + b).choose a := by
  have hcard := Subgroup.index_mul_card (blockSubgroup a b)
  rw [natCard_blockSubgroup, natCard_eq] at hcard
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at hchoose
  have hpow : (2 ^ a * a.factorial) * (2 ^ b * b.factorial) =
      2 ^ (a + b) * (a.factorial * b.factorial) := by rw [pow_add]; ring
  have hrhs : 2 ^ (a + b) * (a + b).factorial =
      (a + b).choose a * (2 ^ (a + b) * (a.factorial * b.factorial)) := by rw [← hchoose]; ring
  rw [hpow, hrhs] at hcard
  exact Nat.mul_right_cancel
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos a.factorial_pos b.factorial_pos)) hcard

/-- `baseSubgroup (a + b)` is contained in every parabolic block subgroup `blockSubgroup a b`. -/
theorem baseSubgroup_le_blockSubgroup (a b : ℕ) : baseSubgroup (a + b) ≤ blockSubgroup a b := by
  intro g hg; rw [mem_blockSubgroup_iff_right, mem_baseSubgroup_iff.mp hg]; exact one_mem _

/-- Every element of `Hyperoctahedral n` factors as `b * s` with `b ∈ baseSubgroup n` and
`s ∈ permSubgroup n`. -/
theorem exists_mem_baseSubgroup_mul_mem_permSubgroup {n : ℕ} (g : Hyperoctahedral n) :
    ∃ b ∈ baseSubgroup n, ∃ s ∈ permSubgroup n, g = b * s :=
  ⟨inclBase n g.left, inclBase_mem_baseSubgroup g.left,
    inclPerm n g.right, inclPerm_mem_permSubgroup g.right,
    (inclBase_left_mul_inclPerm_right g).symm⟩

/-- Every element of `Hyperoctahedral (a + b)` factors as `h * s` with `h ∈ blockSubgroup a b` and
`s ∈ permSubgroup (a + b)`. -/
theorem exists_mem_blockSubgroup_mul_mem_permSubgroup (a b : ℕ) (g : Hyperoctahedral (a + b)) :
    ∃ h ∈ blockSubgroup a b, ∃ s ∈ permSubgroup (a + b), g = h * s :=
  ⟨inclBase (a + b) g.left, baseSubgroup_le_blockSubgroup a b (inclBase_mem_baseSubgroup g.left),
    inclPerm (a + b) g.right, inclPerm_mem_permSubgroup g.right,
    (inclBase_left_mul_inclPerm_right g).symm⟩

/-- Setwise product factorization `(baseSubgroup n : Set _) * (permSubgroup n : Set _) = ⊤`. -/
theorem baseSubgroup_mul_permSubgroup (n : ℕ) :
    (baseSubgroup n : Set (Hyperoctahedral n)) *
      (permSubgroup n : Set (Hyperoctahedral n)) = ⊤ := by
  ext g; simp only [Set.top_eq_univ, Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe]
  obtain ⟨b, hb, s, hs, hg⟩ := exists_mem_baseSubgroup_mul_mem_permSubgroup g
  exact ⟨b, hb, s, hs, hg.symm⟩

/-- Single double-coset factorization
`(blockSubgroup a b : Set _) * (permSubgroup (a + b) : Set _) = ⊤`. -/
theorem blockSubgroup_mul_permSubgroup (a b : ℕ) :
    (blockSubgroup a b : Set (Hyperoctahedral (a + b))) *
      (permSubgroup (a + b) : Set (Hyperoctahedral (a + b))) = ⊤ := by
  ext g; simp only [Set.top_eq_univ, Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe]
  obtain ⟨h, hh, s, hs, hg⟩ := exists_mem_blockSubgroup_mul_mem_permSubgroup a b g
  exact ⟨h, hh, s, hs, hg.symm⟩

/-- Reversed single double-coset factorization
`(permSubgroup (a + b) : Set _) * (blockSubgroup a b : Set _) = ⊤`. -/
theorem permSubgroup_mul_blockSubgroup (a b : ℕ) :
    (permSubgroup (a + b) : Set (Hyperoctahedral (a + b))) *
      (blockSubgroup a b : Set (Hyperoctahedral (a + b))) = ⊤ := by
  ext g; simp only [Set.top_eq_univ, Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe]
  obtain ⟨h, hh, s, hs, hg⟩ := exists_mem_blockSubgroup_mul_mem_permSubgroup a b g⁻¹
  exact ⟨s⁻¹, inv_mem hs, h⁻¹, inv_mem hh, by rw [← mul_inv_rev, ← hg, inv_inv]⟩

/-- `blockSubgroup a b` and `permSubgroup (a + b)` generate `Hyperoctahedral (a + b)`. -/
theorem blockSubgroup_sup_permSubgroup (a b : ℕ) :
    blockSubgroup a b ⊔ permSubgroup (a + b) = ⊤ := by
  rw [eq_top_iff]; intro g _
  obtain ⟨h, hh, s, hs, rfl⟩ := exists_mem_blockSubgroup_mul_mem_permSubgroup a b g
  exact mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hs)

/-- Pulling `blockSubgroup a b` back along `inclPerm (a + b)` recovers
`Equiv.Perm.finBlockSubgroup a b`. -/
@[simp, grind =] theorem comap_inclPerm_blockSubgroup (a b : ℕ) :
    (blockSubgroup a b).comap (inclPerm (a + b)) = Equiv.Perm.finBlockSubgroup a b := by
  ext σ; simp

/-- The intersection `blockSubgroup a b ⊓ permSubgroup (a + b)` equals the image of
`Equiv.Perm.finBlockSubgroup a b` under `inclPerm (a + b)`. -/
theorem blockSubgroup_inf_permSubgroup (a b : ℕ) :
    blockSubgroup a b ⊓ permSubgroup (a + b) =
      (Equiv.Perm.finBlockSubgroup a b).map (inclPerm (a + b)) := by
  ext g
  simp only [Subgroup.mem_inf, mem_blockSubgroup_iff_right, mem_permSubgroup_iff, Subgroup.mem_map]
  exact ⟨fun ⟨hright, hleft⟩ ↦ ⟨g.right, hright, SemidirectProduct.ext hleft.symm rfl⟩,
    fun ⟨_, hσ, heq⟩ ↦ heq ▸ ⟨hσ, rfl⟩⟩

/-- Explicit multiplicative isomorphism identifying `Equiv.Perm.finBlockSubgroup a b` with
`↥(blockSubgroup a b ⊓ permSubgroup (a + b))`. -/
def blockInfPermSubgroupEquiv (a b : ℕ) :
    Equiv.Perm.finBlockSubgroup a b ≃* ↥(blockSubgroup a b ⊓ permSubgroup (a + b)) where
  toFun σ := ⟨inclPerm (a + b) σ.val, mem_blockSubgroup_iff_right.mpr σ.property,
    inclPerm_mem_permSubgroup σ.val⟩
  invFun x := ⟨x.val.right, mem_blockSubgroup_iff_right.mp x.property.1⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (SemidirectProduct.ext (mem_permSubgroup_iff.mp x.property.2).symm rfl)
  map_mul' _ _ := rfl

@[simp, grind =] theorem coe_blockInfPermSubgroupEquiv_apply {a b : ℕ}
    (σ : Equiv.Perm.finBlockSubgroup a b) :
    (blockInfPermSubgroupEquiv a b σ : Hyperoctahedral (a + b)) = inclPerm (a + b) σ.val := (rfl)

@[simp, grind =] theorem coe_blockInfPermSubgroupEquiv_symm_apply {a b : ℕ}
    (x : ↥(blockSubgroup a b ⊓ permSubgroup (a + b))) :
    ((blockInfPermSubgroupEquiv a b).symm x : Equiv.Perm (Fin (a + b))) = x.val.right := (rfl)

/-- Mixed block embedding `Equiv.Perm (Fin a) × Hyperoctahedral b →* Hyperoctahedral (a + b)`,
acting without sign flips on the first `a` coordinates and as `Hyperoctahedral b` on the last `b`.
-/
def symBlockHom (a b : ℕ) :
    Equiv.Perm (Fin a) × Hyperoctahedral b →* Hyperoctahedral (a + b) :=
  (blockHom a b).comp ((inclPerm a).prodMap (MonoidHom.id (Hyperoctahedral b)))

theorem symBlockHom_def (a b : ℕ) :
    symBlockHom a b =
      (blockHom a b).comp ((inclPerm a).prodMap (MonoidHom.id (Hyperoctahedral b))) := (rfl)

theorem symBlockHom_apply {a b : ℕ} (p : Equiv.Perm (Fin a) × Hyperoctahedral b) :
    symBlockHom a b p = blockHom a b (inclPerm a p.1, p.2) := (rfl)

@[simp, grind =] theorem right_symBlockHom {a b : ℕ} (p : Equiv.Perm (Fin a) × Hyperoctahedral b) :
    (symBlockHom a b p).right = Equiv.Perm.finSumPerm p.1 p.2.right := (rfl)

@[simp, grind =] theorem left_symBlockHom_castAdd {a b : ℕ}
    (p : Equiv.Perm (Fin a) × Hyperoctahedral b) (i : Fin a) :
    (symBlockHom a b p).left (Fin.castAdd b i) = 1 := by simp [symBlockHom_apply]

@[simp, grind =] theorem left_symBlockHom_natAdd {a b : ℕ}
    (p : Equiv.Perm (Fin a) × Hyperoctahedral b) (j : Fin b) :
    (symBlockHom a b p).left (Fin.natAdd a j) = p.2.left j := by simp [symBlockHom_apply]

/-- `Hyperoctahedral.symBlockHom a b` is injective. -/
theorem symBlockHom_injective (a b : ℕ) : Function.Injective (symBlockHom a b) :=
  (blockHom_injective a b).comp ((inclPerm_injective a).prodMap Function.injective_id)

/-- The mixed block subgroup $\mathfrak{S}_a \times \mathcal{B}_b \le \mathcal{B}_{a+b}$. -/
def symBlockSubgroup (a b : ℕ) : Subgroup (Hyperoctahedral (a + b)) := (symBlockHom a b).range

theorem symBlockSubgroup_def (a b : ℕ) : symBlockSubgroup a b = (symBlockHom a b).range := (rfl)

theorem symBlockHom_mem_symBlockSubgroup {a b : ℕ} (p : Equiv.Perm (Fin a) × Hyperoctahedral b) :
    symBlockHom a b p ∈ symBlockSubgroup a b := ⟨p, rfl⟩

/-- `symBlockSubgroup a b` is a subgroup of `blockSubgroup a b`. -/
theorem symBlockSubgroup_le_blockSubgroup (a b : ℕ) :
    symBlockSubgroup a b ≤ blockSubgroup a b := fun _ ⟨p, hp⟩ ↦ hp ▸ ⟨(inclPerm a p.1, p.2), rfl⟩

/-- Coordinate characterization of membership in `symBlockSubgroup a b`. -/
theorem mem_symBlockSubgroup_iff {a b : ℕ} {g : Hyperoctahedral (a + b)} :
    g ∈ symBlockSubgroup a b ↔
      g.right ∈ Equiv.Perm.finBlockSubgroup a b ∧ ∀ i : Fin a, g.left (Fin.castAdd b i) = 1 := by
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ ⟨Equiv.Perm.finSumPerm_mem_finBlockSubgroup p.1 p.2.right,
      fun i ↦ by simp⟩, fun ⟨hright, hleft⟩ ↦ ?_⟩
  obtain ⟨⟨σ, τ⟩, hστ⟩ := Equiv.Perm.mem_finBlockSubgroup_iff.mp hright
  refine ⟨(σ, ⟨fun j ↦ g.left (Fin.natAdd a j), τ⟩), SemidirectProduct.ext (funext fun x ↦ ?_) hστ⟩
  induction x using Fin.addCases with
  | left i => simp [symBlockHom_apply, hleft i]
  | right j => simp [symBlockHom_apply]

/-- Canonical multiplicative isomorphism
`Equiv.Perm (Fin a) × Hyperoctahedral b ≃* symBlockSubgroup a b`. -/
noncomputable def symBlockRangeEquiv (a b : ℕ) :
    Equiv.Perm (Fin a) × Hyperoctahedral b ≃* symBlockSubgroup a b :=
  (MonoidHom.ofInjective (symBlockHom_injective a b)).trans
    (MulEquiv.subgroupCongr (symBlockSubgroup_def a b).symm)

theorem symBlockRangeEquiv_def (a b : ℕ) :
    symBlockRangeEquiv a b = (MonoidHom.ofInjective (symBlockHom_injective a b)).trans
      (MulEquiv.subgroupCongr (symBlockSubgroup_def a b).symm) := (rfl)

@[simp, grind =] theorem coe_symBlockRangeEquiv_apply {a b : ℕ}
    (p : Equiv.Perm (Fin a) × Hyperoctahedral b) :
    (symBlockRangeEquiv a b p : Hyperoctahedral (a + b)) = symBlockHom a b p :=
  MonoidHom.ofInjective_apply (symBlockHom_injective a b)

@[simp, grind =] theorem symBlockRangeEquiv_symm_apply_symBlockHom {a b : ℕ}
    (p : Equiv.Perm (Fin a) × Hyperoctahedral b) (h : symBlockHom a b p ∈ symBlockSubgroup a b) :
    (symBlockRangeEquiv a b).symm ⟨symBlockHom a b p, h⟩ = p := by
  rw [MulEquiv.symm_apply_eq]; exact Subtype.ext (coe_symBlockRangeEquiv_apply p).symm

@[simp, grind =] theorem coe_symBlockRangeEquiv_symm_apply {a b : ℕ} (h : symBlockSubgroup a b) :
    symBlockHom a b ((symBlockRangeEquiv a b).symm h) = (h : Hyperoctahedral (a + b)) := by
  rw [← coe_symBlockRangeEquiv_apply, MulEquiv.apply_symm_apply]

/-- The cardinality of `symBlockSubgroup a b` is $a! (2^b b!)$. -/
theorem natCard_symBlockSubgroup (a b : ℕ) :
    Nat.card (symBlockSubgroup a b) = a.factorial * (2 ^ b * b.factorial) := by
  rw [← Nat.card_congr (symBlockRangeEquiv a b).toEquiv, Nat.card_prod, Nat.card_perm,
    Nat.card_fin, natCard_eq]

/-! ### Sign characters, one-dimensional sign representation, and split base orthogonality -/

private lemma units_map_sign_swap_false_true :
    Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (Equiv.Perm.sign (Equiv.swap false true)) = -1 := by
  ext; simp [Equiv.Perm.sign_swap (by decide : false ≠ true)]

private lemma star_intCast_sign (e : Equiv.Perm Bool) :
    star ((Equiv.Perm.sign e : ℤ) : ℂ) = ((Equiv.Perm.sign e : ℤ) : ℂ) := by simp

private lemma intCast_sign_mul_self (e : Equiv.Perm Bool) :
    ((Equiv.Perm.sign e : ℤ) : ℂ) * ((Equiv.Perm.sign e : ℤ) : ℂ) = 1 := by
  rcases perm_bool_eq_one_or_swap e with rfl | rfl <;>
    simp [Equiv.Perm.sign_swap (by decide : false ≠ true)]

private lemma sum_perm_bool_intCast_sign :
    (∑ e : Equiv.Perm Bool, ((Equiv.Perm.sign e : ℤ) : ℂ)) = 0 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm Bool)) = {1, Equiv.swap false true} := by decide
  rw [huniv, Finset.sum_pair (by decide)]; simp [Equiv.Perm.sign_swap (by decide : false ≠ true)]

private lemma card_perm_bool : Fintype.card (Equiv.Perm Bool) = 2 := by decide

/-- The **hyperoctahedral sign-flip character** $\varepsilon_n : \mathcal{B}_n \to
\mathbb{C}^\times$ sending $g$ to $\prod_{i=0}^{n-1} \mathrm{sgn}(g_{\mathrm{left}}(i))$. -/
def signChar (n : ℕ) : Hyperoctahedral n →* ℂˣ where
  toFun g := ∏ i : Fin n, Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (Equiv.Perm.sign (g.left i))
  map_one' := by simp
  map_mul' g h := by
    simp only [TauCeti.PermutationWreathProduct.mul_left, map_mul, Finset.prod_mul_distrib]
    exact congrArg _ (Equiv.prod_comp (g.right⁻¹ : Fin n ≃ Fin n)
      (fun i ↦ Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (Equiv.Perm.sign (h.left i))))

/-- Defining product formula for `Hyperoctahedral.signChar`. -/
@[grind =] theorem signChar_apply {n : ℕ} (g : Hyperoctahedral n) :
    signChar n g =
      ∏ i : Fin n, Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (Equiv.Perm.sign (g.left i)) := (rfl)

theorem coe_signChar_apply {n : ℕ} (g : Hyperoctahedral n) :
    (signChar n g : ℂ) = ∏ i : Fin n, ((Equiv.Perm.sign (g.left i) : ℤ) : ℂ) := by
  rw [signChar_apply, Units.coe_prod]; rfl

/-- `signChar n` is trivial on the top symmetric subgroup `inclPerm n`. -/
@[simp, grind =] theorem signChar_inclPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    signChar n (inclPerm n σ) = 1 := by simp [signChar_apply]

/-- `signChar n` evaluates to `-1` on every single-coordinate sign flip `signFlip i`. -/
@[simp, grind =] theorem signChar_signFlip {n : ℕ} (i : Fin n) :
    signChar n (signFlip i) = -1 := by
  rw [signChar_apply, Fintype.prod_eq_single i]
  · rw [left_signFlip_self]; exact units_map_sign_swap_false_true
  · intro j hj; simp [left_signFlip_of_ne hj]

/-- `signChar` is multiplicative across the parabolic block embedding `blockHom a b`. -/
@[simp, grind =] theorem signChar_blockHom {a b : ℕ} (p : Hyperoctahedral a × Hyperoctahedral b) :
    signChar (a + b) (blockHom a b p) = signChar a p.1 * signChar b p.2 := by
  simp only [signChar_apply, Fin.prod_univ_add, left_blockHom_castAdd, left_blockHom_natAdd]

/-- On `symBlockHom a b (σ, g)`, `signChar (a + b)` restricts to `signChar b g`. -/
@[simp, grind =] theorem signChar_symBlockHom {a b : ℕ}
    (p : Equiv.Perm (Fin a) × Hyperoctahedral b) :
    signChar (a + b) (symBlockHom a b p) = signChar b p.2 := by
  rw [symBlockHom_apply, signChar_blockHom, signChar_inclPerm, one_mul]

/-- The one-dimensional complex sign representation of `Hyperoctahedral n` afforded by
`signChar n`. -/
noncomputable def signRep (n : ℕ) : FDRep ℂ (Hyperoctahedral n) :=
  FDRep.ofLinearCharacter (signChar n)

theorem signRep_def (n : ℕ) : signRep n = FDRep.ofLinearCharacter (signChar n) := (rfl)

@[simp] theorem finrank_signRep (n : ℕ) : Module.finrank ℂ (signRep n) = 1 :=
  FDRep.finrank_ofLinearCharacter (signChar n)

/-- `signRep n` is a simple object in `FDRep ℂ (Hyperoctahedral n)`. -/
instance simple_signRep (n : ℕ) : Simple (signRep n) := FDRep.simple_ofLinearCharacter (signChar n)

/-- The character of `signRep n` at `g` equals `(signChar n g : ℂ)`. -/
@[simp, grind =] theorem character_signRep_apply {n : ℕ} (g : Hyperoctahedral n) :
    (signRep n).character g = (signChar n g : ℂ) := FDRep.char_ofLinearCharacter (signChar n) g

/-- Split linear character on the base group `Fin n → Equiv.Perm Bool`, trivial on coordinates
`i.1 < k` and equal to `Equiv.Perm.sign` on coordinates `k ≤ i.1` (zero index casts). -/
def baseSplitCharOn (n k : ℕ) : (Fin n → Equiv.Perm Bool) →* ℂˣ where
  toFun f := ∏ i : Fin n,
    if i.val < k then 1 else Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (Equiv.Perm.sign (f i))
  map_one' := by simp
  map_mul' f g := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_; split_ifs <;> simp

/-- Defining product formula for `Hyperoctahedral.baseSplitCharOn`. -/
@[grind =] theorem baseSplitCharOn_apply {n k : ℕ} (f : Fin n → Equiv.Perm Bool) :
    baseSplitCharOn n k f = ∏ i : Fin n,
      if i.val < k then 1 else
        Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (Equiv.Perm.sign (f i)) := (rfl)

private lemma coe_baseSplitCharOn_apply {n k : ℕ} (f : Fin n → Equiv.Perm Bool) :
    (baseSplitCharOn n k f : ℂ) = ∏ i : Fin n,
      if i.val < k then (1 : ℂ) else ((Equiv.Perm.sign (f i) : ℤ) : ℂ) := by
  rw [baseSplitCharOn_apply, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; split_ifs <;> rfl

/-- Split linear character on `Fin (a + b) → Equiv.Perm Bool`, equal to `+1` on the first `a`
coordinates and `Equiv.Perm.sign` on the last `b` coordinates. -/
def baseSplitChar (a b : ℕ) : (Fin (a + b) → Equiv.Perm Bool) →* ℂˣ := baseSplitCharOn (a + b) a

/-- `baseSplitChar a b` coincides definitionally with `baseSplitCharOn (a + b) a`. -/
theorem baseSplitChar_eq_baseSplitCharOn (a b : ℕ) :
    baseSplitChar a b = baseSplitCharOn (a + b) a := (rfl)

/-- Evaluating `baseSplitChar a b` on `f` multiplies the signs of the last `b` coordinates. -/
theorem baseSplitChar_apply {a b : ℕ} (f : Fin (a + b) → Equiv.Perm Bool) :
    baseSplitChar a b f = ∏ j : Fin b,
      Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (Equiv.Perm.sign (f (Fin.natAdd a j))) := by
  rw [baseSplitChar_eq_baseSplitCharOn, baseSplitCharOn_apply, Fin.prod_univ_add]
  have hleft : (∏ i : Fin a,
      if (Fin.castAdd b i).val < a then (1 : ℂˣ)
      else Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (Equiv.Perm.sign (f (Fin.castAdd b i)))) = 1 :=
    Finset.prod_eq_one fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h
  have hright : (∏ j : Fin b,
      if (Fin.natAdd a j).val < a then (1 : ℂˣ)
      else Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (Equiv.Perm.sign (f (Fin.natAdd a j)))) =
      ∏ j : Fin b,
        Units.map (Int.castRingHom ℂ : ℤ →* ℂ) (Equiv.Perm.sign (f (Fin.natAdd a j))) :=
    Finset.prod_congr rfl fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by simp)
  rw [hleft, hright, one_mul]

/-- Evaluating `baseSplitChar a b` on `Fin.addCases u v` depends only on `v` via `signChar b`. -/
@[simp, grind =] theorem baseSplitChar_addCases {a b : ℕ} (u : Fin a → Equiv.Perm Bool)
    (v : Fin b → Equiv.Perm Bool) :
    baseSplitChar a b (Fin.addCases u v) = signChar b (inclBase b v) := by
  rw [baseSplitChar_apply, signChar_apply]; exact Finset.prod_congr rfl fun j _ ↦ by simp

private lemma single_coord_split_sum (p q : Prop) [Decidable p] [Decidable q] :
    (∑ e : Equiv.Perm Bool,
        (if p then (1 : ℂ) else ((Equiv.Perm.sign e : ℤ) : ℂ)) *
        star (if q then (1 : ℂ) else ((Equiv.Perm.sign e : ℤ) : ℂ))) =
      if (p ↔ q) then 2 else 0 := by
  by_cases hp : p <;> by_cases hq : q
  · simp [hp, hq, card_perm_bool]
  · simp only [hp, hq, ↓reduceIte, one_mul, star_intCast_sign, iff_false, not_true_eq_false]
    exact sum_perm_bool_intCast_sign
  · simp only [hp, hq, ↓reduceIte, star_one, mul_one, false_iff, not_true_eq_false]
    exact sum_perm_bool_intCast_sign
  · simp only [hp, hq, ↓reduceIte, star_intCast_sign, intCast_sign_mul_self, iff_self,
      Finset.sum_const, Finset.card_univ, card_perm_bool]; norm_num

/-- Unconditional $\mathfrak{S}_n$-twisted orthogonality of `baseSplitCharOn` for arbitrary
cutoffs `k₁ k₂ : ℕ`. -/
theorem sum_baseSplitCharOn_mul_star_comp_inv {n : ℕ} (k₁ k₂ : ℕ) (w : Equiv.Perm (Fin n)) :
    (∑ f : Fin n → Equiv.Perm Bool,
        (baseSplitCharOn n k₁ f : ℂ) * star (baseSplitCharOn n k₂ (f ∘ ⇑w⁻¹) : ℂ)) =
      if ∀ i : Fin n, i.val < k₁ ↔ (w i).val < k₂ then (2 ^ n : ℂ) else 0 := by
  have hreindex (f : Fin n → Equiv.Perm Bool) :
      (baseSplitCharOn n k₂ (f ∘ ⇑w⁻¹) : ℂ) =
        ∏ i : Fin n, if (w i).val < k₂ then (1 : ℂ) else ((Equiv.Perm.sign (f i) : ℤ) : ℂ) := by
    rw [coe_baseSplitCharOn_apply, ← Equiv.prod_comp (w : Fin n ≃ Fin n)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hw : (w⁻¹ : Equiv.Perm (Fin n)) (w i) = i := w.symm_apply_apply i
    dsimp only [Function.comp_apply]; rw [hw]
  have hterm (f : Fin n → Equiv.Perm Bool) :
      (baseSplitCharOn n k₁ f : ℂ) * star (baseSplitCharOn n k₂ (f ∘ ⇑w⁻¹) : ℂ) =
        ∏ i : Fin n,
          ((if i.val < k₁ then (1 : ℂ) else ((Equiv.Perm.sign (f i) : ℤ) : ℂ)) *
            star (if (w i).val < k₂ then (1 : ℂ) else ((Equiv.Perm.sign (f i) : ℤ) : ℂ))) := by
    rw [hreindex, coe_baseSplitCharOn_apply, star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (f := fun (i : Fin n) (e : Equiv.Perm Bool) ↦
    (if i.val < k₁ then (1 : ℂ) else ((Equiv.Perm.sign e : ℤ) : ℂ)) *
      star (if (w i).val < k₂ then (1 : ℂ) else ((Equiv.Perm.sign e : ℤ) : ℂ)))]
  simp_rw [single_coord_split_sum]
  by_cases hall : ∀ i : Fin n, i.val < k₁ ↔ (w i).val < k₂
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h,
      Finset.prod_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hall i) h,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr fun h ↦ absurd h hi)

private lemma card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card = k := by
  have heq : Finset.univ.filter (fun i : Fin n ↦ i.val < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For cutoffs `a₁ ≤ n` and `a₂ ≤ n` and any permutation `w : Equiv.Perm (Fin n)`, the
$\mathfrak{S}_n$-twisted inner product of `baseSplitCharOn n a₁` and `baseSplitCharOn n a₂` equals
`2 ^ n` when `a₁ = a₂` and `w` preserves `{i : Fin n | i.1 < a₁}`, and `0` otherwise. -/
theorem sum_baseSplitCharOn_mul_star_of_le {n a₁ a₂ : ℕ} (ha₁ : a₁ ≤ n) (ha₂ : a₂ ≤ n)
    (w : Equiv.Perm (Fin n)) :
    (∑ f : Fin n → Equiv.Perm Bool,
        (baseSplitCharOn n a₁ f : ℂ) * star (baseSplitCharOn n a₂ (f ∘ ⇑w⁻¹) : ℂ)) =
      if a₁ = a₂ ∧ ∀ i : Fin n, i.val < a₁ ↔ (w i).val < a₁ then (2 ^ n : ℂ) else 0 := by
  rw [sum_baseSplitCharOn_mul_star_comp_inv]
  have hiff : (∀ i : Fin n, i.val < a₁ ↔ (w i).val < a₂) ↔
      (a₁ = a₂ ∧ ∀ i : Fin n, i.val < a₁ ↔ (w i).val < a₁) := by
    refine ⟨fun h ↦ ?_, fun ⟨heq, h⟩ ↦ heq ▸ h⟩
    have hmap : (Finset.univ.filter (fun i : Fin n ↦ i.val < a₁)).map w.toEmbedding =
        Finset.univ.filter (fun j : Fin n ↦ j.val < a₂) := by
      ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      exact ⟨fun ⟨i, hi, hij⟩ ↦ hij ▸ (h i).mp hi,
        fun hj ↦ ⟨w.symm j, (h (w.symm j)).mpr (by simpa using hj), w.apply_symm_apply j⟩⟩
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map, card_filter_val_lt ha₁, card_filter_val_lt ha₂] at hcard
    exact ⟨hcard, hcard ▸ h⟩
  by_cases h : ∀ i : Fin n, i.val < a₁ ↔ (w i).val < a₂
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd (hiff.mp h) hn]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h,
      ite_eq_right_iff.mpr fun hp ↦ absurd (hiff.mpr hp) h]

/-- **Orthogonality of split base characters**: when `a₁ + b₁ = n` and `a₂ + b₂ = n`, summing
`(baseSplitCharOn n a₁ f : ℂ) * star (baseSplitCharOn n a₂ (f ∘ ⇑w⁻¹) : ℂ)` over the base group
`Fin n → Equiv.Perm Bool` yields `(2 ^ n : ℂ)` if `a₁ = a₂` and `w` stabilizes the first `a₁`
indices, and `0` otherwise. -/
theorem sum_baseSplitCharOn_mul_star {n a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ + b₁ = n) (ha₂ : a₂ + b₂ = n)
    (w : Equiv.Perm (Fin n)) :
    (∑ f : Fin n → Equiv.Perm Bool,
        (baseSplitCharOn n a₁ f : ℂ) * star (baseSplitCharOn n a₂ (f ∘ ⇑w⁻¹) : ℂ)) =
      if a₁ = a₂ ∧ ∀ i : Fin n, i.val < a₁ ↔ (w i).val < a₁ then (2 ^ n : ℂ) else 0 :=
  sum_baseSplitCharOn_mul_star_of_le (Nat.le.intro ha₁) (Nat.le.intro ha₂) w

/-! ### Non-vacuity and strict subgroup separation witnesses in rank `2` -/

/-- Non-vacuity witness on `Hyperoctahedral 2`: `signChar 2` attains the value `1`. -/
theorem exists_signChar_two_eq_one : ∃ g : Hyperoctahedral 2, signChar 2 g = 1 :=
  ⟨1, map_one (signChar 2)⟩

/-- Non-vacuity witness on `Hyperoctahedral 2`: `signChar 2` attains the value `-1`. -/
theorem exists_signChar_two_eq_neg_one : ∃ g : Hyperoctahedral 2, signChar 2 g = -1 :=
  ⟨signFlip (0 : Fin 2), signChar_signFlip (0 : Fin 2)⟩

/-- `blockSubgroup 1 1` is a strict proper subgroup of `Hyperoctahedral 2`. -/
theorem blockSubgroup_one_one_lt_top : blockSubgroup 1 1 < ⊤ := by
  rw [lt_top_iff_ne_top]; intro htop
  have hmem : inclPerm 2 (Equiv.swap (0 : Fin 2) 1) ∈ blockSubgroup 1 1 :=
    htop ▸ Subgroup.mem_top _
  obtain ⟨⟨σ, τ⟩, hστ⟩ :=
    Equiv.Perm.mem_finBlockSubgroup_iff.mp (mem_blockSubgroup_iff_right.mp hmem)
  have h0 := congrArg (fun π : Equiv.Perm (Fin 2) ↦ π (Fin.castAdd 1 (0 : Fin 1))) hστ
  rw [right_inclPerm, Equiv.Perm.finSumPerm_apply_castAdd, Subsingleton.elim (σ 0) 0] at h0
  exact absurd h0 (by decide)

/-- `permSubgroup 2` is a strict proper subgroup of `Hyperoctahedral 2`. -/
theorem permSubgroup_two_lt_top : permSubgroup 2 < ⊤ := by
  rw [lt_top_iff_ne_top]; intro htop
  have h0 : (signFlip (0 : Fin 2)).left 0 = 1 :=
    congrFun (mem_permSubgroup_iff.mp (htop ▸ Subgroup.mem_top _)) 0
  rw [left_signFlip_self] at h0; exact absurd h0 (by decide)

/-- `baseSubgroup 2` is a strict proper subgroup of `Hyperoctahedral 2`. -/
theorem baseSubgroup_two_lt_top : baseSubgroup 2 < ⊤ := by
  rw [lt_top_iff_ne_top]; intro htop
  have hswap : Equiv.swap (0 : Fin 2) 1 = 1 :=
    mem_baseSubgroup_iff.mp (htop ▸ Subgroup.mem_top (inclPerm 2 (Equiv.swap 0 1)))
  exact absurd (congrArg (fun π : Equiv.Perm (Fin 2) ↦ π 0) hswap) (by decide)

/-- `symBlockSubgroup 1 1` is strictly contained in `blockSubgroup 1 1`. -/
theorem symBlockSubgroup_one_one_lt_blockSubgroup : symBlockSubgroup 1 1 < blockSubgroup 1 1 := by
  refine lt_of_le_of_ne (symBlockSubgroup_le_blockSubgroup 1 1) fun heq ↦ ?_
  have h0 := (mem_symBlockSubgroup_iff.mp
    (heq ▸ blockHom_mem_blockSubgroup (a := 1) (b := 1) (signFlip 0, 1))).2 0
  rw [left_blockHom_castAdd, left_signFlip_self] at h0; exact absurd h0 (by decide)

end Hyperoctahedral

end PaperLib
