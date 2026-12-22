module

public import PaperLib.Algebra.Order.EffectAlgebra.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators

/-!
# Product Effect Algebras, Finite Chains, and Simplicial Intervals

This module establishes exact `ℕ∞` characterizations and `EffectAlgIso` invariance for iterated
orthogonal multiples, isotropic indices, and atoms on `PaperLib.EffectAlgebra`, and constructs
binary and indexed product effect algebras (`PaperLib.EffectAlgebra.instProd`,
`PaperLib.EffectAlgebra.instPi`), finite Łukasiewicz chains `PaperLib.EffectAlgebra.Chain`, and
simplicial interval effect algebras `PaperLib.EffectAlgebra.SimplicialInterval`
($E_{\mathbf{u}} = [0, \mathbf{u}]$) together with the product isomorphism
$E_{\mathbf{u}} \cong \prod_{i=1}^r C_{u_i}$.

## Main declarations

- `PaperLib.EffectAlgebra.coe_le_isotropicIndex_iff`,
  `PaperLib.EffectAlgebra.isotropicIndex_eq_coe_iff`,
  `PaperLib.EffectAlgebra.paddNSMul_lt_of_lt_of_ne_zero`,
  `PaperLib.EffectAlgebra.paddNSMul_le_of_le`: exact `ℕ∞` characterizations of `isotropicIndex`
  and monotonicity of `paddNSMul`.
- `PaperLib.EffectAlgebra.EffectAlgIso.map_padd_option`,
  `PaperLib.EffectAlgebra.EffectAlgIso.map_paddNSMul`,
  `PaperLib.EffectAlgebra.EffectAlgIso.map_isotropicIndex`,
  `PaperLib.EffectAlgebra.EffectAlgIso.map_isEffectAtom_iff`: isomorphism invariance of partial
  addition, iterated multiples, isotropic index, and atoms.
- `PaperLib.EffectAlgebra.instProd`, `PaperLib.EffectAlgebra.instPi`: coordinatewise binary and
  indexed product effect algebras.
- `PaperLib.EffectAlgebra.Chain`, `PaperLib.EffectAlgebra.SimplicialInterval`,
  `PaperLib.EffectAlgebra.simplicialIntervalPiIso`,
  `PaperLib.EffectAlgebra.simplicialIntervalSingletonIso`: finite chains
  $C_n = \{0, \dots, n\}$, simplicial intervals $E_{\mathbf{u}} = [0, \mathbf{u}]$, and canonical
  product isomorphisms $E_{\mathbf{u}} \cong \prod_i C_{u_i}$ and $E_{(n)} \cong C_n$.

## References

* Joaquim Reizi Higuchi, *The first fatal axiom for weakened sequential products on finite
  MV-effect algebras: Local obstruction, exact low-rank classification, and the rank-one
  boundary case*, arXiv:2604.03324 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace EffectAlgebra

/-! ### 1. Isotropic Index Characterizations and `EffectAlgIso` Invariance -/

section IsotropicAndIso

variable {E E₁ E₂ : Type*} [EffectAlgebra E] [EffectAlgebra E₁] [EffectAlgebra E₂]

/-- `(n : ℕ∞) ≤ isotropicIndex x` holds if and only if `paddNSMul n x` is defined. -/
@[simp]
theorem coe_le_isotropicIndex_iff {n : ℕ} {x : E} :
    (n : ℕ∞) ≤ isotropicIndex x ↔ (paddNSMul n x).isSome := by
  refine ⟨fun h ↦ ?_, coe_le_isotropicIndex⟩
  by_contra hnot
  exact not_lt_of_ge h (isotropicIndex_lt_of_eq_none (Option.not_isSome_iff_eq_none.mp hnot))

/-- `isotropicIndex x = (n : ℕ∞)` holds if and only if `paddNSMul n x` is defined and
`paddNSMul (n + 1) x = none`. -/
theorem isotropicIndex_eq_coe_iff {n : ℕ} {x : E} :
    isotropicIndex x = (n : ℕ∞) ↔ (paddNSMul n x).isSome ∧ paddNSMul (n + 1) x = none := by
  constructor
  · intro h
    refine ⟨coe_le_isotropicIndex_iff.mp h.symm.le, ?_⟩
    by_contra hne
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ (n : ℕ∞) :=
      h ▸ coe_le_isotropicIndex (Option.ne_none_iff_isSome.mp hne)
    exact Nat.not_succ_le_self n (ENat.natCast_le_natCast.mp hle)
  · rintro ⟨hsome, hnone⟩
    refine le_antisymm ?_ (coe_le_isotropicIndex hsome)
    have hlt : isotropicIndex x < ((n + 1 : ℕ) : ℕ∞) := isotropicIndex_lt_of_eq_none hnone
    rcases hidx : isotropicIndex x with _ | k
    · rw [hidx] at hlt; exact absurd hlt (not_lt_of_ge le_top)
    · rw [hidx] at hlt
      exact ENat.natCast_le_natCast.mpr (Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hlt))

/-- Strict monotonicity of `paddNSMul` for `x ≠ 0`: if `m < n` and both multiples exist, then
`y₁ < y₂`. -/
theorem paddNSMul_lt_of_lt_of_ne_zero {m n : ℕ} {x y₁ y₂ : E} (hx : x ≠ 0) (hmn : m < n)
    (hm : paddNSMul m x = some y₁) (hn : paddNSMul n x = some y₂) : y₁ < y₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have heq : optPadd (optPadd (paddNSMul m x) (some x)) (paddNSMul k x) =
      paddNSMul (m + 1 + k) x := by
    rw [paddNSMul_add (m + 1) k x, paddNSMul_succ]
    rfl
  rw [hn, hm, optPadd_some] at heq
  rcases hmx : padd y₁ x with _ | z
  · rw [hmx] at heq; simp at heq
  · rw [hmx] at heq
    rcases hk : paddNSMul k x with _ | w
    · rw [hk] at heq; simp at heq
    · rw [hk, optPadd_some] at heq
      have hlt : y₁ < z := by
        refine lt_of_le_of_ne (le_of_padd_eq_some hmx) ?_
        intro hyz
        subst hyz
        exact hx (eq_of_padd_eq_left hmx (padd_zero y₁))
      exact lt_of_lt_of_le hlt (le_of_padd_eq_some heq)

/-- Monotonicity of `paddNSMul` in `m ≤ n`. -/
theorem paddNSMul_le_of_le {m n : ℕ} {x y₁ y₂ : E} (hmn : m ≤ n)
    (hm : paddNSMul m x = some y₁) (hn : paddNSMul n x = some y₂) : y₁ ≤ y₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have heq := paddNSMul_add m k x
  rw [hn, hm] at heq
  rcases hk : paddNSMul k x with _ | w
  · rw [hk] at heq; simp at heq
  · rw [hk, optPadd_some] at heq
    exact le_of_padd_eq_some heq.symm

namespace EffectAlgIso

@[simp]
theorem coe_toHom (e : EffectAlgIso E₁ E₂) (x : E₁) : e.toHom x = e x := by rfl

@[simp]
theorem symm_apply_apply (e : EffectAlgIso E₁ E₂) (x : E₁) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

@[simp]
theorem apply_symm_apply (e : EffectAlgIso E₁ E₂) (y : E₂) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

/-- An effect algebra isomorphism preserves and reflects `padd`. -/
theorem map_padd_eq_some_iff (e : EffectAlgIso E₁ E₂) {a b s : E₁} :
    padd (e a) (e b) = some (e s) ↔ padd a b = some s := by
  constructor
  · intro h
    have horth : Orthogonal a b :=
      e.map_orthogonal_iff.mp (orthogonal_of_padd_eq_some h)
    have hoadd : e (oadd a b) = e s :=
      (e.map_oadd horth).trans (oadd_eq_of_padd_eq_some h)
    exact (e.toEquiv.injective hoadd) ▸ padd_eq_some_oadd horth
  · exact e.toHom.map_padd

/-- An effect algebra isomorphism maps `padd a b` via `Option.map e`. -/
@[simp]
theorem map_padd_option (e : EffectAlgIso E₁ E₂) (a b : E₁) :
    padd (e a) (e b) = (padd a b).map e := by
  rcases h : padd a b with _ | s
  · simp only [Option.map_none]
    by_contra hne
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hne
    have hts : t = e (e.symm t) := (e.apply_symm_apply t).symm
    rw [hts] at ht
    have h' := (e.map_padd_eq_some_iff).mp ht
    rw [h] at h'; cases h'
  · simp only [Option.map_some]
    exact e.toHom.map_padd h

/-- An effect algebra isomorphism preserves and reflects `≤`. -/
@[simp]
theorem map_le_map_iff (e : EffectAlgIso E₁ E₂) {a b : E₁} : e a ≤ e b ↔ a ≤ b := by
  constructor
  · intro h
    have h' := e.symm.toHom.mono h
    simpa using h'
  · exact e.toHom.mono

/-- An effect algebra isomorphism commutes with `paddNSMul`. -/
@[simp]
theorem map_paddNSMul (e : EffectAlgIso E₁ E₂) (n : ℕ) (x : E₁) :
    paddNSMul n (e x) = (paddNSMul n x).map e := by
  induction n with
  | zero => simp [e.map_zero]
  | succ n ih =>
    rw [paddNSMul_succ, ih, paddNSMul_succ]
    rcases paddNSMul n x with _ | s
    · rfl
    · simp [e.map_padd_option]

/-- An effect algebra isomorphism preserves `isotropicIndex`. -/
@[simp]
theorem map_isotropicIndex (e : EffectAlgIso E₁ E₂) (x : E₁) :
    isotropicIndex (e x) = isotropicIndex x := by
  refine le_antisymm
    (ENat.forall_natCast_le_iff_le.mp fun n hn ↦ coe_le_isotropicIndex_iff.mpr ?_)
    (ENat.forall_natCast_le_iff_le.mp fun n hn ↦ coe_le_isotropicIndex_iff.mpr ?_)
  · have h := coe_le_isotropicIndex_iff.mp hn
    rwa [e.map_paddNSMul, Option.isSome_map] at h
  · rw [e.map_paddNSMul, Option.isSome_map]
    exact coe_le_isotropicIndex_iff.mp hn

/-- An effect algebra isomorphism preserves and reflects `IsEffectAtom`. -/
theorem map_isEffectAtom_iff (e : EffectAlgIso E₁ E₂) {a : E₁} :
    IsEffectAtom (e a) ↔ IsEffectAtom a := by
  simp only [isEffectAtom_iff]
  constructor
  · rintro ⟨hne, hmin⟩
    refine ⟨fun ha0 ↦ hne (by simp [ha0]), fun x hxa ↦ ?_⟩
    rcases hmin (e x) (e.map_le_map_iff.mpr hxa) with hex0 | hexa
    · exact Or.inl (e.toEquiv.injective (hex0.trans e.map_zero.symm))
    · exact Or.inr (e.toEquiv.injective hexa)
  · rintro ⟨hne, hmin⟩
    refine ⟨fun hea0 ↦ hne (e.toEquiv.injective (hea0.trans e.map_zero.symm)), fun y hyea ↦ ?_⟩
    have hy : e.symm y ≤ a := by
      have h1 : e (e.symm y) ≤ e a := by simpa using hyea
      exact e.map_le_map_iff.mp h1
    rcases hmin (e.symm y) hy with h0 | ha
    · left
      have := congrArg e h0
      simpa using this
    · right
      have := congrArg e ha
      simpa using this

end EffectAlgIso

end IsotropicAndIso

/-! ### 2. Binary and Indexed Product Effect Algebras -/

section Products

private lemma prod_bind_eq_some_iff {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂]
    (x y s : E₁ × E₂) :
    ((padd x.1 y.1).bind fun s₁ ↦ (padd x.2 y.2).map fun s₂ ↦ (s₁, s₂)) = some s ↔
      padd x.1 y.1 = some s.1 ∧ padd x.2 y.2 = some s.2 := by
  rcases padd x.1 y.1 with _ | s₁ <;> rcases padd x.2 y.2 with _ | s₂ <;> simp [Prod.ext_iff]

/-- Direct product effect algebra structure on `E₁ × E₂`. -/
noncomputable instance instProd {E₁ E₂ : Type*} [EffectAlgebra E₁] [EffectAlgebra E₂] :
    EffectAlgebra (E₁ × E₂) where
  toPartialOrder := inferInstance
  toZero := inferInstance
  toOne := inferInstance
  padd x y := (padd x.1 y.1).bind fun s₁ ↦ (padd x.2 y.2).map fun s₂ ↦ (s₁, s₂)
  padd_comm x y := by
    apply Option.ext; intro s
    rw [prod_bind_eq_some_iff, prod_bind_eq_some_iff, padd_comm x.1 y.1, padd_comm x.2 y.2]
  padd_assoc x y z := by
    apply Option.ext; intro s
    rw [Option.bind_eq_some_iff, Option.bind_eq_some_iff]
    simp_rw [prod_bind_eq_some_iff]
    have h1 := Option.ext_iff.mp (padd_assoc x.1 y.1 z.1) s.1
    have h2 := Option.ext_iff.mp (padd_assoc x.2 y.2 z.2) s.2
    rw [Option.bind_eq_some_iff, Option.bind_eq_some_iff] at h1 h2
    constructor
    · rintro ⟨⟨yz1, yz2⟩, ⟨hyz1, hyz2⟩, hx1, hx2⟩
      obtain ⟨xy1, hxy1, hxyz1⟩ := h1.mp ⟨yz1, hyz1, hx1⟩
      obtain ⟨xy2, hxy2, hxyz2⟩ := h2.mp ⟨yz2, hyz2, hx2⟩
      exact ⟨(xy1, xy2), ⟨hxy1, hxy2⟩, hxyz1, hxyz2⟩
    · rintro ⟨⟨xy1, xy2⟩, ⟨hxy1, hxy2⟩, hz1, hz2⟩
      obtain ⟨yz1, hyz1, hxyz1⟩ := h1.mpr ⟨xy1, hxy1, hz1⟩
      obtain ⟨yz2, hyz2, hxyz2⟩ := h2.mpr ⟨xy2, hxy2, hz2⟩
      exact ⟨(yz1, yz2), ⟨hyz1, hyz2⟩, hxyz1, hxyz2⟩
  existsUnique_padd_eq_one x := by
    refine ⟨(orthCompl x.1, orthCompl x.2), ?_, ?_⟩
    · exact (prod_bind_eq_some_iff x (orthCompl x.1, orthCompl x.2) 1).mpr
        ⟨padd_orthCompl x.1, padd_orthCompl x.2⟩
    · rintro ⟨y₁, y₂⟩ hy
      rw [prod_bind_eq_some_iff] at hy
      exact Prod.ext (eq_orthCompl_of_padd_eq_one hy.1) (eq_orthCompl_of_padd_eq_one hy.2)
  eq_zero_of_padd_one {x} hx := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hx
    rw [prod_bind_eq_some_iff] at hs
    exact Prod.ext (eq_zero_of_padd_one (Option.isSome_iff_exists.mpr ⟨s.1, hs.1⟩))
      (eq_zero_of_padd_one (Option.isSome_iff_exists.mpr ⟨s.2, hs.2⟩))
  le_iff_exists_padd {x y} := by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨r₁, hr₁⟩ := exists_padd_of_le h1
      obtain ⟨r₂, hr₂⟩ := exists_padd_of_le h2
      refine ⟨(r₁, r₂), ?_⟩
      rw [prod_bind_eq_some_iff]
      exact ⟨hr₁, hr₂⟩
    · rintro ⟨r, hr⟩
      rw [prod_bind_eq_some_iff] at hr
      exact ⟨le_of_padd_eq_some hr.1, le_of_padd_eq_some hr.2⟩

private lemma pi_ite_eq_some_iff {ι : Type*} {F : ι → Type*} [∀ i : ι, EffectAlgebra (F i)]
    (f g s : ∀ i : ι, F i) :
    @ite (Option (∀ i : ι, F i)) (∀ i : ι, Orthogonal (f i) (g i)) (Classical.propDecidable _)
      (some fun i ↦ oadd (f i) (g i)) none = some s ↔
      ∀ i : ι, padd (f i) (g i) = some (s i) := by
  split_ifs with ho
  · simp only [Option.some.injEq]
    constructor
    · intro hs i
      rw [← congrFun hs i]
      exact padd_eq_some_oadd (ho i)
    · intro hall
      funext i
      exact oadd_eq_of_padd_eq_some (hall i)
  · constructor
    · intro hs; cases hs
    · intro hall
      exact absurd (fun i ↦ orthogonal_of_padd_eq_some (hall i)) ho

/-- Indexed product effect algebra structure on `∀ i : ι, F i`. -/
noncomputable instance instPi {ι : Type*} {F : ι → Type*} [∀ i : ι, EffectAlgebra (F i)] :
    EffectAlgebra (∀ i : ι, F i) where
  toPartialOrder := inferInstance
  toZero := inferInstance
  toOne := inferInstance
  padd f g :=
    @ite (Option (∀ i : ι, F i)) (∀ i : ι, Orthogonal (f i) (g i)) (Classical.propDecidable _)
      (some fun i ↦ oadd (f i) (g i)) none
  padd_comm f g := by
    apply Option.ext; intro s
    rw [pi_ite_eq_some_iff, pi_ite_eq_some_iff]
    exact forall_congr' fun i ↦ by rw [padd_comm]
  padd_assoc f g k := by
    apply Option.ext; intro s
    rw [Option.bind_eq_some_iff, Option.bind_eq_some_iff]
    simp_rw [pi_ite_eq_some_iff]
    constructor
    · rintro ⟨yz, hyz, hf_yz⟩
      have hex : ∀ i : ι, ∃ xy_i : F i, padd (f i) (g i) = some xy_i ∧
          padd xy_i (k i) = some (s i) := by
        intro i
        have hi := Option.ext_iff.mp (padd_assoc (f i) (g i) (k i)) (s i)
        rw [Option.bind_eq_some_iff, Option.bind_eq_some_iff] at hi
        exact hi.mp ⟨yz i, hyz i, hf_yz i⟩
      choose xy hxy hxy_k using hex
      exact ⟨xy, hxy, hxy_k⟩
    · rintro ⟨xy, hxy, hxy_k⟩
      have hex : ∀ i : ι, ∃ yz_i : F i, padd (g i) (k i) = some yz_i ∧
          padd (f i) yz_i = some (s i) := by
        intro i
        have hi := Option.ext_iff.mp (padd_assoc (f i) (g i) (k i)) (s i)
        rw [Option.bind_eq_some_iff, Option.bind_eq_some_iff] at hi
        exact hi.mpr ⟨xy i, hxy i, hxy_k i⟩
      choose yz hyz hf_yz using hex
      exact ⟨yz, hyz, hf_yz⟩
  existsUnique_padd_eq_one f := by
    refine ⟨fun i ↦ orthCompl (f i), ?_, ?_⟩
    · dsimp only
      rw [pi_ite_eq_some_iff]
      exact fun i ↦ padd_orthCompl (f i)
    · intro g hg
      rw [pi_ite_eq_some_iff] at hg
      funext i
      exact eq_orthCompl_of_padd_eq_one (hg i)
  eq_zero_of_padd_one {f} hf := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hf
    rw [pi_ite_eq_some_iff] at hs
    funext i
    exact eq_zero_of_padd_one (Option.isSome_iff_exists.mpr ⟨s i, hs i⟩)
  le_iff_exists_padd {f g} := by
    constructor
    · intro hfg
      choose r hr using fun i ↦ exists_padd_of_le (hfg i)
      exact ⟨r, (pi_ite_eq_some_iff f r g).mpr hr⟩
    · rintro ⟨r, hr⟩ i
      exact le_of_padd_eq_some ((pi_ite_eq_some_iff f r g).mp hr i)

theorem padd_pi_eq_some_iff {ι : Type*} {F : ι → Type*} [∀ i : ι, EffectAlgebra (F i)]
    (f g s : ∀ i : ι, F i) :
    padd f g = some s ↔ ∀ i : ι, padd (f i) (g i) = some (s i) :=
  pi_ite_eq_some_iff f g s

end Products

/-! ### 3. Finite Chains and Simplicial Interval Effect Algebras -/

section ChainsAndSimplicial

/-- The finite Łukasiewicz chain $C_n := \{k \in \mathbb{N} \mid k \le n\}$. -/
@[ext]
structure Chain (n : ℕ) : Type where
  /-- Underlying integer coordinate in $\{0, \dots, n\}$. -/
  val : ℕ
  /-- Upper bound `val ≤ n`. -/
  le_bound : val ≤ n

namespace Chain

variable {n : ℕ}

instance instDecidableEq : DecidableEq (Chain n) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) Chain.ext_iff.symm

instance instPartialOrder : PartialOrder (Chain n) where
  le x y := x.val ≤ y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := Chain.ext (le_antisymm h1 h2)

instance instZero : Zero (Chain n) := ⟨⟨0, Nat.zero_le n⟩⟩

instance instOne : One (Chain n) := ⟨⟨n, le_rfl⟩⟩

@[simp] theorem zero_val : (0 : Chain n).val = 0 := by rfl

@[simp] theorem one_val : (1 : Chain n).val = n := by rfl

theorem le_def {x y : Chain n} : x ≤ y ↔ x.val ≤ y.val := by rfl

/-- Equivalence between `Chain n` and `Fin (n + 1)`. -/
@[expose]
def equivFin (n : ℕ) : Chain n ≃ Fin (n + 1) where
  toFun x := ⟨x.val, Nat.lt_succ_of_le x.le_bound⟩
  invFun i := ⟨i.val, Nat.le_of_lt_succ i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype : Fintype (Chain n) := Fintype.ofEquiv (Fin (n + 1)) (equivFin n).symm

@[simp]
theorem card_chain (n : ℕ) : Fintype.card (Chain n) = n + 1 := by
  rw [Fintype.card_congr (equivFin n), Fintype.card_fin]

private lemma chain_dite_eq_some_iff (x y s : Chain n) :
    (if h : x.val + y.val ≤ n then some (⟨x.val + y.val, h⟩ : Chain n) else none) = some s ↔
      x.val + y.val = s.val := by
  split_ifs with h
  · simp [Chain.ext_iff]
  · constructor
    · intro hs; cases hs
    · intro heq; exact absurd (heq ▸ s.le_bound) h

/-- Canonical effect algebra structure on `Chain n` with `x ⊕ y = x + y` when `x + y ≤ n`. -/
instance instEffectAlgebra : EffectAlgebra (Chain n) where
  toPartialOrder := instPartialOrder
  toZero := instZero
  toOne := instOne
  padd x y := if h : x.val + y.val ≤ n then some ⟨x.val + y.val, h⟩ else none
  padd_comm x y := by
    apply Option.ext; intro s
    rw [chain_dite_eq_some_iff, chain_dite_eq_some_iff, Nat.add_comm]
  padd_assoc x y z := by
    apply Option.ext; intro s
    rw [Option.bind_eq_some_iff, Option.bind_eq_some_iff]
    simp_rw [chain_dite_eq_some_iff]
    constructor
    · rintro ⟨yz, hyz, hxyz⟩
      have hxy : x.val + y.val ≤ n := by have := s.le_bound; omega
      exact ⟨⟨x.val + y.val, hxy⟩, rfl, by dsimp; omega⟩
    · rintro ⟨xy, hxy, hxyz⟩
      have hyz : y.val + z.val ≤ n := by have := s.le_bound; omega
      exact ⟨⟨y.val + z.val, hyz⟩, rfl, by dsimp; omega⟩
  existsUnique_padd_eq_one x := by
    refine ⟨⟨n - x.val, Nat.sub_le n x.val⟩, ?_, ?_⟩
    · exact (chain_dite_eq_some_iff x ⟨n - x.val, Nat.sub_le n x.val⟩ 1).mpr
        (Nat.add_sub_of_le x.le_bound)
    · intro y hy
      rw [chain_dite_eq_some_iff, one_val] at hy
      ext; dsimp; omega
  eq_zero_of_padd_one {x} hx := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hx
    rw [chain_dite_eq_some_iff, one_val] at hs
    have hbound := s.le_bound
    ext; rw [zero_val]; omega
  le_iff_exists_padd {x y} := by
    rw [le_def]
    constructor
    · intro hxy
      refine ⟨⟨y.val - x.val, le_trans (Nat.sub_le _ _) y.le_bound⟩, ?_⟩
      rw [chain_dite_eq_some_iff]
      exact Nat.add_sub_of_le hxy
    · rintro ⟨r, hr⟩
      rw [chain_dite_eq_some_iff] at hr
      omega

@[simp]
theorem padd_eq_some_iff {x y s : Chain n} :
    padd x y = some s ↔ x.val + y.val = s.val :=
  chain_dite_eq_some_iff x y s

@[simp]
theorem orthogonal_iff_add_le {x y : Chain n} :
    Orthogonal x y ↔ x.val + y.val ≤ n := by
  rw [orthogonal_iff_exists]
  exact ⟨fun ⟨s, hs⟩ ↦ (padd_eq_some_iff.mp hs) ▸ s.le_bound,
    fun h ↦ ⟨⟨x.val + y.val, h⟩, padd_eq_some_iff.mpr rfl⟩⟩

@[simp]
theorem orthCompl_val (x : Chain n) : (orthCompl x).val = n - x.val := by
  have h := padd_eq_some_iff.mp (padd_orthCompl x)
  rw [one_val] at h
  omega

@[simp]
theorem paddNSMul_eq_some_iff {k : ℕ} {x y : Chain n} :
    paddNSMul k x = some y ↔ k * x.val = y.val := by
  induction k generalizing y with
  | zero =>
    rw [paddNSMul_zero, Option.some.injEq, Nat.zero_mul]
    exact ⟨fun h ↦ by subst h; rfl, fun h ↦ Chain.ext (by rw [zero_val, h])⟩
  | succ k ih =>
    rw [paddNSMul_succ]
    constructor
    · intro h
      rcases hk : paddNSMul k x with _ | z
      · rw [hk] at h; cases h
      · rw [hk, Option.bind_some, padd_eq_some_iff] at h
        rw [Nat.add_one_mul, ih.mp hk, h]
    · intro h
      have hkz : k * x.val ≤ n := by
        have hi := h; rw [Nat.add_one_mul] at hi; have := y.le_bound; omega
      have hksome : paddNSMul k x = some ⟨k * x.val, hkz⟩ := ih.mpr rfl
      rw [hksome, Option.bind_some, padd_eq_some_iff]
      simpa [Nat.add_one_mul] using h

end Chain

/-- The simplicial interval $E_{\mathbf{u}} := \{x \in \mathbb{N}^r \mid \forall i,\, x_i \le u_i\}$
associated to a bound vector $\mathbf{u} : \mathrm{Fin}\, r \to \mathbb{N}$. -/
structure SimplicialInterval {r : ℕ} (u : Fin r → ℕ) : Type where
  /-- Coordinate function `Fin r → ℕ`. -/
  toFun : Fin r → ℕ
  /-- Coordinatewise upper bound `∀ i, toFun i ≤ u i`. -/
  le_bound : ∀ i : Fin r, toFun i ≤ u i

namespace SimplicialInterval

variable {r : ℕ} {u : Fin r → ℕ}

instance instFunLike : FunLike (SimplicialInterval u) (Fin r) ℕ where
  coe x := x.toFun
  coe_injective x y h := by cases x; cases y; congr

@[ext]
theorem ext {x y : SimplicialInterval u} (h : ∀ i : Fin r, x i = y i) : x = y :=
  DFunLike.ext x y h

@[simp]
theorem coe_mk (f : Fin r → ℕ) (hf : ∀ i : Fin r, f i ≤ u i) (i : Fin r) :
    (⟨f, hf⟩ : SimplicialInterval u) i = f i := by rfl

theorem apply_le_bound (x : SimplicialInterval u) (i : Fin r) : x i ≤ u i :=
  x.le_bound i

instance instDecidableEq : DecidableEq (SimplicialInterval u) :=
  fun x y ↦ decidable_of_iff (∀ i : Fin r, x i = y i) SimplicialInterval.ext_iff.symm

instance instPartialOrder : PartialOrder (SimplicialInterval u) where
  le x y := ∀ i : Fin r, x i ≤ y i
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 i := le_trans (h1 i) (h2 i)
  le_antisymm _ _ h1 h2 := ext fun i ↦ le_antisymm (h1 i) (h2 i)

instance instZero : Zero (SimplicialInterval u) := ⟨⟨0, fun _ ↦ Nat.zero_le _⟩⟩

instance instOne : One (SimplicialInterval u) := ⟨⟨u, fun _ ↦ le_rfl⟩⟩

@[simp] theorem zero_apply (i : Fin r) : (0 : SimplicialInterval u) i = 0 := by rfl

@[simp] theorem one_apply (i : Fin r) : (1 : SimplicialInterval u) i = u i := by rfl

theorem le_iff_forall {x y : SimplicialInterval u} :
    x ≤ y ↔ ∀ i : Fin r, x i ≤ y i := by rfl

/-- Coordinatewise equivalence between `SimplicialInterval u` and `∀ i : Fin r, Chain (u i)`. -/
@[expose]
def equivPiChain (u : Fin r → ℕ) : SimplicialInterval u ≃ ∀ i : Fin r, Chain (u i) where
  toFun x i := ⟨x i, x.le_bound i⟩
  invFun f := ⟨fun i ↦ (f i).val, fun i ↦ (f i).le_bound⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype (u : Fin r → ℕ) : Fintype (SimplicialInterval u) :=
  Fintype.ofEquiv (∀ i : Fin r, Chain (u i)) (equivPiChain u).symm

/-- Cardinality formula $|E_{\mathbf{u}}| = \prod_{i=1}^r (u_i + 1)$. -/
@[simp]
theorem card_simplicialInterval (u : Fin r → ℕ) :
    Fintype.card (SimplicialInterval u) = ∏ i : Fin r, (u i + 1) := by
  rw [Fintype.card_congr (equivPiChain u), Fintype.card_pi]
  simp [Chain.card_chain]

private lemma simp_dite_eq_some_iff (x y s : SimplicialInterval u) :
    (if h : ∀ i : Fin r, x i + y i ≤ u i
        then some (⟨fun i ↦ x i + y i, h⟩ : SimplicialInterval u) else none) = some s ↔
      ∀ i : Fin r, x i + y i = s i := by
  split_ifs with h
  · simp [SimplicialInterval.ext_iff]
  · constructor
    · intro hs; cases hs
    · intro heq; exact absurd (fun i ↦ (heq i) ▸ s.apply_le_bound i) h

/-- Canonical effect algebra structure on `SimplicialInterval u`: `x ⊕ y = x + y` whenever
`∀ i, x i + y i ≤ u i`, with orthosupplement `x' i = u i - x i` and top `u`. -/
instance instEffectAlgebra (u : Fin r → ℕ) : EffectAlgebra (SimplicialInterval u) where
  toPartialOrder := instPartialOrder
  toZero := instZero
  toOne := instOne
  padd x y := if h : ∀ i : Fin r, x i + y i ≤ u i then some ⟨fun i ↦ x i + y i, h⟩ else none
  padd_comm x y := by
    apply Option.ext; intro s
    rw [simp_dite_eq_some_iff, simp_dite_eq_some_iff]
    exact forall_congr' fun i ↦ by rw [Nat.add_comm]
  padd_assoc x y z := by
    apply Option.ext; intro s
    rw [Option.bind_eq_some_iff, Option.bind_eq_some_iff]
    simp_rw [simp_dite_eq_some_iff]
    constructor
    · rintro ⟨yz, hyz, hxyz⟩
      have hxy : ∀ i : Fin r, x i + y i ≤ u i := fun i ↦ by
        have := hyz i; have := hxyz i; have := s.apply_le_bound i; omega
      refine ⟨⟨fun i ↦ x i + y i, hxy⟩, fun _ ↦ rfl, fun i ↦ ?_⟩
      have := hyz i; have := hxyz i; simp only [coe_mk]; omega
    · rintro ⟨xy, hxy, hxyz⟩
      have hyz : ∀ i : Fin r, y i + z i ≤ u i := fun i ↦ by
        have := hxy i; have := hxyz i; have := s.apply_le_bound i; omega
      refine ⟨⟨fun i ↦ y i + z i, hyz⟩, fun _ ↦ rfl, fun i ↦ ?_⟩
      have := hxy i; have := hxyz i; simp only [coe_mk]; omega
  existsUnique_padd_eq_one x := by
    refine ⟨⟨fun i ↦ u i - x i, fun i ↦ Nat.sub_le _ _⟩, ?_, ?_⟩
    · exact (simp_dite_eq_some_iff x ⟨fun i ↦ u i - x i, fun i ↦ Nat.sub_le _ _⟩ 1).mpr
        fun i ↦ Nat.add_sub_of_le (x.apply_le_bound i)
    · intro y hy
      rw [simp_dite_eq_some_iff] at hy
      ext i
      have hi := hy i
      rw [one_apply] at hi
      simp only [coe_mk]; omega
  eq_zero_of_padd_one {x} hx := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hx
    rw [simp_dite_eq_some_iff] at hs
    ext i
    have hi := hs i
    have hsi := s.apply_le_bound i
    rw [one_apply] at hi
    rw [zero_apply]; omega
  le_iff_exists_padd {x y} := by
    rw [le_iff_forall]
    constructor
    · intro hxy
      refine ⟨⟨fun i ↦ y i - x i, fun i ↦ le_trans (Nat.sub_le _ _) (y.apply_le_bound i)⟩, ?_⟩
      rw [simp_dite_eq_some_iff]
      exact fun i ↦ Nat.add_sub_of_le (hxy i)
    · rintro ⟨c, hc⟩ i
      have hi := (simp_dite_eq_some_iff x c y).mp hc i
      omega

theorem padd_eq_some_iff {x y s : SimplicialInterval u} :
    padd x y = some s ↔ ∀ i : Fin r, x i + y i = s i :=
  simp_dite_eq_some_iff x y s

@[simp]
theorem orthogonal_iff_forall_add_le {x y : SimplicialInterval u} :
    Orthogonal x y ↔ ∀ i : Fin r, x i + y i ≤ u i := by
  rw [orthogonal_iff_exists]
  exact ⟨fun ⟨s, hs⟩ i ↦ (padd_eq_some_iff.mp hs i) ▸ s.apply_le_bound i,
    fun h ↦ ⟨⟨fun i ↦ x i + y i, h⟩, padd_eq_some_iff.mpr fun _ ↦ rfl⟩⟩

@[simp]
theorem oadd_apply_of_orthogonal {x y : SimplicialInterval u} (h : Orthogonal x y) (i : Fin r) :
    (oadd x y) i = x i + y i :=
  (padd_eq_some_iff.mp (padd_eq_some_oadd h) i).symm

@[simp]
theorem orthCompl_apply (x : SimplicialInterval u) (i : Fin r) :
    (orthCompl x) i = u i - x i := by
  have h := padd_eq_some_iff.mp (padd_orthCompl x) i
  rw [one_apply] at h
  omega

theorem paddNSMul_eq_some_iff {n : ℕ} {x y : SimplicialInterval u} :
    paddNSMul n x = some y ↔ ∀ i : Fin r, n * x i = y i := by
  induction n generalizing y with
  | zero =>
    rw [paddNSMul_zero, Option.some.injEq]
    simp only [Nat.zero_mul]
    exact ⟨fun h i ↦ by subst h; rfl, fun h ↦ ext fun i ↦ by rw [zero_apply, h i]⟩
  | succ n ih =>
    rw [paddNSMul_succ]
    constructor
    · intro h
      rcases hn : paddNSMul n x with _ | z
      · rw [hn] at h; cases h
      · rw [hn, Option.bind_some, padd_eq_some_iff] at h
        have hz := ih.mp hn
        intro i
        rw [Nat.add_one_mul, hz i, h i]
    · intro h
      have hnz : ∀ i : Fin r, n * x i ≤ u i := fun i ↦ by
        have hi := h i; rw [Nat.add_one_mul] at hi; have := y.apply_le_bound i; omega
      have hnsome : paddNSMul n x = some ⟨fun i ↦ n * x i, hnz⟩ := ih.mpr fun _ ↦ rfl
      rw [hnsome, Option.bind_some, padd_eq_some_iff]
      intro i
      simpa [Nat.add_one_mul] using h i

/-- Embedding of `SimplicialInterval u` as the order interval `[0, u] ⊆ ℤ^r`. -/
@[expose]
def toIntIcc (u : Fin r → ℕ) :
    SimplicialInterval u ≃ Set.Icc (0 : Fin r → ℤ) (fun i ↦ (u i : ℤ)) where
  toFun x := ⟨fun i ↦ (x i : ℤ),
    ⟨fun i ↦ Int.natCast_nonneg _, fun i ↦ Int.ofNat_le.mpr (x.apply_le_bound i)⟩⟩
  invFun z := ⟨fun i ↦ (z.val i).toNat, fun i ↦ by
    exact (Int.toNat_le).mpr (z.property.2 i)⟩
  left_inv x := ext fun i ↦ Int.toNat_natCast (x i)
  right_inv z := Subtype.ext <| funext fun i ↦ Int.toNat_of_nonneg (z.property.1 i)

end SimplicialInterval

/-- Canonical effect algebra isomorphism $E_{\mathbf{u}} \cong \prod_{i=1}^r C_{u_i}$. -/
@[expose]
def simplicialIntervalPiIso {r : ℕ} (u : Fin r → ℕ) :
    EffectAlgIso (SimplicialInterval u) (∀ i : Fin r, Chain (u i)) where
  toEquiv := SimplicialInterval.equivPiChain u
  map_one' := rfl
  map_orthogonal_iff' {x y} := by
    rw [SimplicialInterval.orthogonal_iff_forall_add_le, orthogonal_iff_exists]
    simp_rw [padd_pi_eq_some_iff, Chain.padd_eq_some_iff]
    exact ⟨fun ⟨s, hs⟩ i ↦ (hs i : x i + y i = (s i).val) ▸ (s i).le_bound,
      fun h ↦ ⟨fun i ↦ ⟨x i + y i, h i⟩, fun _ ↦ rfl⟩⟩
  map_oadd' {x y} hxy := by
    funext i
    apply Chain.ext
    have hpi : Orthogonal (SimplicialInterval.equivPiChain u x)
        (SimplicialInterval.equivPiChain u y) := by
      rw [orthogonal_iff_exists]
      refine ⟨fun j ↦ ⟨x j + y j, SimplicialInterval.orthogonal_iff_forall_add_le.mp hxy j⟩, ?_⟩
      rw [padd_pi_eq_some_iff]
      intro j
      exact Chain.padd_eq_some_iff.mpr rfl
    have hp := (padd_pi_eq_some_iff _ _ _).mp (padd_eq_some_oadd hpi) i
    rw [Chain.padd_eq_some_iff] at hp
    exact (SimplicialInterval.oadd_apply_of_orthogonal hxy i).trans hp

/-- Canonical single-coordinate isomorphism $E_{(n)} \cong C_n$. -/
@[expose]
def simplicialIntervalSingletonIso (n : ℕ) :
    EffectAlgIso (SimplicialInterval ![n]) (Chain n) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x 0, by simpa using x.apply_le_bound 0⟩
      invFun := fun k ↦ ⟨fun _ ↦ k.val, fun i ↦ by rw [Fin.eq_zero i]; simpa using k.le_bound⟩
      left_inv := fun x ↦ SimplicialInterval.ext fun i ↦ by rw [Fin.eq_zero i]; rfl
      right_inv := fun _ ↦ rfl }
  map_one' := rfl
  map_orthogonal_iff' {x y} := by
    rw [Chain.orthogonal_iff_add_le, SimplicialInterval.orthogonal_iff_forall_add_le]
    exact ⟨fun h i ↦ by rw [Fin.eq_zero i]; simpa using h, fun h ↦ by simpa using h 0⟩
  map_oadd' {x y} hxy := by
    apply Chain.ext
    have hc : Orthogonal (⟨x 0, by simpa using x.apply_le_bound 0⟩ : Chain n)
        ⟨y 0, by simpa using y.apply_le_bound 0⟩ :=
      Chain.orthogonal_iff_add_le.mpr
        (by simpa using SimplicialInterval.orthogonal_iff_forall_add_le.mp hxy 0)
    have hp := Chain.padd_eq_some_iff.mp (padd_eq_some_oadd hc)
    exact (SimplicialInterval.oadd_apply_of_orthogonal hxy 0).trans hp

end ChainsAndSimplicial

end EffectAlgebra

end PaperLib
