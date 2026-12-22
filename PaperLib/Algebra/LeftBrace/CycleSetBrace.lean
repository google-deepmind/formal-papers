module

public import PaperLib.Algebra.LeftBrace.CycleSetBridge
public import PaperLib.Algebra.NonAssociative.CycleSet.Multipermutation
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Logic.Relation

import Mathlib.Tactic.Abel

/-!
# Holomorph Construction and Structure Left Brace of a Cycle Set

This module develops two foundational constructions for left braces and non-degenerate cycle sets:

1. **Holomorph construction of left braces**: `LeftBrace.ofLambda` equips an additive commutative
   group $(A, +)$ and map $\lambda : A \to \mathrm{Aut}(A, +)$ (valued in
   `Multiplicative (AddAut A)`) satisfying $\lambda_0 = 1$ and the cocycle identity
   $\lambda_{a + \lambda_a(b)} = \lambda_a \circ \lambda_b$ with a `LeftBrace` structure
   $a \cdot b = a + \lambda_a(b)$, together with the generator verification criterion
   `LeftBrace.lambda_cocycle_of_generators`.
2. **Structure left brace $G(X)$**: for any non-degenerate cycle set $(X, \cdot)$ of arbitrary
   cardinality, we construct the canonical structure left brace
   `YangBaxter.CycleSet.StructureBrace` on the free abelian group $\mathbb{Z}^{(X)}$ (via the
   inductive $\lambda$-cocycle on $\mathbb{N}^{(X)}$, right commutation, and right Ore fractions),
   prove its universal property `YangBaxter.CycleSet.StructureBrace.liftToLeftBrace`, identify
   its socle as the kernel of the canonical permutation representation
   `YangBaxter.CycleSet.StructureBrace.toPerm`, and show that its image is the associated
   permutation group $\mathcal{G}(X)$.

## Main declarations

- `LeftBrace.ofLambda`, `LeftBrace.lambda_cocycle_of_generators`: holomorph construction of a left
  brace and its generator verification criterion.
- `YangBaxter.CycleSet.StructureBrace`, `YangBaxter.CycleSet.StructureBrace.single`,
  `YangBaxter.CycleSet.StructureBrace.instLeftBrace`,
  `YangBaxter.CycleSet.StructureBrace.toPerm`,
  `YangBaxter.CycleSet.StructureBrace.mem_socle_iff`,
  `YangBaxter.CycleSet.StructureBrace.range_toPerm`,
  `YangBaxter.CycleSet.StructureBrace.liftToLeftBrace`: the structure left brace $G(X)$ on
  $\mathbb{Z}^{(X)}$, its permutation representation, socle characterization, and universal
  property.
-/

public section

open scoped LeftBrace

/-! ### Holomorph Construction of Left Braces -/

namespace LeftBrace

section OfLambda

variable {A : Type*} [AddCommGroup A]

/-- If $\lambda : A \to \mathrm{Aut}(A, +)$ satisfies $\lambda_0 = 1$ and the cocycle identity
$\lambda_{a + \lambda_a(t)} = \lambda_a \circ \lambda_t$ for every $t \in T$, where $T$ generates
$A$ from $0$ under right-multiplication $x \mapsto x + \lambda_x(t)$, then the cocycle identity
holds for all $a, b \in A$. -/
theorem lambda_cocycle_of_generators (lam : A → Multiplicative (AddAut A)) (hzero : lam 0 = 1)
    (T : Set A) (hT : ∀ a : A, ∀ t ∈ T, lam (a + lam a t) = lam a * lam t)
    (hgen : ∀ b : A,
      Relation.ReflTransGen (fun x y : A ↦ ∃ t ∈ T, y = x + lam x t) 0 b) :
    ∀ a b : A, lam (a + lam a b) = lam a * lam b := by
  have hmain : ∀ b : A, ∀ a : A, lam (a + lam a b) = lam a * lam b := by
    intro b
    induction hgen b with
    | refl =>
      intro a
      simp [hzero]
    | @tail c d _ hcd ih =>
      intro a
      rcases hcd with ⟨t, ht, rfl⟩
      have hassoc : a + lam a (c + lam c t) = (a + lam a c) + lam (a + lam a c) t := by
        rw [map_add, ← add_assoc, ih a]
        rfl
      rw [hassoc, hT (a + lam a c) t ht, ih a, mul_assoc, ← hT c t ht]
  exact fun a b ↦ hmain b a

/-- Construct a `LeftBrace` on an additive commutative group $(A, +)$ from a family of additive
automorphisms $\lambda : A \to \mathrm{Aut}(A, +)$ satisfying $\lambda_0 = 1$ and the cocycle
identity $\lambda_{a + \lambda_a(b)} = \lambda_a \circ \lambda_b$. The circle multiplication is
$a \cdot b = a + \lambda_a(b)$. -/
@[expose, instance_reducible]
def ofLambda (lam : A → Multiplicative (AddAut A)) (hzero : lam 0 = 1)
    (hmul : ∀ a b : A, lam (a + lam a b) = lam a * lam b) : LeftBrace A where
  one := 0
  mul a b := a + lam a b
  inv a := -((lam a)⁻¹ a)
  mul_assoc a b c := by
    change (a + lam a b) + lam (a + lam a b) c = a + lam a (b + lam b c)
    rw [hmul a b, map_add, add_assoc]
    rfl
  one_mul a := by
    change 0 + lam 0 a = a
    rw [hzero, zero_add]
    rfl
  mul_one a := by
    change a + lam a 0 = a
    rw [map_zero, add_zero]
  inv_mul_cancel a := by
    change -((lam a)⁻¹ a) + lam (-((lam a)⁻¹ a)) a = 0
    have hmul_inv : a + lam a (-((lam a)⁻¹ a)) = 0 := by
      rw [map_neg]
      have hcancel : lam a ((lam a)⁻¹ a) = a := (lam a).toAdd.apply_symm_apply a
      rw [hcancel, add_neg_cancel]
    have hlam_inv : lam (-((lam a)⁻¹ a)) = (lam a)⁻¹ := by
      have h := hmul a (-((lam a)⁻¹ a))
      rw [hmul_inv, hzero] at h
      exact eq_inv_of_mul_eq_one_right h.symm
    rw [hlam_inv, neg_add_cancel]
  mul_add_add_self a b c := by
    change a + lam a (b + c) + a = (a + lam a b) + (a + lam a c)
    rw [map_add]
    abel

/-- Multiplicative operation of `LeftBrace.ofLambda`. -/
@[simp]
theorem ofLambda_mul (lam : A → Multiplicative (AddAut A)) (hzero : lam 0 = 1)
    (hmul : ∀ a b : A, lam (a + lam a b) = lam a * lam b) (a b : A) :
    @HMul.hMul A A A (@instHMul A (ofLambda lam hzero hmul).toMul) a b = a + lam a b :=
  rfl

/-- Multiplicative inverse of `LeftBrace.ofLambda`. -/
@[simp]
theorem ofLambda_inv (lam : A → Multiplicative (AddAut A)) (hzero : lam 0 = 1)
    (hmul : ∀ a b : A, lam (a + lam a b) = lam a * lam b) (a : A) :
    @Inv.inv A (ofLambda lam hzero hmul).toInv a = -((lam a)⁻¹ a) :=
  rfl

/-- The $\lambda$-action of `LeftBrace.ofLambda` recovers `lam`. -/
theorem ofLambda_lambda_apply (lam : A → Multiplicative (AddAut A)) (hzero : lam 0 = 1)
    (hmul : ∀ a b : A, lam (a + lam a b) = lam a * lam b) (a b : A) :
    @LeftBrace.lambda A (ofLambda lam hzero hmul) a b = lam a b := by
  let _ : LeftBrace A := ofLambda lam hzero hmul
  change -a + (a + lam a b) = lam a b
  exact neg_add_cancel_left a (lam a b)

end OfLambda

end LeftBrace

/-! ### Structure Left Brace of a Non-Degenerate Cycle Set -/

namespace YangBaxter.CycleSet

section StructureBraceHelpers

variable {X : Type*}

private lemma perm_symm_eq_inv (f : Equiv.Perm X) : f.symm = f⁻¹ := rfl

private noncomputable def act {M : Type*} [AddCommMonoid M]
    (f : Equiv.Perm X) (a : X →₀ M) : X →₀ M :=
  a.mapDomain f

private lemma act_zero {M : Type*} [AddCommMonoid M] (f : Equiv.Perm X) :
    act f (0 : X →₀ M) = 0 :=
  Finsupp.mapDomain_zero

private lemma act_single {M : Type*} [AddCommMonoid M] (f : Equiv.Perm X) (x : X) (m : M) :
    act f (Finsupp.single x m) = Finsupp.single (f x) m :=
  Finsupp.mapDomain_single

private lemma act_add {M : Type*} [AddCommMonoid M] (f : Equiv.Perm X) (a b : X →₀ M) :
    act f (a + b) = act f a + act f b :=
  Finsupp.mapDomain_add

private lemma act_one {M : Type*} [AddCommMonoid M] (a : X →₀ M) :
    act (1 : Equiv.Perm X) a = a :=
  Finsupp.mapDomain_id

private lemma act_comp {M : Type*} [AddCommMonoid M]
    (f g : Equiv.Perm X) (a : X →₀ M) :
    act f (act g a) = act (f * g) a := by
  rw [act, act, act, ← Finsupp.mapDomain_comp]
  rfl

private lemma act_injective {M : Type*} [AddCommMonoid M] (f : Equiv.Perm X) :
    Function.Injective (act (M := M) f) :=
  Finsupp.mapDomain_injective f.injective

private lemma act_inv_cancel {M : Type*} [AddCommMonoid M] (f : Equiv.Perm X) (a : X →₀ M) :
    act f⁻¹ (act f a) = a := by
  rw [act_comp, inv_mul_cancel, act_one]

private lemma act_cancel_inv {M : Type*} [AddCommMonoid M] (f : Equiv.Perm X) (a : X →₀ M) :
    act f (act f⁻¹ a) = a := by
  rw [act_comp, mul_inv_cancel, act_one]

private lemma act_neg {M : Type*} [AddCommGroup M] (f : Equiv.Perm X) (a : X →₀ M) :
    act f (-a) = -(act f a) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← act_add, neg_add_cancel, act_zero]

private lemma act_sub {M : Type*} [AddCommGroup M] (f : Equiv.Perm X) (a b : X →₀ M) :
    act f (a - b) = act f a - act f b := by
  rw [sub_eq_add_neg, act_add, act_neg, ← sub_eq_add_neg]

private lemma act_apply {M : Type*} [AddCommMonoid M] (f : Equiv.Perm X) (a : X →₀ M) (x : X) :
    act f a x = a (f⁻¹ x) := by
  classical
  induction a using Finsupp.induction with
  | zero => simp [act_zero]
  | single_add y m v _ _ ih =>
    rw [act_add, act_single, add_apply, add_apply, ih]
    congr 1
    simp only [Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      exact h2 (by rw [h1]; exact Equiv.symm_apply_apply f y)
    · exfalso
      exact h1 (by rw [← h2]; exact (Equiv.apply_symm_apply f x).symm)
    · rfl

private def natWeight (a : X →₀ ℕ) : ℕ := a.sum fun _ n ↦ n

private lemma natWeight_zero : natWeight (0 : X →₀ ℕ) = 0 := by
  simp [natWeight]

private lemma natWeight_single (x : X) : natWeight (Finsupp.single x (1 : ℕ)) = 1 := by
  simp [natWeight]

private lemma natWeight_add (a b : X →₀ ℕ) : natWeight (a + b) = natWeight a + natWeight b := by
  simp only [natWeight]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma natWeight_act (f : Equiv.Perm X) (a : X →₀ ℕ) :
    natWeight (act f a) = natWeight a := by
  simp only [natWeight, act]
  exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma natWeight_eq_zero_iff (a : X →₀ ℕ) : natWeight a = 0 ↔ a = 0 := by
  constructor
  · intro h
    ext x
    by_contra hx
    have hmem : x ∈ a.support := Finsupp.mem_support_iff.mpr hx
    have hpos : 0 < a x := Nat.pos_of_ne_zero hx
    have hle : a x ≤ natWeight a :=
      Finset.single_le_sum (f := fun y ↦ a y) (fun _ _ ↦ Nat.zero_le _) hmem
    omega
  · rintro rfl
    exact natWeight_zero

private lemma single_le_of_mem_support {a : X →₀ ℕ} {x : X} (hx : x ∈ a.support) :
    Finsupp.single x 1 ≤ a := by
  rw [Finsupp.single_le_iff]
  exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hx)

private lemma tsub_single_add_single {a : X →₀ ℕ} {x : X} (hx : x ∈ a.support) :
    a - Finsupp.single x 1 + Finsupp.single x 1 = a :=
  tsub_add_cancel_of_le (single_le_of_mem_support hx)

private lemma natWeight_tsub_single_lt {a : X →₀ ℕ} {x : X} (hx : x ∈ a.support) :
    natWeight (a - Finsupp.single x 1) < natWeight a := by
  have h := congrArg natWeight (tsub_single_add_single hx)
  rw [natWeight_add, natWeight_single] at h
  omega

private lemma tsub_single_eq_add_single {a : X →₀ ℕ} {x y : X}
    (_ : x ∈ a.support) (hy : y ∈ a.support) (hxy : x ≠ y) :
    a - Finsupp.single x 1 =
      (a - Finsupp.single x 1 - Finsupp.single y 1) + Finsupp.single y 1 := by
  classical
  ext z
  simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_apply]
  have hy' : 1 ≤ a y := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy)
  by_cases hzx : x = z
  · subst hzx
    simp [hxy]
  · by_cases hzy : y = z
    · subst hzy
      simp [Ne.symm hzx]
      omega
    · simp [Ne.symm hzx, Ne.symm hzy]

private lemma tsub_single_comm (a : X →₀ ℕ) (x y : X) :
    a - Finsupp.single x 1 - Finsupp.single y 1 =
      a - Finsupp.single y 1 - Finsupp.single x 1 := by
  classical
  ext z
  simp only [Finsupp.tsub_apply]
  omega

private noncomputable def castZ (a : X →₀ ℕ) : X →₀ ℤ :=
  a.mapRange (Nat.cast : ℕ → ℤ) rfl

private lemma castZ_zero : castZ (0 : X →₀ ℕ) = 0 := by
  ext x
  simp [castZ]

private lemma castZ_single (x : X) : castZ (Finsupp.single x 1) = Finsupp.single x 1 := by
  ext y
  classical
  simp [castZ, Finsupp.single_apply]

private lemma castZ_add (a b : X →₀ ℕ) : castZ (a + b) = castZ a + castZ b := by
  ext x
  simp [castZ]

private lemma castZ_injective : Function.Injective (castZ (X := X)) := by
  intro a b h
  ext x
  have hx := congrArg (fun f : X →₀ ℤ ↦ f x) h
  simpa [castZ] using hx

private lemma castZ_act (f : Equiv.Perm X) (a : X →₀ ℕ) :
    castZ (act f a) = act f (castZ a) := by
  ext x
  rw [act_apply]
  change ((act f a x : ℕ) : ℤ) = ((a (f⁻¹ x) : ℕ) : ℤ)
  rw [act_apply]

section WithCycleSet

variable [CycleSet X]

private noncomputable def phiNat (a : X →₀ ℕ) : Equiv.Perm X :=
  if h : a.support.Nonempty then
    let x := h.choose
    (sigma x)⁻¹ * phiNat (act (sigma x) (a - Finsupp.single x 1))
  else
    1
termination_by natWeight a
decreasing_by
  rw [natWeight_act]
  exact natWeight_tsub_single_lt h.choose_spec

private lemma phiNat_zero : phiNat (0 : X →₀ ℕ) = 1 := by
  rw [phiNat]
  simp

private lemma sigma_cycle_perm (x y : X) :
    sigma (sigma x y) * sigma x = sigma (sigma y x) * sigma y := by
  ext z
  exact cycle_eq x y z

private lemma sigma_inv_cycle_perm (x y : X) :
    (sigma x)⁻¹ * (sigma (sigma x y))⁻¹ = (sigma y)⁻¹ * (sigma (sigma y x))⁻¹ := by
  have h := congrArg Inv.inv (sigma_cycle_perm x y)
  simpa [mul_inv_rev] using h

private lemma phiNat_eq_of_mem_support :
    ∀ (n : ℕ) (a : X →₀ ℕ), natWeight a ≤ n → ∀ {x : X}, x ∈ a.support →
      phiNat a = (sigma x)⁻¹ * phiNat (act (sigma x) (a - Finsupp.single x 1)) := by
  intro n
  induction n with
  | zero =>
    intro a ha x hx
    have h0 : a = 0 := (natWeight_eq_zero_iff a).mp (Nat.eq_zero_of_le_zero ha)
    subst h0
    simp at hx
  | succ n ih =>
    intro a ha x hx
    have hne : a.support.Nonempty := ⟨x, hx⟩
    rw [phiNat]
    simp only [hne, ↓reduceDIte]
    set y := hne.choose
    have hy : y ∈ a.support := hne.choose_spec
    by_cases hxy : x = y
    · subst hxy
      rfl
    · set c := a - Finsupp.single x 1 - Finsupp.single y 1
      have hax : a - Finsupp.single x 1 = c + Finsupp.single y 1 :=
        tsub_single_eq_add_single hx hy hxy
      have hay : a - Finsupp.single y 1 = c + Finsupp.single x 1 := by
        have h := tsub_single_eq_add_single hy hx (Ne.symm hxy)
        rwa [tsub_single_comm a y x] at h
      have hwx : natWeight (act (sigma x) (a - Finsupp.single x 1)) ≤ n := by
        rw [natWeight_act]
        have hlt := natWeight_tsub_single_lt hx
        omega
      have hwy : natWeight (act (sigma y) (a - Finsupp.single y 1)) ≤ n := by
        rw [natWeight_act]
        have hlt := natWeight_tsub_single_lt hy
        omega
      have hmx : act (sigma x) (a - Finsupp.single x 1) =
          act (sigma x) c + Finsupp.single (sigma x y) 1 := by
        rw [hax, act_add, act_single]
      have hmy : act (sigma y) (a - Finsupp.single y 1) =
          act (sigma y) c + Finsupp.single (sigma y x) 1 := by
        rw [hay, act_add, act_single]
      have hmemx : sigma x y ∈ (act (sigma x) (a - Finsupp.single x 1)).support := by
        rw [hmx, Finsupp.mem_support_iff, add_apply, Finsupp.single_eq_same]
        omega
      have hmemy : sigma y x ∈ (act (sigma y) (a - Finsupp.single y 1)).support := by
        rw [hmy, Finsupp.mem_support_iff, add_apply, Finsupp.single_eq_same]
        omega
      have hstepx := ih _ hwx hmemx
      have hstepy := ih _ hwy hmemy
      rw [hmx, add_tsub_cancel_right] at hstepx
      rw [hmy, add_tsub_cancel_right] at hstepy
      rw [hmx, hmy, hstepy, hstepx, ← mul_assoc, ← mul_assoc, act_comp, act_comp,
        sigma_cycle_perm y x, sigma_inv_cycle_perm y x]

private lemma phiNat_apply_of_mem_support {a : X →₀ ℕ} {x : X} (hx : x ∈ a.support) :
    phiNat a = (sigma x)⁻¹ * phiNat (act (sigma x) (a - Finsupp.single x 1)) :=
  phiNat_eq_of_mem_support (natWeight a) a le_rfl hx

private lemma phiNat_single (x : X) : phiNat (Finsupp.single x 1) = (sigma x)⁻¹ := by
  have hx : x ∈ (Finsupp.single x (1 : ℕ)).support := by simp
  rw [phiNat_apply_of_mem_support hx, tsub_self, act_zero, phiNat_zero, mul_one]

private noncomputable def natMul (a b : X →₀ ℕ) : X →₀ ℕ :=
  a + act (phiNat a) b

private lemma natWeight_natMul (a b : X →₀ ℕ) :
    natWeight (natMul a b) = natWeight a + natWeight b := by
  rw [natMul, natWeight_add, natWeight_act]

private lemma natMul_zero (a : X →₀ ℕ) : natMul a 0 = a := by
  rw [natMul, act_zero, add_zero]

private lemma zero_natMul (a : X →₀ ℕ) : natMul 0 a = a := by
  rw [natMul, phiNat_zero, act_one, zero_add]

private lemma phiNat_natMul :
    ∀ (n : ℕ) (a b : X →₀ ℕ), natWeight a ≤ n → phiNat (natMul a b) = phiNat a * phiNat b := by
  intro n
  induction n with
  | zero =>
    intro a b ha
    have h0 : a = 0 := (natWeight_eq_zero_iff a).mp (Nat.eq_zero_of_le_zero ha)
    subst h0
    simp [zero_natMul, phiNat_zero]
  | succ n ih =>
    intro a b ha
    by_cases h0 : a = 0
    · subst h0
      simp [zero_natMul, phiNat_zero]
    · rcases Finsupp.support_nonempty_iff.mpr h0 with ⟨x, hx⟩
      have hx' : x ∈ (natMul a b).support := by
        rw [natMul, Finsupp.mem_support_iff, add_apply]
        have hpos : 0 < a x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
        omega
      have hsub : natMul a b - Finsupp.single x 1 =
          (a - Finsupp.single x 1) + act (phiNat a) b := by
        rw [natMul]
        exact (tsub_add_eq_add_tsub (single_le_of_mem_support hx)).symm
      set a' := act (sigma x) (a - Finsupp.single x 1)
      have hphi : phiNat a = (sigma x)⁻¹ * phiNat a' := phiNat_apply_of_mem_support hx
      have hmul_phi : sigma x * phiNat a = phiNat a' := by
        rw [hphi, ← mul_assoc, mul_inv_cancel, one_mul]
      have hwa' : natWeight a' ≤ n := by
        rw [natWeight_act]
        have hlt := natWeight_tsub_single_lt hx
        omega
      rw [phiNat_apply_of_mem_support hx', hsub, act_add, act_comp, hmul_phi]
      change (sigma x)⁻¹ * phiNat (natMul a' b) = phiNat a * phiNat b
      rw [ih a' b hwa', ← mul_assoc, ← hphi]

private lemma phiNat_natMul' (a b : X →₀ ℕ) :
    phiNat (natMul a b) = phiNat a * phiNat b :=
  phiNat_natMul (natWeight a) a b le_rfl

private lemma natMul_assoc (a b c : X →₀ ℕ) :
    natMul (natMul a b) c = natMul a (natMul b c) := by
  calc
    natMul (natMul a b) c = natMul a b + act (phiNat (natMul a b)) c := rfl
    _ = (a + act (phiNat a) b) + act (phiNat a * phiNat b) c := by
        rw [phiNat_natMul', natMul]
    _ = a + (act (phiNat a) b + act (phiNat a) (act (phiNat b) c)) := by
        rw [← act_comp, add_assoc]
    _ = a + act (phiNat a) (b + act (phiNat b) c) := by rw [← act_add]
    _ = natMul a (natMul b c) := rfl

private lemma single_natMul_tsub {a : X →₀ ℕ} {x : X} (hx : x ∈ a.support) :
    natMul (Finsupp.single x 1) (act (sigma x) (a - Finsupp.single x 1)) = a := by
  rw [natMul, phiNat_single, act_inv_cancel, add_comm, tsub_single_add_single hx]

private noncomputable def natT (a : X →₀ ℕ) : X →₀ ℕ :=
  act (phiNat a)⁻¹ a

private lemma natWeight_natT (a : X →₀ ℕ) : natWeight (natT a) = natWeight a :=
  natWeight_act _ _

private lemma natT_single (x : X) :
    natT (Finsupp.single x 1) = Finsupp.single (sqMap X x) 1 := by
  rw [natT, phiNat_single, inv_inv, act_single, sqMap_apply]

private lemma natT_natMul (a b : X →₀ ℕ) :
    natT (natMul a b) = natT b + act (phiNat b)⁻¹ (natT a) := by
  have h1 : act ((phiNat b)⁻¹ * (phiNat a)⁻¹) a = act (phiNat b)⁻¹ (natT a) :=
    (act_comp _ _ _).symm
  have h2 : act ((phiNat b)⁻¹ * (phiNat a)⁻¹) (act (phiNat a) b) = natT b := by
    rw [act_comp, mul_assoc, inv_mul_cancel, mul_one]
    rfl
  calc
    natT (natMul a b) = act (phiNat (natMul a b))⁻¹ (natMul a b) := rfl
    _ = act ((phiNat b)⁻¹ * (phiNat a)⁻¹) (a + act (phiNat a) b) := by
        rw [phiNat_natMul', mul_inv_rev, natMul]
    _ = act ((phiNat b)⁻¹ * (phiNat a)⁻¹) a +
          act ((phiNat b)⁻¹ * (phiNat a)⁻¹) (act (phiNat a) b) := act_add _ _ _
    _ = act (phiNat b)⁻¹ (natT a) + natT b := by rw [h1, h2]
    _ = natT b + act (phiNat b)⁻¹ (natT a) := add_comm _ _

private lemma right_comm_single_single (y w : X) :
    ∃ (v x : X),
      natMul (Finsupp.single y 1) (Finsupp.single w 1) =
        natMul (Finsupp.single v 1) (Finsupp.single x 1) ∧
      sigma w (sqMap X y) = sqMap X x := by
  refine ⟨(sigma y)⁻¹ w, sigma ((sigma y)⁻¹ w) y, ?_, ?_⟩
  · simp only [natMul, phiNat_single, act_single]
    change Finsupp.single y 1 + Finsupp.single ((sigma y).symm w) 1 =
      Finsupp.single ((sigma y).symm w) 1 +
        Finsupp.single ((sigma ((sigma y).symm w)).symm (sigma ((sigma y).symm w) y)) 1
    rw [Equiv.symm_apply_apply, add_comm]
  · set v := (sigma y)⁻¹ w
    have hw : sigma y v = w := Equiv.apply_symm_apply (sigma y) w
    rw [sqMap_apply, sqMap_apply, ← hw]
    exact (cycle_eq v y y).symm

private lemma right_comm_single :
    ∀ (n : ℕ) (y : X) (u : X →₀ ℕ), natWeight u ≤ n →
      ∃ (c : X →₀ ℕ) (x : X),
        natMul (Finsupp.single y 1) u = natMul c (Finsupp.single x 1) ∧
        (phiNat u)⁻¹ (sqMap X y) = sqMap X x := by
  intro n
  induction n with
  | zero =>
    intro y u hu
    have h0 : u = 0 := (natWeight_eq_zero_iff u).mp (Nat.eq_zero_of_le_zero hu)
    subst h0
    refine ⟨0, y, ?_, ?_⟩
    · simp [natMul_zero, zero_natMul]
    · simp [phiNat_zero]
  | succ n ih =>
    intro y u hu
    by_cases h0 : u = 0
    · subst h0
      refine ⟨0, y, ?_, ?_⟩
      · simp [natMul_zero, zero_natMul]
      · simp [phiNat_zero]
    · rcases Finsupp.support_nonempty_iff.mpr h0 with ⟨w, hw⟩
      set u' := act (sigma w) (u - Finsupp.single w 1)
      have hu_eq : natMul (Finsupp.single w 1) u' = u := single_natMul_tsub hw
      have hwu' : natWeight u' ≤ n := by
        rw [natWeight_act]
        have hlt := natWeight_tsub_single_lt hw
        omega
      rcases right_comm_single_single y w with ⟨v, x₁, hstep1, hsq1⟩
      rcases ih x₁ u' hwu' with ⟨c', x, hstep2, hsq2⟩
      refine ⟨natMul (Finsupp.single v 1) c', x, ?_, ?_⟩
      · calc
          natMul (Finsupp.single y 1) u
            = natMul (Finsupp.single y 1) (natMul (Finsupp.single w 1) u') := by rw [hu_eq]
          _ = natMul (natMul (Finsupp.single y 1) (Finsupp.single w 1)) u' :=
              (natMul_assoc _ _ _).symm
          _ = natMul (natMul (Finsupp.single v 1) (Finsupp.single x₁ 1)) u' := by rw [hstep1]
          _ = natMul (Finsupp.single v 1) (natMul (Finsupp.single x₁ 1) u') := natMul_assoc _ _ _
          _ = natMul (Finsupp.single v 1) (natMul c' (Finsupp.single x 1)) := by rw [hstep2]
          _ = natMul (natMul (Finsupp.single v 1) c') (Finsupp.single x 1) :=
              (natMul_assoc _ _ _).symm
      · rw [← hu_eq, phiNat_natMul', phiNat_single, mul_inv_rev, inv_inv]
        change (phiNat u')⁻¹ (sigma w (sqMap X y)) = sqMap X x
        rw [hsq1, hsq2]

private lemma right_factor_of_mem_natT :
    ∀ (n : ℕ) (u : X →₀ ℕ), natWeight u ≤ n → ∀ {z : X}, z ∈ (natT u).support →
      ∃ (c : X →₀ ℕ) (x : X), sqMap X x = z ∧ natMul c (Finsupp.single x 1) = u := by
  intro n
  induction n with
  | zero =>
    intro u hu z hz
    have h0 : u = 0 := (natWeight_eq_zero_iff u).mp (Nat.eq_zero_of_le_zero hu)
    subst h0
    simp [natT, act_zero] at hz
  | succ n ih =>
    intro u hu z hz
    have hne : u.support.Nonempty := by
      by_contra h
      have h0 : u = 0 := by
        rw [← Finsupp.support_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.mp h
      subst h0
      simp [natT, act_zero] at hz
    rcases hne with ⟨y, hy⟩
    set u' := act (sigma y) (u - Finsupp.single y 1)
    have hu_eq : natMul (Finsupp.single y 1) u' = u := single_natMul_tsub hy
    have hwu' : natWeight u' ≤ n := by
      rw [natWeight_act]
      have hlt := natWeight_tsub_single_lt hy
      omega
    have hTu : natT u = natT u' + Finsupp.single ((phiNat u')⁻¹ (sqMap X y)) 1 := by
      rw [← hu_eq, natT_natMul, natT_single, act_single]
    rw [hTu, Finsupp.mem_support_iff, add_apply] at hz
    by_cases hz' : z ∈ (natT u').support
    · rcases ih u' hwu' hz' with ⟨c', x, hsq, hfac⟩
      refine ⟨natMul (Finsupp.single y 1) c', x, hsq, ?_⟩
      rw [natMul_assoc, hfac, hu_eq]
    · have hz0 : natT u' z = 0 := Finsupp.notMem_support_iff.mp hz'
      rw [hz0, zero_add] at hz
      have hzeq : (phiNat u')⁻¹ (sqMap X y) = z := by
        classical
        exact Eq.symm (by simpa [Finsupp.single_apply] using hz)
      rcases right_comm_single (natWeight u') y u' le_rfl with ⟨c, x, hcomm, hsqx⟩
      refine ⟨c, x, hsqx.symm.trans hzeq, hcomm.symm.trans hu_eq⟩

private lemma natT_injective [IsNondegenerate X] :
    ∀ (n : ℕ) (a b : X →₀ ℕ), natWeight a ≤ n → natT a = natT b → a = b := by
  intro n
  induction n with
  | zero =>
    intro a b ha hab
    have ha0 : a = 0 := (natWeight_eq_zero_iff a).mp (Nat.eq_zero_of_le_zero ha)
    have hb0 : natWeight b = 0 := by
      have hw := congrArg natWeight hab
      rw [natWeight_natT, natWeight_natT, ha0, natWeight_zero] at hw
      exact hw.symm
    exact ha0.trans ((natWeight_eq_zero_iff b).mp hb0).symm
  | succ n ih =>
    intro a b ha hab
    by_cases ha0 : a = 0
    · have hb0 : natWeight b = 0 := by
        have hw := congrArg natWeight hab
        rw [natWeight_natT, natWeight_natT, ha0, natWeight_zero] at hw
        exact hw.symm
      exact ha0.trans ((natWeight_eq_zero_iff b).mp hb0).symm
    · have hne : (natT a).support.Nonempty := by
        rw [Finsupp.support_nonempty_iff]
        intro h0
        have hw : natWeight a = 0 := by
          rw [← natWeight_natT a, h0, natWeight_zero]
        exact ha0 ((natWeight_eq_zero_iff a).mp hw)
      rcases hne with ⟨z, hz⟩
      rcases right_factor_of_mem_natT (natWeight a) a le_rfl hz with ⟨c, x, hx, hac⟩
      have hzb : z ∈ (natT b).support := hab ▸ hz
      rcases right_factor_of_mem_natT (natWeight b) b le_rfl hzb with ⟨d, x', hx', hbd⟩
      have hxx' : x = x' :=
        (IsNondegenerate.bijective_sqMap (X := X)).injective (hx.trans hx'.symm)
      subst hxx'
      have hTcTd : natT c = natT d := by
        have h1 : natT (natMul c (Finsupp.single x 1)) = natT (natMul d (Finsupp.single x 1)) := by
          rw [hac, hbd, hab]
        rw [natT_natMul, natT_natMul] at h1
        exact act_injective _ (add_left_cancel h1)
      have hwc : natWeight c ≤ n := by
        have h1 := congrArg natWeight hac
        rw [natWeight_natMul, natWeight_single] at h1
        omega
      have hcd : c = d := ih c d hwc hTcTd
      rw [← hac, ← hbd, hcd]

private def CocycleRel (u : X →₀ ℤ) (f : Equiv.Perm X) : Prop :=
  ∃ a b : X →₀ ℕ,
    castZ a - act (phiNat a * (phiNat b)⁻¹) (castZ b) = u ∧
    f = phiNat a * (phiNat b)⁻¹

private lemma cocycleRel_zero : CocycleRel (0 : X →₀ ℤ) 1 := by
  refine ⟨0, 0, ?_, ?_⟩
  · simp [castZ_zero, act_zero]
  · simp [phiNat_zero]

private lemma cocycleRel_single (x : X) :
    CocycleRel (Finsupp.single x (1 : ℤ)) (sigma x)⁻¹ := by
  refine ⟨Finsupp.single x 1, 0, ?_, ?_⟩
  · simp [castZ_single, castZ_zero, act_zero]
  · simp [phiNat_single, phiNat_zero]

private lemma cocycleRel_neg_single_sq (y : X) :
    CocycleRel (-(Finsupp.single (sqMap X y) (1 : ℤ))) (sigma y) := by
  refine ⟨0, Finsupp.single y 1, ?_, ?_⟩
  · simp [castZ_zero, castZ_single, phiNat_zero, phiNat_single, act_single, sqMap_apply]
  · simp [phiNat_zero, phiNat_single]

private lemma cocycleRel_inv {u : X →₀ ℤ} {f : Equiv.Perm X} (h : CocycleRel u f) :
    CocycleRel (-(act f⁻¹ u)) f⁻¹ := by
  rcases h with ⟨a, b, rfl, rfl⟩
  refine ⟨b, a, ?_, ?_⟩
  · have hinv : (phiNat a * (phiNat b)⁻¹)⁻¹ = phiNat b * (phiNat a)⁻¹ := by
      simp [mul_inv_rev]
    rw [hinv, act_sub, act_comp]
    have hcancel : (phiNat b * (phiNat a)⁻¹) * (phiNat a * (phiNat b)⁻¹) = 1 := by
      simp [mul_assoc]
    rw [hcancel, act_one, neg_sub]
  · simp [mul_inv_rev]

private lemma cocycleRel_mul {u₁ u₂ : X →₀ ℤ} {f₁ f₂ : Equiv.Perm X}
    (h₁ : CocycleRel u₁ f₁) (h₂ : CocycleRel u₂ f₂) :
    CocycleRel (u₁ + act f₁ u₂) (f₁ * f₂) := by
  rcases h₁ with ⟨a₁, b₁, rfl, rfl⟩
  rcases h₂ with ⟨a₂, b₂, rfl, rfl⟩
  set c := act (phiNat b₁)⁻¹ a₂
  set d := act (phiNat a₂)⁻¹ b₁
  have hore : natMul b₁ c = natMul a₂ d := by
    rw [natMul, natMul, act_cancel_inv, act_cancel_inv, add_comm]
  have hphi_ore : phiNat b₁ * phiNat c = phiNat a₂ * phiNat d := by
    rw [← phiNat_natMul', ← phiNat_natMul', hore]
  have hf : phiNat (natMul a₁ c) * (phiNat (natMul b₂ d))⁻¹ =
      (phiNat a₁ * (phiNat b₁)⁻¹) * (phiNat a₂ * (phiNat b₂)⁻¹) := by
    rw [phiNat_natMul', phiNat_natMul']
    have hcd : phiNat c * (phiNat d)⁻¹ = (phiNat b₁)⁻¹ * phiNat a₂ := by
      have h1 : (phiNat b₁)⁻¹ * (phiNat b₁ * phiNat c) * (phiNat d)⁻¹ =
          (phiNat b₁)⁻¹ * (phiNat a₂ * phiNat d) * (phiNat d)⁻¹ := by
        rw [hphi_ore]
      simpa [mul_assoc] using h1
    calc
      phiNat a₁ * phiNat c * (phiNat b₂ * phiNat d)⁻¹
        = phiNat a₁ * (phiNat c * (phiNat d)⁻¹) * (phiNat b₂)⁻¹ := by
            rw [mul_inv_rev]
            simp [mul_assoc]
      _ = phiNat a₁ * ((phiNat b₁)⁻¹ * phiNat a₂) * (phiNat b₂)⁻¹ := by rw [hcd]
      _ = (phiNat a₁ * (phiNat b₁)⁻¹) * (phiNat a₂ * (phiNat b₂)⁻¹) := by simp [mul_assoc]
  refine ⟨natMul a₁ c, natMul b₂ d, ?_, hf.symm⟩
  rw [hf, natMul, natMul, castZ_add, castZ_add, castZ_act, castZ_act, act_add, act_sub, act_comp,
    act_comp, castZ_act, act_comp, act_comp]
  have hcancel :
      phiNat a₁ * (phiNat b₁)⁻¹ * (phiNat a₂ * (phiNat b₂)⁻¹) * (phiNat b₂ * (phiNat a₂)⁻¹) =
        phiNat a₁ * (phiNat b₁)⁻¹ := by
    simp [mul_assoc]
  rw [hcancel]
  abel

private lemma cocycleRel_unique_zero [IsNondegenerate X] {f : Equiv.Perm X}
    (h : CocycleRel (0 : X →₀ ℤ) f) : f = 1 := by
  rcases h with ⟨a, b, hab, rfl⟩
  have heq : castZ a = act (phiNat a * (phiNat b)⁻¹) (castZ b) := sub_eq_zero.mp hab
  have hT : castZ (natT a) = castZ (natT b) := by
    rw [natT, natT, castZ_act, castZ_act, heq, act_comp]
    congr 1
    simp
  have hab' : a = b := natT_injective (natWeight a) a b le_rfl (castZ_injective hT)
  subst hab'
  exact mul_inv_cancel _

private lemma cocycleRel_unique [IsNondegenerate X] {u : X →₀ ℤ} {f g : Equiv.Perm X}
    (hf : CocycleRel u f) (hg : CocycleRel u g) : f = g := by
  have hmul := cocycleRel_mul (cocycleRel_inv hf) hg
  rw [neg_add_cancel] at hmul
  exact inv_mul_eq_one.mp (cocycleRel_unique_zero hmul)

private lemma exists_cocycleRel [IsNondegenerate X] (u : X →₀ ℤ) :
    ∃ f : Equiv.Perm X, CocycleRel u f := by
  have hstep_pos : ∀ (v : X →₀ ℤ) (x : X),
      (∃ f, CocycleRel v f) → ∃ f, CocycleRel (v + Finsupp.single x 1) f := by
    intro v x ⟨f, hf⟩
    refine ⟨f * (sigma (f⁻¹ x))⁻¹, ?_⟩
    have h := cocycleRel_mul hf (cocycleRel_single (f⁻¹ x))
    rw [act_single] at h
    have hx : f (f⁻¹ x) = x := Equiv.apply_symm_apply f x
    rwa [hx] at h
  have hstep_neg : ∀ (v : X →₀ ℤ) (x : X),
      (∃ f, CocycleRel v f) → ∃ f, CocycleRel (v - Finsupp.single x 1) f := by
    intro v x ⟨f, hf⟩
    rcases (IsNondegenerate.bijective_sqMap (X := X)).surjective (f⁻¹ x) with ⟨y, hy⟩
    refine ⟨f * sigma y, ?_⟩
    have h := cocycleRel_mul hf (cocycleRel_neg_single_sq y)
    rw [act_neg, act_single, hy] at h
    have hx : f (f⁻¹ x) = x := Equiv.apply_symm_apply f x
    rwa [hx, ← sub_eq_add_neg] at h
  have hstep_int : ∀ (k : ℤ) (v : X →₀ ℤ) (x : X),
      (∃ f, CocycleRel v f) → ∃ f, CocycleRel (v + Finsupp.single x k) f := by
    intro k
    refine Int.induction_on k ?_ ?_ ?_
    · intro v x hv
      simpa using hv
    · intro n ih v x hv
      have h2 := hstep_pos (v + Finsupp.single x (n : ℤ)) x (ih v x hv)
      have heq : v + Finsupp.single x ((n : ℤ) + 1) =
          v + Finsupp.single x (n : ℤ) + Finsupp.single x 1 := by
        rw [Finsupp.single_add, add_assoc]
      rwa [heq]
    · intro n ih v x hv
      have h2 := hstep_neg (v + Finsupp.single x (-(n : ℤ))) x (ih v x hv)
      have heq : v + Finsupp.single x (-(n : ℤ) - 1) =
          v + Finsupp.single x (-(n : ℤ)) - Finsupp.single x 1 := by
        rw [sub_eq_add_neg, Finsupp.single_add, Finsupp.single_neg, Finsupp.single_neg,
          sub_eq_add_neg, add_assoc]
      rwa [heq]
  induction u using Finsupp.induction with
  | zero => exact ⟨1, cocycleRel_zero⟩
  | single_add x k v _ _ ih =>
    rw [add_comm]
    exact hstep_int k v x ih

private noncomputable def phiInt [IsNondegenerate X] (u : X →₀ ℤ) : Equiv.Perm X :=
  (exists_cocycleRel u).choose

private lemma cocycleRel_phiInt [IsNondegenerate X] (u : X →₀ ℤ) :
    CocycleRel u (phiInt u) :=
  (exists_cocycleRel u).choose_spec

private lemma phiInt_eq_of_cocycleRel [IsNondegenerate X] {u : X →₀ ℤ} {f : Equiv.Perm X}
    (h : CocycleRel u f) : phiInt u = f :=
  cocycleRel_unique (cocycleRel_phiInt u) h

private lemma phiInt_zero [IsNondegenerate X] : phiInt (0 : X →₀ ℤ) = 1 :=
  phiInt_eq_of_cocycleRel cocycleRel_zero

private lemma phiInt_single [IsNondegenerate X] (x : X) :
    phiInt (Finsupp.single x (1 : ℤ)) = (sigma x)⁻¹ :=
  phiInt_eq_of_cocycleRel (cocycleRel_single x)

private lemma phiInt_add_act [IsNondegenerate X] (u v : X →₀ ℤ) :
    phiInt (u + act (phiInt u) v) = phiInt u * phiInt v :=
  phiInt_eq_of_cocycleRel (cocycleRel_mul (cocycleRel_phiInt u) (cocycleRel_phiInt v))

end WithCycleSet

end StructureBraceHelpers

/-- The **structure left brace** $G(X)$ of a non-degenerate cycle set $(X, \cdot)$, carried by
the free abelian group $\mathbb{Z}^{(X)}$ wrapped as a dedicated structure. -/
structure StructureBrace (X : Type*) where
  /-- Wrap a finitely supported integer function into `StructureBrace X`. -/
  ofFinsupp ::
  /-- Underlying element of the free abelian group $\mathbb{Z}^{(X)}$. -/
  toFinsupp : X →₀ ℤ

namespace StructureBrace

variable {X : Type*}

/-- Extensionality for `StructureBrace X`. -/
@[ext]
theorem ext {a b : StructureBrace X} (h : a.toFinsupp = b.toFinsupp) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Additive commutative group structure on `StructureBrace X` inherited from `X →₀ ℤ`. -/
noncomputable instance instAddCommGroup : AddCommGroup (StructureBrace X) where
  zero := ofFinsupp 0
  add a b := ofFinsupp (a.toFinsupp + b.toFinsupp)
  neg a := ofFinsupp (-a.toFinsupp)
  sub a b := ofFinsupp (a.toFinsupp - b.toFinsupp)
  nsmul n a := ofFinsupp (n • a.toFinsupp)
  zsmul n a := ofFinsupp (n • a.toFinsupp)
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  add_comm _ _ := ext (add_comm _ _)

/-- Underlying `Finsupp` of `0` in `StructureBrace X`. -/
@[simp]
theorem toFinsupp_zero : (0 : StructureBrace X).toFinsupp = 0 := rfl

/-- Underlying `Finsupp` of a sum in `StructureBrace X`. -/
@[simp]
theorem toFinsupp_add (a b : StructureBrace X) :
    (a + b).toFinsupp = a.toFinsupp + b.toFinsupp := rfl

/-- Underlying `Finsupp` of a negation in `StructureBrace X`. -/
@[simp]
theorem toFinsupp_neg (a : StructureBrace X) : (-a).toFinsupp = -a.toFinsupp := rfl

/-- Underlying `Finsupp` of a difference in `StructureBrace X`. -/
@[simp]
theorem toFinsupp_sub (a b : StructureBrace X) :
    (a - b).toFinsupp = a.toFinsupp - b.toFinsupp := rfl

/-- Canonical generator $e_x \in G(X)$ attached to $x \in X$. -/
@[expose]
noncomputable def single (x : X) : StructureBrace X := ofFinsupp (Finsupp.single x 1)

/-- Definitional equality for `StructureBrace.single`. -/
theorem single_def (x : X) : single x = ofFinsupp (Finsupp.single x 1) := rfl

/-- Underlying `Finsupp` of `StructureBrace.single x`. -/
@[simp]
theorem toFinsupp_single (x : X) : (single x).toFinsupp = Finsupp.single x 1 := rfl

/-- The canonical generators `StructureBrace.single x` generate the additive group
$(G(X), +)$. -/
theorem addSubgroup_closure_range_single :
    AddSubgroup.closure (Set.range (single (X := X))) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨u⟩ _
  induction u using Finsupp.induction with
  | zero => exact AddSubgroup.zero_mem _
  | single_add x k v _ _ ih =>
    have h1 : ofFinsupp (Finsupp.single x k) = k • single x := by
      ext y
      change Finsupp.single x k y = (k • Finsupp.single x (1 : ℤ)) y
      simp
    have hmem : ofFinsupp (Finsupp.single x k) ∈
        AddSubgroup.closure (Set.range (single (X := X))) := by
      rw [h1]
      exact AddSubgroup.zsmul_mem _
        (AddSubgroup.subset_closure (show single x ∈ Set.range (single (X := X)) from ⟨x, rfl⟩)) k
    exact AddSubgroup.add_mem _ hmem (ih True.intro)

/-- Underlying permutation map `StructureBrace X → Equiv.Perm X` associated to each element of
the structure left brace. -/
noncomputable def toPermFun [CycleSet X] [IsNondegenerate X]
    (a : StructureBrace X) : Equiv.Perm X :=
  phiInt a.toFinsupp

/-- Additive automorphism of `StructureBrace X` induced by a permutation of `X`. -/
noncomputable def permAddAut (f : Equiv.Perm X) :
    Multiplicative (AddAut (StructureBrace X)) :=
  Multiplicative.ofAdd
    { toFun := fun a ↦ ofFinsupp (act f a.toFinsupp)
      invFun := fun a ↦ ofFinsupp (act f⁻¹ a.toFinsupp)
      left_inv := fun a ↦ ext (act_inv_cancel f a.toFinsupp)
      right_inv := fun a ↦ ext (act_cancel_inv f a.toFinsupp)
      map_add' := fun a b ↦ ext (act_add f a.toFinsupp b.toFinsupp) }

private lemma permAddAut_apply (f : Equiv.Perm X) (a : StructureBrace X) :
    permAddAut f a = ofFinsupp (act f a.toFinsupp) := rfl

private lemma permAddAut_one : permAddAut (1 : Equiv.Perm X) = 1 := by
  apply Multiplicative.toAdd.injective
  ext a : 1
  exact ext (act_one a.toFinsupp)

private lemma permAddAut_mul (f g : Equiv.Perm X) :
    permAddAut (f * g) = permAddAut f * permAddAut g := by
  apply Multiplicative.toAdd.injective
  ext a : 1
  exact ext (act_comp f g a.toFinsupp).symm

/-- The canonical `LeftBrace` structure on `StructureBrace X` for any non-degenerate cycle set
$X$. -/
noncomputable instance instLeftBrace [CycleSet X] [IsNondegenerate X] :
    LeftBrace (StructureBrace X) :=
  LeftBrace.ofLambda (fun a ↦ permAddAut (toPermFun a))
    (by
      change permAddAut (phiInt 0) = 1
      rw [phiInt_zero, permAddAut_one])
    (fun a b ↦ by
      change permAddAut (phiInt (a.toFinsupp + act (phiInt a.toFinsupp) b.toFinsupp)) =
        permAddAut (phiInt a.toFinsupp) * permAddAut (phiInt b.toFinsupp)
      rw [phiInt_add_act, permAddAut_mul])

/-- The canonical permutation representation $G(X) \to \mathrm{Sym}(X)$ sending each generator
$e_x$ to $\sigma_x^{-1}$. -/
noncomputable def toPerm [CycleSet X] [IsNondegenerate X] :
    StructureBrace X →* Equiv.Perm X where
  toFun := toPermFun
  map_one' := by
    rw [LeftBrace.one_eq_zero]
    exact phiInt_zero
  map_mul' a b := by
    change phiInt (a.toFinsupp + act (phiInt a.toFinsupp) b.toFinsupp) =
      phiInt a.toFinsupp * phiInt b.toFinsupp
    exact phiInt_add_act a.toFinsupp b.toFinsupp

/-- Underlying `Finsupp` of a product in `StructureBrace X`. -/
theorem toFinsupp_mul [CycleSet X] [IsNondegenerate X] (a b : StructureBrace X) :
    (a * b).toFinsupp = a.toFinsupp + b.toFinsupp.mapDomain (toPerm a) := by
  change a.toFinsupp + (permAddAut (toPermFun a) b).toFinsupp = _
  rw [permAddAut_apply]
  rfl

/-- Action of `LeftBrace.lambda` on `StructureBrace X` in terms of `toPerm`. -/
@[simp]
theorem toFinsupp_lambda [CycleSet X] [IsNondegenerate X] (a b : StructureBrace X) :
    (LeftBrace.lambda a b).toFinsupp = b.toFinsupp.mapDomain (toPerm a) := by
  rw [LeftBrace.lambda_apply, toFinsupp_add, toFinsupp_neg, toFinsupp_mul, neg_add_cancel_left]

/-- Evaluation of `StructureBrace.toPerm` on a canonical generator $e_x$. -/
@[simp]
theorem toPerm_single [CycleSet X] [IsNondegenerate X] (x : X) :
    toPerm (single x) = (sigma x).symm :=
  phiInt_single x

/-- Action of `LeftBrace.lambda` on a canonical generator $e_y \in G(X)$. -/
@[simp]
theorem lambda_apply_single [CycleSet X] [IsNondegenerate X] (a : StructureBrace X) (y : X) :
    LeftBrace.lambda a (single y) = single (toPerm a y) := by
  ext z
  rw [toFinsupp_lambda, toFinsupp_single, Finsupp.mapDomain_single, toFinsupp_single]

/-- Action of `LeftBrace.lambda (single x)` on `single y`. -/
theorem lambda_single_single [CycleSet X] [IsNondegenerate X] (x y : X) :
    LeftBrace.lambda (single x) (single y) = single ((sigma x).symm y) := by
  rw [lambda_apply_single, toPerm_single]

/-- An element of `StructureBrace X` lies in the socle if and only if its associated permutation
on $X$ is the identity. -/
theorem mem_socle_iff [CycleSet X] [IsNondegenerate X] (a : StructureBrace X) :
    a ∈ LeftBrace.socle (StructureBrace X) ↔ toPerm a = 1 := by
  rw [LeftBrace.mem_socle_iff_lambda_apply]
  constructor
  · intro h
    ext y
    have hy := congrArg (fun u : StructureBrace X ↦ u.toFinsupp (toPerm a y)) (h (single y))
    rw [lambda_apply_single, toFinsupp_single, toFinsupp_single, Finsupp.single_eq_same] at hy
    by_contra hne
    have hne' : y ≠ toPerm a y := fun heq ↦ hne heq.symm
    classical
    simp [hne'] at hy
  · intro h b
    ext z
    rw [toFinsupp_lambda, h]
    exact congrArg (fun u : X →₀ ℤ ↦ u z) (act_one b.toFinsupp)

/-- The socle of `StructureBrace X` coincides with the kernel of `StructureBrace.toPerm`. -/
theorem socle_eq_ker_toPerm [CycleSet X] [IsNondegenerate X] :
    LeftBrace.socle (StructureBrace X) = (toPerm (X := X)).ker := by
  ext a
  exact mem_socle_iff a

/-- The image of `StructureBrace.toPerm` is the associated permutation group `permGroup X`. -/
theorem range_toPerm [CycleSet X] [IsNondegenerate X] :
    (toPerm (X := X)).range = permGroup X := by
  apply le_antisymm
  · rintro f ⟨a, rfl⟩
    have hmem : ∀ u : X →₀ ℕ, phiNat u ∈ permGroup X := by
      intro u
      have haux : ∀ n (v : X →₀ ℕ), natWeight v ≤ n → phiNat v ∈ permGroup X := by
        intro n
        induction n with
        | zero =>
          intro v hv
          have h0 : v = 0 := (natWeight_eq_zero_iff v).mp (Nat.eq_zero_of_le_zero hv)
          subst h0
          rw [phiNat_zero]
          exact (permGroup X).one_mem
        | succ n ih =>
          intro v hv
          by_cases h0 : v = 0
          · subst h0
            rw [phiNat_zero]
            exact (permGroup X).one_mem
          · rcases Finsupp.support_nonempty_iff.mpr h0 with ⟨x, hx⟩
            rw [phiNat_apply_of_mem_support hx]
            have hinv : (sigma x)⁻¹ ∈ permGroup X :=
              (permGroup X).inv_mem (sigma_mem_permGroup x)
            have hlt : natWeight (act (sigma x) (v - Finsupp.single x 1)) ≤ n := by
              rw [natWeight_act]
              have := natWeight_tsub_single_lt hx
              omega
            exact (permGroup X).mul_mem hinv (ih _ hlt)
      exact haux (natWeight u) u le_rfl
    rcases cocycleRel_phiInt a.toFinsupp with ⟨u, v, _, hfv⟩
    change phiInt a.toFinsupp ∈ permGroup X
    rw [hfv]
    exact (permGroup X).mul_mem (hmem u) ((permGroup X).inv_mem (hmem v))
  · rw [permGroup_def, Subgroup.closure_le]
    rintro _ ⟨x, rfl⟩
    refine ⟨(single x)⁻¹, ?_⟩
    rw [map_inv, toPerm_single, perm_symm_eq_inv, inv_inv]

/-- Universal property: every cycle set homomorphism $f : X \to A$ into a left brace $A$
lifts uniquely to a left brace homomorphism `StructureBrace X → A` sending `single x` to `f x`. -/
def liftToLeftBrace [CycleSet X] [IsNondegenerate X] {A : Type*} [LeftBrace A]
    (f : CycleSetHom X A) : LeftBraceHom (StructureBrace X) A where
  toFun a := a.toFinsupp.sum fun x k ↦ k • f x
  map_zero' := by
    rw [toFinsupp_zero]
    simp
  map_add' a b := by
    rw [toFinsupp_add]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_zsmul _) (fun _ _ _ ↦ add_zsmul _ _ _)
  map_one' := by
    rw [LeftBrace.one_eq_zero, toFinsupp_zero, LeftBrace.one_eq_zero]
    simp
  map_mul' a b := by
    let φ : StructureBrace X →+ A :=
      { toFun := fun u ↦ u.toFinsupp.sum fun x k ↦ k • f x
        map_zero' := by rw [toFinsupp_zero]; simp
        map_add' := fun u v ↦ by
          rw [toFinsupp_add]
          exact Finsupp.sum_add_index' (fun _ ↦ zero_zsmul _) (fun _ _ _ ↦ add_zsmul _ _ _) }
    have hφ_single : ∀ x : X, φ (single x) = f x := by
      intro x
      change (Finsupp.single x (1 : ℤ)).sum (fun y k ↦ k • f y) = f x
      simp
    have hφ_map : ∀ (g : Equiv.Perm X) (u : StructureBrace X) (c : A),
        (∀ x : X, f (g x) = LeftBrace.lambda c (f x)) →
        φ (ofFinsupp (act g u.toFinsupp)) = LeftBrace.lambda c (φ u) := by
      intro g u c hg
      change (u.toFinsupp.mapDomain g).sum (fun x k ↦ k • f x) =
        LeftBrace.lambda c (u.toFinsupp.sum fun x k ↦ k • f x)
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_zsmul _) (fun _ _ _ ↦ add_zsmul _ _ _)]
      rw [Finsupp.sum, Finsupp.sum, map_sum (LeftBrace.lambda c).toAdd]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change u.toFinsupp x • f (g x) = (LeftBrace.lambda c).toAdd (u.toFinsupp x • f x)
      rw [map_zsmul, hg x]
    have hnat : ∀ n (u : X →₀ ℕ), natWeight u ≤ n →
        ∀ x : X, f (phiNat u x) = LeftBrace.lambda (φ (ofFinsupp (castZ u))) (f x) := by
      intro n
      induction n with
      | zero =>
        intro u hu x
        have h0 : u = 0 := (natWeight_eq_zero_iff u).mp (Nat.eq_zero_of_le_zero hu)
        subst h0
        have hcz : ofFinsupp (castZ (0 : X →₀ ℕ)) = (0 : StructureBrace X) := ext castZ_zero
        rw [phiNat_zero, hcz, map_zero, LeftBrace.lambda_zero_apply]
        rfl
      | succ n ih =>
        intro u hu x
        by_cases h0 : u = 0
        · subst h0
          have hcz : ofFinsupp (castZ (0 : X →₀ ℕ)) = (0 : StructureBrace X) := ext castZ_zero
          rw [phiNat_zero, hcz, map_zero, LeftBrace.lambda_zero_apply]
          rfl
        · rcases Finsupp.support_nonempty_iff.mpr h0 with ⟨y, hy⟩
          set u' := act (sigma y) (u - Finsupp.single y 1)
          have hu_eq : natMul (Finsupp.single y 1) u' = u := single_natMul_tsub hy
          have hwu' : natWeight u' ≤ n := by
            rw [natWeight_act]
            have := natWeight_tsub_single_lt hy
            omega
          have hsingle_lam : ∀ z : X, f ((sigma y)⁻¹ z) = LeftBrace.lambda (f y) (f z) := by
            intro z
            have h := f.map_sigma y ((sigma y).symm z)
            rw [Equiv.apply_symm_apply, LeftBrace.sigma_apply] at h
            have h2 := congrArg (LeftBrace.lambda (f y)) h
            rw [LeftBrace.apply_lambda_inv_self] at h2
            exact h2.symm
          have hφ_u : φ (ofFinsupp (castZ u)) = f y * φ (ofFinsupp (castZ u')) := by
            rw [← hu_eq, natMul, phiNat_single, castZ_add, castZ_single, castZ_act]
            have hsplit : ofFinsupp (Finsupp.single y 1 + act (sigma y)⁻¹ (castZ u')) =
                single y + ofFinsupp (act (sigma y)⁻¹ (castZ u')) := rfl
            rw [hsplit, map_add, hφ_single y, LeftBrace.mul_eq_add_lambda]
            congr 1
            exact hφ_map (sigma y)⁻¹ (ofFinsupp (castZ u')) (f y) hsingle_lam
          rw [hφ_u, LeftBrace.lambda_mul_apply, ← ih u' hwu' x, ← hsingle_lam, ← hu_eq,
            phiNat_natMul', phiNat_single]
          rfl
    have hlam_all : ∀ x : X, f (toPerm a x) = LeftBrace.lambda (φ a) (f x) := by
      rcases cocycleRel_phiInt a.toFinsupp with ⟨u, v, huv, hfv⟩
      have hfu : toPerm a = phiNat u * (phiNat v)⁻¹ := hfv
      have hφ_uv : φ a * φ (ofFinsupp (castZ v)) = φ (ofFinsupp (castZ u)) := by
        have hstep : φ (ofFinsupp (castZ u)) =
            φ a + φ (ofFinsupp (act (phiNat u * (phiNat v)⁻¹) (castZ v))) := by
          have h1 : ofFinsupp (castZ u) =
              a + ofFinsupp (act (phiNat u * (phiNat v)⁻¹) (castZ v)) := by
            ext z
            rw [toFinsupp_add, ← huv]
            simp
          rw [h1, map_add]
        have hcomp_lam : ∀ z : X,
            f ((phiNat u * (phiNat v)⁻¹) z) =
              LeftBrace.lambda (φ (ofFinsupp (castZ u)) * (φ (ofFinsupp (castZ v)))⁻¹) (f z) := by
          intro z
          rw [LeftBrace.lambda_mul_apply]
          have hvz := hnat (natWeight v) v le_rfl ((phiNat v)⁻¹ z)
          have hcancel : phiNat v ((phiNat v)⁻¹ z) = z := Equiv.apply_symm_apply (phiNat v) z
          rw [hcancel] at hvz
          have hinvz := congrArg (LeftBrace.lambda (φ (ofFinsupp (castZ v)))⁻¹) hvz
          rw [LeftBrace.lambda_inv_self_apply] at hinvz
          rw [hinvz]
          exact hnat (natWeight u) u le_rfl ((phiNat v)⁻¹ z)
        have hlam_v : φ (ofFinsupp (act (phiNat u * (phiNat v)⁻¹) (castZ v))) =
            LeftBrace.lambda (φ (ofFinsupp (castZ u)) * (φ (ofFinsupp (castZ v)))⁻¹)
              (φ (ofFinsupp (castZ v))) :=
          hφ_map (phiNat u * (phiNat v)⁻¹) (ofFinsupp (castZ v)) _ hcomp_lam
        have heq_mul : φ (ofFinsupp (castZ u)) * (φ (ofFinsupp (castZ v)))⁻¹ = φ a := by
          have hneg : LeftBrace.lambda (φ (ofFinsupp (castZ u)))
              (φ (ofFinsupp (castZ v)))⁻¹ =
              -(φ (ofFinsupp (act (phiNat u * (phiNat v)⁻¹) (castZ v)))) := by
            rw [hlam_v, LeftBrace.lambda_mul_apply]
            have hneg_self : LeftBrace.lambda (φ (ofFinsupp (castZ v)))⁻¹
                (φ (ofFinsupp (castZ v))) = -(φ (ofFinsupp (castZ v)))⁻¹ := by
              have h := LeftBrace.lambda_apply_inv_self (φ (ofFinsupp (castZ v)))⁻¹
              rwa [inv_inv] at h
            rw [hneg_self, map_neg, neg_neg]
          rw [LeftBrace.mul_eq_add_lambda, hneg, hstep]
          abel
        rw [← heq_mul, inv_mul_cancel_right]
      intro x
      have hlam_eq : LeftBrace.lambda (φ a) =
          LeftBrace.lambda (φ (ofFinsupp (castZ u)) * (φ (ofFinsupp (castZ v)))⁻¹) := by
        rw [← hφ_uv, mul_inv_cancel_right]
      rw [hfu, hlam_eq, LeftBrace.lambda_mul_apply]
      have hvz := hnat (natWeight v) v le_rfl ((phiNat v)⁻¹ x)
      have hcancel : phiNat v ((phiNat v)⁻¹ x) = x := Equiv.apply_symm_apply (phiNat v) x
      rw [hcancel] at hvz
      have hinvz := congrArg (LeftBrace.lambda (φ (ofFinsupp (castZ v)))⁻¹) hvz
      rw [LeftBrace.lambda_inv_self_apply] at hinvz
      rw [hinvz]
      exact hnat (natWeight u) u le_rfl ((phiNat v)⁻¹ x)
    have hmul_eq : a * b = a + ofFinsupp (act (toPerm a) b.toFinsupp) :=
      ext (toFinsupp_mul a b)
    change φ (a * b) = φ a * φ b
    rw [hmul_eq, map_add, LeftBrace.mul_eq_add_lambda]
    congr 1
    exact hφ_map (toPerm a) b (φ a) hlam_all

/-- Evaluation of `StructureBrace.liftToLeftBrace` on a canonical generator `single x`. -/
@[simp]
theorem liftToLeftBrace_single [CycleSet X] [IsNondegenerate X] {A : Type*} [LeftBrace A]
    (f : CycleSetHom X A) (x : X) :
    liftToLeftBrace f (single x) = f x := by
  change (Finsupp.single x (1 : ℤ)).sum (fun y k ↦ k • f y) = f x
  simp

/-- `StructureBrace (ZMod 2)` is nontrivial. -/
theorem nontrivial_zmod2 : Nontrivial (StructureBrace (ZMod 2)) := by
  refine ⟨single 0, single 1, ?_⟩
  intro h
  have h0 := congrArg (fun u : StructureBrace (ZMod 2) ↦ u.toFinsupp 0) h
  simp at h0

end StructureBrace

end YangBaxter.CycleSet
