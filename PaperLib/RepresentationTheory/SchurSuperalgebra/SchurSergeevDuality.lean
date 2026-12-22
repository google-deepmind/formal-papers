module

public import PaperLib.RepresentationTheory.SchurSuperalgebra.TensorRepresentation
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic

import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Super Schur--Weyl (Schur--Sergeev) Duality for Schur Superalgebras

For a finite linearly ordered index type $\alpha$ with parity predicate
$\mathrm{isOdd} : \alpha \to \mathrm{Bool}$, a commutative ring $R$, and a degree $r \in
\mathbb{N}$, this module develops the signed right action of the symmetric group $\Sigma_r$ on the
tensor power supermodule $V^{\otimes r} = \bigotimes_R^r (R^\alpha)$ and proves both halves of
super Schur--Weyl (Schur--Sergeev) duality (Brundan--Kujawa, *J. Algebraic Combin.* **18** (2003),
Theorem 5.2 and Remark 5.8(iii)):

- The signed permutation operator $\pi_r(w) \in \mathrm{End}_R(V^{\otimes r})$ acting on basis
  vectors by $\pi_r(w)(v_i) = \gamma(\epsilon_i, w)\, v_{i \circ w}$
  (`SchurSuperalgebra.permOp`), its opposite-multiplicative law
  $\pi_r(w_1 w_2) = \pi_r(w_2) \circ \pi_r(w_1)$ (`SchurSuperalgebra.permOp_mul`), the induced
  anti-homomorphism from the group algebra $R[\Sigma_r]^{\mathrm{op}}$
  (`SchurSuperalgebra.symGroupRep`), and its image subalgebra `SchurSuperalgebra.symGroupImage`.
- Parity preservation: every $\pi_r(w)$ lies in `SchurSuperalgebra.evenEndSubalgebra`.
- Commutation of the Schur superalgebra action `SchurSuperalgebra.tensorRep` with the symmetric
  group action `SchurSuperalgebra.permOp` (`SchurSuperalgebra.tensorRep_commute_permOp`).
- **First centralizer theorem** (`SchurSuperalgebra.schurEquivSymGroupCentralizer`):
  over any commutative ring $R$ with `Invertible (2 : R)`, $\rho_r$ induces an $R$-algebra
  isomorphism
  $$S(\alpha, r)_R \xrightarrow{\;\sim\;}
    \mathrm{End}_{R[\Sigma_r]}(V^{\otimes r})
    = Z_{\mathrm{End}_R(V^{\otimes r})}(\pi_r(R[\Sigma_r]^{\mathrm{op}})).$$
- **Second centralizer theorem** (`SchurSuperalgebra.symGroupEquivSchurCentralizer`):
  when $r \le \lvert \alpha \rvert$, $\pi_r$ induces an $R$-algebra isomorphism
  $$R[\Sigma_r]^{\mathrm{op}} \xrightarrow{\;\sim\;}
    \mathrm{End}_{S(\alpha, r)_R}(V^{\otimes r})
    = Z_{\mathrm{End}_R(V^{\otimes r})}(\rho_r(S(\alpha, r)_R))$$
  over any commutative ring $R$ (valid unconditionally on $R$, with injectivity and surjectivity
  proved directly via an injective multiindex $\mathbf{i}_0 : \mathrm{Fin}\, r \hookrightarrow
  \alpha$ and the basis elements $\xi_{\mathbf{i}_0 \circ w, \mathbf{i}_0}$).

## Main declarations

- `SchurSuperalgebra.permOp`, `SchurSuperalgebra.permOp_one`, `SchurSuperalgebra.permOp_mul`,
  `SchurSuperalgebra.permOp_mem_evenEndSubalgebra`: signed symmetric-group operators on
  $V^{\otimes r}$.
- `SchurSuperalgebra.symGroupRep`, `SchurSuperalgebra.symGroupImage`: opposite-algebra
  representation of $R[\Sigma_r]^{\mathrm{op}}$ on $V^{\otimes r}$ and its image subalgebra.
- `SchurSuperalgebra.tensorRep_commute_permOp`, `SchurSuperalgebra.tensorRep_mem_centralizer`:
  commutation of $S(\alpha, r)_R$ and $\Sigma_r$ in $\mathrm{End}_R(V^{\otimes r})$.
- `SchurSuperalgebra.schurEquivSymGroupCentralizer`: $R$-algebra isomorphism
  $S(\alpha, r)_R \simeq_R \mathrm{End}_{R[\Sigma_r]}(V^{\otimes r})$ (assuming
  `Invertible (2 : R)`).
- `SchurSuperalgebra.symGroupRep_injective_of_card_le`,
  `SchurSuperalgebra.symGroupEquivSchurCentralizer`: injectivity of $\pi_r$ and $R$-algebra
  isomorphism $R[\Sigma_r]^{\mathrm{op}} \simeq_R \mathrm{End}_{S(\alpha, r)_R}(V^{\otimes r})$
  when $r \le \lvert \alpha \rvert$.

## References

* Di Wang, *Levi-type Schur-Sergeev duality for general linear super groups*, arXiv:2206.15213
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SchurSuperalgebra

section SignedPermAction

variable {α : Type*} {r : ℕ}

/-- The signed right permutation operator $\pi_r(w) \in \mathrm{End}_R(V^{\otimes r})$ defined on
basis vectors by $\pi_r(w)(v_i) = \gamma(\epsilon_i, w)\, v_{i \circ w}$. -/
noncomputable def permOp (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    (w : Equiv.Perm (Fin r)) : Module.End R (TensorSpace R α r) :=
  (tensorBasis R α r).constr R fun i ↦
    (superInvSign isOdd i w : R) • tensorBasis R α r (i ∘ w)

/-- Definitional expansion of `SchurSuperalgebra.permOp`. -/
lemma permOp_def (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    (w : Equiv.Perm (Fin r)) :
    permOp R isOdd w =
      (tensorBasis R α r).constr R fun i ↦
        (superInvSign isOdd i w : R) • tensorBasis R α r (i ∘ w) := by rfl

/-- Action of `SchurSuperalgebra.permOp` on a basis vector $v_i \in V^{\otimes r}$. -/
@[simp, grind =]
lemma permOp_apply_basis (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    (w : Equiv.Perm (Fin r)) (i : Fin r → α) :
    permOp R isOdd w (tensorBasis R α r i) =
      (superInvSign isOdd i w : R) • tensorBasis R α r (i ∘ w) := by
  rw [permOp_def, Module.Basis.constr_basis]

/-- The identity permutation acts as the identity endomorphism on $V^{\otimes r}$. -/
@[simp, grind =]
theorem permOp_one (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool) :
    permOp R isOdd (1 : Equiv.Perm (Fin r)) = 1 := by
  apply (tensorBasis R α r).ext
  intro i
  rw [permOp_apply_basis, superInvSign_one, Int.cast_one, one_smul, one_apply_eq_self]
  rfl

/-- Right-action composition law for `SchurSuperalgebra.permOp`:
$\pi_r(w_1 w_2) = \pi_r(w_2) \circ \pi_r(w_1)$ (equivalently
$(v_i \cdot w_1) \cdot w_2 = v_i \cdot (w_1 w_2)$). -/
theorem permOp_mul (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    (w₁ w₂ : Equiv.Perm (Fin r)) :
    permOp R isOdd (w₁ * w₂) = permOp R isOdd w₂ * permOp R isOdd w₁ := by
  apply (tensorBasis R α r).ext
  intro i
  rw [mul_apply_eq_comp, permOp_apply_basis, permOp_apply_basis, map_smul, permOp_apply_basis,
    smul_smul, ← Int.cast_mul, ← superInvSign_mul]
  rfl

/-- Applying $\pi_r(w^{-1})$ after $\pi_r(w)$ is the identity on $V^{\otimes r}$. -/
@[simp, grind =]
theorem permOp_inv_mul (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    (w : Equiv.Perm (Fin r)) :
    permOp R isOdd w⁻¹ * permOp R isOdd w = 1 := by
  rw [← permOp_mul, mul_inv_cancel, permOp_one]

/-- Applying $\pi_r(w)$ after $\pi_r(w^{-1})$ is the identity on $V^{\otimes r}$. -/
@[simp, grind =]
theorem permOp_mul_inv (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    (w : Equiv.Perm (Fin r)) :
    permOp R isOdd w * permOp R isOdd w⁻¹ = 1 := by
  rw [← permOp_mul, inv_mul_cancel, permOp_one]

/-- Every permutation operator $\pi_r(w)$ preserves the $\mathbb{Z}/2\mathbb{Z}$-parity grading of
$V^{\otimes r}$. -/
theorem permOp_mem_evenEndSubalgebra (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    (w : Equiv.Perm (Fin r)) :
    permOp R isOdd w ∈ evenEndSubalgebra R (tensorParitySubmodule R isOdd r) := by
  rw [mem_evenEndSubalgebra_iff]
  intro p x hx
  rw [tensorParitySubmodule_def] at hx
  refine Submodule.span_induction ?_ ?_ (fun _ _ _ _ ha hb ↦ ?_) (fun c _ _ ha ↦ ?_) hx
  · rintro _ ⟨i, rfl, rfl⟩
    rw [permOp_apply_basis]
    refine Submodule.smul_mem _ _ ?_
    rw [← tupleParity_comp_perm isOdd i w]
    exact tensorBasis_mem_tensorParitySubmodule R isOdd (i ∘ w)
  · rw [map_zero]; exact Submodule.zero_mem _
  · rw [map_add]; exact Submodule.add_mem _ ha hb
  · rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- Action of an adjacent transposition $\mathrm{swap}(k, k+1)$ on a tensor basis vector $v_i$
multiplies by $(-1)^{\overline{i_k}\overline{i_{k+1}}}$. -/
theorem permOp_swap_adj_apply_basis (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    {k : ℕ} (hk : k + 1 < r) (i : Fin r → α) :
    let a : Fin r := ⟨k, by omega⟩
    let b : Fin r := ⟨k + 1, hk⟩
    permOp R isOdd (Equiv.swap a b) (tensorBasis R α r i) =
      (if (isOdd (i a) && isOdd (i b)) = true then (-1 : R) else 1) •
        tensorBasis R α r (i ∘ Equiv.swap a b) := by
  intro a b
  rw [permOp_apply_basis]
  congr 1
  have hsign : superInvSign isOdd i (Equiv.swap a b) =
      if (isOdd (i a) && isOdd (i b)) = true then (-1 : ℤ) else 1 := by
    rw [superInvSign_eq_prod]
    have hab_lt : a < b := by rw [Fin.lt_def]; dsimp [a, b]; omega
    have hab : (a, b) ∈ upperTriPairs r := by rw [mem_upperTriPairs]; exact hab_lt
    rw [Finset.prod_eq_single (a, b)]
    · rw [superInvPairBit_def]
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right, hab_lt, Bool.and_comm]
    · intro p hp hne
      rcases p with ⟨p1, p2⟩
      rw [mem_upperTriPairs] at hp
      rw [superInvPairBit_def]
      have hnot : ¬ (Equiv.swap a b p2 < Equiv.swap a b p1) := by
        have hlt : p1 < p2 := hp
        by_cases hp1a : p1 = a
        · subst hp1a
          have hp2b : p2 ≠ b := fun h ↦ hne (Prod.ext rfl h)
          have h2 : k + 1 < p2.val := by
            have h1 : k < p2.val := hlt
            have hne2 : p2.val ≠ k + 1 := fun h ↦ hp2b (Fin.ext h)
            omega
          have hp2a : p2 ≠ a := hlt.ne'
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp2a hp2b, Fin.lt_def]
          dsimp [b]; omega
        · by_cases hp1b : p1 = b
          · subst hp1b
            have hp2a : p2 ≠ a := by
              intro h; rw [h, Fin.lt_def] at hlt; dsimp [a, b] at hlt; omega
            have hp2b : p2 ≠ b := hlt.ne'
            rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hp2a hp2b, Fin.lt_def]
            rw [Fin.lt_def] at hlt; dsimp [a, b] at hlt ⊢; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hp1a hp1b]
            by_cases hp2a : p2 = a
            · subst hp2a
              rw [Equiv.swap_apply_left, Fin.lt_def]
              rw [Fin.lt_def] at hlt; dsimp [a, b] at hlt ⊢; omega
            · by_cases hp2b : p2 = b
              · subst hp2b
                have h1 : p1.val < k := by
                  have hlt' : p1.val < k + 1 := hlt
                  have hne1 : p1.val ≠ k := fun h ↦ hp1a (Fin.ext h)
                  omega
                rw [Equiv.swap_apply_right, Fin.lt_def]; dsimp [a]; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hp2a hp2b]
                exact not_lt_of_gt hlt
      simp [decide_eq_false hnot]
    · intro h; exact False.elim (h hab)
  rw [hsign]
  split_ifs <;> simp

/-- The opposite-algebra representation $\pi_r : R[\Sigma_r]^{\mathrm{op}} \to
\mathrm{End}_R(V^{\otimes r})$ sending $\mathrm{op}(\mathrm{single}(w, c))$ to
$c \cdot \pi_r(w)$. -/
noncomputable def symGroupRep (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool) (r : ℕ) :
    (MonoidAlgebra R (Equiv.Perm (Fin r)))ᵐᵒᵖ →ₐ[R] Module.End R (TensorSpace R α r) :=
  let φ : MonoidAlgebra R (Equiv.Perm (Fin r)) →ₐ[R] (Module.End R (TensorSpace R α r))ᵐᵒᵖ :=
    MonoidAlgebra.lift R (Module.End R (TensorSpace R α r))ᵐᵒᵖ (Equiv.Perm (Fin r))
      { toFun := fun w ↦ MulOpposite.op (permOp R isOdd w)
        map_one' := by rw [permOp_one]; rfl
        map_mul' := fun w₁ w₂ ↦ by rw [permOp_mul]; rfl }
  { toFun := fun x ↦ MulOpposite.unop (φ (MulOpposite.unop x))
    map_one' := by simp [φ]
    map_mul' := fun x y ↦ by simp [φ]
    map_zero' := by simp [φ]
    map_add' := fun x y ↦ by simp [φ]
    commutes' := fun c ↦ by
      change MulOpposite.unop (φ (algebraMap R (MonoidAlgebra R (Equiv.Perm (Fin r))) c)) = _
      rw [φ.commutes]; rfl }

/-- Evaluating `SchurSuperalgebra.symGroupRep` on a group-basis element `op (single w c)`. -/
@[simp, grind =]
lemma symGroupRep_op_single (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    (w : Equiv.Perm (Fin r)) (c : R) :
    symGroupRep R isOdd r (MulOpposite.op (MonoidAlgebra.single w c)) =
      c • permOp R isOdd w := by
  change MulOpposite.unop (MonoidAlgebra.lift R (Module.End R (TensorSpace R α r))ᵐᵒᵖ
    (Equiv.Perm (Fin r)) _ (MonoidAlgebra.single w c)) = _
  rw [MonoidAlgebra.lift_single]
  rfl

/-- Evaluating `SchurSuperalgebra.symGroupRep` on a group element `op (of w)`. -/
@[grind =]
lemma symGroupRep_op_of (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    (w : Equiv.Perm (Fin r)) :
    symGroupRep R isOdd r (MulOpposite.op (MonoidAlgebra.of R (Equiv.Perm (Fin r)) w)) =
      permOp R isOdd w := by
  rw [MonoidAlgebra.of_apply, symGroupRep_op_single, one_smul]

/-- The image subalgebra $\pi_r(R[\Sigma_r]^{\mathrm{op}}) \subseteq
\mathrm{End}_R(V^{\otimes r})$ of the signed symmetric group representation. -/
noncomputable def symGroupImage (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool) (r : ℕ) :
    Subalgebra R (Module.End R (TensorSpace R α r)) :=
  (symGroupRep R isOdd r).range

/-- Definitional expansion of `SchurSuperalgebra.symGroupImage`. -/
lemma symGroupImage_def (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool) (r : ℕ) :
    symGroupImage R isOdd r = (symGroupRep R isOdd r).range := by rfl

/-- Every signed permutation operator $\pi_r(w)$ belongs to `SchurSuperalgebra.symGroupImage`. -/
theorem permOp_mem_symGroupImage (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    (w : Equiv.Perm (Fin r)) :
    permOp R isOdd w ∈ symGroupImage R isOdd r :=
  ⟨MulOpposite.op (MonoidAlgebra.of R (Equiv.Perm (Fin r)) w), symGroupRep_op_of R isOdd w⟩

/-- Commuting with `symGroupImage` is equivalent to commuting with every `permOp R isOdd w`. -/
theorem mem_centralizer_symGroupImage_iff (R : Type*) [CommRing R] [Fintype α] (isOdd : α → Bool)
    (f : Module.End R (TensorSpace R α r)) :
    f ∈ Subalgebra.centralizer R
        (symGroupImage R isOdd r : Set (Module.End R (TensorSpace R α r))) ↔
      ∀ w : Equiv.Perm (Fin r), permOp R isOdd w * f = f * permOp R isOdd w := by
  rw [Subalgebra.mem_centralizer_iff]
  refine ⟨fun h w ↦ h _ (permOp_mem_symGroupImage R isOdd w), fun h g hg ↦ ?_⟩
  rcases hg with ⟨x, rfl⟩
  refine MulOpposite.rec' (fun y ↦ ?_) x
  induction y using MonoidAlgebra.induction_on with
  | of w =>
    simpa [symGroupRep_op_of] using h w
  | add y₁ y₂ hy₁ hy₂ =>
    change symGroupRep R isOdd r (MulOpposite.op (y₁ + y₂)) * f =
      f * symGroupRep R isOdd r (MulOpposite.op (y₁ + y₂))
    rw [MulOpposite.op_add, map_add, add_mul, mul_add]
    exact congrArg₂ (· + ·) hy₁ hy₂
  | smul c y hy =>
    change symGroupRep R isOdd r (MulOpposite.op (c • y)) * f =
      f * symGroupRep R isOdd r (MulOpposite.op (c • y))
    rw [MulOpposite.op_smul, map_smul, smul_mul_assoc, mul_smul_comm]
    exact congrArg (c • ·) hy

end SignedPermAction

section FirstCentralizer

variable {α : Type*} {r : ℕ}

/-- Every element of `SchurSuperalgebra R isOdd r` commutes with every signed permutation operator
$\pi_r(w)$ in $\mathrm{End}_R(V^{\otimes r})$. -/
theorem tensorRep_commute_permOp [Fintype α] [LinearOrder α] (R : Type*) [CommRing R]
    (isOdd : α → Bool) (φ : SchurSuperalgebra R isOdd r) (w : Equiv.Perm (Fin r)) :
    permOp R isOdd w * tensorRep R isOdd r φ = tensorRep R isOdd r φ * permOp R isOdd w := by
  apply (tensorBasis R α r).ext
  intro j
  rw [mul_apply_eq_comp, mul_apply_eq_comp, permOp_apply_basis, map_smul, tensorRep_apply_basis,
    tensorRep_apply_basis, map_sum, Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.arrowCongr w.symm (Equiv.refl α))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hiw : (Equiv.arrowCongr w.symm (Equiv.refl α)) i = i ∘ w := by ext t; simp
  rw [hiw, map_smul, permOp_apply_basis, smul_smul, smul_smul, chi_comp_perm, map_zsmul]
  congr 1
  rw [zsmul_eq_mul]
  have halpha := alphaSign_comp_perm (fun t ↦ isOdd (i t)) (fun t ↦ isOdd (j t)) w
  have h1 : (fun t ↦ pairIsOdd isOdd ((i ∘ w) t, (j ∘ w) t)) =
      fun t ↦ Bool.xor (isOdd (i (w t))) (isOdd (j (w t))) := by ext t; rfl
  have h1' : (fun t ↦ isOdd ((j ∘ w) t)) = fun t ↦ isOdd (j (w t)) := rfl
  have h2 : (fun t ↦ pairIsOdd isOdd (i t, j t)) =
      fun t ↦ Bool.xor (isOdd (i t)) (isOdd (j t)) := by ext t; rfl
  have hg1 : superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) w =
      superInvSign id (fun t ↦ Bool.xor (isOdd (i t)) (isOdd (j t))) w := by
    rw [superInvSign_eq_id]; rfl
  have hg2 : superInvSign isOdd i w = superInvSign id (fun t ↦ isOdd (i t)) w :=
    superInvSign_eq_id isOdd i w
  have hg3 : superInvSign isOdd j w = superInvSign id (fun t ↦ isOdd (j t)) w :=
    superInvSign_eq_id isOdd j w
  have hsq : superInvSign id (fun t ↦ Bool.xor (isOdd (i t)) (isOdd (j t))) w *
      superInvSign id (fun t ↦ Bool.xor (isOdd (i t)) (isOdd (j t))) w = 1 :=
    superInvSign_mul_self _ _ _
  have hsqj : superInvSign id (fun t ↦ isOdd (j t)) w *
      superInvSign id (fun t ↦ isOdd (j t)) w = 1 :=
    superInvSign_mul_self _ _ _
  rw [h1, h1', h2, halpha, hg1, hg2, hg3]
  set s := superInvSign id (fun t ↦ Bool.xor (isOdd (i t)) (isOdd (j t))) w
  set si := superInvSign id (fun t ↦ isOdd (i t)) w
  set sj := superInvSign id (fun t ↦ isOdd (j t)) w
  set a := alphaSign (fun t ↦ Bool.xor (isOdd (i t)) (isOdd (j t))) (fun t ↦ isOdd (j t))
  have hs_cast : (s : R) * (s : R) = 1 := by rw [← Int.cast_mul, hsq, Int.cast_one]
  have hsj_cast : (sj : R) * (sj : R) = 1 := by rw [← Int.cast_mul, hsqj, Int.cast_one]
  push_cast
  calc φ.ofConv (chi R isOdd i j) * (a : R) * (si : R)
    _ = ((s : R) * (s : R)) * ((sj : R) * (sj : R)) *
          (φ.ofConv (chi R isOdd i j) * (a : R) * (si : R)) := by
      rw [hs_cast, hsj_cast, one_mul, one_mul]
    _ = (sj : R) * ((s : R) * φ.ofConv (chi R isOdd i j) *
          ((a : R) * (s : R) * (si : R) * (sj : R))) := by ring

/-- The image of `SchurSuperalgebra.tensorRep` lies in the centralizer of
`SchurSuperalgebra.symGroupImage`. -/
theorem tensorRep_mem_centralizer [Fintype α] [LinearOrder α] (R : Type*) [CommRing R]
    (isOdd : α → Bool) (φ : SchurSuperalgebra R isOdd r) :
    tensorRep R isOdd r φ ∈
      Subalgebra.centralizer R (symGroupImage R isOdd r : Set (Module.End R (TensorSpace R α r))) :=
  (mem_centralizer_symGroupImage_iff R isOdd _).mpr (tensorRep_commute_permOp R isOdd φ)

/-- The first half of super Schur--Weyl duality (Brundan--Kujawa, Theorem 5.2): when `2` is
invertible in $R$, `SchurSuperalgebra.tensorRep` restricts to an $R$-algebra isomorphism
$S(\alpha, r)_R \xrightarrow{\sim} \mathrm{End}_{R[\Sigma_r]}(V^{\otimes r})$. -/
noncomputable def schurEquivSymGroupCentralizer [Fintype α] [LinearOrder α] (R : Type*)
    [CommRing R] [Invertible (2 : R)] (isOdd : α → Bool) (r : ℕ) :
    SchurSuperalgebra R isOdd r ≃ₐ[R]
      Subalgebra.centralizer R
        (symGroupImage R isOdd r : Set (Module.End R (TensorSpace R α r))) :=
  AlgEquiv.ofBijective
    ((tensorRep R isOdd r).codRestrict _ (tensorRep_mem_centralizer R isOdd))
    ⟨fun φ ψ h ↦ tensorRep_injective R isOdd r (congr_arg Subtype.val h), by
      classical
      rintro ⟨f, hf⟩
      have hcomm : ∀ w : Equiv.Perm (Fin r), permOp R isOdd w * f = f * permOp R isOdd w :=
        (mem_centralizer_symGroupImage_iff R isOdd f).mp hf
      let c : (Fin r → α) → (Fin r → α) → R := fun i j ↦
        (alphaSign (fun t ↦ pairIsOdd isOdd (i t, j t)) (fun t ↦ isOdd (j t)) : R) *
          (tensorBasis R α r).coord i (f (tensorBasis R α r j))
      have hc_perm : ∀ (i j : Fin r → α) (w : Equiv.Perm (Fin r)),
          c (i ∘ w) (j ∘ w) =
            (superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) w : R) * c i j := by
        intro i j w
        have happly : permOp R isOdd w (f (tensorBasis R α r j)) =
            f (permOp R isOdd w (tensorBasis R α r j)) := by
          simpa [mul_apply_eq_comp] using LinearMap.congr_fun (hcomm w) (tensorBasis R α r j)
        rw [permOp_apply_basis, map_smul] at happly
        have hL : (tensorBasis R α r).coord (i ∘ w) (permOp R isOdd w (f (tensorBasis R α r j))) =
            (superInvSign isOdd i w : R) *
              (tensorBasis R α r).coord i (f (tensorBasis R α r j)) := by
          conv_lhs => rw [← (tensorBasis R α r).sum_repr (f (tensorBasis R α r j))]
          rw [map_sum, map_sum]
          simp only [map_smul, permOp_apply_basis, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · rw [ite_eq_left rfl, mul_one, mul_comm]
          · intro k _ hki
            have hne : k ∘ w ≠ i ∘ w := fun h ↦ hki (by
              ext t; simpa using congr_fun h (w.symm t))
            rw [ite_eq_right hne.symm, mul_zero, mul_zero]
          · intro hi; exact False.elim (hi (mem_univ i))
        have hR : (tensorBasis R α r).coord (i ∘ w)
              ((superInvSign isOdd j w : R) • f (tensorBasis R α r (j ∘ w))) =
            (superInvSign isOdd j w : R) *
              (tensorBasis R α r).coord (i ∘ w) (f (tensorBasis R α r (j ∘ w))) := by
          rw [map_smul, smul_eq_mul]
        have hcoord : (superInvSign isOdd j w : R) *
              (tensorBasis R α r).coord (i ∘ w) (f (tensorBasis R α r (j ∘ w))) =
            (superInvSign isOdd i w : R) *
              (tensorBasis R α r).coord i (f (tensorBasis R α r j)) := by
          rw [← hR, ← hL, happly]
        have hsqj : (superInvSign isOdd j w : R) * (superInvSign isOdd j w : R) = 1 := by
          rw [← Int.cast_mul, superInvSign_mul_self, Int.cast_one]
        have hcoord' : (tensorBasis R α r).coord (i ∘ w) (f (tensorBasis R α r (j ∘ w))) =
            (superInvSign isOdd j w : R) * (superInvSign isOdd i w : R) *
              (tensorBasis R α r).coord i (f (tensorBasis R α r j)) := by
          calc (tensorBasis R α r).coord (i ∘ w) (f (tensorBasis R α r (j ∘ w)))
            _ = ((superInvSign isOdd j w : R) * (superInvSign isOdd j w : R)) *
                  (tensorBasis R α r).coord (i ∘ w) (f (tensorBasis R α r (j ∘ w))) := by
              rw [hsqj, one_mul]
            _ = (superInvSign isOdd j w : R) * ((superInvSign isOdd j w : R) *
                  (tensorBasis R α r).coord (i ∘ w) (f (tensorBasis R α r (j ∘ w)))) := by
              ring
            _ = _ := by rw [hcoord]; ring
        dsimp only [c]
        rw [hcoord']
        have halpha := alphaSign_comp_perm (fun t ↦ isOdd (i t)) (fun t ↦ isOdd (j t)) w
        have h1 : (fun t ↦ pairIsOdd isOdd ((i ∘ w) t, (j ∘ w) t)) =
            fun t ↦ Bool.xor (isOdd (i (w t))) (isOdd (j (w t))) := by ext t; rfl
        have h1' : (fun t ↦ isOdd ((j ∘ w) t)) = fun t ↦ isOdd (j (w t)) := rfl
        have h2 : (fun t ↦ pairIsOdd isOdd (i t, j t)) =
            fun t ↦ Bool.xor (isOdd (i t)) (isOdd (j t)) := by ext t; rfl
        have hg1 : superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) w =
            superInvSign id (fun t ↦ Bool.xor (isOdd (i t)) (isOdd (j t))) w := by
          rw [superInvSign_eq_id]; rfl
        have hg2 : superInvSign isOdd i w = superInvSign id (fun t ↦ isOdd (i t)) w :=
          superInvSign_eq_id isOdd i w
        have hg3 : superInvSign isOdd j w = superInvSign id (fun t ↦ isOdd (j t)) w :=
          superInvSign_eq_id isOdd j w
        have hsqi : (superInvSign id (fun t ↦ isOdd (i t)) w : R) *
            (superInvSign id (fun t ↦ isOdd (i t)) w : R) = 1 := by
          rw [← Int.cast_mul, superInvSign_mul_self, Int.cast_one]
        have hsqj' : (superInvSign id (fun t ↦ isOdd (j t)) w : R) *
            (superInvSign id (fun t ↦ isOdd (j t)) w : R) = 1 := by
          rw [← Int.cast_mul, superInvSign_mul_self, Int.cast_one]
        rw [h1, h1', h2, halpha, hg1, hg2, hg3]
        set s := superInvSign id (fun t ↦ Bool.xor (isOdd (i t)) (isOdd (j t))) w
        set si := superInvSign id (fun t ↦ isOdd (i t)) w
        set sj := superInvSign id (fun t ↦ isOdd (j t)) w
        set a := alphaSign (fun t ↦ Bool.xor (isOdd (i t)) (isOdd (j t))) (fun t ↦ isOdd (j t))
        push_cast
        calc ((a : R) * (s : R) * (si : R) * (sj : R)) *
              ((sj : R) * (si : R) * (tensorBasis R α r).coord i (f (tensorBasis R α r j)))
          _ = (s : R) * ((a : R) * (tensorBasis R α r).coord i (f (tensorBasis R α r j))) *
                ((si : R) * (si : R)) * ((sj : R) * (sj : R)) := by ring
          _ = (s : R) * ((a : R) * (tensorBasis R α r).coord i (f (tensorBasis R α r j))) := by
            rw [hsqi, hsqj', mul_one, mul_one]
      have hc_zero : ∀ i j : Fin r → α, ¬ IsOddSquareFree isOdd i j → c i j = 0 := by
        intro i j hnot
        rcases not_isOddSquareFree_iff.mp hnot with ⟨a, b, hab, hi, hj, hodd⟩
        let w : Equiv.Perm (Fin r) := Equiv.swap a b
        have hiw : i ∘ w = i := comp_swap_of_eq hi
        have hjw : j ∘ w = j := comp_swap_of_eq hj
        have hsign : superInvSign (pairIsOdd isOdd) (fun t ↦ (i t, j t)) w = -1 :=
          superInvSign_swap_of_eq_of_isOdd hab (by simp [hi, hj]) hodd
        have hce := hc_perm i j w
        rw [hiw, hjw, hsign, Int.cast_neg, Int.cast_one, neg_one_mul] at hce
        have h2c : (2 : R) * c i j = 0 := by
          calc (2 : R) * c i j = c i j + c i j := two_mul _
            _ = c i j + -c i j := by nth_rw 2 [hce]
            _ = 0 := add_neg_cancel _
        calc c i j = ⅟(2 : R) * ((2 : R) * c i j) := by rw [← mul_assoc, invOf_mul_self, one_mul]
          _ = 0 := by rw [h2c, mul_zero]
      let fn : OddSquareFreeOrbit r isOdd → R := fun o ↦
        Quotient.lift (fun pq : (Fin r → α) × (Fin r → α) ↦
          (normalOrderSign isOdd pq.1 pq.2 : R) * c pq.1 pq.2)
          (fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨w, hp, hq⟩ ↦ by
            dsimp only at hp hq ⊢; subst hp hq
            by_cases hosf : IsOddSquareFree isOdd i₁ j₁
            · rw [normalOrderSign_comp_perm hosf w, hc_perm i₁ j₁ w]
              have hsq : (superInvSign (pairIsOdd isOdd) (fun t ↦ (i₁ t, j₁ t)) w : R) *
                  (superInvSign (pairIsOdd isOdd) (fun t ↦ (i₁ t, j₁ t)) w : R) = 1 := by
                rw [← Int.cast_mul, superInvSign_mul_self, Int.cast_one]
              push_cast
              calc (normalOrderSign isOdd i₁ j₁ : R) * c i₁ j₁
                _ = ((superInvSign (pairIsOdd isOdd) (fun t ↦ (i₁ t, j₁ t)) w : R) *
                      (superInvSign (pairIsOdd isOdd) (fun t ↦ (i₁ t, j₁ t)) w : R)) *
                    ((normalOrderSign isOdd i₁ j₁ : R) * c i₁ j₁) := by rw [hsq, one_mul]
                _ = (superInvSign (pairIsOdd isOdd) (fun t ↦ (i₁ t, j₁ t)) w : R) *
                    (normalOrderSign isOdd i₁ j₁ : R) *
                    ((superInvSign (pairIsOdd isOdd) (fun t ↦ (i₁ t, j₁ t)) w : R) * c i₁ j₁) :=
                  by ring
            · have hosf' : ¬ IsOddSquareFree isOdd (i₁ ∘ w) (j₁ ∘ w) := fun h ↦
                hosf ((isOddSquareFree_comp_perm w).mp h)
              rw [hc_zero _ _ hosf, hc_zero _ _ hosf', mul_zero, mul_zero]) o.val
      let φ : SchurSuperalgebra R isOdd r := schurOfOrbitFn R isOdd fn
      refine ⟨φ, Subtype.ext ?_⟩
      change tensorRep R isOdd r φ = f
      have hφ_chi : ∀ i j : Fin r → α, φ.ofConv (chi R isOdd i j) = c i j := by
        intro i j
        by_cases hosf : IsOddSquareFree isOdd i j
        · rw [chi_def, map_zsmul]
          change normalOrderSign isOdd i j •
            (schurOfOrbitFn R isOdd fn).ofConv (barChi R isOdd i j) = c i j
          rw [schurOfOrbitFn_barChi R isOdd fn hosf]
          change normalOrderSign isOdd i j •
            ((normalOrderSign isOdd i j : R) * c i j) = c i j
          rw [zsmul_eq_mul, ← mul_assoc, ← Int.cast_mul, normalOrderSign_mul_self, Int.cast_one,
            one_mul]
        · rw [chi_eq_zero_of_not_isOddSquareFree R hosf, map_zero, hc_zero i j hosf]
      rw [tensorRep_apply]
      conv_rhs => rw [end_eq_sum_tensorMatrixUnit R isOdd f]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hφ_chi i j]
      rfl⟩

/-- Applying `SchurSuperalgebra.schurEquivSymGroupCentralizer` returns `tensorRep` as an element of
the centralizer of `symGroupImage`. -/
@[simp, grind =]
lemma schurEquivSymGroupCentralizer_apply [Fintype α] [LinearOrder α] (R : Type*) [CommRing R]
    [Invertible (2 : R)] (isOdd : α → Bool) (r : ℕ) (φ : SchurSuperalgebra R isOdd r) :
    ((schurEquivSymGroupCentralizer R isOdd r φ :
      Subalgebra.centralizer R
        (symGroupImage R isOdd r : Set (Module.End R (TensorSpace R α r)))) :
      Module.End R (TensorSpace R α r)) = tensorRep R isOdd r φ := by rfl

end FirstCentralizer

section SecondCentralizer

variable {α : Type*} {r : ℕ}

/-- When $r \le \lvert \alpha \rvert$, the symmetric-group representation
$\pi_r : R[\Sigma_r]^{\mathrm{op}} \to \mathrm{End}_R(V^{\otimes r})$ is injective over any
commutative ring $R$. -/
theorem symGroupRep_injective_of_card_le [Fintype α] (R : Type*) [CommRing R] (isOdd : α → Bool)
    (hr : r ≤ Fintype.card α) :
    Function.Injective (symGroupRep R isOdd r) := by
  classical
  have hle : Fintype.card (Fin r) ≤ Fintype.card α := by simpa using hr
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hle
  let i₀ : Fin r → α := ι
  have hi₀_inj : Function.Injective i₀ := ι.injective
  intro x y hxy
  refine MulOpposite.unop_injective ?_
  rw [← MonoidAlgebra.coeff_inj]
  ext w
  have hv : symGroupRep R isOdd r x (tensorBasis R α r i₀) =
      symGroupRep R isOdd r y (tensorBasis R α r i₀) :=
    LinearMap.congr_fun hxy (tensorBasis R α r i₀)
  have heval : ∀ z : (MonoidAlgebra R (Equiv.Perm (Fin r)))ᵐᵒᵖ,
      (tensorBasis R α r).coord (i₀ ∘ w) (symGroupRep R isOdd r z (tensorBasis R α r i₀)) =
        (superInvSign isOdd i₀ w : R) * (MulOpposite.unop z).coeff w := by
    intro z
    refine MulOpposite.rec' (fun u ↦ ?_) z
    rw [MulOpposite.unop_op]
    induction u using MonoidAlgebra.induction_on with
    | of σ =>
      rw [symGroupRep_op_of, permOp_apply_basis, map_smul, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, MonoidAlgebra.of_apply,
        MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hσ : w = σ
      · subst hσ; simp
      · have hne : i₀ ∘ w ≠ i₀ ∘ σ := fun h ↦ hσ (Equiv.ext fun t ↦ hi₀_inj (congr_fun h t))
        simp [hne, hσ]
    | add u₁ u₂ hu₁ hu₂ =>
      rw [MulOpposite.op_add, map_add, LinearMap.add_apply, map_add, hu₁, hu₂,
        MonoidAlgebra.coeff_add, add_apply, mul_add]
    | smul c u hu =>
      rw [MulOpposite.op_smul, map_smul, LinearMap.smul_apply, map_smul, hu,
        MonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      ring
  have hcoord : (superInvSign isOdd i₀ w : R) * (MulOpposite.unop x).coeff w =
      (superInvSign isOdd i₀ w : R) * (MulOpposite.unop y).coeff w := by
    rw [← heval x, ← heval y, hv]
  have hsq : (superInvSign isOdd i₀ w : R) * (superInvSign isOdd i₀ w : R) = 1 := by
    rw [← Int.cast_mul, superInvSign_mul_self, Int.cast_one]
  calc (MulOpposite.unop x).coeff w
    _ = ((superInvSign isOdd i₀ w : R) * (superInvSign isOdd i₀ w : R)) *
          (MulOpposite.unop x).coeff w := by rw [hsq, one_mul]
    _ = (superInvSign isOdd i₀ w : R) * ((superInvSign isOdd i₀ w : R) *
          (MulOpposite.unop x).coeff w) := by ring
    _ = (superInvSign isOdd i₀ w : R) * ((superInvSign isOdd i₀ w : R) *
          (MulOpposite.unop y).coeff w) := by rw [hcoord]
    _ = ((superInvSign isOdd i₀ w : R) * (superInvSign isOdd i₀ w : R)) *
          (MulOpposite.unop y).coeff w := by ring
    _ = (MulOpposite.unop y).coeff w := by rw [hsq, one_mul]

/-- Every element of `symGroupImage` commutes with the range of `tensorRep`. -/
theorem symGroupRep_mem_centralizer [Fintype α] [LinearOrder α] (R : Type*) [CommRing R]
    (isOdd : α → Bool) (x : (MonoidAlgebra R (Equiv.Perm (Fin r)))ᵐᵒᵖ) :
    symGroupRep R isOdd r x ∈
      Subalgebra.centralizer R
        ((tensorRep R isOdd r).range : Set (Module.End R (TensorSpace R α r))) := by
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨φ, rfl⟩
  have hmem := tensorRep_mem_centralizer R isOdd φ
  rw [Subalgebra.mem_centralizer_iff] at hmem
  exact (hmem _ ⟨x, rfl⟩).symm

/-- The second half of super Schur--Weyl duality (Brundan--Kujawa, Remark 5.8(iii)): when
$r \le \lvert \alpha \rvert$, $\pi_r$ induces an $R$-algebra isomorphism
$R[\Sigma_r]^{\mathrm{op}} \xrightarrow{\sim} \mathrm{End}_{S(\alpha, r)_R}(V^{\otimes r})$
over any commutative ring $R$. -/
noncomputable def symGroupEquivSchurCentralizer [Fintype α] [LinearOrder α] (R : Type*)
    [CommRing R] (isOdd : α → Bool) (hr : r ≤ Fintype.card α) :
    (MonoidAlgebra R (Equiv.Perm (Fin r)))ᵐᵒᵖ ≃ₐ[R]
      Subalgebra.centralizer R
        ((tensorRep R isOdd r).range : Set (Module.End R (TensorSpace R α r))) :=
  AlgEquiv.ofBijective
    ((symGroupRep R isOdd r).codRestrict _ (symGroupRep_mem_centralizer R isOdd))
    ⟨fun x y h ↦ symGroupRep_injective_of_card_le R isOdd hr (congr_arg Subtype.val h), by
      classical
      rintro ⟨ψ, hψ⟩
      have hcomm : ∀ φ : SchurSuperalgebra R isOdd r,
          tensorRep R isOdd r φ * ψ = ψ * tensorRep R isOdd r φ := by
        intro φ
        rw [Subalgebra.mem_centralizer_iff] at hψ
        exact hψ _ ⟨φ, rfl⟩
      have hle : Fintype.card (Fin r) ≤ Fintype.card α := by simpa using hr
      obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hle
      let i₀ : Fin r → α := ι
      have hi₀_inj : Function.Injective i₀ := ι.injective
      have hosf_of_i₀ : ∀ k : Fin r → α, IsOddSquareFree isOdd k i₀ := by
        intro k
        rw [isOddSquareFree_iff]
        intro a b hab _ hj
        exact False.elim (hab (hi₀_inj hj))
      have hxi_diag_apply : ∀ u : Fin r → α,
          tensorRep R isOdd r (xi R isOdd i₀ i₀) (tensorBasis R α r u) =
            if ∃ w : Equiv.Perm (Fin r), i₀ ∘ w = u then tensorBasis R α r u else 0 := by
        intro u
        rw [tensorRep_xi_apply_basis]
        by_cases hu : ∃ w : Equiv.Perm (Fin r), i₀ ∘ w = u
        · rcases hu with ⟨w, rfl⟩
          rw [ite_eq_left ⟨w, rfl⟩]
          rw [Finset.sum_eq_single (i₀ ∘ w)]
          · have hpair : (fun t ↦ pairIsOdd isOdd ((i₀ ∘ w) t, (i₀ ∘ w) t)) = fun _ ↦ false := by
              ext t; exact pairIsOdd_self isOdd _
            have hosf0 : IsOddSquareFree isOdd i₀ i₀ := isOddSquareFree_self isOdd i₀
            have horb : orbitSign isOdd i₀ i₀ (i₀ ∘ w) (i₀ ∘ w) = 1 := by
              rw [orbitSign_comp_perm hosf0 w]
              exact superInvSign_of_isSupportedOnEven
                (isSupportedOnEven_iff.mpr fun t _ ↦ pairIsOdd_self isOdd _)
            rw [horb, hpair, alphaSign_false_left, Int.cast_one, mul_one, one_smul]
          · intro k _ hkne
            have hnot : ¬ BimultiindexEquiv i₀ i₀ k (i₀ ∘ w) := by
              rintro ⟨σ, h1, h2⟩
              have hσ : σ = w := Equiv.ext fun t ↦ hi₀_inj (congr_fun h2 t)
              exact hkne (h1.symm.trans (by rw [hσ]))
            rw [orbitSign_eq_zero_of_not_equiv hnot, Int.cast_zero, zero_mul, zero_smul]
          · intro h; exact False.elim (h (mem_univ _))
        · rw [ite_eq_right hu]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hnot : ¬ BimultiindexEquiv i₀ i₀ k u := by
            rintro ⟨σ, _, h2⟩; exact hu ⟨σ, h2⟩
          rw [orbitSign_eq_zero_of_not_equiv hnot, Int.cast_zero, zero_mul, zero_smul]
      have hψ_support : ∀ u : Fin r → α,
          (¬ ∃ w : Equiv.Perm (Fin r), i₀ ∘ w = u) →
          (tensorBasis R α r).coord u (ψ (tensorBasis R α r i₀)) = 0 := by
        intro u hnu
        have hfix : tensorRep R isOdd r (xi R isOdd i₀ i₀) (tensorBasis R α r i₀) =
            tensorBasis R α r i₀ := by
          rw [hxi_diag_apply, ite_eq_left ⟨1, rfl⟩]
        have heq : tensorRep R isOdd r (xi R isOdd i₀ i₀) (ψ (tensorBasis R α r i₀)) =
            ψ (tensorBasis R α r i₀) := by
          have := LinearMap.congr_fun (hcomm (xi R isOdd i₀ i₀)) (tensorBasis R α r i₀)
          simp only [mul_apply_eq_comp] at this
          rw [this, hfix]
        have hcoord := congr_arg ((tensorBasis R α r).coord u) heq
        conv_lhs at hcoord =>
          rw [← (tensorBasis R α r).sum_repr (ψ (tensorBasis R α r i₀)), map_sum]
        simp only [map_smul, hxi_diag_apply, map_sum, Module.Basis.coord_apply] at hcoord
        have hzero : (∑ x : Fin r → α,
            (tensorBasis R α r).repr (ψ (tensorBasis R α r i₀)) x •
              (tensorBasis R α r).repr
                (if ∃ w : Equiv.Perm (Fin r), i₀ ∘ w = x then tensorBasis R α r x else 0) u) =
            0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          split_ifs with hx
          · rw [Module.Basis.repr_self, Finsupp.single_apply]
            have hxu : x ≠ u := fun h ↦ hnu (h ▸ hx)
            rw [ite_eq_right hxu.symm, smul_zero]
          · rw [map_zero, zero_apply, smul_zero]
        rw [Module.Basis.coord_apply, ← hcoord, hzero]
      let g : Equiv.Perm (Fin r) → R := fun w ↦
        (superInvSign isOdd i₀ w : R) *
          (tensorBasis R α r).coord (i₀ ∘ w) (ψ (tensorBasis R α r i₀))
      let z : (MonoidAlgebra R (Equiv.Perm (Fin r)))ᵐᵒᵖ :=
        ∑ w : Equiv.Perm (Fin r), MulOpposite.op (MonoidAlgebra.single w (g w))
      have hz_apply : symGroupRep R isOdd r z =
          ∑ w : Equiv.Perm (Fin r), g w • permOp R isOdd w := by
        dsimp only [z]
        rw [map_sum]
        refine Finset.sum_congr rfl fun w _ ↦ symGroupRep_op_single R isOdd w (g w)
      have hψ_i₀ : ψ (tensorBasis R α r i₀) = symGroupRep R isOdd r z (tensorBasis R α r i₀) := by
        rw [hz_apply, LinearMap.sum_apply]
        simp only [LinearMap.smul_apply, permOp_apply_basis, smul_smul]
        rw [← (tensorBasis R α r).sum_repr (ψ (tensorBasis R α r i₀))]
        have hinj_emb : Function.Injective (fun w : Equiv.Perm (Fin r) ↦ i₀ ∘ w) := by
          intro w₁ w₂ h; exact Equiv.ext fun t ↦ hi₀_inj (congr_fun h t)
        symm
        trans ∑ w : Equiv.Perm (Fin r),
            (tensorBasis R α r).repr (ψ (tensorBasis R α r i₀)) (i₀ ∘ w) •
              tensorBasis R α r (i₀ ∘ w)
        · refine Finset.sum_congr rfl fun w _ ↦ ?_
          congr 1
          dsimp only [g]
          have hsq : (superInvSign isOdd i₀ w : R) * (superInvSign isOdd i₀ w : R) = 1 := by
            rw [← Int.cast_mul, superInvSign_mul_self, Int.cast_one]
          calc (superInvSign isOdd i₀ w : R) *
                (tensorBasis R α r).coord (i₀ ∘ w) (ψ (tensorBasis R α r i₀)) *
                (superInvSign isOdd i₀ w : R)
            _ = ((superInvSign isOdd i₀ w : R) * (superInvSign isOdd i₀ w : R)) *
                  (tensorBasis R α r).repr (ψ (tensorBasis R α r i₀)) (i₀ ∘ w) := by
              rw [Module.Basis.coord_apply]; ring
            _ = _ := by rw [hsq, one_mul]
        · have himg :
              (∑ u ∈ Finset.univ.image (fun w : Equiv.Perm (Fin r) ↦ i₀ ∘ w),
                (tensorBasis R α r).repr (ψ (tensorBasis R α r i₀)) u •
                  tensorBasis R α r u) =
              ∑ w : Equiv.Perm (Fin r),
                (tensorBasis R α r).repr (ψ (tensorBasis R α r i₀)) (i₀ ∘ w) •
                  tensorBasis R α r (i₀ ∘ w) :=
            Finset.sum_image fun w₁ _ w₂ _ h ↦ hinj_emb h
          rw [← himg]
          refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
          have hnu : ¬ ∃ w : Equiv.Perm (Fin r), i₀ ∘ w = u := by
            rintro ⟨w, rfl⟩
            exact hu (Finset.mem_image.mpr ⟨w, mem_univ w, rfl⟩)
          have h0 := hψ_support u hnu
          rw [Module.Basis.coord_apply] at h0
          rw [h0, zero_smul]
      refine ⟨z, Subtype.ext ?_⟩
      change symGroupRep R isOdd r z = ψ
      apply (tensorBasis R α r).ext
      intro k
      have hxi_k_i₀ : tensorRep R isOdd r (xi R isOdd k i₀) (tensorBasis R α r i₀) =
          (alphaSign (fun t ↦ pairIsOdd isOdd (k t, i₀ t)) (fun t ↦ isOdd (i₀ t)) : R) •
            tensorBasis R α r k := by
        rw [tensorRep_xi_apply_basis]
        rw [Finset.sum_eq_single k]
        · rw [orbitSign_self (hosf_of_i₀ k), Int.cast_one, one_mul]
        · intro k' _ hk'
          have hnot : ¬ BimultiindexEquiv k i₀ k' i₀ := by
            rintro ⟨σ, h1, h2⟩
            have hσ : σ = 1 := Equiv.ext fun t ↦ hi₀_inj (congr_fun h2 t)
            exact hk' (h1.symm.trans (by rw [hσ]; rfl))
          rw [orbitSign_eq_zero_of_not_equiv hnot, Int.cast_zero, zero_mul, zero_smul]
        · intro h; exact False.elim (h (mem_univ k))
      let s : ℤ := alphaSign (fun t ↦ pairIsOdd isOdd (k t, i₀ t)) (fun t ↦ isOdd (i₀ t))
      have hs_sq : (s : R) * (s : R) = 1 := by
        rw [← Int.cast_mul, alphaSign_mul_self, Int.cast_one]
      have hvk : tensorBasis R α r k =
          (s : R) • tensorRep R isOdd r (xi R isOdd k i₀) (tensorBasis R α r i₀) := by
        rw [hxi_k_i₀, smul_smul, hs_sq, one_smul]
      have hcomm_z : tensorRep R isOdd r (xi R isOdd k i₀) * symGroupRep R isOdd r z =
          symGroupRep R isOdd r z * tensorRep R isOdd r (xi R isOdd k i₀) := by
        have hz_mem := symGroupRep_mem_centralizer R isOdd z
        rw [Subalgebra.mem_centralizer_iff] at hz_mem
        exact hz_mem _ ⟨xi R isOdd k i₀, rfl⟩
      rw [hvk, map_smul, map_smul]
      congr 1
      have h1 : symGroupRep R isOdd r z (tensorRep R isOdd r (xi R isOdd k i₀)
            (tensorBasis R α r i₀)) =
          tensorRep R isOdd r (xi R isOdd k i₀) (symGroupRep R isOdd r z
            (tensorBasis R α r i₀)) := by
        simpa [mul_apply_eq_comp] using
          (LinearMap.congr_fun hcomm_z (tensorBasis R α r i₀)).symm
      have h2 : ψ (tensorRep R isOdd r (xi R isOdd k i₀) (tensorBasis R α r i₀)) =
          tensorRep R isOdd r (xi R isOdd k i₀) (ψ (tensorBasis R α r i₀)) := by
        simpa [mul_apply_eq_comp] using
          (LinearMap.congr_fun (hcomm (xi R isOdd k i₀)) (tensorBasis R α r i₀)).symm
      rw [h1, h2, hψ_i₀]⟩

/-- Applying `SchurSuperalgebra.symGroupEquivSchurCentralizer` returns `symGroupRep` as an element
of the centralizer of the image of `tensorRep`. -/
@[simp, grind =]
lemma symGroupEquivSchurCentralizer_apply [Fintype α] [LinearOrder α] (R : Type*) [CommRing R]
    (isOdd : α → Bool) (hr : r ≤ Fintype.card α)
    (x : (MonoidAlgebra R (Equiv.Perm (Fin r)))ᵐᵒᵖ) :
    ((symGroupEquivSchurCentralizer R isOdd hr x :
      Subalgebra.centralizer R
        ((tensorRep R isOdd r).range : Set (Module.End R (TensorSpace R α r)))) :
      Module.End R (TensorSpace R α r)) = symGroupRep R isOdd r x := by rfl

/-- Nontrivial witness for super Schur--Weyl duality on $\mathbb{Q}^{1|1}$ in degree $2$: both
centralizer isomorphisms are inhabited and the adjacent transposition acts with sign $-1$ on the
odd-odd pure tensor $v_{(1, 1)}$. -/
theorem exists_nontrivial_schurSergeevDuality :
    let isOdd : Fin 2 → Bool := (· == (1 : Fin 2))
    let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    Nonempty (SchurSuperalgebra ℚ isOdd 2 ≃ₐ[ℚ]
      Subalgebra.centralizer ℚ
        (symGroupImage ℚ isOdd 2 : Set (Module.End ℚ (TensorSpace ℚ (Fin 2) 2)))) ∧
    Nonempty ((MonoidAlgebra ℚ (Equiv.Perm (Fin 2)))ᵐᵒᵖ ≃ₐ[ℚ]
      Subalgebra.centralizer ℚ
        ((tensorRep ℚ isOdd 2).range : Set (Module.End ℚ (TensorSpace ℚ (Fin 2) 2)))) ∧
    permOp ℚ isOdd s (tensorBasis ℚ (Fin 2) 2 (fun _ ↦ 1)) =
      -(tensorBasis ℚ (Fin 2) 2 (fun _ ↦ 1)) := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  refine ⟨⟨schurEquivSymGroupCentralizer ℚ _ 2⟩,
    ⟨symGroupEquivSchurCentralizer ℚ _ (by decide)⟩, ?_⟩
  have h := permOp_swap_adj_apply_basis ℚ (· == (1 : Fin 2)) (k := 0) (r := 2) (by decide)
    (fun _ : Fin 2 ↦ (1 : Fin 2))
  simpa [Function.comp_def] using h

end SecondCentralizer

end SchurSuperalgebra
